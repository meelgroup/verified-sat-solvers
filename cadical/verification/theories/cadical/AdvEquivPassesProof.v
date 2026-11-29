(** * Rocq + SkyLabs BRiCk Verification of Incremental Equivalence Passes

    Machine-checked total-correctness proofs of the gate-congruence and
    2-level miter SAT-sweeping equivalence passes in `src/incremental_kernel.cpp`
    (lines 2518--2902):
    - Pass 8: `IncrementalKernel::congruence_round()` (`wp_inc_congruence_round`)
    - Pass 9: `IncrementalKernel::sweep_round()`      (`wp_inc_sweep_round`)

    Every C++ `while` loop is verified with explicit finite-fuel induction
    (`wp_block_while_fuel`) with zero axioms, zero admits, and zero `iLöb`. *)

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
  CdclCoreProof InprocBaseProof InprocProof IncBrickTac IncArenaProof IncRestoreProof.

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

#[local] Abbreviation m_inc_congruence_round := m_inc_congruence.
#[local] Abbreviation m_inc_sweep_round      := m_inc_sweep.

#[local] Ltac find_last_sep P :=
  lazymatch P with
  | (_ ** ?R)%I => find_last_sep R
  | ?R => R
  end.

(** Local `lia` that first inlines all local (`set`/`let`) definitions, so that
    arithmetic facts stated over abbreviations (`N`, `c0`, `idx0`, ...) and over
    their unfolded projections are seen as the same atoms: *)
#[local] Ltac lia :=
  repeat match goal with x := _ |- _ => subst x end;
  Stdlib.micromega.Lia.lia.

(* ========================================================================== *)
(** ** 1. Pure Mathematical & Invariant Lemmas for Congruence and Sweeping    *)
(* ========================================================================== *)

Section PureEquivLemmas.

  (** Shared postcondition preorder on `IncData` across equivalence passes: *)
  Definition adv_eq_pass_post (idt idt' : IncData) : Prop :=
    idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
    idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
    idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
    idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
    idt'.(id_orig)                      = idt.(id_orig) /\
    idt'.(id_query)                     = idt.(id_query) /\
    idt'.(id_prot).(ip_num_protected)   = idt.(id_prot).(ip_num_protected) /\
    idt'.(id_prot).(l_uvar)             = idt.(id_prot).(l_uvar) /\
    idt'.(id_prot).(l_frozen)           = idt.(id_prot).(l_frozen) /\
    idt'.(id_prot).(l_prot)             = idt.(id_prot).(l_prot) /\
    idt'.(id_kd).(kd_heur).(kh_conflicts)    = idt.(id_kd).(kd_heur).(kh_conflicts) /\
    idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
    (idt.(id_ctrl).(ic_perm_unsat) = true ->
     idt'.(id_ctrl).(ic_perm_unsat) = true /\ idt'.(id_kd).(kd_core).(kc_unsat) = true) /\
    (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
     idt'.(id_ctrl).(ic_perm_unsat) = false /\
     idt'.(id_kd).(kd_core).(kc_level) = 0 /\
     idt'.(id_ctrl).(ic_assump_level) = 0).

  Lemma adv_eq_pass_post_trans (idt0 idt1 idt2 : IncData) :
    adv_eq_pass_post idt0 idt1 ->
    adv_eq_pass_post idt1 idt2 ->
    adv_eq_pass_post idt0 idt2.
  Proof.
    intros (Hm1 & Hk1 & Hv1 & Ha1 & Ho1 & Hq1 & Hnp1 & Hu1 & Hf1 & Hp1 & Hc1 & Hrr1 & Hpu1 & _)
           (Hm2 & Hk2 & Hv2 & Ha2 & Ho2 & Hq2 & Hnp2 & Hu2 & Hf2 & Hp2 & Hc2 & Hrr2 & Hpu2 & Hnu2).
    refine (conj (eq_trans Hm2 Hm1)
           (conj (eq_trans Hk2 Hk1)
           (conj (eq_trans Hv2 Hv1)
           (conj (eq_trans Ha2 Ha1)
           (conj (eq_trans Ho2 Ho1)
           (conj (eq_trans Hq2 Hq1)
           (conj (eq_trans Hnp2 Hnp1)
           (conj (eq_trans Hu2 Hu1)
           (conj (eq_trans Hf2 Hf1)
           (conj (eq_trans Hp2 Hp1)
           (conj (eq_trans Hc2 Hc1)
           (conj (eq_trans Hrr2 Hrr1)
           (conj (fun Hp0 => Hpu2 (proj1 (Hpu1 Hp0))) Hnu2))))))))))))).
  Qed.

  Lemma adv_eq_z_slice_2 (xs : list Z) (off x0 x1 : Z) :
    0 <= off ->
    xs !! Z.to_nat off = Some x0 ->
    xs !! Z.to_nat (off + 1) = Some x1 ->
    z_slice xs off 2 = [x0; x1].
  Proof.
    intros Hoff H0 H1.
    change 2 with (1 + 1).
    rewrite (z_slice_snoc xs off 1 x1 Hoff ltac:(lia) H1).
    rewrite (inc_z_slice_1 xs off x0 Hoff H0).
    reflexivity.
  Qed.

  Lemma adv_eq_z_slice_3 (xs : list Z) (off x0 x1 x2 : Z) :
    0 <= off ->
    xs !! Z.to_nat off = Some x0 ->
    xs !! Z.to_nat (off + 1) = Some x1 ->
    xs !! Z.to_nat (off + 2) = Some x2 ->
    z_slice xs off 3 = [x0; x1; x2].
  Proof.
    intros Hoff H0 H1 H2.
    change 3 with (2 + 1).
    rewrite (z_slice_snoc xs off 2 x2 Hoff ltac:(lia) H2).
    rewrite (adv_eq_z_slice_2 xs off x0 x1 Hoff H0 H1).
    reflexivity.
  Qed.

  Lemma occ_chain_step_sub (N ccap lcap nc : Z) (o : OccData) (oid : Z) :
    OccWF N ccap lcap o ->
    OccActiveWF N nc o ->
    0 <= oid < o.(ko_num_occ) ->
    In (z_nth o.(l_ocid) oid 0)
       (occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ)) oid) /\
    incl (occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
                    (z_nth o.(l_onext) oid (-1)))
         (occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ)) oid).
  Proof.
    intros Howf Haowf Hoid.
    rewrite (occ_chain_unroll N ccap lcap nc o oid Howf Haowf Hoid).
    split; [left; reflexivity | intros x Hx; right; exact Hx].
  Qed.

  Lemma ternary_gate_clause_extract
      (N v x0 x1 x2 : Z) (F : SatModel.cnf) (elim_fn : SatModel.var -> bool) :
    List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
                [x0; x1; x2] ->
    SatModel.entails F [x0; x1; x2] ->
    let na := if bool_decide (x0 = v) then x1
              else if bool_decide (x1 = v) then x0
              else if bool_decide (x2 = v) then x0 else 0 in
    let nb := if bool_decide (x0 = v) then x2
              else if bool_decide (x1 = v) then x2
              else if bool_decide (x2 = v) then x1 else 0 in
    let a := -na in
    let b := -nb in
    a <> 0 ->
    b <> 0 ->
    CdclModel.valid_lit_n N a /\
    CdclModel.valid_lit_n N b /\
    SatModel.entails F [v; -a; -b].
  Proof.
    intros Hval Hent na nb a b Ha_nz Hb_nz.
    inversion Hval as [| ? ? [Hv0 _] Hval1]; subst.
    inversion Hval1 as [| ? ? [Hv1 _] Hval2]; subst.
    inversion Hval2 as [| ? ? [Hv2 _] _]; subst.
    unfold a, b, na, nb in *.
    destruct (bool_decide (x0 = v)) eqn:E0.
    - apply bool_decide_eq_true in E0; subst x0.
      split; [exact (CdclModel.valid_lit_n_neg N x1 Hv1) |].
      split; [exact (CdclModel.valid_lit_n_neg N x2 Hv2) |].
      replace (- - x1) with x1 by lia; replace (- - x2) with x2 by lia; exact Hent.
    - destruct (bool_decide (x1 = v)) eqn:E1.
      + apply bool_decide_eq_true in E1; subst x1.
        split; [exact (CdclModel.valid_lit_n_neg N x0 Hv0) |].
        split; [exact (CdclModel.valid_lit_n_neg N x2 Hv2) |].
        replace (- - x0) with x0 by lia; replace (- - x2) with x2 by lia.
        apply (CdclModel.clause_incl_entails F [x0; v; x2]); [|exact Hent].
        intros y [<- | [<- | [<- | []]]]; simpl; auto.
      + destruct (bool_decide (x2 = v)) eqn:E2; [|exfalso; lia].
        apply bool_decide_eq_true in E2; subst x2.
        split; [exact (CdclModel.valid_lit_n_neg N x0 Hv0) |].
        split; [exact (CdclModel.valid_lit_n_neg N x1 Hv1) |].
        replace (- - x0) with x0 by lia; replace (- - x1) with x1 by lia.
        apply (CdclModel.clause_incl_entails F [x0; x1; v]); [|exact Hent].
        intros y [<- | [<- | [<- | []]]]; simpl; auto.
  Qed.

  Lemma binary_neg_occ_extract (v dl0 dl1 : Z) (F : SatModel.cnf) :
    In (-v) [dl0; dl1] ->
    SatModel.entails F [dl0; dl1] ->
    let other := if bool_decide (dl1 = -v) then dl0 else dl1 in
    SatModel.entails F [-v; other].
  Proof.
    intros Hin Hent other. unfold other.
    destruct (bool_decide (dl1 = -v)) eqn:Ed1.
    - apply bool_decide_eq_true in Ed1; subst dl1.
      apply (CdclModel.clause_incl_entails F [dl0; -v]); [|exact Hent].
      intros y [<- | [<- | []]]; simpl; auto.
    - apply bool_decide_eq_false in Ed1.
      destruct Hin as [Heq0 | [Heq1 | []]]; [subst dl0; exact Hent | exfalso; exact (Ed1 Heq1)].
  Qed.

  Lemma is_and_gate_canonicalize (F : SatModel.cnf) (v a b : Z) :
    SatModel.entails F [v; -a; -b] ->
    SatModel.entails F [-v; a] ->
    SatModel.entails F [-v; b] ->
    let in1 := if bool_decide (b < a) then b else a in
    let in2 := if bool_decide (b < a) then a else b in
    AdvancedInprocModel.is_and_gate F v in1 in2.
  Proof.
    intros H3 Ha Hb in1 in2.
    unfold AdvancedInprocModel.is_and_gate, in1, in2.
    destruct (bool_decide (b < a)).
    - refine (conj Hb (conj Ha _)).
      apply (CdclModel.clause_incl_entails F [v; -a; -b]); [|exact H3].
      intros y [<- | [<- | [<- | []]]]; simpl; auto.
    - exact (conj Ha (conj Hb H3)).
  Qed.

  Lemma F_irred_of_nonzero (F_orig : SatModel.cnf) (kd : KernelData) :
    KernelInv F_orig kd ->
    List.Forall (List.Forall (fun l => l <> 0)) (F_irred_of kd).
  Proof.
    intros Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf.
    pose proof (kinv_db   _ _ Hkinv) as Hdbwf.
    unfold F_irred_of; apply Forall_app; split.
    - unfold level0_unit_clauses, level0_trail_lits, trail_list.
      rewrite List.Forall_map List.Forall_forall; cbv beta.
      intros l Hl; apply filter_In in Hl as [Hl _].
      apply In_iff_lookup in Hl as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hlk Hlt].
      pose proof (cwf_tsz_bnd _ _ Hcwf).
      destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
        as [li [Hli [[Hnz _] _]]].
      rewrite Nat2Z.id Hlk in Hli; inversion Hli; subst li.
      constructor; [exact Hnz | constructor].
    - unfold active_irred_clauses, active_irred_cids.
      rewrite List.Forall_map List.Forall_forall; cbv beta.
      intros cid Hcid; apply filter_In in Hcid as [Hs Hirr].
      apply in_map_iff in Hs as [jn [<- Hjn]]; apply in_seq in Hjn.
      pose proof (dbwf_cnt_bnd _ _ _ Hdbwf).
      unfold clause_irred_b, clause_active_b in Hirr.
      apply andb_true_iff in Hirr as [Hact _].
      apply andb_true_iff in Hact as [_ Hg0]; apply Z.eqb_eq in Hg0.
      destruct (dbwf_active _ _ _ Hdbwf (Z.of_nat jn) ltac:(lia) Hg0) as [_ [_ [_ Hcl_v]]].
      eapply List.Forall_impl; [|exact Hcl_v].
      intros l [[Hnz _] _]; exact Hnz.
  Qed.

  Lemma entails_subst_cnf_non_u (F : SatModel.cnf) (u repr_lit : Z) (C : SatModel.clause) :
    0 < u ->
    repr_lit <> 0 ->
    SatModel.lit_var repr_lit <> u ->
    List.Forall (List.Forall (fun l => l <> 0)) F ->
    List.Forall (fun l => l <> 0 /\ SatModel.lit_var l <> u) C ->
    SatModel.entails F C ->
    SatModel.entails (InprocessingModel.subst_cnf u repr_lit F) C.
  Proof.
    intros Hu Hrnz Hvar_ne HF_nz HC_ok Hent V HV_sub.
    destruct (inc_extend_equiv_pair_lifo_spec V u repr_lit Hu Hrnz Hvar_ne)
      as [HV2_u HV2_oth].
    set (V2 := InprocessingModel.extend_entry
                 (InprocessingModel.extend_entry V (-u, [-u; repr_lit]))
                 (u, [u; -repr_lit])) in *.
    assert (HV2_F : SatModel.sat_cnf V2 F).
    { unfold InprocessingModel.subst_cnf, SatModel.sat_cnf in HV_sub |- *.
      rewrite List.Forall_map !List.Forall_forall in HV_sub HF_nz *; cbv beta in *.
      intros cl Hcl.
      exact (proj1 (inc_sat_clause_subst_pullback V V2 u repr_lit cl Hu Hrnz Hvar_ne
                      HV2_u HV2_oth (HF_nz cl Hcl))
                   (HV_sub cl Hcl)). }
    pose proof (Hent V2 HV2_F) as Hsat2.
    unfold SatModel.sat_clause in Hsat2 |- *.
    apply List.Exists_exists in Hsat2 as [l [Hl_in Hev2]].
    rewrite List.Forall_forall in HC_ok.
    destruct (HC_ok l Hl_in) as [_ Hl_ne].
    apply List.Exists_exists; exists l; split; [exact Hl_in|].
    unfold SatModel.eval_lit in Hev2 |- *; rewrite -(HV2_oth _ Hl_ne); exact Hev2.
  Qed.

  Lemma is_and_gate_subst_preserved (F : SatModel.cnf) (N u repr_lit g in1 in2 : Z) :
    1 <= u <= N ->
    CdclModel.valid_lit_n N repr_lit ->
    SatModel.lit_var repr_lit <> u ->
    List.Forall (List.Forall (fun l => l <> 0)) F ->
    1 <= g <= N ->
    CdclModel.valid_lit_n N in1 ->
    CdclModel.valid_lit_n N in2 ->
    g <> u ->
    SatModel.lit_var in1 <> u ->
    SatModel.lit_var in2 <> u ->
    AdvancedInprocModel.is_and_gate F g in1 in2 ->
    AdvancedInprocModel.is_and_gate (InprocessingModel.subst_cnf u repr_lit F) g in1 in2.
  Proof.
    intros Hu [Hrnz _] Hvar_ne HF_nz Hg [Hin1_nz _] [Hin2_nz _] Hgu H1u H2u [Hc1 [Hc2 Hc3]].
    assert (Hng_var : SatModel.lit_var (-g) <> u) by (unfold SatModel.lit_var; lia).
    assert (Hg_var  : SatModel.lit_var g <> u)    by (unfold SatModel.lit_var; lia).
    assert (Hn1_var : SatModel.lit_var (-in1) <> u) by (unfold SatModel.lit_var in *; lia).
    assert (Hn2_var : SatModel.lit_var (-in2) <> u) by (unfold SatModel.lit_var in *; lia).
    split; [|split].
    - apply (entails_subst_cnf_non_u F u repr_lit [-g; in1] ltac:(lia) Hrnz Hvar_ne HF_nz); [|exact Hc1].
      repeat constructor; lia.
    - apply (entails_subst_cnf_non_u F u repr_lit [-g; in2] ltac:(lia) Hrnz Hvar_ne HF_nz); [|exact Hc2].
      repeat constructor; lia.
    - apply (entails_subst_cnf_non_u F u repr_lit [g; -in1; -in2] ltac:(lia) Hrnz Hvar_ne HF_nz); [|exact Hc3].
      repeat constructor; lia.
  Qed.

  Lemma equiv_cnf_entails_transfer (F1 F2 : SatModel.cnf) (C : SatModel.clause) :
    InprocessingModel.equiv_cnf F1 F2 ->
    SatModel.entails F1 C ->
    SatModel.entails F2 C.
  Proof.
    intros Heq Hent V HV2.
    exact (Hent V (proj2 (Heq V) HV2)).
  Qed.

  Definition sc_update_gates (sc : IncScratchData) (gt g1 g2 g3 : list Z) : IncScratchData :=
    {| is_rephase_count := sc.(is_rephase_count);
       is_walk_rng      := sc.(is_walk_rng);
       is_next_rephase  := sc.(is_next_rephase);
       p_lmark := sc.(p_lmark); l_lmark := sc.(l_lmark);
       p_work  := sc.(p_work);  l_work  := sc.(l_work);
       p_dom   := sc.(p_dom);   l_dom   := sc.(l_dom);
       p_bphs  := sc.(p_bphs);  l_bphs  := sc.(l_bphs);
       p_gt    := sc.(p_gt);    l_gt    := gt;
       p_g1    := sc.(p_g1);    l_g1    := g1;
       p_g2    := sc.(p_g2);    l_g2    := g2;
       p_g3    := sc.(p_g3);    l_g3    := g3 |}.

  Lemma sc_update_gates_wf (N : Z) (sc : IncScratchData) (gt g1 g2 g3 : list Z) :
    IncScratchWF N sc ->
    Z.of_nat (length gt) = N + 1 ->
    Z.of_nat (length g1) = N + 1 ->
    Z.of_nat (length g2) = N + 1 ->
    Z.of_nat (length g3) = N + 1 ->
    List.Forall int_bound gt ->
    List.Forall int_bound g1 ->
    List.Forall int_bound g2 ->
    List.Forall int_bound g3 ->
    IncScratchWF N (sc_update_gates sc gt g1 g2 g3).
  Proof.
    intros Hwf Hl0 Hl1 Hl2 Hl3 Hi0 Hi1 Hi2 Hi3.
    destruct Hwf; constructor; simpl; assumption.
  Qed.

  Lemma active_rebuild_watches_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (sc' : IncScratchData) (db_f : DbData) (w_f : WatchData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) = 0 ->
    let N   := idt.(id_kd).(kd_core).(kc_max_var) in
    let kd0 := idt.(id_kd) in
    DbWF N (elim_of_core kd0.(kd_core)) db_f ->
    DbClausePerm kd0.(kd_db) db_f ->
    active_irred_clauses db_f = active_irred_clauses kd0.(kd_db) ->
    (forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) ->
       clause_of_db db_f j = clause_of_db kd0.(kd_db) j) ->
    WatchWF N kd0.(kd_db).(kdb_num_clauses) w_f ->
    IncScratchWF N sc' ->
    let kd_fin := {| kd_core  := kd0.(kd_core);
                     kd_heur  := kd0.(kd_heur);
                     kd_db    := db_f;
                     kd_watch := w_f;
                     kd_occ   := kd0.(kd_occ);
                     kd_ext   := kd0.(kd_ext) |} in
    IncActiveInv F_Added C_pending CB_pending (idt_update_kd_sc idt sc' kd_fin).
  Proof.
    intros Hact Hpu0 Hnu0 Hlvl0 N kd0 Hdb_f Hperm_f Hirr_f Hcl_f Hwwf_f Hsc' kd_fin.
    pose proof (iai_kernel _ _ _ _ Hact) as Hinv0.
    pose proof (kinv_core _ _ Hinv0) as Hcwf0.
    pose proof (kinv_occ  _ _ Hinv0) as Howf0.
    destruct Hperm_f as (Hnc_f & Hcc_f & _ & Hlc_f & _ & _ & _ & Hg_f & _).
    assert (HF_fin : F_irred_of kd_fin = F_irred_of kd0)
      by (unfold F_irred_of; simpl; rewrite Hirr_f; reflexivity).
    assert (Hinv_fin : KernelInv (F_kernel_active idt) kd_fin).
    { rewrite -Hnc_f in Hcwf0, Hwwf_f; rewrite -Hcc_f -Hlc_f in Howf0.
      constructor; simpl;
        [exact Hcwf0 | exact (kinv_heur _ _ Hinv0) | exact Hdb_f |
         exact Hwwf_f | exact Howf0 | exact (kinv_ext _ _ Hinv0) |].
      constructor; simpl; [exact (ksi_unsat _ _ (kinv_sem _ _ Hinv0))|].
      intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv0) Hnu0) as [Hpre0 [Hent0 _]].
      change (level0_unit_clauses (kd_core kd0) ++ active_irred_clauses db_f) with (F_irred_of kd_fin).
      rewrite HF_fin; refine (conj Hpre0 (conj _ (reason_inv_level0 kd_fin Hcwf0 Hlvl0))).
      intros j Hj Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj; rewrite (Hcl_f j Hj); exact (Hent0 j Hj Hgj). }
    destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hp2 _]].
    exact (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending idt sc' kd_fin
             Hact Hpu0 Hnu0 Hinv_fin eq_refl Hnu0 Hlvl0 (Hp2 Hpu0 Hnu0) eq_refl Hsc'
             (fun V => ltac:(rewrite HF_fin; tauto))).
  Qed.

  Lemma neg_decisions_up_to_bump_assign (num_clauses : Z) (c0 : CoreData) (dlit : Z) :
    CoreWF num_clauses c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) dlit ->
    elim_of_core c0 (SatModel.lit_var dlit) = false ->
    assign_of_core c0 dlit = 0 ->
    let c' := core_assign_lit (core_bump_level c0) dlit (-1) in
    c'.(kc_level) = c0.(kc_level) + 1 /\
    neg_decisions_up_to c' (c0.(kc_level) + 1) =
      neg_decisions_up_to c0 c0.(kc_level) ++ [-dlit].
  Proof.
    intros Hcwf Hvlit Hel0 Ha0 c'.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlv.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Hts.
    pose proof (cwf_unassigned_room _ _ _ Hcwf Hvlit Hel0 Ha0) as Hroom.
    pose proof (cwf_len_trail   _ _ Hcwf) as Hltr.
    pose proof (cwf_len_control _ _ Hcwf) as Hlct.
    split; [reflexivity|].
    unfold neg_decisions_up_to.
    replace (Z.to_nat (c0.(kc_level) + 1)) with (S (Z.to_nat c0.(kc_level))) by lia.
    rewrite seq_S List.map_app; f_equal.
    - apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
      destruct (cwf_control_levels _ _ Hcwf (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
      unfold control_of_core, c', core_assign_lit, core_bump_level in *; simpl in *.
      rewrite (z_nth_insert_ne c0.(l_control)); [|lia..].
      rewrite (z_nth_insert_ne c0.(l_trail)); [reflexivity | lia..].
    - cbn [List.map]. f_equal. f_equal.
      replace (Z.of_nat (1 + Z.to_nat c0.(kc_level))) with (c0.(kc_level) + 1) by lia.
      unfold control_of_core, c', core_assign_lit, core_bump_level; simpl.
      rewrite (z_nth_insert_eq c0.(l_control)); [|lia].
      rewrite (z_nth_insert_eq c0.(l_trail)); [reflexivity | lia].
  Qed.

  Lemma sweep_conflict_entails_neg_decs
      (F_orig : SatModel.cnf) (kd : KernelData) (cid uip_lit : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
    List.Forall (fun l => assign_of_core kd.(kd_core) l = -1)
                (clause_of_db kd.(kd_db) cid) ->
    In uip_lit (neg_decisions_up_to kd.(kd_core) kd.(kd_core).(kc_level)) ->
    SatModel.entails (F_irred_of kd)
      (neg_decisions_up_to kd.(kd_core) kd.(kd_core).(kc_level)).
  Proof.
    intros Hinv Hnu Hcid Hg0 Hall Huip_in.
    set (c  := kd.(kd_core)) in *.
    set (db := kd.(kd_db)) in *.
    pose proof (kinv_core _ _ Hinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_db   _ _ Hinv) as Hdbwf; fold c db in Hdbwf.
    destruct (ksi_active _ _ (kinv_sem _ _ Hinv) Hnu) as [_ [Hdb_ent _]].
    destruct (dbwf_active _ _ _ Hdbwf cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
    assert (Hall_ext : List.Forall
      (fun q => CdclModel.valid_lit_n c.(kc_max_var) q /\
                assign_of_core c q = -1 /\
                vlevel_of_core c (SatModel.lit_var q) <= c.(kc_level))
      (clause_of_db db cid)).
    { apply List.Forall_forall; intros q Hq.
      rewrite !List.Forall_forall in Hcl_v Hall.
      pose proof (proj1 (Hcl_v q Hq)) as Hvq.
      pose proof (Hall q Hq) as Haq.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
      assert (Hq_vnz : assign_of_core c (SatModel.lit_var q) <> 0).
      { destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
        unfold SatModel.lit_var; destruct Hvq as [Hnz _].
        destruct (Z_lt_ge_dec 0 q);
          [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
      destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_q Hq_vnz) as [_ [Hvt_q Htr_q]].
      destruct (cwf_trail_entries _ _ Hcwf _ Hvt_q) as [liq [Hliq [_ [_ [_ [_ Hlv_q]]]]]].
      rewrite Htr_q in Hliq; inversion Hliq; subst liq.
      assert (Hv_eq : SatModel.lit_var (if assign_of_core c (SatModel.lit_var q) =? 1
                                        then SatModel.lit_var q else - SatModel.lit_var q) =
                      SatModel.lit_var q)
        by (destruct (assign_of_core c (SatModel.lit_var q) =? 1); unfold SatModel.lit_var; lia).
      rewrite Hv_eq in Hlv_q.
      exact (conj Hvq (conj Haq (proj2 Hlv_q))). }
    assert (Hent_cons : SatModel.entails (F_irred_of kd) (uip_lit :: clause_of_db db cid)).
    { apply (CdclModel.clause_incl_entails (F_irred_of kd) (clause_of_db db cid));
        [intros x Hx; right; exact Hx | exact (Hdb_ent cid Hcid Hg0)]. }
    pose proof (falsified_clause_neg_decisions_entail F_orig kd uip_lit _ Hinv Hnu Hall_ext Hent_cons)
      as Hent_uip.
    apply (CdclModel.clause_incl_entails (F_irred_of kd)
             (uip_lit :: neg_decisions_up_to c c.(kc_level))); [|exact Hent_uip].
    intros x [<- | Hx]; [exact Huip_in | exact Hx].
  Qed.

  Lemma sweep_prop_true_entails_binary
      (F_orig : SatModel.cnf) (kd : KernelData) (dlit1 targ : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    neg_decisions_up_to kd.(kd_core) kd.(kd_core).(kc_level) = [-dlit1] ->
    CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) targ ->
    assign_of_core kd.(kd_core) targ = 1 ->
    SatModel.entails (F_irred_of kd) [-dlit1; targ].
  Proof.
    intros Hinv Hnu Hneg_eq Hvtarg Hatarg.
    set (c := kd.(kd_core)) in *.
    pose proof (kinv_core _ _ Hinv) as Hcwf; fold c in Hcwf.
    pose proof (CdclModel.valid_lit_n_neg _ _ Hvtarg) as Hvnt.
    destruct (cwf_vals_sym _ _ Hcwf targ Hvtarg) as [_ Hsy].
    assert (Hant : assign_of_core c (-targ) = -1) by lia.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvnt) as Hvar_nt.
    assert (Hnt_vnz : assign_of_core c (SatModel.lit_var (-targ)) <> 0).
    { unfold SatModel.lit_var; destruct Hvtarg as [Hnz _].
      replace (Z.abs (-targ)) with (Z.abs targ) by lia.
      destruct (Z_lt_ge_dec 0 targ);
        [replace (Z.abs targ) with targ by lia; lia | replace (Z.abs targ) with (-targ) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_nt Hnt_vnz) as [_ [Hvt_nt Htr_nt]].
    destruct (cwf_trail_entries _ _ Hcwf _ Hvt_nt) as [liq [Hliq [_ [_ [_ [_ Hlv_nt]]]]]].
    rewrite Htr_nt in Hliq; inversion Hliq; subst liq.
    assert (Hv_eq : SatModel.lit_var (if assign_of_core c (SatModel.lit_var (-targ)) =? 1
                                      then SatModel.lit_var (-targ) else - SatModel.lit_var (-targ)) =
                    SatModel.lit_var (-targ))
      by (destruct (assign_of_core c (SatModel.lit_var (-targ)) =? 1); unfold SatModel.lit_var; lia).
    rewrite Hv_eq in Hlv_nt.
    assert (Hall_nt : List.Forall
      (fun q => CdclModel.valid_lit_n c.(kc_max_var) q /\
                assign_of_core c q = -1 /\
                vlevel_of_core c (SatModel.lit_var q) <= c.(kc_level)) [-targ])
      by (constructor; [exact (conj Hvnt (conj Hant (proj2 Hlv_nt))) | constructor]).
    assert (Htaut : SatModel.entails (F_irred_of kd) [targ; -targ]).
    { intros V _. unfold SatModel.sat_clause; apply List.Exists_exists.
      destruct (SatModel.eval_lit V targ) eqn:Hev.
      - exists targ; exact (conj (or_introl eq_refl) Hev).
      - exists (-targ); split; [right; left; reflexivity|].
        destruct Hvtarg as [Hnz _].
        pose proof (SatModel.eval_lit_neg V targ Hnz) as Hn; unfold SatModel.lit_neg in Hn.
        rewrite Hev in Hn; exact Hn. }
    pose proof (falsified_clause_neg_decisions_entail F_orig kd targ [-targ] Hinv Hnu Hall_nt Htaut)
      as Hent0.
    fold c in Hent0; rewrite Hneg_eq in Hent0.
    apply (CdclModel.clause_incl_entails (F_irred_of kd) [targ; -dlit1]); [|exact Hent0].
    intros x [<- | [<- | []]]; simpl; auto.
  Qed.

End PureEquivLemmas.

(* ========================================================================== *)
(** ** 2. Local ANF Steppers & Strengthened Sub-Method Specs                  *)
(* ========================================================================== *)

Section AdvEquivSteppersAndHelpers.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `int x = this->fnm <op> y;` *)
  Lemma wp_decl_int_op_field_var_inc (ρ : region)
      (x : ident) (fnm : PrimString.string) (y : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred)
      (this py : ptr) (qf qs qy : Qp) (zf zy res : Z) :
    x <> y ->
    _this ρ = this ->
    _local ρ y = py ->
    int_bound zf -> int_bound zy -> int_bound res ->
    match op with
    | Badd => res = zf + zy
    | Bsub => res = zf - zy
    | Bmul => res = zf * zy
    | Bdiv => zy <> 0 /\ res = Z.quot zf zy
    | _    => False
    end ->
    this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR inc_cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
       this |-> structR inc_cls qs$m -*
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id fnm) false Tint))
              (Ecast Cl2r (Evar y Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne Hth Hly Hzf Hzy Hr Hop.
    iIntros "(Hf & Hst & Hy & Hnext)".
    iApply (wp_block_decl_int_r inc_tu ρ x _ ss K res
              (this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR inc_cls qs$m **
               py |-> primR Tint qy$m (Vint zy))
              with "[$Hf $Hst $Hy Hnext]");
      [destruct op; try contradiction; reflexivity | |
       iIntros (addr) "(Hf & Hst & Hy) Ha"; iApply ("Hnext" with "Hf Hst Hy Ha")].
    intros addr Kop.
    apply (wp_op_bin_int inc_tu (Rbind x addr ρ) op _ _ zf zy res _);
      [reflexivity | reflexivity | exact Hzf | exact Hzy | exact Hr | exact Hop | |].
    - intros K1. iIntros "[(Hf & Hst & Hy) HK1]".
      iApply (wp_op_field_int _ _ inc_cls fnm false with "[$Hf $Hst Hy HK1]"); [exact Hth|].
      iIntros "Hf Hst". iApply ("HK1" with "[%] [$Hf $Hst $Hy]"); exact (ft_nop_id inc_tu).
    - intros K2. iIntros "[(Hf & Hst & Hy) HK2]".
      iApply (wp_op_local_int with "[$Hy Hf Hst HK2]");
        [exact (local_Rbind_ne ρ x y addr py Hne Hly) |].
      iIntros "Hy". iApply ("HK2" with "[%] [$Hf $Hst $Hy]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `x = y <op> c;` *)
  Lemma wp_stmt_set_local_var_const_inc (ρ : region)
      (x y : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (old_z zy c res : Z) :
    _local ρ x = px ->
    _local ρ y = py ->
    int_bound zy -> int_bound c -> int_bound res ->
    match op with
    | Badd => res = zy + c
    | Bsub => res = zy - c
    | Bmul => res = zy * c
    | Bdiv => c <> 0 /\ res = Z.quot zy c
    | _    => False
    end ->
    px |-> primR Tint 1$m (Vint old_z) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint res) -*
     py |-> primR Tint qy$m (Vint zy) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop op (Ecast Cl2r (Evar y Tint)) (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hly Hzy Hc Hr Hop.
    iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z res
              (py |-> primR Tint qy$m (Vint zy))
              with "[$Hx $Hy Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr.
    apply (wp_op_bin_int inc_tu ρ op _ _ zy c res _);
      [reflexivity | reflexivity | exact Hzy | exact Hc | exact Hr | exact Hop | |
       intros K2; apply wp_op_int_ft; exact Hc].
    intros K1. iIntros "[[Hx Hy] HK1]".
    iApply (wp_op_local_int with "[$Hy Hx HK1]"); [exact Hly|].
    iIntros "Hy". iApply ("HK1" with "[%] [$Hx $Hy]"); exact (ft_nop_id inc_tu).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 2.1 Strengthened `assign_root_unit` Spec (`adv_eq_wp_assign_root_unit`) *)
  (* ------------------------------------------------------------------------ *)

  Lemma adv_eq_level0_vlevel_zero (n : Z) (c : CoreData) (q : Z) :
    CoreWF n c ->
    c.(kc_level) = 0 ->
    CdclModel.valid_lit_n c.(kc_max_var) q ->
    assign_of_core c q = -1 ->
    vlevel_of_core c (SatModel.lit_var q) = 0.
  Proof.
    intros Hcwf Hl0 Hvq Haq.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
    assert (Hqv_nz : assign_of_core c (SatModel.lit_var q) <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
      unfold SatModel.lit_var; destruct Hvq as [Hnz _].
      destruct (Z_lt_ge_dec 0 q);
        [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_q Hqv_nz) as [_ [Hvt_q Htr_q]].
    destruct (cwf_trail_entries _ _ Hcwf (vtrail_of_core c (SatModel.lit_var q)) Hvt_q)
      as [l' [Hl' [_ [_ [_ [_ Hlv']]]]]].
    rewrite Htr_q in Hl'; injection Hl' as Hl'_eq.
    assert (Hvar_eq : SatModel.lit_var l' = SatModel.lit_var q).
    { rewrite <- Hl'_eq; unfold SatModel.lit_var at 1.
      destruct (Z.eqb (assign_of_core c (SatModel.lit_var q)) 1);
        unfold SatModel.lit_var in *; lia. }
    rewrite Hvar_eq Hl0 in Hlv'; lia.
  Qed.

  Lemma adv_eq_wp_assign_root_unit (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    idt.(id_kd).(kd_core).(kc_level) = 0 ->
    CdclModel.valid_lit_n idt.(id_kd).(kd_core).(kc_max_var) lit ->
    elim_of_core idt.(id_kd).(kd_core) (SatModel.lit_var lit) = false ->
    (idt.(id_ctrl).(ic_perm_unsat) = false ->
     idt.(id_kd).(kd_core).(kc_unsat) = false ->
     SatModel.entails (F_irred_of idt.(id_kd)) [lit]) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (idt' : IncData),
       [| adv_eq_pass_post idt idt' /\
          idt'.(id_kd).(kd_core).(kc_level) = 0 /\
          idt'.(id_ctrl).(ic_assump_level) = 0 /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_db)   = idt.(id_kd).(kd_db) /\
          idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
          (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                         elim_of_core idt.(id_kd).(kd_core) v) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_assign_root_unit [this; lit_p] Q.
  Proof.
    intros Hlvl0 Hvlit Hel0 Hent.
    unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR.
    iIntros "([(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)) %Hact] & Hlit & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b.
    assert (Hal0 : idt.(id_ctrl).(ic_assump_level) = 0) by lia.
    iApply (wp_inc_assign_root_unit_raw this idt.(id_ctrl).(ic_kp) lit_p 1 1 1 ql
              idt.(id_ctrl).(ic_perm_unsat) idt.(id_kd).(kd_db).(kdb_num_clauses)
              lit idt.(id_kd).(kd_core) Q
              Hcwf0 Hlvl0 Hvlit Hel0
              with "[$Hst $Hk $Hpu $Hkst $Hcore $Hlit Hvc Hac Hal Horig Hprot Hqry Hscr Hheur Hdb Hwatch Hocc Hext HQ]").
    iIntros (rp pu' c' (Hcwf' & Hmv' & Hlvl' & Hev' & Hel' & Hpu_ku & Hku_f & Hku_t))
      "Hst Hk Hpu Hkst Hcore Hlit Hrp".
    set (ic' := {| ic_kp := idt.(id_ctrl).(ic_kp);
                   ic_var_cap := idt.(id_ctrl).(ic_var_cap);
                   ic_perm_unsat := pu';
                   ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
                   ic_assump_level := idt.(id_ctrl).(ic_assump_level) |}).
    set (kd' := {| kd_core := c'; kd_heur := idt.(id_kd).(kd_heur);
                   kd_db := idt.(id_kd).(kd_db); kd_watch := idt.(id_kd).(kd_watch);
                   kd_occ := idt.(id_kd).(kd_occ); kd_ext := idt.(id_kd).(kd_ext) |}).
    set (idt' := {| id_ctrl := ic'; id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                    id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := kd' |}).
    assert (Hmk_unsat :
              pu' = true ->
              c'.(kc_unsat) = true ->
              SatModel.unsatisfiable F_Added ->
              IncActiveInv F_Added C_pending CB_pending idt').
    { intros Hpu'_t Hcu_t Huns_add.
      subst pu'.
      assert (Hkinv' : KernelInv [[]] kd').
      { constructor; simpl;
          [exact Hcwf' | rewrite Hmv'; exact (kinv_heur _ _ Hkinv0) |
           rewrite Hmv'; exact (DbWF_ext_elim _ _ _ _ (fun v => eq_sym (Hel' v)) (kinv_db _ _ Hkinv0)) |
           rewrite Hmv'; exact (kinv_watch _ _ Hkinv0) |
           rewrite Hmv'; exact (kinv_occ _ _ Hkinv0) |
           rewrite Hmv'; exact (kinv_ext _ _ Hkinv0) |
           constructor; simpl; [intros _; exact unsat_singleton_nil | rewrite Hcu_t; discriminate]]. }
      refine (Build_IncActiveInv F_Added C_pending CB_pending idt'
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _); simpl.
      - exact Hkinv'.
      - intros _; exact Hcu_t.
      - exact (iai_synced _ _ _ _ Hact).
      - rewrite Hlvl' Hal0; lia.
      - constructor; simpl.
        + exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)).
        + pose proof (icwf_al_bnd _ _ (iai_ctrl _ _ _ _ Hact)); rewrite Hmv'; lia.
      - rewrite Hmv'; exact (iai_orig _ _ _ _ Hact).
      - rewrite Hmv'; exact (iai_prot _ _ _ _ Hact).
      - rewrite Hmv'; exact (iai_query _ _ _ _ Hact).
      - rewrite Hmv'; exact (iai_scratch _ _ _ _ Hact).
      - split; [intros _; exact Huns_add | intros Hb; discriminate Hb].
      - exact (iai_abuf_sem _ _ _ _ Hact).
      - exact (iai_cbld_sem _ _ _ _ Hact).
      - rewrite Hmv'.
        destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
        exact (conj Hp1 (conj (fun Hb => ltac:(discriminate Hb)) (conj Hp3 (conj Hp4 Hp5)))).
      - intros d Hd; rewrite Hal0 in Hd; lia.
      - intros Hgt; rewrite Hlvl' Hal0 in Hgt; lia.
      - intros Hb; discriminate Hb.
      - intros Hb; discriminate Hb. }
    assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
    { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu0_b.
      - pose proof (iai_perm_sync _ _ _ _ Hact Hpu0_b) as Hku0_t.
        destruct (Hpu_ku eq_refl) as [Hpu'_t Hc_eq].
        apply (Hmk_unsat Hpu'_t); [rewrite Hc_eq; exact Hku0_t |].
        exact (proj1 (iai_added_sem _ _ _ _ Hact) Hpu0_b).
      - destruct (idt.(id_kd).(kd_core).(kc_unsat)) eqn:Hku0_b.
        + destruct (Hku_f eq_refl eq_refl) as [Hpu'_t Hc_eq].
          pose proof (ksi_unsat _ _ (kinv_sem _ _ Hkinv0) Hku0_b) as Huns_act.
          unfold F_kernel_active in Huns_act; rewrite Hpu0_b in Huns_act.
          pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0_b) as Heq_add.
          apply (Hmk_unsat Hpu'_t); [rewrite Hc_eq; exact Hku0_b |].
          intros [V HV]; apply Huns_act; exists V; exact (proj1 (Heq_add V) HV).
        + pose proof (Hent eq_refl eq_refl) as Hent_lit.
          destruct (c'.(kc_unsat)) eqn:Hcu'_b.
          * destruct (Hku_t eq_refl eq_refl) as [[Hal_m1 [Hpu'_t Hc_eq]] | [[_ [_ Hc_eq]] | [_ [_ Hc_eq]]]];
              [|rewrite Hc_eq in Hcu'_b; congruence | rewrite Hc_eq in Hcu'_b; simpl in Hcu'_b; congruence].
            pose proof (level0_falsified_entails_neg _ idt.(id_kd) lit Hkinv0 Hku0_b Hvlit Hal_m1
                          (adv_eq_level0_vlevel_zero _ _ lit Hcwf0 Hlvl0 Hvlit Hal_m1)) as Hent_nlit.
            destruct (ksi_active _ _ (kinv_sem _ _ Hkinv0) Hku0_b) as [Hpre0 _].
            assert (Huns_irred : SatModel.unsatisfiable (F_irred_of idt.(id_kd))).
            { intros [V HV].
              pose proof (Hent_lit V HV) as Hl1; inversion Hl1 as [? ? He1 | ? ? Hnil]; subst; [|inversion Hnil].
              pose proof (Hent_nlit V HV) as Hl2; inversion Hl2 as [? ? He2 | ? ? Hnil2]; subst; [|inversion Hnil2].
              destruct Hvlit as [Hnz _]; pose proof (SatModel.eval_lit_neg V lit Hnz) as Hn;
                unfold SatModel.lit_neg in Hn; rewrite He1 in Hn; simpl in Hn; congruence. }
            pose proof (InprocessingModel.pre_inproc_unsat_final _ _ _ Hpre0 Huns_irred) as Huns_act.
            unfold F_kernel_active in Huns_act; rewrite Hpu0_b in Huns_act.
            pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0_b) as Heq_add.
            apply (Hmk_unsat Hpu'_t eq_refl).
            intros [V HV]; apply Huns_act; exists V; exact (proj1 (Heq_add V) HV).
          * assert (Hcases_full : pu' = false /\
              ((assign_of_core idt.(id_kd).(kd_core) lit = 1 /\ c' = idt.(id_kd).(kd_core)) \/
               (assign_of_core idt.(id_kd).(kd_core) lit = 0 /\ c' = core_assign_lit idt.(id_kd).(kd_core) lit (-1)))).
            { destruct (Hku_t eq_refl eq_refl) as [[_ [_ Hc_eq]] | [[Ha1 [Hpu' Hc_eq]] | [Ha0 [Hpu' Hc_eq]]]].
              - rewrite Hc_eq in Hcu'_b; discriminate.
              - exact (conj Hpu' (or_introl (conj Ha1 Hc_eq))).
              - exact (conj Hpu' (or_intror (conj Ha0 Hc_eq))). }
            destruct Hcases_full as [-> Hcases].
            assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd')).
            { destruct Hcases as [[_ ->] | [Ha0 ->]].
              - apply InprocessingModel.equiv_cnf_refl.
              - pose proof (kernel_uip_assign_preserves_inv (F_kernel_active idt) idt.(id_kd) lit (-1)
                              Hkinv0 Hku0_b Hvlit Hel0 Ha0
                              ltac:(rewrite Hlvl0; exact Hent_lit) (or_introl eq_refl)) as [Hkinv_u _].
                unfold F_irred_of, level0_unit_clauses; simpl.
                assert (Hl0_u : level0_trail_lits (core_assign_lit idt.(id_kd).(kd_core) lit (-1)) =
                                level0_trail_lits idt.(id_kd).(kd_core) ++ [lit]).
                { pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Hel0 Ha0).
                  pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_len_trail _ _ Hcwf0).
                  pose proof (cwf_len_vlevel _ _ Hcwf0); pose proof (CdclModel.valid_lit_n_var _ _ Hvlit).
                  unfold level0_trail_lits, trail_list; simpl.
                  replace (Z.to_nat (kc_trail_sz (kd_core (id_kd idt)) + 1))
                    with (S (Z.to_nat (kc_trail_sz (kd_core (id_kd idt))))) by lia.
                  rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz (kd_core (id_kd idt))) := lit]> (l_trail (kd_core (id_kd idt))))
                             (Z.to_nat (kc_trail_sz (kd_core (id_kd idt)))) lit);
                    [|apply list_lookup_insert_eq; lia].
                  rewrite take_insert_ge_Z; [|lia].
                  rewrite filter_app; cbn [List.filter].
                  unfold vlevel_of_core at 2; simpl.
                  replace ((1 <=? SatModel.lit_var lit) && (SatModel.lit_var lit <=? kc_max_var (kd_core (id_kd idt)))) with true by lia.
                  change (Z.abs lit) with (SatModel.lit_var lit).
                  rewrite z_nth_insert_eq; [|lia].
                  rewrite Hlvl0 Z.eqb_refl; f_equal.
                  apply filter_ext_in; intros x Hx.
                  apply In_iff_lookup in Hx as [ii Hii]; apply lookup_take_Some in Hii as [Hlk_x Hlt_x].
                  destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat ii) ltac:(lia)) as [lx [Hlx [Hvlx [_ [Halx _]]]]].
                  rewrite Nat2Z.id Hlk_x in Hlx; inversion Hlx; subst lx.
                  assert (Hvne : SatModel.lit_var x <> SatModel.lit_var lit).
                  { intros Heq; destruct (cwf_vals_sym _ _ Hcwf0 x Hvlx); destruct (cwf_vals_sym _ _ Hcwf0 lit Hvlit).
                    unfold SatModel.lit_var in Heq; destruct Hvlx; destruct Hvlit.
                    assert (Hpm : x = lit \/ x = -lit) by lia; destruct Hpm as [-> | ->]; lia. }
                  pose proof (CdclModel.valid_lit_n_var _ _ Hvlx).
                  unfold vlevel_of_core; simpl.
                  replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? kc_max_var (kd_core (id_kd idt)))) with true by lia.
                  rewrite z_nth_insert_ne; [reflexivity | unfold SatModel.lit_var in *; lia..]. }
                rewrite Hl0_u List.map_app; intros V; unfold SatModel.sat_cnf; rewrite !Forall_app.
                split; [intros [Hu Hirr]; pose proof (Hent_lit V (proj2 (Forall_app _ _ _) (conj Hu Hirr))) as Hsl;
                        split; [split; [exact Hu | constructor; [exact Hsl | constructor]] | exact Hirr] |
                        intros [[Hu _] Hirr]; exact (conj Hu Hirr)]. }
            assert (Hkinv' : KernelInv (F_kernel_active idt) kd').
            { destruct Hcases as [[_ ->] | [Ha0 ->]].
              - assert (Hkd_eta : kd' = idt.(id_kd)) by (unfold kd'; destruct (id_kd idt); reflexivity).
                rewrite Hkd_eta; exact Hkinv0.
              - exact (proj1 (kernel_uip_assign_preserves_inv (F_kernel_active idt) idt.(id_kd) lit (-1)
                                Hkinv0 Hku0_b Hvlit Hel0 Ha0 ltac:(rewrite Hlvl0; exact Hent_lit) (or_introl eq_refl))). }
            destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hp2 _]].
            pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                          idt idt.(id_scratch) kd' Hact Hpu0_b Hku0_b Hkinv' Hmv' Hcu'_b Hlvl'
                          (fun v Hv Hpv => eq_trans (Hel' v) (Hp2 Hpu0_b Hku0_b v Hv Hpv))
                          eq_refl (iai_scratch _ _ _ _ Hact) Hequiv) as Hact_eq.
            unfold idt_update_kd_sc in Hact_eq; simpl in Hact_eq.
            unfold idt', ic'; rewrite Hal0; exact Hact_eq. }
    assert (Hpost : adv_eq_pass_post idt idt').
    { unfold adv_eq_pass_post; simpl.
      refine (conj Hmv' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj eq_refl (conj _ _))))))))))))).
      - intros Hpu0; destruct (Hpu_ku Hpu0) as [Hpu' Hc_eq]; rewrite Hc_eq;
          exact (conj Hpu' (iai_perm_sync _ _ _ _ Hact Hpu0)).
      - intros Hcu'_f.
        assert (Hpu'_f : pu' = false).
        { destruct pu' eqn:Hpu'_b; [|reflexivity].
          pose proof (iai_perm_sync _ _ _ _ Hact' eq_refl) as Hbad; simpl in Hbad; congruence. }
        exact (conj Hpu'_f (conj Hlvl' Hal0)). }
    iApply ("HQ" $! rp idt'
              with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext] Hlit Hrp").
    - exact (conj Hpost (conj Hlvl' (conj Hal0 (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Hel'))))))))).
    - unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact'.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 2.2 Strengthened `subst_equiv` Spec (`adv_eq_wp_subst_equiv`)       *)
  (* ------------------------------------------------------------------------ *)

  Lemma adv_eq_wp_subst_equiv (this v_p repr_p : ptr) (qv qr : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (v repr_lit : Z) (Q : ptr -> epred) :
    let N  := idt.(id_kd).(kd_core).(kc_max_var) in
    let c0 := idt.(id_kd).(kd_core) in
    let e0 := idt.(id_kd).(kd_ext) in
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    c0.(kc_unsat) = false ->
    c0.(kc_level) = 0 ->
    1 <= v <= N ->
    elim_of_core c0 v = false ->
    assign_of_core c0 v = 0 ->
    prot_fn_of N idt.(id_prot) v = false ->
    CdclModel.valid_lit_n N repr_lit ->
    SatModel.lit_var repr_lit <> v ->
    elim_of_core c0 (SatModel.lit_var repr_lit) = false ->
    e0.(ke_num_ext) + 2 <= e0.(ke_ext_cap) ->
    e0.(ke_num_ext_lits) + 4 <= e0.(ke_ext_lits_cap) ->
    SatModel.entails (F_irred_of idt.(id_kd)) [v; -repr_lit] ->
    SatModel.entails (F_irred_of idt.(id_kd)) [-v; repr_lit] ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    v_p    |-> primR Tint qv$m (Vint v) **
    repr_p |-> primR Tint qr$m (Vint repr_lit) **
    (Forall (rp : ptr) (idt' : IncData),
       [| adv_eq_pass_post idt idt' /\
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_kd).(kd_core).(kc_unsat)   = false /\
          idt'.(id_kd).(kd_core).(kc_level)   = 0 /\
          (forall u : Z, elim_of_core idt'.(id_kd).(kd_core) u =
             if Z.eqb u v then true else elim_of_core c0 u) /\
          (forall q : Z, assign_of_core idt'.(id_kd).(kd_core) q = assign_of_core c0 q) /\
          F_irred_of idt'.(id_kd) =
            InprocessingModel.subst_cnf v repr_lit (F_irred_of idt.(id_kd)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       v_p    |-> primR Tint qv$m (Vint v) -*
       repr_p |-> primR Tint qr$m (Vint repr_lit) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_subst_equiv [this; v_p; repr_p] Q.
  Proof.
    intros N c0 e0 Hpu0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hprot_v Hv_repr Hvar_ne Hel_repr
           Hecap Helcap Hent1 Hent2.
    set (kp  := idt.(id_ctrl).(ic_kp)).
    set (ip0 := idt.(id_prot)).
    set (h0  := idt.(id_kd).(kd_heur)).
    set (db0 := idt.(id_kd).(kd_db)).
    set (NC  := db0.(kdb_num_clauses)).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_se := Qp) end.
    unfold m_inc_subst_equiv.
    apply wp_method_block2 with (ak1 := AKInt v) (ak2 := AKInt repr_lit); [reflexivity|].
    iIntros "(#Hmod & ([Hraw0 %Hact] & Hv & Hrepr & HQ))".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (iai_prot   _ _ _ _ Hact) as Hpwf0; fold N ip0 in Hpwf0.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b0.
    assert (Hal0 : idt.(id_ctrl).(ic_assump_level) = 0) by (unfold c0 in Hlvl0; lia).
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold c0 db0 NC in Hcwf0.
    pose proof (kinv_heur _ _ Hkinv0) as Hhwf0; fold c0 h0 N in Hhwf0.
    pose proof (kinv_db   _ _ Hkinv0) as Hdb0;  fold c0 db0 N in Hdb0.
    pose proof (kinv_ext  _ _ Hkinv0) as Hewf0; fold c0 e0 N in Hewf0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_elim_bnd  _ _ Hcwf0) as Helim0_b.
    pose proof (cwf_len_velim _ _ Hcwf0) as Hlvel0; fold N in Hlvel0.
    pose proof (hwf_len_learnt _ _ Hhwf0) as Hllb0.
    pose proof (hwf_ib_learnt  _ _ Hhwf0) as Hib_lb0.
    pose proof (dbwf_cnt_bnd   _ _ _ Hdb0) as Hnc_b; fold NC in Hnc_b.
    pose proof (dbwf_ccap_bnd  _ _ _ Hdb0) as Hcc_b.
    pose proof (ewf_cnt_bnd    _ _ Hewf0) as Hne_b.
    pose proof (ewf_ecap_bnd   _ _ Hewf0) as Hec_b.
    pose proof (ipwf_ecap_bnd  _ _ Hpwf0) as Heec_b.
    pose proof (ipwf_len_ext_ent _ _ Hpwf0) as Hlee0.
    assert (Hvv : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
    pose proof (CdclModel.valid_lit_n_neg N v Hvv) as Hvnv.
    pose proof (CdclModel.valid_lit_n_neg N repr_lit Hv_repr) as Hvnrepr.
    set (idx0 := e0.(ke_num_ext)) in *.
    set (idx1 := idx0 + 1) in *.
    assert (Hib_v    : int_bound v)           by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_nv   : int_bound (-v))        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_r    : int_bound repr_lit)    by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_nr   : int_bound (-repr_lit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_idx0 : int_bound idx0)        by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hib_idx1 : int_bound idx1)        by (unfold idx1, int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hib_eec  : int_bound ip0.(ip_ext_ent_cap)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hib_nc   : int_bound NC)          by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    unfold inc_rawR, incCtrlR, incProtR, kernel_rawR, heurR, extR.
    iDestruct "Hraw0" as "(Hst & (Hk & Hctrl_r) & Horig & (Hnp & Hief & Heecap & Hpu & Hpf & Hpp & Hpt & Hpee & Hau & Haf & Hap & Hat & Haee) & Hqry & Hscr & (Hkst & Hcore & (Hconf & Hridx & Hnrest & Hnred & Hninp & Hrrem & Hbump & Hscnt & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Halb) & Hdb & Hwatch & Hocc & (Hne_f & Hext_r)))".
    fold kp ip0 h0 db0 c0 e0.
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (z0_p) "Hz0".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (o1_p) "Ho1".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
    iStep wp_decl_int_neg_var with "Hv";
      [discriminate | reflexivity | exact Hib_v | exact Hib_nv |]; iIntros (nv_p) "Hv Hnv".
    iStep wp_decl_int_neg_var with "Hrepr";
      [discriminate | reflexivity | exact Hib_r | exact Hib_nr |]; iIntros (nr_p) "Hrepr Hnr".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hne_f"; [reflexivity|]; iIntros (i0_p) "Hk Hst Hkst Hne_f Hi0".
    iStep (wp_decl_int_op_var_const inc_tu _ "idx1"%pstring "idx0"%pstring Badd) with "Hi0";
      [discriminate | reflexivity | exact Hib_idx0 | exact int_bound_1 | exact Hib_idx1 | reflexivity |];
      iIntros (i1_p) "Hi0 Hi1".
    iAssert (extR kp 1 e0) with "[Hne_f Hext_r]" as "Hext".
    { unfold extR; iFrame. }
    set (le1 := if idx0 <? ip0.(ip_ext_ent_cap) then <[Z.to_nat idx0 := 1]> ip0.(l_ext_ent) else ip0.(l_ext_ent)).
    set (Rest_se :=
      (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
       incOrigR this 1 idt.(id_orig) **
       incQueryR this 1 idt.(id_query) **
       incScratchR this 1 idt.(id_scratch) **
       watchR kp 1 idt.(id_kd).(kd_watch) **
       occR kp 1 idt.(id_kd).(kd_occ) **
       PostQ_se)%I).
    iAssert Rest_se with "[Hctrl_r Horig Hqry Hscr Hwatch Hocc HQ]" as "Hrest_se".
    { unfold Rest_se; iFrame. }
    match goal with |- _ (wp_block _ ?rho_e0 (_ :: ?ss_e0) ?K_e0) =>
      set (ρ_0 := rho_e0); set (ss_0 := ss_e0); set (K_0 := K_e0)
    end.
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idx0 < ip0.(ip_ext_ent_cap)))
              (i0_p |-> primR Tint 1$m (Vint idx0) **
               this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
               this |-> structR inc_cls 1$m))
      with "Hi0 Heecap Hst";
      [intros ?; apply wp_cmp_local_field; [reflexivity | reflexivity | exact Hib_idx0 | exact Hib_eec | solve_cmp] |].
    assert (Hafter_ee0 :
      denoteModule inc_tu **
      int_arrR 1 ip0.(p_ext_ent) le1 **
      i1_p   |-> primR Tint 1$m (Vint idx1) **
      i0_p   |-> primR Tint 1$m (Vint idx0) **
      nr_p   |-> primR Tint 1$m (Vint (-repr_lit)) **
      nv_p   |-> primR Tint 1$m (Vint (-v)) **
      one_p  |-> primR Tint 1$m (Vint 1) **
      o1_p   |-> primR Tint 1$m (Vint 1) **
      z0_p   |-> primR Tint 1$m (Vint 0) **
      this   |-> structR inc_cls 1$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
      this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
      this ,, _field (Field inc_cls (field_name.Id "num_protected"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_num_protected)) **
      this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool ip0.(ip_irred_entailed)) **
      this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
      this ,, _field (Field inc_cls (field_name.Id "frozen_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_frozen)) **
      this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
      this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
      int_arrR 1 ip0.(p_uvar) ip0.(l_uvar) **
      int_arrR 1 ip0.(p_frozen) ip0.(l_frozen) **
      int_arrR 1 ip0.(p_prot) ip0.(l_prot) **
      int_arrR 1 ip0.(p_tainted) ip0.(l_tainted) **
      kp |-> structR kernel_cls 1$m **
      coreR kp 1 c0 **
      (kp ,, _field (Field kernel_cls (field_name.Id "conflicts"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_conflicts)) **
       kp ,, _field (Field kernel_cls (field_name.Id "restart_idx"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_restart_idx)) **
       kp ,, _field (Field kernel_cls (field_name.Id "next_restart"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_restart)) **
       kp ,, _field (Field kernel_cls (field_name.Id "next_reduce"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_reduce)) **
       kp ,, _field (Field kernel_cls (field_name.Id "next_inprobe"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_inprobe)) **
       kp ,, _field (Field kernel_cls (field_name.Id "restarts_rem"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_restarts_rem)) **
       kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_bump_tick)) **
       kp ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_stamp_counter)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vseen)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vact)) **
       kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_lstamp)) **
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
       int_arrR 1 h0.(p_vseen) h0.(l_vseen) **
       int_arrR 1 h0.(p_vact) h0.(l_vact) **
       int_arrR 1 h0.(p_lstamp) h0.(l_lstamp) **
       int_arrR 1 h0.(p_learnt) h0.(l_learnt)) **
      dbR kp 1 db0 ** extR kp 1 e0 **
      v_p |-> primR Tint qv$m (Vint v) ** repr_p |-> primR Tint qr$m (Vint repr_lit) **
      Rest_se
      |-- wp_block inc_tu ρ_0 ss_0 K_0).
    2: {
      iSplit.
      - iIntros (Hlt0) "(Hi0 & Heecap & Hst)". apply bool_decide_eq_true in Hlt0.
        assert (Hlk0 : ip0.(l_ext_ent) !! Z.to_nat idx0 = Some (z_nth ip0.(l_ext_ent) idx0 0))
          by (apply lookup_lt_z_nth; lia).
        iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpee Haee Hst Hi0 Hone";
          [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk0 |].
        iIntros "Hpee Haee Hst Hi0 Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        assert (Heq1 : <[Z.to_nat idx0 := 1]> ip0.(l_ext_ent) = le1)
          by (unfold le1; replace (idx0 <? ip_ext_ent_cap ip0) with true by lia; reflexivity).
        iEval (rewrite Heq1) in "Haee". iApply Hafter_ee0. iFrame "∗ #".
      - iIntros (Hge0) "(Hi0 & Heecap & Hst)". apply bool_decide_eq_false in Hge0.
        assert (Heq1 : ip0.(l_ext_ent) = le1)
          by (unfold le1; replace (idx0 <? ip_ext_ent_cap ip0) with false by lia; reflexivity).
        iEval (rewrite Heq1) in "Haee". iApply Hafter_ee0. iFrame "∗ #". }
    unfold ρ_0, ss_0, K_0; clear ρ_0 ss_0 K_0.
    iIntros "(#Hmod0 & Haee & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Heecap & Hpee & Hnp & Hief & Hpu & Hpf & Hpp & Hpt & Hau & Haf & Hap & Hat & Hkst & Hcore & (Hconf & Hridx & Hnrest & Hnred & Hninp & Hrrem & Hbump & Hscnt & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Halb) & Hdb & Hext & Hv & Hrepr & Hrest_se)".
    assert (Hlee1 : Z.of_nat (length le1) = ip0.(ip_ext_ent_cap))
      by (unfold le1; destruct (idx0 <? ip_ext_ent_cap ip0); [rewrite length_insert |]; exact Hlee0).
    set (le2 := if idx1 <? ip0.(ip_ext_ent_cap) then <[Z.to_nat idx1 := 1]> le1 else le1).
    match goal with |- _ (wp_block _ ?rho_e1 (_ :: ?ss_e1) ?K_e1) =>
      set (ρ_1 := rho_e1); set (ss_1 := ss_e1); set (K_1 := K_e1)
    end.
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idx1 < ip0.(ip_ext_ent_cap)))
              (i1_p |-> primR Tint 1$m (Vint idx1) **
               this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
               this |-> structR inc_cls 1$m))
      with "Hi1 Heecap Hst";
      [intros ?; apply wp_cmp_local_field; [reflexivity | reflexivity | exact Hib_idx1 | exact Hib_eec | solve_cmp] |].
    assert (Hafter_ee1 :
      denoteModule inc_tu **
      int_arrR 1 ip0.(p_ext_ent) le2 **
      i1_p   |-> primR Tint 1$m (Vint idx1) **
      i0_p   |-> primR Tint 1$m (Vint idx0) **
      nr_p   |-> primR Tint 1$m (Vint (-repr_lit)) **
      nv_p   |-> primR Tint 1$m (Vint (-v)) **
      one_p  |-> primR Tint 1$m (Vint 1) **
      o1_p   |-> primR Tint 1$m (Vint 1) **
      z0_p   |-> primR Tint 1$m (Vint 0) **
      this   |-> structR inc_cls 1$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
      this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
      this ,, _field (Field inc_cls (field_name.Id "num_protected"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_num_protected)) **
      this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool ip0.(ip_irred_entailed)) **
      this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
      this ,, _field (Field inc_cls (field_name.Id "frozen_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_frozen)) **
      this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
      this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
      int_arrR 1 ip0.(p_uvar) ip0.(l_uvar) **
      int_arrR 1 ip0.(p_frozen) ip0.(l_frozen) **
      int_arrR 1 ip0.(p_prot) ip0.(l_prot) **
      int_arrR 1 ip0.(p_tainted) ip0.(l_tainted) **
      kp |-> structR kernel_cls 1$m **
      coreR kp 1 c0 **
      (kp ,, _field (Field kernel_cls (field_name.Id "conflicts"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_conflicts)) **
       kp ,, _field (Field kernel_cls (field_name.Id "restart_idx"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_restart_idx)) **
       kp ,, _field (Field kernel_cls (field_name.Id "next_restart"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_restart)) **
       kp ,, _field (Field kernel_cls (field_name.Id "next_reduce"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_reduce)) **
       kp ,, _field (Field kernel_cls (field_name.Id "next_inprobe"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_inprobe)) **
       kp ,, _field (Field kernel_cls (field_name.Id "restarts_rem"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_restarts_rem)) **
       kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_bump_tick)) **
       kp ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_stamp_counter)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vseen)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vact)) **
       kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_lstamp)) **
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
       int_arrR 1 h0.(p_vseen) h0.(l_vseen) **
       int_arrR 1 h0.(p_vact) h0.(l_vact) **
       int_arrR 1 h0.(p_lstamp) h0.(l_lstamp) **
       int_arrR 1 h0.(p_learnt) h0.(l_learnt)) **
      dbR kp 1 db0 ** extR kp 1 e0 **
      v_p |-> primR Tint qv$m (Vint v) ** repr_p |-> primR Tint qr$m (Vint repr_lit) **
      Rest_se
      |-- wp_block inc_tu ρ_1 ss_1 K_1).
    2: {
      iSplit.
      - iIntros (Hlt1) "(Hi1 & Heecap & Hst)". apply bool_decide_eq_true in Hlt1.
        assert (Hlk1 : le1 !! Z.to_nat idx1 = Some (z_nth le1 idx1 0))
          by (apply lookup_lt_z_nth; lia).
        iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpee Haee Hst Hi1 Hone";
          [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk1 |].
        iIntros "Hpee Haee Hst Hi1 Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        assert (Heq2 : <[Z.to_nat idx1 := 1]> le1 = le2)
          by (unfold le2; replace (idx1 <? ip_ext_ent_cap ip0) with true by lia; reflexivity).
        iEval (rewrite Heq2) in "Haee". iApply Hafter_ee1. iFrame "∗ #".
      - iIntros (Hge1) "(Hi1 & Heecap & Hst)". apply bool_decide_eq_false in Hge1.
        assert (Heq2 : le1 = le2)
          by (unfold le2; replace (idx1 <? ip_ext_ent_cap ip0) with false by lia; reflexivity).
        iEval (rewrite Heq2) in "Haee". iApply Hafter_ee1. iFrame "∗ #". }
    unfold ρ_1, ss_1, K_1; clear ρ_1 ss_1 K_1.
    iIntros "(#Hmod1 & Haee & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Heecap & Hpee & Hnp & Hief & Hpu & Hpf & Hpp & Hpt & Hau & Haf & Hap & Hat & Hkst & Hcore & (Hconf & Hridx & Hnrest & Hnred & Hninp & Hrrem & Hbump & Hscnt & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Halb) & Hdb & Hext & Hv & Hrepr & Hrest_se)".
    assert (Hlk_lb0 : h0.(l_learnt) !! 0%nat = Some (z_nth h0.(l_learnt) 0 0))
      by (apply (lookup_lt_z_nth h0.(l_learnt) 0 0); lia).
    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Halb Hz0 Hv";
      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb0 |];
      iIntros "Hk Hst Hkst Hplb Halb Hz0 Hv".
    set (lb_a := <[0%nat := v]> h0.(l_learnt)).
    assert (Hlk_lb1 : lb_a !! 1%nat = Some (z_nth lb_a 1 0))
      by (apply (lookup_lt_z_nth lb_a 1 0); unfold lb_a; rewrite length_insert; lia).
    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Halb Ho1 Hnr";
      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb1 |];
      iIntros "Hk Hst Hkst Hplb Halb Ho1 Hnr".
    set (lb1 := <[1%nat := -repr_lit]> lb_a).
    assert (Hllb1 : Z.of_nat (length lb1) = N + 2)
      by (unfold lb1, lb_a; rewrite !length_insert; exact Hllb0).
    assert (Hib_lb1 : List.Forall int_bound lb1)
      by (unfold lb1, lb_a; repeat apply Forall_insert_Z; assumption).
    assert (Htk1 : take 2 lb1 = [v; -repr_lit])
      by (unfold lb1, lb_a; apply inc_take_2_insert_0_1; lia).
    assert (Hval_lb1 : List.Forall (CdclModel.valid_lit_n N) (take 2 lb1))
      by (rewrite Htk1; constructor; [exact Hvv | constructor; [exact Hvnrepr | constructor]]).
    iStep wp_stmt_k_push_ext_from_learnt_var_const
      with "Hmod1 Hk Hst Hkst Hplb Halb Hext Hv";
      [reflexivity | reflexivity | exact HN_b | exact Hewf0 | exact Hllb1 | exact Hib_lb1 |
       lia | lia | lia | exact Hvv | exact Hval_lb1 |].
    iIntros (e1 (Hewf1 & Hne1 & Hec1 & Hnel1 & Helc1 & Hstk1)) "Hk Hst Hkst Hplb Halb Hext1 Hv".
    rewrite Htk1 in Hstk1.
    assert (Hlk_lb1_0 : lb1 !! 0%nat = Some (z_nth lb1 0 0))
      by (apply (lookup_lt_z_nth lb1 0 0); lia).
    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Halb Hz0 Hnv";
      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb1_0 |];
      iIntros "Hk Hst Hkst Hplb Halb Hz0 Hnv".
    set (lb_b := <[0%nat := -v]> lb1).
    assert (Hlk_lb1_1 : lb_b !! 1%nat = Some (z_nth lb_b 1 0))
      by (apply (lookup_lt_z_nth lb_b 1 0); unfold lb_b; rewrite length_insert; lia).
    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Halb Ho1 Hrepr";
      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb1_1 |];
      iIntros "Hk Hst Hkst Hplb Halb Ho1 Hrepr".
    set (lb2 := <[1%nat := repr_lit]> lb_b).
    assert (Hllb2 : Z.of_nat (length lb2) = N + 2)
      by (unfold lb2, lb_b, lb1, lb_a; rewrite !length_insert; exact Hllb0).
    assert (Hib_lb2 : List.Forall int_bound lb2)
      by (unfold lb2, lb_b; repeat apply Forall_insert_Z; assumption).
    assert (Htk2 : take 2 lb2 = [-v; repr_lit])
      by (unfold lb2, lb_b; apply inc_take_2_insert_0_1; lia).
    assert (Hval_lb2 : List.Forall (CdclModel.valid_lit_n N) (take 2 lb2))
      by (rewrite Htk2; constructor; [exact Hvnv | constructor; [exact Hv_repr | constructor]]).
    iStep wp_stmt_k_push_ext_from_learnt_var_const
      with "Hmod1 Hk Hst Hkst Hplb Halb Hext1 Hnv";
      [reflexivity | reflexivity | exact HN_b | exact Hewf1 | exact Hllb2 | exact Hib_lb2 |
       lia | lia | lia | exact Hvnv | exact Hval_lb2 |].
    iIntros (e2 (Hewf2 & Hne2 & Hec2 & Hnel2 & Helc2 & Hstk2)) "Hk Hst Hkst Hplb Halb Hext2 Hnv".
    rewrite Htk2 Hstk1 in Hstk2.
    iEval (unfold dbR) in "Hdb".
    iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc"; [reflexivity|]; iIntros (ncl_p) "Hk Hst Hkst Hnc Hncl".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (cid_p) "Hcid".
    set (ip' :=
      {| ip_num_protected  := ip0.(ip_num_protected);
         ip_irred_entailed := ip0.(ip_irred_entailed);
         ip_ext_ent_cap    := ip0.(ip_ext_ent_cap);
         p_uvar    := ip0.(p_uvar);    l_uvar    := ip0.(l_uvar);
         p_frozen  := ip0.(p_frozen);  l_frozen  := ip0.(l_frozen);
         p_prot    := ip0.(p_prot);    l_prot    := ip0.(l_prot);
         p_tainted := ip0.(p_tainted); l_tainted := ip0.(l_tainted);
         p_ext_ent := ip0.(p_ext_ent); l_ext_ent := le2 |}).
    set (h' :=
      {| kh_conflicts     := h0.(kh_conflicts);
         kh_restart_idx   := h0.(kh_restart_idx);
         kh_next_restart  := h0.(kh_next_restart);
         kh_next_reduce   := h0.(kh_next_reduce);
         kh_next_inprobe  := h0.(kh_next_inprobe);
         kh_restarts_rem  := h0.(kh_restarts_rem);
         kh_bump_tick     := h0.(kh_bump_tick);
         kh_stamp_counter := h0.(kh_stamp_counter);
         p_vseen  := h0.(p_vseen);  l_vseen  := h0.(l_vseen);
         p_vact   := h0.(p_vact);   l_vact   := h0.(l_vact);
         p_lstamp := h0.(p_lstamp); l_lstamp := h0.(l_lstamp);
         p_learnt := h0.(p_learnt); l_learnt := lb2 |}).
    iAssert (incProtR this 1 ip')
      with "[Hnp Hief Heecap Hpu Hpf Hpp Hpt Hpee Hau Haf Hap Hat Haee]" as "Hprot'".
    { unfold incProtR; simpl; iFrame. }
    iAssert (heurR kp 1 h')
      with "[Hconf Hridx Hnrest Hnred Hninp Hrrem Hbump Hscnt Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Halb]" as "Hheur'".
    { unfold heurR; simpl; iFrame. }
    set (Inv_sub := fun (rem_c : nat) =>
      (Exists (cid : Z) (lits_c : list Z),
         [| cid = NC - Z.of_nat rem_c /\
            0 <= cid <= NC /\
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
         ncl_p  |-> primR Tint 1$m (Vint NC) **
         i1_p   |-> primR Tint 1$m (Vint idx1) **
         i0_p   |-> primR Tint 1$m (Vint idx0) **
         nr_p   |-> primR Tint 1$m (Vint (-repr_lit)) **
         nv_p   |-> primR Tint 1$m (Vint (-v)) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         o1_p   |-> primR Tint 1$m (Vint 1) **
         z0_p   |-> primR Tint 1$m (Vint 0) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         incProtR this 1 ip' **
         kp |-> structR kernel_cls 1$m **
         coreR kp 1 c0 **
         heurR kp 1 h' **
         dbR kp 1 (db_replace_lits db0 lits_c) **
         extR kp 1 e2 **
         v_p    |-> primR Tint qv$m (Vint v) **
         repr_p |-> primR Tint qr$m (Vint repr_lit) **
         Rest_se)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_sub (Z.to_nat NC)
              with "[Hcid Hncl Hi1 Hi0 Hnr Hnv Hone Ho1 Hz0 Hst Hk Hprot' Hkst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hext2 Hv Hrepr Hrest_se]").
    - unfold Inv_sub, Rest_se, PostQ_se.
      iDestruct 1 as (cid lits_fin (Hc_eq & _ & Hllf & Hibf & Hsub_done & _))
        "(Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hprot' & Hkst & Hcore & Hheur' & Hdb' & Hext2 & Hv & Hrepr & Hvc & Hpu_f & Hac & Hal & Horig & Hqry & Hscr & Hwatch & Hocc & HQ)".
      replace cid with NC in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 NC NC false)
        with "Hcid Hncl";
        [reflexivity | reflexivity | exact Hib_nc | exact Hib_nc | solve_cmp |].
      iIntros (ft_c Hft_c) "[Hcid Hncl]". iSplitR; [done|].
      assert (Hlk_ve : c0.(l_velim) !! Z.to_nat v = Some (z_nth c0.(l_velim) v 0))
        by (apply lookup_lt_z_nth; lia).
      assert (Hev_ib : int_bound c0.(kc_eliminated_vars))
        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hev1_ib : int_bound (c0.(kc_eliminated_vars) + 1))
        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hmv & Hku & Hlvl & Htsz & Hprop & Hevcnt & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct)".
      iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpve Hlve Hv Hone";
        [reflexivity | reflexivity | reflexivity | lia | exact Hlk_ve |];
        iIntros "Hk Hst Hkst Hpve Hlve Hv Hone".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hevcnt"; [reflexivity|];
        iIntros (ev_p) "Hk Hst Hkst Hevcnt Hev_l".
      iStep (wp_stmt_set_k_field_var_const _ "eliminated_vars"%pstring "ev_cnt"%pstring Badd)
        with "Hk Hst Hkst Hevcnt Hev_l";
        [reflexivity | reflexivity | exact Hev_ib | exact int_bound_1 | exact Hev1_ib | reflexivity |];
        iIntros "Hk Hst Hkst Hevcnt Hev_l".
      iApply wp_block_nil.
      iApply (Kdel_int_elim ev_p _);   [exact Logic.I | iFrame "Hev_l"].
      iApply (Kdel_int_elim cid_p NC); [exact Logic.I | iFrame "Hcid"].
      iApply (Kdel_int_elim ncl_p NC); [exact Logic.I | iFrame "Hncl"].
      iApply (Kdel_int_elim i1_p idx1);[exact Logic.I | iFrame "Hi1"].
      iApply (Kdel_int_elim i0_p idx0);[exact Logic.I | iFrame "Hi0"].
      iApply (Kdel_int_elim nr_p _);   [exact Logic.I | iFrame "Hnr"].
      iApply (Kdel_int_elim nv_p _);   [exact Logic.I | iFrame "Hnv"].
      iApply (Kdel_int_elim one_p 1);  [exact Logic.I | iFrame "Hone"].
      iApply (Kdel_int_elim o1_p 1);   [exact Logic.I | iFrame "Ho1"].
      iApply (Kdel_int_elim z0_p 0);   [exact Logic.I | iFrame "Hz0"].
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      destruct (inc_subst_equiv_preserves_kernel_inv
                  (F_kernel_active idt) idt.(id_kd) v repr_lit lb2 lits_fin e2
                  Hkinv0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hv_repr Hvar_ne Hel_repr
                  Hent1 Hent2 Hllb2 Hib_lb2 Hewf2 Hstk2 Hllf Hibf Hsub_done)
        as [Hkinv' [HF_sub HF_nz]].
      set (c'  := core_eliminate_var c0 v) in *.
      set (db' := db_replace_lits db0 lits_fin) in *.
      set (kd' := {| kd_core := c'; kd_heur := h'; kd_db := db';
                     kd_watch := idt.(id_kd).(kd_watch); kd_occ := idt.(id_kd).(kd_occ); kd_ext := e2 |}) in *.
      set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig);
                      id_prot := ip'; id_query := idt.(id_query);
                      id_scratch := idt.(id_scratch); id_kd := kd' |}).
      assert (Hpwf' : IncProtWF N ip').
      { assert (Hlee2 : Z.of_nat (length le2) = ip0.(ip_ext_ent_cap))
          by (unfold le2; destruct (idx1 <? ip_ext_ent_cap ip0); [rewrite length_insert |]; exact Hlee1).
        assert (Hibe1 : List.Forall (fun x => x = 0 \/ x = 1) le1)
          by (unfold le1; destruct (idx0 <? ip_ext_ent_cap ip0);
                [apply Forall_insert_Z; [exact (ipwf_ib_ext_ent _ _ Hpwf0) | right; reflexivity] |
                 exact (ipwf_ib_ext_ent _ _ Hpwf0)]).
        assert (Hibe2 : List.Forall (fun x => x = 0 \/ x = 1) le2)
          by (unfold le2; destruct (idx1 <? ip_ext_ent_cap ip0);
                [apply Forall_insert_Z; [exact Hibe1 | right; reflexivity] | exact Hibe1]).
        destruct Hpwf0; constructor; simpl; assumption. }
      assert (Hel_c' : forall u : Z, elim_of_core c' u = if Z.eqb u v then true else elim_of_core c0 u)
        by (intros u; exact (elim_of_core_eliminate c0 v u Hv_bnd Hlvel0)).
      assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
      { destruct (ext_entry_at_from_stk_cons e0 e1 v [v; -repr_lit] (proj1 Hne_b) Hne1 Hstk1)
          as [He1_idx0 He1_old].
        destruct (ext_entry_at_from_stk_cons e1 e2 (-v) [-v; repr_lit] ltac:(lia) Hne2
                    ltac:(rewrite Hstk2 Hstk1; reflexivity))
          as [He2_idx1 He2_old].
        rewrite Hne1 in He2_idx1, He2_old; fold idx0 idx1 in He1_idx0, He1_old, He2_idx1, He2_old.
        constructor; simpl;
          try exact Hkinv';
          try (intros Hbad; congruence);
          try exact (iai_synced _ _ _ _ Hact);
          try exact (iai_al_bnd _ _ _ _ Hact);
          try exact (iai_ctrl _ _ _ _ Hact);
          try exact (iai_orig _ _ _ _ Hact);
          try exact Hpwf';
          try exact (iai_query _ _ _ _ Hact);
          try exact (iai_scratch _ _ _ _ Hact);
          try exact (iai_added_sem _ _ _ _ Hact);
          try exact (iai_abuf_sem _ _ _ _ Hact);
          try exact (iai_cbld_sem _ _ _ _ Hact).
        - destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
          refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
          intros _ _ u Hu Hpu_u; rewrite (Hel_c' u).
          destruct (Z.eqb_spec u v) as [-> | _].
          + change (prot_fn_of N idt.(id_prot) v = true) in Hpu_u.
            rewrite Hprot_v in Hpu_u; discriminate.
          + exact (Hp2 Hpu0 Hnu0 u Hu Hpu_u).
        - rewrite Hal0; intros d Hd; lia.
        - cbv zeta; simpl; rewrite Hlvl0 Hal0; intros Hbad; lia.
        - cbv zeta; simpl; intros _ _ Hpos.
          destruct (iai_uspi_protected _ _ _ _ Hact Hpu0 Hnu0 Hpos) as [Huspi0 Haw0].
          change (level0_unit_clauses c' ++ active_irred_clauses db') with (F_irred_of kd').
          rewrite HF_sub Hstk2.
          split.
          + exact (uspi_subst_lifo _ _ _ _ v repr_lit ltac:(lia) (proj1 Hv_repr) Hvar_ne HF_nz Hent1 Hent2 Huspi0).
          + constructor; [simpl; replace (SatModel.lit_var (-v)) with v by (unfold SatModel.lit_var; lia); exact Hprot_v|].
            constructor; [simpl; replace (SatModel.lit_var v) with v by (unfold SatModel.lit_var; lia); exact Hprot_v | exact Haw0].
        - intros _ _ Hirr.
          destruct (iai_restore_sem _ _ _ _ Hact Hpu0 Hnu0 Hirr) as [Hent_f0 Hext_f0].
          change (level0_unit_clauses c' ++ active_irred_clauses db') with (F_irred_of kd').
          rewrite HF_sub.
          split; [exact (entails_cnf_subst_equiv _ _ v repr_lit ltac:(lia) (proj1 Hv_repr) Hent_f0 Hent1 Hent2)|].
          intros ei Hei Hlt_eec Hnz_ee.
          change (z_slice (l_elits e2) (z_nth (l_eoffs e2) ei 0) (z_nth (l_eszs e2) ei 0))
            with (snd (ext_entry_at e2 ei)).
          rewrite Hne2 Hne1 in Hei; fold idx0 in Hei.
          destruct (Z.eq_dec ei idx1) as [-> | Hne_1].
          + rewrite He2_idx1 /=; intros V HV; exact (Hent2 V (Hent_f0 V HV)).
          + assert (Hei_le1 : 0 <= ei < idx1) by lia.
            rewrite (He2_old ei Hei_le1).
            destruct (Z.eq_dec ei idx0) as [-> | Hne_0].
            * rewrite He1_idx0 /=; intros V HV; exact (Hent1 V (Hent_f0 V HV)).
            * assert (Hei_lt0 : 0 <= ei < idx0) by lia.
              rewrite (He1_old ei Hei_lt0).
              assert (Hz_eq : z_nth le2 ei 0 = z_nth ip0.(l_ext_ent) ei 0).
              { unfold le2, le1.
                destruct (idx1 <? ip_ext_ent_cap ip0) eqn:Hb1;
                  [rewrite z_nth_insert_ne; [|lia..] |];
                  (destruct (idx0 <? ip_ext_ent_cap ip0) eqn:Hb0;
                     [rewrite z_nth_insert_ne; [reflexivity | lia..] | reflexivity]). }
              rewrite Hz_eq in Hnz_ee.
              exact (Hext_f0 ei Hei_lt0 Hlt_eec Hnz_ee). }
      assert (Hpost : adv_eq_pass_post idt idt').
      { unfold adv_eq_pass_post; simpl.
        refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl
               (conj (fun Hb => ltac:(congruence)) (fun _ => conj Hpu0 (conj Hlvl0 Hal0))))))))))))))). }
      iApply ("HQ" $! rp idt'
                with "[%] [Hst Hk Hvc Hpu_f Hac Hal Horig Hprot' Hqry Hscr Hkst Hmv Hku Hlvl Htsz Hprop Hevcnt Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur' Hdb' Hwatch Hocc Hext2] Hv Hrepr Hrp").
      + exact (conj Hpost (conj eq_refl (conj eq_refl (conj eq_refl (conj Hnu0
                 (conj Hlvl0 (conj Hel_c' (conj (fun _ => eq_refl) HF_sub)))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact'.
    - intros rem_c'. unfold Inv_sub.
      iDestruct 1 as (cid lits_c (Hc_eq & Hc_b & Hll_c & Hibl_c & Hsub_lt & Hsub_ge))
        "(Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hprot' & Hkst & Hcore & Hheur' & Hdb_c & Hext2 & Hv & Hrepr & Hrest_se)".
      assert (Hcid_lt : 0 <= cid < NC) by lia.
      assert (Hcid_ib  : int_bound cid)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 cid NC true)
        with "Hcid Hncl";
        [reflexivity | reflexivity | exact Hcid_ib | exact Hib_nc | solve_cmp |].
      iIntros (ft_c Hft_c) "[Hcid Hncl]". iExists true. iSplitR; [done|].
      set (garb := z_nth db0.(l_cl_garb) cid 1).
      assert (Hlk_garb : db0.(l_cl_garb) !! Z.to_nat cid = Some garb)
        by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdb0); lia).
      assert (Hib_garb : int_bound garb)
        by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdb0) | pose proof (dbwf_len_garb _ _ _ Hdb0); lia]).
      iEval (unfold dbR) in "Hdb_c"; simpl.
      iDestruct "Hdb_c" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
      iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                (garb_p |-> primR Tint 1$m (Vint garb)))
        with "Hgarb";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (Hg0) "Hgarb". apply bool_decide_eq_true in Hg0.
        destruct (dbwf_active _ _ _ Hdb0 cid Hcid_lt Hg0) as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
        set (off := z_nth db0.(l_cl_off) cid 0) in *.
        set (len := z_nth db0.(l_cl_len) cid 0) in *.
        pose proof (dbwf_lcnt_bnd _ _ _ Hdb0) as Hnl_b0.
        pose proof (dbwf_lcap_bnd _ _ _ Hdb0) as Hlc_b0.
        assert (Hlk_off : db0.(l_cl_off) !! Z.to_nat cid = Some off)
          by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdb0); lia).
        assert (Hlk_len : db0.(l_cl_len) !! Z.to_nat cid = Some len)
          by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdb0); lia).
        assert (Hoff_ib : int_bound off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hlen_ib : int_bound len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        pose proof (Hsub_ge cid ltac:(lia) Hg0) as Hsl_cid_eq.
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |];
          iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |];
          iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ik_p) "Hik".
        set (Inv_ik := fun (rem_k : nat) =>
          (Exists (ik : Z) (lits_k : list Z),
             [| ik = len - Z.of_nat rem_k /\
                0 <= ik <= len /\
                Z.of_nat (length lits_k) = db0.(kdb_lits_cap) /\
                List.Forall int_bound lits_k /\
                z_slice lits_k off ik =
                  List.map (InprocessingModel.subst_lit v repr_lit) (z_slice db0.(l_db_lits) off ik) /\
                (forall p : Z, 0 <= p -> (p < off \/ off + ik <= p) ->
                   lits_k !! Z.to_nat p = lits_c !! Z.to_nat p) |] **
             ik_p   |-> primR Tint 1$m (Vint ik) **
             len_p  |-> primR Tint 1$m (Vint len) **
             off_p  |-> primR Tint 1$m (Vint off) **
             garb_p |-> primR Tint 1$m (Vint garb) **
             cid_p  |-> primR Tint 1$m (Vint cid) **
             ncl_p  |-> primR Tint 1$m (Vint NC) **
             i1_p   |-> primR Tint 1$m (Vint idx1) **
             i0_p   |-> primR Tint 1$m (Vint idx0) **
             nr_p   |-> primR Tint 1$m (Vint (-repr_lit)) **
             nv_p   |-> primR Tint 1$m (Vint (-v)) **
             one_p  |-> primR Tint 1$m (Vint 1) **
             o1_p   |-> primR Tint 1$m (Vint 1) **
             z0_p   |-> primR Tint 1$m (Vint 0) **
             this   |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
             incProtR this 1 ip' **
             kp |-> structR kernel_cls 1$m **
             coreR kp 1 c0 **
             heurR kp 1 h' **
             dbR kp 1 (db_replace_lits db0 lits_k) **
             extR kp 1 e2 **
             v_p    |-> primR Tint qv$m (Vint v) **
             repr_p |-> primR Tint qr$m (Vint repr_lit) **
             Rest_se)%I).
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ik (Z.to_nat len)
                  with "[Hik Hlen Hoff Hgarb Hcid Hncl Hi1 Hi0 Hnr Hnv Hone Ho1 Hz0 Hst Hk Hprot' Hkst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hext2 Hv Hrepr Hrest_se]").
        * unfold Inv_ik.
          iDestruct 1 as (ik lits_k (Hik_eq & _ & Hll_k & Hibl_k & Hsl_k & Hout_k))
            "(Hik & Hlen & Hoff & Hgarb & Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hprot' & Hkst & Hcore & Hheur' & Hdb_k & Hext2 & Hv & Hrepr & Hrest_se)".
          replace ik with len in * by lia.
          iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 len len false)
            with "Hik Hlen";
            [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
          iIntros (ft_k Hft_k) "[Hik Hlen]". iSplitR; [done|].
          iApply wp_block_nil.
          iApply (Kdel_int_elim ik_p len);  [exact Logic.I | iFrame "Hik"].
          iApply (Kdel_int_elim len_p len); [exact Logic.I | iFrame "Hlen"].
          iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
          iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
          iIntros "Hcid". iApply wp_block_nil.
          iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
          iApply Kloop_elim_normal. iNext.
          assert (Hoth_eq : forall j : Z, 0 <= j < NC -> j <> cid -> z_nth db0.(l_cl_garb) j 1 = 0 ->
            z_slice lits_k (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0) =
            z_slice lits_c (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0)).
          { intros j Hj Hne Hgj.
            destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [Hoj [[Hlj_lo _] _]].
            assert (Hdisj : z_nth db0.(l_cl_off) j 0 + z_nth db0.(l_cl_len) j 0 <= off \/
                            off + len <= z_nth db0.(l_cl_off) j 0).
            { destruct (Z_lt_ge_dec j cid) as [Hlt | Hgt];
                [left; exact (dbwf_disjoint _ _ _ Hdb0 j cid (proj1 Hj) Hlt (proj2 Hcid_lt) Hgj Hg0) |
                 right; exact (dbwf_disjoint _ _ _ Hdb0 cid j (proj1 Hcid_lt) ltac:(lia) (proj2 Hj) Hg0 Hgj)]. }
            exact (inc_z_slice_disjoint_eq lits_k lits_c off len
                     (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0)
                     Hoj ltac:(lia) Hdisj Hout_k). }
          unfold Inv_sub. iExists (cid + 1), lits_k. iFrame. iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Hll_k (conj Hibl_k (conj _ _))))).
          -- intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne];
               [exact Hsl_k | rewrite (Hoth_eq j ltac:(lia) Hne Hgj); exact (Hsub_lt j ltac:(lia) Hgj)].
          -- intros j Hj Hgj; rewrite (Hoth_eq j ltac:(lia) ltac:(lia) Hgj); exact (Hsub_ge j ltac:(lia) Hgj).
        * intros rem_k'. unfold Inv_ik.
          iDestruct 1 as (ik lits_k (Hik_eq & Hik_b & Hll_k & Hibl_k & Hsl_k & Hout_k))
            "(Hik & Hlen & Hoff & Hgarb & Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hprot' & Hkst & Hcore & Hheur' & Hdb_k & Hext2 & Hv & Hrepr & Hrest_se)".
          assert (Hik_lt : 0 <= ik < len) by lia.
          assert (Hik_ib  : int_bound ik)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hik1_ib : int_bound (ik + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          set (pos_idx := off + ik).
          assert (Hib_pos : int_bound pos_idx) by (unfold pos_idx, int_bound, MAX_ARENA_CAP in *; lia).
          set (lit := z_nth db0.(l_db_lits) pos_idx 0).
          assert (Hlk_db0 : db0.(l_db_lits) !! Z.to_nat pos_idx = Some lit)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdb0); unfold pos_idx; lia).
          assert (Hlk_c : lits_c !! Z.to_nat pos_idx = Some lit).
          { pose proof (f_equal (fun xs => xs !! Z.to_nat ik) Hsl_cid_eq) as Hlk_sl.
            unfold clause_of_db, z_slice in Hlk_sl; fold off len in Hlk_sl.
            rewrite !lookup_take_lt in Hlk_sl; [|lia..].
            rewrite !lookup_drop in Hlk_sl.
            replace (Z.to_nat off + Z.to_nat ik)%nat with (Z.to_nat pos_idx) in Hlk_sl by (unfold pos_idx; lia).
            rewrite Hlk_db0 in Hlk_sl; exact Hlk_sl. }
          assert (Hlk_k : lits_k !! Z.to_nat pos_idx = Some lit)
            by (rewrite (Hout_k pos_idx ltac:(unfold pos_idx; lia) (or_intror ltac:(unfold pos_idx; lia))); exact Hlk_c).
          assert (Hib_lit : int_bound lit)
            by (eapply Forall_lookup_Z; [exact Hibl_k | exact Hlk_k]).
          iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 ik len true)
            with "Hik Hlen";
            [reflexivity | reflexivity | exact Hik_ib | exact Hlen_ib | solve_cmp |].
          iIntros (ft_k Hft_k) "[Hik Hlen]". iExists true. iSplitR; [done|].
          iStep (wp_decl_int_op_vars inc_tu _ "pos_idx"%pstring "off"%pstring "idx_k"%pstring Badd)
            with "Hoff Hik";
            [discriminate | discriminate | reflexivity | reflexivity | exact Hoff_ib | exact Hik_ib | exact Hib_pos | reflexivity |];
            iIntros (pos_p) "Hoff Hik Hpos".
          iEval (unfold dbR) in "Hdb_k"; simpl.
          iDestruct "Hdb_k" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hpos";
            [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k |];
            iIntros (lit_p) "Hk Hst Hkst Hplits Hllits Hpos Hlit".
          set (lits_next := <[Z.to_nat pos_idx := InprocessingModel.subst_lit v repr_lit lit]> lits_k).
          match goal with |- _ (wp_block _ ?rho_sub (_ :: ?ss_sub) ?K_sub) =>
            set (ρ_s := rho_sub); set (ss_s := ss_sub); set (K_s := K_sub)
          end.
          assert (Hafter_sub_lit :
            int_arrR 1 db0.(p_db_lits) lits_next **
            lit_p  |-> primR Tint 1$m (Vint lit) **
            pos_p  |-> primR Tint 1$m (Vint pos_idx) **
            ik_p   |-> primR Tint 1$m (Vint ik) **
            len_p  |-> primR Tint 1$m (Vint len) **
            off_p  |-> primR Tint 1$m (Vint off) **
            garb_p |-> primR Tint 1$m (Vint garb) **
            cid_p  |-> primR Tint 1$m (Vint cid) **
            ncl_p  |-> primR Tint 1$m (Vint NC) **
            i1_p   |-> primR Tint 1$m (Vint idx1) **
            i0_p   |-> primR Tint 1$m (Vint idx0) **
            nr_p   |-> primR Tint 1$m (Vint (-repr_lit)) **
            nv_p   |-> primR Tint 1$m (Vint (-v)) **
            one_p  |-> primR Tint 1$m (Vint 1) **
            o1_p   |-> primR Tint 1$m (Vint 1) **
            z0_p   |-> primR Tint 1$m (Vint 0) **
            this   |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
            incProtR this 1 ip' **
            kp |-> structR kernel_cls 1$m **
            coreR kp 1 c0 **
            heurR kp 1 h' **
            (kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db0.(kdb_num_clauses)) **
             kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db0.(kdb_clause_cap)) **
             kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db0.(kdb_num_lits)) **
             kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db0.(kdb_lits_cap)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_off)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_len)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_red)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_garb)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_glue)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_pos)) **
             kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_remap)) **
             kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db0.(p_db_lits)) **
             int_arrR 1 db0.(p_cl_off) db0.(l_cl_off) **
             int_arrR 1 db0.(p_cl_len) db0.(l_cl_len) **
             int_arrR 1 db0.(p_cl_red) db0.(l_cl_red) **
             int_arrR 1 db0.(p_cl_garb) db0.(l_cl_garb) **
             int_arrR 1 db0.(p_cl_glue) db0.(l_cl_glue) **
             int_arrR 1 db0.(p_cl_pos) db0.(l_cl_pos) **
             int_arrR 1 db0.(p_remap) db0.(l_remap)) **
            extR kp 1 e2 **
            v_p    |-> primR Tint qv$m (Vint v) **
            repr_p |-> primR Tint qr$m (Vint repr_lit) **
            Rest_se
            |-- wp_block inc_tu ρ_s ss_s K_s).
          { unfold ρ_s, ss_s, K_s.
            iIntros "(Hllits & Hlit & Hpos & Hik & Hlen & Hoff & Hgarb & Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hprot' & Hkst & Hcore & Hheur' & Hdb_r & Hext2 & Hv & Hrepr & Hrest_se)".
            iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |].
            iIntros "Hik". iApply wp_block_nil.
            iApply (Kdel_int_elim lit_p lit);     [exact Logic.I | iFrame "Hlit"].
            iApply (Kdel_int_elim pos_p pos_idx); [exact Logic.I | iFrame "Hpos"].
            iApply Kloop_elim_normal. iNext.
            assert (Hib_sub : int_bound (InprocessingModel.subst_lit v repr_lit lit)).
            { unfold InprocessingModel.subst_lit.
              destruct (lit =? v); [exact Hib_r | destruct (lit =? -v); [exact Hib_nr | exact Hib_lit]]. }
            unfold Inv_ik. iExists (ik + 1), lits_next.
            iSplitR; [|unfold dbR; simpl; iFrame].
            iPureIntro.
            refine (conj ltac:(lia) (conj ltac:(lia) (conj (ltac:(unfold lits_next; rewrite length_insert; exact Hll_k))
                     (conj (Forall_insert_Z _ _ _ _ Hibl_k Hib_sub) (conj _ _))))).
            - unfold lits_next.
              rewrite (z_slice_snoc (<[Z.to_nat pos_idx := InprocessingModel.subst_lit v repr_lit lit]> lits_k)
                         off ik (InprocessingModel.subst_lit v repr_lit lit) Hoff_ge ltac:(lia));
                [|unfold pos_idx; apply list_lookup_insert_eq; lia].
              rewrite (z_slice_insert_outside lits_k off ik pos_idx _ Hoff_ge ltac:(lia) ltac:(unfold pos_idx; lia) ltac:(unfold pos_idx; lia)).
              rewrite (z_slice_snoc db0.(l_db_lits) off ik lit Hoff_ge ltac:(lia) Hlk_db0).
              rewrite List.map_app Hsl_k; reflexivity.
            - intros p Hp Hbd; unfold lits_next; rewrite list_lookup_insert_ne;
                [apply Hout_k; lia | unfold pos_idx; lia].
            - iExact "Hdb_r". }
          iStep (wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (lit = v))
                    (lit_p |-> primR Tint 1$m (Vint lit) ** v_p |-> primR Tint qv$m (Vint v)))
            with "Hlit Hv";
            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_lit | exact Hib_v | solve_cmp] |].
          iSplit.
          -- iIntros (Heq_lv) "[Hlit Hv]". apply bool_decide_eq_true in Heq_lv.
             iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplits Hllits Hpos Hrepr";
               [reflexivity | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k |].
             iIntros "Hk Hst Hkst Hplits Hllits Hpos Hrepr".
             iApply wp_block_nil. iApply Kseq_elim_normal.
             assert (Heq_ln : <[Z.to_nat pos_idx := repr_lit]> lits_k = lits_next)
               by (unfold lits_next, InprocessingModel.subst_lit; rewrite Heq_lv Z.eqb_refl; reflexivity).
             iEval (rewrite Heq_ln) in "Hllits". iApply Hafter_sub_lit; iFrame.
          -- iIntros (Hne_lv) "[Hlit Hv]". apply bool_decide_eq_false in Hne_lv.
             iApply (wp_if_then_r_inc _ _ _ _ _ (bool_decide (lit = -v))
                       (lit_p |-> primR Tint 1$m (Vint lit) ** nv_p |-> primR Tint 1$m (Vint (-v)))
                       with "[$Hlit $Hnv Hpos Hik Hlen Hoff Hgarb Hcid Hncl Hi1 Hi0 Hnr Hone Ho1 Hz0 Hst Hk Hprot' Hkst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hext2 Hv Hrepr Hrest_se]");
               [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_lit | exact Hib_nv | solve_cmp] |].
             iSplit.
             ++ iIntros (Heq_lnv) "[Hlit Hnv]". apply bool_decide_eq_true in Heq_lnv.
                iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplits Hllits Hpos Hnr";
                  [reflexivity | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k |].
                iIntros "Hk Hst Hkst Hplits Hllits Hpos Hnr".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                assert (Heq_ln : <[Z.to_nat pos_idx := -repr_lit]> lits_k = lits_next)
                  by (unfold lits_next, InprocessingModel.subst_lit;
                      replace (lit =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne_lv);
                      rewrite Heq_lnv Z.eqb_refl; reflexivity).
                iEval (rewrite Heq_ln) in "Hllits". iApply Hafter_sub_lit; iFrame.
             ++ iIntros (Hne_lnv) "[Hlit Hnv]". apply bool_decide_eq_false in Hne_lnv.
                assert (Heq_ln : lits_k = lits_next).
                { unfold lits_next, InprocessingModel.subst_lit.
                  replace (lit =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne_lv).
                  replace (lit =? -v) with false by (symmetry; apply Z.eqb_neq; exact Hne_lnv).
                  symmetry; apply list_insert_id; exact Hlk_k. }
                iEval (rewrite Heq_ln) in "Hllits". iApply Hafter_sub_lit; iFrame.
        * unfold Inv_ik, dbR; simpl. iExists 0, lits_c; iFrame. iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Hll_c (conj Hibl_c
                   (conj (ltac:(rewrite !z_slice_0; reflexivity)) (fun _ _ _ => eq_refl)))))).
      + iIntros (Hgnz) "Hgarb". apply bool_decide_eq_false in Hgnz.
        iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
        iApply Kloop_elim_normal. iNext.
        unfold Inv_sub, dbR; simpl. iExists (cid + 1), lits_c; iFrame. iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj Hll_c (conj Hibl_c (conj _ _))))).
        * intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne];
            [unfold garb in Hgnz; congruence | exact (Hsub_lt j ltac:(lia) Hgj)].
        * intros j Hj Hgj; exact (Hsub_ge j ltac:(lia) Hgj).
    - unfold Inv_sub, dbR; simpl. iExists 0, db0.(l_db_lits); iFrame. iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj (dbwf_len_lits _ _ _ Hdb0)
               (conj (dbwf_ib_lits _ _ _ Hdb0) (conj (fun j Hj => ltac:(lia)) (fun _ _ _ => eq_refl)))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 2.3 Strengthened `simplify_root` Spec (`adv_eq_wp_simplify_root`)   *)
  (* ------------------------------------------------------------------------ *)

  Lemma adv_eq_wp_simplify_root (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| adv_eq_pass_post idt idt' /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = true ->
           idt'.(id_ctrl).(ic_perm_unsat) = true) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
           idt.(id_kd).(kd_core).(kc_unsat)  = false /\
           idt'.(id_ctrl).(ic_perm_unsat)    = false /\
           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
           idt'.(id_ctrl).(ic_assump_level)  = 0 /\
           SimplifiedInv idt'.(id_kd) /\
           (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                          elim_of_core idt.(id_kd).(kd_core) v)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_simplify_root [this] Q.
  Proof.
    set (N  := idt.(id_kd).(kd_core).(kc_max_var)).
    set (kp := idt.(id_ctrl).(ic_kp)).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_sr := Qp) end.
    unfold m_inc_simplify_root.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & ([Hraw0 %Hact0] & HQ))".
    pose proof (iai_kernel _ _ _ _ Hact0) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
    pose proof (kinv_db   _ _ Hkinv0) as Hdb0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd   _ _ Hcwf0) as Hlvl0_b.
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw0" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hl & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext))".
    fold kp N.
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
    iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_kd).(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool idt.(id_kd).(kd_core).(kc_unsat))))
      with "Hku0";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (Hku_t) "Hku0".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt Hact0 Hku_t) as Hact_u.
      unfold PostQ_sr.
      iApply ("HQ" $! rp (idt_set_perm_unsat idt)
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hcore_r Hheur Hdb Hwatch Hocc Hext] Hrp").
      + unfold adv_eq_pass_post; simpl.
        refine (conj (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj (fun _ => conj eq_refl Hku_t) (fun Hb => ltac:(congruence)))))))))))))))
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj (fun _ => eq_refl) (fun Hb => ltac:(congruence))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u.
    - iIntros (Hku_f) "Hku0".
      assert (Hpu_f : idt.(id_ctrl).(ic_perm_unsat) = false).
      { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu_b; [|reflexivity].
        pose proof (iai_perm_sync _ _ _ _ Hact0 Hpu_b); congruence. }
      assert (Hclvl_ib : int_bound idt.(id_kd).(kd_core).(kc_level))
        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
      iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
      iAssert (coreR kp 1 idt.(id_kd).(kd_core)) with "[Hm Hku Hl Hcore_r]" as "Hcore".
      { unfold coreR; iFrame. }
      set (Rest_sr :=
        (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
         this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
         incOrigR this 1 idt.(id_orig) **
         incProtR this 1 idt.(id_prot) **
         incQueryR this 1 idt.(id_query) **
         incScratchR this 1 idt.(id_scratch) **
         PostQ_sr)%I).
      iAssert Rest_sr with "[Hvc Hac Horig Hprot Hqry Hscr HQ]" as "Hrest_sr".
      { unfold Rest_sr; iFrame. }
      match goal with |- _ (wp_block _ ?rho_bt (_ :: ?ss_bt) ?K_bt) =>
        set (ρ_b := rho_bt); set (ss_b := ss_bt); set (K_b := K_bt)
      end.
      assert (Hafter_bt : forall (c1 : CoreData),
        CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c1 ->
        c1.(kc_max_var) = N ->
        c1.(kc_unsat)   = false ->
        c1.(kc_level)   = 0 ->
        c1.(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) ->
        (forall v : Z, elim_of_core c1 v = elim_of_core idt.(id_kd).(kd_core) v) ->
        level0_trail_lits c1 = level0_trail_lits idt.(id_kd).(kd_core) ->
        denoteModule inc_tu **
        clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
        ku0_p  |-> primR Tbool 1$m (Vbool false) **
        this   |-> structR inc_cls 1$m **
        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
        kp |-> structR kernel_cls 1$m **
        coreR kp 1 c1 **
        heurR kp 1 idt.(id_kd).(kd_heur) **
        dbR kp 1 idt.(id_kd).(kd_db) **
        watchR kp 1 idt.(id_kd).(kd_watch) **
        occR kp 1 idt.(id_kd).(kd_occ) **
        extR kp 1 idt.(id_kd).(kd_ext) **
        Rest_sr
        |-- wp_block inc_tu ρ_b ss_b K_b).
      2: {
        iEval (rewrite Hku_f) in "Hku0".
        iEval (rewrite Hpu_f) in "Hpu".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idt.(id_kd).(kd_core).(kc_level) > 0))
                  (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level))))
          with "Hclvl";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        - iIntros (Hgt0) "Hclvl".
          iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore"; [reflexivity | exact Hcwf0 |].
          iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & Hev1 & Hel1 & Hl01)) "Hk Hst Hkst Hcore1".
          rewrite Hku_f in Hku1.
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_bt c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01). iFrame "∗ #".
        - iIntros (Hle0) "Hclvl". apply bool_decide_eq_false in Hle0.
          assert (Hlvl0 : idt.(id_kd).(kd_core).(kc_level) = 0) by lia.
          iApply (Hafter_bt idt.(id_kd).(kd_core) Hcwf0 eq_refl Hku_f Hlvl0 eq_refl (fun _ => eq_refl) eq_refl).
          iFrame "∗ #". }
      unfold ρ_b, ss_b, K_b; clear ρ_b ss_b K_b.
      intros c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01.
      iIntros "(#Hmod1 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hkst & Hcore1 & Hheur & Hdb & Hwatch & Hocc & Hext & Hrest_sr)".
      iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring) with "Hal Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
      destruct (active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c1
                  Hact0 Hcwf1 Hmv1 (eq_trans Hku1 (eq_sym Hku_f)) Hlvl1 Hev1 Hel1 Hl01)
        as [Hact1 HF_bt].
      set (idt1 := idt_backtrack_0 idt c1) in *.
      set (kd1  := idt1.(id_kd)) in *.
      set (NC   := kd1.(kd_db).(kdb_num_clauses)) in *.
      pose proof (iai_kernel _ _ _ _ Hact1) as Hkinv1.
      pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hkinv1)) as Hnc_b; fold NC in Hnc_b.
      pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hkinv1)) as Hcc_b.
      assert (Hpu1 : idt1.(id_ctrl).(ic_perm_unsat) = false) by exact Hpu_f.
      iAssert (kernel_rawR kp 1 kd1) with "[Hkst Hcore1 Hheur Hdb Hwatch Hocc Hext]" as "Hraw1".
      { unfold kernel_rawR; simpl; iFrame. }
      iStep wp_decl_k_propagate with "Hmod1 Hk Hst Hraw1";
        [reflexivity | exact Hkinv1 | exact Hku1 |].
      iIntros (c0_p c0_v kd2 (Hinv2 & Hmv2 & Hnu2 & Hlvl2 & _ & _ & Hel2 & Hh2 & Ho2 & He2 & Hperm2 & _ & Heq_irr2 & _ & Hc0_cases))
        "Hk Hst Hraw2 Hc0".
      rewrite Hmv1 in Hmv2; rewrite Hlvl1 in Hlvl2.
      destruct Hperm2 as (Hnc2 & _ & _ & _ & _ & _ & Hred2 & Hgarb2 & _); fold NC in Hnc2.
      assert (Hib_c0 : int_bound c0_v)
        by (destruct Hc0_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (c0_v >= 0))
                (c0_p |-> primR Tint 1$m (Vint c0_v)))
        with "Hc0";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_c0 | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (Hc0_ge) "Hc0". apply bool_decide_eq_true in Hc0_ge.
        destruct Hc0_cases as [[-> _] | [Hc0_lo [Hc0_hi [Hc0_g Hc0_all]]]]; [lia|].
        pose proof (inc_level0_falsified_clause_unsat _ kd2 c0_v Hinv2 Hnu2 Hlvl2
                      (conj Hc0_lo Hc0_hi) Hc0_g Hc0_all) as Huns2.
        pose proof (active_level0_unsat_preserves_inv F_Added C_pending CB_pending
                      idt1 idt.(id_scratch) kd2 Hact1 Hpu1 Hinv2
                      (eq_trans Hmv2 (eq_sym Hmv1)) Hnu2 Hlvl2
                      (ltac:(rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact0))) Huns2) as Hact_u2.
        iEval (unfold kernel_rawR, coreR) in "Hraw2".
        iDestruct "Hraw2" as "(Hkst & (Hm & Hu & Hc_r2) & Hk_r2)".
        iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hu"; [reflexivity|]; iIntros "Hk Hst Hkst Hu".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_int_elim c0_p c0_v);  [exact Logic.I | iFrame "Hc0"].
        iApply (Kdel_int_elim clvl_p _);   [exact Logic.I | iFrame "Hclvl"].
        iApply (Kdel_bool_elim ku0_p _);   [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
        unfold Rest_sr, PostQ_sr.
        iDestruct "Hrest_sr" as "(Hvc & Hac & Horig & Hprot & Hqry & Hscr & HQ)".
        iApply ("HQ" $! rp (idt_set_both_unsat idt1 idt.(id_scratch) kd2)
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hc_r2 Hk_r2] Hrp").
        * unfold adv_eq_pass_post; simpl.
          refine (conj (conj Hmv2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj (f_equal kh_conflicts Hh2) (conj (f_equal kh_restarts_rem Hh2)
                 (conj (fun _ => conj eq_refl eq_refl) (fun Hb => ltac:(discriminate)))))))))))))))
                 (conj eq_refl (conj eq_refl (conj Hh2 (conj Ho2 (conj He2
                 (conj (fun _ => eq_refl) (fun Hb => ltac:(discriminate))))))))).
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u2.
      + iIntros (Hc0_lt) "Hc0". apply bool_decide_eq_false in Hc0_lt.
        destruct Hc0_cases as [[_ Hprop2] | [Hbad _]]; [|lia].
        assert (HN_ib   : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (HN1_ib  : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hnc_ib  : int_bound NC)      by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
        iApply (wp_decl_bool_const inc_tu); iIntros (ch_p) "Hch".
        iEval (unfold kernel_rawR, coreR) in "Hraw2".
        iDestruct "Hraw2" as "(Hkst & (Hm & Hc_r2) & Hk_r2)".
        iEval (rewrite Hmv2) in "Hm".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|]; iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
        iEval (rewrite -Hmv2) in "Hm".
        iStep (wp_decl_int_op_var_const inc_tu _ "max_rounds"%pstring "mv"%pstring Badd) with "Hmv_l";
          [discriminate | reflexivity | exact HN_ib | exact int_bound_1 | exact HN1_ib | reflexivity |];
          iIntros (mr_p) "Hmv_l Hmr".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (rnd_p) "Hrnd".
        iAssert (kernel_rawR kp 1 kd2) with "[Hkst Hm Hc_r2 Hk_r2]" as "Hraw2".
        { unfold kernel_rawR, coreR; iFrame. }
        set (I_rnd := fun (rem_r : nat) =>
          (Exists (kd_r : KernelData) (ch_b : bool) (round : Z),
             [| KernelInv (F_kernel_active idt1) kd_r /\
                InprocessingModel.equiv_cnf (F_irred_of kd1) (F_irred_of kd_r) /\
                kd_r.(kd_core).(kc_max_var)    = N /\
                kd_r.(kd_core).(kc_unsat)      = false /\
                kd_r.(kd_core).(kc_level)      = 0 /\
                kd_r.(kd_core).(kc_propagated) = kd_r.(kd_core).(kc_trail_sz) /\
                (forall v : Z, elim_of_core kd_r.(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) /\
                kd_r.(kd_heur) = idt.(id_kd).(kd_heur) /\
                kd_r.(kd_occ)  = idt.(id_kd).(kd_occ) /\
                kd_r.(kd_ext)  = idt.(id_kd).(kd_ext) /\
                kd_r.(kd_db).(kdb_num_clauses) = NC /\
                0 <= round <= N + 1 /\
                (ch_b = true  -> round <= kd_r.(kd_core).(kc_trail_sz)) /\
                (ch_b = false -> SimplifiedInv kd_r) /\
                (rem_r = 0%nat -> ch_b = false) /\
                (if ch_b then N + 1 - round else 0) <= Z.of_nat rem_r |] **
             denoteModule inc_tu **
             rnd_p  |-> primR Tint 1$m (Vint round) **
             mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
             mv_p   |-> primR Tint 1$m (Vint N) **
             ch_p   |-> primR Tbool 1$m (Vbool ch_b) **
             one_p  |-> primR Tint 1$m (Vint 1) **
             c0_p   |-> primR Tint 1$m (Vint c0_v) **
             clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
             ku0_p  |-> primR Tbool 1$m (Vbool false) **
             this   |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
             this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
             kernel_rawR kp 1 kd_r **
             Rest_sr)%I).
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_rnd (Z.to_nat (N + 1))
                  with "[Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hraw2 Hrest_sr]").
        * unfold I_rnd, Rest_sr, PostQ_sr.
          iDestruct 1 as (kd_r ch_b round (Hinv_r & Heq_r & Hmv_r & Hnu_r & Hlvl_r & _ & Hel_r & Hh_r & Ho_r & He_r & Hnc_r & _ & _ & Hsimp_r & Hr0 & _))
            "(#Hm_r & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_r & Hvc & Hac & Horig & Hprot & Hqry & Hscr & HQ)".
          pose proof (Hr0 eq_refl) as ->.
          pose proof (Hsimp_r eq_refl) as Hsi_r.
          iStep (wp_op_local_bool_only inc_tu _ "changed"%pstring ch_p 1 false) with "Hch"; [reflexivity|].
          iIntros (ft_r Hft_r) "Hch". iSplitR; [done|].
          iEval (unfold kernel_rawR, coreR) in "Hraw_r".
          iDestruct "Hraw_r" as "(Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)".
          iStep wp_stmt_k_rebuild_watches with "Hm_r Hk Hst Hkst Hm Hdb Hwatch";
            [reflexivity | rewrite Hmv_r; exact HN_b | exact (kinv_db _ _ Hinv_r) |
             exact (WatchWF_to_raw _ _ _ (kinv_watch _ _ Hinv_r)) |].
          iIntros (db_f w_f (Hdb_f & Hperm_f & Hirr_f & Hcl_f & Hwwf_f))
            "Hk Hst Hkst Hm Hdb_f Hw_f".
          iApply wp_block_nil.
          iApply (Kdel_int_elim rnd_p round);   [exact Logic.I | iFrame "Hrnd"].
          iApply (Kdel_int_elim mr_p (N + 1));  [exact Logic.I | iFrame "Hmr"].
          iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
          iApply (Kdel_bool_elim ch_p false);   [exact Logic.I | iFrame "Hch"].
          iApply (Kdel_int_elim one_p 1);       [exact Logic.I | iFrame "Hone"].
          iApply (Kdel_int_elim c0_p c0_v);     [exact Logic.I | iFrame "Hc0"].
          iApply (Kdel_int_elim clvl_p _);      [exact Logic.I | iFrame "Hclvl"].
          iApply (Kdel_bool_elim ku0_p false);  [exact Logic.I | iFrame "Hku0"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          destruct Hperm_f as (Hnc_f & Hcc_f & _ & Hlc_f & _ & _ & _ & Hg_f & _).
          set (kd_fin := {| kd_core := kd_r.(kd_core); kd_heur := kd_r.(kd_heur);
                            kd_db := db_f; kd_watch := w_f;
                            kd_occ := kd_r.(kd_occ); kd_ext := kd_r.(kd_ext) |}).
          assert (HF_fin : F_irred_of kd_fin = F_irred_of kd_r)
            by (unfold F_irred_of; simpl; rewrite Hirr_f; reflexivity).
          assert (Hinv_fin : KernelInv (F_kernel_active idt1) kd_fin).
          { pose proof (kinv_core _ _ Hinv_r) as Hcwf_r.
            pose proof (kinv_occ  _ _ Hinv_r) as Howf_r.
            rewrite -Hnc_f in Hcwf_r, Hwwf_f; rewrite -Hcc_f -Hlc_f in Howf_r.
            constructor; simpl;
              [exact Hcwf_r | exact (kinv_heur _ _ Hinv_r) | exact Hdb_f |
               exact Hwwf_f | exact Howf_r | exact (kinv_ext _ _ Hinv_r) |].
            constructor; simpl; [exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_r))|].
            intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_r) Hnu_r) as [Hpre_r [Hent_r _]].
            change (level0_unit_clauses (kd_core kd_r) ++ active_irred_clauses db_f) with (F_irred_of kd_fin).
            rewrite HF_fin; refine (conj Hpre_r (conj _ (reason_inv_level0 kd_fin Hcwf_r Hlvl_r))).
            intros j Hj Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj; rewrite (Hcl_f j Hj); exact (Hent_r j Hj Hgj). }
          assert (Heq_fin : InprocessingModel.equiv_cnf (F_irred_of kd1) (F_irred_of kd_fin))
            by (intros V; rewrite HF_fin; exact (Heq_r V)).
          destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
          pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                        idt1 idt.(id_scratch) kd_fin Hact1 Hpu1 Hku1 Hinv_fin
                        (eq_trans Hmv_r (eq_sym Hmv1)) Hnu_r Hlvl_r
                        (ltac:(rewrite Hmv1; intros v Hv Hpv; rewrite (Hel_r v); exact (Hp2_0 Hpu_f Hku_f v Hv Hpv)))
                        He_r (ltac:(rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact0))) Heq_fin) as Hact_fin.
          iApply ("HQ" $! rp (idt_update_kd_sc idt1 idt.(id_scratch) kd_fin)
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext] Hrp").
          -- unfold adv_eq_pass_post; simpl.
             refine (conj (conj Hmv_r (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                    (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                    (conj (f_equal kh_conflicts Hh_r) (conj (f_equal kh_restarts_rem Hh_r)
                    (conj (fun Hb => ltac:(congruence)) (fun _ => conj eq_refl (conj Hlvl_r eq_refl)))))))))))))))
                    (conj eq_refl (conj eq_refl (conj Hh_r (conj Ho_r (conj He_r
                    (conj (fun Hb => ltac:(congruence)) _))))))).
             intros _; refine (conj Hku_f (conj eq_refl (conj Hlvl_r (conj eq_refl (conj _ Hel_r))))).
             destruct Hsi_r as (Hs1 & Hs2 & Hs3); refine (conj Hs1 (conj Hs2 _)).
             intros j Hj Hgj; simpl in Hj, Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj;
               rewrite (Hcl_f j Hj); exact (Hs3 j Hj Hgj).
          -- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_fin.
        * intros rem_r'. unfold I_rnd.
          iDestruct 1 as (kd_r ch_b round (Hinv_r & Heq_r & Hmv_r & Hnu_r & Hlvl_r & Hprop_r & Hel_r & Hh_r & Ho_r & He_r & Hnc_r & Hrnd_b & Hch_tsz & Hsimp_r & _ & Hrem_r))
            "(#Hm_r & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_r & Hrest_sr)".
          iStep (wp_op_local_bool_only inc_tu _ "changed"%pstring ch_p 1 ch_b) with "Hch"; [reflexivity|].
          iIntros (ft_r Hft_r) "Hch".
          destruct ch_b.
          -- iExists true. iSplitR; [done|].
             pose proof (Hch_tsz eq_refl) as Hrnd_le_tsz.
             pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv_r)) as Htsz_r_b; rewrite Hmv_r in Htsz_r_b.
             assert (Hrnd_lt_mr : round < N + 1) by lia.
             assert (Hrnd_ib  : int_bound round)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hrnd1_ib : int_bound (round + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (round >= N + 1))
                       (rnd_p |-> primR Tint 1$m (Vint round) ** mr_p |-> primR Tint 1$m (Vint (N + 1))))
               with "Hrnd Hmr";
               [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hrnd_ib | exact HN1_ib | solve_cmp] |].
             iSplit; [iIntros (Hrnd_ge) "[Hrnd Hmr]"; apply bool_decide_eq_true in Hrnd_ge; lia|].
             iIntros (_) "[Hrnd Hmr]".
             iStep (wp_stmt_op_local_const inc_tu _ "round"%pstring Badd) with "Hrnd";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hrnd_ib | exact int_bound_1 | exact Hrnd1_ib | reflexivity |].
             iIntros "Hrnd".
             iStep (wp_stmt_set_local_bool inc_tu _ "changed"%pstring) with "Hch";
               [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hch".
             iEval (unfold kernel_rawR, dbR) in "Hraw_r".
             iDestruct "Hraw_r" as "(Hkst & Hcore & Hheur & (Hnc_f & Hdb_r) & Hwatch & Hocc & Hext)".
             iEval (rewrite Hnc_r) in "Hnc_f".
             iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc_f"; [reflexivity|];
               iIntros (ncl_p) "Hk Hst Hkst Hnc_f Hncl".
             iEval (rewrite -Hnc_r) in "Hnc_f".
             iAssert (kernel_rawR kp 1 kd_r) with "[Hkst Hcore Hheur Hnc_f Hdb_r Hwatch Hocc Hext]" as "Hraw_r".
             { unfold kernel_rawR, dbR; iFrame. }
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (cid_p) "Hcid".
             set (I_cid := fun (rem_c : nat) =>
               (Exists (kd_c : KernelData) (cid : Z) (ch_c : bool),
                  [| cid = NC - Z.of_nat rem_c /\ 0 <= cid <= NC /\
                     KernelInv (F_kernel_active idt1) kd_c /\
                     InprocessingModel.equiv_cnf (F_irred_of kd1) (F_irred_of kd_c) /\
                     kd_c.(kd_core).(kc_max_var) = N /\
                     kd_c.(kd_core).(kc_unsat)   = false /\
                     kd_c.(kd_core).(kc_level)   = 0 /\
                     (forall v : Z, elim_of_core kd_c.(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) /\
                     kd_c.(kd_heur) = idt.(id_kd).(kd_heur) /\
                     kd_c.(kd_occ)  = idt.(id_kd).(kd_occ) /\
                     kd_c.(kd_ext)  = idt.(id_kd).(kd_ext) /\
                     kd_c.(kd_db).(kdb_num_clauses) = NC /\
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
                  denoteModule inc_tu **
                  cid_p  |-> primR Tint 1$m (Vint cid) **
                  ncl_p  |-> primR Tint 1$m (Vint NC) **
                  rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                  mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                  mv_p   |-> primR Tint 1$m (Vint N) **
                  ch_p   |-> primR Tbool 1$m (Vbool ch_c) **
                  one_p  |-> primR Tint 1$m (Vint 1) **
                  c0_p   |-> primR Tint 1$m (Vint c0_v) **
                  clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
                  ku0_p  |-> primR Tbool 1$m (Vbool false) **
                  this   |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                  this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                  this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                  kernel_rawR kp 1 kd_c **
                  Rest_sr)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cid (Z.to_nat NC)
                       with "[Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hraw_r Hrest_sr]").
             ++ unfold I_cid.
                iDestruct 1 as (kd_c cid ch_c (Hc_eq & _ & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hel_c & Hh_c & Ho_c & He_c & Hnc_c & Htsz_ge & Hch_true & Hch_false))
                  "(#Hm_c & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_c & Hrest_sr)".
                replace cid with NC in * by lia.
                iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 NC NC false)
                  with "Hcid Hncl";
                  [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
                iIntros (ft_c Hft_c) "[Hcid Hncl]". iSplitR; [done|].
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ ch_c (ch_p |-> primR Tbool 1$m (Vbool ch_c)))
                  with "Hch";
                  [intros ?; apply wp_op_local_bool_only; reflexivity |].
                iSplit.
                ** iIntros (Hch_t) "Hch"; subst ch_c.
                   pose proof (Hch_true eq_refl) as Htsz_inc.
                   iEval (unfold kernel_rawR, coreR) in "Hraw_c".
                   iDestruct "Hraw_c" as "(Hkst & (Hm & Hcore_c) & Hheur & Hdb & Hwatch & Hocc & Hext)".
                   iStep wp_stmt_k_rebuild_watches with "Hm_c Hk Hst Hkst Hm Hdb Hwatch";
                     [reflexivity | rewrite Hmv_c; exact HN_b | exact (kinv_db _ _ Hinv_c) |
                      exact (WatchWF_to_raw _ _ _ (kinv_watch _ _ Hinv_c)) |].
                   iIntros (db_rw w_rw (Hdb_rw & Hperm_rw & Hirr_rw & Hcl_rw & Hwwf_rw))
                     "Hk Hst Hkst Hm Hdb_rw Hw_rw".
                   destruct Hperm_rw as (Hnc_rw & Hcc_rw & _ & Hlc_rw & _ & _ & _ & Hg_rw & _).
                   set (kd_rw := {| kd_core := kd_c.(kd_core); kd_heur := kd_c.(kd_heur);
                                    kd_db := db_rw; kd_watch := w_rw;
                                    kd_occ := kd_c.(kd_occ); kd_ext := kd_c.(kd_ext) |}).
                   assert (HF_rw : F_irred_of kd_rw = F_irred_of kd_c)
                     by (unfold F_irred_of; simpl; rewrite Hirr_rw; reflexivity).
                   assert (Hinv_rw : KernelInv (F_kernel_active idt1) kd_rw).
                   { pose proof (kinv_core _ _ Hinv_c) as Hcwf_c.
                     pose proof (kinv_occ  _ _ Hinv_c) as Howf_c.
                     rewrite -Hnc_rw in Hcwf_c, Hwwf_rw; rewrite -Hcc_rw -Hlc_rw in Howf_c.
                     constructor; simpl;
                       [exact Hcwf_c | exact (kinv_heur _ _ Hinv_c) | exact Hdb_rw |
                        exact Hwwf_rw | exact Howf_c | exact (kinv_ext _ _ Hinv_c) |].
                     constructor; simpl; [exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_c))|].
                     intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_c) Hnu_c) as [Hpre_c [Hent_c _]].
                     change (level0_unit_clauses (kd_core kd_c) ++ active_irred_clauses db_rw) with (F_irred_of kd_rw).
                     rewrite HF_rw; refine (conj Hpre_c (conj _ (reason_inv_level0 kd_rw Hcwf_c Hlvl_c))).
                     intros j Hj Hgj; rewrite Hnc_rw in Hj; rewrite Hg_rw in Hgj; rewrite (Hcl_rw j Hj); exact (Hent_c j Hj Hgj). }
                   iAssert (kernel_rawR kp 1 kd_rw) with "[Hkst Hm Hcore_c Hheur Hdb_rw Hw_rw Hocc Hext]" as "Hraw_rw".
                   { unfold kernel_rawR, coreR; simpl; iFrame. }
                   iStep wp_decl_k_propagate with "Hm_c Hk Hst Hraw_rw";
                     [reflexivity | exact Hinv_rw | exact Hnu_c |].
                   iIntros (c1_p c1_v kd_p (Hinv_p & Hmv_p & Hnu_p & Hlvl_p & Htsz_p & _ & Hel_p & Hh_p & Ho_p & He_p & Hperm_p & _ & Heq_p & _ & Hc1_cases))
                     "Hk Hst Hraw_p Hc1".
                   destruct Hperm_p as (Hnc_p & _).
                   simpl in Hmv_p, Hlvl_p, Htsz_p, Hel_p, Hh_p, Ho_p, He_p, Hnc_p.
                   rewrite Hmv_c in Hmv_p; rewrite Hlvl_c in Hlvl_p;
                     rewrite Hh_c in Hh_p; rewrite Ho_c in Ho_p; rewrite He_c in He_p;
                     rewrite Hnc_rw Hnc_c in Hnc_p.
                   assert (Hib_c1 : int_bound c1_v)
                     by (destruct Hc1_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                   iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (c1_v >= 0))
                             (c1_p |-> primR Tint 1$m (Vint c1_v)))
                     with "Hc1";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_c1 | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (Hc1_ge) "Hc1". apply bool_decide_eq_true in Hc1_ge.
                       destruct Hc1_cases as [[-> _] | [Hc1_lo [Hc1_hi [Hc1_g Hc1_all]]]]; [lia|].
                       pose proof (inc_level0_falsified_clause_unsat _ kd_p c1_v Hinv_p Hnu_p Hlvl_p
                                     (conj Hc1_lo Hc1_hi) Hc1_g Hc1_all) as Huns_p.
                       pose proof (active_level0_unsat_preserves_inv F_Added C_pending CB_pending
                                     idt1 idt.(id_scratch) kd_p Hact1 Hpu1 Hinv_p
                                     (eq_trans Hmv_p (eq_sym Hmv1)) Hnu_p Hlvl_p
                                     (ltac:(rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact0))) Huns_p) as Hact_up.
                       iEval (unfold kernel_rawR, coreR) in "Hraw_p".
                       iDestruct "Hraw_p" as "(Hkst & (Hm & Hu & Hc_rp) & Hk_rp)".
                       iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hu"; [reflexivity|]; iIntros "Hk Hst Hkst Hu".
                       iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
                         [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
                       iApply wp_block_return_void; [reflexivity|].
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim c1_p c1_v);     [exact Logic.I | iFrame "Hc1"].
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim cid_p NC);      [exact Logic.I | iFrame "Hcid"].
                       iApply (Kdel_int_elim ncl_p NC);      [exact Logic.I | iFrame "Hncl"].
                       iApply Kseq_elim_ret_void. iApply Kloop_elim_ret_void. iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim rnd_p _);       [exact Logic.I | iFrame "Hrnd"].
                       iApply (Kdel_int_elim mr_p (N + 1));  [exact Logic.I | iFrame "Hmr"].
                       iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
                       iApply (Kdel_bool_elim ch_p true);    [exact Logic.I | iFrame "Hch"].
                       iApply (Kdel_int_elim one_p 1);       [exact Logic.I | iFrame "Hone"].
                       iApply (Kdel_int_elim c0_p c0_v);     [exact Logic.I | iFrame "Hc0"].
                       iApply (Kdel_int_elim clvl_p _);      [exact Logic.I | iFrame "Hclvl"].
                       iApply (Kdel_bool_elim ku0_p false);  [exact Logic.I | iFrame "Hku0"].
                       iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                       unfold Rest_sr, PostQ_sr.
                       iDestruct "Hrest_sr" as "(Hvc & Hac & Horig & Hprot & Hqry & Hscr & HQ)".
                       iApply ("HQ" $! rp (idt_set_both_unsat idt1 idt.(id_scratch) kd_p)
                                 with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hc_rp Hk_rp] Hrp").
                       +++ unfold adv_eq_pass_post; simpl.
                           refine (conj (conj Hmv_p (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                  (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                  (conj (f_equal kh_conflicts Hh_p) (conj (f_equal kh_restarts_rem Hh_p)
                                  (conj (fun _ => conj eq_refl eq_refl) (fun Hb => ltac:(discriminate)))))))))))))))
                                  (conj eq_refl (conj eq_refl (conj Hh_p (conj Ho_p (conj He_p
                                  (conj (fun _ => eq_refl) (fun Hb => ltac:(discriminate))))))))).
                       +++ unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_up.
                   --- iIntros (Hc1_lt) "Hc1". apply bool_decide_eq_false in Hc1_lt.
                       destruct Hc1_cases as [[_ Hprop_p] | [Hbad _]]; [|lia].
                       pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv_p)) as Htsz_pb.
                       rewrite Hmv_p in Htsz_pb.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim c1_p c1_v); [exact Logic.I | iFrame "Hc1"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim cid_p NC);  [exact Logic.I | iFrame "Hcid"].
                       iApply (Kdel_int_elim ncl_p NC);  [exact Logic.I | iFrame "Hncl"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kloop_elim_normal. iNext.
                       unfold I_rnd. iExists kd_p, true, (round + 1). iFrame "∗ #". iPureIntro.
                       refine (conj Hinv_p (conj _ (conj Hmv_p (conj Hnu_p (conj Hlvl_p (conj Hprop_p
                                (conj (fun v => eq_trans (Hel_p v) (Hel_c v))
                                (conj Hh_p (conj Ho_p (conj He_p (conj Hnc_p _))))))))))).
                       +++ intros V; rewrite HF_rw in Heq_p; exact (iff_trans (Heq_c V) (Heq_p V)).
                       +++ split; [lia | split; [intros _; lia | split; [intros Hbad; discriminate |
                             split; [intros ->; lia | lia]]]].
                ** iIntros (Hch_f) "Hch"; subst ch_c.
                   destruct (Hch_false eq_refl) as [Hc_eq_r Hall_simp].
                   assert (Hsimp_c : SimplifiedInv kd_c)
                     by (unfold SimplifiedInv; rewrite Hc_eq_r Hnc_c; exact (conj Hlvl_r (conj Hprop_r Hall_simp))).
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim cid_p NC); [exact Logic.I | iFrame "Hcid"].
                   iApply (Kdel_int_elim ncl_p NC); [exact Logic.I | iFrame "Hncl"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kloop_elim_normal. iNext.
                   unfold I_rnd. iExists kd_c, false, (round + 1). iFrame "∗ #". iPureIntro.
                   refine (conj Hinv_c (conj Heq_c (conj Hmv_c (conj Hnu_c (conj Hlvl_c
                            (conj (ltac:(rewrite Hc_eq_r; exact Hprop_r))
                            (conj Hel_c (conj Hh_c (conj Ho_c (conj He_c (conj Hnc_c _))))))))))).
                   split; [lia | split; [intros Hbad; discriminate |
                     split; [intros _; exact Hsimp_c | split; [intros _; reflexivity | lia]]]].
             ++ intros rem_c'. unfold I_cid.
                iDestruct 1 as (kd_c cid ch_c (Hc_eq & Hc_b & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hel_c & Hh_c & Ho_c & He_c & Hnc_c & Htsz_ge & Hch_true & Hch_false))
                  "(#Hm_c & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_c & Hrest_sr)".
                assert (Hcid_lt : 0 <= cid < NC) by lia.
                assert (Hcid_ib  : int_bound cid)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                pose proof (kinv_core _ _ Hinv_c) as Hcwf_c.
                pose proof (kinv_db   _ _ Hinv_c) as Hdbwf_c.
                rewrite Hmv_c in Hdbwf_c; rewrite Hnc_c in Hcwf_c.
                iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 cid NC true)
                  with "Hcid Hncl";
                  [reflexivity | reflexivity | exact Hcid_ib | exact Hnc_ib | solve_cmp |].
                iIntros (ft_c Hft_c) "[Hcid Hncl]". iExists true. iSplitR; [done|].
                set (db_c := kd_c.(kd_db)) in *.
                set (c_c  := kd_c.(kd_core)) in *.
                pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_c) as Hnc_b_c.
                pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_c) as Hcc_b_c.
                set (garb := z_nth db_c.(l_cl_garb) cid 1).
                assert (Hlk_garb : db_c.(l_cl_garb) !! Z.to_nat cid = Some garb)
                  by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_c); lia).
                assert (Hib_garb : int_bound garb)
                  by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_c) | pose proof (dbwf_len_garb _ _ _ Hdbwf_c); lia]).
                iEval (unfold kernel_rawR, dbR) in "Hraw_c".
                iDestruct "Hraw_c" as "(Hkst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext)".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
                iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                          (garb_p |-> primR Tint 1$m (Vint garb)))
                  with "Hgarb";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | solve_cmp] |].
                iSplit.
                ** iIntros (Hg_cond) "Hgarb". apply bool_decide_eq_true in Hg_cond.
                   assert (Hcid_c : 0 <= cid < db_c.(kdb_num_clauses)) by lia.
                   destruct (dbwf_active _ _ _ Hdbwf_c cid Hcid_c Hg_cond)
                     as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
                   set (off := z_nth db_c.(l_cl_off) cid 0) in *.
                   set (len := z_nth db_c.(l_cl_len) cid 0) in *.
                   set (orig_lits := db_c.(l_db_lits)) in *.
                   set (orig_cl   := clause_of_db db_c cid) in *.
                   pose proof (dbwf_len_lits _ _ _ Hdbwf_c) as Hllits_c; fold orig_lits in Hllits_c.
                   pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_c) as Hnl_b_c.
                   pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_c) as Hlc_b_c.
                   assert (Hlk_off : db_c.(l_cl_off) !! Z.to_nat cid = Some off)
                     by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf_c); lia).
                   assert (Hlk_len : db_c.(l_cl_len) !! Z.to_nat cid = Some len)
                     by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_c); lia).
                   assert (Hoff_ib : int_bound off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                   assert (Hlen_ib : int_bound len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |];
                     iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |];
                     iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
                   iApply (wp_decl_bool_const inc_tu); iIntros (drop_p) "Hdrop".
                   iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (wk_p) "Hwk".
                   iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ik_p) "Hik".
                   set (I_k := fun (rem_k : nat) =>
                     (Exists (ik wk : Z) (drop_b : bool) (lits_k : list Z),
                        [| ik = len - Z.of_nat rem_k /\ 0 <= ik <= len /\ 0 <= wk <= ik /\
                           Z.of_nat (length lits_k) = db_c.(kdb_lits_cap) /\
                           List.Forall int_bound lits_k /\
                           (forall idx : Z, 0 <= idx -> (idx < off \/ off + wk <= idx) ->
                              lits_k !! Z.to_nat idx = orig_lits !! Z.to_nat idx) /\
                           List.Forall (fun x => In x (z_slice orig_lits off ik) /\ assign_of_core c_c x = 0)
                                       (z_slice lits_k off wk) /\
                           (drop_b = false ->
                            NoDup (List.map SatModel.lit_var (z_slice lits_k off wk)) /\
                            forall x : Z, In x (z_slice orig_lits off ik) ->
                              In x (z_slice lits_k off wk) \/ assign_of_core c_c x = -1) /\
                           (drop_b = true ->
                            exists x : Z, In x orig_cl /\
                              (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) |] **
                        denoteModule inc_tu **
                        ik_p   |-> primR Tint 1$m (Vint ik) **
                        wk_p   |-> primR Tint 1$m (Vint wk) **
                        drop_p |-> primR Tbool 1$m (Vbool drop_b) **
                        len_p  |-> primR Tint 1$m (Vint len) **
                        off_p  |-> primR Tint 1$m (Vint off) **
                        garb_p |-> primR Tint 1$m (Vint garb) **
                        cid_p  |-> primR Tint 1$m (Vint cid) **
                        ncl_p  |-> primR Tint 1$m (Vint NC) **
                        rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                        mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                        mv_p   |-> primR Tint 1$m (Vint N) **
                        ch_p   |-> primR Tbool 1$m (Vbool ch_c) **
                        one_p  |-> primR Tint 1$m (Vint 1) **
                        c0_p   |-> primR Tint 1$m (Vint c0_v) **
                        clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
                        ku0_p  |-> primR Tbool 1$m (Vbool false) **
                        this   |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                        kp |-> structR kernel_cls 1$m **
                        coreR kp 1 c_c ** heurR kp 1 kd_c.(kd_heur) **
                        dbR kp 1 (db_replace_lits db_c lits_k) **
                        watchR kp 1 kd_c.(kd_watch) ** occR kp 1 kd_c.(kd_occ) ** extR kp 1 kd_c.(kd_ext) **
                        Rest_sr)%I).
                   iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_k (Z.to_nat len)
                             with "[Hik Hwk Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hrest_sr]").
                   --- unfold I_k.
                       iDestruct 1 as (ik wk drop_b lits_fin (Hk_eq & _ & Hwk_b & Hllits_f & Hiblits_f & Hout_f & Hfor_f & Hnd_f & Hdrop_wit))
                         "(#Hm_k & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hkst & Hcore & Hheur & Hdb_f & Hwatch & Hocc & Hext & Hrest_sr)".
                       replace ik with len in * by lia.
                       assert (Hout_len : forall idx : Z, 0 <= idx -> (idx < off \/ off + len <= idx) ->
                         lits_fin !! Z.to_nat idx = orig_lits !! Z.to_nat idx)
                         by (intros idx Hidx Hbd; apply (Hout_f idx Hidx); lia).
                       assert (Hwk_ib : int_bound wk) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 len len false)
                         with "Hik Hlen";
                         [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
                       iIntros (ft_k Hft_k) "[Hik Hlen]". iSplitR; [done|].
                       match goal with |- _ (wp_block _ ?rho_fc _ ?K_fc) =>
                         set (ρ_fc0 := rho_fc); set (K_fc0 := K_fc)
                       end.
                       assert (Hfinish_cid : forall (kd_next : KernelData) (ch_next : bool) (wk_fin : Z),
                         KernelInv (F_kernel_active idt1) kd_next ->
                         InprocessingModel.equiv_cnf (F_irred_of kd1) (F_irred_of kd_next) ->
                         kd_next.(kd_core).(kc_max_var) = N ->
                         kd_next.(kd_core).(kc_unsat)   = false ->
                         kd_next.(kd_core).(kc_level)   = 0 ->
                         (forall v : Z, elim_of_core kd_next.(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) ->
                         kd_next.(kd_heur) = idt.(id_kd).(kd_heur) ->
                         kd_next.(kd_occ)  = idt.(id_kd).(kd_occ) ->
                         kd_next.(kd_ext)  = idt.(id_kd).(kd_ext) ->
                         kd_next.(kd_db).(kdb_num_clauses) = NC ->
                         kd_r.(kd_core).(kc_trail_sz) <= kd_next.(kd_core).(kc_trail_sz) ->
                         (ch_next = true -> kd_r.(kd_core).(kc_trail_sz) + 1 <= kd_next.(kd_core).(kc_trail_sz)) ->
                         (ch_next = false ->
                          kd_next.(kd_core) = kd_r.(kd_core) /\
                          forall j : Z, 0 <= j < cid + 1 ->
                            z_nth kd_next.(kd_db).(l_cl_garb) j 1 = 0 ->
                            NoDup (List.map SatModel.lit_var (clause_of_db kd_next.(kd_db) j)) /\
                            List.Forall (fun l => assign_of_core kd_r.(kd_core) l = 0)
                                        (clause_of_db kd_next.(kd_db) j)) ->
                         denoteModule inc_tu **
                         ik_p   |-> primR Tint 1$m (Vint len) **
                         wk_p   |-> primR Tint 1$m (Vint wk_fin) **
                         drop_p |-> primR Tbool 1$m (Vbool drop_b) **
                         len_p  |-> primR Tint 1$m (Vint len) **
                         off_p  |-> primR Tint 1$m (Vint off) **
                         garb_p |-> primR Tint 1$m (Vint garb) **
                         cid_p  |-> primR Tint 1$m (Vint cid) **
                         ncl_p  |-> primR Tint 1$m (Vint NC) **
                         rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                         mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                         mv_p   |-> primR Tint 1$m (Vint N) **
                         ch_p   |-> primR Tbool 1$m (Vbool ch_next) **
                         one_p  |-> primR Tint 1$m (Vint 1) **
                         c0_p   |-> primR Tint 1$m (Vint c0_v) **
                         clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
                         ku0_p  |-> primR Tbool 1$m (Vbool false) **
                         this   |-> structR inc_cls 1$m **
                         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                         this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                         this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                         kernel_rawR kp 1 kd_next ** Rest_sr
                         |-- wp_block inc_tu ρ_fc0 [] K_fc0).
                       { unfold ρ_fc0, K_fc0.
                         intros kd_n ch_n wk_f Hinv_n Heq_n Hmv_n Hnu_n Hlvl_n Hel_n Hh_n Ho_n He_n Hnc_n Htsz_n Hcht_n Hchf_n.
                         iIntros "(#Hm_n & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_n & Hrest_sr)".
                         iApply wp_block_nil.
                         iApply (Kdel_int_elim ik_p len);      [exact Logic.I | iFrame "Hik"].
                         iApply (Kdel_int_elim wk_p wk_f);     [exact Logic.I | iFrame "Hwk"].
                         iApply (Kdel_bool_elim drop_p drop_b);[exact Logic.I | iFrame "Hdrop"].
                         iApply (Kdel_int_elim len_p len);     [exact Logic.I | iFrame "Hlen"].
                         iApply (Kdel_int_elim off_p off);     [exact Logic.I | iFrame "Hoff"].
                         iApply Kseq_elim_normal.
                         iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
                         iIntros "Hcid". iApply wp_block_nil.
                         iApply (Kdel_int_elim garb_p garb);   [exact Logic.I | iFrame "Hgarb"].
                         iApply Kloop_elim_normal. iNext.
                         unfold I_cid. iExists kd_n, (cid + 1), ch_n; iFrame "∗ #"; iPureIntro.
                         refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_n (conj Heq_n
                                  (conj Hmv_n (conj Hnu_n (conj Hlvl_n (conj Hel_n
                                  (conj Hh_n (conj Ho_n (conj He_n (conj Hnc_n
                                  (conj Htsz_n (conj Hcht_n Hchf_n)))))))))))))). }
                       iEval (unfold dbR) in "Hdb_f"; simpl.
                       iDestruct "Hdb_f" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                       iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ drop_b
                                 (drop_p |-> primR Tbool 1$m (Vbool drop_b)))
                         with "Hdrop";
                         [intros ?; apply wp_op_local_bool_only; reflexivity |].
                       iSplit.
                       +++ iIntros (Hdrop_t) "Hdrop".
                           destruct (inc_drop_compacted_clause_preserves_inv (F_kernel_active idt1) kd_c cid lits_fin
                                       Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hllits_f Hiblits_f Hout_len (Hdrop_wit Hdrop_t))
                             as [Hinv_dr [Heq_dr Hact_dr]].
                           iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone";
                             [reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |].
                           iIntros "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iApply (Hfinish_cid _ ch_c wk Hinv_dr (fun V => iff_trans (Heq_c V) (Heq_dr V))
                                     Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Htsz_ge Hch_true).
                           *** intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev].
                               split; [exact Hc_eq_r|].
                               intros j Hj Hg_j'; destruct (Hact_dr j ltac:(lia) Hg_j') as [Hne_jc [Hg_j Hcl_eq]].
                               rewrite Hcl_eq; exact (Hall_prev j ltac:(lia) Hg_j).
                           *** unfold kernel_rawR, dbR; simpl; iFrame "∗ #".
                       +++ iIntros (Hdrop_f) "Hdrop".
                           destruct (Hnd_f Hdrop_f) as [Hnd_wk Hcov_wk].
                           destruct (ksi_active _ _ (kinv_sem _ _ Hinv_c) Hnu_c) as [_ [Hdb_ent_c _]].
                           assert (Hent_wk : SatModel.entails (F_irred_of kd_c) (z_slice lits_fin off wk)).
                           { intros V HV.
                             unfold F_irred_of, SatModel.sat_cnf in HV.
                             pose proof (proj1 (Forall_app _ _ _) HV) as [HV_u _].
                             pose proof (Hdb_ent_c cid Hcid_c Hg_cond V HV) as Hsat_orig.
                             unfold SatModel.sat_clause in Hsat_orig |- *; rewrite !List.Exists_exists in Hsat_orig *.
                             destruct Hsat_orig as [x [Hx_in Hx_ev]].
                             destruct (Hcov_wk x Hx_in) as [Hx_wk | Hx_m1]; [exists x; exact (conj Hx_wk Hx_ev)|].
                             exfalso; rewrite List.Forall_forall in Hcl_v.
                             pose proof (proj1 (Hcl_v x Hx_in)) as Hvx; rewrite -Hmv_c in Hvx.
                             pose proof (inc_level0_false_lit_eval_false _ c_c x V Hcwf_c Hlvl_c Hvx Hx_m1 HV_u) as Hx_f.
                             congruence. }
                           assert (Hincl_wk : incl (z_slice lits_fin off wk) orig_cl)
                             by (intros x Hx; rewrite List.Forall_forall in Hfor_f; exact (proj1 (Hfor_f x Hx))).
                           iApply (wp_if_r_inc _ _ _ _ _ (bool_decide (wk = 0))
                                     (wk_p |-> primR Tint 1$m (Vint wk))
                                     with "[$Hwk Hik Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hrest_sr]");
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hwk_ib | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           *** iIntros (Hwk_0) "Hwk". apply bool_decide_eq_true in Hwk_0; subst wk.
                               assert (Hlits_orig : lits_fin = orig_lits).
                               { apply list_eq; intros ii.
                                 destruct (lt_dec ii (length orig_lits)) as [Hii | Hii];
                                   [replace ii with (Z.to_nat (Z.of_nat ii)) by lia; apply Hout_f; lia |
                                    rewrite !lookup_ge_None_2; [reflexivity | lia..]]. }
                               subst lits_fin.
                               assert (Hall_m1 : List.Forall (fun l => assign_of_core c_c l = -1) orig_cl).
                               { apply List.Forall_forall; intros x Hx.
                                 destruct (Hcov_wk x Hx) as [Hbad | Hx_m1]; [rewrite z_slice_0 in Hbad; contradiction | exact Hx_m1]. }
                               pose proof (inc_level0_falsified_clause_unsat _ kd_c cid Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hall_m1) as Huns_c.
                               pose proof (active_level0_unsat_preserves_inv F_Added C_pending CB_pending
                                             idt1 idt.(id_scratch) kd_c Hact1 Hpu1 Hinv_c
                                             (eq_trans Hmv_c (eq_sym Hmv1)) Hnu_c Hlvl_c
                                             (ltac:(rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact0))) Huns_c) as Hact_uc.
                               iApply wp_seq.
                               iEval (unfold coreR) in "Hcore".
                               iDestruct "Hcore" as "(Hm & Hu & Hc_rc)".
                               iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hu"; [reflexivity|]; iIntros "Hk Hst Hkst Hu".
                               iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
                                 [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
                               iApply wp_block_return_void; [reflexivity|].
                               iApply Kseq_elim_ret_void. unfold K_fc0.
                               iApply (Kdel_int_elim ik_p len);      [exact Logic.I | iFrame "Hik"].
                               iApply (Kdel_int_elim wk_p 0);        [exact Logic.I | iFrame "Hwk"].
                               iApply (Kdel_bool_elim drop_p drop_b);[exact Logic.I | iFrame "Hdrop"].
                               iApply (Kdel_int_elim len_p len);     [exact Logic.I | iFrame "Hlen"].
                               iApply (Kdel_int_elim off_p off);     [exact Logic.I | iFrame "Hoff"].
                               iApply Kseq_elim_ret_void.
                               iApply (Kdel_int_elim garb_p garb);   [exact Logic.I | iFrame "Hgarb"].
                               iApply Kloop_elim_ret_void. iApply Kseq_elim_ret_void.
                               iApply (Kdel_int_elim cid_p cid);     [exact Logic.I | iFrame "Hcid"].
                               iApply (Kdel_int_elim ncl_p NC);      [exact Logic.I | iFrame "Hncl"].
                               iApply Kseq_elim_ret_void. iApply Kloop_elim_ret_void. iApply Kseq_elim_ret_void.
                               iApply (Kdel_int_elim rnd_p _);       [exact Logic.I | iFrame "Hrnd"].
                               iApply (Kdel_int_elim mr_p (N + 1));  [exact Logic.I | iFrame "Hmr"].
                               iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
                               iApply (Kdel_bool_elim ch_p ch_c);    [exact Logic.I | iFrame "Hch"].
                               iApply (Kdel_int_elim one_p 1);       [exact Logic.I | iFrame "Hone"].
                               iApply (Kdel_int_elim c0_p c0_v);     [exact Logic.I | iFrame "Hc0"].
                               iApply (Kdel_int_elim clvl_p _);      [exact Logic.I | iFrame "Hclvl"].
                               iApply (Kdel_bool_elim ku0_p false);  [exact Logic.I | iFrame "Hku0"].
                               iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                               unfold Rest_sr, PostQ_sr.
                               iDestruct "Hrest_sr" as "(Hvc & Hac & Horig & Hprot & Hqry & Hscr & HQ)".
                               iApply ("HQ" $! rp (idt_set_both_unsat idt1 idt.(id_scratch) kd_c)
                                         with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hc_rc Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext] Hrp").
                               ---- unfold adv_eq_pass_post; simpl.
                                    refine (conj (conj Hmv_c (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                           (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                           (conj (f_equal kh_conflicts Hh_c) (conj (f_equal kh_restarts_rem Hh_c)
                                           (conj (fun _ => conj eq_refl eq_refl) (fun Hb => ltac:(discriminate)))))))))))))))
                                           (conj eq_refl (conj eq_refl (conj Hh_c (conj Ho_c (conj He_c
                                           (conj (fun _ => eq_refl) (fun Hb => ltac:(discriminate))))))))).
                               ---- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR, dbR; simpl; iFrame; iPureIntro; exact Hact_uc.
                           *** iIntros (Hwk_nz) "Hwk". apply bool_decide_eq_false in Hwk_nz.
                               iApply (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (wk = 1))
                                         (wk_p |-> primR Tint 1$m (Vint wk))
                                         with "[$Hwk Hik Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hrest_sr]");
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hwk_ib | exact int_bound_1 | solve_cmp] |].
                               iSplit.
                               ---- iIntros (Hwk_1) "Hwk". apply bool_decide_eq_true in Hwk_1; subst wk.
                                    set (u := z_nth lits_fin off 0).
                                    assert (Hlk_u : lits_fin !! Z.to_nat off = Some u) by (apply lookup_lt_z_nth; lia).
                                    rewrite !(inc_z_slice_1 lits_fin off u Hoff_ge Hlk_u) in Hfor_f Hent_wk.
                                    inversion Hfor_f as [| x0_f l0_f [Hu_in Hu_a0] _]; subst x0_f l0_f.
                                    rewrite List.Forall_forall in Hcl_v.
                                    destruct (Hcl_v u Hu_in) as [Hvu Hel_u].
                                    destruct (inc_unit_compacted_clause_assign_preserves_inv (F_kernel_active idt1) kd_c cid u lits_fin
                                                Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hu_in Hu_a0 Hent_wk Hllits_f Hiblits_f Hout_len)
                                      as [Hinv_u [Heq_u Hact_u]].
                                    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hoff";
                                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_u |];
                                      iIntros (u_p) "Hk Hst Hkst Hplits Hllits Hoff Hu_l".
                                    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone";
                                      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |];
                                      iIntros "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone".
                                    iStep wp_decl_k_val with "Hm_k Hk Hst Hkst Hcore Hu_l";
                                      [discriminate | reflexivity | reflexivity | exact Hcwf_c | rewrite Hmv_c; exact Hvu |];
                                      iIntros (uv_p) "Hk Hst Hkst Hcore Hu_l Huv".
                                    iEval (rewrite Hu_a0) in "Huv".
                                    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ false
                                              (uv_p |-> primR Tint 1$m (Vint 0)))
                                      with "Huv";
                                      [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | solve_cmp] |].
                                    iSplit; [iIntros (Hbad); discriminate | iIntros (_) "Huv"].
                                    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ true
                                              (uv_p |-> primR Tint 1$m (Vint 0)))
                                      with "Huv";
                                      [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | solve_cmp] |].
                                    iSplit; [|iIntros (Hbad); discriminate].
                                    iIntros (_) "Huv".
                                    iStep wp_stmt_k_assign_lit_neg1 with "Hm_k Hk Hst Hkst Hcore Hu_l";
                                      [reflexivity | reflexivity | exact Hcwf_c | rewrite Hmv_c; exact Hvu | exact Hel_u | exact Hu_a0 |];
                                      iIntros "Hk Hst Hkst Hc_u Hu_l".
                                    iStep (wp_stmt_set_local_bool inc_tu _ "changed"%pstring) with "Hch";
                                      [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hch".
                                    iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim uv_p 0); [exact Logic.I | iFrame "Huv"].
                                    iApply (Kdel_int_elim u_p u);  [exact Logic.I | iFrame "Hu_l"].
                                    iApply Kseq_elim_normal.
                                    iApply (Hfinish_cid _ true 1 Hinv_u (fun V => iff_trans (Heq_c V) (Heq_u V))
                                              Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c);
                                      [simpl; lia | intros _; simpl; lia | intros Hbad; discriminate |
                                       unfold kernel_rawR, dbR; simpl; iFrame "∗ #"].
                               ---- iIntros (Hwk_ne1) "Hwk". apply bool_decide_eq_false in Hwk_ne1.
                                    assert (Hwk_2 : 2 <= wk <= len) by lia.
                                    assert (Hout_sh : forall idx : Z,
                                      (0 <= idx < off \/ off + wk <= idx < db_c.(kdb_lits_cap)) ->
                                      lits_fin !! Z.to_nat idx = orig_lits !! Z.to_nat idx)
                                      by (intros idx Hbd; apply Hout_f; lia).
                                    destruct (inc_shorten_compacted_clause_preserves_inv (F_kernel_active idt1) kd_c cid wk lits_fin
                                                Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hwk_2 Hllits_f Hiblits_f Hout_sh Hincl_wk Hent_wk)
                                      as [Hinv_sh [Heq_sh [Hcl_cid_sh Hcl_oth_sh]]].
                                    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplen Hllen Hcid Hwk";
                                      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_len |];
                                      iIntros "Hk Hst Hkst Hplen Hllen Hcid Hwk".
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply (Hfinish_cid _ ch_c wk Hinv_sh (fun V => iff_trans (Heq_c V) (Heq_sh V))
                                              Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Htsz_ge Hch_true).
                                    ++++ intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev].
                                         split; [exact Hc_eq_r|].
                                         intros j Hj Hg_j.
                                         destruct (Z.eq_dec j cid) as [-> | Hne_jc].
                                         **** change (clause_of_db _ cid) with
                                                (clause_of_db {| kdb_num_clauses := db_c.(kdb_num_clauses); kdb_clause_cap := db_c.(kdb_clause_cap); kdb_num_lits := db_c.(kdb_num_lits); kdb_lits_cap := db_c.(kdb_lits_cap); p_cl_off := db_c.(p_cl_off); l_cl_off := db_c.(l_cl_off); p_cl_len := db_c.(p_cl_len); l_cl_len := <[Z.to_nat cid := wk]> db_c.(l_cl_len); p_cl_red := db_c.(p_cl_red); l_cl_red := db_c.(l_cl_red); p_cl_garb := db_c.(p_cl_garb); l_cl_garb := db_c.(l_cl_garb); p_cl_glue := db_c.(p_cl_glue); l_cl_glue := db_c.(l_cl_glue); p_cl_pos := db_c.(p_cl_pos); l_cl_pos := db_c.(l_cl_pos); p_remap := db_c.(p_remap); l_remap := db_c.(l_remap); p_db_lits := db_c.(p_db_lits); l_db_lits := lits_fin |} cid).
                                              rewrite Hcl_cid_sh; split; [exact Hnd_wk|].
                                              eapply List.Forall_impl; [|exact Hfor_f]; intros l [_ Hal0]; rewrite -Hc_eq_r; exact Hal0.
                                         **** change (clause_of_db _ j) with
                                                (clause_of_db {| kdb_num_clauses := db_c.(kdb_num_clauses); kdb_clause_cap := db_c.(kdb_clause_cap); kdb_num_lits := db_c.(kdb_num_lits); kdb_lits_cap := db_c.(kdb_lits_cap); p_cl_off := db_c.(p_cl_off); l_cl_off := db_c.(l_cl_off); p_cl_len := db_c.(p_cl_len); l_cl_len := <[Z.to_nat cid := wk]> db_c.(l_cl_len); p_cl_red := db_c.(p_cl_red); l_cl_red := db_c.(l_cl_red); p_cl_garb := db_c.(p_cl_garb); l_cl_garb := db_c.(l_cl_garb); p_cl_glue := db_c.(p_cl_glue); l_cl_glue := db_c.(l_cl_glue); p_cl_pos := db_c.(p_cl_pos); l_cl_pos := db_c.(l_cl_pos); p_remap := db_c.(p_remap); l_remap := db_c.(l_remap); p_db_lits := db_c.(p_db_lits); l_db_lits := lits_fin |} j).
                                              rewrite (Hcl_oth_sh j ltac:(lia) Hne_jc Hg_j); exact (Hall_prev j ltac:(lia) Hg_j).
                                    ++++ unfold kernel_rawR, dbR; simpl; iFrame "∗ #".
                   --- intros rem_k'. unfold I_k.
                       iDestruct 1 as (ik wk drop_b lits_k (Hk_eq & Hk_b & Hwk_b & Hllits_k & Hiblits_k & Hout_k & Hfor_k & Hnd_k & Hdrop_wit))
                         "(#Hm_k & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hkst & Hcore & Hheur & Hdb_k & Hwatch & Hocc & Hext & Hrest_sr)".
                       assert (Hik_lt : 0 <= ik < len) by lia.
                       assert (Hik_ib  : int_bound ik)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hik1_ib : int_bound (ik + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hwk_ib  : int_bound wk)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hwk1_ib : int_bound (wk + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 ik len true)
                         with "Hik Hlen";
                         [reflexivity | reflexivity | exact Hik_ib | exact Hlen_ib | solve_cmp |].
                       iIntros (ft_k Hft_k) "[Hik Hlen]". iExists true. iSplitR; [done|].
                       set (src := off + ik).
                       set (lit := z_nth orig_lits src 0).
                       assert (Hlk_orig_lit : orig_lits !! Z.to_nat src = Some lit)
                         by (apply lookup_lt_z_nth; unfold src; lia).
                       assert (Hlk_k_lit : lits_k !! Z.to_nat src = Some lit)
                         by (rewrite (Hout_k src ltac:(unfold src; lia) (or_intror ltac:(unfold src; lia))); exact Hlk_orig_lit).
                       assert (Hlit_in_orig : In lit orig_cl)
                         by exact (lookup_in_z_slice orig_lits off len ik lit Hoff_ge Hik_lt Hlk_orig_lit).
                       pose proof Hcl_v as Hcl_v'; rewrite List.Forall_forall in Hcl_v'.
                       pose proof (proj1 (Hcl_v' lit Hlit_in_orig)) as Hv_lit.
                       assert (Hib_src  : int_bound src)    by (unfold src, int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_lit  : int_bound lit)    by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hib_nlit : int_bound (-lit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       set (lv := assign_of_core c_c lit).
                       pose proof (proj1 (cwf_vals_sym _ _ Hcwf_c lit ltac:(rewrite Hmv_c; exact Hv_lit))) as Hlv_tri; fold lv in Hlv_tri.
                       assert (Hib_lv : int_bound lv)
                         by (destruct Hlv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                       assert (Hpref_snoc : z_slice orig_lits off (ik + 1) = z_slice orig_lits off ik ++ [lit])
                         by exact (z_slice_snoc orig_lits off ik lit Hoff_ge ltac:(lia) Hlk_orig_lit).
                       iStep (wp_decl_int_op_vars inc_tu _ "src"%pstring "off"%pstring "idx_k"%pstring Badd)
                         with "Hoff Hik";
                         [discriminate | discriminate | reflexivity | reflexivity |
                          exact Hoff_ib | exact Hik_ib | exact Hib_src | reflexivity |];
                         iIntros (src_p) "Hoff Hik Hsrc".
                       iEval (unfold dbR) in "Hdb_k"; simpl.
                       iDestruct "Hdb_k" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hsrc";
                         [discriminate | reflexivity | reflexivity | unfold src; lia | exact Hlk_k_lit |];
                         iIntros (lit_p) "Hk Hst Hkst Hplits Hllits Hsrc Hlit".
                       iStep wp_decl_k_val with "Hm_k Hk Hst Hkst Hcore Hlit";
                         [discriminate | reflexivity | reflexivity | exact Hcwf_c | rewrite Hmv_c; exact Hv_lit |];
                         iIntros (lv_p) "Hk Hst Hkst Hcore Hlit Hlv".
                       iStep (wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (lv > 0))
                                 (lv_p |-> primR Tint 1$m (Vint lv)))
                         with "Hlv";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_lv | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (Hlv_gt) "Hlv". apply bool_decide_eq_true in Hlv_gt.
                           assert (Hal_1 : assign_of_core c_c lit = 1)
                             by (unfold lv in Hlv_gt; destruct Hlv_tri as [He | [He | He]]; lia).
                           iStep (wp_stmt_set_local_bool inc_tu _ "drop_clause"%pstring) with "Hdrop";
                             [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hdrop".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |];
                             iIntros "Hik".
                           iApply wp_block_nil.
                           iApply (Kdel_int_elim lv_p lv);   [exact Logic.I | iFrame "Hlv"].
                           iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
                           iApply (Kdel_int_elim src_p src); [exact Logic.I | iFrame "Hsrc"].
                           iApply Kloop_elim_normal. iNext.
                           unfold I_k, dbR; simpl. iExists (ik + 1), wk, true, lits_k; iFrame "∗ #"; iPureIntro.
                           refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllits_k
                                    (conj Hiblits_k (conj Hout_k (conj _ (conj (fun Hb => ltac:(discriminate)) _)))))))).
                           *** rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                 intros x [Hx Ha0]; split; [apply in_or_app; left; exact Hx | exact Ha0].
                           *** intros _; exists lit; exact (conj Hlit_in_orig (or_introl Hal_1)).
                       +++ iIntros (Hlv_le) "Hlv". apply bool_decide_eq_false in Hlv_le.
                           iApply (wp_if_then_r_inc _ _ _ _ _ (bool_decide (lv = 0))
                                     (lv_p |-> primR Tint 1$m (Vint lv))
                                     with "[$Hlv Hik Hwk Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hsrc Hlit Hrest_sr]");
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_lv | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           *** iIntros (Hlv_0) "Hlv". apply bool_decide_eq_true in Hlv_0.
                               assert (Hal_0 : assign_of_core c_c lit = 0) by exact Hlv_0.
                               iApply (wp_decl_bool_const inc_tu); iIntros (dup_p) "Hdup".
                               iStep wp_decl_int_neg_var with "Hlit";
                                 [discriminate | reflexivity | exact Hib_lit | exact Hib_nlit |];
                                 iIntros (nlit_p) "Hlit Hnlit".
                               iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (m_p) "Hm_loc".
                               set (OutF_m :=
                                 (lv_p   |-> primR Tint 1$m (Vint lv) **
                                  src_p  |-> primR Tint 1$m (Vint src) **
                                  ik_p   |-> primR Tint 1$m (Vint ik) **
                                  len_p  |-> primR Tint 1$m (Vint len) **
                                  garb_p |-> primR Tint 1$m (Vint garb) **
                                  cid_p  |-> primR Tint 1$m (Vint cid) **
                                  ncl_p  |-> primR Tint 1$m (Vint NC) **
                                  rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                                  mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                                  mv_p   |-> primR Tint 1$m (Vint N) **
                                  ch_p   |-> primR Tbool 1$m (Vbool ch_c) **
                                  one_p  |-> primR Tint 1$m (Vint 1) **
                                  c0_p   |-> primR Tint 1$m (Vint c0_v) **
                                  clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
                                  ku0_p  |-> primR Tbool 1$m (Vbool false) **
                                  this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                                  this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                                  coreR kp 1 c_c ** heurR kp 1 kd_c.(kd_heur) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db_c.(kdb_num_clauses)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db_c.(kdb_clause_cap)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db_c.(kdb_num_lits)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db_c.(kdb_lits_cap)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_off)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_len)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_red)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_garb)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_glue)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_pos)) **
                                  kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_remap)) **
                                  int_arrR 1 db_c.(p_cl_off) db_c.(l_cl_off) **
                                  int_arrR 1 db_c.(p_cl_len) db_c.(l_cl_len) **
                                  int_arrR 1 db_c.(p_cl_red) db_c.(l_cl_red) **
                                  int_arrR 1 db_c.(p_cl_garb) db_c.(l_cl_garb) **
                                  int_arrR 1 db_c.(p_cl_glue) db_c.(l_cl_glue) **
                                  int_arrR 1 db_c.(p_cl_pos) db_c.(l_cl_pos) **
                                  int_arrR 1 db_c.(p_remap) db_c.(l_remap) **
                                  watchR kp 1 kd_c.(kd_watch) ** occR kp 1 kd_c.(kd_occ) ** extR kp 1 kd_c.(kd_ext) **
                                  Rest_sr)%I).
                               set (I_m := fun (rem_m : nat) =>
                                 (Exists (m_idx : Z) (dup_b drop_m : bool),
                                    [| m_idx = wk - Z.of_nat rem_m /\ 0 <= m_idx <= wk /\
                                       (drop_m = true -> exists x : Z, In x orig_cl /\ (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) /\
                                       (drop_m = false -> drop_b = false /\ forall j : Z, 0 <= j < m_idx -> z_nth lits_k (off + j) 0 <> -lit) /\
                                       (dup_b = true <-> exists j : Z, 0 <= j < m_idx /\ z_nth lits_k (off + j) 0 = lit) |] **
                                    denoteModule inc_tu **
                                    m_p    |-> primR Tint 1$m (Vint m_idx) **
                                    nlit_p |-> primR Tint 1$m (Vint (-lit)) **
                                    dup_p  |-> primR Tbool 1$m (Vbool dup_b) **
                                    drop_p |-> primR Tbool 1$m (Vbool drop_m) **
                                    lit_p  |-> primR Tint 1$m (Vint lit) **
                                    wk_p   |-> primR Tint 1$m (Vint wk) **
                                    off_p  |-> primR Tint 1$m (Vint off) **
                                    this   |-> structR inc_cls 1$m **
                                    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                    kp     |-> structR kernel_cls 1$m **
                                    kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_db_lits)) **
                                    int_arrR 1 db_c.(p_db_lits) lits_k **
                                    OutF_m)%I).
                               iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_m (Z.to_nat wk)
                                         with "[Hm_loc Hnlit Hdup Hdrop Hlv Hlit Hsrc Hik Hwk Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hrest_sr]").
                               ---- unfold I_m, OutF_m.
                                    iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & _ & Hdrm_t & Hdrm_f & Hdup_iff))
                                      "(#Hm_m & Hm_loc & Hnlit & Hdup & Hdrop & Hlit & Hwk & Hoff & Hst & Hk & Hkst & Hplits & Hllits & Hlv & Hsrc & Hik & Hlen & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hpu & Hal & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch & Hocc & Hext & Hrest_sr)".
                                    replace m_idx with wk in * by lia.
                                    iStep (wp_cmp_locals inc_tu _ Blt "m"%pstring "write_k"%pstring m_p wk_p 1 1 wk wk false)
                                      with "Hm_loc Hwk";
                                      [reflexivity | reflexivity | exact Hwk_ib | exact Hwk_ib | solve_cmp |].
                                    iIntros (ft_m Hft_m) "[Hm_loc Hwk]". iSplitR; [done|].
                                    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (negb dup_b)
                                              (dup_p |-> primR Tbool 1$m (Vbool dup_b)))
                                      with "Hdup";
                                      [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
                                    iSplit.
                                    ++++ iIntros (Hndup) "Hdup".
                                         destruct dup_b; [discriminate | clear Hndup].
                                         set (dst := off + wk).
                                         assert (Hib_dst : int_bound dst) by (unfold dst, int_bound, MAX_ARENA_CAP in *; lia).
                                         assert (Hlk_dst : lits_k !! Z.to_nat dst = Some (z_nth lits_k dst 0))
                                           by (apply lookup_lt_z_nth; unfold dst; lia).
                                         iStep (wp_decl_int_op_vars inc_tu _ "dst"%pstring "off"%pstring "write_k"%pstring Badd)
                                           with "Hoff Hwk";
                                           [discriminate | discriminate | reflexivity | reflexivity |
                                            exact Hoff_ib | exact Hwk_ib | exact Hib_dst | reflexivity |];
                                           iIntros (dst_p) "Hoff Hwk Hdst".
                                         iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplits Hllits Hdst Hlit";
                                           [reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |];
                                           iIntros "Hk Hst Hkst Hplits Hllits Hdst Hlit".
                                         iStep (wp_stmt_op_local_const inc_tu _ "write_k"%pstring Badd) with "Hwk";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hwk_ib | exact int_bound_1 | exact Hwk1_ib | reflexivity |];
                                           iIntros "Hwk".
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim dst_p dst);      [exact Logic.I | iFrame "Hdst"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply (Kdel_int_elim m_p wk);         [exact Logic.I | iFrame "Hm_loc"].
                                         iApply (Kdel_int_elim nlit_p (-lit));  [exact Logic.I | iFrame "Hnlit"].
                                         iApply (Kdel_bool_elim dup_p false);   [exact Logic.I | iFrame "Hdup"].
                                         iApply Kseq_elim_normal.
                                         iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |];
                                           iIntros "Hik".
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim lv_p lv);        [exact Logic.I | iFrame "Hlv"].
                                         iApply (Kdel_int_elim lit_p lit);      [exact Logic.I | iFrame "Hlit"].
                                         iApply (Kdel_int_elim src_p src);      [exact Logic.I | iFrame "Hsrc"].
                                         iApply Kloop_elim_normal. iNext.
                                         set (lits_next := <[Z.to_nat dst := lit]> lits_k).
                                         assert (Hsl_next : z_slice lits_next off (wk + 1) = z_slice lits_k off wk ++ [lit]).
                                         { unfold lits_next.
                                           rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> lits_k) off wk lit Hoff_ge ltac:(lia));
                                             [|unfold dst; apply list_lookup_insert_eq; lia].
                                           rewrite (z_slice_insert_outside lits_k off wk dst lit Hoff_ge ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
                                           reflexivity. }
                                         unfold I_k, dbR; simpl. iExists (ik + 1), (wk + 1), drop_m, lits_next; iFrame "∗ #"; iPureIntro.
                                         refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                  (conj (ltac:(unfold lits_next; rewrite length_insert; exact Hllits_k))
                                                  (conj (Forall_insert_Z _ _ _ _ Hiblits_k Hib_lit) (conj _ (conj _ (conj _ Hdrm_t)))))))).
                                         **** intros idx Hidx Hout_n; unfold lits_next; rewrite list_lookup_insert_ne;
                                                [apply (Hout_k idx Hidx); lia | unfold dst; lia].
                                         **** rewrite Hsl_next Hpref_snoc; apply Forall_app; split.
                                              ----- eapply List.Forall_impl; [|exact Hfor_k];
                                                      intros x [Hx Ha0]; split; [apply in_or_app; left; exact Hx | exact Ha0].
                                              ----- constructor; [split; [apply in_or_app; right; left; reflexivity | exact Hal_0] | constructor].
                                         **** intros Hdrm0.
                                              destruct (Hdrm_f Hdrm0) as [Hdrb0 Hno_neg].
                                              destruct (Hnd_k Hdrb0) as [Hnd_prev Hcov_prev].
                                              rewrite Hsl_next Hpref_snoc List.map_app.
                                              split.
                                              ----- assert (Hnvar : ~ In (SatModel.lit_var lit) (List.map SatModel.lit_var (z_slice lits_k off wk))).
                                                    { intros Hin_map.
                                                      apply in_map_iff in Hin_map as [x [Hvar_eq Hx_in]].
                                                      destruct (z_slice_in_lookup lits_k off wk x Hoff_ge ltac:(lia) Hx_in)
                                                        as [j0 [Hj0 Hlk_j0]].
                                                      pose proof (z_nth_lookup lits_k (off + j0) 0 x ltac:(lia) Hlk_j0) as Hz_j0.
                                                      rewrite List.Forall_forall in Hfor_k.
                                                      pose proof (proj1 (Hfor_k x Hx_in)) as Hx_pref.
                                                      destruct (z_slice_in_lookup orig_lits off ik x Hoff_ge ltac:(lia) Hx_pref)
                                                        as [j1 [Hj1 Hlk_j1]].
                                                      pose proof (lookup_in_z_slice orig_lits off len j1 x Hoff_ge ltac:(lia) Hlk_j1) as Hx_orig.
                                                      pose proof (proj1 (Hcl_v' x Hx_orig)) as Hvx.
                                                      destruct (InprocessingModel.lit_var_eq_cases x lit (proj1 Hvx) (proj1 Hv_lit) Hvar_eq)
                                                        as [-> | ->].
                                                      + assert (Hdup_t : false = true)
                                                          by (apply (proj2 Hdup_iff); exists j0; exact (conj Hj0 Hz_j0)); discriminate.
                                                      + exact (Hno_neg j0 Hj0 Hz_j0). }
                                                    { clear -Hnd_prev Hnvar.
                                                      induction Hnd_prev as [|a xs Hna Hnd IH]; simpl in *.
                                                      + constructor; [intros Hbad; inversion Hbad | constructor].
                                                      + constructor.
                                                        * intros Hin; apply in_app_or in Hin as [Hin | [<- | []]];
                                                            [exact (Hna Hin) | apply Hnvar; left; reflexivity].
                                                        * apply IH; intros Hy; apply Hnvar; right; exact Hy. }
                                              ----- intros x Hx; apply in_app_or in Hx as [Hx_old | [<- | []]];
                                                      [destruct (Hcov_prev x Hx_old) as [Hx_w | Hx_m1];
                                                         [left; apply in_or_app; left; exact Hx_w | right; exact Hx_m1] |
                                                       left; apply in_or_app; right; left; reflexivity].
                                    ++++ iIntros (Hndup) "Hdup".
                                         destruct dup_b; [clear Hndup | discriminate].
                                         destruct (proj1 Hdup_iff eq_refl) as [j0 [Hj0 Hz_j0]].
                                         assert (Hlit_in_wk : In lit (z_slice lits_k off wk))
                                           by (apply (lookup_in_z_slice lits_k off wk j0 lit Hoff_ge Hj0); rewrite -Hz_j0; apply lookup_lt_z_nth; lia).
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim m_p wk);        [exact Logic.I | iFrame "Hm_loc"].
                                         iApply (Kdel_int_elim nlit_p (-lit)); [exact Logic.I | iFrame "Hnlit"].
                                         iApply (Kdel_bool_elim dup_p true);   [exact Logic.I | iFrame "Hdup"].
                                         iApply Kseq_elim_normal.
                                         iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |];
                                           iIntros "Hik".
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim lv_p lv);       [exact Logic.I | iFrame "Hlv"].
                                         iApply (Kdel_int_elim lit_p lit);     [exact Logic.I | iFrame "Hlit"].
                                         iApply (Kdel_int_elim src_p src);     [exact Logic.I | iFrame "Hsrc"].
                                         iApply Kloop_elim_normal. iNext.
                                         unfold I_k, dbR; simpl. iExists (ik + 1), wk, drop_m, lits_k; iFrame "∗ #"; iPureIntro.
                                         refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                  (conj Hllits_k (conj Hiblits_k (conj Hout_k (conj _ (conj _ Hdrm_t)))))))).
                                         **** rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                                intros x [Hx Ha0]; split; [apply in_or_app; left; exact Hx | exact Ha0].
                                         **** intros Hdrm0; destruct (Hdrm_f Hdrm0) as [Hdrb0 _]; destruct (Hnd_k Hdrb0) as [Hnd_prev Hcov_prev].
                                              split; [exact Hnd_prev|].
                                              rewrite Hpref_snoc; intros x Hx; apply in_app_or in Hx as [Hx_old | [<- | []]];
                                                [exact (Hcov_prev x Hx_old) | left; exact Hlit_in_wk].
                               ---- intros rem_m'. unfold I_m.
                                    iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & Hm_b & Hdrm_t & Hdrm_f & Hdup_iff))
                                      "(#Hm_m & Hm_loc & Hnlit & Hdup & Hdrop & Hlit & Hwk & Hoff & Hst & Hk & Hkst & Hplits & Hllits & Hout_m)".
                                    assert (Hm_lt : 0 <= m_idx < wk) by lia.
                                    assert (Hm_ib  : int_bound m_idx)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                    assert (Hm1_ib : int_bound (m_idx + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                    iStep (wp_cmp_locals inc_tu _ Blt "m"%pstring "write_k"%pstring m_p wk_p 1 1 m_idx wk true)
                                      with "Hm_loc Hwk";
                                      [reflexivity | reflexivity | exact Hm_ib | exact Hwk_ib | solve_cmp |].
                                    iIntros (ft_m Hft_m) "[Hm_loc Hwk]". iExists true. iSplitR; [done|].
                                    set (prev_pos := off + m_idx).
                                    set (prev := z_nth lits_k prev_pos 0).
                                    assert (Hib_pp   : int_bound prev_pos) by (unfold prev_pos, int_bound, MAX_ARENA_CAP in *; lia).
                                    assert (Hlk_prev : lits_k !! Z.to_nat prev_pos = Some prev)
                                      by (apply lookup_lt_z_nth; unfold prev_pos; lia).
                                    assert (Hib_prev : int_bound prev)
                                      by (unfold prev; eapply Forall_z_nth; [exact Hiblits_k | unfold prev_pos; lia]).
                                    iStep (wp_decl_int_op_vars inc_tu _ "prev_pos"%pstring "off"%pstring "m"%pstring Badd)
                                      with "Hoff Hm_loc";
                                      [discriminate | discriminate | reflexivity | reflexivity |
                                       exact Hoff_ib | exact Hm_ib | exact Hib_pp | reflexivity |];
                                      iIntros (pp_p) "Hoff Hm_loc Hpp".
                                    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hpp";
                                      [discriminate | reflexivity | reflexivity | unfold prev_pos; lia | exact Hlk_prev |];
                                      iIntros (prev_p) "Hk Hst Hkst Hplits Hllits Hpp Hprev".
                                    set (drop_m' := if bool_decide (prev = -lit) then true else drop_m).
                                    match goal with |- _ (wp_block _ ?rho_dm (_ :: ?ss_dm) ?K_dm) =>
                                      set (ρ_dm0 := rho_dm); set (ss_dm0 := ss_dm); set (K_dm0 := K_dm)
                                    end.
                                    assert (HStep_dm :
                                      (drop_m' = true -> exists x : Z, In x orig_cl /\ (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) ->
                                      (drop_m' = false -> drop_b = false /\ forall j : Z, 0 <= j < m_idx + 1 -> z_nth lits_k (off + j) 0 <> -lit) ->
                                      denoteModule inc_tu **
                                      drop_p |-> primR Tbool 1$m (Vbool drop_m') **
                                      prev_p |-> primR Tint 1$m (Vint prev) **
                                      nlit_p |-> primR Tint 1$m (Vint (-lit)) **
                                      lit_p  |-> primR Tint 1$m (Vint lit) **
                                      dup_p  |-> primR Tbool 1$m (Vbool dup_b) **
                                      m_p    |-> primR Tint 1$m (Vint m_idx) **
                                      pp_p   |-> primR Tint 1$m (Vint prev_pos) **
                                      wk_p   |-> primR Tint 1$m (Vint wk) **
                                      off_p  |-> primR Tint 1$m (Vint off) **
                                      this   |-> structR inc_cls 1$m **
                                      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                      kp     |-> structR kernel_cls 1$m **
                                      kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_db_lits)) **
                                      int_arrR 1 db_c.(p_db_lits) lits_k **
                                      OutF_m
                                      |-- wp_block inc_tu ρ_dm0 ss_dm0 K_dm0).
                                    { unfold ρ_dm0, ss_dm0, K_dm0.
                                      intros Hdm'_t Hdm'_f.
                                      iIntros "(#Hm_s & Hdrop & Hprev & Hnlit & Hlit & Hdup & Hm_loc & Hpp & Hwk & Hoff & Hst & Hk & Hkst & Hplits & Hllits & Hout_m)".
                                      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev = lit))
                                                (prev_p |-> primR Tint 1$m (Vint prev) ** lit_p |-> primR Tint 1$m (Vint lit)))
                                        with "Hprev Hlit";
                                        [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_prev | exact Hib_lit | solve_cmp] |].
                                      iSplit.
                                      - iIntros (Heq_pl) "[Hprev Hlit]". apply bool_decide_eq_true in Heq_pl.
                                        iStep (wp_stmt_set_local_bool inc_tu _ "dup"%pstring) with "Hdup";
                                          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hdup".
                                        iApply wp_block_nil. iApply Kseq_elim_normal.
                                        iStep (wp_stmt_op_local_const inc_tu _ "m"%pstring Badd) with "Hm_loc";
                                          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hm_ib | exact int_bound_1 | exact Hm1_ib | reflexivity |];
                                          iIntros "Hm_loc".
                                        iApply wp_block_nil.
                                        iApply (Kdel_int_elim prev_p prev);   [exact Logic.I | iFrame "Hprev"].
                                        iApply (Kdel_int_elim pp_p prev_pos); [exact Logic.I | iFrame "Hpp"].
                                        iApply Kloop_elim_normal. iNext.
                                        unfold I_m; iExists (m_idx + 1), true, drop_m'; iFrame "∗ #"; iPureIntro.
                                        refine (conj ltac:(lia) (conj ltac:(lia) (conj Hdm'_t (conj Hdm'_f _)))).
                                        split; [intros _; exists m_idx; exact (conj ltac:(lia) Heq_pl) | intros _; reflexivity].
                                      - iIntros (Hne_pl) "[Hprev Hlit]". apply bool_decide_eq_false in Hne_pl.
                                        iStep (wp_stmt_op_local_const inc_tu _ "m"%pstring Badd) with "Hm_loc";
                                          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hm_ib | exact int_bound_1 | exact Hm1_ib | reflexivity |];
                                          iIntros "Hm_loc".
                                        iApply wp_block_nil.
                                        iApply (Kdel_int_elim prev_p prev);   [exact Logic.I | iFrame "Hprev"].
                                        iApply (Kdel_int_elim pp_p prev_pos); [exact Logic.I | iFrame "Hpp"].
                                        iApply Kloop_elim_normal. iNext.
                                        unfold I_m; iExists (m_idx + 1), dup_b, drop_m'; iFrame "∗ #"; iPureIntro.
                                        refine (conj ltac:(lia) (conj ltac:(lia) (conj Hdm'_t (conj Hdm'_f _)))).
                                        split.
                                        + intros Hd; destruct (proj1 Hdup_iff Hd) as [j [Hj Hz]]; exists j; exact (conj ltac:(lia) Hz).
                                        + intros [j [Hj Hz]]; destruct (Z.eq_dec j m_idx) as [-> | Hne_jm];
                                            [unfold prev, prev_pos in Hne_pl; congruence | apply (proj2 Hdup_iff); exists j; exact (conj ltac:(lia) Hz)]. }
                                    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev = -lit))
                                              (prev_p |-> primR Tint 1$m (Vint prev) ** nlit_p |-> primR Tint 1$m (Vint (-lit))))
                                      with "Hprev Hnlit";
                                      [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_prev | exact Hib_nlit | solve_cmp] |].
                                    iSplit.
                                    ++++ iIntros (Heq_pnl) "[Hprev Hnlit]".
                                         assert (Hd_eq : drop_m' = true) by (unfold drop_m'; rewrite Heq_pnl; reflexivity).
                                         apply bool_decide_eq_true in Heq_pnl.
                                         assert (Hprev_wk : In prev (z_slice lits_k off wk))
                                           by exact (lookup_in_z_slice lits_k off wk m_idx prev Hoff_ge Hm_lt Hlk_prev).
                                         pose proof Hfor_k as Hfor_k'; rewrite List.Forall_forall in Hfor_k'.
                                         pose proof (proj1 (Hfor_k' prev Hprev_wk)) as Hprev_pref.
                                         destruct (z_slice_in_lookup orig_lits off ik prev Hoff_ge ltac:(lia) Hprev_pref)
                                           as [j1 [Hj1 Hlk_j1]].
                                         pose proof (lookup_in_z_slice orig_lits off len j1 prev Hoff_ge ltac:(lia) Hlk_j1) as Hprev_orig.
                                         iStep (wp_stmt_set_local_bool inc_tu _ "drop_clause"%pstring) with "Hdrop";
                                           [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hdrop".
                                         iEval (rewrite -(f_equal Vbool Hd_eq)) in "Hdrop".
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply (HStep_dm (fun _ => ex_intro _ lit (conj Hlit_in_orig (or_intror (eq_ind prev (fun z => In z orig_cl) Hprev_orig (-lit) Heq_pnl))))
                                                          (fun Hb => ltac:(congruence))).
                                         iFrame "∗ #".
                                    ++++ iIntros (Hne_pnl) "[Hprev Hnlit]".
                                         assert (Hd_eq : drop_m' = drop_m) by (unfold drop_m'; rewrite Hne_pnl; reflexivity).
                                         apply bool_decide_eq_false in Hne_pnl.
                                         iEval (rewrite -(f_equal Vbool Hd_eq)) in "Hdrop".
                                         iApply (HStep_dm (ltac:(rewrite Hd_eq; exact Hdrm_t))
                                                          (ltac:(rewrite Hd_eq; intros Hd0; destruct (Hdrm_f Hd0) as [Hb0 Hn0]; split;
                                                                   [exact Hb0 | intros j Hj; destruct (Z.eq_dec j m_idx) as [-> | Hne];
                                                                                  [exact Hne_pnl | exact (Hn0 j ltac:(lia))]]))).
                                         iFrame "∗ #".
                               ---- unfold I_m, OutF_m; iExists 0, false, drop_b; iFrame "∗ #"; iPureIntro.
                                    split; [lia | split; [lia | split; [exact Hdrop_wit | split]]].
                                    ++++ intros Hdr0; split; [exact Hdr0 | intros j Hj; lia].
                                    ++++ split; [intros Hb; discriminate | intros [j [Hj _]]; lia].
                           *** iIntros (Hlv_nz) "Hlv". apply bool_decide_eq_false in Hlv_nz.
                               assert (Hal_m1 : assign_of_core c_c lit = -1)
                                 by (unfold lv in Hlv_le, Hlv_nz; destruct Hlv_tri as [He | [He | He]]; lia).
                               iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |];
                                 iIntros "Hik".
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim lv_p lv);   [exact Logic.I | iFrame "Hlv"].
                               iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
                               iApply (Kdel_int_elim src_p src); [exact Logic.I | iFrame "Hsrc"].
                               iApply Kloop_elim_normal. iNext.
                               unfold I_k, dbR; simpl; iExists (ik + 1), wk, drop_b, lits_k; iFrame "∗ #"; iPureIntro.
                               refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                        (conj Hllits_k (conj Hiblits_k (conj Hout_k (conj _ (conj _ Hdrop_wit)))))))).
                               ---- rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                      intros x [Hx Ha0]; split; [apply in_or_app; left; exact Hx | exact Ha0].
                               ---- intros Hdr0; destruct (Hnd_k Hdr0) as [Hnd_prev Hcov_prev]; split; [exact Hnd_prev|].
                                    rewrite Hpref_snoc; intros x Hx; apply in_app_or in Hx as [Hx_old | [<- | []]];
                                      [exact (Hcov_prev x Hx_old) | right; exact Hal_m1].
                   --- unfold I_k, dbR; simpl. iExists 0, 0, false, orig_lits; iFrame "∗ #"; iPureIntro.
                       refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllits_c (conj (dbwf_ib_lits _ _ _ Hdbwf_c)
                                (conj (fun _ _ _ => eq_refl) (conj (ltac:(rewrite z_slice_0; constructor))
                                (conj _ (fun Hb => ltac:(discriminate)))))))))).
                       intros _; rewrite !z_slice_0; split; [constructor | intros x []].
                ** iIntros (Hgnz) "Hgarb". apply bool_decide_eq_false in Hgnz.
                   iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |];
                     iIntros "Hcid".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_cid, kernel_rawR, dbR; iExists kd_c, (cid + 1), ch_c; iFrame "∗ #"; iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_c (conj Heq_c (conj Hmv_c (conj Hnu_c
                            (conj Hlvl_c (conj Hel_c (conj Hh_c (conj Ho_c (conj He_c
                            (conj Hnc_c (conj Htsz_ge (conj Hch_true _)))))))))))))).
                   intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev]; split; [exact Hc_eq_r|].
                   intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne];
                     [exfalso; exact (Hgnz Hgj) | exact (Hall_prev j ltac:(lia) Hgj)].
             ++ unfold I_cid; iExists kd_r, 0, false; iFrame "∗ #"; iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_r (conj Heq_r (conj Hmv_r (conj Hnu_r
                         (conj Hlvl_r (conj Hel_r (conj Hh_r (conj Ho_r (conj He_r
                         (conj Hnc_r (conj ltac:(lia)
                         (conj (fun Hb => ltac:(discriminate)) (fun _ => conj eq_refl (fun j Hj => ltac:(lia))))))))))))))))).
          -- iExists false. iSplitR; [done|].
             pose proof (Hsimp_r eq_refl) as Hsi_r.
             iEval (unfold kernel_rawR, coreR) in "Hraw_r".
             iDestruct "Hraw_r" as "(Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)".
             iStep wp_stmt_k_rebuild_watches with "Hm_r Hk Hst Hkst Hm Hdb Hwatch";
               [reflexivity | rewrite Hmv_r; exact HN_b | exact (kinv_db _ _ Hinv_r) |
                exact (WatchWF_to_raw _ _ _ (kinv_watch _ _ Hinv_r)) |].
             iIntros (db_f w_f (Hdb_f & Hperm_f & Hirr_f & Hcl_f & Hwwf_f))
               "Hk Hst Hkst Hm Hdb_f Hw_f".
             iApply wp_block_nil.
             iApply (Kdel_int_elim rnd_p round);   [exact Logic.I | iFrame "Hrnd"].
             iApply (Kdel_int_elim mr_p (N + 1));  [exact Logic.I | iFrame "Hmr"].
             iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
             iApply (Kdel_bool_elim ch_p false);   [exact Logic.I | iFrame "Hch"].
             iApply (Kdel_int_elim one_p 1);       [exact Logic.I | iFrame "Hone"].
             iApply (Kdel_int_elim c0_p c0_v);     [exact Logic.I | iFrame "Hc0"].
             iApply (Kdel_int_elim clvl_p _);      [exact Logic.I | iFrame "Hclvl"].
             iApply (Kdel_bool_elim ku0_p false);  [exact Logic.I | iFrame "Hku0"].
             iApply Kmeth_void_direct. iIntros (rp) "Hrp".
             destruct Hperm_f as (Hnc_f & Hcc_f & _ & Hlc_f & _ & _ & _ & Hg_f & _).
             set (kd_fin := {| kd_core := kd_r.(kd_core); kd_heur := kd_r.(kd_heur);
                               kd_db := db_f; kd_watch := w_f;
                               kd_occ := kd_r.(kd_occ); kd_ext := kd_r.(kd_ext) |}).
             assert (HF_fin : F_irred_of kd_fin = F_irred_of kd_r)
               by (unfold F_irred_of; simpl; rewrite Hirr_f; reflexivity).
             assert (Hinv_fin : KernelInv (F_kernel_active idt1) kd_fin).
             { pose proof (kinv_core _ _ Hinv_r) as Hcwf_r.
               pose proof (kinv_occ  _ _ Hinv_r) as Howf_r.
               rewrite -Hnc_f in Hcwf_r, Hwwf_f; rewrite -Hcc_f -Hlc_f in Howf_r.
               constructor; simpl;
                 [exact Hcwf_r | exact (kinv_heur _ _ Hinv_r) | exact Hdb_f |
                  exact Hwwf_f | exact Howf_r | exact (kinv_ext _ _ Hinv_r) |].
               constructor; simpl; [exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_r))|].
               intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_r) Hnu_r) as [Hpre_r [Hent_r _]].
               change (level0_unit_clauses (kd_core kd_r) ++ active_irred_clauses db_f) with (F_irred_of kd_fin).
               rewrite HF_fin; refine (conj Hpre_r (conj _ (reason_inv_level0 kd_fin Hcwf_r Hlvl_r))).
               intros j Hj Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj; rewrite (Hcl_f j Hj); exact (Hent_r j Hj Hgj). }
             assert (Heq_fin : InprocessingModel.equiv_cnf (F_irred_of kd1) (F_irred_of kd_fin))
               by (intros V; rewrite HF_fin; exact (Heq_r V)).
             destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
             pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                           idt1 idt.(id_scratch) kd_fin Hact1 Hpu1 Hku1 Hinv_fin
                           (eq_trans Hmv_r (eq_sym Hmv1)) Hnu_r Hlvl_r
                           (ltac:(rewrite Hmv1; intros v Hv Hpv; rewrite (Hel_r v); exact (Hp2_0 Hpu_f Hku_f v Hv Hpv)))
                           He_r (ltac:(rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact0))) Heq_fin) as Hact_fin.
             unfold Rest_sr, PostQ_sr.
             iDestruct "Hrest_sr" as "(Hvc & Hac & Horig & Hprot & Hqry & Hscr & HQ)".
             iApply ("HQ" $! rp (idt_update_kd_sc idt1 idt.(id_scratch) kd_fin)
                       with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext] Hrp").
             ++ unfold adv_eq_pass_post; simpl.
                refine (conj (conj Hmv_r (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                       (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                       (conj (f_equal kh_conflicts Hh_r) (conj (f_equal kh_restarts_rem Hh_r)
                       (conj (fun Hb => ltac:(congruence)) (fun _ => conj eq_refl (conj Hlvl_r eq_refl)))))))))))))))
                       (conj eq_refl (conj eq_refl (conj Hh_r (conj Ho_r (conj He_r
                       (conj (fun Hb => ltac:(congruence)) _))))))).
                intros _; refine (conj Hku_f (conj eq_refl (conj Hlvl_r (conj eq_refl (conj _ Hel_r))))).
                destruct Hsi_r as (Hs1 & Hs2 & Hs3); refine (conj Hs1 (conj Hs2 _)).
                intros j Hj Hgj; simpl in Hj, Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj;
                  rewrite (Hcl_f j Hj); exact (Hs3 j Hj Hgj).
             ++ unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_fin.
        * unfold I_rnd; iExists kd2, true, 0; iFrame "∗ #"; iPureIntro.
          pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv2)) as Htsz2_b.
          refine (conj Hinv2 (conj Heq_irr2 (conj Hmv2 (conj Hnu2 (conj Hlvl2 (conj Hprop2
                   (conj (fun v => eq_trans (Hel2 v) (Hel1 v))
                   (conj Hh2 (conj Ho2 (conj He2 (conj Hnc2 _))))))))))).
          split; [lia | split; [intros _; lia | split; [intros Hbad; discriminate |
            split; [intros Hb; exfalso; lia | lia]]]].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 2.4 Statement-Level Call Combinators on `inc_activeR`               *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_call_inc_simplify_root (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) :
    _this ρ = this ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall idt' : IncData,
       [| adv_eq_pass_post idt idt' /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = true ->
           idt'.(id_ctrl).(ic_perm_unsat) = true) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
           idt.(id_kd).(kd_core).(kc_unsat)  = false /\
           idt'.(id_ctrl).(ic_perm_unsat)    = false /\
           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
           idt'.(id_ctrl).(ic_assump_level)  = 0 /\
           SimplifiedInv idt'.(id_kd) /\
           (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                          elim_of_core idt.(id_kd).(kd_core) v)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_inc_simplify_root, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            (Ethis (Tptr (Tnamed inc_cls))) []) :: ss) K.
  Proof.
    intros Hth.
    unfold inc_activeR, inc_rawR.
    iIntros "(#Hmod & [(Hst & Hrest) %Hact] & Hnext)".
    set (Psr := fun idt' : IncData =>
      adv_eq_pass_post idt idt' /\
      idt'.(id_prot)    = idt.(id_prot) /\
      idt'.(id_scratch) = idt.(id_scratch) /\
      idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
      idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
      idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
      (idt'.(id_kd).(kd_core).(kc_unsat) = true ->
       idt'.(id_ctrl).(ic_perm_unsat) = true) /\
      (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
       idt.(id_kd).(kd_core).(kc_unsat)  = false /\
       idt'.(id_ctrl).(ic_perm_unsat)    = false /\
       idt'.(id_kd).(kd_core).(kc_level) = 0 /\
       idt'.(id_ctrl).(ic_assump_level)  = 0 /\
       SimplifiedInv idt'.(id_kd) /\
       (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                      elim_of_core idt.(id_kd).(kd_core) v))).
    iApply (wp_stmt_inc_mcall0_void ρ fn_inc_simplify_root m_inc_simplify_root ss K this 1
              (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) ** kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (Exists idt' : IncData, [| Psr idt' |] ** inc_activeR this 1 F_Added C_pending CB_pending idt')
              with "[$Hmod $Hst $Hrest Hnext]");
      [exact Hth | exact m_inc_simplify_root_in_tu | reflexivity | eexists; reflexivity | |].
    - intros Qm. iIntros "(Hst & Hrest & HQm)".
      iApply (adv_eq_wp_simplify_root this F_Added C_pending CB_pending idt Qm
                with "[Hst Hrest HQm]").
      iSplitR "HQm".
      + unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact.
      + iIntros (rp idt' Hp) "Hact' Hrp".
        iApply ("HQm" with "[Hact'] Hrp"); iExists idt'; iFrame; iPureIntro; exact Hp.
    - iIntros "(%idt' & %Hp & Hact')"; iApply ("Hnext" $! idt' with "[%] Hact'"); exact Hp.
  Qed.

  Lemma wp_call_inc_build_occ (ρ : region)
      (include_red : bool) (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) :
    _this ρ = this ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall o' : OccData,
       let N   := idt.(id_kd).(kd_core).(kc_max_var) in
       let db  := idt.(id_kd).(kd_db) in
       let kd' := {| kd_core  := idt.(id_kd).(kd_core);
                     kd_heur  := idt.(id_kd).(kd_heur);
                     kd_db    := db;
                     kd_watch := idt.(id_kd).(kd_watch);
                     kd_occ   := o';
                     kd_ext   := idt.(id_kd).(kd_ext) |} in
       let idt' := {| id_ctrl    := idt.(id_ctrl);
                      id_orig    := idt.(id_orig);
                      id_prot    := idt.(id_prot);
                      id_query   := idt.(id_query);
                      id_scratch := idt.(id_scratch);
                      id_kd      := kd' |} in
       [| OccWF N db.(kdb_clause_cap) db.(kdb_lits_cap) o' /\
          OccActiveWF N db.(kdb_num_clauses) o' /\
          IncOccSound include_red N db o' /\
          (include_red = false -> OccChainSound N db o') |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_inc_build_occ, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool])))
            (Ethis (Tptr (Tnamed inc_cls))) [Ebool include_red]) :: ss) K.
  Proof.
    intros Hth.
    unfold inc_activeR, inc_rawR.
    iIntros "(#Hmod & [(Hst & Hrest) %Hact] & Hnext)".
    set (N  := idt.(id_kd).(kd_core).(kc_max_var)).
    set (db := idt.(id_kd).(kd_db)).
    set (mk_idt := fun o' : OccData =>
      {| id_ctrl    := idt.(id_ctrl);
         id_orig    := idt.(id_orig);
         id_prot    := idt.(id_prot);
         id_query   := idt.(id_query);
         id_scratch := idt.(id_scratch);
         id_kd      := {| kd_core  := idt.(id_kd).(kd_core);
                          kd_heur  := idt.(id_kd).(kd_heur);
                          kd_db    := db;
                          kd_watch := idt.(id_kd).(kd_watch);
                          kd_occ   := o';
                          kd_ext   := idt.(id_kd).(kd_ext) |} |}).
    set (Pbo := fun o' : OccData =>
      OccWF N db.(kdb_clause_cap) db.(kdb_lits_cap) o' /\
      OccActiveWF N db.(kdb_num_clauses) o' /\
      IncOccSound include_red N db o' /\
      (include_red = false -> OccChainSound N db o')).
    iApply (wp_stmt_inc_mcall1_bool_const_void ρ fn_inc_build_occ m_inc_build_occ include_red ss K this 1
              (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) ** kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (Exists o' : OccData,
                 [| Pbo o' |] ** inc_activeR this 1 F_Added C_pending CB_pending (mk_idt o'))
              with "[$Hmod $Hst $Hrest Hnext]");
      [exact Hth | exact m_inc_build_occ_in_tu | reflexivity | eexists; reflexivity | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & Hrest & HQm)".
      iApply (wp_inc_build_occ this p1 1 include_red F_Added C_pending CB_pending idt Qm
                with "[Hst Hrest $Hp1 HQm]").
      iSplitR "HQm".
      + unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact.
      + iIntros (rp o' (H1 & H2 & H3 & H4 & _)) "Hact' Hp1 Hrp".
        iApply ("HQm" with "Hp1 [Hact'] Hrp"); iExists o'; iFrame; iPureIntro; exact (conj H1 (conj H2 (conj H3 H4))).
    - iIntros "(%o' & %Hp & Hact')"; iApply ("Hnext" $! o' with "[%] Hact'"); exact Hp.
  Qed.

  Lemma wp_call_inc_subst_equiv (ρ : region)
      (v_nm repr_nm : ident) (ss : list Stmt) (K : Kpred)
      (this v_p repr_p : ptr) (qv qr : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (v repr_lit : Z) :
    _this ρ = this ->
    _local ρ v_nm = v_p ->
    _local ρ repr_nm = repr_p ->
    let N  := idt.(id_kd).(kd_core).(kc_max_var) in
    let c0 := idt.(id_kd).(kd_core) in
    let e0 := idt.(id_kd).(kd_ext) in
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    c0.(kc_unsat) = false ->
    c0.(kc_level) = 0 ->
    1 <= v <= N ->
    elim_of_core c0 v = false ->
    assign_of_core c0 v = 0 ->
    prot_fn_of N idt.(id_prot) v = false ->
    CdclModel.valid_lit_n N repr_lit ->
    SatModel.lit_var repr_lit <> v ->
    elim_of_core c0 (SatModel.lit_var repr_lit) = false ->
    e0.(ke_num_ext) + 2 <= e0.(ke_ext_cap) ->
    e0.(ke_num_ext_lits) + 4 <= e0.(ke_ext_lits_cap) ->
    SatModel.entails (F_irred_of idt.(id_kd)) [v; -repr_lit] ->
    SatModel.entails (F_irred_of idt.(id_kd)) [-v; repr_lit] ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    v_p    |-> primR Tint qv$m (Vint v) **
    repr_p |-> primR Tint qr$m (Vint repr_lit) **
    (Forall idt' : IncData,
       [| adv_eq_pass_post idt idt' /\
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_kd).(kd_core).(kc_unsat)   = false /\
          idt'.(id_kd).(kd_core).(kc_level)   = 0 /\
          (forall u : Z, elim_of_core idt'.(id_kd).(kd_core) u =
             if Z.eqb u v then true else elim_of_core c0 u) /\
          (forall q : Z, assign_of_core idt'.(id_kd).(kd_core) q = assign_of_core c0 q) /\
          F_irred_of idt'.(id_kd) =
            InprocessingModel.subst_cnf v repr_lit (F_irred_of idt.(id_kd)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       v_p    |-> primR Tint qv$m (Vint v) -*
       repr_p |-> primR Tint qr$m (Vint repr_lit) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_inc_subst_equiv, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            (Ethis (Tptr (Tnamed inc_cls)))
            [Ecast Cl2r (Evar v_nm Tint); Ecast Cl2r (Evar repr_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hlv Hlr N c0 e0 Hpu0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hprot_v Hv_repr Hvar_ne Hel_repr
           Hecap Helcap Hent1 Hent2.
    unfold inc_activeR, inc_rawR.
    iIntros "(#Hmod & [(Hst & Hrest) %Hact] & Hv & Hrepr & Hnext)".
    set (Pse := fun idt' : IncData =>
      adv_eq_pass_post idt idt' /\
      idt'.(id_ctrl)    = idt.(id_ctrl) /\
      idt'.(id_scratch) = idt.(id_scratch) /\
      idt'.(id_kd).(kd_core).(kc_max_var) = N /\
      idt'.(id_kd).(kd_core).(kc_unsat)   = false /\
      idt'.(id_kd).(kd_core).(kc_level)   = 0 /\
      (forall u : Z, elim_of_core idt'.(id_kd).(kd_core) u =
         if Z.eqb u v then true else elim_of_core c0 u) /\
      (forall q : Z, assign_of_core idt'.(id_kd).(kd_core) q = assign_of_core c0 q) /\
      F_irred_of idt'.(id_kd) =
        InprocessingModel.subst_cnf v repr_lit (F_irred_of idt.(id_kd))).
    iApply (wp_stmt_inc_mcall2_vars_void ρ fn_inc_subst_equiv m_inc_subst_equiv v_nm repr_nm ss K
              this v_p repr_p 1 qv qr v repr_lit
              (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) ** kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (Exists idt' : IncData, [| Pse idt' |] ** inc_activeR this 1 F_Added C_pending CB_pending idt')
              with "[$Hmod $Hst $Hv $Hrepr $Hrest Hnext]");
      [exact Hth | exact Hlv | exact Hlr | exact m_inc_subst_equiv_in_tu | reflexivity | eexists; reflexivity | |].
    - intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & (Hv & Hrepr & Hrest) & HQm)".
      iApply (adv_eq_wp_subst_equiv this pa1 pa2 1 1 F_Added C_pending CB_pending idt v repr_lit Qm
                Hpu0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hprot_v Hv_repr Hvar_ne Hel_repr
                Hecap Helcap Hent1 Hent2
                with "[Hst Hrest $Hpa1 $Hpa2 Hv Hrepr HQm]").
      iSplitR "Hv Hrepr HQm".
      + unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact.
      + iIntros (rp idt' Hp) "Hact' Hpa1 Hpa2 Hrp".
        iApply ("HQm" with "Hpa1 Hpa2 [$Hv $Hrepr Hact'] Hrp"); iExists idt'; iFrame; iPureIntro; exact Hp.
    - iIntros "Hv Hrepr (%idt' & %Hp & Hact')";
        iApply ("Hnext" $! idt' with "[%] Hact' Hv Hrepr"); exact Hp.
  Qed.

  Lemma wp_call_inc_assign_root_unit (ρ : region)
      (lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) :
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    idt.(id_kd).(kd_core).(kc_level) = 0 ->
    CdclModel.valid_lit_n idt.(id_kd).(kd_core).(kc_max_var) lit ->
    elim_of_core idt.(id_kd).(kd_core) (SatModel.lit_var lit) = false ->
    (idt.(id_ctrl).(ic_perm_unsat) = false ->
     idt.(id_kd).(kd_core).(kc_unsat) = false ->
     SatModel.entails (F_irred_of idt.(id_kd)) [lit]) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall idt' : IncData,
       [| adv_eq_pass_post idt idt' /\
          idt'.(id_kd).(kd_core).(kc_level) = 0 /\
          idt'.(id_ctrl).(ic_assump_level) = 0 /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_db)   = idt.(id_kd).(kd_db) /\
          idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
          (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                         elim_of_core idt.(id_kd).(kd_core) v) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_inc_assign_root_unit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            (Ethis (Tptr (Tnamed inc_cls))) [Ecast Cl2r (Evar lit_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hll Hlvl0 Hvlit Hel0 Hent.
    unfold inc_activeR, inc_rawR.
    iIntros "(#Hmod & [(Hst & Hrest) %Hact] & Hlit & Hnext)".
    set (Paru := fun idt' : IncData =>
      adv_eq_pass_post idt idt' /\
      idt'.(id_kd).(kd_core).(kc_level) = 0 /\
      idt'.(id_ctrl).(ic_assump_level) = 0 /\
      idt'.(id_prot)    = idt.(id_prot) /\
      idt'.(id_scratch) = idt.(id_scratch) /\
      idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
      idt'.(id_kd).(kd_db)   = idt.(id_kd).(kd_db) /\
      idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
      idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
      (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                     elim_of_core idt.(id_kd).(kd_core) v)).
    iApply (wp_stmt_inc_mcall1_var_void ρ fn_inc_assign_root_unit m_inc_assign_root_unit lit_nm ss K
              this lit_p 1 ql lit
              (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) ** kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (Exists idt' : IncData, [| Paru idt' |] ** inc_activeR this 1 F_Added C_pending CB_pending idt')
              with "[$Hmod $Hst $Hlit $Hrest Hnext]");
      [exact Hth | exact Hll | exact m_inc_assign_root_unit_in_tu | reflexivity | eexists; reflexivity | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & [Hlit Hrest] & HQm)".
      iApply (adv_eq_wp_assign_root_unit this p1 1 F_Added C_pending CB_pending idt lit Qm
                Hlvl0 Hvlit Hel0 Hent
                with "[Hst Hrest $Hp1 Hlit HQm]").
      iSplitR "Hlit HQm".
      + unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact.
      + iIntros (rp idt' Hp) "Hact' Hp1 Hrp".
        iApply ("HQm" with "Hp1 [$Hlit Hact'] Hrp"); iExists idt'; iFrame; iPureIntro; exact Hp.
    - iIntros "Hlit (%idt' & %Hp & Hact')";
        iApply ("Hnext" $! idt' with "[%] Hact' Hlit"); exact Hp.
  Qed.

End AdvEquivSteppersAndHelpers.

(* ========================================================================== *)
(** ** 3. Pass 8: `IncrementalKernel::congruence_round()`                     *)
(**    (`src/incremental_kernel.cpp`, lines 2518--2721)                       *)
(* ========================================================================== *)

Section CongruenceRoundProof.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** Inner `-v` binary occurrence scan (`while (n_oid >= 0)`, lines 2598--2626): *)
  Local Lemma wp_cong_scan_neg_occ (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp noid_p ng_p fa_p fb_p nv_p a_p b_p : ptr)
      (N NC n_occ head_ns v a_val b_val : Z)
      (F0 : SatModel.cnf) (elim_fn : SatModel.var -> bool)
      (db0 : DbData) (o0 : OccData) (R_frame : mpred) :
    _this ρ = this ->
    _local ρ "n_oid"%pstring = noid_p ->
    _local ρ "ng"%pstring = ng_p ->
    _local ρ "found_a"%pstring = fa_p ->
    _local ρ "found_b"%pstring = fb_p ->
    _local ρ "neg_v"%pstring = nv_p ->
    _local ρ "a"%pstring = a_p ->
    _local ρ "b"%pstring = b_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    1 <= v <= N ->
    CdclModel.valid_lit_n N a_val ->
    CdclModel.valid_lit_n N b_val ->
    DbWF N elim_fn db0 ->
    db0.(kdb_num_clauses) = NC ->
    OccWF N db0.(kdb_clause_cap) db0.(kdb_lits_cap) o0 ->
    OccActiveWF N NC o0 ->
    OccChainSound N db0 o0 ->
    o0.(ko_num_occ) = n_occ ->
    head_ns = z_nth o0.(l_ohead) (CdclModel.model_lit_index (-v)) (-1) ->
    (forall cid : Z, 0 <= cid < NC ->
       z_nth db0.(l_cl_garb) cid 1 = 0 ->
       SatModel.entails F0 (clause_of_db db0 cid)) ->
    denoteModule inc_tu **
    noid_p |-> primR Tint 1$m (Vint head_ns) **
    ng_p   |-> primR Tint 1$m (Vint n_occ) **
    fa_p   |-> primR Tbool 1$m (Vbool false) **
    fb_p   |-> primR Tbool 1$m (Vbool false) **
    nv_p   |-> primR Tint 1$m (Vint (-v)) **
    a_p    |-> primR Tint 1$m (Vint a_val) **
    b_p    |-> primR Tint 1$m (Vint b_val) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    dbR kp 1 db0 **
    occR kp 1 o0 **
    R_frame **
    (Forall (noid_fin ng_fin : Z) (fa_fin fb_fin : bool),
       [| (fa_fin = true -> SatModel.entails F0 [-v; a_val]) /\
          (fb_fin = true -> SatModel.entails F0 [-v; b_val]) |] -*
       noid_p |-> primR Tint 1$m (Vint noid_fin) -*
       ng_p   |-> primR Tint 1$m (Vint ng_fin) -*
       fa_p   |-> primR Tbool 1$m (Vbool fa_fin) -*
       fb_p   |-> primR Tbool 1$m (Vbool fb_fin) -*
       nv_p   |-> primR Tint 1$m (Vint (-v)) -*
       a_p    |-> primR Tint 1$m (Vint a_val) -*
       b_p    |-> primR Tint 1$m (Vint b_val) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       dbR kp 1 db0 -*
       occR kp 1 o0 -*
       R_frame -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None (Ebinop Bge (Ecast Cl2r (Evar "n_oid"%pstring Tint)) (Eint 0 Tint) Tbool)
             (Sseq
               [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "ng"%pstring Tint)) (Eint 0 Tint) Tbool)
                  (Sseq [Sexpr (Eassign (Evar "n_oid"%pstring Tint) (Eunop Uminus (Eint 1 Tint) Tint) Tint)])
                  (Sseq
                    [Sexpr (Eassign (Evar "ng"%pstring Tint)
                       (Ebinop Bsub (Ecast Cl2r (Evar "ng"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                     Sdecl [Dvar "d"%pstring Tint
                       (Some (Ecast Cl2r (Esubscript
                         (Ecast Cl2r (Emember true k_expr (field_name.Id "occ_cid") false (Tptr Tint)))
                         (Ecast Cl2r (Evar "n_oid"%pstring Tint)) Tint)))];
                     Sexpr (Eassign (Evar "n_oid"%pstring Tint)
                       (Ecast Cl2r (Esubscript
                         (Ecast Cl2r (Emember true k_expr (field_name.Id "occ_next") false (Tptr Tint)))
                         (Ecast Cl2r (Evar "n_oid"%pstring Tint)) Tint)) Tint);
                     Sdecl [Dvar "dg"%pstring Tint
                       (Some (Ecast Cl2r (Esubscript
                         (Ecast Cl2r (Emember true k_expr (field_name.Id "cl_garb") false (Tptr Tint)))
                         (Ecast Cl2r (Evar "d"%pstring Tint)) Tint)))];
                     Sdecl [Dvar "dlen"%pstring Tint
                       (Some (Ecast Cl2r (Esubscript
                         (Ecast Cl2r (Emember true k_expr (field_name.Id "cl_len") false (Tptr Tint)))
                         (Ecast Cl2r (Evar "d"%pstring Tint)) Tint)))];
                     Sif None None (Ebinop Beq (Ecast Cl2r (Evar "dg"%pstring Tint)) (Eint 0 Tint) Tbool)
                       (Sseq
                         [Sif None None (Ebinop Beq (Ecast Cl2r (Evar "dlen"%pstring Tint)) (Eint 2 Tint) Tbool)
                            (Sseq
                              [Sdecl [Dvar "doff"%pstring Tint
                                 (Some (Ecast Cl2r (Esubscript
                                   (Ecast Cl2r (Emember true k_expr (field_name.Id "cl_off") false (Tptr Tint)))
                                   (Ecast Cl2r (Evar "d"%pstring Tint)) Tint)))];
                               Sdecl [Dvar "dl0"%pstring Tint
                                 (Some (Ecast Cl2r (Esubscript
                                   (Ecast Cl2r (Emember true k_expr (field_name.Id "db_lits") false (Tptr Tint)))
                                   (Ecast Cl2r (Evar "doff"%pstring Tint)) Tint)))];
                               Sdecl [Dvar "doff1"%pstring Tint
                                 (Some (Ebinop Badd (Ecast Cl2r (Evar "doff"%pstring Tint)) (Eint 1 Tint) Tint))];
                               Sdecl [Dvar "dl1"%pstring Tint
                                 (Some (Ecast Cl2r (Esubscript
                                   (Ecast Cl2r (Emember true k_expr (field_name.Id "db_lits") false (Tptr Tint)))
                                   (Ecast Cl2r (Evar "doff1"%pstring Tint)) Tint)))];
                               Sdecl [Dvar "other"%pstring Tint (Some (Ecast Cl2r (Evar "dl1"%pstring Tint)))];
                               Sif None None
                                 (Ebinop Beq (Ecast Cl2r (Evar "dl1"%pstring Tint))
                                             (Ecast Cl2r (Evar "neg_v"%pstring Tint)) Tbool)
                                 (Sseq [Sexpr (Eassign (Evar "other"%pstring Tint)
                                                 (Ecast Cl2r (Evar "dl0"%pstring Tint)) Tint)])
                                 Sskip;
                               Sif None None
                                 (Ebinop Beq (Ecast Cl2r (Evar "other"%pstring Tint))
                                             (Ecast Cl2r (Evar "a"%pstring Tint)) Tbool)
                                 (Sseq [Sexpr (Eassign (Evar "found_a"%pstring Tbool) (Ebool true) Tbool)])
                                 Sskip;
                               Sif None None
                                 (Ebinop Beq (Ecast Cl2r (Evar "other"%pstring Tint))
                                             (Ecast Cl2r (Evar "b"%pstring Tint)) Tbool)
                                 (Sseq [Sexpr (Eassign (Evar "found_b"%pstring Tbool) (Ebool true) Tbool)])
                                 Sskip])
                            Sskip])
                       Sskip])]) :: ss) K.
  Proof.
    intros Hth Hlnoid Hlng Hlfa Hlfb Hlnv Hla Hlb HN Hv Hva Hvb Hdbwf Hnc Howf Haowf Hcsnd Hnocc Hhns Hdb_ent.
    pose proof (owf_cnt_bnd  _ _ _ _ Howf) as Hno_b; rewrite Hnocc in Hno_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlc_b.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_b.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf) as Hnc_b; rewrite Hnc in Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hcc_b.
    assert (Hvnv : CdclModel.valid_lit_n N (-v)) by (unfold CdclModel.valid_lit_n; lia).
    pose proof (CdclModel.model_lit_index_bounds N (-v) Hvnv) as Hns_b.
    pose proof (oawf_head_rng _ _ _ Haowf _ Hns_b) as Hhead_b; rewrite Hnocc -Hhns in Hhead_b.
    assert (Hib_nv : int_bound (-v))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_a  : int_bound a_val)   by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_b  : int_bound b_val)   by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    iIntros "(#Hmod & Hnoid & Hng & Hfa & Hfb & Hnv & Ha & Hb & Hst & Hk & Hkst & Hdb & Hocc & Hrf & Hnext)".
    set (Inv_n := fun (rem_n : nat) =>
      (Exists (n_oid ng : Z) (fa_b fb_b : bool),
         [| -1 <= n_oid < n_occ /\
            0 <= ng <= n_occ /\
            (rem_n = 0%nat -> n_oid < 0) /\
            (n_oid < 0 \/ ng < Z.of_nat rem_n) /\
            (0 <= n_oid < n_occ ->
             incl (occ_chain o0.(l_ocid) o0.(l_onext) (Z.to_nat n_occ) n_oid)
                  (occ_chain o0.(l_ocid) o0.(l_onext) (Z.to_nat n_occ) head_ns)) /\
            (fa_b = true -> SatModel.entails F0 [-v; a_val]) /\
            (fb_b = true -> SatModel.entails F0 [-v; b_val]) |] **
         denoteModule inc_tu **
         noid_p |-> primR Tint 1$m (Vint n_oid) **
         ng_p   |-> primR Tint 1$m (Vint ng) **
         fa_p   |-> primR Tbool 1$m (Vbool fa_b) **
         fb_p   |-> primR Tbool 1$m (Vbool fb_b) **
         nv_p   |-> primR Tint 1$m (Vint (-v)) **
         a_p    |-> primR Tint 1$m (Vint a_val) **
         b_p    |-> primR Tint 1$m (Vint b_val) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         dbR kp 1 db0 **
         occR kp 1 o0 **
         R_frame **
         (Forall (noid_fin ng_fin : Z) (fa_fin fb_fin : bool),
            [| (fa_fin = true -> SatModel.entails F0 [-v; a_val]) /\
               (fb_fin = true -> SatModel.entails F0 [-v; b_val]) |] -*
            noid_p |-> primR Tint 1$m (Vint noid_fin) -*
            ng_p   |-> primR Tint 1$m (Vint ng_fin) -*
            fa_p   |-> primR Tbool 1$m (Vbool fa_fin) -*
            fb_p   |-> primR Tbool 1$m (Vbool fb_fin) -*
            nv_p   |-> primR Tint 1$m (Vint (-v)) -*
            a_p    |-> primR Tint 1$m (Vint a_val) -*
            b_p    |-> primR Tint 1$m (Vint b_val) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            dbR kp 1 db0 -*
            occR kp 1 o0 -*
            R_frame -*
            wp_block inc_tu ρ ss K))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_n (S (Z.to_nat n_occ))
              with "[Hnoid Hng Hfa Hfb Hnv Ha Hb Hst Hk Hkst Hdb Hocc Hrf Hnext]").
    - unfold Inv_n.
      iDestruct 1 as (n_oid ng fa_b fb_b (Hnoid_b & _ & Hr0 & _ & _ & Hfa_e & Hfb_e))
        "(#Hm & Hnoid & Hng & Hfa & Hfb & Hnv & Ha & Hb & Hst & Hk & Hkst & Hdb & Hocc & Hrf & Hnext)".
      pose proof (Hr0 eq_refl) as Hlt0.
      assert (Hib_no : int_bound n_oid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_cmp_local_const inc_tu _ Bge "n_oid"%pstring noid_p 1 n_oid 0 false) with "Hnoid";
        [exact Hlnoid | exact Hib_no | exact int_bound_0 | solve_cmp |].
      iIntros (ft Hft) "Hnoid". iSplitR; [done|].
      iApply ("Hnext" $! n_oid ng fa_b fb_b with "[%] Hnoid Hng Hfa Hfb Hnv Ha Hb Hst Hk Hkst Hdb Hocc Hrf");
        exact (conj Hfa_e Hfb_e).
    - intros rem_n'. unfold Inv_n.
      iDestruct 1 as (n_oid ng fa_b fb_b (Hnoid_b & Hng_b & _ & Hrem_or & Hsub_n & Hfa_e & Hfb_e))
        "(#Hm & Hnoid & Hng & Hfa & Hfb & Hnv & Ha & Hb & Hst & Hk & Hkst & Hdb & Hocc & Hrf & Hnext)".
      assert (Hib_no : int_bound n_oid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hib_ng : int_bound ng)    by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_cmp_local_const inc_tu _ Bge "n_oid"%pstring noid_p 1 n_oid 0 (bool_decide (n_oid >= 0)))
        with "Hnoid";
        [exact Hlnoid | exact Hib_no | exact int_bound_0 | solve_cmp |].
      iIntros (ft Hft) "Hnoid".
      destruct (bool_decide (n_oid >= 0)) eqn:Hge0.
      + apply bool_decide_eq_true in Hge0.
        iExists true. iSplitR; [done|].
        assert (Hnoid_rng : 0 <= n_oid < n_occ) by lia.
        assert (Hng_rem : ng <= Z.of_nat rem_n') by lia.
        iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (ng <= 0))
                  (ng_p |-> primR Tint 1$m (Vint ng)))
          with "Hng";
          [intros ?; apply wp_cmp_local_const; [exact Hlng | exact Hib_ng | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hng_le) "Hng".
          iStep wp_stmt_set_local_neg_const_inc with "Hnoid";
            [exact Hlnoid | exact int_bound_1 | exact int_bound_m1 |]; iIntros "Hnoid".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kloop_elim_normal. iNext.
          unfold Inv_n; iExists (-1), ng, fa_b, fb_b; iFrame "∗ #"; iPureIntro.
          refine (conj ltac:(lia) (conj Hng_b (conj (fun _ => ltac:(lia)) (conj (or_introl ltac:(lia))
                   (conj (fun Hb => ltac:(lia)) (conj Hfa_e Hfb_e)))))).
        * iIntros (Hng_gt) "Hng". apply bool_decide_eq_false in Hng_gt.
          assert (Hib_ng1 : int_bound (ng - 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
          destruct (oawf_node_rng _ _ _ Haowf n_oid ltac:(lia)) as [Hd_rng Hnxt_rng].
          set (d := z_nth o0.(l_ocid) n_oid 0) in *.
          set (nxt := z_nth o0.(l_onext) n_oid (-1)) in *.
          destruct (occ_chain_step_sub N db0.(kdb_clause_cap) db0.(kdb_lits_cap) NC o0 n_oid Howf Haowf ltac:(lia))
            as [Hd_in_cur Hnxt_incl].
          rewrite Hnocc in Hd_in_cur, Hnxt_incl.
          pose proof (Hsub_n Hnoid_rng _ Hd_in_cur) as Hd_in_head.
          assert (Hsub_nxt : 0 <= nxt < n_occ ->
            incl (occ_chain o0.(l_ocid) o0.(l_onext) (Z.to_nat n_occ) nxt)
                 (occ_chain o0.(l_ocid) o0.(l_onext) (Z.to_nat n_occ) head_ns))
            by (intros _ x Hx; exact (Hsub_n Hnoid_rng _ (Hnxt_incl x Hx))).
          assert (Hlk_ocid : o0.(l_ocid) !! Z.to_nat n_oid = Some d)
            by (apply lookup_lt_z_nth; pose proof (owf_len_cid _ _ _ _ Howf); lia).
          assert (Hlk_onxt : o0.(l_onext) !! Z.to_nat n_oid = Some nxt)
            by (apply lookup_lt_z_nth; pose proof (owf_len_next _ _ _ _ Howf); lia).
          set (dg   := z_nth db0.(l_cl_garb) d 1).
          set (dlen := z_nth db0.(l_cl_len)  d 0).
          assert (Hlk_dg : db0.(l_cl_garb) !! Z.to_nat d = Some dg)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf); lia).
          assert (Hlk_dl : db0.(l_cl_len) !! Z.to_nat d = Some dlen)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf); lia).
          assert (Hib_dg : int_bound dg)
            by (unfold dg; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf) | pose proof (dbwf_len_garb _ _ _ Hdbwf); lia]).
          assert (Hib_dl : int_bound dlen)
            by (unfold dlen; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf) | pose proof (dbwf_len_len _ _ _ Hdbwf); lia]).
          iStep (wp_stmt_op_local_const inc_tu _ "ng"%pstring Bsub) with "Hng";
            [exact cadical_inc_tu_cpp17 | exact Hlng | exact Hib_ng | exact int_bound_1 | exact Hib_ng1 | reflexivity |];
            iIntros "Hng".
          iEval (unfold occR, dbR) in "Hocc Hdb".
          iDestruct "Hocc" as "(Hno & Hpohead & Hpocid & Hponxt & Hppbuf & Hpnbuf & Hlohead & Hlocid & Hlonxt & Hlpbuf & Hlnbuf)".
          iDestruct "Hdb" as "(Hnc_f & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpocid Hlocid Hnoid";
            [discriminate | exact Hth | exact Hlnoid | lia | exact Hlk_ocid |];
            iIntros (d_p) "Hk Hst Hkst Hpocid Hlocid Hnoid Hd".
          assert (Hlnoid1 : _local (Rbind "d"%pstring d_p ρ) "n_oid"%pstring = noid_p)
            by (apply local_Rbind_ne; [discriminate | exact Hlnoid]).
          iStep wp_stmt_set_same_local_k_arr with "Hnoid Hk Hst Hkst Hponxt Hlonxt";
            [exact Hlnoid1 | exact Hth | lia | exact Hlk_onxt |];
            iIntros "Hnoid Hk Hst Hkst Hponxt Hlonxt".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hd";
            [discriminate | exact Hth | reflexivity | lia | exact Hlk_dg |];
            iIntros (dg_p) "Hk Hst Hkst Hpgarb Hlgarb Hd Hdg".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hd";
            [discriminate | exact Hth | reflexivity | lia | exact Hlk_dl |];
            iIntros (dlen_p) "Hk Hst Hkst Hplen Hllen Hd Hdlen".
          match goal with |- _ (wp_block _ ?rho_dg _ ?K_dg) =>
            set (ρ_d0 := rho_dg); set (K_d0 := K_dg)
          end.
          assert (Hfinish_n : forall (fa' fb' : bool),
            (fa' = true -> SatModel.entails F0 [-v; a_val]) ->
            (fb' = true -> SatModel.entails F0 [-v; b_val]) ->
            denoteModule inc_tu **
            dlen_p |-> primR Tint 1$m (Vint dlen) **
            dg_p   |-> primR Tint 1$m (Vint dg) **
            d_p    |-> primR Tint 1$m (Vint d) **
            noid_p |-> primR Tint 1$m (Vint nxt) **
            ng_p   |-> primR Tint 1$m (Vint (ng - 1)) **
            fa_p   |-> primR Tbool 1$m (Vbool fa') **
            fb_p   |-> primR Tbool 1$m (Vbool fb') **
            nv_p   |-> primR Tint 1$m (Vint (-v)) **
            a_p    |-> primR Tint 1$m (Vint a_val) **
            b_p    |-> primR Tint 1$m (Vint b_val) **
            this   |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
            kp     |-> structR kernel_cls 1$m **
            dbR kp 1 db0 **
            occR kp 1 o0 **
            R_frame **
            (Forall (noid_fin ng_fin : Z) (fa_fin fb_fin : bool),
               [| (fa_fin = true -> SatModel.entails F0 [-v; a_val]) /\
                  (fb_fin = true -> SatModel.entails F0 [-v; b_val]) |] -*
               noid_p |-> primR Tint 1$m (Vint noid_fin) -*
               ng_p   |-> primR Tint 1$m (Vint ng_fin) -*
               fa_p   |-> primR Tbool 1$m (Vbool fa_fin) -*
               fb_p   |-> primR Tbool 1$m (Vbool fb_fin) -*
               nv_p   |-> primR Tint 1$m (Vint (-v)) -*
               a_p    |-> primR Tint 1$m (Vint a_val) -*
               b_p    |-> primR Tint 1$m (Vint b_val) -*
               this   |-> structR inc_cls 1$m -*
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
               kp     |-> structR kernel_cls 1$m -*
               dbR kp 1 db0 -*
               occR kp 1 o0 -*
               R_frame -*
               wp_block inc_tu ρ ss K)
            |-- wp_block inc_tu ρ_d0 [] K_d0).
          { unfold ρ_d0, K_d0.
            intros fa' fb' Hfa' Hfb'.
            iIntros "(#Hmod & Hdlen & Hdg & Hd & Hnoid & Hng & Hfa & Hfb & Hnv & Ha & Hb & Hst & Hk & Hkst & Hdb & Hocc & Hrf & Hnext)".
            iApply wp_block_nil.
            iApply (Kdel_int_elim dlen_p dlen); [exact Logic.I | iFrame "Hdlen"].
            iApply (Kdel_int_elim dg_p dg);     [exact Logic.I | iFrame "Hdg"].
            iApply (Kdel_int_elim d_p d);       [exact Logic.I | iFrame "Hd"].
            iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply Kloop_elim_normal. iNext.
            unfold Inv_n; iExists nxt, (ng - 1), fa', fb'; iFrame "∗".
            iSplit; [iPureIntro | iExact "Hmod"].
            refine (conj ltac:(lia) (conj ltac:(lia) (conj (fun Hr0 => ltac:(lia))
                     (conj (or_intror ltac:(lia)) (conj Hsub_nxt (conj Hfa' Hfb')))))). }
          iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (dg = 0))
                    (dg_p |-> primR Tint 1$m (Vint dg)))
            with "Hdg";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_dg | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hdg0) "Hdg". apply bool_decide_eq_true in Hdg0.
             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (dlen = 2))
                       (dlen_p |-> primR Tint 1$m (Vint dlen)))
               with "Hdlen";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_dl | exact int_bound_2 | solve_cmp] |].
             iSplit.
             ++ iIntros (Hdl2) "Hdlen". apply bool_decide_eq_true in Hdl2.
                destruct (dbwf_active _ _ _ Hdbwf d ltac:(lia) Hdg0) as [Hdoff_ge [_ [Hdoff_end _]]].
                set (doff := z_nth db0.(l_cl_off) d 0) in *.
                fold dlen in Hdoff_end; rewrite Hdl2 in Hdoff_end.
                set (dl0 := z_nth db0.(l_db_lits) doff 0).
                set (dl1 := z_nth db0.(l_db_lits) (doff + 1) 0).
                assert (Hlk_doff : db0.(l_cl_off) !! Z.to_nat d = Some doff)
                  by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf); lia).
                assert (Hlk_dl0 : db0.(l_db_lits) !! Z.to_nat doff = Some dl0)
                  by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf); lia).
                assert (Hlk_dl1 : db0.(l_db_lits) !! Z.to_nat (doff + 1) = Some dl1)
                  by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf); lia).
                assert (Hib_doff  : int_bound doff)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hib_doff1 : int_bound (doff + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hib_dl0 : int_bound dl0)
                  by (eapply Forall_lookup_Z; [exact (dbwf_ib_lits _ _ _ Hdbwf) | exact Hlk_dl0]).
                assert (Hib_dl1 : int_bound dl1)
                  by (eapply Forall_lookup_Z; [exact (dbwf_ib_lits _ _ _ Hdbwf) | exact Hlk_dl1]).
                assert (Hcl_d : clause_of_db db0 d = [dl0; dl1]).
                { unfold clause_of_db; fold doff dlen; rewrite Hdl2.
                  exact (adv_eq_z_slice_2 db0.(l_db_lits) doff dl0 dl1 Hdoff_ge Hlk_dl0 Hlk_dl1). }
                pose proof (Hdb_ent d Hd_rng Hdg0) as Hent_d; rewrite Hcl_d in Hent_d.
                assert (Hin_nv : In (-v) [dl0; dl1]).
                { rewrite -Hcl_d.
                  exact (proj2 (proj2 (Hcsnd (-v) d Hvnv (ltac:(rewrite Hnocc -Hhns; exact Hd_in_head))) Hdg0)). }
                set (other_v := if bool_decide (dl1 = -v) then dl0 else dl1).
                pose proof (binary_neg_occ_extract v dl0 dl1 F0 Hin_nv Hent_d) as Hent_oth;
                  cbv zeta in Hent_oth; fold other_v in Hent_oth.
                assert (Hib_oth : int_bound other_v)
                  by (unfold other_v; destruct (bool_decide (dl1 = -v)); assumption).
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hd";
                  [discriminate | exact Hth | reflexivity | lia | exact Hlk_doff |];
                  iIntros (doff_p) "Hk Hst Hkst Hpoff Hloff Hd Hdoff".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hdoff";
                  [discriminate | exact Hth | reflexivity | lia | exact Hlk_dl0 |];
                  iIntros (dl0_p) "Hk Hst Hkst Hplits Hllits Hdoff Hdl0".
                iStep (wp_decl_int_op_var_const inc_tu _ "doff1"%pstring "doff"%pstring Badd) with "Hdoff";
                  [discriminate | reflexivity | exact Hib_doff | exact int_bound_1 | exact Hib_doff1 | reflexivity |];
                  iIntros (doff1_p) "Hdoff Hdoff1".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hdoff1";
                  [discriminate | exact Hth | reflexivity | lia | exact Hlk_dl1 |];
                  iIntros (dl1_p) "Hk Hst Hkst Hplits Hllits Hdoff1 Hdl1".
                iStep wp_decl_int_var with "Hdl1"; [discriminate | reflexivity |];
                  iIntros (oth_p) "Hdl1 Hoth".
                set (ρ_in := Rbind "other"%pstring oth_p (Rbind "dl1"%pstring dl1_p
                              (Rbind "doff1"%pstring doff1_p (Rbind "dl0"%pstring dl0_p
                                (Rbind "doff"%pstring doff_p ρ_d0))))).
                assert (Hlnv_in : _local ρ_in "neg_v"%pstring = nv_p)
                  by (unfold ρ_in, ρ_d0; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlnv).
                assert (Hla_in : _local ρ_in "a"%pstring = a_p)
                  by (unfold ρ_in, ρ_d0; repeat (apply local_Rbind_ne; [discriminate|]); exact Hla).
                assert (Hlb_in : _local ρ_in "b"%pstring = b_p)
                  by (unfold ρ_in, ρ_d0; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlb).
                assert (Hlfa_in : _local ρ_in "found_a"%pstring = fa_p)
                  by (unfold ρ_in, ρ_d0; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlfa).
                assert (Hlfb_in : _local ρ_in "found_b"%pstring = fb_p)
                  by (unfold ρ_in, ρ_d0; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlfb).
                set (fa_n := if bool_decide (other_v = a_val) then true else fa_b).
                set (fb_n := if bool_decide (other_v = b_val) then true else fb_b).
                match goal with |- _ (wp_block _ _ (_ :: ?ss_o1) ?K_o1) =>
                  set (ss_oth := ss_o1); set (K_oth := K_o1)
                end.
                assert (Hafter_oth :
                  denoteModule inc_tu **
                  oth_p   |-> primR Tint 1$m (Vint other_v) **
                  dl1_p   |-> primR Tint 1$m (Vint dl1) **
                  doff1_p |-> primR Tint 1$m (Vint (doff + 1)) **
                  dl0_p   |-> primR Tint 1$m (Vint dl0) **
                  doff_p  |-> primR Tint 1$m (Vint doff) **
                  dlen_p  |-> primR Tint 1$m (Vint dlen) **
                  dg_p    |-> primR Tint 1$m (Vint dg) **
                  d_p     |-> primR Tint 1$m (Vint d) **
                  noid_p  |-> primR Tint 1$m (Vint nxt) **
                  ng_p    |-> primR Tint 1$m (Vint (ng - 1)) **
                  fa_p    |-> primR Tbool 1$m (Vbool fa_b) **
                  fb_p    |-> primR Tbool 1$m (Vbool fb_b) **
                  nv_p    |-> primR Tint 1$m (Vint (-v)) **
                  a_p     |-> primR Tint 1$m (Vint a_val) **
                  b_p     |-> primR Tint 1$m (Vint b_val) **
                  this    |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                  kp      |-> structR kernel_cls 1$m **
                  dbR kp 1 db0 **
                  occR kp 1 o0 **
                  R_frame **
                  (Forall (noid_fin ng_fin : Z) (fa_fin fb_fin : bool),
                     [| (fa_fin = true -> SatModel.entails F0 [-v; a_val]) /\
                        (fb_fin = true -> SatModel.entails F0 [-v; b_val]) |] -*
                     noid_p |-> primR Tint 1$m (Vint noid_fin) -*
                     ng_p   |-> primR Tint 1$m (Vint ng_fin) -*
                     fa_p   |-> primR Tbool 1$m (Vbool fa_fin) -*
                     fb_p   |-> primR Tbool 1$m (Vbool fb_fin) -*
                     nv_p   |-> primR Tint 1$m (Vint (-v)) -*
                     a_p    |-> primR Tint 1$m (Vint a_val) -*
                     b_p    |-> primR Tint 1$m (Vint b_val) -*
                     this   |-> structR inc_cls 1$m -*
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                     kp     |-> structR kernel_cls 1$m -*
                     dbR kp 1 db0 -*
                     occR kp 1 o0 -*
                     R_frame -*
                     wp_block inc_tu ρ ss K)
                  |-- wp_block inc_tu ρ_in ss_oth K_oth).
                { unfold ss_oth, K_oth.
                  iIntros "(#Hmod & Hoth & Hdl1 & Hdoff1 & Hdl0 & Hdoff & Hdlen & Hdg & Hd & Hnoid & Hng & Hfa & Hfb & Hnv & Ha & Hb & Hst & Hk & Hkst & Hdb & Hocc & Hrf & Hnext)".
                  match goal with |- _ (wp_block _ _ (_ :: ?ss_fa0) ?K_fa0) =>
                    set (ss_fa := ss_fa0); set (K_fa := K_fa0)
                  end.
                  assert (Hafter_fa :
                    denoteModule inc_tu **
                    fa_p |-> primR Tbool 1$m (Vbool fa_n) **
                    oth_p |-> primR Tint 1$m (Vint other_v) **
                    a_p   |-> primR Tint 1$m (Vint a_val) **
                    b_p   |-> primR Tint 1$m (Vint b_val) **
                    fb_p  |-> primR Tbool 1$m (Vbool fb_b) **
                    (dl1_p |-> primR Tint 1$m (Vint dl1) **
                     doff1_p |-> primR Tint 1$m (Vint (doff + 1)) **
                     dl0_p |-> primR Tint 1$m (Vint dl0) **
                     doff_p |-> primR Tint 1$m (Vint doff) **
                     dlen_p |-> primR Tint 1$m (Vint dlen) **
                     dg_p |-> primR Tint 1$m (Vint dg) **
                     d_p |-> primR Tint 1$m (Vint d) **
                     noid_p |-> primR Tint 1$m (Vint nxt) **
                     ng_p |-> primR Tint 1$m (Vint (ng - 1)) **
                     nv_p |-> primR Tint 1$m (Vint (-v)) **
                     this |-> structR inc_cls 1$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                     kp |-> structR kernel_cls 1$m ** dbR kp 1 db0 ** occR kp 1 o0 ** R_frame) **
                    (Forall (noid_fin ng_fin : Z) (fa_fin fb_fin : bool),
                       [| (fa_fin = true -> SatModel.entails F0 [-v; a_val]) /\
                          (fb_fin = true -> SatModel.entails F0 [-v; b_val]) |] -*
                       noid_p |-> primR Tint 1$m (Vint noid_fin) -*
                       ng_p |-> primR Tint 1$m (Vint ng_fin) -*
                       fa_p |-> primR Tbool 1$m (Vbool fa_fin) -*
                       fb_p |-> primR Tbool 1$m (Vbool fb_fin) -*
                       nv_p |-> primR Tint 1$m (Vint (-v)) -*
                       a_p |-> primR Tint 1$m (Vint a_val) -*
                       b_p |-> primR Tint 1$m (Vint b_val) -*
                       this |-> structR inc_cls 1$m -*
                       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                       kp |-> structR kernel_cls 1$m -*
                       dbR kp 1 db0 -* occR kp 1 o0 -* R_frame -* wp_block inc_tu ρ ss K)
                    |-- wp_block inc_tu ρ_in ss_fa K_fa).
                  { unfold ss_fa, K_fa.
                    iIntros "(#Hmod & Hfa & Hoth & Ha & Hb & Hfb & (Hdl1 & Hdoff1 & Hdl0 & Hdoff & Hdlen & Hdg & Hd & Hnoid & Hng & Hnv & Hst & Hk & Hkst & Hdb & Hocc & Hrf) & Hnext)".
                    assert (Hfa_n_ent : fa_n = true -> SatModel.entails F0 [-v; a_val]).
                    { unfold fa_n; destruct (bool_decide (other_v = a_val)) eqn:Eoa;
                        [apply bool_decide_eq_true in Eoa; intros _; rewrite -Eoa; exact Hent_oth | exact Hfa_e]. }
                    assert (Hfb_n_ent : fb_n = true -> SatModel.entails F0 [-v; b_val]).
                    { unfold fb_n; destruct (bool_decide (other_v = b_val)) eqn:Eob;
                        [apply bool_decide_eq_true in Eob; intros _; rewrite -Eob; exact Hent_oth | exact Hfb_e]. }
                    iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (other_v = b_val))
                              (oth_p |-> primR Tint 1$m (Vint other_v) ** b_p |-> primR Tint 1$m (Vint b_val)))
                      with "Hoth Hb";
                      [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlb_in | exact Hib_oth | exact Hib_b | solve_cmp] |].
                    iSplit.
                    - iIntros (Hob) "[Hoth Hb]".
                      assert (Hfb_eq : fb_n = true) by (unfold fb_n; rewrite Hob; reflexivity).
                      iStep (wp_stmt_set_local_bool inc_tu _ "found_b"%pstring) with "Hfb";
                        [exact cadical_inc_tu_cpp17 | exact Hlfb_in |]; iIntros "Hfb".
                      iEval (rewrite -(f_equal Vbool Hfb_eq)) in "Hfb".
                      iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                      iApply (Kdel_int_elim oth_p other_v);     [exact Logic.I | iFrame "Hoth"].
                      iApply (Kdel_int_elim dl1_p dl1);         [exact Logic.I | iFrame "Hdl1"].
                      iApply (Kdel_int_elim doff1_p (doff + 1));[exact Logic.I | iFrame "Hdoff1"].
                      iApply (Kdel_int_elim dl0_p dl0);         [exact Logic.I | iFrame "Hdl0"].
                      iApply (Kdel_int_elim doff_p doff);       [exact Logic.I | iFrame "Hdoff"].
                      iApply Kseq_elim_normal. iApply wp_block_nil.
                      iApply Kseq_elim_normal.
                      iApply (Hfinish_n fa_n fb_n Hfa_n_ent Hfb_n_ent); iFrame "∗ #".
                    - iIntros (Hnob) "[Hoth Hb]".
                      assert (Hfb_eq : fb_n = fb_b) by (unfold fb_n; rewrite Hnob; reflexivity).
                      iEval (rewrite -(f_equal Vbool Hfb_eq)) in "Hfb".
                      iApply wp_block_nil.
                      iApply (Kdel_int_elim oth_p other_v);     [exact Logic.I | iFrame "Hoth"].
                      iApply (Kdel_int_elim dl1_p dl1);         [exact Logic.I | iFrame "Hdl1"].
                      iApply (Kdel_int_elim doff1_p (doff + 1));[exact Logic.I | iFrame "Hdoff1"].
                      iApply (Kdel_int_elim dl0_p dl0);         [exact Logic.I | iFrame "Hdl0"].
                      iApply (Kdel_int_elim doff_p doff);       [exact Logic.I | iFrame "Hdoff"].
                      iApply Kseq_elim_normal. iApply wp_block_nil.
                      iApply Kseq_elim_normal.
                      iApply (Hfinish_n fa_n fb_n Hfa_n_ent Hfb_n_ent); iFrame "∗ #". }
                  iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (other_v = a_val))
                            (oth_p |-> primR Tint 1$m (Vint other_v) ** a_p |-> primR Tint 1$m (Vint a_val)))
                    with "Hoth Ha";
                    [intros ?; apply wp_cmp_locals; [reflexivity | exact Hla_in | exact Hib_oth | exact Hib_a | solve_cmp] |].
                  iSplit.
                  * iIntros (Hoa) "[Hoth Ha]".
                    assert (Hfa_eq : fa_n = true) by (unfold fa_n; rewrite Hoa; reflexivity).
                    iStep (wp_stmt_set_local_bool inc_tu _ "found_a"%pstring) with "Hfa";
                      [exact cadical_inc_tu_cpp17 | exact Hlfa_in |]; iIntros "Hfa".
                    iEval (rewrite -(f_equal Vbool Hfa_eq)) in "Hfa".
                    iApply wp_block_nil. iApply Kseq_elim_normal.
                    iApply Hafter_fa; iFrame "∗ #".
                  * iIntros (Hnoa) "[Hoth Ha]".
                    assert (Hfa_eq : fa_n = fa_b) by (unfold fa_n; rewrite Hnoa; reflexivity).
                    iEval (rewrite -(f_equal Vbool Hfa_eq)) in "Hfa".
                    iApply Hafter_fa; iFrame "∗ #". }
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (dl1 = -v))
                          (dl1_p |-> primR Tint 1$m (Vint dl1) ** nv_p |-> primR Tint 1$m (Vint (-v))))
                  with "Hdl1 Hnv";
                  [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlnv_in | exact Hib_dl1 | exact Hib_nv | solve_cmp] |].
                iSplit.
                ** iIntros (Heq_d1) "[Hdl1 Hnv]".
                   assert (Ho_eq : other_v = dl0) by (unfold other_v; rewrite Heq_d1; reflexivity).
                   iStep (wp_stmt_set_local_var inc_tu _ "other"%pstring "dl0"%pstring) with "Hoth Hdl0";
                     [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hoth Hdl0".
                   iEval (rewrite -(f_equal Vint Ho_eq)) in "Hoth".
                   iApply wp_block_nil. iApply Kseq_elim_normal.
                   iApply Hafter_oth; unfold dbR, occR; iFrame "∗ #".
                ** iIntros (Hne_d1) "[Hdl1 Hnv]".
                   assert (Ho_eq : other_v = dl1) by (unfold other_v; rewrite Hne_d1; reflexivity).
                   iEval (rewrite -(f_equal Vint Ho_eq)) in "Hoth".
                   iApply Hafter_oth; unfold dbR, occR; iFrame "∗ #".
             ++ iIntros (_) "Hdlen".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply (Hfinish_n fa_b fb_b Hfa_e Hfb_e); unfold dbR, occR; iFrame "∗ #".
          -- iIntros (_) "Hdg".
             iApply (Hfinish_n fa_b fb_b Hfa_e Hfb_e); unfold dbR, occR; iFrame "∗ #".
      + apply bool_decide_eq_false in Hge0.
        iExists false. iSplitR; [done|].
        iApply ("Hnext" $! n_oid ng fa_b fb_b with "[%] Hnoid Hng Hfa Hfb Hnv Ha Hb Hst Hk Hkst Hdb Hocc Hrf");
          exact (conj Hfa_e Hfb_e).
    - unfold Inv_n. iExists head_ns, n_occ, false, false; iFrame "∗ #"; iPureIntro.
      refine (conj Hhead_b (conj ltac:(lia) (conj (fun Hb => ltac:(discriminate))
               (conj (or_intror ltac:(lia)) (conj (fun _ x Hx => Hx)
               (conj (fun Hb => ltac:(discriminate)) (fun Hb => ltac:(discriminate)))))))).
  Qed.

  (** Total-correctness proof of `IncrementalKernel::congruence_round()`: *)
  Theorem wp_inc_congruence_round (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_orig)                      = idt.(id_orig) /\
          idt'.(id_query)                     = idt.(id_query) /\
          idt'.(id_prot).(ip_num_protected)   = idt.(id_prot).(ip_num_protected) /\
          idt'.(id_prot).(l_uvar)             = idt.(id_prot).(l_uvar) /\
          idt'.(id_prot).(l_frozen)           = idt.(id_prot).(l_frozen) /\
          idt'.(id_prot).(l_prot)             = idt.(id_prot).(l_prot) /\
          idt'.(id_kd).(kd_heur).(kh_conflicts)    = idt.(id_kd).(kd_heur).(kh_conflicts) /\
          idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
          (idt.(id_ctrl).(ic_perm_unsat) = true ->
           idt'.(id_ctrl).(ic_perm_unsat) = true /\ idt'.(id_kd).(kd_core).(kc_unsat) = true) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
           idt'.(id_ctrl).(ic_perm_unsat) = false /\
           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
           idt'.(id_ctrl).(ic_assump_level) = 0) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_congruence_round [this] Q.
  Proof.
    set (N  := idt.(id_kd).(kd_core).(kc_max_var)).
    set (kp := idt.(id_ctrl).(ic_kp)).
    lazymatch goal with |- _ ** (_ ** ?Qp) |-- _ => set (PostQ_cr := Qp) end.
    rewrite bi.sep_assoc.
    unfold m_inc_congruence_round.
    apply wp_method_block0; [reflexivity|].
    iIntros "(_ & (#Hmod & Hact0) & HQ)".
    (* 1. `simplify_root(); bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
    iStep wp_call_inc_simplify_root with "Hmod Hact0"; [reflexivity|].
    iIntros (idt1 (Hpost1 & Hpr1 & Hsc1 & Hh1 & Ho1 & He1 & Hku1_t & Hku1_f)) "[Hraw1 %Hact1]".
    pose proof Hpost1 as (Hmv1 & Hkp1 & _); fold N in Hmv1; fold kp in Hkp1.
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw1" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r1) & Hheur & Hdb & Hwatch & Hocc & Hext))".
    iEval (rewrite Hkp1) in "Hk Hkst Hm Hku Hc_r1 Hheur Hdb Hwatch Hocc Hext".
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
      iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt1.(id_kd).(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool idt1.(id_kd).(kd_core).(kc_unsat))))
      with "Hku0";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (Hku_true) "Hku0".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt1 Hact1 Hku_true) as Hact_u1.
      assert (Hpost_u1 : adv_eq_pass_post idt (idt_set_perm_unsat idt1)).
      { eapply adv_eq_pass_post_trans; [exact Hpost1|].
        unfold adv_eq_pass_post; simpl.
        refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl
               (conj (fun _ => conj eq_refl Hku_true) (fun Hb => ltac:(congruence))))))))))))))). }
      iEval (rewrite -Hkp1) in "Hk Hkst Hm Hku Hc_r1 Hheur Hdb Hwatch Hocc Hext".
      unfold PostQ_cr; iApply ("HQ" $! rp (idt_set_perm_unsat idt1)
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r1 Hheur Hdb Hwatch Hocc Hext] Hrp").
      + exact Hpost_u1.
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u1.
    - iIntros (Hku_false) "Hku0".
      destruct (Hku1_f Hku_false) as (_ & Hpu1_f & Hlvl1_0 & Hal1_0 & Hsimp1 & Hel1).
      iEval (rewrite -Hkp1) in "Hk Hkst Hm Hku Hc_r1 Hheur Hdb Hwatch Hocc Hext".
      iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt1)
        with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r1 Hheur Hdb Hwatch Hocc Hext]" as "Hact1".
      { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact1. }
      (* 2. `build_occ(false); int n_occ = k->num_occ; int lcap0 = k->lits_cap; if (n_occ >= lcap0) ...` *)
      iStep (wp_call_inc_build_occ _ false) with "Hmod Hact1"; [reflexivity|].
      iIntros (o2 (Howf2 & Haowf2 & _ & Hcsnd2_imp)) "[Hraw2 %Hact2]".
      pose proof (Hcsnd2_imp eq_refl) as Hcsnd2.
      set (kd2 := {| kd_core  := idt1.(id_kd).(kd_core);
                     kd_heur  := idt1.(id_kd).(kd_heur);
                     kd_db    := idt1.(id_kd).(kd_db);
                     kd_watch := idt1.(id_kd).(kd_watch);
                     kd_occ   := o2;
                     kd_ext   := idt1.(id_kd).(kd_ext) |}) in *.
      set (idt2 := {| id_ctrl    := idt1.(id_ctrl);
                      id_orig    := idt1.(id_orig);
                      id_prot    := idt1.(id_prot);
                      id_query   := idt1.(id_query);
                      id_scratch := idt1.(id_scratch);
                      id_kd      := kd2 |}) in *.
      assert (Hpost2 : adv_eq_pass_post idt idt2) by exact Hpost1.
      pose proof (iai_kernel _ _ _ _ Hact2) as Hkinv2.
      pose proof (kinv_core _ _ Hkinv2) as Hcwf2.
      pose proof (kinv_db   _ _ Hkinv2) as Hdbwf2.
      pose proof (iai_scratch _ _ _ _ Hact2) as Hscwf2.
      pose proof (iai_prot    _ _ _ _ Hact2) as Hpwf2.
      simpl in Hcwf2, Hdbwf2, Hscwf2, Hpwf2; rewrite Hmv1 in Hdbwf2, Hscwf2, Hpwf2, Howf2, Haowf2, Hcsnd2.
      pose proof (cwf_vars_bnd _ _ Hcwf2) as HN_b; simpl in HN_b; rewrite Hmv1 in HN_b.
      set (NC    := idt1.(id_kd).(kd_db).(kdb_num_clauses)) in *.
      set (n_occ := o2.(ko_num_occ)) in *.
      set (lcap0 := idt1.(id_kd).(kd_db).(kdb_lits_cap)) in *.
      pose proof (owf_cnt_bnd  _ _ _ _ Howf2) as Hno_b; fold n_occ lcap0 in Hno_b.
      pose proof (dbwf_lcap_bnd _ _ _ Hdbwf2) as Hlcap_b; fold lcap0 in Hlcap_b.
      assert (Hib_nocc  : int_bound n_occ) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hib_lcap0 : int_bound lcap0) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      unfold inc_rawR, incCtrlR, kernel_rawR, dbR, occR.
      iDestruct "Hraw2" as "(Hst & (Hk & Hctrl_r2) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hdb_r) & Hwatch & (Hno & Hocc_r) & Hext))".
      simpl; iEval (rewrite Hkp1) in "Hk Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hdb_r Hwatch Hno Hocc_r Hext".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hno"; [reflexivity|];
        iIntros (nocc_p) "Hk Hst Hkst Hno Hnocc".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hlc"; [reflexivity|];
        iIntros (lcap0_p) "Hk Hst Hkst Hlc Hlcap0".
      iAssert (dbR kp 1 idt1.(id_kd).(kd_db)) with "[Hnc Hcc Hnl Hlc Hdb_r]" as "Hdb".
      { unfold dbR; iFrame. }
      iAssert (occR kp 1 o2) with "[Hno Hocc_r]" as "Hocc".
      { unfold occR; iFrame. }
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (n_occ >= lcap0))
                (nocc_p |-> primR Tint 1$m (Vint n_occ) ** lcap0_p |-> primR Tint 1$m (Vint lcap0)))
        with "Hnocc Hlcap0";
        [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_nocc | exact Hib_lcap0 | solve_cmp] |].
      iSplit.
      + iIntros (Hno_ge) "[Hnocc Hlcap0]".
        iEval (unfold coreR) in "Hcore".
        iDestruct "Hcore" as "(Hm & Hcore_r)".
        iEval (rewrite Hmv1) in "Hm".
        iStep wp_stmt_k_rebuild_watches with "Hmod Hk Hst Hkst Hm Hdb Hwatch";
          [reflexivity | exact HN_b | exact Hdbwf2 |
           pose proof (WatchWF_to_raw _ _ _ (kinv_watch _ _ Hkinv2)) as Hraw; simpl in Hraw; rewrite Hmv1 in Hraw; exact Hraw |].
        iIntros (db_f w_f (Hdb_f & Hperm_f & Hirr_f & Hcl_f & Hwwf_f))
          "Hk Hst Hkst Hm Hdb_f Hw_f".
        iEval (rewrite -Hmv1) in "Hm".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_int_elim lcap0_p lcap0);   [exact Logic.I | iFrame "Hlcap0"].
        iApply (Kdel_int_elim nocc_p n_occ);    [exact Logic.I | iFrame "Hnocc"].
        iApply (Kdel_bool_elim ku0_p _);    [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
        rewrite -Hmv1 in Hdb_f, Hwwf_f, Hscwf2.
        pose proof (active_rebuild_watches_preserves_inv F_Added C_pending CB_pending
                      idt2 idt2.(id_scratch) db_f w_f Hact2 Hpu1_f Hku_false Hlvl1_0
                      Hdb_f Hperm_f Hirr_f Hcl_f Hwwf_f Hscwf2) as Hact_rw.
        set (kd_rw := {| kd_core := kd2.(kd_core); kd_heur := kd2.(kd_heur);
                         kd_db := db_f; kd_watch := w_f;
                         kd_occ := kd2.(kd_occ); kd_ext := kd2.(kd_ext) |}).
        assert (Hpost_rw : adv_eq_pass_post idt (idt_update_kd_sc idt2 idt2.(id_scratch) kd_rw)).
        { eapply adv_eq_pass_post_trans; [exact Hpost2|].
          unfold adv_eq_pass_post; simpl.
          refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj (fun Hb => ltac:(congruence))
                                     (fun _ => conj eq_refl (conj Hlvl1_0 eq_refl))))))))))))))). }
        iEval (rewrite -Hkp1) in "Hk Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext".
        iEval (rewrite Hpu1_f Hal1_0) in "Hctrl_r2".
        unfold PostQ_cr; iApply ("HQ" $! rp (idt_update_kd_sc idt2 idt2.(id_scratch) kd_rw)
                  with "[%] [Hst Hk Hctrl_r2 Horig Hprot Hqry Hscr Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext] Hrp").
        * exact Hpost_rw.
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_rw.
      + iIntros (Hno_lt) "[Hnocc Hlcap0]". apply bool_decide_eq_false in Hno_lt.
        (* 3. Clear gate scratch arrays (`v = 1 .. mv`) *)
        assert (HN_ib  : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (zero_p) "Hzero".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
        iEval (unfold coreR) in "Hcore".
        iDestruct "Hcore" as "(Hm & Hcore_r)".
        iEval (rewrite Hmv1) in "Hm".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|];
          iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
        iEval (rewrite -Hmv1) in "Hm".
        iAssert (coreR kp 1 idt1.(id_kd).(kd_core)) with "[Hm Hcore_r]" as "Hcore".
        { unfold coreR; iFrame. }
        iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (v_p) "Hv".
        set (sc0 := idt1.(id_scratch)) in *.
        iEval (unfold incScratchR) in "Hscr".
        iDestruct "Hscr" as "(Hrc & Hwrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
        set (Rest_clr :=
          (mv_p    |-> primR Tint 1$m (Vint N) **
           one_p   |-> primR Tint 1$m (Vint 1) **
           lcap0_p |-> primR Tint 1$m (Vint lcap0) **
           nocc_p  |-> primR Tint 1$m (Vint n_occ) **
           ku0_p   |-> primR Tbool 1$m (Vbool false) **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
           (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_var_cap)) **
            this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_perm_unsat)) **
            this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_assump_conflict)) **
            this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_assump_level))) **
           incOrigR this 1 idt1.(id_orig) **
           incProtR this 1 idt1.(id_prot) **
           incQueryR this 1 idt1.(id_query) **
           (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_rephase_count)) **
            this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_walk_rng)) **
            this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_next_rephase)) **
            this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
            this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_work)) **
            this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_dom)) **
            this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
            int_arrR 1 sc0.(p_lmark) sc0.(l_lmark) **
            int_arrR 1 sc0.(p_work) sc0.(l_work) **
            int_arrR 1 sc0.(p_dom) sc0.(l_dom) **
            int_arrR 1 sc0.(p_bphs) sc0.(l_bphs)) **
           kp |-> structR kernel_cls 1$m **
           coreR kp 1 idt1.(id_kd).(kd_core) **
           heurR kp 1 idt1.(id_kd).(kd_heur) **
           dbR kp 1 idt1.(id_kd).(kd_db) **
           watchR kp 1 idt1.(id_kd).(kd_watch) **
           occR kp 1 o2 **
           extR kp 1 idt1.(id_kd).(kd_ext) **
           PostQ_cr)%I).
        set (Inv_clr := fun (rem_c : nat) =>
          (Exists (v : Z) (gt g1 g2 g3 : list Z),
             [| v = N + 1 - Z.of_nat rem_c /\
                1 <= v <= N + 1 /\
                Z.of_nat (length gt) = N + 1 /\
                Z.of_nat (length g1) = N + 1 /\
                Z.of_nat (length g2) = N + 1 /\
                Z.of_nat (length g3) = N + 1 /\
                List.Forall int_bound gt /\
                List.Forall int_bound g1 /\
                List.Forall int_bound g2 /\
                List.Forall int_bound g3 /\
                (forall u : Z, 1 <= u < v -> z_nth gt u 0 = 0) |] **
             denoteModule inc_tu **
             v_p    |-> primR Tint 1$m (Vint v) **
             mv_p   |-> primR Tint 1$m (Vint N) **
             zero_p |-> primR Tint 1$m (Vint 0) **
             this   |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
             this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
             this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
             this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g3)) **
             int_arrR 1 sc0.(p_gt) gt **
             int_arrR 1 sc0.(p_g1) g1 **
             int_arrR 1 sc0.(p_g2) g2 **
             int_arrR 1 sc0.(p_g3) g3 **
             (one_p   |-> primR Tint 1$m (Vint 1) **
              lcap0_p |-> primR Tint 1$m (Vint lcap0) **
              nocc_p  |-> primR Tint 1$m (Vint n_occ) **
              ku0_p   |-> primR Tbool 1$m (Vbool false) **
              this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
              (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_var_cap)) **
               this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_perm_unsat)) **
               this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_assump_conflict)) **
               this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_assump_level))) **
              incOrigR this 1 idt1.(id_orig) **
              incProtR this 1 idt1.(id_prot) **
              incQueryR this 1 idt1.(id_query) **
              (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_rephase_count)) **
               this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_walk_rng)) **
               this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_next_rephase)) **
               this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
               this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_work)) **
               this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_dom)) **
               this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
               int_arrR 1 sc0.(p_lmark) sc0.(l_lmark) **
               int_arrR 1 sc0.(p_work) sc0.(l_work) **
               int_arrR 1 sc0.(p_dom) sc0.(l_dom) **
               int_arrR 1 sc0.(p_bphs) sc0.(l_bphs)) **
              kp |-> structR kernel_cls 1$m **
              coreR kp 1 idt1.(id_kd).(kd_core) **
              heurR kp 1 idt1.(id_kd).(kd_heur) **
              dbR kp 1 idt1.(id_kd).(kd_db) **
              watchR kp 1 idt1.(id_kd).(kd_watch) **
              occR kp 1 o2 **
              extR kp 1 idt1.(id_kd).(kd_ext) **
              PostQ_cr))%I).
        clear Rest_clr.
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_clr (Z.to_nat N)
                  with "[Hv Hmv_l Hzero Hst Hpgt Hpg1 Hpg2 Hpg3 Hlgt Hlg1 Hlg2 Hlg3 Hone Hlcap0 Hnocc Hku0 Hk Hctrl_r2 Horig Hprot Hqry Hrc Hwrng Hnreph Hplm Hpwk Hpdm Hpbp Hllm Hlwk Hldm Hlbp Hkst Hcore Hheur Hdb Hwatch Hocc Hext HQ]").
        * (* Base `v = N + 1` of clear loop -> Gate Extraction Loop (`v = 1 .. mv`) *)
          unfold Inv_clr.
          iDestruct 1 as (v_c gt_c g1_c g2_c g3_c (Hv_eq & _ & Hlgt_c & Hlg1_c & Hlg2_c & Hlg3_c & Higt_c & Hig1_c & Hig2_c & Hig3_c & Hz_gt_c))
            "(#Hm_c & Hv & Hmv_l & Hzero & Hst & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hlgt & Hlg1 & Hlg2 & Hlg3 & Hone & Hlcap0 & Hnocc & Hku0 & Hk & Hctrl_r2 & Horig & Hprot & Hqry & Hscr_r & Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
          replace v_c with (N + 1) in * by lia.
          iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
            with "Hv Hmv_l";
            [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
          iIntros (ft_c Hft_c) "[Hv Hmv_l]". iSplitR; [done|].
          (* 4. `v = 1; while (v <= mv) { ... }` (Gate Extraction Loop) *)
          iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring) with "Hv";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
          destruct (ksi_active _ _ (kinv_sem _ _ Hkinv2) Hku_false) as [_ [Hdb_ent2 _]].
          set (F2 := F_irred_of kd2) in *.
          set (Rest_ext :=
            (zero_p  |-> primR Tint 1$m (Vint 0) **
             lcap0_p |-> primR Tint 1$m (Vint lcap0) **
             ku0_p   |-> primR Tbool 1$m (Vbool false) **
             (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_var_cap)) **
              this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_perm_unsat)) **
              this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_assump_conflict)) **
              this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_assump_level))) **
             incOrigR this 1 idt1.(id_orig) **
             incProtR this 1 idt1.(id_prot) **
             incQueryR this 1 idt1.(id_query) **
             (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_rephase_count)) **
              this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_walk_rng)) **
              this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_next_rephase)) **
              this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
              this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_work)) **
              this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_dom)) **
              this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
              this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g3)) **
              int_arrR 1 sc0.(p_lmark) sc0.(l_lmark) **
              int_arrR 1 sc0.(p_work) sc0.(l_work) **
              int_arrR 1 sc0.(p_dom) sc0.(l_dom) **
              int_arrR 1 sc0.(p_bphs) sc0.(l_bphs) **
              int_arrR 1 sc0.(p_g3) g3_c) **
             heurR kp 1 idt1.(id_kd).(kd_heur) **
             watchR kp 1 idt1.(id_kd).(kd_watch) **
             extR kp 1 idt1.(id_kd).(kd_ext) **
             PostQ_cr)%I).
          iAssert Rest_ext
            with "[Hzero Hlcap0 Hku0 Hctrl_r2 Horig Hprot Hqry Hscr_r Hpg3 Hlg3 Hheur Hwatch Hext HQ]" as "Hrest_ext".
          { unfold Rest_ext; iFrame. }
          set (Inv_ext := fun (rem_v : nat) =>
            (Exists (v : Z) (gt_v g1_v g2_v : list Z),
               [| v = N + 1 - Z.of_nat rem_v /\
                  1 <= v <= N + 1 /\
                  Z.of_nat (length gt_v) = N + 1 /\
                  Z.of_nat (length g1_v) = N + 1 /\
                  Z.of_nat (length g2_v) = N + 1 /\
                  List.Forall int_bound gt_v /\
                  List.Forall int_bound g1_v /\
                  List.Forall int_bound g2_v /\
                  (forall u : Z, v <= u <= N -> z_nth gt_v u 0 = 0) /\
                  (forall u : Z, 1 <= u < v -> z_nth gt_v u 0 = 1 ->
                     CdclModel.valid_lit_n N (z_nth g1_v u 0) /\
                     CdclModel.valid_lit_n N (z_nth g2_v u 0) /\
                     AdvancedInprocModel.is_and_gate F2 u (z_nth g1_v u 0) (z_nth g2_v u 0)) |] **
               denoteModule inc_tu **
               v_p    |-> primR Tint 1$m (Vint v) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               one_p  |-> primR Tint 1$m (Vint 1) **
               nocc_p |-> primR Tint 1$m (Vint n_occ) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
               this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
               this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
               int_arrR 1 sc0.(p_gt) gt_v **
               int_arrR 1 sc0.(p_g1) g1_v **
               int_arrR 1 sc0.(p_g2) g2_v **
               kp |-> structR kernel_cls 1$m **
               coreR kp 1 idt1.(id_kd).(kd_core) **
               dbR kp 1 idt1.(id_kd).(kd_db) **
               occR kp 1 o2 **
               Rest_ext)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ext (Z.to_nat N)
                    with "[Hv Hmv_l Hone Hnocc Hst Hk Hpgt Hpg1 Hpg2 Hlgt Hlg1 Hlg2 Hkst Hcore Hdb Hocc Hrest_ext]").
          -- (* Base `v = N + 1` of Gate Extraction Loop -> Congruence Closure Loop (`u = 1 .. mv`) *)
             unfold Inv_ext, Rest_ext.
             iDestruct 1 as (v_e gt_fin g1_fin g2_fin (Hv_e_eq & _ & Hlgt_f & Hlg1_f & Hlg2_f & Higt_f & Hig1_f & Hig2_f & _ & Hgate_fin))
               "(#Hm_e & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hzero & Hlcap0 & Hku0 & Hctrl_r2 & Horig & Hprot & Hqry & (Hrc & Hwrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlg3) & Hheur & Hwatch & Hext & HQ)".
             replace v_e with (N + 1) in * by lia.
             iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
               with "Hv Hmv_l";
               [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
             iIntros (ft_e Hft_e) "[Hv Hmv_l]". iSplitR; [done|].
             set (sc_fin := sc_update_gates sc0 gt_fin g1_fin g2_fin g3_c).
             pose proof (sc_update_gates_wf N sc0 gt_fin g1_fin g2_fin g3_c
                           Hscwf2 Hlgt_f Hlg1_f Hlg2_f Hlg3_c Higt_f Hig1_f Hig2_f Hig3_c) as Hscwf_fin.
             set (idt3 := {| id_ctrl    := idt2.(id_ctrl);
                             id_orig    := idt2.(id_orig);
                             id_prot    := idt2.(id_prot);
                             id_query   := idt2.(id_query);
                             id_scratch := sc_fin;
                             id_kd      := kd2 |}).
             assert (Hact3 : IncActiveInv F_Added C_pending CB_pending idt3).
             { destruct Hact2; constructor; simpl in *; try assumption; rewrite Hmv1; exact Hscwf_fin. }
             assert (Hpost3 : adv_eq_pass_post idt idt3) by exact Hpost2.
             iEval (rewrite -Hkp1) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
             iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt3)
               with "[Hst Hk Hctrl_r2 Horig Hprot Hqry Hrc Hwrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact3".
             { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact3. }
             (* 5. `int u = 1; while (u <= mv) { ... }` (Congruence Closure Loop) *)
             iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (u_p) "Hu".
             set (Inv_cong := fun (rem_u : nat) =>
               (Exists (u : Z) (idt_u : IncData),
                  [| u = N + 1 - Z.of_nat rem_u /\
                     1 <= u <= N + 1 /\
                     adv_eq_pass_post idt idt_u /\
                     idt_u.(id_kd).(kd_core).(kc_max_var) = N /\
                     idt_u.(id_kd).(kd_core).(kc_unsat) = false /\
                     idt_u.(id_kd).(kd_core).(kc_level) = 0 /\
                     idt_u.(id_ctrl).(ic_perm_unsat) = false /\
                     idt_u.(id_ctrl).(ic_assump_level) = 0 /\
                     idt_u.(id_scratch) = sc_fin /\
                     idt_u.(id_prot).(l_prot) = idt1.(id_prot).(l_prot) /\
                     (forall g : Z, 1 <= g <= N -> z_nth gt_fin g 0 = 1 ->
                        CdclModel.valid_lit_n N (z_nth g1_fin g 0) /\
                        CdclModel.valid_lit_n N (z_nth g2_fin g 0) /\
                        (elim_of_core idt_u.(id_kd).(kd_core) g = false ->
                         elim_of_core idt_u.(id_kd).(kd_core) (SatModel.lit_var (z_nth g1_fin g 0)) = false ->
                         elim_of_core idt_u.(id_kd).(kd_core) (SatModel.lit_var (z_nth g2_fin g 0)) = false ->
                         AdvancedInprocModel.is_and_gate (F_irred_of idt_u.(id_kd)) g
                           (z_nth g1_fin g 0) (z_nth g2_fin g 0))) |] **
                  denoteModule inc_tu **
                  u_p     |-> primR Tint 1$m (Vint u) **
                  v_p     |-> primR Tint 1$m (Vint (N + 1)) **
                  mv_p    |-> primR Tint 1$m (Vint N) **
                  one_p   |-> primR Tint 1$m (Vint 1) **
                  zero_p  |-> primR Tint 1$m (Vint 0) **
                  lcap0_p |-> primR Tint 1$m (Vint lcap0) **
                  nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                  ku0_p   |-> primR Tbool 1$m (Vbool false) **
                  inc_activeR this 1 F_Added C_pending CB_pending idt_u **
                  PostQ_cr)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_cong (Z.to_nat N)
                       with "[Hu Hv Hmv_l Hone Hzero Hlcap0 Hnocc Hku0 Hact3 HQ]").
             ++ (* Base `u = N + 1` of Congruence Closure Loop: `simplify_root(); ... k->rebuild_watches();` *)
                unfold Inv_cong.
                iDestruct 1 as (u_f idt_u (Hu_f_eq & _ & Hpost_u & Hmv_u & _))
                  "(#Hm_u & Hu & Hv & Hmv_l & Hone & Hzero & Hlcap0 & Hnocc & Hku0 & Hact_u & HQ)".
                replace u_f with (N + 1) in * by lia.
                iStep (wp_cmp_locals inc_tu _ Ble "u"%pstring "mv"%pstring u_p mv_p 1 1 (N + 1) N false)
                  with "Hu Hmv_l";
                  [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                iIntros (ft_u Hft_u) "[Hu Hmv_l]". iSplitR; [done|].
                iStep wp_call_inc_simplify_root with "Hm_u Hact_u"; [reflexivity|].
                iIntros (idt4 (Hpost4 & _ & _ & _ & _ & _ & Hku4_t & Hku4_f)) "[Hraw4 %Hact4]".
                pose proof (adv_eq_pass_post_trans idt idt_u idt4 Hpost_u Hpost4) as Hpost_fin0.
                pose proof Hpost_fin0 as (Hmv4 & Hkp4 & _); fold N in Hmv4; fold kp in Hkp4.
                unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
                iDestruct "Hraw4" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r4) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                iEval (rewrite Hkp4) in "Hk Hkst Hm Hku Hc_r4 Hheur Hdb Hwatch Hocc Hext".
                iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
                  iIntros (kue_p) "Hk Hst Hkst Hku Hkue".
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt4.(id_kd).(kd_core).(kc_unsat)
                          (kue_p |-> primR Tbool 1$m (Vbool idt4.(id_kd).(kd_core).(kc_unsat))))
                  with "Hkue";
                  [intros ?; apply wp_op_local_bool_only; reflexivity |].
                iSplit.
                ** iIntros (Hkue_t) "Hkue".
                   iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
                     [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
                   iApply wp_block_return_void; [reflexivity|].
                   iApply Kseq_elim_ret_void.
                   iApply (Kdel_bool_elim kue_p _);        [exact Logic.I | iFrame "Hkue"].
                   iApply (Kdel_int_elim u_p (N + 1));     [exact Logic.I | iFrame "Hu"].
                   iApply (Kdel_int_elim v_p (N + 1));     [exact Logic.I | iFrame "Hv"].
                   iApply (Kdel_int_elim mv_p N);          [exact Logic.I | iFrame "Hmv_l"].
                   iApply (Kdel_int_elim one_p 1);         [exact Logic.I | iFrame "Hone"].
                   iApply (Kdel_int_elim zero_p 0);        [exact Logic.I | iFrame "Hzero"].
                   iApply (Kdel_int_elim lcap0_p lcap0);   [exact Logic.I | iFrame "Hlcap0"].
                   iApply (Kdel_int_elim nocc_p n_occ);    [exact Logic.I | iFrame "Hnocc"].
                   iApply (Kdel_bool_elim ku0_p _);    [exact Logic.I | iFrame "Hku0"].
                   iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                   pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt4 Hact4 Hkue_t) as Hact_u4.
                   assert (Hpost_u4 : adv_eq_pass_post idt (idt_set_perm_unsat idt4)).
                   { eapply adv_eq_pass_post_trans; [exact Hpost_fin0|].
                     unfold adv_eq_pass_post; simpl.
                     refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj eq_refl (conj eq_refl
                            (conj (fun _ => conj eq_refl Hkue_t) (fun Hb => ltac:(congruence))))))))))))))). }
                   iEval (rewrite -Hkp4) in "Hk Hkst Hm Hku Hc_r4 Hheur Hdb Hwatch Hocc Hext".
                   unfold PostQ_cr; iApply ("HQ" $! rp (idt_set_perm_unsat idt4)
                             with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r4 Hheur Hdb Hwatch Hocc Hext] Hrp").
                   --- exact Hpost_u4.
                   --- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u4.
                ** iIntros (Hkue_f) "Hkue".
                   destruct (Hku4_f Hkue_f) as (_ & Hpu4_f & Hlvl4_0 & Hal4_0 & _).
                   pose proof (iai_kernel _ _ _ _ Hact4) as Hkinv4.
                   iEval (rewrite Hmv4) in "Hm".
                   iStep wp_stmt_k_rebuild_watches with "Hm_u Hk Hst Hkst Hm Hdb Hwatch";
                     [reflexivity | exact HN_b | rewrite -Hmv4; exact (kinv_db _ _ Hkinv4) |
                      rewrite -Hmv4; exact (WatchWF_to_raw _ _ _ (kinv_watch _ _ Hkinv4)) |].
                   iIntros (db_e w_e (Hdb_e & Hperm_e & Hirr_e & Hcl_e & Hwwf_e))
                     "Hk Hst Hkst Hm Hdb_e Hw_e".
                   iEval (rewrite -Hmv4) in "Hm".
                   iApply wp_block_nil.
                   iApply (Kdel_bool_elim kue_p _);        [exact Logic.I | iFrame "Hkue"].
                   iApply (Kdel_int_elim u_p (N + 1));     [exact Logic.I | iFrame "Hu"].
                   iApply (Kdel_int_elim v_p (N + 1));     [exact Logic.I | iFrame "Hv"].
                   iApply (Kdel_int_elim mv_p N);          [exact Logic.I | iFrame "Hmv_l"].
                   iApply (Kdel_int_elim one_p 1);         [exact Logic.I | iFrame "Hone"].
                   iApply (Kdel_int_elim zero_p 0);        [exact Logic.I | iFrame "Hzero"].
                   iApply (Kdel_int_elim lcap0_p lcap0);   [exact Logic.I | iFrame "Hlcap0"].
                   iApply (Kdel_int_elim nocc_p n_occ);    [exact Logic.I | iFrame "Hnocc"].
                   iApply (Kdel_bool_elim ku0_p _);        [exact Logic.I | iFrame "Hku0"].
                   iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                   rewrite -Hmv4 in Hdb_e, Hwwf_e.
                   pose proof (active_rebuild_watches_preserves_inv F_Added C_pending CB_pending
                                 idt4 idt4.(id_scratch) db_e w_e Hact4 Hpu4_f Hkue_f Hlvl4_0
                                 Hdb_e Hperm_e Hirr_e Hcl_e Hwwf_e (iai_scratch _ _ _ _ Hact4)) as Hact_end.
                   set (kd_end := {| kd_core := idt4.(id_kd).(kd_core); kd_heur := idt4.(id_kd).(kd_heur);
                                     kd_db := db_e; kd_watch := w_e;
                                     kd_occ := idt4.(id_kd).(kd_occ); kd_ext := idt4.(id_kd).(kd_ext) |}).
                   assert (Hpost_end : adv_eq_pass_post idt (idt_update_kd_sc idt4 idt4.(id_scratch) kd_end)).
                   { eapply adv_eq_pass_post_trans; [exact Hpost_fin0|].
                     unfold adv_eq_pass_post; simpl.
                     refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj eq_refl (conj eq_refl (conj (fun Hb => ltac:(congruence))
                                                (fun _ => conj eq_refl (conj Hlvl4_0 eq_refl))))))))))))))). }
                   iEval (rewrite -Hkp4) in "Hk Hkst Hm Hku Hc_r4 Hheur Hdb_e Hw_e Hocc Hext".
                   iEval (rewrite Hpu4_f) in "Hpu".
                   iEval (rewrite Hal4_0) in "Hal".
                   unfold PostQ_cr; iApply ("HQ" $! rp (idt_update_kd_sc idt4 idt4.(id_scratch) kd_end)
                             with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r4 Hheur Hdb_e Hw_e Hocc Hext] Hrp").
                   --- exact Hpost_end.
                   --- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_end.
             ++ (* Step `1 <= u <= N` of Congruence Closure Loop (`Inv_cong`) *)
                intros rem_u'. unfold Inv_cong.
                iDestruct 1 as (u idt_u (Hu_eq & Hu_b & Hpost_u & Hmv_u & Hnu_u & Hlvl_u & Hpu_u & Hal_u & Hsc_u & Hlprot_u & Hgate_u))
                  "(#Hm_u & Hu & Hv & Hmv_l & Hone & Hzero & Hlcap0 & Hnocc & Hku0 & [Hraw_u %Hact_u] & HQ)".
                assert (Hu_rng : 1 <= u <= N) by lia.
                assert (Hu_ib  : int_bound u)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hu1_ib : int_bound (u + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                pose proof (iai_kernel _ _ _ _ Hact_u) as Hkinv_u.
                pose proof (kinv_core _ _ Hkinv_u) as Hcwf_u.
                pose proof (iai_prot  _ _ _ _ Hact_u) as Hpwf_u; rewrite Hmv_u in Hpwf_u.
                pose proof Hpost_u as (_ & Hkp_u & _); fold kp in Hkp_u.
                iStep (wp_cmp_locals inc_tu _ Ble "u"%pstring "mv"%pstring u_p mv_p 1 1 u N true)
                  with "Hu Hmv_l";
                  [reflexivity | reflexivity | exact Hu_ib | exact HN_ib | solve_cmp |].
                iIntros (ft_u Hft_u) "[Hu Hmv_l]". iExists true. iSplitR; [done|].
                set (c_u  := idt_u.(id_kd).(kd_core)) in *.
                set (gt_u := z_nth gt_fin u 0).
                set (el_u := z_nth c_u.(l_velim) u 0).
                set (vu   := assign_of_core c_u u).
                set (pu   := z_nth idt_u.(id_prot).(l_prot) u 0).
                assert (Hlk_gtu : gt_fin !! Z.to_nat u = Some gt_u) by (apply lookup_lt_z_nth; lia).
                assert (Hib_gtu : int_bound gt_u) by (eapply Forall_lookup_Z; [exact Higt_f | exact Hlk_gtu]).
                assert (Hlk_elu : c_u.(l_velim) !! Z.to_nat u = Some el_u)
                  by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_u); lia).
                assert (Hib_elu : int_bound el_u).
                { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_u) Hlk_elu) as Hb;
                    cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                assert (Hvu_valid : CdclModel.valid_lit_n c_u.(kc_max_var) u)
                  by (unfold CdclModel.valid_lit_n; lia).
                pose proof (proj1 (cwf_vals_sym _ _ Hcwf_u u Hvu_valid)) as Hvu_tri; fold vu in Hvu_tri.
                assert (Hib_vu : int_bound vu)
                  by (destruct Hvu_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                assert (Hlk_pu : idt_u.(id_prot).(l_prot) !! Z.to_nat u = Some pu)
                  by (apply lookup_lt_z_nth; pose proof (ipwf_len_prot _ _ Hpwf_u); lia).
                assert (Hib_pu : int_bound pu).
                { pose proof (Forall_lookup_Z _ _ _ _ (ipwf_ib_prot _ _ Hpwf_u) Hlk_pu) as Hb;
                    cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                unfold inc_rawR, incCtrlR, incProtR, incScratchR, kernel_rawR, coreR.
                iDestruct "Hraw_u" as "(Hst & (Hk & Hctrl_u) & Horig & (Hnp & Hief & Heecap & Hpuv & Hpfz & Hpp & Hpt & Hpee & Hauv & Hafz & Hap & Hat & Haee) & Hqry & Hscr & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                iEval (rewrite Hkp_u) in "Hk Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hheur Hdb Hwatch Hocc Hext".
                iEval (rewrite Hsc_u; unfold incScratchR; simpl) in "Hscr".
                iDestruct "Hscr" as "(Hrc & Hwrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                iStep (wp_decl_int_arr_inc inc_tu _ "gt_u"%pstring inc_cls "gate_type_buf"%pstring "u"%pstring false)
                  with "Hpgt Hlgt Hu Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_gtu |];
                  iIntros (gtu_p) "Hpgt Hlgt Hu Hst Hgtu".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hu";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_elu |];
                  iIntros (elu_p) "Hk Hst Hkst Hpve Hlve Hu Helu".
                iAssert (coreR kp 1 c_u)
                  with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore".
                { unfold coreR; iFrame. }
                iStep wp_decl_k_val with "Hm_u Hk Hst Hkst Hcore Hu";
                  [discriminate | reflexivity | reflexivity | exact Hcwf_u | exact Hvu_valid |];
                  iIntros (vu_p) "Hk Hst Hkst Hcore Hu Hvu".
                iStep (wp_decl_int_arr_inc inc_tu _ "pu"%pstring inc_cls "prot_buf"%pstring "u"%pstring false)
                  with "Hpp Hap Hu Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_pu |];
                  iIntros (pu_p) "Hpp Hap Hu Hst Hpu_l".
                iEval (rewrite -Hkp_u) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
                  with "[Hst Hk Hctrl_u Horig Hnp Hief Heecap Hpuv Hpfz Hpp Hpt Hpee Hauv Hafz Hap Hat Haee Hqry Hrc Hwrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_u".
                { unfold inc_activeR, inc_rawR, incCtrlR, incProtR, incScratchR, kernel_rawR;
                  rewrite Hsc_u; simpl; iFrame; iPureIntro; exact Hact_u. }
                match goal with |- _ (wp_block _ ?rho_u0 (_ :: ?ss_u0) ?K_u0) =>
                  set (ρ_uc := rho_u0); set (ss_uc := ss_u0); set (K_uc := K_u0)
                end.
                assert (Hfinish_u : forall (idt_n : IncData),
                  adv_eq_pass_post idt idt_n ->
                  idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
                  idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
                  idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
                  idt_n.(id_ctrl).(ic_perm_unsat) = false ->
                  idt_n.(id_ctrl).(ic_assump_level) = 0 ->
                  idt_n.(id_scratch) = sc_fin ->
                  idt_n.(id_prot).(l_prot) = idt1.(id_prot).(l_prot) ->
                  (forall g : Z, 1 <= g <= N -> z_nth gt_fin g 0 = 1 ->
                     CdclModel.valid_lit_n N (z_nth g1_fin g 0) /\
                     CdclModel.valid_lit_n N (z_nth g2_fin g 0) /\
                     (elim_of_core idt_n.(id_kd).(kd_core) g = false ->
                      elim_of_core idt_n.(id_kd).(kd_core) (SatModel.lit_var (z_nth g1_fin g 0)) = false ->
                      elim_of_core idt_n.(id_kd).(kd_core) (SatModel.lit_var (z_nth g2_fin g 0)) = false ->
                      AdvancedInprocModel.is_and_gate (F_irred_of idt_n.(id_kd)) g
                        (z_nth g1_fin g 0) (z_nth g2_fin g 0))) ->
                  denoteModule inc_tu **
                  pu_p    |-> primR Tint 1$m (Vint pu) **
                  vu_p    |-> primR Tint 1$m (Vint vu) **
                  elu_p   |-> primR Tint 1$m (Vint el_u) **
                  gtu_p   |-> primR Tint 1$m (Vint gt_u) **
                  u_p     |-> primR Tint 1$m (Vint u) **
                  v_p     |-> primR Tint 1$m (Vint (N + 1)) **
                  mv_p    |-> primR Tint 1$m (Vint N) **
                  one_p   |-> primR Tint 1$m (Vint 1) **
                  zero_p  |-> primR Tint 1$m (Vint 0) **
                  lcap0_p |-> primR Tint 1$m (Vint lcap0) **
                  nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                  ku0_p   |-> primR Tbool 1$m (Vbool false) **
                  inc_activeR this 1 F_Added C_pending CB_pending idt_n **
                  PostQ_cr
                  |-- wp_block inc_tu ρ_uc ss_uc K_uc).
                { unfold ρ_uc, ss_uc, K_uc.
                  intros idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hsc_n Hlp_n Hg_n.
                  iIntros "(#Hm_n & Hpu_l & Hvu & Helu & Hgtu & Hu & Hv & Hmv_l & Hone & Hzero & Hlcap0 & Hnocc & Hku0 & Hact_n & HQ)".
                  iStep (wp_stmt_op_local_const inc_tu _ "u"%pstring Badd) with "Hu";
                    [exact cadical_inc_tu_cpp17 | reflexivity | exact Hu_ib | exact int_bound_1 | exact Hu1_ib | reflexivity |].
                  iIntros "Hu". iApply wp_block_nil.
                  iApply (Kdel_int_elim pu_p pu);     [exact Logic.I | iFrame "Hpu_l"].
                  iApply (Kdel_int_elim vu_p vu);     [exact Logic.I | iFrame "Hvu"].
                  iApply (Kdel_int_elim elu_p el_u);  [exact Logic.I | iFrame "Helu"].
                  iApply (Kdel_int_elim gtu_p gt_u);  [exact Logic.I | iFrame "Hgtu"].
                  iApply Kloop_elim_normal. iNext.
                  unfold Inv_cong; iExists (u + 1), idt_n; iFrame "∗ #"; iPureIntro.
                  refine (conj ltac:(lia) (conj ltac:(lia) (conj Hp_n (conj Hm_n (conj Hnu_n
                           (conj Hl_n (conj Hpu_n (conj Hal_n (conj Hsc_n (conj Hlp_n Hg_n)))))))))). }
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (gt_u = 1))
                          (gtu_p |-> primR Tint 1$m (Vint gt_u)))
                  with "Hgtu";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_gtu | exact int_bound_1 | solve_cmp] |].
                iSplit; [|iIntros (_) "Hgtu"; iApply (Hfinish_u idt_u Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u Hsc_u Hlprot_u Hgate_u); iFrame "∗ #"].
                iIntros (Hgtu1) "Hgtu". apply bool_decide_eq_true in Hgtu1.
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (el_u = 0))
                          (elu_p |-> primR Tint 1$m (Vint el_u)))
                  with "Helu";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elu | exact int_bound_0 | solve_cmp] |].
                iSplit; [|iIntros (_) "Helu"; iApply wp_block_nil; iApply Kseq_elim_normal;
                          iApply (Hfinish_u idt_u Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u Hsc_u Hlprot_u Hgate_u); iFrame "∗ #"].
                iIntros (Helu0) "Helu". apply bool_decide_eq_true in Helu0.
                assert (Hel_u_f : elim_of_core c_u u = false).
                { unfold elim_of_core; rewrite Hmv_u; replace ((1 <=? u) && (u <=? N)) with true by lia.
                  fold el_u; rewrite Helu0; reflexivity. }
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vu = 0))
                          (vu_p |-> primR Tint 1$m (Vint vu)))
                  with "Hvu";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vu | exact int_bound_0 | solve_cmp] |].
                iSplit; [|iIntros (_) "Hvu"; iApply wp_block_nil; iApply Kseq_elim_normal;
                          iApply wp_block_nil; iApply Kseq_elim_normal;
                          iApply (Hfinish_u idt_u Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u Hsc_u Hlprot_u Hgate_u); iFrame "∗ #"].
                iIntros (Hvu0) "Hvu". apply bool_decide_eq_true in Hvu0.
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (pu = 0))
                          (pu_p |-> primR Tint 1$m (Vint pu)))
                  with "Hpu_l";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_pu | exact int_bound_0 | solve_cmp] |].
                iSplit; [|iIntros (_) "Hpu_l"; iApply wp_block_nil; iApply Kseq_elim_normal;
                          iApply wp_block_nil; iApply Kseq_elim_normal;
                          iApply wp_block_nil; iApply Kseq_elim_normal;
                          iApply (Hfinish_u idt_u Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u Hsc_u Hlprot_u Hgate_u); iFrame "∗ #"].
                iIntros (Hpu0) "Hpu_l". apply bool_decide_eq_true in Hpu0.
                assert (Hprot_u_f : prot_fn_of N idt_u.(id_prot) u = false).
                { unfold prot_fn_of; replace ((1 <=? u) && (u <=? N)) with true by lia.
                  fold pu; rewrite Hpu0; reflexivity. }
                destruct (Hgate_u u Hu_rng Hgtu1) as [Hvin1 [Hvin2 Hgate_u_imp]].
                set (in1_u := z_nth g1_fin u 0) in *.
                set (in2_u := z_nth g2_fin u 0) in *.
                pose proof (CdclModel.valid_lit_n_var N in1_u Hvin1) as Hvar1_b.
                pose proof (CdclModel.valid_lit_n_var N in2_u Hvin2) as Hvar2_b.
                set (vin1 := Z.abs in1_u).
                set (vin2 := Z.abs in2_u).
                change (SatModel.lit_var in1_u) with vin1 in Hvar1_b, Hgate_u_imp.
                change (SatModel.lit_var in2_u) with vin2 in Hvar2_b, Hgate_u_imp.
                assert (Hlk_in1 : g1_fin !! Z.to_nat u = Some in1_u) by (apply lookup_lt_z_nth; lia).
                assert (Hlk_in2 : g2_fin !! Z.to_nat u = Some in2_u) by (apply lookup_lt_z_nth; lia).
                assert (Hib_in1 : -2147483647 <= in1_u <= 2147483647)
                  by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
                assert (Hib_in2 : -2147483647 <= in2_u <= 2147483647)
                  by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
                set (el_in1 := z_nth c_u.(l_velim) vin1 0).
                set (el_in2 := z_nth c_u.(l_velim) vin2 0).
                assert (Hlk_elin1 : c_u.(l_velim) !! Z.to_nat vin1 = Some el_in1)
                  by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_u); lia).
                assert (Hlk_elin2 : c_u.(l_velim) !! Z.to_nat vin2 = Some el_in2)
                  by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_u); lia).
                assert (Hib_elin1 : int_bound el_in1).
                { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_u) Hlk_elin1) as Hb;
                    cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                assert (Hib_elin2 : int_bound el_in2).
                { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_u) Hlk_elin2) as Hb;
                    cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                iDestruct "Hact_u" as "[Hraw_u _]".
                unfold inc_rawR, incCtrlR, incScratchR, kernel_rawR, coreR.
                iDestruct "Hraw_u" as "(Hst & (Hk & Hctrl_u) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                iEval (rewrite Hkp_u) in "Hk Hkst Hpve".
                iEval (rewrite Hsc_u; unfold incScratchR; simpl) in "Hscr".
                iDestruct "Hscr" as "(Hrc & Hwrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                iStep (wp_decl_int_arr_inc inc_tu _ "in1_u"%pstring inc_cls "gate_in1_buf"%pstring "u"%pstring false)
                  with "Hpg1 Hlg1 Hu Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_in1 |];
                  iIntros (in1u_p) "Hpg1 Hlg1 Hu Hst Hin1u".
                iStep (wp_decl_int_arr_inc inc_tu _ "in2_u"%pstring inc_cls "gate_in2_buf"%pstring "u"%pstring false)
                  with "Hpg2 Hlg2 Hu Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_in2 |];
                  iIntros (in2u_p) "Hpg2 Hlg2 Hu Hst Hin2u".
                iStep wp_decl_k_abs_lit with "Hm_u Hk Hst Hkst Hin1u";
                  [discriminate | reflexivity | reflexivity | exact Hib_in1 |];
                  iIntros (vin1_p) "Hk Hst Hkst Hin1u Hvin1".
                iStep wp_decl_k_abs_lit with "Hm_u Hk Hst Hkst Hin2u";
                  [discriminate | reflexivity | reflexivity | exact Hib_in2 |];
                  iIntros (vin2_p) "Hk Hst Hkst Hin2u Hvin2".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hvin1";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_elin1 |];
                  iIntros (elin1_p) "Hk Hst Hkst Hpve Hlve Hvin1 Helin1".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hvin2";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_elin2 |];
                  iIntros (elin2_p) "Hk Hst Hkst Hpve Hlve Hvin2 Helin2".
                iEval (rewrite -Hkp_u) in "Hk Hkst Hpve".
                iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
                  with "[Hst Hk Hctrl_u Horig Hprot Hqry Hrc Hwrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur Hdb Hwatch Hocc Hext]" as "Hact_u".
                { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, coreR;
                  rewrite Hsc_u; simpl; iFrame; iPureIntro; exact Hact_u. }
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (el_in1 = 0))
                          (elin1_p |-> primR Tint 1$m (Vint el_in1)))
                  with "Helin1";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elin1 | exact int_bound_0 | solve_cmp] |].
                iSplit.
                2: {
                  iIntros (_) "Helin1". iApply wp_block_nil.
                  iApply (Kdel_int_elim elin2_p el_in2); [exact Logic.I | iFrame "Helin2"].
                  iApply (Kdel_int_elim elin1_p el_in1); [exact Logic.I | iFrame "Helin1"].
                  iApply (Kdel_int_elim vin2_p vin2);    [exact Logic.I | iFrame "Hvin2"].
                  iApply (Kdel_int_elim vin1_p vin1);    [exact Logic.I | iFrame "Hvin1"].
                  iApply (Kdel_int_elim in2u_p in2_u);   [exact Logic.I | iFrame "Hin2u"].
                  iApply (Kdel_int_elim in1u_p in1_u);   [exact Logic.I | iFrame "Hin1u"].
                  iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply Kseq_elim_normal.
                  iApply (Hfinish_u idt_u Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u Hsc_u Hlprot_u Hgate_u); iFrame "∗ #". }
                iIntros (Helin1_0) "Helin1". apply bool_decide_eq_true in Helin1_0.
                assert (Hel_in1_f : elim_of_core c_u vin1 = false).
                { unfold elim_of_core; rewrite Hmv_u; replace ((1 <=? vin1) && (vin1 <=? N)) with true by lia.
                  fold el_in1; rewrite Helin1_0; reflexivity. }
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (el_in2 = 0))
                          (elin2_p |-> primR Tint 1$m (Vint el_in2)))
                  with "Helin2";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elin2 | exact int_bound_0 | solve_cmp] |].
                iSplit.
                2: {
                  iIntros (_) "Helin2". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply (Kdel_int_elim elin2_p el_in2); [exact Logic.I | iFrame "Helin2"].
                  iApply (Kdel_int_elim elin1_p el_in1); [exact Logic.I | iFrame "Helin1"].
                  iApply (Kdel_int_elim vin2_p vin2);    [exact Logic.I | iFrame "Hvin2"].
                  iApply (Kdel_int_elim vin1_p vin1);    [exact Logic.I | iFrame "Hvin1"].
                  iApply (Kdel_int_elim in2u_p in2_u);   [exact Logic.I | iFrame "Hin2u"].
                  iApply (Kdel_int_elim in1u_p in1_u);   [exact Logic.I | iFrame "Hin1u"].
                  iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply Kseq_elim_normal. iApply wp_block_nil.
                  iApply Kseq_elim_normal.
                  iApply (Hfinish_u idt_u Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u Hsc_u Hlprot_u Hgate_u); iFrame "∗ #". }
                iIntros (Helin2_0) "Helin2". apply bool_decide_eq_true in Helin2_0.
                assert (Hel_in2_f : elim_of_core c_u vin2 = false).
                { unfold elim_of_core; rewrite Hmv_u; replace ((1 <=? vin2) && (vin2 <=? N)) with true by lia.
                  fold el_in2; rewrite Helin2_0; reflexivity. }
                pose proof (Hgate_u_imp Hel_u_f Hel_in1_f Hel_in2_f) as Hgate_u_now.
                (* Inner `w` loop: `int w = 1; while (w < u)` *)
                iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (w_p) "Hw".
                set (OutF_w :=
                  (elin2_p |-> primR Tint 1$m (Vint el_in2) **
                   elin1_p |-> primR Tint 1$m (Vint el_in1) **
                   vin2_p  |-> primR Tint 1$m (Vint vin2) **
                   vin1_p  |-> primR Tint 1$m (Vint vin1) **
                   pu_p    |-> primR Tint 1$m (Vint pu) **
                   vu_p    |-> primR Tint 1$m (Vint vu) **
                   elu_p   |-> primR Tint 1$m (Vint el_u) **
                   gtu_p   |-> primR Tint 1$m (Vint gt_u) **
                   v_p     |-> primR Tint 1$m (Vint (N + 1)) **
                   mv_p    |-> primR Tint 1$m (Vint N) **
                   one_p   |-> primR Tint 1$m (Vint 1) **
                   zero_p  |-> primR Tint 1$m (Vint 0) **
                   lcap0_p |-> primR Tint 1$m (Vint lcap0) **
                   nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                   ku0_p   |-> primR Tbool 1$m (Vbool false) **
                   PostQ_cr)%I).
                iAssert OutF_w
                  with "[Helin2 Helin1 Hvin2 Hvin1 Hpu_l Hvu Helu Hgtu Hv Hmv_l Hone Hzero Hlcap0 Hnocc Hku0 HQ]" as "Hout_w".
                { unfold OutF_w; iFrame. }
                set (Inv_w := fun (rem_w : nat) =>
                  (Exists (w : Z) (idt_w : IncData),
                     [| 1 <= w <= u + 1 /\
                        (rem_w = 0%nat -> u <= w) /\
                        u - w <= Z.of_nat rem_w /\
                        (w < u -> idt_w = idt_u) /\
                        adv_eq_pass_post idt idt_w /\
                        idt_w.(id_kd).(kd_core).(kc_max_var) = N /\
                        idt_w.(id_kd).(kd_core).(kc_unsat) = false /\
                        idt_w.(id_kd).(kd_core).(kc_level) = 0 /\
                        idt_w.(id_ctrl).(ic_perm_unsat) = false /\
                        idt_w.(id_ctrl).(ic_assump_level) = 0 /\
                        idt_w.(id_scratch) = sc_fin /\
                        idt_w.(id_prot).(l_prot) = idt1.(id_prot).(l_prot) /\
                        (forall g : Z, 1 <= g <= N -> z_nth gt_fin g 0 = 1 ->
                           CdclModel.valid_lit_n N (z_nth g1_fin g 0) /\
                           CdclModel.valid_lit_n N (z_nth g2_fin g 0) /\
                           (elim_of_core idt_w.(id_kd).(kd_core) g = false ->
                            elim_of_core idt_w.(id_kd).(kd_core) (SatModel.lit_var (z_nth g1_fin g 0)) = false ->
                            elim_of_core idt_w.(id_kd).(kd_core) (SatModel.lit_var (z_nth g2_fin g 0)) = false ->
                            AdvancedInprocModel.is_and_gate (F_irred_of idt_w.(id_kd)) g
                              (z_nth g1_fin g 0) (z_nth g2_fin g 0))) |] **
                     denoteModule inc_tu **
                     w_p    |-> primR Tint 1$m (Vint w) **
                     u_p    |-> primR Tint 1$m (Vint u) **
                     in1u_p |-> primR Tint 1$m (Vint in1_u) **
                     in2u_p |-> primR Tint 1$m (Vint in2_u) **
                     inc_activeR this 1 F_Added C_pending CB_pending idt_w **
                     OutF_w)%I).
                iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_w (Z.to_nat (u - 1))
                          with "[Hw Hu Hin1u Hin2u Hact_u Hout_w]").
                ** (* Base `rem_w = 0` (`u <= w`): *)
                   unfold Inv_w, OutF_w.
                   iDestruct 1 as (w_f idt_w (Hw_b & Hr0_w & _ & _ & Hp_w & Hm_w & Hnu_w & Hl_w & Hpu_w & Hal_w & Hsc_w & Hlp_w & Hg_w))
                     "(#Hm_w0 & Hw & Hu & Hin1u & Hin2u & Hact_w & Helin2 & Helin1 & Hvin2 & Hvin1 & Hpu_l & Hvu & Helu & Hgtu & Hv & Hmv_l & Hone & Hzero & Hlcap0 & Hnocc & Hku0 & HQ)".
                   pose proof (Hr0_w eq_refl) as Hge_uw.
                   assert (Hib_wf : int_bound w_f) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep (wp_cmp_locals inc_tu _ Blt "w"%pstring "u"%pstring w_p u_p 1 1 w_f u false)
                     with "Hw Hu";
                     [reflexivity | reflexivity | exact Hib_wf | exact Hu_ib | solve_cmp |].
                   iIntros (ft_w Hft_w) "[Hw Hu]". iSplitR; [done|].
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim w_p w_f);        [exact Logic.I | iFrame "Hw"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim elin2_p el_in2); [exact Logic.I | iFrame "Helin2"].
                   iApply (Kdel_int_elim elin1_p el_in1); [exact Logic.I | iFrame "Helin1"].
                   iApply (Kdel_int_elim vin2_p vin2);    [exact Logic.I | iFrame "Hvin2"].
                   iApply (Kdel_int_elim vin1_p vin1);    [exact Logic.I | iFrame "Hvin1"].
                   iApply (Kdel_int_elim in2u_p in2_u);   [exact Logic.I | iFrame "Hin2u"].
                   iApply (Kdel_int_elim in1u_p in1_u);   [exact Logic.I | iFrame "Hin1u"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal.
                   iApply (Hfinish_u idt_w Hp_w Hm_w Hnu_w Hl_w Hpu_w Hal_w Hsc_w Hlp_w Hg_w); iFrame "∗ #".
                ** (* Step `rem_w = S rem_w'` of `Inv_w`: *)
                   intros rem_w'. unfold Inv_w.
                   iDestruct 1 as (w idt_w (Hw_b & _ & Hrem_w & Hw_eq_id & Hp_w & Hm_w & Hnu_w & Hl_w & Hpu_w & Hal_w & Hsc_w & Hlp_w & Hg_w))
                     "(#Hm_ws & Hw & Hu & Hin1u & Hin2u & Hact_w & Hout_w)".
                   assert (Hib_w : int_bound w) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep (wp_cmp_locals inc_tu _ Blt "w"%pstring "u"%pstring w_p u_p 1 1 w u (bool_decide (w < u)))
                     with "Hw Hu";
                     [reflexivity | reflexivity | exact Hib_w | exact Hu_ib | solve_cmp |].
                   iIntros (ft_w Hft_w) "[Hw Hu]".
                   destruct (bool_decide (w < u)) eqn:Hlt_wu.
                   --- apply bool_decide_eq_true in Hlt_wu.
                       iExists true. iSplitR; [done|].
                       pose proof (Hw_eq_id Hlt_wu) as ->.
                       assert (Hw_rng : 1 <= w <= N) by lia.
                       assert (Hib_w1 : int_bound (w + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       set (gt_w := z_nth gt_fin w 0).
                       set (el_w := z_nth c_u.(l_velim) w 0).
                       set (vw   := assign_of_core c_u w).
                       assert (Hlk_gtw : gt_fin !! Z.to_nat w = Some gt_w) by (apply lookup_lt_z_nth; lia).
                       assert (Hib_gtw : int_bound gt_w) by (eapply Forall_lookup_Z; [exact Higt_f | exact Hlk_gtw]).
                       assert (Hlk_elw : c_u.(l_velim) !! Z.to_nat w = Some el_w)
                         by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_u); lia).
                       assert (Hib_elw : int_bound el_w).
                       { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_u) Hlk_elw) as Hb;
                           cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                       assert (Hvw_valid : CdclModel.valid_lit_n c_u.(kc_max_var) w)
                         by (unfold CdclModel.valid_lit_n; lia).
                       pose proof (proj1 (cwf_vals_sym _ _ Hcwf_u w Hvw_valid)) as Hvw_tri; fold vw in Hvw_tri.
                       assert (Hib_vw : int_bound vw)
                         by (destruct Hvw_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                       iDestruct "Hact_w" as "[Hraw_u _]".
                       unfold inc_rawR, incCtrlR, incScratchR, kernel_rawR, coreR.
                       iDestruct "Hraw_u" as "(Hst & (Hk & Hctrl_u) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                       iEval (rewrite Hkp_u) in "Hk Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hheur Hdb Hwatch Hocc Hext".
                       iEval (rewrite Hsc_u; unfold incScratchR; simpl) in "Hscr".
                       iDestruct "Hscr" as "(Hrc & Hwrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                       iStep (wp_decl_int_arr_inc inc_tu _ "gt_w"%pstring inc_cls "gate_type_buf"%pstring "w"%pstring false)
                         with "Hpgt Hlgt Hw Hst";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_gtw |];
                         iIntros (gtw_p) "Hpgt Hlgt Hw Hst Hgtw".
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hw";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_elw |];
                         iIntros (elw_p) "Hk Hst Hkst Hpve Hlve Hw Helw".
                       iAssert (coreR kp 1 c_u)
                         with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore".
                       { unfold coreR; iFrame. }
                       iStep wp_decl_k_val with "Hm_ws Hk Hst Hkst Hcore Hw";
                         [discriminate | reflexivity | reflexivity | exact Hcwf_u | exact Hvw_valid |];
                         iIntros (vw_p) "Hk Hst Hkst Hcore Hw Hvw".
                       iEval (rewrite -Hkp_u) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                       iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
                         with "[Hst Hk Hctrl_u Horig Hprot Hqry Hrc Hwrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_u".
                       { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR;
                         rewrite Hsc_u; simpl; iFrame; iPureIntro; exact Hact_u. }
                       match goal with |- _ (wp_block _ ?rho_w0 (_ :: ?ss_w0) ?K_w0) =>
                         set (ρ_wc := rho_w0); set (ss_wc := ss_w0); set (K_wc := K_w0)
                       end.
                       assert (Hfinish_w_skip :
                         denoteModule inc_tu **
                         vw_p   |-> primR Tint 1$m (Vint vw) **
                         elw_p  |-> primR Tint 1$m (Vint el_w) **
                         gtw_p  |-> primR Tint 1$m (Vint gt_w) **
                         w_p    |-> primR Tint 1$m (Vint w) **
                         u_p    |-> primR Tint 1$m (Vint u) **
                         in1u_p |-> primR Tint 1$m (Vint in1_u) **
                         in2u_p |-> primR Tint 1$m (Vint in2_u) **
                         inc_activeR this 1 F_Added C_pending CB_pending idt_u **
                         OutF_w
                         |-- wp_block inc_tu ρ_wc ss_wc K_wc).
                       { unfold ρ_wc, ss_wc, K_wc.
                         iIntros "(#Hm_sk & Hvw & Helw & Hgtw & Hw & Hu & Hin1u & Hin2u & Hact_u & Hout_w)".
                         iStep (wp_stmt_op_local_const inc_tu _ "w"%pstring Badd) with "Hw";
                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_w | exact int_bound_1 | exact Hib_w1 | reflexivity |].
                         iIntros "Hw". iApply wp_block_nil.
                         iApply (Kdel_int_elim vw_p vw);    [exact Logic.I | iFrame "Hvw"].
                         iApply (Kdel_int_elim elw_p el_w); [exact Logic.I | iFrame "Helw"].
                         iApply (Kdel_int_elim gtw_p gt_w); [exact Logic.I | iFrame "Hgtw"].
                         iApply Kloop_elim_normal. iNext.
                         unfold Inv_w; iExists (w + 1), idt_u; iFrame "∗ #"; iPureIntro.
                         refine (conj ltac:(lia) (conj (fun Hr0 => ltac:(lia)) (conj ltac:(lia)
                                  (conj (fun _ => eq_refl) (conj Hpost_u (conj Hmv_u (conj Hnu_u
                                  (conj Hlvl_u (conj Hpu_u (conj Hal_u (conj Hsc_u (conj Hlprot_u Hgate_u)))))))))))). }
                       iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (gt_w = 1))
                                 (gtw_p |-> primR Tint 1$m (Vint gt_w)))
                         with "Hgtw";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_gtw | exact int_bound_1 | solve_cmp] |].
                       iSplit; [|iIntros (_) "Hgtw"; iApply Hfinish_w_skip; iFrame "∗ #"].
                       iIntros (Hgtw1) "Hgtw". apply bool_decide_eq_true in Hgtw1.
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (el_w = 0))
                                 (elw_p |-> primR Tint 1$m (Vint el_w)))
                         with "Helw";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elw | exact int_bound_0 | solve_cmp] |].
                       iSplit; [|iIntros (_) "Helw"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #"].
                       iIntros (Helw0) "Helw". apply bool_decide_eq_true in Helw0.
                       assert (Hel_w_f : elim_of_core c_u w = false).
                       { unfold elim_of_core; rewrite Hmv_u; replace ((1 <=? w) && (w <=? N)) with true by lia.
                         fold el_w; rewrite Helw0; reflexivity. }
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vw = 0))
                                 (vw_p |-> primR Tint 1$m (Vint vw)))
                         with "Hvw";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vw | exact int_bound_0 | solve_cmp] |].
                       iSplit; [|iIntros (_) "Hvw"; iApply wp_block_nil; iApply Kseq_elim_normal;
                                 iApply wp_block_nil; iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #"].
                       iIntros (Hvw0) "Hvw".
                       set (in1_w := z_nth g1_fin w 0).
                       set (in2_w := z_nth g2_fin w 0).
                       assert (Hlk_in1w : g1_fin !! Z.to_nat w = Some in1_w) by (apply lookup_lt_z_nth; lia).
                       assert (Hlk_in2w : g2_fin !! Z.to_nat w = Some in2_w) by (apply lookup_lt_z_nth; lia).
                       assert (Hib_in1u : int_bound in1_u) by (eapply Forall_lookup_Z; [exact Hig1_f | exact Hlk_in1]).
                       assert (Hib_in2u : int_bound in2_u) by (eapply Forall_lookup_Z; [exact Hig2_f | exact Hlk_in2]).
                       assert (Hib_in1w : int_bound in1_w) by (eapply Forall_lookup_Z; [exact Hig1_f | exact Hlk_in1w]).
                       assert (Hib_in2w : int_bound in2_w) by (eapply Forall_lookup_Z; [exact Hig2_f | exact Hlk_in2w]).
                       iDestruct "Hact_u" as "[Hraw_u _]".
                       unfold inc_rawR, incScratchR.
                       iDestruct "Hraw_u" as "(Hst & Hctrl_u & Horig & Hprot & Hqry & Hscr & Hkraw)".
                       iEval (rewrite Hsc_u; unfold incScratchR; simpl) in "Hscr".
                       iDestruct "Hscr" as "(Hrc & Hwrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                       iStep (wp_decl_int_arr_inc inc_tu _ "in1_w"%pstring inc_cls "gate_in1_buf"%pstring "w"%pstring false)
                         with "Hpg1 Hlg1 Hw Hst";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_in1w |];
                         iIntros (in1w_p) "Hpg1 Hlg1 Hw Hst Hin1w".
                       iStep (wp_decl_int_arr_inc inc_tu _ "in2_w"%pstring inc_cls "gate_in2_buf"%pstring "w"%pstring false)
                         with "Hpg2 Hlg2 Hw Hst";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_in2w |];
                         iIntros (in2w_p) "Hpg2 Hlg2 Hw Hst Hin2w".
                       iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
                         with "[Hst Hctrl_u Horig Hprot Hqry Hrc Hwrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkraw]" as "Hact_u".
                       { unfold inc_activeR, inc_rawR, incScratchR; rewrite Hsc_u; simpl; iFrame; iPureIntro; exact Hact_u. }
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (in1_u = in1_w))
                                 (in1u_p |-> primR Tint 1$m (Vint in1_u) ** in1w_p |-> primR Tint 1$m (Vint in1_w)))
                         with "Hin1u Hin1w";
                         [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_in1u | exact Hib_in1w | solve_cmp] |].
                       iSplit.
                       2: {
                         iIntros (_) "[Hin1u Hin1w]". iApply wp_block_nil.
                         iApply (Kdel_int_elim in2w_p in2_w); [exact Logic.I | iFrame "Hin2w"].
                         iApply (Kdel_int_elim in1w_p in1_w); [exact Logic.I | iFrame "Hin1w"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #". }
                       iIntros (Heq_i1) "[Hin1u Hin1w]". apply bool_decide_eq_true in Heq_i1.
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (in2_u = in2_w))
                                 (in2u_p |-> primR Tint 1$m (Vint in2_u) ** in2w_p |-> primR Tint 1$m (Vint in2_w)))
                         with "Hin2u Hin2w";
                         [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_in2u | exact Hib_in2w | solve_cmp] |].
                       iSplit.
                       2: {
                         iIntros (_) "[Hin2u Hin2w]". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply (Kdel_int_elim in2w_p in2_w); [exact Logic.I | iFrame "Hin2w"].
                         iApply (Kdel_int_elim in1w_p in1_w); [exact Logic.I | iFrame "Hin1w"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #". }
                       iIntros (Heq_i2) "[Hin2u Hin2w]". apply bool_decide_eq_true in Heq_i2.
                       pose proof (kinv_ext _ _ Hkinv_u) as Hewf_u.
                       set (e_u := idt_u.(id_kd).(kd_ext)) in *.
                       pose proof (ewf_cnt_bnd   _ _ Hewf_u) as Hne_u_b.
                       pose proof (ewf_ecap_bnd  _ _ Hewf_u) as Hec_u_b.
                       pose proof (ewf_lcnt_bnd  _ _ Hewf_u) as Hnel_u_b.
                       pose proof (ewf_lcap_bnd  _ _ Hewf_u) as Helc_u_b.
                       pose proof (ipwf_ecap_bnd _ _ Hpwf_u) as Heec_u_b.
                       set (ecap   := e_u.(ke_ext_cap)) in *.
                       set (next_e := e_u.(ke_num_ext)) in *.
                       set (rem_e  := ecap - next_e).
                       set (eecap  := idt_u.(id_prot).(ip_ext_ent_cap)) in *.
                       set (rem_ee := eecap - next_e).
                       set (elcap  := e_u.(ke_ext_lits_cap)) in *.
                       set (nelits := e_u.(ke_num_ext_lits)) in *.
                       set (rem_el := elcap - nelits).
                       assert (Hib_ecap   : int_bound ecap)   by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_nexte  : int_bound next_e) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_reme   : int_bound rem_e)  by (unfold rem_e, int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_eecap  : int_bound eecap)  by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_remee  : int_bound rem_ee) by (unfold rem_ee, int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_elcap  : int_bound elcap)  by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_nelits : int_bound nelits) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hib_remel  : int_bound rem_el) by (unfold rem_el, int_bound, MAX_ARENA_CAP in *; lia).
                       iDestruct "Hact_u" as "[Hraw_u _]".
                       unfold inc_rawR, incCtrlR, incProtR, kernel_rawR, extR.
                       iDestruct "Hraw_u" as "(Hst & (Hk & Hctrl_u) & Horig & (Hnp & Hief & Heecap & Hprot_r) & Hqry & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & (Hne_f & Hec_f & Hnel_f & Helc_f & Hext_r)))".
                       iEval (rewrite Hkp_u) in "Hk Hkst Hne_f Hec_f Hnel_f Helc_f".
                       iStep wp_decl_k_field_int with "Hk Hst Hkst Hec_f"; [reflexivity|];
                         iIntros (ecap_p) "Hk Hst Hkst Hec_f Hecap".
                       iStep wp_decl_k_field_int with "Hk Hst Hkst Hne_f"; [reflexivity|];
                         iIntros (nexte_p) "Hk Hst Hkst Hne_f Hnexte".
                       iStep (wp_decl_int_op_vars inc_tu _ "rem_e"%pstring "ecap"%pstring "next_e"%pstring Bsub)
                         with "Hecap Hnexte";
                         [discriminate | discriminate | reflexivity | reflexivity | exact Hib_ecap | exact Hib_nexte | exact Hib_reme | reflexivity |];
                         iIntros (reme_p) "Hecap Hnexte Hreme".
                       iStep (wp_decl_int_op_field_var_inc _ "rem_ee"%pstring "ext_ent_cap"%pstring "next_e"%pstring Bsub)
                         with "Heecap Hst Hnexte";
                         [discriminate | reflexivity | reflexivity | exact Hib_eecap | exact Hib_nexte | exact Hib_remee | reflexivity |];
                         iIntros (remee_p) "Heecap Hst Hnexte Hremee".
                       iStep wp_decl_k_field_int with "Hk Hst Hkst Helc_f"; [reflexivity|];
                         iIntros (elcap_p) "Hk Hst Hkst Helc_f Helcap".
                       iStep wp_decl_k_field_int with "Hk Hst Hkst Hnel_f"; [reflexivity|];
                         iIntros (nelits_p) "Hk Hst Hkst Hnel_f Hnelits".
                       iStep (wp_decl_int_op_vars inc_tu _ "rem_el"%pstring "elcap"%pstring "nelits"%pstring Bsub)
                         with "Helcap Hnelits";
                         [discriminate | discriminate | reflexivity | reflexivity | exact Hib_elcap | exact Hib_nelits | exact Hib_remel | reflexivity |];
                         iIntros (remel_p) "Helcap Hnelits Hremel".
                       iEval (rewrite -Hkp_u) in "Hk Hkst Hne_f Hec_f Hnel_f Helc_f".
                       iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
                         with "[Hst Hk Hctrl_u Horig Hnp Hief Heecap Hprot_r Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hne_f Hec_f Hnel_f Helc_f Hext_r]" as "Hact_u".
                       { unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, extR; iFrame; iPureIntro; exact Hact_u. }
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (rem_e >= 2))
                                 (reme_p |-> primR Tint 1$m (Vint rem_e)))
                         with "Hreme";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_reme | exact int_bound_2 | solve_cmp] |].
                       iSplit.
                       2: {
                         iIntros (_) "Hreme". iApply wp_block_nil.
                         iApply (Kdel_int_elim remel_p rem_el);   [exact Logic.I | iFrame "Hremel"].
                         iApply (Kdel_int_elim nelits_p nelits);  [exact Logic.I | iFrame "Hnelits"].
                         iApply (Kdel_int_elim elcap_p elcap);    [exact Logic.I | iFrame "Helcap"].
                         iApply (Kdel_int_elim remee_p rem_ee);   [exact Logic.I | iFrame "Hremee"].
                         iApply (Kdel_int_elim reme_p rem_e);     [exact Logic.I | iFrame "Hreme"].
                         iApply (Kdel_int_elim nexte_p next_e);   [exact Logic.I | iFrame "Hnexte"].
                         iApply (Kdel_int_elim ecap_p ecap);      [exact Logic.I | iFrame "Hecap"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply (Kdel_int_elim in2w_p in2_w);     [exact Logic.I | iFrame "Hin2w"].
                         iApply (Kdel_int_elim in1w_p in1_w);     [exact Logic.I | iFrame "Hin1w"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #". }
                       iIntros (Hreme_ge) "Hreme". apply bool_decide_eq_true in Hreme_ge.
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (rem_ee >= 2))
                                 (remee_p |-> primR Tint 1$m (Vint rem_ee)))
                         with "Hremee";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_remee | exact int_bound_2 | solve_cmp] |].
                       iSplit.
                       2: {
                         iIntros (_) "Hremee". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply (Kdel_int_elim remel_p rem_el);   [exact Logic.I | iFrame "Hremel"].
                         iApply (Kdel_int_elim nelits_p nelits);  [exact Logic.I | iFrame "Hnelits"].
                         iApply (Kdel_int_elim elcap_p elcap);    [exact Logic.I | iFrame "Helcap"].
                         iApply (Kdel_int_elim remee_p rem_ee);   [exact Logic.I | iFrame "Hremee"].
                         iApply (Kdel_int_elim reme_p rem_e);     [exact Logic.I | iFrame "Hreme"].
                         iApply (Kdel_int_elim nexte_p next_e);   [exact Logic.I | iFrame "Hnexte"].
                         iApply (Kdel_int_elim ecap_p ecap);      [exact Logic.I | iFrame "Hecap"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply (Kdel_int_elim in2w_p in2_w);     [exact Logic.I | iFrame "Hin2w"].
                         iApply (Kdel_int_elim in1w_p in1_w);     [exact Logic.I | iFrame "Hin1w"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #". }
                       iIntros (Hremee_ge) "Hremee".
                       iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (rem_el >= 4))
                                 (remel_p |-> primR Tint 1$m (Vint rem_el)))
                         with "Hremel";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_remel | unfold int_bound; lia | solve_cmp] |].
                       iSplit.
                       2: {
                         iIntros (_) "Hremel".
                         iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply (Kdel_int_elim remel_p rem_el);   [exact Logic.I | iFrame "Hremel"].
                         iApply (Kdel_int_elim nelits_p nelits);  [exact Logic.I | iFrame "Hnelits"].
                         iApply (Kdel_int_elim elcap_p elcap);    [exact Logic.I | iFrame "Helcap"].
                         iApply (Kdel_int_elim remee_p rem_ee);   [exact Logic.I | iFrame "Hremee"].
                         iApply (Kdel_int_elim reme_p rem_e);     [exact Logic.I | iFrame "Hreme"].
                         iApply (Kdel_int_elim nexte_p next_e);   [exact Logic.I | iFrame "Hnexte"].
                         iApply (Kdel_int_elim ecap_p ecap);      [exact Logic.I | iFrame "Hecap"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply (Kdel_int_elim in2w_p in2_w);     [exact Logic.I | iFrame "Hin2w"].
                         iApply (Kdel_int_elim in1w_p in1_w);     [exact Logic.I | iFrame "Hin1w"].
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kseq_elim_normal; iApply Hfinish_w_skip; iFrame "∗ #". }
                       iIntros (Hremel_ge) "Hremel". apply bool_decide_eq_true in Hremel_ge.
                       (* Both `u` and `w` are active AND gates with identical inputs `(in1_u, in2_u)`! *)
                       destruct (Hgate_u w Hw_rng Hgtw1) as [_ [_ Hgate_w_imp]].
                       fold in1_w in2_w in Hgate_w_imp.
                       rewrite -Heq_i1 -Heq_i2 in Hgate_w_imp.
                       change (SatModel.lit_var in1_u) with vin1 in Hgate_w_imp.
                       change (SatModel.lit_var in2_u) with vin2 in Hgate_w_imp.
                       pose proof (Hgate_w_imp Hel_w_f Hel_in1_f Hel_in2_f) as Hgate_w_now.
                       destruct (AdvancedInprocModel.and_gate_congruence_entails
                                   (F_irred_of idt_u.(id_kd)) u w in1_u in2_u
                                   ltac:(lia) ltac:(lia) (proj1 Hvin1) (proj1 Hvin2)
                                   Hgate_u_now Hgate_w_now) as [Hent_uw1 Hent_uw2].
                       pose proof (F_irred_of_nonzero _ _ Hkinv_u) as HF_u_nz.
                       assert (Hw_var_eq : SatModel.lit_var w = w) by (unfold SatModel.lit_var; lia).
                       iStep (wp_call_inc_subst_equiv _ "u"%pstring "w"%pstring)
                         with "Hm_ws Hact_u Hu Hw";
                         [reflexivity | reflexivity | reflexivity | exact Hpu_u | exact Hnu_u | exact Hlvl_u |
                          rewrite Hmv_u; exact Hu_rng | exact Hel_u_f | exact Hvu0 |
                          rewrite Hmv_u; exact Hprot_u_f | exact Hvw_valid |
                          rewrite Hw_var_eq; lia | rewrite Hw_var_eq; exact Hel_w_f |
                          unfold rem_e in Hreme_ge; lia | unfold rem_el in Hremel_ge; lia |
                          exact Hent_uw1 | exact Hent_uw2 |].
                       iIntros (idt_sub (Hpost_sub & Hctrl_sub & Hsc_sub & Hmv_sub & Hnu_sub & Hlvl_sub & Hel_sub & _ & HF_sub))
                         "Hact_sub Hu Hw".
                       iStep (wp_stmt_set_local_var inc_tu _ "w"%pstring "u"%pstring) with "Hw Hu";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hw Hu".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim remel_p rem_el);   [exact Logic.I | iFrame "Hremel"].
                       iApply (Kdel_int_elim nelits_p nelits);  [exact Logic.I | iFrame "Hnelits"].
                       iApply (Kdel_int_elim elcap_p elcap);    [exact Logic.I | iFrame "Helcap"].
                       iApply (Kdel_int_elim remee_p rem_ee);   [exact Logic.I | iFrame "Hremee"].
                       iApply (Kdel_int_elim reme_p rem_e);     [exact Logic.I | iFrame "Hreme"].
                       iApply (Kdel_int_elim nexte_p next_e);   [exact Logic.I | iFrame "Hnexte"].
                       iApply (Kdel_int_elim ecap_p ecap);      [exact Logic.I | iFrame "Hecap"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim in2w_p in2_w);     [exact Logic.I | iFrame "Hin2w"].
                       iApply (Kdel_int_elim in1w_p in1_w);     [exact Logic.I | iFrame "Hin1w"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal.
                       unfold ρ_wc, ss_wc, K_wc.
                       iStep (wp_stmt_op_local_const inc_tu _ "w"%pstring Badd) with "Hw";
                         [exact cadical_inc_tu_cpp17 | reflexivity | exact Hu_ib | exact int_bound_1 | exact Hu1_ib | reflexivity |].
                       iIntros "Hw". iApply wp_block_nil.
                       iApply (Kdel_int_elim vw_p vw);    [exact Logic.I | iFrame "Hvw"].
                       iApply (Kdel_int_elim elw_p el_w); [exact Logic.I | iFrame "Helw"].
                       iApply (Kdel_int_elim gtw_p gt_w); [exact Logic.I | iFrame "Hgtw"].
                       iApply Kloop_elim_normal. iNext.
                       pose proof (adv_eq_pass_post_trans idt idt_u idt_sub Hpost_u Hpost_sub) as Hpost_sub_tot.
                       destruct Hpost_sub as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hlprot_sub & _).
                       rewrite Hmv_u in Hmv_sub.
                       unfold Inv_w; iExists (u + 1), idt_sub; iFrame "∗ #"; iPureIntro.
                       refine (conj ltac:(lia) (conj (fun _ => ltac:(lia)) (conj ltac:(lia)
                                (conj (fun Hb => ltac:(lia)) (conj Hpost_sub_tot (conj Hmv_sub
                                (conj Hnu_sub (conj Hlvl_sub
                                (conj (ltac:(rewrite Hctrl_sub; exact Hpu_u))
                                (conj (ltac:(rewrite Hctrl_sub; exact Hal_u))
                                (conj (eq_trans Hsc_sub Hsc_u)
                                (conj (eq_trans Hlprot_sub Hlprot_u) _)))))))))))).
                       intros g Hg Hgt_g.
                       destruct (Hgate_u g Hg Hgt_g) as [Hvg1 [Hvg2 Hgg_imp]].
                       refine (conj Hvg1 (conj Hvg2 _)).
                       intros Hel_g' Hel_g1' Hel_g2'.
                       rewrite (Hel_sub g) in Hel_g'.
                       rewrite (Hel_sub (SatModel.lit_var (z_nth g1_fin g 0))) in Hel_g1'.
                       rewrite (Hel_sub (SatModel.lit_var (z_nth g2_fin g 0))) in Hel_g2'.
                       destruct (Z.eqb_spec g u) as [|Hne_gu]; [discriminate|].
                       destruct (Z.eqb_spec (SatModel.lit_var (z_nth g1_fin g 0)) u) as [|Hne_1u]; [discriminate|].
                       destruct (Z.eqb_spec (SatModel.lit_var (z_nth g2_fin g 0)) u) as [|Hne_2u]; [discriminate|].
                       rewrite HF_sub.
                       apply (is_and_gate_subst_preserved (F_irred_of idt_u.(id_kd)) N u w g
                                (z_nth g1_fin g 0) (z_nth g2_fin g 0)
                                Hu_rng (ltac:(unfold CdclModel.valid_lit_n; lia))
                                (ltac:(rewrite Hw_var_eq; lia)) HF_u_nz
                                Hg Hvg1 Hvg2 Hne_gu Hne_1u Hne_2u
                                (Hgg_imp Hel_g' Hel_g1' Hel_g2')).
                   --- apply bool_decide_eq_false in Hlt_wu.
                       iExists false. iSplitR; [done|].
                       unfold OutF_w.
                       iDestruct "Hout_w" as "(Helin2 & Helin1 & Hvin2 & Hvin1 & Hpu_l & Hvu & Helu & Hgtu & Hv & Hmv_l & Hone & Hzero & Hlcap0 & Hnocc & Hku0 & HQ)".
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim w_p w);          [exact Logic.I | iFrame "Hw"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim elin2_p el_in2); [exact Logic.I | iFrame "Helin2"].
                       iApply (Kdel_int_elim elin1_p el_in1); [exact Logic.I | iFrame "Helin1"].
                       iApply (Kdel_int_elim vin2_p vin2);    [exact Logic.I | iFrame "Hvin2"].
                       iApply (Kdel_int_elim vin1_p vin1);    [exact Logic.I | iFrame "Hvin1"].
                       iApply (Kdel_int_elim in2u_p in2_u);   [exact Logic.I | iFrame "Hin2u"].
                       iApply (Kdel_int_elim in1u_p in1_u);   [exact Logic.I | iFrame "Hin1u"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal.
                       iApply (Hfinish_u idt_w Hp_w Hm_w Hnu_w Hl_w Hpu_w Hal_w Hsc_w Hlp_w Hg_w); iFrame "∗ #".
                ** (* Establish `Inv_w` at `w = 1`: *)
                   unfold Inv_w; iExists 1, idt_u; iFrame "∗ #"; iPureIntro.
                   refine (conj ltac:(lia) (conj (fun Hr0 => ltac:(lia)) (conj ltac:(lia)
                            (conj (fun _ => eq_refl) (conj Hpost_u (conj Hmv_u (conj Hnu_u
                            (conj Hlvl_u (conj Hpu_u (conj Hal_u (conj Hsc_u (conj Hlprot_u Hgate_u)))))))))))).
             ++ (* Establish `Inv_cong` at `u = 1`: *)
                unfold Inv_cong; iExists 1, idt3; iFrame "∗ #"; iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hpost3 (conj Hmv1 (conj Hku_false
                         (conj Hlvl1_0 (conj Hpu1_f (conj Hal1_0 (conj eq_refl (conj eq_refl _)))))))))).
                intros g Hg Hgt_g.
                destruct (Hgate_fin g ltac:(lia) Hgt_g) as [Hg1_v [Hg2_v Hg_and]].
                exact (conj Hg1_v (conj Hg2_v (fun _ _ _ => Hg_and))).
          -- (* Step `1 <= v <= N` of Gate Extraction Loop (`Inv_ext`) *)
             intros rem_v'. unfold Inv_ext.
             iDestruct 1 as (v gt_v g1_v g2_v (Hv_eq_e & Hv_b_e & Hlgt_v & Hlg1_v & Hlg2_v & Higt_v & Hig1_v & Hig2_v & Hz_ge_v & Hgate_lt_v))
               "(#Hm_ve & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
             assert (Hv_rng : 1 <= v <= N) by lia.
             assert (Hv_ib  : int_bound v)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hvn_ib : int_bound (-v))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
               with "Hv Hmv_l";
               [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
             iIntros (ft_ve Hft_ve) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
             set (c1_d := idt1.(id_kd).(kd_core)) in *.
             set (el := z_nth c1_d.(l_velim) v 0).
             set (vv := assign_of_core c1_d v).
             pose proof (cwf_len_velim _ _ Hcwf2) as Hlen_el.
             change (Z.of_nat (length c1_d.(l_velim)) = c1_d.(kc_max_var) + 1) in Hlen_el.
             change (c1_d.(kc_max_var) = N) in Hmv1.
             assert (Hlk_el : c1_d.(l_velim) !! Z.to_nat v = Some el)
               by (apply lookup_lt_z_nth; rewrite Hlen_el Hmv1; lia).
             assert (Hib_el : int_bound el).
             { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf2) Hlk_el) as Hb;
                 cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
             assert (Hvv_valid : CdclModel.valid_lit_n c1_d.(kc_max_var) v)
               by (unfold CdclModel.valid_lit_n; lia).
             pose proof (proj1 (cwf_vals_sym _ _ Hcwf2 v Hvv_valid)) as Hvv_tri; fold vv in Hvv_tri.
             assert (Hib_vv : int_bound vv)
               by (destruct Hvv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
             iEval (unfold coreR) in "Hcore".
             iDestruct "Hcore" as "(Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hv";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_el |];
               iIntros (el_p) "Hk Hst Hkst Hpve Hlve Hv Hel".
             iAssert (coreR kp 1 c1_d)
               with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore".
             { unfold coreR; iFrame. }
             iStep wp_decl_k_val with "Hm_ve Hk Hst Hkst Hcore Hv";
               [discriminate | reflexivity | reflexivity | exact Hcwf2 | exact Hvv_valid |];
               iIntros (vv_p) "Hk Hst Hkst Hcore Hv Hvv".
             match goal with |- _ (wp_block _ ?rho_ev (_ :: ?ss_ev) ?K_ev) =>
               set (ρ_ex0 := rho_ev); set (ss_ex0 := ss_ev); set (K_ex0 := K_ev)
             end.
             assert (Hfinish_ext_v : forall (gt_n g1_n g2_n : list Z),
               Z.of_nat (length gt_n) = N + 1 ->
               Z.of_nat (length g1_n) = N + 1 ->
               Z.of_nat (length g2_n) = N + 1 ->
               List.Forall int_bound gt_n ->
               List.Forall int_bound g1_n ->
               List.Forall int_bound g2_n ->
               (forall u : Z, v + 1 <= u <= N -> z_nth gt_n u 0 = 0) ->
               (forall u : Z, 1 <= u < v + 1 -> z_nth gt_n u 0 = 1 ->
                  CdclModel.valid_lit_n N (z_nth g1_n u 0) /\
                  CdclModel.valid_lit_n N (z_nth g2_n u 0) /\
                  AdvancedInprocModel.is_and_gate F2 u (z_nth g1_n u 0) (z_nth g2_n u 0)) ->
               denoteModule inc_tu **
               vv_p   |-> primR Tint 1$m (Vint vv) **
               el_p   |-> primR Tint 1$m (Vint el) **
               v_p    |-> primR Tint 1$m (Vint v) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               one_p  |-> primR Tint 1$m (Vint 1) **
               nocc_p |-> primR Tint 1$m (Vint n_occ) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
               this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
               this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
               int_arrR 1 sc0.(p_gt) gt_n **
               int_arrR 1 sc0.(p_g1) g1_n **
               int_arrR 1 sc0.(p_g2) g2_n **
               kp |-> structR kernel_cls 1$m **
               coreR kp 1 c1_d **
               dbR kp 1 idt1.(id_kd).(kd_db) **
               occR kp 1 o2 **
               Rest_ext
               |-- wp_block inc_tu ρ_ex0 ss_ex0 K_ex0).
             { unfold ρ_ex0, ss_ex0, K_ex0.
               intros gt_n g1_n g2_n Hl0 Hl1 Hl2 Hi0 Hi1 Hi2 Hz_n Hg_n.
               iIntros "(#Hm_nx & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
               iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd) with "Hv";
                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
               iIntros "Hv". iApply wp_block_nil.
               iApply (Kdel_int_elim vv_p vv); [exact Logic.I | iFrame "Hvv"].
               iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel"].
               iApply Kloop_elim_normal. iNext.
               unfold Inv_ext; iExists (v + 1), gt_n, g1_n, g2_n; iFrame "∗ #"; iPureIntro.
               exact (conj ltac:(lia) (conj ltac:(lia) (conj Hl0 (conj Hl1 (conj Hl2
                        (conj Hi0 (conj Hi1 (conj Hi2 (conj Hz_n Hg_n))))))))). }
             assert (Hz_gt_vv : z_nth gt_v v 0 = 0) by exact (Hz_ge_v v ltac:(lia)).
             assert (Hskip_v_gt : forall u : Z, 1 <= u < v + 1 -> z_nth gt_v u 0 = 1 ->
               CdclModel.valid_lit_n N (z_nth g1_v u 0) /\
               CdclModel.valid_lit_n N (z_nth g2_v u 0) /\
               AdvancedInprocModel.is_and_gate F2 u (z_nth g1_v u 0) (z_nth g2_v u 0)).
             { intros u Hu Hgu1; destruct (Z.eq_dec u v) as [-> | Hne];
                 [congruence | exact (Hgate_lt_v u ltac:(lia) Hgu1)]. }
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el = 0))
                       (el_p |-> primR Tint 1$m (Vint el)))
               with "Hel";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_el | exact int_bound_0 | solve_cmp] |].
             iSplit.
             2: {
               iIntros (_) "Hel".
               iApply (Hfinish_ext_v gt_v g1_v g2_v Hlgt_v Hlg1_v Hlg2_v Higt_v Hig1_v Hig2_v
                         (fun u Hu => Hz_ge_v u ltac:(lia)) Hskip_v_gt); iFrame "∗ #". }
             iIntros (Hel0) "Hel".
             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vv = 0))
                       (vv_p |-> primR Tint 1$m (Vint vv)))
               with "Hvv";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vv | exact int_bound_0 | solve_cmp] |].
             iSplit.
             2: {
               iIntros (_) "Hvv". iApply wp_block_nil. iApply Kseq_elim_normal.
               iApply (Hfinish_ext_v gt_v g1_v g2_v Hlgt_v Hlg1_v Hlg2_v Higt_v Hig1_v Hig2_v
                         (fun u Hu => Hz_ge_v u ltac:(lia)) Hskip_v_gt); iFrame "∗ #". }
             iIntros (Hvv0) "Hvv".
             assert (Hv_li_b : -1073741823 <= v <= 1073741823)
               by (unfold MAX_KERNEL_VARS in *; lia).
             assert (Hnv_li_b : -1073741823 <= -v <= 1073741823)
               by (unfold MAX_KERNEL_VARS in *; lia).
             assert (Hvv_N : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
             assert (Hvnv_N : CdclModel.valid_lit_n N (-v)) by (unfold CdclModel.valid_lit_n; lia).
             pose proof (CdclModel.model_lit_index_bounds N v Hvv_N) as Hps_b.
             pose proof (CdclModel.model_lit_index_bounds N (-v) Hvnv_N) as Hns_b.
             set (ps := CdclModel.model_lit_index v) in *.
             set (ns := CdclModel.model_lit_index (-v)) in *.
             set (head_ps := z_nth o2.(l_ohead) ps (-1)).
             set (head_ns := z_nth o2.(l_ohead) ns (-1)).
             pose proof (oawf_head_rng _ _ _ Haowf2 ps Hps_b) as Hhps_b; fold n_occ head_ps in Hhps_b.
             assert (Hlk_hps : o2.(l_ohead) !! Z.to_nat ps = Some head_ps)
               by (apply lookup_lt_z_nth; pose proof (owf_len_head _ _ _ _ Howf2); lia).
             assert (Hlk_hns : o2.(l_ohead) !! Z.to_nat ns = Some head_ns)
               by (apply lookup_lt_z_nth; pose proof (owf_len_head _ _ _ _ Howf2); lia).
             iStep wp_decl_int_neg_var with "Hv";
               [discriminate | reflexivity | exact Hv_ib | exact Hvn_ib |];
               iIntros (nv_p) "Hv Hnv".
             iStep wp_decl_k_lit_index with "Hm_ve Hk Hst Hkst Hv";
               [discriminate | reflexivity | reflexivity | exact Hv_li_b |];
               iIntros (ps_p) "Hk Hst Hkst Hv Hps".
             iStep wp_decl_k_lit_index with "Hm_ve Hk Hst Hkst Hnv";
               [discriminate | reflexivity | reflexivity | exact Hnv_li_b |];
               iIntros (ns_p) "Hk Hst Hkst Hnv Hns".
             iEval (unfold occR) in "Hocc".
             iDestruct "Hocc" as "(Hno & Hpohead & Hpocid & Hponext & Hppbuf & Hpnbuf & Hlohead & Hlocid & Hlonext & Hlpbuf & Hlnbuf)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpohead Hlohead Hps";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_hps |];
               iIntros (poid_p) "Hk Hst Hkst Hpohead Hlohead Hps Hpoid".
             iAssert (occR kp 1 o2)
               with "[Hno Hpohead Hpocid Hponext Hppbuf Hpnbuf Hlohead Hlocid Hlonext Hlpbuf Hlnbuf]" as "Hocc".
             { unfold occR; iFrame. }
             iStep wp_decl_int_var with "Hnocc"; [discriminate | reflexivity |];
               iIntros (pg_p) "Hnocc Hpg".
             pose proof (dbwf_ccap_bnd _ _ _ Hdbwf2) as Hcc2_b.
             pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf2) as Hnc2_b; fold NC in Hnc2_b.
             pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf2) as Hnl2_b; fold lcap0 in Hnl2_b.
             set (Inv_p := fun (rem_p : nat) =>
               (Exists (p_oid pg : Z) (gt_p g1_p g2_p : list Z),
                  [| -1 <= p_oid < n_occ /\
                     0 <= pg <= n_occ /\
                     (rem_p = 0%nat -> p_oid < 0) /\
                     (p_oid < 0 \/ pg < Z.of_nat rem_p) /\
                     (0 <= p_oid < n_occ ->
                      incl (occ_chain o2.(l_ocid) o2.(l_onext) (Z.to_nat n_occ) p_oid)
                           (occ_chain o2.(l_ocid) o2.(l_onext) (Z.to_nat n_occ) head_ps)) /\
                     Z.of_nat (length gt_p) = N + 1 /\
                     Z.of_nat (length g1_p) = N + 1 /\
                     Z.of_nat (length g2_p) = N + 1 /\
                     List.Forall int_bound gt_p /\
                     List.Forall int_bound g1_p /\
                     List.Forall int_bound g2_p /\
                     (forall u : Z, v + 1 <= u <= N -> z_nth gt_p u 0 = 0) /\
                     (forall u : Z, 1 <= u < v -> z_nth gt_p u 0 = 1 ->
                        CdclModel.valid_lit_n N (z_nth g1_p u 0) /\
                        CdclModel.valid_lit_n N (z_nth g2_p u 0) /\
                        AdvancedInprocModel.is_and_gate F2 u (z_nth g1_p u 0) (z_nth g2_p u 0)) /\
                     (z_nth gt_p v 0 = 0 \/
                      (z_nth gt_p v 0 = 1 /\
                       CdclModel.valid_lit_n N (z_nth g1_p v 0) /\
                       CdclModel.valid_lit_n N (z_nth g2_p v 0) /\
                       AdvancedInprocModel.is_and_gate F2 v (z_nth g1_p v 0) (z_nth g2_p v 0))) |] **
                  denoteModule inc_tu **
                  poid_p |-> primR Tint 1$m (Vint p_oid) **
                  pg_p   |-> primR Tint 1$m (Vint pg) **
                  ns_p   |-> primR Tint 1$m (Vint ns) **
                  ps_p   |-> primR Tint 1$m (Vint ps) **
                  nv_p   |-> primR Tint 1$m (Vint (-v)) **
                  vv_p   |-> primR Tint 1$m (Vint vv) **
                  el_p   |-> primR Tint 1$m (Vint el) **
                  v_p    |-> primR Tint 1$m (Vint v) **
                  mv_p   |-> primR Tint 1$m (Vint N) **
                  one_p  |-> primR Tint 1$m (Vint 1) **
                  nocc_p |-> primR Tint 1$m (Vint n_occ) **
                  this   |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                  this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                  this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                  this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                  int_arrR 1 sc0.(p_gt) gt_p **
                  int_arrR 1 sc0.(p_g1) g1_p **
                  int_arrR 1 sc0.(p_g2) g2_p **
                  kp |-> structR kernel_cls 1$m **
                  coreR kp 1 c1_d **
                  dbR kp 1 idt1.(id_kd).(kd_db) **
                  occR kp 1 o2 **
                  Rest_ext)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_p (S (Z.to_nat n_occ))
                       with "[Hpoid Hpg Hns Hps Hnv Hvv Hel Hv Hmv_l Hone Hnocc Hst Hk Hpgt Hpg1 Hpg2 Hlgt Hlg1 Hlg2 Hkst Hcore Hdb Hocc Hrest_ext]").
             ++ (* Base `rem_p = 0`: `p_oid < 0` *)
                unfold Inv_p.
                iDestruct 1 as (p_oid pg gt_p g1_p g2_p (Hpoid_b & _ & Hr0_p & _ & _ & Hlgt_p & Hlg1_p & Hlg2_p & Higt_p & Hig1_p & Hig2_p & Hz_gt_p & Hlt_p & Hv_p_cases))
                  "(#Hm_p & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                pose proof (Hr0_p eq_refl) as Hp_neg.
                assert (Hib_poid : int_bound p_oid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                iStep (wp_cmp_local_const inc_tu _ Bge "p_oid"%pstring poid_p 1 p_oid 0 false) with "Hpoid";
                  [reflexivity | exact Hib_poid | exact int_bound_0 | solve_cmp |].
                iIntros (ft_p Hft_p) "Hpoid". iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim pg_p pg);      [exact Logic.I | iFrame "Hpg"].
                iApply (Kdel_int_elim poid_p p_oid); [exact Logic.I | iFrame "Hpoid"].
                iApply (Kdel_int_elim ns_p ns);      [exact Logic.I | iFrame "Hns"].
                iApply (Kdel_int_elim ps_p ps);      [exact Logic.I | iFrame "Hps"].
                iApply (Kdel_int_elim nv_p (-v));    [exact Logic.I | iFrame "Hnv"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal.
                assert (Hg_p_all : forall u : Z, 1 <= u < v + 1 -> z_nth gt_p u 0 = 1 ->
                  CdclModel.valid_lit_n N (z_nth g1_p u 0) /\
                  CdclModel.valid_lit_n N (z_nth g2_p u 0) /\
                  AdvancedInprocModel.is_and_gate F2 u (z_nth g1_p u 0) (z_nth g2_p u 0)).
                { intros u Hu Hgu1; destruct (Z.eq_dec u v) as [-> | Hne];
                    [destruct Hv_p_cases as [Hz0 | [_ Hgv]]; [congruence | exact Hgv] |
                     exact (Hlt_p u ltac:(lia) Hgu1)]. }
                iApply (Hfinish_ext_v gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hg_p_all);
                  iFrame "∗ #".
             ++ (* Step `rem_p = S rem_p'` of `while (p_oid >= 0)` *)
                intros rem_p'. unfold Inv_p.
                iDestruct 1 as (p_oid pg gt_p g1_p g2_p (Hpoid_b & Hpg_b & _ & Hfuel_p & Hsub_p & Hlgt_p & Hlg1_p & Hlg2_p & Higt_p & Hig1_p & Hig2_p & Hz_gt_p & Hlt_p & Hv_p_cases))
                  "(#Hm_p & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                assert (Hib_poid : int_bound p_oid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hib_pg   : int_bound pg)    by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                iStep (wp_cmp_local_const inc_tu _ Bge "p_oid"%pstring poid_p 1 p_oid 0 (bool_decide (p_oid >= 0))) with "Hpoid";
                  [reflexivity | exact Hib_poid | exact int_bound_0 | solve_cmp |].
                iIntros (ft_p Hft_p) "Hpoid".
                destruct (bool_decide (p_oid >= 0)) eqn:Hp_ge0.
                ** apply bool_decide_eq_true in Hp_ge0.
                   iExists true. iSplitR; [done|].
                   assert (Hp_in : 0 <= p_oid < n_occ) by lia.
                   set (cur_gt := z_nth gt_p v 0).
                   assert (Hlk_cgt : gt_p !! Z.to_nat v = Some cur_gt) by (apply lookup_lt_z_nth; lia).
                   assert (Hib_cgt : int_bound cur_gt) by (eapply Forall_lookup_Z; [exact Higt_p | exact Hlk_cgt]).
                   iStep (wp_decl_int_arr_inc inc_tu _ "cur_gt"%pstring inc_cls "gate_type_buf"%pstring "v"%pstring false)
                     with "Hpgt Hlgt Hv Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_cgt |];
                     iIntros (cgt_p) "Hpgt Hlgt Hv Hst Hcgt".
                   iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (pg <= 0))
                             (pg_p |-> primR Tint 1$m (Vint pg)))
                     with "Hpg";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_pg | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (_) "Hpg".
                       iStep (wp_stmt_set_local_neg_const_inc _ "p_oid"%pstring) with "Hpoid";
                         [reflexivity | exact int_bound_1 | unfold int_bound; lia |]; iIntros "Hpoid".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim cgt_p cur_gt); [exact Logic.I | iFrame "Hcgt"].
                       iApply Kloop_elim_normal. iNext.
                       unfold Inv_p; iExists (-1), pg, gt_p, g1_p, g2_p; iFrame "∗ #"; iPureIntro.
                       refine (conj ltac:(lia) (conj Hpg_b (conj (fun _ => ltac:(lia))
                                (conj (or_introl ltac:(lia)) (conj (fun Hb => ltac:(lia))
                                (conj Hlgt_p (conj Hlg1_p (conj Hlg2_p (conj Higt_p (conj Hig1_p
                                (conj Hig2_p (conj Hz_gt_p (conj Hlt_p Hv_p_cases))))))))))))).
                   --- iIntros (Hpg_gt0) "Hpg". apply bool_decide_eq_false in Hpg_gt0.
                       iStep (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (cur_gt <> 0))
                                 (cgt_p |-> primR Tint 1$m (Vint cur_gt)))
                         with "Hcgt";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cgt | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (_) "Hcgt".
                           iStep (wp_stmt_set_local_neg_const_inc _ "p_oid"%pstring) with "Hpoid";
                             [reflexivity | exact int_bound_1 | unfold int_bound; lia |]; iIntros "Hpoid".
                           iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_int_elim cgt_p cur_gt); [exact Logic.I | iFrame "Hcgt"].
                           iApply Kloop_elim_normal. iNext.
                           unfold Inv_p; iExists (-1), pg, gt_p, g1_p, g2_p; iFrame "∗ #"; iPureIntro.
                           refine (conj ltac:(lia) (conj Hpg_b (conj (fun _ => ltac:(lia))
                                    (conj (or_introl ltac:(lia)) (conj (fun Hb => ltac:(lia))
                                    (conj Hlgt_p (conj Hlg1_p (conj Hlg2_p (conj Higt_p (conj Hig1_p
                                    (conj Hig2_p (conj Hz_gt_p (conj Hlt_p Hv_p_cases))))))))))))).
                       +++ iIntros (Hcgt_0) "Hcgt". apply bool_decide_eq_false in Hcgt_0.
                           assert (Hib_pg1 : int_bound (pg - 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                           pose proof (Hsub_p Hp_in) as Hchain_p.
                           destruct (occ_chain_step_sub N idt1.(id_kd).(kd_db).(kdb_clause_cap) lcap0 NC o2 p_oid
                                       Howf2 Haowf2 Hp_in) as [Hc_in_p Hnxt_sub_p].
                           fold n_occ in Hc_in_p, Hnxt_sub_p.
                           set (cid_p0 := z_nth o2.(l_ocid) p_oid 0) in *.
                           set (nxt_p0 := z_nth o2.(l_onext) p_oid (-1)) in *.
                           assert (Hc_in_hps : In cid_p0 (occ_chain o2.(l_ocid) o2.(l_onext) (Z.to_nat n_occ) head_ps))
                             by exact (Hchain_p _ Hc_in_p).
                           destruct (oawf_node_rng _ _ _ Haowf2 p_oid Hp_in) as [Hcid_b Hnxt_b].
                           fold cid_p0 in Hcid_b; fold n_occ nxt_p0 in Hnxt_b.
                           assert (Hlk_cid : o2.(l_ocid) !! Z.to_nat p_oid = Some cid_p0)
                             by (apply lookup_lt_z_nth; pose proof (owf_len_cid _ _ _ _ Howf2); lia).
                           assert (Hlk_nxt : o2.(l_onext) !! Z.to_nat p_oid = Some nxt_p0)
                             by (apply lookup_lt_z_nth; pose proof (owf_len_next _ _ _ _ Howf2); lia).
                           set (db2 := idt1.(id_kd).(kd_db)) in *.
                           set (cg_v   := z_nth db2.(l_cl_garb) cid_p0 1).
                           set (clen_v := z_nth db2.(l_cl_len)  cid_p0 0).
                           assert (Hlk_cg : db2.(l_cl_garb) !! Z.to_nat cid_p0 = Some cg_v)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf2); lia).
                           assert (Hlk_clen : db2.(l_cl_len) !! Z.to_nat cid_p0 = Some clen_v)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf2); lia).
                           assert (Hib_cg : int_bound cg_v)
                             by (eapply Forall_lookup_Z; [exact (dbwf_ib_garb _ _ _ Hdbwf2) | exact Hlk_cg]).
                           assert (Hib_clen : int_bound clen_v)
                             by (eapply Forall_lookup_Z; [exact (dbwf_ib_len _ _ _ Hdbwf2) | exact Hlk_clen]).
                           iStep (wp_stmt_op_local_const inc_tu _ "pg"%pstring Bsub) with "Hpg";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_pg | exact int_bound_1 | exact Hib_pg1 | reflexivity |];
                             iIntros "Hpg".
                           iEval (unfold occR) in "Hocc".
                           iDestruct "Hocc" as "(Hno & Hpohead & Hpocid & Hponext & Hppbuf & Hpnbuf & Hlohead & Hlocid & Hlonext & Hlpbuf & Hlnbuf)".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpocid Hlocid Hpoid";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_cid |];
                             iIntros (c_p) "Hk Hst Hkst Hpocid Hlocid Hpoid Hc_l".
                           iStep wp_stmt_set_same_local_k_arr with "Hpoid Hk Hst Hkst Hponext Hlonext";
                             [reflexivity | reflexivity | lia | exact Hlk_nxt |];
                             iIntros "Hpoid Hk Hst Hkst Hponext Hlonext".
                           iAssert (occR kp 1 o2)
                             with "[Hno Hpohead Hpocid Hponext Hppbuf Hpnbuf Hlohead Hlocid Hlonext Hlpbuf Hlnbuf]" as "Hocc".
                           { unfold occR; iFrame. }
                           iEval (unfold dbR) in "Hdb".
                           iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hc_l";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_cg |];
                             iIntros (cg_p) "Hk Hst Hkst Hpgarb Hlgarb Hc_l Hcg".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hc_l";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_clen |];
                             iIntros (clen_p) "Hk Hst Hkst Hplen Hllen Hc_l Hclen".
                           iAssert (dbR kp 1 db2)
                             with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]" as "Hdb".
                           { unfold dbR; iFrame. }
                           match goal with |- _ (wp_block _ ?rho_p0 ?ss_p0 ?K_p0) =>
                             set (ρ_ps := rho_p0); set (K_ps := K_p0)
                           end.
                           assert (Hfinish_p : forall (gt_n g1_n g2_n : list Z),
                             Z.of_nat (length gt_n) = N + 1 ->
                             Z.of_nat (length g1_n) = N + 1 ->
                             Z.of_nat (length g2_n) = N + 1 ->
                             List.Forall int_bound gt_n ->
                             List.Forall int_bound g1_n ->
                             List.Forall int_bound g2_n ->
                             (forall u : Z, v + 1 <= u <= N -> z_nth gt_n u 0 = 0) ->
                             (forall u : Z, 1 <= u < v -> z_nth gt_n u 0 = 1 ->
                                CdclModel.valid_lit_n N (z_nth g1_n u 0) /\
                                CdclModel.valid_lit_n N (z_nth g2_n u 0) /\
                                AdvancedInprocModel.is_and_gate F2 u (z_nth g1_n u 0) (z_nth g2_n u 0)) ->
                             (z_nth gt_n v 0 = 0 \/
                              (z_nth gt_n v 0 = 1 /\
                               CdclModel.valid_lit_n N (z_nth g1_n v 0) /\
                               CdclModel.valid_lit_n N (z_nth g2_n v 0) /\
                               AdvancedInprocModel.is_and_gate F2 v (z_nth g1_n v 0) (z_nth g2_n v 0))) ->
                             denoteModule inc_tu **
                             clen_p |-> primR Tint 1$m (Vint clen_v) **
                             cg_p   |-> primR Tint 1$m (Vint cg_v) **
                             c_p    |-> primR Tint 1$m (Vint cid_p0) **
                             cgt_p  |-> primR Tint 1$m (Vint cur_gt) **
                             poid_p |-> primR Tint 1$m (Vint nxt_p0) **
                             pg_p   |-> primR Tint 1$m (Vint (pg - 1)) **
                             ns_p   |-> primR Tint 1$m (Vint ns) **
                             ps_p   |-> primR Tint 1$m (Vint ps) **
                             nv_p   |-> primR Tint 1$m (Vint (-v)) **
                             vv_p   |-> primR Tint 1$m (Vint vv) **
                             el_p   |-> primR Tint 1$m (Vint el) **
                             v_p    |-> primR Tint 1$m (Vint v) **
                             mv_p   |-> primR Tint 1$m (Vint N) **
                             one_p  |-> primR Tint 1$m (Vint 1) **
                             nocc_p |-> primR Tint 1$m (Vint n_occ) **
                             this   |-> structR inc_cls 1$m **
                             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                             this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                             this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                             this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                             int_arrR 1 sc0.(p_gt) gt_n **
                             int_arrR 1 sc0.(p_g1) g1_n **
                             int_arrR 1 sc0.(p_g2) g2_n **
                             kp |-> structR kernel_cls 1$m **
                             coreR kp 1 c1_d **
                             dbR kp 1 db2 **
                             occR kp 1 o2 **
                             Rest_ext
                             |-- wp_block inc_tu ρ_ps [] K_ps).
                           { unfold ρ_ps, K_ps.
                             intros gt_n g1_n g2_n Hl0 Hl1 Hl2 Hi0 Hi1 Hi2 Hz_n Hlt_n Hv_n.
                             iIntros "(#Hm_pn & Hclen & Hcg & Hc_l & Hcgt & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                             iApply wp_block_nil.
                             iApply (Kdel_int_elim clen_p clen_v); [exact Logic.I | iFrame "Hclen"].
                             iApply (Kdel_int_elim cg_p cg_v);     [exact Logic.I | iFrame "Hcg"].
                             iApply (Kdel_int_elim c_p cid_p0);    [exact Logic.I | iFrame "Hc_l"].
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply (Kdel_int_elim cgt_p cur_gt);  [exact Logic.I | iFrame "Hcgt"].
                             iApply Kloop_elim_normal. iNext.
                             unfold Inv_p; iExists nxt_p0, (pg - 1), gt_n, g1_n, g2_n; iFrame "∗ #"; iPureIntro.
                             refine (conj ltac:(lia) (conj ltac:(lia) (conj (fun Hr0 => ltac:(lia))
                                      (conj (ltac:(lia)) (conj (fun _ x Hx => Hchain_p x (Hnxt_sub_p x Hx))
                                      (conj Hl0 (conj Hl1 (conj Hl2 (conj Hi0 (conj Hi1
                                      (conj Hi2 (conj Hz_n (conj Hlt_n Hv_n))))))))))))). }
                           iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (cg_v = 0))
                                     (cg_p |-> primR Tint 1$m (Vint cg_v)))
                             with "Hcg";
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cg | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           2: {
                             iIntros (_) "Hcg".
                             iApply (Hfinish_p gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                               iFrame "∗ #". }
                           iIntros (Hcg0) "Hcg". apply bool_decide_eq_true in Hcg0.
                           iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (clen_v = 3))
                                     (clen_p |-> primR Tint 1$m (Vint clen_v)))
                             with "Hclen";
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_clen | unfold int_bound; lia | solve_cmp] |].
                           iSplit.
                           2: {
                             iIntros (_) "Hclen". iApply wp_block_nil. iApply Kseq_elim_normal.
                             iApply (Hfinish_p gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                               iFrame "∗ #". }
                           iIntros (Hclen3) "Hclen". apply bool_decide_eq_true in Hclen3.
                           destruct (dbwf_active _ _ _ Hdbwf2 cid_p0 Hcid_b Hcg0)
                             as [Hoff_ge [_ [Hoff_end Hcl_c_val]]].
                           set (coff := z_nth db2.(l_cl_off) cid_p0 0) in *.
                           fold clen_v in Hoff_end; rewrite Hclen3 in Hoff_end.
                           pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf2) as Hnl_b.
                           assert (Hlk_coff : db2.(l_cl_off) !! Z.to_nat cid_p0 = Some coff)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf2); lia).
                           assert (Hib_coff  : int_bound coff)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                           assert (Hib_coff1 : int_bound (coff + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                           assert (Hib_coff2 : int_bound (coff + 2)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                           set (x0 := z_nth db2.(l_db_lits) coff 0).
                           set (x1 := z_nth db2.(l_db_lits) (coff + 1) 0).
                           set (x2 := z_nth db2.(l_db_lits) (coff + 2) 0).
                           assert (Hlk_x0 : db2.(l_db_lits) !! Z.to_nat coff = Some x0)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf2); lia).
                           assert (Hlk_x1 : db2.(l_db_lits) !! Z.to_nat (coff + 1) = Some x1)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf2); lia).
                           assert (Hlk_x2 : db2.(l_db_lits) !! Z.to_nat (coff + 2) = Some x2)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf2); lia).
                           assert (Hcl_c_eq : clause_of_db db2 cid_p0 = [x0; x1; x2]).
                           { unfold clause_of_db; fold coff clen_v; rewrite Hclen3.
                             exact (adv_eq_z_slice_3 db2.(l_db_lits) coff x0 x1 x2 Hoff_ge Hlk_x0 Hlk_x1 Hlk_x2). }
                           rewrite Hcl_c_eq in Hcl_c_val.
                           pose proof (Hdb_ent2 cid_p0 Hcid_b Hcg0) as Hent_c; simpl in Hent_c; rewrite Hcl_c_eq in Hent_c.
                           assert (Hib_x0 : int_bound x0)
                             by (eapply Forall_lookup_Z; [exact (dbwf_ib_lits _ _ _ Hdbwf2) | exact Hlk_x0]).
                           assert (Hib_x1 : int_bound x1)
                             by (eapply Forall_lookup_Z; [exact (dbwf_ib_lits _ _ _ Hdbwf2) | exact Hlk_x1]).
                           assert (Hib_x2 : int_bound x2)
                             by (eapply Forall_lookup_Z; [exact (dbwf_ib_lits _ _ _ Hdbwf2) | exact Hlk_x2]).
                           iEval (unfold dbR) in "Hdb".
                           iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hc_l";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_coff |];
                             iIntros (coff_p) "Hk Hst Hkst Hpoff Hloff Hc_l Hcoff".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hcoff";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_x0 |];
                             iIntros (x0_p) "Hk Hst Hkst Hplits Hllits Hcoff Hx0".
                           iStep (wp_decl_int_op_var_const inc_tu _ "coff1"%pstring "coff"%pstring Badd) with "Hcoff";
                             [discriminate | reflexivity | exact Hib_coff | exact int_bound_1 | exact Hib_coff1 | reflexivity |];
                             iIntros (coff1_p) "Hcoff Hcoff1".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hcoff1";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_x1 |];
                             iIntros (x1_p) "Hk Hst Hkst Hplits Hllits Hcoff1 Hx1".
                           iStep (wp_decl_int_op_var_const inc_tu _ "coff2"%pstring "coff"%pstring Badd) with "Hcoff";
                             [discriminate | reflexivity | exact Hib_coff | unfold int_bound; lia | exact Hib_coff2 | reflexivity |];
                             iIntros (coff2_p) "Hcoff Hcoff2".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hcoff2";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_x2 |];
                             iIntros (x2_p) "Hk Hst Hkst Hplits Hllits Hcoff2 Hx2".
                           iAssert (dbR kp 1 db2)
                             with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]" as "Hdb".
                           { unfold dbR; iFrame. }
                           iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (na_p) "Hna".
                           iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (nb_p) "Hnb".
                           set (na_val := if bool_decide (x0 = v) then x1
                                          else if bool_decide (x1 = v) then x0
                                          else if bool_decide (x2 = v) then x0 else 0).
                           set (nb_val := if bool_decide (x0 = v) then x2
                                          else if bool_decide (x1 = v) then x2
                                          else if bool_decide (x2 = v) then x1 else 0).
                           assert (Hib_na  : int_bound na_val)
                             by (unfold na_val; repeat destruct (bool_decide _); try assumption; exact int_bound_0).
                           assert (Hib_nb  : int_bound nb_val)
                             by (unfold nb_val; repeat destruct (bool_decide _); try assumption; exact int_bound_0).
                           assert (Hib_nna : int_bound (-na_val))
                             by (unfold na_val; inversion Hcl_c_val as [|? ? [[_ ?] _] Hcv1];
                                 inversion Hcv1 as [|? ? [[_ ?] _] Hcv2]; inversion Hcv2 as [|? ? [[_ ?] _] _];
                                 repeat destruct (bool_decide _); unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           assert (Hib_nnb : int_bound (-nb_val))
                             by (unfold nb_val; inversion Hcl_c_val as [|? ? [[_ ?] _] Hcv1];
                                 inversion Hcv1 as [|? ? [[_ ?] _] Hcv2]; inversion Hcv2 as [|? ? [[_ ?] _] _];
                                 repeat destruct (bool_decide _); unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           match goal with |- _ (wp_block _ ?rho_nb (_ :: ?ss_nb) ?K_nb) =>
                             set (ρ_ab0 := rho_nb); set (ss_ab0 := ss_nb); set (K_ab0 := K_nb)
                           end.
                           assert (Hafter_nanb :
                             denoteModule inc_tu **
                             na_p    |-> primR Tint 1$m (Vint na_val) **
                             nb_p    |-> primR Tint 1$m (Vint nb_val) **
                             x2_p    |-> primR Tint 1$m (Vint x2) **
                             coff2_p |-> primR Tint 1$m (Vint (coff + 2)) **
                             x1_p    |-> primR Tint 1$m (Vint x1) **
                             coff1_p |-> primR Tint 1$m (Vint (coff + 1)) **
                             x0_p    |-> primR Tint 1$m (Vint x0) **
                             coff_p  |-> primR Tint 1$m (Vint coff) **
                             clen_p  |-> primR Tint 1$m (Vint clen_v) **
                             cg_p    |-> primR Tint 1$m (Vint cg_v) **
                             c_p     |-> primR Tint 1$m (Vint cid_p0) **
                             cgt_p   |-> primR Tint 1$m (Vint cur_gt) **
                             poid_p  |-> primR Tint 1$m (Vint nxt_p0) **
                             pg_p    |-> primR Tint 1$m (Vint (pg - 1)) **
                             ns_p    |-> primR Tint 1$m (Vint ns) **
                             ps_p    |-> primR Tint 1$m (Vint ps) **
                             nv_p    |-> primR Tint 1$m (Vint (-v)) **
                             vv_p    |-> primR Tint 1$m (Vint vv) **
                             el_p    |-> primR Tint 1$m (Vint el) **
                             v_p     |-> primR Tint 1$m (Vint v) **
                             mv_p    |-> primR Tint 1$m (Vint N) **
                             one_p   |-> primR Tint 1$m (Vint 1) **
                             nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                             this    |-> structR inc_cls 1$m **
                             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                             this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                             this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                             this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                             int_arrR 1 sc0.(p_gt) gt_p **
                             int_arrR 1 sc0.(p_g1) g1_p **
                             int_arrR 1 sc0.(p_g2) g2_p **
                             kp |-> structR kernel_cls 1$m **
                             coreR kp 1 c1_d **
                             dbR kp 1 db2 **
                             occR kp 1 o2 **
                             Rest_ext
                             |-- wp_block inc_tu ρ_ab0 ss_ab0 K_ab0).
                           { unfold ρ_ab0, ss_ab0, K_ab0.
                             iIntros "(#Hm_ab & Hna & Hnb & Hx2 & Hcoff2 & Hx1 & Hcoff1 & Hx0 & Hcoff & Hclen & Hcg & Hc_l & Hcgt & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                             set (a_val := -na_val).
                             set (b_val := -nb_val).
                             iStep wp_decl_int_neg_var with "Hna";
                               [discriminate | reflexivity | exact Hib_na | exact Hib_nna |];
                               iIntros (a_p) "Hna Ha".
                             iStep wp_decl_int_neg_var with "Hnb";
                               [discriminate | reflexivity | exact Hib_nb | exact Hib_nnb |];
                               iIntros (b_p) "Hnb Hb".
                             match goal with |- _ (wp_block _ ?rho_ab1 ?ss_ab1 ?K_ab1) =>
                               set (ρ_ab2 := rho_ab1); set (K_ab2 := K_ab1)
                             end.
                             assert (Hfinish_ab : forall (gt_n g1_n g2_n : list Z),
                               Z.of_nat (length gt_n) = N + 1 ->
                               Z.of_nat (length g1_n) = N + 1 ->
                               Z.of_nat (length g2_n) = N + 1 ->
                               List.Forall int_bound gt_n ->
                               List.Forall int_bound g1_n ->
                               List.Forall int_bound g2_n ->
                               (forall u : Z, v + 1 <= u <= N -> z_nth gt_n u 0 = 0) ->
                               (forall u : Z, 1 <= u < v -> z_nth gt_n u 0 = 1 ->
                                  CdclModel.valid_lit_n N (z_nth g1_n u 0) /\
                                  CdclModel.valid_lit_n N (z_nth g2_n u 0) /\
                                  AdvancedInprocModel.is_and_gate F2 u (z_nth g1_n u 0) (z_nth g2_n u 0)) ->
                               (z_nth gt_n v 0 = 0 \/
                                (z_nth gt_n v 0 = 1 /\
                                 CdclModel.valid_lit_n N (z_nth g1_n v 0) /\
                                 CdclModel.valid_lit_n N (z_nth g2_n v 0) /\
                                 AdvancedInprocModel.is_and_gate F2 v (z_nth g1_n v 0) (z_nth g2_n v 0))) ->
                               denoteModule inc_tu **
                               b_p     |-> primR Tint 1$m (Vint b_val) **
                               a_p     |-> primR Tint 1$m (Vint a_val) **
                               nb_p    |-> primR Tint 1$m (Vint nb_val) **
                               na_p    |-> primR Tint 1$m (Vint na_val) **
                               x2_p    |-> primR Tint 1$m (Vint x2) **
                               coff2_p |-> primR Tint 1$m (Vint (coff + 2)) **
                               x1_p    |-> primR Tint 1$m (Vint x1) **
                               coff1_p |-> primR Tint 1$m (Vint (coff + 1)) **
                               x0_p    |-> primR Tint 1$m (Vint x0) **
                               coff_p  |-> primR Tint 1$m (Vint coff) **
                               clen_p  |-> primR Tint 1$m (Vint clen_v) **
                               cg_p    |-> primR Tint 1$m (Vint cg_v) **
                               c_p     |-> primR Tint 1$m (Vint cid_p0) **
                               cgt_p   |-> primR Tint 1$m (Vint cur_gt) **
                               poid_p  |-> primR Tint 1$m (Vint nxt_p0) **
                               pg_p    |-> primR Tint 1$m (Vint (pg - 1)) **
                               ns_p    |-> primR Tint 1$m (Vint ns) **
                               ps_p    |-> primR Tint 1$m (Vint ps) **
                               nv_p    |-> primR Tint 1$m (Vint (-v)) **
                               vv_p    |-> primR Tint 1$m (Vint vv) **
                               el_p    |-> primR Tint 1$m (Vint el) **
                               v_p     |-> primR Tint 1$m (Vint v) **
                               mv_p    |-> primR Tint 1$m (Vint N) **
                               one_p   |-> primR Tint 1$m (Vint 1) **
                               nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                               this    |-> structR inc_cls 1$m **
                               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                               int_arrR 1 sc0.(p_gt) gt_n **
                               int_arrR 1 sc0.(p_g1) g1_n **
                               int_arrR 1 sc0.(p_g2) g2_n **
                               kp |-> structR kernel_cls 1$m **
                               coreR kp 1 c1_d **
                               dbR kp 1 db2 **
                               occR kp 1 o2 **
                               Rest_ext
                               |-- wp_block inc_tu ρ_ab2 [] K_ab2).
                             { unfold ρ_ab2, K_ab2.
                               intros gt_n g1_n g2_n Hl0 Hl1 Hl2 Hi0 Hi1 Hi2 Hz_n Hlt_n Hv_n.
                               iIntros "(#Hm_an & Hb & Ha & Hnb & Hna & Hx2 & Hcoff2 & Hx1 & Hcoff1 & Hx0 & Hcoff & Hclen & Hcg & Hc_l & Hcgt & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim b_p b_val);           [exact Logic.I | iFrame "Hb"].
                               iApply (Kdel_int_elim a_p a_val);           [exact Logic.I | iFrame "Ha"].
                               iApply (Kdel_int_elim nb_p nb_val);         [exact Logic.I | iFrame "Hnb"].
                               iApply (Kdel_int_elim na_p na_val);         [exact Logic.I | iFrame "Hna"].
                               iApply (Kdel_int_elim x2_p x2);             [exact Logic.I | iFrame "Hx2"].
                               iApply (Kdel_int_elim coff2_p (coff + 2));  [exact Logic.I | iFrame "Hcoff2"].
                               iApply (Kdel_int_elim x1_p x1);             [exact Logic.I | iFrame "Hx1"].
                               iApply (Kdel_int_elim coff1_p (coff + 1));  [exact Logic.I | iFrame "Hcoff1"].
                               iApply (Kdel_int_elim x0_p x0);             [exact Logic.I | iFrame "Hx0"].
                               iApply (Kdel_int_elim coff_p coff);         [exact Logic.I | iFrame "Hcoff"].
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal.
                               iApply (Hfinish_p gt_n g1_n g2_n Hl0 Hl1 Hl2 Hi0 Hi1 Hi2 Hz_n Hlt_n Hv_n);
                                 iFrame "∗ #". }
                             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (a_val <> 0))
                                       (a_p |-> primR Tint 1$m (Vint a_val)))
                               with "Ha";
                               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_nna | exact int_bound_0 | solve_cmp] |].
                             iSplit.
                             2: {
                               iIntros (_) "Ha".
                               iApply (Hfinish_ab gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                                 iFrame "∗ #". }
                             iIntros (Ha_nz) "Ha". apply bool_decide_eq_true in Ha_nz.
                             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (b_val <> 0))
                                       (b_p |-> primR Tint 1$m (Vint b_val)))
                               with "Hb";
                               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_nnb | exact int_bound_0 | solve_cmp] |].
                             iSplit.
                             2: {
                               iIntros (_) "Hb". iApply wp_block_nil. iApply Kseq_elim_normal.
                               iApply (Hfinish_ab gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                                 iFrame "∗ #". }
                             iIntros (Hb_nz) "Hb". apply bool_decide_eq_true in Hb_nz.
                             destruct (ternary_gate_clause_extract N v x0 x1 x2 F2 (elim_of_core c1_d)
                                         Hcl_c_val Hent_c Ha_nz Hb_nz) as [Hva [Hvb Hent3]].
                             fold na_val nb_val a_val b_val in Hva, Hvb, Hent3.
                             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (a_val <> b_val))
                                       (a_p |-> primR Tint 1$m (Vint a_val) ** b_p |-> primR Tint 1$m (Vint b_val)))
                               with "Ha Hb";
                               [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_nna | exact Hib_nnb | solve_cmp] |].
                             iSplit.
                             2: {
                               iIntros (_) "[Ha Hb]".
                               iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                               iApply (Hfinish_ab gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                                 iFrame "∗ #". }
                             iIntros (_) "[Ha Hb]".
                             iApply (wp_decl_bool_const inc_tu); iIntros (fa_p) "Hfa".
                             iApply (wp_decl_bool_const inc_tu); iIntros (fb_p) "Hfb".
                             iEval (unfold occR) in "Hocc".
                             iDestruct "Hocc" as "(Hno & Hpohead & Hpocid & Hponext & Hppbuf & Hpnbuf & Hlohead & Hlocid & Hlonext & Hlpbuf & Hlnbuf)".
                             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpohead Hlohead Hns";
                               [discriminate | reflexivity | reflexivity | lia | exact Hlk_hns |];
                               iIntros (noid_p) "Hk Hst Hkst Hpohead Hlohead Hns Hnoid".
                             iAssert (occR kp 1 o2)
                               with "[Hno Hpohead Hpocid Hponext Hppbuf Hpnbuf Hlohead Hlocid Hlonext Hlpbuf Hlnbuf]" as "Hocc".
                             { unfold occR; iFrame. }
                             iStep wp_decl_int_var with "Hnocc"; [discriminate | reflexivity |];
                               iIntros (ng_p) "Hnocc Hng".
                             set (R_scan :=
                               (nb_p    |-> primR Tint 1$m (Vint nb_val) **
                                na_p    |-> primR Tint 1$m (Vint na_val) **
                                x2_p    |-> primR Tint 1$m (Vint x2) **
                                coff2_p |-> primR Tint 1$m (Vint (coff + 2)) **
                                x1_p    |-> primR Tint 1$m (Vint x1) **
                                coff1_p |-> primR Tint 1$m (Vint (coff + 1)) **
                                x0_p    |-> primR Tint 1$m (Vint x0) **
                                coff_p  |-> primR Tint 1$m (Vint coff) **
                                clen_p  |-> primR Tint 1$m (Vint clen_v) **
                                cg_p    |-> primR Tint 1$m (Vint cg_v) **
                                c_p     |-> primR Tint 1$m (Vint cid_p0) **
                                cgt_p   |-> primR Tint 1$m (Vint cur_gt) **
                                poid_p  |-> primR Tint 1$m (Vint nxt_p0) **
                                pg_p    |-> primR Tint 1$m (Vint (pg - 1)) **
                                ns_p    |-> primR Tint 1$m (Vint ns) **
                                ps_p    |-> primR Tint 1$m (Vint ps) **
                                vv_p    |-> primR Tint 1$m (Vint vv) **
                                el_p    |-> primR Tint 1$m (Vint el) **
                                v_p     |-> primR Tint 1$m (Vint v) **
                                mv_p    |-> primR Tint 1$m (Vint N) **
                                one_p   |-> primR Tint 1$m (Vint 1) **
                                nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                                this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                                this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                                this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                                int_arrR 1 sc0.(p_gt) gt_p **
                                int_arrR 1 sc0.(p_g1) g1_p **
                                int_arrR 1 sc0.(p_g2) g2_p **
                                coreR kp 1 c1_d **
                                Rest_ext)%I).
                             iAssert R_scan
                               with "[Hnb Hna Hx2 Hcoff2 Hx1 Hcoff1 Hx0 Hcoff Hclen Hcg Hc_l Hcgt Hpoid Hpg Hns Hps Hvv Hel Hv Hmv_l Hone Hnocc Hpgt Hpg1 Hpg2 Hlgt Hlg1 Hlg2 Hcore Hrest_ext]" as "Hrscan".
                             { unfold R_scan; iFrame. }
                             lazymatch goal with |- _ (wp_block inc_tu ?rho _ _) => set (ρ_scan := rho) end.
                             iApply (wp_cong_scan_neg_occ ρ_scan _ _ this kp noid_p ng_p fa_p fb_p nv_p a_p b_p
                                       N NC n_occ head_ns v a_val b_val F2 (elim_of_core c1_d) db2 o2 R_scan
                                       ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                                       ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                                       ltac:(reflexivity) ltac:(reflexivity)
                                       HN_b Hv_rng Hva Hvb Hdbwf2 eq_refl Howf2 Haowf2 Hcsnd2 eq_refl eq_refl Hdb_ent2
                                       with "[$Hm_ab $Hnoid $Hng $Hfa $Hfb $Hnv $Ha $Hb $Hst $Hk $Hkst $Hdb $Hocc $Hrscan]").
                             iIntros (noid_fin ng_fin fa_fin fb_fin [Hfa_ent Hfb_ent])
                               "Hnoid Hng Hfa Hfb Hnv Ha Hb Hst Hk Hkst Hdb Hocc Hrscan".
                             unfold R_scan.
                             iDestruct "Hrscan" as "(Hnb & Hna & Hx2 & Hcoff2 & Hx1 & Hcoff1 & Hx0 & Hcoff & Hclen & Hcg & Hc_l & Hcgt & Hpoid & Hpg & Hns & Hps & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hcore & Hrest_ext)".
                             match goal with |- _ (wp_block _ ?rho_fa ?ss_fa ?K_fa) =>
                               set (ρ_fab := rho_fa); set (K_fab := K_fa)
                             end.
                             assert (Hfinish_fab : forall (gt_n g1_n g2_n : list Z),
                               Z.of_nat (length gt_n) = N + 1 ->
                               Z.of_nat (length g1_n) = N + 1 ->
                               Z.of_nat (length g2_n) = N + 1 ->
                               List.Forall int_bound gt_n ->
                               List.Forall int_bound g1_n ->
                               List.Forall int_bound g2_n ->
                               (forall u : Z, v + 1 <= u <= N -> z_nth gt_n u 0 = 0) ->
                               (forall u : Z, 1 <= u < v -> z_nth gt_n u 0 = 1 ->
                                  CdclModel.valid_lit_n N (z_nth g1_n u 0) /\
                                  CdclModel.valid_lit_n N (z_nth g2_n u 0) /\
                                  AdvancedInprocModel.is_and_gate F2 u (z_nth g1_n u 0) (z_nth g2_n u 0)) ->
                               (z_nth gt_n v 0 = 0 \/
                                (z_nth gt_n v 0 = 1 /\
                                 CdclModel.valid_lit_n N (z_nth g1_n v 0) /\
                                 CdclModel.valid_lit_n N (z_nth g2_n v 0) /\
                                 AdvancedInprocModel.is_and_gate F2 v (z_nth g1_n v 0) (z_nth g2_n v 0))) ->
                               denoteModule inc_tu **
                               ng_p    |-> primR Tint 1$m (Vint ng_fin) **
                               noid_p  |-> primR Tint 1$m (Vint noid_fin) **
                               fb_p    |-> primR Tbool 1$m (Vbool fb_fin) **
                               fa_p    |-> primR Tbool 1$m (Vbool fa_fin) **
                               b_p     |-> primR Tint 1$m (Vint b_val) **
                               a_p     |-> primR Tint 1$m (Vint a_val) **
                               nb_p    |-> primR Tint 1$m (Vint nb_val) **
                               na_p    |-> primR Tint 1$m (Vint na_val) **
                               x2_p    |-> primR Tint 1$m (Vint x2) **
                               coff2_p |-> primR Tint 1$m (Vint (coff + 2)) **
                               x1_p    |-> primR Tint 1$m (Vint x1) **
                               coff1_p |-> primR Tint 1$m (Vint (coff + 1)) **
                               x0_p    |-> primR Tint 1$m (Vint x0) **
                               coff_p  |-> primR Tint 1$m (Vint coff) **
                               clen_p  |-> primR Tint 1$m (Vint clen_v) **
                               cg_p    |-> primR Tint 1$m (Vint cg_v) **
                               c_p     |-> primR Tint 1$m (Vint cid_p0) **
                               cgt_p   |-> primR Tint 1$m (Vint cur_gt) **
                               poid_p  |-> primR Tint 1$m (Vint nxt_p0) **
                               pg_p    |-> primR Tint 1$m (Vint (pg - 1)) **
                               ns_p    |-> primR Tint 1$m (Vint ns) **
                               ps_p    |-> primR Tint 1$m (Vint ps) **
                               nv_p    |-> primR Tint 1$m (Vint (-v)) **
                               vv_p    |-> primR Tint 1$m (Vint vv) **
                               el_p    |-> primR Tint 1$m (Vint el) **
                               v_p     |-> primR Tint 1$m (Vint v) **
                               mv_p    |-> primR Tint 1$m (Vint N) **
                               one_p   |-> primR Tint 1$m (Vint 1) **
                               nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                               this    |-> structR inc_cls 1$m **
                               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                               int_arrR 1 sc0.(p_gt) gt_n **
                               int_arrR 1 sc0.(p_g1) g1_n **
                               int_arrR 1 sc0.(p_g2) g2_n **
                               kp |-> structR kernel_cls 1$m **
                               coreR kp 1 c1_d **
                               dbR kp 1 db2 **
                               occR kp 1 o2 **
                               Rest_ext
                               |-- wp_block inc_tu ρ_fab [] K_fab).
                             { unfold ρ_fab, K_fab.
                               intros gt_n g1_n g2_n Hl0 Hl1 Hl2 Hi0 Hi1 Hi2 Hz_n Hlt_n Hv_n.
                               iIntros "(#Hm_fn & Hng & Hnoid & Hfb & Hfa & Hb & Ha & Hnb & Hna & Hx2 & Hcoff2 & Hx1 & Hcoff1 & Hx0 & Hcoff & Hclen & Hcg & Hc_l & Hcgt & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim ng_p ng_fin);     [exact Logic.I | iFrame "Hng"].
                               iApply (Kdel_int_elim noid_p noid_fin); [exact Logic.I | iFrame "Hnoid"].
                               iApply (Kdel_bool_elim fb_p fb_fin);    [exact Logic.I | iFrame "Hfb"].
                               iApply (Kdel_bool_elim fa_p fa_fin);    [exact Logic.I | iFrame "Hfa"].
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal.
                               iApply (Hfinish_ab gt_n g1_n g2_n Hl0 Hl1 Hl2 Hi0 Hi1 Hi2 Hz_n Hlt_n Hv_n);
                                 iFrame "∗ #". }
                             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ fa_fin
                                       (fa_p |-> primR Tbool 1$m (Vbool fa_fin)))
                               with "Hfa";
                               [intros ?; apply wp_op_local_bool_only; reflexivity |].
                             iSplit.
                             2: {
                               iIntros (_) "Hfa".
                               iApply (Hfinish_fab gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                                 iFrame "∗ #". }
                             iIntros (Hfa_t) "Hfa".
                             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ fb_fin
                                       (fb_p |-> primR Tbool 1$m (Vbool fb_fin)))
                               with "Hfb";
                               [intros ?; apply wp_op_local_bool_only; reflexivity |].
                             iSplit.
                             2: {
                               iIntros (_) "Hfb". iApply wp_block_nil. iApply Kseq_elim_normal.
                               iApply (Hfinish_fab gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hlt_p Hv_p_cases);
                                 iFrame "∗ #". }
                             iIntros (Hfb_t) "Hfb".
                             pose proof (is_and_gate_canonicalize F2 v a_val b_val Hent3 (Hfa_ent Hfa_t) (Hfb_ent Hfb_t))
                               as Hand_can.
                             set (in1_c := if bool_decide (b_val < a_val) then b_val else a_val) in *.
                             set (in2_c := if bool_decide (b_val < a_val) then a_val else b_val) in *.
                             cbv zeta in Hand_can; fold in1_c in2_c in Hand_can.
                             assert (Hvin1_c : CdclModel.valid_lit_n N in1_c)
                               by (unfold in1_c; destruct (bool_decide (b_val < a_val)); [exact Hvb | exact Hva]).
                             assert (Hvin2_c : CdclModel.valid_lit_n N in2_c)
                               by (unfold in2_c; destruct (bool_decide (b_val < a_val)); [exact Hva | exact Hvb]).
                             assert (Hib_in1c : int_bound in1_c)
                               by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                             assert (Hib_in2c : int_bound in2_c)
                               by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                             assert (Hlk_g1v : g1_p !! Z.to_nat v = Some (z_nth g1_p v 0))
                               by (apply lookup_lt_z_nth; lia).
                             assert (Hlk_g2v : g2_p !! Z.to_nat v = Some (z_nth g2_p v 0))
                               by (apply lookup_lt_z_nth; lia).
                             iStep wp_decl_int_var with "Ha"; [discriminate | reflexivity |];
                               iIntros (in1_p) "Ha Hin1".
                             iStep wp_decl_int_var with "Hb"; [discriminate | reflexivity |];
                               iIntros (in2_p) "Hb Hin2".
                             match goal with |- _ (wp_block _ ?rho_in12 (_ :: ?ss_in12) ?K_in12) =>
                               set (ρ_gset := rho_in12); set (ss_gset := ss_in12); set (K_gset := K_in12)
                             end.
                             assert (Hafter_in12 :
                               denoteModule inc_tu **
                               in1_p   |-> primR Tint 1$m (Vint in1_c) **
                               in2_p   |-> primR Tint 1$m (Vint in2_c) **
                               ng_p    |-> primR Tint 1$m (Vint ng_fin) **
                               noid_p  |-> primR Tint 1$m (Vint noid_fin) **
                               fb_p    |-> primR Tbool 1$m (Vbool fb_fin) **
                               fa_p    |-> primR Tbool 1$m (Vbool fa_fin) **
                               b_p     |-> primR Tint 1$m (Vint b_val) **
                               a_p     |-> primR Tint 1$m (Vint a_val) **
                               nb_p    |-> primR Tint 1$m (Vint nb_val) **
                               na_p    |-> primR Tint 1$m (Vint na_val) **
                               x2_p    |-> primR Tint 1$m (Vint x2) **
                               coff2_p |-> primR Tint 1$m (Vint (coff + 2)) **
                               x1_p    |-> primR Tint 1$m (Vint x1) **
                               coff1_p |-> primR Tint 1$m (Vint (coff + 1)) **
                               x0_p    |-> primR Tint 1$m (Vint x0) **
                               coff_p  |-> primR Tint 1$m (Vint coff) **
                               clen_p  |-> primR Tint 1$m (Vint clen_v) **
                               cg_p    |-> primR Tint 1$m (Vint cg_v) **
                               c_p     |-> primR Tint 1$m (Vint cid_p0) **
                               cgt_p   |-> primR Tint 1$m (Vint cur_gt) **
                               poid_p  |-> primR Tint 1$m (Vint nxt_p0) **
                               pg_p    |-> primR Tint 1$m (Vint (pg - 1)) **
                               ns_p    |-> primR Tint 1$m (Vint ns) **
                               ps_p    |-> primR Tint 1$m (Vint ps) **
                               nv_p    |-> primR Tint 1$m (Vint (-v)) **
                               vv_p    |-> primR Tint 1$m (Vint vv) **
                               el_p    |-> primR Tint 1$m (Vint el) **
                               v_p     |-> primR Tint 1$m (Vint v) **
                               mv_p    |-> primR Tint 1$m (Vint N) **
                               one_p   |-> primR Tint 1$m (Vint 1) **
                               nocc_p  |-> primR Tint 1$m (Vint n_occ) **
                               this    |-> structR inc_cls 1$m **
                               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
                               this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
                               int_arrR 1 sc0.(p_gt) gt_p **
                               int_arrR 1 sc0.(p_g1) g1_p **
                               int_arrR 1 sc0.(p_g2) g2_p **
                               kp |-> structR kernel_cls 1$m **
                               coreR kp 1 c1_d **
                               dbR kp 1 db2 **
                               occR kp 1 o2 **
                               Rest_ext
                               |-- wp_block inc_tu ρ_gset ss_gset K_gset).
                             { unfold ρ_gset, ss_gset, K_gset.
                               iIntros "(#Hm_gs & Hin1 & Hin2 & Hng & Hnoid & Hfb & Hfa & Hb & Ha & Hnb & Hna & Hx2 & Hcoff2 & Hx1 & Hcoff1 & Hx0 & Hcoff & Hclen & Hcg & Hc_l & Hcgt & Hpoid & Hpg & Hns & Hps & Hnv & Hvv & Hel & Hv & Hmv_l & Hone & Hnocc & Hst & Hk & Hpgt & Hpg1 & Hpg2 & Hlgt & Hlg1 & Hlg2 & Hkst & Hcore & Hdb & Hocc & Hrest_ext)".
                               iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpgt Hlgt Hst Hv Hone";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_cgt |];
                                 iIntros "Hpgt Hlgt Hst Hv Hone".
                               iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpg1 Hlg1 Hst Hv Hin1";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g1v |];
                                 iIntros "Hpg1 Hlg1 Hst Hv Hin1".
                               iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpg2 Hlg2 Hst Hv Hin2";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g2v |];
                                 iIntros "Hpg2 Hlg2 Hst Hv Hin2".
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim in2_p in2_c); [exact Logic.I | iFrame "Hin2"].
                               iApply (Kdel_int_elim in1_p in1_c); [exact Logic.I | iFrame "Hin1"].
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal.
                               set (gt_upd := <[Z.to_nat v := 1]> gt_p).
                               set (g1_upd := <[Z.to_nat v := in1_c]> g1_p).
                               set (g2_upd := <[Z.to_nat v := in2_c]> g2_p).
                               assert (Hz_upd : forall u : Z, v + 1 <= u <= N -> z_nth gt_upd u 0 = 0).
                               { intros u Hu; unfold gt_upd; rewrite z_nth_insert_ne;
                                   [exact (Hz_gt_p u Hu) | lia..]. }
                               assert (Hlt_upd : forall u : Z, 1 <= u < v -> z_nth gt_upd u 0 = 1 ->
                                 CdclModel.valid_lit_n N (z_nth g1_upd u 0) /\
                                 CdclModel.valid_lit_n N (z_nth g2_upd u 0) /\
                                 AdvancedInprocModel.is_and_gate F2 u (z_nth g1_upd u 0) (z_nth g2_upd u 0)).
                               { intros u Hu Hgu; unfold gt_upd, g1_upd, g2_upd in *.
                                 rewrite z_nth_insert_ne in Hgu; [|lia..].
                                 rewrite !z_nth_insert_ne; [exact (Hlt_p u Hu Hgu) | lia..]. }
                               assert (Hv_upd : z_nth gt_upd v 0 = 1 /\
                                 CdclModel.valid_lit_n N (z_nth g1_upd v 0) /\
                                 CdclModel.valid_lit_n N (z_nth g2_upd v 0) /\
                                 AdvancedInprocModel.is_and_gate F2 v (z_nth g1_upd v 0) (z_nth g2_upd v 0)).
                               { unfold gt_upd, g1_upd, g2_upd.
                                 rewrite !z_nth_insert_eq; [exact (conj eq_refl (conj Hvin1_c (conj Hvin2_c Hand_can))) | lia..]. }
                               iApply (Hfinish_fab gt_upd g1_upd g2_upd
                                         (ltac:(unfold gt_upd; rewrite length_insert; exact Hlgt_p))
                                         (ltac:(unfold g1_upd; rewrite length_insert; exact Hlg1_p))
                                         (ltac:(unfold g2_upd; rewrite length_insert; exact Hlg2_p))
                                         (Forall_insert_Z _ _ _ _ Higt_p int_bound_1)
                                         (Forall_insert_Z _ _ _ _ Hig1_p Hib_in1c)
                                         (Forall_insert_Z _ _ _ _ Hig2_p Hib_in2c)
                                         Hz_upd Hlt_upd (or_intror Hv_upd));
                                 iFrame "∗ #". }
                             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (b_val < a_val))
                                       (in2_p |-> primR Tint 1$m (Vint b_val) ** in1_p |-> primR Tint 1$m (Vint a_val)))
                               with "Hin2 Hin1";
                               [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_nnb | exact Hib_nna | solve_cmp] |].
                             iSplit.
                             *** iIntros (Hlt_ba) "[Hin2 Hin1]".
                                 assert (Hi1_eq : in1_c = b_val) by (unfold in1_c; rewrite Hlt_ba; reflexivity).
                                 assert (Hi2_eq : in2_c = a_val) by (unfold in2_c; rewrite Hlt_ba; reflexivity).
                                 iStep (wp_stmt_set_local_var inc_tu _ "in1"%pstring "b"%pstring) with "Hin1 Hb";
                                   [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hin1 Hb".
                                 iStep (wp_stmt_set_local_var inc_tu _ "in2"%pstring "a"%pstring) with "Hin2 Ha";
                                   [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hin2 Ha".
                                 iEval (rewrite -(f_equal Vint Hi1_eq)) in "Hin1".
                                 iEval (rewrite -(f_equal Vint Hi2_eq)) in "Hin2".
                                 iApply wp_block_nil. iApply Kseq_elim_normal.
                                 iApply Hafter_in12; iFrame "∗ #".
                             *** iIntros (Hge_ba) "[Hin2 Hin1]".
                                 assert (Hi1_eq : in1_c = a_val) by (unfold in1_c; rewrite Hge_ba; reflexivity).
                                 assert (Hi2_eq : in2_c = b_val) by (unfold in2_c; rewrite Hge_ba; reflexivity).
                                 iEval (rewrite -(f_equal Vint Hi1_eq)) in "Hin1".
                                 iEval (rewrite -(f_equal Vint Hi2_eq)) in "Hin2".
                                 iApply Hafter_in12; iFrame "∗ #". }
                           iStep (wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (x0 = v))
                                     (x0_p |-> primR Tint 1$m (Vint x0) ** v_p |-> primR Tint 1$m (Vint v)))
                             with "Hx0 Hv";
                             [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_x0 | exact Hv_ib | solve_cmp] |].
                           iSplit.
                           *** iIntros (Heq0) "[Hx0 Hv]".
                               assert (Hna_eq : na_val = x1) by (unfold na_val; rewrite Heq0; reflexivity).
                               assert (Hnb_eq : nb_val = x2) by (unfold nb_val; rewrite Heq0; reflexivity).
                               iStep (wp_stmt_set_local_var inc_tu _ "na"%pstring "x1"%pstring) with "Hna Hx1";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hna Hx1".
                               iStep (wp_stmt_set_local_var inc_tu _ "nb"%pstring "x2"%pstring) with "Hnb Hx2";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hnb Hx2".
                               iEval (rewrite -(f_equal Vint Hna_eq)) in "Hna".
                               iEval (rewrite -(f_equal Vint Hnb_eq)) in "Hnb".
                               iApply wp_block_nil. iApply Kseq_elim_normal.
                               iApply Hafter_nanb; iFrame "∗ #".
                           *** iIntros (Hne0) "[Hx0 Hv]".
                               iStep (wp_if_r_inc _ _ _ _ _ (bool_decide (x1 = v))
                                         (x1_p |-> primR Tint 1$m (Vint x1) ** v_p |-> primR Tint 1$m (Vint v)))
                                 with "Hx1 Hv";
                                 [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_x1 | exact Hv_ib | solve_cmp] |].
                               iSplit.
                               ---- iIntros (Heq1) "[Hx1 Hv]".
                                    assert (Hna_eq : na_val = x0) by (unfold na_val; rewrite Hne0 Heq1; reflexivity).
                                    assert (Hnb_eq : nb_val = x2) by (unfold nb_val; rewrite Hne0 Heq1; reflexivity).
                                    iApply wp_seq.
                                    iStep (wp_stmt_set_local_var inc_tu _ "na"%pstring "x0"%pstring) with "Hna Hx0";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hna Hx0".
                                    iStep (wp_stmt_set_local_var inc_tu _ "nb"%pstring "x2"%pstring) with "Hnb Hx2";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hnb Hx2".
                                    iEval (rewrite -(f_equal Vint Hna_eq)) in "Hna".
                                    iEval (rewrite -(f_equal Vint Hnb_eq)) in "Hnb".
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply Hafter_nanb; iFrame "∗ #".
                               ---- iIntros (Hne1) "[Hx1 Hv]".
                                    iStep (wp_if_then_r_inc _ _ _ _ _ (bool_decide (x2 = v))
                                              (x2_p |-> primR Tint 1$m (Vint x2) ** v_p |-> primR Tint 1$m (Vint v)))
                                      with "Hx2 Hv";
                                      [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_x2 | exact Hv_ib | solve_cmp] |].
                                    iSplit.
                                    ++++ iIntros (Heq2) "[Hx2 Hv]".
                                         assert (Hna_eq : na_val = x0) by (unfold na_val; rewrite Hne0 Hne1 Heq2; reflexivity).
                                         assert (Hnb_eq : nb_val = x1) by (unfold nb_val; rewrite Hne0 Hne1 Heq2; reflexivity).
                                         iStep (wp_stmt_set_local_var inc_tu _ "na"%pstring "x0"%pstring) with "Hna Hx0";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hna Hx0".
                                         iStep (wp_stmt_set_local_var inc_tu _ "nb"%pstring "x1"%pstring) with "Hnb Hx1";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hnb Hx1".
                                         iEval (rewrite -(f_equal Vint Hna_eq)) in "Hna".
                                         iEval (rewrite -(f_equal Vint Hnb_eq)) in "Hnb".
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply Hafter_nanb; iFrame "∗ #".
                                    ++++ iIntros (Hne2) "[Hx2 Hv]".
                                         assert (Hna_eq : na_val = 0) by (unfold na_val; rewrite Hne0 Hne1 Hne2; reflexivity).
                                         assert (Hnb_eq : nb_val = 0) by (unfold nb_val; rewrite Hne0 Hne1 Hne2; reflexivity).
                                         iEval (rewrite -(f_equal Vint Hna_eq)) in "Hna".
                                         iEval (rewrite -(f_equal Vint Hnb_eq)) in "Hnb".
                                         iApply Hafter_nanb; iFrame "∗ #".
                ** apply bool_decide_eq_false in Hp_ge0.
                   iExists false. iSplitR; [done|].
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim pg_p pg);      [exact Logic.I | iFrame "Hpg"].
                   iApply (Kdel_int_elim poid_p p_oid); [exact Logic.I | iFrame "Hpoid"].
                   iApply (Kdel_int_elim ns_p ns);      [exact Logic.I | iFrame "Hns"].
                   iApply (Kdel_int_elim ps_p ps);      [exact Logic.I | iFrame "Hps"].
                   iApply (Kdel_int_elim nv_p (-v));    [exact Logic.I | iFrame "Hnv"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal.
                   assert (Hg_p_all : forall u : Z, 1 <= u < v + 1 -> z_nth gt_p u 0 = 1 ->
                     CdclModel.valid_lit_n N (z_nth g1_p u 0) /\
                     CdclModel.valid_lit_n N (z_nth g2_p u 0) /\
                     AdvancedInprocModel.is_and_gate F2 u (z_nth g1_p u 0) (z_nth g2_p u 0)).
                   { intros u Hu Hgu1; destruct (Z.eq_dec u v) as [-> | Hne];
                       [destruct Hv_p_cases as [Hz0 | [_ Hgv]]; [congruence | exact Hgv] |
                        exact (Hlt_p u ltac:(lia) Hgu1)]. }
                   iApply (Hfinish_ext_v gt_p g1_p g2_p Hlgt_p Hlg1_p Hlg2_p Higt_p Hig1_p Hig2_p Hz_gt_p Hg_p_all);
                     iFrame "∗ #".
             ++ (* Establish `Inv_p` at `p_oid = head_ps, pg = n_occ` *)
                unfold Inv_p; iExists head_ps, n_occ, gt_v, g1_v, g2_v; iFrame "∗ #"; iPureIntro.
                refine (conj Hhps_b (conj ltac:(lia) (conj (fun Hb => ltac:(discriminate))
                         (conj (or_intror ltac:(lia)) (conj (fun _ x Hx => Hx)
                         (conj Hlgt_v (conj Hlg1_v (conj Hlg2_v (conj Higt_v (conj Hig1_v
                         (conj Hig2_v (conj (fun u Hu => Hz_ge_v u ltac:(lia))
                         (conj Hgate_lt_v (or_introl Hz_gt_vv)))))))))))))).
          -- (* Establish `Inv_ext` at `v = 1` *)
             unfold Inv_ext; iExists 1, gt_c, g1_c, g2_c; iFrame "∗ #"; iPureIntro.
             refine (conj ltac:(lia) (conj ltac:(lia) (conj Hlgt_c (conj Hlg1_c (conj Hlg2_c
                      (conj Higt_c (conj Hig1_c (conj Hig2_c
                      (conj (fun u Hu => Hz_gt_c u ltac:(lia)) (fun u Hu => ltac:(lia))))))))))).
        * (* Step `1 <= v <= N` of Clear Loop (`Inv_clr`) *)
          intros rem_c'. unfold Inv_clr.
          iDestruct 1 as (v gt g1 g2 g3 (Hv_eq & Hv_b & Hlgt & Hlg1 & Hlg2 & Hlg3 & Higt & Hig1 & Hig2 & Hig3 & Hz_gt))
            "(#Hm_cl & Hv & Hmv_l & Hzero & Hst & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hlgt & Hlg1 & Hlg2 & Hlg3 & Hrest_c)".
          assert (Hv_rng : 1 <= v <= N) by lia.
          assert (Hv_ib  : int_bound v)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hlk_gt : gt !! Z.to_nat v = Some (z_nth gt v 0)) by (apply lookup_lt_z_nth; lia).
          assert (Hlk_g1 : g1 !! Z.to_nat v = Some (z_nth g1 v 0)) by (apply lookup_lt_z_nth; lia).
          assert (Hlk_g2 : g2 !! Z.to_nat v = Some (z_nth g2 v 0)) by (apply lookup_lt_z_nth; lia).
          assert (Hlk_g3 : g3 !! Z.to_nat v = Some (z_nth g3 v 0)) by (apply lookup_lt_z_nth; lia).
          iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
            with "Hv Hmv_l";
            [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
          iIntros (ft_c Hft_c) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpgt Hlgt Hst Hv Hzero";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_gt |];
            iIntros "Hpgt Hlgt Hst Hv Hzero".
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpg1 Hlg1 Hst Hv Hzero";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g1 |];
            iIntros "Hpg1 Hlg1 Hst Hv Hzero".
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpg2 Hlg2 Hst Hv Hzero";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g2 |];
            iIntros "Hpg2 Hlg2 Hst Hv Hzero".
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpg3 Hlg3 Hst Hv Hzero";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g3 |];
            iIntros "Hpg3 Hlg3 Hst Hv Hzero".
          iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd) with "Hv";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |];
            iIntros "Hv".
          iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
          unfold Inv_clr.
          iExists (v + 1), (<[Z.to_nat v := 0]> gt), (<[Z.to_nat v := 0]> g1),
                  (<[Z.to_nat v := 0]> g2), (<[Z.to_nat v := 0]> g3).
          iFrame "∗ #"; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia)
                   (conj (ltac:(rewrite length_insert; exact Hlgt))
                   (conj (ltac:(rewrite length_insert; exact Hlg1))
                   (conj (ltac:(rewrite length_insert; exact Hlg2))
                   (conj (ltac:(rewrite length_insert; exact Hlg3))
                   (conj (Forall_insert_Z _ _ _ _ Higt int_bound_0)
                   (conj (Forall_insert_Z _ _ _ _ Hig1 int_bound_0)
                   (conj (Forall_insert_Z _ _ _ _ Hig2 int_bound_0)
                   (conj (Forall_insert_Z _ _ _ _ Hig3 int_bound_0) _)))))))))).
          intros u Hu; destruct (Z.eq_dec u v) as [-> | Hne];
            [apply z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hz_gt u ltac:(lia)) | lia..]].
        * (* Establish `Inv_clr` at `v = 1` *)
          iEval (rewrite (f_equal Vbool Hku_false)) in "Hku0".
          unfold Inv_clr; iExists 1, sc0.(l_gt), sc0.(l_g1), sc0.(l_g2), sc0.(l_g3); iFrame "∗ #"; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia)
                   (conj (iswf_len_gt _ _ Hscwf2) (conj (iswf_len_g1 _ _ Hscwf2)
                   (conj (iswf_len_g2 _ _ Hscwf2) (conj (iswf_len_g3 _ _ Hscwf2)
                   (conj (iswf_ib_gt  _ _ Hscwf2) (conj (iswf_ib_g1  _ _ Hscwf2)
                   (conj (iswf_ib_g2  _ _ Hscwf2) (conj (iswf_ib_g3  _ _ Hscwf2)
                         (fun u Hu => ltac:(lia)))))))))))).
  Qed.

End CongruenceRoundProof.

(* ========================================================================== *)
(** ** 4. Pass 9: `IncrementalKernel::sweep_round()`                          *)
(**    (`src/incremental_kernel.cpp`, lines 2724--2900)                       *)
(* ========================================================================== *)

Section SweepRoundProof.

  #[local] Lemma local_Rbind_eq (ρ : region) (name : ident) (p : ptr) :
    _local (Rbind name p ρ) name = p.
  Proof. unfold _local; cbn [get_location]; case_decide; congruence. Qed.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** Pure helper: `F_irred_of` is invariant across a decision assignment at level `>= 1`: *)
  Local Lemma F_irred_of_decide_eq (num_clauses : Z) (kd0 : KernelData) (dlit : Z) :
    CoreWF num_clauses kd0.(kd_core) ->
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
    F_irred_of kd' = F_irred_of kd0.
  Proof.
    intros Hcwf0 Hvlit Helim Ha0 c' kd'.
    set (c0 := kd0.(kd_core)) in *.
    set (N  := c0.(kc_max_var)) in *.
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Helim Ha0) as Hroom.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN.
    pose proof (cwf_lvl_bnd  _ _ Hcwf0) as Hlb.
    pose proof (cwf_tsz_bnd  _ _ Hcwf0) as Htb.
    pose proof (cwf_len_trail  _ _ Hcwf0) as Hlen_tr.
    pose proof (cwf_len_vlevel _ _ Hcwf0) as Hlen_vl.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar_d.
    assert (Htr_c' : trail_list c' = trail_list c0 ++ [dlit]).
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
    unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hlvl0_eq; reflexivity.
  Qed.

  (** Pure helper: re-assembling `IncActiveInv` after `k->backtrack(0)` from miter probing: *)
  Local Lemma sweep_backtrack_0_to_active
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (kd_p : KernelData) (c_bt : CoreData) :
    IncActiveInv F_Added C_pending CB_pending idt0 ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    idt0.(id_ctrl).(ic_assump_level) = 0 ->
    KernelInv (F_kernel_active idt0) kd_p ->
    kd_p.(kd_core).(kc_max_var) = idt0.(id_kd).(kd_core).(kc_max_var) ->
    kd_p.(kd_core).(kc_unsat) = false ->
    kd_p.(kd_heur) = idt0.(id_kd).(kd_heur) ->
    kd_p.(kd_ext)  = idt0.(id_kd).(kd_ext) ->
    (forall v : Z, elim_of_core kd_p.(kd_core) v = elim_of_core idt0.(id_kd).(kd_core) v) ->
    InprocessingModel.equiv_cnf (F_irred_of idt0.(id_kd)) (F_irred_of kd_p) ->
    CoreWF kd_p.(kd_db).(kdb_num_clauses) c_bt ->
    c_bt.(kc_max_var) = kd_p.(kd_core).(kc_max_var) ->
    c_bt.(kc_unsat)   = kd_p.(kd_core).(kc_unsat) ->
    c_bt.(kc_level)   = 0 ->
    (forall v : Z, elim_of_core c_bt v = elim_of_core kd_p.(kd_core) v) ->
    level0_trail_lits c_bt = level0_trail_lits kd_p.(kd_core) ->
    let kd_bt := {| kd_core  := c_bt;
                    kd_heur  := kd_p.(kd_heur);
                    kd_db    := kd_p.(kd_db);
                    kd_watch := kd_p.(kd_watch);
                    kd_occ   := kd_p.(kd_occ);
                    kd_ext   := kd_p.(kd_ext) |} in
    let idt_bt := idt_update_kd_sc idt0 idt0.(id_scratch) kd_bt in
    IncActiveInv F_Added C_pending CB_pending idt_bt /\
    adv_eq_pass_post idt0 idt_bt /\
    F_irred_of kd_bt = F_irred_of kd_p /\
    InprocessingModel.equiv_cnf (F_irred_of idt0.(id_kd)) (F_irred_of kd_bt) /\
    (forall v : Z, elim_of_core c_bt v = elim_of_core idt0.(id_kd).(kd_core) v).
  Proof.
    intros Hact0 Hpu0 Hnu0 Hal0 Hinv_p Hmv_p Hnu_p Hh_p He_p Hel_p Heq_p
           Hcwf_bt Hmv_bt Hnu_bt Hlvl_bt Hel_bt Hl0_bt kd_bt idt_bt.
    assert (HF_bt : F_irred_of kd_bt = F_irred_of kd_p)
      by (unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hl0_bt; reflexivity).
    assert (Hnu_bt0 : c_bt.(kc_unsat) = false) by (rewrite Hnu_bt; exact Hnu_p).
    assert (Hmv_bt0 : c_bt.(kc_max_var) = idt0.(id_kd).(kd_core).(kc_max_var))
      by (rewrite Hmv_bt; exact Hmv_p).
    assert (Hel_bt0 : forall v : Z, elim_of_core c_bt v = elim_of_core idt0.(id_kd).(kd_core) v)
      by (intros v; rewrite (Hel_bt v); exact (Hel_p v)).
    assert (Hinv_bt : KernelInv (F_kernel_active idt0) kd_bt).
    { constructor; simpl.
      - exact Hcwf_bt.
      - rewrite Hmv_bt; exact (kinv_heur _ _ Hinv_p).
      - rewrite Hmv_bt; exact (DbWF_ext_elim _ _ _ _ (fun v => eq_sym (Hel_bt v)) (kinv_db _ _ Hinv_p)).
      - rewrite Hmv_bt; exact (kinv_watch _ _ Hinv_p).
      - rewrite Hmv_bt; exact (kinv_occ _ _ Hinv_p).
      - rewrite Hmv_bt; exact (kinv_ext _ _ Hinv_p).
      - constructor; simpl; [rewrite Hnu_bt; exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_p))|].
        intros _.
        destruct (ksi_active _ _ (kinv_sem _ _ Hinv_p) Hnu_p) as [Hpre_p [Hent_p _]].
        change (level0_unit_clauses c_bt ++ active_irred_clauses kd_p.(kd_db)) with (F_irred_of kd_bt).
        rewrite HF_bt.
        exact (conj Hpre_p (conj Hent_p (reason_inv_level0 kd_bt Hcwf_bt Hlvl_bt))). }
    assert (Heq_bt : InprocessingModel.equiv_cnf (F_irred_of idt0.(id_kd)) (F_irred_of kd_bt))
      by (intros V; rewrite HF_bt; exact (Heq_p V)).
    destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
    assert (Hp2_bt : forall v : Z, 1 <= v <= idt0.(id_kd).(kd_core).(kc_max_var) ->
               prot_fn_of idt0.(id_kd).(kd_core).(kc_max_var) idt0.(id_prot) v = true ->
               elim_of_core c_bt v = false)
      by (intros v Hv Hpv; rewrite (Hel_bt0 v); exact (Hp2_0 Hpu0 Hnu0 v Hv Hpv)).
    pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                  idt0 idt0.(id_scratch) kd_bt Hact0 Hpu0 Hnu0 Hinv_bt
                  Hmv_bt0 Hnu_bt0 Hlvl_bt Hp2_bt He_p (iai_scratch _ _ _ _ Hact0) Heq_bt) as Hact_bt.
    assert (Hpost_bt : adv_eq_pass_post idt0 idt_bt).
    { unfold adv_eq_pass_post, idt_bt; simpl.
      refine (conj Hmv_bt0 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj (f_equal kh_conflicts Hh_p) (conj (f_equal kh_restarts_rem Hh_p)
             (conj (fun Hb => ltac:(congruence))
                   (fun _ => conj eq_refl (conj Hlvl_bt eq_refl))))))))))))))). }
    exact (conj Hact_bt (conj Hpost_bt (conj HF_bt (conj Heq_bt Hel_bt0)))).
  Qed.

  (** `this->k->assign_lit(lit_nm, -1);` immediately after bumping `core_bump_level c0`: *)
  Local Lemma wp_stmt_k_assign_lit_after_bump (ρ : region)
      (lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p : ptr) (qfk qs qks ql : Qp)
      (num_clauses lit : Z) (c0 : CoreData) :
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    CoreWF num_clauses c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) lit ->
    elim_of_core c0 (SatModel.lit_var lit) = false ->
    assign_of_core c0 lit = 0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 (core_bump_level c0) **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     coreR kp 1 (core_assign_lit (core_bump_level c0) lit (-1)) -*
     lit_p |-> primR Tint ql$m (Vint lit) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            k_expr [Ecast Cl2r (Evar lit_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) :: ss) K.
  Proof.
    intros Hth Hll Hcwf Hvlit Hel0 Ha0.
    pose proof (cwf_unassigned_room num_clauses c0 lit Hcwf Hvlit Hel0 Ha0) as Hroom.
    pose proof (cwf_level_le_trail_sz _ _ Hcwf) as Hlvl_tsz.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlv.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Hts.
    pose proof (cwf_elim_bnd _ _ Hcwf) as Helb.
    assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
    set (cb := core_bump_level c0).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hlit & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 cb **
               lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 (core_assign_lit cb lit (-1)) **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hlit Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hk & Hst & Hkst & Hcore & Hlit)"; iApply ("Hnext" with "Hk Hst Hkst Hcore Hlit")].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hlit) HKe]".
    iApply (wp_op_k_core_mcall2 ρ fn_assign_lit m_assign_lit
              (AKInt lit) (AKInt (-1)) RKVoid
              (Ecast Cl2r (Evar lit_nm Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
              this kp qfk qs qks
              (lit_p |-> primR Tint ql$m (Vint lit) ** coreR kp 1 cb)
              (kp |-> structR kernel_cls qks$m ** coreR kp 1 (core_assign_lit cb lit (-1)) **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hlit $Hcore HKe]");
      [exact Hth | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ lit_nm lit_p ql lit _); exact Hll |
       intros K2; apply (wp_op_neg_int_ft inc_tu ρ _ 1);
         [reflexivity | exact int_bound_1 | exact Hm1_ib | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Hlit Hcore] & HQm)".
      iApply (wp_m_assign_lit kp p1 p2 qks 1 1 cb lit (-1) Qm
                HN ltac:(unfold cb; simpl; lia) ltac:(unfold cb; simpl; lia)
                (cwf_len_vals _ _ Hcwf) (cwf_len_vlevel _ _ Hcwf)
                (cwf_len_vtrail _ _ Hcwf) (cwf_len_vreason _ _ Hcwf)
                (cwf_len_vphase _ _ Hcwf) (cwf_len_trail _ _ Hcwf)
                Hvlit Hm1_ib
                with "[$Hkst $Hcore $Hp1 $Hp2 Hlit HQm]").
      iIntros (rp) "Hkst Hcore Hp1 Hp2 Hrp".
      iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore $Hlit] Hrp").
    - iIntros (ft Hft) "Hk Hst (Hkst & Hcore & Hlit)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore $Hlit]"); exact Hft.
  Qed.

  (** Four-statement miter decision sequence (`int t = k->trail_sz; k->level = nlvl; k->control_buf[idx] = t; k->assign_lit(dlit, -1);`): *)
  Local Lemma wp_sweep_decide_lit (ρ : region)
      (t_nm idx_nm lit_nm : ident) (nlvl : Z)
      (ss : list Stmt) (K : Kpred)
      (this kp idx_p lit_p : ptr) (qfk qs qi ql : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) (dlit : Z) :
    t_nm <> idx_nm ->
    t_nm <> lit_nm ->
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    _local ρ lit_nm = lit_p ->
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_unsat) = false ->
    nlvl = kd0.(kd_core).(kc_level) + 1 ->
    int_bound nlvl ->
    CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) dlit ->
    elim_of_core kd0.(kd_core) (SatModel.lit_var dlit) = false ->
    assign_of_core kd0.(kd_core) dlit = 0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    idx_p |-> primR Tint qi$m (Vint nlvl) **
    lit_p |-> primR Tint ql$m (Vint dlit) **
    kernel_rawR kp 1 kd0 **
    (Forall (t_p : ptr) (kd' : KernelData),
       [| KernelInv F_orig kd' /\
          kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)   = false /\
          kd'.(kd_core).(kc_level)   = nlvl /\
          (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_db)   = kd0.(kd_db) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          F_irred_of kd' = F_irred_of kd0 /\
          neg_decisions_up_to kd'.(kd_core) nlvl =
            neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) ++ [-dlit] |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this  |-> structR inc_cls qs$m -*
       idx_p |-> primR Tint qi$m (Vint nlvl) -*
       lit_p |-> primR Tint ql$m (Vint dlit) -*
       t_p   |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_trail_sz)) -*
       kernel_rawR kp 1 kd' -*
       wp_block inc_tu (Rbind t_nm t_p ρ) ss (Kdel_int t_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar t_nm Tint
             (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "trail_sz") false Tint)))] ::
           Sexpr (Eassign (Emember true k_expr (field_name.Id "level") false Tint)
                          (Eint nlvl Tint) Tint) ::
           Sexpr (Eassign
             (Esubscript
               (Ecast Cl2r (Emember true k_expr (field_name.Id "control_buf") false (Tptr Tint)))
               (Ecast Cl2r (Evar idx_nm Tint)) Tint)
             (Ecast Cl2r (Evar t_nm Tint)) Tint) ::
           Sexpr (Emember_call true
             (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
             k_expr [Ecast Cl2r (Evar lit_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) :: ss) K.
  Proof.
    intros Hti Htl Hth Hlidx Hllit Hinv0 Hnu0 Hnlvl Hib_nl Hvlit Hel0 Ha0.
    pose proof (kinv_core _ _ Hinv0) as Hcwf0.
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Hel0 Ha0) as Hroom.
    pose proof (cwf_level_le_trail_sz _ _ Hcwf0) as Hlvl_tsz.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN.
    pose proof (cwf_lvl_bnd  _ _ Hcwf0) as Hlv.
    pose proof (cwf_tsz_bnd  _ _ Hcwf0) as Hts.
    pose proof (cwf_elim_bnd _ _ Hcwf0) as Helb.
    assert (Hlk_ctrl : kd0.(kd_core).(l_control) !! Z.to_nat nlvl =
                       Some (z_nth kd0.(kd_core).(l_control) nlvl 0))
      by (apply lookup_lt_z_nth; pose proof (cwf_len_control _ _ Hcwf0); lia).
    unfold kernel_rawR, coreR.
    iIntros "(#Hmod & Hk & Hst & Hidx & Hlit & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext) & Hnext)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Htsz"; [exact Hth|];
      iIntros (t_p) "Hk Hst Hkst Htsz Ht".
    iStep wp_stmt_set_k_field_int_const with "Hk Hst Hkst Hlvl";
      [exact Hth | exact Hib_nl |]; iIntros "Hk Hst Hkst Hlvl".
    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpct Hlct Hidx Ht";
      [exact Hth | exact (local_Rbind_ne ρ t_nm idx_nm t_p idx_p Hti Hlidx) |
       apply local_Rbind_eq | lia | exact Hlk_ctrl |];
      iIntros "Hk Hst Hkst Hpct Hlct Hidx Ht".
    iEval (rewrite Hnlvl) in "Hlvl Hlct".
    iAssert (coreR kp 1 (core_bump_level kd0.(kd_core)))
      with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcb".
    { unfold coreR, core_bump_level; simpl; iFrame. }
    iStep wp_stmt_k_assign_lit_after_bump with "Hmod Hk Hst Hkst Hcb Hlit";
      [exact Hth | exact (local_Rbind_ne ρ t_nm lit_nm t_p lit_p Htl Hllit) |
       exact Hcwf0 | exact Hvlit | exact Hel0 | exact Ha0 |];
      iIntros "Hk Hst Hkst Hcore_d Hlit".
    set (kd' := {| kd_core  := core_assign_lit (core_bump_level kd0.(kd_core)) dlit (-1);
                   kd_heur  := kd0.(kd_heur);
                   kd_db    := kd0.(kd_db);
                   kd_watch := kd0.(kd_watch);
                   kd_occ   := kd0.(kd_occ);
                   kd_ext   := kd0.(kd_ext) |}).
    pose proof (proj1 (kernel_decide_preserves_inv F_orig kd0 dlit Hinv0 Hnu0 Hvlit Hel0 Ha0)) as Hinv';
      fold kd' in Hinv'.
    pose proof (F_irred_of_decide_eq kd0.(kd_db).(kdb_num_clauses) kd0 dlit Hcwf0 Hvlit Hel0 Ha0) as HF';
      fold kd' in HF'.
    destruct (neg_decisions_up_to_bump_assign kd0.(kd_db).(kdb_num_clauses) kd0.(kd_core) dlit
                Hcwf0 Hvlit Hel0 Ha0) as [Hlv' Hneg'].
    rewrite -Hnlvl in Hlv', Hneg'.
    iApply ("Hnext" $! t_p kd' with "[%] Hk Hst Hidx Hlit Ht [$Hkst $Hcore_d $Hheur $Hdb $Hwatch $Hocc $Hext]").
    exact (conj Hinv' (conj eq_refl (conj Hnu0 (conj Hlv' (conj (fun _ => eq_refl)
             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj HF' Hneg')))))))))).
  Qed.

  (** Unified 2-level miter probing block (verified once, applied to BOTH Miter 1 and Miter 2!):
      Tests `lit1 /\ -lit2 |- bot` (i.e., `F |= [-lit1; lit2]`):
      - If level-1 propagation of `lit1` conflicts (`c1 >= 0`), backtracks to 0,
        assigns root unit `nlit1 = -lit1`, runs `simplify_root()`, and early-returns if `unsat`.
      - Otherwise inspects `vt = k->val(lit2)`:
        - `vt > 0`: `imp = true`, `backtrack(0)` (`sweep_prop_true_entails_binary`).
        - `vt < 0`: `backtrack(0)`.
        - `vt == 0`: decides `nlit2 = -lit2` at level 2, propagates (`c2`); if `c2 >= 0`, `imp = true`
          (`sweep_conflict_entails_neg_decs`), then `backtrack(0)`. *)
  Local Lemma wp_sweep_miter_step (ρ : region)
      (imp_nm t0_nm c1_nm kum_nm vt_nm t1_nm c2_nm : ident)
      (lit1_nm nlit1_nm lit2_nm nlit2_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this idx1_p idx2_p lit1_p nlit1_p lit2_p nlit2_p : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt_init idt0 : IncData) (N lit1 nlit1 lit2 nlit2 : Z)
      (R_ret : mpred) :
    _this ρ = this ->
    drop_qualifiers (get_return_type ρ) = Tvoid ->
    _local ρ "idx1"%pstring = idx1_p ->
    _local ρ "idx2"%pstring = idx2_p ->
    _local ρ lit1_nm  = lit1_p ->
    _local ρ nlit1_nm = nlit1_p ->
    _local ρ lit2_nm  = lit2_p ->
    _local ρ nlit2_nm = nlit2_p ->
    imp_nm <> "idx1"%pstring -> imp_nm <> "idx2"%pstring ->
    imp_nm <> lit1_nm -> imp_nm <> nlit1_nm -> imp_nm <> lit2_nm -> imp_nm <> nlit2_nm ->
    t0_nm <> imp_nm -> t0_nm <> "idx1"%pstring -> t0_nm <> "idx2"%pstring ->
    t0_nm <> lit1_nm -> t0_nm <> nlit1_nm -> t0_nm <> lit2_nm -> t0_nm <> nlit2_nm ->
    c1_nm <> t0_nm -> c1_nm <> imp_nm -> c1_nm <> "idx1"%pstring -> c1_nm <> "idx2"%pstring ->
    c1_nm <> lit1_nm -> c1_nm <> nlit1_nm -> c1_nm <> lit2_nm -> c1_nm <> nlit2_nm ->
    vt_nm <> c1_nm -> vt_nm <> t0_nm -> vt_nm <> imp_nm -> vt_nm <> "idx2"%pstring ->
    vt_nm <> lit2_nm -> vt_nm <> nlit2_nm ->
    t1_nm <> vt_nm -> t1_nm <> c1_nm -> t1_nm <> t0_nm -> t1_nm <> imp_nm ->
    t1_nm <> "idx2"%pstring -> t1_nm <> nlit2_nm ->
    c2_nm <> t1_nm -> c2_nm <> vt_nm -> c2_nm <> c1_nm -> c2_nm <> t0_nm -> c2_nm <> imp_nm ->
    adv_eq_pass_post idt_init idt0 ->
    idt0.(id_kd).(kd_core).(kc_max_var) = N ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    idt0.(id_kd).(kd_core).(kc_level) = 0 ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_ctrl).(ic_assump_level) = 0 ->
    CdclModel.valid_lit_n N lit1 ->
    nlit1 = -lit1 ->
    CdclModel.valid_lit_n N lit2 ->
    nlit2 = -lit2 ->
    SatModel.lit_var lit1 <> SatModel.lit_var lit2 ->
    elim_of_core idt0.(id_kd).(kd_core) (SatModel.lit_var lit1) = false ->
    elim_of_core idt0.(id_kd).(kd_core) (SatModel.lit_var lit2) = false ->
    assign_of_core idt0.(id_kd).(kd_core) lit1 = 0 ->
    assign_of_core idt0.(id_kd).(kd_core) lit2 = 0 ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt0 **
    idx1_p  |-> primR Tint 1$m (Vint 1) **
    idx2_p  |-> primR Tint 1$m (Vint 2) **
    lit1_p  |-> primR Tint 1$m (Vint lit1) **
    nlit1_p |-> primR Tint 1$m (Vint nlit1) **
    lit2_p  |-> primR Tint 1$m (Vint lit2) **
    nlit2_p |-> primR Tint 1$m (Vint nlit2) **
    R_ret **
    bi_and
      (Forall idt_ret : IncData,
         [| adv_eq_pass_post idt_init idt_ret |] -*
         inc_activeR this 1 F_Added C_pending CB_pending idt_ret -*
         idx1_p  |-> primR Tint 1$m (Vint 1) -*
         idx2_p  |-> primR Tint 1$m (Vint 2) -*
         lit1_p  |-> primR Tint 1$m (Vint lit1) -*
         nlit1_p |-> primR Tint 1$m (Vint nlit1) -*
         lit2_p  |-> primR Tint 1$m (Vint lit2) -*
         nlit2_p |-> primR Tint 1$m (Vint nlit2) -*
         R_ret -*
         K ReturnVoid)
      (Forall (imp_p t0_p c1_p : ptr) (imp_fin : bool) (t0_v c1_v : Z) (idt_fin : IncData),
         [| adv_eq_pass_post idt_init idt_fin /\
            idt_fin.(id_kd).(kd_core).(kc_max_var) = N /\
            idt_fin.(id_kd).(kd_core).(kc_unsat) = false /\
            idt_fin.(id_kd).(kd_core).(kc_level) = 0 /\
            idt_fin.(id_ctrl).(ic_perm_unsat) = false /\
            idt_fin.(id_ctrl).(ic_assump_level) = 0 /\
            idt_fin.(id_prot) = idt0.(id_prot) /\
            (forall v : Z, elim_of_core idt_fin.(id_kd).(kd_core) v =
                           elim_of_core idt0.(id_kd).(kd_core) v) /\
            (imp_fin = true ->
             InprocessingModel.equiv_cnf (F_irred_of idt0.(id_kd)) (F_irred_of idt_fin.(id_kd)) /\
             SatModel.entails (F_irred_of idt_fin.(id_kd)) [-lit1; lit2]) |] -*
         inc_activeR this 1 F_Added C_pending CB_pending idt_fin -*
         imp_p   |-> primR Tbool 1$m (Vbool imp_fin) -*
         t0_p    |-> primR Tint 1$m (Vint t0_v) -*
         c1_p    |-> primR Tint 1$m (Vint c1_v) -*
         idx1_p  |-> primR Tint 1$m (Vint 1) -*
         idx2_p  |-> primR Tint 1$m (Vint 2) -*
         lit1_p  |-> primR Tint 1$m (Vint lit1) -*
         nlit1_p |-> primR Tint 1$m (Vint nlit1) -*
         lit2_p  |-> primR Tint 1$m (Vint lit2) -*
         nlit2_p |-> primR Tint 1$m (Vint nlit2) -*
         R_ret -*
         wp_block inc_tu (Rbind c1_nm c1_p (Rbind t0_nm t0_p (Rbind imp_nm imp_p ρ)))
           ss (Kdel_int c1_p (Kdel_int t0_p (Kdel_bool imp_p K))))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar imp_nm Tbool (Some (Ebool false))] ::
           Sdecl [Dvar t0_nm Tint
             (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "trail_sz") false Tint)))] ::
           Sexpr (Eassign (Emember true k_expr (field_name.Id "level") false Tint)
                          (Eint 1 Tint) Tint) ::
           Sexpr (Eassign
             (Esubscript
               (Ecast Cl2r (Emember true k_expr (field_name.Id "control_buf") false (Tptr Tint)))
               (Ecast Cl2r (Evar "idx1"%pstring Tint)) Tint)
             (Ecast Cl2r (Evar t0_nm Tint)) Tint) ::
           Sexpr (Emember_call true
             (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
             k_expr [Ecast Cl2r (Evar lit1_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) ::
           Sdecl [Dvar c1_nm Tint
             (Some (Emember_call true
               (inl (fn_propagate, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
               k_expr []))] ::
           Sif None None (Ebinop Bge (Ecast Cl2r (Evar c1_nm Tint)) (Eint 0 Tint) Tbool)
             (Sseq
               [Sexpr (Emember_call true
                  (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                  k_expr [Eint 0 Tint]);
                Sexpr (Emember_call true
                  (inl (fn_inc_assign_root_unit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                  (Ethis (Tptr (Tnamed inc_cls))) [Ecast Cl2r (Evar nlit1_nm Tint)]);
                Sexpr (Emember_call true
                  (inl (fn_inc_simplify_root, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
                  (Ethis (Tptr (Tnamed inc_cls))) []);
                Sdecl [Dvar kum_nm Tbool
                  (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "unsat") false Tbool)))];
                Sif None None (Ecast Cl2r (Evar kum_nm Tbool))
                  (Sseq
                    [Sexpr (Eassign
                       (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "perm_unsat") false Tbool)
                       (Ebool true) Tbool);
                     Sreturn None])
                  Sskip])
             (Sseq
               [Sdecl [Dvar vt_nm Tint
                  (Some (Emember_call true
                    (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
                    k_expr [Ecast Cl2r (Evar lit2_nm Tint)]))];
                Sif None None (Ebinop Bgt (Ecast Cl2r (Evar vt_nm Tint)) (Eint 0 Tint) Tbool)
                  (Sseq
                    [Sexpr (Eassign (Evar imp_nm Tbool) (Ebool true) Tbool);
                     Sexpr (Emember_call true
                       (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                       k_expr [Eint 0 Tint])])
                  (Sif None None (Ebinop Blt (Ecast Cl2r (Evar vt_nm Tint)) (Eint 0 Tint) Tbool)
                     (Sseq
                       [Sexpr (Emember_call true
                          (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                          k_expr [Eint 0 Tint])])
                     (Sseq
                       [Sdecl [Dvar t1_nm Tint
                          (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "trail_sz") false Tint)))];
                        Sexpr (Eassign (Emember true k_expr (field_name.Id "level") false Tint)
                                       (Eint 2 Tint) Tint);
                        Sexpr (Eassign
                          (Esubscript
                            (Ecast Cl2r (Emember true k_expr (field_name.Id "control_buf") false (Tptr Tint)))
                            (Ecast Cl2r (Evar "idx2"%pstring Tint)) Tint)
                          (Ecast Cl2r (Evar t1_nm Tint)) Tint);
                        Sexpr (Emember_call true
                          (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
                          k_expr [Ecast Cl2r (Evar nlit2_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]);
                        Sdecl [Dvar c2_nm Tint
                          (Some (Emember_call true
                            (inl (fn_propagate, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
                            k_expr []))];
                        Sif None None (Ebinop Bge (Ecast Cl2r (Evar c2_nm Tint)) (Eint 0 Tint) Tbool)
                          (Sseq [Sexpr (Eassign (Evar imp_nm Tbool) (Ebool true) Tbool)])
                          Sskip;
                        Sexpr (Emember_call true
                          (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                          k_expr [Eint 0 Tint])]))]) :: ss) K.
  Proof.
    intros Hth Hrty Hlidx1 Hlidx2 Hll1 Hlnl1 Hll2 Hlnl2
           Hi_i1 Hi_i2 Hi_l1 Hi_nl1 Hi_l2 Hi_nl2
           Ht0_i Ht0_i1 Ht0_i2 Ht0_l1 Ht0_nl1 Ht0_l2 Ht0_nl2
           Hc1_t0 Hc1_i Hc1_i1 Hc1_i2 Hc1_l1 Hc1_nl1 Hc1_l2 Hc1_nl2
           Hvt_c1 Hvt_t0 Hvt_i Hvt_i2 Hvt_l2 Hvt_nl2
           Ht1_vt Ht1_c1 Ht1_t0 Ht1_i Ht1_i2 Ht1_nl2
           Hc2_t1 Hc2_vt Hc2_c1 Hc2_t0 Hc2_i
           Hpost0 Hmv0 Hnu0 Hlvl0 Hpu0 Hal0
           Hvl1 Hnl1_eq Hvl2 Hnl2_eq Hvar_ne Hel_l1 Hel_l2 Ha_l1 Ha_l2.
    set (kp  := idt0.(id_ctrl).(ic_kp)).
    set (kd0 := idt0.(id_kd)).
    assert (Hvnl1 : CdclModel.valid_lit_n N nlit1)
      by (rewrite Hnl1_eq; exact (CdclModel.valid_lit_n_neg N lit1 Hvl1)).
    assert (Hvnl2 : CdclModel.valid_lit_n N nlit2)
      by (rewrite Hnl2_eq; exact (CdclModel.valid_lit_n_neg N lit2 Hvl2)).
    assert (Hel_nl1 : elim_of_core kd0.(kd_core) (SatModel.lit_var nlit1) = false)
      by (rewrite Hnl1_eq; replace (SatModel.lit_var (-lit1)) with (SatModel.lit_var lit1) by (unfold SatModel.lit_var; lia); exact Hel_l1).
    assert (Hel_nl2 : elim_of_core kd0.(kd_core) (SatModel.lit_var nlit2) = false)
      by (rewrite Hnl2_eq; replace (SatModel.lit_var (-lit2)) with (SatModel.lit_var lit2) by (unfold SatModel.lit_var; lia); exact Hel_l2).
    iIntros "(#Hmod & [Hraw0 %Hact0] & Hidx1 & Hidx2 & Hlit1 & Hnlit1 & Hlit2 & Hnlit2 & Hrret & Hk_both)".
    pose proof (iai_kernel _ _ _ _ Hact0) as Hinv0; fold kd0 in Hinv0.
    pose proof (kinv_core _ _ Hinv0) as Hcwf0.
    unfold inc_rawR, incCtrlR.
    iDestruct "Hraw0" as "(Hst & (Hk & Hctrl_r0) & Horig0 & Hprot0 & Hqry0 & Hscr0 & Hkraw0)".
    fold kp kd0.
    (* 1. `bool imp = false; int t0 = k->trail_sz; k->level = 1; k->control_buf[idx1] = t0; k->assign_lit(lit1, -1);` *)
    iApply (wp_decl_bool_const inc_tu); iIntros (imp_p) "Himp".
    set (ρ1 := Rbind imp_nm imp_p ρ).
    iStep (wp_sweep_decide_lit ρ1 t0_nm "idx1"%pstring lit1_nm 1)
      with "Hmod Hk Hst Hidx1 Hlit1 Hkraw0";
      [exact Ht0_i1 | exact Ht0_l1 | exact Hth |
       exact (local_Rbind_ne ρ imp_nm "idx1"%pstring imp_p idx1_p Hi_i1 Hlidx1) |
       exact (local_Rbind_ne ρ imp_nm lit1_nm imp_p lit1_p Hi_l1 Hll1) |
       exact Hinv0 | exact Hnu0 | rewrite Hlvl0; reflexivity | exact int_bound_1 |
       rewrite Hmv0; exact Hvl1 | exact Hel_l1 | exact Ha_l1 |].
    iIntros (t0_p kd_d1 (Hinv_d1 & Hmv_d1 & Hnu_d1 & Hlvl_d1 & Hel_d1 & Hh_d1 & Hdb_d1 & Ho_d1 & He_d1 & HF_d1 & Hneg_d1))
      "Hk Hst Hidx1 Hlit1 Ht0 Hkraw_d1".
    rewrite Hmv0 in Hmv_d1; rewrite Hlvl0 in Hneg_d1.
    assert (Hneg0_nil : neg_decisions_up_to kd0.(kd_core) 0 = []) by reflexivity.
    rewrite Hneg0_nil app_nil_l in Hneg_d1.
    (* 2. `int c1 = k->propagate();` *)
    iStep wp_decl_k_propagate with "Hmod Hk Hst Hkraw_d1";
      [exact Hth | exact Hinv_d1 | exact Hnu_d1 |].
    iIntros (c1_p c1_ret kd_p1 (Hinv_p1 & Hmv_p1 & Hnu_p1 & Hlvl_p1 & _ & _ & Hel_p1 & Hh_p1 & Ho_p1 & He_p1 & Hperm_p1 & Hneg_p1 & Heq_p1 & _ & Hc1_cases))
      "Hk Hst Hkraw_p1 Hc1".
    rewrite Hmv_d1 in Hmv_p1; rewrite Hlvl_d1 in Hlvl_p1, Hneg_p1; rewrite Hneg_d1 in Hneg_p1.
    rewrite Hh_d1 in Hh_p1; rewrite He_d1 in He_p1.
    assert (Hel_p1_0 : forall v : Z, elim_of_core kd_p1.(kd_core) v = elim_of_core kd0.(kd_core) v)
      by (intros v; rewrite (Hel_p1 v) (Hel_d1 v); reflexivity).
    assert (Heq_0_p1 : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_p1))
      by (intros V; rewrite -HF_d1; exact (Heq_p1 V)).
    pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hinv_p1)) as Hnc_p1_b.
    pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hinv_p1)) as Hcc_p1_b.
    assert (Hib_c1 : int_bound c1_ret)
      by (destruct Hc1_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
    set (ρ_c1 := Rbind c1_nm c1_p (Rbind t0_nm t0_p ρ1)).
    assert (Hlnl1_c1 : _local ρ_c1 nlit1_nm = nlit1_p)
      by (unfold ρ_c1, ρ1; repeat (apply local_Rbind_ne; [assumption|]); exact Hlnl1).
    assert (Hll2_c1 : _local ρ_c1 lit2_nm = lit2_p)
      by (unfold ρ_c1, ρ1; repeat (apply local_Rbind_ne; [assumption|]); exact Hll2).
    assert (Hlnl2_c1 : _local ρ_c1 nlit2_nm = nlit2_p)
      by (unfold ρ_c1, ρ1; repeat (apply local_Rbind_ne; [assumption|]); exact Hlnl2).
    assert (Hlidx2_c1 : _local ρ_c1 "idx2"%pstring = idx2_p)
      by (unfold ρ_c1, ρ1; repeat (apply local_Rbind_ne; [assumption|]); exact Hlidx2).
    assert (Hlimp_c1 : _local ρ_c1 imp_nm = imp_p)
      by (unfold ρ_c1, ρ1; apply local_Rbind_ne; [exact Hc1_i | apply local_Rbind_ne; [exact Ht0_i | apply local_Rbind_eq]]).
    (* 3. `if (c1 >= 0) { ... } else { ... }` *)
    iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (c1_ret >= 0))
              (c1_p |-> primR Tint 1$m (Vint c1_ret)))
      with "Hc1";
      [intros ?; apply wp_cmp_local_const; [apply local_Rbind_eq | exact Hib_c1 | exact int_bound_0 | solve_cmp] |].
    iSplit.
    - (* `c1 >= 0`: conflict at level 1 -> `F |= [-lit1] = [nlit1]`! *)
      iIntros (Hc1_ge) "Hc1". apply bool_decide_eq_true in Hc1_ge.
      destruct Hc1_cases as [[-> _] | (Hc1_lo & Hc1_hi & Hc1_g & Hc1_f)]; [lia|].
      assert (Hent_nl1_p1 : SatModel.entails (F_irred_of kd_p1) [-lit1]).
      { rewrite -Hneg_p1.
        apply (sweep_conflict_entails_neg_decs _ kd_p1 c1_ret (-lit1)
                 Hinv_p1 Hnu_p1 (conj Hc1_lo Hc1_hi) Hc1_g Hc1_f).
        rewrite Hneg_p1; left; reflexivity. }
      iEval (unfold kernel_rawR) in "Hkraw_p1".
      iDestruct "Hkraw_p1" as "(Hkst & Hcore_p1 & Hheur_p1 & Hdb_p1 & Hwatch_p1 & Hocc_p1 & Hext_p1)".
      iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore_p1";
        [exact Hth | exact (kinv_core _ _ Hinv_p1) |];
        iIntros (c_bt1 (Hcwf_bt1 & Hmv_bt1 & Hnu_bt1 & Hlvl_bt1 & _ & Hel_bt1 & Hl0_bt1))
          "Hk Hst Hkst Hcore_bt1".
      destruct (sweep_backtrack_0_to_active F_Added C_pending CB_pending idt0 kd_p1 c_bt1
                  Hact0 Hpu0 Hnu0 Hal0 Hinv_p1 (eq_trans Hmv_p1 (eq_sym Hmv0)) Hnu_p1 Hh_p1 He_p1 Hel_p1_0 Heq_0_p1
                  Hcwf_bt1 Hmv_bt1 Hnu_bt1 Hlvl_bt1 Hel_bt1 Hl0_bt1)
        as (Hact_bt1 & Hpost_bt1 & HF_bt1 & _ & Hel_bt1_0).
      set (kd_bt1 := {| kd_core := c_bt1; kd_heur := kd_p1.(kd_heur); kd_db := kd_p1.(kd_db);
                        kd_watch := kd_p1.(kd_watch); kd_occ := kd_p1.(kd_occ); kd_ext := kd_p1.(kd_ext) |}) in *.
      set (idt_bt1 := idt_update_kd_sc idt0 idt0.(id_scratch) kd_bt1) in *.
      assert (Hent_nl1_bt : SatModel.entails (F_irred_of idt_bt1.(id_kd)) [nlit1])
        by (simpl; rewrite HF_bt1 Hnl1_eq; exact Hent_nl1_p1).
      iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_bt1)
        with "[Hst Hk Hctrl_r0 Horig0 Hprot0 Hqry0 Hscr0 Hkst Hcore_bt1 Hheur_p1 Hdb_p1 Hwatch_p1 Hocc_p1 Hext_p1]" as "Hact_bt1".
      { iEval (rewrite Hpu0 Hal0) in "Hctrl_r0"; unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_bt1. }
      iStep wp_call_inc_assign_root_unit with "Hmod Hact_bt1 Hnlit1";
        [exact Hth | exact Hlnl1_c1 | exact Hlvl_bt1 |
         simpl; rewrite Hmv_bt1 Hmv_p1; exact Hvnl1 |
         simpl; rewrite (Hel_bt1_0 (SatModel.lit_var nlit1)); exact Hel_nl1 |
         intros _ _; exact Hent_nl1_bt |];
        iIntros (idt_u1 (Hpost_u1 & _ & _ & Hpr_u1 & _ & _ & _ & _ & _ & Hel_u1)) "Hact_u1 Hnlit1".
      iStep wp_call_inc_simplify_root with "Hmod Hact_u1"; [exact Hth|];
        iIntros (idt_s1 (Hpost_s1 & Hpr_s1 & _ & _ & _ & _ & Hku_s1_t & Hku_s1_f)) "[Hraw_s1 %Hact_s1]".
      pose proof (adv_eq_pass_post_trans idt_init idt0 idt_s1 Hpost0
                    (adv_eq_pass_post_trans idt0 idt_bt1 idt_s1 Hpost_bt1
                       (adv_eq_pass_post_trans idt_bt1 idt_u1 idt_s1 Hpost_u1 Hpost_s1))) as Hpost_s1_tot.
      destruct Hpost_s1 as (Hmv_s1 & Hkp_s1 & _).
      destruct Hpost_u1 as (Hmv_u1 & Hkp_u1 & _).
      assert (Hmv_s1_N : idt_s1.(id_kd).(kd_core).(kc_max_var) = N)
        by (rewrite Hmv_s1 Hmv_u1; simpl; rewrite Hmv_bt1; exact Hmv_p1).
      assert (Hkp_s1_eq : idt_s1.(id_ctrl).(ic_kp) = kp)
        by (rewrite Hkp_s1 Hkp_u1; reflexivity).
      unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
      iDestruct "Hraw_s1" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hcr_s1) & Hheur & Hdb & Hwatch & Hocc & Hext))".
      iEval (rewrite Hkp_s1_eq) in "Hk Hkst Hm Hku Hcr_s1 Hheur Hdb Hwatch Hocc Hext".
      iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [exact Hth|];
        iIntros (kum_p) "Hk Hst Hkst Hku Hkum".
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ idt_s1.(id_kd).(kd_core).(kc_unsat)
                (kum_p |-> primR Tbool 1$m (Vbool idt_s1.(id_kd).(kd_core).(kc_unsat))))
        with "Hkum";
        [intros ?; apply wp_op_local_bool_only; apply local_Rbind_eq |].
      iSplit.
      + iIntros (Hkum_t) "Hkum".
        iDestruct "Hk_both" as "[Hk_ret _]".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
          [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [now rewrite Hrty|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_bool_elim kum_p _);                 [exact Logic.I | iFrame "Hkum"].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_int_elim c1_p c1_ret);              [exact Logic.I | iFrame "Hc1"].
        iApply (Kdel_int_elim t0_p kd0.(kd_core).(kc_trail_sz)); [exact Logic.I | iFrame "Ht0"].
        iApply (Kdel_bool_elim imp_p false);             [exact Logic.I | iFrame "Himp"].
        pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt_s1 Hact_s1 Hkum_t) as Hact_u_ret.
        assert (Hpost_ret : adv_eq_pass_post idt_init (idt_set_perm_unsat idt_s1)).
        { eapply adv_eq_pass_post_trans; [exact Hpost_s1_tot|].
          unfold adv_eq_pass_post; simpl.
          refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl
                 (conj (fun _ => conj eq_refl Hkum_t) (fun Hb => ltac:(congruence))))))))))))))). }
        iEval (rewrite -Hkp_s1_eq) in "Hk Hkst Hm Hku Hcr_s1 Hheur Hdb Hwatch Hocc Hext".
        iApply ("Hk_ret" $! (idt_set_perm_unsat idt_s1) with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hcr_s1 Hheur Hdb Hwatch Hocc Hext] Hidx1 Hidx2 Hlit1 Hnlit1 Hlit2 Hnlit2 Hrret").
        * exact Hpost_ret.
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u_ret.
      + iIntros (Hkum_f) "Hkum".
        iDestruct "Hk_both" as "[_ Hk_norm]".
        destruct (Hku_s1_f Hkum_f) as (Hku_u1_f & Hpu_s1_f & Hlvl_s1_0 & Hal_s1_0 & _ & Hel_s1).
        iApply wp_block_nil.
        iApply (Kdel_bool_elim kum_p _); [exact Logic.I | iFrame "Hkum"].
        iApply Kseq_elim_normal.
        iEval (rewrite -Hkp_s1_eq) in "Hk Hkst Hm Hku Hcr_s1 Hheur Hdb Hwatch Hocc Hext".
        iApply ("Hk_norm" $! imp_p t0_p c1_p false kd0.(kd_core).(kc_trail_sz) c1_ret idt_s1
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hcr_s1 Hheur Hdb Hwatch Hocc Hext] Himp Ht0 Hc1 Hidx1 Hidx2 Hlit1 Hnlit1 Hlit2 Hnlit2 Hrret").
        * refine (conj Hpost_s1_tot (conj Hmv_s1_N (conj Hkum_f (conj Hlvl_s1_0
                   (conj Hpu_s1_f (conj Hal_s1_0 (conj (eq_trans Hpr_s1 Hpr_u1)
                   (conj (fun v => eq_trans (Hel_s1 v) (eq_trans (Hel_u1 v) (Hel_bt1_0 v)))
                         (fun Hb => ltac:(discriminate)))))))))).
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_s1.
    - (* `c1 < 0`: inspect `vt = k->val(lit2)` *)
      iIntros (Hc1_lt) "Hc1".
      iDestruct "Hk_both" as "[_ Hk_norm]".
      pose proof (kinv_core _ _ Hinv_p1) as Hcwf_p1.
      assert (Hvl2_p1 : CdclModel.valid_lit_n kd_p1.(kd_core).(kc_max_var) lit2)
        by (rewrite Hmv_p1; exact Hvl2).
      set (vt := assign_of_core kd_p1.(kd_core) lit2).
      pose proof (proj1 (cwf_vals_sym _ _ Hcwf_p1 lit2 Hvl2_p1)) as Hvt_tri; fold vt in Hvt_tri.
      assert (Hib_vt : int_bound vt)
        by (destruct Hvt_tri as [-> | [-> | ->]]; unfold int_bound; lia).
      iEval (unfold kernel_rawR) in "Hkraw_p1".
      iDestruct "Hkraw_p1" as "(Hkst & Hcore_p1 & Hheur_p1 & Hdb_p1 & Hwatch_p1 & Hocc_p1 & Hext_p1)".
      iStep wp_decl_k_val with "Hmod Hk Hst Hkst Hcore_p1 Hlit2";
        [exact Hvt_l2 | exact Hth | exact Hll2_c1 | exact Hcwf_p1 | exact Hvl2_p1 |];
        iIntros (vt_p) "Hk Hst Hkst Hcore_p1 Hlit2 Hvt".
      set (ρ_vt := Rbind vt_nm vt_p ρ_c1).
      assert (Hlimp_vt : _local ρ_vt imp_nm = imp_p)
        by (unfold ρ_vt; apply local_Rbind_ne; [exact Hvt_i | exact Hlimp_c1]).
      assert (Hlidx2_vt : _local ρ_vt "idx2"%pstring = idx2_p)
        by (unfold ρ_vt; apply local_Rbind_ne; [exact Hvt_i2 | exact Hlidx2_c1]).
      assert (Hlnl2_vt : _local ρ_vt nlit2_nm = nlit2_p)
        by (unfold ρ_vt; apply local_Rbind_ne; [exact Hvt_nl2 | exact Hlnl2_c1]).
      iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (vt > 0))
                (vt_p |-> primR Tint 1$m (Vint vt)))
        with "Hvt";
        [intros ?; apply wp_cmp_local_const; [apply local_Rbind_eq | exact Hib_vt | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + (* `vt > 0` -> `assign_of_core kd_p1 lit2 = 1`: `imp = true; k->backtrack(0);` *)
        iIntros (Hvt_gt0) "Hvt". apply bool_decide_eq_true in Hvt_gt0.
        assert (Hvt_1 : assign_of_core kd_p1.(kd_core) lit2 = 1)
          by (unfold vt in Hvt_gt0; destruct Hvt_tri as [He | [He | He]]; lia).
        pose proof (sweep_prop_true_entails_binary _ kd_p1 lit1 lit2
                      Hinv_p1 Hnu_p1 Hneg_p1 Hvl2_p1 Hvt_1) as Hent_bin1.
        iStep (wp_stmt_set_local_bool inc_tu _ imp_nm) with "Himp";
          [exact cadical_inc_tu_cpp17 | exact Hlimp_vt |]; iIntros "Himp".
        iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore_p1";
          [exact Hth | exact Hcwf_p1 |];
          iIntros (c_bt (Hcwf_bt & Hmv_bt & Hnu_bt & Hlvl_bt & _ & Hel_bt & Hl0_bt))
            "Hk Hst Hkst Hcore_bt".
        destruct (sweep_backtrack_0_to_active F_Added C_pending CB_pending idt0 kd_p1 c_bt
                    Hact0 Hpu0 Hnu0 Hal0 Hinv_p1 (eq_trans Hmv_p1 (eq_sym Hmv0)) Hnu_p1 Hh_p1 He_p1 Hel_p1_0 Heq_0_p1
                    Hcwf_bt Hmv_bt Hnu_bt Hlvl_bt Hel_bt Hl0_bt)
          as (Hact_bt & Hpost_bt & HF_bt & Heq_bt & Hel_bt0).
        set (kd_bt := {| kd_core := c_bt; kd_heur := kd_p1.(kd_heur); kd_db := kd_p1.(kd_db);
                         kd_watch := kd_p1.(kd_watch); kd_occ := kd_p1.(kd_occ); kd_ext := kd_p1.(kd_ext) |}) in *.
        set (idt_bt := idt_update_kd_sc idt0 idt0.(id_scratch) kd_bt) in *.
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim vt_p vt); [exact Logic.I | iFrame "Hvt"].
        iApply Kseq_elim_normal.
        iApply ("Hk_norm" $! imp_p t0_p c1_p true kd0.(kd_core).(kc_trail_sz) c1_ret idt_bt
                  with "[%] [Hst Hk Hctrl_r0 Horig0 Hprot0 Hqry0 Hscr0 Hkst Hcore_bt Hheur_p1 Hdb_p1 Hwatch_p1 Hocc_p1 Hext_p1] Himp Ht0 Hc1 Hidx1 Hidx2 Hlit1 Hnlit1 Hlit2 Hnlit2 Hrret").
        * refine (conj (adv_eq_pass_post_trans idt_init idt0 idt_bt Hpost0 Hpost_bt)
                   (conj (eq_trans Hmv_bt Hmv_p1) (conj (eq_trans Hnu_bt Hnu_p1)
                   (conj Hlvl_bt (conj eq_refl (conj eq_refl (conj eq_refl (conj Hel_bt0 _)))))))).
          intros _; split; [exact Heq_bt | simpl; rewrite HF_bt; exact Hent_bin1].
        * iEval (rewrite Hpu0 Hal0) in "Hctrl_r0"; unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_bt.
      + (* `vt <= 0`: `else if (vt < 0)` *)
        iIntros (Hvt_le0) "Hvt". apply bool_decide_eq_false in Hvt_le0.
        iStep (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (vt < 0))
                  (vt_p |-> primR Tint 1$m (Vint vt)))
          with "Hvt";
          [intros ?; apply wp_cmp_local_const; [apply local_Rbind_eq | exact Hib_vt | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * (* `vt < 0`: `k->backtrack(0);` (`imp = false`) *)
          iIntros (_) "Hvt".
          iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore_p1";
            [exact Hth | exact Hcwf_p1 |];
            iIntros (c_bt (Hcwf_bt & Hmv_bt & Hnu_bt & Hlvl_bt & _ & Hel_bt & Hl0_bt))
              "Hk Hst Hkst Hcore_bt".
          destruct (sweep_backtrack_0_to_active F_Added C_pending CB_pending idt0 kd_p1 c_bt
                      Hact0 Hpu0 Hnu0 Hal0 Hinv_p1 (eq_trans Hmv_p1 (eq_sym Hmv0)) Hnu_p1 Hh_p1 He_p1 Hel_p1_0 Heq_0_p1
                      Hcwf_bt Hmv_bt Hnu_bt Hlvl_bt Hel_bt Hl0_bt)
            as (Hact_bt & Hpost_bt & _ & _ & Hel_bt0).
          set (kd_bt := {| kd_core := c_bt; kd_heur := kd_p1.(kd_heur); kd_db := kd_p1.(kd_db);
                           kd_watch := kd_p1.(kd_watch); kd_occ := kd_p1.(kd_occ); kd_ext := kd_p1.(kd_ext) |}) in *.
          set (idt_bt := idt_update_kd_sc idt0 idt0.(id_scratch) kd_bt) in *.
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_int_elim vt_p vt); [exact Logic.I | iFrame "Hvt"].
          iApply Kseq_elim_normal.
          iApply ("Hk_norm" $! imp_p t0_p c1_p false kd0.(kd_core).(kc_trail_sz) c1_ret idt_bt
                    with "[%] [Hst Hk Hctrl_r0 Horig0 Hprot0 Hqry0 Hscr0 Hkst Hcore_bt Hheur_p1 Hdb_p1 Hwatch_p1 Hocc_p1 Hext_p1] Himp Ht0 Hc1 Hidx1 Hidx2 Hlit1 Hnlit1 Hlit2 Hnlit2 Hrret").
          -- refine (conj (adv_eq_pass_post_trans idt_init idt0 idt_bt Hpost0 Hpost_bt)
                      (conj (eq_trans Hmv_bt Hmv_p1) (conj (eq_trans Hnu_bt Hnu_p1)
                      (conj Hlvl_bt (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj Hel_bt0 (fun Hb => ltac:(discriminate)))))))))).
          -- iEval (rewrite Hpu0 Hal0) in "Hctrl_r0"; unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_bt.
        * (* `vt == 0`: decide `nlit2` at level 2 -> `propagate()` -> `if (c2 >= 0) imp = true;` -> `backtrack(0)` *)
          iIntros (Hvt_ge0) "Hvt". apply bool_decide_eq_false in Hvt_ge0.
          assert (Hvt_0 : assign_of_core kd_p1.(kd_core) lit2 = 0) by (unfold vt in *; lia).
          assert (Ha_nl2_p1 : assign_of_core kd_p1.(kd_core) nlit2 = 0).
          { destruct (cwf_vals_sym _ _ Hcwf_p1 lit2 Hvl2_p1) as [_ Hsy2].
            rewrite Hnl2_eq; lia. }
          iAssert (kernel_rawR kp 1 kd_p1)
            with "[Hkst Hcore_p1 Hheur_p1 Hdb_p1 Hwatch_p1 Hocc_p1 Hext_p1]" as "Hkraw_p1".
          { unfold kernel_rawR; iFrame. }
          iStep (wp_sweep_decide_lit ρ_vt t1_nm "idx2"%pstring nlit2_nm 2)
            with "Hmod Hk Hst Hidx2 Hnlit2 Hkraw_p1";
            [exact Ht1_i2 | exact Ht1_nl2 | exact Hth | exact Hlidx2_vt | exact Hlnl2_vt |
             exact Hinv_p1 | exact Hnu_p1 | rewrite Hlvl_p1; reflexivity | unfold int_bound; lia |
             rewrite Hmv_p1; exact Hvnl2 | rewrite (Hel_p1_0 _); exact Hel_nl2 | exact Ha_nl2_p1 |].
          iIntros (t1_p kd_d2 (Hinv_d2 & Hmv_d2 & Hnu_d2 & Hlvl_d2 & Hel_d2 & Hh_d2 & Hdb_d2 & Ho_d2 & He_d2 & HF_d2 & Hneg_d2))
            "Hk Hst Hidx2 Hnlit2 Ht1 Hkraw_d2".
          rewrite Hmv_p1 in Hmv_d2; rewrite Hneg_p1 Hnl2_eq in Hneg_d2.
          replace (- - lit2) with lit2 in Hneg_d2 by lia; simpl in Hneg_d2.
          iStep wp_decl_k_propagate with "Hmod Hk Hst Hkraw_d2";
            [exact Hth | exact Hinv_d2 | exact Hnu_d2 |].
          iIntros (c2_p c2_ret kd_p2 (Hinv_p2 & Hmv_p2 & Hnu_p2 & Hlvl_p2 & _ & _ & Hel_p2 & Hh_p2 & Ho_p2 & He_p2 & _ & Hneg_p2 & Heq_p2 & _ & Hc2_cases))
            "Hk Hst Hkraw_p2 Hc2".
          rewrite Hmv_d2 in Hmv_p2; rewrite Hlvl_d2 in Hlvl_p2, Hneg_p2; rewrite Hneg_d2 in Hneg_p2.
          rewrite Hh_d2 Hh_p1 in Hh_p2; rewrite He_d2 He_p1 in He_p2.
          assert (Hel_p2_0 : forall v : Z, elim_of_core kd_p2.(kd_core) v = elim_of_core kd0.(kd_core) v)
            by (intros v; rewrite (Hel_p2 v) (Hel_d2 v); exact (Hel_p1_0 v)).
          assert (Heq_0_p2 : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_p2))
            by (eapply InprocessingModel.equiv_cnf_trans; [exact Heq_0_p1 | rewrite -HF_d2; exact Heq_p2]).
          pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hinv_p2)) as Hnc_p2_b.
          pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hinv_p2)) as Hcc_p2_b.
          assert (Hib_c2 : int_bound c2_ret)
            by (destruct Hc2_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
          set (ρ_c2 := Rbind c2_nm c2_p (Rbind t1_nm t1_p ρ_vt)).
          assert (Hlimp_c2 : _local ρ_c2 imp_nm = imp_p)
            by (unfold ρ_c2; apply local_Rbind_ne; [exact Hc2_i | apply local_Rbind_ne; [exact Ht1_i | exact Hlimp_vt]]).
          set (imp2_b := bool_decide (c2_ret >= 0)).
          assert (Himp2_ent : imp2_b = true -> SatModel.entails (F_irred_of kd_p2) [-lit1; lit2]).
          { intros Hge2; unfold imp2_b in Hge2; apply bool_decide_eq_true in Hge2.
            destruct Hc2_cases as [[-> _] | (Hc2_lo & Hc2_hi & Hc2_g & Hc2_f)]; [lia|].
            rewrite -Hneg_p2.
            apply (sweep_conflict_entails_neg_decs _ kd_p2 c2_ret (-lit1)
                     Hinv_p2 Hnu_p2 (conj Hc2_lo Hc2_hi) Hc2_g Hc2_f).
            rewrite Hneg_p2; left; reflexivity. }
          match goal with |- _ (wp_block _ _ (_ :: ?ss_bt2) ?K_bt2) =>
            set (ss_b2 := ss_bt2); set (K_b2 := K_bt2)
          end.
          assert (Hafter_c2 :
            denoteModule inc_tu **
            imp_p   |-> primR Tbool 1$m (Vbool imp2_b) **
            c2_p    |-> primR Tint 1$m (Vint c2_ret) **
            t1_p    |-> primR Tint 1$m (Vint kd_p1.(kd_core).(kc_trail_sz)) **
            vt_p    |-> primR Tint 1$m (Vint vt) **
            t0_p    |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_trail_sz)) **
            c1_p    |-> primR Tint 1$m (Vint c1_ret) **
            idx1_p  |-> primR Tint 1$m (Vint 1) **
            idx2_p  |-> primR Tint 1$m (Vint 2) **
            lit1_p  |-> primR Tint 1$m (Vint lit1) **
            nlit1_p |-> primR Tint 1$m (Vint nlit1) **
            lit2_p  |-> primR Tint 1$m (Vint lit2) **
            nlit2_p |-> primR Tint 1$m (Vint nlit2) **
            this    |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
            (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt0.(id_ctrl).(ic_var_cap)) **
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt0.(id_ctrl).(ic_perm_unsat)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt0.(id_ctrl).(ic_assump_conflict)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt0.(id_ctrl).(ic_assump_level))) **
            incOrigR this 1 idt0.(id_orig) **
            incProtR this 1 idt0.(id_prot) **
            incQueryR this 1 idt0.(id_query) **
            incScratchR this 1 idt0.(id_scratch) **
            kernel_rawR kp 1 kd_p2 **
            R_ret **
            (Forall (imp_p0 t0_p0 c1_p0 : ptr) (imp_fin : bool) (t0_v c1_v : Z) (idt_fin : IncData),
               [| adv_eq_pass_post idt_init idt_fin /\
                  idt_fin.(id_kd).(kd_core).(kc_max_var) = N /\
                  idt_fin.(id_kd).(kd_core).(kc_unsat) = false /\
                  idt_fin.(id_kd).(kd_core).(kc_level) = 0 /\
                  idt_fin.(id_ctrl).(ic_perm_unsat) = false /\
                  idt_fin.(id_ctrl).(ic_assump_level) = 0 /\
                  idt_fin.(id_prot) = idt0.(id_prot) /\
                  (forall v : Z, elim_of_core idt_fin.(id_kd).(kd_core) v =
                                 elim_of_core idt0.(id_kd).(kd_core) v) /\
                  (imp_fin = true ->
                   InprocessingModel.equiv_cnf (F_irred_of idt0.(id_kd)) (F_irred_of idt_fin.(id_kd)) /\
                   SatModel.entails (F_irred_of idt_fin.(id_kd)) [-lit1; lit2]) |] -*
               inc_activeR this 1 F_Added C_pending CB_pending idt_fin -*
               imp_p0  |-> primR Tbool 1$m (Vbool imp_fin) -*
               t0_p0   |-> primR Tint 1$m (Vint t0_v) -*
               c1_p0   |-> primR Tint 1$m (Vint c1_v) -*
               idx1_p  |-> primR Tint 1$m (Vint 1) -*
               idx2_p  |-> primR Tint 1$m (Vint 2) -*
               lit1_p  |-> primR Tint 1$m (Vint lit1) -*
               nlit1_p |-> primR Tint 1$m (Vint nlit1) -*
               lit2_p  |-> primR Tint 1$m (Vint lit2) -*
               nlit2_p |-> primR Tint 1$m (Vint nlit2) -*
               R_ret -*
               wp_block inc_tu (Rbind c1_nm c1_p0 (Rbind t0_nm t0_p0 (Rbind imp_nm imp_p0 ρ)))
                 ss (Kdel_int c1_p0 (Kdel_int t0_p0 (Kdel_bool imp_p0 K))))
            |-- wp_block inc_tu ρ_c2 ss_b2 K_b2).
          { unfold ss_b2, K_b2.
            iIntros "(#Hm_b2 & Himp & Hc2 & Ht1 & Hvt & Ht0 & Hc1 & Hidx1 & Hidx2 & Hlit1 & Hnlit1 & Hlit2 & Hnlit2 & Hst & Hk & Hctrl_r0 & Horig0 & Hprot0 & Hqry0 & Hscr0 & Hkraw_p2 & Hrret & Hk_norm)".
            iEval (unfold kernel_rawR) in "Hkraw_p2".
            iDestruct "Hkraw_p2" as "(Hkst & Hcore_p2 & Hheur_p2 & Hdb_p2 & Hwatch_p2 & Hocc_p2 & Hext_p2)".
            iStep wp_stmt_k_backtrack_0 with "Hm_b2 Hk Hst Hkst Hcore_p2";
              [exact Hth | exact (kinv_core _ _ Hinv_p2) |];
              iIntros (c_bt2 (Hcwf_bt2 & Hmv_bt2 & Hnu_bt2 & Hlvl_bt2 & _ & Hel_bt2 & Hl0_bt2))
                "Hk Hst Hkst Hcore_bt2".
            destruct (sweep_backtrack_0_to_active F_Added C_pending CB_pending idt0 kd_p2 c_bt2
                        Hact0 Hpu0 Hnu0 Hal0 Hinv_p2 (eq_trans Hmv_p2 (eq_sym Hmv0)) Hnu_p2 Hh_p2 He_p2 Hel_p2_0 Heq_0_p2
                        Hcwf_bt2 Hmv_bt2 Hnu_bt2 Hlvl_bt2 Hel_bt2 Hl0_bt2)
              as (Hact_bt2 & Hpost_bt2 & HF_bt2 & Heq_bt2 & Hel_bt2_0).
            set (kd_bt2 := {| kd_core := c_bt2; kd_heur := kd_p2.(kd_heur); kd_db := kd_p2.(kd_db);
                              kd_watch := kd_p2.(kd_watch); kd_occ := kd_p2.(kd_occ); kd_ext := kd_p2.(kd_ext) |}) in *.
            set (idt_bt2 := idt_update_kd_sc idt0 idt0.(id_scratch) kd_bt2) in *.
            iApply wp_block_nil.
            iApply (Kdel_int_elim c2_p c2_ret);                          [exact Logic.I | iFrame "Hc2"].
            iApply (Kdel_int_elim t1_p kd_p1.(kd_core).(kc_trail_sz));   [exact Logic.I | iFrame "Ht1"].
            iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply (Kdel_int_elim vt_p vt);                              [exact Logic.I | iFrame "Hvt"].
            iApply Kseq_elim_normal.
            iApply ("Hk_norm" $! imp_p t0_p c1_p imp2_b kd0.(kd_core).(kc_trail_sz) c1_ret idt_bt2
                      with "[%] [Hst Hk Hctrl_r0 Horig0 Hprot0 Hqry0 Hscr0 Hkst Hcore_bt2 Hheur_p2 Hdb_p2 Hwatch_p2 Hocc_p2 Hext_p2] Himp Ht0 Hc1 Hidx1 Hidx2 Hlit1 Hnlit1 Hlit2 Hnlit2 Hrret").
            - refine (conj (adv_eq_pass_post_trans idt_init idt0 idt_bt2 Hpost0 Hpost_bt2)
                       (conj (eq_trans Hmv_bt2 Hmv_p2) (conj (eq_trans Hnu_bt2 Hnu_p2)
                       (conj Hlvl_bt2 (conj eq_refl (conj eq_refl (conj eq_refl (conj Hel_bt2_0 _)))))))).
              intros Himp_t; split; [exact Heq_bt2 | simpl; rewrite HF_bt2; exact (Himp2_ent Himp_t)].
            - iEval (rewrite Hpu0 Hal0) in "Hctrl_r0"; unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_bt2. }
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ imp2_b
                    (c2_p |-> primR Tint 1$m (Vint c2_ret)))
            with "Hc2";
            [intros ?; apply wp_cmp_local_const; [apply local_Rbind_eq | exact Hib_c2 | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hc2_t) "Hc2".
             iStep (wp_stmt_set_local_bool inc_tu _ imp_nm) with "Himp";
               [exact cadical_inc_tu_cpp17 | exact Hlimp_c2 |]; iIntros "Himp".
             iEval (rewrite -(f_equal Vbool Hc2_t)) in "Himp".
             iApply wp_block_nil. iApply Kseq_elim_normal.
             iApply Hafter_c2; iFrame "∗ #".
          -- iIntros (Hc2_f) "Hc2".
             iEval (rewrite -(f_equal Vbool Hc2_f)) in "Himp".
             iApply Hafter_c2; iFrame "∗ #".
  Qed.

  (** Total-correctness proof of `IncrementalKernel::sweep_round()`: *)
  Theorem wp_inc_sweep_round (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_orig)                      = idt.(id_orig) /\
          idt'.(id_query)                     = idt.(id_query) /\
          idt'.(id_prot).(ip_num_protected)   = idt.(id_prot).(ip_num_protected) /\
          idt'.(id_prot).(l_uvar)             = idt.(id_prot).(l_uvar) /\
          idt'.(id_prot).(l_frozen)           = idt.(id_prot).(l_frozen) /\
          idt'.(id_prot).(l_prot)             = idt.(id_prot).(l_prot) /\
          idt'.(id_kd).(kd_heur).(kh_conflicts)    = idt.(id_kd).(kd_heur).(kh_conflicts) /\
          idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
          (idt.(id_ctrl).(ic_perm_unsat) = true ->
           idt'.(id_ctrl).(ic_perm_unsat) = true /\ idt'.(id_kd).(kd_core).(kc_unsat) = true) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
           idt'.(id_ctrl).(ic_perm_unsat) = false /\
           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
           idt'.(id_ctrl).(ic_assump_level) = 0) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_sweep_round [this] Q.
  Proof.
    set (N  := idt.(id_kd).(kd_core).(kc_max_var)).
    set (kp := idt.(id_ctrl).(ic_kp)).
    lazymatch goal with |- _ ** (_ ** ?Qp) |-- _ => set (PostQ_sw := Qp) end.
    rewrite bi.sep_assoc.
    unfold m_inc_sweep_round.
    apply wp_method_block0; [reflexivity|].
    iIntros "(_ & (#Hmod & Hact0) & HQ)".
    (* 1. `simplify_root(); bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
    iStep wp_call_inc_simplify_root with "Hmod Hact0"; [reflexivity|].
    iIntros (idt1 (Hpost1 & _ & _ & _ & _ & _ & _ & Hku1_f)) "[Hraw1 %Hact1]".
    pose proof Hpost1 as (Hmv1 & Hkp1 & _); fold N in Hmv1; fold kp in Hkp1.
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw1" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hcr1) & Hheur & Hdb & Hwatch & Hocc & Hext))".
    iEval (rewrite Hkp1) in "Hk Hkst Hm Hku Hcr1 Hheur Hdb Hwatch Hocc Hext".
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
      iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt1.(id_kd).(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool idt1.(id_kd).(kd_core).(kc_unsat))))
      with "Hku0";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (Hku_t) "Hku0".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt1 Hact1 Hku_t) as Hact_u1.
      assert (Hpost_u1 : adv_eq_pass_post idt (idt_set_perm_unsat idt1)).
      { eapply adv_eq_pass_post_trans; [exact Hpost1|].
        unfold adv_eq_pass_post; simpl.
        refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl
               (conj (fun _ => conj eq_refl Hku_t) (fun Hb => ltac:(congruence))))))))))))))). }
      iEval (rewrite -Hkp1) in "Hk Hkst Hm Hku Hcr1 Hheur Hdb Hwatch Hocc Hext".
      unfold PostQ_sw; iApply ("HQ" $! rp (idt_set_perm_unsat idt1)
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hcr1 Hheur Hdb Hwatch Hocc Hext] Hrp").
      + exact Hpost_u1.
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u1.
    - iIntros (Hku_f) "Hku0".
      destruct (Hku1_f Hku_f) as (_ & Hpu1_f & Hlvl1_0 & Hal1_0 & _).
      pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iai_kernel _ _ _ _ Hact1))) as HN_b;
        rewrite Hmv1 in HN_b.
      assert (HN_ib  : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      (* 2. `int idx1 = 1; int idx2 = 2; int mv = k->max_var; int budget = 64; int u = 1;` *)
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (idx1_p) "Hidx1".
      iApply (wp_decl_int_const inc_tu); [unfold int_bound; lia|]; iIntros (idx2_p) "Hidx2".
      iEval (rewrite Hmv1) in "Hm".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|];
        iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
      iEval (rewrite -Hmv1) in "Hm".
      iApply (wp_decl_int_const inc_tu); [unfold int_bound; lia|]; iIntros (bud_p) "Hbud".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (u_p) "Hu".
      iEval (rewrite -Hkp1) in "Hk Hkst Hm Hku Hcr1 Hheur Hdb Hwatch Hocc Hext".
      iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt1)
        with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hcr1 Hheur Hdb Hwatch Hocc Hext]" as "Hact1".
      { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact1. }
      (* 3. Outer `while (u <= mv)` loop (`Inv_u`, fuel `S (Z.to_nat N)`) *)
      set (Inv_u := fun (rem_u : nat) =>
        (Exists (u budget : Z) (idt_u : IncData),
           [| 1 <= u <= N + 1 /\
              0 <= budget <= 64 /\
              (rem_u = 0%nat -> N < u) /\
              (N < u \/ N + 1 - u < Z.of_nat rem_u) /\
              adv_eq_pass_post idt idt_u /\
              idt_u.(id_kd).(kd_core).(kc_max_var) = N /\
              idt_u.(id_kd).(kd_core).(kc_unsat) = false /\
              idt_u.(id_kd).(kd_core).(kc_level) = 0 /\
              idt_u.(id_ctrl).(ic_perm_unsat) = false /\
              idt_u.(id_ctrl).(ic_assump_level) = 0 |] **
           denoteModule inc_tu **
           u_p    |-> primR Tint 1$m (Vint u) **
           bud_p  |-> primR Tint 1$m (Vint budget) **
           mv_p   |-> primR Tint 1$m (Vint N) **
           idx2_p |-> primR Tint 1$m (Vint 2) **
           idx1_p |-> primR Tint 1$m (Vint 1) **
           ku0_p  |-> primR Tbool 1$m (Vbool false) **
           inc_activeR this 1 F_Added C_pending CB_pending idt_u **
           PostQ_sw)%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_u (S (Z.to_nat N))
                with "[Hu Hbud Hmv_l Hidx2 Hidx1 Hku0 Hact1 HQ]").
      + (* Base `rem_u = 0`: `N < u` -> `u = N + 1`, exit outer loop *)
        unfold Inv_u.
        iDestruct 1 as (u_f bud_f idt_f (Hu_fb & Hbud_fb & Hr0_u & _ & Hpost_f & _))
          "(#Hm_f & Hu & Hbud & Hmv_l & Hidx2 & Hidx1 & Hku0 & Hact_f & HQ)".
        pose proof (Hr0_u eq_refl); replace u_f with (N + 1) in * by lia.
        iStep (wp_cmp_locals inc_tu _ Ble "u"%pstring "mv"%pstring u_p mv_p 1 1 (N + 1) N false)
          with "Hu Hmv_l";
          [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
        iIntros (ft_u Hft_u) "[Hu Hmv_l]". iSplitR; [done|].
        iApply wp_block_nil.
        iApply (Kdel_int_elim u_p (N + 1));   [exact Logic.I | iFrame "Hu"].
        iApply (Kdel_int_elim bud_p bud_f);   [exact Logic.I | iFrame "Hbud"].
        iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
        iApply (Kdel_int_elim idx2_p 2);      [exact Logic.I | iFrame "Hidx2"].
        iApply (Kdel_int_elim idx1_p 1);      [exact Logic.I | iFrame "Hidx1"].
        iApply (Kdel_bool_elim ku0_p _);  [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ_sw; iApply ("HQ" $! rp idt_f with "[%] Hact_f Hrp"); exact Hpost_f.
      + (* Step `rem_u = S rem_u'` of `while (u <= mv)` *)
        intros rem_u'. unfold Inv_u.
        iDestruct 1 as (u budget idt_u (Hu_b & Hbud_b & _ & Hfuel_u & Hpost_u & Hmv_u & Hnu_u & Hlvl_u & Hpu_u & Hal_u))
          "(#Hm_u & Hu & Hbud & Hmv_l & Hidx2 & Hidx1 & Hku0 & Hact_u & HQ)".
        assert (Hu_ib   : int_bound u)      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hbud_ib : int_bound budget) by (unfold int_bound; lia).
        iStep (wp_cmp_locals inc_tu _ Ble "u"%pstring "mv"%pstring u_p mv_p 1 1 u N (bool_decide (u <= N)))
          with "Hu Hmv_l";
          [reflexivity | reflexivity | exact Hu_ib | exact HN_ib | solve_cmp |].
        iIntros (ft_u Hft_u) "[Hu Hmv_l]".
        destruct (bool_decide (u <= N)) eqn:Hu_le.
        * apply bool_decide_eq_true in Hu_le.
          iExists true. iSplitR; [done|].
          assert (Hu_rng : 1 <= u <= N)   by lia.
          assert (Hu1_ib : int_bound (u + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          pose proof Hpost_u as (_ & Hkp_u & _ & _ & _ & _ & _ & _ & _ & Hlprot_u & _); fold kp in Hkp_u.
          iDestruct "Hact_u" as "[Hraw_u %Hact_u]".
          pose proof (iai_kernel _ _ _ _ Hact_u) as Hkinv_u.
          pose proof (kinv_core _ _ Hkinv_u) as Hcwf_u.
          pose proof (iai_prot  _ _ _ _ Hact_u) as Hpwf_u.
          unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
          iDestruct "Hraw_u" as "(Hst & (Hk & Hctrl_u) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hcr_u) & Hheur & Hdb & Hwatch & Hocc & Hext))".
          iEval (rewrite Hkp_u) in "Hk Hkst Hm Hku Hcr_u Hheur Hdb Hwatch Hocc Hext".
          iEval (rewrite Hnu_u) in "Hku".
          iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
            iIntros (kuu_p) "Hk Hst Hkst Hku Hkuu".
          iEval (rewrite -(f_equal Vbool Hnu_u)) in "Hku".
          iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (budget <= 0))
                    (bud_p |-> primR Tint 1$m (Vint budget)))
            with "Hbud";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hbud_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `budget <= 0`: `u = mv + 1;` *)
             iIntros (_) "Hbud".
             iStep (wp_stmt_set_local_var_const_inc _ "u"%pstring "mv"%pstring Badd) with "Hu Hmv_l";
               [reflexivity | reflexivity | exact HN_ib | exact int_bound_1 | exact HN1_ib | reflexivity |];
               iIntros "Hu Hmv_l".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_bool_elim kuu_p false); [exact Logic.I | iFrame "Hkuu"].
             iApply Kloop_elim_normal. iNext.
             iEval (rewrite -Hkp_u) in "Hk Hkst Hm Hku Hcr_u Hheur Hdb Hwatch Hocc Hext".
             iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
               with "[Hst Hk Hctrl_u Horig Hprot Hqry Hscr Hkst Hm Hku Hcr_u Hheur Hdb Hwatch Hocc Hext]" as "Hact_u".
             { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_u. }
             unfold Inv_u; iExists (N + 1), budget, idt_u; iFrame "∗ #"; iPureIntro.
             exact (conj ltac:(lia) (conj Hbud_b (conj (fun _ => ltac:(lia))
                      (conj (or_introl ltac:(lia)) (conj Hpost_u (conj Hmv_u (conj Hnu_u
                      (conj Hlvl_u (conj Hpu_u Hal_u))))))))).
          -- (* `budget > 0`: `else if (ku_u)` (`ku_u = false`) *)
             iIntros (Hbud_gt0) "Hbud". apply bool_decide_eq_false in Hbud_gt0.
             iStep (wp_if_seq_r_inc _ _ _ _ [] _ false
                       (kuu_p |-> primR Tbool 1$m (Vbool false)))
               with "Hkuu";
               [intros ?; apply wp_op_local_bool_only; reflexivity |].
             iSplit; [iIntros (Hbad); discriminate |].
             iIntros (_) "Hkuu".
             set (c_u := idt_u.(id_kd).(kd_core)) in *.
             set (el_u   := z_nth c_u.(l_velim) u 0).
             set (val_u  := assign_of_core c_u u).
             set (prot_u := z_nth idt_u.(id_prot).(l_prot) u 0).
             assert (Hlk_elu : c_u.(l_velim) !! Z.to_nat u = Some el_u)
               by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_u); lia).
             assert (Hib_elu : int_bound el_u).
             { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_u) Hlk_elu) as Hb;
                 cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
             assert (Hvu_valid : CdclModel.valid_lit_n c_u.(kc_max_var) u)
               by (unfold CdclModel.valid_lit_n; lia).
             pose proof (proj1 (cwf_vals_sym _ _ Hcwf_u u Hvu_valid)) as Hvu_tri; fold val_u in Hvu_tri.
             assert (Hib_vu : int_bound val_u)
               by (destruct Hvu_tri as [-> | [-> | ->]]; unfold int_bound; lia).
             assert (Hlk_pu : idt_u.(id_prot).(l_prot) !! Z.to_nat u = Some prot_u)
               by (apply lookup_lt_z_nth; pose proof (ipwf_len_prot _ _ Hpwf_u); lia).
             assert (Hib_pu : int_bound prot_u).
             { pose proof (Forall_lookup_Z _ _ _ _ (ipwf_ib_prot _ _ Hpwf_u) Hlk_pu) as Hb;
                 cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
             iDestruct "Hcr_u" as "(Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hu";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_elu |];
               iIntros (elu_p) "Hk Hst Hkst Hpve Hlve Hu Helu".
             iAssert (coreR kp 1 c_u)
               with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore".
             { unfold coreR; iFrame. }
             iStep wp_decl_k_val with "Hm_u Hk Hst Hkst Hcore Hu";
               [discriminate | reflexivity | reflexivity | exact Hcwf_u | exact Hvu_valid |];
               iIntros (valu_p) "Hk Hst Hkst Hcore Hu Hvalu".
             iEval (unfold incProtR) in "Hprot".
             iDestruct "Hprot" as "(Hnp & Hief & Heecap & Hpuv & Hpfz & Hpp & Hpt & Hpee & Hauv & Hafz & Hap & Hat & Haee)".
             iStep (wp_decl_int_arr_inc inc_tu _ "prot_u"%pstring inc_cls "prot_buf"%pstring "u"%pstring false)
               with "Hpp Hap Hu Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_pu |];
               iIntros (pu_p) "Hpp Hap Hu Hst Hpu_l".
             iEval (rewrite -Hkp_u) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
             iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_u)
               with "[Hst Hk Hctrl_u Horig Hnp Hief Heecap Hpuv Hpfz Hpp Hpt Hpee Hauv Hafz Hap Hat Haee Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_u".
             { unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR; iFrame; iPureIntro; exact Hact_u. }
             match goal with |- _ (wp_block _ ?rho_u0 (_ :: ?ss_u0) ?K_u0) =>
               set (ρ_un := rho_u0); set (ss_un := ss_u0); set (K_un := K_u0)
             end.
             assert (Hfinish_u : forall (bud_n : Z) (idt_n : IncData),
               0 <= bud_n <= 64 ->
               adv_eq_pass_post idt idt_n ->
               idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
               idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
               idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
               idt_n.(id_ctrl).(ic_perm_unsat) = false ->
               idt_n.(id_ctrl).(ic_assump_level) = 0 ->
               denoteModule inc_tu **
               pu_p   |-> primR Tint 1$m (Vint prot_u) **
               valu_p |-> primR Tint 1$m (Vint val_u) **
               elu_p  |-> primR Tint 1$m (Vint el_u) **
               kuu_p  |-> primR Tbool 1$m (Vbool false) **
               u_p    |-> primR Tint 1$m (Vint u) **
               bud_p  |-> primR Tint 1$m (Vint bud_n) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               idx2_p |-> primR Tint 1$m (Vint 2) **
               idx1_p |-> primR Tint 1$m (Vint 1) **
               ku0_p  |-> primR Tbool 1$m (Vbool false) **
               inc_activeR this 1 F_Added C_pending CB_pending idt_n **
               PostQ_sw
               |-- wp_block inc_tu ρ_un ss_un K_un).
             { unfold ρ_un, ss_un, K_un.
               intros bud_n idt_n Hbn Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n.
               iIntros "(#Hm_nx & Hpu_l & Hvalu & Helu & Hkuu & Hu & Hbud & Hmv_l & Hidx2 & Hidx1 & Hku0 & Hact_n & HQ)".
               iStep (wp_stmt_op_local_const inc_tu _ "u"%pstring Badd) with "Hu";
                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hu_ib | exact int_bound_1 | exact Hu1_ib | reflexivity |];
                 iIntros "Hu".
               iApply wp_block_nil.
               iApply (Kdel_int_elim pu_p prot_u);    [exact Logic.I | iFrame "Hpu_l"].
               iApply (Kdel_int_elim valu_p val_u);   [exact Logic.I | iFrame "Hvalu"].
               iApply (Kdel_int_elim elu_p el_u);     [exact Logic.I | iFrame "Helu"].
               iApply Kseq_elim_normal. iApply wp_block_nil.
               iApply (Kdel_bool_elim kuu_p false);   [exact Logic.I | iFrame "Hkuu"].
               iApply Kloop_elim_normal. iNext.
               unfold Inv_u; iExists (u + 1), bud_n, idt_n; iFrame "∗ #"; iPureIntro.
               exact (conj ltac:(lia) (conj Hbn (conj (fun Hr0 => ltac:(lia))
                        (conj ltac:(lia) (conj Hp_n (conj Hm_n (conj Hnu_n
                        (conj Hl_n (conj Hpu_n Hal_n))))))))). }
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el_u = 0))
                       (elu_p |-> primR Tint 1$m (Vint el_u)))
               with "Helu";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elu | exact int_bound_0 | solve_cmp] |].
             iSplit.
             2: { iIntros (_) "Helu"; iApply (Hfinish_u budget idt_u Hbud_b Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u); iFrame "∗ #". }
             iIntros (_) "Helu".
             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (val_u = 0))
                       (valu_p |-> primR Tint 1$m (Vint val_u)))
               with "Hvalu";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vu | exact int_bound_0 | solve_cmp] |].
             iSplit.
             2: { iIntros (_) "Hvalu"; iApply wp_block_nil; iApply Kseq_elim_normal;
                  iApply (Hfinish_u budget idt_u Hbud_b Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u); iFrame "∗ #". }
             iIntros (_) "Hvalu".
             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (prot_u = 0))
                       (pu_p |-> primR Tint 1$m (Vint prot_u)))
               with "Hpu_l";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_pu | exact int_bound_0 | solve_cmp] |].
             iSplit.
             2: { iIntros (_) "Hpu_l"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal;
                  iApply (Hfinish_u budget idt_u Hbud_b Hpost_u Hmv_u Hnu_u Hlvl_u Hpu_u Hal_u); iFrame "∗ #". }
             iIntros (Hpu0_b) "Hpu_l". apply bool_decide_eq_true in Hpu0_b.
             (* 4. Inner `int w = 1; while (w < u)` loop (`Inv_w`, fuel `S (Z.to_nat u)`) *)
             iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (w_p) "Hw".
             set (OutF_sw :=
               (pu_p   |-> primR Tint 1$m (Vint prot_u) **
                valu_p |-> primR Tint 1$m (Vint val_u) **
                elu_p  |-> primR Tint 1$m (Vint el_u) **
                kuu_p  |-> primR Tbool 1$m (Vbool false) **
                mv_p   |-> primR Tint 1$m (Vint N) **
                ku0_p  |-> primR Tbool 1$m (Vbool false) **
                PostQ_sw)%I).
             iAssert OutF_sw with "[Hpu_l Hvalu Helu Hkuu Hmv_l Hku0 HQ]" as "Hout_sw".
             { unfold OutF_sw; iFrame. }
             set (Inv_w := fun (rem_w : nat) =>
               (Exists (w bud_w : Z) (idt_w : IncData),
                  [| 1 <= w <= u /\
                     0 <= bud_w <= 64 /\
                     (rem_w = 0%nat -> u <= w) /\
                     (u <= w \/ u - w < Z.of_nat rem_w) /\
                     adv_eq_pass_post idt idt_w /\
                     idt_w.(id_kd).(kd_core).(kc_max_var) = N /\
                     idt_w.(id_kd).(kd_core).(kc_unsat) = false /\
                     idt_w.(id_kd).(kd_core).(kc_level) = 0 /\
                     idt_w.(id_ctrl).(ic_perm_unsat) = false /\
                     idt_w.(id_ctrl).(ic_assump_level) = 0 /\
                     idt_w.(id_prot).(l_prot) = idt.(id_prot).(l_prot) |] **
                  denoteModule inc_tu **
                  w_p    |-> primR Tint 1$m (Vint w) **
                  u_p    |-> primR Tint 1$m (Vint u) **
                  bud_p  |-> primR Tint 1$m (Vint bud_w) **
                  idx2_p |-> primR Tint 1$m (Vint 2) **
                  idx1_p |-> primR Tint 1$m (Vint 1) **
                  inc_activeR this 1 F_Added C_pending CB_pending idt_w **
                  OutF_sw)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_w (S (Z.to_nat u))
                       with "[Hw Hu Hbud Hidx2 Hidx1 Hact_u Hout_sw]").
             ++ (* Base `rem_w = 0`: `w = u`, exit inner loop *)
                unfold Inv_w, OutF_sw.
                iDestruct 1 as (w_f bud_f idt_wf (Hw_fb & Hbud_fb & Hr0_w & _ & Hp_wf & Hm_wf & Hnu_wf & Hl_wf & Hpu_wf & Hal_wf & _))
                  "(#Hm_w & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_wf & Hpu_l & Hvalu & Helu & Hkuu & Hmv_l & Hku0 & HQ)".
                pose proof (Hr0_w eq_refl); replace w_f with u in * by lia.
                iStep (wp_cmp_locals inc_tu _ Blt "w"%pstring "u"%pstring w_p u_p 1 1 u u false)
                  with "Hw Hu";
                  [reflexivity | reflexivity | exact Hu_ib | exact Hu_ib | solve_cmp |].
                iIntros (ft_w Hft_w) "[Hw Hu]". iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim w_p u); [exact Logic.I | iFrame "Hw"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal.
                iApply (Hfinish_u bud_f idt_wf Hbud_fb Hp_wf Hm_wf Hnu_wf Hl_wf Hpu_wf Hal_wf); iFrame "∗ #".
             ++ (* Step `rem_w = S rem_w'` of `while (w < u)` *)
                intros rem_w'. unfold Inv_w.
                iDestruct 1 as (w bud_w idt_w (Hw_b & Hbw_b & _ & Hfuel_w & Hp_w & Hm_w & Hnu_w & Hl_w & Hpu_w & Hal_w & Hlp_w))
                  "(#Hm_w & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_w & Hout_sw)".
                assert (Hw_ib   : int_bound w)     by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hbw_ib  : int_bound bud_w) by (unfold int_bound; lia).
                iStep (wp_cmp_locals inc_tu _ Blt "w"%pstring "u"%pstring w_p u_p 1 1 w u (bool_decide (w < u)))
                  with "Hw Hu";
                  [reflexivity | reflexivity | exact Hw_ib | exact Hu_ib | solve_cmp |].
                iIntros (ft_w Hft_w) "[Hw Hu]".
                destruct (bool_decide (w < u)) eqn:Hw_lt.
                ** apply bool_decide_eq_true in Hw_lt.
                   iExists true. iSplitR; [done|].
                   assert (Hw_rng : 1 <= w < u)        by lia.
                   assert (Hw1_ib : int_bound (w + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   pose proof Hp_w as (_ & Hkp_w & _); fold kp in Hkp_w.
                   iDestruct "Hact_w" as "[Hraw_w %Hact_w]".
                   pose proof (iai_kernel _ _ _ _ Hact_w) as Hkinv_w.
                   pose proof (kinv_core _ _ Hkinv_w) as Hcwf_w.
                   set (c_w := idt_w.(id_kd).(kd_core)) in *.
                   set (cur_el_u  := z_nth c_w.(l_velim) u 0).
                   set (cur_val_u := assign_of_core c_w u).
                   assert (Hlk_celu : c_w.(l_velim) !! Z.to_nat u = Some cur_el_u)
                     by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_w); lia).
                   assert (Hib_celu : int_bound cur_el_u).
                   { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_w) Hlk_celu) as Hb;
                       cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                   assert (Hvu_w : CdclModel.valid_lit_n c_w.(kc_max_var) u)
                     by (unfold CdclModel.valid_lit_n; lia).
                   pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w u Hvu_w)) as Hcvu_tri; fold cur_val_u in Hcvu_tri.
                   assert (Hib_cvu : int_bound cur_val_u)
                     by (destruct Hcvu_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                   unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
                   iDestruct "Hraw_w" as "(Hst & (Hk & Hctrl_w) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                   iEval (try rewrite Hkp_w) in "Hk Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur Hdb Hwatch Hocc Hext".
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hu";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_celu |];
                     iIntros (celu_p) "Hk Hst Hkst Hpve Hlve Hu Hcelu".
                   iAssert (coreR kp 1 c_w)
                     with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore".
                   { unfold coreR; iFrame. }
                   iStep wp_decl_k_val with "Hm_w Hk Hst Hkst Hcore Hu";
                     [discriminate | reflexivity | reflexivity | exact Hcwf_w | exact Hvu_w |];
                     iIntros (cvalu_p) "Hk Hst Hkst Hcore Hu Hcvalu".
                   iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (bud_w <= 0))
                             (bud_p |-> primR Tint 1$m (Vint bud_w)))
                     with "Hbud";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hbw_ib | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (_) "Hbud".
                       iStep (wp_stmt_set_local_var inc_tu _ "w"%pstring "u"%pstring) with "Hw Hu";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hw Hu".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim cvalu_p cur_val_u); [exact Logic.I | iFrame "Hcvalu"].
                       iApply (Kdel_int_elim celu_p cur_el_u);   [exact Logic.I | iFrame "Hcelu"].
                       iApply Kloop_elim_normal. iNext.
                       iEval (rewrite -Hkp_w) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                       iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_w)
                         with "[Hst Hk Hctrl_w Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_w".
                       { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_w. }
                       unfold Inv_w; iExists u, bud_w, idt_w; iFrame "∗ #"; iPureIntro.
                       exact (conj ltac:(lia) (conj Hbw_b (conj (fun _ => ltac:(lia))
                                (conj (or_introl ltac:(lia)) (conj Hp_w (conj Hm_w (conj Hnu_w
                                (conj Hl_w (conj Hpu_w (conj Hal_w Hlp_w)))))))))).
                   --- iIntros (Hbw_gt0) "Hbud". apply bool_decide_eq_false in Hbw_gt0.
                       iStep (wp_if_r_inc _ _ _ _ _ (bool_decide (cur_el_u <> 0))
                                 (celu_p |-> primR Tint 1$m (Vint cur_el_u)))
                         with "Hcelu";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_celu | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (_) "Hcelu". iApply wp_seq.
                           iStep (wp_stmt_set_local_var inc_tu _ "w"%pstring "u"%pstring) with "Hw Hu";
                             [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hw Hu".
                           iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_int_elim cvalu_p cur_val_u); [exact Logic.I | iFrame "Hcvalu"].
                           iApply (Kdel_int_elim celu_p cur_el_u);   [exact Logic.I | iFrame "Hcelu"].
                           iApply Kloop_elim_normal. iNext.
                           iEval (rewrite -Hkp_w) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                           iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_w)
                             with "[Hst Hk Hctrl_w Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_w".
                           { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_w. }
                           unfold Inv_w; iExists u, bud_w, idt_w; iFrame "∗ #"; iPureIntro.
                           exact (conj ltac:(lia) (conj Hbw_b (conj (fun _ => ltac:(lia))
                                    (conj (or_introl ltac:(lia)) (conj Hp_w (conj Hm_w (conj Hnu_w
                                    (conj Hl_w (conj Hpu_w (conj Hal_w Hlp_w)))))))))).
                       +++ iIntros (Hcelu_0) "Hcelu". apply bool_decide_eq_false in Hcelu_0.
                           assert (Hcelu_eq : cur_el_u = 0) by lia.
                           iStep (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (cur_val_u <> 0))
                                     (cvalu_p |-> primR Tint 1$m (Vint cur_val_u)))
                             with "Hcvalu";
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cvu | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           *** iIntros (_) "Hcvalu".
                               iStep (wp_stmt_set_local_var inc_tu _ "w"%pstring "u"%pstring) with "Hw Hu";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hw Hu".
                               iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim cvalu_p cur_val_u); [exact Logic.I | iFrame "Hcvalu"].
                               iApply (Kdel_int_elim celu_p cur_el_u);   [exact Logic.I | iFrame "Hcelu"].
                               iApply Kloop_elim_normal. iNext.
                               iEval (rewrite -Hkp_w) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                               iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_w)
                                 with "[Hst Hk Hctrl_w Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_w".
                               { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_w. }
                               unfold Inv_w; iExists u, bud_w, idt_w; iFrame "∗ #"; iPureIntro.
                               exact (conj ltac:(lia) (conj Hbw_b (conj (fun _ => ltac:(lia))
                                        (conj (or_introl ltac:(lia)) (conj Hp_w (conj Hm_w (conj Hnu_w
                                        (conj Hl_w (conj Hpu_w (conj Hal_w Hlp_w)))))))))).
                           *** (* Active pair `(u, w)`: inspect `el_w`, `val_w` *)
                               iIntros (Hcvu_0) "Hcvalu". apply bool_decide_eq_false in Hcvu_0.
                               assert (Hcvu_eq : cur_val_u = 0) by lia.
                               set (el_w  := z_nth c_w.(l_velim) w 0).
                               set (val_w := assign_of_core c_w w).
                               assert (Hlk_elw : c_w.(l_velim) !! Z.to_nat w = Some el_w)
                                 by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_w); lia).
                               assert (Hib_elw : int_bound el_w).
                               { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_w) Hlk_elw) as Hb;
                                   cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                               assert (Hvw_w : CdclModel.valid_lit_n c_w.(kc_max_var) w)
                                 by (unfold CdclModel.valid_lit_n; lia).
                               pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w w Hvw_w)) as Hvw_tri; fold val_w in Hvw_tri.
                               assert (Hib_vw : int_bound val_w)
                                 by (destruct Hvw_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                               iEval (unfold coreR) in "Hcore".
                               iDestruct "Hcore" as "(Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct)".
                               iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hw";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_elw |];
                                 iIntros (elw_p) "Hk Hst Hkst Hpve Hlve Hw Helw".
                               iAssert (coreR kp 1 c_w)
                                 with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore".
                               { unfold coreR; iFrame. }
                               iStep wp_decl_k_val with "Hm_w Hk Hst Hkst Hcore Hw";
                                 [discriminate | reflexivity | reflexivity | exact Hcwf_w | exact Hvw_w |];
                                 iIntros (valw_p) "Hk Hst Hkst Hcore Hw Hvalw".
                               iEval (rewrite -Hkp_w) in "Hk Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                               iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_w)
                                 with "[Hst Hk Hctrl_w Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_w".
                               { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_w. }
                               match goal with |- _ (wp_block _ ?rho_w0 (_ :: ?ss_w0) ?K_w0) =>
                                 set (ρ_wn := rho_w0); set (ss_wn := ss_w0); set (K_wn := K_w0)
                               end.
                               assert (Hfinish_w : forall (bud_n : Z) (idt_n : IncData),
                                 0 <= bud_n <= 64 ->
                                 adv_eq_pass_post idt idt_n ->
                                 idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
                                 idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
                                 idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
                                 idt_n.(id_ctrl).(ic_perm_unsat) = false ->
                                 idt_n.(id_ctrl).(ic_assump_level) = 0 ->
                                 idt_n.(id_prot).(l_prot) = idt.(id_prot).(l_prot) ->
                                 denoteModule inc_tu **
                                 valw_p  |-> primR Tint 1$m (Vint val_w) **
                                 elw_p   |-> primR Tint 1$m (Vint el_w) **
                                 cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                 celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                 w_p     |-> primR Tint 1$m (Vint w) **
                                 u_p     |-> primR Tint 1$m (Vint u) **
                                 bud_p   |-> primR Tint 1$m (Vint bud_n) **
                                 idx2_p  |-> primR Tint 1$m (Vint 2) **
                                 idx1_p  |-> primR Tint 1$m (Vint 1) **
                                 inc_activeR this 1 F_Added C_pending CB_pending idt_n **
                                 OutF_sw
                                 |-- wp_block inc_tu ρ_wn ss_wn K_wn).
                               { unfold ρ_wn, ss_wn, K_wn.
                                 intros bud_n idt_n Hbn Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n.
                                 iIntros "(#Hm_wn & Hvalw & Helw & Hcvalu & Hcelu & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_n & Hout_sw)".
                                 iStep (wp_stmt_op_local_const inc_tu _ "w"%pstring Badd) with "Hw";
                                   [exact cadical_inc_tu_cpp17 | reflexivity | exact Hw_ib | exact int_bound_1 | exact Hw1_ib | reflexivity |];
                                   iIntros "Hw".
                                 iApply wp_block_nil.
                                 iApply (Kdel_int_elim valw_p val_w);      [exact Logic.I | iFrame "Hvalw"].
                                 iApply (Kdel_int_elim elw_p el_w);        [exact Logic.I | iFrame "Helw"].
                                 iApply Kseq_elim_normal. iApply wp_block_nil.
                                 iApply (Kdel_int_elim cvalu_p cur_val_u); [exact Logic.I | iFrame "Hcvalu"].
                                 iApply (Kdel_int_elim celu_p cur_el_u);   [exact Logic.I | iFrame "Hcelu"].
                                 iApply Kloop_elim_normal. iNext.
                                 unfold Inv_w; iExists (w + 1), bud_n, idt_n; iFrame "∗ #"; iPureIntro.
                                 exact (conj ltac:(lia) (conj Hbn (conj (fun Hr0 => ltac:(lia))
                                          (conj ltac:(lia) (conj Hp_n (conj Hm_n (conj Hnu_n
                                          (conj Hl_n (conj Hpu_n (conj Hal_n Hlp_n)))))))))). }
                               iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el_w = 0))
                                         (elw_p |-> primR Tint 1$m (Vint el_w)))
                                 with "Helw";
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elw | exact int_bound_0 | solve_cmp] |].
                               iSplit.
                               2: { iIntros (_) "Helw"; iApply (Hfinish_w bud_w idt_w Hbw_b Hp_w Hm_w Hnu_w Hl_w Hpu_w Hal_w Hlp_w); iFrame "∗ #". }
                               iIntros (Helw_0) "Helw". apply bool_decide_eq_true in Helw_0.
                               iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (val_w = 0))
                                         (valw_p |-> primR Tint 1$m (Vint val_w)))
                                 with "Hvalw";
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vw | exact int_bound_0 | solve_cmp] |].
                               iSplit.
                               2: { iIntros (_) "Hvalw"; iApply wp_block_nil; iApply Kseq_elim_normal;
                                    iApply (Hfinish_w bud_w idt_w Hbw_b Hp_w Hm_w Hnu_w Hl_w Hpu_w Hal_w Hlp_w); iFrame "∗ #". }
                               iIntros (Hvw_0) "Hvalw". apply bool_decide_eq_true in Hvw_0.
                               (* Setup `ph_u, ph_w, targ, neg_targ, neg_u, budget = budget - 1` *)
                               assert (Hel_u_f : elim_of_core c_w u = false).
                               { unfold elim_of_core; rewrite Hm_w.
                                 replace ((1 <=? u) && (u <=? N)) with true by lia.
                                 fold cur_el_u; rewrite Hcelu_eq; reflexivity. }
                               assert (Hel_w_f : elim_of_core c_w w = false).
                               { unfold elim_of_core; rewrite Hm_w.
                                 replace ((1 <=? w) && (w <=? N)) with true by lia.
                                 fold el_w; rewrite Helw_0; reflexivity. }
                               set (ph_u := z_nth c_w.(l_vphase) u 1).
                               set (ph_w := z_nth c_w.(l_vphase) w 1).
                               assert (Hlk_phu : c_w.(l_vphase) !! Z.to_nat u = Some ph_u)
                                 by (apply lookup_lt_z_nth; pose proof (cwf_len_vphase _ _ Hcwf_w); lia).
                               assert (Hlk_phw : c_w.(l_vphase) !! Z.to_nat w = Some ph_w)
                                 by (apply lookup_lt_z_nth; pose proof (cwf_len_vphase _ _ Hcwf_w); lia).
                               assert (Hib_phu : int_bound ph_u).
                               { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vphase _ _ Hcwf_w) Hlk_phu) as Hb;
                                   cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                               assert (Hib_phw : int_bound ph_w).
                               { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vphase _ _ Hcwf_w) Hlk_phw) as Hb;
                                   cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                               set (targ := if bool_decide (ph_u <> ph_w) then -w else w).
                               assert (Hvtarg : CdclModel.valid_lit_n N targ)
                                 by (unfold targ; destruct (bool_decide _); unfold CdclModel.valid_lit_n; lia).
                               assert (Htarg_var : SatModel.lit_var targ = w)
                                 by (unfold targ, SatModel.lit_var; destruct (bool_decide _); lia).
                               assert (Ha_targ_0 : assign_of_core c_w targ = 0).
                               { unfold targ; destruct (bool_decide _); [|exact Hvw_0].
                                 destruct (cwf_vals_sym _ _ Hcwf_w w Hvw_w) as [_ Hsyw]; unfold val_w in Hvw_0; lia. }
                               assert (Hib_nw   : int_bound (-w))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                               assert (Hib_nu   : int_bound (-u))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                               assert (Hib_targ : int_bound targ)    by (unfold targ; destruct (bool_decide _); assumption).
                               assert (Hib_ntrg : int_bound (-targ)) by (unfold targ, int_bound, MAX_KERNEL_VARS in *; destruct (bool_decide _); lia).
                               assert (Hbw1_ib  : int_bound (bud_w - 1)) by (unfold int_bound; lia).
                               iDestruct "Hact_w" as "[Hraw_w _]".
                               unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
                               iDestruct "Hraw_w" as "(Hst & (Hk & Hctrl_w) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                               iEval (try rewrite Hkp_w) in "Hk Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur Hdb Hwatch Hocc Hext".
                               iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpvph Hlvph Hu";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_phu |];
                                 iIntros (phu_p) "Hk Hst Hkst Hpvph Hlvph Hu Hphu".
                               iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpvph Hlvph Hw";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_phw |];
                                 iIntros (phw_p) "Hk Hst Hkst Hpvph Hlvph Hw Hphw".
                               iEval (try rewrite -Hkp_w) in "Hk Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur Hdb Hwatch Hocc Hext".
                               iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_w)
                                 with "[Hst Hk Hctrl_w Horig Hprot Hqry Hscr Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur Hdb Hwatch Hocc Hext]" as "Hact_w".
                               { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_w. }
                               iStep wp_decl_int_var with "Hw"; [discriminate | reflexivity |];
                                 iIntros (targ_p) "Hw Htarg".
                               match goal with |- _ (wp_block _ ?rho_tg (_ :: ?ss_tg) ?K_tg) =>
                                 set (ρ_m0 := rho_tg); set (ss_m0 := ss_tg); set (K_m0 := K_tg)
                               end.
                               assert (Hafter_targ :
                                 denoteModule inc_tu **
                                 targ_p  |-> primR Tint 1$m (Vint targ) **
                                 phw_p   |-> primR Tint 1$m (Vint ph_w) **
                                 phu_p   |-> primR Tint 1$m (Vint ph_u) **
                                 valw_p  |-> primR Tint 1$m (Vint val_w) **
                                 elw_p   |-> primR Tint 1$m (Vint el_w) **
                                 cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                 celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                 w_p     |-> primR Tint 1$m (Vint w) **
                                 u_p     |-> primR Tint 1$m (Vint u) **
                                 bud_p   |-> primR Tint 1$m (Vint bud_w) **
                                 idx2_p  |-> primR Tint 1$m (Vint 2) **
                                 idx1_p  |-> primR Tint 1$m (Vint 1) **
                                 inc_activeR this 1 F_Added C_pending CB_pending idt_w **
                                 OutF_sw
                                 |-- wp_block inc_tu ρ_m0 ss_m0 K_m0).
                               { unfold ρ_m0, ss_m0, K_m0.
                                 iIntros "(#Hm_tg & Htarg & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_w & Hout_sw)".
                                 iStep wp_decl_int_neg_var with "Htarg";
                                   [discriminate | reflexivity | exact Hib_targ | exact Hib_ntrg |];
                                   iIntros (ntarg_p) "Htarg Hntarg".
                                 iStep wp_decl_int_neg_var with "Hu";
                                   [discriminate | reflexivity | exact Hu_ib | exact Hib_nu |];
                                   iIntros (negu_p) "Hu Hnegu".
                                 iStep (wp_stmt_op_local_const inc_tu _ "budget"%pstring Bsub) with "Hbud";
                                   [exact cadical_inc_tu_cpp17 | reflexivity | exact Hbw_ib | exact int_bound_1 | exact Hbw1_ib | reflexivity |];
                                   iIntros "Hbud".
                                 (* 5. Miter 1 (`u, neg_u, targ, neg_targ`) *)
                                 set (R_m1 :=
                                   (bud_p   |-> primR Tint 1$m (Vint (bud_w - 1)) **
                                    w_p     |-> primR Tint 1$m (Vint w) **
                                    phw_p   |-> primR Tint 1$m (Vint ph_w) **
                                    phu_p   |-> primR Tint 1$m (Vint ph_u) **
                                    valw_p  |-> primR Tint 1$m (Vint val_w) **
                                    elw_p   |-> primR Tint 1$m (Vint el_w) **
                                    cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                    celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                    OutF_sw)%I).
                                 iAssert R_m1
                                   with "[Hbud Hw Hphw Hphu Hvalw Helw Hcvalu Hcelu Hout_sw]" as "Hrm1".
                                 { unfold R_m1; iFrame. }
                                 lazymatch goal with |- _ (wp_block inc_tu ?rho _ _) => set (ρ_m1 := rho) end.
                                 iApply (wp_sweep_miter_step ρ_m1
                                           "imp1"%pstring "t0"%pstring "c1"%pstring "ku_m1"%pstring "vt"%pstring "t1"%pstring "c2"%pstring
                                           "u"%pstring "neg_u"%pstring "targ"%pstring "neg_targ"%pstring
                                           _ _ this idx1_p idx2_p u_p negu_p targ_p ntarg_p
                                           F_Added C_pending CB_pending idt idt_w N u (-u) targ (-targ) R_m1
                                           ltac:(reflexivity) ltac:(reflexivity)
                                           ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                                           ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate)
                                           ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                           Hp_w Hm_w Hnu_w Hl_w Hpu_w Hal_w
                                           (ltac:(unfold CdclModel.valid_lit_n; lia)) eq_refl Hvtarg eq_refl
                                           (ltac:(rewrite Htarg_var; unfold SatModel.lit_var; lia))
                                           (ltac:(unfold SatModel.lit_var; replace (Z.abs u) with u by lia; exact Hel_u_f))
                                           (ltac:(rewrite Htarg_var; exact Hel_w_f))
                                           Hcvu_eq Ha_targ_0
                                           with "[$Hm_tg $Hact_w $Hidx1 $Hidx2 $Hu $Hnegu $Htarg $Hntarg $Hrm1]").
                                 iSplit.
                                 - (* Early `return;` inside Miter 1 *)
                                   unfold R_m1, OutF_sw.
                                   iIntros (idt_ret Hp_ret) "Hact_r Hidx1 Hidx2 Hu Hnegu Htarg Hntarg (Hbud & Hw & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hpu_l & Hvalu & Helu & Hkuu & Hmv_l & Hku0 & HQ)".
                                   iApply (Kdel_int_elim negu_p (-u));          [exact Logic.I | iFrame "Hnegu"].
                                   iApply (Kdel_int_elim ntarg_p (-targ));      [exact Logic.I | iFrame "Hntarg"].
                                   iApply (Kdel_int_elim targ_p targ);          [exact Logic.I | iFrame "Htarg"].
                                   iApply (Kdel_int_elim phw_p ph_w);           [exact Logic.I | iFrame "Hphw"].
                                   iApply (Kdel_int_elim phu_p ph_u);           [exact Logic.I | iFrame "Hphu"].
                                   iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                   iApply (Kdel_int_elim valw_p val_w);         [exact Logic.I | iFrame "Hvalw"].
                                   iApply (Kdel_int_elim elw_p el_w);           [exact Logic.I | iFrame "Helw"].
                                   iApply Kseq_elim_ret_void.
                                   iApply (Kdel_int_elim cvalu_p cur_val_u);    [exact Logic.I | iFrame "Hcvalu"].
                                   iApply (Kdel_int_elim celu_p cur_el_u);      [exact Logic.I | iFrame "Hcelu"].
                                   iApply Kloop_elim_ret_void.
                                   iApply (Kdel_int_elim w_p w);                [exact Logic.I | iFrame "Hw"].
                                   iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                   iApply (Kdel_int_elim pu_p prot_u);          [exact Logic.I | iFrame "Hpu_l"].
                                   iApply (Kdel_int_elim valu_p val_u);         [exact Logic.I | iFrame "Hvalu"].
                                   iApply (Kdel_int_elim elu_p el_u);           [exact Logic.I | iFrame "Helu"].
                                   iApply Kseq_elim_ret_void.
                                   iApply (Kdel_bool_elim kuu_p false);         [exact Logic.I | iFrame "Hkuu"].
                                   iApply Kloop_elim_ret_void.
                                   iApply (Kdel_int_elim u_p u);                [exact Logic.I | iFrame "Hu"].
                                   iApply (Kdel_int_elim bud_p (bud_w - 1));    [exact Logic.I | iFrame "Hbud"].
                                   iApply (Kdel_int_elim mv_p N);               [exact Logic.I | iFrame "Hmv_l"].
                                   iApply (Kdel_int_elim idx2_p 2);             [exact Logic.I | iFrame "Hidx2"].
                                   iApply (Kdel_int_elim idx1_p 1);             [exact Logic.I | iFrame "Hidx1"].
                                   iApply (Kdel_bool_elim ku0_p _);         [exact Logic.I | iFrame "Hku0"].
                                   iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                                   unfold PostQ_sw; iApply ("HQ" $! rp idt_ret with "[%] Hact_r Hrp"); exact Hp_ret.
                                 - (* Normal continuation after Miter 1 (`if (imp1) { ... }`) *)
                                   iIntros (imp1_p t0_p c1_p imp1_v t0_v c1_v idt_m1
                                             (Hp_m1 & Hm_m1 & Hnu_m1 & Hl_m1 & Hpu_m1 & Hal_m1 & Hpr_m1 & Hel_m1 & Himp1_spec))
                                     "Hact_m1 Himp1 Ht0 Hc1 Hidx1 Hidx2 Hu Hnegu Htarg Hntarg Hrm1".
                                   unfold R_m1.
                                   iDestruct "Hrm1" as "(Hbud & Hw & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hout_sw)".
                                   assert (Hlp_m1 : idt_m1.(id_prot).(l_prot) = idt.(id_prot).(l_prot))
                                     by (rewrite Hpr_m1; exact Hlp_w).
                                   match goal with |- _ (wp_block _ ?rho_i1 ?ss_i1 ?K_i1) =>
                                     set (ρ_im1 := rho_i1); set (K_im1 := K_i1)
                                   end.
                                   assert (Hfinish_m1 : forall idt_n : IncData,
                                     adv_eq_pass_post idt idt_n ->
                                     idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
                                     idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
                                     idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
                                     idt_n.(id_ctrl).(ic_perm_unsat) = false ->
                                     idt_n.(id_ctrl).(ic_assump_level) = 0 ->
                                     idt_n.(id_prot).(l_prot) = idt.(id_prot).(l_prot) ->
                                     denoteModule inc_tu **
                                     c1_p    |-> primR Tint 1$m (Vint c1_v) **
                                     t0_p    |-> primR Tint 1$m (Vint t0_v) **
                                     imp1_p  |-> primR Tbool 1$m (Vbool imp1_v) **
                                     negu_p  |-> primR Tint 1$m (Vint (-u)) **
                                     ntarg_p |-> primR Tint 1$m (Vint (-targ)) **
                                     targ_p  |-> primR Tint 1$m (Vint targ) **
                                     phw_p   |-> primR Tint 1$m (Vint ph_w) **
                                     phu_p   |-> primR Tint 1$m (Vint ph_u) **
                                     valw_p  |-> primR Tint 1$m (Vint val_w) **
                                     elw_p   |-> primR Tint 1$m (Vint el_w) **
                                     cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                     celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                     w_p     |-> primR Tint 1$m (Vint w) **
                                     u_p     |-> primR Tint 1$m (Vint u) **
                                     bud_p   |-> primR Tint 1$m (Vint (bud_w - 1)) **
                                     idx2_p  |-> primR Tint 1$m (Vint 2) **
                                     idx1_p  |-> primR Tint 1$m (Vint 1) **
                                     inc_activeR this 1 F_Added C_pending CB_pending idt_n **
                                     OutF_sw
                                     |-- wp_block inc_tu ρ_im1 [] K_im1).
                                   { unfold ρ_im1, K_im1.
                                     intros idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n.
                                     iIntros "(#Hm_f1 & Hc1 & Ht0 & Himp1 & Hnegu & Hntarg & Htarg & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_n & Hout_sw)".
                                     iApply wp_block_nil.
                                     iApply (Kdel_int_elim c1_p c1_v);            [exact Logic.I | iFrame "Hc1"].
                                     iApply (Kdel_int_elim t0_p t0_v);            [exact Logic.I | iFrame "Ht0"].
                                     iApply (Kdel_bool_elim imp1_p imp1_v);       [exact Logic.I | iFrame "Himp1"].
                                     iApply (Kdel_int_elim negu_p (-u));          [exact Logic.I | iFrame "Hnegu"].
                                     iApply (Kdel_int_elim ntarg_p (-targ));      [exact Logic.I | iFrame "Hntarg"].
                                     iApply (Kdel_int_elim targ_p targ);          [exact Logic.I | iFrame "Htarg"].
                                     iApply (Kdel_int_elim phw_p ph_w);           [exact Logic.I | iFrame "Hphw"].
                                     iApply (Kdel_int_elim phu_p ph_u);           [exact Logic.I | iFrame "Hphu"].
                                     iApply Kseq_elim_normal. iApply wp_block_nil.
                                     iApply Kseq_elim_normal.
                                     iApply (Hfinish_w (bud_w - 1) idt_n ltac:(lia) Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n);
                                       iFrame "∗ #". }
                                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ imp1_v
                                             (imp1_p |-> primR Tbool 1$m (Vbool imp1_v)))
                                     with "Himp1";
                                     [intros ?; apply wp_op_local_bool_only; reflexivity |].
                                   iSplit.
                                   2: { iIntros (_) "Himp1";
                                        iApply (Hfinish_m1 idt_m1 Hp_m1 Hm_m1 Hnu_m1 Hl_m1 Hpu_m1 Hal_m1 Hlp_m1);
                                        iFrame "∗ #". }
                                   iIntros (Himp1_t) "Himp1".
                                   destruct (Himp1_spec Himp1_t) as [_ Hent_bin1].
                                   pose proof Hp_m1 as (_ & Hkp_m1 & _); fold kp in Hkp_m1.
                                   iDestruct "Hact_m1" as "[Hraw_m1 %Hact_m1]".
                                   pose proof (iai_kernel _ _ _ _ Hact_m1) as Hkinv_m1.
                                   pose proof (kinv_core _ _ Hkinv_m1) as Hcwf_m1.
                                   set (c_m1 := idt_m1.(id_kd).(kd_core)) in *.
                                   set (vu_a := assign_of_core c_m1 u).
                                   set (vt_a := assign_of_core c_m1 targ).
                                   assert (Hvu_m1 : CdclModel.valid_lit_n c_m1.(kc_max_var) u)
                                     by (rewrite Hm_m1; unfold CdclModel.valid_lit_n; lia).
                                   assert (Hvt_m1 : CdclModel.valid_lit_n c_m1.(kc_max_var) targ)
                                     by (rewrite Hm_m1; exact Hvtarg).
                                   pose proof (proj1 (cwf_vals_sym _ _ Hcwf_m1 u Hvu_m1)) as Hvua_tri; fold vu_a in Hvua_tri.
                                   pose proof (proj1 (cwf_vals_sym _ _ Hcwf_m1 targ Hvt_m1)) as Hvta_tri; fold vt_a in Hvta_tri.
                                   assert (Hib_vua : int_bound vu_a) by (destruct Hvua_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                   assert (Hib_vta : int_bound vt_a) by (destruct Hvta_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                   unfold inc_rawR, incCtrlR, kernel_rawR.
                                   iDestruct "Hraw_m1" as "(Hst & (Hk & Hctrl_m1) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore_m1 & Hheur_m1 & Hdb_m1 & Hwatch_m1 & Hocc_m1 & Hext_m1))".
                                   iEval (rewrite Hkp_m1) in "Hk Hkst Hcore_m1 Hheur_m1 Hdb_m1 Hwatch_m1 Hocc_m1 Hext_m1".
                                   iStep wp_decl_k_val with "Hm_tg Hk Hst Hkst Hcore_m1 Hu";
                                     [discriminate | reflexivity | reflexivity | exact Hcwf_m1 | exact Hvu_m1 |];
                                     iIntros (vua_p) "Hk Hst Hkst Hcore_m1 Hu Hvua".
                                   iStep wp_decl_k_val with "Hm_tg Hk Hst Hkst Hcore_m1 Htarg";
                                     [discriminate | reflexivity | reflexivity | exact Hcwf_m1 | exact Hvt_m1 |];
                                     iIntros (vta_p) "Hk Hst Hkst Hcore_m1 Htarg Hvta".
                                   iEval (rewrite -Hkp_m1) in "Hk Hkst Hcore_m1 Hheur_m1 Hdb_m1 Hwatch_m1 Hocc_m1 Hext_m1".
                                   iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_m1)
                                     with "[Hst Hk Hctrl_m1 Horig Hprot Hqry Hscr Hkst Hcore_m1 Hheur_m1 Hdb_m1 Hwatch_m1 Hocc_m1 Hext_m1]" as "Hact_m1".
                                   { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_m1. }
                                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vu_a = 0))
                                             (vua_p |-> primR Tint 1$m (Vint vu_a)))
                                     with "Hvua";
                                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vua | exact int_bound_0 | solve_cmp] |].
                                   iSplit.
                                   2: { iIntros (_) "Hvua".
                                        iApply wp_block_nil.
                                        iApply (Kdel_int_elim vta_p vt_a); [exact Logic.I | iFrame "Hvta"].
                                        iApply (Kdel_int_elim vua_p vu_a); [exact Logic.I | iFrame "Hvua"].
                                        iApply Kseq_elim_normal.
                                        iApply (Hfinish_m1 idt_m1 Hp_m1 Hm_m1 Hnu_m1 Hl_m1 Hpu_m1 Hal_m1 Hlp_m1);
                                        iFrame "∗ #". }
                                   iIntros (Hvua_0) "Hvua". apply bool_decide_eq_true in Hvua_0.
                                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vt_a = 0))
                                             (vta_p |-> primR Tint 1$m (Vint vt_a)))
                                     with "Hvta";
                                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vta | exact int_bound_0 | solve_cmp] |].
                                   iSplit.
                                   2: { iIntros (_) "Hvta".
                                        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                        iApply (Kdel_int_elim vta_p vt_a); [exact Logic.I | iFrame "Hvta"].
                                        iApply (Kdel_int_elim vua_p vu_a); [exact Logic.I | iFrame "Hvua"].
                                        iApply Kseq_elim_normal.
                                        iApply (Hfinish_m1 idt_m1 Hp_m1 Hm_m1 Hnu_m1 Hl_m1 Hpu_m1 Hal_m1 Hlp_m1);
                                        iFrame "∗ #". }
                                   iIntros (Hvta_0) "Hvta". apply bool_decide_eq_true in Hvta_0.
                                   (* 6. Miter 2 (`neg_u, u, neg_targ, targ`) *)
                                   assert (Ha_negu_0 : assign_of_core c_m1 (-u) = 0).
                                   { destruct (cwf_vals_sym _ _ Hcwf_m1 u Hvu_m1) as [_ Hsyu]; unfold vu_a in Hvua_0; lia. }
                                   assert (Ha_ntarg_0 : assign_of_core c_m1 (-targ) = 0).
                                   { destruct (cwf_vals_sym _ _ Hcwf_m1 targ Hvt_m1) as [_ Hsyt]; unfold vt_a in Hvta_0; lia. }
                                   set (R_m2 :=
                                     (vta_p   |-> primR Tint 1$m (Vint vt_a) **
                                      vua_p   |-> primR Tint 1$m (Vint vu_a) **
                                      c1_p    |-> primR Tint 1$m (Vint c1_v) **
                                      t0_p    |-> primR Tint 1$m (Vint t0_v) **
                                      imp1_p  |-> primR Tbool 1$m (Vbool imp1_v) **
                                      bud_p   |-> primR Tint 1$m (Vint (bud_w - 1)) **
                                      w_p     |-> primR Tint 1$m (Vint w) **
                                      phw_p   |-> primR Tint 1$m (Vint ph_w) **
                                      phu_p   |-> primR Tint 1$m (Vint ph_u) **
                                      valw_p  |-> primR Tint 1$m (Vint val_w) **
                                      elw_p   |-> primR Tint 1$m (Vint el_w) **
                                      cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                      celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                      OutF_sw)%I).
                                   iAssert R_m2
                                     with "[Hvta Hvua Hc1 Ht0 Himp1 Hbud Hw Hphw Hphu Hvalw Helw Hcvalu Hcelu Hout_sw]" as "Hrm2".
                                   { unfold R_m2; iFrame. }
                                   lazymatch goal with |- _ (wp_block inc_tu ?rho _ _) => set (ρ_m2 := rho) end.
                                   iApply (wp_sweep_miter_step ρ_m2
                                             "imp2"%pstring "s0"%pstring "d1"%pstring "ku_m2"%pstring "vnt"%pstring "s1"%pstring "d2"%pstring
                                             "neg_u"%pstring "u"%pstring "neg_targ"%pstring "targ"%pstring
                                             _ _ this idx1_p idx2_p negu_p u_p ntarg_p targ_p
                                             F_Added C_pending CB_pending idt idt_m1 N (-u) u (-targ) targ R_m2
                                             ltac:(reflexivity) ltac:(reflexivity)
                                             ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                                             ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate)
                                             ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                                             Hp_m1 Hm_m1 Hnu_m1 Hl_m1 Hpu_m1 Hal_m1
                                             (ltac:(unfold CdclModel.valid_lit_n; lia)) (ltac:(lia))
                                             (CdclModel.valid_lit_n_neg N targ Hvtarg) (ltac:(lia))
                                             (ltac:(unfold SatModel.lit_var in Htarg_var |- *; lia))
                                             (ltac:(unfold SatModel.lit_var; replace (Z.abs (-u)) with u by lia; rewrite (Hel_m1 u); exact Hel_u_f))
                                             (ltac:(unfold SatModel.lit_var in Htarg_var |- *; replace (Z.abs (-targ)) with w by lia; rewrite (Hel_m1 w); exact Hel_w_f))
                                             Ha_negu_0 Ha_ntarg_0
                                             with "[$Hm_tg $Hact_m1 $Hidx1 $Hidx2 $Hnegu $Hu $Hntarg $Htarg $Hrm2]").
                                   iSplit.
                                   + (* Early `return;` inside Miter 2 *)
                                     unfold R_m2, OutF_sw.
                                     iIntros (idt_ret Hp_ret) "Hact_r Hidx1 Hidx2 Hnegu Hu Hntarg Htarg (Hvta & Hvua & Hc1 & Ht0 & Himp1 & Hbud & Hw & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hpu_l & Hvalu & Helu & Hkuu & Hmv_l & Hku0 & HQ)".
                                     iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                     iApply (Kdel_int_elim vta_p vt_a);          [exact Logic.I | iFrame "Hvta"].
                                     iApply (Kdel_int_elim vua_p vu_a);          [exact Logic.I | iFrame "Hvua"].
                                     iApply Kseq_elim_ret_void.
                                     iApply (Kdel_int_elim c1_p c1_v);           [exact Logic.I | iFrame "Hc1"].
                                     iApply (Kdel_int_elim t0_p t0_v);           [exact Logic.I | iFrame "Ht0"].
                                     iApply (Kdel_bool_elim imp1_p imp1_v);      [exact Logic.I | iFrame "Himp1"].
                                     iApply (Kdel_int_elim negu_p (-u));         [exact Logic.I | iFrame "Hnegu"].
                                     iApply (Kdel_int_elim ntarg_p (-targ));     [exact Logic.I | iFrame "Hntarg"].
                                     iApply (Kdel_int_elim targ_p targ);         [exact Logic.I | iFrame "Htarg"].
                                     iApply (Kdel_int_elim phw_p ph_w);          [exact Logic.I | iFrame "Hphw"].
                                     iApply (Kdel_int_elim phu_p ph_u);          [exact Logic.I | iFrame "Hphu"].
                                     iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                     iApply (Kdel_int_elim valw_p val_w);        [exact Logic.I | iFrame "Hvalw"].
                                     iApply (Kdel_int_elim elw_p el_w);          [exact Logic.I | iFrame "Helw"].
                                     iApply Kseq_elim_ret_void.
                                     iApply (Kdel_int_elim cvalu_p cur_val_u);   [exact Logic.I | iFrame "Hcvalu"].
                                     iApply (Kdel_int_elim celu_p cur_el_u);     [exact Logic.I | iFrame "Hcelu"].
                                     iApply Kloop_elim_ret_void.
                                     iApply (Kdel_int_elim w_p w);               [exact Logic.I | iFrame "Hw"].
                                     iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                     iApply (Kdel_int_elim pu_p prot_u);         [exact Logic.I | iFrame "Hpu_l"].
                                     iApply (Kdel_int_elim valu_p val_u);        [exact Logic.I | iFrame "Hvalu"].
                                     iApply (Kdel_int_elim elu_p el_u);          [exact Logic.I | iFrame "Helu"].
                                     iApply Kseq_elim_ret_void.
                                     iApply (Kdel_bool_elim kuu_p false);        [exact Logic.I | iFrame "Hkuu"].
                                     iApply Kloop_elim_ret_void.
                                     iApply (Kdel_int_elim u_p u);               [exact Logic.I | iFrame "Hu"].
                                     iApply (Kdel_int_elim bud_p (bud_w - 1));   [exact Logic.I | iFrame "Hbud"].
                                     iApply (Kdel_int_elim mv_p N);              [exact Logic.I | iFrame "Hmv_l"].
                                     iApply (Kdel_int_elim idx2_p 2);            [exact Logic.I | iFrame "Hidx2"].
                                     iApply (Kdel_int_elim idx1_p 1);            [exact Logic.I | iFrame "Hidx1"].
                                     iApply (Kdel_bool_elim ku0_p _);        [exact Logic.I | iFrame "Hku0"].
                                     iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                                     unfold PostQ_sw; iApply ("HQ" $! rp idt_ret with "[%] Hact_r Hrp"); exact Hp_ret.
                                   + (* Normal continuation after Miter 2 (`if (imp2) { ... subst_equiv(u, targ); simplify_root(); ... }`) *)
                                     iIntros (imp2_p s0_p d1_p imp2_v s0_v d1_v idt_m2
                                               (Hp_m2 & Hm_m2 & Hnu_m2 & Hl_m2 & Hpu_m2 & Hal_m2 & Hpr_m2 & Hel_m2 & Himp2_spec))
                                       "Hact_m2 Himp2 Hs0 Hd1 Hidx1 Hidx2 Hnegu Hu Hntarg Htarg Hrm2".
                                     unfold R_m2.
                                     iDestruct "Hrm2" as "(Hvta & Hvua & Hc1 & Ht0 & Himp1 & Hbud & Hw & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hout_sw)".
                                     assert (Hlp_m2 : idt_m2.(id_prot).(l_prot) = idt.(id_prot).(l_prot))
                                       by (rewrite Hpr_m2; exact Hlp_m1).
                                     match goal with |- _ (wp_block _ ?rho_i2 ?ss_i2 ?K_i2) =>
                                       set (ρ_im2 := rho_i2); set (K_im2 := K_i2)
                                     end.
                                     assert (Hfinish_m2 : forall idt_n : IncData,
                                       adv_eq_pass_post idt idt_n ->
                                       idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
                                       idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
                                       idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
                                       idt_n.(id_ctrl).(ic_perm_unsat) = false ->
                                       idt_n.(id_ctrl).(ic_assump_level) = 0 ->
                                       idt_n.(id_prot).(l_prot) = idt.(id_prot).(l_prot) ->
                                       denoteModule inc_tu **
                                       d1_p    |-> primR Tint 1$m (Vint d1_v) **
                                       s0_p    |-> primR Tint 1$m (Vint s0_v) **
                                       imp2_p  |-> primR Tbool 1$m (Vbool imp2_v) **
                                       vta_p   |-> primR Tint 1$m (Vint vt_a) **
                                       vua_p   |-> primR Tint 1$m (Vint vu_a) **
                                       c1_p    |-> primR Tint 1$m (Vint c1_v) **
                                       t0_p    |-> primR Tint 1$m (Vint t0_v) **
                                       imp1_p  |-> primR Tbool 1$m (Vbool imp1_v) **
                                       negu_p  |-> primR Tint 1$m (Vint (-u)) **
                                       ntarg_p |-> primR Tint 1$m (Vint (-targ)) **
                                       targ_p  |-> primR Tint 1$m (Vint targ) **
                                       phw_p   |-> primR Tint 1$m (Vint ph_w) **
                                       phu_p   |-> primR Tint 1$m (Vint ph_u) **
                                       valw_p  |-> primR Tint 1$m (Vint val_w) **
                                       elw_p   |-> primR Tint 1$m (Vint el_w) **
                                       cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                       celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                       w_p     |-> primR Tint 1$m (Vint w) **
                                       u_p     |-> primR Tint 1$m (Vint u) **
                                       bud_p   |-> primR Tint 1$m (Vint (bud_w - 1)) **
                                       idx2_p  |-> primR Tint 1$m (Vint 2) **
                                       idx1_p  |-> primR Tint 1$m (Vint 1) **
                                       inc_activeR this 1 F_Added C_pending CB_pending idt_n **
                                       OutF_sw
                                       |-- wp_block inc_tu ρ_im2 [] K_im2).
                                     { unfold ρ_im2, K_im2.
                                       intros idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n.
                                       iIntros "(#Hm_f2 & Hd1 & Hs0 & Himp2 & Hvta & Hvua & Hc1 & Ht0 & Himp1 & Hnegu & Hntarg & Htarg & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_n & Hout_sw)".
                                       iApply wp_block_nil.
                                       iApply (Kdel_int_elim d1_p d1_v);         [exact Logic.I | iFrame "Hd1"].
                                       iApply (Kdel_int_elim s0_p s0_v);         [exact Logic.I | iFrame "Hs0"].
                                       iApply (Kdel_bool_elim imp2_p imp2_v);    [exact Logic.I | iFrame "Himp2"].
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply (Kdel_int_elim vta_p vt_a);        [exact Logic.I | iFrame "Hvta"].
                                       iApply (Kdel_int_elim vua_p vu_a);        [exact Logic.I | iFrame "Hvua"].
                                       iApply Kseq_elim_normal.
                                       iApply (Hfinish_m1 idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n);
                                         iFrame "∗ #". }
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ imp2_v
                                               (imp2_p |-> primR Tbool 1$m (Vbool imp2_v)))
                                       with "Himp2";
                                       [intros ?; apply wp_op_local_bool_only; reflexivity |].
                                     iSplit.
                                     2: { iIntros (_) "Himp2";
                                          iApply (Hfinish_m2 idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Himp2_t) "Himp2".
                                     destruct (Himp2_spec Himp2_t) as [Heq_m1_m2 Hent_bin2].
                                     replace (- - u) with u in Hent_bin2 by lia.
                                     pose proof (equiv_cnf_entails_transfer _ _ [-u; targ] Heq_m1_m2 Hent_bin1)
                                       as Hent_bin1_m2.
                                     pose proof Hp_m2 as (_ & Hkp_m2 & _); fold kp in Hkp_m2.
                                     iDestruct "Hact_m2" as "[Hraw_m2 %Hact_m2]".
                                     pose proof (iai_kernel _ _ _ _ Hact_m2) as Hkinv_m2.
                                     pose proof (kinv_core _ _ Hkinv_m2) as Hcwf_m2.
                                     pose proof (kinv_ext  _ _ Hkinv_m2) as Hewf_m2.
                                     pose proof (iai_prot  _ _ _ _ Hact_m2) as Hpwf_m2.
                                     set (c_m2 := idt_m2.(id_kd).(kd_core)) in *.
                                     set (e_m2 := idt_m2.(id_kd).(kd_ext)) in *.
                                     set (vu_b   := assign_of_core c_m2 u).
                                     set (vt_b   := assign_of_core c_m2 targ).
                                     set (el_u_b := z_nth c_m2.(l_velim) u 0).
                                     set (el_w_b := z_nth c_m2.(l_velim) w 0).
                                     assert (Hvu_m2 : CdclModel.valid_lit_n c_m2.(kc_max_var) u)
                                       by (rewrite Hm_m2; unfold CdclModel.valid_lit_n; lia).
                                     assert (Hvt_m2 : CdclModel.valid_lit_n c_m2.(kc_max_var) targ)
                                       by (rewrite Hm_m2; exact Hvtarg).
                                     pose proof (proj1 (cwf_vals_sym _ _ Hcwf_m2 u Hvu_m2)) as Hvub_tri; fold vu_b in Hvub_tri.
                                     pose proof (proj1 (cwf_vals_sym _ _ Hcwf_m2 targ Hvt_m2)) as Hvtb_tri; fold vt_b in Hvtb_tri.
                                     assert (Hib_vub : int_bound vu_b) by (destruct Hvub_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                     assert (Hib_vtb : int_bound vt_b) by (destruct Hvtb_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                     assert (Hlk_elub : c_m2.(l_velim) !! Z.to_nat u = Some el_u_b)
                                       by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_m2); lia).
                                     assert (Hlk_elwb : c_m2.(l_velim) !! Z.to_nat w = Some el_w_b)
                                       by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_m2); lia).
                                     assert (Hib_elub : int_bound el_u_b).
                                     { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_m2) Hlk_elub) as Hb;
                                         cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                                     assert (Hib_elwb : int_bound el_w_b).
                                     { pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf_m2) Hlk_elwb) as Hb;
                                         cbv beta in Hb; destruct Hb as [-> | ->]; unfold int_bound; lia. }
                                     unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
                                     iDestruct "Hraw_m2" as "(Hst & (Hk & Hctrl_m2) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                                     iEval (rewrite Hkp_m2) in "Hk Hkst Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hheur Hdb Hwatch Hocc Hext".
                                     iAssert (coreR kp 1 c_m2)
                                       with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore_m2".
                                     { unfold coreR; iFrame. }
                                     iStep wp_decl_k_val with "Hm_tg Hk Hst Hkst Hcore_m2 Hu";
                                       [discriminate | reflexivity | reflexivity | exact Hcwf_m2 | exact Hvu_m2 |];
                                       iIntros (vub_p) "Hk Hst Hkst Hcore_m2 Hu Hvub".
                                     iStep wp_decl_k_val with "Hm_tg Hk Hst Hkst Hcore_m2 Htarg";
                                       [discriminate | reflexivity | reflexivity | exact Hcwf_m2 | exact Hvt_m2 |];
                                       iIntros (vtb_p) "Hk Hst Hkst Hcore_m2 Htarg Hvtb".
                                     iEval (unfold coreR) in "Hcore_m2".
                                     iDestruct "Hcore_m2" as "(Hm & Hku & Hlvl & Htsz & Hprop & Hevc & Hpvals & Hpvlel & Hpvtr & Hpvr & Hpvph & Hpve & Hptr & Hpct & Hlvals & Hlvlel & Hlvtr & Hlvr & Hlvph & Hlve & Hltr & Hlct)".
                                     iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hu";
                                       [discriminate | reflexivity | reflexivity | lia | exact Hlk_elub |];
                                       iIntros (elub_p) "Hk Hst Hkst Hpve Hlve Hu Helub".
                                     iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpve Hlve Hw";
                                       [discriminate | reflexivity | reflexivity | lia | exact Hlk_elwb |];
                                       iIntros (elwb_p) "Hk Hst Hkst Hpve Hlve Hw Helwb".
                                     iAssert (coreR kp 1 c_m2)
                                       with "[Hm Hku Hlvl Htsz Hprop Hevc Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct]" as "Hcore_m2".
                                     { unfold coreR; iFrame. }
                                     iEval (rewrite -Hkp_m2) in "Hk Hkst Hcore_m2 Hheur Hdb Hwatch Hocc Hext".
                                     iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_m2)
                                       with "[Hst Hk Hctrl_m2 Horig Hprot Hqry Hscr Hkst Hcore_m2 Hheur Hdb Hwatch Hocc Hext]" as "Hact_m2".
                                     { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_m2. }
                                     match goal with |- _ (wp_block _ ?rho_b0 ?ss_b0 ?K_b0) =>
                                       set (ρ_sb := rho_b0); set (K_sb := K_b0)
                                     end.
                                     assert (Hfinish_sub_b : forall idt_n : IncData,
                                       adv_eq_pass_post idt idt_n ->
                                       idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
                                       idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
                                       idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
                                       idt_n.(id_ctrl).(ic_perm_unsat) = false ->
                                       idt_n.(id_ctrl).(ic_assump_level) = 0 ->
                                       idt_n.(id_prot).(l_prot) = idt.(id_prot).(l_prot) ->
                                       denoteModule inc_tu **
                                       elwb_p  |-> primR Tint 1$m (Vint el_w_b) **
                                       elub_p  |-> primR Tint 1$m (Vint el_u_b) **
                                       vtb_p   |-> primR Tint 1$m (Vint vt_b) **
                                       vub_p   |-> primR Tint 1$m (Vint vu_b) **
                                       d1_p    |-> primR Tint 1$m (Vint d1_v) **
                                       s0_p    |-> primR Tint 1$m (Vint s0_v) **
                                       imp2_p  |-> primR Tbool 1$m (Vbool imp2_v) **
                                       vta_p   |-> primR Tint 1$m (Vint vt_a) **
                                       vua_p   |-> primR Tint 1$m (Vint vu_a) **
                                       c1_p    |-> primR Tint 1$m (Vint c1_v) **
                                       t0_p    |-> primR Tint 1$m (Vint t0_v) **
                                       imp1_p  |-> primR Tbool 1$m (Vbool imp1_v) **
                                       negu_p  |-> primR Tint 1$m (Vint (-u)) **
                                       ntarg_p |-> primR Tint 1$m (Vint (-targ)) **
                                       targ_p  |-> primR Tint 1$m (Vint targ) **
                                       phw_p   |-> primR Tint 1$m (Vint ph_w) **
                                       phu_p   |-> primR Tint 1$m (Vint ph_u) **
                                       valw_p  |-> primR Tint 1$m (Vint val_w) **
                                       elw_p   |-> primR Tint 1$m (Vint el_w) **
                                       cvalu_p |-> primR Tint 1$m (Vint cur_val_u) **
                                       celu_p  |-> primR Tint 1$m (Vint cur_el_u) **
                                       w_p     |-> primR Tint 1$m (Vint w) **
                                       u_p     |-> primR Tint 1$m (Vint u) **
                                       bud_p   |-> primR Tint 1$m (Vint (bud_w - 1)) **
                                       idx2_p  |-> primR Tint 1$m (Vint 2) **
                                       idx1_p  |-> primR Tint 1$m (Vint 1) **
                                       inc_activeR this 1 F_Added C_pending CB_pending idt_n **
                                       OutF_sw
                                       |-- wp_block inc_tu ρ_sb [] K_sb).
                                     { unfold ρ_sb, K_sb.
                                       intros idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n.
                                       iIntros "(#Hm_fs & Helwb & Helub & Hvtb & Hvub & Hd1 & Hs0 & Himp2 & Hvta & Hvua & Hc1 & Ht0 & Himp1 & Hnegu & Hntarg & Htarg & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_n & Hout_sw)".
                                       iApply wp_block_nil.
                                       iApply (Kdel_int_elim elwb_p el_w_b); [exact Logic.I | iFrame "Helwb"].
                                       iApply (Kdel_int_elim elub_p el_u_b); [exact Logic.I | iFrame "Helub"].
                                       iApply (Kdel_int_elim vtb_p vt_b);    [exact Logic.I | iFrame "Hvtb"].
                                       iApply (Kdel_int_elim vub_p vu_b);    [exact Logic.I | iFrame "Hvub"].
                                       iApply Kseq_elim_normal.
                                       iApply (Hfinish_m2 idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n);
                                         iFrame "∗ #". }
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vu_b = 0))
                                               (vub_p |-> primR Tint 1$m (Vint vu_b)))
                                       with "Hvub";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vub | exact int_bound_0 | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Hvub";
                                          iApply (Hfinish_sub_b idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Hvub_0) "Hvub". apply bool_decide_eq_true in Hvub_0.
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vt_b = 0))
                                               (vtb_p |-> primR Tint 1$m (Vint vt_b)))
                                       with "Hvtb";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vtb | exact int_bound_0 | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Hvtb"; iApply wp_block_nil; iApply Kseq_elim_normal;
                                          iApply (Hfinish_sub_b idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Hvtb_0) "Hvtb". apply bool_decide_eq_true in Hvtb_0.
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (el_u_b = 0))
                                               (elub_p |-> primR Tint 1$m (Vint el_u_b)))
                                       with "Helub";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elub | exact int_bound_0 | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Helub";
                                          iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal;
                                          iApply (Hfinish_sub_b idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Helub_0) "Helub". apply bool_decide_eq_true in Helub_0.
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (el_w_b = 0))
                                               (elwb_p |-> primR Tint 1$m (Vint el_w_b)))
                                       with "Helwb";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_elwb | exact int_bound_0 | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Helwb";
                                          iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal;
                                          iApply wp_block_nil; iApply Kseq_elim_normal;
                                          iApply (Hfinish_sub_b idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Helwb_0) "Helwb". apply bool_decide_eq_true in Helwb_0.
                                     (* 7. Capacity checks + `subst_equiv(u, targ); simplify_root();` *)
                                     pose proof (ewf_cnt_bnd  _ _ Hewf_m2) as Hne_b.
                                     pose proof (ewf_ecap_bnd _ _ Hewf_m2) as Hec_b.
                                     pose proof (ewf_lcnt_bnd _ _ Hewf_m2) as Hnel_b.
                                     pose proof (ewf_lcap_bnd _ _ Hewf_m2) as Helc_b.
                                     pose proof (ipwf_ecap_bnd _ _ Hpwf_m2) as Heec_b.
                                     set (ecap_v   := e_m2.(ke_ext_cap)) in *.
                                     set (next_e_v := e_m2.(ke_num_ext)) in *.
                                     set (rem_e_v  := ecap_v - next_e_v).
                                     set (eecap_v  := idt_m2.(id_prot).(ip_ext_ent_cap)) in *.
                                     set (rem_ee_v := eecap_v - next_e_v).
                                     set (elcap_v  := e_m2.(ke_ext_lits_cap)) in *.
                                     set (nelits_v := e_m2.(ke_num_ext_lits)) in *.
                                     set (rem_el_v := elcap_v - nelits_v).
                                     assert (Hib_ecap   : int_bound ecap_v)   by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_nexte  : int_bound next_e_v) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_reme   : int_bound rem_e_v)  by (unfold rem_e_v, int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_eecap  : int_bound eecap_v)  by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_remee  : int_bound rem_ee_v) by (unfold rem_ee_v, int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_elcap  : int_bound elcap_v)  by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_nelits : int_bound nelits_v) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                     assert (Hib_remel  : int_bound rem_el_v) by (unfold rem_el_v, int_bound, MAX_ARENA_CAP in *; lia).
                                     iDestruct "Hact_m2" as "[Hraw_m2 _]".
                                     unfold inc_rawR, incCtrlR, incProtR, kernel_rawR, extR.
                                     iDestruct "Hraw_m2" as "(Hst & (Hk & Hctrl_m2) & Horig & (Hnp & Hief & Heecap & Hprot_r) & Hqry & Hscr & (Hkst & Hcore_m2 & Hheur & Hdb & Hwatch & Hocc & (Hnexte & Hecap_f & Hnelits & Helcap_f & Hext_r)))".
                                     iEval (rewrite Hkp_m2) in "Hk Hkst Hcore_m2 Hheur Hdb Hwatch Hocc Hnexte Hecap_f Hnelits Helcap_f Hext_r".
                                     iStep wp_decl_k_field_int with "Hk Hst Hkst Hecap_f"; [reflexivity|];
                                       iIntros (ecap_p) "Hk Hst Hkst Hecap_f Hecap".
                                     iStep wp_decl_k_field_int with "Hk Hst Hkst Hnexte"; [reflexivity|];
                                       iIntros (nexte_p) "Hk Hst Hkst Hnexte Hnexte_l".
                                     iStep (wp_decl_int_op_vars inc_tu _ "rem_e"%pstring "ecap"%pstring "next_e"%pstring Bsub)
                                       with "Hecap Hnexte_l";
                                       [discriminate | discriminate | reflexivity | reflexivity |
                                        exact Hib_ecap | exact Hib_nexte | exact Hib_reme | reflexivity |];
                                       iIntros (reme_p) "Hecap Hnexte_l Hreme".
                                     iStep (wp_decl_int_op_field_var_inc _ "rem_ee"%pstring "ext_ent_cap"%pstring "next_e"%pstring Bsub)
                                       with "Heecap Hst Hnexte_l";
                                       [discriminate | reflexivity | reflexivity |
                                        exact Hib_eecap | exact Hib_nexte | exact Hib_remee | reflexivity |];
                                       iIntros (remee_p) "Heecap Hst Hnexte_l Hremee".
                                     iStep wp_decl_k_field_int with "Hk Hst Hkst Helcap_f"; [reflexivity|];
                                       iIntros (elcap_p) "Hk Hst Hkst Helcap_f Helcap".
                                     iStep wp_decl_k_field_int with "Hk Hst Hkst Hnelits"; [reflexivity|];
                                       iIntros (nelits_p) "Hk Hst Hkst Hnelits Hnelits_l".
                                     iStep (wp_decl_int_op_vars inc_tu _ "rem_el"%pstring "elcap"%pstring "nelits"%pstring Bsub)
                                       with "Helcap Hnelits_l";
                                       [discriminate | discriminate | reflexivity | reflexivity |
                                        exact Hib_elcap | exact Hib_nelits | exact Hib_remel | reflexivity |];
                                       iIntros (remel_p) "Helcap Hnelits_l Hremel".
                                     iEval (rewrite -Hkp_m2) in "Hk Hkst Hcore_m2 Hheur Hdb Hwatch Hocc Hnexte Hecap_f Hnelits Helcap_f Hext_r".
                                     iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_m2)
                                       with "[Hst Hk Hctrl_m2 Horig Hnp Hief Heecap Hprot_r Hqry Hscr Hkst Hcore_m2 Hheur Hdb Hwatch Hocc Hnexte Hecap_f Hnelits Helcap_f Hext_r]" as "Hact_m2".
                                     { unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, extR; iFrame; iPureIntro; exact Hact_m2. }
                                     match goal with |- _ (wp_block _ ?rho_cap ?ss_cap ?K_cap) =>
                                       set (ρ_cp := rho_cap); set (K_cp := K_cap)
                                     end.
                                     assert (Hfinish_cap : forall idt_n : IncData,
                                       adv_eq_pass_post idt idt_n ->
                                       idt_n.(id_kd).(kd_core).(kc_max_var) = N ->
                                       idt_n.(id_kd).(kd_core).(kc_unsat) = false ->
                                       idt_n.(id_kd).(kd_core).(kc_level) = 0 ->
                                       idt_n.(id_ctrl).(ic_perm_unsat) = false ->
                                       idt_n.(id_ctrl).(ic_assump_level) = 0 ->
                                       idt_n.(id_prot).(l_prot) = idt.(id_prot).(l_prot) ->
                                       denoteModule inc_tu **
                                       remel_p  |-> primR Tint 1$m (Vint rem_el_v) **
                                       nelits_p |-> primR Tint 1$m (Vint nelits_v) **
                                       elcap_p  |-> primR Tint 1$m (Vint elcap_v) **
                                       remee_p  |-> primR Tint 1$m (Vint rem_ee_v) **
                                       reme_p   |-> primR Tint 1$m (Vint rem_e_v) **
                                       nexte_p  |-> primR Tint 1$m (Vint next_e_v) **
                                       ecap_p   |-> primR Tint 1$m (Vint ecap_v) **
                                       elwb_p   |-> primR Tint 1$m (Vint el_w_b) **
                                       elub_p   |-> primR Tint 1$m (Vint el_u_b) **
                                       vtb_p    |-> primR Tint 1$m (Vint vt_b) **
                                       vub_p    |-> primR Tint 1$m (Vint vu_b) **
                                       d1_p     |-> primR Tint 1$m (Vint d1_v) **
                                       s0_p     |-> primR Tint 1$m (Vint s0_v) **
                                       imp2_p   |-> primR Tbool 1$m (Vbool imp2_v) **
                                       vta_p    |-> primR Tint 1$m (Vint vt_a) **
                                       vua_p    |-> primR Tint 1$m (Vint vu_a) **
                                       c1_p     |-> primR Tint 1$m (Vint c1_v) **
                                       t0_p     |-> primR Tint 1$m (Vint t0_v) **
                                       imp1_p   |-> primR Tbool 1$m (Vbool imp1_v) **
                                       negu_p   |-> primR Tint 1$m (Vint (-u)) **
                                       ntarg_p  |-> primR Tint 1$m (Vint (-targ)) **
                                       targ_p   |-> primR Tint 1$m (Vint targ) **
                                       phw_p    |-> primR Tint 1$m (Vint ph_w) **
                                       phu_p    |-> primR Tint 1$m (Vint ph_u) **
                                       valw_p   |-> primR Tint 1$m (Vint val_w) **
                                       elw_p    |-> primR Tint 1$m (Vint el_w) **
                                       cvalu_p  |-> primR Tint 1$m (Vint cur_val_u) **
                                       celu_p   |-> primR Tint 1$m (Vint cur_el_u) **
                                       w_p      |-> primR Tint 1$m (Vint w) **
                                       u_p      |-> primR Tint 1$m (Vint u) **
                                       bud_p    |-> primR Tint 1$m (Vint (bud_w - 1)) **
                                       idx2_p   |-> primR Tint 1$m (Vint 2) **
                                       idx1_p   |-> primR Tint 1$m (Vint 1) **
                                       inc_activeR this 1 F_Added C_pending CB_pending idt_n **
                                       OutF_sw
                                       |-- wp_block inc_tu ρ_cp [] K_cp).
                                     { unfold ρ_cp, K_cp.
                                       intros idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n.
                                       iIntros "(#Hm_fc & Hremel & Hnelits_l & Helcap & Hremee & Hreme & Hnexte_l & Hecap & Helwb & Helub & Hvtb & Hvub & Hd1 & Hs0 & Himp2 & Hvta & Hvua & Hc1 & Ht0 & Himp1 & Hnegu & Hntarg & Htarg & Hphw & Hphu & Hvalw & Helw & Hcvalu & Hcelu & Hw & Hu & Hbud & Hidx2 & Hidx1 & Hact_n & Hout_sw)".
                                       iApply wp_block_nil.
                                       iApply (Kdel_int_elim remel_p rem_el_v);   [exact Logic.I | iFrame "Hremel"].
                                       iApply (Kdel_int_elim nelits_p nelits_v);  [exact Logic.I | iFrame "Hnelits_l"].
                                       iApply (Kdel_int_elim elcap_p elcap_v);    [exact Logic.I | iFrame "Helcap"].
                                       iApply (Kdel_int_elim remee_p rem_ee_v);   [exact Logic.I | iFrame "Hremee"].
                                       iApply (Kdel_int_elim reme_p rem_e_v);     [exact Logic.I | iFrame "Hreme"].
                                       iApply (Kdel_int_elim nexte_p next_e_v);   [exact Logic.I | iFrame "Hnexte_l"].
                                       iApply (Kdel_int_elim ecap_p ecap_v);      [exact Logic.I | iFrame "Hecap"].
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply Kseq_elim_normal.
                                       iApply (Hfinish_sub_b idt_n Hp_n Hm_n Hnu_n Hl_n Hpu_n Hal_n Hlp_n);
                                         iFrame "∗ #". }
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (rem_e_v >= 2))
                                               (reme_p |-> primR Tint 1$m (Vint rem_e_v)))
                                       with "Hreme";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_reme | unfold int_bound; lia | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Hreme";
                                          iApply (Hfinish_cap idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Hge_re) "Hreme". apply bool_decide_eq_true in Hge_re.
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (rem_ee_v >= 2))
                                               (remee_p |-> primR Tint 1$m (Vint rem_ee_v)))
                                       with "Hremee";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_remee | unfold int_bound; lia | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Hremee"; iApply wp_block_nil; iApply Kseq_elim_normal;
                                          iApply (Hfinish_cap idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (_) "Hremee".
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (rem_el_v >= 4))
                                               (remel_p |-> primR Tint 1$m (Vint rem_el_v)))
                                       with "Hremel";
                                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_remel | unfold int_bound; lia | solve_cmp] |].
                                     iSplit.
                                     2: { iIntros (_) "Hremel";
                                          iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal;
                                          iApply (Hfinish_cap idt_m2 Hp_m2 Hm_m2 Hnu_m2 Hl_m2 Hpu_m2 Hal_m2 Hlp_m2);
                                          iFrame "∗ #". }
                                     iIntros (Hge_rel) "Hremel". apply bool_decide_eq_true in Hge_rel.
                                     assert (Hel_u_m2 : elim_of_core c_m2 u = false).
                                     { unfold elim_of_core; rewrite Hm_m2.
                                       replace ((1 <=? u) && (u <=? N)) with true by lia.
                                       fold el_u_b; rewrite Helub_0; reflexivity. }
                                     assert (Hel_targ_m2 : elim_of_core c_m2 (SatModel.lit_var targ) = false).
                                     { rewrite Htarg_var; unfold elim_of_core; rewrite Hm_m2.
                                       replace ((1 <=? w) && (w <=? N)) with true by lia.
                                       fold el_w_b; rewrite Helwb_0; reflexivity. }
                                     assert (Hprot_u_m2 : prot_fn_of N idt_m2.(id_prot) u = false).
                                     { unfold prot_fn_of; rewrite Hlp_m2 -Hlprot_u.
                                       replace ((1 <=? u) && (u <=? N)) with true by lia.
                                       fold prot_u; rewrite Hpu0_b; reflexivity. }
                                     iStep wp_call_inc_subst_equiv with "Hm_tg Hact_m2 Hu Htarg";
                                       [reflexivity | reflexivity | reflexivity |
                                        exact Hpu_m2 | exact Hnu_m2 | exact Hl_m2 |
                                        rewrite Hm_m2; exact Hu_rng | exact Hel_u_m2 | exact Hvub_0 |
                                        rewrite Hm_m2; exact Hprot_u_m2 |
                                        rewrite Hm_m2; exact Hvtarg |
                                        rewrite Htarg_var; lia |
                                        exact Hel_targ_m2 |
                                        unfold rem_e_v, ecap_v, next_e_v in Hge_re; lia |
                                        unfold rem_el_v, elcap_v, nelits_v in Hge_rel; lia |
                                        exact Hent_bin2 | exact Hent_bin1_m2 |].
                                     iIntros (idt_se (Hp_se & _)) "Hact_se Hu Htarg".
                                     iStep wp_call_inc_simplify_root with "Hm_tg Hact_se"; [reflexivity|].
                                     iIntros (idt_sr (Hp_sr & _ & _ & _ & _ & _ & _ & Hku_sr_f)) "[Hraw_sr %Hact_sr]".
                                     pose proof (adv_eq_pass_post_trans idt idt_m2 idt_sr Hp_m2
                                                   (adv_eq_pass_post_trans idt_m2 idt_se idt_sr Hp_se Hp_sr)) as Hp_sr_tot.
                                     pose proof Hp_sr_tot as (Hm_sr & Hkp_sr & _ & _ & _ & _ & _ & _ & _ & Hlp_sr & _);
                                       fold N in Hm_sr; fold kp in Hkp_sr.
                                     unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
                                     iDestruct "Hraw_sr" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hcr_sr) & Hheur & Hdb & Hwatch & Hocc & Hext))".
                                     iEval (rewrite Hkp_sr) in "Hk Hkst Hm Hku Hcr_sr Hheur Hdb Hwatch Hocc Hext".
                                     iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
                                       iIntros (kus_p) "Hk Hst Hkst Hku Hkus".
                                     iStep (wp_block_if_then_r inc_tu _ _ _ [] _ idt_sr.(id_kd).(kd_core).(kc_unsat)
                                               (kus_p |-> primR Tbool 1$m (Vbool idt_sr.(id_kd).(kd_core).(kc_unsat))))
                                       with "Hkus";
                                       [intros ?; apply wp_op_local_bool_only; reflexivity |].
                                     iSplit.
                                     +++ (* Early `return;` on `ku_s == true` *)
                                         iIntros (Hkus_t) "Hkus".
                                         unfold OutF_sw.
                                         iDestruct "Hout_sw" as "(Hpu_l & Hvalu & Helu & Hkuu & Hmv_l & Hku0 & HQ)".
                                         iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
                                           [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
                                         iApply wp_block_return_void; [reflexivity|].
                                         iApply Kseq_elim_ret_void.
                                         iApply (Kdel_bool_elim kus_p _);          [exact Logic.I | iFrame "Hkus"].
                                         iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim remel_p rem_el_v);  [exact Logic.I | iFrame "Hremel"].
                                         iApply (Kdel_int_elim nelits_p nelits_v); [exact Logic.I | iFrame "Hnelits_l"].
                                         iApply (Kdel_int_elim elcap_p elcap_v);   [exact Logic.I | iFrame "Helcap"].
                                         iApply (Kdel_int_elim remee_p rem_ee_v);  [exact Logic.I | iFrame "Hremee"].
                                         iApply (Kdel_int_elim reme_p rem_e_v);    [exact Logic.I | iFrame "Hreme"].
                                         iApply (Kdel_int_elim nexte_p next_e_v);  [exact Logic.I | iFrame "Hnexte_l"].
                                         iApply (Kdel_int_elim ecap_p ecap_v);     [exact Logic.I | iFrame "Hecap"].
                                         iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                         iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim elwb_p el_w_b);     [exact Logic.I | iFrame "Helwb"].
                                         iApply (Kdel_int_elim elub_p el_u_b);     [exact Logic.I | iFrame "Helub"].
                                         iApply (Kdel_int_elim vtb_p vt_b);        [exact Logic.I | iFrame "Hvtb"].
                                         iApply (Kdel_int_elim vub_p vu_b);        [exact Logic.I | iFrame "Hvub"].
                                         iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim d1_p d1_v);         [exact Logic.I | iFrame "Hd1"].
                                         iApply (Kdel_int_elim s0_p s0_v);         [exact Logic.I | iFrame "Hs0"].
                                         iApply (Kdel_bool_elim imp2_p imp2_v);    [exact Logic.I | iFrame "Himp2"].
                                         iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim vta_p vt_a);        [exact Logic.I | iFrame "Hvta"].
                                         iApply (Kdel_int_elim vua_p vu_a);        [exact Logic.I | iFrame "Hvua"].
                                         iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim c1_p c1_v);         [exact Logic.I | iFrame "Hc1"].
                                         iApply (Kdel_int_elim t0_p t0_v);         [exact Logic.I | iFrame "Ht0"].
                                         iApply (Kdel_bool_elim imp1_p imp1_v);    [exact Logic.I | iFrame "Himp1"].
                                         iApply (Kdel_int_elim negu_p (-u));       [exact Logic.I | iFrame "Hnegu"].
                                         iApply (Kdel_int_elim ntarg_p (-targ));   [exact Logic.I | iFrame "Hntarg"].
                                         iApply (Kdel_int_elim targ_p targ);       [exact Logic.I | iFrame "Htarg"].
                                         iApply (Kdel_int_elim phw_p ph_w);        [exact Logic.I | iFrame "Hphw"].
                                         iApply (Kdel_int_elim phu_p ph_u);        [exact Logic.I | iFrame "Hphu"].
                                         iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim valw_p val_w);      [exact Logic.I | iFrame "Hvalw"].
                                         iApply (Kdel_int_elim elw_p el_w);        [exact Logic.I | iFrame "Helw"].
                                         iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim cvalu_p cur_val_u); [exact Logic.I | iFrame "Hcvalu"].
                                         iApply (Kdel_int_elim celu_p cur_el_u);   [exact Logic.I | iFrame "Hcelu"].
                                         iApply Kloop_elim_ret_void.
                                         iApply (Kdel_int_elim w_p w);             [exact Logic.I | iFrame "Hw"].
                                         iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                         iApply (Kdel_int_elim pu_p prot_u);       [exact Logic.I | iFrame "Hpu_l"].
                                         iApply (Kdel_int_elim valu_p val_u);      [exact Logic.I | iFrame "Hvalu"].
                                         iApply (Kdel_int_elim elu_p el_u);        [exact Logic.I | iFrame "Helu"].
                                         iApply Kseq_elim_ret_void.
                                         iApply (Kdel_bool_elim kuu_p false);      [exact Logic.I | iFrame "Hkuu"].
                                         iApply Kloop_elim_ret_void.
                                         iApply (Kdel_int_elim u_p u);             [exact Logic.I | iFrame "Hu"].
                                         iApply (Kdel_int_elim bud_p (bud_w - 1)); [exact Logic.I | iFrame "Hbud"].
                                         iApply (Kdel_int_elim mv_p N);            [exact Logic.I | iFrame "Hmv_l"].
                                         iApply (Kdel_int_elim idx2_p 2);          [exact Logic.I | iFrame "Hidx2"].
                                         iApply (Kdel_int_elim idx1_p 1);          [exact Logic.I | iFrame "Hidx1"].
                                         iApply (Kdel_bool_elim ku0_p _);      [exact Logic.I | iFrame "Hku0"].
                                         iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                                         pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt_sr Hact_sr Hkus_t)
                                           as Hact_u_sr.
                                         assert (Hp_u_sr : adv_eq_pass_post idt (idt_set_perm_unsat idt_sr)).
                                         { eapply adv_eq_pass_post_trans; [exact Hp_sr_tot|].
                                           unfold adv_eq_pass_post; simpl.
                                           refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                                  (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                                  (conj eq_refl (conj eq_refl
                                                  (conj (fun _ => conj eq_refl Hkus_t) (fun Hb => ltac:(congruence))))))))))))))). }
                                         iEval (rewrite -Hkp_sr) in "Hk Hkst Hm Hku Hcr_sr Hheur Hdb Hwatch Hocc Hext".
                                         unfold PostQ_sw; iApply ("HQ" $! rp (idt_set_perm_unsat idt_sr)
                                                   with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hcr_sr Hheur Hdb Hwatch Hocc Hext] Hrp").
                                         *** exact Hp_u_sr.
                                         *** unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u_sr.
                                     +++ (* `ku_s == false`: continue loop *)
                                         iIntros (Hkus_f) "Hkus".
                                         destruct (Hku_sr_f Hkus_f) as (_ & Hpu_sr_f & Hl_sr_0 & Hal_sr_0 & _).
                                         iEval (rewrite -Hkp_sr) in "Hk Hkst Hm Hku Hcr_sr Hheur Hdb Hwatch Hocc Hext".
                                         iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_sr)
                                           with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hcr_sr Hheur Hdb Hwatch Hocc Hext]" as "Hact_sr".
                                         { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_sr. }
                                         iApply wp_block_nil.
                                         iApply (Kdel_bool_elim kus_p _);     [exact Logic.I | iFrame "Hkus"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kseq_elim_normal.
                                         iApply (Hfinish_cap idt_sr Hp_sr_tot Hm_sr Hkus_f Hl_sr_0 Hpu_sr_f Hal_sr_0 Hlp_sr);
                                           iFrame "∗ #". }
                               iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (ph_u <> ph_w))
                                         (phu_p |-> primR Tint 1$m (Vint ph_u) ** phw_p |-> primR Tint 1$m (Vint ph_w)))
                                 with "Hphu Hphw";
                                 [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_phu | exact Hib_phw | solve_cmp] |].
                               iSplit.
                               ---- iIntros (Hne_ph) "[Hphu Hphw]".
                                    assert (Ht_eq : targ = -w) by (unfold targ; rewrite Hne_ph; reflexivity).
                                    iStep (wp_stmt_set_local_neg_var_inc _ "targ"%pstring "w"%pstring) with "Htarg Hw";
                                      [reflexivity | reflexivity | exact Hw_ib | exact Hib_nw |];
                                      iIntros "Htarg Hw".
                                    iEval (rewrite -(f_equal Vint Ht_eq)) in "Htarg".
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply Hafter_targ; iFrame "∗ #".
                               ---- iIntros (Heq_ph) "[Hphu Hphw]".
                                    assert (Ht_eq : targ = w) by (unfold targ; rewrite Heq_ph; reflexivity).
                                    iEval (rewrite -(f_equal Vint Ht_eq)) in "Htarg".
                                    iApply Hafter_targ; iFrame "∗ #".
                ** (* `w >= u`: exit `while (w < u)` *)
                   apply bool_decide_eq_false in Hw_lt.
                   iExists false. iSplitR; [done|].
                   unfold OutF_sw.
                   iDestruct "Hout_sw" as "(Hpu_l & Hvalu & Helu & Hkuu & Hmv_l & Hku0 & HQ)".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim w_p w); [exact Logic.I | iFrame "Hw"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal.
                   iApply (Hfinish_u bud_w idt_w Hbw_b Hp_w Hm_w Hnu_w Hl_w Hpu_w Hal_w); iFrame "∗ #".
             ++ (* Establish `Inv_w` at `w = 1` *)
                unfold Inv_w; iExists 1, budget, idt_u; iFrame "∗ #"; iPureIntro.
                exact (conj ltac:(lia) (conj Hbud_b (conj (fun Hr0 => ltac:(lia))
                         (conj ltac:(lia) (conj Hpost_u (conj Hmv_u (conj Hnu_u
                         (conj Hlvl_u (conj Hpu_u (conj Hal_u Hlprot_u)))))))))).
        * (* `u > mv`: exit `while (u <= mv)` *)
          apply bool_decide_eq_false in Hu_le.
          iExists false. iSplitR; [done|].
          iApply wp_block_nil.
          iApply (Kdel_int_elim u_p u);         [exact Logic.I | iFrame "Hu"].
          iApply (Kdel_int_elim bud_p budget);  [exact Logic.I | iFrame "Hbud"].
          iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
          iApply (Kdel_int_elim idx2_p 2);      [exact Logic.I | iFrame "Hidx2"].
          iApply (Kdel_int_elim idx1_p 1);      [exact Logic.I | iFrame "Hidx1"].
          iApply (Kdel_bool_elim ku0_p _);  [exact Logic.I | iFrame "Hku0"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          unfold PostQ_sw; iApply ("HQ" $! rp idt_u with "[%] Hact_u Hrp"); exact Hpost_u.
      + (* Establish `Inv_u` at `u = 1, budget = 64` *)
        iEval (rewrite (f_equal Vbool Hku_f)) in "Hku0".
        unfold Inv_u; iExists 1, 64, idt1; iFrame "∗ #"; iPureIntro.
        exact (conj ltac:(lia) (conj ltac:(lia) (conj (fun Hr0 => ltac:(lia))
                 (conj ltac:(lia) (conj Hpost1 (conj Hmv1 (conj Hku_f
                 (conj Hlvl1_0 (conj Hpu1_f Hal1_0))))))))).
  Qed.

End SweepRoundProof.

Abbreviation wp_inc_congruence := wp_inc_congruence_round.
Abbreviation wp_inc_sweep      := wp_inc_sweep_round.

