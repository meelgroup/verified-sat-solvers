(*
 * Layer 3 Incremental Core Extraction & Search Helpers (`IncCoreExtractProof.v`)
 *
 * Proves concrete SkyLabs BRiCk (`wp_method inc_tu`) total-correctness
 * specifications (100% `Qed.`, every C++ `while` loop verified by finite-fuel
 * structural induction via `wp_block_while_fuel`) for all 8 incremental
 * UNSAT-core extraction and CDCL search helper methods of
 * `CaDiCaL::IncrementalKernel` in `src/incremental_kernel.cpp`:
 *   1. `wp_inc_trace_marked_trail_to_failed` (`m_inc_trace_marked`)
 *   2. `wp_inc_analyze_final_lit`            (`m_inc_analyze_final_lit`)
 *   3. `wp_inc_analyze_final_clause`         (`m_inc_analyze_final_cl`)
 *   4. `wp_inc_analyze_final_constraint`     (`m_inc_analyze_final_con`)
 *   5. `wp_inc_restart_search`               (`m_inc_restart_search`)
 *   6. `wp_inc_reduce_search`                (`m_inc_reduce_search`)
 *   7. `wp_inc_check_assumptions_and_constraint` (`m_inc_check_assump_con`)
 *   8. `wp_inc_decide_search`                (`m_inc_decide_search`)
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
  SatModel CdclModel InprocessingModel AdvancedInprocModel
  TerminationModel IncrementalModel.
From CaDiCaLVerif.iface Require Import
  CoreIfaces KernelIface InprocessingIface IncrementalIface.
From CaDiCaLVerif.ast Require Import cadical_core_cpp cadical_inc_cpp.
From CaDiCaLVerif.cadical Require Import
  VarWatchProof BrickTac KernelArena TrailProof ArenaExtendProof
  CdclCoreProof InprocBaseProof InprocProof
  IncBrickTac IncArenaProof IncRestoreProof.

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

(* ========================================================================== *)
(** ** 1. Pure Trail-Tracing & Core-Extraction Soundness Lemmas               *)
(* ========================================================================== *)

Lemma Forall_eq_0_eq_list (xs ys : list Z) :
  length xs = length ys ->
  List.Forall (eq 0) xs ->
  List.Forall (eq 0) ys ->
  xs = ys.
Proof.
  intros Hlen Hx Hy.
  apply list_eq; intros i.
  destruct (lt_dec i (length xs)) as [Hlt | Hge].
  - destruct (lookup_lt_is_Some_2 xs i Hlt) as [vx Hlkx].
    destruct (lookup_lt_is_Some_2 ys i ltac:(lia)) as [vy Hlky].
    pose proof (Forall_lookup_Z (eq 0) xs i vx Hx Hlkx) as Hvx; cbv beta in Hvx.
    pose proof (Forall_lookup_Z (eq 0) ys i vy Hy Hlky) as Hvy; cbv beta in Hvy.
    subst vx vy; rewrite Hlkx Hlky; reflexivity.
  - rewrite !lookup_ge_None_2; [reflexivity | lia..].
Qed.

Lemma trail_lit_level0_sat (kd : KernelData) (idx : Z) (V : SatModel.valuation) :
  0 <= idx < kd.(kd_core).(kc_trail_sz) ->
  Z.of_nat (length kd.(kd_core).(l_trail)) = kd.(kd_core).(kc_max_var) + 1 ->
  kd.(kd_core).(kc_trail_sz) <= kd.(kd_core).(kc_max_var) ->
  let tlit := z_nth kd.(kd_core).(l_trail) idx 0 in
  vlevel_of_core kd.(kd_core) (SatModel.lit_var tlit) = 0 ->
  SatModel.sat_cnf V (F_irred_of kd) ->
  SatModel.eval_lit V tlit = true.
Proof.
  intros Hidx Hlen_tr Htsz_b tlit Hlvl0 Hsat.
  assert (Hin_tr : In tlit (trail_list kd.(kd_core))).
  { unfold trail_list. apply In_iff_lookup. exists (Z.to_nat idx).
    rewrite lookup_take_lt; [|lia].
    unfold tlit. apply lookup_lt_z_nth; lia. }
  assert (Hin_l0 : In tlit (level0_trail_lits kd.(kd_core))).
  { unfold level0_trail_lits; apply filter_In; split; [exact Hin_tr|].
    rewrite Hlvl0; reflexivity. }
  assert (Hin_F : In [tlit] (F_irred_of kd)).
  { unfold F_irred_of; apply in_or_app; left.
    unfold level0_unit_clauses; apply (in_map (fun u : Z => [u])); exact Hin_l0. }
  unfold SatModel.sat_cnf in Hsat; rewrite List.Forall_forall in Hsat.
  pose proof (Hsat [tlit] Hin_F) as Hcl.
  inversion Hcl as [? ? Hev | ? ? Hbad]; subst; [exact Hev | inversion Hbad].
Qed.

Lemma falsified_lit_neg_on_trail (num_clauses : Z) (c : CoreData) (l : Z) :
  CoreWF num_clauses c ->
  CdclModel.valid_lit_n c.(kc_max_var) l ->
  assign_of_core c l = -1 ->
  let v := SatModel.lit_var l in
  1 <= v <= c.(kc_max_var) /\
  assign_of_core c v <> 0 /\
  0 <= vtrail_of_core c v < c.(kc_trail_sz) /\
  z_nth c.(l_trail) (vtrail_of_core c v) 0 = -l.
Proof.
  intros Hcwf Hvl Hal v.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hv_bnd; fold v in Hv_bnd.
  destruct (cwf_vals_sym _ _ Hcwf l Hvl) as [_ Hsym].
  assert (Hnz_v : assign_of_core c v <> 0).
  { unfold v, SatModel.lit_var; destruct Hvl as [Hlnz _].
    destruct (Z_lt_ge_dec 0 l).
    - replace (Z.abs l) with l by lia; lia.
    - replace (Z.abs l) with (-l) by lia; lia. }
  destruct (cwf_assigned_on_trail _ _ Hcwf v Hv_bnd Hnz_v) as [_ [Hvt Htr]].
  refine (conj Hv_bnd (conj Hnz_v (conj Hvt _))).
  rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt) Htr).
  unfold v, SatModel.lit_var; destruct Hvl as [Hlnz _].
  destruct (Z_lt_ge_dec 0 l).
  - replace (Z.abs l) with l by lia. rewrite Hal /=. reflexivity.
  - replace (Z.abs l) with (-l) by lia.
    assert (Hav1 : assign_of_core c (-l) = 1) by lia.
    rewrite Hav1 Z.eqb_refl. reflexivity.
Qed.

Lemma eval_lit_true_neg_false (V : SatModel.valuation) (l : Z) :
  l <> 0 ->
  SatModel.eval_lit V l = true ->
  SatModel.eval_lit V (-l) = true ->
  False.
Proof.
  intros Hnz Ht Hnt.
  pose proof (SatModel.eval_lit_neg V l Hnz) as Hneg.
  unfold SatModel.lit_neg in Hneg.
  rewrite Ht Hnt in Hneg; discriminate.
Qed.

(** Backward trail-scan invariant for `trace_marked_trail_to_failed()`: *)
Record TraceMarkedInv
    (kd : KernelData)
    (A_cur : list SatModel.lit)
    (Goal_V : SatModel.valuation -> Prop)
    (idx : Z)
    (vseen_cur failed_cur : list Z) : Prop := {
  tmi_idx_bnd :
    0 <= idx <= kd.(kd_core).(kc_trail_sz);
  tmi_len_vseen :
    Z.of_nat (length vseen_cur) = kd.(kd_core).(kc_max_var) + 1;
  tmi_ib_vseen :
    List.Forall (fun z : Z => z = 0 \/ z = 1) vseen_cur;
  tmi_vseen_trail :
    forall u : Z, 0 <= u <= kd.(kd_core).(kc_max_var) ->
      z_nth vseen_cur u 0 <> 0 ->
      1 <= u <= kd.(kd_core).(kc_max_var) /\
      assign_of_core kd.(kd_core) u <> 0 /\
      0 <= vtrail_of_core kd.(kd_core) u < idx;
  tmi_len_failed :
    Z.of_nat (length failed_cur) = 2 * kd.(kd_core).(kc_max_var) + 2;
  tmi_ib_failed :
    List.Forall (fun z : Z => z = 0 \/ z = 1) failed_cur;
  tmi_failed_in_A :
    forall s : Z, 0 <= s < 2 * kd.(kd_core).(kc_max_var) + 2 ->
      z_nth failed_cur s 0 <> 0 ->
      exists a : Z,
        In a A_cur /\
        CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) a /\
        s = CdclModel.model_lit_index a;
  tmi_entails :
    forall V : SatModel.valuation,
      SatModel.sat_cnf V (F_irred_of kd) ->
      (forall a : Z, In a A_cur ->
         z_nth failed_cur (CdclModel.model_lit_index a) 0 <> 0 ->
         SatModel.eval_lit V a = true) ->
      (forall k : Z, 0 <= k < idx ->
         z_nth vseen_cur (SatModel.lit_var (z_nth kd.(kd_core).(l_trail) k 0)) 0 <> 0 ->
         SatModel.eval_lit V (z_nth kd.(kd_core).(l_trail) k 0) = true) ->
      Goal_V V;
}.

Lemma trace_marked_inv_at_0
    (F_orig : SatModel.cnf) (kd : KernelData)
    (A_cur : list SatModel.lit) (Goal_V : SatModel.valuation -> Prop)
    (vseen_fin failed_fin : list Z) :
  KernelInv F_orig kd ->
  TraceMarkedInv kd A_cur Goal_V 0 vseen_fin failed_fin ->
  vseen_fin = kd.(kd_heur).(l_vseen) /\
  Z.of_nat (length failed_fin) = 2 * kd.(kd_core).(kc_max_var) + 2 /\
  List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
  (forall s : Z, 0 <= s < 2 * kd.(kd_core).(kc_max_var) + 2 ->
     z_nth failed_fin s 0 <> 0 ->
     exists a : Z,
       In a A_cur /\
       CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) a /\
       s = CdclModel.model_lit_index a) /\
  (forall V : SatModel.valuation,
     SatModel.sat_cnf V (F_irred_of kd) ->
     (forall a : Z, In a A_cur ->
        z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
        SatModel.eval_lit V a = true) ->
     Goal_V V).
Proof.
  intros Hkinv Htmi.
  pose proof (kinv_heur _ _ Hkinv) as Hhwf.
  pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv)) as HN.
  assert (Hvs_z : List.Forall (eq 0) vseen_fin).
  { apply List.Forall_forall; intros x Hx.
    apply In_iff_lookup in Hx as [i Hi].
    assert (Hi_lt : (i < length vseen_fin)%nat) by (eapply lookup_lt_Some; exact Hi).
    pose proof (tmi_len_vseen _ _ _ _ _ _ Htmi) as Hlen_vs.
    assert (Hzn : z_nth vseen_fin (Z.of_nat i) 0 = x).
    { apply z_nth_lookup; [lia | rewrite Nat2Z.id; exact Hi]. }
    destruct (Z.eq_dec x 0) as [-> | Hnz]; [reflexivity|].
    exfalso.
    destruct (tmi_vseen_trail _ _ _ _ _ _ Htmi (Z.of_nat i) ltac:(lia) ltac:(congruence))
      as [_ [_ Hbad]]; lia. }
  assert (Hvs_eq : vseen_fin = kd.(kd_heur).(l_vseen)).
  { apply Forall_eq_0_eq_list;
      [pose proof (tmi_len_vseen _ _ _ _ _ _ Htmi);
       pose proof (hwf_len_vseen _ _ Hhwf); lia |
       exact Hvs_z | exact (hwf_vseen_zero _ _ Hhwf)]. }
  refine (conj Hvs_eq (conj (tmi_len_failed _ _ _ _ _ _ Htmi)
           (conj (tmi_ib_failed _ _ _ _ _ _ Htmi)
             (conj (tmi_failed_in_A _ _ _ _ _ _ Htmi) _)))).
  intros V Hsat Hfail.
  apply (tmi_entails _ _ _ _ _ _ Htmi V Hsat Hfail).
  intros k Hk; lia.
Qed.

Definition query_update_failed (iq : IncQueryData) (failed_fin : list Z) (fc' : bool)
    : IncQueryData :=
  {| iq_num_assumptions  := iq.(iq_num_assumptions);
     iq_assump_cap       := iq.(iq_assump_cap);
     iq_has_constraint   := iq.(iq_has_constraint);
     iq_unsat_constraint := iq.(iq_unsat_constraint);
     iq_failed_con       := fc';
     iq_cbld_len         := iq.(iq_cbld_len);
     iq_cbld_taut        := iq.(iq_cbld_taut);
     iq_csz              := iq.(iq_csz);
     p_assump := iq.(p_assump);  l_assump := iq.(l_assump);
     p_failed := iq.(p_failed);  l_failed := failed_fin;
     p_cbld   := iq.(p_cbld);    l_cbld   := iq.(l_cbld);
     p_cbuf   := iq.(p_cbuf);    l_cbuf   := iq.(l_cbuf) |}.

Definition idt_finish_final_conflict
    (idt : IncData) (failed_fin : list Z) (fc' : bool) : IncData :=
  {| id_ctrl :=
       {| ic_kp              := idt.(id_ctrl).(ic_kp);
          ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
          ic_perm_unsat      := idt.(id_ctrl).(ic_perm_unsat);
          ic_assump_conflict := true;
          ic_assump_level    := idt.(id_ctrl).(ic_assump_level) |};
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := query_update_failed idt.(id_query) failed_fin fc';
     id_scratch := idt.(id_scratch);
     id_kd      := idt.(id_kd) |}.

Lemma finish_final_conflict_preserves_active
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (Goal_V : SatModel.valuation -> Prop)
    (failed_fin : list Z) (fc' : bool) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  let N := idt.(id_kd).(kd_core).(kc_max_var) in
  let A_cur := assump_list_of idt.(id_query) in
  Z.of_nat (length failed_fin) = 2 * N + 2 ->
  List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin ->
  (forall s : Z, 0 <= s < 2 * N + 2 ->
     z_nth failed_fin s 0 <> 0 ->
     exists a : Z, In a A_cur /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) ->
  (forall V : SatModel.valuation,
     SatModel.sat_cnf V (F_irred_of idt.(id_kd)) ->
     (forall a : Z, In a A_cur ->
        z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
        SatModel.eval_lit V a = true) ->
     Goal_V V) ->
  let idt' := idt_finish_final_conflict idt failed_fin fc' in
  let C_core := filter (failed_fn_of N idt'.(id_query)) A_cur in
  IncActiveInv F_Added C_pending CB_pending idt' /\
  (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
  incl C_core A_cur /\
  (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
  (forall V : SatModel.valuation,
     SatModel.sat_cnf V (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core) ->
     Goal_V V).
Proof.
  intros Hact N A_cur Hlen_f Hib_f Hfin_A Hgoal idt' C_core.
  pose proof (iai_query _ _ _ _ Hact) as Hqry; fold N in Hqry.
  assert (Hqry' : IncQueryWF N (uvar_fn_of N idt.(id_prot)) idt'.(id_query)).
  { destruct Hqry.
    constructor; cbn [id_query idt' query_update_failed
                      iq_num_assumptions iq_assump_cap iq_has_constraint
                      iq_unsat_constraint iq_failed_con iq_cbld_len iq_cbld_taut iq_csz
                      l_assump l_failed l_cbld l_cbuf];
      try assumption. }
  assert (Hctrl' : IncCtrlWF N idt'.(id_ctrl)).
  { destruct (iai_ctrl _ _ _ _ Hact); constructor; simpl; assumption. }
  assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
  { destruct Hact.
    constructor;
      unfold idt', idt_finish_final_conflict, query_update_failed,
             F_kernel_active, assump_list_of, opt_constraint_of, cbld_clause_of in *;
      cbv zeta in *; simpl in *; try assumption. }
  assert (Hf_sub : forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur).
  { intros l.
    unfold failed_fn_of, idt', idt_finish_final_conflict, query_update_failed; simpl.
    destruct (Z.eqb_spec l 0) as [Hl0 | Hlnz]; [discriminate|].
    destruct (Z.leb_spec (Z.abs l) N) as [Hlb | _]; [|discriminate].
    destruct (Z.eqb_spec (z_nth failed_fin (CdclModel.model_lit_index l) 0) 0) as [_ | Hnz_s];
      [discriminate|].
    intros _.
    assert (Hvl : CdclModel.valid_lit_n N l) by (unfold CdclModel.valid_lit_n; lia).
    pose proof (CdclModel.model_lit_index_bounds N l Hvl) as Hs_bnd.
    destruct (Hfin_A (CdclModel.model_lit_index l) ltac:(lia) Hnz_s)
      as [a [Ha_in [[Hanz _] Hs_eq]]].
    pose proof (CdclModel.model_lit_index_inj l a Hlnz Hanz Hs_eq) as Heq_la.
    subst a; exact Ha_in. }
  assert (Hincl : incl C_core A_cur)
    by (intros a Ha; unfold C_core in Ha; apply filter_In in Ha; exact (proj1 Ha)).
  assert (Hf_sup : forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true)
    by (intros l Hl; unfold C_core in Hl; apply filter_In in Hl; exact (proj2 Hl)).
  refine (conj Hact' (conj Hf_sub (conj Hincl (conj Hf_sup _)))).
  intros V HV.
  unfold SatModel.sat_cnf in HV; rewrite List.Forall_app in HV.
  destruct HV as [HV_F HV_C].
  pose proof (proj1 (IncrementalModel.sat_assump_unit_cnf_iff V C_core) HV_C) as HV_Ca.
  apply (Hgoal V HV_F).
  intros a Ha Hnz_a.
  pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
  destruct (Hfa a Ha) as [[Hanz Hab] _].
  apply HV_Ca; unfold C_core; apply filter_In; split; [exact Ha|].
  unfold failed_fn_of, idt', idt_finish_final_conflict, query_update_failed; simpl.
  destruct (Z.eqb_spec a 0); [lia|].
  replace (Z.abs a <=? N) with true by lia.
  destruct (Z.eqb_spec (z_nth failed_fin (CdclModel.model_lit_index a) 0) 0);
    [congruence | reflexivity].
Qed.

Lemma falsified_clause_unsat_from_marked
    (num_clauses : Z) (kd : KernelData) (cl : SatModel.clause) (vseen : list Z)
    (V : SatModel.valuation) :
  CoreWF num_clauses kd.(kd_core) ->
  List.Forall (fun l : Z => CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) l /\
                            assign_of_core kd.(kd_core) l = -1) cl ->
  (forall l : Z, In l cl ->
     0 < vlevel_of_core kd.(kd_core) (SatModel.lit_var l) ->
     z_nth vseen (SatModel.lit_var l) 0 <> 0) ->
  SatModel.sat_cnf V (F_irred_of kd) ->
  (forall k : Z, 0 <= k < kd.(kd_core).(kc_trail_sz) ->
     z_nth vseen (SatModel.lit_var (z_nth kd.(kd_core).(l_trail) k 0)) 0 <> 0 ->
     SatModel.eval_lit V (z_nth kd.(kd_core).(l_trail) k 0) = true) ->
  ~ SatModel.sat_clause V cl.
Proof.
  intros Hcwf Hall Hmk Hsat Htr Hsat_cl.
  unfold SatModel.sat_clause in Hsat_cl; rewrite List.Exists_exists in Hsat_cl.
  destruct Hsat_cl as [l [Hl_in Hev_l]].
  rewrite List.Forall_forall in Hall.
  destruct (Hall l Hl_in) as [Hvl Hal].
  destruct (falsified_lit_neg_on_trail _ _ l Hcwf Hvl Hal)
    as [Hv_bnd [Hnz_v [Hvt Hz_tr]]].
  destruct (cwf_trail_entries _ _ Hcwf (vtrail_of_core kd.(kd_core) (SatModel.lit_var l)) Hvt)
    as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
  pose proof (z_nth_lookup _ _ 0 _ (proj1 Hvt) Hli) as Hli_eq.
  rewrite Hz_tr in Hli_eq; subst li.
  assert (Hlv_eq : SatModel.lit_var (-l) = SatModel.lit_var l)
    by (unfold SatModel.lit_var; lia).
  rewrite Hlv_eq in Hlvli.
  destruct (Z.eq_dec (vlevel_of_core kd.(kd_core) (SatModel.lit_var l)) 0) as [Hlvl0 | Hlvl_pos].
  - pose proof (trail_lit_level0_sat kd (vtrail_of_core kd.(kd_core) (SatModel.lit_var l)) V
                  Hvt (cwf_len_trail _ _ Hcwf) (proj2 (cwf_tsz_bnd _ _ Hcwf))) as Hev_neg.
    cbv zeta in Hev_neg.
    rewrite Hz_tr Hlv_eq in Hev_neg.
    exact (eval_lit_true_neg_false V l (proj1 Hvl) Hev_l (Hev_neg Hlvl0 Hsat)).
  - assert (Hgt0 : 0 < vlevel_of_core kd.(kd_core) (SatModel.lit_var l)) by lia.
    pose proof (Hmk l Hl_in Hgt0) as Hsn.
    pose proof (Htr (vtrail_of_core kd.(kd_core) (SatModel.lit_var l)) Hvt) as Hev_neg.
    rewrite Hz_tr Hlv_eq in Hev_neg.
    exact (eval_lit_true_neg_false V l (proj1 Hvl) Hev_l (Hev_neg Hsn)).
Qed.

(** Distinct active variables on the trail cannot share the same `vtrail_of_core`: *)
Lemma vtrail_ne_trail_idx (num_clauses : Z) (c : CoreData) (idx u : Z) :
  CoreWF num_clauses c ->
  0 <= idx < c.(kc_trail_sz) ->
  1 <= u <= c.(kc_max_var) ->
  assign_of_core c u <> 0 ->
  u <> SatModel.lit_var (z_nth c.(l_trail) idx 0) ->
  vtrail_of_core c u < idx + 1 ->
  0 <= vtrail_of_core c u < idx.
Proof.
  intros Hcwf Hidx Hu Hanz Hne Hlt1.
  destruct (cwf_assigned_on_trail _ _ Hcwf u Hu Hanz) as [_ [Hvt Htr_u]].
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [tlit [Htr_idx _]].
  pose proof (z_nth_lookup _ _ 0 _ (proj1 Hidx) Htr_idx) as Htlit_eq.
  destruct (Z.eq_dec (vtrail_of_core c u) idx) as [Heq | Hne_idx]; [|lia].
  exfalso; apply Hne.
  rewrite Heq Htr_idx in Htr_u; inversion Htr_u as [Heq_l].
  rewrite Htlit_eq Heq_l.
  unfold SatModel.lit_var; destruct (Z.eqb (assign_of_core c u) 1); lia.
Qed.

(** Pure step lemmas for each branch of `trace_marked_trail_to_failed()`: *)
Lemma trace_marked_step_unseen
    (num_clauses : Z) (kd : KernelData) (A_cur : list SatModel.lit)
    (Goal_V : SatModel.valuation -> Prop) (idx : Z) (vseen0 failed0 : list Z) :
  CoreWF num_clauses kd.(kd_core) ->
  0 <= idx < kd.(kd_core).(kc_trail_sz) ->
  TraceMarkedInv kd A_cur Goal_V (idx + 1) vseen0 failed0 ->
  z_nth vseen0 (SatModel.lit_var (z_nth kd.(kd_core).(l_trail) idx 0)) 0 = 0 ->
  TraceMarkedInv kd A_cur Goal_V idx vseen0 failed0.
Proof.
  intros Hcwf Hidx Htmi Hsn0.
  destruct Htmi.
  constructor; try assumption; [lia | |].
  - intros u Hu Hnz.
    destruct (tmi_vseen_trail0 u Hu Hnz) as [Hu1 [Hau Hvt]].
    assert (Hne : u <> SatModel.lit_var (z_nth kd.(kd_core).(l_trail) idx 0))
      by congruence.
    exact (conj Hu1 (conj Hau (vtrail_ne_trail_idx _ _ idx u Hcwf Hidx Hu1 Hau Hne (proj2 Hvt)))).
  - intros V Hsat Hfail Htr.
    apply (tmi_entails0 V Hsat Hfail).
    intros k Hk Hsn_k.
    destruct (Z.eq_dec k idx) as [-> | Hne_k]; [congruence | apply Htr; [lia | exact Hsn_k]].
Qed.

Lemma trace_marked_step_lvl0
    (num_clauses : Z) (kd : KernelData) (A_cur : list SatModel.lit)
    (Goal_V : SatModel.valuation -> Prop) (idx : Z) (vseen0 failed0 : list Z) :
  CoreWF num_clauses kd.(kd_core) ->
  0 <= idx < kd.(kd_core).(kc_trail_sz) ->
  TraceMarkedInv kd A_cur Goal_V (idx + 1) vseen0 failed0 ->
  let tlit := z_nth kd.(kd_core).(l_trail) idx 0 in
  let tv   := SatModel.lit_var tlit in
  vlevel_of_core kd.(kd_core) tv = 0 ->
  TraceMarkedInv kd A_cur Goal_V idx (<[Z.to_nat tv := 0]> vseen0) failed0.
Proof.
  intros Hcwf Hidx Htmi tlit tv Hlvl0.
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [tl0 [Htl0 [Hvtl0 _]]].
  pose proof (z_nth_lookup _ _ 0 _ (proj1 Hidx) Htl0) as Htl_eq; fold tlit in Htl_eq; subst tl0.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvtl0) as Htv_bnd; fold tv in Htv_bnd.
  destruct Htmi.
  constructor; try assumption.
  - lia.
  - rewrite length_insert; exact tmi_len_vseen0.
  - apply Forall_insert_Z; [exact tmi_ib_vseen0 | left; reflexivity].
  - intros u Hu Hnz.
    destruct (Z.eq_dec u tv) as [-> | Hne].
    + rewrite z_nth_insert_eq in Hnz; [congruence | lia].
    + rewrite z_nth_insert_ne in Hnz; [|lia..].
      destruct (tmi_vseen_trail0 u Hu Hnz) as [Hu1 [Hau Hvt]].
      exact (conj Hu1 (conj Hau (vtrail_ne_trail_idx _ _ idx u Hcwf Hidx Hu1 Hau Hne (proj2 Hvt)))).
  - intros V Hsat Hfail Htr.
    apply (tmi_entails0 V Hsat Hfail).
    intros k Hk Hsn_k.
    destruct (Z.eq_dec k idx) as [-> | Hne_k].
    + exact (trail_lit_level0_sat kd idx V Hidx (cwf_len_trail _ _ Hcwf)
               (proj2 (cwf_tsz_bnd _ _ Hcwf)) Hlvl0 Hsat).
    + assert (Hk_lt : 0 <= k < idx) by lia.
      destruct (cwf_trail_entries _ _ Hcwf k ltac:(lia)) as [kl [Hkl [Hvkl [_ [_ [Hvtk _]]]]]].
      pose proof (z_nth_lookup _ _ 0 _ (proj1 Hk_lt) Hkl) as Hkl_eq.
      destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [tl1 [Htl1 [_ [_ [_ [Hvt_idx _]]]]]].
      rewrite Htl0 in Htl1; inversion Htl1; subst tl1; fold tv in Hvt_idx.
      assert (Hkv_ne : SatModel.lit_var (z_nth kd.(kd_core).(l_trail) k 0) <> tv)
        by (rewrite Hkl_eq; intros Heq; rewrite Heq Hvt_idx in Hvtk; lia).
      apply (Htr k Hk_lt).
      pose proof (CdclModel.valid_lit_n_var _ _ Hvkl).
      rewrite z_nth_insert_ne; [exact Hsn_k | lia | rewrite Hkl_eq; lia | exact (not_eq_sym Hkv_ne)].
Qed.

Lemma trace_marked_step_reason_clause
    (F_orig : SatModel.cnf) (kd : KernelData) (A_cur : list SatModel.lit)
    (Goal_V : SatModel.valuation -> Prop) (idx rcid : Z)
    (vseen0 vseen' failed0 : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  0 <= idx < kd.(kd_core).(kc_trail_sz) ->
  TraceMarkedInv kd A_cur Goal_V (idx + 1) vseen0 failed0 ->
  let c    := kd.(kd_core) in
  let db   := kd.(kd_db) in
  let tlit := z_nth c.(l_trail) idx 0 in
  let tv   := SatModel.lit_var tlit in
  0 < vlevel_of_core c tv ->
  vreason_of_core c tv = rcid ->
  0 <= rcid ->
  Z.of_nat (length vseen') = c.(kc_max_var) + 1 ->
  List.Forall (fun z : Z => z = 0 \/ z = 1) vseen' ->
  (forall u : Z, 0 <= u <= c.(kc_max_var) ->
     z_nth vseen' u 0 <> 0 ->
     (u <> tv /\ z_nth vseen0 u 0 <> 0) \/
     (exists q : Z, In q (clause_of_db db rcid) /\ SatModel.lit_var q = u /\ u <> tv)) ->
  (forall u : Z, 0 <= u <= c.(kc_max_var) -> u <> tv ->
     z_nth vseen0 u 0 <> 0 -> z_nth vseen' u 0 <> 0) ->
  (forall q : Z, In q (clause_of_db db rcid) ->
     SatModel.lit_var q <> tv ->
     0 < vlevel_of_core c (SatModel.lit_var q) ->
     z_nth vseen' (SatModel.lit_var q) 0 <> 0) ->
  TraceMarkedInv kd A_cur Goal_V idx vseen' failed0.
Proof.
  intros Hkinv Hnu Hidx Htmi c db tlit tv Hlvl_pos Hrc_eq Hrc_ge Hlen_vs' Hib_vs' Hvs'_src Hvs'_mono Hvs'_new.
  fold c in Hidx.
  pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
  pose proof (kinv_db _ _ Hkinv) as Hdbwf; fold c db in Hdbwf.
  destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu) as [_ [Hdb_ent Hreas]].
  pose proof (Hreas idx Hidx) as Hr_idx; cbv zeta in Hr_idx; fold c db tlit tv in Hr_idx.
  pose proof (Hr_idx Hlvl_pos) as Hr_act.
  rewrite Hrc_eq in Hr_act.
  replace (0 <=? rcid) with true in Hr_act by lia.
  destruct Hr_act as [Hrc_bnd [Hrc_g [Hin_tlit Hoth_q]]].
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [tl0 [Htl0 [Hvtl0 [_ [_ [Hvt_tv _]]]]]].
  pose proof (z_nth_lookup _ _ 0 _ (proj1 Hidx) Htl0) as Htl_eq; fold tlit in Htl_eq; subst tl0.
  fold tv in Hvt_tv.
  destruct (dbwf_active _ _ _ Hdbwf rcid Hrc_bnd Hrc_g) as [_ [_ [_ Hcl_v]]].
  destruct Htmi.
  constructor; try assumption.
  - lia.
  - intros u Hu Hnz.
    destruct (Hvs'_src u Hu Hnz) as [[Hne Hnz0] | [q [Hq_in [Hqv_u Hne]]]].
    + destruct (tmi_vseen_trail0 u Hu Hnz0) as [Hu1 [Hau Hvt_u]].
      exact (conj Hu1 (conj Hau (vtrail_ne_trail_idx _ c idx u Hcwf Hidx Hu1 Hau Hne (proj2 Hvt_u)))).
    + assert (Hq_ne : q <> tlit) by (intros ->; exact (Hne (eq_sym Hqv_u))).
      destruct (Hoth_q q Hq_in Hq_ne) as [Ha_q Hvt_q].
      rewrite List.Forall_forall in Hcl_v.
      pose proof (proj1 (Hcl_v q Hq_in)) as Hvq.
      destruct (falsified_lit_neg_on_trail _ c q Hcwf Hvq Ha_q)
        as [Hvq_b [Hnz_vq [Hvt_q_b _]]].
      rewrite Hqv_u in Hvq_b, Hnz_vq, Hvt_q_b, Hvt_q.
      exact (conj Hvq_b (conj Hnz_vq (conj (proj1 Hvt_q_b) Hvt_q))).
  - intros V Hsat Hfail Htr'.
    assert (Hev_tlit : SatModel.eval_lit V tlit = true).
    { pose proof (Hdb_ent rcid Hrc_bnd Hrc_g V Hsat) as Hsat_rc.
      unfold SatModel.sat_clause in Hsat_rc; rewrite List.Exists_exists in Hsat_rc.
      destruct Hsat_rc as [q [Hq_in Hev_q]].
      destruct (Z.eq_dec q tlit) as [<- | Hq_ne]; [exact Hev_q|].
      exfalso.
      destruct (Hoth_q q Hq_in Hq_ne) as [Ha_q Hvt_q].
      assert (Hqv_ne : SatModel.lit_var q <> tv) by (intros Heq; rewrite Heq Hvt_tv in Hvt_q; lia).
      rewrite List.Forall_forall in Hcl_v.
      pose proof (proj1 (Hcl_v q Hq_in)) as Hvq.
      destruct (falsified_lit_neg_on_trail _ c q Hcwf Hvq Ha_q)
        as [Hvq_b [_ [Hvt_qb Hz_q]]].
      assert (Hvt_lt_idx : 0 <= vtrail_of_core c (SatModel.lit_var q) < idx) by lia.
      assert (Hlv_neg : SatModel.lit_var (-q) = SatModel.lit_var q)
        by (unfold SatModel.lit_var; lia).
      destruct (cwf_trail_entries _ _ Hcwf (vtrail_of_core c (SatModel.lit_var q)) Hvt_qb)
        as [ql0 [Hql0 [_ [_ [_ [_ Hqlvl_b]]]]]].
      pose proof (z_nth_lookup _ _ 0 _ (proj1 Hvt_qb) Hql0) as Hql_eq.
      rewrite Hz_q in Hql_eq; subst ql0; rewrite Hlv_neg in Hqlvl_b.
      destruct (Z.eq_dec (vlevel_of_core c (SatModel.lit_var q)) 0) as [Hqlvl0 | Hqlvl_nz].
      - pose proof (trail_lit_level0_sat kd (vtrail_of_core c (SatModel.lit_var q)) V
                      Hvt_qb (cwf_len_trail _ _ Hcwf) (proj2 (cwf_tsz_bnd _ _ Hcwf))) as Hev_nq.
        cbv zeta in Hev_nq; fold c in Hev_nq; rewrite Hz_q Hlv_neg in Hev_nq.
        exact (eval_lit_true_neg_false V q (proj1 Hvq) Hev_q (Hev_nq Hqlvl0 Hsat)).
      - assert (Hqlvl_pos : 0 < vlevel_of_core c (SatModel.lit_var q)) by lia.
        pose proof (Hvs'_new q Hq_in Hqv_ne Hqlvl_pos) as Hsn_q.
        pose proof (Htr' (vtrail_of_core c (SatModel.lit_var q)) Hvt_lt_idx) as Hev_nq.
        rewrite Hz_q Hlv_neg in Hev_nq.
        exact (eval_lit_true_neg_false V q (proj1 Hvq) Hev_q (Hev_nq Hsn_q)). }
    apply (tmi_entails0 V Hsat Hfail).
    intros k Hk Hsn0_k.
    destruct (Z.eq_dec k idx) as [-> | Hk_ne]; [exact Hev_tlit|].
    assert (Hk_lt : 0 <= k < idx) by lia.
    destruct (cwf_trail_entries _ _ Hcwf k ltac:(lia)) as [kl [Hkl [Hvkl [_ [_ [Hvtk _]]]]]].
    pose proof (z_nth_lookup _ _ 0 _ (proj1 Hk_lt) Hkl) as Hkl_eq.
    assert (Hkv_ne : SatModel.lit_var (z_nth c.(l_trail) k 0) <> tv)
      by (rewrite Hkl_eq; intros Heq; rewrite Heq Hvt_tv in Hvtk; lia).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvkl) as Hvkl_b.
    apply (Htr' k Hk_lt).
    apply Hvs'_mono; [rewrite Hkl_eq; lia | exact Hkv_ne | exact Hsn0_k].
Qed.

Lemma trace_marked_step_decision_eq
    (num_clauses : Z) (kd : KernelData) (A_cur : list SatModel.lit)
    (Goal_V : SatModel.valuation -> Prop) (al idx : Z)
    (vseen0 failed0 : list Z) :
  CoreWF num_clauses kd.(kd_core) ->
  kd.(kd_core).(kc_level) <= al ->
  (forall d : Z, 1 <= d <= al ->
     In (z_nth kd.(kd_core).(l_trail) (control_of_core kd.(kd_core) d) 0) A_cur) ->
  0 <= idx < kd.(kd_core).(kc_trail_sz) ->
  TraceMarkedInv kd A_cur Goal_V (idx + 1) vseen0 failed0 ->
  let c     := kd.(kd_core) in
  let tlit  := z_nth c.(l_trail) idx 0 in
  let tv    := SatModel.lit_var tlit in
  let tlvl  := vlevel_of_core c tv in
  let fslot := CdclModel.model_lit_index tlit in
  0 < tlvl ->
  idx = control_of_core c tlvl ->
  TraceMarkedInv kd A_cur Goal_V idx
    (<[Z.to_nat tv := 0]> vseen0)
    (<[Z.to_nat fslot := 1]> failed0).
Proof.
  intros Hcwf Hlvl_al Hass_lvl Hidx Htmi c tlit tv tlvl fslot Htlvl_pos Hidx_eq.
  fold c in Hcwf, Hidx, Hlvl_al, Hass_lvl.
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [tl0 [Htl0 [Hvtl0 [_ [_ [Hvt_tv Htlvl_b]]]]]].
  pose proof (z_nth_lookup _ _ 0 _ (proj1 Hidx) Htl0) as Htl_eq; fold c tlit in Htl_eq; subst tl0.
  fold c tv in Hvt_tv, Htlvl_b; fold tlvl in Htlvl_b.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvtl0) as Htv_b; fold tv in Htv_b.
  pose proof (CdclModel.model_lit_index_bounds _ _ Hvtl0) as Hfs_b; fold c fslot in Hfs_b.
  assert (Hin_A : In tlit A_cur).
  { unfold tlit; rewrite Hidx_eq. apply Hass_lvl; lia. }
  destruct Htmi.
  fold c in tmi_idx_bnd0, tmi_len_vseen0, tmi_vseen_trail0, tmi_len_failed0, tmi_failed_in_A0, tmi_entails0.
  constructor; fold c.
  - lia.
  - rewrite length_insert; exact tmi_len_vseen0.
  - apply Forall_insert_Z; [exact tmi_ib_vseen0 | left; reflexivity].
  - intros u Hu Hnz.
    destruct (Z.eq_dec u tv) as [-> | Hne].
    + rewrite z_nth_insert_eq in Hnz; [congruence | lia].
    + rewrite z_nth_insert_ne in Hnz; [|lia..].
      destruct (tmi_vseen_trail0 u Hu Hnz) as [Hu1 [Hau Hvt]].
      exact (conj Hu1 (conj Hau (vtrail_ne_trail_idx _ c idx u Hcwf Hidx Hu1 Hau Hne (proj2 Hvt)))).
  - rewrite length_insert; exact tmi_len_failed0.
  - apply Forall_insert_Z; [exact tmi_ib_failed0 | right; reflexivity].
  - intros s Hs Hnz_s.
    destruct (Z.eq_dec s fslot) as [-> | Hs_ne].
    + exists tlit; exact (conj Hin_A (conj Hvtl0 eq_refl)).
    + rewrite z_nth_insert_ne in Hnz_s; [exact (tmi_failed_in_A0 s Hs Hnz_s) | lia..].
  - intros V Hsat Hfail' Htr'.
    assert (Hfail0 : forall a : Z, In a A_cur ->
      z_nth failed0 (CdclModel.model_lit_index a) 0 <> 0 -> SatModel.eval_lit V a = true).
    { intros a Ha Hnz_a. apply (Hfail' a Ha).
      unfold z_nth in Hnz_a |- *.
      destruct (Nat.eq_dec (Z.to_nat (CdclModel.model_lit_index a)) (Z.to_nat fslot)) as [Heq_n | Hne_n].
      - rewrite Heq_n list_lookup_insert_eq; [simpl; lia | lia].
      - rewrite list_lookup_insert_ne; [exact Hnz_a | exact (not_eq_sym Hne_n)]. }
    assert (Hev_tlit : SatModel.eval_lit V tlit = true).
    { apply (Hfail' tlit Hin_A). fold fslot. rewrite z_nth_insert_eq; lia. }
    apply (tmi_entails0 V Hsat Hfail0).
    intros k Hk Hsn0_k.
    destruct (Z.eq_dec k idx) as [-> | Hne_k]; [exact Hev_tlit|].
    assert (Hk_lt : 0 <= k < idx) by lia.
    destruct (cwf_trail_entries _ _ Hcwf k ltac:(lia)) as [kl [Hkl [Hvkl [_ [_ [Hvtk _]]]]]].
    pose proof (z_nth_lookup _ _ 0 _ (proj1 Hk_lt) Hkl) as Hkl_eq.
    assert (Hkv_ne : SatModel.lit_var (z_nth c.(l_trail) k 0) <> tv)
      by (rewrite Hkl_eq; intros Heq; rewrite Heq Hvt_tv in Hvtk; lia).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvkl).
    apply (Htr' k Hk_lt).
    rewrite z_nth_insert_ne; [exact Hsn0_k | lia | rewrite Hkl_eq; lia | exact (not_eq_sym Hkv_ne)].
Qed.

Lemma trace_marked_step_decision_ne
    (F_orig : SatModel.cnf) (kd : KernelData) (A_cur : list SatModel.lit)
    (Goal_V : SatModel.valuation -> Prop) (al idx rcid : Z)
    (vseen0 failed0 failed' : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) <= al ->
  0 <= idx < kd.(kd_core).(kc_trail_sz) ->
  TraceMarkedInv kd A_cur Goal_V (idx + 1) vseen0 failed0 ->
  let c    := kd.(kd_core) in
  let tlit := z_nth c.(l_trail) idx 0 in
  let tv   := SatModel.lit_var tlit in
  let tlvl := vlevel_of_core c tv in
  0 < tlvl ->
  vreason_of_core c tv = rcid ->
  rcid < 0 ->
  idx <> control_of_core c tlvl ->
  Z.of_nat (length failed') = 2 * c.(kc_max_var) + 2 ->
  List.Forall (fun z : Z => z = 0 \/ z = 1) failed' ->
  (forall s : Z, 0 <= s < 2 * c.(kc_max_var) + 2 ->
     z_nth failed' s 0 <> 0 ->
     exists a : Z, In a A_cur /\ CdclModel.valid_lit_n c.(kc_max_var) a /\ s = CdclModel.model_lit_index a) ->
  (forall s : Z, 0 <= s < 2 * c.(kc_max_var) + 2 ->
     z_nth failed0 s 0 <> 0 -> z_nth failed' s 0 <> 0) ->
  (forall dl : Z, 1 <= dl <= tlvl ->
     let dlit := z_nth c.(l_trail) (control_of_core c dl) 0 in
     In dlit A_cur /\ z_nth failed' (CdclModel.model_lit_index dlit) 0 <> 0) ->
  TraceMarkedInv kd A_cur Goal_V idx (<[Z.to_nat tv := 0]> vseen0) failed'.
Proof.
  intros Hkinv Hnu Hlvl_al Hidx Htmi c tlit tv tlvl Htlvl_pos Hrc_eq Hrc_lt Hidx_ne
         Hlen_f' Hib_f' Hf'_in_A Hf'_mono Hf'_decs.
  fold c in Hidx, Hlvl_al.
  pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c in Hcwf.
  destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu) as [_ [_ Hreas]].
  pose proof (Hreas idx Hidx) as Hr_idx; cbv zeta in Hr_idx; fold c tlit tv tlvl in Hr_idx.
  pose proof (Hr_idx Htlvl_pos) as Hr_act.
  rewrite Hrc_eq in Hr_act.
  replace (0 <=? rcid) with false in Hr_act by lia.
  destruct Hr_act as [Hbad | Hent_decs]; [congruence|].
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [tl0 [Htl0 [Hvtl0 [_ [_ [Hvt_tv Htlvl_le]]]]]].
  pose proof (z_nth_lookup _ _ 0 _ (proj1 Hidx) Htl0) as Htl_eq; fold c tlit in Htl_eq; subst tl0.
  fold c tv in Hvt_tv, Htlvl_le; fold tlvl in Htlvl_le.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvtl0) as Htv_b; fold tv in Htv_b.
  destruct Htmi.
  fold c in tmi_idx_bnd0, tmi_len_vseen0, tmi_vseen_trail0, tmi_len_failed0, tmi_failed_in_A0, tmi_entails0.
  constructor; fold c; try assumption.
  - lia.
  - rewrite length_insert; exact tmi_len_vseen0.
  - apply Forall_insert_Z; [exact tmi_ib_vseen0 | left; reflexivity].
  - intros u Hu Hnz.
    destruct (Z.eq_dec u tv) as [-> | Hne].
    + rewrite z_nth_insert_eq in Hnz; [congruence | lia].
    + rewrite z_nth_insert_ne in Hnz; [|lia..].
      destruct (tmi_vseen_trail0 u Hu Hnz) as [Hu1 [Hau Hvt]].
      exact (conj Hu1 (conj Hau (vtrail_ne_trail_idx _ c idx u Hcwf Hidx Hu1 Hau Hne (proj2 Hvt)))).
  - intros V Hsat Hfail' Htr'.
    assert (Hfail0 : forall a : Z, In a A_cur ->
      z_nth failed0 (CdclModel.model_lit_index a) 0 <> 0 -> SatModel.eval_lit V a = true).
    { intros a Ha Hnz_a.
      set (sn := Z.of_nat (Z.to_nat (CdclModel.model_lit_index a))).
      assert (Hsn_eq0 : z_nth failed0 sn 0 = z_nth failed0 (CdclModel.model_lit_index a) 0)
        by (unfold z_nth, sn; rewrite Nat2Z.id; reflexivity).
      assert (Hsn_eq' : z_nth failed' sn 0 = z_nth failed' (CdclModel.model_lit_index a) 0)
        by (unfold z_nth, sn; rewrite Nat2Z.id; reflexivity).
      assert (Hs_b : 0 <= sn < 2 * c.(kc_max_var) + 2).
      { unfold z_nth in Hnz_a.
        destruct (failed0 !! Z.to_nat (CdclModel.model_lit_index a)) eqn:Hlk; [|simpl in Hnz_a; congruence].
        pose proof (lookup_lt_Some _ _ _ Hlk); unfold sn; lia. }
      rewrite -Hsn_eq0 in Hnz_a.
      pose proof (Hf'_mono sn Hs_b Hnz_a) as Hnz'.
      rewrite Hsn_eq' in Hnz'.
      exact (Hfail' a Ha Hnz'). }
    assert (Hev_tlit : SatModel.eval_lit V tlit = true).
    { pose proof (Hent_decs V Hsat) as Hsat_cl.
      unfold SatModel.sat_clause in Hsat_cl; rewrite List.Exists_exists in Hsat_cl.
      destruct Hsat_cl as [x [[<- | Hx_neg] Hev_x]]; [exact Hev_x|].
      exfalso.
      unfold neg_decisions_up_to in Hx_neg.
      apply in_map_iff in Hx_neg as [dln [<- Hdln]].
      apply in_seq in Hdln.
      set (dl := Z.of_nat dln).
      assert (Hdl_b : 1 <= dl <= tlvl) by (unfold dl; lia).
      destruct (Hf'_decs dl Hdl_b) as [Hdl_in Hdl_nz].
      cbv zeta in Hdl_in, Hdl_nz.
      pose proof (Hfail' _ Hdl_in Hdl_nz) as Hev_dl.
      destruct (cwf_control_levels _ _ Hcwf dl ltac:(lia)) as [Hcd_b _].
      destruct (cwf_trail_entries _ _ Hcwf (control_of_core c dl) Hcd_b)
        as [dl0 [Hdl0 [[Hdlnz _] _]]].
      pose proof (z_nth_lookup _ _ 0 _ (proj1 Hcd_b) Hdl0) as Hdl_eq.
      unfold dl in Hev_dl, Hdl_eq; rewrite Hdl_eq in Hev_dl, Hev_x.
      exact (eval_lit_true_neg_false V dl0 Hdlnz Hev_dl Hev_x). }
    apply (tmi_entails0 V Hsat Hfail0).
    intros k Hk Hsn0_k.
    destruct (Z.eq_dec k idx) as [-> | Hne_k]; [exact Hev_tlit|].
    assert (Hk_lt : 0 <= k < idx) by lia.
    destruct (cwf_trail_entries _ _ Hcwf k ltac:(lia)) as [kl [Hkl [Hvkl [_ [_ [Hvtk _]]]]]].
    pose proof (z_nth_lookup _ _ 0 _ (proj1 Hk_lt) Hkl) as Hkl_eq.
    assert (Hkv_ne : SatModel.lit_var (z_nth c.(l_trail) k 0) <> tv)
      by (rewrite Hkl_eq; intros Heq; rewrite Heq Hvt_tv in Hvtk; lia).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvkl).
    apply (Htr' k Hk_lt).
    rewrite z_nth_insert_ne; [exact Hsn0_k | lia | rewrite Hkl_eq; lia | exact (not_eq_sym Hkv_ne)].
Qed.

(* ========================================================================== *)
(** ** 2. Local Statement Steppers for `inc_tu`                               *)
(* ========================================================================== *)

Section IncCoreSteppers.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `return c;` *)
  Lemma wp_return_int_const_inc (ρ : region) (ss : list Stmt) (K : Kpred) (c : Z) :
    get_return_type ρ = Tint ->
    int_bound c ->
    (Forall rp : ptr, rp |-> primR Tint 1$m (Vint c) -* K (ReturnVal rp))
    |-- wp_block inc_tu ρ (Sreturn (Some (Eint c Tint)) :: ss) K.
  Proof.
    intros Hrty Hc. iIntros "HK".
    iApply (wp_block_return_int_r inc_tu ρ (Eint c Tint) ss K c emp);
      [exact Hrty | reflexivity | intros ?; apply wp_op_int_ft; exact Hc |].
    iSplitR; [done | iIntros (rp) "_ Hrp"; iApply ("HK" with "Hrp")].
  Qed.

  (** `return x;` *)
  Lemma wp_return_int_var_inc (ρ : region) (x : ident) (ss : list Stmt) (K : Kpred)
      (px : ptr) (q : Qp) (z : Z) :
    get_return_type ρ = Tint ->
    _local ρ x = px ->
    px |-> primR Tint q$m (Vint z) **
    (Forall rp : ptr,
       px |-> primR Tint q$m (Vint z) -*
       rp |-> primR Tint 1$m (Vint z) -* K (ReturnVal rp))
    |-- wp_block inc_tu ρ (Sreturn (Some (Ecast Cl2r (Evar x Tint))) :: ss) K.
  Proof.
    intros Hrty Hlx.
    apply (wp_block_return_int_r inc_tu ρ _ ss K z (px |-> primR Tint q$m (Vint z)));
      [exact Hrty | reflexivity | intros ?; apply wp_op_local_int_only; exact Hlx].
  Qed.

  (** `this->k->fnm = x <op> y;` *)
  Lemma wp_stmt_set_k_field_vars (ρ : region)
      (fnm : PrimString.string) (x y : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred)
      (this kp px py : ptr) (qfk qs qks qx qy : Qp) (old_z zx zy res : Z) :
    _this ρ = this -> _local ρ x = px -> _local ρ y = py ->
    int_bound zx -> int_bound zy -> int_bound res ->
    match op with
    | Badd => res = zx + zy
    | Bsub => res = zx - zy
    | Bmul => res = zx * zy
    | Bdiv => zy <> 0 /\ res = Z.quot zx zy
    | _    => False
    end ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    px |-> primR Tint qx$m (Vint zx) **
    py |-> primR Tint qy$m (Vint zy) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint res) -*
     px |-> primR Tint qx$m (Vint zx) -*
     py |-> primR Tint qy$m (Vint zy) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Emember true k_expr (field_name.Id fnm) false Tint)
                          (Ebinop op (Ecast Cl2r (Evar x Tint)) (Ecast Cl2r (Evar y Tint)) Tint)
                          Tint) :: ss) K.
  Proof.
    intros Hth Hlx Hly Hzx Hzy Hr Hop.
    iIntros "(Hk & Hst & Hkst & Hf & Hx & Hy & Hnext)".
    iApply (wp_block_assign_k_field_int_r inc_tu ρ fnm _ ss K this kp qfk qs qks old_z res
              (px |-> primR Tint qx$m (Vint zx) ** py |-> primR Tint qy$m (Vint zy))
              with "[$Hk $Hst $Hkst $Hf $Hx $Hy Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | |
       iIntros "Hk Hst Hkst Hf [Hx Hy]";
       iApply ("Hnext" with "Hk Hst Hkst Hf Hx Hy")].
    intros Kr.
    apply (wp_op_bin_int inc_tu ρ op _ _ zx zy res _);
      [reflexivity | reflexivity | exact Hzx | exact Hzy | exact Hr | exact Hop | |].
    - intros K1. iIntros "[(Hk & Hst & Hkst & Hf & [Hx Hy]) HK1]".
      iApply (wp_op_local_int with "[$Hx Hk Hst Hkst Hf Hy HK1]"); [exact Hlx|].
      iIntros "Hx". iApply ("HK1" with "[%] [$Hk $Hst $Hkst $Hf $Hx $Hy]"); exact (ft_nop_id inc_tu).
    - intros K2. iIntros "[(Hk & Hst & Hkst & Hf & [Hx Hy]) HK2]".
      iApply (wp_op_local_int with "[$Hy Hk Hst Hkst Hf Hx HK2]"); [exact Hly|].
      iIntros "Hy". iApply ("HK2" with "[%] [$Hk $Hst $Hkst $Hf $Hx $Hy]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `int lu = this->k->compute_luby(ridx_nm);` *)
  Lemma wp_decl_k_compute_luby (ρ : region)
      (lu_nm ridx_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp ridx_p : ptr) (qfk qs qks qr : Qp) (ridx : Z) :
    lu_nm <> ridx_nm ->
    _this ρ = this ->
    _local ρ ridx_nm = ridx_p ->
    int_bound ridx ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    ridx_p |-> primR Tint qr$m (Vint ridx) **
    (Forall (lu_p : ptr) (lu : Z),
       [| 1 <= lu <= 65536 |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       ridx_p |-> primR Tint qr$m (Vint ridx) -*
       lu_p |-> primR Tint 1$m (Vint lu) -*
       wp_block inc_tu (Rbind lu_nm lu_p ρ) ss (Kdel_int lu_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar lu_nm Tint
            (Some (Emember_call true
              (inl (fn_compute_luby, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              k_expr [Ecast Cl2r (Evar ridx_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Hlr Hib.
    apply (wp_block_decl_int inc_tu ρ lu_nm _ ss K _); [reflexivity|].
    intros lu_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hridx & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_k_read_arrow inc_tu (Rbind lu_nm lu_p ρ) this kp qfk qs qks
              with "[$Hk $Hst $Hkst Hridx Hnext HKop]"); [exact Hth|].
    iIntros "Hk Hst Hkst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iIntros (p1).
    iApply wp_initialize_unqualified_intro_val;
      [reflexivity | reflexivity | reflexivity |]; simpl.
    iApply (wp_op_local_int_only inc_tu (Rbind lu_nm lu_p ρ) ridx_nm ridx_p qr ridx _
              (local_Rbind_ne ρ lu_nm ridx_nm lu_p ridx_p Hne Hlr)
              with "[$Hridx Hk Hst Hkst Hnext HKop]").
    iIntros (ft1 Hft1) "Hridx Hp1".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hp1"; simpl.
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_compute_luby m_compute_luby kernel_cls Tint [Tint] [kp; p1]
              with "[$Hmod Hk Hst Hkst Hp1 Hridx Hnext HKop]");
      [exact m_compute_luby_in_inc_tu | reflexivity | eexists; reflexivity |].
    iApply wp_method_lift_inc.
    iApply (wp_m_compute_luby kp p1 1 ridx _ Hib with "[$Hp1 Hk Hst Hkst Hridx Hnext HKop]").
    iIntros (rp lu Hlu) "Hp1 Hrp".
    cbn [early_destroy zip_with FreeTemps.seqs_rev].
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val inc_tu (AKInt ridx) p1). iFrame "Hp1".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint lu).
    iDestruct (rk_primR_fuzzy (RKInt lu) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! lu _ with "[%] [Hk Hst Hkst Hridx Hnext]");
      [exact (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) (ft_nop_id inc_tu)) |].
    iIntros "Hlu".
    iApply ("Hnext" $! lu_p lu with "[%] Hk Hst Hkst Hridx Hlu"); exact Hlu.
  Qed.

  (** `this->k->compact_clauses(false);` *)
  Lemma wp_stmt_k_compact_clauses_false (ρ : region)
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
            k_expr [Ebool false]) :: ss) K.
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
              (AKBool false) RKVoid (Ebool false)
              this kp qfk qs 1
              (coreR kp 1 kd0.(kd_core) ** heurR kp 1 kd0.(kd_heur) **
               dbR kp 1 kd0.(kd_db) ** watchR kp 1 kd0.(kd_watch) **
               occR kp 1 kd0.(kd_occ) ** extR kp 1 kd0.(kd_ext))
              (Exists kd' : KernelData, [| Pcomp kd' |] ** kernel_rawR kp 1 kd')
              with "[$Hmod $Hk $Hst $Hkst $Hkrest HKe]");
      [exact Hth | exact m_compact_clauses_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
       intros K1; apply wp_op_bool_ft | |].
    - intros p1 Qm. iIntros "(Hkst & Hp1 & Hkrest & HQm)".
      iApply (wp_m_compact_clauses kp p1 1 F_orig kd0 false Qm
                with "[Hkst Hkrest $Hp1 HQm]").
      iSplitL "Hkst Hkrest".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
      + iIntros (rp kd' Hp) "[Hraw' %Hinv'] Hp1 Hrp".
        destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & _).
        iApply ("HQm" with "Hp1 [Hraw'] Hrp").
        iExists kd'; iFrame "Hraw'"; iPureIntro.
        exact (conj Hinv' (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 H17))))))))))))))))).
    - iIntros (ft Hft) "Hk Hst (%kd' & %Hp & Hraw')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hraw']"); [exact Hft | iPureIntro; exact Hp].
  Qed.

End IncCoreSteppers.

(* ========================================================================== *)
(** ** 3. Concrete BRiCk Proofs of UNSAT-Core Extraction (Methods 1–4)        *)
(* ========================================================================== *)

Section IncCoreExtractMethodProofs.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (* ------------------------------------------------------------------------ *)
  (** *** 3.1 `IncrementalKernel::trace_marked_trail_to_failed()`             *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_trace_marked_raw
      (this kp vseen_p failed_p : ptr)
      (qs qfk qks qcore qdb qpv qpf : Qp)
      (F_orig : SatModel.cnf) (kd : KernelData)
      (A_cur : list SatModel.lit) (Goal_V : SatModel.valuation -> Prop)
      (al : Z) (vseen_init failed_init : list Z)
      (Q : ptr -> epred) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_level) <= al ->
    (forall d : Z, 1 <= d <= al ->
       In (z_nth kd.(kd_core).(l_trail) (control_of_core kd.(kd_core) d) 0) A_cur) ->
    TraceMarkedInv kd A_cur Goal_V kd.(kd_core).(kc_trail_sz) vseen_init failed_init ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kp |-> structR kernel_cls qks$m **
    coreR kp qcore kd.(kd_core) **
    dbR kp qdb kd.(kd_db) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) **
    int_arrR 1 vseen_p vseen_init **
    this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
    int_arrR 1 failed_p failed_init **
    (Forall (rp : ptr) (failed_fin : list Z),
       [| let N := kd.(kd_core).(kc_max_var) in
          Z.of_nat (length failed_fin) = 2 * N + 2 /\
          List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
          (forall s : Z, 0 <= s < 2 * N + 2 ->
             z_nth failed_fin s 0 <> 0 ->
             exists a : Z, In a A_cur /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
          (forall V : SatModel.valuation,
             SatModel.sat_cnf V (F_irred_of kd) ->
             (forall a : Z, In a A_cur ->
                z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                SatModel.eval_lit V a = true) ->
             Goal_V V) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qcore kd.(kd_core) -*
       dbR kp qdb kd.(kd_db) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) -*
       int_arrR 1 vseen_p kd.(kd_heur).(l_vseen) -*
       this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) -*
       int_arrR 1 failed_p failed_fin -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_trace_marked [this] Q.
  Proof.
    intros Hkinv Hnu Hlvl_al Hass_lvl Htmi_init.
    set (c  := kd.(kd_core)) in *.
    set (db := kd.(kd_db)) in *.
    set (N  := c.(kc_max_var)) in *.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_db _ _ Hkinv) as Hdbwf; fold c db N in Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    pose proof (cwf_tsz_bnd _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_trail _ _ Hcwf) as Hlen_tr; fold N in Hlen_tr.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    pose proof (cwf_len_vreason _ _ Hcwf) as Hlen_vr; fold N in Hlen_vr.
    pose proof (cwf_len_control _ _ Hcwf) as Hlen_ct; fold N in Hlen_ct.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hdb_cnt.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hdb_ccap.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hdb_lcnt.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hdb_lcap.
    pose proof (dbwf_len_off _ _ _ Hdbwf) as Hlen_off.
    pose proof (dbwf_len_len _ _ _ Hdbwf) as Hlen_len.
    pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hlen_lits.
    unfold m_inc_trace_marked.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf & HQ)".
    (* `int zero = 0; int one = 1; int idx = k->trail_sz;` *)
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (zero_p) "Hzero".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
    iEval (unfold coreR) in "Hcore".
    iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [reflexivity|].
    iIntros (idx_p) "Hk Hst Hkst Hts Hidx".
    set (I_outer := fun (fuel : nat) =>
      (Exists (idx : Z) (vseen_cur failed_cur : list Z),
         [| fuel = Z.to_nat idx /\
            TraceMarkedInv kd A_cur Goal_V idx vseen_cur failed_cur |] **
         denoteModule inc_tu **
         idx_p  |-> primR Tint 1$m (Vint idx) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         zero_p |-> primR Tint 1$m (Vint 0) **
         this |-> structR inc_cls qs$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         kp |-> structR kernel_cls qks$m **
         coreR kp qcore c **
         dbR kp qdb db **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) **
         int_arrR 1 vseen_p vseen_cur **
         this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
         int_arrR 1 failed_p failed_cur **
         (Forall (rp : ptr) (failed_fin : list Z),
            [| Z.of_nat (length failed_fin) = 2 * N + 2 /\
               List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
               (forall s : Z, 0 <= s < 2 * N + 2 ->
                  z_nth failed_fin s 0 <> 0 ->
                  exists a : Z, In a A_cur /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
               (forall V : SatModel.valuation,
                  SatModel.sat_cnf V (F_irred_of kd) ->
                  (forall a : Z, In a A_cur ->
                     z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                     SatModel.eval_lit V a = true) ->
                  Goal_V V) |] -*
            this |-> structR inc_cls qs$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
            kp |-> structR kernel_cls qks$m -*
            coreR kp qcore c -*
            dbR kp qdb db -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) -*
            int_arrR 1 vseen_p kd.(kd_heur).(l_vseen) -*
            this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) -*
            int_arrR 1 failed_p failed_fin -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_outer (Z.to_nat c.(kc_trail_sz))
              with "[Hidx Hone Hzero Hst Hk Hkst Hm Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hdb Hpvs Hlvs Hpf Hlf HQ]").
    - (* Base `fuel = 0`: `idx = 0` *)
      unfold I_outer.
      iDestruct 1 as (idx0 vseen_fin failed_fin [Hf0 Htmi0])
        "(#Hmod0 & Hidx & Hone & Hzero & Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf & HQ)".
      pose proof (tmi_idx_bnd _ _ _ _ _ _ Htmi0) as Hidx0_b; fold c in Hidx0_b.
      replace idx0 with 0 in * by lia.
      destruct (trace_marked_inv_at_0 F_orig kd A_cur Goal_V vseen_fin failed_fin Hkinv Htmi0)
        as [-> Hfin_props].
      iStep (wp_cmp_local_const inc_tu _ Bgt "idx"%pstring idx_p 1 0 0 false) with "Hidx";
        [reflexivity | exact int_bound_0 | exact int_bound_0 | solve_cmp |].
      iIntros (ft0 Hft0) "Hidx". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim idx_p 0); [exact Logic.I | iFrame "Hidx"].
      iApply (Kdel_int_elim one_p 1); [exact Logic.I | iFrame "Hone"].
      iApply (Kdel_int_elim zero_p 0); [exact Logic.I | iFrame "Hzero"].
      iApply (Kmeth_void_normal Q
                (this |-> structR inc_cls qs$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 kp |-> structR kernel_cls qks$m **
                 coreR kp qcore c ** dbR kp qdb db **
                 kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) **
                 int_arrR 1 vseen_p kd.(kd_heur).(l_vseen) **
                 this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
                 int_arrR 1 failed_p failed_fin)
                with "[Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf HQ]").
      iSplitR "HQ"; [iFrame|].
      iIntros (rp) "(Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf) Hrp".
      iApply ("HQ" $! rp failed_fin with "[%] Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf Hrp").
      exact Hfin_props.
    - (* Step `fuel = S rem`: `idx0 = idx + 1`, `0 <= idx < c.(kc_trail_sz)` *)
      intros rem. unfold I_outer.
      iDestruct 1 as (idx0 vseen0 failed0 [Hrem Htmi])
        "(#Hmod0 & Hidx & Hone & Hzero & Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf & HQ)".
      pose proof (tmi_idx_bnd _ _ _ _ _ _ Htmi) as Hidx0_b; fold c in Hidx0_b.
      assert (Hidx0_pos : 1 <= idx0 <= c.(kc_trail_sz)) by lia.
      set (idx := idx0 - 1).
      assert (Hidx : 0 <= idx < c.(kc_trail_sz)) by (unfold idx; lia).
      assert (Hidx0_eq : idx0 = idx + 1) by (unfold idx; lia).
      rewrite Hidx0_eq in Htmi.
      assert (Hidx0_ib : int_bound idx0) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hidx_ib : int_bound idx) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_local_const inc_tu _ Bgt "idx"%pstring idx_p 1 idx0 0 true) with "Hidx";
        [reflexivity | exact Hidx0_ib | exact int_bound_0 | solve_cmp |].
      iIntros (ft_c Hft_c) "Hidx". iExists true. iSplitR; [done|].
      (* `idx = idx - 1;` *)
      iStep (wp_stmt_op_local_const inc_tu _ "idx"%pstring Bsub _ _ idx_p idx0 1 idx) with "Hidx";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact Hidx0_ib | exact int_bound_1 | exact Hidx_ib | unfold idx; lia |].
      iIntros "Hidx".
      destruct (cwf_trail_entries _ _ Hcwf idx Hidx)
        as [tlit [Hlk_tlit [Hvtlit [_ [_ [Hvt_tv Htlvl_b]]]]]].
      pose proof (z_nth_lookup _ _ 0 _ (proj1 Hidx) Hlk_tlit) as Htlit_eq.
      set (tv := Z.abs tlit).
      change (SatModel.lit_var tlit) with tv in Hvt_tv, Htlvl_b.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvtlit) as Htv_b; change (SatModel.lit_var tlit) with tv in Htv_b.
      assert (Htlit_abs_ib : -2147483647 <= tlit <= 2147483647)
        by (destruct Hvtlit; unfold MAX_KERNEL_VARS in *; lia).
      pose proof (tmi_len_vseen _ _ _ _ _ _ Htmi) as Hlen_vs0; fold c N in Hlen_vs0.
      pose proof (tmi_ib_vseen _ _ _ _ _ _ Htmi) as Hib_vs0.
      set (sn := z_nth vseen0 tv 0).
      assert (Hlk_sn : vseen0 !! Z.to_nat tv = Some sn) by (apply lookup_lt_z_nth; lia).
      pose proof (Forall_lookup_Z _ _ _ _ Hib_vs0 Hlk_sn) as Hsn_or; cbv beta in Hsn_or.
      assert (Hsn_ib : int_bound sn) by (unfold int_bound; lia).
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct)".
      (* `int tlit = k->trail_buf[idx];` *)
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hptr Hltr Hidx";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_tlit |].
      iIntros (tlit_p) "Hk Hst Hkst Hptr Hltr Hidx Htlit".
      (* `int tv = k->abs_lit(tlit);` *)
      iStep wp_decl_k_abs_lit with "Hmod0 Hk Hst Hkst Htlit";
        [discriminate | reflexivity | reflexivity | exact Htlit_abs_ib |].
      iIntros (tv_p) "Hk Hst Hkst Htlit Htv"; fold tv.
      (* `int sn = k->var_seen[tv];` *)
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpvs Hlvs Htv";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_sn |].
      iIntros (sn_p) "Hk Hst Hkst Hpvs Hlvs Htv Hsn".
      (* `if (sn != 0)` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (sn <> 0))
                (sn_p |-> primR Tint 1$m (Vint sn))) with "Hsn";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hsn_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + (* `sn != 0`: *)
        iIntros (Hsn_nz_b) "Hsn". apply bool_decide_eq_true_1 in Hsn_nz_b.
        (* `k->var_seen[tv] = zero;` *)
        iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpvs Hlvs Htv Hzero";
          [reflexivity | reflexivity | reflexivity | lia | exact Hlk_sn |].
        iIntros "Hk Hst Hkst Hpvs Hlvs Htv Hzero".
        set (vseen1 := <[Z.to_nat tv := 0]> vseen0).
        set (tlvl := vlevel_of_core c tv).
        assert (Hlk_tlvl : c.(l_vlevel) !! Z.to_nat tv = Some tlvl).
        { unfold tlvl, vlevel_of_core; fold N.
          replace ((1 <=? tv) && (tv <=? N)) with true by lia.
          apply lookup_lt_z_nth; lia. }
        assert (Htlvl_ib : int_bound tlvl) by (unfold tlvl, int_bound, MAX_KERNEL_VARS in *; lia).
        (* `int tlvl = k->var_level[tv];` *)
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplvl Hllvl Htv";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_tlvl |].
        iIntros (tlvl_p) "Hk Hst Hkst Hplvl Hllvl Htv Htlvl".
        (* `if (tlvl > 0)` *)
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (0 < tlvl))
                  (tlvl_p |-> primR Tint 1$m (Vint tlvl))) with "Htlvl";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | exact Htlvl_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * (* `tlvl > 0`: *)
          iIntros (Htlvl_pos_b) "Htlvl". apply bool_decide_eq_true_1 in Htlvl_pos_b.
          set (rcid := vreason_of_core c tv).
          assert (Hlk_rcid : c.(l_vreason) !! Z.to_nat tv = Some rcid)
            by (unfold rcid, vreason_of_core; apply lookup_lt_z_nth; lia).
          pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vreason _ _ Hcwf) Hlk_rcid) as Hrc_or; cbv beta in Hrc_or.
          assert (Hrc_ib : int_bound rcid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
          (* `int rcid = k->var_reason[tv];` *)
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpvr Hlvr Htv";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_rcid |].
          iIntros (rcid_p) "Hk Hst Hkst Hpvr Hlvr Htv Hrcid".
          (* `if (rcid >= 0)` *)
          iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (0 <= rcid))
                    (rcid_p |-> primR Tint 1$m (Vint rcid))) with "Hrcid";
            [intros Kc; apply wp_cmp_local_const;
               [reflexivity | exact Hrc_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `rcid >= 0`: scan reason clause `j = 0 .. rlen - 1` *)
             iIntros (Hrc_ge_b) "Hrcid". apply bool_decide_eq_true_1 in Hrc_ge_b.
             destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu) as [_ [_ Hreas]].
             pose proof (Hreas idx Hidx) as Hr_idx; cbv zeta in Hr_idx;
               fold c db in Hr_idx; rewrite Htlit_eq in Hr_idx;
               change (SatModel.lit_var tlit) with tv in Hr_idx; fold tlvl in Hr_idx.
             pose proof (Hr_idx Htlvl_pos_b) as Hr_act; fold rcid in Hr_act.
             replace (0 <=? rcid) with true in Hr_act by lia.
             destruct Hr_act as [Hrc_bnd [Hrc_g _]].
             destruct (dbwf_active _ _ _ Hdbwf rcid Hrc_bnd Hrc_g) as [Hroff_b [Hrlen_b [Hrend_b Hcl_v]]].
             set (roff := z_nth db.(l_cl_off) rcid 0) in *.
             set (rlen := z_nth db.(l_cl_len) rcid 0) in *.
             assert (Hlk_roff : db.(l_cl_off) !! Z.to_nat rcid = Some roff) by (apply lookup_lt_z_nth; lia).
             assert (Hlk_rlen : db.(l_cl_len) !! Z.to_nat rcid = Some rlen) by (apply lookup_lt_z_nth; lia).
             assert (Hroff_ib : int_bound roff) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
             assert (Hrlen_ib : int_bound rlen) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
             iEval (unfold dbR) in "Hdb".
             iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hrcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_roff |].
             iIntros (roff_p) "Hk Hst Hkst Hpoff Hloff Hrcid Hroff".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hrcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_rlen |].
             iIntros (rlen_p) "Hk Hst Hkst Hplen Hllen Hrcid Hrlen".
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (j_p) "Hj".
             set (I_j := fun (rem_j : nat) =>
               (Exists (j : Z) (vs_j : list Z),
                  [| j = rlen - Z.of_nat rem_j /\ 0 <= j <= rlen /\
                     Z.of_nat (length vs_j) = N + 1 /\
                     List.Forall (fun z : Z => z = 0 \/ z = 1) vs_j /\
                     (forall u : Z, 0 <= u <= N ->
                        z_nth vs_j u 0 <> 0 ->
                        (u <> tv /\ z_nth vseen0 u 0 <> 0) \/
                        (exists q : Z, In q (clause_of_db db rcid) /\ SatModel.lit_var q = u /\ u <> tv)) /\
                     (forall u : Z, 0 <= u <= N -> u <> tv ->
                        z_nth vseen0 u 0 <> 0 -> z_nth vs_j u 0 <> 0) /\
                     (forall k : Z, 0 <= k < j ->
                        let ql := z_nth db.(l_db_lits) (roff + k) 0 in
                        SatModel.lit_var ql <> tv ->
                        0 < vlevel_of_core c (SatModel.lit_var ql) ->
                        z_nth vs_j (SatModel.lit_var ql) 0 <> 0) |] **
                  denoteModule inc_tu **
                  j_p    |-> primR Tint 1$m (Vint j) **
                  rlen_p |-> primR Tint 1$m (Vint rlen) **
                  roff_p |-> primR Tint 1$m (Vint roff) **
                  tv_p   |-> primR Tint 1$m (Vint tv) **
                  one_p  |-> primR Tint 1$m (Vint 1) **
                  this |-> structR inc_cls qs$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                  kp |-> structR kernel_cls qks$m **
                  kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vlevel)) **
                  int_arrR qcore c.(p_vlevel) c.(l_vlevel) **
                  kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_db_lits)) **
                  int_arrR qdb db.(p_db_lits) db.(l_db_lits) **
                  kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) **
                  int_arrR 1 vseen_p vs_j)%I).
             (* Frame out everything untouched by inner `j` loop using `wp_block_while_fuel`: *)
             set (Post_j :=
               (rcid_p |-> primR Tint 1$m (Vint rcid) **
                tlvl_p |-> primR Tint 1$m (Vint tlvl) **
                sn_p   |-> primR Tint 1$m (Vint sn) **
                tlit_p |-> primR Tint 1$m (Vint tlit) **
                idx_p  |-> primR Tint 1$m (Vint idx) **
                zero_p |-> primR Tint 1$m (Vint 0) **
                kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qcore$m (Vint N) **
                kp ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool qcore$m (Vbool c.(kc_unsat)) **
                kp ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_level)) **
                kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_trail_sz)) **
                kp ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_propagated)) **
                kp ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_eliminated_vars)) **
                kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vals)) **
                kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vtrail)) **
                kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vreason)) **
                kp ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vphase)) **
                kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_velim)) **
                kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_trail)) **
                kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_control)) **
                int_arrR qcore c.(p_vals) c.(l_vals) **
                int_arrR qcore c.(p_vtrail) c.(l_vtrail) **
                int_arrR qcore c.(p_vreason) c.(l_vreason) **
                int_arrR qcore c.(p_vphase) c.(l_vphase) **
                int_arrR qcore c.(p_velim) c.(l_velim) **
                int_arrR qcore c.(p_trail) c.(l_trail) **
                int_arrR qcore c.(p_control) c.(l_control) **
                kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_num_clauses)) **
                kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_clause_cap)) **
                kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_num_lits)) **
                kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_lits_cap)) **
                kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_off)) **
                kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_len)) **
                kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_red)) **
                kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_garb)) **
                kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_glue)) **
                kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_pos)) **
                kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_remap)) **
                int_arrR qdb db.(p_cl_off) db.(l_cl_off) **
                int_arrR qdb db.(p_cl_len) db.(l_cl_len) **
                int_arrR qdb db.(p_cl_red) db.(l_cl_red) **
                int_arrR qdb db.(p_cl_garb) db.(l_cl_garb) **
                int_arrR qdb db.(p_cl_glue) db.(l_cl_glue) **
                int_arrR qdb db.(p_cl_pos) db.(l_cl_pos) **
                int_arrR qdb db.(p_remap) db.(l_remap) **
                this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
                int_arrR 1 failed_p failed0)%I).
             set (I_j_full := fun (rem_j : nat) => (I_j rem_j ** Post_j **
               (Forall (rp : ptr) (failed_fin : list Z),
                  [| Z.of_nat (length failed_fin) = 2 * N + 2 /\
                     List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
                     (forall s : Z, 0 <= s < 2 * N + 2 ->
                        z_nth failed_fin s 0 <> 0 ->
                        exists a : Z, In a A_cur /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
                     (forall V : SatModel.valuation,
                        SatModel.sat_cnf V (F_irred_of kd) ->
                        (forall a : Z, In a A_cur ->
                           z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                           SatModel.eval_lit V a = true) ->
                        Goal_V V) |] -*
                  this |-> structR inc_cls qs$m -*
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                  kp |-> structR kernel_cls qks$m -*
                  coreR kp qcore c -*
                  dbR kp qdb db -*
                  kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) -*
                  int_arrR 1 vseen_p kd.(kd_heur).(l_vseen) -*
                  this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) -*
                  int_arrR 1 failed_p failed_fin -*
                  rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_j_full (Z.to_nat rlen)
                       with "[Hj Hrlen Hroff Htv Hone Hst Hk Hkst Hplvl Hllvl Hplits Hllits Hpvs Hlvs Hrcid Htlvl Hsn Htlit Hidx Hzero Hm Hu Hl Hts Hprp Hel Hpvals Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hpf Hlf HQ]").
             ++ (* Base `rem_j = 0`: `j = rlen` *)
                unfold I_j_full, I_j, Post_j.
                iDestruct 1 as "((%j & %vs_fin & [%Hj_eq [%Hj_b [%Hlvs_f [%Hibvs_f [%Hsrc_f [%Hmono_f %Hnew_f]]]]]] & #Hmod_j & Hj & Hrlen & Hroff & Htv & Hone & Hst & Hk & Hkst & Hplvl & Hllvl & Hplits & Hllits & Hpvs & Hlvs) & (Hrcid & Htlvl & Hsn & Htlit & Hidx & Hzero & Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hpf & Hlf) & HQ)".
                replace j with rlen in * by lia.
                iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "rlen"%pstring j_p rlen_p 1 1 rlen rlen false)
                  with "Hj Hrlen";
                  [reflexivity | reflexivity | exact Hrlen_ib | exact Hrlen_ib | solve_cmp |].
                iIntros (ft_j0 Hft_j0) "[Hj Hrlen]". iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim j_p rlen); [exact Logic.I | iFrame "Hj"].
                iApply (Kdel_int_elim rlen_p rlen); [exact Logic.I | iFrame "Hrlen"].
                iApply (Kdel_int_elim roff_p roff); [exact Logic.I | iFrame "Hroff"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim rcid_p rcid); [exact Logic.I | iFrame "Hrcid"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim tlvl_p tlvl); [exact Logic.I | iFrame "Htlvl"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim sn_p sn); [exact Logic.I | iFrame "Hsn"].
                iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
                iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                iApply Kloop_elim_normal. iNext.
                assert (Htmi' : TraceMarkedInv kd A_cur Goal_V idx vs_fin failed0).
                { apply (trace_marked_step_reason_clause F_orig kd A_cur Goal_V idx rcid vseen0 vs_fin failed0
                           Hkinv Hnu Hidx Htmi);
                    [fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Htlvl_pos_b |
                     fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; reflexivity |
                     exact Hrc_ge_b | exact Hlvs_f | exact Hibvs_f |
                     fold c db; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Hsrc_f |
                     fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Hmono_f |].
                  fold c db; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv.
                  intros q Hq_in Hqv_ne Hqlvl_pos.
                  unfold clause_of_db in Hq_in; fold roff rlen in Hq_in.
                  apply In_iff_lookup in Hq_in as [kn Hkn].
                  unfold z_slice in Hkn; apply lookup_take_Some in Hkn as [Hkn_d Hkn_lt].
                  rewrite lookup_drop in Hkn_d.
                  set (k := Z.of_nat kn).
                  replace (Z.to_nat roff + kn)%nat with (Z.to_nat (roff + k)) in Hkn_d by (unfold k; lia).
                  pose proof (z_nth_lookup _ (roff + k) 0 _ ltac:(unfold k; lia) Hkn_d) as Hzk.
                  pose proof (Hnew_f k ltac:(unfold k; lia)) as Hk_new; cbv zeta in Hk_new.
                  rewrite Hzk in Hk_new. exact (Hk_new Hqv_ne Hqlvl_pos). }
                unfold I_outer, coreR, dbR.
                iExists idx, vs_fin, failed0. iFrame "Hmod_j". iFrame. iPureIntro.
                exact (conj (ltac:(lia)) Htmi').
             ++ (* Step `rem_j = S rem_j'`: `0 <= j < rlen` *)
                intros rem_j'. unfold I_j_full, I_j.
                iDestruct 1 as "((%j & %vs_j & [%Hj_eq [%Hj_b [%Hlvs_j [%Hibvs_j [%Hsrc_j [%Hmono_j %Hnew_j]]]]]] & #Hmod_j & Hj & Hrlen & Hroff & Htv & Hone & Hst & Hk & Hkst & Hplvl & Hllvl & Hplits & Hllits & Hpvs & Hlvs) & Hpost_j & HQ)".
                assert (Hj_lt : 0 <= j < rlen) by lia.
                assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                set (p := roff + j).
                assert (Hp_ib : int_bound p) by (unfold p, int_bound, MAX_ARENA_CAP in *; lia).
                set (qlit := z_nth db.(l_db_lits) p 0).
                assert (Hlk_qlit : db.(l_db_lits) !! Z.to_nat p = Some qlit)
                  by (unfold p; apply lookup_lt_z_nth; lia).
                assert (Hin_qlit : In qlit (clause_of_db db rcid))
                  by (unfold clause_of_db; fold roff rlen; exact (lookup_in_z_slice _ roff rlen j qlit Hroff_b Hj_lt Hlk_qlit)).
                pose proof Hcl_v as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
                pose proof (proj1 (Hcl_vf qlit Hin_qlit)) as Hv_qlit.
                set (qv := Z.abs qlit).
                pose proof (CdclModel.valid_lit_n_var _ _ Hv_qlit) as Hqv_b; change (SatModel.lit_var qlit) with qv in Hqv_b.
                assert (Hqlit_abs_ib : -2147483647 <= qlit <= 2147483647)
                  by (destruct Hv_qlit; unfold MAX_KERNEL_VARS in *; lia).
                assert (Hqv_ib : int_bound qv) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Htv_ib : int_bound tv) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "rlen"%pstring j_p rlen_p 1 1 j rlen true)
                  with "Hj Hrlen";
                  [reflexivity | reflexivity | exact Hj_ib | exact Hrlen_ib | solve_cmp |].
                iIntros (ft_jc Hft_jc) "[Hj Hrlen]". iExists true. iSplitR; [done|].
                (* `int p = roff + j;` *)
                iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "roff"%pstring "j"%pstring Badd _ _ roff_p j_p 1 1 roff j p)
                  with "Hroff Hj";
                  [discriminate | discriminate | reflexivity | reflexivity | exact Hroff_ib | exact Hj_ib | exact Hp_ib | reflexivity |].
                iIntros (p_p) "Hroff Hj Hp".
                (* `int qlit = k->db_lits[p];` *)
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hp";
                  [discriminate | reflexivity | reflexivity | unfold p; lia | exact Hlk_qlit |].
                iIntros (qlit_p) "Hk Hst Hkst Hplits Hllits Hp Hqlit".
                (* `int qv = k->abs_lit(qlit);` *)
                iStep wp_decl_k_abs_lit with "Hmod_j Hk Hst Hkst Hqlit";
                  [discriminate | reflexivity | reflexivity | exact Hqlit_abs_ib |].
                iIntros (qv_p) "Hk Hst Hkst Hqlit Hqv"; fold qv.
                (* `if (qv != tv)` *)
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (qv <> tv))
                          (qv_p |-> primR Tint 1$m (Vint qv) ** tv_p |-> primR Tint 1$m (Vint tv)))
                  with "Hqv Htv";
                  [intros Kc; apply wp_cmp_locals;
                     [reflexivity | reflexivity | exact Hqv_ib | exact Htv_ib | solve_cmp] |].
                iSplit.
                ** iIntros (Hqv_ne_b) "[Hqv Htv]". apply bool_decide_eq_true_1 in Hqv_ne_b.
                   set (qlvl := vlevel_of_core c qv).
                   assert (Hlk_qlvl : c.(l_vlevel) !! Z.to_nat qv = Some qlvl).
                   { unfold qlvl, vlevel_of_core; fold N.
                     replace ((1 <=? qv) && (qv <=? N)) with true by lia.
                     apply lookup_lt_z_nth; lia. }
                   pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vlevel _ _ Hcwf) Hlk_qlvl) as Hqlvl_b; cbv beta in Hqlvl_b.
                   assert (Hqlvl_ib : int_bound qlvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   (* `int qlvl = k->var_level[qv];` *)
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplvl Hllvl Hqv";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_qlvl |].
                   iIntros (qlvl_p) "Hk Hst Hkst Hplvl Hllvl Hqv Hqlvl".
                   (* `if (qlvl > 0)` *)
                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (0 < qlvl))
                             (qlvl_p |-> primR Tint 1$m (Vint qlvl))) with "Hqlvl";
                     [intros Kc; apply wp_cmp_local_const;
                        [reflexivity | exact Hqlvl_ib | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (Hqlvl_pos_b) "Hqlvl". apply bool_decide_eq_true_1 in Hqlvl_pos_b.
                       destruct (lookup_lt_is_Some_2 vs_j (Z.to_nat qv) ltac:(lia)) as [old_qv Hlk_vsq].
                       iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpvs Hlvs Hqv Hone";
                         [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vsq |].
                       iIntros "Hk Hst Hkst Hpvs Hlvs Hqv Hone".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                       iApply Kseq_elim_normal.
                       iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
                         [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                       iIntros "Hj". iApply wp_block_nil.
                       iApply (Kdel_int_elim qv_p qv); [exact Logic.I | iFrame "Hqv"].
                       iApply (Kdel_int_elim qlit_p qlit); [exact Logic.I | iFrame "Hqlit"].
                       iApply (Kdel_int_elim p_p p); [exact Logic.I | iFrame "Hp"].
                       iApply Kloop_elim_normal. iNext.
                       unfold I_j_full, I_j. iFrame "Hpost_j HQ Hmod_j".
                       iExists (j + 1), (<[Z.to_nat qv := 1]> vs_j). iFrame. iPureIntro.
                       split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvs_j |
                         split; [apply Forall_insert_Z; [exact Hibvs_j | right; reflexivity] | split]]]].
                       +++ intros u Hu Hnz_u.
                           destruct (Z.eq_dec u qv) as [-> | Hu_ne].
                           *** right; exists qlit; exact (conj Hin_qlit (conj eq_refl Hqv_ne_b)).
                           *** rewrite z_nth_insert_ne in Hnz_u; [exact (Hsrc_j u Hu Hnz_u) | lia..].
                       +++ split.
                           *** intros u Hu Hu_tv Hnz0.
                               destruct (Z.eq_dec u qv) as [-> | Hu_ne];
                                 [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hmono_j u Hu Hu_tv Hnz0) | lia..]].
                           *** intros k Hk. cbv zeta.
                               destruct (Z.eq_dec k j) as [-> | Hk_ne].
                               ---- fold p qlit; change (SatModel.lit_var qlit) with qv.
                                    intros _ _; rewrite z_nth_insert_eq; lia.
                               ---- intros Hkv_tv Hklvl_pos.
                                    pose proof (Hnew_j k ltac:(lia) Hkv_tv Hklvl_pos) as Hprev.
                                    destruct (Z.eq_dec (SatModel.lit_var (z_nth db.(l_db_lits) (roff + k) 0)) qv) as [-> | Hne_q];
                                      [rewrite z_nth_insert_eq; lia |
                                       rewrite z_nth_insert_ne; [exact Hprev | lia |
                                         pose proof (Forall_z_nth int_bound db.(l_db_lits) (roff + k) 0 (dbwf_ib_lits _ _ _ Hdbwf) ltac:(lia));
                                         unfold SatModel.lit_var; lia | exact (not_eq_sym Hne_q)]].
                   --- iIntros (Hqlvl_le_b) "Hqlvl". apply bool_decide_eq_false_1 in Hqlvl_le_b.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                       iApply Kseq_elim_normal.
                       iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
                         [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                       iIntros "Hj". iApply wp_block_nil.
                       iApply (Kdel_int_elim qv_p qv); [exact Logic.I | iFrame "Hqv"].
                       iApply (Kdel_int_elim qlit_p qlit); [exact Logic.I | iFrame "Hqlit"].
                       iApply (Kdel_int_elim p_p p); [exact Logic.I | iFrame "Hp"].
                       iApply Kloop_elim_normal. iNext.
                       unfold I_j_full, I_j. iFrame "Hpost_j HQ Hmod_j".
                       iExists (j + 1), vs_j. iFrame. iPureIntro.
                       split; [lia | split; [lia | split; [exact Hlvs_j | split; [exact Hibvs_j |
                         split; [exact Hsrc_j | split; [exact Hmono_j |]]]]]].
                       intros k Hk; cbv zeta.
                       destruct (Z.eq_dec k j) as [-> | Hk_ne].
                       +++ fold p qlit; change (SatModel.lit_var qlit) with qv; fold qlvl; lia.
                       +++ exact (Hnew_j k ltac:(lia)).
                ** iIntros (Hqv_eq_b) "[Hqv Htv]". apply bool_decide_eq_false_1 in Hqv_eq_b.
                   assert (Hqv_eq : qv = tv) by lia.
                   iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                   iIntros "Hj". iApply wp_block_nil.
                   iApply (Kdel_int_elim qv_p qv); [exact Logic.I | iFrame "Hqv"].
                   iApply (Kdel_int_elim qlit_p qlit); [exact Logic.I | iFrame "Hqlit"].
                   iApply (Kdel_int_elim p_p p); [exact Logic.I | iFrame "Hp"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_j_full, I_j. iFrame "Hpost_j HQ Hmod_j".
                   iExists (j + 1), vs_j. iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [exact Hlvs_j | split; [exact Hibvs_j |
                     split; [exact Hsrc_j | split; [exact Hmono_j |]]]]]].
                   intros k Hk; cbv zeta.
                   destruct (Z.eq_dec k j) as [-> | Hk_ne];
                     [fold p qlit; change (SatModel.lit_var qlit) with qv; intros Hbad; congruence |
                      exact (Hnew_j k ltac:(lia))].
             ++ (* Establish `I_j_full` at `j = 0`, `vs_j = vseen1` *)
                unfold I_j_full, I_j, Post_j, vseen1. iFrame "Hmod0 HQ".
                iSplitL "Hj Hrlen Hroff Htv Hone Hst Hk Hkst Hplvl Hllvl Hplits Hllits Hpvs Hlvs".
                { iExists 0, (<[Z.to_nat tv := 0]> vseen0). iFrame. iPureIntro.
                  split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_vs0 |
                    split; [apply Forall_insert_Z; [exact Hib_vs0 | left; reflexivity] | split]]]].
                  - intros u Hu Hnz. left.
                    destruct (Z.eq_dec u tv) as [-> | Hne];
                      [rewrite z_nth_insert_eq in Hnz; [congruence | lia] |
                       rewrite z_nth_insert_ne in Hnz; [exact (conj Hne Hnz) | lia..]].
                  - split; [|intros k Hk; lia].
                    intros u Hu Hne Hnz0. rewrite z_nth_insert_ne; [exact Hnz0 | lia..]. }
                iFrame.
          -- (* `rcid < 0`: decision or root/decision-entailed literal *)
             iIntros (Hrc_lt_b) "Hrcid". apply bool_decide_eq_false_1 in Hrc_lt_b.
             assert (Hrc_lt : rcid < 0) by lia.
             set (cpos := control_of_core c tlvl).
             assert (Hlk_cpos : c.(l_control) !! Z.to_nat tlvl = Some cpos)
               by (unfold cpos, control_of_core; apply lookup_lt_z_nth; lia).
             destruct (cwf_control_levels _ _ Hcwf tlvl ltac:(lia)) as [Hcpos_b _]; fold cpos in Hcpos_b.
             assert (Hcpos_ib : int_bound cpos) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             (* `int cpos = k->control_buf[tlvl];` *)
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpct Hlct Htlvl";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_cpos |].
             iIntros (cpos_p) "Hk Hst Hkst Hpct Hlct Htlvl Hcpos".
             (* `if (idx == cpos)` *)
             iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (idx = cpos))
                       (idx_p |-> primR Tint 1$m (Vint idx) ** cpos_p |-> primR Tint 1$m (Vint cpos)))
               with "Hidx Hcpos";
               [intros Kc; apply wp_cmp_locals;
                  [reflexivity | reflexivity | exact Hidx_ib | exact Hcpos_ib | solve_cmp] |].
             iSplit.
             ++ (* `idx == cpos`: mark `tlit` directly in `failed_buf` *)
                iIntros (Hidx_cpos_b) "[Hidx Hcpos]". apply bool_decide_eq_true_1 in Hidx_cpos_b.
                assert (Htlit_li_ib : -1073741823 <= tlit <= 1073741823)
                  by (destruct Hvtlit; unfold MAX_KERNEL_VARS in *; lia).
                set (fslot := CdclModel.model_lit_index tlit).
                pose proof (CdclModel.model_lit_index_bounds _ _ Hvtlit) as Hfs_b; fold N fslot in Hfs_b.
                pose proof (tmi_len_failed _ _ _ _ _ _ Htmi) as Hlen_f0; fold c N in Hlen_f0.
                destruct (lookup_lt_is_Some_2 failed0 (Z.to_nat fslot) ltac:(lia)) as [old_fs Hlk_fs].
                iStep wp_decl_k_lit_index with "Hmod0 Hk Hst Hkst Htlit";
                  [discriminate | reflexivity | reflexivity | exact Htlit_li_ib |].
                iIntros (fslot_p) "Hk Hst Hkst Htlit Hfslot"; fold fslot.
                iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpf Hlf Hst Hfslot Hone";
                  [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_fs |].
                iIntros "Hpf Hlf Hst Hfslot Hone".
                iApply wp_block_nil.
                iApply (Kdel_int_elim fslot_p fslot); [exact Logic.I | iFrame "Hfslot"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim cpos_p cpos); [exact Logic.I | iFrame "Hcpos"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim rcid_p rcid); [exact Logic.I | iFrame "Hrcid"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim tlvl_p tlvl); [exact Logic.I | iFrame "Htlvl"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim sn_p sn); [exact Logic.I | iFrame "Hsn"].
                iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
                iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                iApply Kloop_elim_normal. iNext.
                assert (Htmi' : TraceMarkedInv kd A_cur Goal_V idx vseen1 (<[Z.to_nat fslot := 1]> failed0)).
                { unfold vseen1, fslot, tv; change (Z.abs tlit) with (SatModel.lit_var tlit);
                  rewrite -Htlit_eq; unfold c.
                  apply (trace_marked_step_decision_eq _ kd A_cur Goal_V al idx vseen0 failed0
                           Hcwf Hlvl_al Hass_lvl Hidx Htmi);
                    [fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Htlvl_pos_b |
                     fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; fold tlvl cpos; exact Hidx_cpos_b]. }
                unfold I_outer, coreR.
                iExists idx, vseen1, (<[Z.to_nat fslot := 1]> failed0).
                iFrame "Hmod0". iFrame. iPureIntro.
                exact (conj (ltac:(lia)) Htmi').
             ++ (* `idx != cpos`: mark all decisions `dl = 1 .. tlvl` in `failed_buf` *)
                iIntros (Hidx_ne_b) "[Hidx Hcpos]". apply bool_decide_eq_false_1 in Hidx_ne_b.
                pose proof (tmi_len_failed _ _ _ _ _ _ Htmi) as Hlen_f0; fold c N in Hlen_f0.
                pose proof (tmi_ib_failed _ _ _ _ _ _ Htmi) as Hib_f0.
                pose proof (tmi_failed_in_A _ _ _ _ _ _ Htmi) as HfinA0; fold c N in HfinA0.
                iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (dl_p) "Hdl".
                set (I_dl := fun (rem_d : nat) =>
                  (Exists (dl : Z) (f_cur : list Z),
                     [| dl = tlvl + 1 - Z.of_nat rem_d /\ 1 <= dl <= tlvl + 1 /\
                        Z.of_nat (length f_cur) = 2 * N + 2 /\
                        List.Forall (fun z : Z => z = 0 \/ z = 1) f_cur /\
                        (forall s : Z, 0 <= s < 2 * N + 2 ->
                           z_nth f_cur s 0 <> 0 ->
                           exists a : Z, In a A_cur /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
                        (forall s : Z, 0 <= s < 2 * N + 2 ->
                           z_nth failed0 s 0 <> 0 -> z_nth f_cur s 0 <> 0) /\
                        (forall d : Z, 1 <= d < dl ->
                           let dl_lit := z_nth c.(l_trail) (control_of_core c d) 0 in
                           In dl_lit A_cur /\ z_nth f_cur (CdclModel.model_lit_index dl_lit) 0 <> 0) |] **
                     denoteModule inc_tu **
                     dl_p   |-> primR Tint 1$m (Vint dl) **
                     tlvl_p |-> primR Tint 1$m (Vint tlvl) **
                     one_p  |-> primR Tint 1$m (Vint 1) **
                     this |-> structR inc_cls qs$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                     kp |-> structR kernel_cls qks$m **
                     kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_trail)) **
                     kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_control)) **
                     int_arrR qcore c.(p_trail) c.(l_trail) **
                     int_arrR qcore c.(p_control) c.(l_control) **
                     this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
                     int_arrR 1 failed_p f_cur)%I).
                set (Post_dl :=
                  (cpos_p |-> primR Tint 1$m (Vint cpos) **
                   rcid_p |-> primR Tint 1$m (Vint rcid) **
                   sn_p   |-> primR Tint 1$m (Vint sn) **
                   tv_p   |-> primR Tint 1$m (Vint tv) **
                   tlit_p |-> primR Tint 1$m (Vint tlit) **
                   idx_p  |-> primR Tint 1$m (Vint idx) **
                   zero_p |-> primR Tint 1$m (Vint 0) **
                   kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qcore$m (Vint N) **
                   kp ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool qcore$m (Vbool c.(kc_unsat)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_level)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_trail_sz)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_propagated)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint qcore$m (Vint c.(kc_eliminated_vars)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vals)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vlevel)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vtrail)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vreason)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_vphase)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) qcore$m (Vptr c.(p_velim)) **
                   int_arrR qcore c.(p_vals) c.(l_vals) **
                   int_arrR qcore c.(p_vlevel) c.(l_vlevel) **
                   int_arrR qcore c.(p_vtrail) c.(l_vtrail) **
                   int_arrR qcore c.(p_vreason) c.(l_vreason) **
                   int_arrR qcore c.(p_vphase) c.(l_vphase) **
                   int_arrR qcore c.(p_velim) c.(l_velim) **
                   dbR kp qdb db **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) **
                   int_arrR 1 vseen_p vseen1)%I).
                set (I_dl_full := fun (rem_d : nat) => (I_dl rem_d ** Post_dl **
                  (Forall (rp : ptr) (failed_fin : list Z),
                     [| Z.of_nat (length failed_fin) = 2 * N + 2 /\
                        List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
                        (forall s : Z, 0 <= s < 2 * N + 2 ->
                           z_nth failed_fin s 0 <> 0 ->
                           exists a : Z, In a A_cur /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
                        (forall V : SatModel.valuation,
                           SatModel.sat_cnf V (F_irred_of kd) ->
                           (forall a : Z, In a A_cur ->
                              z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                              SatModel.eval_lit V a = true) ->
                           Goal_V V) |] -*
                     this |-> structR inc_cls qs$m -*
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                     kp |-> structR kernel_cls qks$m -*
                     coreR kp qcore c -*
                     dbR kp qdb db -*
                     kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qpv$m (Vptr vseen_p) -*
                     int_arrR 1 vseen_p kd.(kd_heur).(l_vseen) -*
                     this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) -*
                     int_arrR 1 failed_p failed_fin -*
                     rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
                iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_dl_full (Z.to_nat tlvl)
                          with "[Hdl Htlvl Hone Hst Hk Hkst Hptr Hpct Hltr Hlct Hpf Hlf Hcpos Hrcid Hsn Htv Htlit Hidx Hzero Hm Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hdb Hpvs Hlvs HQ]").
                ** (* Base `rem_d = 0`: `dl = tlvl + 1` *)
                   unfold I_dl_full, I_dl, Post_dl.
                   iDestruct 1 as "((%dl & %f_fin & [%Hdl_eq [%Hdl_b [%Hlf_f [%Hibf_f [%HfinA_f [%Hmono_f %Hdecs_f]]]]]] & #Hmod_d & Hdl & Htlvl & Hone & Hst & Hk & Hkst & Hptr & Hpct & Hltr & Hlct & Hpf & Hlf) & (Hcpos & Hrcid & Hsn & Htv & Htlit & Hidx & Hzero & Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hdb & Hpvs & Hlvs) & HQ)".
                   replace dl with (tlvl + 1) in * by lia.
                   assert (Htlvl1_ib : int_bound (tlvl + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep (wp_cmp_locals inc_tu _ Ble "dl"%pstring "tlvl"%pstring dl_p tlvl_p 1 1 (tlvl + 1) tlvl false)
                     with "Hdl Htlvl";
                     [reflexivity | reflexivity | exact Htlvl1_ib | exact Htlvl_ib | solve_cmp |].
                   iIntros (ft_d0 Hft_d0) "[Hdl Htlvl]". iSplitR; [done|].
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim dl_p (tlvl + 1)); [exact Logic.I | iFrame "Hdl"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim cpos_p cpos); [exact Logic.I | iFrame "Hcpos"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim rcid_p rcid); [exact Logic.I | iFrame "Hrcid"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim tlvl_p tlvl); [exact Logic.I | iFrame "Htlvl"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim sn_p sn); [exact Logic.I | iFrame "Hsn"].
                   iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
                   iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                   iApply Kloop_elim_normal. iNext.
                   assert (Htmi' : TraceMarkedInv kd A_cur Goal_V idx vseen1 f_fin).
                   { unfold vseen1, tv; change (Z.abs tlit) with (SatModel.lit_var tlit);
                     rewrite -Htlit_eq; unfold c.
                     apply (trace_marked_step_decision_ne F_orig kd A_cur Goal_V al idx rcid
                              vseen0 failed0 f_fin Hkinv Hnu Hlvl_al Hidx Htmi);
                       [fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Htlvl_pos_b |
                        fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; reflexivity |
                        exact Hrc_lt |
                        fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; fold tlvl cpos; exact Hidx_ne_b |
                        exact Hlf_f | exact Hibf_f | exact HfinA_f | exact Hmono_f |].
                     fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; fold tlvl.
                     intros d Hd; exact (Hdecs_f d ltac:(lia)). }
                   unfold I_outer, coreR.
                   iExists idx, vseen1, f_fin. iFrame "Hmod_d". iFrame. iPureIntro.
                   exact (conj (ltac:(lia)) Htmi').
                ** (* Step `rem_d = S rem_d'`: `1 <= dl <= tlvl` *)
                   intros rem_d'. unfold I_dl_full, I_dl.
                   iDestruct 1 as "((%dl & %f_cur & [%Hdl_eq [%Hdl_b [%Hlf_c [%Hibf_c [%HfinA_c [%Hmono_c %Hdecs_c]]]]]] & #Hmod_d & Hdl & Htlvl & Hone & Hst & Hk & Hkst & Hptr & Hpct & Hltr & Hlct & Hpf & Hlf) & Hpost_d & HQ)".
                   assert (Hdl_le : 1 <= dl <= tlvl) by lia.
                   assert (Hdl_ib : int_bound dl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   assert (Hdl1_ib : int_bound (dl + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   set (dpos := control_of_core c dl).
                   assert (Hlk_dpos : c.(l_control) !! Z.to_nat dl = Some dpos)
                     by (unfold dpos, control_of_core; apply lookup_lt_z_nth; lia).
                   destruct (cwf_control_levels _ _ Hcwf dl ltac:(lia)) as [Hdpos_b _]; fold dpos in Hdpos_b.
                   destruct (cwf_trail_entries _ _ Hcwf dpos Hdpos_b)
                     as [dlit [Hlk_dlit [Hv_dlit _]]].
                   pose proof (z_nth_lookup _ _ 0 _ (proj1 Hdpos_b) Hlk_dlit) as Hdlit_eq.
                   assert (Hdlit_in_A : In dlit A_cur)
                     by (rewrite -Hdlit_eq; unfold dpos; apply Hass_lvl; lia).
                   assert (Hdlit_li_ib : -1073741823 <= dlit <= 1073741823)
                     by (destruct Hv_dlit; unfold MAX_KERNEL_VARS in *; lia).
                   set (fslot := CdclModel.model_lit_index dlit).
                   pose proof (CdclModel.model_lit_index_bounds _ _ Hv_dlit) as Hfs_b; fold N fslot in Hfs_b.
                   destruct (lookup_lt_is_Some_2 f_cur (Z.to_nat fslot) ltac:(lia)) as [old_fs Hlk_fs].
                   iStep (wp_cmp_locals inc_tu _ Ble "dl"%pstring "tlvl"%pstring dl_p tlvl_p 1 1 dl tlvl true)
                     with "Hdl Htlvl";
                     [reflexivity | reflexivity | exact Hdl_ib | exact Htlvl_ib | solve_cmp |].
                   iIntros (ft_dc Hft_dc) "[Hdl Htlvl]". iExists true. iSplitR; [done|].
                   (* `int dpos = k->control_buf[dl];` *)
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpct Hlct Hdl";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_dpos |].
                   iIntros (dpos_p) "Hk Hst Hkst Hpct Hlct Hdl Hdpos".
                   (* `int dlit = k->trail_buf[dpos];` *)
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hptr Hltr Hdpos";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_dlit |].
                   iIntros (dlit_p) "Hk Hst Hkst Hptr Hltr Hdpos Hdlit".
                   (* `int fslot = k->lit_index(dlit);` *)
                   iStep wp_decl_k_lit_index with "Hmod_d Hk Hst Hkst Hdlit";
                     [discriminate | reflexivity | reflexivity | exact Hdlit_li_ib |].
                   iIntros (fslot_p) "Hk Hst Hkst Hdlit Hfslot"; fold fslot.
                   (* `failed_buf[fslot] = one;` *)
                   iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpf Hlf Hst Hfslot Hone";
                     [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_fs |].
                   iIntros "Hpf Hlf Hst Hfslot Hone".
                   (* `dl = dl + 1;` *)
                   iStep (wp_stmt_op_local_const inc_tu _ "dl"%pstring Badd _ _ dl_p dl 1 (dl + 1)) with "Hdl";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hdl_ib | exact int_bound_1 | exact Hdl1_ib | reflexivity |].
                   iIntros "Hdl". iApply wp_block_nil.
                   iApply (Kdel_int_elim fslot_p fslot); [exact Logic.I | iFrame "Hfslot"].
                   iApply (Kdel_int_elim dlit_p dlit); [exact Logic.I | iFrame "Hdlit"].
                   iApply (Kdel_int_elim dpos_p dpos); [exact Logic.I | iFrame "Hdpos"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_dl_full, I_dl. iFrame "Hpost_d HQ Hmod_d".
                   iExists (dl + 1), (<[Z.to_nat fslot := 1]> f_cur). iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [rewrite length_insert; exact Hlf_c |
                     split; [apply Forall_insert_Z; [exact Hibf_c | right; reflexivity] | split]]]].
                   --- intros s Hs Hnz_s.
                       destruct (Z.eq_dec s fslot) as [-> | Hs_ne];
                         [exists dlit; exact (conj Hdlit_in_A (conj Hv_dlit eq_refl)) |
                          rewrite z_nth_insert_ne in Hnz_s; [exact (HfinA_c s Hs Hnz_s) | lia..]].
                   --- split.
                       +++ intros s Hs Hnz0.
                           destruct (Z.eq_dec s fslot) as [-> | Hs_ne];
                             [rewrite z_nth_insert_eq; lia |
                              rewrite z_nth_insert_ne; [exact (Hmono_c s Hs Hnz0) | lia..]].
                       +++ intros d Hd; cbv zeta.
                           destruct (Z.eq_dec d dl) as [-> | Hd_ne].
                           *** fold dpos; rewrite Hdlit_eq; fold fslot.
                               split; [exact Hdlit_in_A | rewrite z_nth_insert_eq; lia].
                           *** destruct (Hdecs_c d ltac:(lia)) as [Hd_in Hd_nz]; cbv zeta in Hd_in, Hd_nz.
                               split; [exact Hd_in|].
                               destruct (Z.eq_dec (CdclModel.model_lit_index (z_nth c.(l_trail) (control_of_core c d) 0)) fslot) as [-> | Hne_s];
                                 [rewrite z_nth_insert_eq; lia |].
                               destruct (cwf_control_levels _ _ Hcwf d ltac:(lia)) as [Hcd_d _].
                               destruct (cwf_trail_entries _ _ Hcwf (control_of_core c d) Hcd_d)
                                 as [dl_d [Hdl_d [Hv_d _]]].
                               pose proof (z_nth_lookup _ _ 0 _ (proj1 Hcd_d) Hdl_d) as Hd_eq.
                               pose proof (CdclModel.model_lit_index_bounds _ _ Hv_d).
                               rewrite z_nth_insert_ne; [exact Hd_nz | lia | rewrite Hd_eq; lia | exact (not_eq_sym Hne_s)].
                ** (* Establish `I_dl_full` at `dl = 1`, `f_cur = failed0` *)
                   unfold I_dl_full, I_dl, Post_dl. iFrame "Hmod0 HQ".
                   iSplitL "Hdl Htlvl Hone Hst Hk Hkst Hptr Hpct Hltr Hlct Hpf Hlf".
                   { iExists 1, failed0. iFrame. iPureIntro.
                     split; [lia | split; [lia | split; [exact Hlen_f0 | split; [exact Hib_f0 |
                       split; [exact HfinA0 | split; [intros; assumption | intros d Hd; lia]]]]]]. }
                   iFrame.
        * (* `tlvl <= 0` (hence `tlvl = 0`) *)
          iIntros (Htlvl_le_b) "Htlvl". apply bool_decide_eq_false_1 in Htlvl_le_b.
          assert (Htlvl0 : tlvl = 0) by lia.
          iApply wp_block_nil.
          iApply (Kdel_int_elim tlvl_p tlvl); [exact Logic.I | iFrame "Htlvl"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_int_elim sn_p sn); [exact Logic.I | iFrame "Hsn"].
          iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
          iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
          iApply Kloop_elim_normal. iNext.
          assert (Htmi' : TraceMarkedInv kd A_cur Goal_V idx vseen1 failed0).
          { unfold vseen1, tv; change (Z.abs tlit) with (SatModel.lit_var tlit);
            rewrite -Htlit_eq; unfold c.
            apply (trace_marked_step_lvl0 _ kd A_cur Goal_V idx vseen0 failed0 Hcwf Hidx Htmi).
            fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Htlvl0. }
          unfold I_outer, coreR.
          iExists idx, vseen1, failed0. iFrame "Hmod0". iFrame. iPureIntro.
          exact (conj (ltac:(lia)) Htmi').
      + (* `sn == 0`: untouched *)
        iIntros (Hsn_z_b) "Hsn". apply bool_decide_eq_false_1 in Hsn_z_b.
        assert (Hsn0 : sn = 0) by lia.
        iApply wp_block_nil.
        iApply (Kdel_int_elim sn_p sn); [exact Logic.I | iFrame "Hsn"].
        iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
        iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
        iApply Kloop_elim_normal. iNext.
        assert (Htmi' : TraceMarkedInv kd A_cur Goal_V idx vseen0 failed0).
        { apply (trace_marked_step_unseen _ kd A_cur Goal_V idx vseen0 failed0 Hcwf Hidx Htmi).
          fold c; rewrite Htlit_eq; change (SatModel.lit_var tlit) with tv; exact Hsn0. }
        unfold I_outer, coreR.
        iExists idx, vseen0, failed0. iFrame "Hmod0". iFrame. iPureIntro.
        exact (conj (ltac:(lia)) Htmi').
    - (* Establish `I_outer` at `idx = c.(kc_trail_sz)` *)
      unfold I_outer, coreR.
      iExists c.(kc_trail_sz), vseen_init, failed_init.
      iFrame "Hmod". iFrame. iPureIntro.
      exact (conj eq_refl Htmi_init).
  Qed.

  (** Standalone `inc_activeR` corollary of `trace_marked_trail_to_failed()`
      (when `var_seen` is initially clean, preserves `inc_activeR` and `idt`
       whenever `failed_buf` already maps into `assump_list_of idt.(id_query)`): *)
  Theorem wp_inc_trace_marked_trail_to_failed
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Goal_V : SatModel.valuation -> Prop)
      (Q : ptr -> epred) :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) <= idt.(id_ctrl).(ic_assump_level) ->
    TraceMarkedInv idt.(id_kd) (assump_list_of idt.(id_query)) Goal_V
      idt.(id_kd).(kd_core).(kc_trail_sz)
      idt.(id_kd).(kd_heur).(l_vseen) idt.(id_query).(l_failed) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query)    = assump_list_of idt.(id_query) /\
          opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
          idt'.(id_query).(iq_failed_con)   = idt.(id_query).(iq_failed_con) /\
          (forall V : SatModel.valuation,
             SatModel.sat_cnf V (F_irred_of idt.(id_kd) ++
               IncrementalModel.assump_unit_cnf
                 (filter (failed_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt'.(id_query))
                         (assump_list_of idt.(id_query)))) ->
             Goal_V V) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_trace_marked [this] Q.
  Proof.
    intros Hpu Hnu Hlvl_al Htmi.
    iIntros "([Hraw %Hact] & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (iai_assump_levels _ _ _ _ Hact) as Hass_lvl.
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, heurR.
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & (Hkst & Hcore & (Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext))".
    iApply (wp_inc_trace_marked_raw this idt.(id_ctrl).(ic_kp)
              idt.(id_kd).(kd_heur).(p_vseen) idt.(id_query).(p_failed)
              1 1 1 1 1 1 1 (F_kernel_active idt) idt.(id_kd)
              (assump_list_of idt.(id_query)) Goal_V idt.(id_ctrl).(ic_assump_level)
              idt.(id_kd).(kd_heur).(l_vseen) idt.(id_query).(l_failed) Q
              Hkinv Hnu Hlvl_al Hass_lvl Htmi
              with "[$Hst $Hk $Hkst $Hcore $Hdb $Hpvs $Hlvs $Hpf $Hlf Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpcb Hpcbuf Hla Hlcb Hlcbuf Hscr Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpva Hpls Hplb Hlva Hlls Hllb Hwatch Hocc Hext HQ]").
    iIntros (rp failed_fin [Hlf_f [Hib_f [HfinA Hgoal]]])
      "Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf Hrp".
    set (iq' := query_update_failed idt.(id_query) failed_fin idt.(id_query).(iq_failed_con)).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                    id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
    assert (Hqry' : IncQueryWF idt.(id_kd).(kd_core).(kc_max_var)
                      (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot)) iq').
    { destruct (iai_query _ _ _ _ Hact); constructor; simpl; assumption. }
    assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
    { destruct Hact; constructor;
        unfold F_kernel_active, assump_list_of, opt_constraint_of, cbld_clause_of in *;
        cbv zeta in *; simpl in *; try assumption; exact Hqry'. }
    assert (Hgoal_core :
      forall V : SatModel.valuation,
        SatModel.sat_cnf V (F_irred_of idt.(id_kd) ++
          IncrementalModel.assump_unit_cnf
            (filter (failed_fn_of idt.(id_kd).(kd_core).(kc_max_var) iq')
                    (assump_list_of idt.(id_query)))) ->
        Goal_V V).
    { pose proof (finish_final_conflict_preserves_active F_Added C_pending CB_pending
                    idt Goal_V failed_fin idt.(id_query).(iq_failed_con)
                    Hact Hlf_f Hib_f HfinA Hgoal) as (_ & _ & _ & _ & Hg).
      exact Hg. }
    iApply ("HQ" $! rp idt' with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkst $Hcore $Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hbt $Hsc $Hpvs $Hpva $Hpls $Hplb $Hlvs $Hlva $Hlls $Hllb $Hdb $Hwatch $Hocc $Hext] Hrp").
    - exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
              (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Hgoal_core)))))))).
    - iPureIntro; exact Hact'.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.2 `IncrementalKernel::analyze_final_lit(int conflict_lit)`        *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_analyze_final_lit
      (this clit_p : ptr) (qcl : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (conflict_lit : Z) (Q : ptr -> epred) :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) <= idt.(id_ctrl).(ic_assump_level) ->
    In conflict_lit (assump_list_of idt.(id_query)) ->
    assign_of_core idt.(id_kd).(kd_core) conflict_lit = -1 ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    clit_p |-> primR Tint qcl$m (Vint conflict_lit) **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          let A_cur := assump_list_of idt.(id_query) in
          idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_perm_unsat)      = false /\
          idt'.(id_ctrl).(ic_assump_conflict) = true /\
          idt'.(id_ctrl).(ic_assump_level)    = idt.(id_ctrl).(ic_assump_level) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query)    = A_cur /\
          opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
          idt'.(id_query).(iq_failed_con)   = idt.(id_query).(iq_failed_con) /\
          (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
          (exists C_core : list SatModel.lit,
             incl C_core A_cur /\
             (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
             SatModel.unsatisfiable
               (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       clit_p |-> primR Tint qcl$m (Vint conflict_lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_analyze_final_lit [this; clit_p] Q.
  Proof.
    intros Hpu Hnu Hlvl_al Hin_A Ha_m1.
    unfold m_inc_analyze_final_lit.
    apply wp_method_block1 with (ak1 := AKInt conflict_lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & Hclit & HQ)".
    set (c   := idt.(id_kd).(kd_core)) in *.
    set (db  := idt.(id_kd).(kd_db)) in *.
    set (N   := c.(kc_max_var)) in *.
    set (A_c := assump_list_of idt.(id_query)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_heur _ _ Hkinv) as Hhwf; fold c N in Hhwf.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c N in Hqry.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
    destruct (Hfa conflict_lit Hin_A) as [Hv_clit _].
    destruct (falsified_lit_neg_on_trail _ c conflict_lit Hcwf Hv_clit Ha_m1)
      as [Hcv_b [Hnz_cv [Hvt_cv Hz_cv]]].
    set (cv := Z.abs conflict_lit).
    change (SatModel.lit_var conflict_lit) with cv in Hcv_b, Hnz_cv, Hvt_cv, Hz_cv.
    set (fslot_a := CdclModel.model_lit_index conflict_lit).
    pose proof (CdclModel.model_lit_index_bounds _ _ Hv_clit) as Hfsa_b; fold fslot_a in Hfsa_b.
    assert (Hclit_li_ib : -1073741823 <= conflict_lit <= 1073741823)
      by (destruct Hv_clit; unfold MAX_KERNEL_VARS in *; lia).
    assert (Hclit_abs_ib : -2147483647 <= conflict_lit <= 2147483647)
      by (destruct Hv_clit; unfold MAX_KERNEL_VARS in *; lia).
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR, heurR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu_f & Hac & Hal) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & (Hkst & (Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct) & (Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext))".
    (* `clear_failed_flags();` *)
    set (f0 := replicate (Z.to_nat (2 * N + 2)) 0).
    iApply (wp_stmt_inc_mcall0_void _ fn_inc_clear_failed_flags m_inc_clear_failed_flags _ _
              this 1
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
               this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
               int_arrR 1 idt.(id_query).(p_failed) idt.(id_query).(l_failed))
              (this |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
               this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
               int_arrR 1 idt.(id_query).(p_failed) f0)
              with "[$Hmod $Hst $Hk $Hkst $Hm $Hpf $Hlf Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpcb Hpcbuf Hla Hlcb Hlcbuf Hscr Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext Hclit HQ]");
      [reflexivity | exact m_inc_clear_failed_flags_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & (Hk & Hkst & Hm & Hpf & Hlf) & HQm)".
      iApply (wp_inc_clear_failed_flags_raw this idt.(id_ctrl).(ic_kp) idt.(id_query).(p_failed)
                1 1 1 1 1 N idt.(id_query).(l_failed) Qm HN (iqwf_len_failed _ _ _ Hqry)
                with "[$Hst $Hk $Hkst $Hm $Hpf $Hlf HQm]").
      iIntros (rp) "Hst Hk Hkst Hm Hpf Hlf Hrp".
      iApply ("HQm" with "[$Hst $Hk $Hkst $Hm $Hpf $Hlf] Hrp"). }
    iIntros "(Hst & Hk & Hkst & Hm & Hpf & Hlf)".
    (* `int one = 1; int fslot_a = k->lit_index(conflict_lit); failed_buf[fslot_a] = one;` *)
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
    iStep wp_decl_k_lit_index with "Hmod Hk Hst Hkst Hclit";
      [discriminate | reflexivity | reflexivity | exact Hclit_li_ib |].
    iIntros (fsa_p) "Hk Hst Hkst Hclit Hfsa"; fold fslot_a.
    assert (Hlen_f0 : Z.of_nat (length f0) = 2 * N + 2)
      by (unfold f0; rewrite length_replicate_0; lia).
    destruct (lookup_lt_is_Some_2 f0 (Z.to_nat fslot_a) ltac:(lia)) as [old_f0 Hlk_f0].
    iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpf Hlf Hst Hfsa Hone";
      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_f0 |].
    iIntros "Hpf Hlf Hst Hfsa Hone".
    set (f1 := <[Z.to_nat fslot_a := 1]> f0).
    (* `int cv = k->abs_lit(conflict_lit); int clvl = k->var_level[cv];` *)
    iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hclit";
      [discriminate | reflexivity | reflexivity | exact Hclit_abs_ib |].
    iIntros (cv_p) "Hk Hst Hkst Hclit Hcv"; fold cv.
    set (clvl := vlevel_of_core c cv).
    assert (Hlk_clvl : c.(l_vlevel) !! Z.to_nat cv = Some clvl).
    { unfold clvl, vlevel_of_core; fold N.
      replace ((1 <=? cv) && (cv <=? N)) with true by lia.
      apply lookup_lt_z_nth; pose proof (cwf_len_vlevel _ _ Hcwf); lia. }
    pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vlevel _ _ Hcwf) Hlk_clvl) as Hclvl_b; cbv beta in Hclvl_b.
    assert (Hclvl_ib : int_bound clvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplvl Hllvl Hcv";
      [discriminate | reflexivity | reflexivity | lia | exact Hlk_clvl |].
    iIntros (clvl_p) "Hk Hst Hkst Hplvl Hllvl Hcv Hclvl".
    assert (Hf1_len : Z.of_nat (length f1) = 2 * N + 2)
      by (unfold f1; rewrite length_insert; exact Hlen_f0).
    assert (Hf1_ib : List.Forall (fun z : Z => z = 0 \/ z = 1) f1)
      by (unfold f1, f0; apply Forall_insert_Z; [apply replicate_zero_failed_ib | right; reflexivity]).
    assert (Hf1_inA : forall s : Z, 0 <= s < 2 * N + 2 -> z_nth f1 s 0 <> 0 ->
      exists a : Z, In a A_c /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a).
    { intros s Hs Hnz_s. unfold f1 in Hnz_s.
      destruct (Z.eq_dec s fslot_a) as [-> | Hs_ne].
      - exists conflict_lit; exact (conj Hin_A (conj Hv_clit eq_refl)).
      - rewrite z_nth_insert_ne in Hnz_s; [|lia..].
        unfold f0 in Hnz_s; rewrite z_nth_replicate_0 in Hnz_s; congruence. }
    (* `if (clvl > 0)` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (0 < clvl))
              (clvl_p |-> primR Tint 1$m (Vint clvl))) with "Hclvl";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
    iSplit.
    - (* `clvl > 0`: mark `var_seen[cv] = 1` and call `trace_marked_trail_to_failed()` *)
      iIntros (Hclvl_pos_b) "Hclvl". apply bool_decide_eq_true_1 in Hclvl_pos_b.
      pose proof (hwf_len_vseen _ _ Hhwf) as Hlvs0.
      destruct (lookup_lt_is_Some_2 idt.(id_kd).(kd_heur).(l_vseen) (Z.to_nat cv) ltac:(lia))
        as [old_vs Hlk_vs].
      iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpvs Hlvs Hcv Hone";
        [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vs |].
      iIntros "Hk Hst Hkst Hpvs Hlvs Hcv Hone".
      set (vs1 := <[Z.to_nat cv := 1]> idt.(id_kd).(kd_heur).(l_vseen)).
      assert (Htmi1 : TraceMarkedInv idt.(id_kd) A_c (fun _ => False) c.(kc_trail_sz) vs1 f1).
      { constructor; fold c N.
        - pose proof (cwf_tsz_bnd _ _ Hcwf); lia.
        - unfold vs1; rewrite length_insert; exact Hlvs0.
        - unfold vs1; apply Forall_insert_Z; [|right; reflexivity].
          eapply List.Forall_impl; [|exact (hwf_vseen_zero _ _ Hhwf)].
          intros x Hx; cbv beta in Hx; left; symmetry; exact Hx.
        - intros u Hu Hnz_u. unfold vs1 in Hnz_u.
          destruct (Z.eq_dec u cv) as [-> | Hu_ne]; [exact (conj Hcv_b (conj Hnz_cv Hvt_cv))|].
          rewrite z_nth_insert_ne in Hnz_u; [|lia..].
          pose proof (Forall_z_nth (eq 0) _ u 0 (hwf_vseen_zero _ _ Hhwf) ltac:(lia)) as Hu0;
            cbv beta in Hu0; congruence.
        - exact Hf1_len.
        - exact Hf1_ib.
        - exact Hf1_inA.
        - intros V Hsat Hfail Htr.
          assert (Hev_pos : SatModel.eval_lit V conflict_lit = true).
          { apply (Hfail conflict_lit Hin_A); fold fslot_a; unfold f1; rewrite z_nth_insert_eq; lia. }
          assert (Hev_neg : SatModel.eval_lit V (-conflict_lit) = true).
          { pose proof (Htr (vtrail_of_core c cv) Hvt_cv) as Hk_ev.
            rewrite Hz_cv in Hk_ev.
            replace (SatModel.lit_var (-conflict_lit)) with cv in Hk_ev
              by (unfold cv, SatModel.lit_var; lia).
            apply Hk_ev; unfold vs1; rewrite z_nth_insert_eq; lia. }
          exact (eval_lit_true_neg_false V conflict_lit (proj1 Hv_clit) Hev_pos Hev_neg). }
      iApply (wp_stmt_inc_mcall0_void _ fn_inc_trace_marked m_inc_trace_marked [] _
                this 1
                (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 coreR idt.(id_ctrl).(ic_kp) 1 c **
                 dbR idt.(id_ctrl).(ic_kp) 1 db **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
                 int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) vs1 **
                 this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
                 int_arrR 1 idt.(id_query).(p_failed) f1)
                (Exists failed_fin : list Z,
                   [| Z.of_nat (length failed_fin) = 2 * N + 2 /\
                      List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
                      (forall s : Z, 0 <= s < 2 * N + 2 ->
                         z_nth failed_fin s 0 <> 0 ->
                         exists a : Z, In a A_c /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
                      (forall V : SatModel.valuation,
                         SatModel.sat_cnf V (F_irred_of idt.(id_kd)) ->
                         (forall a : Z, In a A_c ->
                            z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                            SatModel.eval_lit V a = true) ->
                         False) |] **
                   this |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                   idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                   coreR idt.(id_ctrl).(ic_kp) 1 c **
                   dbR idt.(id_ctrl).(ic_kp) 1 db **
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
                   int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) idt.(id_kd).(kd_heur).(l_vseen) **
                   this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
                   int_arrR 1 idt.(id_query).(p_failed) failed_fin)
                with "[$Hmod $Hst $Hk $Hkst $Hm $Hu $Hl $Hts $Hprp $Hel $Hpvals $Hplvl $Hpvtr $Hpvr $Hpvph $Hpvel $Hptr $Hpct $Hlvals $Hllvl $Hlvtr $Hlvr $Hlvph $Hlvel $Hltr $Hlct $Hdb $Hpvs $Hlvs $Hpf $Hlf Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpcb Hpcbuf Hla Hlcb Hlcbuf Hscr Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpva Hpls Hplb Hlva Hlls Hllb Hwatch Hocc Hext Hone Hfsa Hcv Hclvl Hclit HQ]");
        [reflexivity | exact m_inc_trace_marked_in_tu | reflexivity | eexists; reflexivity | |].
      { intros Qm. iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf) & HQm)".
        iApply (wp_inc_trace_marked_raw this idt.(id_ctrl).(ic_kp)
                  idt.(id_kd).(kd_heur).(p_vseen) idt.(id_query).(p_failed)
                  1 1 1 1 1 1 1 (F_kernel_active idt) idt.(id_kd)
                  A_c (fun _ => False) idt.(id_ctrl).(ic_assump_level) vs1 f1 Qm
                  Hkinv Hnu Hlvl_al (iai_assump_levels _ _ _ _ Hact) Htmi1
                  with "[$Hst $Hk $Hkst $Hcore $Hdb $Hpvs $Hlvs $Hpf $Hlf HQm]").
        iIntros (rp failed_fin Hfin) "Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf Hrp".
        iApply ("HQm" with "[Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf] Hrp").
        iExists failed_fin; iFrame; iPureIntro; exact Hfin. }
      iIntros "(%failed_fin & [%Hlf_f [%Hib_f [%HfinA %Hgoal]]] & Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf)".
      iApply wp_block_nil. iApply Kseq_elim_normal.
      (* `assump_conflict = true;` *)
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "assump_conflict"%pstring [] _
                this 1 idt.(id_ctrl).(ic_assump_conflict) true) with "Hac Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |].
      iIntros "Hac Hst". iApply wp_block_nil.
      iApply (Kdel_int_elim clvl_p clvl); [exact Logic.I | iFrame "Hclvl"].
      iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
      iApply (Kdel_int_elim fsa_p fslot_a); [exact Logic.I | iFrame "Hfsa"].
      iApply (Kdel_int_elim one_p 1); [exact Logic.I | iFrame "Hone"].
      pose proof (finish_final_conflict_preserves_active F_Added C_pending CB_pending
                    idt (fun _ => False) failed_fin idt.(id_query).(iq_failed_con)
                    Hact Hlf_f Hib_f HfinA Hgoal)
        as (Hact' & Hf_sub & Hincl & Hf_sup & Huns).
      set (idt' := idt_finish_final_conflict idt failed_fin idt.(id_query).(iq_failed_con)).
      set (C_core := filter (failed_fn_of N idt'.(id_query)) A_c).
      iApply (Kmeth_void_normal Q
                (inc_activeR this 1 F_Added C_pending CB_pending idt' **
                 clit_p |-> primR Tint qcl$m (Vint conflict_lit))
                with "[Hst Hk Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hkst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext Hclit HQ]").
      { iFrame "Hclit". iSplitR "HQ".
        - unfold inc_activeR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, heurR; simpl.
          iFrame; iPureIntro; exact Hact'.
        - iIntros (rp) "[Hact_r Hclit] Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hact_r Hclit Hrp").
          refine (conj eq_refl (conj eq_refl (conj Hpu (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj Hf_sub _))))))))))))).
          exists C_core; refine (conj Hincl (conj Hf_sup _)).
          intros [V HV]; exact (Huns V HV). }
    - (* `clvl <= 0` (`clvl = 0`): `-conflict_lit` is already a level-0 unit in `F_irred_of`! *)
      iIntros (Hclvl_le_b) "Hclvl". apply bool_decide_eq_false_1 in Hclvl_le_b.
      assert (Hclvl0 : clvl = 0) by lia.
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "assump_conflict"%pstring [] _
                this 1 idt.(id_ctrl).(ic_assump_conflict) true) with "Hac Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |].
      iIntros "Hac Hst". iApply wp_block_nil.
      iApply (Kdel_int_elim clvl_p clvl); [exact Logic.I | iFrame "Hclvl"].
      iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
      iApply (Kdel_int_elim fsa_p fslot_a); [exact Logic.I | iFrame "Hfsa"].
      iApply (Kdel_int_elim one_p 1); [exact Logic.I | iFrame "Hone"].
      assert (Hgoal_f1 : forall V : SatModel.valuation,
        SatModel.sat_cnf V (F_irred_of idt.(id_kd)) ->
        (forall a : Z, In a A_c -> z_nth f1 (CdclModel.model_lit_index a) 0 <> 0 ->
           SatModel.eval_lit V a = true) -> False).
      { intros V Hsat Hfail.
        assert (Hev_pos : SatModel.eval_lit V conflict_lit = true)
          by (apply (Hfail conflict_lit Hin_A); fold fslot_a; unfold f1; rewrite z_nth_insert_eq; lia).
        pose proof (trail_lit_level0_sat idt.(id_kd) (vtrail_of_core c cv) V
                      Hvt_cv (cwf_len_trail _ _ Hcwf) (proj2 (cwf_tsz_bnd _ _ Hcwf))) as Hev_neg.
        cbv zeta in Hev_neg; fold c in Hev_neg; rewrite Hz_cv in Hev_neg.
        replace (SatModel.lit_var (-conflict_lit)) with cv in Hev_neg
          by (unfold cv, SatModel.lit_var; lia).
        exact (eval_lit_true_neg_false V conflict_lit (proj1 Hv_clit) Hev_pos (Hev_neg Hclvl0 Hsat)). }
      pose proof (finish_final_conflict_preserves_active F_Added C_pending CB_pending
                    idt (fun _ => False) f1 idt.(id_query).(iq_failed_con)
                    Hact Hf1_len Hf1_ib Hf1_inA Hgoal_f1)
        as (Hact' & Hf_sub & Hincl & Hf_sup & Huns).
      set (idt' := idt_finish_final_conflict idt f1 idt.(id_query).(iq_failed_con)).
      set (C_core := filter (failed_fn_of N idt'.(id_query)) A_c).
      iApply (Kmeth_void_normal Q
                (inc_activeR this 1 F_Added C_pending CB_pending idt' **
                 clit_p |-> primR Tint qcl$m (Vint conflict_lit))
                with "[Hst Hk Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hkst Hm Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext Hclit HQ]").
      { iFrame "Hclit". iSplitR "HQ".
        - unfold inc_activeR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR, heurR; simpl.
          iFrame; iPureIntro; exact Hact'.
        - iIntros (rp) "[Hact_r Hclit] Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hact_r Hclit Hrp").
          refine (conj eq_refl (conj eq_refl (conj Hpu (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj Hf_sub _))))))))))))).
          exists C_core; refine (conj Hincl (conj Hf_sup _)).
          intros [V HV]; exact (Huns V HV). }
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.3 `IncrementalKernel::analyze_final_clause(int confl_cid)`        *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_analyze_final_clause
      (this cid_p : ptr) (qcid : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (confl_cid : Z) (Q : ptr -> epred) :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) <= idt.(id_ctrl).(ic_assump_level) ->
    0 <= confl_cid < idt.(id_kd).(kd_db).(kdb_num_clauses) ->
    z_nth idt.(id_kd).(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core idt.(id_kd).(kd_core) l = -1)
                (clause_of_db idt.(id_kd).(kd_db) confl_cid) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    cid_p |-> primR Tint qcid$m (Vint confl_cid) **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          let A_cur := assump_list_of idt.(id_query) in
          idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_perm_unsat)      = false /\
          idt'.(id_ctrl).(ic_assump_conflict) = true /\
          idt'.(id_ctrl).(ic_assump_level)    = idt.(id_ctrl).(ic_assump_level) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query)    = A_cur /\
          opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
          idt'.(id_query).(iq_failed_con)   = idt.(id_query).(iq_failed_con) /\
          (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
          (exists C_core : list SatModel.lit,
             incl C_core A_cur /\
             (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
             SatModel.unsatisfiable
               (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       cid_p |-> primR Tint qcid$m (Vint confl_cid) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_analyze_final_cl [this; cid_p] Q.
  Proof.
    intros Hpu Hnu Hlvl_al Hcid_b Hg0 Hall_m1.
    unfold m_inc_analyze_final_cl.
    apply wp_method_block1 with (ak1 := AKInt confl_cid); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & Hcid & HQ)".
    set (c   := idt.(id_kd).(kd_core)) in *.
    set (db  := idt.(id_kd).(kd_db)) in *.
    set (N   := c.(kc_max_var)) in *.
    set (A_c := assump_list_of idt.(id_query)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_heur _ _ Hkinv) as Hhwf; fold c N in Hhwf.
    pose proof (kinv_db _ _ Hkinv) as Hdbwf; fold c db N in Hdbwf.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c N in Hqry.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu) as [_ [Hdb_ent _]].
    destruct (dbwf_active _ _ _ Hdbwf confl_cid Hcid_b Hg0)
      as [Hcoff_b [Hclen_b [Hcend_b Hcl_v]]].
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf).
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf).
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf).
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf).
    pose proof (dbwf_len_off _ _ _ Hdbwf).
    pose proof (dbwf_len_len _ _ _ Hdbwf).
    pose proof (dbwf_len_lits _ _ _ Hdbwf).
    set (coff := z_nth db.(l_cl_off) confl_cid 0) in *.
    set (clen := z_nth db.(l_cl_len) confl_cid 0) in *.
    assert (Hlk_coff : db.(l_cl_off) !! Z.to_nat confl_cid = Some coff) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_clen : db.(l_cl_len) !! Z.to_nat confl_cid = Some clen) by (apply lookup_lt_z_nth; lia).
    assert (Hcoff_ib : int_bound coff) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hclen_ib : int_bound clen) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR, heurR, dbR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu_f & Hac & Hal) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & (Hkst & (Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct) & (Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext))".
    (* `clear_failed_flags();` *)
    set (f0 := replicate (Z.to_nat (2 * N + 2)) 0).
    iApply (wp_stmt_inc_mcall0_void _ fn_inc_clear_failed_flags m_inc_clear_failed_flags _ _
              this 1
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
               this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
               int_arrR 1 idt.(id_query).(p_failed) idt.(id_query).(l_failed))
              (this |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
               this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
               int_arrR 1 idt.(id_query).(p_failed) f0)
              with "[$Hmod $Hst $Hk $Hkst $Hm $Hpf $Hlf Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpcb Hpcbuf Hla Hlcb Hlcbuf Hscr Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hcid HQ]");
      [reflexivity | exact m_inc_clear_failed_flags_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & (Hk & Hkst & Hm & Hpf & Hlf) & HQm)".
      iApply (wp_inc_clear_failed_flags_raw this idt.(id_ctrl).(ic_kp) idt.(id_query).(p_failed)
                1 1 1 1 1 N idt.(id_query).(l_failed) Qm HN (iqwf_len_failed _ _ _ Hqry)
                with "[$Hst $Hk $Hkst $Hm $Hpf $Hlf HQm]").
      iIntros (rp) "Hst Hk Hkst Hm Hpf Hlf Hrp".
      iApply ("HQm" with "[$Hst $Hk $Hkst $Hm $Hpf $Hlf] Hrp"). }
    iIntros "(Hst & Hk & Hkst & Hm & Hpf & Hlf)".
    (* `int one = 1; int coff = k->cl_off[confl_cid]; int clen = k->cl_len[confl_cid]; int j = 0;` *)
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
      [discriminate | reflexivity | reflexivity | lia | exact Hlk_coff |].
    iIntros (coff_p) "Hk Hst Hkst Hpoff Hloff Hcid Hcoff".
    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
      [discriminate | reflexivity | reflexivity | lia | exact Hlk_clen |].
    iIntros (clen_p) "Hk Hst Hkst Hplen Hllen Hcid Hclen".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (j_p) "Hj".
    set (I_cl := fun (rem_j : nat) =>
      (Exists (j : Z) (vs_j : list Z),
         [| j = clen - Z.of_nat rem_j /\ 0 <= j <= clen /\
            Z.of_nat (length vs_j) = N + 1 /\
            List.Forall (fun z : Z => z = 0 \/ z = 1) vs_j /\
            (forall u : Z, 0 <= u <= N ->
               z_nth vs_j u 0 <> 0 ->
               exists ql : Z, In ql (clause_of_db db confl_cid) /\ SatModel.lit_var ql = u) /\
            (forall k : Z, 0 <= k < j ->
               let ql := z_nth db.(l_db_lits) (coff + k) 0 in
               0 < vlevel_of_core c (SatModel.lit_var ql) ->
               z_nth vs_j (SatModel.lit_var ql) 0 <> 0) |] **
         denoteModule inc_tu **
         j_p    |-> primR Tint 1$m (Vint j) **
         clen_p |-> primR Tint 1$m (Vint clen) **
         coff_p |-> primR Tint 1$m (Vint coff) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         this |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
         idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
         int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
         int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
         int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) vs_j)%I).
    set (Rest_cl :=
      (cid_p |-> primR Tint qcid$m (Vint confl_cid) **
       this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
       incOrigR this 1 idt.(id_orig) ** incProtR this 1 idt.(id_prot) **
       this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_num_assumptions)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_assump_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_has_constraint)) **
       this ,, _field (Field inc_cls (field_name.Id "unsat_constraint"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_unsat_constraint)) **
       this ,, _field (Field inc_cls (field_name.Id "failed_con_flag"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_failed_con)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_cbld_len)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_build_taut"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_cbld_taut)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_csz)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_assump)) **
       this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_build_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_cbld)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_cbuf)) **
       int_arrR 1 idt.(id_query).(p_assump) idt.(id_query).(l_assump) **
       int_arrR 1 idt.(id_query).(p_failed) f0 **
       int_arrR 1 idt.(id_query).(p_cbld) idt.(id_query).(l_cbld) **
       int_arrR 1 idt.(id_query).(p_cbuf) idt.(id_query).(l_cbuf) **
       incScratchR this 1 idt.(id_scratch) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool 1$m (Vbool c.(kc_unsat)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint 1$m (Vint c.(kc_level)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint 1$m (Vint c.(kc_propagated)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint 1$m (Vint c.(kc_eliminated_vars)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vals)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vphase)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_velim)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
       int_arrR 1 c.(p_vals) c.(l_vals) ** int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
       int_arrR 1 c.(p_vreason) c.(l_vreason) ** int_arrR 1 c.(p_vphase) c.(l_vphase) **
       int_arrR 1 c.(p_velim) c.(l_velim) ** int_arrR 1 c.(p_trail) c.(l_trail) **
       int_arrR 1 c.(p_control) c.(l_control) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "conflicts"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_conflicts)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restart_idx"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_restart_idx)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_restart"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_next_restart)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_reduce"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_next_reduce)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_inprobe"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_next_inprobe)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restarts_rem"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_restarts_rem)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_bump_tick)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_stamp_counter)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vact)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_lstamp)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_learnt)) **
       int_arrR 1 idt.(id_kd).(kd_heur).(p_vact) idt.(id_kd).(kd_heur).(l_vact) **
       int_arrR 1 idt.(id_kd).(kd_heur).(p_lstamp) idt.(id_kd).(kd_heur).(l_lstamp) **
       int_arrR 1 idt.(id_kd).(kd_heur).(p_learnt) idt.(id_kd).(kd_heur).(l_learnt) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_lits)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
       int_arrR 1 db.(p_cl_off) db.(l_cl_off) ** int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
       int_arrR 1 db.(p_cl_red) db.(l_cl_red) ** int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) **
       int_arrR 1 db.(p_cl_glue) db.(l_cl_glue) ** int_arrR 1 db.(p_cl_pos) db.(l_cl_pos) **
       int_arrR 1 db.(p_remap) db.(l_remap) **
       watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
       occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
       extR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_ext))%I).
    set (I_cl_full := fun (rem_j : nat) => (I_cl rem_j ** Rest_cl **
      (Forall (rp : ptr) (idt' : IncData),
         [| idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
            idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
            idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_ctrl).(ic_assump_conflict) = true /\
            idt'.(id_ctrl).(ic_assump_level) = idt.(id_ctrl).(ic_assump_level) /\
            idt'.(id_orig) = idt.(id_orig) /\
            idt'.(id_prot) = idt.(id_prot) /\
            idt'.(id_scratch) = idt.(id_scratch) /\
            idt'.(id_kd) = idt.(id_kd) /\
            assump_list_of idt'.(id_query) = A_c /\
            opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
            idt'.(id_query).(iq_failed_con) = idt.(id_query).(iq_failed_con) /\
            (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_c) /\
            (exists C_core : list SatModel.lit,
               incl C_core A_c /\
               (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
               SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) |] -*
         inc_activeR this 1 F_Added C_pending CB_pending idt' -*
         cid_p |-> primR Tint qcid$m (Vint confl_cid) -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cl_full (Z.to_nat clen)
              with "[Hj Hclen Hcoff Hone Hst Hk Hkst Hplvl Hllvl Hplits Hllits Hpvs Hlvs Hcid Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hm Hu Hl Hts Hprp Hel Hpvals Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpva Hpls Hplb Hlva Hlls Hllb Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hwatch Hocc Hext HQ]").
    - (* Base `rem_j = 0`: `j = clen` -> call `trace_marked_trail_to_failed()` then `assump_conflict = true;` *)
      unfold I_cl_full, I_cl, Rest_cl.
      iDestruct 1 as "((%j & %vs_init & [%Hj_eq [%Hj_b [%Hlvs_i [%Hibvs_i [%Hsrc_i %Hmk_i]]]]] & #Hmod_c & Hj & Hclen & Hcoff & Hone & Hst & Hk & Hkst & Hplvl & Hllvl & Hplits & Hllits & Hpvs & Hlvs) & (Hcid & Hvc & Hpu_f & Hac & Hal & Horig & Hprot & Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf & Hscr & Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct & Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpva & Hpls & Hplb & Hlva & Hlls & Hllb & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch & Hocc & Hext) & HQ)".
      replace j with clen in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "clen"%pstring j_p clen_p 1 1 clen clen false)
        with "Hj Hclen";
        [reflexivity | reflexivity | exact Hclen_ib | exact Hclen_ib | solve_cmp |].
      iIntros (ft_c0 Hft_c0) "[Hj Hclen]". iSplitR; [done|].
      assert (Htmi_cl : TraceMarkedInv idt.(id_kd) A_c (fun _ => False) c.(kc_trail_sz) vs_init f0).
      { constructor; fold c N.
        - pose proof (cwf_tsz_bnd _ _ Hcwf); lia.
        - exact Hlvs_i.
        - exact Hibvs_i.
        - intros u Hu Hnz_u.
          destruct (Hsrc_i u Hu Hnz_u) as [ql [Hql_in Hql_u]].
          pose proof Hcl_v as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
          pose proof Hall_m1 as Hall_f; rewrite List.Forall_forall in Hall_f.
          destruct (falsified_lit_neg_on_trail _ c ql Hcwf (proj1 (Hcl_vf ql Hql_in)) (Hall_f ql Hql_in))
            as [Hvq_b [Hnz_vq [Hvt_q _]]].
          rewrite Hql_u in Hvq_b, Hnz_vq, Hvt_q.
          exact (conj Hvq_b (conj Hnz_vq Hvt_q)).
        - unfold f0; rewrite length_replicate_0; lia.
        - unfold f0; apply replicate_zero_failed_ib.
        - intros s _ Hnz_s; unfold f0 in Hnz_s; rewrite z_nth_replicate_0 in Hnz_s; congruence.
        - intros V Hsat _ Htr.
          pose proof (Hdb_ent confl_cid Hcid_b Hg0 V Hsat) as Hsat_cl.
          apply (falsified_clause_unsat_from_marked _ idt.(id_kd) (clause_of_db db confl_cid) vs_init V Hcwf);
            [| | exact Hsat | exact Htr | exact Hsat_cl].
          + apply List.Forall_forall; intros l Hl_in.
            pose proof Hcl_v as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
            pose proof Hall_m1 as Hall_f; rewrite List.Forall_forall in Hall_f.
            exact (conj (proj1 (Hcl_vf l Hl_in)) (Hall_f l Hl_in)).
          + intros l Hl_in Hlvl_pos.
            unfold clause_of_db in Hl_in; fold coff clen in Hl_in.
            apply In_iff_lookup in Hl_in as [kn Hkn].
            unfold z_slice in Hkn; apply lookup_take_Some in Hkn as [Hkn_d Hkn_lt].
            rewrite lookup_drop in Hkn_d.
            set (k := Z.of_nat kn).
            replace (Z.to_nat coff + kn)%nat with (Z.to_nat (coff + k)) in Hkn_d by (unfold k; lia).
            pose proof (z_nth_lookup _ (coff + k) 0 _ ltac:(unfold k; lia) Hkn_d) as Hzk.
            pose proof (Hmk_i k ltac:(unfold k; lia)) as Hk_mk; cbv zeta in Hk_mk.
            rewrite Hzk in Hk_mk; exact (Hk_mk Hlvl_pos). }
      iApply (wp_stmt_inc_mcall0_void _ fn_inc_trace_marked m_inc_trace_marked _ _
                this 1
                (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 coreR idt.(id_ctrl).(ic_kp) 1 c **
                 dbR idt.(id_ctrl).(ic_kp) 1 db **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
                 int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) vs_init **
                 this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
                 int_arrR 1 idt.(id_query).(p_failed) f0)
                (Exists failed_fin : list Z,
                   [| Z.of_nat (length failed_fin) = 2 * N + 2 /\
                      List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
                      (forall s : Z, 0 <= s < 2 * N + 2 ->
                         z_nth failed_fin s 0 <> 0 ->
                         exists a : Z, In a A_c /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
                      (forall V : SatModel.valuation,
                         SatModel.sat_cnf V (F_irred_of idt.(id_kd)) ->
                         (forall a : Z, In a A_c ->
                            z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                            SatModel.eval_lit V a = true) ->
                         False) |] **
                   this |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                   idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                   coreR idt.(id_ctrl).(ic_kp) 1 c **
                   dbR idt.(id_ctrl).(ic_kp) 1 db **
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
                   int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) idt.(id_kd).(kd_heur).(l_vseen) **
                   this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
                   int_arrR 1 idt.(id_query).(p_failed) failed_fin)
                with "[$Hmod_c $Hst $Hk $Hkst $Hm $Hu $Hl $Hts $Hprp $Hel $Hpvals $Hplvl $Hpvtr $Hpvr $Hpvph $Hpvel $Hptr $Hpct $Hlvals $Hllvl $Hlvtr $Hlvr $Hlvph $Hlvel $Hltr $Hlct $Hnc $Hcc $Hnl $Hlc $Hpoff $Hplen $Hpred $Hpgarb $Hpglue $Hppos $Hprem $Hplits $Hloff $Hllen $Hlred $Hlgarb $Hlglue $Hlpos $Hlrem $Hllits $Hpvs $Hlvs $Hpf $Hlf Hj Hclen Hcoff Hone Hcid Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpcb Hpcbuf Hla Hlcb Hlcbuf Hscr Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpva Hpls Hplb Hlva Hlls Hllb Hwatch Hocc Hext HQ]");
        [reflexivity | exact m_inc_trace_marked_in_tu | reflexivity | eexists; reflexivity | |].
      { intros Qm. iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf) & HQm)".
        iApply (wp_inc_trace_marked_raw this idt.(id_ctrl).(ic_kp)
                  idt.(id_kd).(kd_heur).(p_vseen) idt.(id_query).(p_failed)
                  1 1 1 1 1 1 1 (F_kernel_active idt) idt.(id_kd)
                  A_c (fun _ => False) idt.(id_ctrl).(ic_assump_level) vs_init f0 Qm
                  Hkinv Hnu Hlvl_al (iai_assump_levels _ _ _ _ Hact) Htmi_cl
                  with "[$Hst $Hk $Hkst $Hcore $Hdb $Hpvs $Hlvs $Hpf $Hlf HQm]").
        iIntros (rp failed_fin Hfin) "Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf Hrp".
        iApply ("HQm" with "[Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf] Hrp").
        iExists failed_fin; iFrame; iPureIntro; exact Hfin. }
      iIntros "(%failed_fin & [%Hlf_f [%Hib_f [%HfinA %Hgoal]]] & Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf)".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "assump_conflict"%pstring [] _
                this 1 idt.(id_ctrl).(ic_assump_conflict) true) with "Hac Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |].
      iIntros "Hac Hst". iApply wp_block_nil.
      iApply (Kdel_int_elim j_p clen); [exact Logic.I | iFrame "Hj"].
      iApply (Kdel_int_elim clen_p clen); [exact Logic.I | iFrame "Hclen"].
      iApply (Kdel_int_elim coff_p coff); [exact Logic.I | iFrame "Hcoff"].
      iApply (Kdel_int_elim one_p 1); [exact Logic.I | iFrame "Hone"].
      pose proof (finish_final_conflict_preserves_active F_Added C_pending CB_pending
                    idt (fun _ => False) failed_fin idt.(id_query).(iq_failed_con)
                    Hact Hlf_f Hib_f HfinA Hgoal)
        as (Hact' & Hf_sub & Hincl & Hf_sup & Huns).
      set (idt' := idt_finish_final_conflict idt failed_fin idt.(id_query).(iq_failed_con)).
      set (C_core := filter (failed_fn_of N idt'.(id_query)) A_c).
      iApply (Kmeth_void_normal Q
                (inc_activeR this 1 F_Added C_pending CB_pending idt' **
                 cid_p |-> primR Tint qcid$m (Vint confl_cid))
                with "[Hst Hk Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hkst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext Hcid HQ]").
      { iFrame "Hcid". iSplitR "HQ".
        - unfold inc_activeR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, heurR; simpl.
          iFrame; iPureIntro; exact Hact'.
        - iIntros (rp) "[Hact_r Hcid] Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hact_r Hcid Hrp").
          refine (conj eq_refl (conj eq_refl (conj Hpu (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj Hf_sub _))))))))))))).
          exists C_core; refine (conj Hincl (conj Hf_sup _)).
          intros [V HV]; exact (Huns V HV). }
    - (* Step `rem_j = S rem_j'`: `0 <= j < clen` *)
      intros rem_j'. unfold I_cl_full, I_cl.
      iDestruct 1 as "((%j & %vs_j & [%Hj_eq [%Hj_b [%Hlvs_j [%Hibvs_j [%Hsrc_j %Hmk_j]]]]] & #Hmod_c & Hj & Hclen & Hcoff & Hone & Hst & Hk & Hkst & Hplvl & Hllvl & Hplits & Hllits & Hpvs & Hlvs) & Hrest_c & HQ)".
      assert (Hj_lt : 0 <= j < clen) by lia.
      assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      set (p := coff + j).
      assert (Hp_ib : int_bound p) by (unfold p, int_bound, MAX_ARENA_CAP in *; lia).
      set (qlit := z_nth db.(l_db_lits) p 0).
      assert (Hlk_qlit : db.(l_db_lits) !! Z.to_nat p = Some qlit)
        by (unfold p; apply lookup_lt_z_nth; lia).
      assert (Hin_qlit : In qlit (clause_of_db db confl_cid))
        by (unfold clause_of_db; fold coff clen; exact (lookup_in_z_slice _ coff clen j qlit Hcoff_b Hj_lt Hlk_qlit)).
      pose proof Hcl_v as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
      pose proof (proj1 (Hcl_vf qlit Hin_qlit)) as Hv_qlit.
      set (qv := Z.abs qlit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_qlit) as Hqv_b; change (SatModel.lit_var qlit) with qv in Hqv_b.
      assert (Hqlit_abs_ib : -2147483647 <= qlit <= 2147483647)
        by (destruct Hv_qlit; unfold MAX_KERNEL_VARS in *; lia).
      set (qlvl := vlevel_of_core c qv).
      assert (Hlk_qlvl : c.(l_vlevel) !! Z.to_nat qv = Some qlvl).
      { unfold qlvl, vlevel_of_core; fold N.
        replace ((1 <=? qv) && (qv <=? N)) with true by lia.
        apply lookup_lt_z_nth; pose proof (cwf_len_vlevel _ _ Hcwf); lia. }
      pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vlevel _ _ Hcwf) Hlk_qlvl) as Hqlvl_b; cbv beta in Hqlvl_b.
      assert (Hqlvl_ib : int_bound qlvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "clen"%pstring j_p clen_p 1 1 j clen true)
        with "Hj Hclen";
        [reflexivity | reflexivity | exact Hj_ib | exact Hclen_ib | solve_cmp |].
      iIntros (ft_jc Hft_jc) "[Hj Hclen]". iExists true. iSplitR; [done|].
      iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "coff"%pstring "j"%pstring Badd _ _ coff_p j_p 1 1 coff j p)
        with "Hcoff Hj";
        [discriminate | discriminate | reflexivity | reflexivity | exact Hcoff_ib | exact Hj_ib | exact Hp_ib | reflexivity |].
      iIntros (p_p) "Hcoff Hj Hp".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hp";
        [discriminate | reflexivity | reflexivity | unfold p; lia | exact Hlk_qlit |].
      iIntros (qlit_p) "Hk Hst Hkst Hplits Hllits Hp Hqlit".
      iStep wp_decl_k_abs_lit with "Hmod_c Hk Hst Hkst Hqlit";
        [discriminate | reflexivity | reflexivity | exact Hqlit_abs_ib |].
      iIntros (qv_p) "Hk Hst Hkst Hqlit Hqv"; fold qv.
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplvl Hllvl Hqv";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_qlvl |].
      iIntros (qlvl_p) "Hk Hst Hkst Hplvl Hllvl Hqv Hqlvl".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (0 < qlvl))
                (qlvl_p |-> primR Tint 1$m (Vint qlvl))) with "Hqlvl";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hqlvl_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (Hqlvl_pos_b) "Hqlvl". apply bool_decide_eq_true_1 in Hqlvl_pos_b.
        destruct (lookup_lt_is_Some_2 vs_j (Z.to_nat qv) ltac:(lia)) as [old_vsq Hlk_vsq].
        iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpvs Hlvs Hqv Hone";
          [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vsq |].
        iIntros "Hk Hst Hkst Hpvs Hlvs Hqv Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
        iIntros "Hj". iApply wp_block_nil.
        iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
        iApply (Kdel_int_elim qv_p qv); [exact Logic.I | iFrame "Hqv"].
        iApply (Kdel_int_elim qlit_p qlit); [exact Logic.I | iFrame "Hqlit"].
        iApply (Kdel_int_elim p_p p); [exact Logic.I | iFrame "Hp"].
        iApply Kloop_elim_normal. iNext.
        unfold I_cl_full, I_cl. iFrame "Hrest_c HQ Hmod_c".
        iExists (j + 1), (<[Z.to_nat qv := 1]> vs_j). iFrame. iPureIntro.
        split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvs_j |
          split; [apply Forall_insert_Z; [exact Hibvs_j | right; reflexivity] | split]]]].
        * intros u Hu Hnz_u.
          destruct (Z.eq_dec u qv) as [-> | Hu_ne];
            [exists qlit; exact (conj Hin_qlit eq_refl) |
             rewrite z_nth_insert_ne in Hnz_u; [exact (Hsrc_j u Hu Hnz_u) | lia..]].
        * intros k Hk; cbv zeta.
          destruct (Z.eq_dec k j) as [-> | Hk_ne].
          -- fold p qlit; change (SatModel.lit_var qlit) with qv; intros _; rewrite z_nth_insert_eq; lia.
          -- intros Hklvl_pos.
             pose proof (Hmk_j k ltac:(lia) Hklvl_pos) as Hprev.
             destruct (Z.eq_dec (SatModel.lit_var (z_nth db.(l_db_lits) (coff + k) 0)) qv) as [-> | Hne_q];
               [rewrite z_nth_insert_eq; lia |
                rewrite z_nth_insert_ne; [exact Hprev | lia | unfold SatModel.lit_var; lia | exact (not_eq_sym Hne_q)]].
      + iIntros (Hqlvl_le_b) "Hqlvl". apply bool_decide_eq_false_1 in Hqlvl_le_b.
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
        iIntros "Hj". iApply wp_block_nil.
        iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
        iApply (Kdel_int_elim qv_p qv); [exact Logic.I | iFrame "Hqv"].
        iApply (Kdel_int_elim qlit_p qlit); [exact Logic.I | iFrame "Hqlit"].
        iApply (Kdel_int_elim p_p p); [exact Logic.I | iFrame "Hp"].
        iApply Kloop_elim_normal. iNext.
        unfold I_cl_full, I_cl. iFrame "Hrest_c HQ Hmod_c".
        iExists (j + 1), vs_j. iFrame. iPureIntro.
        split; [lia | split; [lia | split; [exact Hlvs_j | split; [exact Hibvs_j | split; [exact Hsrc_j |]]]]].
        intros k Hk; cbv zeta.
        destruct (Z.eq_dec k j) as [-> | Hk_ne];
          [fold p qlit; change (SatModel.lit_var qlit) with qv; fold qlvl; lia |
           exact (Hmk_j k ltac:(lia))].
    - (* Establish `I_cl_full` at `j = 0`, `vs_j = l_vseen` *)
      unfold I_cl_full, I_cl, Rest_cl. iFrame "Hmod HQ".
      iSplitL "Hj Hclen Hcoff Hone Hst Hk Hkst Hplvl Hllvl Hplits Hllits Hpvs Hlvs".
      { iExists 0, idt.(id_kd).(kd_heur).(l_vseen). iFrame. iPureIntro.
        pose proof (hwf_len_vseen _ _ Hhwf) as Hlvs0.
        split; [lia | split; [lia | split; [exact Hlvs0 | split; [|split]]]].
        - eapply List.Forall_impl; [|exact (hwf_vseen_zero _ _ Hhwf)].
          intros x Hx; cbv beta in Hx; left; symmetry; exact Hx.
        - intros u Hu Hnz.
          pose proof (Forall_z_nth (eq 0) _ u 0 (hwf_vseen_zero _ _ Hhwf) ltac:(lia)) as Hu0;
            cbv beta in Hu0; congruence.
        - intros k Hk; lia. }
      iFrame.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.4 `IncrementalKernel::analyze_final_constraint()`                 *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_analyze_final_constraint
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) <= idt.(id_ctrl).(ic_assump_level) ->
    idt.(id_query).(iq_has_constraint) = true ->
    idt.(id_query).(iq_unsat_constraint) = false ->
    List.Forall (fun l : Z => assign_of_core idt.(id_kd).(kd_core) l = -1)
                (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          let A_cur := assump_list_of idt.(id_query) in
          let C_t := take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf) in
          idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_perm_unsat)      = false /\
          idt'.(id_ctrl).(ic_assump_conflict) = true /\
          idt'.(id_ctrl).(ic_assump_level)    = idt.(id_ctrl).(ic_assump_level) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query)    = A_cur /\
          opt_constraint_of idt'.(id_query) = Some C_t /\
          opt_constraint_of idt.(id_query)  = Some C_t /\
          idt'.(id_query).(iq_failed_con)   = true /\
          (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
          (exists C_core : list SatModel.lit,
             incl C_core A_cur /\
             (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
             SatModel.unsatisfiable
               (C_t :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_analyze_final_con [this] Q.
  Proof.
    intros Hpu Hnu Hlvl_al Hhc Huc Hall_m1.
    unfold m_inc_analyze_final_con.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    set (c   := idt.(id_kd).(kd_core)) in *.
    set (db  := idt.(id_kd).(kd_db)) in *.
    set (N   := c.(kc_max_var)) in *.
    set (A_c := assump_list_of idt.(id_query)) in *.
    set (csz := idt.(id_query).(iq_csz)) in *.
    set (C_t := take (Z.to_nat csz) idt.(id_query).(l_cbuf)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_heur _ _ Hkinv) as Hhwf; fold c N in Hhwf.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c N in Hqry.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Hbad _] | [_ [Hcsz_b Hct_v]]]; [congruence|].
    fold csz C_t in Hcsz_b, Hct_v.
    pose proof (iqwf_len_cbuf _ _ _ Hqry) as Hlen_cbuf.
    assert (Hcsz_ib : int_bound csz) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (HC_opt_eq : opt_constraint_of idt.(id_query) = Some C_t)
      by (unfold opt_constraint_of; rewrite Hhc Huc; reflexivity).
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR, heurR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu_f & Hac & Hal) & Horig & Hprot & (Hna & Hacap & Hhc_f & Huc_f & Hfc_f & Hcbld_l & Hcbld_t & Hcsz_f & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & (Hkst & (Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct) & (Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext))".
    (* `clear_failed_flags();` *)
    set (f0 := replicate (Z.to_nat (2 * N + 2)) 0).
    iApply (wp_stmt_inc_mcall0_void _ fn_inc_clear_failed_flags m_inc_clear_failed_flags _ _
              this 1
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
               this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
               int_arrR 1 idt.(id_query).(p_failed) idt.(id_query).(l_failed))
              (this |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
               this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
               int_arrR 1 idt.(id_query).(p_failed) f0)
              with "[$Hmod $Hst $Hk $Hkst $Hm $Hpf $Hlf Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc_f Huc_f Hfc_f Hcbld_l Hcbld_t Hcsz_f Hpa Hpcb Hpcbuf Hla Hlcb Hlcbuf Hscr Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]");
      [reflexivity | exact m_inc_clear_failed_flags_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & (Hk & Hkst & Hm & Hpf & Hlf) & HQm)".
      iApply (wp_inc_clear_failed_flags_raw this idt.(id_ctrl).(ic_kp) idt.(id_query).(p_failed)
                1 1 1 1 1 N idt.(id_query).(l_failed) Qm HN (iqwf_len_failed _ _ _ Hqry)
                with "[$Hst $Hk $Hkst $Hm $Hpf $Hlf HQm]").
      iIntros (rp) "Hst Hk Hkst Hm Hpf Hlf Hrp".
      iApply ("HQm" with "[$Hst $Hk $Hkst $Hm $Hpf $Hlf] Hrp"). }
    iIntros "(Hst & Hk & Hkst & Hm & Hpf & Hlf)".
    (* `int one = 1; int j = 0;` *)
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (j_p) "Hj".
    set (I_con := fun (rem_j : nat) =>
      (Exists (j : Z) (vs_j : list Z),
         [| j = csz - Z.of_nat rem_j /\ 0 <= j <= csz /\
            Z.of_nat (length vs_j) = N + 1 /\
            List.Forall (fun z : Z => z = 0 \/ z = 1) vs_j /\
            (forall u : Z, 0 <= u <= N ->
               z_nth vs_j u 0 <> 0 ->
               exists cl : Z, In cl C_t /\ SatModel.lit_var cl = u) /\
            (forall k : Z, 0 <= k < j ->
               let cl := z_nth idt.(id_query).(l_cbuf) k 0 in
               0 < vlevel_of_core c (SatModel.lit_var cl) ->
               z_nth vs_j (SatModel.lit_var cl) 0 <> 0) |] **
         denoteModule inc_tu **
         j_p   |-> primR Tint 1$m (Vint j) **
         one_p |-> primR Tint 1$m (Vint 1) **
         this |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring)) |-> primR Tint 1$m (Vint csz) **
         this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_cbuf)) **
         int_arrR 1 idt.(id_query).(p_cbuf) idt.(id_query).(l_cbuf) **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
         idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
         int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
         int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) vs_j)%I).
    set (Rest_con :=
      (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
       incOrigR this 1 idt.(id_orig) ** incProtR this 1 idt.(id_prot) **
       this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_num_assumptions)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_assump_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_has_constraint)) **
       this ,, _field (Field inc_cls (field_name.Id "unsat_constraint"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_unsat_constraint)) **
       this ,, _field (Field inc_cls (field_name.Id "failed_con_flag"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_failed_con)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"%pstring)) |-> primR Tint 1$m (Vint idt.(id_query).(iq_cbld_len)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_build_taut"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_cbld_taut)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_assump)) **
       this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
       this ,, _field (Field inc_cls (field_name.Id "constrain_build_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_cbld)) **
       int_arrR 1 idt.(id_query).(p_assump) idt.(id_query).(l_assump) **
       int_arrR 1 idt.(id_query).(p_failed) f0 **
       int_arrR 1 idt.(id_query).(p_cbld) idt.(id_query).(l_cbld) **
       incScratchR this 1 idt.(id_scratch) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool 1$m (Vbool c.(kc_unsat)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint 1$m (Vint c.(kc_level)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint 1$m (Vint c.(kc_propagated)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint 1$m (Vint c.(kc_eliminated_vars)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vals)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vphase)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_velim)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
       int_arrR 1 c.(p_vals) c.(l_vals) ** int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
       int_arrR 1 c.(p_vreason) c.(l_vreason) ** int_arrR 1 c.(p_vphase) c.(l_vphase) **
       int_arrR 1 c.(p_velim) c.(l_velim) ** int_arrR 1 c.(p_trail) c.(l_trail) **
       int_arrR 1 c.(p_control) c.(l_control) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "conflicts"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_conflicts)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restart_idx"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_restart_idx)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_restart"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_next_restart)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_reduce"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_next_reduce)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_inprobe"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_next_inprobe)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restarts_rem"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_restarts_rem)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_bump_tick)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_heur).(kh_stamp_counter)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vact)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_lstamp)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_learnt)) **
       int_arrR 1 idt.(id_kd).(kd_heur).(p_vact) idt.(id_kd).(kd_heur).(l_vact) **
       int_arrR 1 idt.(id_kd).(kd_heur).(p_lstamp) idt.(id_kd).(kd_heur).(l_lstamp) **
       int_arrR 1 idt.(id_kd).(kd_heur).(p_learnt) idt.(id_kd).(kd_heur).(l_learnt) **
       dbR idt.(id_ctrl).(ic_kp) 1 db **
       watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
       occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
       extR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_ext))%I).
    set (I_con_full := fun (rem_j : nat) => (I_con rem_j ** Rest_con **
      (Forall (rp : ptr) (idt' : IncData),
         [| idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
            idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
            idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_ctrl).(ic_assump_conflict) = true /\
            idt'.(id_ctrl).(ic_assump_level) = idt.(id_ctrl).(ic_assump_level) /\
            idt'.(id_orig) = idt.(id_orig) /\
            idt'.(id_prot) = idt.(id_prot) /\
            idt'.(id_scratch) = idt.(id_scratch) /\
            idt'.(id_kd) = idt.(id_kd) /\
            assump_list_of idt'.(id_query) = A_c /\
            opt_constraint_of idt'.(id_query) = Some C_t /\
            opt_constraint_of idt.(id_query) = Some C_t /\
            idt'.(id_query).(iq_failed_con) = true /\
            (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_c) /\
            (exists C_core : list SatModel.lit,
               incl C_core A_c /\
               (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
               SatModel.unsatisfiable (C_t :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) |] -*
         inc_activeR this 1 F_Added C_pending CB_pending idt' -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_con_full (Z.to_nat csz)
              with "[Hj Hone Hst Hcsz_f Hpcbuf Hlcbuf Hk Hkst Hplvl Hllvl Hpvs Hlvs Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc_f Huc_f Hfc_f Hcbld_l Hcbld_t Hpa Hpf Hpcb Hla Hlf Hlcb Hscr Hm Hu Hl Hts Hprp Hel Hpvals Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hlvtr Hlvr Hlvph Hlvel Hltr Hlct Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpva Hpls Hplb Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]").
    - (* Base `rem_j = 0`: `j = csz` -> `trace_marked_trail_to_failed(); failed_con_flag = true; assump_conflict = true;` *)
      unfold I_con_full, I_con, Rest_con.
      iDestruct 1 as "((%j & %vs_init & [%Hj_eq [%Hj_b [%Hlvs_i [%Hibvs_i [%Hsrc_i %Hmk_i]]]]] & #Hmod_c & Hj & Hone & Hst & Hcsz_f & Hpcbuf & Hlcbuf & Hk & Hkst & Hplvl & Hllvl & Hpvs & Hlvs) & (Hvc & Hpu_f & Hac & Hal & Horig & Hprot & Hna & Hacap & Hhc_f & Huc_f & Hfc_f & Hcbld_l & Hcbld_t & Hpa & Hpf & Hpcb & Hla & Hlf & Hlcb & Hscr & Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct & Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpva & Hpls & Hplb & Hlva & Hlls & Hllb & Hdb & Hwatch & Hocc & Hext) & HQ)".
      replace j with csz in * by lia.
      iStep (wp_cmp_local_field inc_tu _ Blt "j"%pstring inc_cls "constrain_sz"%pstring
                j_p this 1 1 1 csz csz false) with "Hj Hcsz_f Hst";
        [reflexivity | reflexivity | exact Hcsz_ib | exact Hcsz_ib | solve_cmp |].
      iIntros (ft_c0 Hft_c0) "(Hj & Hcsz_f & Hst)". iSplitR; [done|].
      assert (Htmi_con : TraceMarkedInv idt.(id_kd) A_c
                           (fun V => ~ SatModel.sat_clause V C_t)
                           c.(kc_trail_sz) vs_init f0).
      { constructor; fold c N.
        - pose proof (cwf_tsz_bnd _ _ Hcwf); lia.
        - exact Hlvs_i.
        - exact Hibvs_i.
        - intros u Hu Hnz_u.
          destruct (Hsrc_i u Hu Hnz_u) as [cl [Hcl_in Hcl_u]].
          pose proof Hct_v as Hct_vf; rewrite List.Forall_forall in Hct_vf.
          pose proof Hall_m1 as Hall_f; rewrite List.Forall_forall in Hall_f.
          destruct (falsified_lit_neg_on_trail _ c cl Hcwf (proj1 (Hct_vf cl Hcl_in)) (Hall_f cl Hcl_in))
            as [Hvq_b [Hnz_vq [Hvt_q _]]].
          rewrite Hcl_u in Hvq_b, Hnz_vq, Hvt_q.
          exact (conj Hvq_b (conj Hnz_vq Hvt_q)).
        - unfold f0; rewrite length_replicate_0; lia.
        - unfold f0; apply replicate_zero_failed_ib.
        - intros s _ Hnz_s; unfold f0 in Hnz_s; rewrite z_nth_replicate_0 in Hnz_s; congruence.
        - intros V Hsat _ Htr.
          apply (falsified_clause_unsat_from_marked _ idt.(id_kd) C_t vs_init V Hcwf);
            [| | exact Hsat | exact Htr].
          + apply List.Forall_forall; intros l Hl_in.
            pose proof Hct_v as Hct_vf; rewrite List.Forall_forall in Hct_vf.
            pose proof Hall_m1 as Hall_f; rewrite List.Forall_forall in Hall_f.
            exact (conj (proj1 (Hct_vf l Hl_in)) (Hall_f l Hl_in)).
          + intros l Hl_in Hlvl_pos.
            unfold C_t in Hl_in.
            apply In_iff_lookup in Hl_in as [kn Hkn].
            apply lookup_take_Some in Hkn as [Hkn_cb Hkn_lt].
            set (k := Z.of_nat kn).
            replace kn with (Z.to_nat k) in Hkn_cb by (unfold k; lia).
            pose proof (z_nth_lookup _ k 0 _ ltac:(unfold k; lia) Hkn_cb) as Hzk.
            pose proof (Hmk_i k ltac:(unfold k; lia)) as Hk_mk; cbv zeta in Hk_mk.
            rewrite Hzk in Hk_mk; exact (Hk_mk Hlvl_pos). }
      iApply (wp_stmt_inc_mcall0_void _ fn_inc_trace_marked m_inc_trace_marked _ _
                this 1
                (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 coreR idt.(id_ctrl).(ic_kp) 1 c **
                 dbR idt.(id_ctrl).(ic_kp) 1 db **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
                 int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) vs_init **
                 this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
                 int_arrR 1 idt.(id_query).(p_failed) f0)
                (Exists failed_fin : list Z,
                   [| Z.of_nat (length failed_fin) = 2 * N + 2 /\
                      List.Forall (fun z : Z => z = 0 \/ z = 1) failed_fin /\
                      (forall s : Z, 0 <= s < 2 * N + 2 ->
                         z_nth failed_fin s 0 <> 0 ->
                         exists a : Z, In a A_c /\ CdclModel.valid_lit_n N a /\ s = CdclModel.model_lit_index a) /\
                      (forall V : SatModel.valuation,
                         SatModel.sat_cnf V (F_irred_of idt.(id_kd)) ->
                         (forall a : Z, In a A_c ->
                            z_nth failed_fin (CdclModel.model_lit_index a) 0 <> 0 ->
                            SatModel.eval_lit V a = true) ->
                         ~ SatModel.sat_clause V C_t) |] **
                   this |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                   idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                   coreR idt.(id_ctrl).(ic_kp) 1 c **
                   dbR idt.(id_ctrl).(ic_kp) 1 db **
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_heur).(p_vseen)) **
                   int_arrR 1 idt.(id_kd).(kd_heur).(p_vseen) idt.(id_kd).(kd_heur).(l_vseen) **
                   this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_query).(p_failed)) **
                   int_arrR 1 idt.(id_query).(p_failed) failed_fin)
                with "[$Hmod_c $Hst $Hk $Hkst $Hm $Hu $Hl $Hts $Hprp $Hel $Hpvals $Hplvl $Hpvtr $Hpvr $Hpvph $Hpvel $Hptr $Hpct $Hlvals $Hllvl $Hlvtr $Hlvr $Hlvph $Hlvel $Hltr $Hlct $Hdb $Hpvs $Hlvs $Hpf $Hlf Hj Hone Hcsz_f Hpcbuf Hlcbuf Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc_f Huc_f Hfc_f Hcbld_l Hcbld_t Hpa Hpcb Hla Hlcb Hscr Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpva Hpls Hplb Hlva Hlls Hllb Hwatch Hocc Hext HQ]");
        [reflexivity | exact m_inc_trace_marked_in_tu | reflexivity | eexists; reflexivity | |].
      { intros Qm. iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf) & HQm)".
        iApply (wp_inc_trace_marked_raw this idt.(id_ctrl).(ic_kp)
                  idt.(id_kd).(kd_heur).(p_vseen) idt.(id_query).(p_failed)
                  1 1 1 1 1 1 1 (F_kernel_active idt) idt.(id_kd)
                  A_c (fun V => ~ SatModel.sat_clause V C_t) idt.(id_ctrl).(ic_assump_level) vs_init f0 Qm
                  Hkinv Hnu Hlvl_al (iai_assump_levels _ _ _ _ Hact) Htmi_con
                  with "[$Hst $Hk $Hkst $Hcore $Hdb $Hpvs $Hlvs $Hpf $Hlf HQm]").
        iIntros (rp failed_fin Hfin) "Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf Hrp".
        iApply ("HQm" with "[Hst Hk Hkst Hcore Hdb Hpvs Hlvs Hpf Hlf] Hrp").
        iExists failed_fin; iFrame; iPureIntro; exact Hfin. }
      iIntros "(%failed_fin & [%Hlf_f [%Hib_f [%HfinA %Hgoal]]] & Hst & Hk & Hkst & Hcore & Hdb & Hpvs & Hlvs & Hpf & Hlf)".
      (* `failed_con_flag = true; assump_conflict = true;` *)
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "failed_con_flag"%pstring _ _
                this 1 idt.(id_query).(iq_failed_con) true) with "Hfc_f Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |].
      iIntros "Hfc_f Hst".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "assump_conflict"%pstring [] _
                this 1 idt.(id_ctrl).(ic_assump_conflict) true) with "Hac Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |].
      iIntros "Hac Hst". iApply wp_block_nil.
      iApply (Kdel_int_elim j_p csz); [exact Logic.I | iFrame "Hj"].
      iApply (Kdel_int_elim one_p 1); [exact Logic.I | iFrame "Hone"].
      pose proof (finish_final_conflict_preserves_active F_Added C_pending CB_pending
                    idt (fun V => ~ SatModel.sat_clause V C_t) failed_fin true
                    Hact Hlf_f Hib_f HfinA Hgoal)
        as (Hact' & Hf_sub & Hincl & Hf_sup & Hnot_ct).
      set (idt' := idt_finish_final_conflict idt failed_fin true).
      set (C_core := filter (failed_fn_of N idt'.(id_query)) A_c).
      assert (HC_opt' : opt_constraint_of idt'.(id_query) = Some C_t)
        by (unfold opt_constraint_of, idt', idt_finish_final_conflict, query_update_failed; simpl;
            rewrite Hhc Huc; reflexivity).
      iApply (Kmeth_void_normal Q
                (inc_activeR this 1 F_Added C_pending CB_pending idt')
                with "[Hst Hk Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc_f Huc_f Hfc_f Hcbld_l Hcbld_t Hcsz_f Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hkst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]").
      { iSplitR "HQ".
        - unfold inc_activeR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, heurR; simpl.
          iFrame; iPureIntro; exact Hact'.
        - iIntros (rp) "Hact_r Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hact_r Hrp").
          refine (conj eq_refl (conj eq_refl (conj Hpu (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj HC_opt' (conj HC_opt_eq (conj eq_refl (conj Hf_sub _)))))))))))))).
          exists C_core; refine (conj Hincl (conj Hf_sup _)).
          intros [V HV]. inversion HV as [| ? ? HV_ct HV_rest]; subst.
          exact (Hnot_ct V HV_rest HV_ct). }
    - (* Step `rem_j = S rem_j'`: `0 <= j < csz` *)
      intros rem_j'. unfold I_con_full, I_con.
      iDestruct 1 as "((%j & %vs_j & [%Hj_eq [%Hj_b [%Hlvs_j [%Hibvs_j [%Hsrc_j %Hmk_j]]]]] & #Hmod_c & Hj & Hone & Hst & Hcsz_f & Hpcbuf & Hlcbuf & Hk & Hkst & Hplvl & Hllvl & Hpvs & Hlvs) & Hrest_c & HQ)".
      assert (Hj_lt : 0 <= j < csz) by lia.
      assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      set (clit := z_nth idt.(id_query).(l_cbuf) j 0).
      assert (Hlk_clit : idt.(id_query).(l_cbuf) !! Z.to_nat j = Some clit)
        by (apply lookup_lt_z_nth; lia).
      assert (Hin_clit : In clit C_t).
      { unfold C_t; apply In_iff_lookup; exists (Z.to_nat j).
        rewrite lookup_take_lt; [exact Hlk_clit | lia]. }
      pose proof Hct_v as Hct_vf; rewrite List.Forall_forall in Hct_vf.
      pose proof (proj1 (Hct_vf clit Hin_clit)) as Hv_clit.
      set (cv := Z.abs clit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_clit) as Hcv_b; change (SatModel.lit_var clit) with cv in Hcv_b.
      assert (Hclit_abs_ib : -2147483647 <= clit <= 2147483647)
        by (destruct Hv_clit; unfold MAX_KERNEL_VARS in *; lia).
      set (clvl := vlevel_of_core c cv).
      assert (Hlk_clvl : c.(l_vlevel) !! Z.to_nat cv = Some clvl).
      { unfold clvl, vlevel_of_core; fold N.
        replace ((1 <=? cv) && (cv <=? N)) with true by lia.
        apply lookup_lt_z_nth; pose proof (cwf_len_vlevel _ _ Hcwf); lia. }
      pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vlevel _ _ Hcwf) Hlk_clvl) as Hclvl_b; cbv beta in Hclvl_b.
      assert (Hclvl_ib : int_bound clvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_local_field inc_tu _ Blt "j"%pstring inc_cls "constrain_sz"%pstring
                j_p this 1 1 1 j csz true) with "Hj Hcsz_f Hst";
        [reflexivity | reflexivity | exact Hj_ib | exact Hcsz_ib | solve_cmp |].
      iIntros (ft_jc Hft_jc) "(Hj & Hcsz_f & Hst)". iExists true. iSplitR; [done|].
      iStep (wp_decl_int_arr_inc inc_tu _ "clit"%pstring inc_cls "constrain_buf"%pstring "j"%pstring false)
        with "Hpcbuf Hlcbuf Hj Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_clit |].
      iIntros (clit_p) "Hpcbuf Hlcbuf Hj Hst Hclit".
      iStep wp_decl_k_abs_lit with "Hmod_c Hk Hst Hkst Hclit";
        [discriminate | reflexivity | reflexivity | exact Hclit_abs_ib |].
      iIntros (cv_p) "Hk Hst Hkst Hclit Hcv"; fold cv.
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplvl Hllvl Hcv";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_clvl |].
      iIntros (clvl_p) "Hk Hst Hkst Hplvl Hllvl Hcv Hclvl".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (0 < clvl))
                (clvl_p |-> primR Tint 1$m (Vint clvl))) with "Hclvl";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (Hclvl_pos_b) "Hclvl". apply bool_decide_eq_true_1 in Hclvl_pos_b.
        destruct (lookup_lt_is_Some_2 vs_j (Z.to_nat cv) ltac:(lia)) as [old_vsc Hlk_vsc].
        iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpvs Hlvs Hcv Hone";
          [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vsc |].
        iIntros "Hk Hst Hkst Hpvs Hlvs Hcv Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
        iIntros "Hj". iApply wp_block_nil.
        iApply (Kdel_int_elim clvl_p clvl); [exact Logic.I | iFrame "Hclvl"].
        iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
        iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
        iApply Kloop_elim_normal. iNext.
        unfold I_con_full, I_con. iFrame "Hrest_c HQ Hmod_c".
        iExists (j + 1), (<[Z.to_nat cv := 1]> vs_j). iFrame. iPureIntro.
        split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvs_j |
          split; [apply Forall_insert_Z; [exact Hibvs_j | right; reflexivity] | split]]]].
        * intros u Hu Hnz_u.
          destruct (Z.eq_dec u cv) as [-> | Hu_ne];
            [exists clit; exact (conj Hin_clit eq_refl) |
             rewrite z_nth_insert_ne in Hnz_u; [exact (Hsrc_j u Hu Hnz_u) | lia..]].
        * intros k Hk; cbv zeta.
          destruct (Z.eq_dec k j) as [-> | Hk_ne].
          -- fold clit; change (SatModel.lit_var clit) with cv; intros _; rewrite z_nth_insert_eq; lia.
          -- intros Hklvl_pos.
             pose proof (Hmk_j k ltac:(lia) Hklvl_pos) as Hprev.
             destruct (Z.eq_dec (SatModel.lit_var (z_nth idt.(id_query).(l_cbuf) k 0)) cv) as [-> | Hne_q];
               [rewrite z_nth_insert_eq; lia |
                rewrite z_nth_insert_ne; [exact Hprev | lia | unfold SatModel.lit_var; lia | exact (not_eq_sym Hne_q)]].
      + iIntros (Hclvl_le_b) "Hclvl". apply bool_decide_eq_false_1 in Hclvl_le_b.
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
        iIntros "Hj". iApply wp_block_nil.
        iApply (Kdel_int_elim clvl_p clvl); [exact Logic.I | iFrame "Hclvl"].
        iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
        iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
        iApply Kloop_elim_normal. iNext.
        unfold I_con_full, I_con. iFrame "Hrest_c HQ Hmod_c".
        iExists (j + 1), vs_j. iFrame. iPureIntro.
        split; [lia | split; [lia | split; [exact Hlvs_j | split; [exact Hibvs_j | split; [exact Hsrc_j |]]]]].
        intros k Hk; cbv zeta.
        destruct (Z.eq_dec k j) as [-> | Hk_ne];
          [fold clit; change (SatModel.lit_var clit) with cv; fold clvl; lia |
           exact (Hmk_j k ltac:(lia))].
    - (* Establish `I_con_full` at `j = 0`, `vs_j = l_vseen` *)
      unfold I_con_full, I_con, Rest_con. iFrame "Hmod HQ".
      iSplitL "Hj Hone Hst Hcsz_f Hpcbuf Hlcbuf Hk Hkst Hplvl Hllvl Hpvs Hlvs".
      { iExists 0, idt.(id_kd).(kd_heur).(l_vseen). iFrame. iPureIntro.
        pose proof (hwf_len_vseen _ _ Hhwf) as Hlvs0.
        split; [lia | split; [lia | split; [exact Hlvs0 | split; [|split]]]].
        - eapply List.Forall_impl; [|exact (hwf_vseen_zero _ _ Hhwf)].
          intros x Hx; cbv beta in Hx; left; symmetry; exact Hx.
        - intros u Hu Hnz.
          pose proof (Forall_z_nth (eq 0) _ u 0 (hwf_vseen_zero _ _ Hhwf) ltac:(lia)) as Hu0;
            cbv beta in Hu0; congruence.
        - intros k Hk; lia. }
      iFrame.
  Qed.

(* ========================================================================== *)
(** ** 4. Concrete BRiCk Proofs of Search Epoch Helpers (Methods 5–6)         *)
(* ========================================================================== *)

  (* ------------------------------------------------------------------------ *)
  (** *** 4.1 `IncrementalKernel::restart_search()`                           *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_restart_search
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_perm_unsat)      = idt.(id_ctrl).(ic_perm_unsat) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_ctrl).(ic_assump_level)    = 0 /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_core).(kc_max_var)         = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_kd).(kd_core).(kc_unsat)           = idt.(id_kd).(kd_core).(kc_unsat) /\
          idt'.(id_kd).(kd_core).(kc_level)           = 0 /\
          idt'.(id_kd).(kd_core).(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) /\
          idt'.(id_kd).(kd_heur).(kh_conflicts)    = idt.(id_kd).(kd_heur).(kh_conflicts) /\
          idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
          idt'.(id_kd).(kd_db)    = idt.(id_kd).(kd_db) /\
          idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
          idt'.(id_kd).(kd_occ)   = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)   = idt.(id_kd).(kd_ext) /\
          F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_restart_search [this] Q.
  Proof.
    unfold m_inc_restart_search.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
    pose proof (kinv_heur _ _ Hkinv0) as Hhwf0.
    set (h0 := idt.(id_kd).(kd_heur)) in *.
    set (ridx := h0.(kh_restart_idx)) in *.
    set (cf := h0.(kh_conflicts)) in *.
    pose proof (hwf_ridx_bnd _ _ Hhwf0) as Hridx_b; fold ridx in Hridx_b.
    pose proof (hwf_confl_bnd _ _ Hhwf0) as Hcf_b; fold cf in Hcf_b.
    assert (Hridx_ib : int_bound ridx) by (unfold int_bound; lia).
    assert (Hcf_ib : int_bound cf) by (unfold int_bound; lia).
    assert (H1e8_ib : int_bound 100000000) by (unfold int_bound; lia).
    assert (H1e9_ib : int_bound 1000000000) by (unfold int_bound; lia).
    unfold inc_rawR, incCtrlR, kernel_rawR, heurR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & (Hcf_f & Hridx_f & Hnres_f & Hnred_f & Hninp_f & Hrrem_f & Hbt_f & Hsc_f & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext))".
    (* `k->backtrack(0);` *)
    iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore";
      [reflexivity | exact Hcwf0 |].
    iIntros (c' [Hcwf' [Hmv' [Hku' [Hlvl' [Hev' [Hel' Hl0']]]]]]) "Hk Hst Hkst Hcore".
    (* `assump_level = 0;` *)
    iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring _ _
              this 1 idt.(id_ctrl).(ic_assump_level) 0) with "Hal Hst";
      [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |].
    iIntros "Hal Hst".
    (* `int ridx = k->restart_idx; int lu = k->compute_luby(ridx);` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hridx_f"; [reflexivity|].
    iIntros (ridx_p) "Hk Hst Hkst Hridx_f Hridx"; fold ridx.
    iStep wp_decl_k_compute_luby with "Hmod Hk Hst Hkst Hridx";
      [discriminate | reflexivity | reflexivity | exact Hridx_ib |].
    iIntros (lu_p lu Hlu_b) "Hk Hst Hkst Hridx Hlu".
    assert (Hlu_ib : int_bound lu) by (unfold int_bound; lia).
    set (ridx' := if ridx <? 100000000 then ridx + 1 else ridx).
    assert (Hridx'_b : 1 <= ridx' <= 100000000)
      by (unfold ridx'; destruct (Z.ltb_spec ridx 100000000); lia).
    set (delta := 64 * lu).
    assert (H64_ib : int_bound 64) by (unfold int_bound; lia).
    assert (Hdelta_ib : int_bound delta) by (unfold delta, int_bound; lia).
    set (nres' := if cf <? 1000000000 then cf + delta else h0.(kh_next_restart)).
    assert (Hnres'_b : 0 <= nres' <= 1100000000)
      by (pose proof (hwf_nres_bnd _ _ Hhwf0); unfold nres', delta;
          destruct (Z.ltb_spec cf 1000000000); lia).
    (* Helper continuation after `if (ridx < 100000000)`: *)
    assert (Hafter_ridx :
      ridx_p |-> primR Tint 1$m (Vint ridx) **
      lu_p   |-> primR Tint 1$m (Vint lu) **
      this |-> structR inc_cls 1$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
      this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
      this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
      this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
      incOrigR this 1 idt.(id_orig) ** incProtR this 1 idt.(id_prot) **
      incQueryR this 1 idt.(id_query) ** incScratchR this 1 idt.(id_scratch) **
      idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
      coreR idt.(id_ctrl).(ic_kp) 1 c' **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "conflicts"%pstring)) |-> primR Tint 1$m (Vint cf) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restart_idx"%pstring)) |-> primR Tint 1$m (Vint ridx') **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_restart"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_restart)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_reduce"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_reduce)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_inprobe"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_next_inprobe)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restarts_rem"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_restarts_rem)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_bump_tick)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint h0.(kh_stamp_counter)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vseen)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vact)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_lstamp)) **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
      int_arrR 1 h0.(p_vseen) h0.(l_vseen) ** int_arrR 1 h0.(p_vact) h0.(l_vact) **
      int_arrR 1 h0.(p_lstamp) h0.(l_lstamp) ** int_arrR 1 h0.(p_learnt) h0.(l_learnt) **
      dbR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_db) **
      watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
      occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
      extR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_ext) **
      (Forall (rp : ptr) (idt' : IncData),
         [| idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
            idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
            idt'.(id_ctrl).(ic_perm_unsat) = idt.(id_ctrl).(ic_perm_unsat) /\
            idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
            idt'.(id_ctrl).(ic_assump_level) = 0 /\
            idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
            idt'.(id_query) = idt.(id_query) /\ idt'.(id_scratch) = idt.(id_scratch) /\
            idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
            idt'.(id_kd).(kd_core).(kc_unsat) = idt.(id_kd).(kd_core).(kc_unsat) /\
            idt'.(id_kd).(kd_core).(kc_level) = 0 /\
            idt'.(id_kd).(kd_core).(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) /\
            (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) /\
            idt'.(id_kd).(kd_heur).(kh_conflicts) = idt.(id_kd).(kd_heur).(kh_conflicts) /\
            idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
            idt'.(id_kd).(kd_db) = idt.(id_kd).(kd_db) /\
            idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
            idt'.(id_kd).(kd_occ) = idt.(id_kd).(kd_occ) /\
            idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
            F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) |] -*
         inc_activeR this 1 F_Added C_pending CB_pending idt' -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_block inc_tu
            (Rbind "lu"%pstring lu_p (Rbind "ridx"%pstring ridx_p (Remp (Some this) None Tvoid)))
            [Sdecl [Dvar "delta"%pstring Tint (Some (Ebinop Bmul (Eint 64 Tint) (Ecast Cl2r (Evar "lu"%pstring Tint)) Tint))];
             Sdecl [Dvar "cf"%pstring Tint (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "conflicts"%pstring) false Tint)))];
             Sif None None (Ebinop Blt (Ecast Cl2r (Evar "cf"%pstring Tint)) (Eint 1000000000 Tint) Tbool)
               (Sseq [Sexpr (Eassign (Emember true k_expr (field_name.Id "next_restart"%pstring) false Tint)
                               (Ebinop Badd (Ecast Cl2r (Evar "cf"%pstring Tint)) (Ecast Cl2r (Evar "delta"%pstring Tint)) Tint) Tint)])
               Sskip]
            (Kdel_int lu_p (Kdel_int ridx_p (Kmeth Q)))).
    { iIntros "(Hridx & Hlu & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore & Hcf_f & Hridx_f & Hnres_f & Hnred_f & Hninp_f & Hrrem_f & Hbt_f & Hsc_f & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb & Hdb & Hwatch & Hocc & Hext & HQ)".
      iStep (wp_decl_int_op_const_var_inc _ "delta"%pstring "lu"%pstring Bmul _ _ lu_p 1 64 lu delta)
        with "Hlu";
        [discriminate | reflexivity | exact H64_ib | exact Hlu_ib | exact Hdelta_ib | reflexivity |].
      iIntros (delta_p) "Hlu Hdelta".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hcf_f"; [reflexivity|].
      iIntros (cf_p) "Hk Hst Hkst Hcf_f Hcf".
      destruct (active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c'
                  Hact Hcwf' Hmv' Hku' Hlvl' Hev' Hel' Hl0') as [Hact1 HF_irr1].
      set (h' := {| kh_conflicts := cf; kh_restart_idx := ridx'; kh_next_restart := nres';
                    kh_next_reduce := h0.(kh_next_reduce); kh_next_inprobe := h0.(kh_next_inprobe);
                    kh_restarts_rem := h0.(kh_restarts_rem); kh_bump_tick := h0.(kh_bump_tick);
                    kh_stamp_counter := h0.(kh_stamp_counter);
                    p_vseen := h0.(p_vseen); l_vseen := h0.(l_vseen);
                    p_vact := h0.(p_vact); l_vact := h0.(l_vact);
                    p_lstamp := h0.(p_lstamp); l_lstamp := h0.(l_lstamp);
                    p_learnt := h0.(p_learnt); l_learnt := h0.(l_learnt) |}).
      set (idt' := {| id_ctrl := (idt_backtrack_0 idt c').(id_ctrl);
                      id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                      id_query := idt.(id_query); id_scratch := idt.(id_scratch);
                      id_kd := {| kd_core := c'; kd_heur := h';
                                  kd_db := idt.(id_kd).(kd_db); kd_watch := idt.(id_kd).(kd_watch);
                                  kd_occ := idt.(id_kd).(kd_occ); kd_ext := idt.(id_kd).(kd_ext) |} |}).
      assert (Hhwf' : HeurWF c'.(kc_max_var) h')
        by (rewrite Hmv'; destruct Hhwf0; constructor; simpl; assumption).
      assert (Hkinv' : KernelInv (F_kernel_active idt') idt'.(id_kd)).
      { pose proof (iai_kernel _ _ _ _ Hact1) as Hk1.
        destruct Hk1 as [? ? ? ? ? ? [? ?]];
          constructor; unfold idt', idt_backtrack_0, F_kernel_active, F_irred_of, ReasonInv in *;
          cbv zeta in *; simpl in *; try assumption.
        constructor; unfold F_irred_of, ReasonInv in *; cbv zeta in *; simpl in *; assumption. }
      assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
      { destruct Hact1; constructor;
          unfold idt', idt_backtrack_0, F_kernel_active, F_irred_of,
                 assump_list_of, opt_constraint_of, cbld_clause_of in *;
          cbv zeta in *; simpl in *; try assumption. }
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (cf < 1000000000))
                (cf_p |-> primR Tint 1$m (Vint cf))) with "Hcf";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hcf_ib | exact H1e9_ib | solve_cmp] |].
      iSplit.
      - iIntros (Hcf_lt) "Hcf". apply bool_decide_eq_true_1 in Hcf_lt.
        assert (Hnres'_eq : nres' = cf + delta)
          by (unfold nres'; replace (cf <? 1000000000) with true by lia; reflexivity).
        assert (Hcfd_ib : int_bound (cf + delta)) by (unfold delta, int_bound in *; lia).
        iStep (wp_stmt_set_k_field_vars _ "next_restart"%pstring "cf"%pstring "delta"%pstring Badd [] _
                  this idt.(id_ctrl).(ic_kp) cf_p delta_p 1 1 1 1 1
                  h0.(kh_next_restart) cf delta (cf + delta))
          with "Hk Hst Hkst Hnres_f Hcf Hdelta";
          [reflexivity | reflexivity | reflexivity | exact Hcf_ib | exact Hdelta_ib | exact Hcfd_ib | reflexivity |].
        iIntros "Hk Hst Hkst Hnres_f Hcf Hdelta".
        iEval (rewrite -Hnres'_eq) in "Hnres_f".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim cf_p cf); [exact Logic.I | iFrame "Hcf"].
        iApply (Kdel_int_elim delta_p delta); [exact Logic.I | iFrame "Hdelta"].
        iApply (Kdel_int_elim lu_p lu); [exact Logic.I | iFrame "Hlu"].
        iApply (Kdel_int_elim ridx_p ridx); [exact Logic.I | iFrame "Hridx"].
        iApply (Kmeth_void_normal Q
                  (inc_activeR this 1 F_Added C_pending CB_pending idt')
                  with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hbt_f Hsc_f Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]").
        { iSplitR "HQ"; [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact' |].
          iIntros (rp) "Hact_r Hrp". iApply ("HQ" $! rp idt' with "[%] Hact_r Hrp").
          exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj Hmv' (conj Hku' (conj Hlvl' (conj Hev' (conj Hel'
                  (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl HF_irr1)))))))))))))))))))). }
      - iIntros (Hcf_ge) "Hcf". apply bool_decide_eq_false_1 in Hcf_ge.
        assert (Hnres'_eq : nres' = h0.(kh_next_restart))
          by (unfold nres'; replace (cf <? 1000000000) with false by lia; reflexivity).
        iEval (rewrite -Hnres'_eq) in "Hnres_f".
        iApply wp_block_nil.
        iApply (Kdel_int_elim cf_p cf); [exact Logic.I | iFrame "Hcf"].
        iApply (Kdel_int_elim delta_p delta); [exact Logic.I | iFrame "Hdelta"].
        iApply (Kdel_int_elim lu_p lu); [exact Logic.I | iFrame "Hlu"].
        iApply (Kdel_int_elim ridx_p ridx); [exact Logic.I | iFrame "Hridx"].
        iApply (Kmeth_void_normal Q
                  (inc_activeR this 1 F_Added C_pending CB_pending idt')
                  with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hbt_f Hsc_f Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]").
        { iSplitR "HQ"; [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact' |].
          iIntros (rp) "Hact_r Hrp". iApply ("HQ" $! rp idt' with "[%] Hact_r Hrp").
          exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj Hmv' (conj Hku' (conj Hlvl' (conj Hev' (conj Hel'
                  (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl HF_irr1)))))))))))))))))))). } }
    (* Step `if (ridx < 100000000)` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (ridx < 100000000))
              (ridx_p |-> primR Tint 1$m (Vint ridx))) with "Hridx";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hridx_ib | exact H1e8_ib | solve_cmp] |].
    iSplit.
    - iIntros (Hridx_lt) "Hridx". apply bool_decide_eq_true_1 in Hridx_lt.
      assert (Hridx'_eq : ridx' = ridx + 1)
        by (unfold ridx'; replace (ridx <? 100000000) with true by lia; reflexivity).
      assert (Hridx1_ib : int_bound (ridx + 1)) by (unfold int_bound; lia).
      iStep (wp_stmt_set_k_field_var_const _ "restart_idx"%pstring "ridx"%pstring Badd [] _
                this idt.(id_ctrl).(ic_kp) ridx_p 1 1 1 1 ridx ridx 1 (ridx + 1))
        with "Hk Hst Hkst Hridx_f Hridx";
        [reflexivity | reflexivity | exact Hridx_ib | exact int_bound_1 | exact Hridx1_ib | reflexivity |].
      iIntros "Hk Hst Hkst Hridx_f Hridx".
      iEval (rewrite -Hridx'_eq) in "Hridx_f".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply Hafter_ridx. iFrame.
    - iIntros (Hridx_ge) "Hridx". apply bool_decide_eq_false_1 in Hridx_ge.
      assert (Hridx'_eq : ridx' = ridx)
        by (unfold ridx'; replace (ridx <? 100000000) with false by lia; reflexivity).
      iEval (fold h0 ridx; rewrite -Hridx'_eq) in "Hridx_f".
      iApply Hafter_ridx. iFrame.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 4.2 `IncrementalKernel::reduce_search()`                            *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_reduce_search
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_core).(kc_max_var)         = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_kd).(kd_core).(kc_unsat)           = idt.(id_kd).(kd_core).(kc_unsat) /\
          idt'.(id_kd).(kd_core).(kc_level)           = idt.(id_kd).(kd_core).(kc_level) /\
          idt'.(id_kd).(kd_core).(kc_trail_sz)        = idt.(id_kd).(kd_core).(kc_trail_sz) /\
          idt'.(id_kd).(kd_core).(kc_propagated)      = idt.(id_kd).(kd_core).(kc_propagated) /\
          idt'.(id_kd).(kd_core).(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) /\
          (forall l : Z, assign_of_core idt'.(id_kd).(kd_core) l = assign_of_core idt.(id_kd).(kd_core) l) /\
          (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) /\
          (forall v : Z, vlevel_of_core idt'.(id_kd).(kd_core) v = vlevel_of_core idt.(id_kd).(kd_core) v) /\
          idt'.(id_kd).(kd_core).(l_trail)   = idt.(id_kd).(kd_core).(l_trail) /\
          idt'.(id_kd).(kd_core).(l_control) = idt.(id_kd).(kd_core).(l_control) /\
          idt'.(id_kd).(kd_heur).(kh_conflicts)    = idt.(id_kd).(kd_heur).(kh_conflicts) /\
          idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
          idt'.(id_kd).(kd_occ) = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
          F_irred_of idt'.(id_kd)         = F_irred_of idt.(id_kd) /\
          kernel_cdcl_rank idt'.(id_kd)   = kernel_cdcl_rank idt.(id_kd) /\
          kernel_solver_fuel idt'.(id_kd) = kernel_solver_fuel idt.(id_kd) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_reduce_search [this] Q.
  Proof.
    unfold m_inc_reduce_search.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    unfold inc_rawR, incCtrlR.
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & Hkraw)".
    (* `k->compact_clauses(false);` *)
    iStep wp_stmt_k_compact_clauses_false with "Hmod Hk Hst Hkraw";
      [reflexivity | exact Hkinv0 |].
    iIntros (kd1 (Hkinv1 & Hmv1 & Hku1 & Hlvl1 & Htsz1 & Hprp1 & Hev1 & Hass1 & Hel1 & Hvlvl1 & Hheur1 & Hocc1 & Hext1 & HF1 & Hrk1 & Hfuel1 & Htr1 & Hct1))
      "Hk Hst Hkraw".
    pose proof (kinv_heur _ _ Hkinv1) as Hhwf1.
    set (h1 := kd1.(kd_heur)) in *.
    set (cf := h1.(kh_conflicts)) in *.
    pose proof (hwf_confl_bnd _ _ Hhwf1) as Hcf_b; fold cf in Hcf_b.
    assert (Hcf_ib : int_bound cf) by (unfold int_bound; lia).
    assert (H1e9_ib : int_bound 1000000000) by (unfold int_bound; lia).
    assert (H2500_ib : int_bound 2500) by (unfold int_bound; lia).
    set (nred' := if cf <? 1000000000 then cf + 2500 else h1.(kh_next_reduce)).
    assert (Hnred'_b : 0 <= nred' <= 1100000000)
      by (pose proof (hwf_nred_bnd _ _ Hhwf1); unfold nred'; destruct (Z.ltb_spec cf 1000000000); lia).
    set (h' := {| kh_conflicts := cf; kh_restart_idx := h1.(kh_restart_idx);
                  kh_next_restart := h1.(kh_next_restart); kh_next_reduce := nred';
                  kh_next_inprobe := h1.(kh_next_inprobe); kh_restarts_rem := h1.(kh_restarts_rem);
                  kh_bump_tick := h1.(kh_bump_tick); kh_stamp_counter := h1.(kh_stamp_counter);
                  p_vseen := h1.(p_vseen); l_vseen := h1.(l_vseen);
                  p_vact := h1.(p_vact); l_vact := h1.(l_vact);
                  p_lstamp := h1.(p_lstamp); l_lstamp := h1.(l_lstamp);
                  p_learnt := h1.(p_learnt); l_learnt := h1.(l_learnt) |}).
    set (kd' := {| kd_core := kd1.(kd_core); kd_heur := h'; kd_db := kd1.(kd_db);
                   kd_watch := kd1.(kd_watch); kd_occ := kd1.(kd_occ); kd_ext := kd1.(kd_ext) |}).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                    id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := kd' |}).
    assert (Hhwf' : HeurWF kd1.(kd_core).(kc_max_var) h')
      by (destruct Hhwf1; constructor; simpl; assumption).
    assert (Hkinv' : KernelInv (F_kernel_active idt') kd').
    { destruct Hkinv1 as [? ? ? ? ? ? [? ?]];
        constructor; unfold idt', kd', F_kernel_active, F_irred_of, ReasonInv in *;
        cbv zeta in *; simpl in *; try assumption.
      constructor; unfold F_irred_of, ReasonInv in *; cbv zeta in *; simpl in *; assumption. }
    assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
    { constructor; simpl.
      - exact Hkinv'.
      - rewrite Hku1; exact (iai_perm_sync _ _ _ _ Hact).
      - exact (iai_synced _ _ _ _ Hact).
      - rewrite Hlvl1; exact (iai_al_bnd _ _ _ _ Hact).
      - rewrite Hmv1; exact (iai_ctrl _ _ _ _ Hact).
      - rewrite Hmv1; exact (iai_orig _ _ _ _ Hact).
      - rewrite Hmv1; exact (iai_prot _ _ _ _ Hact).
      - rewrite Hmv1; exact (iai_query _ _ _ _ Hact).
      - rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact).
      - exact (iai_added_sem _ _ _ _ Hact).
      - exact (iai_abuf_sem _ _ _ _ Hact).
      - exact (iai_cbld_sem _ _ _ _ Hact).
      - cbv zeta; simpl; rewrite Hmv1 Hku1.
        destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
        refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
        intros Hpu0 Hnu0 v Hv Hpv; rewrite (Hel1 v); exact (Hp2 Hpu0 Hnu0 v Hv Hpv).
      - intros d Hd. unfold control_of_core; rewrite Htr1 Hct1.
        exact (iai_assump_levels _ _ _ _ Hact d Hd).
      - cbv zeta; simpl; rewrite Hlvl1.
        intros Hgt.
        destruct (iai_above_assump _ _ _ _ Hact Hgt) as [Haa Hac_c].
        split.
        + intros a Ha; rewrite (Hass1 a) (Hvlvl1 (SatModel.lit_var a)); exact (Haa a Ha).
        + intros Hhc0; destruct (Hac_c Hhc0) as [cl [Hcl_in [Hcl_a Hcl_l]]].
          exists cl; rewrite (Hass1 cl) (Hvlvl1 (SatModel.lit_var cl)); exact (conj Hcl_in (conj Hcl_a Hcl_l)).
      - cbv zeta; simpl; rewrite Hmv1 Hku1 Hext1.
        intros Hpu0 Hnu0 Hpos.
        unfold F_irred_of, idt', kd' in *; simpl in *; rewrite HF1.
        exact (iai_uspi_protected _ _ _ _ Hact Hpu0 Hnu0 Hpos).
      - unfold idt', kd'; simpl; rewrite Hku1 Hext1; intros Hpu0 Hnu0 Hirr.
        unfold F_irred_of in *; simpl in *; rewrite HF1.
        exact (iai_restore_sem _ _ _ _ Hact Hpu0 Hnu0 Hirr). }
    unfold kernel_rawR, heurR.
    iDestruct "Hkraw" as "(Hkst & Hcore & (Hcf_f & Hridx_f & Hnres_f & Hnred_f & Hninp_f & Hrrem_f & Hbt_f & Hsc_f & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext)".
    iEval (fold h1) in "Hnred_f".
    (* `int cf = k->conflicts; if (cf < 1000000000) { k->next_reduce = cf + 2500; }` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hcf_f"; [reflexivity|].
    iIntros (cf_p) "Hk Hst Hkst Hcf_f Hcf"; fold cf.
    iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (cf < 1000000000))
              (cf_p |-> primR Tint 1$m (Vint cf))) with "Hcf";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hcf_ib | exact H1e9_ib | solve_cmp] |].
    iSplit.
    - iIntros (Hcf_lt) "Hcf". apply bool_decide_eq_true_1 in Hcf_lt.
      assert (Hnred'_eq : nred' = cf + 2500)
        by (unfold nred'; replace (cf <? 1000000000) with true by lia; reflexivity).
      assert (Hcf2_ib : int_bound (cf + 2500)) by (unfold int_bound; lia).
      iStep (wp_stmt_set_k_field_var_const _ "next_reduce"%pstring "cf"%pstring Badd [] _
                this idt.(id_ctrl).(ic_kp) cf_p 1 1 1 1 h1.(kh_next_reduce) cf 2500 (cf + 2500))
        with "Hk Hst Hkst Hnred_f Hcf";
        [reflexivity | reflexivity | exact Hcf_ib | exact H2500_ib | exact Hcf2_ib | reflexivity |].
      iIntros "Hk Hst Hkst Hnred_f Hcf".
      iEval (rewrite -Hnred'_eq) in "Hnred_f".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
      iApply (Kdel_int_elim cf_p cf); [exact Logic.I | iFrame "Hcf"].
      iApply (Kmeth_void_normal Q
                (inc_activeR this 1 F_Added C_pending CB_pending idt')
                with "[Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hbt_f Hsc_f Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]").
      { iSplitR "HQ"; [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact' |].
        iIntros (rp) "Hact_r Hrp". iApply ("HQ" $! rp idt' with "[%] Hact_r Hrp").
        assert (Hcf_eq : cf = idt.(id_kd).(kd_heur).(kh_conflicts)) by (unfold cf; rewrite Hheur1; reflexivity).
        assert (Hrrem_eq : h1.(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem)) by (rewrite Hheur1; reflexivity).
        exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                (conj Hmv1 (conj Hku1 (conj Hlvl1 (conj Htsz1 (conj Hprp1 (conj Hev1
                (conj Hass1 (conj Hel1 (conj Hvlvl1 (conj Htr1 (conj Hct1
                (conj Hcf_eq (conj Hrrem_eq (conj Hocc1 (conj Hext1
                (conj HF1 (conj Hrk1 Hfuel1)))))))))))))))))))))). }
    - iIntros (Hcf_ge) "Hcf". apply bool_decide_eq_false_1 in Hcf_ge.
      assert (Hnred'_eq : nred' = h1.(kh_next_reduce))
        by (unfold nred'; replace (cf <? 1000000000) with false by lia; reflexivity).
      iEval (rewrite -Hnred'_eq) in "Hnred_f".
      iApply wp_block_nil.
      iApply (Kdel_int_elim cf_p cf); [exact Logic.I | iFrame "Hcf"].
      iApply (Kmeth_void_normal Q
                (inc_activeR this 1 F_Added C_pending CB_pending idt')
                with "[Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hbt_f Hsc_f Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext HQ]").
      { iSplitR "HQ"; [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact' |].
        iIntros (rp) "Hact_r Hrp". iApply ("HQ" $! rp idt' with "[%] Hact_r Hrp").
        assert (Hcf_eq : cf = idt.(id_kd).(kd_heur).(kh_conflicts)) by (unfold cf; rewrite Hheur1; reflexivity).
        assert (Hrrem_eq : h1.(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem)) by (rewrite Hheur1; reflexivity).
        exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                (conj Hmv1 (conj Hku1 (conj Hlvl1 (conj Htsz1 (conj Hprp1 (conj Hev1
                (conj Hass1 (conj Hel1 (conj Hvlvl1 (conj Htr1 (conj Hct1
                (conj Hcf_eq (conj Hrrem_eq (conj Hocc1 (conj Hext1
                (conj HF1 (conj Hrk1 Hfuel1)))))))))))))))))))))). }
  Qed.

(* ========================================================================== *)
(** ** 5. Incremental Assumption/Constraint Check & Search Decision (7–8)     *)
(* ========================================================================== *)

  (** Pure `IncActiveInv` preservation lemmas for the 3 incremental decision modes: *)
  Definition idt_decide_lit (idt : IncData) (dlit new_al : Z) : IncData :=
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
         {| kd_core  := core_assign_lit (core_bump_level idt.(id_kd).(kd_core)) dlit (-1);
            kd_heur  := idt.(id_kd).(kd_heur);
            kd_db    := idt.(id_kd).(kd_db);
            kd_watch := idt.(id_kd).(kd_watch);
            kd_occ   := idt.(id_kd).(kd_occ);
            kd_ext   := idt.(id_kd).(kd_ext) |} |}.

  Lemma decide_lit_F_irred_eq
      (F_orig : SatModel.cnf) (kd0 : KernelData) (dlit : Z) :
    KernelInv F_orig kd0 ->
    CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) dlit ->
    elim_of_core kd0.(kd_core) (SatModel.lit_var dlit) = false ->
    assign_of_core kd0.(kd_core) dlit = 0 ->
    let c' := core_assign_lit (core_bump_level kd0.(kd_core)) dlit (-1) in
    let kd' := {| kd_core := c'; kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                  kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |} in
    F_irred_of kd' = F_irred_of kd0.
  Proof.
    intros Hkinv Hvlit Helim Ha0 c' kd'.
    set (c0 := kd0.(kd_core)) in *.
    set (N := c0.(kc_max_var)) in *.
    pose proof (kinv_core _ _ Hkinv) as Hcwf0; fold c0 in Hcwf0.
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Helim Ha0).
    pose proof (cwf_vars_bnd _ _ Hcwf0); pose proof (cwf_lvl_bnd _ _ Hcwf0).
    pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_elim_bnd _ _ Hcwf0).
    pose proof (cwf_len_trail _ _ Hcwf0); pose proof (cwf_len_vlevel _ _ Hcwf0).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlit).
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

  Lemma active_decide_assump_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (alit : Z) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) = idt.(id_ctrl).(ic_assump_level) ->
    In alit (assump_list_of idt.(id_query)) ->
    CdclModel.valid_lit_n idt.(id_kd).(kd_core).(kc_max_var) alit ->
    elim_of_core idt.(id_kd).(kd_core) (SatModel.lit_var alit) = false ->
    assign_of_core idt.(id_kd).(kd_core) alit = 0 ->
    let al' := idt.(id_ctrl).(ic_assump_level) + 1 in
    let idt' := idt_decide_lit idt alit al' in
    IncActiveInv F_Added C_pending CB_pending idt' /\
    F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
    (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat.
  Proof.
    intros Hact Hpu Hnu Hlvl_eq Hin_A Hvlit Helim Ha0 al' idt'.
    set (c0 := idt.(id_kd).(kd_core)) in *.
    set (N := c0.(kc_max_var)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold c0 in Hcwf0.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b; fold c0 in Hal_b.
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Helim Ha0).
    pose proof (cwf_level_le_trail_sz _ _ Hcwf0).
    pose proof (cwf_vars_bnd _ _ Hcwf0); pose proof (cwf_lvl_bnd _ _ Hcwf0).
    pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_elim_bnd _ _ Hcwf0).
    pose proof (cwf_len_trail _ _ Hcwf0); pose proof (cwf_len_control _ _ Hcwf0).
    destruct (kernel_decide_preserves_inv (F_kernel_active idt) idt.(id_kd) alit
                Hkinv0 Hnu Hvlit Helim Ha0) as [Hkinv' Hfuel_lt].
    pose proof (decide_lit_F_irred_eq (F_kernel_active idt) idt.(id_kd) alit
                  Hkinv0 Hvlit Helim Ha0) as HF_eq.
    refine (conj _ (conj HF_eq Hfuel_lt)).
    unfold idt', idt_decide_lit; constructor; simpl; fold c0 N.
    - exact Hkinv'.
    - exact (iai_perm_sync _ _ _ _ Hact).
    - exact (iai_synced _ _ _ _ Hact).
    - unfold al'; lia.
    - constructor; simpl; fold c0 N; [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)) | unfold al'; lia].
    - exact (iai_orig _ _ _ _ Hact).
    - exact (iai_prot _ _ _ _ Hact).
    - exact (iai_query _ _ _ _ Hact).
    - exact (iai_scratch _ _ _ _ Hact).
    - exact (iai_added_sem _ _ _ _ Hact).
    - exact (iai_abuf_sem _ _ _ _ Hact).
    - exact (iai_cbld_sem _ _ _ _ Hact).
    - cbv zeta; simpl; fold c0 N; exact (iai_prot_cover _ _ _ _ Hact).
    - intros d Hd; unfold al' in Hd.
      destruct (Z.eq_dec d (idt.(id_ctrl).(ic_assump_level) + 1)) as [-> | Hd_ne].
      + unfold control_of_core; simpl; fold c0; rewrite Hlvl_eq.
        rewrite z_nth_insert_eq; [|lia].
        rewrite z_nth_insert_eq; [exact Hin_A | lia].
      + assert (Hd_old : 1 <= d <= idt.(id_ctrl).(ic_assump_level)) by lia.
        destruct (cwf_control_levels _ _ Hcwf0 d ltac:(lia)) as [Hcd_b _].
        unfold control_of_core in Hcd_b |- *; simpl; fold c0.
        rewrite (z_nth_insert_ne c0.(l_control)); [|lia..].
        rewrite z_nth_insert_ne; [exact (iai_assump_levels _ _ _ _ Hact d Hd_old) | lia..].
    - cbv zeta; simpl; fold c0; unfold al'; intros Hbad; lia.
    - cbv zeta; simpl; intros Hpu0 Hnu0 Hpos.
      unfold F_irred_of, idt', idt_decide_lit in HF_eq |- *; simpl in HF_eq |- *; fold c0.
      rewrite HF_eq; exact (iai_uspi_protected _ _ _ _ Hact Hpu0 Hnu0 Hpos).
    - intros Hpu0 Hnu0 Hirr.
      unfold F_irred_of, idt', idt_decide_lit in HF_eq |- *; simpl in HF_eq |- *; fold c0.
      rewrite HF_eq; exact (iai_restore_sem _ _ _ _ Hact Hpu0 Hnu0 Hirr).
  Qed.

  Lemma active_decide_above_assump_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (dlit : Z) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    CdclModel.valid_lit_n idt.(id_kd).(kd_core).(kc_max_var) dlit ->
    elim_of_core idt.(id_kd).(kd_core) (SatModel.lit_var dlit) = false ->
    assign_of_core idt.(id_kd).(kd_core) dlit = 0 ->
    let c0 := idt.(id_kd).(kd_core) in
    let al := idt.(id_ctrl).(ic_assump_level) in
    let c' := core_assign_lit (core_bump_level c0) dlit (-1) in
    (forall a : Z, In a (assump_list_of idt.(id_query)) ->
       assign_of_core c0 a = 1 /\ vlevel_of_core c0 (SatModel.lit_var a) <= al) ->
    (idt.(id_query).(iq_has_constraint) = true ->
       exists cl : Z,
         In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
         assign_of_core c' cl = 1 /\
         vlevel_of_core c' (SatModel.lit_var cl) <= al + 1) ->
    let idt' := idt_decide_lit idt dlit al in
    IncActiveInv F_Added C_pending CB_pending idt' /\
    F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
    (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat.
  Proof.
    intros Hact Hpu Hnu Hvlit Helim Ha0 c0 al c' Hass_sat Hcon_sat idt'.
    fold c0 in Hnu, Hvlit, Helim, Ha0.
    set (N := c0.(kc_max_var)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold c0 in Hcwf0.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c0 N in Hqry.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b; fold c0 al in Hal_b.
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Helim Ha0).
    pose proof (cwf_level_le_trail_sz _ _ Hcwf0).
    pose proof (cwf_vars_bnd _ _ Hcwf0); pose proof (cwf_lvl_bnd _ _ Hcwf0).
    pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_elim_bnd _ _ Hcwf0).
    pose proof (cwf_len_trail _ _ Hcwf0); pose proof (cwf_len_control _ _ Hcwf0).
    pose proof (cwf_len_vals _ _ Hcwf0); pose proof (cwf_len_vlevel _ _ Hcwf0).
    destruct (kernel_decide_preserves_inv (F_kernel_active idt) idt.(id_kd) dlit
                Hkinv0 Hnu Hvlit Helim Ha0) as [Hkinv' Hfuel_lt].
    pose proof (decide_lit_F_irred_eq (F_kernel_active idt) idt.(id_kd) dlit
                  Hkinv0 Hvlit Helim Ha0) as HF_eq.
    refine (conj _ (conj HF_eq Hfuel_lt)).
    unfold idt', idt_decide_lit; constructor; simpl; fold c0 N al.
    - exact Hkinv'.
    - exact (iai_perm_sync _ _ _ _ Hact).
    - exact (iai_synced _ _ _ _ Hact).
    - lia.
    - destruct (iai_ctrl _ _ _ _ Hact); constructor; simpl; fold c0 N al; assumption.
    - exact (iai_orig _ _ _ _ Hact).
    - exact (iai_prot _ _ _ _ Hact).
    - exact (iai_query _ _ _ _ Hact).
    - exact (iai_scratch _ _ _ _ Hact).
    - exact (iai_added_sem _ _ _ _ Hact).
    - exact (iai_abuf_sem _ _ _ _ Hact).
    - exact (iai_cbld_sem _ _ _ _ Hact).
    - cbv zeta; simpl; fold c0 N; exact (iai_prot_cover _ _ _ _ Hact).
    - intros d Hd.
      destruct (cwf_control_levels _ _ Hcwf0 d ltac:(lia)) as [Hcd_b _].
      unfold control_of_core in Hcd_b |- *; simpl; fold c0.
      rewrite (z_nth_insert_ne c0.(l_control)); [|lia..].
      rewrite z_nth_insert_ne; [exact (iai_assump_levels _ _ _ _ Hact d Hd) | lia..].
    - cbv zeta; fold c'; simpl; fold c0 al c'.
      intros _.
      split; [|exact Hcon_sat].
      intros a Ha.
      destruct (Hass_sat a Ha) as [Haa Havl].
      pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
      pose proof (proj1 (Hfa a Ha)) as Hva.
      pose proof (CdclModel.valid_lit_n_var _ _ Hva).
      pose proof (CdclModel.valid_lit_n_var _ _ Hvlit).
      assert (Hvar_ne : SatModel.lit_var a <> SatModel.lit_var dlit).
      { intros Heq.
        destruct (cwf_vals_sym _ _ Hcwf0 a Hva); destruct (cwf_vals_sym _ _ Hcwf0 dlit Hvlit).
        unfold SatModel.lit_var in Heq; destruct Hva; destruct Hvlit.
        assert (Hpm : a = dlit \/ a = -dlit) by lia; destruct Hpm as [-> | ->]; lia. }
      split.
      + unfold c'; rewrite (assign_of_core_update (core_bump_level c0) dlit (-1) a
                              (proj1 (cwf_vars_bnd _ _ Hcwf0))
                              (cwf_len_vals _ _ Hcwf0) Hvlit Hva).
        change (assign_of_core (core_bump_level c0) a) with (assign_of_core c0 a).
        destruct (Z.eqb_spec a dlit); [subst; congruence|].
        destruct (Z.eqb_spec a (-dlit)); [subst; unfold SatModel.lit_var in Hvar_ne; lia | exact Haa].
      + unfold vlevel_of_core, c'; simpl; fold N.
        replace ((1 <=? SatModel.lit_var a) && (SatModel.lit_var a <=? N)) with true in Havl |- * by lia.
        change (Z.abs dlit) with (SatModel.lit_var dlit).
        rewrite z_nth_insert_ne; [exact Havl | lia..].
    - cbv zeta; unfold idt', idt_decide_lit; simpl; intros Hpu0 Hnu0 Hpos.
      unfold F_irred_of, idt', idt_decide_lit in HF_eq |- *; simpl in HF_eq |- *; fold c'.
      rewrite HF_eq; exact (iai_uspi_protected _ _ _ _ Hact Hpu0 Hnu0 Hpos).
    - unfold idt', idt_decide_lit; simpl; intros Hpu0 Hnu0 Hirr.
      unfold F_irred_of, idt', idt_decide_lit in HF_eq |- *; simpl in HF_eq |- *; fold c'.
      rewrite HF_eq; exact (iai_restore_sem _ _ _ _ Hact Hpu0 Hnu0 Hirr).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.1 `IncrementalKernel::check_assumptions_and_constraint()`         *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_check_assumptions_and_constraint
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    (idt.(id_query).(iq_has_constraint) = true ->
     idt.(id_query).(iq_unsat_constraint) = false) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (ret : Z) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          let A_cur := assump_list_of idt.(id_query) in
          let al := idt.(id_ctrl).(ic_assump_level) in
          (ret = 0 /\
           idt' = idt /\
           (forall a : Z, In a A_cur ->
              assign_of_core idt.(id_kd).(kd_core) a = 1 /\
              vlevel_of_core idt.(id_kd).(kd_core) (SatModel.lit_var a) <= al) /\
           (idt.(id_query).(iq_has_constraint) = true ->
            exists cl : Z,
              In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
              assign_of_core idt.(id_kd).(kd_core) cl = 1 /\
              vlevel_of_core idt.(id_kd).(kd_core) (SatModel.lit_var cl) <= al + 1)) \/
          (ret = 1 /\
           idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
           idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
           idt'.(id_ctrl).(ic_perm_unsat)      = false /\
           idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
           idt'.(id_orig)    = idt.(id_orig) /\
           idt'.(id_prot)    = idt.(id_prot) /\
           idt'.(id_query)   = idt.(id_query) /\
           idt'.(id_scratch) = idt.(id_scratch) /\
           idt'.(id_kd).(kd_core).(kc_max_var)  = N /\
           idt'.(id_kd).(kd_core).(kc_unsat)    = false /\
           idt'.(id_kd).(kd_core).(kc_trail_sz) = idt.(id_kd).(kd_core).(kc_trail_sz) + 1 /\
           idt'.(id_kd).(kd_heur)  = idt.(id_kd).(kd_heur) /\
           idt'.(id_kd).(kd_db)    = idt.(id_kd).(kd_db) /\
           idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
           idt'.(id_kd).(kd_occ)   = idt.(id_kd).(kd_occ) /\
           idt'.(id_kd).(kd_ext)   = idt.(id_kd).(kd_ext) /\
           F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
           (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat) \/
          (ret = 20 /\
           idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
           idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
           idt'.(id_ctrl).(ic_perm_unsat)      = false /\
           idt'.(id_ctrl).(ic_assump_conflict) = true /\
           idt'.(id_ctrl).(ic_assump_level)    = al /\
           idt'.(id_orig)    = idt.(id_orig) /\
           idt'.(id_prot)    = idt.(id_prot) /\
           idt'.(id_scratch) = idt.(id_scratch) /\
           idt'.(id_kd)      = idt.(id_kd) /\
           assump_list_of idt'.(id_query)    = A_cur /\
           opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
           (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
           exists C_core : list SatModel.lit,
             incl C_core A_cur /\
             (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
             ((idt'.(id_query).(iq_failed_con) = idt.(id_query).(iq_failed_con) /\
               SatModel.unsatisfiable
                 (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) \/
              (exists C_t : SatModel.clause,
                 opt_constraint_of idt.(id_query) = Some C_t /\
                 idt'.(id_query).(iq_failed_con) = true /\
                 SatModel.unsatisfiable
                   (C_t :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)))) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tint 1$m (Vint ret) -* Q rp)
    |-- wp_method inc_tu m_inc_check_assump_con [this] Q.
  Proof.
    intros Hpu Hnu Hcon_nu.
    unfold m_inc_check_assump_con.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    set (c   := idt.(id_kd).(kd_core)) in *.
    set (db  := idt.(id_kd).(kd_db)) in *.
    set (N   := c.(kc_max_var)) in *.
    set (al  := idt.(id_ctrl).(ic_assump_level)) in *.
    set (iq  := idt.(id_query)) in *.
    set (na  := iq.(iq_num_assumptions)) in *.
    set (A_c := assump_list_of iq) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c N iq in Hqry.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b; fold c al in Hal_b.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    pose proof (iqwf_na_bnd _ _ _ Hqry) as Hna_b; fold na in Hna_b.
    pose proof (iqwf_acap_bnd _ _ _ Hqry) as Hacap_b.
    pose proof (iqwf_len_assump _ _ _ Hqry) as Hlen_a.
    assert (Hna_ib : int_bound na) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (H20_ib : int_bound 20) by (unfold int_bound; lia).
    (* `int ai = 0;` *)
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ai_p) "Hai".
    set (I_ai := fun (rem_a : nat) =>
      (Exists ai : Z,
         [| ai = na - Z.of_nat rem_a /\ 0 <= ai <= na /\
            (forall k : Z, 0 <= k < ai ->
               let a := z_nth iq.(l_assump) k 0 in
               assign_of_core c a = 1 /\
               vlevel_of_core c (SatModel.lit_var a) <= al) |] **
         denoteModule inc_tu **
         ai_p |-> primR Tint 1$m (Vint ai) **
         inc_rawR this 1 idt **
         (Forall (rp : ptr) (ret : Z) (idt' : IncData),
            [| (ret = 0 /\ idt' = idt /\
                (forall a : Z, In a A_c ->
                   assign_of_core c a = 1 /\ vlevel_of_core c (SatModel.lit_var a) <= al) /\
                (iq.(iq_has_constraint) = true ->
                 exists cl : Z,
                   In cl (take (Z.to_nat iq.(iq_csz)) iq.(l_cbuf)) /\
                   assign_of_core c cl = 1 /\
                   vlevel_of_core c (SatModel.lit_var cl) <= al + 1)) \/
               (ret = 1 /\
                idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
                idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
                idt'.(id_ctrl).(ic_perm_unsat) = false /\
                idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
                idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
                idt'.(id_query) = idt.(id_query) /\ idt'.(id_scratch) = idt.(id_scratch) /\
                idt'.(id_kd).(kd_core).(kc_max_var) = N /\
                idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                idt'.(id_kd).(kd_core).(kc_trail_sz) = c.(kc_trail_sz) + 1 /\
                idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
                idt'.(id_kd).(kd_db) = idt.(id_kd).(kd_db) /\
                idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
                idt'.(id_kd).(kd_occ) = idt.(id_kd).(kd_occ) /\
                idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
                F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
                (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat) \/
               (ret = 20 /\
                idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
                idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
                idt'.(id_ctrl).(ic_perm_unsat) = false /\
                idt'.(id_ctrl).(ic_assump_conflict) = true /\
                idt'.(id_ctrl).(ic_assump_level) = al /\
                idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
                idt'.(id_scratch) = idt.(id_scratch) /\ idt'.(id_kd) = idt.(id_kd) /\
                assump_list_of idt'.(id_query) = A_c /\
                opt_constraint_of idt'.(id_query) = opt_constraint_of iq /\
                (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_c) /\
                exists C_core : list SatModel.lit,
                  incl C_core A_c /\
                  (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                  ((idt'.(id_query).(iq_failed_con) = iq.(iq_failed_con) /\
                    SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) \/
                   (exists C_t : SatModel.clause,
                      opt_constraint_of iq = Some C_t /\
                      idt'.(id_query).(iq_failed_con) = true /\
                      SatModel.unsatisfiable (C_t :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)))) |] -*
            inc_activeR this 1 F_Added C_pending CB_pending idt' -*
            rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_ai (Z.to_nat na)
              with "[Hai Hraw HQ]").
    - (* Base `rem_a = 0`: `ai = na` -> all assumptions satisfied! Now check `if (has_constraint)` *)
      unfold I_ai.
      iDestruct 1 as (ai [Hai_eq [Hai_b Hass_pref]]) "(#Hmod_a & Hai & Hraw & HQ)".
      replace ai with na in * by lia.
      assert (Hass_all : forall a : Z, In a A_c ->
        assign_of_core c a = 1 /\ vlevel_of_core c (SatModel.lit_var a) <= al).
      { intros a Ha. unfold A_c, assump_list_of in Ha; fold na in Ha.
        apply In_iff_lookup in Ha as [kn Hkn].
        apply lookup_take_Some in Hkn as [Hkn_a Hkn_lt].
        set (k := Z.of_nat kn).
        replace kn with (Z.to_nat k) in Hkn_a by (unfold k; lia).
        pose proof (z_nth_lookup _ k 0 _ ltac:(unfold k; lia) Hkn_a) as Hzk.
        pose proof (Hass_pref k ltac:(unfold k; lia)) as Hkp; cbv zeta in Hkp.
        rewrite Hzk in Hkp; exact Hkp. }
      unfold inc_rawR, incQueryR.
      iDestruct "Hraw" as "(Hst & Hctrl & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & Hkraw)".
      fold iq na.
      iStep (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                ai_p this 1 1 1 na na false) with "Hai Hna Hst";
        [reflexivity | reflexivity | exact Hna_ib | exact Hna_ib | solve_cmp |].
      iIntros (ft_a0 Hft_a0) "(Hai & Hna & Hst)". iSplitR; [done|].
      (* `if (has_constraint)` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ iq.(iq_has_constraint)
                (this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool iq.(iq_has_constraint)) **
                 this |-> structR inc_cls 1$m)) with "Hhc Hst";
        [intros Kc; apply (wp_op_field_bool_only inc_tu _ inc_cls "has_constraint"%pstring false); reflexivity |].
      iSplit.
      + (* `has_constraint = true`: *)
        iIntros (Hhc_t) "[Hhc Hst]".
        pose proof (Hcon_nu Hhc_t) as Huc_f.
        destruct (iqwf_constrain _ _ _ Hqry Hhc_t) as [[Hbad _] | [_ [Hcsz_b Hct_v]]]; [congruence|].
        set (csz := iq.(iq_csz)) in *.
        set (C_t := take (Z.to_nat csz) iq.(l_cbuf)) in *.
        pose proof (iqwf_len_cbuf _ _ _ Hqry) as Hlen_cbuf.
        assert (Hcsz_ib : int_bound csz) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        (* `bool c_sat = false; int unassigned_c = 0; int ci = 0;` *)
        iApply (wp_decl_bool_const inc_tu); iIntros (csat_p) "Hcsat".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (unass_p) "Hunass".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ci_p) "Hci".
        set (I_ci := fun (rem_c : nat) =>
          (Exists (ci unassigned_c : Z) (c_sat : bool),
             [| ci = csz - Z.of_nat rem_c /\ 0 <= ci <= csz /\
                int_bound unassigned_c /\
                (c_sat = true ->
                 exists cl : Z, In cl (take (Z.to_nat ci) iq.(l_cbuf)) /\ assign_of_core c cl = 1) /\
                (c_sat = false ->
                 (forall l : Z, In l (take (Z.to_nat ci) iq.(l_cbuf)) -> assign_of_core c l <> 1) /\
                 ((unassigned_c = 0 /\
                   List.Forall (fun l : Z => assign_of_core c l = -1) (take (Z.to_nat ci) iq.(l_cbuf))) \/
                  (unassigned_c <> 0 /\
                   In unassigned_c (take (Z.to_nat ci) iq.(l_cbuf)) /\
                   assign_of_core c unassigned_c = 0))) |] **
             denoteModule inc_tu **
             ci_p    |-> primR Tint 1$m (Vint ci) **
             unass_p |-> primR Tint 1$m (Vint unassigned_c) **
             csat_p  |-> primR Tbool 1$m (Vbool c_sat) **
             ai_p    |-> primR Tint 1$m (Vint na) **
             inc_rawR this 1 idt **
             (Forall (rp : ptr) (ret : Z) (idt' : IncData),
                [| (ret = 0 /\ idt' = idt /\
                    (forall a : Z, In a A_c ->
                       assign_of_core c a = 1 /\ vlevel_of_core c (SatModel.lit_var a) <= al) /\
                    (iq.(iq_has_constraint) = true ->
                     exists cl : Z,
                       In cl C_t /\ assign_of_core c cl = 1 /\
                       vlevel_of_core c (SatModel.lit_var cl) <= al + 1)) \/
                   (ret = 1 /\
                    idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
                    idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
                    idt'.(id_ctrl).(ic_perm_unsat) = false /\
                    idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
                    idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
                    idt'.(id_query) = idt.(id_query) /\ idt'.(id_scratch) = idt.(id_scratch) /\
                    idt'.(id_kd).(kd_core).(kc_max_var) = N /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt'.(id_kd).(kd_core).(kc_trail_sz) = c.(kc_trail_sz) + 1 /\
                    idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
                    idt'.(id_kd).(kd_db) = idt.(id_kd).(kd_db) /\
                    idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
                    idt'.(id_kd).(kd_occ) = idt.(id_kd).(kd_occ) /\
                    idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
                    F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
                    (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat) \/
                   (ret = 20 /\
                    idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
                    idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
                    idt'.(id_ctrl).(ic_perm_unsat) = false /\
                    idt'.(id_ctrl).(ic_assump_conflict) = true /\
                    idt'.(id_ctrl).(ic_assump_level) = al /\
                    idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
                    idt'.(id_scratch) = idt.(id_scratch) /\ idt'.(id_kd) = idt.(id_kd) /\
                    assump_list_of idt'.(id_query) = A_c /\
                    opt_constraint_of idt'.(id_query) = opt_constraint_of iq /\
                    (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_c) /\
                    exists C_core : list SatModel.lit,
                      incl C_core A_c /\
                      (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                      ((idt'.(id_query).(iq_failed_con) = iq.(iq_failed_con) /\
                        SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) \/
                       (exists C_t0 : SatModel.clause,
                          opt_constraint_of iq = Some C_t0 /\
                          idt'.(id_query).(iq_failed_con) = true /\
                          SatModel.unsatisfiable (C_t0 :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)))) |] -*
                inc_activeR this 1 F_Added C_pending CB_pending idt' -*
                rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_ci (Z.to_nat csz)
                  with "[Hci Hunass Hcsat Hai Hst Hctrl Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hkraw HQ]").
        * (* Base `rem_c = 0`: `ci = csz` *)
          unfold I_ci.
          iDestruct 1 as (ci unass c_sat [Hci_eq [Hci_b [Hun_ib [Hcsat_t Hcsat_f]]]])
            "(#Hmod_c & Hci & Hunass & Hcsat & Hai & Hraw & HQ)".
          replace ci with csz in * by lia.
          fold C_t in Hcsat_t, Hcsat_f.
          unfold inc_rawR, incQueryR.
          iDestruct "Hraw" as "(Hst & Hctrl & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & Hkraw)".
          fold iq csz.
          iStep (wp_cmp_local_field inc_tu _ Blt "ci"%pstring inc_cls "constrain_sz"%pstring
                    ci_p this 1 1 1 csz csz false) with "Hci Hcsz Hst";
            [reflexivity | reflexivity | exact Hcsz_ib | exact Hcsz_ib | solve_cmp |].
          iIntros (ft_c0 Hft_c0) "(Hci & Hcsz & Hst)". iSplitR; [done|].
          (* `if (c_sat) { return 0; }` *)
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ c_sat
                    (csat_p |-> primR Tbool 1$m (Vbool c_sat))) with "Hcsat";
            [intros Kc; apply wp_op_local_bool_only; reflexivity |].
          iSplit.
          -- (* `c_sat = true`: `return 0;` *)
             iIntros (Hcs_eq) "Hcsat".
             pose proof (Hcsat_t Hcs_eq) as [cl1 [Hcl1_in Hcl1_a]].
             assert (Hcon_sat_post : exists cl : Z,
               In cl C_t /\ assign_of_core c cl = 1 /\ vlevel_of_core c (SatModel.lit_var cl) <= al + 1).
             { destruct (Z_gt_le_dec c.(kc_level) al) as [Hgt_al | Hle_al].
               - exact (proj2 (iai_above_assump _ _ _ _ Hact Hgt_al) Hhc_t).
               - exists cl1; split; [exact Hcl1_in | split; [exact Hcl1_a |]].
                 pose proof Hct_v as Hct_vf; rewrite List.Forall_forall in Hct_vf.
                 pose proof (proj1 (Hct_vf cl1 Hcl1_in)) as Hv_cl1.
                 pose proof (CdclModel.valid_lit_n_var _ _ Hv_cl1) as Hvar_cl1.
                 assert (Hnz_cl1 : assign_of_core c (SatModel.lit_var cl1) <> 0).
                 { destruct (cwf_vals_sym _ _ Hcwf cl1 Hv_cl1); unfold SatModel.lit_var;
                     destruct Hv_cl1; destruct (Z_lt_ge_dec 0 cl1);
                     [replace (Z.abs cl1) with cl1 by lia; lia | replace (Z.abs cl1) with (-cl1) by lia; lia]. }
                 destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_cl1 Hnz_cl1) as [_ [Hvt1 Htr1]].
                 destruct (cwf_trail_entries _ _ Hcwf _ Hvt1) as [li1 [Hli1 [_ [_ [_ [_ Hlvl1]]]]]].
                 rewrite Htr1 in Hli1; inversion Hli1; subst li1.
                 destruct (Z.eqb (assign_of_core c (SatModel.lit_var cl1)) 1);
                   replace (SatModel.lit_var (- SatModel.lit_var cl1)) with (SatModel.lit_var cl1) in *
                     by (unfold SatModel.lit_var; lia);
                   replace (SatModel.lit_var (SatModel.lit_var cl1)) with (SatModel.lit_var cl1) in *
                     by (unfold SatModel.lit_var; lia);
                   lia. }
             iApply wp_return_int_const_inc; [reflexivity | exact int_bound_0 |].
             iIntros (rp) "Hrp".
             iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim ci_p csz); [exact Logic.I | iFrame "Hci"].
             iApply (Kdel_int_elim unass_p unass); [exact Logic.I | iFrame "Hunass"].
             iApply (Kdel_bool_elim csat_p c_sat); [exact Logic.I | iFrame "Hcsat"].
             iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim ai_p na); [exact Logic.I | iFrame "Hai"].
             iApply Kmeth_val_ret.
             iApply ("HQ" $! rp 0 idt with "[%] [$Hst $Hctrl $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkraw] Hrp");
               [left; exact (conj eq_refl (conj eq_refl (conj Hass_all (fun _ => Hcon_sat_post)))) |
                iPureIntro; exact Hact].
          -- (* `c_sat = false`: check `if (unassigned_c != 0)` *)
             iIntros (Hcs_f) "Hcsat".
             destruct (Hcsat_f Hcs_f) as [Hnone_1 Hun_cases].
             assert (Hlvl_eq_al : c.(kc_level) = al).
             { destruct (Z_gt_le_dec c.(kc_level) al) as [Hgt_al | Hle_al]; [|lia].
               exfalso; destruct (proj2 (iai_above_assump _ _ _ _ Hact Hgt_al) Hhc_t)
                 as [cl [Hcl_in [Hcl_1 _]]].
               exact (Hnone_1 cl Hcl_in Hcl_1). }
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (unass <> 0))
                       (unass_p |-> primR Tint 1$m (Vint unass))) with "Hunass";
               [intros Kc; apply wp_cmp_local_const;
                  [reflexivity | exact Hun_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ (* `unass != 0`: decide `unass` at level `al + 1` (keeping `assump_level = al`) and `return 1;` *)
                iIntros (Hun_nz_b) "Hunass". apply bool_decide_eq_true_1 in Hun_nz_b.
                destruct Hun_cases as [[Hbad _] | [_ [Hun_in Hun_a0]]]; [congruence|].
                pose proof Hct_v as Hct_vf; rewrite List.Forall_forall in Hct_vf.
                pose proof (proj1 (Hct_vf unass Hun_in)) as Hv_un.
                destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hprot_el [_ [Hprot_con _]]]].
                unfold opt_constraint_of in Hprot_con; rewrite Hhc_t Huc_f in Hprot_con; fold csz C_t in Hprot_con.
                destruct Hprot_con as [_ Hfl_prot]; rewrite List.Forall_forall in Hfl_prot.
                pose proof (CdclModel.valid_lit_n_var _ _ Hv_un) as Hvar_un.
                pose proof (Hprot_el Hpu Hnu _ Hvar_un (Hfl_prot unass Hun_in)) as Hel_un.
                pose proof (cwf_unassigned_room _ _ _ Hcwf Hv_un Hel_un Hun_a0).
                pose proof (cwf_level_le_trail_sz _ _ Hcwf).
                pose proof (cwf_lvl_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf).
                pose proof (cwf_elim_bnd _ _ Hcwf); pose proof (cwf_len_control _ _ Hcwf).
                pose proof (cwf_len_vals _ _ Hcwf); pose proof (cwf_len_vlevel _ _ Hcwf).
                set (cur_lvl := c.(kc_level)) in *.
                set (next_lvl := cur_lvl + 1).
                set (tsz := c.(kc_trail_sz)) in *.
                assert (Hcur_ib : int_bound cur_lvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hnxt_ib : int_bound next_lvl) by (unfold next_lvl, int_bound, MAX_KERNEL_VARS in *; lia).
                destruct (lookup_lt_is_Some_2 c.(l_control) (Z.to_nat next_lvl) ltac:(unfold next_lvl; lia))
                  as [old_ct Hlk_ct].
                unfold incCtrlR, kernel_rawR, coreR.
                iDestruct "Hctrl" as "(Hk & Hvc & Hpu_f & Hac & Hal)".
                iDestruct "Hkraw" as "(Hkst & (Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext)".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
                iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl"; fold cur_lvl.
                iStep (wp_decl_int_op_var_const inc_tu _ "next_lvl"%pstring "cur_lvl"%pstring Badd) with "Hclvl";
                  [discriminate | reflexivity | exact Hcur_ib | exact int_bound_1 | exact Hnxt_ib | reflexivity |].
                iIntros (nlvl_p) "Hclvl Hnlvl"; fold next_lvl.
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [reflexivity|].
                iIntros (tsz_p) "Hk Hst Hkst Hts Htsz"; fold tsz.
                iStep wp_stmt_set_k_field_int_var with "Hk Hst Hkst Hl Hnlvl";
                  [reflexivity | reflexivity |].
                iIntros "Hk Hst Hkst Hl Hnlvl".
                iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpct Hlct Hnlvl Htsz";
                  [reflexivity | reflexivity | reflexivity | unfold next_lvl; lia | exact Hlk_ct |].
                iIntros "Hk Hst Hkst Hpct Hlct Hnlvl Htsz".
                assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
                set (cb := core_bump_level c).
                iAssert (coreR idt.(id_ctrl).(ic_kp) 1 cb)
                  with "[Hm Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct]"
                  as "Hcore_b".
                { unfold coreR, cb, core_bump_level; simpl; fold next_lvl tsz; iFrame. }
                iApply (wp_block_expr_m inc_tu _ _ _ _ Vvoid
                          (denoteModule inc_tu **
                           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                           this |-> structR inc_cls 1$m **
                           idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                           coreR idt.(id_ctrl).(ic_kp) 1 cb **
                           unass_p |-> primR Tint 1$m (Vint unass))
                          (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                           this |-> structR inc_cls 1$m **
                           idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                           coreR idt.(id_ctrl).(ic_kp) 1 (core_assign_lit cb unass (-1)) **
                           unass_p |-> primR Tint 1$m (Vint unass))
                          with "[$Hmod_c $Hk $Hst $Hkst $Hcore_b $Hunass Hclvl Hnlvl Htsz Hci Hcsat Hai Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hheur Hdb Hwatch Hocc Hext HQ]");
                  [reflexivity | reflexivity | |].
                { intros Ke. iIntros "[(#Hmod_e & Hk & Hst & Hkst & Hcore_b & Hunass) HKe]".
                  iApply (wp_op_k_core_mcall2 _ fn_assign_lit m_assign_lit
                            (AKInt unass) (AKInt (-1)) RKVoid
                            (Ecast Cl2r (Evar "unassigned_c"%pstring Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
                            this idt.(id_ctrl).(ic_kp) 1 1 1
                            (unass_p |-> primR Tint 1$m (Vint unass) ** coreR idt.(id_ctrl).(ic_kp) 1 cb)
                            (idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                             coreR idt.(id_ctrl).(ic_kp) 1 (core_assign_lit cb unass (-1)) **
                             unass_p |-> primR Tint 1$m (Vint unass))
                            with "[$Hmod_e $Hk $Hst $Hkst $Hunass $Hcore_b HKe]");
                    [reflexivity | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
                     reflexivity | reflexivity |
                     intros K1; apply (wp_op_local_int_ft inc_tu _ "unassigned_c"%pstring unass_p 1 unass _); reflexivity |
                     intros K2; apply (wp_op_neg_int_ft inc_tu _ _ 1);
                       [reflexivity | exact int_bound_1 | exact Hm1_ib | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
                  - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Hunass Hcore_b] & HQm)".
                    iApply (wp_m_assign_lit idt.(id_ctrl).(ic_kp) p1 p2 1 1 1 cb unass (-1) Qm
                              HN ltac:(unfold cb; simpl; lia) ltac:(unfold cb; simpl; lia)
                              ltac:(unfold cb; simpl; exact (cwf_len_vals _ _ Hcwf))
                              ltac:(unfold cb; simpl; lia)
                              ltac:(unfold cb; simpl; exact (cwf_len_vtrail _ _ Hcwf))
                              ltac:(unfold cb; simpl; exact (cwf_len_vreason _ _ Hcwf))
                              ltac:(unfold cb; simpl; exact (cwf_len_vphase _ _ Hcwf))
                              ltac:(unfold cb; simpl; exact (cwf_len_trail _ _ Hcwf))
                              Hv_un Hm1_ib
                              with "[$Hkst $Hcore_b $Hp1 $Hp2 Hunass HQm]").
                    iIntros (rp) "Hkst Hcore' Hp1 Hp2 Hrp".
                    iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore' $Hunass] Hrp").
                  - iIntros (ft_e Hft_e) "Hk Hst (Hkst & Hcore' & Hunass)".
                    iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore' $Hunass]"); exact Hft_e. }
                iIntros "(Hk & Hst & Hkst & Hcore' & Hunass)".
                (* `return 1;` *)
                iApply wp_return_int_const_inc; [reflexivity | exact int_bound_1 |].
                iIntros (rp) "Hrp".
                iApply (Kdel_int_elim tsz_p tsz); [exact Logic.I | iFrame "Htsz"].
                iApply (Kdel_int_elim nlvl_p next_lvl); [exact Logic.I | iFrame "Hnlvl"].
                iApply (Kdel_int_elim clvl_p cur_lvl); [exact Logic.I | iFrame "Hclvl"].
                iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ci_p csz); [exact Logic.I | iFrame "Hci"].
                iApply (Kdel_int_elim unass_p unass); [exact Logic.I | iFrame "Hunass"].
                iApply (Kdel_bool_elim csat_p c_sat); [exact Logic.I | iFrame "Hcsat"].
                iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ai_p na); [exact Logic.I | iFrame "Hai"].
                iApply Kmeth_val_ret.
                assert (Hcon_sat' : iq.(iq_has_constraint) = true ->
                  exists cl : Z, In cl C_t /\
                    assign_of_core (core_assign_lit cb unass (-1)) cl = 1 /\
                    vlevel_of_core (core_assign_lit cb unass (-1)) (SatModel.lit_var cl) <= al + 1).
                { intros _. exists unass; split; [exact Hun_in | split].
                  - rewrite (assign_of_core_update cb unass (-1) unass (proj1 HN)
                               ltac:(unfold cb; simpl; exact (cwf_len_vals _ _ Hcwf)) Hv_un Hv_un).
                    rewrite Z.eqb_refl; reflexivity.
                  - unfold vlevel_of_core, cb; simpl; fold N.
                    replace ((1 <=? SatModel.lit_var unass) && (SatModel.lit_var unass <=? N)) with true by lia.
                    change (Z.abs unass) with (SatModel.lit_var unass).
                    rewrite z_nth_insert_eq; [lia | lia]. }
                destruct (active_decide_above_assump_preserves_inv F_Added C_pending CB_pending
                            idt unass Hact Hpu Hnu Hv_un Hel_un Hun_a0 Hass_all Hcon_sat')
                  as [Hact' [HF_eq Hfuel_lt]].
                set (idt' := idt_decide_lit idt unass al).
                iApply ("HQ" $! rp 1 idt' with "[%] [$Hst $Hk $Hvc $Hpu_f $Hac $Hal $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkst $Hcore' $Hheur $Hdb $Hwatch $Hocc $Hext] Hrp").
                ** right; left.
                   exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hpu (conj eq_refl
                           (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                           (conj eq_refl (conj Hnu (conj eq_refl (conj eq_refl
                           (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                           (conj HF_eq Hfuel_lt)))))))))))))))))).
                ** iPureIntro; exact Hact'.
             ++ (* `unass == 0`: all constraint literals falsified -> `analyze_final_constraint(); return 20;` *)
                iIntros (Hun_z_b) "Hunass". apply bool_decide_eq_false_1 in Hun_z_b.
                assert (Hun0 : unass = 0) by lia.
                destruct Hun_cases as [[_ Hall_ct_m1] | [Hbad _]]; [|congruence].
                assert (Hlvl_le_al : c.(kc_level) <= al) by lia.
                iApply (wp_stmt_inc_mcall0_void _ fn_inc_analyze_final_con m_inc_analyze_final_con _ _
                          this 1
                          (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
                           incProtR this 1 idt.(id_prot) ** incQueryR this 1 iq **
                           incScratchR this 1 idt.(id_scratch) **
                           kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
                          (Exists idt' : IncData,
                             [| idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
                                idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
                                idt'.(id_ctrl).(ic_perm_unsat) = false /\
                                idt'.(id_ctrl).(ic_assump_conflict) = true /\
                                idt'.(id_ctrl).(ic_assump_level) = al /\
                                idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
                                idt'.(id_scratch) = idt.(id_scratch) /\ idt'.(id_kd) = idt.(id_kd) /\
                                assump_list_of idt'.(id_query) = A_c /\
                                opt_constraint_of idt'.(id_query) = Some C_t /\
                                opt_constraint_of iq = Some C_t /\
                                idt'.(id_query).(iq_failed_con) = true /\
                                (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_c) /\
                                exists C_core : list SatModel.lit,
                                  incl C_core A_c /\
                                  (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                                  SatModel.unsatisfiable (C_t :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core) |] **
                             inc_activeR this 1 F_Added C_pending CB_pending idt')
                          with "[$Hmod_c $Hst $Hctrl $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkraw Hci Hunass Hcsat Hai HQ]");
                  [reflexivity | exact m_inc_analyze_final_con_in_tu | reflexivity | eexists; reflexivity | |].
                { intros Qm. iIntros "(Hst & Hrest_raw & HQm)".
                  iApply (wp_inc_analyze_final_constraint this F_Added C_pending CB_pending idt Qm
                            Hpu Hnu Hlvl_le_al Hhc_t Huc_f Hall_ct_m1
                            with "[Hst Hrest_raw HQm]").
                  iSplitR "HQm"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact |].
                  iIntros (rp idt' Hp) "Hact' Hrp".
                  iApply ("HQm" with "[Hact'] Hrp"); iExists idt'; iFrame "Hact'"; iPureIntro; exact Hp. }
                iIntros "(%idt' & %Hp & Hact')".
                iApply wp_return_int_const_inc; [reflexivity | exact H20_ib |].
                iIntros (rp) "Hrp".
                iApply (Kdel_int_elim ci_p csz); [exact Logic.I | iFrame "Hci"].
                iApply (Kdel_int_elim unass_p unass); [exact Logic.I | iFrame "Hunass"].
                iApply (Kdel_bool_elim csat_p c_sat); [exact Logic.I | iFrame "Hcsat"].
                iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ai_p na); [exact Logic.I | iFrame "Hai"].
                iApply Kmeth_val_ret.
                destruct Hp as (Hp1 & Hp2 & Hp3 & Hp4 & Hp5 & Hp6 & Hp7 & Hp8 & Hp9 & Hp10 & Hp11 & Hp12 & Hp13 & Hp14 & [C_core [Hincl [Hf_sup Huns]]]).
                iApply ("HQ" $! rp 20 idt' with "[%] Hact' Hrp").
                right; right.
                refine (conj eq_refl (conj Hp1 (conj Hp2 (conj Hp3 (conj Hp4 (conj Hp5
                         (conj Hp6 (conj Hp7 (conj Hp8 (conj Hp9 (conj Hp10
                         (conj (eq_trans Hp11 (eq_sym Hp12)) (conj Hp14 _))))))))))))).
                exists C_core; refine (conj Hincl (conj Hf_sup _)).
                right; exists C_t; exact (conj Hp12 (conj Hp13 Huns)).
        * (* Step `rem_c = S rem_c'`: `0 <= ci < csz` *)
          intros rem_c'. unfold I_ci.
          iDestruct 1 as (ci unass c_sat [Hci_eq [Hci_b [Hun_ib [Hcsat_t Hcsat_f]]]])
            "(#Hmod_c & Hci & Hunass & Hcsat & Hai & Hraw & HQ)".
          assert (Hci_lt : 0 <= ci < csz) by lia.
          assert (Hci_ib : int_bound ci) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hci1_ib : int_bound (ci + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          set (clit := z_nth iq.(l_cbuf) ci 0).
          assert (Hlk_clit : iq.(l_cbuf) !! Z.to_nat ci = Some clit)
            by (apply lookup_lt_z_nth; lia).
          assert (Hin_clit_ct : In clit C_t).
          { unfold C_t; apply In_iff_lookup; exists (Z.to_nat ci).
            rewrite lookup_take_lt; [exact Hlk_clit | lia]. }
          pose proof Hct_v as Hct_vf; rewrite List.Forall_forall in Hct_vf.
          pose proof (proj1 (Hct_vf clit Hin_clit_ct)) as Hv_clit.
          assert (Hclit_ib : int_bound clit)
            by (destruct Hv_clit; unfold int_bound, MAX_KERNEL_VARS in *; lia).
          set (cv := assign_of_core c clit).
          destruct (cwf_vals_sym _ _ Hcwf clit Hv_clit) as [Hcv_tri _]; fold cv in Hcv_tri.
          assert (Hcv_ib : int_bound cv) by (unfold int_bound; lia).
          assert (Htk_S : take (Z.to_nat (ci + 1)) iq.(l_cbuf) = take (Z.to_nat ci) iq.(l_cbuf) ++ [clit]).
          { replace (Z.to_nat (ci + 1)) with (S (Z.to_nat ci)) by lia.
            exact (take_S_lookup_Z _ _ clit Hlk_clit). }
          unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR.
          iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & (Hkst & Hcore & Hkd_r))".
          fold iq csz.
          iStep (wp_cmp_local_field inc_tu _ Blt "ci"%pstring inc_cls "constrain_sz"%pstring
                    ci_p this 1 1 1 ci csz true) with "Hci Hcsz Hst";
            [reflexivity | reflexivity | exact Hci_ib | exact Hcsz_ib | solve_cmp |].
          iIntros (ft_cc Hft_cc) "(Hci & Hcsz & Hst)". iExists true. iSplitR; [done|].
          (* `int clit = constrain_buf[ci]; int cv = k->val(clit);` *)
          iStep (wp_decl_int_arr_inc inc_tu _ "clit"%pstring inc_cls "constrain_buf"%pstring "ci"%pstring false)
            with "Hpcbuf Hlcbuf Hci Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_clit |].
          iIntros (clit_p) "Hpcbuf Hlcbuf Hci Hst Hclit".
          iStep wp_decl_k_val with "Hmod_c Hk Hst Hkst Hcore Hclit";
            [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hv_clit |].
          iIntros (cv_p) "Hk Hst Hkst Hcore Hclit Hcv"; fold cv.
          (* `if (cv > 0) { c_sat = true; } else if (cv == 0) { if (unassigned_c == 0) { unassigned_c = clit; } }` *)
          iStep (wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (0 < cv))
                    (cv_p |-> primR Tint 1$m (Vint cv))) with "Hcv";
            [intros Kc; apply wp_cmp_local_const;
               [reflexivity | exact Hcv_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `cv > 0` (`cv = 1`): *)
             iIntros (Hcv_gt_b) "Hcv". apply bool_decide_eq_true_1 in Hcv_gt_b.
             assert (Hcv1 : cv = 1) by lia.
             iStep (wp_stmt_set_local_bool inc_tu _ "c_sat"%pstring [] _ csat_p c_sat true) with "Hcsat";
               [exact cadical_inc_tu_cpp17 | reflexivity |].
             iIntros "Hcsat". iApply wp_block_nil. iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd _ _ ci_p ci 1 (ci + 1)) with "Hci";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hci_ib | exact int_bound_1 | exact Hci1_ib | reflexivity |].
             iIntros "Hci". iApply wp_block_nil.
             iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
             iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
             iApply Kloop_elim_normal. iNext.
             unfold I_ci, inc_rawR, incCtrlR, incQueryR, kernel_rawR.
             iExists (ci + 1), unass, true. iFrame "Hmod_c HQ". iFrame. iPureIntro.
             split; [lia | split; [lia | split; [exact Hun_ib | split; [|intros; discriminate]]]].
             intros _; exists clit; rewrite Htk_S; split;
               [apply in_or_app; right; left; reflexivity | exact Hcv1].
          -- (* `cv <= 0`: `else if (cv == 0)` *)
             iIntros (Hcv_le_b) "Hcv". apply bool_decide_eq_false_1 in Hcv_le_b.
             iStep (wp_if_then_r_inc _ _ _ _ _ (bool_decide (cv = 0))
                       (cv_p |-> primR Tint 1$m (Vint cv))) with "Hcv";
               [intros Kc; apply wp_cmp_local_const;
                  [reflexivity | exact Hcv_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ (* `cv == 0`: `if (unassigned_c == 0) { unassigned_c = clit; }` *)
                iIntros (Hcv_z_b) "Hcv". apply bool_decide_eq_true_1 in Hcv_z_b.
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (unass = 0))
                          (unass_p |-> primR Tint 1$m (Vint unass))) with "Hunass";
                  [intros Kc; apply wp_cmp_local_const;
                     [reflexivity | exact Hun_ib | exact int_bound_0 | solve_cmp] |].
                iSplit.
                ** iIntros (Hun0_b) "Hunass". apply bool_decide_eq_true_1 in Hun0_b.
                   iStep (wp_stmt_set_local_var inc_tu _ "unassigned_c"%pstring "clit"%pstring [] _
                             unass_p clit_p 1 unass clit) with "Hunass Hclit";
                     [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                   iIntros "Hunass Hclit".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd _ _ ci_p ci 1 (ci + 1)) with "Hci";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hci_ib | exact int_bound_1 | exact Hci1_ib | reflexivity |].
                   iIntros "Hci". iApply wp_block_nil.
                   iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
                   iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_ci, inc_rawR, incCtrlR, incQueryR, kernel_rawR.
                   iExists (ci + 1), clit, c_sat. iFrame "Hmod_c HQ". iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [exact Hclit_ib | split]]].
                   --- intros Hcs_t; destruct (Hcsat_t Hcs_t) as [cl [Hcl_in Hcl_1]].
                       exists cl; rewrite Htk_S; split; [apply in_or_app; left; exact Hcl_in | exact Hcl_1].
                   --- intros Hcs_f; destruct (Hcsat_f Hcs_f) as [Hno1 _].
                       rewrite Htk_S; split.
                       +++ intros l Hl; apply in_app_or in Hl as [Hl | [<- | []]];
                             [exact (Hno1 l Hl) | fold cv; lia].
                       +++ right; split; [exact (proj1 Hv_clit) | split;
                             [apply in_or_app; right; left; reflexivity | exact Hcv_z_b]].
                ** iIntros (Hun_nz_b) "Hunass". apply bool_decide_eq_false_1 in Hun_nz_b.
                   iApply wp_block_nil. iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd _ _ ci_p ci 1 (ci + 1)) with "Hci";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hci_ib | exact int_bound_1 | exact Hci1_ib | reflexivity |].
                   iIntros "Hci". iApply wp_block_nil.
                   iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
                   iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_ci, inc_rawR, incCtrlR, incQueryR, kernel_rawR.
                   iExists (ci + 1), unass, c_sat. iFrame "Hmod_c HQ". iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [exact Hun_ib | split]]].
                   --- intros Hcs_t; destruct (Hcsat_t Hcs_t) as [cl [Hcl_in Hcl_1]].
                       exists cl; rewrite Htk_S; split; [apply in_or_app; left; exact Hcl_in | exact Hcl_1].
                   --- intros Hcs_f; destruct (Hcsat_f Hcs_f) as [Hno1 [[Hbad _] | [Hnz [Hun_in Hun_0]]]]; [congruence|].
                       rewrite Htk_S; split.
                       +++ intros l Hl; apply in_app_or in Hl as [Hl | [<- | []]];
                             [exact (Hno1 l Hl) | fold cv; lia].
                       +++ right; exact (conj Hnz (conj (in_or_app _ _ _ (or_introl Hun_in)) Hun_0)).
             ++ (* `cv < 0` (`cv = -1`): *)
                iIntros (Hcv_nz_b) "Hcv". apply bool_decide_eq_false_1 in Hcv_nz_b.
                assert (Hcv_m1 : cv = -1) by lia.
                iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd _ _ ci_p ci 1 (ci + 1)) with "Hci";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hci_ib | exact int_bound_1 | exact Hci1_ib | reflexivity |].
                iIntros "Hci". iApply wp_block_nil.
                iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
                iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
                iApply Kloop_elim_normal. iNext.
                unfold I_ci, inc_rawR, incCtrlR, incQueryR, kernel_rawR.
                iExists (ci + 1), unass, c_sat. iFrame "Hmod_c HQ". iFrame. iPureIntro.
                split; [lia | split; [lia | split; [exact Hun_ib | split]]].
                ** intros Hcs_t; destruct (Hcsat_t Hcs_t) as [cl [Hcl_in Hcl_1]].
                   exists cl; rewrite Htk_S; split; [apply in_or_app; left; exact Hcl_in | exact Hcl_1].
                ** intros Hcs_f; destruct (Hcsat_f Hcs_f) as [Hno1 Hun_c].
                   rewrite Htk_S; split.
                   --- intros l Hl; apply in_app_or in Hl as [Hl | [<- | []]];
                         [exact (Hno1 l Hl) | fold cv; lia].
                   --- destruct Hun_c as [[-> Hall_m1] | [Hnz [Hun_in Hun_0]]].
                       +++ left; split; [reflexivity | apply List.Forall_app; split;
                             [exact Hall_m1 | constructor; [exact Hcv_m1 | constructor]]].
                       +++ right; exact (conj Hnz (conj (in_or_app _ _ _ (or_introl Hun_in)) Hun_0)).
        * (* Establish `I_ci` at `ci = 0`, `unassigned_c = 0`, `c_sat = false` *)
          unfold I_ci, inc_rawR, incQueryR.
          iExists 0, 0, false. iFrame "Hmod_a HQ". iFrame. iPureIntro.
          split; [lia | split; [lia | split; [exact int_bound_0 | split; [intros; discriminate |]]]].
          intros _; simpl; split; [intros _ [] | left; split; [reflexivity | constructor]].
      + (* `has_constraint = false`: `return 0;` *)
        iIntros (Hhc_f) "[Hhc Hst]".
        iApply wp_return_int_const_inc; [reflexivity | exact int_bound_0 |].
        iIntros (rp) "Hrp".
        iApply (Kdel_int_elim ai_p na); [exact Logic.I | iFrame "Hai"].
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp 0 idt with "[%] [$Hst $Hctrl $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkraw] Hrp");
          [left; refine (conj eq_refl (conj eq_refl (conj Hass_all (fun Hbad => _)))); congruence |
           iPureIntro; exact Hact].
    - (* Step `rem_a = S rem_a'`: `0 <= ai < na` *)
      intros rem_a'. unfold I_ai.
      iDestruct 1 as (ai [Hai_eq [Hai_b Hass_pref]]) "(#Hmod_a & Hai & Hraw & HQ)".
      assert (Hai_lt : 0 <= ai < na) by lia.
      assert (Hai_ib : int_bound ai) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hai1_ib : int_bound (ai + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      set (alit := z_nth iq.(l_assump) ai 0).
      assert (Hlk_alit : iq.(l_assump) !! Z.to_nat ai = Some alit)
        by (apply lookup_lt_z_nth; lia).
      assert (Hin_alit : In alit A_c).
      { unfold A_c, assump_list_of; fold na.
        apply In_iff_lookup; exists (Z.to_nat ai).
        rewrite lookup_take_lt; [exact Hlk_alit | lia]. }
      pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
      pose proof (proj1 (Hfa alit Hin_alit)) as Hv_alit.
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_alit) as Hvar_alit.
      destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hprot_el [Hprot_a _]]].
      rewrite List.Forall_forall in Hprot_a.
      pose proof (Hprot_el Hpu Hnu _ Hvar_alit (Hprot_a alit Hin_alit)) as Hel_alit.
      set (av := assign_of_core c alit).
      destruct (cwf_vals_sym _ _ Hcwf alit Hv_alit) as [Hav_tri _]; fold av in Hav_tri.
      assert (Hav_ib : int_bound av) by (unfold int_bound; lia).
      unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR.
      iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu_f & Hac & Hal) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbld_l & Hcbld_t & Hcsz & Hpa & Hpf & Hpcb & Hpcbuf & Hla & Hlf & Hlcb & Hlcbuf) & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext))".
      fold iq na al.
      iStep (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                ai_p this 1 1 1 ai na true) with "Hai Hna Hst";
        [reflexivity | reflexivity | exact Hai_ib | exact Hna_ib | solve_cmp |].
      iIntros (ft_ac Hft_ac) "(Hai & Hna & Hst)". iExists true. iSplitR; [done|].
      (* `int alit = assump_buf[ai]; int av = k->val(alit);` *)
      iStep (wp_decl_int_arr_inc inc_tu _ "alit"%pstring inc_cls "assump_buf"%pstring "ai"%pstring false)
        with "Hpa Hla Hai Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_alit |].
      iIntros (alit_p) "Hpa Hla Hai Hst Halit".
      iStep wp_decl_k_val with "Hmod_a Hk Hst Hkst Hcore Halit";
        [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hv_alit |].
      iIntros (av_p) "Hk Hst Hkst Hcore Halit Hav"; fold av.
      (* `if (av < 0) { analyze_final_lit(alit); return 20; }` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (av < 0))
                (av_p |-> primR Tint 1$m (Vint av))) with "Hav";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hav_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + (* `av < 0` (`av = -1`): *)
        iIntros (Hav_lt_b) "Hav". apply bool_decide_eq_true_1 in Hav_lt_b.
        assert (Hav_m1 : av = -1) by lia.
        assert (Hlvl_le_al : c.(kc_level) <= al).
        { destruct (Z_gt_le_dec c.(kc_level) al) as [Hgt_al | Hle_al]; [|exact Hle_al].
          exfalso; destruct (proj1 (iai_above_assump _ _ _ _ Hact Hgt_al) alit Hin_alit) as [Ha1 _].
          fold c in Ha1; unfold av in Hav_m1; lia. }
        iApply (wp_stmt_inc_mcall1_var_void _ fn_inc_analyze_final_lit m_inc_analyze_final_lit "alit"%pstring _ _
                  this alit_p 1 1 alit
                  (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
                   incProtR this 1 idt.(id_prot) ** incQueryR this 1 iq **
                   incScratchR this 1 idt.(id_scratch) **
                   kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
                  (Exists idt' : IncData,
                     [| idt'.(id_ctrl).(ic_kp) = idt.(id_ctrl).(ic_kp) /\
                        idt'.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
                        idt'.(id_ctrl).(ic_perm_unsat) = false /\
                        idt'.(id_ctrl).(ic_assump_conflict) = true /\
                        idt'.(id_ctrl).(ic_assump_level) = al /\
                        idt'.(id_orig) = idt.(id_orig) /\ idt'.(id_prot) = idt.(id_prot) /\
                        idt'.(id_scratch) = idt.(id_scratch) /\ idt'.(id_kd) = idt.(id_kd) /\
                        assump_list_of idt'.(id_query) = A_c /\
                        opt_constraint_of idt'.(id_query) = opt_constraint_of iq /\
                        idt'.(id_query).(iq_failed_con) = iq.(iq_failed_con) /\
                        (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_c) /\
                        exists C_core : list SatModel.lit,
                          incl C_core A_c /\
                          (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                          SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core) |] **
                     inc_activeR this 1 F_Added C_pending CB_pending idt')
                  with "[$Hmod_a $Hst $Halit $Hk $Hvc $Hpu_f $Hac $Hal $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hext Hai Hav HQ]");
          [reflexivity | reflexivity | exact m_inc_analyze_final_lit_in_tu | reflexivity | eexists; reflexivity | |].
        { intros p1 Qm. iIntros "(Hst & Hp1 & (Halit & Hrest_raw) & HQm)".
          iApply (wp_inc_analyze_final_lit this p1 1 F_Added C_pending CB_pending idt alit Qm
                    Hpu Hnu Hlvl_le_al Hin_alit Hav_m1
                    with "[Hst Hrest_raw $Hp1 Halit HQm]").
          iSplitR "Halit HQm"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact |].
          iIntros (rp idt' Hp) "Hact' Hp1 Hrp".
          iApply ("HQm" with "Hp1 [$Halit Hact'] Hrp"); iExists idt'; iFrame "Hact'"; iPureIntro; exact Hp. }
        iIntros "Halit (%idt' & %Hp & Hact')".
        iApply wp_return_int_const_inc; [reflexivity | exact H20_ib |].
        iIntros (rp) "Hrp".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim av_p av); [exact Logic.I | iFrame "Hav"].
        iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
        iApply Kloop_elim_ret_val.
        iApply (Kdel_int_elim ai_p ai); [exact Logic.I | iFrame "Hai"].
        iApply Kmeth_val_ret.
        destruct Hp as (Hp1 & Hp2 & Hp3 & Hp4 & Hp5 & Hp6 & Hp7 & Hp8 & Hp9 & Hp10 & Hp11 & Hp12 & Hp13 & [C_core [Hincl [Hf_sup Huns]]]).
        iApply ("HQ" $! rp 20 idt' with "[%] Hact' Hrp").
        right; right.
        refine (conj eq_refl (conj Hp1 (conj Hp2 (conj Hp3 (conj Hp4 (conj Hp5
                 (conj Hp6 (conj Hp7 (conj Hp8 (conj Hp9 (conj Hp10 (conj Hp11 (conj Hp13 _))))))))))))).
        exists C_core; refine (conj Hincl (conj Hf_sup _)); left; exact (conj Hp12 Huns).
      + (* `av >= 0`: `if (av == 0)` *)
        iIntros (Hav_ge_b) "Hav". apply bool_decide_eq_false_1 in Hav_ge_b.
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (av = 0))
                  (av_p |-> primR Tint 1$m (Vint av))) with "Hav";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | exact Hav_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * (* `av == 0`: decide assumption `alit` at `next_lvl = al + 1`, update `assump_level = next_lvl`, `return 1;` *)
          iIntros (Hav0_b) "Hav". apply bool_decide_eq_true_1 in Hav0_b.
          assert (Hlvl_eq_al : c.(kc_level) = al).
          { destruct (Z_gt_le_dec c.(kc_level) al) as [Hgt_al | Hle_al]; [|lia].
            exfalso; destruct (proj1 (iai_above_assump _ _ _ _ Hact Hgt_al) alit Hin_alit) as [Ha1 _].
            fold c in Ha1; unfold av in Hav0_b; lia. }
          pose proof (cwf_unassigned_room _ _ _ Hcwf Hv_alit Hel_alit Hav0_b).
          pose proof (cwf_level_le_trail_sz _ _ Hcwf).
          pose proof (cwf_lvl_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf).
          pose proof (cwf_elim_bnd _ _ Hcwf); pose proof (cwf_len_control _ _ Hcwf).
          pose proof (cwf_len_vlevel _ _ Hcwf).
          set (cur_lvl := c.(kc_level)) in *.
          set (next_lvl := cur_lvl + 1).
          set (tsz := c.(kc_trail_sz)) in *.
          assert (Hcur_ib : int_bound cur_lvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hnxt_ib : int_bound next_lvl) by (unfold next_lvl, int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hal_ib : int_bound al) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hal1_ib : int_bound (al + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          destruct (lookup_lt_is_Some_2 c.(l_control) (Z.to_nat next_lvl) ltac:(unfold next_lvl; lia))
            as [old_ct Hlk_ct].
          unfold coreR.
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct)".
          iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
          iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl"; fold cur_lvl.
          iStep (wp_decl_int_op_var_const inc_tu _ "next_lvl"%pstring "cur_lvl"%pstring Badd) with "Hclvl";
            [discriminate | reflexivity | exact Hcur_ib | exact int_bound_1 | exact Hnxt_ib | reflexivity |].
          iIntros (nlvl_p) "Hclvl Hnlvl"; fold next_lvl.
          iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [reflexivity|].
          iIntros (tsz_p) "Hk Hst Hkst Hts Htsz"; fold tsz.
          iStep wp_stmt_set_k_field_int_var with "Hk Hst Hkst Hl Hnlvl";
            [reflexivity | reflexivity |].
          iIntros "Hk Hst Hkst Hl Hnlvl".
          iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpct Hlct Hnlvl Htsz";
            [reflexivity | reflexivity | reflexivity | unfold next_lvl; lia | exact Hlk_ct |].
          iIntros "Hk Hst Hkst Hpct Hlct Hnlvl Htsz".
          assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
          set (cb := core_bump_level c).
          iAssert (coreR idt.(id_ctrl).(ic_kp) 1 cb)
            with "[Hm Hu Hl Hts Hprp Hel Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct]"
            as "Hcore_b".
          { unfold coreR, cb, core_bump_level; simpl; fold next_lvl tsz; iFrame. }
          iApply (wp_block_expr_m inc_tu _ _ _ _ Vvoid
                    (denoteModule inc_tu **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                     this |-> structR inc_cls 1$m **
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                     coreR idt.(id_ctrl).(ic_kp) 1 cb **
                     alit_p |-> primR Tint 1$m (Vint alit))
                    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                     this |-> structR inc_cls 1$m **
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                     coreR idt.(id_ctrl).(ic_kp) 1 (core_assign_lit cb alit (-1)) **
                     alit_p |-> primR Tint 1$m (Vint alit))
                    with "[$Hmod_a $Hk $Hst $Hkst $Hcore_b $Halit Hclvl Hnlvl Htsz Hav Hai Hvc Hpu_f Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbld_l Hcbld_t Hcsz Hpa Hpf Hpcb Hpcbuf Hla Hlf Hlcb Hlcbuf Hscr Hheur Hdb Hwatch Hocc Hext HQ]");
            [reflexivity | reflexivity | |].
          { intros Ke. iIntros "[(#Hmod_e & Hk & Hst & Hkst & Hcore_b & Halit) HKe]".
            iApply (wp_op_k_core_mcall2 _ fn_assign_lit m_assign_lit
                      (AKInt alit) (AKInt (-1)) RKVoid
                      (Ecast Cl2r (Evar "alit"%pstring Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
                      this idt.(id_ctrl).(ic_kp) 1 1 1
                      (alit_p |-> primR Tint 1$m (Vint alit) ** coreR idt.(id_ctrl).(ic_kp) 1 cb)
                      (idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                       coreR idt.(id_ctrl).(ic_kp) 1 (core_assign_lit cb alit (-1)) **
                       alit_p |-> primR Tint 1$m (Vint alit))
                      with "[$Hmod_e $Hk $Hst $Hkst $Halit $Hcore_b HKe]");
              [reflexivity | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
               reflexivity | reflexivity |
               intros K1; apply (wp_op_local_int_ft inc_tu _ "alit"%pstring alit_p 1 alit _); reflexivity |
               intros K2; apply (wp_op_neg_int_ft inc_tu _ _ 1);
                 [reflexivity | exact int_bound_1 | exact Hm1_ib | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
            - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Halit Hcore_b] & HQm)".
              iApply (wp_m_assign_lit idt.(id_ctrl).(ic_kp) p1 p2 1 1 1 cb alit (-1) Qm
                        HN ltac:(unfold cb; simpl; lia) ltac:(unfold cb; simpl; lia)
                        ltac:(unfold cb; simpl; exact (cwf_len_vals _ _ Hcwf))
                        ltac:(unfold cb; simpl; lia)
                        ltac:(unfold cb; simpl; exact (cwf_len_vtrail _ _ Hcwf))
                        ltac:(unfold cb; simpl; exact (cwf_len_vreason _ _ Hcwf))
                        ltac:(unfold cb; simpl; exact (cwf_len_vphase _ _ Hcwf))
                        ltac:(unfold cb; simpl; exact (cwf_len_trail _ _ Hcwf))
                        Hv_alit Hm1_ib
                        with "[$Hkst $Hcore_b $Hp1 $Hp2 Halit HQm]").
              iIntros (rp) "Hkst Hcore' Hp1 Hp2 Hrp".
              iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore' $Halit] Hrp").
            - iIntros (ft_e Hft_e) "Hk Hst (Hkst & Hcore' & Halit)".
              iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore' $Halit]"); exact Hft_e. }
          iIntros "(Hk & Hst & Hkst & Hcore' & Halit)".
          (* `int next_al = assump_level + 1; if (next_lvl == next_al) { assump_level = next_lvl; } return 1;` *)
          iStep (wp_decl_int_op_field_const inc_tu _ "next_al"%pstring inc_cls "assump_level"%pstring Badd _ _
                    this 1 1 al 1 (al + 1)) with "Hal Hst";
            [reflexivity | exact Hal_ib | exact int_bound_1 | exact Hal1_ib | reflexivity |].
          iIntros (nal_p) "Hal Hst Hnal".
          assert (Hnxt_eq_nal : next_lvl = al + 1) by (unfold next_lvl, cur_lvl; lia).
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ true
                    (nlvl_p |-> primR Tint 1$m (Vint next_lvl) ** nal_p |-> primR Tint 1$m (Vint (al + 1))))
            with "Hnlvl Hnal";
            [intros Kc; apply wp_cmp_locals;
               [reflexivity | reflexivity | exact Hnxt_ib | exact Hal1_ib | solve_cmp] |].
          iSplit; [|iIntros "%Hbad"; discriminate].
          iIntros (_) "[Hnlvl Hnal]".
          iStep (wp_stmt_set_field_var inc_tu _ inc_cls "assump_level"%pstring "next_lvl"%pstring [] _
                    this nlvl_p 1 1 al next_lvl) with "Hal Hst Hnlvl";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
          iIntros "Hal Hst Hnlvl".
          iEval (rewrite Hnxt_eq_nal) in "Hal".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply wp_return_int_const_inc; [reflexivity | exact int_bound_1 |].
          iIntros (rp) "Hrp".
          iApply (Kdel_int_elim nal_p (al + 1)); [exact Logic.I | iFrame "Hnal"].
          iApply (Kdel_int_elim tsz_p tsz); [exact Logic.I | iFrame "Htsz"].
          iApply (Kdel_int_elim nlvl_p next_lvl); [exact Logic.I | iFrame "Hnlvl"].
          iApply (Kdel_int_elim clvl_p cur_lvl); [exact Logic.I | iFrame "Hclvl"].
          iApply Kseq_elim_ret_val.
          iApply (Kdel_int_elim av_p av); [exact Logic.I | iFrame "Hav"].
          iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
          iApply Kloop_elim_ret_val.
          iApply (Kdel_int_elim ai_p ai); [exact Logic.I | iFrame "Hai"].
          iApply Kmeth_val_ret.
          destruct (active_decide_assump_preserves_inv F_Added C_pending CB_pending
                      idt alit Hact Hpu Hnu Hlvl_eq_al Hin_alit Hv_alit Hel_alit Hav0_b)
            as [Hact' [HF_eq Hfuel_lt]].
          set (idt' := idt_decide_lit idt alit (al + 1)).
          iApply ("HQ" $! rp 1 idt' with "[%] [$Hst $Hk $Hvc $Hpu_f $Hac $Hal $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbld_l $Hcbld_t $Hcsz $Hpa $Hpf $Hpcb $Hpcbuf $Hla $Hlf $Hlcb $Hlcbuf $Hscr $Hkst $Hcore' $Hheur $Hdb $Hwatch $Hocc $Hext] Hrp").
          -- right; left.
             exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hpu (conj eq_refl
                     (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj eq_refl (conj Hnu (conj eq_refl (conj eq_refl
                     (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj HF_eq Hfuel_lt)))))))))))))))))).
          -- iPureIntro; exact Hact'.
        * (* `av > 0` (`av = 1`): advance `ai = ai + 1` *)
          iIntros (Hav_nz_b) "Hav". apply bool_decide_eq_false_1 in Hav_nz_b.
          assert (Hav1 : av = 1) by lia.
          assert (Havl_le : vlevel_of_core c (SatModel.lit_var alit) <= al).
          { destruct (Z_gt_le_dec c.(kc_level) al) as [Hgt_al | Hle_al].
            - exact (proj2 (proj1 (iai_above_assump _ _ _ _ Hact Hgt_al) alit Hin_alit)).
            - assert (Hnz_va : assign_of_core c (SatModel.lit_var alit) <> 0).
              { destruct (cwf_vals_sym _ _ Hcwf alit Hv_alit); unfold SatModel.lit_var;
                  destruct Hv_alit; destruct (Z_lt_ge_dec 0 alit);
                  [replace (Z.abs alit) with alit by lia; unfold av in Hav1; lia |
                   replace (Z.abs alit) with (-alit) by lia; unfold av in Hav1; lia]. }
              destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_alit Hnz_va) as [_ [Hvt_a Htr_a]].
              destruct (cwf_trail_entries _ _ Hcwf _ Hvt_a) as [lia0 [Hlia0 [_ [_ [_ [_ Hlvla]]]]]].
              rewrite Htr_a in Hlia0; inversion Hlia0; subst lia0.
              destruct (Z.eqb (assign_of_core c (SatModel.lit_var alit)) 1);
                replace (SatModel.lit_var (- SatModel.lit_var alit)) with (SatModel.lit_var alit) in *
                  by (unfold SatModel.lit_var; lia);
                replace (SatModel.lit_var (SatModel.lit_var alit)) with (SatModel.lit_var alit) in *
                  by (unfold SatModel.lit_var; lia);
                lia. }
          iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
          iIntros "Hai". iApply wp_block_nil.
          iApply (Kdel_int_elim av_p av); [exact Logic.I | iFrame "Hav"].
          iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
          iApply Kloop_elim_normal. iNext.
          unfold I_ai, inc_rawR, incCtrlR, incQueryR, kernel_rawR.
          iExists (ai + 1). iFrame "Hmod_a HQ". iFrame. iPureIntro.
          split; [lia | split; [lia |]].
          intros k Hk; cbv zeta.
          destruct (Z.eq_dec k ai) as [-> | Hk_ne];
            [exact (conj Hav1 Havl_le) | exact (Hass_pref k ltac:(lia))].
    - (* Establish `I_ai` at `ai = 0` *)
      unfold I_ai. iExists 0. iFrame "Hmod HQ". iFrame. iPureIntro.
      split; [lia | split; [lia | intros k Hk; lia]].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.2 `IncrementalKernel::decide_search()`                            *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_decide_search
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    (forall a : Z, In a (assump_list_of idt.(id_query)) ->
       assign_of_core idt.(id_kd).(kd_core) a = 1 /\
       vlevel_of_core idt.(id_kd).(kd_core) (SatModel.lit_var a) <= idt.(id_ctrl).(ic_assump_level)) ->
    (idt.(id_query).(iq_has_constraint) = true ->
     exists cl : Z,
       In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
       assign_of_core idt.(id_kd).(kd_core) cl = 1 /\
       vlevel_of_core idt.(id_kd).(kd_core) (SatModel.lit_var cl) <= idt.(id_ctrl).(ic_assump_level) + 1) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (ret : Z) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          (ret = 0 /\
           idt' = idt /\
           (forall v : Z, 1 <= v <= N ->
              elim_of_core idt.(id_kd).(kd_core) v = false ->
              assign_of_core idt.(id_kd).(kd_core) v <> 0) /\
           idt.(id_kd).(kd_core).(kc_trail_sz) + idt.(id_kd).(kd_core).(kc_eliminated_vars) = N) \/
          (ret <> 0 /\
           idt'.(id_ctrl)    = idt.(id_ctrl) /\
           idt'.(id_orig)    = idt.(id_orig) /\
           idt'.(id_prot)    = idt.(id_prot) /\
           idt'.(id_query)   = idt.(id_query) /\
           idt'.(id_scratch) = idt.(id_scratch) /\
           idt'.(id_kd).(kd_core).(kc_max_var)  = N /\
           idt'.(id_kd).(kd_core).(kc_unsat)    = false /\
           idt'.(id_kd).(kd_core).(kc_trail_sz) = idt.(id_kd).(kd_core).(kc_trail_sz) + 1 /\
           idt'.(id_kd).(kd_heur)  = idt.(id_kd).(kd_heur) /\
           idt'.(id_kd).(kd_db)    = idt.(id_kd).(kd_db) /\
           idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
           idt'.(id_kd).(kd_occ)   = idt.(id_kd).(kd_occ) /\
           idt'.(id_kd).(kd_ext)   = idt.(id_kd).(kd_ext) /\
           F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
           (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tint 1$m (Vint ret) -* Q rp)
    |-- wp_method inc_tu m_inc_decide_search [this] Q.
  Proof.
    intros Hpu Hnu Hass_sat Hcon_sat.
    unfold m_inc_decide_search.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    set (c  := idt.(id_kd).(kd_core)) in *.
    set (db := idt.(id_kd).(kd_db)) in *.
    set (h  := idt.(id_kd).(kd_heur)) in *.
    set (N  := c.(kc_max_var)) in *.
    set (al := idt.(id_ctrl).(ic_assump_level)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_heur _ _ Hkinv) as Hhwf; fold c h N in Hhwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    assert (HN_ib : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu_f & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext))".
    (* `int mv = k->max_var; int best_v = 0; int best_act = -1; int v = 1;` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
    iIntros (mv_p) "Hk Hst Hkst Hm Hmv"; fold N.
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (bv_p) "Hbv".
    iApply (wp_decl_int_neg_const inc_tu); [exact int_bound_1 | exact Hm1_ib |]; iIntros (ba_p) "Hba".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (v_p) "Hv".
    set (I_dec := fun (rem_v : nat) =>
      (Exists (v best_v best_act : Z),
         [| v = N + 1 - Z.of_nat rem_v /\ 1 <= v <= N + 1 /\
            ((best_v = 0 /\ best_act = -1 /\
              forall u : Z, 1 <= u < v -> elim_of_core c u = false -> assign_of_core c u <> 0) \/
             (1 <= best_v <= N /\ 0 <= best_act <= 1000000001 /\
              elim_of_core c best_v = false /\ assign_of_core c best_v = 0)) |] **
         denoteModule inc_tu **
         v_p  |-> primR Tint 1$m (Vint v) **
         ba_p |-> primR Tint 1$m (Vint best_act) **
         bv_p |-> primR Tint 1$m (Vint best_v) **
         mv_p |-> primR Tint 1$m (Vint N) **
         inc_rawR this 1 idt **
         (Forall (rp : ptr) (ret : Z) (idt' : IncData),
            [| (ret = 0 /\ idt' = idt /\
                (forall v0 : Z, 1 <= v0 <= N -> elim_of_core c v0 = false -> assign_of_core c v0 <> 0) /\
                c.(kc_trail_sz) + c.(kc_eliminated_vars) = N) \/
               (ret <> 0 /\
                idt'.(id_ctrl) = idt.(id_ctrl) /\ idt'.(id_orig) = idt.(id_orig) /\
                idt'.(id_prot) = idt.(id_prot) /\ idt'.(id_query) = idt.(id_query) /\
                idt'.(id_scratch) = idt.(id_scratch) /\
                idt'.(id_kd).(kd_core).(kc_max_var) = N /\
                idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                idt'.(id_kd).(kd_core).(kc_trail_sz) = c.(kc_trail_sz) + 1 /\
                idt'.(id_kd).(kd_heur) = h /\ idt'.(id_kd).(kd_db) = db /\
                idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
                idt'.(id_kd).(kd_occ) = idt.(id_kd).(kd_occ) /\
                idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
                F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
                (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat) |] -*
            inc_activeR this 1 F_Added C_pending CB_pending idt' -*
            rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_dec (Z.to_nat N)
              with "[Hv Hba Hbv Hmv Hst Hk Hvc Hpu_f Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hcore_r Hheur Hdb Hwatch Hocc Hext HQ]").
    - (* Base `rem_v = 0`: `v = N + 1` *)
      unfold I_dec.
      iDestruct 1 as (v best_v best_act [Hv_eq [Hv_b Hbv_cases]])
        "(#Hmod_d & Hv & Hba & Hbv & Hmv & Hraw & HQ)".
      replace v with (N + 1) in * by lia.
      assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hbv_ib : int_bound best_v)
        by (destruct Hbv_cases as [[-> _] | [Hbv_b _]]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
        with "Hv Hmv";
        [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
      iIntros (ft_d0 Hft_d0) "[Hv Hmv]". iSplitR; [done|].
      (* `if (best_v == 0) { return 0; }` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (best_v = 0))
                (bv_p |-> primR Tint 1$m (Vint best_v))) with "Hbv";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hbv_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + (* `best_v == 0`: all active variables assigned! *)
        iIntros (Hbv0_b) "Hbv". apply bool_decide_eq_true_1 in Hbv0_b.
        destruct Hbv_cases as [[_ [_ Hall_act]] | [Hbad _]]; [|lia].
        assert (Hall_N : forall u : Z, 1 <= u <= N -> elim_of_core c u = false -> assign_of_core c u <> 0)
          by (intros u Hu; apply Hall_act; lia).
        pose proof (all_active_assigned_implies_sum_eq _ c Hcwf Hall_N) as Hsum_eq.
        iApply wp_return_int_const_inc; [reflexivity | exact int_bound_0 |].
        iIntros (rp) "Hrp".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim v_p (N + 1)); [exact Logic.I | iFrame "Hv"].
        iApply (Kdel_int_elim ba_p best_act); [exact Logic.I | iFrame "Hba"].
        iApply (Kdel_int_elim bv_p best_v); [exact Logic.I | iFrame "Hbv"].
        iApply (Kdel_int_elim mv_p N); [exact Logic.I | iFrame "Hmv"].
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp 0 idt with "[%] [$Hraw] Hrp");
          [left; exact (conj eq_refl (conj eq_refl (conj Hall_N Hsum_eq))) |
           iPureIntro; exact Hact].
      + (* `best_v != 0`: decide `dlit` from `var_phase[best_v]`! *)
        iIntros (Hbv_nz_b) "Hbv". apply bool_decide_eq_false_1 in Hbv_nz_b.
        destruct Hbv_cases as [[Hbad _] | [Hbv_b [_ [Hel_bv Ha0_bv]]]]; [congruence|].
        assert (Hv_bv : CdclModel.valid_lit_n N best_v) by (unfold CdclModel.valid_lit_n; lia).
        assert (Hel_bv_lv : elim_of_core c (SatModel.lit_var best_v) = false)
          by (replace (SatModel.lit_var best_v) with best_v by (unfold SatModel.lit_var; lia); exact Hel_bv).
        pose proof (cwf_unassigned_room _ _ _ Hcwf Hv_bv Hel_bv_lv Ha0_bv).
        pose proof (cwf_level_le_trail_sz _ _ Hcwf).
        pose proof (cwf_lvl_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf).
        pose proof (cwf_elim_bnd _ _ Hcwf); pose proof (cwf_len_control _ _ Hcwf).
        pose proof (cwf_len_vphase _ _ Hcwf).
        set (cur_lvl := c.(kc_level)) in *.
        set (next_lvl := cur_lvl + 1).
        set (tsz := c.(kc_trail_sz)) in *.
        set (ph := z_nth c.(l_vphase) best_v 1).
        assert (Hlk_ph : c.(l_vphase) !! Z.to_nat best_v = Some ph)
          by (apply lookup_lt_z_nth; lia).
        pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_vphase _ _ Hcwf) Hlk_ph) as Hph_or; cbv beta in Hph_or.
        assert (Hph_ib : int_bound ph) by (unfold int_bound; lia).
        assert (Hnbv_ib : int_bound (-best_v)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hcur_ib : int_bound cur_lvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hnxt_ib : int_bound next_lvl) by (unfold next_lvl, int_bound, MAX_KERNEL_VARS in *; lia).
        destruct (lookup_lt_is_Some_2 c.(l_control) (Z.to_nat next_lvl) ltac:(unfold next_lvl; lia))
          as [old_ct Hlk_ct].
        unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
        iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu_f & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hu & Hl & Hts & Hprp & Hel & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct) & Hheur & Hdb & Hwatch & Hocc & Hext))".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
        iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl"; fold cur_lvl.
        iStep (wp_decl_int_op_var_const inc_tu _ "next_lvl"%pstring "cur_lvl"%pstring Badd) with "Hclvl";
          [discriminate | reflexivity | exact Hcur_ib | exact int_bound_1 | exact Hnxt_ib | reflexivity |].
        iIntros (nlvl_p) "Hclvl Hnlvl"; fold next_lvl.
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [reflexivity|].
        iIntros (tsz_p) "Hk Hst Hkst Hts Htsz"; fold tsz.
        iStep wp_stmt_set_k_field_int_var with "Hk Hst Hkst Hl Hnlvl";
          [reflexivity | reflexivity |].
        iIntros "Hk Hst Hkst Hl Hnlvl".
        iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpct Hlct Hnlvl Htsz";
          [reflexivity | reflexivity | reflexivity | unfold next_lvl; lia | exact Hlk_ct |].
        iIntros "Hk Hst Hkst Hpct Hlct Hnlvl Htsz".
        (* `int ph = k->var_phase[best_v]; int dlit = -best_v; if (ph >= 0) { dlit = best_v; }` *)
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpvph Hlvph Hbv";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_ph |].
        iIntros (ph_p) "Hk Hst Hkst Hpvph Hlvph Hbv Hph".
        iStep (wp_decl_int_neg_var _ "dlit"%pstring "best_v"%pstring _ _ bv_p 1 best_v) with "Hbv";
          [discriminate | reflexivity | exact Hbv_ib | exact Hnbv_ib |].
        iIntros (dlit_p) "Hbv Hdlit".
        set (dlit := if 0 <=? ph then best_v else -best_v).
        assert (Hdlit_var : SatModel.lit_var dlit = best_v)
          by (unfold dlit, SatModel.lit_var; destruct (0 <=? ph); lia).
        assert (Hv_dlit : CdclModel.valid_lit_n N dlit)
          by (unfold dlit, CdclModel.valid_lit_n; destruct (0 <=? ph); lia).
        assert (Hel_dlit : elim_of_core c (SatModel.lit_var dlit) = false)
          by (rewrite Hdlit_var; exact Hel_bv).
        assert (Ha0_dlit : assign_of_core c dlit = 0).
        { destruct (cwf_vals_sym _ _ Hcwf best_v Hv_bv) as [_ Hsym].
          unfold dlit; destruct (0 <=? ph); [exact Ha0_bv | rewrite Hsym Ha0_bv; reflexivity]. }
        set (cb := core_bump_level c).
        assert (Hafter_ph :
          denoteModule inc_tu **
          dlit_p |-> primR Tint 1$m (Vint dlit) **
          ph_p   |-> primR Tint 1$m (Vint ph) **
          tsz_p  |-> primR Tint 1$m (Vint tsz) **
          nlvl_p |-> primR Tint 1$m (Vint next_lvl) **
          clvl_p |-> primR Tint 1$m (Vint cur_lvl) **
          v_p    |-> primR Tint 1$m (Vint (N + 1)) **
          ba_p   |-> primR Tint 1$m (Vint best_act) **
          bv_p   |-> primR Tint 1$m (Vint best_v) **
          mv_p   |-> primR Tint 1$m (Vint N) **
          this |-> structR inc_cls 1$m **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
          this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
          this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
          this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
          this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al) **
          incOrigR this 1 idt.(id_orig) ** incProtR this 1 idt.(id_prot) **
          incQueryR this 1 idt.(id_query) ** incScratchR this 1 idt.(id_scratch) **
          idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
          coreR idt.(id_ctrl).(ic_kp) 1 cb **
          heurR idt.(id_ctrl).(ic_kp) 1 h ** dbR idt.(id_ctrl).(ic_kp) 1 db **
          watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
          occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
          extR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_ext) **
          (Forall (rp : ptr) (ret : Z) (idt' : IncData),
             [| (ret = 0 /\ idt' = idt /\
                 (forall v0 : Z, 1 <= v0 <= N -> elim_of_core c v0 = false -> assign_of_core c v0 <> 0) /\
                 c.(kc_trail_sz) + c.(kc_eliminated_vars) = N) \/
                (ret <> 0 /\
                 idt'.(id_ctrl) = idt.(id_ctrl) /\ idt'.(id_orig) = idt.(id_orig) /\
                 idt'.(id_prot) = idt.(id_prot) /\ idt'.(id_query) = idt.(id_query) /\
                 idt'.(id_scratch) = idt.(id_scratch) /\
                 idt'.(id_kd).(kd_core).(kc_max_var) = N /\
                 idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                 idt'.(id_kd).(kd_core).(kc_trail_sz) = c.(kc_trail_sz) + 1 /\
                 idt'.(id_kd).(kd_heur) = h /\ idt'.(id_kd).(kd_db) = db /\
                 idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
                 idt'.(id_kd).(kd_occ) = idt.(id_kd).(kd_occ) /\
                 idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
                 F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
                 (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt.(id_kd))%nat) |] -*
             inc_activeR this 1 F_Added C_pending CB_pending idt' -*
             rp |-> primR Tint 1$m (Vint ret) -* Q rp)
          |-- wp_block inc_tu
                (Rbind "dlit"%pstring dlit_p
                  (Rbind "ph"%pstring ph_p
                    (Rbind "tsz"%pstring tsz_p
                      (Rbind "next_lvl"%pstring nlvl_p
                        (Rbind "cur_lvl"%pstring clvl_p
                          (Rbind "v"%pstring v_p
                            (Rbind "best_act"%pstring ba_p
                              (Rbind "best_v"%pstring bv_p
                                (Rbind "mv"%pstring mv_p (Remp (Some this) None Tint))))))))))
                [Sexpr (Emember_call true
                   (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
                   k_expr [Ecast Cl2r (Evar "dlit"%pstring Tint); Eunop Uminus (Eint 1 Tint) Tint]);
                 Sreturn (Some (Ecast Cl2r (Evar "dlit"%pstring Tint)))]
                (Kdel_int dlit_p (Kdel_int ph_p (Kdel_int tsz_p (Kdel_int nlvl_p
                  (Kdel_int clvl_p (Kdel_int v_p (Kdel_int ba_p (Kdel_int bv_p
                    (Kdel_int mv_p (Kmeth Q))))))))))).
        { iIntros "(#Hmod_d & Hdlit & Hph & Htsz & Hnlvl & Hclvl & Hv & Hba & Hbv & Hmv & Hst & Hk & Hvc & Hpu_f & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore_b & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
          iApply (wp_block_expr_m inc_tu _ _ _ _ Vvoid
                    (denoteModule inc_tu **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                     this |-> structR inc_cls 1$m **
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                     coreR idt.(id_ctrl).(ic_kp) 1 cb **
                     dlit_p |-> primR Tint 1$m (Vint dlit))
                    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                     this |-> structR inc_cls 1$m **
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                     coreR idt.(id_ctrl).(ic_kp) 1 (core_assign_lit cb dlit (-1)) **
                     dlit_p |-> primR Tint 1$m (Vint dlit))
                    with "[$Hmod_d $Hk $Hst $Hkst $Hcore_b $Hdlit Hph Htsz Hnlvl Hclvl Hv Hba Hbv Hmv Hvc Hpu_f Hac Hal Horig Hprot Hqry Hscr Hheur Hdb Hwatch Hocc Hext HQ]");
            [reflexivity | reflexivity | |].
          { intros Ke. iIntros "[(#Hmod_e & Hk & Hst & Hkst & Hcore_b & Hdlit) HKe]".
            iApply (wp_op_k_core_mcall2 _ fn_assign_lit m_assign_lit
                      (AKInt dlit) (AKInt (-1)) RKVoid
                      (Ecast Cl2r (Evar "dlit"%pstring Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
                      this idt.(id_ctrl).(ic_kp) 1 1 1
                      (dlit_p |-> primR Tint 1$m (Vint dlit) ** coreR idt.(id_ctrl).(ic_kp) 1 cb)
                      (idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                       coreR idt.(id_ctrl).(ic_kp) 1 (core_assign_lit cb dlit (-1)) **
                       dlit_p |-> primR Tint 1$m (Vint dlit))
                      with "[$Hmod_e $Hk $Hst $Hkst $Hdlit $Hcore_b HKe]");
              [reflexivity | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
               reflexivity | reflexivity |
               intros K1; apply (wp_op_local_int_ft inc_tu _ "dlit"%pstring dlit_p 1 dlit _); reflexivity |
               intros K2; apply (wp_op_neg_int_ft inc_tu _ _ 1);
                 [reflexivity | exact int_bound_1 | exact Hm1_ib | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
            - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Hdlit Hcore_b] & HQm)".
              iApply (wp_m_assign_lit idt.(id_ctrl).(ic_kp) p1 p2 1 1 1 cb dlit (-1) Qm
                        HN ltac:(unfold cb; simpl; lia) ltac:(unfold cb; simpl; lia)
                        ltac:(unfold cb; simpl; exact (cwf_len_vals _ _ Hcwf))
                        ltac:(unfold cb; simpl; pose proof (cwf_len_vlevel _ _ Hcwf); lia)
                        ltac:(unfold cb; simpl; exact (cwf_len_vtrail _ _ Hcwf))
                        ltac:(unfold cb; simpl; exact (cwf_len_vreason _ _ Hcwf))
                        ltac:(unfold cb; simpl; exact (cwf_len_vphase _ _ Hcwf))
                        ltac:(unfold cb; simpl; exact (cwf_len_trail _ _ Hcwf))
                        Hv_dlit Hm1_ib
                        with "[$Hkst $Hcore_b $Hp1 $Hp2 Hdlit HQm]").
              iIntros (rp) "Hkst Hcore' Hp1 Hp2 Hrp".
              iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore' $Hdlit] Hrp").
            - iIntros (ft_e Hft_e) "Hk Hst (Hkst & Hcore' & Hdlit)".
              iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore' $Hdlit]"); exact Hft_e. }
          iIntros "(Hk & Hst & Hkst & Hcore' & Hdlit)".
          iApply (wp_return_int_var_inc _ "dlit"%pstring [] _ dlit_p 1 dlit
                    with "[$Hdlit Hph Htsz Hnlvl Hclvl Hv Hba Hbv Hmv Hst Hk Hvc Hpu_f Hac Hal Horig Hprot Hqry Hscr Hkst Hcore' Hheur Hdb Hwatch Hocc Hext HQ]");
            [reflexivity | reflexivity |].
          iIntros (rp) "Hdlit Hrp".
          iApply (Kdel_int_elim dlit_p dlit); [exact Logic.I | iFrame "Hdlit"].
          iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
          iApply (Kdel_int_elim tsz_p tsz); [exact Logic.I | iFrame "Htsz"].
          iApply (Kdel_int_elim nlvl_p next_lvl); [exact Logic.I | iFrame "Hnlvl"].
          iApply (Kdel_int_elim clvl_p cur_lvl); [exact Logic.I | iFrame "Hclvl"].
          iApply (Kdel_int_elim v_p (N + 1)); [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_int_elim ba_p best_act); [exact Logic.I | iFrame "Hba"].
          iApply (Kdel_int_elim bv_p best_v); [exact Logic.I | iFrame "Hbv"].
          iApply (Kdel_int_elim mv_p N); [exact Logic.I | iFrame "Hmv"].
          iApply Kmeth_val_ret.
          assert (Hcon_sat' : idt.(id_query).(iq_has_constraint) = true ->
            exists cl : Z,
              In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
              assign_of_core (core_assign_lit cb dlit (-1)) cl = 1 /\
              vlevel_of_core (core_assign_lit cb dlit (-1)) (SatModel.lit_var cl) <= al + 1).
          { intros Hhc0. destruct (Hcon_sat Hhc0) as [cl [Hcl_in [Hcl_a Hcl_l]]].
            pose proof (iai_query _ _ _ _ Hact) as Hqry0; fold c N in Hqry0.
            destruct (iqwf_constrain _ _ _ Hqry0 Hhc0) as [[Huc_t Hcsz0] | [_ [_ Hct_v]]].
            - rewrite Hcsz0 /= in Hcl_in; inversion Hcl_in.
            - rewrite List.Forall_forall in Hct_v.
              pose proof (proj1 (Hct_v cl Hcl_in)) as Hv_cl.
              pose proof (CdclModel.valid_lit_n_var _ _ Hv_cl).
              assert (Hvar_ne : SatModel.lit_var cl <> best_v).
              { intros Heq. destruct (cwf_vals_sym _ _ Hcwf cl Hv_cl); destruct (cwf_vals_sym _ _ Hcwf best_v Hv_bv).
                unfold SatModel.lit_var in Heq; destruct Hv_cl.
                assert (Hpm : cl = best_v \/ cl = -best_v) by lia; destruct Hpm as [-> | ->]; lia. }
              exists cl; split; [exact Hcl_in | split].
              + rewrite (assign_of_core_update cb dlit (-1) cl (proj1 HN)
                           ltac:(unfold cb; simpl; exact (cwf_len_vals _ _ Hcwf)) Hv_dlit Hv_cl).
                change (assign_of_core cb cl) with (assign_of_core c cl).
                destruct (Z.eqb_spec cl dlit); [subst cl; congruence|].
                destruct (Z.eqb_spec cl (-dlit)); [subst cl; unfold SatModel.lit_var in Hdlit_var, Hvar_ne; lia | exact Hcl_a].
              + unfold vlevel_of_core, cb; simpl; fold N.
                replace ((1 <=? SatModel.lit_var cl) && (SatModel.lit_var cl <=? N)) with true in Hcl_l |- * by lia.
                change (Z.abs dlit) with (SatModel.lit_var dlit); rewrite Hdlit_var.
                rewrite z_nth_insert_ne; [exact Hcl_l | pose proof (cwf_len_vlevel _ _ Hcwf); lia | lia | exact (not_eq_sym Hvar_ne)]. }
          destruct (active_decide_above_assump_preserves_inv F_Added C_pending CB_pending
                      idt dlit Hact Hpu Hnu Hv_dlit Hel_dlit Ha0_dlit Hass_sat Hcon_sat')
            as [Hact' [HF_eq Hfuel_lt]].
          set (idt' := idt_decide_lit idt dlit al).
          assert (Hctrl_eq : idt'.(id_ctrl) = idt.(id_ctrl))
            by (unfold idt', idt_decide_lit, al; destruct idt.(id_ctrl); reflexivity).
          iApply ("HQ" $! rp dlit idt' with "[%] [$Hst $Hk $Hvc $Hpu_f $Hac $Hal $Horig $Hprot $Hqry $Hscr $Hkst $Hcore' $Hheur $Hdb $Hwatch $Hocc $Hext] Hrp").
          - right.
            exact (conj (proj1 Hv_dlit) (conj Hctrl_eq (conj eq_refl (conj eq_refl (conj eq_refl
                    (conj eq_refl (conj eq_refl (conj Hnu (conj eq_refl (conj eq_refl
                    (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                    (conj HF_eq Hfuel_lt))))))))))))))).
          - iPureIntro; exact Hact'. }
        (* Step `if (ph >= 0)` *)
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (0 <= ph))
                  (ph_p |-> primR Tint 1$m (Vint ph))) with "Hph";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hph_ge_b) "Hph". apply bool_decide_eq_true_1 in Hph_ge_b.
          assert (Hdl_eq : dlit = best_v)
            by (unfold dlit; replace (0 <=? ph) with true by lia; reflexivity).
          iStep (wp_stmt_set_local_var inc_tu _ "dlit"%pstring "best_v"%pstring [] _
                    dlit_p bv_p 1 (-best_v) best_v) with "Hdlit Hbv";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
          iIntros "Hdlit Hbv".
          iEval (rewrite -Hdl_eq) in "Hdlit".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply Hafter_ph.
          unfold coreR, cb, core_bump_level; simpl; fold next_lvl tsz; iFrame "Hmod_d"; iFrame.
        * iIntros (Hph_lt_b) "Hph". apply bool_decide_eq_false_1 in Hph_lt_b.
          assert (Hdl_eq : dlit = -best_v)
            by (unfold dlit; replace (0 <=? ph) with false by lia; reflexivity).
          iEval (rewrite -Hdl_eq) in "Hdlit".
          iApply Hafter_ph.
          unfold coreR, cb, core_bump_level; simpl; fold next_lvl tsz; iFrame "Hmod_d"; iFrame.
    - (* Step `rem_v = S rem_v'`: `1 <= v <= N` *)
      intros rem_v'. unfold I_dec.
      iDestruct 1 as (v best_v best_act [Hv_eq [Hv_b Hbv_cases]])
        "(#Hmod_d & Hv & Hba & Hbv & Hmv & Hraw & HQ)".
      assert (Hv_le : 1 <= v <= N) by lia.
      assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hvv_v : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
      pose proof (cwf_len_velim _ _ Hcwf) as Hlen_vel.
      set (el := z_nth c.(l_velim) v 0).
      assert (Hlk_el : c.(l_velim) !! Z.to_nat v = Some el)
        by (apply lookup_lt_z_nth; lia).
      pose proof (Forall_lookup_Z _ _ _ _ (cwf_ib_velim _ _ Hcwf) Hlk_el) as Hel_or; cbv beta in Hel_or.
      assert (Hel_ib : int_bound el) by (unfold int_bound; lia).
      assert (Hel_iff : el = 0 <-> elim_of_core c v = false).
      { unfold elim_of_core; fold N.
        replace ((1 <=? v) && (v <=? N)) with true by lia.
        fold el; simpl; destruct el; split; intros; try reflexivity; try discriminate; lia. }
      unfold inc_rawR, incCtrlR, kernel_rawR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext))".
      iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
        with "Hv Hmv";
        [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
      iIntros (ft_vc Hft_vc) "[Hv Hmv]". iExists true. iSplitR; [done|].
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hprp & Hel_c & Hpvals & Hplvl & Hpvtr & Hpvr & Hpvph & Hpvel & Hptr & Hpct & Hlvals & Hllvl & Hlvtr & Hlvr & Hlvph & Hlvel & Hltr & Hlct)".
      (* `int el = k->var_elim_buf[v];` *)
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpvel Hlvel Hv";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_el |].
      iIntros (el_p) "Hk Hst Hkst Hpvel Hlvel Hv Hel_l".
      (* `if (el == 0)` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el = 0))
                (el_p |-> primR Tint 1$m (Vint el))) with "Hel_l";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hel_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + (* `el == 0`: check `int vv = k->val(v); if (vv == 0)` *)
        iIntros (Hel0_b) "Hel_l". apply bool_decide_eq_true_1 in Hel0_b.
        pose proof (proj1 Hel_iff Hel0_b) as Hel_f.
        set (vv := assign_of_core c v).
        destruct (cwf_vals_sym _ _ Hcwf v Hvv_v) as [Hvv_tri _]; fold vv in Hvv_tri.
        assert (Hvv_ib : int_bound vv) by (unfold int_bound; lia).
        iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c)
          with "[Hm Hu Hl Hts Hprp Hel_c Hpvals Hplvl Hpvtr Hpvr Hpvph Hpvel Hptr Hpct Hlvals Hllvl Hlvtr Hlvr Hlvph Hlvel Hltr Hlct]"
          as "Hcore".
        { unfold coreR; iFrame. }
        iStep wp_decl_k_val with "Hmod_d Hk Hst Hkst Hcore Hv";
          [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hvv_v |].
        iIntros (vv_p) "Hk Hst Hkst Hcore Hv Hvv"; fold vv.
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vv = 0))
                  (vv_p |-> primR Tint 1$m (Vint vv))) with "Hvv";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | exact Hvv_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * (* `vv == 0`: active unassigned variable! Compare `act > best_act` *)
          iIntros (Hvv0_b) "Hvv". apply bool_decide_eq_true_1 in Hvv0_b.
          pose proof (hwf_len_vact _ _ Hhwf) as Hlen_va.
          set (act := z_nth h.(l_vact) v 0).
          assert (Hlk_act : h.(l_vact) !! Z.to_nat v = Some act)
            by (apply lookup_lt_z_nth; lia).
          pose proof (Forall_lookup_Z _ _ _ _ (hwf_ib_vact _ _ Hhwf) Hlk_act) as Hact_b; cbv beta in Hact_b.
          assert (Hact_ib : int_bound act) by (unfold int_bound; lia).
          assert (Hba_ib : int_bound best_act)
            by (destruct Hbv_cases as [[_ [-> _]] | [_ [Hba_b _]]]; unfold int_bound; lia).
          unfold heurR.
          iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbt & Hsc & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb)".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpva Hlva Hv";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_act |].
          iIntros (act_p) "Hk Hst Hkst Hpva Hlva Hv Hact_l".
          iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (act > best_act))
                    (act_p |-> primR Tint 1$m (Vint act) ** ba_p |-> primR Tint 1$m (Vint best_act)))
            with "Hact_l Hba";
            [intros Kc; apply wp_cmp_locals;
               [reflexivity | reflexivity | exact Hact_ib | exact Hba_ib | solve_cmp] |].
          iSplit.
          -- iIntros (Hgt_b) "[Hact_l Hba]". apply bool_decide_eq_true_1 in Hgt_b.
             iStep (wp_stmt_set_local_var inc_tu _ "best_act"%pstring "act"%pstring _ _ ba_p act_p 1 best_act act)
               with "Hba Hact_l";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
             iIntros "Hba Hact_l".
             iStep (wp_stmt_set_local_var inc_tu _ "best_v"%pstring "v"%pstring [] _ bv_p v_p 1 best_v v)
               with "Hbv Hv";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
             iIntros "Hbv Hv".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim act_p act); [exact Logic.I | iFrame "Hact_l"].
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim vv_p vv); [exact Logic.I | iFrame "Hvv"].
             iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
             iIntros "Hv". iApply wp_block_nil.
             iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel_l"].
             iApply Kloop_elim_normal. iNext.
             unfold I_dec, inc_rawR, incCtrlR, kernel_rawR, heurR.
             iExists (v + 1), v, act. iFrame "Hmod_d HQ". iFrame. iPureIntro.
             split; [lia | split; [lia | right; exact (conj Hv_le (conj Hact_b (conj Hel_f Hvv0_b)))]].
          -- iIntros (Hle_b) "[Hact_l Hba]". apply bool_decide_eq_false_1 in Hle_b.
             assert (Hbv_still : 1 <= best_v <= N /\ 0 <= best_act <= 1000000001 /\
                                 elim_of_core c best_v = false /\ assign_of_core c best_v = 0).
             { destruct Hbv_cases as [[_ [Hba_m1 _]] | Hbv_ok]; [lia | exact Hbv_ok]. }
             iApply wp_block_nil.
             iApply (Kdel_int_elim act_p act); [exact Logic.I | iFrame "Hact_l"].
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim vv_p vv); [exact Logic.I | iFrame "Hvv"].
             iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
             iIntros "Hv". iApply wp_block_nil.
             iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel_l"].
             iApply Kloop_elim_normal. iNext.
             unfold I_dec, inc_rawR, incCtrlR, kernel_rawR, heurR.
             iExists (v + 1), best_v, best_act. iFrame "Hmod_d HQ". iFrame. iPureIntro.
             split; [lia | split; [lia | right; exact Hbv_still]].
        * (* `vv != 0`: already assigned *)
          iIntros (Hvv_nz_b) "Hvv". apply bool_decide_eq_false_1 in Hvv_nz_b.
          iApply wp_block_nil.
          iApply (Kdel_int_elim vv_p vv); [exact Logic.I | iFrame "Hvv"].
          iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
          iIntros "Hv". iApply wp_block_nil.
          iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel_l"].
          iApply Kloop_elim_normal. iNext.
          unfold I_dec, inc_rawR, incCtrlR, kernel_rawR.
          iExists (v + 1), best_v, best_act. iFrame "Hmod_d HQ". iFrame. iPureIntro.
          split; [lia | split; [lia |]].
          destruct Hbv_cases as [[Hbv0 [Hba0 Hall0]] | Hbv_ok]; [left | right; exact Hbv_ok].
          refine (conj Hbv0 (conj Hba0 _)); intros u Hu Hel_u.
          destruct (Z.eq_dec u v) as [-> | Hu_ne]; [exact Hvv_nz_b | exact (Hall0 u ltac:(lia) Hel_u)].
      + (* `el != 0`: variable is eliminated *)
        iIntros (Hel_nz_b) "Hel_l". apply bool_decide_eq_false_1 in Hel_nz_b.
        assert (Hel_t : elim_of_core c v = true)
          by (destruct (elim_of_core c v) eqn:Hev; [reflexivity | exfalso; exact (Hel_nz_b (proj2 Hel_iff eq_refl))]).
        iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
        iIntros "Hv". iApply wp_block_nil.
        iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel_l"].
        iApply Kloop_elim_normal. iNext.
        unfold I_dec, inc_rawR, incCtrlR, kernel_rawR, coreR.
        iExists (v + 1), best_v, best_act. iFrame "Hmod_d HQ". iFrame. iPureIntro.
        split; [lia | split; [lia |]].
        destruct Hbv_cases as [[Hbv0 [Hba0 Hall0]] | Hbv_ok]; [left | right; exact Hbv_ok].
        refine (conj Hbv0 (conj Hba0 _)); intros u Hu Hel_u.
        destruct (Z.eq_dec u v) as [-> | Hu_ne]; [congruence | exact (Hall0 u ltac:(lia) Hel_u)].
    - (* Establish `I_dec` at `v = 1`, `best_v = 0`, `best_act = -1` *)
      unfold I_dec, inc_rawR, incCtrlR, kernel_rawR, coreR.
      iExists 1, 0, (-1). iFrame "Hmod HQ". iFrame. iPureIntro.
      split; [lia | split; [lia | left; refine (conj eq_refl (conj eq_refl _)); intros u Hu; lia]].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.3 Terminal Total-Assignment SAT Bridge for `solve()`              *)
  (* ------------------------------------------------------------------------ *)

  (** When all non-eliminated variables `1 .. N` are assigned
      (`kc_trail_sz + kc_eliminated_vars = N`), `find_falsified_clause()`
      returns `-1` (every active clause in `kd_db` has a literal with
      `0 <= assign_of_core c w`), and `check_assumptions_and_constraint()`
      returned `0`, any valuation `V_cur` agreeing with `(0 <=? assign_of_core c v)`
      on non-eliminated variables satisfies `F_irred_of idt.(id_kd)`, every
      assumption in `assump_list_of idt.(id_query)`, and `opt_constraint_of idt.(id_query)`
      — plugging directly into `active_sat_post_sound`! *)
  Lemma active_complete_nofals_sat_irred
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (V_cur : SatModel.valuation) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    (idt.(id_query).(iq_has_constraint) = true ->
     idt.(id_query).(iq_unsat_constraint) = false) ->
    let c  := idt.(id_kd).(kd_core) in
    let db := idt.(id_kd).(kd_db) in
    let N  := c.(kc_max_var) in
    c.(kc_trail_sz) + c.(kc_eliminated_vars) = N ->
    (forall cid : Z, 0 <= cid < db.(kdb_num_clauses) ->
       z_nth db.(l_cl_garb) cid 1 = 0 ->
       exists w : Z, In w (clause_of_db db cid) /\ 0 <= assign_of_core c w) ->
    (forall a : Z, In a (assump_list_of idt.(id_query)) -> assign_of_core c a = 1) ->
    (idt.(id_query).(iq_has_constraint) = true ->
     exists cl : Z,
       In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
       assign_of_core c cl = 1) ->
    (forall v : Z, 1 <= v <= N -> elim_of_core c v = false ->
       V_cur v = (0 <=? assign_of_core c v)) ->
    SatModel.sat_cnf V_cur (F_irred_of idt.(id_kd)) /\
    (forall a : Z, In a (assump_list_of idt.(id_query)) -> SatModel.eval_lit V_cur a = true) /\
    (match opt_constraint_of idt.(id_query) with
     | None     => True
     | Some C_t => SatModel.sat_clause V_cur C_t
     end).
  Proof.
    intros Hact Hpu Hnu Hcon_nu c db N Hsum Hnofals Hass1 Hcon1 HV_ag.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_db _ _ Hkinv) as Hdbwf; fold c db N in Hdbwf.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c N in Hqry.
    pose proof (cwf_all_assigned_total _ c Hcwf Hsum) as Hall_nz; fold N in Hall_nz.
    assert (Hev_ge0 : forall l : Z,
      CdclModel.valid_lit_n N l ->
      elim_of_core c (SatModel.lit_var l) = false ->
      0 <= assign_of_core c l ->
      SatModel.eval_lit V_cur l = true).
    { intros l Hvl Hel_l Hge0.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hvar_l.
      pose proof (Hall_nz (SatModel.lit_var l) Hvar_l Hel_l) as Hnz_v.
      destruct (cwf_vals_sym _ _ Hcwf l Hvl) as [Htri Hsym].
      unfold SatModel.eval_lit; rewrite (HV_ag _ Hvar_l Hel_l).
      unfold SatModel.lit_var in *; destruct Hvl as [Hlnz _].
      destruct (Z_lt_ge_dec 0 l) as [Hpos | Hneg].
      - replace (0 <? l) with true by lia; replace (Z.abs l) with l in * by lia.
        replace (0 <=? assign_of_core c l) with true by lia; reflexivity.
      - replace (0 <? l) with false by lia; replace (Z.abs l) with (-l) in * by lia.
        assert (Hal1 : assign_of_core c l = 1) by lia.
        rewrite Hsym Hal1 /=; reflexivity. }
    split; [|split].
    - (* `SatModel.sat_cnf V_cur (F_irred_of idt.(id_kd))` *)
      unfold F_irred_of, SatModel.sat_cnf; fold c db.
      apply List.Forall_app; split.
      + unfold level0_unit_clauses; apply List.Forall_forall; intros cl Hcl.
        apply in_map_iff in Hcl as [u [<- Hu]].
        unfold level0_trail_lits in Hu; apply filter_In in Hu as [Hu_tr _].
        unfold trail_list in Hu_tr; apply In_iff_lookup in Hu_tr as [idx Hidx].
        apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
        pose proof (cwf_tsz_bnd _ _ Hcwf).
        destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
          as [li [Hli [Hvli [Heli [Hali _]]]]].
        rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
        constructor 1; apply (Hev_ge0 u Hvli Heli); lia.
      + unfold active_irred_clauses, active_irred_cids.
        apply List.Forall_forall; intros cl Hcl.
        apply in_map_iff in Hcl as [cid [<- Hcid_f]].
        apply filter_In in Hcid_f as [Hcid_seq Hcid_b].
        apply in_map_iff in Hcid_seq as [i [<- Hi]]; apply in_seq in Hi.
        pose proof (dbwf_cnt_bnd _ _ _ Hdbwf).
        assert (Hcid_rng : 0 <= Z.of_nat i < db.(kdb_num_clauses)) by lia.
        unfold clause_irred_b, clause_active_b in Hcid_b.
        apply andb_true_iff in Hcid_b as [Hact_b _].
        apply andb_true_iff in Hact_b as [_ Hg_eq].
        apply Z.eqb_eq in Hg_eq.
        destruct (Hnofals (Z.of_nat i) Hcid_rng Hg_eq) as [w [Hw_in Hw_ge0]].
        destruct (dbwf_active _ _ _ Hdbwf (Z.of_nat i) Hcid_rng Hg_eq) as [_ [_ [_ Hcl_v]]].
        rewrite List.Forall_forall in Hcl_v.
        destruct (Hcl_v w Hw_in) as [Hvw Helw].
        unfold SatModel.sat_clause; apply List.Exists_exists; exists w.
        exact (conj Hw_in (Hev_ge0 w Hvw Helw Hw_ge0)).
    - (* All assumptions in `assump_list_of idt.(id_query)` evaluate to `true` *)
      intros a Ha.
      pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
      pose proof (proj1 (Hfa a Ha)) as Hva.
      destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hprot_el [Hprot_a _]]].
      rewrite List.Forall_forall in Hprot_a.
      pose proof (Hprot_el Hpu Hnu _ (CdclModel.valid_lit_n_var _ _ Hva) (Hprot_a a Ha)) as Hela.
      pose proof (Hass1 a Ha) as Ha1.
      exact (Hev_ge0 a Hva Hela ltac:(lia)).
    - (* Active constraint clause (if any) is satisfied *)
      unfold opt_constraint_of.
      case_eq (idt.(id_query).(iq_has_constraint)); [intros Hhc | intros _; exact Logic.I].
      pose proof (Hcon_nu Hhc) as Huc_f; rewrite Huc_f.
      destruct (Hcon1 Hhc) as [cl [Hcl_in Hcl1]].
      destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Hbad _] | [_ [_ Hct_v]]]; [congruence|].
      rewrite List.Forall_forall in Hct_v.
      pose proof (proj1 (Hct_v cl Hcl_in)) as Hv_cl.
      destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hprot_el [_ [Hprot_c _]]]].
      unfold opt_constraint_of in Hprot_c; rewrite Hhc (Hcon_nu Hhc) in Hprot_c.
      destruct Hprot_c as [_ Hfl_c]; rewrite List.Forall_forall in Hfl_c.
      pose proof (Hprot_el Hpu Hnu _ (CdclModel.valid_lit_n_var _ _ Hv_cl) (Hfl_c cl Hcl_in)) as Hel_cl.
      unfold SatModel.sat_clause; apply List.Exists_exists; exists cl.
      exact (conj Hcl_in (Hev_ge0 cl Hv_cl Hel_cl ltac:(lia))).
  Qed.

End IncCoreExtractMethodProofs.
