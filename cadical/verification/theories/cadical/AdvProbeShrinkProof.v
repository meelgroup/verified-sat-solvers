(*
 * Layer 3 Advanced Probing & Clause Shrinking Passes (`AdvProbeShrinkProof.v`)
 *
 * Total-correctness BRiCk `wp_method inc_tu` specifications (ZERO `Admitted`,
 * ZERO `Abort`, ZERO custom `Axiom`/`Parameter`, ZERO `iLöb`) for:
 *   1. `IncrementalKernel::backbone_round()`      (`wp_inc_backbone_round`)
 *   2. `IncrementalKernel::instantiate_round()`   (`wp_inc_instantiate_round`)
 *   3. `IncrementalKernel::shrink_learnt_len(int)` (`wp_inc_shrink_learnt_len_raw`,
 *                                                  `wp_inc_shrink_learnt_len`)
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
  CdclCoreProof InprocBaseProof InprocProof IncBrickTac IncArenaProof
  IncRestoreProof.

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

#[local] Ltac find_last_sep P :=
  lazymatch P with
  | (_ ** ?R)%I => find_last_sep R
  | ?R => R
  end.

#[local] Lemma lookup_some_In {A : Type} (l : list A) (k : nat) (x : A) :
  l !! k = Some x -> In x l.
Proof.
  revert k; induction l as [|a xs IH]; intros [|k] Hlk; simpl in *.
  - discriminate.
  - discriminate.
  - injection Hlk as ->; left; reflexivity.
  - right; exact (IH k Hlk).
Qed.

#[local] Lemma stdlib_NoDup_lookup {A : Type} (l : list A) (i j : nat) (x : A) :
  NoDup l -> l !! i = Some x -> l !! j = Some x -> i = j.
Proof.
  intros Hnd; revert i j; induction Hnd as [|a xs Hna Hnd IH]; intros [|i] [|j] Hi Hj; simpl in *.
  - reflexivity.
  - discriminate.
  - discriminate.
  - discriminate.
  - reflexivity.
  - injection Hi as ->; exfalso; exact (Hna (lookup_some_In xs j x Hj)).
  - injection Hj as ->; exfalso; exact (Hna (lookup_some_In xs i x Hi)).
  - f_equal; exact (IH i j Hi Hj).
Qed.

#[local] Lemma stdlib_NoDup_snoc {A : Type} (l : list A) (x : A) :
  NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros Hnd Hnin; induction Hnd as [|a xs Hna Hnd IH]; simpl.
  - constructor; [intros [] | constructor].
  - constructor.
    + intros Ha; apply in_app_or in Ha as [Ha | [<- | []]];
        [exact (Hna Ha) | exact (Hnin (or_introl eq_refl))].
    + exact (IH (fun Hx => Hnin (or_intror Hx))).
Qed.

(* ========================================================================== *)
(** ** 1. Raw Multi-Assumption Unit Propagation (`wp_m_propagate_raw`)        *)
(* ========================================================================== *)

Lemma db_swap_clause_lits_wf
    (N : Z) (elim_fn : SatModel.var -> bool) (db : DbData)
    (cid i1 i2 : Z) (pos' : list Z) :
  DbWF N elim_fn db ->
  0 <= cid < db.(kdb_num_clauses) ->
  z_nth db.(l_cl_garb) cid 1 = 0 ->
  let off := z_nth db.(l_cl_off) cid 0 in
  let len := z_nth db.(l_cl_len) cid 0 in
  0 <= i1 < len ->
  0 <= i2 < len ->
  Z.of_nat (length pos') = db.(kdb_clause_cap) ->
  List.Forall int_bound pos' ->
  let p1 := off + i1 in
  let p2 := off + i2 in
  let x1 := z_nth db.(l_db_lits) p1 0 in
  let x2 := z_nth db.(l_db_lits) p2 0 in
  let lits' := <[Z.to_nat p2 := x1]> (<[Z.to_nat p1 := x2]> db.(l_db_lits)) in
  let db' :=
    {| kdb_num_clauses := db.(kdb_num_clauses);
       kdb_clause_cap  := db.(kdb_clause_cap);
       kdb_num_lits    := db.(kdb_num_lits);
       kdb_lits_cap    := db.(kdb_lits_cap);
       p_cl_off  := db.(p_cl_off);  l_cl_off  := db.(l_cl_off);
       p_cl_len  := db.(p_cl_len);  l_cl_len  := db.(l_cl_len);
       p_cl_red  := db.(p_cl_red);  l_cl_red  := db.(l_cl_red);
       p_cl_garb := db.(p_cl_garb); l_cl_garb := db.(l_cl_garb);
       p_cl_glue := db.(p_cl_glue); l_cl_glue := db.(l_cl_glue);
       p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := pos';
       p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
       p_db_lits := db.(p_db_lits); l_db_lits := lits' |} in
  DbWF N elim_fn db' /\
  DbClausePerm db db'.
Proof.
  intros Hdb Hcid Hg0 off len Hi1 Hi2 Hlpos Hibpos p1 p2 x1 x2 lits' db'.
  destruct (dbwf_active _ _ _ Hdb cid Hcid Hg0) as [Hoff_ge [Hlen_b [Hend Hcl_v]]].
  fold off len in Hoff_ge, Hlen_b, Hend, Hcl_v.
  pose proof (dbwf_lcnt_bnd _ _ _ Hdb); pose proof (dbwf_len_lits _ _ _ Hdb) as Hllits.
  assert (Hib_x1 : int_bound x1)
    by (unfold x1; eapply Forall_z_nth; [exact (dbwf_ib_lits _ _ _ Hdb) | unfold p1; lia]).
  assert (Hib_x2 : int_bound x2)
    by (unfold x2; eapply Forall_z_nth; [exact (dbwf_ib_lits _ _ _ Hdb) | unfold p2; lia]).
  assert (Hlk_x1 : db.(l_db_lits) !! Z.to_nat p1 = Some x1) by (apply lookup_lt_z_nth; unfold p1; lia).
  assert (Hlk_x2 : db.(l_db_lits) !! Z.to_nat p2 = Some x2) by (apply lookup_lt_z_nth; unfold p2; lia).
  assert (Hx1_in : In x1 (clause_of_db db cid))
    by exact (lookup_in_z_slice db.(l_db_lits) off len i1 x1 Hoff_ge Hi1 Hlk_x1).
  assert (Hx2_in : In x2 (clause_of_db db cid))
    by exact (lookup_in_z_slice db.(l_db_lits) off len i2 x2 Hoff_ge Hi2 Hlk_x2).
  assert (Hll' : Z.of_nat (length lits') = db.(kdb_lits_cap))
    by (unfold lits'; rewrite !length_insert; exact Hllits).
  assert (Hibl' : List.Forall int_bound lits')
    by (unfold lits'; apply Forall_insert_Z; [apply Forall_insert_Z; [exact (dbwf_ib_lits _ _ _ Hdb) | exact Hib_x2] | exact Hib_x1]).
  assert (Hoth_eq : forall j : Z, 0 <= j < db.(kdb_num_clauses) -> j <> cid ->
    z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j).
  { intros j Hj Hne Hgj.
    destruct (dbwf_active _ _ _ Hdb j Hj Hgj) as [Hoj [Hlj [Hej _]]].
    assert (Hdisj : z_nth db.(l_cl_off) j 0 + z_nth db.(l_cl_len) j 0 <= off \/
                    off + len <= z_nth db.(l_cl_off) j 0).
    { destruct (Z_lt_ge_dec j cid) as [Hlt | Hge];
        [left; exact (dbwf_disjoint _ _ _ Hdb j cid (proj1 Hj) Hlt (proj2 Hcid) Hgj Hg0) |
         right; exact (dbwf_disjoint _ _ _ Hdb cid j (proj1 Hcid) ltac:(lia) (proj2 Hj) Hg0 Hgj)]. }
    unfold clause_of_db, z_slice, db'; simpl; apply list_eq; intros k.
    destruct (lt_dec k (Z.to_nat (z_nth db.(l_cl_len) j 0))) as [Hk | Hk];
      [|rewrite !lookup_take_ge; [reflexivity | lia..]].
    rewrite !lookup_take_lt; [|lia..]; rewrite !lookup_drop.
    replace (Z.to_nat (z_nth db.(l_cl_off) j 0) + k)%nat with
            (Z.to_nat (z_nth db.(l_cl_off) j 0 + Z.of_nat k)) by lia.
    unfold lits', p1, p2; rewrite !list_lookup_insert_ne; [reflexivity | lia..]. }
  assert (Hcid_iff : forall q : Z, In q (clause_of_db db cid) <-> In q (clause_of_db db' cid)).
  { intros q; unfold clause_of_db, db'; simpl; fold off len; split; intros Hq.
    - destruct (z_slice_in_lookup db.(l_db_lits) off len q Hoff_ge ltac:(lia) Hq) as [k [Hk Hlk_k]].
      destruct (Z.eq_dec k i1) as [-> | Hne1].
      + fold p1 in Hlk_k; rewrite Hlk_x1 in Hlk_k; injection Hlk_k as <-.
        apply (lookup_in_z_slice lits' off len i2 x1 Hoff_ge Hi2).
        unfold lits'; fold p2; apply list_lookup_insert_eq; rewrite length_insert; unfold p2; lia.
      + destruct (Z.eq_dec k i2) as [-> | Hne2].
        * fold p2 in Hlk_k; rewrite Hlk_x2 in Hlk_k; injection Hlk_k as <-.
          destruct (Z.eq_dec i1 i2) as [Heq12 | Hne12]; [congruence|].
          apply (lookup_in_z_slice lits' off len i1 x2 Hoff_ge Hi1).
          unfold lits'; fold p1 p2; rewrite list_lookup_insert_ne; [|unfold p1, p2; lia].
          apply list_lookup_insert_eq; unfold p1; lia.
        * apply (lookup_in_z_slice lits' off len k q Hoff_ge Hk).
          unfold lits', p1, p2; rewrite !list_lookup_insert_ne; [exact Hlk_k | lia..].
    - destruct (z_slice_in_lookup lits' off len q Hoff_ge ltac:(lia) Hq) as [k [Hk Hlk_k]].
      unfold lits' in Hlk_k.
      destruct (Z.eq_dec (off + k) p2) as [Heq2 | Hne2].
      + replace (Z.to_nat (off + k)) with (Z.to_nat p2) in Hlk_k by lia.
        rewrite list_lookup_insert_eq in Hlk_k; [injection Hlk_k as <-; exact Hx1_in | rewrite length_insert; unfold p2; lia].
      + rewrite list_lookup_insert_ne in Hlk_k; [|lia].
        destruct (Z.eq_dec (off + k) p1) as [Heq1 | Hne1].
        * replace (Z.to_nat (off + k)) with (Z.to_nat p1) in Hlk_k by lia.
          rewrite list_lookup_insert_eq in Hlk_k; [injection Hlk_k as <-; exact Hx2_in | unfold p1; lia].
        * rewrite list_lookup_insert_ne in Hlk_k; [|lia].
          exact (lookup_in_z_slice db.(l_db_lits) off len k q Hoff_ge Hk Hlk_k). }
  split.
  - constructor; simpl;
      try exact (dbwf_cnt_bnd _ _ _ Hdb);
      try exact (dbwf_ccap_bnd _ _ _ Hdb);
      try exact (dbwf_lcnt_bnd _ _ _ Hdb);
      try exact (dbwf_lcap_bnd _ _ _ Hdb);
      try exact (dbwf_len_off _ _ _ Hdb);
      try exact (dbwf_len_len _ _ _ Hdb);
      try exact (dbwf_len_red _ _ _ Hdb);
      try exact (dbwf_len_garb _ _ _ Hdb);
      try exact (dbwf_len_glue _ _ _ Hdb);
      try exact Hlpos;
      try exact (dbwf_len_rem _ _ _ Hdb);
      try exact Hll';
      try exact (dbwf_ib_off _ _ _ Hdb);
      try exact (dbwf_ib_len _ _ _ Hdb);
      try exact (dbwf_ib_red _ _ _ Hdb);
      try exact (dbwf_ib_garb _ _ _ Hdb);
      try exact (dbwf_ib_glue _ _ _ Hdb);
      try exact Hibpos;
      try exact (dbwf_ib_rem _ _ _ Hdb);
      try exact Hibl';
      try exact (dbwf_disjoint _ _ _ Hdb).
    intros j Hj Hgj; fold db'.
    destruct (Z.eq_dec j cid) as [-> | Hne].
    + refine (conj Hoff_ge (conj Hlen_b (conj Hend _))).
      apply List.Forall_forall; intros q Hq.
      rewrite List.Forall_forall in Hcl_v.
      exact (Hcl_v q (proj2 (Hcid_iff q) Hq)).
    + rewrite (Hoth_eq j Hj Hne Hgj).
      exact (dbwf_active _ _ _ Hdb j Hj Hgj).
  - unfold DbClausePerm; simpl; fold db'.
    refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _)))))))).
    intros j Hj Hgj.
    destruct (Z.eq_dec j cid) as [-> | Hne];
      [split; intros q Hq; [exact (proj1 (Hcid_iff q) Hq) | exact (proj2 (Hcid_iff q) Hq)]|].
    rewrite (Hoth_eq j Hj Hne Hgj); split; intros q Hq; exact Hq.
Qed.

Definition core_inc_prop (c : CoreData) : CoreData :=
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

Lemma core_inc_prop_wf (nc : Z) (c : CoreData) :
  CoreWF nc c ->
  c.(kc_propagated) < c.(kc_trail_sz) ->
  CoreWF nc (core_inc_prop c).
Proof.
  intros Hwf Hlt.
  pose proof (cwf_prop_bnd _ _ Hwf).
  destruct Hwf; constructor; simpl; try assumption; lia.
Qed.

Definition PropTrailExt (c0 : CoreData) (db0 : DbData) (c : CoreData) : Prop :=
  0 <= c0.(kc_trail_sz) /\
  c0.(kc_trail_sz) <= c.(kc_trail_sz) /\
  (forall idx : Z, 0 <= idx < c0.(kc_trail_sz) ->
     z_nth c.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0) /\
  (forall idx : Z, c0.(kc_trail_sz) <= idx < c.(kc_trail_sz) ->
     let lit := z_nth c.(l_trail) idx 0 in
     exists rcid : Z,
       0 <= rcid < db0.(kdb_num_clauses) /\
       z_nth db0.(l_cl_garb) rcid 1 = 0 /\
       In lit (clause_of_db db0 rcid) /\
       forall q : Z, In q (clause_of_db db0 rcid) -> q <> lit ->
         exists j : Z, 0 <= j < idx /\ z_nth c.(l_trail) j 0 = -q).

Lemma prop_trail_ext_refl (c0 : CoreData) (db0 : DbData) :
  0 <= c0.(kc_trail_sz) ->
  PropTrailExt c0 db0 c0.
Proof.
  intros Hge0; refine (conj Hge0 (conj ltac:(lia) (conj (fun _ _ => eq_refl) (fun idx Hidx => ltac:(lia))))).
Qed.

Lemma prop_trail_ext_inc_prop (c0 : CoreData) (db0 : DbData) (c : CoreData) :
  PropTrailExt c0 db0 c ->
  PropTrailExt c0 db0 (core_inc_prop c).
Proof.
  intros Hext; exact Hext.
Qed.

Lemma cwf_false_lit_neg_on_trail (nc : Z) (c : CoreData) (q : Z) :
  CoreWF nc c ->
  CdclModel.valid_lit_n c.(kc_max_var) q ->
  assign_of_core c q = -1 ->
  exists j : Z, 0 <= j < c.(kc_trail_sz) /\ z_nth c.(l_trail) j 0 = -q.
Proof.
  intros Hcwf Hvq Haq.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
  destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
  assert (Ha_var : assign_of_core c (SatModel.lit_var q) <> 0).
  { unfold SatModel.lit_var; destruct Hvq;
      destruct (Z_lt_ge_dec 0 q);
      [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
  destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_q Ha_var) as [_ [Hvt Hvar_tr]].
  destruct (cwf_trail_entries _ _ Hcwf _ Hvt) as [tj [Hlk_tj [Hvtj [_ [Ha_tj _]]]]].
  pose proof (z_nth_lookup c.(l_trail) _ 0 tj (proj1 Hvt) Hlk_tj) as Hz_tj.
  rewrite Hlk_tj in Hvar_tr; injection Hvar_tr as Htj_def.
  assert (Hvar_eq : SatModel.lit_var tj = SatModel.lit_var q)
    by (rewrite Htj_def; unfold SatModel.lit_var; destruct (Z.eqb (assign_of_core c (Z.abs q)) 1); lia).
  exists (vtrail_of_core c (SatModel.lit_var q)); split; [exact Hvt|].
  rewrite Hz_tj.
  destruct (InprocessingModel.lit_var_eq_cases tj q (proj1 Hvtj) (proj1 Hvq) Hvar_eq)
    as [-> | ->]; [lia | reflexivity].
Qed.

Lemma prop_trail_ext_assign
    (c0 c : CoreData) (db0 db_sw : DbData) (l0 cid : Z) :
  CoreWF db_sw.(kdb_num_clauses) c ->
  DbWF c.(kc_max_var) (elim_of_core c) db_sw ->
  DbClausePerm db0 db_sw ->
  PropTrailExt c0 db0 c ->
  0 <= cid < db_sw.(kdb_num_clauses) ->
  z_nth db_sw.(l_cl_garb) cid 1 = 0 ->
  CdclModel.valid_lit_n c.(kc_max_var) l0 ->
  elim_of_core c (SatModel.lit_var l0) = false ->
  assign_of_core c l0 = 0 ->
  In l0 (clause_of_db db_sw cid) ->
  (forall q : Z, In q (clause_of_db db_sw cid) -> q <> l0 -> assign_of_core c q = -1) ->
  PropTrailExt c0 db0 (core_assign_lit c l0 cid).
Proof.
  intros Hcwf Hdbwf Hperm [Hc0_ge [Htsz_ge [Hpref Hsteps]]] Hcid Hg0 Hvl0 Hel0 Ha0 Hl0_in Hoth.
  destruct Hperm as (Hnc_eq & _ & _ & _ & _ & _ & _ & Hgarb_eq & Hcl_iff).
  pose proof (cwf_unassigned_room _ _ _ Hcwf Hvl0 Hel0 Ha0) as Hroom.
  pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
  pose proof (cwf_vars_bnd _ _ Hcwf).
  set (tsz := c.(kc_trail_sz)) in *.
  assert (Hcid0 : 0 <= cid < db0.(kdb_num_clauses)) by lia.
  assert (Hg0_0 : z_nth db0.(l_cl_garb) cid 1 = 0) by congruence.
  destruct (Hcl_iff cid Hcid0 Hg0_0) as [Hincl01 Hincl10].
  destruct (dbwf_active _ _ _ Hdbwf cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  split; [exact Hc0_ge | split; [simpl; fold tsz; lia | split]].
  - intros idx Hidx; simpl; fold tsz.
    rewrite z_nth_insert_ne; [exact (Hpref idx Hidx) | lia..].
  - intros idx Hidx; cbv zeta; simpl in Hidx |- *; fold tsz in Hidx |- *.
    destruct (Z.eq_dec idx tsz) as [-> | Hne].
    + rewrite z_nth_insert_eq; [|lia].
      exists cid; refine (conj Hcid0 (conj Hg0_0 (conj (Hincl10 l0 Hl0_in) _))).
      intros q Hq0 Hq_ne.
      pose proof (Hincl01 q Hq0) as Hq_sw.
      pose proof (Hoth q Hq_sw Hq_ne) as Haq.
      rewrite List.Forall_forall in Hcl_v.
      destruct (cwf_false_lit_neg_on_trail _ c q Hcwf (proj1 (Hcl_v q Hq_sw)) Haq)
        as [j [Hj Hzj]].
      exists j; split; [exact Hj|].
      rewrite z_nth_insert_ne; [exact Hzj | lia..].
    + assert (Hidx_lt : c0.(kc_trail_sz) <= idx < tsz) by lia.
      rewrite z_nth_insert_ne; [|lia..].
      destruct (Hsteps idx Hidx_lt) as [rcid [Hr1 [Hr2 [Hr3 Hr4]]]].
      exists rcid; refine (conj Hr1 (conj Hr2 (conj Hr3 _))).
      intros q Hq Hq_ne.
      destruct (Hr4 q Hq Hq_ne) as [j [Hj Hzj]].
      exists j; split; [exact Hj|].
      rewrite z_nth_insert_ne; [exact Hzj | lia..].
Qed.

Lemma prop_trail_ext_conflict_unsat
    (F : SatModel.cnf) (V : SatModel.valuation)
    (c0 c' : CoreData) (db0 db' : DbData) (cf : Z) :
  SatModel.sat_cnf V F ->
  CoreWF db'.(kdb_num_clauses) c' ->
  DbWF c'.(kc_max_var) (elim_of_core c') db' ->
  DbClausePerm db0 db' ->
  PropTrailExt c0 db0 c' ->
  (forall cid : Z, 0 <= cid < db0.(kdb_num_clauses) ->
     z_nth db0.(l_cl_garb) cid 1 = 0 ->
     SatModel.entails F (clause_of_db db0 cid)) ->
  (forall idx : Z, 0 <= idx < c0.(kc_trail_sz) ->
     SatModel.eval_lit V (z_nth c0.(l_trail) idx 0) = true) ->
  0 <= cf < db'.(kdb_num_clauses) ->
  z_nth db'.(l_cl_garb) cf 1 = 0 ->
  List.Forall (fun l => assign_of_core c' l = -1) (clause_of_db db' cf) ->
  False.
Proof.
  intros HV Hcwf' Hdbwf' Hperm [_ [Htsz_ge [Hpref Hsteps]]] Hdb_ent Hbase Hcf Hg_cf Hall_f.
  destruct Hperm as (Hnc_eq & _ & _ & _ & _ & _ & _ & Hgarb_eq & Hcl_iff).
  assert (Hall_trail : forall n : nat,
    (n < Z.to_nat c'.(kc_trail_sz))%nat ->
    SatModel.eval_lit V (z_nth c'.(l_trail) (Z.of_nat n) 0) = true).
  { intros n0; induction n0 as [n IH] using lt_wf_ind; intros Hn.
    destruct (Z_lt_ge_dec (Z.of_nat n) c0.(kc_trail_sz)) as [Hlt0 | Hge0].
    - rewrite (Hpref (Z.of_nat n) ltac:(lia)); exact (Hbase (Z.of_nat n) ltac:(lia)).
    - destruct (Hsteps (Z.of_nat n) ltac:(lia)) as [rcid [Hr_rng [Hr_g [Hl_in Hoth]]]].
      pose proof (Hdb_ent rcid Hr_rng Hr_g V HV) as Hsat_r.
      unfold SatModel.sat_clause in Hsat_r; apply List.Exists_exists in Hsat_r as [q [Hq_in Hev_q]].
      destruct (Z.eq_dec q (z_nth c'.(l_trail) (Z.of_nat n) 0)) as [<- | Hq_ne]; [exact Hev_q|].
      exfalso.
      destruct (Hoth q Hq_in Hq_ne) as [j [Hj Hzj]].
      pose proof (IH (Z.to_nat j) ltac:(lia) ltac:(lia)) as Hev_j.
      rewrite Z2Nat.id in Hev_j; [|lia].
      rewrite Hzj in Hev_j.
      destruct (cwf_trail_entries _ _ Hcwf' j ltac:(lia)) as [tj [Hlk_tj [Hvtj _]]].
      pose proof (z_nth_lookup c'.(l_trail) j 0 tj (proj1 Hj) Hlk_tj) as Hztj.
      assert (Hq_nz : q <> 0) by (destruct Hvtj; lia).
      pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg_q.
      unfold SatModel.lit_neg in Hneg_q; rewrite Hev_j Hev_q in Hneg_q; discriminate. }
  assert (Hcf0 : 0 <= cf < db0.(kdb_num_clauses)) by lia.
  assert (Hg0 : z_nth db0.(l_cl_garb) cf 1 = 0) by congruence.
  pose proof (Hdb_ent cf Hcf0 Hg0 V HV) as Hsat_cf.
  unfold SatModel.sat_clause in Hsat_cf; apply List.Exists_exists in Hsat_cf as [q [Hq0 Hev_q]].
  pose proof (proj1 (Hcl_iff cf Hcf0 Hg0) q Hq0) as Hq'.
  destruct (dbwf_active _ _ _ Hdbwf' cf Hcf Hg_cf) as [_ [_ [_ Hcl_v']]].
  rewrite !List.Forall_forall in Hcl_v' Hall_f.
  destruct (Hcl_v' q Hq') as [Hvq _].
  destruct (cwf_false_lit_neg_on_trail _ c' q Hcwf' Hvq (Hall_f q Hq')) as [j [Hj Hzj]].
  pose proof (Hall_trail (Z.to_nat j) ltac:(lia)) as Hev_j.
  rewrite Z2Nat.id in Hev_j; [|lia].
  rewrite Hzj in Hev_j.
  pose proof (SatModel.eval_lit_neg V q (proj1 Hvq)) as Hneg_q.
  unfold SatModel.lit_neg in Hneg_q; rewrite Hev_j Hev_q in Hneg_q; discriminate.
Qed.

Lemma level0_trail_lits_assign_pos_level (nc : Z) (c : CoreData) (l0 rcid : Z) :
  CoreWF nc c ->
  0 < c.(kc_level) ->
  CdclModel.valid_lit_n c.(kc_max_var) l0 ->
  elim_of_core c (SatModel.lit_var l0) = false ->
  assign_of_core c l0 = 0 ->
  level0_trail_lits (core_assign_lit c l0 rcid) = level0_trail_lits c.
Proof.
  intros Hcwf Hlvl Hvl0 Hel0 Ha0.
  pose proof (cwf_unassigned_room _ _ _ Hcwf Hvl0 Hel0 Ha0) as Hroom.
  pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
  pose proof (cwf_len_vlevel _ _ Hcwf); pose proof (cwf_vars_bnd _ _ Hcwf);
  pose proof (CdclModel.valid_lit_n_var _ _ Hvl0).
  set (c' := core_assign_lit c l0 rcid).
  assert (Htr : trail_list c' = trail_list c ++ [l0]).
  { unfold trail_list, c', core_assign_lit; simpl.
    replace (Z.to_nat (c.(kc_trail_sz) + 1)) with (S (Z.to_nat c.(kc_trail_sz))) by lia.
    rewrite (take_S_lookup_Z _ (Z.to_nat c.(kc_trail_sz)) l0);
      [|apply list_lookup_insert_eq; lia].
    rewrite take_insert_ge; [reflexivity | lia]. }
  unfold level0_trail_lits; rewrite Htr filter_app.
  assert (Hv0 : Z.eqb (vlevel_of_core c' (SatModel.lit_var l0)) 0 = false).
  { unfold vlevel_of_core, c', core_assign_lit, SatModel.lit_var in *; simpl.
    replace ((1 <=? Z.abs l0) && (Z.abs l0 <=? kc_max_var c)) with true
      by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
    rewrite z_nth_insert_eq; [apply Z.eqb_neq; lia | lia]. }
  simpl; rewrite Hv0 app_nil_r.
  apply filter_ext_in; intros q Hq.
  unfold trail_list in Hq; apply In_iff_lookup in Hq as [idx Hidx].
  apply lookup_take_Some in Hidx as [Hlk_q Hidx_lt].
  destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
    as [tq [Hlk_tq [Hvtq [_ [Ha_tq _]]]]].
  rewrite Nat2Z.id Hlk_q in Hlk_tq; injection Hlk_tq as <-.
  assert (Hne_var : SatModel.lit_var q <> SatModel.lit_var l0).
  { intros Heq_v.
    destruct (InprocessingModel.lit_var_eq_cases q l0 (proj1 Hvtq) (proj1 Hvl0) Heq_v)
      as [-> | ->]; [congruence|].
    destruct (cwf_vals_sym _ _ Hcwf l0 Hvl0) as [_ Hsy]; lia. }
  pose proof (CdclModel.valid_lit_n_var _ _ Hvtq).
  unfold vlevel_of_core, c', core_assign_lit, SatModel.lit_var in *; simpl.
  destruct ((1 <=? Z.abs q) && (Z.abs q <=? kc_max_var c)); [|reflexivity].
  rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Section CoreRawPropagate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  Local Lemma wp_prop_scan_loop_raw (ρ : region) (bnd_nm : ident)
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

  Local Lemma wp_prop_rem_relink_raw (ρ : region) (ss : list Stmt) (K : Kpred)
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

  (** Raw `CdclKernel::propagate()` requiring ONLY `CoreWF`, `DbWF`, `WatchWF`
      (handles multi-literal level-1 assumptions in `instantiate_round`!): *)
  Theorem wp_m_propagate_raw (this : ptr)
      (c0 : CoreData) (db0 : DbData) (w0 : WatchData)
      (Q : ptr -> epred) :
    CoreWF db0.(kdb_num_clauses) c0 ->
    DbWF c0.(kc_max_var) (elim_of_core c0) db0 ->
    WatchWF c0.(kc_max_var) db0.(kdb_num_clauses) w0 ->
    this |-> structR kernel_cls 1$m **
    coreR  this 1 c0 **
    dbR    this 1 db0 **
    watchR this 1 w0 **
    (Forall (rp : ptr) (ret : Z) (c' : CoreData) (db' : DbData) (w' : WatchData),
       [| CoreWF db'.(kdb_num_clauses) c' /\
          DbWF c'.(kc_max_var) (elim_of_core c') db' /\
          WatchWF c'.(kc_max_var) db'.(kdb_num_clauses) w' /\
          c'.(kc_max_var)         = c0.(kc_max_var) /\
          c'.(kc_unsat)           = c0.(kc_unsat) /\
          c'.(kc_level)           = c0.(kc_level) /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          (0 < c0.(kc_level) -> level0_trail_lits c' = level0_trail_lits c0) /\
          DbClausePerm db0 db' /\
          PropTrailExt c0 db0 c' /\
          ((ret = -1 /\ c'.(kc_propagated) = c'.(kc_trail_sz)) \/
           (0 <= ret /\ ret < db'.(kdb_num_clauses) /\
            z_nth db'.(l_cl_garb) ret 1 = 0 /\
            List.Forall (fun l => assign_of_core c' l = -1)
                        (clause_of_db db' ret))) |] -*
       this |-> structR kernel_cls 1$m -*
       coreR  this 1 c' -*
       dbR    this 1 db' -*
       watchR this 1 w' -*
       rp |-> primR Tint 1$m (Vint ret) -*
       Q rp)
    |-- wp_method tu m_propagate [this] Q.
  Proof.
    intros Hcwf0 Hdb0 Hwwf0.
    set (N  := c0.(kc_max_var)) in *.
    set (NC := db0.(kdb_num_clauses)) in *.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_prop_bnd _ _ Hcwf0) as Hp0_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf0) as Htsz0_b; fold N in Htsz0_b.
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_pr := Qp) end.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    iIntros "(_ & Hst & Hcore0 & Hdb0 & Hwatch0 & HQ)".
    iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |].
    iIntros (m1_p) "Hm1".
    set (I_out := fun (rem_out : nat) =>
      (Exists (c : CoreData) (db : DbData) (w : WatchData),
         [| CoreWF NC c /\
            DbWF N (elim_of_core c) db /\
            WatchWF N NC w /\
            c.(kc_max_var)         = N /\
            c.(kc_unsat)           = c0.(kc_unsat) /\
            c.(kc_level)           = c0.(kc_level) /\
            c.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
            (forall v : Z, elim_of_core c v = elim_of_core c0 v) /\
            (0 < c0.(kc_level) -> level0_trail_lits c = level0_trail_lits c0) /\
            DbClausePerm db0 db /\
            PropTrailExt c0 db0 c /\
            N - c.(kc_propagated) <= Z.of_nat rem_out |] **
         m1_p |-> primR Tint 1$m (Vint (-1)) **
         this |-> structR kernel_cls 1$m **
         coreR this 1 c ** dbR this 1 db ** watchR this 1 w ** PostQ_pr)%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_out (Z.to_nat (N - c0.(kc_propagated)))
              with "[Hm1 Hst Hcore0 Hdb0 Hwatch0 HQ]").
    - unfold I_out, PostQ_pr.
      iDestruct 1 as (c db w (Hcwf & Hdbwf & Hwwf & Hmv & Hku & Hlv & Helim & Hel_eq & Hl0_eq & Hdbp & Hext & Hrem0))
        "(Hm1 & Hst & Hcore & Hdb & Hwatch & HQ)".
      pose proof (cwf_prop_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf).
      assert (Heq_pt : c.(kc_propagated) = c.(kc_trail_sz)) by lia.
      assert (Hnc_db : db.(kdb_num_clauses) = NC) by exact (proj1 Hdbp).
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & Hc_rest)".
      iStep (wp_cmp_fields tu _ Blt kernel_cls "propagated"%pstring "trail_sz"%pstring
                this 1 1 1 c.(kc_propagated) c.(kc_trail_sz) false)
        with "Hp Hst Hts";
        [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft Hft) "(Hp & Hst & Hts)". iSplitR; [done|].
      iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
      iIntros (rp) "Hrp".
      iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp (-1) c db w with "[%] Hst [Hm Hu Hl Hts Hp Hc_rest] Hdb Hwatch Hrp").
      + rewrite Hnc_db Hmv; refine (conj Hcwf (conj Hdbwf (conj Hwwf (conj eq_refl (conj Hku
                 (conj Hlv (conj Helim (conj Hel_eq (conj Hl0_eq (conj Hdbp (conj Hext
                 (or_introl (conj eq_refl Heq_pt))))))))))))).
      + unfold coreR; iFrame.
    - intros rem_out'. unfold I_out.
      iDestruct 1 as (c1 db1 w1 (Hcwf1 & Hdbwf1 & Hwwf1 & Hmv1 & Hku1 & Hlv1 & Helim1 & Hel_eq1 & Hl0_eq1 & Hdbp1 & Hext1 & Hrem1))
        "(Hm1 & Hst & Hcore1 & Hdb1 & Hwatch1 & HQ)".
      pose proof (cwf_prop_bnd _ _ Hcwf1); pose proof (cwf_tsz_bnd _ _ Hcwf1).
      set (p_idx := c1.(kc_propagated)) in *.
      set (tsz1  := c1.(kc_trail_sz)) in *.
      iEval (unfold coreR) in "Hcore1".
      iDestruct "Hcore1" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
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
        assert (Ha_flit1 : assign_of_core c1 flit = -1).
        { destruct (cwf_vals_sym _ _ Hcwf1 tlit ltac:(rewrite Hmv1; exact Hvtlit)) as [_ Hsy]; unfold flit; lia. }
        set (false_s := CdclModel.model_lit_index flit).
        pose proof (CdclModel.model_lit_index_bounds N flit Hvflit) as Hfs_b; fold false_s in Hfs_b.
        pose proof (cwf_len_trail _ _ Hcwf1) as Hltr1.
        pose proof (wwf_len_head _ _ _ Hwwf1) as Hlwh1.
        pose proof (wwf_cnt_bnd _ _ _ Hwwf1); pose proof (wwf_cap_bnd _ _ _ Hwwf1).
        pose proof (wwf_head_rng _ _ _ Hwwf1 false_s Hfs_b) as Hwid0_b.
        set (wid0 := z_nth w1.(l_whead) false_s (-1)) in *.
        set (NW   := w1.(kw_num_watches)) in *.
        assert (Hlk_wh0 : w1.(l_whead) !! Z.to_nat false_s = Some wid0) by (apply lookup_lt_z_nth; lia).
        pose proof (core_inc_prop_wf NC c1 Hcwf1 Hlt_pt) as Hcwf_inc.
        pose proof (watch_set_head_wf N NC w1 false_s (-1) HN_b Hwwf1 Hfs_b ltac:(lia)) as Hwwf_clr.
        unfold watchR, int_arrR.
        iDestruct "Hwatch1" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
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
            (Exists (c_w : CoreData) (db_w : DbData) (w_w : WatchData) (wid guard : Z),
               [| CoreWF NC c_w /\
                  DbWF N (elim_of_core c_w) db_w /\
                  WatchWF N NC w_w /\
                  c_w.(kc_max_var)         = N /\
                  c_w.(kc_unsat)           = c0.(kc_unsat) /\
                  c_w.(kc_level)           = c0.(kc_level) /\
                  c_w.(kc_propagated)      = p_idx + 1 /\
                  c_w.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                  (forall v : Z, elim_of_core c_w v = elim_of_core c0 v) /\
                  (0 < c0.(kc_level) -> level0_trail_lits c_w = level0_trail_lits c0) /\
                  assign_of_core c_w flit  = -1 /\
                  w_w.(kw_num_watches)     = NW /\
                  DbClausePerm db0 db_w /\
                  PropTrailExt c0 db0 c_w /\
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
               this   |-> structR kernel_cls 1$m **
               coreR this 1 c_w ** dbR this 1 db_w ** watchR this 1 w_w ** PostQ_pr)%I).
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_w (S (Z.to_nat NW))
                    with "[Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hdb1 Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn HQ]").
          -- unfold I_w.
             iDestruct 1 as (c_w db_w w_w wid guard (Hcwf_w & Hdb_w & Hw_w & Hkm & Hku & Hkl & Hkp & Hke & Hkel & Hkl0 & _ & _ & Hkdbp & Hkext & Hwid_b & _ & Hw0 & _))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hdb & Hwatch & HQ)".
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
             unfold I_out; iExists c_w, db_w, w_w; iFrame; iPureIntro.
             refine (conj Hcwf_w (conj Hdb_w (conj Hw_w (conj Hkm (conj Hku (conj Hkl
                      (conj Hke (conj Hkel (conj Hkl0 (conj Hkdbp (conj Hkext _))))))))))); lia.
          -- intros rem_w'. unfold I_w.
             iDestruct 1 as (c_cur db_cur w_cur wid guard (Hcwf_w & Hdbwf_w & Hwwf_w & Hkm & Hku & Hkl & Hkp & Hke & Hkel & Hkl0 & Ha_fl & Hnw_eq & Hkdbp & Hkext & Hwid_b & Hgd_b & _ & Hwstep))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hdb & Hwatch & HQ)".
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
                   unfold I_w. iExists c_cur, db_cur, w_cur, (-1), guard. iFrame. iPureIntro.
                   refine (conj Hcwf_w (conj Hdbwf_w (conj Hwwf_w (conj Hkm (conj Hku (conj Hkl (conj Hkp
                            (conj Hke (conj Hkel (conj Hkl0 (conj Ha_fl (conj Hnw_eq (conj Hkdbp (conj Hkext _)))))))))))))); lia.
                ** apply bool_decide_eq_false_1 in Hgd_le.
                   assert (Hnc_cur : db_cur.(kdb_num_clauses) = NC) by exact (proj1 Hkdbp).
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
                   unfold dbR, watchR, int_arrR.
                   iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                   iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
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
                       unfold I_w, dbR, watchR, int_arrR.
                       iExists c_cur, db_cur, w_cur, nwid, (guard - 1). iFrame. iPureIntro.
                       refine (conj Hcwf_w (conj Hdbwf_w (conj Hwwf_w (conj Hkm (conj Hku (conj Hkl (conj Hkp
                                (conj Hke (conj Hkel (conj Hkl0 (conj Ha_fl (conj Hnw_eq (conj Hkdbp (conj Hkext _)))))))))))))); lia.
                   --- apply bool_decide_eq_false_1 in Hgb_nz.
                       assert (Hg0 : z_nth db_cur.(l_cl_garb) cid 1 = 0) by (unfold garb in Hgb_nz; lia).
                       set (bval := assign_of_core c_cur blit).
                       pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w blit ltac:(rewrite Hkm; exact Hv_blit))) as Hbval_tri; fold bval in Hbval_tri.
                       iStep (wp_decl_mcall1_local _ "bval"%pstring "blit"%pstring fn_val m_val _ _
                                 this bl_p 1 1 blit bval (coreR this 1 c_cur) (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
                         with "Hst Hblit Hcore";
                         [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                       +++ intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                           iApply (wp_m_val this p1 1 1 1 NC blit c_cur with "[$Hst $Hcore $Hp1 HQm]");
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
                               pose proof (watch_relink_keep_blit_wf N NC w_cur wid false_s cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hch_b) as Hwwf_b2.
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
                               unfold I_w, dbR, watchR, int_arrR; simpl.
                               iExists c_cur, db_cur, (watch_relink_keep_blit w_cur wid false_s cur_h), nwid, (guard - 1).
                               iFrame. iPureIntro; simpl.
                               refine (conj Hcwf_w (conj Hdbwf_w (conj Hwwf_b2 (conj Hkm (conj Hku (conj Hkl (conj Hkp
                                        (conj Hke (conj Hkel (conj Hkl0 (conj Ha_fl (conj Hnw_eq (conj Hkdbp (conj Hkext _)))))))))))))); lia.
                           *** destruct (dbwf_active _ _ _ Hdbwf_w cid ltac:(lia) Hg0) as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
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
                               set (l0 := if do_sw then l1_init else l0_init).
                               set (l1 := if do_sw then flit else l1_init).
                               assert (Hsw_ok :
                                 DbWF N (elim_of_core c_cur) db_sw /\
                                 DbClausePerm db0 db_sw /\
                                 z_nth lits_sw off 0 = l0 /\ z_nth lits_sw off1 0 = l1 /\
                                 CdclModel.valid_lit_n N l0 /\ CdclModel.valid_lit_n N l1).
                               { unfold db_sw, lits_sw, l0, l1, do_sw.
                                 destruct (bool_decide (l0_init = flit)) eqn:Hsw_b.
                                 - apply bool_decide_eq_true_1 in Hsw_b.
                                   destruct (db_swap_clause_lits_wf N (elim_of_core c_cur) db_cur cid 0 1
                                               db_cur.(l_cl_pos) Hdbwf_w ltac:(lia) Hg0
                                               ltac:(unfold len in *; lia) ltac:(unfold len in *; lia)
                                               (dbwf_len_pos _ _ _ Hdbwf_w) (dbwf_ib_pos _ _ _ Hdbwf_w))
                                     as [Hdb_s Hdbp_s].
                                   cbv zeta in Hdb_s, Hdbp_s; fold off in Hdb_s, Hdbp_s.
                                   replace (off + 0) with off in Hdb_s, Hdbp_s by lia.
                                   fold off1 l0_init l1_init in Hdb_s, Hdbp_s.
                                   split; [exact Hdb_s | split; [exact (DbClausePerm_trans _ _ _ Hkdbp Hdbp_s) |]].
                                   split; [rewrite z_nth_insert_ne; [apply z_nth_insert_eq; lia | unfold off1; lia..] |].
                                   split; [rewrite z_nth_insert_eq; [congruence | rewrite ?length_insert; unfold off1; lia] | refine (conj Hvl1_i Hvflit)].
                                 - destruct db_cur; simpl in *.
                                   refine (conj Hdbwf_w (conj Hkdbp (conj eq_refl (conj eq_refl (conj Hvl0_i Hvl1_i))))). }
                               destruct Hsw_ok as (Hdbwf_sw & Hdbp_sw & Hsw_l0 & Hsw_l1 & Hvl0 & Hvl1).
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
                                 coreR this 1 c_cur ** dbR this 1 db_sw ** watchR this 1 w_cur ** PostQ_pr
                                 |-- wp_block tu ρ_sw0 ss_sw0 K_sw0).
                               { unfold ss_sw0; clear ss_sw0.
                                 iIntros "(Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hdb & Hwatch & HQ)".
                                 pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw) as Hlcnt_sw; pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hllits_sw; change (l_db_lits db_sw) with lits_sw in Hllits_sw.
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
                                   pose proof (watch_relink_keep_blit_wf N NC w_cur wid false_s cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hch_b) as Hwwf_b3.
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
                                   unfold I_w, watchR, int_arrR; simpl.
                                   iExists c_cur, db_sw, (watch_relink_keep_blit w_cur wid false_s cur_h), nwid, (guard - 1).
                                   iFrame. iPureIntro; simpl.
                                   refine (conj Hcwf_w (conj Hdbwf_sw (conj Hwwf_b3 (conj Hkm (conj Hku (conj Hkl (conj Hkp
                                            (conj Hke (conj Hkel (conj Hkl0 (conj Ha_fl (conj Hnw_eq (conj Hdbp_sw (conj Hkext _)))))))))))))); lia.
                                 - apply bool_decide_eq_false_1 in Hl1_ne.
                                   assert (Hl1_eq : l1 = flit) by lia.
                                   set (v0 := assign_of_core c_cur l0).
                                   pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w l0 ltac:(rewrite Hkm; exact Hvl0))) as Hv0_tri; fold v0 in Hv0_tri.
                                   iStep (wp_decl_mcall1_local _ "v0"%pstring "l0"%pstring fn_val m_val _ _
                                             this l0_p 1 1 l0 v0 (coreR this 1 c_cur) (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
                                     with "Hst Hl0 Hcore";
                                     [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                   + intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                     iApply (wp_m_val this p1 1 1 1 NC l0 c_cur with "[$Hst $Hcore $Hp1 HQm]");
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
                                       pose proof (watch_relink_wf N NC w_cur wid false_s l0 cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b4.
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
                                       unfold I_w, watchR, int_arrR; simpl.
                                       iExists c_cur, db_sw, (watch_relink w_cur wid false_s l0 cur_h), nwid, (guard - 1).
                                       iFrame. iPureIntro; simpl.
                                       refine (conj Hcwf_w (conj Hdbwf_sw (conj Hwwf_b4 (conj Hkm (conj Hku (conj Hkl (conj Hkp
                                                (conj Hke (conj Hkel (conj Hkl0 (conj Ha_fl (conj Hnw_eq (conj Hdbp_sw (conj Hkext _)))))))))))))); lia.
                                     * apply bool_decide_eq_false_1 in Hv0_gt.
                                       destruct (dbwf_active _ _ _ Hdbwf_sw cid ltac:(unfold db_sw; simpl; lia) Hg0) as [Hoff_sw [Hlen_sw [Hend_sw Hcl_v_sw]]].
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
                                         coreR this 1 c_cur ** dbR this 1 db_sw ** watchR this 1 w_cur ** PostQ_pr
                                         |-- wp_block tu ρ_sp2 ss_sp2 K_sp2).
                                       { unfold ss_sp2; clear ss_sp2.
                                         iIntros "(Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hdb & Hwatch & HQ)".
                                         iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |].
                                         iIntros (fk_p) "Hfk".
                                         iStep (CdclCoreProof.wp_decl_int_var _ "k"%pstring "start_pos"%pstring _ _ sp_p 1 sp2) with "Hsp";
                                           [discriminate | reflexivity |].
                                         iIntros (k_p) "Hsp Hk".
                                         iApply (wp_prop_scan_loop_raw _ "len"%pstring _ _ this k_p fk_p off_p len_p
                                                   N NC off len sp2 len (elim_of_core c_cur) c_cur db_sw
                                                   with "[$Hk $Hfk $Hoff $Hlen $Hst $Hcore $Hdb Hsp Hv0 Hl1 Hl0 Hoff1 Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hwatch HQ]");
                                           [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                            discriminate | discriminate | discriminate | discriminate | discriminate |
                                            exact Hcwf_w | exact Hkm | exact Hdbwf_sw | exact Hnc_cur |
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
                                           coreR this 1 c_cur ** dbR this 1 db_sw ** watchR this 1 w_cur ** PostQ_pr
                                           |-- wp_block tu ρ_fk0 ss_fk0 K_fk0).
                                         { unfold ss_fk0; clear ss_fk0.
                                           intros fk k_fin Hib_kf Hfk_cases.
                                           iIntros "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hdb & Hwatch & HQ)".
                                           assert (Hib_fk : int_bound fk)
                                             by (destruct Hfk_cases as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                           iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (fk >= 2))
                                                     (fk_p |-> primR Tint 1$m (Vint fk))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fk | exact int_bound_2 | reflexivity] |].
                                           iSplit; iIntros (Hfk_ge2) "Hfk".
                                           - apply bool_decide_eq_true_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> _] | Hfk_rng]; [lia|].
                                             set (fp := off + fk); set (nwlit := z_nth lits_sw fp 0).
                                             assert (Hlk_fp : lits_sw !! Z.to_nat fp = Some nwlit)
                                               by (apply lookup_lt_z_nth; unfold fp; lia).
                                             assert (Hlk_o1 : lits_sw !! Z.to_nat off1 = Some flit)
                                               by (rewrite -Hl1_eq -Hsw_l1; apply lookup_lt_z_nth; unfold off1; lia).
                                             assert (Hv_nwlit : CdclModel.valid_lit_n N nwlit)
                                               by (rewrite List.Forall_forall in Hcl_v_sw; exact (proj1 (Hcl_v_sw nwlit (lookup_in_z_slice lits_sw off len fk nwlit Hoff_sw ltac:(lia) Hlk_fp)))).
                                             set (new_s := CdclModel.model_lit_index nwlit).
                                             pose proof (CdclModel.model_lit_index_bounds N nwlit Hv_nwlit) as Hns_b; fold new_s in Hns_b.
                                             set (new_h := z_nth w_cur.(l_whead) new_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w new_s Hns_b) as Hnh_b; fold new_h in Hnh_b.
                                             assert (Hlk_nh : w_cur.(l_whead) !! Z.to_nat new_s = Some new_h) by (apply lookup_lt_z_nth; lia).
                                             set (pos_b5 := <[Z.to_nat cid := fk]> db_sw.(l_cl_pos)).
                                             set (w_b5 := watch_relink w_cur wid new_s l0 new_h).
                                             pose proof (watch_relink_wf N NC w_cur wid new_s l0 new_h HN_b Hwwf_w ltac:(lia) Hns_b Hvl0 Hnh_b) as Hwwf_b5.
                                             assert (Hlpos_b5 : Z.of_nat (length pos_b5) = db_sw.(kdb_clause_cap))
                                               by (unfold pos_b5; rewrite length_insert; exact (dbwf_len_pos _ _ _ Hdbwf_sw)).
                                             assert (Hibpos_b5 : List.Forall int_bound pos_b5)
                                               by (unfold pos_b5; apply Forall_insert_Z; [exact (dbwf_ib_pos _ _ _ Hdbwf_sw) | exact Hib_fk]).
                                             destruct (db_swap_clause_lits_wf N (elim_of_core c_cur) db_sw cid 1 fk pos_b5
                                                         Hdbwf_sw ltac:(unfold db_sw; simpl; lia) Hg0
                                                         ltac:(unfold len, db_sw in *; simpl in *; lia)
                                                         ltac:(unfold len, db_sw in *; simpl in *; lia)
                                                         Hlpos_b5 Hibpos_b5)
                                               as [Hdb_b5 Hdbp_b5].
                                             cbv zeta in Hdb_b5, Hdbp_b5.
                                             change (z_nth (l_cl_off db_sw) cid 0) with off in Hdb_b5, Hdbp_b5.
                                             change (l_db_lits db_sw) with lits_sw in Hdb_b5, Hdbp_b5.
                                             fold off1 fp nwlit in Hdb_b5, Hdbp_b5.
                                             rewrite !Hsw_l1 !Hl1_eq in Hdb_b5 Hdbp_b5.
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
                                               unfold I_w, dbR, watchR, int_arrR; simpl.
                                               iExists c_cur, _, w_b5, nwid, (guard - 1).
                                               iSplitR.
                                               * iPureIntro; simpl.
                                                 refine (conj Hcwf_w (conj Hdb_b5 (conj Hwwf_b5 (conj Hkm (conj Hku (conj Hkl (conj Hkp
                                                          (conj Hke (conj Hkel (conj Hkl0 (conj Ha_fl (conj Hnw_eq
                                                          (conj (DbClausePerm_trans _ _ _ Hdbp_sw Hdbp_b5) (conj Hkext _)))))))))))))); lia.
                                               * unfold pos_b5, w_b5, db_sw, watch_relink; simpl; iFrame.
                                           - apply bool_decide_eq_false_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> Hall_ge2] | Hbad]; [|lia].
                                             set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                             assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                             set (w_b6 := watch_relink w_cur wid false_s l0 cur_h).
                                             pose proof (watch_relink_wf N NC w_cur wid false_s l0 cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b6.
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
                                               iStep (CdclCoreProof.wp_decl_int_var _ "rem"%pstring "next_wid"%pstring _ _ nw_p 1 nwid) with "Hnwid";
                                                 [discriminate | reflexivity |].
                                               iIntros (rem_p) "Hnwid Hrem".
                                               iStep (wp_decl_int_field tu _ "g2"%pstring kernel_cls "num_watches"%pstring _ _ this 1 1 w_cur.(kw_num_watches))
                                                 with "Hnw Hst"; [reflexivity|].
                                               iIntros (g2_p) "Hnw Hst Hg2".
                                               iApply (wp_prop_rem_relink_raw _ _ _ this rem_p g2_p fs_p N NC false_s nwid w_b6
                                                         with "[$Hrem $Hg2 $Hfs $Hst Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hcid Hch Hk Hfk Hsp Hv0 Hl1 Hl0 Hoff1 Hlen Hoff Hbval Hgarb Hblit Hnwid Hgd Hwid Hfl Htl Hpidx Hm1 Hcore Hdb HQ]");
                                                 [reflexivity | reflexivity | reflexivity | reflexivity | exact HN_b | exact Hfs_b | exact Hwwf_b6 | unfold w_b6, watch_relink; simpl; lia |].
                                               iSplitL "Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn";
                                                 [unfold watchR, w_b6, int_arrR; simpl; iFrame|].
                                               iIntros (w_r rem_f g2_f Hwwf_r) "Hrem Hg2 Hfs Hst Hwatch".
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
                                               unfold PostQ_pr.
                                               iApply ("HQ" $! rp cid c_cur db_sw w_r with "[%] Hst Hcore Hdb Hwatch Hrp").
                                               assert (Hnc_sw : db_sw.(kdb_num_clauses) = NC) by exact Hnc_cur.
                                               rewrite Hnc_sw Hkm.
                                               refine (conj Hcwf_w (conj Hdbwf_sw (conj Hwwf_r (conj eq_refl (conj Hku
                                                        (conj Hkl (conj Hke (conj Hkel (conj Hkl0 (conj Hdbp_sw (conj Hkext _))))))))))).
                                               right; refine (conj (proj1 Hcid_rng) (conj (proj2 Hcid_rng) (conj Hg0 Hall_cid_false))).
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
                                               assert (Hel_l0 : elim_of_core c_cur (SatModel.lit_var l0) = false)
                                                 by (rewrite List.Forall_forall in Hcl_v_sw; exact (proj2 (Hcl_v_sw l0 Hl0_in_sw))).
                                               pose proof (core_assign_lit_wf NC c_cur l0 cid Hcwf_w
                                                             ltac:(rewrite Hkm; exact Hvl0) Hel_l0 Hv0_0 (or_intror Hcid_rng)) as Hcwf_up.
                                               pose proof (prop_trail_ext_assign c0 c_cur db0 db_sw l0 cid
                                                             ltac:(rewrite Hnc_cur; exact Hcwf_w)
                                                             ltac:(rewrite Hkm; exact Hdbwf_sw) Hdbp_sw Hkext
                                                             ltac:(rewrite Hnc_cur; exact Hcid_rng) Hg0
                                                             ltac:(rewrite Hkm; exact Hvl0) Hel_l0 Hv0_0 Hl0_in_sw Hothers_m1) as Hext_up.
                                               assert (Ha_fl_up : assign_of_core (core_assign_lit c_cur l0 cid) flit = -1).
                                               { assert (Hne_fl : SatModel.lit_var flit <> SatModel.lit_var l0).
                                                 { intros Heqv; destruct (InprocessingModel.lit_var_eq_cases flit l0 (proj1 Hvflit) (proj1 Hvl0) Heqv)
                                                     as [Heql | Heql];
                                                     [congruence | destruct (cwf_vals_sym _ _ Hcwf_w l0 ltac:(rewrite Hkm; exact Hvl0)) as [_ Hsy]; rewrite Heql in Ha_fl; lia]. }
                                                 unfold assign_of_core, core_assign_lit; simpl.
                                                 destruct Hvflit as [Hfl_nz Hfl_b];
                                                   replace (flit =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hfl_nz);
                                                   replace (Z.abs flit <=? kc_max_var c_cur) with true by lia.
                                                 pose proof (cwf_len_vals _ _ Hcwf_w).
                                                 pose proof (CdclModel.model_lit_index_bounds N flit (conj Hfl_nz Hfl_b)).
                                                 pose proof (CdclModel.model_lit_index_bounds N l0 Hvl0).
                                                 pose proof (CdclModel.model_lit_index_bounds N (-l0) (CdclModel.valid_lit_n_neg N l0 Hvl0)).
                                                 assert (Hs_neg : CdclModel.model_lit_index flit <> CdclModel.model_lit_index (-l0)).
                                                 { intros Heqi; pose proof (CdclModel.model_lit_index_inj flit (-l0) Hfl_nz (proj1 (CdclModel.valid_lit_n_neg N l0 Hvl0)) Heqi) as Heqf;
                                                   rewrite Heqf in Hne_fl; unfold SatModel.lit_var in Hne_fl; lia. }
                                                 assert (Hs_pos : CdclModel.model_lit_index flit <> CdclModel.model_lit_index l0).
                                                 { intros Heqi; pose proof (CdclModel.model_lit_index_inj flit l0 Hfl_nz (proj1 Hvl0) Heqi) as Heqf;
                                                   rewrite Heqf in Hne_fl; exact (Hne_fl eq_refl). }
                                                 rewrite z_nth_insert_ne; [|lia..].
                                                 rewrite z_nth_insert_ne; [|lia..].
                                                 unfold assign_of_core in Ha_fl;
                                                   replace (flit =? 0) with false in Ha_fl by (symmetry; apply Z.eqb_neq; exact Hfl_nz);
                                                   replace (Z.abs flit <=? kc_max_var c_cur) with true in Ha_fl by lia; exact Ha_fl. }
                                               iStep (wp_expr_mcall2_locals _ "l0"%pstring "cid"%pstring fn_assign_lit m_assign_lit _ _
                                                         this l0_p cid_p 1 1 1 l0 cid
                                                         (coreR this 1 c_cur)
                                                         (this |-> structR kernel_cls 1$m ** coreR this 1 (core_assign_lit c_cur l0 cid)))
                                                 with "Hst Hl0 Hcid Hcore";
                                                 [reflexivity | reflexivity | reflexivity | exact m_assign_lit_in_tu | reflexivity | done | |].
                                               * intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
                                                 iApply (wp_m_assign_lit_cwf this pa1 pa2 1 1 1 NC c_cur l0 cid with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
                                                   [exact Hcwf_w | lia | rewrite Hkm; exact Hvl0 | exact Hel_l0 | exact Hv0_0 | right; exact Hcid_rng |].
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
                                                 unfold I_w, watchR, w_b6, watch_relink, int_arrR; simpl.
                                                 iExists (core_assign_lit c_cur l0 cid), db_sw, w_b6, nwid, (guard - 1).
                                                 iFrame. iPureIntro; simpl.
                                                 refine (conj Hcwf_up (conj Hdbwf_sw (conj Hwwf_b6 (conj Hkm (conj Hku (conj Hkl (conj Hkp
                                                          (conj Hke (conj Hkel (conj _ (conj Ha_fl_up (conj Hnw_eq (conj Hdbp_sw (conj Hext_up _)))))))))))))); [|lia].
                                                 intros Hpos0.
                                                 rewrite (level0_trail_lits_assign_pos_level NC c_cur l0 cid Hcwf_w ltac:(lia) ltac:(rewrite Hkm; exact Hvl0) Hel_l0 Hv0_0).
                                                 exact (Hkl0 Hpos0). }
                                         destruct Hfk1_c as [[-> Hall1] | [Hfk1_rng ->]].
                                         - iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (-1 < 0))
                                                     (fk_p |-> primR Tint 1$m (Vint (-1)))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_m1 | exact int_bound_0 | reflexivity] |].
                                           iSplit; [|iIntros (Hbad); inversion Hbad].
                                           iIntros (_) "Hfk".
                                           iStep (wp_stmt_set_local_const tu _ "k"%pstring _ _ k_p k1_fin 2) with "Hk";
                                             [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                           iIntros "Hk".
                                           iApply (wp_prop_scan_loop_raw _ "start_pos"%pstring [] _ this k_p fk_p off_p sp_p
                                                     N NC off len 2 sp2 (elim_of_core c_cur) c_cur db_sw
                                                     with "[$Hk $Hfk $Hoff $Hsp $Hst $Hcore $Hdb Hv0 Hl1 Hl0 Hoff1 Hlen Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hwatch HQ]");
                                             [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                              discriminate | discriminate | discriminate | discriminate | discriminate |
                                              exact Hcwf_w | exact Hkm | exact Hdbwf_sw | exact Hnc_cur |
                                              exact Hoff_sw | exact Hlen_sw | exact Hend_sw | exact Hcl_v_sw |
                                              lia | lia |].
                                           iIntros (k2_fin fk2 [Hib_k2 Hfk2_c]) "Hk Hfk Hoff Hsp Hst Hcore Hdb".
                                           iApply wp_block_nil. iApply Kseq_elim_normal.
                                           iApply (Hafter_scans fk2 k2_fin Hib_k2 with "[$Hk $Hfk $Hsp $Hv0 $Hl1 $Hl0 $Hoff1 $Hlen $Hoff $Hbval $Hgarb $Hcid $Hblit $Hnwid $Hgd $Hwid $Hfs $Hfl $Htl $Hpidx $Hm1 $Hst $Hcore $Hdb $Hwatch $HQ]").
                                           destruct Hfk2_c as [[-> Hall2] | [Hfk2_rng _]].
                                           + left; split; [reflexivity|]; intros j Hj;
                                               destruct (Z_lt_ge_dec j sp2); [exact (Hall2 j ltac:(lia)) | exact (Hall1 j ltac:(lia))].
                                           + right; lia.
                                         - iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (fk1 < 0))
                                                     (fk_p |-> primR Tint 1$m (Vint fk1))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const;
                                                [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
                                           iSplit; [iIntros (Hbad); apply bool_decide_eq_true_1 in Hbad; lia|].
                                           iIntros (_) "Hfk".
                                           iApply (Hafter_scans fk1 len Hib_k1 with "[$Hk $Hfk $Hsp $Hv0 $Hl1 $Hl0 $Hoff1 $Hlen $Hoff $Hbval $Hgarb $Hcid $Hblit $Hnwid $Hgd $Hwid $Hfs $Hfl $Htl $Hpidx $Hm1 $Hst $Hcore $Hdb $Hwatch $HQ]").
                                           right; lia. }
                                       iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp0 < 2))
                                                 (sp_p |-> primR Tint 1$m (Vint sp0))) with "Hsp";
                                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_sp0 | exact int_bound_2 | reflexivity] |].
                                       iSplit; iIntros (Hsp0_lt) "Hsp".
                                       -- apply bool_decide_eq_true_1 in Hsp0_lt.
                                          assert (Heq_sp2 : sp2 = 2)
                                            by (unfold sp2, sp1; destruct (Z.ltb_spec sp0 2); [destruct (Z.ltb_spec len 2); lia | lia]).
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
                                          iEval (rewrite -(f_equal Vint Heq_sp2)) in "Hsp".
                                          iApply Hafter_sp2; unfold dbR, int_arrR; iFrame.
                                       -- apply bool_decide_eq_false_1 in Hsp0_lt.
                                          assert (Heq_sp1 : sp1 = sp0) by (unfold sp1; destruct (Z.ltb_spec sp0 2); lia).
                                          iEval (rewrite -(f_equal Vint Heq_sp1)) in "Hsp".
                                          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp1 > len))
                                                    (sp_p |-> primR Tint 1$m (Vint sp1) ** len_p |-> primR Tint 1$m (Vint len)))
                                            with "Hsp Hlen";
                                            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact (proj2 Hsp1_b) |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                                          iSplit; iIntros (Hsp1_gt) "[Hsp Hlen]".
                                          ++ apply bool_decide_eq_true_1 in Hsp1_gt.
                                             assert (Heq_sp2 : sp2 = 2) by (unfold sp2; destruct (Z.ltb_spec len sp1); lia).
                                             iStep (wp_stmt_set_local_const tu _ "start_pos"%pstring [] _ sp_p sp1 2) with "Hsp";
                                               [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                             iIntros "Hsp". iEval (rewrite -(f_equal Vint Heq_sp2)) in "Hsp".
                                             iApply wp_block_nil. iApply Kseq_elim_normal.
                                             iApply Hafter_sp2; unfold dbR, int_arrR; iFrame.
                                          ++ apply bool_decide_eq_false_1 in Hsp1_gt.
                                             assert (Heq_sp2 : sp2 = sp1) by (unfold sp2; destruct (Z.ltb_spec len sp1); lia).
                                             iEval (rewrite -(f_equal Vint Heq_sp2)) in "Hsp".
                                             iApply Hafter_sp2; unfold dbR, int_arrR; iFrame. }
                               iStep (wp_block_if_then_r tu _ _ _ _ _ do_sw
                                         (l0_p |-> primR Tint 1$m (Vint l0_init) ** fl_p |-> primR Tint 1$m (Vint flit)))
                                 with "Hl0 Hfl";
                                 [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity |
                                    unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                                    unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                               iSplit; iIntros (Hsw_cond) "[Hl0 Hfl]".
                               ---- assert (Hlk_o1' : (<[Z.to_nat off := l1_init]> db_cur.(l_db_lits)) !! Z.to_nat off1 = Some l1_init)
                                      by (rewrite list_lookup_insert_ne; [exact Hlk_l1i | unfold off1; lia]).
                                    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off"%pstring "l1"%pstring)
                                      with "Hplits Hllits Hst Hoff Hl1"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_l0i |].
                                    iIntros "Hplits Hllits Hst Hoff Hl1".
                                    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off1"%pstring "l0"%pstring)
                                      with "Hplits Hllits Hst Hoff1 Hl0"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold off1; lia | exact Hlk_o1' |].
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
                unfold I_out; iExists c_cur, db_cur, w_cur; iFrame; iPureIntro.
                refine (conj Hcwf_w (conj Hdbwf_w (conj Hwwf_w (conj Hkm (conj Hku (conj Hkl
                         (conj Hke (conj Hkel (conj Hkl0 (conj Hkdbp (conj Hkext _))))))))))); lia.
          -- unfold I_w, coreR, core_inc_prop, watchR, watch_set_head, int_arrR; simpl.
             iExists (core_inc_prop c1), db1, (watch_set_head w1 false_s (-1)), wid0, NW.
             iFrame. iPureIntro; simpl.
             refine (conj Hcwf_inc (conj Hdbwf1 (conj Hwwf_clr (conj Hmv1 (conj Hku1 (conj Hlv1 (conj eq_refl
                      (conj Helim1 (conj Hel_eq1 (conj Hl0_eq1 (conj Ha_flit1 (conj eq_refl
                      (conj Hdbp1 (conj (prop_trail_ext_inc_prop c0 db0 c1 Hext1) _)))))))))))))); lia.
      + apply bool_decide_eq_false_1 in Hlt_pt.
        assert (Heq_pt : p_idx = tsz1) by lia.
        assert (Hnc1 : db1.(kdb_num_clauses) = NC) by exact (proj1 Hdbp1).
        iExists false. iSplitR; [done|].
        iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
        iIntros (rp) "Hrp".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply Kmeth_val_ret.
        unfold PostQ_pr.
        iApply ("HQ" $! rp (-1) c1 db1 w1
                  with "[%] Hst [Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl] Hdb1 Hwatch1 Hrp").
        * rewrite Hnc1 Hmv1.
          refine (conj Hcwf1 (conj Hdbwf1 (conj Hwwf1 (conj eq_refl (conj Hku1
                   (conj Hlv1 (conj Helim1 (conj Hel_eq1 (conj Hl0_eq1 (conj Hdbp1
                   (conj Hext1 (or_introl (conj eq_refl Heq_pt))))))))))))).
        * unfold coreR; iFrame.
    - unfold I_out; iExists c0, db0, w0; iFrame; iPureIntro.
      refine (conj Hcwf0 (conj Hdb0 (conj Hwwf0 (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj (fun _ => eq_refl) (conj (fun _ => eq_refl)
               (conj (DbClausePerm_refl db0) (conj (prop_trail_ext_refl c0 db0 (proj1 (cwf_tsz_bnd _ _ Hcwf0))) ltac:(lia)))))))))))).
  Qed.

End CoreRawPropagate.

(* ========================================================================== *)
(** ** 2. `IncrementalKernel` Probing Steppers & `wp_inc_simplify_root_raw`   *)
(* ========================================================================== *)

Lemma KernelInv_set_unsat_orig (F_orig : SatModel.cnf) (kd : KernelData) :
  KernelInv F_orig kd ->
  SatModel.unsatisfiable F_orig ->
  KernelInv F_orig (kd_set_unsat kd).
Proof.
  intros Hinv Huns.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  assert (Hcwf' : CoreWF kd.(kd_db).(kdb_num_clauses) (core_set_unsat_true kd.(kd_core)))
    by (destruct Hcwf; constructor; simpl; assumption).
  constructor; simpl;
    [exact Hcwf' | exact (kinv_heur F_orig kd Hinv) | exact (kinv_db F_orig kd Hinv) |
     exact (kinv_watch F_orig kd Hinv) | exact (kinv_occ F_orig kd Hinv) |
     exact (kinv_ext F_orig kd Hinv) |].
  constructor; simpl; [intros _; exact Huns | intros Hbad; discriminate].
Qed.

Section AdvProbeSteppers.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `int c_nm = this->k->propagate();` (raw `CoreWF` + `DbWF` + `WatchWF`): *)
  Lemma wp_decl_k_propagate_raw (ρ : region)
      (c_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs : Qp)
      (c0 : CoreData) (db0 : DbData) (w0 : WatchData) :
    _this ρ = this ->
    CoreWF db0.(kdb_num_clauses) c0 ->
    DbWF c0.(kc_max_var) (elim_of_core c0) db0 ->
    WatchWF c0.(kc_max_var) db0.(kdb_num_clauses) w0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls 1$m **
    coreR kp 1 c0 **
    dbR kp 1 db0 **
    watchR kp 1 w0 **
    (Forall (c_p : ptr) (ret : Z) (c' : CoreData) (db' : DbData) (w' : WatchData),
       [| CoreWF db'.(kdb_num_clauses) c' /\
          DbWF c'.(kc_max_var) (elim_of_core c') db' /\
          WatchWF c'.(kc_max_var) db'.(kdb_num_clauses) w' /\
          c'.(kc_max_var)         = c0.(kc_max_var) /\
          c'.(kc_unsat)           = c0.(kc_unsat) /\
          c'.(kc_level)           = c0.(kc_level) /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          (0 < c0.(kc_level) -> level0_trail_lits c' = level0_trail_lits c0) /\
          DbClausePerm db0 db' /\
          PropTrailExt c0 db0 c' /\
          ((ret = -1 /\ c'.(kc_propagated) = c'.(kc_trail_sz)) \/
           (0 <= ret /\ ret < db'.(kdb_num_clauses) /\
            z_nth db'.(l_cl_garb) ret 1 = 0 /\
            List.Forall (fun l => assign_of_core c' l = -1)
                        (clause_of_db db' ret))) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls 1$m -*
       coreR kp 1 c' -*
       dbR kp 1 db' -*
       watchR kp 1 w' -*
       c_p |-> primR Tint 1$m (Vint ret) -*
       wp_block inc_tu (Rbind c_nm c_p ρ) ss (Kdel_int c_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar c_nm Tint
            (Some (Emember_call true
              (inl (fn_propagate, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              k_expr []))] :: ss) K.
  Proof.
    intros Hth Hcwf0 Hdb0 Hwwf0.
    apply (wp_block_decl_int inc_tu ρ c_nm _ ss K _); [reflexivity|].
    intros c_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hdb & Hwatch & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_k_read_arrow inc_tu (Rbind c_nm c_p ρ) this kp qfk qs 1
              with "[$Hk $Hst $Hkst Hcore Hdb Hwatch Hnext HKop]"); [exact Hth|].
    iIntros "Hk Hst Hkst". simpl. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_propagate m_propagate kernel_cls Tint [] [kp]
              with "[$Hmod Hk Hst Hkst Hcore Hdb Hwatch Hnext HKop]");
      [exact m_propagate_in_inc_tu | reflexivity | eexists; reflexivity |].
    iApply wp_method_lift_inc.
    iApply (wp_m_propagate_raw kp c0 db0 w0 _ Hcwf0 Hdb0 Hwwf0
              with "[$Hkst $Hcore $Hdb $Hwatch Hk Hst Hnext HKop]").
    iIntros (rp ret c' db' w' Hp) "Hkst Hcore' Hdb' Hwatch' Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint ret).
    iDestruct (rk_primR_fuzzy (RKInt ret) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! ret _ with "[%] [Hk Hst Hkst Hcore' Hdb' Hwatch' Hnext]");
      [exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu)) |].
    iIntros "Hc".
    iApply ("Hnext" $! c_p ret c' db' w' with "[%] Hk Hst Hkst Hcore' Hdb' Hwatch' Hc"); exact Hp.
  Qed.

  (** `bool b_nm = this->k->all_assigned();` *)
  Lemma wp_decl_k_all_assigned (ρ : region)
      (b_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qc : Qp)
      (num_clauses : Z) (c0 : CoreData) :
    _this ρ = this ->
    CoreWF num_clauses c0 ->
    let res := bool_decide (c0.(kc_trail_sz) + c0.(kc_eliminated_vars) = c0.(kc_max_var)) in
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c0 **
    (Forall b_p : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c0 -*
       b_p |-> primR Tbool 1$m (Vbool res) -*
       wp_block inc_tu (Rbind b_nm b_p ρ) ss (Kdel_bool b_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar b_nm Tbool
            (Some (Emember_call true
              (inl (fn_all_assigned, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
              k_expr []))] :: ss) K.
  Proof.
    intros Hth Hcwf res.
    apply (wp_block_decl_bool inc_tu ρ b_nm _ ss K _); [reflexivity|].
    intros b_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hnext) HKop]".
    iApply (wp_op_k_core_mcall0_ft (Rbind b_nm b_p ρ) fn_all_assigned m_all_assigned (RKBool res)
              this kp qfk qs qks (coreR kp qc c0) (kp |-> structR kernel_cls qks$m ** coreR kp qc c0)
              with "[$Hmod $Hk $Hst $Hkst $Hcore Hnext HKop]");
      [exact Hth | exact m_all_assigned_in_inc_tu | reflexivity | eexists; reflexivity | |].
    - intros Qm. iIntros "(Hkst & Hcore & HQm)".
      iApply (wp_m_all_assigned kp qks qc num_clauses c0 Qm Hcwf with "[$Hkst $Hcore HQm]").
      iIntros (rp) "Hkst Hcore Hrp".
      iApply ("HQm" with "[$Hkst $Hcore] Hrp").
    - iIntros (ft Hft) "Hk Hst [Hkst Hcore]".
      iApply ("HKop" $! res ft with "[%] [Hk Hst Hkst Hcore Hnext]"); [exact Hft|].
      iIntros "Hb".
      iApply ("Hnext" with "Hk Hst Hkst Hcore Hb").
  Qed.

  (** `int bad_nm = this->k->find_falsified_clause();` *)
  Lemma wp_decl_k_find_falsified_clause (ρ : region)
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
    iIntros (rp ret Hp) "Hkst Hcore Hdb Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint ret).
    iDestruct (rk_primR_fuzzy (RKInt ret) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! ret _ with "[%] [Hk Hst Hkst Hcore Hdb Hnext]");
      [exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu)) |].
    iIntros "Hbad".
    iApply ("Hnext" $! bad_p ret with "[%] Hk Hst Hkst Hcore Hdb Hbad"); exact Hp.
  Qed.

  (** Level-1 probing setup sequence shared by `backbone_round` & `instantiate_round`:
      `int base_tsz = k->trail_sz; int idx1 = 1; k->level = 1; k->control_buf[idx1] = base_tsz; k->assign_lit(dlit_nm, -1);` *)
  Lemma wp_probe_decide_level1 (ρ : region)
      (dlit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp dlit_p : ptr) (qfk qs qks ql : Qp)
      (num_clauses dlit : Z) (c0 : CoreData) :
    "base_tsz"%pstring <> dlit_nm ->
    "idx1"%pstring <> dlit_nm ->
    _this ρ = this ->
    _local ρ dlit_nm = dlit_p ->
    CoreWF num_clauses c0 ->
    c0.(kc_level) = 0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) dlit ->
    elim_of_core c0 (SatModel.lit_var dlit) = false ->
    assign_of_core c0 dlit = 0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 c0 **
    dlit_p |-> primR Tint ql$m (Vint dlit) **
    (Forall (btsz_p idx1_p : ptr),
       [| CoreWF num_clauses (core_assign_lit (core_bump_level c0) dlit (-1)) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp 1 (core_assign_lit (core_bump_level c0) dlit (-1)) -*
       dlit_p |-> primR Tint ql$m (Vint dlit) -*
       btsz_p |-> primR Tint 1$m (Vint c0.(kc_trail_sz)) -*
       idx1_p |-> primR Tint 1$m (Vint 1) -*
       wp_block inc_tu (Rbind "idx1"%pstring idx1_p (Rbind "base_tsz"%pstring btsz_p ρ))
         ss (Kdel_int idx1_p (Kdel_int btsz_p K)))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar "base_tsz"%pstring Tint (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "trail_sz") false Tint)))] ::
           Sdecl [Dvar "idx1"%pstring Tint (Some (Eint 1 Tint))] ::
           Sexpr (Eassign (Emember true k_expr (field_name.Id "level") false Tint) (Eint 1 Tint) Tint) ::
           Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "control_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "idx1"%pstring Tint)) Tint) (Ecast Cl2r (Evar "base_tsz"%pstring Tint)) Tint) ::
           Sexpr (Emember_call true (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) k_expr [Ecast Cl2r (Evar dlit_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) ::
           ss) K.
  Proof.
    intros Hne1 Hne2 Hth Hld Hcwf Hlvl0 Hvd Held Had0.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_b.
    pose proof (cwf_len_control _ _ Hcwf) as Hlctrl.
    pose proof (cwf_unassigned_room _ _ _ Hcwf Hvd Held Had0) as Hroom.
    pose proof (core_decision_wf num_clauses c0 dlit Hcwf Hvd Held Had0) as Hcwf_dec.
    assert (H1_lt : (1 < length c0.(l_control))%nat) by lia.
    destruct (lookup_lt_is_Some_2 c0.(l_control) 1%nat H1_lt) as [old_c1 Hlk_c1].
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hdlit & Hnext)".
    iEval (unfold coreR) in "Hcore".
    iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [exact Hth|].
    iIntros (btsz_p) "Hk Hst Hkst Hts Hbtsz".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (idx1_p) "Hidx1".
    iStep wp_stmt_set_k_field_int_const with "Hk Hst Hkst Hl";
      [exact Hth | exact int_bound_1 |]; iIntros "Hk Hst Hkst Hl".
    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpc Hctrl Hidx1 Hbtsz";
      [exact Hth | reflexivity | reflexivity | lia | exact Hlk_c1 |].
    iIntros "Hk Hst Hkst Hpc Hctrl Hidx1 Hbtsz".
    assert (Hbump_eq : core_bump_level c0 =
      {| kc_max_var := c0.(kc_max_var); kc_unsat := c0.(kc_unsat);
         kc_level := 1; kc_trail_sz := c0.(kc_trail_sz);
         kc_propagated := c0.(kc_propagated); kc_eliminated_vars := c0.(kc_eliminated_vars);
         p_vals := c0.(p_vals); l_vals := c0.(l_vals);
         p_vlevel := c0.(p_vlevel); l_vlevel := c0.(l_vlevel);
         p_vtrail := c0.(p_vtrail); l_vtrail := c0.(l_vtrail);
         p_vreason := c0.(p_vreason); l_vreason := c0.(l_vreason);
         p_vphase := c0.(p_vphase); l_vphase := c0.(l_vphase);
         p_velim := c0.(p_velim); l_velim := c0.(l_velim);
         p_trail := c0.(p_trail); l_trail := c0.(l_trail);
         p_control := c0.(p_control); l_control := <[1%nat := c0.(kc_trail_sz)]> c0.(l_control) |})
      by (unfold core_bump_level; rewrite Hlvl0; reflexivity).
    iAssert (coreR kp 1 (core_bump_level c0))
      with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
      as "Hcore_b".
    { rewrite Hbump_eq; unfold coreR; simpl; iFrame. }
    set (ρ_dec := Rbind "idx1"%pstring idx1_p (Rbind "base_tsz"%pstring btsz_p ρ)).
    assert (Hth_d : _this ρ_dec = this) by exact Hth.
    assert (Hld' : _local ρ_dec dlit_nm = dlit_p)
      by (unfold ρ_dec; apply local_Rbind_ne; [exact Hne2 | apply local_Rbind_ne; [exact Hne1 | exact Hld]]).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvd) as Hdvar_b.
    pose proof (cwf_elim_bnd _ _ Hcwf) as Helb.
    iApply (wp_block_expr_m inc_tu ρ_dec _ ss (Kdel_int idx1_p (Kdel_int btsz_p K)) Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 (core_bump_level c0) **
               dlit_p |-> primR Tint ql$m (Vint dlit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 (core_assign_lit (core_bump_level c0) dlit (-1)) **
               dlit_p |-> primR Tint ql$m (Vint dlit))
              with "[$Hmod $Hk $Hst $Hkst $Hcore_b $Hdlit Hbtsz Hidx1 Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hk & Hst & Hkst & Hcore_dec & Hdlit)";
       iApply ("Hnext" $! btsz_p idx1_p Hcwf_dec with "Hk Hst Hkst Hcore_dec Hdlit Hbtsz Hidx1")].
    intros Ke. iIntros "[(#Hmod_e & Hk & Hst & Hkst & Hcore_b & Hdlit) HKe]".
    iApply (wp_op_k_core_mcall2 ρ_dec fn_assign_lit m_assign_lit
              (AKInt dlit) (AKInt (-1)) RKVoid
              (Ecast Cl2r (Evar dlit_nm Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
              this kp qfk qs qks
              (dlit_p |-> primR Tint ql$m (Vint dlit) ** coreR kp 1 (core_bump_level c0))
              (kp |-> structR kernel_cls qks$m ** coreR kp 1 (core_assign_lit (core_bump_level c0) dlit (-1)) **
               dlit_p |-> primR Tint ql$m (Vint dlit))
              with "[$Hmod_e $Hk $Hst $Hkst $Hdlit $Hcore_b HKe]");
      [exact Hth_d | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ_dec dlit_nm dlit_p ql dlit _); exact Hld' |
       intros K2; apply (wp_op_neg_int_ft inc_tu ρ_dec _ 1);
         [reflexivity | exact int_bound_1 | exact int_bound_m1 | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Hdlit Hcore_b] & HQm)".
      iApply (wp_m_assign_lit kp p1 p2 qks 1 1 (core_bump_level c0) dlit (-1) Qm
                ltac:(rewrite Hbump_eq /=; exact HN_b)
                ltac:(rewrite Hbump_eq /=; lia)
                ltac:(rewrite Hbump_eq /=; lia)
                ltac:(rewrite Hbump_eq /=; exact (cwf_len_vals _ _ Hcwf))
                ltac:(rewrite Hbump_eq /=; exact (cwf_len_vlevel _ _ Hcwf))
                ltac:(rewrite Hbump_eq /=; exact (cwf_len_vtrail _ _ Hcwf))
                ltac:(rewrite Hbump_eq /=; exact (cwf_len_vreason _ _ Hcwf))
                ltac:(rewrite Hbump_eq /=; exact (cwf_len_vphase _ _ Hcwf))
                ltac:(rewrite Hbump_eq /=; exact (cwf_len_trail _ _ Hcwf))
                ltac:(rewrite Hbump_eq /=; exact Hvd)
                int_bound_m1
                with "[$Hkst $Hcore_b $Hp1 $Hp2 Hdlit HQm]").
      iIntros (rp) "Hkst Hcore_dec Hp1 Hp2 Hrp".
      iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore_dec $Hdlit] Hrp").
    - iIntros (ft Hft) "Hk Hst (Hkst & Hcore_dec & Hdlit)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore_dec $Hdlit]"); exact Hft.
  Qed.

  (** Raw `IncrementalKernel::simplify_root()` framing `incScratchR`, `incOrigR`,
      `incProtR`, `incQueryR`, `var_cap`, and `assump_conflict` (so `backbone_round`
      can call `simplify_root()` while `lit_mark_buf` holds `0/1` candidate marks!): *)
  Theorem wp_inc_simplify_root_raw (this kp : ptr)
      (F_orig : SatModel.cnf) (pu0 : bool) (al0 : Z) (kd0 : KernelData)
      (Q : ptr -> epred) :
    KernelInv F_orig kd0 ->
    (pu0 = true -> kd0.(kd_core).(kc_unsat) = true) ->
    (kd0.(kd_core).(kc_unsat) = false -> pu0 = false) ->
    this |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu0) **
    this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al0) **
    kernel_rawR kp 1 kd0 **
    (Forall (rp : ptr) (pu' : bool) (al' : Z) (kd' : KernelData),
       [| KernelInv F_orig kd' /\
          kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
          (kd0.(kd_core).(kc_unsat) = true -> pu' = true /\ al' = al0 /\ kd' = kd0) /\
          (kd0.(kd_core).(kc_unsat) = false -> al' = 0 /\ kd'.(kd_core).(kc_level) = 0) /\
          (kd'.(kd_core).(kc_unsat) = true -> pu' = true /\ SatModel.unsatisfiable F_orig) /\
          (kd'.(kd_core).(kc_unsat) = false ->
           kd0.(kd_core).(kc_unsat) = false /\
           pu' = false /\
           al' = 0 /\
           kd'.(kd_core).(kc_level) = 0 /\
           InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')) |] -*
       this |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') -*
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al') -*
       kernel_rawR kp 1 kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_simplify_root [this] Q.
  Proof.
    intros Hkinv0 Hpu_sync Hnu_pu.
    set (N := kd0.(kd_core).(kc_max_var)).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_sr := Qp) end.
    unfold m_inc_simplify_root.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hpu & Hal & Hraw0 & HQ)".
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
    pose proof (kinv_db   _ _ Hkinv0) as Hdb0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd   _ _ Hcwf0) as Hlvl0_b.
    iEval (unfold kernel_rawR, coreR) in "Hraw0".
    iDestruct "Hraw0" as "(Hkst & (Hm & Hku & Hl & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)".
    (* 1. `bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
    iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ kd0.(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool kd0.(kd_core).(kc_unsat))))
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
      pose proof (ksi_unsat _ _ (kinv_sem _ _ Hkinv0) Hku_t) as Huns0.
      unfold PostQ_sr.
      iApply ("HQ" $! rp true al0 kd0
                with "[%] Hst Hk Hpu Hal [Hkst Hm Hku Hl Hcore_r Hheur Hdb Hwatch Hocc Hext] Hrp").
      + refine (conj Hkinv0 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj (fun _ => eq_refl) (conj (fun _ => conj eq_refl (conj eq_refl eq_refl))
                 (conj (fun Hbad => ltac:(congruence))
                 (conj (fun _ => conj eq_refl Huns0) (fun Hbad => ltac:(congruence))))))))))).
      + unfold kernel_rawR, coreR; iFrame.
    - iIntros (Hku_f) "Hku0".
      pose proof (Hnu_pu Hku_f) as Hpu_f.
      (* 2. `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); } assump_level = 0;` *)
      assert (Hclvl_ib : int_bound kd0.(kd_core).(kc_level))
        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
      iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
      iAssert (coreR kp 1 kd0.(kd_core)) with "[Hm Hku Hl Hcore_r]" as "Hcore".
      { unfold coreR; iFrame. }
      match goal with |- _ (wp_block _ ?rho_bt (_ :: ?ss_bt) ?K_bt) =>
        set (ρ_b := rho_bt); set (ss_b := ss_bt); set (K_b := K_bt)
      end.
      assert (Hafter_bt : forall (c1 : CoreData),
        CoreWF kd0.(kd_db).(kdb_num_clauses) c1 ->
        c1.(kc_max_var) = N ->
        c1.(kc_unsat)   = false ->
        c1.(kc_level)   = 0 ->
        c1.(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) ->
        (forall v : Z, elim_of_core c1 v = elim_of_core kd0.(kd_core) v) ->
        level0_trail_lits c1 = level0_trail_lits kd0.(kd_core) ->
        denoteModule inc_tu **
        clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
        ku0_p  |-> primR Tbool 1$m (Vbool false) **
        this   |-> structR inc_cls 1$m **
        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al0) **
        kp |-> structR kernel_cls 1$m **
        coreR kp 1 c1 **
        heurR kp 1 kd0.(kd_heur) **
        dbR kp 1 kd0.(kd_db) **
        watchR kp 1 kd0.(kd_watch) **
        occR kp 1 kd0.(kd_occ) **
        extR kp 1 kd0.(kd_ext) **
        PostQ_sr
        |-- wp_block inc_tu ρ_b ss_b K_b).
      2: {
        iEval (rewrite (f_equal Vbool Hku_f)) in "Hku0".
        iEval (rewrite (f_equal Vbool Hpu_f)) in "Hpu".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (kd0.(kd_core).(kc_level) > 0))
                  (clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level))))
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
          assert (Hlvl0 : kd0.(kd_core).(kc_level) = 0) by lia.
          iApply (Hafter_bt kd0.(kd_core) Hcwf0 eq_refl Hku_f Hlvl0 eq_refl (fun _ => eq_refl) eq_refl).
          iFrame "∗ #". }
      unfold ρ_b, ss_b, K_b; clear ρ_b ss_b K_b.
      intros c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01.
      iIntros "(#Hmod1 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hkst & Hcore1 & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
      iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring) with "Hal Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
      set (kd1 := {| kd_core := c1; kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                     kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |}) in *.
      set (NC := kd1.(kd_db).(kdb_num_clauses)) in *.
      assert (HF_bt : F_irred_of kd1 = F_irred_of kd0)
        by (unfold F_irred_of, level0_unit_clauses, kd1; simpl; rewrite Hl01; reflexivity).
      assert (Hkinv1 : KernelInv F_orig kd1).
      { assert (Hdb1 : DbWF c1.(kc_max_var) (elim_of_core c1) kd0.(kd_db)).
        { rewrite Hmv1; apply (DbWF_mono_elim_false _ (elim_of_core kd0.(kd_core)));
            [intros v; right; exact (Hel1 v) | exact Hdb0]. }
        constructor; simpl;
          [exact Hcwf1 | rewrite Hmv1; exact (kinv_heur _ _ Hkinv0) | exact Hdb1 |
           rewrite Hmv1; exact (kinv_watch _ _ Hkinv0) | rewrite Hmv1; exact (kinv_occ _ _ Hkinv0) |
           rewrite Hmv1; exact (kinv_ext _ _ Hkinv0) |].
        constructor; simpl; [rewrite Hku1; discriminate|].
        intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hkinv0) Hku_f) as [Hpre0 [Hent0 _]].
        change (level0_unit_clauses c1 ++ active_irred_clauses (kd_db kd0)) with (F_irred_of kd1).
        rewrite HF_bt; refine (conj Hpre0 (conj Hent0 (reason_inv_level0 kd1 Hcwf1 Hlvl1))). }
      pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hkinv1)) as Hnc_b; fold NC in Hnc_b.
      pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hkinv1)) as Hcc_b.
      iAssert (kernel_rawR kp 1 kd1) with "[Hkst Hcore1 Hheur Hdb Hwatch Hocc Hext]" as "Hraw1".
      { unfold kernel_rawR; simpl; iFrame. }
      (* 3. `int c0 = k->propagate(); if (c0 >= 0) { k->unsat = true; perm_unsat = true; return; }` *)
      iStep wp_decl_k_propagate with "Hmod1 Hk Hst Hraw1";
        [reflexivity | exact Hkinv1 | exact Hku1 |].
      iIntros (c0_p c0_v kd2 (Hinv2 & Hmv2 & Hnu2 & Hlvl2 & _ & _ & Hel2 & Hh2 & Ho2 & He2 & Hperm2 & _ & Heq_irr2 & _ & Hc0_cases))
        "Hk Hst Hraw2 Hc0".
      rewrite Hmv1 in Hmv2; rewrite Hlvl1 in Hlvl2.
      destruct Hperm2 as (Hnc2 & _); fold NC in Hnc2.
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
                      (conj Hc0_lo Hc0_hi) Hc0_g Hc0_all) as Huns_irr2.
        destruct (ksi_active _ _ (kinv_sem _ _ Hinv2) Hnu2) as [Hpre2 _].
        assert (Huns_orig2 : SatModel.unsatisfiable F_orig)
          by (intros Hsat_o; exact (Huns_irr2 (InprocessingModel.pi_unsat_sound _ _ _ Hpre2 Hsat_o))).
        pose proof (KernelInv_set_unsat_orig F_orig kd2 Hinv2 Huns_orig2) as Hinv_u2.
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
        unfold PostQ_sr.
        iApply ("HQ" $! rp true 0 (kd_set_unsat kd2)
                  with "[%] Hst Hk Hpu Hal [Hkst Hm Hu Hc_r2 Hk_r2] Hrp").
        * simpl; refine (conj Hinv_u2 (conj Hmv2 (conj Hh2 (conj Ho2 (conj He2
                   (conj (fun v => eq_trans (Hel2 v) (Hel1 v))
                   (conj (fun Hbad => ltac:(congruence)) (conj (fun _ => conj eq_refl Hlvl2)
                   (conj (fun _ => conj eq_refl Huns_orig2) (fun Hbad => ltac:(discriminate))))))))))).
        * unfold kernel_rawR, coreR; simpl; iFrame.
      + iIntros (Hc0_lt) "Hc0". apply bool_decide_eq_false in Hc0_lt.
        destruct Hc0_cases as [[_ Hprop2] | [Hbad _]]; [|lia].
        assert (HN_ib  : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hnc_ib : int_bound NC)      by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
        iApply (wp_decl_bool_const inc_tu); iIntros (ch_p) "Hch".
        iEval (unfold kernel_rawR, coreR) in "Hraw2".
        iDestruct "Hraw2" as "(Hkst & (Hm & Hc_r2) & Hk_r2)".
        iEval (rewrite (f_equal Vint Hmv2)) in "Hm".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|]; iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
        iEval (rewrite -(f_equal Vint Hmv2)) in "Hm".
        iStep (wp_decl_int_op_var_const inc_tu _ "max_rounds"%pstring "mv"%pstring Badd) with "Hmv_l";
          [discriminate | reflexivity | exact HN_ib | exact int_bound_1 | exact HN1_ib | reflexivity |];
          iIntros (mr_p) "Hmv_l Hmr".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (rnd_p) "Hrnd".
        iAssert (kernel_rawR kp 1 kd2) with "[Hkst Hm Hc_r2 Hk_r2]" as "Hraw2".
        { unfold kernel_rawR, coreR; iFrame. }
        set (I_rnd := fun (rem_r : nat) =>
          (Exists (kd_r : KernelData) (ch_b : bool) (round : Z),
             [| KernelInv F_orig kd_r /\
                InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_r) /\
                kd_r.(kd_core).(kc_max_var)    = N /\
                kd_r.(kd_core).(kc_unsat)      = false /\
                kd_r.(kd_core).(kc_level)      = 0 /\
                (forall v : Z, elim_of_core kd_r.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                kd_r.(kd_heur) = kd0.(kd_heur) /\
                kd_r.(kd_occ)  = kd0.(kd_occ) /\
                kd_r.(kd_ext)  = kd0.(kd_ext) /\
                kd_r.(kd_db).(kdb_num_clauses) = NC /\
                0 <= round <= N + 1 /\
                (ch_b = true -> round <= kd_r.(kd_core).(kc_trail_sz)) /\
                (rem_r = 0%nat -> ch_b = false) /\
                (if ch_b then N + 1 - round else 0) <= Z.of_nat rem_r |] **
             denoteModule inc_tu **
             rnd_p  |-> primR Tint 1$m (Vint round) **
             mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
             mv_p   |-> primR Tint 1$m (Vint N) **
             ch_p   |-> primR Tbool 1$m (Vbool ch_b) **
             one_p  |-> primR Tint 1$m (Vint 1) **
             c0_p   |-> primR Tint 1$m (Vint c0_v) **
             clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
             ku0_p  |-> primR Tbool 1$m (Vbool false) **
             this   |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
             this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
             kernel_rawR kp 1 kd_r **
             PostQ_sr)%I).
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_rnd (Z.to_nat (N + 1))
                  with "[Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hraw2 HQ]").
        * unfold I_rnd, PostQ_sr.
          iDestruct 1 as (kd_r ch_b round (Hinv_r & Heq_r & Hmv_r & Hnu_r & Hlvl_r & Hel_r & Hh_r & Ho_r & He_r & Hnc_r & _ & _ & Hr0 & _))
            "(#Hm_r & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_r & HQ)".
          pose proof (Hr0 eq_refl) as ->.
          iStep (wp_op_local_bool_only inc_tu _ "changed"%pstring ch_p 1 false) with "Hch"; [reflexivity|].
          iIntros (ft_r Hft_r) "Hch". iSplitR; [done|].
          iEval (unfold kernel_rawR, coreR) in "Hraw_r".
          iDestruct "Hraw_r" as "(Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)".
          iStep wp_stmt_k_rebuild_watches with "Hm_r Hk Hst Hkst Hm Hdb Hwatch";
            [reflexivity | rewrite Hmv_r; exact HN_b | exact (kinv_db _ _ Hinv_r) |
             exact (WatchWF_to_RawWF _ _ _ (kinv_watch _ _ Hinv_r)) |].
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
          assert (Hinv_fin : KernelInv F_orig kd_fin).
          { pose proof (kinv_core _ _ Hinv_r) as Hcwf_r.
            rewrite -Hnc_f in Hcwf_r, Hwwf_f.
            constructor; simpl;
              [exact Hcwf_r | exact (kinv_heur _ _ Hinv_r) | exact Hdb_f |
               exact Hwwf_f | rewrite Hcc_f Hlc_f; exact (kinv_occ _ _ Hinv_r) | exact (kinv_ext _ _ Hinv_r) |].
            constructor; simpl; [exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_r))|].
            intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_r) Hnu_r) as [Hpre_r [Hent_r _]].
            change (level0_unit_clauses (kd_core kd_r) ++ active_irred_clauses db_f) with (F_irred_of kd_fin).
            rewrite HF_fin; refine (conj Hpre_r (conj _ (reason_inv_level0 kd_fin Hcwf_r Hlvl_r))).
            intros j Hj Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj; rewrite (Hcl_f j Hj); exact (Hent_r j Hj Hgj). }
          iApply ("HQ" $! rp false 0 kd_fin
                    with "[%] Hst Hk Hpu Hal [Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext] Hrp").
          -- simpl; refine (conj Hinv_fin (conj Hmv_r (conj Hh_r (conj Ho_r (conj He_r
                      (conj Hel_r (conj (fun Hbad => ltac:(congruence)) (conj (fun _ => conj eq_refl Hlvl_r)
                      (conj (fun Hbad => ltac:(congruence)) _))))))))).
             intros _; refine (conj Hku_f (conj eq_refl (conj eq_refl (conj Hlvl_r (fun V => _))))).
             rewrite HF_fin; exact (Heq_r V).
          -- unfold kernel_rawR, coreR; simpl; iFrame.
        * intros rem_r'. unfold I_rnd.
          iDestruct 1 as (kd_r ch_b round (Hinv_r & Heq_r & Hmv_r & Hnu_r & Hlvl_r & Hel_r & Hh_r & Ho_r & He_r & Hnc_r & Hrnd_b & Hch_tsz & _ & Hrem_r))
            "(#Hm_r & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_r & HQ)".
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
             iEval (rewrite (f_equal Vint Hnc_r)) in "Hnc_f".
             iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc_f"; [reflexivity|];
               iIntros (ncl_p) "Hk Hst Hkst Hnc_f Hncl".
             iEval (rewrite -(f_equal Vint Hnc_r)) in "Hnc_f".
             iAssert (kernel_rawR kp 1 kd_r) with "[Hkst Hcore Hheur Hnc_f Hdb_r Hwatch Hocc Hext]" as "Hraw_r".
             { unfold kernel_rawR, dbR; iFrame. }
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (cid_p) "Hcid".
             set (I_cid := fun (rem_c : nat) =>
               (Exists (kd_c : KernelData) (cid : Z) (ch_c : bool),
                  [| cid = NC - Z.of_nat rem_c /\ 0 <= cid <= NC /\
                     KernelInv F_orig kd_c /\
                     InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_c) /\
                     kd_c.(kd_core).(kc_max_var) = N /\
                     kd_c.(kd_core).(kc_unsat)   = false /\
                     kd_c.(kd_core).(kc_level)   = 0 /\
                     (forall v : Z, elim_of_core kd_c.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                     kd_c.(kd_heur) = kd0.(kd_heur) /\
                     kd_c.(kd_occ)  = kd0.(kd_occ) /\
                     kd_c.(kd_ext)  = kd0.(kd_ext) /\
                     kd_c.(kd_db).(kdb_num_clauses) = NC /\
                     kd_r.(kd_core).(kc_trail_sz) <= kd_c.(kd_core).(kc_trail_sz) /\
                     (ch_c = true -> kd_r.(kd_core).(kc_trail_sz) + 1 <= kd_c.(kd_core).(kc_trail_sz)) |] **
                  denoteModule inc_tu **
                  cid_p  |-> primR Tint 1$m (Vint cid) **
                  ncl_p  |-> primR Tint 1$m (Vint NC) **
                  rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                  mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                  mv_p   |-> primR Tint 1$m (Vint N) **
                  ch_p   |-> primR Tbool 1$m (Vbool ch_c) **
                  one_p  |-> primR Tint 1$m (Vint 1) **
                  c0_p   |-> primR Tint 1$m (Vint c0_v) **
                  clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
                  ku0_p  |-> primR Tbool 1$m (Vbool false) **
                  this   |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                  this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                  this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                  kernel_rawR kp 1 kd_c **
                  PostQ_sr)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cid (Z.to_nat NC)
                       with "[Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hraw_r HQ]").
             ++ unfold I_cid.
                iDestruct 1 as (kd_c cid ch_c (Hc_eq & _ & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hel_c & Hh_c & Ho_c & He_c & Hnc_c & Htsz_ge & Hch_true))
                  "(#Hm_c & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_c & HQ)".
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
                      exact (WatchWF_to_RawWF _ _ _ (kinv_watch _ _ Hinv_c)) |].
                   iIntros (db_rw w_rw (Hdb_rw & Hperm_rw & Hirr_rw & Hcl_rw & Hwwf_rw))
                     "Hk Hst Hkst Hm Hdb_rw Hw_rw".
                   destruct Hperm_rw as (Hnc_rw & Hcc_rw & _ & Hlc_rw & _ & _ & _ & Hg_rw & _).
                   set (kd_rw := {| kd_core := kd_c.(kd_core); kd_heur := kd_c.(kd_heur);
                                    kd_db := db_rw; kd_watch := w_rw;
                                    kd_occ := kd_c.(kd_occ); kd_ext := kd_c.(kd_ext) |}).
                   assert (HF_rw : F_irred_of kd_rw = F_irred_of kd_c)
                     by (unfold F_irred_of; simpl; rewrite Hirr_rw; reflexivity).
                   assert (Hinv_rw : KernelInv F_orig kd_rw).
                   { pose proof (kinv_core _ _ Hinv_c) as Hcwf_c; rewrite -Hnc_rw in Hcwf_c, Hwwf_rw.
                     constructor; simpl;
                       [exact Hcwf_c | exact (kinv_heur _ _ Hinv_c) | exact Hdb_rw |
                        exact Hwwf_rw | rewrite Hcc_rw Hlc_rw; exact (kinv_occ _ _ Hinv_c) | exact (kinv_ext _ _ Hinv_c) |].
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
                       destruct (ksi_active _ _ (kinv_sem _ _ Hinv_p) Hnu_p) as [Hpre_p _].
                       assert (Huns_orig_p : SatModel.unsatisfiable F_orig)
                         by (intros Hsat_o; exact (Huns_p (InprocessingModel.pi_unsat_sound _ _ _ Hpre_p Hsat_o))).
                       pose proof (KernelInv_set_unsat_orig F_orig kd_p Hinv_p Huns_orig_p) as Hinv_up.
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
                       unfold PostQ_sr.
                       iApply ("HQ" $! rp true 0 (kd_set_unsat kd_p)
                                 with "[%] Hst Hk Hpu Hal [Hkst Hm Hu Hc_rp Hk_rp] Hrp").
                       +++ simpl; refine (conj Hinv_up (conj Hmv_p (conj Hh_p (conj Ho_p (conj He_p
                                    (conj (fun v => eq_trans (Hel_p v) (Hel_c v))
                                    (conj (fun Hbad => ltac:(congruence)) (conj (fun _ => conj eq_refl Hlvl_p)
                                    (conj (fun _ => conj eq_refl Huns_orig_p) (fun Hbad => ltac:(discriminate))))))))))).
                       +++ unfold kernel_rawR, coreR; simpl; iFrame.
                   --- iIntros (Hc1_lt) "Hc1". apply bool_decide_eq_false in Hc1_lt.
                       destruct Hc1_cases as [[_ _] | [Hbad _]]; [|lia].
                       pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv_p)) as Htsz_pb; rewrite Hmv_p in Htsz_pb.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim c1_p c1_v); [exact Logic.I | iFrame "Hc1"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim cid_p NC);  [exact Logic.I | iFrame "Hcid"].
                       iApply (Kdel_int_elim ncl_p NC);  [exact Logic.I | iFrame "Hncl"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kloop_elim_normal. iNext.
                       unfold I_rnd. iExists kd_p, true, (round + 1). iFrame "∗ #". iPureIntro.
                       refine (conj Hinv_p (conj _ (conj Hmv_p (conj Hnu_p (conj Hlvl_p
                                (conj (fun v => eq_trans (Hel_p v) (Hel_c v))
                                (conj Hh_p (conj Ho_p (conj He_p (conj Hnc_p _)))))))))).
                       +++ intros V; rewrite HF_rw in Heq_p; exact (iff_trans (Heq_c V) (Heq_p V)).
                       +++ split; [lia | split; [intros _; lia | split; [intros ->; lia | lia]]].
                ** iIntros (Hch_f) "Hch"; subst ch_c.
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim cid_p NC); [exact Logic.I | iFrame "Hcid"].
                   iApply (Kdel_int_elim ncl_p NC); [exact Logic.I | iFrame "Hncl"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kloop_elim_normal. iNext.
                   unfold I_rnd. iExists kd_c, false, (round + 1). iFrame "∗ #". iPureIntro.
                   refine (conj Hinv_c (conj Heq_c (conj Hmv_c (conj Hnu_c (conj Hlvl_c
                            (conj Hel_c (conj Hh_c (conj Ho_c (conj He_c (conj Hnc_c _)))))))))).
                   split; [lia | split; [intros Hbad; discriminate | split; [intros _; reflexivity | lia]]].
             ++ intros rem_c'. unfold I_cid.
                iDestruct 1 as (kd_c cid ch_c (Hc_eq & Hc_b & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hel_c & Hh_c & Ho_c & He_c & Hnc_c & Htsz_ge & Hch_true))
                  "(#Hm_c & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_c & HQ)".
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
                pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf_c) as Hcnt_b_c.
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
                   pose proof (dbwf_len_off  _ _ _ Hdbwf_c) as Hlo_c.
                   pose proof (dbwf_len_len  _ _ _ Hdbwf_c) as Hll_c.
                   pose proof (dbwf_len_garb _ _ _ Hdbwf_c) as Hlg_c.
                   pose proof (dbwf_len_lits _ _ _ Hdbwf_c) as Hllits_c; fold orig_lits in Hllits_c.
                   pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_c) as Hnl_b_c.
                   pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_c) as Hlc_b_c.
                   assert (Hlk_off : db_c.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_len : db_c.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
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
                        clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
                        ku0_p  |-> primR Tbool 1$m (Vbool false) **
                        this   |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                        kp |-> structR kernel_cls 1$m **
                        coreR kp 1 c_c ** heurR kp 1 kd_c.(kd_heur) **
                        dbR kp 1 (db_replace_lits db_c lits_k) **
                        watchR kp 1 kd_c.(kd_watch) ** occR kp 1 kd_c.(kd_occ) ** extR kp 1 kd_c.(kd_ext) **
                        PostQ_sr)%I).
                   iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_k (Z.to_nat len)
                             with "[Hik Hwk Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
                   --- unfold I_k.
                       iDestruct 1 as (ik wk drop_b lits_fin (Hk_eq & _ & Hwk_b & Hllits_f & Hiblits_f & Hout_f & Hfor_f & Hcov_f & Hdrop_wit))
                         "(#Hm_k & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hkst & Hcore & Hheur & Hdb_f & Hwatch & Hocc & Hext & HQ)".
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
                         KernelInv F_orig kd_next ->
                         InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_next) ->
                         kd_next.(kd_core).(kc_max_var) = N ->
                         kd_next.(kd_core).(kc_unsat)   = false ->
                         kd_next.(kd_core).(kc_level)   = 0 ->
                         (forall v : Z, elim_of_core kd_next.(kd_core) v = elim_of_core kd0.(kd_core) v) ->
                         kd_next.(kd_heur) = kd0.(kd_heur) ->
                         kd_next.(kd_occ)  = kd0.(kd_occ) ->
                         kd_next.(kd_ext)  = kd0.(kd_ext) ->
                         kd_next.(kd_db).(kdb_num_clauses) = NC ->
                         kd_r.(kd_core).(kc_trail_sz) <= kd_next.(kd_core).(kc_trail_sz) ->
                         (ch_next = true -> kd_r.(kd_core).(kc_trail_sz) + 1 <= kd_next.(kd_core).(kc_trail_sz)) ->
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
                         clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
                         ku0_p  |-> primR Tbool 1$m (Vbool false) **
                         this   |-> structR inc_cls 1$m **
                         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                         this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                         this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                         kernel_rawR kp 1 kd_next ** PostQ_sr
                         |-- wp_block inc_tu ρ_fc0 [] K_fc0).
                       { unfold ρ_fc0, K_fc0.
                         intros kd_n ch_n wk_f Hinv_n Heq_n Hmv_n Hnu_n Hlvl_n Hel_n Hh_n Ho_n He_n Hnc_n Htsz_n Hcht_n.
                         iIntros "(#Hm_n & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hraw_n & HQ)".
                         iApply wp_block_nil.
                         iApply (Kdel_int_elim ik_p len);     [exact Logic.I | iFrame "Hik"].
                         iApply (Kdel_int_elim wk_p wk_f);    [exact Logic.I | iFrame "Hwk"].
                         iApply (Kdel_bool_elim drop_p drop_b);[exact Logic.I | iFrame "Hdrop"].
                         iApply (Kdel_int_elim len_p len);    [exact Logic.I | iFrame "Hlen"].
                         iApply (Kdel_int_elim off_p off);    [exact Logic.I | iFrame "Hoff"].
                         iApply Kseq_elim_normal.
                         iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
                         iIntros "Hcid". iApply wp_block_nil.
                         iApply (Kdel_int_elim garb_p garb);  [exact Logic.I | iFrame "Hgarb"].
                         iApply Kloop_elim_normal. iNext.
                         unfold I_cid. iExists kd_n, (cid + 1), ch_n; iFrame "∗ #"; iPureIntro.
                         refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_n (conj Heq_n
                                  (conj Hmv_n (conj Hnu_n (conj Hlvl_n (conj Hel_n
                                  (conj Hh_n (conj Ho_n (conj He_n (conj Hnc_n (conj Htsz_n Hcht_n))))))))))))). }
                       iEval (unfold dbR) in "Hdb_f"; simpl.
                       iDestruct "Hdb_f" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                       iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ drop_b
                                 (drop_p |-> primR Tbool 1$m (Vbool drop_b)))
                         with "Hdrop";
                         [intros ?; apply wp_op_local_bool_only; reflexivity |].
                       iSplit.
                       +++ iIntros (Hdrop_t) "Hdrop".
                           destruct (inc_drop_compacted_clause_preserves_inv F_orig kd_c cid lits_fin
                                       Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hllits_f Hiblits_f Hout_len (Hdrop_wit Hdrop_t))
                             as [Hinv_dr [Heq_dr _]].
                           iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone";
                             [reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |].
                           iIntros "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iApply (Hfinish_cid _ ch_c wk Hinv_dr (fun V => iff_trans (Heq_c V) (Heq_dr V))
                                     Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Htsz_ge Hch_true).
                           unfold kernel_rawR, dbR; simpl; iFrame "∗ #".
                       +++ iIntros (Hdrop_f) "Hdrop".
                           pose proof (Hcov_f Hdrop_f) as Hcov_wk.
                           destruct (ksi_active _ _ (kinv_sem _ _ Hinv_c) Hnu_c) as [Hpre_c [Hdb_ent_c _]].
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
                                     with "[$Hwk Hik Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]");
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
                               assert (Huns_orig_c : SatModel.unsatisfiable F_orig)
                                 by (intros Hsat_o; exact (Huns_c (InprocessingModel.pi_unsat_sound _ _ _ Hpre_c Hsat_o))).
                               pose proof (KernelInv_set_unsat_orig F_orig kd_c Hinv_c Huns_orig_c) as Hinv_uc.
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
                               unfold PostQ_sr.
                               iApply ("HQ" $! rp true 0 (kd_set_unsat kd_c)
                                         with "[%] Hst Hk Hpu Hal [Hkst Hm Hu Hc_rc Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext] Hrp").
                               ---- simpl; refine (conj Hinv_uc (conj Hmv_c (conj Hh_c (conj Ho_c (conj He_c
                                             (conj Hel_c (conj (fun Hbad => ltac:(congruence)) (conj (fun _ => conj eq_refl Hlvl_c)
                                             (conj (fun _ => conj eq_refl Huns_orig_c) (fun Hbad => ltac:(discriminate))))))))))).
                               ---- unfold kernel_rawR, coreR, dbR; simpl; iFrame.
                           *** iIntros (Hwk_nz) "Hwk". apply bool_decide_eq_false in Hwk_nz.
                               iApply (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (wk = 1))
                                         (wk_p |-> primR Tint 1$m (Vint wk))
                                         with "[$Hwk Hik Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]");
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hwk_ib | exact int_bound_1 | solve_cmp] |].
                               iSplit.
                               ---- iIntros (Hwk_1) "Hwk". apply bool_decide_eq_true in Hwk_1; subst wk.
                                    set (u := z_nth lits_fin off 0).
                                    assert (Hlk_u : lits_fin !! Z.to_nat off = Some u) by (apply lookup_lt_z_nth; lia).
                                    rewrite !(inc_z_slice_1 lits_fin off u Hoff_ge Hlk_u) in Hfor_f Hent_wk.
                                    inversion Hfor_f as [| x0_f l0_f [Hu_in Hu_a0] _]; subst x0_f l0_f.
                                    rewrite List.Forall_forall in Hcl_v.
                                    destruct (Hcl_v u Hu_in) as [Hvu Hel_u].
                                    destruct (inc_unit_compacted_clause_assign_preserves_inv F_orig kd_c cid u lits_fin
                                                Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hu_in Hu_a0 Hent_wk Hllits_f Hiblits_f Hout_len)
                                      as [Hinv_u [Heq_u _]].
                                    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hoff";
                                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_u |];
                                      iIntros (u_p) "Hk Hst Hkst Hplits Hllits Hoff Hu_l".
                                    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone";
                                      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |];
                                      iIntros "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone".
                                    iStep wp_decl_k_val with "Hm_k Hk Hst Hkst Hcore Hu_l";
                                      [discriminate | reflexivity | reflexivity | exact Hcwf_c | rewrite Hmv_c; exact Hvu |];
                                      iIntros (uv_p) "Hk Hst Hkst Hcore Hu_l Huv".
                                    iEval (rewrite (f_equal Vint Hu_a0)) in "Huv".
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
                                      [unfold c_c, core_assign_lit in *; simpl; lia |
                                       intros _; unfold c_c, core_assign_lit in *; simpl; lia |
                                       unfold kernel_rawR, dbR; simpl; iFrame "∗ #"].
                               ---- iIntros (Hwk_ne1) "Hwk". apply bool_decide_eq_false in Hwk_ne1.
                                    assert (Hwk_2 : 2 <= wk <= len) by lia.
                                    assert (Hout_sh : forall idx : Z,
                                      (0 <= idx < off \/ off + wk <= idx < db_c.(kdb_lits_cap)) ->
                                      lits_fin !! Z.to_nat idx = orig_lits !! Z.to_nat idx)
                                      by (intros idx Hbd; apply Hout_f; lia).
                                    destruct (inc_shorten_compacted_clause_preserves_inv F_orig kd_c cid wk lits_fin
                                                Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hwk_2 Hllits_f Hiblits_f Hout_sh Hincl_wk Hent_wk)
                                      as [Hinv_sh [Heq_sh _]].
                                    iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplen Hllen Hcid Hwk";
                                      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_len |];
                                      iIntros "Hk Hst Hkst Hplen Hllen Hcid Hwk".
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply (Hfinish_cid _ ch_c wk Hinv_sh (fun V => iff_trans (Heq_c V) (Heq_sh V))
                                              Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Htsz_ge Hch_true).
                                    unfold kernel_rawR, dbR; simpl; iFrame "∗ #".
                   --- intros rem_k'. unfold I_k.
                       iDestruct 1 as (ik wk drop_b lits_k (Hk_eq & Hk_b & Hwk_b & Hllits_k & Hiblits_k & Hout_k & Hfor_k & Hcov_k & Hdrop_wit))
                         "(#Hm_k & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hpu & Hal & Hkst & Hcore & Hheur & Hdb_k & Hwatch & Hocc & Hext & HQ)".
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
                                     with "[$Hlv Hik Hwk Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hsrc Hlit HQ]");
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
                                  clvl_p |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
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
                                  PostQ_sr)%I).
                               set (I_m := fun (rem_m : nat) =>
                                 (Exists (m_idx : Z) (dup_b drop_m : bool),
                                    [| m_idx = wk - Z.of_nat rem_m /\ 0 <= m_idx <= wk /\
                                       (drop_m = true ->
                                        exists x : Z, In x orig_cl /\ (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) /\
                                       (drop_m = false -> drop_b = false) /\
                                       (dup_b = true ->
                                        exists j : Z, 0 <= j < m_idx /\ z_nth lits_k (off + j) 0 = lit) |] **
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
                                         with "[Hm_loc Hnlit Hdup Hdrop Hlv Hlit Hsrc Hik Hwk Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hpu Hal Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
                               ---- unfold I_m, OutF_m.
                                    iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & _ & Hdrm_t & Hdrm_f & Hdup_t))
                                      "(#Hm_m & Hm_loc & Hnlit & Hdup & Hdrop & Hlit & Hwk & Hoff & Hst & Hk & Hkst & Hplits & Hllits & Hlv & Hsrc & Hik & Hlen & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hpu & Hal & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch & Hocc & Hext & HQ)".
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
                                         **** intros Hdrm0; pose proof (Hcov_k (Hdrm_f Hdrm0)) as Hcov_prev.
                                              rewrite Hsl_next Hpref_snoc; intros x Hx; apply in_app_or in Hx as [Hx_old | [<- | []]];
                                                [destruct (Hcov_prev x Hx_old) as [Hx_w | Hx_m1];
                                                   [left; apply in_or_app; left; exact Hx_w | right; exact Hx_m1] |
                                                 left; apply in_or_app; right; left; reflexivity].
                                    ++++ iIntros (Hndup) "Hdup".
                                         destruct dup_b; [clear Hndup | discriminate].
                                         destruct (Hdup_t eq_refl) as [j0 [Hj0 Hz_j0]].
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
                                         **** intros Hdrm0; pose proof (Hcov_k (Hdrm_f Hdrm0)) as Hcov_prev.
                                              rewrite Hpref_snoc; intros x Hx; apply in_app_or in Hx as [Hx_old | [<- | []]];
                                                [exact (Hcov_prev x Hx_old) | left; exact Hlit_in_wk].
                               ---- intros rem_m'. unfold I_m.
                                    iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & Hm_b & Hdrm_t & Hdrm_f & Hdup_t))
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
                                      (drop_m' = false -> drop_b = false) ->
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
                                        intros _; exists m_idx; exact (conj ltac:(lia) Heq_pl).
                                      - iIntros (Hne_pl) "[Hprev Hlit]".
                                        iStep (wp_stmt_op_local_const inc_tu _ "m"%pstring Badd) with "Hm_loc";
                                          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hm_ib | exact int_bound_1 | exact Hm1_ib | reflexivity |];
                                          iIntros "Hm_loc".
                                        iApply wp_block_nil.
                                        iApply (Kdel_int_elim prev_p prev);   [exact Logic.I | iFrame "Hprev"].
                                        iApply (Kdel_int_elim pp_p prev_pos); [exact Logic.I | iFrame "Hpp"].
                                        iApply Kloop_elim_normal. iNext.
                                        unfold I_m; iExists (m_idx + 1), dup_b, drop_m'; iFrame "∗ #"; iPureIntro.
                                        refine (conj ltac:(lia) (conj ltac:(lia) (conj Hdm'_t (conj Hdm'_f _)))).
                                        intros Hd; destruct (Hdup_t Hd) as [j [Hj Hz]]; exists j; exact (conj ltac:(lia) Hz). }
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
                                         iApply (HStep_dm
                                                   (fun _ => ex_intro _ lit (conj Hlit_in_orig (or_intror (eq_ind prev (fun z => In z orig_cl) Hprev_orig (-lit) Heq_pnl))))
                                                   (fun Hbad => ltac:(congruence))).
                                         iFrame "∗ #".
                                    ++++ iIntros (Hne_pnl) "[Hprev Hnlit]".
                                         assert (Hd_eq : drop_m' = drop_m) by (unfold drop_m'; rewrite Hne_pnl; reflexivity).
                                         iEval (rewrite -(f_equal Vbool Hd_eq)) in "Hdrop".
                                         iApply (HStep_dm (eq_ind_r (fun b => b = true -> _) Hdrm_t Hd_eq)
                                                          (eq_ind_r (fun b => b = false -> _) Hdrm_f Hd_eq)).
                                         iFrame "∗ #".
                               ---- unfold I_m, OutF_m. iExists 0, false, drop_b; iFrame "∗ #"; iPureIntro.
                                    refine (conj ltac:(lia) (conj ltac:(lia) (conj Hdrop_wit (conj (fun H => H) (fun Hbad => ltac:(discriminate)))))).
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
                               unfold I_k, dbR; simpl. iExists (ik + 1), wk, drop_b, lits_k; iFrame "∗ #"; iPureIntro.
                               refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                        (conj Hllits_k (conj Hiblits_k (conj Hout_k (conj _ (conj _ Hdrop_wit)))))))).
                               ---- rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                      intros x [Hx Ha0]; split; [apply in_or_app; left; exact Hx | exact Ha0].
                               ---- intros Hdr0; pose proof (Hcov_k Hdr0) as Hcov_prev.
                                    rewrite Hpref_snoc; intros x Hx; apply in_app_or in Hx as [Hx_old | [<- | []]];
                                      [exact (Hcov_prev x Hx_old) | right; exact Hal_m1].
                   --- unfold I_k; replace (db_replace_lits db_c orig_lits) with db_c
                         by (unfold orig_lits, db_replace_lits; destruct db_c; reflexivity).
                       unfold dbR; iExists 0, 0, false, orig_lits; iFrame "∗ #"; iPureIntro.
                       refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllits_c
                                (conj (dbwf_ib_lits _ _ _ Hdbwf_c) (conj (fun _ _ _ => eq_refl)
                                (conj _ (conj _ (fun Hbad => ltac:(discriminate)))))))))).
                       +++ rewrite z_slice_0; constructor.
                       +++ intros _ x Hx; rewrite z_slice_0 in Hx; contradiction.
                ** iIntros (Hg_nz) "Hgarb".
                   iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
                   iIntros "Hcid". iApply wp_block_nil.
                   iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_cid, kernel_rawR, dbR. iExists kd_c, (cid + 1), ch_c; iFrame "∗ #"; iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_c (conj Heq_c
                            (conj Hmv_c (conj Hnu_c (conj Hlvl_c (conj Hel_c
                            (conj Hh_c (conj Ho_c (conj He_c (conj Hnc_c (conj Htsz_ge Hch_true))))))))))))).
             ++ unfold I_cid; iExists kd_r, 0, false; iFrame "∗ #"; iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_r (conj Heq_r
                         (conj Hmv_r (conj Hnu_r (conj Hlvl_r (conj Hel_r
                         (conj Hh_r (conj Ho_r (conj He_r (conj Hnc_r (conj ltac:(lia) (fun Hb => ltac:(discriminate))))))))))))))).
          -- iExists false. iSplitR; [done|].
             iEval (unfold kernel_rawR, coreR) in "Hraw_r".
             iDestruct "Hraw_r" as "(Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)".
             iStep wp_stmt_k_rebuild_watches with "Hm_r Hk Hst Hkst Hm Hdb Hwatch";
               [reflexivity | rewrite Hmv_r; exact HN_b | exact (kinv_db _ _ Hinv_r) |
                exact (WatchWF_to_RawWF _ _ _ (kinv_watch _ _ Hinv_r)) |].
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
             assert (Hinv_fin : KernelInv F_orig kd_fin).
             { pose proof (kinv_core _ _ Hinv_r) as Hcwf_r.
               rewrite -Hnc_f in Hcwf_r, Hwwf_f.
               constructor; simpl;
                 [exact Hcwf_r | exact (kinv_heur _ _ Hinv_r) | exact Hdb_f |
                  exact Hwwf_f | rewrite Hcc_f Hlc_f; exact (kinv_occ _ _ Hinv_r) | exact (kinv_ext _ _ Hinv_r) |].
               constructor; simpl; [exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_r))|].
               intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_r) Hnu_r) as [Hpre_r [Hent_r _]].
               change (level0_unit_clauses (kd_core kd_r) ++ active_irred_clauses db_f) with (F_irred_of kd_fin).
               rewrite HF_fin; refine (conj Hpre_r (conj _ (reason_inv_level0 kd_fin Hcwf_r Hlvl_r))).
               intros j Hj Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj; rewrite (Hcl_f j Hj); exact (Hent_r j Hj Hgj). }
             unfold PostQ_sr.
             iApply ("HQ" $! rp false 0 kd_fin
                       with "[%] Hst Hk Hpu Hal [Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext] Hrp").
             ++ simpl; refine (conj Hinv_fin (conj Hmv_r (conj Hh_r (conj Ho_r (conj He_r
                         (conj Hel_r (conj (fun Hbad => ltac:(congruence)) (conj (fun _ => conj eq_refl Hlvl_r)
                         (conj (fun Hbad => ltac:(congruence)) _))))))))).
                intros _; refine (conj Hku_f (conj eq_refl (conj eq_refl (conj Hlvl_r (fun V => _))))).
                rewrite HF_fin; exact (Heq_r V).
             ++ unfold kernel_rawR, coreR; simpl; iFrame.
        * unfold I_rnd; iExists kd2, true, 0; iFrame "∗ #"; iPureIntro.
          pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv2)).
          refine (conj Hinv2 (conj _ (conj Hmv2 (conj Hnu2 (conj Hlvl2
                   (conj (fun v => eq_trans (Hel2 v) (Hel1 v))
                   (conj Hh2 (conj Ho2 (conj He2 (conj Hnc2 _)))))))))).
          -- intros V; rewrite -HF_bt; exact (Heq_irr2 V).
          -- split; [lia | split; [intros _; lia | split; [intros Hbad; lia | lia]]].
  Qed.

End AdvProbeSteppers.

(* ========================================================================== *)
(** ** 3. Pass 5: Backbone Computation (`wp_inc_backbone_round`)              *)
(* ========================================================================== *)

Definition sc_replace_lmark (sc : IncScratchData) (lm : list Z) : IncScratchData :=
  {| is_rephase_count := sc.(is_rephase_count);
     is_walk_rng      := sc.(is_walk_rng);
     is_next_rephase  := sc.(is_next_rephase);
     p_lmark := sc.(p_lmark); l_lmark := lm;
     p_work  := sc.(p_work);  l_work  := sc.(l_work);
     p_dom   := sc.(p_dom);   l_dom   := sc.(l_dom);
     p_bphs  := sc.(p_bphs);  l_bphs  := sc.(l_bphs);
     p_gt    := sc.(p_gt);    l_gt    := sc.(l_gt);
     p_g1    := sc.(p_g1);    l_g1    := sc.(l_g1);
     p_g2    := sc.(p_g2);    l_g2    := sc.(l_g2);
     p_g3    := sc.(p_g3);    l_g3    := sc.(l_g3) |}.

Lemma sc_replace_lmark_wf (N : Z) (sc : IncScratchData) (lm : list Z) :
  IncScratchWF N sc ->
  Z.of_nat (length lm) = 2 * N + 2 ->
  List.Forall (eq 0) lm ->
  IncScratchWF N (sc_replace_lmark sc lm).
Proof.
  intros Hwf Hlen Hzero; destruct Hwf; constructor; simpl; assumption.
Qed.

Definition idt_set_unsat_kd_sc
    (idt : IncData) (al' : Z) (sc' : IncScratchData) (kd' : KernelData) : IncData :=
  {| id_ctrl :=
       {| ic_kp              := idt.(id_ctrl).(ic_kp);
          ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
          ic_perm_unsat      := true;
          ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
          ic_assump_level    := al' |};
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := sc';
     id_kd      := kd' |}.

Lemma active_unsat_kd_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (sc' : IncScratchData) (kd' : KernelData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  KernelInv (F_kernel_active idt) kd' ->
  kd'.(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) ->
  kd'.(kd_core).(kc_unsat) = true ->
  kd'.(kd_core).(kc_level) = 0 ->
  IncScratchWF idt.(id_kd).(kd_core).(kc_max_var) sc' ->
  IncActiveInv F_Added C_pending CB_pending (idt_set_unsat_kd_sc idt 0 sc' kd').
Proof.
  intros Hact Hpu0 Hkinv' Hmv' Hku' Hlvl0' Hsc'.
  unfold F_kernel_active in Hkinv'; rewrite Hpu0 in Hkinv'.
  pose proof (ksi_unsat _ _ (kinv_sem _ _ Hkinv') Hku') as Huns_fin.
  pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0) as Heq_add.
  assert (Huns_add : SatModel.unsatisfiable F_Added)
    by (intros [V HV]; apply Huns_fin; exists V; exact (proj1 (Heq_add V) HV)).
  pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv')) as HN_b.
  pose proof (cwf_lvl_bnd  _ _ (kinv_core _ _ Hkinv')) as Hlvl_b.
  assert (Hkd_eq : kd' = kd_set_unsat kd')
    by (unfold kd_set_unsat, core_set_unsat_true; destruct kd' as [c ? ? ? ? ?]; destruct c; simpl in *; subst; reflexivity).
  assert (Hic' : IncCtrlWF kd'.(kd_core).(kc_max_var) (idt_set_unsat_kd_sc idt 0 sc' kd').(id_ctrl)).
  { constructor; simpl; [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)) | lia]. }
  constructor; simpl;
    try exact (iai_synced _ _ _ _ Hact);
    try lia;
    try exact Hic';
    try (rewrite Hmv'; exact (iai_orig _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_prot _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_query _ _ _ _ Hact));
    try (rewrite Hmv'; exact Hsc');
    try exact (iai_abuf_sem _ _ _ _ Hact);
    try exact (iai_cbld_sem _ _ _ _ Hact).
  - unfold F_kernel_active; simpl.
    rewrite Hkd_eq; exact (KernelInv_set_unsat_singleton_nil _ _ Hkinv').
  - intros _; exact Hku'.
  - split; [intros _; exact Huns_add | intros Hbad; discriminate].
  - cbv zeta; simpl; rewrite Hmv'.
    destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
    refine (conj Hp1 (conj (fun Hbad => _) (conj Hp3 (conj Hp4 Hp5)))); discriminate.
Qed.

Lemma model_lit_index_pos_neg_pair (v : Z) :
  1 <= v ->
  CdclModel.model_lit_index v    = 2 * (v - 1) /\
  CdclModel.model_lit_index (-v) = 2 * (v - 1) + 1.
Proof.
  intros Hv.
  unfold CdclModel.model_lit_index.
  replace (0 <? v)  with true  by (symmetry; apply Z.ltb_lt; lia).
  replace (0 <? -v) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (Z.abs (-v)) with v by lia.
  split; lia.
Qed.

Lemma lmark_all_zero_from_lookup (N : Z) (lm : list Z) :
  0 <= N ->
  Z.of_nat (length lm) = 2 * N + 2 ->
  (forall idx : Z, 0 <= idx < 2 * N -> lm !! Z.to_nat idx = Some 0) ->
  lm !! Z.to_nat (2 * N) = Some 0 ->
  lm !! Z.to_nat (2 * N + 1) = Some 0 ->
  List.Forall (eq 0) lm.
Proof.
  intros HN Hlen Hlow Ht0 Ht1.
  apply List.Forall_forall; intros x Hx.
  apply In_iff_lookup in Hx as [i Hi].
  pose proof (lookup_lt_Some _ _ _ Hi) as Hi_lt.
  assert (Hiz : 0 <= Z.of_nat i < 2 * N + 2) by lia.
  replace i with (Z.to_nat (Z.of_nat i)) in Hi by lia.
  destruct (Z_lt_ge_dec (Z.of_nat i) (2 * N)) as [Hlt | Hge].
  - rewrite (Hlow (Z.of_nat i) ltac:(lia)) in Hi; injection Hi as <-; reflexivity.
  - destruct (Z.eq_dec (Z.of_nat i) (2 * N)) as [Heq0 | Hne0].
    + rewrite Heq0 Ht0 in Hi; injection Hi as <-; reflexivity.
    + replace (Z.of_nat i) with (2 * N + 1) in Hi by lia.
      rewrite Ht1 in Hi; injection Hi as <-; reflexivity.
Qed.

Lemma level0_bump_decide_neg_decisions (nc : Z) (c0 : CoreData) (dlit : Z) :
  CoreWF nc c0 ->
  c0.(kc_level) = 0 ->
  CdclModel.valid_lit_n c0.(kc_max_var) dlit ->
  elim_of_core c0 (SatModel.lit_var dlit) = false ->
  assign_of_core c0 dlit = 0 ->
  let c_dec := core_assign_lit (core_bump_level c0) dlit (-1) in
  c_dec.(kc_level) = 1 /\
  neg_decisions_up_to c_dec 1 = [-dlit] /\
  level0_trail_lits c_dec = level0_trail_lits c0.
Proof.
  intros Hcwf Hlvl0 Hvd Held Had0 c_dec.
  pose proof (cwf_vars_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf);
  pose proof (cwf_len_trail _ _ Hcwf); pose proof (cwf_len_control _ _ Hcwf);
  pose proof (cwf_len_vlevel _ _ Hcwf); pose proof (CdclModel.valid_lit_n_var _ _ Hvd).
  pose proof (cwf_unassigned_room _ _ _ Hcwf Hvd Held Had0) as Hroom.
  split; [unfold c_dec, core_assign_lit, core_bump_level; simpl; lia|].
  split.
  - unfold neg_decisions_up_to, c_dec, control_of_core, core_assign_lit, core_bump_level; simpl.
    rewrite Hlvl0; simpl.
    rewrite z_nth_insert_eq; [|lia].
    rewrite z_nth_insert_eq; [reflexivity | lia].
  - assert (Htr : trail_list c_dec = trail_list c0 ++ [dlit]).
    { unfold trail_list, c_dec, core_assign_lit, core_bump_level; simpl.
      replace (Z.to_nat (c0.(kc_trail_sz) + 1)) with (S (Z.to_nat c0.(kc_trail_sz))) by lia.
      rewrite (take_S_lookup_Z _ (Z.to_nat c0.(kc_trail_sz)) dlit);
        [|apply list_lookup_insert_eq; lia].
      rewrite take_insert_ge; [reflexivity | lia]. }
    unfold level0_trail_lits; rewrite Htr filter_app.
    assert (Hv0 : Z.eqb (vlevel_of_core c_dec (SatModel.lit_var dlit)) 0 = false).
    { unfold vlevel_of_core, c_dec, core_assign_lit, core_bump_level, SatModel.lit_var in *; simpl.
      replace ((1 <=? Z.abs dlit) && (Z.abs dlit <=? kc_max_var c0)) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      rewrite z_nth_insert_eq; [apply Z.eqb_neq; lia | lia]. }
    simpl; rewrite Hv0 app_nil_r.
    apply filter_ext_in; intros q Hq.
    unfold trail_list in Hq; apply In_iff_lookup in Hq as [idx Hidx].
    apply lookup_take_Some in Hidx as [Hlk_q Hidx_lt].
    destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
      as [tq [Hlk_tq [Hvtq [_ [Ha_tq _]]]]].
    rewrite Nat2Z.id Hlk_q in Hlk_tq; injection Hlk_tq as <-.
    assert (Hne_var : SatModel.lit_var q <> SatModel.lit_var dlit).
    { intros Heq_v.
      destruct (InprocessingModel.lit_var_eq_cases q dlit (proj1 Hvtq) (proj1 Hvd) Heq_v)
        as [-> | ->]; [congruence|].
      destruct (cwf_vals_sym _ _ Hcwf dlit Hvd) as [_ Hsy]; lia. }
    pose proof (CdclModel.valid_lit_n_var _ _ Hvtq).
    unfold vlevel_of_core, c_dec, core_assign_lit, core_bump_level, SatModel.lit_var in *; simpl.
    destruct ((1 <=? Z.abs q) && (Z.abs q <=? kc_max_var c0)); [|reflexivity].
    rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Section BackboneRoundProof.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `x = y + c;` (local variable plus `int` constant): *)
  Local Lemma wp_stmt_set_local_var_add_const (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (old_z zy c res : Z) :
    _local ρ x = px ->
    _local ρ y = py ->
    int_bound zy -> int_bound c -> int_bound res ->
    res = zy + c ->
    px |-> primR Tint 1$m (Vint old_z) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint res) -*
     py |-> primR Tint qy$m (Vint zy) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop Badd (Ecast Cl2r (Evar y Tint)) (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hly Hzy Hc Hr Heq.
    iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z res
              (py |-> primR Tint qy$m (Vint zy))
              with "[$Hx $Hy Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | | iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr.
    apply (wp_op_bin_int inc_tu ρ Badd _ _ zy c res _);
      [reflexivity | reflexivity | exact Hzy | exact Hc | exact Hr | exact Heq | |
       intros K2; apply wp_op_int_ft; exact Hc].
    intros K1. iIntros "[[Hx Hy] HK1]".
    iApply (wp_op_local_int with "[$Hy Hx HK1]"); [exact Hly|].
    iIntros "Hy". iApply ("HK1" with "[%] [$Hx $Hy]"); exact (ft_nop_id inc_tu).
  Qed.

  (** Parameterized `while (v_nm <= mv)` loop filling `lit_mark_buf[lit_index(±v)] = fill_v`
      for `v = 1 .. mv` (shared by init loop, UNSAT early-exit clear loop, and normal clear loop!): *)
  Local Lemma wp_lmark_fill_vars_loop (ρ : region)
      (v_nm neg_nm s0_nm s1_nm mv_nm val_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this kp lmark_p v_p mv_p val_p : ptr)
      (N fill_v : Z) (lm0 : list Z) :
    _this ρ = this ->
    _local ρ v_nm   = v_p ->
    _local ρ mv_nm  = mv_p ->
    _local ρ val_nm = val_p ->
    neg_nm <> v_nm -> neg_nm <> mv_nm -> neg_nm <> val_nm ->
    s0_nm  <> v_nm -> s0_nm  <> mv_nm -> s0_nm  <> val_nm -> s0_nm <> neg_nm ->
    s1_nm  <> v_nm -> s1_nm  <> mv_nm -> s1_nm  <> val_nm -> s1_nm <> neg_nm -> s1_nm <> s0_nm ->
    0 <= N <= MAX_KERNEL_VARS ->
    int_bound fill_v ->
    Z.of_nat (length lm0) = 2 * N + 2 ->
    List.Forall int_bound lm0 ->
    lm0 !! Z.to_nat (2 * N) = Some 0 ->
    lm0 !! Z.to_nat (2 * N + 1) = Some 0 ->
    denoteModule inc_tu **
    v_p   |-> primR Tint 1$m (Vint 1) **
    mv_p  |-> primR Tint 1$m (Vint N) **
    val_p |-> primR Tint 1$m (Vint fill_v) **
    this  |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lmark_p) **
    int_arrR 1 lmark_p lm0 **
    kp |-> structR kernel_cls 1$m **
    (Forall lm' : list Z,
       [| Z.of_nat (length lm') = 2 * N + 2 /\
          List.Forall int_bound lm' /\
          (forall idx : Z, 0 <= idx < 2 * N -> lm' !! Z.to_nat idx = Some fill_v) /\
          lm' !! Z.to_nat (2 * N) = Some 0 /\
          lm' !! Z.to_nat (2 * N + 1) = Some 0 |] -*
       v_p   |-> primR Tint 1$m (Vint (N + 1)) -*
       mv_p  |-> primR Tint 1$m (Vint N) -*
       val_p |-> primR Tint 1$m (Vint fill_v) -*
       this  |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lmark_p) -*
       int_arrR 1 lmark_p lm' -*
       kp |-> structR kernel_cls 1$m -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None (Ebinop Ble (Ecast Cl2r (Evar v_nm Tint)) (Ecast Cl2r (Evar mv_nm Tint)) Tbool)
             (Sseq [Sdecl [Dvar neg_nm Tint (Some (Eunop Uminus (Ecast Cl2r (Evar v_nm Tint)) Tint))];
                    Sdecl [Dvar s0_nm Tint (Some (Emember_call true (inl (fn_lit_index, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) k_expr [Ecast Cl2r (Evar v_nm Tint)]))];
                    Sdecl [Dvar s1_nm Tint (Some (Emember_call true (inl (fn_lit_index, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) k_expr [Ecast Cl2r (Evar neg_nm Tint)]))];
                    Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "lit_mark_buf") false (Tptr Tint))) (Ecast Cl2r (Evar s0_nm Tint)) Tint) (Ecast Cl2r (Evar val_nm Tint)) Tint);
                    Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "lit_mark_buf") false (Tptr Tint))) (Ecast Cl2r (Evar s1_nm Tint)) Tint) (Ecast Cl2r (Evar val_nm Tint)) Tint);
                    Sexpr (Eassign (Evar v_nm Tint) (Ebinop Badd (Ecast Cl2r (Evar v_nm Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlv Hlmv Hlval Hn_v Hn_mv Hn_val Hs0_v Hs0_mv Hs0_val Hs0_n
           Hs1_v Hs1_mv Hs1_val Hs1_n Hs1_s0 HN Hfv_ib Hlen0 Hib0 Ht0_0 Ht1_0.
    assert (HN_ib  : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iIntros "(#Hmod & Hv & Hmv & Hval & Hst & Hk & Hplm & Hllm & Hkst & Hnext)".
    set (I_fl := fun (rem : nat) =>
      (Exists (v : Z) (lm : list Z),
         [| v = N + 1 - Z.of_nat rem /\ 1 <= v <= N + 1 /\
            Z.of_nat (length lm) = 2 * N + 2 /\
            List.Forall int_bound lm /\
            (forall idx : Z, 0 <= idx < 2 * (v - 1) -> lm !! Z.to_nat idx = Some fill_v) /\
            lm !! Z.to_nat (2 * N) = Some 0 /\
            lm !! Z.to_nat (2 * N + 1) = Some 0 |] **
         denoteModule inc_tu **
         v_p   |-> primR Tint 1$m (Vint v) **
         mv_p  |-> primR Tint 1$m (Vint N) **
         val_p |-> primR Tint 1$m (Vint fill_v) **
         this  |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lmark_p) **
         int_arrR 1 lmark_p lm **
         kp |-> structR kernel_cls 1$m **
         (Forall lm' : list Z,
            [| Z.of_nat (length lm') = 2 * N + 2 /\
               List.Forall int_bound lm' /\
               (forall idx : Z, 0 <= idx < 2 * N -> lm' !! Z.to_nat idx = Some fill_v) /\
               lm' !! Z.to_nat (2 * N) = Some 0 /\
               lm' !! Z.to_nat (2 * N + 1) = Some 0 |] -*
            v_p |-> primR Tint 1$m (Vint (N + 1)) -*
            mv_p |-> primR Tint 1$m (Vint N) -*
            val_p |-> primR Tint 1$m (Vint fill_v) -*
            this |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lmark_p) -*
            int_arrR 1 lmark_p lm' -*
            kp |-> structR kernel_cls 1$m -*
            wp_block inc_tu ρ ss K))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_fl (Z.to_nat N)
              with "[Hv Hmv Hval Hst Hk Hplm Hllm Hkst Hnext]").
    - unfold I_fl.
      iDestruct 1 as (v lm (Hv_eq & _ & Hlen & Hib & Hpref & Ht0 & Ht1))
        "(#Hm_f & Hv & Hmv & Hval & Hst & Hk & Hplm & Hllm & Hkst & Hnext)".
      replace v with (N + 1) in * by lia.
      replace (2 * (N + 1 - 1)) with (2 * N) in Hpref by lia.
      iStep (wp_cmp_locals inc_tu _ Ble v_nm mv_nm v_p mv_p 1 1 (N + 1) N false)
        with "Hv Hmv";
        [exact Hlv | exact Hlmv | exact HN1_ib | exact HN_ib | solve_cmp |].
      iIntros (ft Hft) "[Hv Hmv]". iSplitR; [done|].
      iApply ("Hnext" $! lm with "[%] Hv Hmv Hval Hst Hk Hplm Hllm Hkst").
      exact (conj Hlen (conj Hib (conj Hpref (conj Ht0 Ht1)))).
    - intros rem'. unfold I_fl.
      iDestruct 1 as (v lm (Hv_eq & Hv_b & Hlen & Hib & Hpref & Ht0 & Ht1))
        "(#Hm_f & Hv & Hmv & Hval & Hst & Hk & Hplm & Hllm & Hkst & Hnext)".
      assert (Hv_le : 1 <= v <= N) by lia.
      assert (Hv_ib  : int_bound v)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hnv_ib : int_bound (-v))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      destruct (model_lit_index_pos_neg_pair v (proj1 Hv_le)) as [Hs0_eq Hs1_eq].
      set (s0 := CdclModel.model_lit_index v) in *.
      set (s1 := CdclModel.model_lit_index (-v)) in *.
      destruct (lookup_lt_is_Some_2 lm (Z.to_nat s0) ltac:(lia)) as [old0 Hlk_s0].
      assert (Hlk_s1 : (<[Z.to_nat s0 := fill_v]> lm) !! Z.to_nat s1 = Some (z_nth lm s1 0)).
      { rewrite list_lookup_insert_ne; [apply lookup_lt_z_nth; lia | lia]. }
      iStep (wp_cmp_locals inc_tu _ Ble v_nm mv_nm v_p mv_p 1 1 v N true)
        with "Hv Hmv";
        [exact Hlv | exact Hlmv | exact Hv_ib | exact HN_ib | solve_cmp |].
      iIntros (ft Hft) "[Hv Hmv]". iExists true. iSplitR; [done|].
      iStep wp_decl_int_neg_var with "Hv";
        [exact Hn_v | exact Hlv | exact Hv_ib | exact Hnv_ib |];
        iIntros (nv_p) "Hv Hnv".
      assert (Hlv1 : _local (Rbind neg_nm nv_p ρ) v_nm = v_p)
        by exact (local_Rbind_ne ρ neg_nm v_nm nv_p v_p Hn_v Hlv).
      iStep wp_decl_k_lit_index with "Hm_f Hk Hst Hkst Hv";
        [exact Hs0_v | exact Hth | exact Hlv1 | unfold MAX_KERNEL_VARS in *; lia |];
        iIntros (s0_p) "Hk Hst Hkst Hv Hs0".
      assert (Hlnv2 : _local (Rbind s0_nm s0_p (Rbind neg_nm nv_p ρ)) neg_nm = nv_p)
        by (apply local_Rbind_ne; [exact Hs0_n | unfold _local; cbn [get_location]; case_decide; [reflexivity | congruence]]).
      iStep wp_decl_k_lit_index with "Hm_f Hk Hst Hkst Hnv";
        [exact Hs1_n | exact Hth | exact Hlnv2 | unfold MAX_KERNEL_VARS in *; lia |];
        iIntros (s1_p) "Hk Hst Hkst Hnv Hs1".
      set (ρ3 := Rbind s1_nm s1_p (Rbind s0_nm s0_p (Rbind neg_nm nv_p ρ))).
      assert (Hls0_3 : _local ρ3 s0_nm = s0_p)
        by (unfold ρ3; apply local_Rbind_ne; [exact Hs1_s0 | unfold _local; cbn [get_location]; case_decide; [reflexivity | congruence]]).
      assert (Hls1_3 : _local ρ3 s1_nm = s1_p)
        by (unfold ρ3, _local; cbn [get_location]; case_decide; [reflexivity | congruence]).
      assert (Hlval_3 : _local ρ3 val_nm = val_p)
        by (unfold ρ3; repeat (apply local_Rbind_ne; [assumption|]); exact Hlval).
      assert (Hlv_3 : _local ρ3 v_nm = v_p)
        by (unfold ρ3; repeat (apply local_Rbind_ne; [assumption|]); exact Hlv).
      iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hplm Hllm Hst Hs0 Hval";
        [exact cadical_inc_tu_cpp17 | exact Hth | exact Hls0_3 | exact Hlval_3 | lia | exact Hlk_s0 |];
        iIntros "Hplm Hllm Hst Hs0 Hval".
      iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hplm Hllm Hst Hs1 Hval";
        [exact cadical_inc_tu_cpp17 | exact Hth | exact Hls1_3 | exact Hlval_3 | lia | exact Hlk_s1 |];
        iIntros "Hplm Hllm Hst Hs1 Hval".
      iStep (wp_stmt_op_local_const inc_tu _ v_nm Badd) with "Hv";
        [exact cadical_inc_tu_cpp17 | exact Hlv_3 | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |];
        iIntros "Hv".
      iApply wp_block_nil.
      iApply (Kdel_int_elim s1_p s1);     [exact Logic.I | iFrame "Hs1"].
      iApply (Kdel_int_elim s0_p s0);     [exact Logic.I | iFrame "Hs0"].
      iApply (Kdel_int_elim nv_p (-v));   [exact Logic.I | iFrame "Hnv"].
      iApply Kloop_elim_normal. iNext.
      set (lm' := <[Z.to_nat s1 := fill_v]> (<[Z.to_nat s0 := fill_v]> lm)).
      unfold I_fl. iExists (v + 1), lm'; iFrame "∗ #"; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj (ltac:(unfold lm'; rewrite !length_insert; exact Hlen))
               (conj (Forall_insert_Z _ _ _ _ (Forall_insert_Z _ _ _ _ Hib Hfv_ib) Hfv_ib) (conj _ (conj _ _)))))).
      + intros idx Hidx; unfold lm'.
        destruct (Z.eq_dec idx s1) as [-> | Hne1];
          [apply list_lookup_insert_eq; rewrite length_insert; lia |].
        rewrite list_lookup_insert_ne; [|lia].
        destruct (Z.eq_dec idx s0) as [-> | Hne0];
          [apply list_lookup_insert_eq; lia |].
        rewrite list_lookup_insert_ne; [apply Hpref; lia | lia].
      + unfold lm'; rewrite !list_lookup_insert_ne; [exact Ht0 | lia..].
      + unfold lm'; rewrite !list_lookup_insert_ne; [exact Ht1 | lia..].
    - unfold I_fl. iExists 1, lm0; iFrame "∗ #"; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj Hlen0 (conj Hib0 (conj (fun idx Hidx => ltac:(lia)) (conj Ht0_0 Ht1_0)))))).
  Qed.

  (** Pass 5: `IncrementalKernel::backbone_round()` (`src/incremental_kernel.cpp:2153-2255`): *)
  Theorem wp_inc_backbone_round (this : ptr)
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
    |-- wp_method inc_tu m_inc_backbone [this] Q.
  Proof.
    set (N   := idt.(id_kd).(kd_core).(kc_max_var)).
    set (kp  := idt.(id_ctrl).(ic_kp)).
    set (sc0 := idt.(id_scratch)).
    set (F0  := F_kernel_active idt).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_bb := Qp) end.
    unfold m_inc_backbone.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & (_ & ([Hraw0 %Hact0] & HQ)))".
    pose proof (iai_kernel  _ _ _ _ Hact0) as Hkinv0; fold F0 in Hkinv0.
    pose proof (iai_scratch _ _ _ _ Hact0) as Hscwf0; fold N sc0 in Hscwf0.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv0)) as HN_b; fold N in HN_b.
    assert (Hnu0_pu0 : idt.(id_kd).(kd_core).(kc_unsat) = false -> idt.(id_ctrl).(ic_perm_unsat) = false).
    { intros Hnu0; destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu; [|reflexivity].
      pose proof (iai_perm_sync _ _ _ _ Hact0 Hpu); congruence. }
    unfold inc_rawR, incCtrlR.
    iDestruct "Hraw0" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & Hkraw0)".
    fold kp sc0.
    (* 1. `simplify_root();` *)
    iApply (wp_stmt_inc_mcall0_void _ fn_inc_simplify_root m_inc_simplify_root _ _ this 1
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
               this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
               kernel_rawR kp 1 idt.(id_kd))
              (Exists (pu1 : bool) (al1 : Z) (kd1 : KernelData),
                 [| KernelInv F0 kd1 /\
                    kd1.(kd_core).(kc_max_var) = N /\
                    kd1.(kd_heur) = idt.(id_kd).(kd_heur) /\
                    kd1.(kd_occ)  = idt.(id_kd).(kd_occ) /\
                    kd1.(kd_ext)  = idt.(id_kd).(kd_ext) /\
                    (forall v : Z, elim_of_core kd1.(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) /\
                    (idt.(id_kd).(kd_core).(kc_unsat) = true -> pu1 = true /\ al1 = idt.(id_ctrl).(ic_assump_level) /\ kd1 = idt.(id_kd)) /\
                    (idt.(id_kd).(kd_core).(kc_unsat) = false -> al1 = 0 /\ kd1.(kd_core).(kc_level) = 0) /\
                    (kd1.(kd_core).(kc_unsat) = true -> pu1 = true /\ SatModel.unsatisfiable F0) /\
                    (kd1.(kd_core).(kc_unsat) = false ->
                     idt.(id_kd).(kd_core).(kc_unsat) = false /\
                     pu1 = false /\ al1 = 0 /\ kd1.(kd_core).(kc_level) = 0 /\
                     InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd1)) |] **
                 this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                 this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu1) **
                 this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al1) **
                 kernel_rawR kp 1 kd1)
              with "[$Hmod $Hst $Hk $Hpu $Hal $Hkraw0 Hvc Hac Horig Hprot Hqry Hscr HQ]");
      [reflexivity | exact m_inc_simplify_root_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & (Hk & Hpu & Hal & Hkraw0) & HQm)".
      iApply (wp_inc_simplify_root_raw this kp F0 idt.(id_ctrl).(ic_perm_unsat) idt.(id_ctrl).(ic_assump_level) idt.(id_kd) Qm
                Hkinv0 (iai_perm_sync _ _ _ _ Hact0) Hnu0_pu0
                with "[$Hst $Hk $Hpu $Hal $Hkraw0 HQm]").
      iIntros (rp pu1 al1 kd1 Hp1) "Hst Hk Hpu Hal Hkraw1 Hrp".
      iApply ("HQm" with "[$Hst $Hk $Hpu $Hal $Hkraw1] Hrp"); iPureIntro; exact Hp1. }
    iIntros "(%pu1 & %al1 & %kd1 & (%Hinv1 & %Hmv1 & %Hh1 & %Ho1 & %He1 & %Hel1 & %Hu0_1 & %Hal0_1 & %Hu1 & %Hnu1) & Hst & Hk & Hpu & Hal & Hkraw1)".
    (* 2. `bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
    iEval (unfold kernel_rawR, coreR) in "Hkraw1".
    iDestruct "Hkraw1" as "(Hkst & (Hm & Hku & Hc_r1) & Hk_r1)".
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
    iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ kd1.(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool kd1.(kd_core).(kc_unsat))))
      with "Hku0";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (Hku1_t) "Hku0".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      assert (Hact_u1 : IncActiveInv F_Added C_pending CB_pending (idt_set_unsat_kd_sc idt al1 sc0 kd1)).
      { destruct (idt.(id_kd).(kd_core).(kc_unsat)) eqn:Hku0_b.
        - destruct (Hu0_1 eq_refl) as [_ [-> ->]].
          exact (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt Hact0 Hku0_b).
        - destruct (Hal0_1 eq_refl) as [-> Hlvl1_u].
          exact (active_unsat_kd_preserves_inv F_Added C_pending CB_pending idt sc0 kd1
                   Hact0 (Hnu0_pu0 eq_refl) Hinv1 Hmv1 Hku1_t Hlvl1_u Hscwf0). }
      unfold PostQ_bb.
      iApply ("HQ" $! rp (idt_set_unsat_kd_sc idt al1 sc0 kd1)
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r1 Hk_r1] Hrp").
      + simpl; rewrite Hh1; refine (conj Hmv1 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj (fun _ => conj eq_refl Hku1_t) (fun Hbad => ltac:(congruence))))))))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u1.
    - iIntros (Hku1_f) "Hku0".
      destruct (Hnu1 Hku1_f) as (Hku0_f & Hpu1_f & Hal1_0 & Hlvl1_0 & Heq1).
      pose proof (Hnu0_pu0 Hku0_f) as Hpu0_f.
      subst pu1 al1.
      (* 3. `int zero = 0; int one = 1; int mv = k->max_var; int budget = 128; int v = 1;` *)
      assert (HN_ib    : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (HN1_ib   : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (H128_ib  : int_bound 128)     by (unfold int_bound; lia).
      assert (Hlen_lm0 : Z.of_nat (length sc0.(l_lmark)) = 2 * N + 2)
        by exact (iswf_len_lmark _ _ Hscwf0).
      assert (Hzero_lm0 : List.Forall (eq 0) sc0.(l_lmark))
        by exact (iswf_lmark_zero _ _ Hscwf0).
      assert (Hib_lm0 : List.Forall int_bound sc0.(l_lmark))
        by (eapply List.Forall_impl; [|exact Hzero_lm0]; intros x <-; exact int_bound_0).
      assert (Ht0_lm0 : sc0.(l_lmark) !! Z.to_nat (2 * N) = Some 0).
      { pose proof (Forall_z_nth _ sc0.(l_lmark) (2 * N) 0 Hzero_lm0 ltac:(lia)) as Hz; simpl in Hz.
        rewrite Hz; apply lookup_lt_z_nth; lia. }
      assert (Ht1_lm0 : sc0.(l_lmark) !! Z.to_nat (2 * N + 1) = Some 0).
      { pose proof (Forall_z_nth _ sc0.(l_lmark) (2 * N + 1) 0 Hzero_lm0 ltac:(lia)) as Hz; simpl in Hz.
        rewrite Hz; apply lookup_lt_z_nth; lia. }
      iEval (unfold incScratchR) in "Hscr".
      iDestruct "Hscr" as "(Hrc & Hrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (zero_p) "Hzero".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p)  "Hone".
      iEval (rewrite (f_equal Vint Hmv1)) in "Hm".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|]; iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
      iEval (rewrite -(f_equal Vint Hmv1)) in "Hm".
      iApply (wp_decl_int_const inc_tu); [exact H128_ib|];   iIntros (bud_p) "Hbud".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (v_p) "Hv".
      (* 4. Init loop: `while (v <= mv) { ... lit_mark_buf[s0] = one; lit_mark_buf[s1] = one; v = v + 1; }` *)
      iApply (wp_lmark_fill_vars_loop _ "v"%pstring "neg_v"%pstring "s0"%pstring "s1"%pstring "mv"%pstring "one"%pstring
                _ _ this kp sc0.(p_lmark) v_p mv_p one_p N 1 sc0.(l_lmark)
                with "[$Hmod $Hv $Hmv_l $Hone $Hst $Hk $Hplm $Hllm $Hkst Hzero Hbud Hku0 Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnreph Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hm Hku Hc_r1 Hk_r1 HQ]");
        [reflexivity | reflexivity | reflexivity | reflexivity |
         discriminate | discriminate | discriminate |
         discriminate | discriminate | discriminate | discriminate |
         discriminate | discriminate | discriminate | discriminate | discriminate |
         exact HN_b | exact int_bound_1 | exact Hlen_lm0 | exact Hib_lm0 | exact Ht0_lm0 | exact Ht1_lm0 |].
      iIntros (lm_init (Hlen_lmi & Hib_lmi & _ & Ht0_lmi & Ht1_lmi)) "Hv Hmv_l Hone Hst Hk Hplm Hllm Hkst".
      (* 5. `v = 1;` *)
      iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring) with "Hv";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
      iAssert (kernel_rawR kp 1 kd1) with "[Hkst Hm Hku Hc_r1 Hk_r1]" as "Hkraw1".
      { unfold kernel_rawR, coreR; iFrame. }
      set (OutF_bb :=
        (ku0_p |-> primR Tbool 1$m (Vbool false) **
         this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
         this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
         incOrigR this 1 idt.(id_orig) **
         incProtR this 1 idt.(id_prot) **
         incQueryR this 1 idt.(id_query) **
         this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_rephase_count)) **
         this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_walk_rng)) **
         this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_next_rephase)) **
         this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_work)) **
         this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_dom)) **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g3)) **
         int_arrR 1 sc0.(p_work) sc0.(l_work) **
         int_arrR 1 sc0.(p_dom)  sc0.(l_dom) **
         int_arrR 1 sc0.(p_bphs) sc0.(l_bphs) **
         int_arrR 1 sc0.(p_gt)   sc0.(l_gt) **
         int_arrR 1 sc0.(p_g1)   sc0.(l_g1) **
         int_arrR 1 sc0.(p_g2)   sc0.(l_g2) **
         int_arrR 1 sc0.(p_g3)   sc0.(l_g3) **
         PostQ_bb)%I).
      (* 6. Main probing loop: `while (v <= mv)` *)
      set (I_bb := fun (rem_v : nat) =>
        (Exists (kd_v : KernelData) (lm_v : list Z) (v budget : Z),
           [| 1 <= v <= N + 1 /\ 0 <= budget <= 128 /\
              (rem_v = 0%nat -> v = N + 1) /\
              N + 1 - v <= Z.of_nat rem_v /\
              KernelInv F0 kd_v /\
              InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_v) /\
              kd_v.(kd_core).(kc_max_var) = N /\
              kd_v.(kd_core).(kc_unsat)   = false /\
              kd_v.(kd_core).(kc_level)   = 0 /\
              (forall u : Z, elim_of_core kd_v.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) /\
              kd_v.(kd_heur) = idt.(id_kd).(kd_heur) /\
              kd_v.(kd_occ)  = idt.(id_kd).(kd_occ) /\
              kd_v.(kd_ext)  = idt.(id_kd).(kd_ext) /\
              Z.of_nat (length lm_v) = 2 * N + 2 /\
              List.Forall int_bound lm_v /\
              lm_v !! Z.to_nat (2 * N) = Some 0 /\
              lm_v !! Z.to_nat (2 * N + 1) = Some 0 |] **
           denoteModule inc_tu **
           v_p    |-> primR Tint 1$m (Vint v) **
           bud_p  |-> primR Tint 1$m (Vint budget) **
           mv_p   |-> primR Tint 1$m (Vint N) **
           one_p  |-> primR Tint 1$m (Vint 1) **
           zero_p |-> primR Tint 1$m (Vint 0) **
           this   |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
           this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
           this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
           this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
           int_arrR 1 sc0.(p_lmark) lm_v **
           kernel_rawR kp 1 kd_v **
           OutF_bb)%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_bb (S (Z.to_nat N))
                with "[Hv Hbud Hmv_l Hone Hzero Hst Hk Hpu Hal Hplm Hllm Hkraw1 Hku0 Hvc Hac Horig Hprot Hqry Hrc Hrng Hnreph Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 HQ]").
      + (* Base `rem_v = 0` (`v = N + 1`): clear `lit_mark_buf` and return *)
        unfold I_bb, OutF_bb, PostQ_bb.
        iDestruct 1 as (kd_v lm_v v budget (Hv_b & Hbud_b & Hr0 & _ & Hinv_v & Heq_v & Hmv_v & Hnu_v & Hlvl_v & Hel_v & Hh_v & Ho_v & He_v & Hlen_lmv & Hib_lmv & Ht0_lmv & Ht1_lmv))
          "(#Hm_v & Hv & Hbud & Hmv_l & Hone & Hzero & Hst & Hk & Hpu & Hal & Hplm & Hllm & Hkraw_v & Hku0 & Hvc & Hac & Horig & Hprot & Hqry & Hrc & Hrng & Hnreph & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3 & HQ)".
        pose proof (Hr0 eq_refl) as ->.
        iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
          with "Hv Hmv_l";
          [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
        iIntros (ft_v Hft_v) "[Hv Hmv_l]". iSplitR; [done|].
        iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring) with "Hv";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
        iEval (unfold kernel_rawR) in "Hkraw_v".
        iDestruct "Hkraw_v" as "[Hkst Hk_rv]".
        iApply (wp_lmark_fill_vars_loop _ "v"%pstring "neg_v"%pstring "s0"%pstring "s1"%pstring "mv"%pstring "zero"%pstring
                  [] _ this kp sc0.(p_lmark) v_p mv_p zero_p N 0 lm_v
                  with "[$Hm_v $Hv $Hmv_l $Hzero $Hst $Hk $Hplm $Hllm $Hkst Hbud Hone Hpu Hal Hk_rv Hku0 Hvc Hac Horig Hprot Hqry Hrc Hrng Hnreph Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 HQ]");
          [reflexivity | reflexivity | reflexivity | reflexivity |
           discriminate | discriminate | discriminate |
           discriminate | discriminate | discriminate | discriminate |
           discriminate | discriminate | discriminate | discriminate | discriminate |
           exact HN_b | exact int_bound_0 | exact Hlen_lmv | exact Hib_lmv | exact Ht0_lmv | exact Ht1_lmv |].
        iIntros (lm_end (Hlen_lme & _ & Hlow_lme & Ht0_lme & Ht1_lme)) "Hv Hmv_l Hzero Hst Hk Hplm Hllm Hkst".
        iApply wp_block_nil.
        iApply (Kdel_int_elim v_p (N + 1));   [exact Logic.I | iFrame "Hv"].
        iApply (Kdel_int_elim bud_p budget);  [exact Logic.I | iFrame "Hbud"].
        iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
        iApply (Kdel_int_elim one_p 1);       [exact Logic.I | iFrame "Hone"].
        iApply (Kdel_int_elim zero_p 0);      [exact Logic.I | iFrame "Hzero"].
        iApply (Kdel_bool_elim ku0_p false);  [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        pose proof (lmark_all_zero_from_lookup N lm_end (proj1 HN_b) Hlen_lme Hlow_lme Ht0_lme Ht1_lme) as Hzero_lme.
        pose proof (sc_replace_lmark_wf N sc0 lm_end Hscwf0 Hlen_lme Hzero_lme) as Hsc_end.
        destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
        pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                      idt (sc_replace_lmark sc0 lm_end) kd_v Hact0 Hpu0_f Hku0_f Hinv_v
                      Hmv_v Hnu_v Hlvl_v
                      (fun u Hu Hpu => eq_trans (Hel_v u) (Hp2_0 Hpu0_f Hku0_f u Hu Hpu))
                      He_v Hsc_end Heq_v) as Hact_fin.
        iApply ("HQ" $! rp (idt_update_kd_sc idt (sc_replace_lmark sc0 lm_end) kd_v)
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hk_rv] Hrp").
        * simpl; rewrite Hh_v; refine (conj Hmv_v (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj (fun Hbad => ltac:(congruence))
                   (fun _ => conj eq_refl (conj Hlvl_v eq_refl))))))))))))))).
        * unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_fin.
      + (* Step `rem_v = S rem_v'` *)
        intros rem_v'. unfold I_bb.
        iDestruct 1 as (kd_v lm_v v budget (Hv_b & Hbud_b & _ & Hrem_v & Hinv_v & Heq_v & Hmv_v & Hnu_v & Hlvl_v & Hel_v & Hh_v & Ho_v & He_v & Hlen_lmv & Hib_lmv & Ht0_lmv & Ht1_lmv))
          "(#Hm_v & Hv & Hbud & Hmv_l & Hone & Hzero & Hst & Hk & Hpu & Hal & Hplm & Hllm & Hkraw_v & Hout_bb)".
        assert (Hv_ib   : int_bound v)      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hbud_ib : int_bound budget) by (unfold int_bound; lia).
        iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N (bool_decide (v <= N)))
          with "Hv Hmv_l";
          [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | reflexivity |].
        iIntros (ft_v Hft_v) "[Hv Hmv_l]".
        destruct (bool_decide (v <= N)) eqn:Hv_le.
        * apply bool_decide_eq_true_1 in Hv_le.
          iExists true. iSplitR; [done|].
          assert (Hv_rng  : 1 <= v <= N)      by lia.
          assert (Hv1_ib  : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hnv_ib  : int_bound (-v))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          iEval (unfold kernel_rawR, coreR) in "Hkraw_v".
          iDestruct "Hkraw_v" as "(Hkst & (Hm & Hku & Hc_rv) & Hk_rv)".
          iEval (rewrite (f_equal Vbool Hnu_v)) in "Hku".
          iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
            iIntros (kuv_p) "Hk Hst Hkst Hku Hkuv".
          iEval (rewrite -(f_equal Vbool Hnu_v)) in "Hku".
          iAssert (kernel_rawR kp 1 kd_v) with "[Hkst Hm Hku Hc_rv Hk_rv]" as "Hkraw_v".
          { unfold kernel_rawR, coreR; iFrame. }
          iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (budget <= 0))
                    (bud_p |-> primR Tint 1$m (Vint budget)))
            with "Hbud";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hbud_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `budget <= 0`: `v = mv + 1;` *)
             iIntros (Hbud_le0) "Hbud".
             iStep wp_stmt_set_local_var_add_const with "Hv Hmv_l";
               [reflexivity | reflexivity | exact HN_ib | exact int_bound_1 | exact HN1_ib | reflexivity |];
               iIntros "Hv Hmv_l".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_bool_elim kuv_p false); [exact Logic.I | iFrame "Hkuv"].
             iApply Kloop_elim_normal. iNext.
             unfold I_bb; iExists kd_v, lm_v, (N + 1), budget; iFrame "∗ #"; iPureIntro.
             refine (conj ltac:(lia) (conj Hbud_b (conj (fun _ => eq_refl) (conj ltac:(lia)
                      (conj Hinv_v (conj Heq_v (conj Hmv_v (conj Hnu_v (conj Hlvl_v
                      (conj Hel_v (conj Hh_v (conj Ho_v (conj He_v
                      (conj Hlen_lmv (conj Hib_lmv (conj Ht0_lmv Ht1_lmv)))))))))))))))).
          -- (* `budget > 0`: `else if (ku_v)` (impossible since `ku_v = false`) *)
             iIntros (Hbud_gt0) "Hbud". apply bool_decide_eq_false in Hbud_gt0.
             iApply (wp_if_seq_r_inc _ _ _ _ [] _ false
                       (kuv_p |-> primR Tbool 1$m (Vbool false))
                       with "[$Hkuv Hv Hbud Hmv_l Hone Hzero Hst Hk Hpu Hal Hplm Hllm Hkraw_v Hout_bb]");
               [intros ?; apply wp_op_local_bool_only; reflexivity |].
             iSplit; [iIntros (Hbad); discriminate|].
             iIntros (_) "Hkuv".
             pose proof (kinv_core _ _ Hinv_v) as Hcwf_v.
             pose proof (kinv_db   _ _ Hinv_v) as Hdbwf_v.
             set (c_v  := kd_v.(kd_core)) in *.
             set (db_v := kd_v.(kd_db)) in *.
             pose proof (cwf_len_velim  _ _ Hcwf_v) as Hlve_v.
             pose proof (cwf_len_vphase _ _ Hcwf_v) as Hlvp_v.
             assert (Hvv_lit : CdclModel.valid_lit_n c_v.(kc_max_var) v)
               by (unfold CdclModel.valid_lit_n; lia).
             set (el := z_nth c_v.(l_velim) v 0).
             assert (Hlk_el : c_v.(l_velim) !! Z.to_nat v = Some el) by (apply lookup_lt_z_nth; lia).
             assert (Hib_el : int_bound el)
               by (destruct (Forall_z_nth _ c_v.(l_velim) v 0 (cwf_ib_velim _ _ Hcwf_v) ltac:(lia)) as [Hz | Hz];
                   unfold el, int_bound in *; lia).
             set (vv := assign_of_core c_v v).
             pose proof (proj1 (cwf_vals_sym _ _ Hcwf_v v Hvv_lit)) as Hvv_tri; fold vv in Hvv_tri.
             assert (Hib_vv : int_bound vv)
               by (destruct Hvv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
             iEval (unfold kernel_rawR, coreR) in "Hkraw_v".
             iDestruct "Hkraw_v" as "(Hkst & (Hm & Hku & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & Hheur & Hdb & Hwatch & Hocc & Hext)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpe Hvelim Hv";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_el |];
               iIntros (el_p) "Hk Hst Hkst Hpe Hvelim Hv Hel".
             iAssert (coreR kp 1 c_v)
               with "[Hm Hku Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
               as "Hcore_v".
             { unfold coreR; iFrame. }
             iStep wp_decl_k_val with "Hm_v Hk Hst Hkst Hcore_v Hv";
               [discriminate | reflexivity | reflexivity | exact Hcwf_v | exact Hvv_lit |];
               iIntros (vv_p) "Hk Hst Hkst Hcore_v Hv Hvv".
             (* Continuation merging `v = v + 1` at the end of the `else` block: *)
             match goal with |- _ (wp_block _ ?rho_nx (_ :: ?ss_nx) ?K_nx) =>
               set (ρ_nx0 := rho_nx); set (ss_nx0 := ss_nx); set (K_nx0 := K_nx)
             end.
             assert (Hnext_v : forall (kd_n : KernelData) (lm_n : list Z) (bud_n : Z),
               0 <= bud_n <= 128 ->
               KernelInv F0 kd_n ->
               InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_n) ->
               kd_n.(kd_core).(kc_max_var) = N ->
               kd_n.(kd_core).(kc_unsat)   = false ->
               kd_n.(kd_core).(kc_level)   = 0 ->
               (forall u : Z, elim_of_core kd_n.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) ->
               kd_n.(kd_heur) = idt.(id_kd).(kd_heur) ->
               kd_n.(kd_occ)  = idt.(id_kd).(kd_occ) ->
               kd_n.(kd_ext)  = idt.(id_kd).(kd_ext) ->
               Z.of_nat (length lm_n) = 2 * N + 2 ->
               List.Forall int_bound lm_n ->
               lm_n !! Z.to_nat (2 * N) = Some 0 ->
               lm_n !! Z.to_nat (2 * N + 1) = Some 0 ->
               denoteModule inc_tu **
               vv_p   |-> primR Tint 1$m (Vint vv) **
               el_p   |-> primR Tint 1$m (Vint el) **
               kuv_p  |-> primR Tbool 1$m (Vbool false) **
               v_p    |-> primR Tint 1$m (Vint v) **
               bud_p  |-> primR Tint 1$m (Vint bud_n) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               one_p  |-> primR Tint 1$m (Vint 1) **
               zero_p |-> primR Tint 1$m (Vint 0) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
               this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
               this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
               int_arrR 1 sc0.(p_lmark) lm_n **
               kernel_rawR kp 1 kd_n **
               OutF_bb
               |-- wp_block inc_tu ρ_nx0 ss_nx0 K_nx0).
             { unfold ρ_nx0, ss_nx0, K_nx0.
               intros kd_n lm_n bud_n Hbn Hinv_n Heq_n Hmv_n Hnu_n Hlvl_n Hel_n Hh_n Ho_n He_n Hlen_n Hib_n Ht0_n Ht1_n.
               iIntros "(#Hm_n & Hvv & Hel & Hkuv & Hv & Hbud & Hmv_l & Hone & Hzero & Hst & Hk & Hpu & Hal & Hplm & Hllm & Hkraw_n & Hout_bb)".
               iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd) with "Hv";
                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |];
                 iIntros "Hv".
               iApply wp_block_nil.
               iApply (Kdel_int_elim vv_p vv);       [exact Logic.I | iFrame "Hvv"].
               iApply (Kdel_int_elim el_p el);       [exact Logic.I | iFrame "Hel"].
               iApply Kseq_elim_normal. iApply wp_block_nil.
               iApply (Kdel_bool_elim kuv_p false);  [exact Logic.I | iFrame "Hkuv"].
               iApply Kloop_elim_normal. iNext.
               unfold I_bb; iExists kd_n, lm_n, (v + 1), bud_n; iFrame "∗ #"; iPureIntro.
               refine (conj ltac:(lia) (conj Hbn (conj (fun Heq_f => ltac:(lia)) (conj ltac:(lia)
                        (conj Hinv_n (conj Heq_n (conj Hmv_n (conj Hnu_n (conj Hlvl_n
                        (conj Hel_n (conj Hh_n (conj Ho_n (conj He_n
                        (conj Hlen_n (conj Hib_n (conj Ht0_n Ht1_n)))))))))))))))). }
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el = 0))
                       (el_p |-> primR Tint 1$m (Vint el)))
               with "Hel";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_el | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (Hel_0) "Hel". apply bool_decide_eq_true in Hel_0.
                assert (Helim_v0 : elim_of_core c_v v = false).
                { unfold elim_of_core; replace ((1 <=? v) && (v <=? kc_max_var c_v)) with true by lia.
                  fold el; rewrite Hel_0; reflexivity. }
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (vv = 0))
                          (vv_p |-> primR Tint 1$m (Vint vv)))
                  with "Hvv";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vv | exact int_bound_0 | solve_cmp] |].
                iSplit.
                ** iIntros (Hvv_0) "Hvv". apply bool_decide_eq_true in Hvv_0.
                   set (ph := z_nth c_v.(l_vphase) v 1).
                   assert (Hlk_ph : c_v.(l_vphase) !! Z.to_nat v = Some ph) by (apply lookup_lt_z_nth; lia).
                   assert (Hib_ph : int_bound ph)
                     by (destruct (Forall_z_nth _ c_v.(l_vphase) v 1 (cwf_ib_vphase _ _ Hcwf_v) ltac:(lia)) as [Hz | Hz];
                         unfold ph, int_bound in *; lia).
                   iEval (unfold coreR) in "Hcore_v".
                   iDestruct "Hcore_v" as "(Hm & Hku & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpp Hvphase Hv";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_ph |];
                     iIntros (ph_p) "Hk Hst Hkst Hpp Hvphase Hv Hph".
                   iAssert (coreR kp 1 c_v)
                     with "[Hm Hku Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
                     as "Hcore_v".
                   { unfold coreR; iFrame. }
                   iStep wp_decl_int_neg_var with "Hv";
                     [discriminate | reflexivity | exact Hv_ib | exact Hnv_ib |];
                     iIntros (cand_p) "Hv Hcand".
                   set (cand := if bool_decide (ph >= 0) then v else -v).
                   assert (Hv_cand : CdclModel.valid_lit_n c_v.(kc_max_var) cand)
                     by (unfold cand, CdclModel.valid_lit_n; destruct (bool_decide (ph >= 0)); lia).
                   assert (Hvar_cand : SatModel.lit_var cand = v)
                     by (unfold cand, SatModel.lit_var; destruct (bool_decide (ph >= 0)); lia).
                   assert (Hel_cand : elim_of_core c_v (SatModel.lit_var cand) = false)
                     by (rewrite Hvar_cand; exact Helim_v0).
                   assert (Ha_cand0 : assign_of_core c_v cand = 0 /\ assign_of_core c_v (-cand) = 0).
                   { destruct (cwf_vals_sym _ _ Hcwf_v v Hvv_lit) as [_ Hsyv].
                     assert (Hnv0 : assign_of_core c_v (-v) = 0) by (unfold vv in Hvv_0; lia).
                     unfold cand; destruct (bool_decide (ph >= 0));
                       [exact (conj Hvv_0 Hnv0) | replace (- - v) with v by lia; exact (conj Hnv0 Hvv_0)]. }
                   match goal with |- _ (wp_block _ ?rho_cd (_ :: ?ss_cd) ?K_cd) =>
                     set (ρ_cd0 := rho_cd); set (ss_cd0 := ss_cd); set (K_cd0 := K_cd)
                   end.
                   assert (Hafter_cand :
                     denoteModule inc_tu **
                     cand_p |-> primR Tint 1$m (Vint cand) **
                     ph_p   |-> primR Tint 1$m (Vint ph) **
                     vv_p   |-> primR Tint 1$m (Vint vv) **
                     el_p   |-> primR Tint 1$m (Vint el) **
                     kuv_p  |-> primR Tbool 1$m (Vbool false) **
                     v_p    |-> primR Tint 1$m (Vint v) **
                     bud_p  |-> primR Tint 1$m (Vint budget) **
                     mv_p   |-> primR Tint 1$m (Vint N) **
                     one_p  |-> primR Tint 1$m (Vint 1) **
                     zero_p |-> primR Tint 1$m (Vint 0) **
                     this   |-> structR inc_cls 1$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                     this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                     this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                     this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
                     int_arrR 1 sc0.(p_lmark) lm_v **
                     kp |-> structR kernel_cls 1$m **
                     coreR kp 1 c_v ** heurR kp 1 kd_v.(kd_heur) ** dbR kp 1 db_v **
                     watchR kp 1 kd_v.(kd_watch) ** occR kp 1 kd_v.(kd_occ) ** extR kp 1 kd_v.(kd_ext) **
                     OutF_bb
                     |-- wp_block inc_tu ρ_cd0 ss_cd0 K_cd0).
                   2: {
                     iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (ph >= 0))
                               (ph_p |-> primR Tint 1$m (Vint ph)))
                       with "Hph";
                       [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_ph | exact int_bound_0 | solve_cmp] |].
                     iSplit.
                     - iIntros (Hph_ge) "Hph".
                       assert (Hcd_eq : cand = v) by (unfold cand; rewrite Hph_ge; reflexivity).
                       iStep (wp_stmt_set_local_var inc_tu _ "cand"%pstring "v"%pstring) with "Hcand Hv";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hcand Hv".
                       iEval (rewrite -(f_equal Vint Hcd_eq)) in "Hcand".
                       iApply wp_block_nil. iApply Kseq_elim_normal.
                       iApply Hafter_cand; iFrame "∗ #".
                     - iIntros (Hph_lt) "Hph".
                       assert (Hcd_eq : cand = -v) by (unfold cand; rewrite Hph_lt; reflexivity).
                       iEval (rewrite -(f_equal Vint Hcd_eq)) in "Hcand".
                       iApply Hafter_cand; iFrame "∗ #". }
                   unfold ρ_cd0, ss_cd0, K_cd0; clear ρ_cd0 ss_cd0 K_cd0.
                   iIntros "(#Hm_cd & Hcand & Hph & Hvv & Hel & Hkuv & Hv & Hbud & Hmv_l & Hone & Hzero & Hst & Hk & Hpu & Hal & Hplm & Hllm & Hkst & Hcore_v & Hheur & Hdb & Hwatch & Hocc & Hext & Hout_bb)".
                   set (cs := CdclModel.model_lit_index cand).
                   pose proof (CdclModel.model_lit_index_bounds N cand ltac:(rewrite -Hmv_v; exact Hv_cand)) as Hcs_b; fold cs in Hcs_b.
                   set (cm := z_nth lm_v cs 0).
                   assert (Hlk_cm : lm_v !! Z.to_nat cs = Some cm) by (apply lookup_lt_z_nth; lia).
                   assert (Hib_cm : int_bound cm) by (unfold cm; eapply Forall_z_nth; [exact Hib_lmv | lia]).
                   iStep wp_decl_k_lit_index with "Hm_cd Hk Hst Hkst Hcand";
                     [discriminate | reflexivity | reflexivity |
                      unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
                     iIntros (cs_p) "Hk Hst Hkst Hcand Hcs".
                   iStep (wp_decl_int_arr_inc inc_tu _ "cm"%pstring inc_cls "lit_mark_buf"%pstring "cs"%pstring false)
                     with "Hplm Hllm Hcs Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_cm |];
                     iIntros (cm_p) "Hplm Hllm Hcs Hst Hcm".
                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (cm <> 0))
                             (cm_p |-> primR Tint 1$m (Vint cm)))
                     with "Hcm";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cm | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- (* `cm != 0`: probe `neg_cand = -cand` at level 1! *)
                       iIntros (Hcm_nz) "Hcm".
                       assert (Hbud1_ib : int_bound (budget - 1)) by (unfold int_bound; lia).
                       assert (Hib_cand : int_bound cand)
                         by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hib_ncand : int_bound (-cand))
                         by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       pose proof (CdclModel.valid_lit_n_neg _ cand Hv_cand) as Hv_ncand.
                       assert (Hel_ncand : elim_of_core c_v (SatModel.lit_var (-cand)) = false)
                         by (replace (SatModel.lit_var (-cand)) with (SatModel.lit_var cand) by (unfold SatModel.lit_var; lia); exact Hel_cand).
                       destruct (kernel_decide_preserves_inv F0 kd_v (-cand) Hinv_v Hnu_v Hv_ncand Hel_ncand (proj2 Ha_cand0))
                         as [Hinv_dec _].
                       destruct (level0_bump_decide_neg_decisions db_v.(kdb_num_clauses) c_v (-cand)
                                   Hcwf_v Hlvl_v Hv_ncand Hel_ncand (proj2 Ha_cand0))
                         as [Hlvl_dec [Hnd_dec Hl0_dec]].
                       replace (- - cand) with cand in Hnd_dec by lia.
                       set (kd_dec := {| kd_core := core_assign_lit (core_bump_level c_v) (-cand) (-1);
                                         kd_heur := kd_v.(kd_heur); kd_db := db_v;
                                         kd_watch := kd_v.(kd_watch); kd_occ := kd_v.(kd_occ);
                                         kd_ext := kd_v.(kd_ext) |}) in *.
                       assert (HF_dec : F_irred_of kd_dec = F_irred_of kd_v)
                         by (unfold F_irred_of, level0_unit_clauses, kd_dec; simpl; rewrite Hl0_dec; reflexivity).
                       iStep (wp_stmt_op_local_const inc_tu _ "budget"%pstring Bsub) with "Hbud";
                         [exact cadical_inc_tu_cpp17 | reflexivity | exact Hbud_ib | exact int_bound_1 | exact Hbud1_ib | reflexivity |];
                         iIntros "Hbud".
                       iStep wp_decl_int_neg_var with "Hcand";
                         [discriminate | reflexivity | exact Hib_cand | exact Hib_ncand |];
                         iIntros (ncand_p) "Hcand Hncand".
                       iApply (wp_probe_decide_level1 _ "neg_cand"%pstring _ _ this kp ncand_p 1 1 1 1
                                 db_v.(kdb_num_clauses) (-cand) c_v
                                 with "[$Hm_cd $Hk $Hst $Hkst $Hcore_v $Hncand Hcand Hcm Hcs Hph Hvv Hel Hkuv Hv Hbud Hmv_l Hone Hzero Hpu Hal Hplm Hllm Hheur Hdb Hwatch Hocc Hext Hout_bb]");
                         [discriminate | discriminate | reflexivity | reflexivity |
                          exact Hcwf_v | exact Hlvl_v | exact Hv_ncand | exact Hel_ncand | exact (proj2 Ha_cand0) |].
                       iIntros (btsz_p idx1_p _) "Hk Hst Hkst Hcore_dec Hncand Hbtsz Hidx1".
                       iAssert (kernel_rawR kp 1 kd_dec)
                         with "[Hkst Hcore_dec Hheur Hdb Hwatch Hocc Hext]" as "Hkraw_dec".
                       { unfold kernel_rawR; simpl; iFrame. }
                       iStep wp_decl_k_propagate with "Hm_cd Hk Hst Hkraw_dec";
                         [reflexivity | exact Hinv_dec | exact Hnu_v |].
                       iIntros (cf_p confl kd_p (Hinv_p & Hmv_p & Hnu_p & Hlvl_p & Htsz_p & _ & Hel_p & Hh_p & Ho_p & He_p & Hperm_p & Hnd_p & Heq_p & _ & Hcf_cases))
                         "Hk Hst Hkraw_p Hcf".
                       cbn [kd_dec kd_core kd_heur kd_occ kd_ext] in Hmv_p, Hlvl_p, Htsz_p, Hel_p, Hh_p, Ho_p, He_p, Hnd_p.
                       replace (kc_max_var (core_assign_lit (core_bump_level c_v) (-cand) (-1))) with N in Hmv_p
                         by (unfold core_assign_lit, core_bump_level; simpl; symmetry; exact Hmv_v);
                       rewrite Hlvl_dec in Hlvl_p;
                         rewrite Hh_v in Hh_p; rewrite Ho_v in Ho_p; rewrite He_v in He_p;
                         rewrite Hlvl_dec Hlvl_p Hnd_dec in Hnd_p.
                       pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hinv_p));
                       pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hinv_p)).
                       assert (Hib_cf : int_bound confl)
                         by (destruct Hcf_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                       iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (confl >= 0))
                                 (cf_p |-> primR Tint 1$m (Vint confl)))
                         with "Hcf";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cf | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       *** (* `confl >= 0`: backbone literal `cand` confirmed! *)
                           iIntros (Hcf_ge) "Hcf". apply bool_decide_eq_true in Hcf_ge.
                           destruct Hcf_cases as [[-> _] | [Hcf_lo [Hcf_hi [Hcf_g Hcf_all]]]]; [lia|].
                           pose proof (conflict_clause_entails_neg_decisions F0 kd_p cand confl
                                         Hinv_p Hnu_p (conj Hcf_lo Hcf_hi) Hcf_g Hcf_all) as Hent_dup.
                           rewrite Hlvl_p Hnd_p in Hent_dup.
                           assert (Hent_cand_p : SatModel.entails (F_irred_of kd_p) [cand]).
                           { intros V HV; pose proof (Hent_dup V HV) as Hs2.
                             unfold SatModel.sat_clause in Hs2 |- *;
                               apply List.Exists_exists in Hs2 as [u [[Heq_u | [Heq_u | []]] Hev]];
                               rewrite -Heq_u in Hev; constructor; exact Hev. }
                           iEval (unfold kernel_rawR) in "Hkraw_p".
                           iDestruct "Hkraw_p" as "(Hkst & Hcore_p & Hheur_p & Hdb_p & Hwatch_p & Hocc_p & Hext_p)".
                           iStep wp_stmt_k_backtrack_0 with "Hm_cd Hk Hst Hkst Hcore_p";
                             [reflexivity | exact (kinv_core _ _ Hinv_p) |].
                           iIntros (c_bt (Hcwf_bt & Hmv_bt & Hku_bt & Hlvl_bt & Hev_bt & Hel_bt & Hl0_bt))
                             "Hk Hst Hkst Hcore_bt".
                           rewrite Hmv_p in Hmv_bt; rewrite Hnu_p in Hku_bt.
                           set (kd_bt := {| kd_core := c_bt; kd_heur := kd_p.(kd_heur); kd_db := kd_p.(kd_db);
                                            kd_watch := kd_p.(kd_watch); kd_occ := kd_p.(kd_occ);
                                            kd_ext := kd_p.(kd_ext) |}) in *.
                           assert (HF_bt : F_irred_of kd_bt = F_irred_of kd_p)
                             by (unfold F_irred_of, level0_unit_clauses, kd_bt; simpl; rewrite Hl0_bt; reflexivity).
                           assert (Hinv_bt : KernelInv F0 kd_bt).
                           { assert (Hdb_bt : DbWF c_bt.(kc_max_var) (elim_of_core c_bt) kd_p.(kd_db)).
                             { rewrite Hmv_bt -Hmv_p; apply (DbWF_mono_elim_false _ (elim_of_core kd_p.(kd_core)));
                                 [intros u; right; exact (Hel_bt u) | exact (kinv_db _ _ Hinv_p)]. }
                             constructor; simpl;
                               [exact Hcwf_bt | rewrite Hmv_bt -Hmv_p; exact (kinv_heur _ _ Hinv_p) | exact Hdb_bt |
                                rewrite Hmv_bt -Hmv_p; exact (kinv_watch _ _ Hinv_p) |
                                rewrite Hmv_bt -Hmv_p; exact (kinv_occ _ _ Hinv_p) |
                                rewrite Hmv_bt -Hmv_p; exact (kinv_ext _ _ Hinv_p) |].
                             constructor; simpl; [rewrite Hku_bt; discriminate|].
                             intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_p) Hnu_p) as [Hpre_p [Hdb_ent_p _]].
                             change (level0_unit_clauses c_bt ++ active_irred_clauses (kd_db kd_p)) with (F_irred_of kd_bt).
                             rewrite HF_bt; refine (conj Hpre_p (conj Hdb_ent_p (reason_inv_level0 kd_bt Hcwf_bt Hlvl_bt))). }
                           assert (Hv_cand_bt : CdclModel.valid_lit_n c_bt.(kc_max_var) cand)
                             by (rewrite (eq_trans Hmv_bt (eq_sym Hmv_v)); exact Hv_cand).
                           assert (Hel_cand_bt : elim_of_core c_bt (SatModel.lit_var cand) = false)
                             by (rewrite (Hel_bt _) (Hel_p _); unfold kd_dec; simpl; exact Hel_cand).
                           (* `assign_root_unit(cand);` *)
                           iApply (wp_stmt_inc_mcall1_var_void _ fn_inc_assign_root_unit m_inc_assign_root_unit "cand"%pstring
                                     _ _ this cand_p 1 1 cand
                                     (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                      this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                                      kp |-> structR kernel_cls 1$m **
                                      coreR kp 1 c_bt)
                                     (Exists (pu_ar : bool) (c_ar : CoreData),
                                        [| CoreWF kd_p.(kd_db).(kdb_num_clauses) c_ar /\
                                           c_ar.(kc_max_var) = c_bt.(kc_max_var) /\
                                           c_ar.(kc_level)   = 0 /\
                                           (forall u : Z, elim_of_core c_ar u = elim_of_core c_bt u) /\
                                           ((assign_of_core c_bt cand = -1 /\ pu_ar = true  /\ c_ar = core_set_unsat_true c_bt) \/
                                            (assign_of_core c_bt cand = 1  /\ pu_ar = false /\ c_ar = c_bt) \/
                                            (assign_of_core c_bt cand = 0  /\ pu_ar = false /\ c_ar = core_assign_lit c_bt cand (-1))) |] **
                                        this |-> structR inc_cls 1$m **
                                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu_ar) **
                                        kp |-> structR kernel_cls 1$m **
                                        coreR kp 1 c_ar)
                                     with "[$Hm_cd $Hst $Hcand $Hk $Hpu $Hkst $Hcore_bt Hcf Hidx1 Hbtsz Hncand Hcm Hcs Hph Hvv Hel Hkuv Hv Hbud Hmv_l Hone Hzero Hal Hplm Hllm Hheur_p Hdb_p Hwatch_p Hocc_p Hext_p Hout_bb]");
                             [reflexivity | reflexivity | exact m_inc_assign_root_unit_in_tu | reflexivity | eexists; reflexivity | |].
                           { intros pa1 Qm. iIntros "(Hst & Hpa1 & (Hcand & Hk & Hpu & Hkst & Hcore_bt) & HQm)".
                             iApply (wp_inc_assign_root_unit_raw this kp pa1 1 1 1 1 false
                                       kd_p.(kd_db).(kdb_num_clauses) cand c_bt Qm
                                       Hcwf_bt Hlvl_bt Hv_cand_bt Hel_cand_bt
                                       with "[$Hst $Hk $Hpu $Hkst $Hcore_bt $Hpa1 Hcand HQm]").
                             iIntros (rp pu_ar c_ar (Hc_ar & Hmv_ar & Hlvl_ar & _ & Hel_ar & _ & _ & Hcases_ar))
                               "Hst Hk Hpu Hkst Hcore_ar Hpa1 Hrp".
                             iApply ("HQm" with "Hpa1 [$Hcand $Hst $Hk $Hpu $Hkst $Hcore_ar] Hrp").
                             iPureIntro; exact (conj Hc_ar (conj Hmv_ar (conj Hlvl_ar (conj Hel_ar (Hcases_ar eq_refl Hku_bt))))). }
                           iIntros "Hcand (%pu_ar & %c_ar & (%Hcwf_ar & %Hmv_ar & %Hlvl_ar & %Hel_ar & %Hcases_ar) & Hst & Hk & Hpu & Hkst & Hcore_ar)".
                           set (kd_ar := {| kd_core := c_ar; kd_heur := kd_p.(kd_heur); kd_db := kd_p.(kd_db);
                                            kd_watch := kd_p.(kd_watch); kd_occ := kd_p.(kd_occ);
                                            kd_ext := kd_p.(kd_ext) |}) in *.
                           assert (Har_inv :
                             KernelInv F0 kd_ar /\
                             (pu_ar = true -> kd_ar.(kd_core).(kc_unsat) = true) /\
                             (kd_ar.(kd_core).(kc_unsat) = false ->
                              pu_ar = false /\
                              InprocessingModel.equiv_cnf (F_irred_of kd_bt) (F_irred_of kd_ar))).
                           { destruct Hcases_ar as [[Ha_m1 [-> ->]] | [[Ha_1 [-> ->]] | [Ha_0 [-> ->]]]].
                             - assert (Huns_bt : SatModel.unsatisfiable (F_irred_of kd_bt)).
                               { intros [V HV].
                                 pose proof (Hent_cand_p V (eq_ind _ (SatModel.sat_cnf V) HV _ HF_bt)) as Hs_c.
                                 unfold SatModel.sat_clause in Hs_c;
                                   apply List.Exists_exists in Hs_c as [u [[Heq_u | []] Hev_c]];
                                   rewrite -Heq_u in Hev_c.
                                 unfold F_irred_of, SatModel.sat_cnf in HV; apply Forall_app in HV as [HV_u _].
                                 pose proof (inc_level0_false_lit_eval_false _ c_bt cand V Hcwf_bt Hlvl_bt Hv_cand_bt Ha_m1 HV_u) as Hev_f.
                                 congruence. }
                               destruct (ksi_active _ _ (kinv_sem _ _ Hinv_bt) Hku_bt) as [Hpre_bt _].
                               assert (Huns_F0 : SatModel.unsatisfiable F0)
                                 by (intros Hsat_o; exact (Huns_bt (InprocessingModel.pi_unsat_sound _ _ _ Hpre_bt Hsat_o))).
                               refine (conj (KernelInv_set_unsat_orig F0 kd_bt Hinv_bt Huns_F0)
                                        (conj (fun _ => eq_refl) (fun Hbad => ltac:(discriminate)))).
                             - refine (conj Hinv_bt (conj (fun Hbad => ltac:(discriminate)) (fun _ => conj eq_refl (fun _ => iff_refl _)))).
                             - destruct (level0_assign_unit_preserves_kernel_inv F0 kd_bt cand
                                           Hinv_bt Hku_bt Hlvl_bt Hv_cand_bt Hel_cand_bt Ha_0
                                           (eq_ind_r (fun F => SatModel.entails F [cand]) Hent_cand_p HF_bt))
                                 as [Hinv_a Heq_a].
                               refine (conj Hinv_a (conj (fun Hbad => ltac:(discriminate)) (fun _ => conj eq_refl Heq_a))). }
                           destruct Har_inv as (Hinv_ar & Hpu_ar_sync & Hnu_ar_eq).
                           iAssert (kernel_rawR kp 1 kd_ar)
                             with "[Hkst Hcore_ar Hheur_p Hdb_p Hwatch_p Hocc_p Hext_p]" as "Hkraw_ar".
                           { unfold kernel_rawR; simpl; iFrame. }
                           (* `simplify_root();` *)
                           iApply (wp_stmt_inc_mcall0_void _ fn_inc_simplify_root m_inc_simplify_root _ _ this 1
                                     (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                      this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu_ar) **
                                      this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                                      kernel_rawR kp 1 kd_ar)
                                     (Exists (pu_sr : bool) (al_sr : Z) (kd_sr : KernelData),
                                        [| KernelInv F0 kd_sr /\
                                           kd_sr.(kd_core).(kc_max_var) = N /\
                                           kd_sr.(kd_heur) = idt.(id_kd).(kd_heur) /\
                                           kd_sr.(kd_occ)  = idt.(id_kd).(kd_occ) /\
                                           kd_sr.(kd_ext)  = idt.(id_kd).(kd_ext) /\
                                           (forall u : Z, elim_of_core kd_sr.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) /\
                                           (kd_ar.(kd_core).(kc_unsat) = true -> pu_sr = true /\ al_sr = 0 /\ kd_sr = kd_ar) /\
                                           (kd_ar.(kd_core).(kc_unsat) = false -> al_sr = 0 /\ kd_sr.(kd_core).(kc_level) = 0) /\
                                           (kd_sr.(kd_core).(kc_unsat) = true -> pu_sr = true /\ SatModel.unsatisfiable F0) /\
                                           (kd_sr.(kd_core).(kc_unsat) = false ->
                                            kd_ar.(kd_core).(kc_unsat) = false /\
                                            pu_sr = false /\ al_sr = 0 /\ kd_sr.(kd_core).(kc_level) = 0 /\
                                            InprocessingModel.equiv_cnf (F_irred_of kd_ar) (F_irred_of kd_sr)) |] **
                                        this |-> structR inc_cls 1$m **
                                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu_sr) **
                                        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al_sr) **
                                        kernel_rawR kp 1 kd_sr)
                                     with "[$Hm_cd $Hst $Hk $Hpu $Hal $Hkraw_ar Hcf Hidx1 Hbtsz Hncand Hcand Hcm Hcs Hph Hvv Hel Hkuv Hv Hbud Hmv_l Hone Hzero Hplm Hllm Hout_bb]");
                             [reflexivity | exact m_inc_simplify_root_in_tu | reflexivity | eexists; reflexivity | |].
                           { intros Qm. iIntros "(Hst & (Hk & Hpu & Hal & Hkraw_ar) & HQm)".
                             iApply (wp_inc_simplify_root_raw this kp F0 pu_ar 0 kd_ar Qm
                                       Hinv_ar Hpu_ar_sync (fun Hnu => proj1 (Hnu_ar_eq Hnu))
                                       with "[$Hst $Hk $Hpu $Hal $Hkraw_ar HQm]").
                             iIntros (rp pu_sr al_sr kd_sr (Hi_s & Hm_s & Hh_s & Ho_s & He_s & Hel_s & Hu0_s & Hal_s & Hu_s & Hnu_s))
                               "Hst Hk Hpu Hal Hkraw_sr Hrp".
                             iApply ("HQm" with "[$Hst $Hk $Hpu $Hal $Hkraw_sr] Hrp"); iPureIntro.
                             simpl in Hm_s, Hh_s, Ho_s, He_s, Hel_s.
                             rewrite Hmv_ar Hmv_bt in Hm_s; rewrite Hh_p in Hh_s;
                               rewrite Ho_p in Ho_s; rewrite He_p in He_s.
                             assert (Hel_s' : forall u : Z, elim_of_core kd_sr.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u).
                             { intros u; rewrite (Hel_s u) (Hel_ar u) (Hel_bt u) (Hel_p u).
                               exact (Hel_v u). }
                             exact (conj Hi_s (conj Hm_s (conj Hh_s (conj Ho_s (conj He_s
                                      (conj Hel_s' (conj Hu0_s (conj Hal_s (conj Hu_s Hnu_s))))))))). }
                           iIntros "(%pu_sr & %al_sr & %kd_sr & (%Hinv_sr & %Hmv_sr & %Hh_sr & %Ho_sr & %He_sr & %Hel_sr & %Hu0_sr & %Hal_sr & %Hu_sr & %Hnu_sr) & Hst & Hk & Hpu & Hal & Hkraw_sr)".
                           assert (Hal_lvl_sr_0 : al_sr = 0 /\ kd_sr.(kd_core).(kc_level) = 0).
                           { destruct (kd_ar.(kd_core).(kc_unsat)) eqn:Har_u;
                               [destruct (Hu0_sr eq_refl) as [_ [-> ->]]; exact (conj eq_refl Hlvl_ar) |
                                exact (Hal_sr eq_refl)]. }
                           destruct Hal_lvl_sr_0 as [-> Hlvl_sr_0].
                           (* `bool ku_f = k->unsat; if (ku_f) { clear lit_mark_buf; perm_unsat = true; return; }` *)
                           iEval (unfold kernel_rawR, coreR) in "Hkraw_sr".
                           iDestruct "Hkraw_sr" as "(Hkst & (Hm & Hku & Hc_rsr) & Hk_rsr)".
                           iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
                             iIntros (kuf_p) "Hk Hst Hkst Hku Hkuf".
                           iStep (wp_block_if_then_r inc_tu _ _ _ [] _ kd_sr.(kd_core).(kc_unsat)
                                     (kuf_p |-> primR Tbool 1$m (Vbool kd_sr.(kd_core).(kc_unsat))))
                             with "Hkuf";
                             [intros ?; apply wp_op_local_bool_only; reflexivity |].
                           iSplit.
                           ---- (* `ku_f == true`: clear `lit_mark_buf` (`clr = 1 .. mv`), `perm_unsat = true; return;` *)
                                iIntros (Hkuf_t) "Hkuf".
                                unfold OutF_bb, PostQ_bb.
                                iDestruct "Hout_bb" as "(Hku0 & Hvc & Hac & Horig & Hprot & Hqry & Hrc & Hrng & Hnreph & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3 & HQ)".
                                iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (clr_p) "Hclr".
                                iApply (wp_lmark_fill_vars_loop _ "clr"%pstring "neg_clr"%pstring "c0"%pstring "c1"%pstring "mv"%pstring "zero"%pstring
                                          _ _ this kp sc0.(p_lmark) clr_p mv_p zero_p N 0 lm_v
                                          with "[$Hm_cd $Hclr $Hmv_l $Hzero $Hst $Hk $Hplm $Hllm $Hkst Hkuf Hcf Hidx1 Hbtsz Hncand Hcand Hcm Hcs Hph Hvv Hel Hkuv Hv Hbud Hone Hpu Hal Hm Hku Hc_rsr Hk_rsr Hku0 Hvc Hac Horig Hprot Hqry Hrc Hrng Hnreph Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 HQ]");
                                  [reflexivity | reflexivity | reflexivity | reflexivity |
                                   discriminate | discriminate | discriminate |
                                   discriminate | discriminate | discriminate | discriminate |
                                   discriminate | discriminate | discriminate | discriminate | discriminate |
                                   exact HN_b | exact int_bound_0 | exact Hlen_lmv | exact Hib_lmv | exact Ht0_lmv | exact Ht1_lmv |].
                                iIntros (lm_clr (Hlen_lmc & _ & Hlow_lmc & Ht0_lmc & Ht1_lmc)) "Hclr Hmv_l Hzero Hst Hk Hplm Hllm Hkst".
                                iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
                                  [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
                                iApply wp_block_return_void; [reflexivity|].
                                iApply (Kdel_int_elim clr_p (N + 1));           [exact Logic.I | iFrame "Hclr"].
                                iApply Kseq_elim_ret_void.
                                iApply (Kdel_bool_elim kuf_p _);                [exact Logic.I | iFrame "Hkuf"].
                                iApply Kseq_elim_ret_void.
                                iApply (Kdel_int_elim cf_p confl);              [exact Logic.I | iFrame "Hcf"].
                                iApply (Kdel_int_elim idx1_p 1);                [exact Logic.I | iFrame "Hidx1"].
                                iApply (Kdel_int_elim btsz_p c_v.(kc_trail_sz));[exact Logic.I | iFrame "Hbtsz"].
                                iApply (Kdel_int_elim ncand_p (-cand));         [exact Logic.I | iFrame "Hncand"].
                                iApply Kseq_elim_ret_void.
                                iApply (Kdel_int_elim cm_p cm);                 [exact Logic.I | iFrame "Hcm"].
                                iApply (Kdel_int_elim cs_p cs);                 [exact Logic.I | iFrame "Hcs"].
                                iApply (Kdel_int_elim cand_p cand);             [exact Logic.I | iFrame "Hcand"].
                                iApply (Kdel_int_elim ph_p ph);                 [exact Logic.I | iFrame "Hph"].
                                iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                iApply (Kdel_int_elim vv_p vv);                 [exact Logic.I | iFrame "Hvv"].
                                iApply (Kdel_int_elim el_p el);                 [exact Logic.I | iFrame "Hel"].
                                iApply Kseq_elim_ret_void.
                                iApply (Kdel_bool_elim kuv_p false);            [exact Logic.I | iFrame "Hkuv"].
                                iApply Kloop_elim_ret_void. iApply Kseq_elim_ret_void.
                                iApply (Kdel_int_elim v_p v);                   [exact Logic.I | iFrame "Hv"].
                                iApply (Kdel_int_elim bud_p (budget - 1));      [exact Logic.I | iFrame "Hbud"].
                                iApply (Kdel_int_elim mv_p N);                  [exact Logic.I | iFrame "Hmv_l"].
                                iApply (Kdel_int_elim one_p 1);                 [exact Logic.I | iFrame "Hone"].
                                iApply (Kdel_int_elim zero_p 0);                [exact Logic.I | iFrame "Hzero"].
                                iApply (Kdel_bool_elim ku0_p false);            [exact Logic.I | iFrame "Hku0"].
                                iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                                pose proof (lmark_all_zero_from_lookup N lm_clr (proj1 HN_b) Hlen_lmc Hlow_lmc Ht0_lmc Ht1_lmc) as Hzero_lmc.
                                pose proof (sc_replace_lmark_wf N sc0 lm_clr Hscwf0 Hlen_lmc Hzero_lmc) as Hsc_clr.
                                pose proof (active_unsat_kd_preserves_inv F_Added C_pending CB_pending
                                              idt (sc_replace_lmark sc0 lm_clr) kd_sr
                                              Hact0 Hpu0_f Hinv_sr Hmv_sr Hkuf_t Hlvl_sr_0 Hsc_clr) as Hact_uf.
                                iApply ("HQ" $! rp (idt_set_unsat_kd_sc idt 0 (sc_replace_lmark sc0 lm_clr) kd_sr)
                                          with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hm Hku Hc_rsr Hk_rsr] Hrp").
                                ++++ simpl; rewrite Hh_sr; refine (conj Hmv_sr (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                             (conj eq_refl (conj eq_refl (conj (fun Hbad => ltac:(congruence))
                                             (fun Hbad => ltac:(congruence))))))))))))))).
                                ++++ unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_uf.
                           ---- (* `ku_f == false`: continue outer loop at `v + 1` *)
                                iIntros (Hkuf_f) "Hkuf".
                                destruct (Hnu_sr Hkuf_f) as (Har_nu & -> & _ & Hlvl_sr & Heq_sr).
                                destruct (Hnu_ar_eq Har_nu) as [_ Heq_bt_ar].
                                assert (Heq_id_sr : InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_sr)).
                                { intros V; exact (iff_trans (Heq_v V)
                                                    (iff_trans (eq_ind _ (fun F => SatModel.sat_cnf V (F_irred_of kd_v) <-> SatModel.sat_cnf V F) (iff_refl _) _ (eq_sym HF_dec))
                                                    (iff_trans (Heq_p V)
                                                    (iff_trans (eq_ind _ (fun F => SatModel.sat_cnf V (F_irred_of kd_p) <-> SatModel.sat_cnf V F) (iff_refl _) _ (eq_sym HF_bt))
                                                    (iff_trans (Heq_bt_ar V) (Heq_sr V)))))). }
                                iApply wp_block_nil.
                                iApply (Kdel_bool_elim kuf_p _);                [exact Logic.I | iFrame "Hkuf"].
                                iApply Kseq_elim_normal. iApply wp_block_nil.
                                iApply (Kdel_int_elim cf_p confl);              [exact Logic.I | iFrame "Hcf"].
                                iApply (Kdel_int_elim idx1_p 1);                [exact Logic.I | iFrame "Hidx1"].
                                iApply (Kdel_int_elim btsz_p c_v.(kc_trail_sz));[exact Logic.I | iFrame "Hbtsz"].
                                iApply (Kdel_int_elim ncand_p (-cand));         [exact Logic.I | iFrame "Hncand"].
                                iApply Kseq_elim_normal. iApply wp_block_nil.
                                iApply (Kdel_int_elim cm_p cm);                 [exact Logic.I | iFrame "Hcm"].
                                iApply (Kdel_int_elim cs_p cs);                 [exact Logic.I | iFrame "Hcs"].
                                iApply (Kdel_int_elim cand_p cand);             [exact Logic.I | iFrame "Hcand"].
                                iApply (Kdel_int_elim ph_p ph);                 [exact Logic.I | iFrame "Hph"].
                                iApply Kseq_elim_normal. iApply wp_block_nil.
                                iApply Kseq_elim_normal.
                                iApply (Hnext_v kd_sr lm_v (budget - 1) ltac:(lia) Hinv_sr Heq_id_sr
                                          Hmv_sr Hkuf_f Hlvl_sr Hel_sr Hh_sr Ho_sr He_sr
                                          Hlen_lmv Hib_lmv Ht0_lmv Ht1_lmv
                                          with "[$Hm_cd $Hvv $Hel $Hkuv $Hv $Hbud $Hmv_l $Hone $Hzero $Hst $Hk $Hpu $Hal $Hplm $Hllm $Hout_bb Hkst Hm Hku Hc_rsr Hk_rsr]").
                                unfold kernel_rawR, coreR; iFrame.
                       *** (* `confl < 0`: optionally prune negated model literals, then `k->backtrack(0);` *)
                           iIntros (Hcf_lt) "Hcf". apply bool_decide_eq_false in Hcf_lt.
                           pose proof (kinv_core _ _ Hinv_p) as Hcwf_p.
                           pose proof (kinv_db   _ _ Hinv_p) as Hdb_p0.
                           iEval (unfold kernel_rawR) in "Hkraw_p".
                           iDestruct "Hkraw_p" as "(Hkst & Hcore_p & Hheur_p & Hdb_p & Hwatch_p & Hocc_p & Hext_p)".
                           iStep wp_decl_k_all_assigned with "Hm_cd Hk Hst Hkst Hcore_p";
                             [reflexivity | exact Hcwf_p |];
                             iIntros (aa_p) "Hk Hst Hkst Hcore_p Haa".
                           set (aa_b := bool_decide (kd_p.(kd_core).(kc_trail_sz) + kd_p.(kd_core).(kc_eliminated_vars) = kd_p.(kd_core).(kc_max_var))) in *.
                           match goal with |- _ (wp_block _ ?rho_aa (_ :: ?ss_aa) ?K_aa) =>
                             set (ρ_aa0 := rho_aa); set (ss_aa0 := ss_aa); set (K_aa0 := K_aa)
                           end.
                           assert (Hafter_aa : forall (lm_f : list Z),
                             Z.of_nat (length lm_f) = 2 * N + 2 ->
                             List.Forall int_bound lm_f ->
                             lm_f !! Z.to_nat (2 * N) = Some 0 ->
                             lm_f !! Z.to_nat (2 * N + 1) = Some 0 ->
                             denoteModule inc_tu **
                             aa_p   |-> primR Tbool 1$m (Vbool aa_b) **
                             cf_p   |-> primR Tint 1$m (Vint confl) **
                             idx1_p |-> primR Tint 1$m (Vint 1) **
                             btsz_p |-> primR Tint 1$m (Vint c_v.(kc_trail_sz)) **
                             ncand_p|-> primR Tint 1$m (Vint (-cand)) **
                             cm_p   |-> primR Tint 1$m (Vint cm) **
                             cs_p   |-> primR Tint 1$m (Vint cs) **
                             cand_p |-> primR Tint 1$m (Vint cand) **
                             ph_p   |-> primR Tint 1$m (Vint ph) **
                             vv_p   |-> primR Tint 1$m (Vint vv) **
                             el_p   |-> primR Tint 1$m (Vint el) **
                             kuv_p  |-> primR Tbool 1$m (Vbool false) **
                             v_p    |-> primR Tint 1$m (Vint v) **
                             bud_p  |-> primR Tint 1$m (Vint (budget - 1)) **
                             mv_p   |-> primR Tint 1$m (Vint N) **
                             one_p  |-> primR Tint 1$m (Vint 1) **
                             zero_p |-> primR Tint 1$m (Vint 0) **
                             this   |-> structR inc_cls 1$m **
                             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                             this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                             this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
                             int_arrR 1 sc0.(p_lmark) lm_f **
                             kp |-> structR kernel_cls 1$m **
                             coreR kp 1 kd_p.(kd_core) ** heurR kp 1 kd_p.(kd_heur) ** dbR kp 1 kd_p.(kd_db) **
                             watchR kp 1 kd_p.(kd_watch) ** occR kp 1 kd_p.(kd_occ) ** extR kp 1 kd_p.(kd_ext) **
                             OutF_bb
                             |-- wp_block inc_tu ρ_aa0 ss_aa0 K_aa0).
                           { unfold ρ_aa0, ss_aa0, K_aa0.
                             intros lm_f Hlen_f Hib_f Ht0_f Ht1_f.
                             iIntros "(#Hm_aa & Haa & Hcf & Hidx1 & Hbtsz & Hncand & Hcm & Hcs & Hcand & Hph & Hvv & Hel & Hkuv & Hv & Hbud & Hmv_l & Hone & Hzero & Hst & Hk & Hpu & Hal & Hplm & Hllm & Hkst & Hcore_p & Hheur_p & Hdb_p & Hwatch_p & Hocc_p & Hext_p & Hout_bb)".
                             iStep wp_stmt_k_backtrack_0 with "Hm_aa Hk Hst Hkst Hcore_p";
                               [reflexivity | exact Hcwf_p |].
                             iIntros (c_bt (Hcwf_bt & Hmv_bt & Hku_bt & Hlvl_bt & Hev_bt & Hel_bt & Hl0_bt))
                               "Hk Hst Hkst Hcore_bt".
                             rewrite Hmv_p in Hmv_bt; rewrite Hnu_p in Hku_bt.
                             set (kd_bt := {| kd_core := c_bt; kd_heur := kd_p.(kd_heur); kd_db := kd_p.(kd_db);
                                              kd_watch := kd_p.(kd_watch); kd_occ := kd_p.(kd_occ);
                                              kd_ext := kd_p.(kd_ext) |}) in *.
                             assert (HF_bt : F_irred_of kd_bt = F_irred_of kd_p)
                               by (unfold F_irred_of, level0_unit_clauses, kd_bt; simpl; rewrite Hl0_bt; reflexivity).
                             assert (Hinv_bt : KernelInv F0 kd_bt).
                             { assert (Hdb_bt : DbWF c_bt.(kc_max_var) (elim_of_core c_bt) kd_p.(kd_db)).
                               { rewrite Hmv_bt -Hmv_p; apply (DbWF_mono_elim_false _ (elim_of_core kd_p.(kd_core)));
                                   [intros u; right; exact (Hel_bt u) | exact Hdb_p0]. }
                               constructor; simpl;
                                 [exact Hcwf_bt | rewrite Hmv_bt -Hmv_p; exact (kinv_heur _ _ Hinv_p) | exact Hdb_bt |
                                  rewrite Hmv_bt -Hmv_p; exact (kinv_watch _ _ Hinv_p) |
                                  rewrite Hmv_bt -Hmv_p; exact (kinv_occ _ _ Hinv_p) |
                                  rewrite Hmv_bt -Hmv_p; exact (kinv_ext _ _ Hinv_p) |].
                               constructor; simpl; [rewrite Hku_bt; discriminate|].
                               intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_p) Hnu_p) as [Hpre_p [Hdb_ent_p _]].
                               change (level0_unit_clauses c_bt ++ active_irred_clauses (kd_db kd_p)) with (F_irred_of kd_bt).
                               rewrite HF_bt; refine (conj Hpre_p (conj Hdb_ent_p (reason_inv_level0 kd_bt Hcwf_bt Hlvl_bt))). }
                             assert (Heq_id_bt : InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_bt)).
                             { intros V; exact (iff_trans (Heq_v V)
                                                 (iff_trans (eq_ind _ (fun F => SatModel.sat_cnf V (F_irred_of kd_v) <-> SatModel.sat_cnf V F) (iff_refl _) _ (eq_sym HF_dec))
                                                 (iff_trans (Heq_p V)
                                                            (eq_ind _ (fun F => SatModel.sat_cnf V (F_irred_of kd_p) <-> SatModel.sat_cnf V F) (iff_refl _) _ (eq_sym HF_bt))))). }
                             assert (Hel_bt' : forall u : Z, elim_of_core c_bt u = elim_of_core idt.(id_kd).(kd_core) u).
                             { intros u; rewrite (Hel_bt u) (Hel_p u).
                               exact (Hel_v u). }
                             iApply wp_block_nil.
                             iApply (Kdel_bool_elim aa_p aa_b);              [exact Logic.I | iFrame "Haa"].
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply (Kdel_int_elim cf_p confl);              [exact Logic.I | iFrame "Hcf"].
                             iApply (Kdel_int_elim idx1_p 1);                [exact Logic.I | iFrame "Hidx1"].
                             iApply (Kdel_int_elim btsz_p c_v.(kc_trail_sz));[exact Logic.I | iFrame "Hbtsz"].
                             iApply (Kdel_int_elim ncand_p (-cand));         [exact Logic.I | iFrame "Hncand"].
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply (Kdel_int_elim cm_p cm);                 [exact Logic.I | iFrame "Hcm"].
                             iApply (Kdel_int_elim cs_p cs);                 [exact Logic.I | iFrame "Hcs"].
                             iApply (Kdel_int_elim cand_p cand);             [exact Logic.I | iFrame "Hcand"].
                             iApply (Kdel_int_elim ph_p ph);                 [exact Logic.I | iFrame "Hph"].
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply Kseq_elim_normal.
                             iApply (Hnext_v kd_bt lm_f (budget - 1) ltac:(lia) Hinv_bt Heq_id_bt
                                       Hmv_bt Hku_bt Hlvl_bt Hel_bt' Hh_p Ho_p He_p
                                       Hlen_f Hib_f Ht0_f Ht1_f
                                       with "[$Hm_aa $Hvv $Hel $Hkuv $Hv $Hbud $Hmv_l $Hone $Hzero $Hst $Hk $Hpu $Hal $Hplm $Hllm $Hout_bb Hkst Hcore_bt Hheur_p Hdb_p Hwatch_p Hocc_p Hext_p]").
                             unfold kernel_rawR; simpl; iFrame. }
                           iStep (wp_block_if_then_r inc_tu _ _ _ _ _ aa_b
                                     (aa_p |-> primR Tbool 1$m (Vbool aa_b)))
                             with "Haa";
                             [intros ?; apply wp_op_local_bool_only; reflexivity |].
                           iSplit.
                           ---- (* `all_asgn == true`: check `bad = k->find_falsified_clause()` *)
                                iIntros (Haa_t) "Haa".
                                iStep wp_decl_k_find_falsified_clause with "Hm_cd Hk Hst Hkst Hcore_p Hdb_p";
                                  [reflexivity | exact Hcwf_p | exact Hdb_p0 |];
                                  iIntros (bad_p bad_ret Hbad_cases) "Hk Hst Hkst Hcore_p Hdb_p Hbad".
                                assert (Hib_bad : int_bound bad_ret)
                                  by (destruct Hbad_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (bad_ret < 0))
                                          (bad_p |-> primR Tint 1$m (Vint bad_ret)))
                                  with "Hbad";
                                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_bad | exact int_bound_0 | solve_cmp] |].
                                iSplit.
                                ++++ (* `bad < 0`: prune `-tlit` in `lit_mark_buf` for `ti = base_tsz .. end_tsz - 1` *)
                                     iIntros (Hbad_lt) "Hbad".
                                     set (base_tsz := c_v.(kc_trail_sz)) in *.
                                     set (end_tsz  := kd_p.(kd_core).(kc_trail_sz)) in *.
                                     pose proof (cwf_tsz_bnd _ _ Hcwf_v) as Hbtsz_b; fold base_tsz in Hbtsz_b.
                                     pose proof (cwf_tsz_bnd _ _ Hcwf_p) as Hetsz_b; fold end_tsz in Hetsz_b.
                                     assert (Hb_le_e : base_tsz <= end_tsz).
                                     { unfold end_tsz; simpl in Htsz_p; unfold base_tsz; lia. }
                                     assert (Hib_btsz : int_bound base_tsz)
                                       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                     assert (Hib_etsz : int_bound end_tsz)
                                       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                     iApply (wp_block_decl_int_r inc_tu _ "ti"%pstring _ _ _ base_tsz
                                               (btsz_p |-> primR Tint 1$m (Vint base_tsz))
                                               with "[$Hbtsz Hbad Haa Hcf Hidx1 Hncand Hcm Hcs Hcand Hph Hvv Hel Hkuv Hv Hbud Hmv_l Hone Hzero Hst Hk Hpu Hal Hplm Hllm Hkst Hcore_p Hheur_p Hdb_p Hwatch_p Hocc_p Hext_p Hout_bb]");
                                       [reflexivity | intros ? ?; apply wp_op_local_int_only; reflexivity |].
                                     iIntros (ti_p) "Hbtsz Hti".
                                     iEval (unfold coreR) in "Hcore_p".
                                     iDestruct "Hcore_p" as "(Hm_p & Hku_p & Hl_p & Hts_p & Hp_p & He_p & Hpv_p & Hpl_p & Hpt_p & Hpr_p & Hpp_p & Hpe_p & Hptr_p & Hpc_p & Hvals_p & Hvlevel_p & Hvtrail_p & Hvreason_p & Hvphase_p & Hvelim_p & Htrail_p & Hctrl_p)".
                                     iStep wp_decl_k_field_int with "Hk Hst Hkst Hts_p"; [reflexivity|];
                                       iIntros (etsz_p) "Hk Hst Hkst Hts_p Hetsz".
                                     set (I_ti := fun (rem_ti : nat) =>
                                       (Exists (ti : Z) (lm_t : list Z),
                                          [| ti = end_tsz - Z.of_nat rem_ti /\
                                             base_tsz <= ti <= end_tsz /\
                                             Z.of_nat (length lm_t) = 2 * N + 2 /\
                                             List.Forall int_bound lm_t /\
                                             lm_t !! Z.to_nat (2 * N) = Some 0 /\
                                             lm_t !! Z.to_nat (2 * N + 1) = Some 0 |] **
                                          denoteModule inc_tu **
                                          ti_p   |-> primR Tint 1$m (Vint ti) **
                                          etsz_p |-> primR Tint 1$m (Vint end_tsz) **
                                          zero_p |-> primR Tint 1$m (Vint 0) **
                                          this   |-> structR inc_cls 1$m **
                                          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                          this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
                                          int_arrR 1 sc0.(p_lmark) lm_t **
                                          kp |-> structR kernel_cls 1$m **
                                          kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_trail)) **
                                          int_arrR 1 kd_p.(kd_core).(p_trail) kd_p.(kd_core).(l_trail) **
                                          (bad_p  |-> primR Tint 1$m (Vint bad_ret) **
                                           aa_p   |-> primR Tbool 1$m (Vbool aa_b) **
                                           cf_p   |-> primR Tint 1$m (Vint confl) **
                                           idx1_p |-> primR Tint 1$m (Vint 1) **
                                           btsz_p |-> primR Tint 1$m (Vint base_tsz) **
                                           ncand_p|-> primR Tint 1$m (Vint (-cand)) **
                                           cm_p   |-> primR Tint 1$m (Vint cm) **
                                           cs_p   |-> primR Tint 1$m (Vint cs) **
                                           cand_p |-> primR Tint 1$m (Vint cand) **
                                           ph_p   |-> primR Tint 1$m (Vint ph) **
                                           vv_p   |-> primR Tint 1$m (Vint vv) **
                                           el_p   |-> primR Tint 1$m (Vint el) **
                                           kuv_p  |-> primR Tbool 1$m (Vbool false) **
                                           v_p    |-> primR Tint 1$m (Vint v) **
                                           bud_p  |-> primR Tint 1$m (Vint (budget - 1)) **
                                           mv_p   |-> primR Tint 1$m (Vint N) **
                                           one_p  |-> primR Tint 1$m (Vint 1) **
                                           this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                                           this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint kd_p.(kd_core).(kc_max_var)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool 1$m (Vbool kd_p.(kd_core).(kc_unsat)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint 1$m (Vint kd_p.(kd_core).(kc_level)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint 1$m (Vint end_tsz) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint 1$m (Vint kd_p.(kd_core).(kc_propagated)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint 1$m (Vint kd_p.(kd_core).(kc_eliminated_vars)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_vals)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_vlevel)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_vtrail)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_vreason)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_vphase)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_velim)) **
                                           kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr kd_p.(kd_core).(p_control)) **
                                           int_arrR 1 kd_p.(kd_core).(p_vals) kd_p.(kd_core).(l_vals) **
                                           int_arrR 1 kd_p.(kd_core).(p_vlevel) kd_p.(kd_core).(l_vlevel) **
                                           int_arrR 1 kd_p.(kd_core).(p_vtrail) kd_p.(kd_core).(l_vtrail) **
                                           int_arrR 1 kd_p.(kd_core).(p_vreason) kd_p.(kd_core).(l_vreason) **
                                           int_arrR 1 kd_p.(kd_core).(p_vphase) kd_p.(kd_core).(l_vphase) **
                                           int_arrR 1 kd_p.(kd_core).(p_velim) kd_p.(kd_core).(l_velim) **
                                           int_arrR 1 kd_p.(kd_core).(p_control) kd_p.(kd_core).(l_control) **
                                           heurR kp 1 kd_p.(kd_heur) ** dbR kp 1 kd_p.(kd_db) **
                                           watchR kp 1 kd_p.(kd_watch) ** occR kp 1 kd_p.(kd_occ) ** extR kp 1 kd_p.(kd_ext) **
                                           OutF_bb))%I).
                                     iApply (wp_block_while_fuel inc_tu _ _ _ [] _ I_ti (Z.to_nat (end_tsz - base_tsz))
                                               with "[Hti Hetsz Hzero Hst Hk Hplm Hllm Hkst Hptr_p Htrail_p Hbad Haa Hcf Hidx1 Hbtsz Hncand Hcm Hcs Hcand Hph Hvv Hel Hkuv Hv Hbud Hmv_l Hone Hpu Hal Hm_p Hku_p Hl_p Hts_p Hp_p He_p Hpv_p Hpl_p Hpt_p Hpr_p Hpp_p Hpe_p Hpc_p Hvals_p Hvlevel_p Hvtrail_p Hvreason_p Hvphase_p Hvelim_p Hctrl_p Hheur_p Hdb_p Hwatch_p Hocc_p Hext_p Hout_bb]").
                                     **** (* `rem_ti = 0` (`ti = end_tsz`) *)
                                          unfold I_ti.
                                          iDestruct 1 as (ti lm_t (Hti_eq & _ & Hlen_t & Hib_t & Ht0_t & Ht1_t))
                                            "(#Hm_ti & Hti & Hetsz & Hzero & Hst & Hk & Hplm & Hllm & Hkst & Hptr_p & Htrail_p & Hbad & Haa & Hcf & Hidx1 & Hbtsz & Hncand & Hcm & Hcs & Hcand & Hph & Hvv & Hel & Hkuv & Hv & Hbud & Hmv_l & Hone & Hpu & Hal & Hm_p & Hku_p & Hl_p & Hts_p & Hp_p & He_p & Hpv_p & Hpl_p & Hpt_p & Hpr_p & Hpp_p & Hpe_p & Hpc_p & Hvals_p & Hvlevel_p & Hvtrail_p & Hvreason_p & Hvphase_p & Hvelim_p & Hctrl_p & Hheur_p & Hdb_p & Hwatch_p & Hocc_p & Hext_p & Hout_bb)".
                                          replace ti with end_tsz in * by lia.
                                          iStep (wp_cmp_locals inc_tu _ Blt "ti"%pstring "end_tsz"%pstring ti_p etsz_p 1 1 end_tsz end_tsz false)
                                            with "Hti Hetsz";
                                            [reflexivity | reflexivity | exact Hib_etsz | exact Hib_etsz | solve_cmp |].
                                          iIntros (ft_ti Hft_ti) "[Hti Hetsz]". iSplitR; [done|].
                                          iApply wp_block_nil.
                                          iApply (Kdel_int_elim etsz_p end_tsz); [exact Logic.I | iFrame "Hetsz"].
                                          iApply (Kdel_int_elim ti_p end_tsz);   [exact Logic.I | iFrame "Hti"].
                                          iApply Kseq_elim_normal. iApply wp_block_nil.
                                          iApply (Kdel_int_elim bad_p bad_ret);  [exact Logic.I | iFrame "Hbad"].
                                          iApply Kseq_elim_normal.
                                          iApply (Hafter_aa lm_t Hlen_t Hib_t Ht0_t Ht1_t
                                                    with "[$Hm_ti $Haa $Hcf $Hidx1 $Hbtsz $Hncand $Hcm $Hcs $Hcand $Hph $Hvv $Hel $Hkuv $Hv $Hbud $Hmv_l $Hone $Hzero $Hst $Hk $Hpu $Hal $Hplm $Hllm $Hkst $Hheur_p $Hdb_p $Hwatch_p $Hocc_p $Hext_p $Hout_bb Hm_p Hku_p Hl_p Hts_p Hp_p He_p Hpv_p Hpl_p Hpt_p Hpr_p Hpp_p Hpe_p Hptr_p Hpc_p Hvals_p Hvlevel_p Hvtrail_p Hvreason_p Hvphase_p Hvelim_p Htrail_p Hctrl_p]").
                                          unfold coreR; iFrame.
                                     **** (* `rem_ti = S rem_ti'` (`ti < end_tsz`) *)
                                          intros rem_ti'. unfold I_ti.
                                          iDestruct 1 as (ti lm_t (Hti_eq & Hti_b & Hlen_t & Hib_t & Ht0_t & Ht1_t))
                                            "(#Hm_ti & Hti & Hetsz & Hzero & Hst & Hk & Hplm & Hllm & Hkst & Hptr_p & Htrail_p & Hrest_ti)".
                                          assert (Hti_lt : 0 <= ti < end_tsz) by lia.
                                          assert (Hib_ti  : int_bound ti)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                          assert (Hib_ti1 : int_bound (ti + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                          destruct (cwf_trail_entries _ _ Hcwf_p ti Hti_lt)
                                            as [tlit [Hlk_tlit [Hvtlit _]]].
                                          rewrite Hmv_p in Hvtlit.
                                          assert (Hib_tlit  : int_bound tlit)
                                            by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                          assert (Hib_ntlit : int_bound (-tlit))
                                            by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                          pose proof (CdclModel.valid_lit_n_neg N tlit Hvtlit) as Hvntlit.
                                          set (opp_s := CdclModel.model_lit_index (-tlit)).
                                          pose proof (CdclModel.model_lit_index_bounds N (-tlit) Hvntlit) as Hopp_b; fold opp_s in Hopp_b.
                                          destruct (lookup_lt_is_Some_2 lm_t (Z.to_nat opp_s) ltac:(lia)) as [old_m Hlk_opp].
                                          iStep (wp_cmp_locals inc_tu _ Blt "ti"%pstring "end_tsz"%pstring ti_p etsz_p 1 1 ti end_tsz true)
                                            with "Hti Hetsz";
                                            [reflexivity | reflexivity | exact Hib_ti | exact Hib_etsz | solve_cmp |].
                                          iIntros (ft_ti Hft_ti) "[Hti Hetsz]". iExists true. iSplitR; [done|].
                                          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hptr_p Htrail_p Hti";
                                            [discriminate | reflexivity | reflexivity | lia | exact Hlk_tlit |];
                                            iIntros (tlit_p) "Hk Hst Hkst Hptr_p Htrail_p Hti Htlit".
                                          iStep wp_decl_int_neg_var with "Htlit";
                                            [discriminate | reflexivity | exact Hib_tlit | exact Hib_ntlit |];
                                            iIntros (ntlit_p) "Htlit Hntlit".
                                          iStep wp_decl_k_lit_index with "Hm_ti Hk Hst Hkst Hntlit";
                                            [discriminate | reflexivity | reflexivity |
                                             unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
                                            iIntros (opps_p) "Hk Hst Hkst Hntlit Hopps".
                                          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hplm Hllm Hst Hopps Hzero";
                                            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_opp |];
                                            iIntros "Hplm Hllm Hst Hopps Hzero".
                                          iStep (wp_stmt_op_local_const inc_tu _ "ti"%pstring Badd) with "Hti";
                                            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_ti | exact int_bound_1 | exact Hib_ti1 | reflexivity |];
                                            iIntros "Hti".
                                          iApply wp_block_nil.
                                          iApply (Kdel_int_elim opps_p opp_s);    [exact Logic.I | iFrame "Hopps"].
                                          iApply (Kdel_int_elim ntlit_p (-tlit)); [exact Logic.I | iFrame "Hntlit"].
                                          iApply (Kdel_int_elim tlit_p tlit);     [exact Logic.I | iFrame "Htlit"].
                                          iApply Kloop_elim_normal. iNext.
                                          set (lm_t' := <[Z.to_nat opp_s := 0]> lm_t).
                                          unfold I_ti; iExists (ti + 1), lm_t'; iFrame "∗ #"; iPureIntro.
                                          refine (conj ltac:(lia) (conj ltac:(lia)
                                                   (conj (ltac:(unfold lm_t'; rewrite length_insert; exact Hlen_t))
                                                   (conj (Forall_insert_Z _ _ _ _ Hib_t int_bound_0) (conj _ _))))).
                                          ----- unfold lm_t'; rewrite list_lookup_insert_ne; [exact Ht0_t | lia].
                                          ----- unfold lm_t'; rewrite list_lookup_insert_ne; [exact Ht1_t | lia].
                                     **** unfold I_ti; iExists base_tsz, lm_v; iFrame "∗ #"; iPureIntro.
                                          exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlen_lmv (conj Hib_lmv (conj Ht0_lmv Ht1_lmv))))).
                                ++++ (* `bad >= 0`: skip pruning *)
                                     iIntros (_) "Hbad".
                                     iApply wp_block_nil.
                                     iApply (Kdel_int_elim bad_p bad_ret); [exact Logic.I | iFrame "Hbad"].
                                     iApply Kseq_elim_normal.
                                     iApply (Hafter_aa lm_v Hlen_lmv Hib_lmv Ht0_lmv Ht1_lmv); iFrame "∗ #".
                           ---- (* `all_asgn == false`: skip pruning *)
                                iIntros (_) "Haa".
                                iApply (Hafter_aa lm_v Hlen_lmv Hib_lmv Ht0_lmv Ht1_lmv); iFrame "∗ #".
                   --- (* `cm == 0`: already pruned, advance `v` *)
                       iIntros (_) "Hcm".
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim cm_p cm);     [exact Logic.I | iFrame "Hcm"].
                       iApply (Kdel_int_elim cs_p cs);     [exact Logic.I | iFrame "Hcs"].
                       iApply (Kdel_int_elim cand_p cand); [exact Logic.I | iFrame "Hcand"].
                       iApply (Kdel_int_elim ph_p ph);     [exact Logic.I | iFrame "Hph"].
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal.
                       iApply (Hnext_v kd_v lm_v budget Hbud_b Hinv_v Heq_v
                                 Hmv_v Hnu_v Hlvl_v Hel_v Hh_v Ho_v He_v
                                 Hlen_lmv Hib_lmv Ht0_lmv Ht1_lmv
                                 with "[$Hm_cd $Hvv $Hel $Hkuv $Hv $Hbud $Hmv_l $Hone $Hzero $Hst $Hk $Hpu $Hal $Hplm $Hllm $Hout_bb Hkst Hcore_v Hheur Hdb Hwatch Hocc Hext]").
                       unfold kernel_rawR; iFrame.
                ** (* `vv != 0`: already root-assigned, advance `v` *)
                   iIntros (_) "Hvv".
                   iApply wp_block_nil.
                   iApply Kseq_elim_normal.
                   iApply (Hnext_v kd_v lm_v budget Hbud_b Hinv_v Heq_v
                             Hmv_v Hnu_v Hlvl_v Hel_v Hh_v Ho_v He_v
                             Hlen_lmv Hib_lmv Ht0_lmv Ht1_lmv
                             with "[$Hm_v $Hvv $Hel $Hkuv $Hv $Hbud $Hmv_l $Hone $Hzero $Hst $Hk $Hpu $Hal $Hplm $Hllm $Hout_bb Hkst Hcore_v Hheur Hdb Hwatch Hocc Hext]").
                   unfold kernel_rawR; iFrame.
             ++ (* `el != 0`: eliminated variable, advance `v` *)
                iIntros (_) "Hel".
                iApply (Hnext_v kd_v lm_v budget Hbud_b Hinv_v Heq_v
                          Hmv_v Hnu_v Hlvl_v Hel_v Hh_v Ho_v He_v
                          Hlen_lmv Hib_lmv Ht0_lmv Ht1_lmv
                          with "[$Hm_v $Hvv $Hel $Hkuv $Hv $Hbud $Hmv_l $Hone $Hzero $Hst $Hk $Hpu $Hal $Hplm $Hllm $Hout_bb Hkst Hcore_v Hheur Hdb Hwatch Hocc Hext]").
                unfold kernel_rawR; iFrame.
        * (* `v > N` in `S rem_v'` (when `budget <= 0` set `v = N + 1` early): clear `lit_mark_buf` and return *)
          apply bool_decide_eq_false_1 in Hv_le.
          assert (Hv_eq_n1 : v = N + 1) by lia; subst v.
          iExists false. iSplitR; [done|].
          unfold OutF_bb, PostQ_bb.
          iDestruct "Hout_bb" as "(Hku0 & Hvc & Hac & Horig & Hprot & Hqry & Hrc & Hrng & Hnreph & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3 & HQ)".
          iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring) with "Hv";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
          iEval (unfold kernel_rawR) in "Hkraw_v".
          iDestruct "Hkraw_v" as "[Hkst Hk_rv]".
          iApply (wp_lmark_fill_vars_loop _ "v"%pstring "neg_v"%pstring "s0"%pstring "s1"%pstring "mv"%pstring "zero"%pstring
                    [] _ this kp sc0.(p_lmark) v_p mv_p zero_p N 0 lm_v
                    with "[$Hm_v $Hv $Hmv_l $Hzero $Hst $Hk $Hplm $Hllm $Hkst Hbud Hone Hpu Hal Hk_rv Hku0 Hvc Hac Horig Hprot Hqry Hrc Hrng Hnreph Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 HQ]");
            [reflexivity | reflexivity | reflexivity | reflexivity |
             discriminate | discriminate | discriminate |
             discriminate | discriminate | discriminate | discriminate |
             discriminate | discriminate | discriminate | discriminate | discriminate |
             exact HN_b | exact int_bound_0 | exact Hlen_lmv | exact Hib_lmv | exact Ht0_lmv | exact Ht1_lmv |].
          iIntros (lm_end (Hlen_lme & _ & Hlow_lme & Ht0_lme & Ht1_lme)) "Hv Hmv_l Hzero Hst Hk Hplm Hllm Hkst".
          iApply wp_block_nil.
          iApply (Kdel_int_elim v_p (N + 1));   [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_int_elim bud_p budget);  [exact Logic.I | iFrame "Hbud"].
          iApply (Kdel_int_elim mv_p N);        [exact Logic.I | iFrame "Hmv_l"].
          iApply (Kdel_int_elim one_p 1);       [exact Logic.I | iFrame "Hone"].
          iApply (Kdel_int_elim zero_p 0);      [exact Logic.I | iFrame "Hzero"].
          iApply (Kdel_bool_elim ku0_p false);  [exact Logic.I | iFrame "Hku0"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          pose proof (lmark_all_zero_from_lookup N lm_end (proj1 HN_b) Hlen_lme Hlow_lme Ht0_lme Ht1_lme) as Hzero_lme.
          pose proof (sc_replace_lmark_wf N sc0 lm_end Hscwf0 Hlen_lme Hzero_lme) as Hsc_end.
          destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
          pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                        idt (sc_replace_lmark sc0 lm_end) kd_v Hact0 Hpu0_f Hku0_f Hinv_v
                        Hmv_v Hnu_v Hlvl_v
                        (fun u Hu Hpu => eq_trans (Hel_v u) (Hp2_0 Hpu0_f Hku0_f u Hu Hpu))
                        He_v Hsc_end Heq_v) as Hact_fin.
          iApply ("HQ" $! rp (idt_update_kd_sc idt (sc_replace_lmark sc0 lm_end) kd_v)
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hk_rv] Hrp").
          -- simpl; rewrite Hh_v; refine (conj Hmv_v (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj eq_refl (conj eq_refl (conj (fun Hbad => ltac:(congruence))
                     (fun _ => conj eq_refl (conj Hlvl_v eq_refl))))))))))))))).
          -- unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_fin.
      + (* Establish initial `I_bb (S (Z.to_nat N))` *)
        iEval (rewrite (f_equal Vbool Hku1_f)) in "Hku0".
        unfold I_bb, OutF_bb.
        iExists kd1, lm_init, 1, 128; iFrame "∗ #"; iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj (fun Hbad => ltac:(discriminate)) (conj ltac:(lia)
                 (conj Hinv1 (conj Heq1 (conj Hmv1 (conj Hku1_f (conj Hlvl1_0
                 (conj Hel1 (conj Hh1 (conj Ho1 (conj He1
                 (conj Hlen_lmi (conj Hib_lmi (conj Ht0_lmi Ht1_lmi)))))))))))))))).
  Qed.

End BackboneRoundProof.

(* ========================================================================== *)
(** ** 4. Block-Level UIP Conflict Clause Shrinking (`shrink_learnt_len`)     *)
(* ========================================================================== *)

Section ShrinkLearntPure.

  Definition shrink_open_vars (N : Z) (dom : list Z) : list Z :=
    List.filter (fun v => Z.eqb (z_nth dom v 0) 2) (List.map Z.of_nat (seq 1 (Z.to_nat N))).

  Definition shrink_false_lit (c : CoreData) (v : Z) : Z :=
    - z_nth c.(l_trail) (vtrail_of_core c v) 0.

  Definition shrink_other_lits (c : CoreData) (blevel cur_len : Z) (lb : list Z) : list Z :=
    z_nth lb 0 0 ::
      List.filter (fun l => negb (Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel))
                  (drop 1 (take (Z.to_nat cur_len) lb)).

  Lemma shrink_open_vars_iff (N : Z) (dom : list Z) (v : Z) :
    In v (shrink_open_vars N dom) <-> (1 <= v <= N /\ z_nth dom v 0 = 2).
  Proof.
    unfold shrink_open_vars; rewrite filter_In in_map_iff; split.
    - intros [[vn [<- Hseq]] Heq2].
      apply in_seq in Hseq; apply Z.eqb_eq in Heq2; split; [lia | exact Heq2].
    - intros [Hv Heq2]; split.
      + exists (Z.to_nat v); split; [lia | apply in_seq; lia].
      + apply Z.eqb_eq; exact Heq2.
  Qed.

  Lemma shrink_open_vars_nodup (N : Z) (dom : list Z) :
    NoDup (shrink_open_vars N dom).
  Proof.
    unfold shrink_open_vars; apply NoDup_filter.
    assert (Hnd : forall k s, NoDup (List.map Z.of_nat (seq s k))).
    { induction k as [|k' IH]; intros s; simpl; [constructor|].
      constructor; [|exact (IH (S s))].
      intros Hin; apply in_map_iff in Hin as [x [Heq Hx]]; apply in_seq in Hx; lia. }
    exact (Hnd (Z.to_nat N) 1%nat).
  Qed.

  Local Lemma filter_map_seq_ext_except_add1 (f g : Z -> bool) (q : Z) (s k : nat) :
    Z.of_nat s <= q < Z.of_nat (s + k) ->
    f q = false -> g q = true ->
    (forall x : Z, x <> q -> g x = f x) ->
    length (List.filter g (List.map Z.of_nat (seq s k))) =
    S (length (List.filter f (List.map Z.of_nat (seq s k)))).
  Proof.
    revert s; induction k as [|k' IH]; intros s Hq Hfq Hgq Hoth; [lia|].
    cbn [seq List.map List.filter].
    destruct (Z.eq_dec (Z.of_nat s) q) as [<- | Hne].
    - rewrite Hgq Hfq /=; f_equal.
      replace (List.filter g (List.map Z.of_nat (seq (S s) k')))
        with (List.filter f (List.map Z.of_nat (seq (S s) k'))); [reflexivity|].
      apply filter_ext_in; intros x Hx.
      apply in_map_iff in Hx as [xn [<- Hxn]]; apply in_seq in Hxn.
      symmetry; apply Hoth; lia.
    - rewrite (Hoth (Z.of_nat s) Hne).
      assert (Hq' : Z.of_nat (S s) <= q < Z.of_nat (S s + k')) by lia.
      destruct (f (Z.of_nat s)); simpl; [f_equal|]; exact (IH (S s) Hq' Hfq Hgq Hoth).
  Qed.

  Local Lemma filter_map_seq_ext_except_sub1 (f g : Z -> bool) (q : Z) (s k : nat) :
    Z.of_nat s <= q < Z.of_nat (s + k) ->
    f q = true -> g q = false ->
    (forall x : Z, x <> q -> g x = f x) ->
    S (length (List.filter g (List.map Z.of_nat (seq s k)))) =
    length (List.filter f (List.map Z.of_nat (seq s k))).
  Proof.
    intros Hq Hfq Hgq Hoth; symmetry.
    exact (filter_map_seq_ext_except_add1 g f q s k Hq Hgq Hfq (fun x Hx => eq_sym (Hoth x Hx))).
  Qed.

  Lemma shrink_open_vars_set2_len (N : Z) (dom : list Z) (qv : Z) :
    1 <= qv <= N ->
    Z.of_nat (length dom) = N + 1 ->
    z_nth dom qv 0 <> 2 ->
    Z.of_nat (length (shrink_open_vars N (<[Z.to_nat qv := 2]> dom))) =
    Z.of_nat (length (shrink_open_vars N dom)) + 1.
  Proof.
    intros Hqv Hlen Hne2; unfold shrink_open_vars.
    pose proof (filter_map_seq_ext_except_add1
                  (fun v => Z.eqb (z_nth dom v 0) 2)
                  (fun v => Z.eqb (z_nth (<[Z.to_nat qv := 2]> dom) v 0) 2)
                  qv 1 (Z.to_nat N) ltac:(lia)) as Hstep.
    rewrite Hstep; [lia | apply Z.eqb_neq; exact Hne2 |
      rewrite z_nth_insert_eq; [reflexivity | lia] |].
    intros x Hx; unfold z_nth; rewrite list_lookup_insert_ne; [reflexivity | lia].
  Qed.

  Lemma shrink_open_vars_set0_len (N : Z) (dom : list Z) (tv : Z) :
    1 <= tv <= N ->
    Z.of_nat (length dom) = N + 1 ->
    z_nth dom tv 0 = 2 ->
    Z.of_nat (length (shrink_open_vars N (<[Z.to_nat tv := 0]> dom))) =
    Z.of_nat (length (shrink_open_vars N dom)) - 1.
  Proof.
    intros Htv Hlen Heq2; unfold shrink_open_vars.
    pose proof (filter_map_seq_ext_except_sub1
                  (fun v => Z.eqb (z_nth dom v 0) 2)
                  (fun v => Z.eqb (z_nth (<[Z.to_nat tv := 0]> dom) v 0) 2)
                  tv 1 (Z.to_nat N) ltac:(lia)) as Hstep.
    assert (Hs : S (length (List.filter (fun v => Z.eqb (z_nth (<[Z.to_nat tv := 0]> dom) v 0) 2) (List.map Z.of_nat (seq 1 (Z.to_nat N))))) =
                 length (List.filter (fun v => Z.eqb (z_nth dom v 0) 2) (List.map Z.of_nat (seq 1 (Z.to_nat N))))).
    { apply Hstep; [apply Z.eqb_eq; exact Heq2 | rewrite z_nth_insert_eq; [reflexivity | lia] |].
      intros x Hx; unfold z_nth; rewrite list_lookup_insert_ne; [reflexivity | lia]. }
    lia.
  Qed.

  Lemma shrink_open_vars_set1_eq (N : Z) (dom : list Z) (jv : Z) :
    1 <= jv <= N ->
    Z.of_nat (length dom) = N + 1 ->
    z_nth dom jv 0 <> 2 ->
    shrink_open_vars N (<[Z.to_nat jv := 1]> dom) = shrink_open_vars N dom.
  Proof.
    intros Hjv Hlen Hne2; unfold shrink_open_vars.
    apply filter_ext_in; intros v Hv.
    apply in_map_iff in Hv as [vn [<- Hvn]]; apply in_seq in Hvn.
    destruct (Z.eq_dec (Z.of_nat vn) jv) as [<- | Hne].
    - rewrite z_nth_insert_eq; [|lia].
      symmetry; apply Z.eqb_neq; exact Hne2.
    - rewrite z_nth_insert_ne; [reflexivity | lia..].
  Qed.

  Lemma shrink_open_vars_singleton (N : Z) (dom : list Z) (tv : Z) :
    Z.of_nat (length (shrink_open_vars N dom)) = 1 ->
    In tv (shrink_open_vars N dom) ->
    shrink_open_vars N dom = [tv].
  Proof.
    intros Hlen Hin.
    destruct (shrink_open_vars N dom) as [|x [|y rest]]; simpl in *; try lia.
    destruct Hin as [-> | []]; reflexivity.
  Qed.

  Lemma cwf_false_lit_props (nc : Z) (c : CoreData) (l : Z) :
    CoreWF nc c ->
    CdclModel.valid_lit_n c.(kc_max_var) l ->
    assign_of_core c l = -1 ->
    let v := SatModel.lit_var l in
    1 <= v <= c.(kc_max_var) /\
    assign_of_core c v <> 0 /\
    0 <= vtrail_of_core c v < c.(kc_trail_sz) /\
    z_nth c.(l_trail) (vtrail_of_core c v) 0 = -l /\
    shrink_false_lit c v = l.
  Proof.
    intros Hcwf Hvl Hal v.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hv_rng; fold v in Hv_rng.
    destruct (cwf_vals_sym _ _ Hcwf l Hvl) as [_ Hsy].
    assert (Hav : assign_of_core c v <> 0).
    { unfold v, SatModel.lit_var; destruct Hvl;
        destruct (Z_lt_ge_dec 0 l);
        [replace (Z.abs l) with l by lia; lia | replace (Z.abs l) with (-l) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hcwf v Hv_rng Hav) as [_ [Hvt Hvar_tr]].
    destruct (cwf_trail_entries _ _ Hcwf _ Hvt) as [tj [Hlk_tj [Hvtj [_ [Ha_tj _]]]]].
    pose proof (z_nth_lookup c.(l_trail) _ 0 tj (proj1 Hvt) Hlk_tj) as Hz_tj.
    rewrite Hlk_tj in Hvar_tr; injection Hvar_tr as Htj_def.
    assert (Hvar_eq : SatModel.lit_var tj = SatModel.lit_var l)
      by (rewrite Htj_def; unfold v, SatModel.lit_var; destruct (Z.eqb (assign_of_core c (Z.abs l)) 1); lia).
    assert (Htj_eq : tj = -l).
    { destruct (InprocessingModel.lit_var_eq_cases tj l (proj1 Hvtj) (proj1 Hvl) Hvar_eq)
        as [-> | ->]; [lia | reflexivity]. }
    rewrite Htj_eq in Hz_tj.
    refine (conj Hv_rng (conj Hav (conj Hvt (conj Hz_tj _)))).
    unfold shrink_false_lit; rewrite Hz_tj; lia.
  Qed.

  Lemma cwf_trail_idx_props (nc : Z) (c : CoreData) (idx : Z) :
    CoreWF nc c ->
    0 <= idx < c.(kc_trail_sz) ->
    let tlit := z_nth c.(l_trail) idx 0 in
    let tv   := SatModel.lit_var tlit in
    CdclModel.valid_lit_n c.(kc_max_var) tlit /\
    1 <= tv <= c.(kc_max_var) /\
    elim_of_core c tv = false /\
    assign_of_core c tlit = 1 /\
    assign_of_core c (-tlit) = -1 /\
    vtrail_of_core c tv = idx /\
    shrink_false_lit c tv = -tlit.
  Proof.
    intros Hcwf Hidx tlit tv.
    destruct (cwf_trail_entries _ _ Hcwf idx Hidx)
      as [ti [Hlk_ti [Hvti [Hel_ti [Ha_ti [Hvt_ti _]]]]]].
    pose proof (z_nth_lookup c.(l_trail) idx 0 ti (proj1 Hidx) Hlk_ti) as Hz_ti.
    unfold tv, tlit; rewrite Hz_ti.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvti) as Htv_b.
    destruct (cwf_vals_sym _ _ Hcwf ti Hvti) as [_ Hsy_ti].
    assert (Ha_nti : assign_of_core c (-ti) = -1) by lia.
    refine (conj Hvti (conj Htv_b (conj Hel_ti (conj Ha_ti (conj Ha_nti (conj Hvt_ti _)))))).
    unfold shrink_false_lit; rewrite Hvt_ti Hz_ti; reflexivity.
  Qed.

  Lemma shrink_resolve_step_entails_open
      (F : SatModel.cnf) (c : CoreData) (db : DbData)
      (blevel cur_len tidx' rcid : Z) (lb dom dom' : list Z) :
    let N := c.(kc_max_var) in
    CoreWF db.(kdb_num_clauses) c ->
    DbWF N (elim_of_core c) db ->
    Z.of_nat (length dom) = N + 1 ->
    Z.of_nat (length dom') = N + 1 ->
    0 <= tidx' < c.(kc_trail_sz) ->
    let tlit := z_nth c.(l_trail) tidx' 0 in
    let tv   := SatModel.lit_var tlit in
    z_nth dom tv 0 = 2 ->
    z_nth dom' tv 0 <> 2 ->
    (forall v : Z, 1 <= v <= N -> v <> tv -> z_nth dom v 0 = 2 -> z_nth dom' v 0 = 2) ->
    0 <= rcid < db.(kdb_num_clauses) ->
    z_nth db.(l_cl_garb) rcid 1 = 0 ->
    SatModel.entails F (clause_of_db db rcid) ->
    (forall l : Z, In l (level0_trail_lits c) -> SatModel.entails F [l]) ->
    In tlit (clause_of_db db rcid) ->
    (forall q : Z, In q (clause_of_db db rcid) -> q <> tlit ->
       assign_of_core c q = -1 /\ vtrail_of_core c (SatModel.lit_var q) < tidx') ->
    (forall q : Z, In q (clause_of_db db rcid) -> SatModel.lit_var q <> tv ->
       let qv   := SatModel.lit_var q in
       let qlvl := vlevel_of_core c qv in
       0 < qlvl ->
       (qlvl = blevel -> z_nth dom' qv 0 = 2) /\
       (qlvl <> blevel -> In q (shrink_other_lits c blevel cur_len lb))) ->
    SatModel.entails F
      (List.map (shrink_false_lit c) (shrink_open_vars N dom) ++
       shrink_other_lits c blevel cur_len lb) ->
    SatModel.entails F
      (List.map (shrink_false_lit c) (shrink_open_vars N dom') ++
       shrink_other_lits c blevel cur_len lb).
  Proof.
    intros N Hcwf Hdbwf Hld Hld' Htidx tlit tv Htv2 Htv_n2 Hkeep2
           Hrcid Hg_r Hrcid_ent Hl0_ent Htlit_in Hreas_q Hdom'_q Hent_pre V HV.
    destruct (cwf_trail_idx_props _ c tidx' Hcwf Htidx)
      as [Hvtlit [Htv_b [_ [Ha_tlit [Ha_ntlit [Hvt_tv Hfl_tv]]]]]].
    fold tlit tv N in Hvtlit, Htv_b, Ha_tlit, Ha_ntlit, Hvt_tv, Hfl_tv.
    destruct (dbwf_active _ _ _ Hdbwf rcid Hrcid Hg_r) as [_ [_ [_ Hcl_valid]]].
    rewrite List.Forall_forall in Hcl_valid.
    destruct (SatModel.eval_lit V tlit) eqn:Hev_tlit.
    - (* `eval_lit V tlit = true` -> `eval_lit V (-tlit) = false`, so `V` already satisfies `(OpenVars \ {tv}) ++ OtherLits`! *)
      pose proof (Hent_pre V HV) as Hsat_pre.
      unfold SatModel.sat_clause in Hsat_pre |- *;
        apply List.Exists_exists in Hsat_pre as [x [Hx Hev_x]];
        apply List.Exists_exists.
      apply in_app_or in Hx as [Hx_open | Hx_oth].
      + apply in_map_iff in Hx_open as [u [<- Hu_in]].
        apply shrink_open_vars_iff in Hu_in as [Hu_b Hu2].
        destruct (Z.eq_dec u tv) as [-> | Hne_utv].
        * rewrite Hfl_tv in Hev_x.
          pose proof (SatModel.eval_lit_neg V tlit (proj1 Hvtlit)) as Hneg;
            unfold SatModel.lit_neg in Hneg; rewrite Hneg Hev_tlit in Hev_x; discriminate.
        * exists (shrink_false_lit c u); split; [|exact Hev_x].
          apply in_or_app; left; apply in_map, shrink_open_vars_iff.
          exact (conj Hu_b (Hkeep2 u Hu_b Hne_utv Hu2)).
      + exists x; split; [apply in_or_app; right; exact Hx_oth | exact Hev_x].
    - (* `eval_lit V tlit = false` -> some `q <> tlit` in `clause_of_db db rcid` has `eval_lit V q = true`! *)
      pose proof (Hrcid_ent V HV) as Hsat_r.
      unfold SatModel.sat_clause in Hsat_r;
        apply List.Exists_exists in Hsat_r as [q [Hq_in Hev_q]].
      assert (Hq_ne : q <> tlit) by (intros ->; congruence).
      destruct (Hreas_q q Hq_in Hq_ne) as [Ha_q Hvt_q].
      assert (Hqv_ne : SatModel.lit_var q <> tv) by (intros Heq; rewrite Heq Hvt_tv in Hvt_q; lia).
      destruct (Hcl_valid q Hq_in) as [Hvq _].
      destruct (cwf_false_lit_props _ c q Hcwf Hvq Ha_q)
        as [Hqv_b [Ha_qv [_ [_ Hfl_q]]]].
      set (qv   := SatModel.lit_var q) in *.
      set (qlvl := vlevel_of_core c qv) in *.
      destruct (cwf_assigned_on_trail _ _ Hcwf qv Hqv_b Ha_qv) as [_ [Hvt_qv Hvar_qv]].
      destruct (cwf_trail_entries _ _ Hcwf _ Hvt_qv) as [tq [Hlk_tq [Hvtq [_ [Ha_tq [_ Hqlvl_b]]]]]].
      rewrite Hlk_tq in Hvar_qv; injection Hvar_qv as Htq_def.
      assert (Hvar_tq : SatModel.lit_var tq = qv)
        by (rewrite Htq_def; unfold qv, SatModel.lit_var; destruct (Z.eqb (assign_of_core c (Z.abs q)) 1); lia).
      rewrite Hvar_tq in Hqlvl_b; fold qlvl in Hqlvl_b.
      destruct (Z.eq_dec qlvl 0) as [Hql0 | Hql_pos].
      + (* `qlvl = 0`: `-q` is a level-0 true trail literal, contradicting `eval_lit V q = true`! *)
        exfalso.
        destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy_q].
        assert (Ha_nq : assign_of_core c (-q) = 1) by lia.
        assert (Htq_eq : tq = -q).
        { destruct (InprocessingModel.lit_var_eq_cases tq q (proj1 Hvtq) (proj1 Hvq) Hvar_tq)
            as [-> | ->]; [lia | reflexivity]. }
        rewrite Htq_eq in Hlk_tq.
        assert (Hnq_l0 : In (-q) (level0_trail_lits c)).
        { unfold level0_trail_lits, trail_list.
          apply filter_In; split.
          - apply (lookup_some_In _ (Z.to_nat (vtrail_of_core c qv))).
            rewrite lookup_take_lt; [exact Hlk_tq | lia].
          - replace (SatModel.lit_var (-q)) with qv by (unfold qv, SatModel.lit_var; lia).
            fold qlvl; rewrite Hql0; reflexivity. }
        pose proof (Hl0_ent (-q) Hnq_l0 V HV) as Hsat_nq.
        unfold SatModel.sat_clause in Hsat_nq;
          apply List.Exists_exists in Hsat_nq as [u [[Heq_u | []] Hev_nq]];
          rewrite -Heq_u in Hev_nq.
        pose proof (SatModel.eval_lit_neg V q (proj1 Hvq)) as Hneg_q;
          unfold SatModel.lit_neg in Hneg_q; rewrite Hneg_q Hev_q in Hev_nq; discriminate.
      + (* `qlvl > 0`: either `qlvl = blevel` (`qv in OpenVars dom'`) or `qlvl <> blevel` (`q in OtherLits`)! *)
        assert (Hgt0 : 0 < qlvl) by lia.
        destruct (Hdom'_q q Hq_in Hqv_ne Hgt0) as [Hb_eq Hb_ne].
        unfold SatModel.sat_clause; apply List.Exists_exists.
        destruct (Z.eq_dec qlvl blevel) as [Heq_b | Hne_b].
        * exists q; split; [|exact Hev_q].
          rewrite -Hfl_q; apply in_or_app; left; apply in_map, shrink_open_vars_iff.
          exact (conj Hqv_b (Hb_eq Heq_b)).
        * exists q; split; [apply in_or_app; right; exact (Hb_ne Hne_b) | exact Hev_q].
  Qed.

  Lemma drop1_take_1 (xs : list Z) :
    drop 1 (take 1 xs) = [].
  Proof. destruct xs; reflexivity. Qed.

  Lemma drop1_take_snoc (xs : list Z) (j x : Z) :
    1 <= j ->
    xs !! Z.to_nat j = Some x ->
    drop 1 (take (Z.to_nat (j + 1)) xs) = drop 1 (take (Z.to_nat j) xs) ++ [x].
  Proof.
    intros Hj Hlk.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    rewrite (take_S_lookup_Z xs (Z.to_nat j) x Hlk).
    assert (Hne : (1 <= length (take (Z.to_nat j) xs))%nat).
    { rewrite length_take; apply lookup_lt_Some in Hlk; lia. }
    destruct (take (Z.to_nat j) xs) as [|y ys]; [simpl in Hne; lia | reflexivity].
  Qed.

  Lemma take_pos_cons_drop1 (xs : list Z) (n : Z) :
    1 <= n <= Z.of_nat (length xs) ->
    take (Z.to_nat n) xs = z_nth xs 0 0 :: drop 1 (take (Z.to_nat n) xs).
  Proof.
    intros Hn.
    destruct xs as [|x0 rest]; [simpl in Hn; lia|].
    destruct (Z.to_nat n) as [|k] eqn:Hk; [lia | reflexivity].
  Qed.

  Lemma filter_negb_length_sum {A : Type} (p : A -> bool) (xs : list A) :
    (length (List.filter p xs) + length (List.filter (fun x => negb (p x)) xs))%nat =
    length xs.
  Proof.
    induction xs as [|a xs IH]; [reflexivity|]; simpl.
    destruct (p a); simpl; lia.
  Qed.

  Lemma drop1_take_in_lookup (xs : list Z) (n x : Z) :
    1 <= n <= Z.of_nat (length xs) ->
    In x (drop 1 (take (Z.to_nat n) xs)) ->
    exists k : Z, 1 <= k < n /\ xs !! Z.to_nat k = Some x.
  Proof.
    intros Hn Hx.
    apply In_iff_lookup in Hx as [i Hi].
    rewrite lookup_drop in Hi.
    apply lookup_take_Some in Hi as [Hlk Hlt].
    exists (Z.of_nat (1 + i)); split; [lia | rewrite Nat2Z.id; exact Hlk].
  Qed.

  Lemma lookup_in_drop1_take (xs : list Z) (n k x : Z) :
    1 <= k < n ->
    xs !! Z.to_nat k = Some x ->
    In x (drop 1 (take (Z.to_nat n) xs)).
  Proof.
    intros Hk Hlk.
    apply (lookup_some_In _ (Z.to_nat (k - 1))).
    rewrite lookup_drop.
    replace (1 + Z.to_nat (k - 1))%nat with (Z.to_nat k) by lia.
    rewrite lookup_take_lt; [exact Hlk | lia].
  Qed.

  Definition ShrinkLearntInv
      (F : SatModel.cnf) (c : CoreData)
      (lb0 : list Z) (len cur_len : Z) (lb : list Z) : Prop :=
    let N := c.(kc_max_var) in
    2 <= cur_len <= len /\
    Z.of_nat (length lb) = N + 2 /\
    List.Forall int_bound lb /\
    z_nth lb 0 0 = z_nth lb0 0 0 /\
    NoDup (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) /\
    SatModel.entails F (take (Z.to_nat cur_len) lb) /\
    (forall idx : Z, 1 <= idx < cur_len ->
       let l := z_nth lb idx 0 in
       CdclModel.valid_lit_n N l /\
       elim_of_core c (SatModel.lit_var l) = false /\
       assign_of_core c l = -1 /\
       vlevel_of_core c (SatModel.lit_var l) < c.(kc_level)) /\
    (forall d : Z,
       In d (List.map (fun l => vlevel_of_core c (SatModel.lit_var l))
                      (drop 1 (take (Z.to_nat cur_len) lb))) <->
       In d (List.map (fun l => vlevel_of_core c (SatModel.lit_var l))
                      (drop 1 (take (Z.to_nat len) lb0)))).

End ShrinkLearntPure.

Section ShrinkLearntProof.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Local Lemma cwf_level_control (nc : Z) (c : CoreData) (d v : Z) :
    CoreWF nc c ->
    1 <= d <= c.(kc_level) ->
    1 <= v <= c.(kc_max_var) ->
    assign_of_core c v <> 0 ->
    vlevel_of_core c v = d ->
    control_of_core c d <= vtrail_of_core c v.
  Proof.
    intros Hcwf Hd Hv Ha Hvd.
    destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Ha) as [_ [Hvt Hlk]].
    pose proof (z_nth_lookup c.(l_trail) (vtrail_of_core c v) 0 _ (proj1 Hvt) Hlk) as Hz.
    assert (Hvar : SatModel.lit_var (z_nth c.(l_trail) (vtrail_of_core c v) 0) = v)
      by (rewrite Hz; unfold SatModel.lit_var; destruct (assign_of_core c v =? 1); lia).
    destruct (Z_lt_ge_dec (vtrail_of_core c v) (control_of_core c d)) as [Hlt | Hge]; [|lia].
    pose proof (proj1 (proj2 (proj2 (cwf_control_levels _ _ Hcwf d Hd)) (vtrail_of_core c v) Hvt) Hlt) as Hlt_d.
    rewrite Hvar in Hlt_d; lia.
  Qed.

  (** Helper 1: `while (j < cur_len)` counting literals at `blevel` and finding `max_tpos`: *)
  Local Lemma wp_shrink_count_loop (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp learnt_p j_p clen_p blvl_p bcnt_p mt_p : ptr)
      (F : SatModel.cnf) (nc len cur_len blevel : Z)
      (c : CoreData) (lb0 lb : list Z) :
    _this ρ = this ->
    _local ρ "j"%pstring         = j_p ->
    _local ρ "cur_len"%pstring   = clen_p ->
    _local ρ "blevel"%pstring    = blvl_p ->
    _local ρ "block_cnt"%pstring = bcnt_p ->
    _local ρ "max_tpos"%pstring  = mt_p ->
    CoreWF nc c ->
    len <= c.(kc_max_var) + 1 ->
    1 <= blevel ->
    int_bound blevel ->
    ShrinkLearntInv F c lb0 len cur_len lb ->
    denoteModule inc_tu **
    j_p    |-> primR Tint 1$m (Vint 1) **
    clen_p |-> primR Tint 1$m (Vint cur_len) **
    blvl_p |-> primR Tint 1$m (Vint blevel) **
    bcnt_p |-> primR Tint 1$m (Vint 0) **
    mt_p   |-> primR Tint 1$m (Vint (-1)) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp |-> structR kernel_cls 1$m **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 learnt_p lb **
    kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
    int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
    int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
    (Forall (bcnt mt : Z),
       [| 0 <= bcnt <= cur_len - 1 /\
          int_bound bcnt /\
          int_bound mt /\
          bcnt = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                               (drop 1 (take (Z.to_nat cur_len) lb)))) /\
          (0 < bcnt -> blevel < c.(kc_level) /\ control_of_core c blevel <= mt < c.(kc_trail_sz)) /\
          (forall l : Z, In l (drop 1 (take (Z.to_nat cur_len) lb)) ->
             vlevel_of_core c (SatModel.lit_var l) = blevel ->
             vtrail_of_core c (SatModel.lit_var l) <= mt) |] -*
       j_p    |-> primR Tint 1$m (Vint cur_len) -*
       clen_p |-> primR Tint 1$m (Vint cur_len) -*
       blvl_p |-> primR Tint 1$m (Vint blevel) -*
       bcnt_p |-> primR Tint 1$m (Vint bcnt) -*
       mt_p   |-> primR Tint 1$m (Vint mt) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp |-> structR kernel_cls 1$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p lb -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
       int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) -*
       int_arrR 1 c.(p_vtrail) c.(l_vtrail) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
             (Ebinop Blt (Ecast Cl2r (Evar "j"%pstring Tint)) (Ecast Cl2r (Evar "cur_len"%pstring Tint)) Tbool)
             (Sseq [Sdecl [Dvar "jlit"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "learnt_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "j"%pstring Tint)) Tint)))];
                    Sdecl [Dvar "jv"%pstring Tint (Some (Emember_call true (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) k_expr [Ecast Cl2r (Evar "jlit"%pstring Tint)]))];
                    Sdecl [Dvar "jlvl"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "var_level") false (Tptr Tint))) (Ecast Cl2r (Evar "jv"%pstring Tint)) Tint)))];
                    Sif None None (Ebinop Beq (Ecast Cl2r (Evar "jlvl"%pstring Tint)) (Ecast Cl2r (Evar "blevel"%pstring Tint)) Tbool)
                      (Sseq [Sexpr (Eassign (Evar "block_cnt"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "block_cnt"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                             Sdecl [Dvar "jt"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "var_trail") false (Tptr Tint))) (Ecast Cl2r (Evar "jv"%pstring Tint)) Tint)))];
                             Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "jt"%pstring Tint)) (Ecast Cl2r (Evar "max_tpos"%pstring Tint)) Tbool)
                               (Sseq [Sexpr (Eassign (Evar "max_tpos"%pstring Tint) (Ecast Cl2r (Evar "jt"%pstring Tint)) Tint)])
                               (Sseq [])])
                      (Sseq []);
                    Sexpr (Eassign (Evar "j"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "j"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlj Hlcl Hlbl Hlbc Hlmt Hcwf Hlen_b Hbl_ge1 Hbl_ib Hsinv.
    set (N := c.(kc_max_var)) in *.
    destruct Hsinv as (Hcl_b & Hllb & Hib_lb & _ & _ & _ & Hlits_ok & _).
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlvl_len; fold N in Hlvl_len.
    pose proof (cwf_len_vtrail _ _ Hcwf) as Hvtr_len; fold N in Hvtr_len.
    assert (Hcl_ib : int_bound cur_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iIntros "(#Hmod & Hj & Hclen & Hblvl & Hbcnt & Hmt & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hnext)".
    set (I_cnt := fun (rem_j : nat) =>
      (Exists (j bcnt mt : Z),
         [| j = cur_len - Z.of_nat rem_j /\
            1 <= j <= cur_len /\
            0 <= bcnt <= j - 1 /\
            int_bound mt /\
            mt < c.(kc_trail_sz) /\
            bcnt = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                 (drop 1 (take (Z.to_nat j) lb)))) /\
            (0 < bcnt -> blevel < c.(kc_level) /\ control_of_core c blevel <= mt < c.(kc_trail_sz)) /\
            (forall l : Z, In l (drop 1 (take (Z.to_nat j) lb)) ->
               vlevel_of_core c (SatModel.lit_var l) = blevel ->
               vtrail_of_core c (SatModel.lit_var l) <= mt) |] **
         denoteModule inc_tu **
         j_p    |-> primR Tint 1$m (Vint j) **
         clen_p |-> primR Tint 1$m (Vint cur_len) **
         blvl_p |-> primR Tint 1$m (Vint blevel) **
         bcnt_p |-> primR Tint 1$m (Vint bcnt) **
         mt_p   |-> primR Tint 1$m (Vint mt) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp |-> structR kernel_cls 1$m **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 learnt_p lb **
         kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
         int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
         int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
         (Forall (bcnt_f mt_f : Z),
            [| 0 <= bcnt_f <= cur_len - 1 /\
               int_bound bcnt_f /\
               int_bound mt_f /\
               bcnt_f = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                      (drop 1 (take (Z.to_nat cur_len) lb)))) /\
               (0 < bcnt_f -> blevel < c.(kc_level) /\ control_of_core c blevel <= mt_f < c.(kc_trail_sz)) /\
               (forall l : Z, In l (drop 1 (take (Z.to_nat cur_len) lb)) ->
                  vlevel_of_core c (SatModel.lit_var l) = blevel ->
                  vtrail_of_core c (SatModel.lit_var l) <= mt_f) |] -*
            j_p    |-> primR Tint 1$m (Vint cur_len) -*
            clen_p |-> primR Tint 1$m (Vint cur_len) -*
            blvl_p |-> primR Tint 1$m (Vint blevel) -*
            bcnt_p |-> primR Tint 1$m (Vint bcnt_f) -*
            mt_p   |-> primR Tint 1$m (Vint mt_f) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp |-> structR kernel_cls 1$m -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 learnt_p lb -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
            int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) -*
            int_arrR 1 c.(p_vtrail) c.(l_vtrail) -*
            wp_block inc_tu ρ ss K))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cnt (Z.to_nat (cur_len - 1))
              with "[Hj Hclen Hblvl Hbcnt Hmt Hst Hk Hkst Hplb Hllb Hpl Hvlevel Hpt Hvtrail Hnext]").
    - unfold I_cnt.
      iDestruct 1 as (j bcnt mt (Hj_eq & _ & Hbc_b & Hmt_ib & Hmt_lt & Hbc_eq & Hmt_pos & Hmt_ub))
        "(#Hm_c & Hj & Hclen & Hblvl & Hbcnt & Hmt & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hnext)".
      replace j with cur_len in * by lia.
      assert (Hbc_ib : int_bound bcnt) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "cur_len"%pstring j_p clen_p 1 1 cur_len cur_len false)
        with "Hj Hclen";
        [exact Hlj | exact Hlcl | exact Hcl_ib | exact Hcl_ib | solve_cmp |].
      iIntros (ft Hft) "[Hj Hclen]". iSplitR; [done|].
      iApply ("Hnext" $! bcnt mt with "[%] Hj Hclen Hblvl Hbcnt Hmt Hst Hk Hkst Hplb Hllb Hpl Hvlevel Hpt Hvtrail").
      exact (conj Hbc_b (conj Hbc_ib (conj Hmt_ib (conj Hbc_eq (conj Hmt_pos Hmt_ub))))).
    - intros rem_j'. unfold I_cnt.
      iDestruct 1 as (j bcnt mt (Hj_eq & Hj_b & Hbc_b & Hmt_ib & Hmt_lt & Hbc_eq & Hmt_pos & Hmt_ub))
        "(#Hm_c & Hj & Hclen & Hblvl & Hbcnt & Hmt & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hnext)".
      assert (Hj_lt   : 1 <= j < cur_len)  by lia.
      assert (Hj_ib   : int_bound j)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hj1_ib  : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hbc_ib  : int_bound bcnt)    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hbc1_ib : int_bound (bcnt + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      destruct (Hlits_ok j Hj_lt) as [Hv_jlit [Hel_jv [Ha_jlit Hlvl_lt]]].
      set (jlit := z_nth lb j 0) in *.
      set (jv   := SatModel.lit_var jlit) in *.
      destruct (cwf_false_lit_props _ c jlit Hcwf Hv_jlit Ha_jlit)
        as [Hjv_b [Ha_jv [Hvt_jv _]]]; fold jv N in Hjv_b, Ha_jv, Hvt_jv.
      assert (Hlk_jlit : lb !! Z.to_nat j = Some jlit) by (apply lookup_lt_z_nth; lia).
      set (jlvl := z_nth c.(l_vlevel) jv 0).
      assert (Hjlvl_eq : jlvl = vlevel_of_core c jv).
      { unfold vlevel_of_core, jlvl; replace ((1 <=? jv) && (jv <=? kc_max_var c)) with true by lia; reflexivity. }
      assert (Hlk_jlvl : c.(l_vlevel) !! Z.to_nat jv = Some jlvl) by (apply lookup_lt_z_nth; lia).
      assert (Hib_jlvl : int_bound jlvl)
        by (pose proof (Forall_z_nth _ c.(l_vlevel) jv 0 (cwf_ib_vlevel _ _ Hcwf) ltac:(lia)); unfold jlvl, int_bound, MAX_KERNEL_VARS in *; lia).
      set (jt := z_nth c.(l_vtrail) jv 0).
      assert (Hjt_eq : jt = vtrail_of_core c jv) by reflexivity.
      assert (Hlk_jt : c.(l_vtrail) !! Z.to_nat jv = Some jt) by (apply lookup_lt_z_nth; lia).
      assert (Hib_jt : int_bound jt) by (rewrite Hjt_eq; unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "cur_len"%pstring j_p clen_p 1 1 j cur_len true)
        with "Hj Hclen";
        [exact Hlj | exact Hlcl | exact Hj_ib | exact Hcl_ib | solve_cmp |].
      iIntros (ft Hft) "[Hj Hclen]". iExists true. iSplitR; [done|].
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplb Hllb Hj";
        [discriminate | exact Hth | exact Hlj | lia | exact Hlk_jlit |];
        iIntros (jlit_p) "Hk Hst Hkst Hplb Hllb Hj Hjlit".
      iStep wp_decl_k_abs_lit with "Hm_c Hk Hst Hkst Hjlit";
        [discriminate | exact Hth | reflexivity |
         unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
        iIntros (jv_p) "Hk Hst Hkst Hjlit Hjv".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpl Hvlevel Hjv";
        [discriminate | exact Hth | reflexivity | lia | exact Hlk_jlvl |];
        iIntros (jlvl_p) "Hk Hst Hkst Hpl Hvlevel Hjv Hjlvl".
      set (ρ_j := Rbind "jlvl"%pstring jlvl_p (Rbind "jv"%pstring jv_p (Rbind "jlit"%pstring jlit_p ρ))).
      assert (Hlj_3  : _local ρ_j "j"%pstring         = j_p)    by (unfold ρ_j; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlj).
      assert (Hlbl_3 : _local ρ_j "blevel"%pstring    = blvl_p) by (unfold ρ_j; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlbl).
      assert (Hlbc_3 : _local ρ_j "block_cnt"%pstring = bcnt_p) by (unfold ρ_j; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlbc).
      assert (Hlmt_3 : _local ρ_j "max_tpos"%pstring  = mt_p)   by (unfold ρ_j; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlmt).
      assert (Hljv_3 : _local ρ_j "jv"%pstring        = jv_p)   by (unfold ρ_j; apply local_Rbind_ne; [discriminate | reflexivity]).
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (jlvl = blevel))
                (jlvl_p |-> primR Tint 1$m (Vint jlvl) ** blvl_p |-> primR Tint 1$m (Vint blevel)))
        with "Hjlvl Hblvl";
        [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlbl_3 | exact Hib_jlvl | exact Hbl_ib | solve_cmp] |].
      iSplit.
      + iIntros (Heq_bl) "[Hjlvl Hblvl]". apply bool_decide_eq_true in Heq_bl.
        assert (Hbl_lt_lvl : blevel < c.(kc_level)) by lia.
        pose proof (cwf_level_control _ _ blevel jv Hcwf ltac:(lia) Hjv_b Ha_jv (eq_trans (eq_sym Hjlvl_eq) Heq_bl)) as Hctrl_le.
        iStep (wp_stmt_op_local_const inc_tu _ "block_cnt"%pstring Badd) with "Hbcnt";
          [exact cadical_inc_tu_cpp17 | exact Hlbc_3 | exact Hbc_ib | exact int_bound_1 | exact Hbc1_ib | reflexivity |];
          iIntros "Hbcnt".
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpt Hvtrail Hjv";
          [discriminate | exact Hth | exact Hljv_3 | lia | exact Hlk_jt |];
          iIntros (jt_p) "Hk Hst Hkst Hpt Hvtrail Hjv Hjt".
        assert (Hlmt_4 : _local (Rbind "jt"%pstring jt_p ρ_j) "max_tpos"%pstring = mt_p)
          by (apply local_Rbind_ne; [discriminate | exact Hlmt_3]).
        set (mt' := if bool_decide (jt > mt) then jt else mt).
        assert (Hmt'_ok : int_bound mt' /\ control_of_core c blevel <= mt' < c.(kc_trail_sz) /\ jt <= mt' /\ mt <= mt').
        { unfold mt'; destruct (bool_decide (jt > mt)) eqn:Hgt;
            [apply bool_decide_eq_true in Hgt; refine (conj Hib_jt (conj ltac:(lia) (conj ltac:(lia) ltac:(lia)))) |
             apply bool_decide_eq_false in Hgt; refine (conj Hmt_ib (conj ltac:(lia) (conj ltac:(lia) ltac:(lia))))]. }
        destruct Hmt'_ok as (Hib_mt' & Hmt'_rng & Hjt_le & Hmt_le).
        match goal with |- _ (wp_block _ ?rho_m (_ :: ?ss_m) ?K_m) =>
          set (ρ_m0 := rho_m); set (ss_m0 := ss_m); set (K_m0 := K_m)
        end.
        assert (Hafter_mt :
          denoteModule inc_tu **
          mt_p |-> primR Tint 1$m (Vint mt') ** jt_p |-> primR Tint 1$m (Vint jt) **
          bcnt_p |-> primR Tint 1$m (Vint (bcnt + 1)) **
          jlvl_p |-> primR Tint 1$m (Vint jlvl) ** jv_p |-> primR Tint 1$m (Vint jv) **
          jlit_p |-> primR Tint 1$m (Vint jlit) ** j_p |-> primR Tint 1$m (Vint j) **
          clen_p |-> primR Tint 1$m (Vint cur_len) ** blvl_p |-> primR Tint 1$m (Vint blevel) **
          this |-> structR inc_cls 1$m **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
          kp |-> structR kernel_cls 1$m **
          kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
          int_arrR 1 learnt_p lb **
          kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
          int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
          kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
          int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
          (Forall (bcnt_f mt_f : Z),
             [| 0 <= bcnt_f <= cur_len - 1 /\ int_bound bcnt_f /\ int_bound mt_f /\
                bcnt_f = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                       (drop 1 (take (Z.to_nat cur_len) lb)))) /\
                (0 < bcnt_f -> blevel < c.(kc_level) /\ control_of_core c blevel <= mt_f < c.(kc_trail_sz)) /\
                (forall l : Z, In l (drop 1 (take (Z.to_nat cur_len) lb)) ->
                   vlevel_of_core c (SatModel.lit_var l) = blevel ->
                   vtrail_of_core c (SatModel.lit_var l) <= mt_f) |] -*
             j_p    |-> primR Tint 1$m (Vint cur_len) -*
             clen_p |-> primR Tint 1$m (Vint cur_len) -*
             blvl_p |-> primR Tint 1$m (Vint blevel) -*
             bcnt_p |-> primR Tint 1$m (Vint bcnt_f) -*
             mt_p   |-> primR Tint 1$m (Vint mt_f) -*
             this   |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp |-> structR kernel_cls 1$m -*
             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
             int_arrR 1 learnt_p lb -*
             kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
             int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
             kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) -*
             int_arrR 1 c.(p_vtrail) c.(l_vtrail) -*
             wp_block inc_tu ρ ss K)
          |-- wp_block inc_tu ρ_m0 ss_m0 K_m0).
        2: {
          iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (jt > mt))
                    (jt_p |-> primR Tint 1$m (Vint jt) ** mt_p |-> primR Tint 1$m (Vint mt)))
            with "Hjt Hmt";
            [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlmt_4 | exact Hib_jt | exact Hmt_ib | solve_cmp] |].
          iSplit.
          - iIntros (Hgt_t) "[Hjt Hmt]".
            assert (Hm_eq : mt' = jt) by (unfold mt'; rewrite Hgt_t; reflexivity).
            iStep (wp_stmt_set_local_var inc_tu _ "max_tpos"%pstring "jt"%pstring) with "Hmt Hjt";
              [exact cadical_inc_tu_cpp17 | exact Hlmt_4 | reflexivity |]; iIntros "Hmt Hjt".
            iEval (rewrite -(f_equal Vint Hm_eq)) in "Hmt".
            iApply wp_block_nil. iApply Kseq_elim_normal.
            iApply Hafter_mt; iFrame "∗ #".
          - iIntros (Hgt_f) "[Hjt Hmt]".
            assert (Hm_eq : mt' = mt) by (unfold mt'; rewrite Hgt_f; reflexivity).
            iEval (rewrite -(f_equal Vint Hm_eq)) in "Hmt".
            iApply Hafter_mt; iFrame "∗ #". }
        unfold ρ_m0, ss_m0, K_m0; clear ρ_m0 ss_m0 K_m0.
        iIntros "(#Hm_m & Hmt & Hjt & Hbcnt & Hjlvl & Hjv & Hjlit & Hj & Hclen & Hblvl & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hnext)".
        iApply wp_block_nil.
        iApply (Kdel_int_elim jt_p jt); [exact Logic.I | iFrame "Hjt"].
        iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
          [exact cadical_inc_tu_cpp17 | exact Hlj_3 | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |];
          iIntros "Hj".
        iApply wp_block_nil.
        iApply (Kdel_int_elim jlvl_p jlvl); [exact Logic.I | iFrame "Hjlvl"].
        iApply (Kdel_int_elim jv_p jv);     [exact Logic.I | iFrame "Hjv"].
        iApply (Kdel_int_elim jlit_p jlit); [exact Logic.I | iFrame "Hjlit"].
        iApply Kloop_elim_normal. iNext.
        unfold I_cnt; iExists (j + 1), (bcnt + 1), mt'; iFrame "∗ #"; iPureIntro.
        rewrite (drop1_take_snoc lb j jlit (proj1 Hj_lt) Hlk_jlit) filter_app length_app /=; fold jv.
        replace (vlevel_of_core c jv =? blevel) with true by (symmetry; apply Z.eqb_eq; congruence).
        cbn [length].
        refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hib_mt' (conj (proj2 Hmt'_rng)
                 (conj ltac:(lia) (conj (fun _ => conj Hbl_lt_lvl Hmt'_rng) _))))))).
        intros l Hl Hlvl_l; apply in_app_or in Hl as [Hl0 | [<- | []]].
        * pose proof (Hmt_ub l Hl0 Hlvl_l); lia.
        * fold jv; lia.
      + iIntros (Hne_bl) "[Hjlvl Hblvl]". apply bool_decide_eq_false in Hne_bl.
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
          [exact cadical_inc_tu_cpp17 | exact Hlj_3 | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |];
          iIntros "Hj".
        iApply wp_block_nil.
        iApply (Kdel_int_elim jlvl_p jlvl); [exact Logic.I | iFrame "Hjlvl"].
        iApply (Kdel_int_elim jv_p jv);     [exact Logic.I | iFrame "Hjv"].
        iApply (Kdel_int_elim jlit_p jlit); [exact Logic.I | iFrame "Hjlit"].
        iApply Kloop_elim_normal. iNext.
        unfold I_cnt; iExists (j + 1), bcnt, mt; iFrame "∗ #"; iPureIntro.
        rewrite (drop1_take_snoc lb j jlit (proj1 Hj_lt) Hlk_jlit) filter_app length_app /=; fold jv.
        replace (vlevel_of_core c jv =? blevel) with false by (symmetry; apply Z.eqb_neq; congruence).
        cbn [length].
        refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hmt_ib (conj Hmt_lt
                 (conj ltac:(lia) (conj Hmt_pos _))))))).
        intros l Hl Hlvl_l; apply in_app_or in Hl as [Hl0 | [<- | []]];
          [exact (Hmt_ub l Hl0 Hlvl_l) | fold jv in Hlvl_l; congruence].
    - unfold I_cnt; iExists 1, 0, (-1); iFrame "∗ #"; iPureIntro.
      rewrite drop1_take_1 /=.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj int_bound_m1 (conj ltac:(lia)
               (conj eq_refl (conj (fun Hbad => ltac:(lia)) (fun _ Hbad => ltac:(inversion Hbad))))))))).
  Qed.

  (** Helper 2: `while (j < cur_len)` stamping `dom_buf` (`2` at `blevel`, `1` elsewhere) and `work_buf`: *)
  Local Lemma wp_shrink_stamp_loop (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp dom_p work_p learnt_p j_p clen_p blvl_p open_p mcnt_p two_p one_p : ptr)
      (F : SatModel.cnf) (nc len cur_len blevel mt : Z)
      (c : CoreData) (lb0 lb dom0 work0 : list Z) :
    _this ρ = this ->
    _local ρ "j"%pstring       = j_p ->
    _local ρ "cur_len"%pstring = clen_p ->
    _local ρ "blevel"%pstring  = blvl_p ->
    _local ρ "open"%pstring    = open_p ->
    _local ρ "m_cnt"%pstring   = mcnt_p ->
    _local ρ "two"%pstring     = two_p ->
    _local ρ "one"%pstring     = one_p ->
    CoreWF nc c ->
    len <= c.(kc_max_var) + 1 ->
    1 <= blevel < c.(kc_level) ->
    int_bound blevel ->
    ShrinkLearntInv F c lb0 len cur_len lb ->
    (forall l : Z, In l (drop 1 (take (Z.to_nat cur_len) lb)) ->
       vlevel_of_core c (SatModel.lit_var l) = blevel ->
       vtrail_of_core c (SatModel.lit_var l) <= mt) ->
    Z.of_nat (length dom0) = c.(kc_max_var) + 1 ->
    List.Forall (eq 0) dom0 ->
    Z.of_nat (length work0) = 2 * c.(kc_max_var) + 2 ->
    List.Forall int_bound work0 ->
    denoteModule inc_tu **
    j_p    |-> primR Tint 1$m (Vint 1) **
    clen_p |-> primR Tint 1$m (Vint cur_len) **
    blvl_p |-> primR Tint 1$m (Vint blevel) **
    open_p |-> primR Tint 1$m (Vint 0) **
    mcnt_p |-> primR Tint 1$m (Vint 0) **
    two_p  |-> primR Tint 1$m (Vint 2) **
    one_p  |-> primR Tint 1$m (Vint 1) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
    this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
    int_arrR 1 dom_p dom0 **
    int_arrR 1 work_p work0 **
    kp |-> structR kernel_cls 1$m **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 learnt_p lb **
    kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
    int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
    (Forall (dom_i work_i : list Z) (open_i : Z),
       [| let N := c.(kc_max_var) in
          Z.of_nat (length dom_i)  = N + 1 /\
          List.Forall int_bound dom_i /\
          z_nth dom_i 0 0 = 0 /\
          Z.of_nat (length work_i) = 2 * N + 2 /\
          List.Forall int_bound work_i /\
          List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat (cur_len - 1)) work_i) /\
          (forall v : Z, 1 <= v <= N -> z_nth dom_i v 0 <> 0 -> In v (take (Z.to_nat (cur_len - 1)) work_i)) /\
          open_i = Z.of_nat (length (shrink_open_vars N dom_i)) /\
          open_i = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                 (drop 1 (take (Z.to_nat cur_len) lb)))) /\
          (forall v : Z, 1 <= v <= N ->
             (z_nth dom_i v 0 = 2 ->
              vlevel_of_core c v = blevel /\
              assign_of_core c v <> 0 /\
              control_of_core c blevel <= vtrail_of_core c v <= mt) /\
             (z_nth dom_i v 0 = 1 ->
              vlevel_of_core c v <> blevel /\
              assign_of_core c v <> 0 /\
              In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
             (z_nth dom_i v 0 = 0 \/ z_nth dom_i v 0 = 1 \/ z_nth dom_i v 0 = 2)) /\
          SatModel.entails F
            (List.map (shrink_false_lit c) (shrink_open_vars N dom_i) ++
             shrink_other_lits c blevel cur_len lb) |] -*
       j_p    |-> primR Tint 1$m (Vint cur_len) -*
       clen_p |-> primR Tint 1$m (Vint cur_len) -*
       blvl_p |-> primR Tint 1$m (Vint blevel) -*
       open_p |-> primR Tint 1$m (Vint open_i) -*
       mcnt_p |-> primR Tint 1$m (Vint (cur_len - 1)) -*
       two_p  |-> primR Tint 1$m (Vint 2) -*
       one_p  |-> primR Tint 1$m (Vint 1) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) -*
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) -*
       int_arrR 1 dom_p dom_i -*
       int_arrR 1 work_p work_i -*
       kp |-> structR kernel_cls 1$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p lb -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
       int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
             (Ebinop Blt (Ecast Cl2r (Evar "j"%pstring Tint)) (Ecast Cl2r (Evar "cur_len"%pstring Tint)) Tbool)
             (Sseq [Sdecl [Dvar "jlit"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "learnt_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "j"%pstring Tint)) Tint)))];
                    Sdecl [Dvar "jv"%pstring Tint (Some (Emember_call true (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) k_expr [Ecast Cl2r (Evar "jlit"%pstring Tint)]))];
                    Sdecl [Dvar "jlvl"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "var_level") false (Tptr Tint))) (Ecast Cl2r (Evar "jv"%pstring Tint)) Tint)))];
                    Sif None None (Ebinop Beq (Ecast Cl2r (Evar "jlvl"%pstring Tint)) (Ecast Cl2r (Evar "blevel"%pstring Tint)) Tbool)
                      (Sseq [Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "dom_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "jv"%pstring Tint)) Tint) (Ecast Cl2r (Evar "two"%pstring Tint)) Tint);
                             Sexpr (Eassign (Evar "open"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "open"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])
                      (Sseq [Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "dom_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "jv"%pstring Tint)) Tint) (Ecast Cl2r (Evar "one"%pstring Tint)) Tint)]);
                    Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "work_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "m_cnt"%pstring Tint)) Tint) (Ecast Cl2r (Evar "jv"%pstring Tint)) Tint);
                    Sexpr (Eassign (Evar "m_cnt"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "m_cnt"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                    Sexpr (Eassign (Evar "j"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "j"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlj Hlcl Hlbl Hlop Hlmc Hl2 Hl1 Hcwf Hlen_b Hbl_rng Hbl_ib Hsinv Hmt_ub Hld0 Hz_d0 Hlw0 Hib_w0.
    set (N := c.(kc_max_var)) in *.
    destruct Hsinv as (Hcl_b & Hllb & Hib_lb & _ & Hnd_lb & Hent_lb & Hlits_ok & _).
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlvl_len; fold N in Hlvl_len.
    assert (Hcl_ib : int_bound cur_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (H2_ib  : int_bound 2)       by (unfold int_bound; lia).
    assert (Hib_d0 : List.Forall int_bound dom0)
      by (eapply List.Forall_impl; [|exact Hz_d0]; intros x <-; exact int_bound_0).
    assert (Hz0_d0 : z_nth dom0 0 0 = 0)
      by exact (eq_sym (Forall_z_nth _ dom0 0 0 Hz_d0 ltac:(lia))).
    iIntros "(#Hmod & Hj & Hclen & Hblvl & Hopen & Hmcnt & Htwo & Hone & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
    set (I_st := fun (rem_j : nat) =>
      (Exists (dom work : list Z) (j open_v : Z),
         [| j = cur_len - Z.of_nat rem_j /\
            1 <= j <= cur_len /\
            0 <= open_v <= j - 1 /\
            Z.of_nat (length dom)  = N + 1 /\
            List.Forall int_bound dom /\
            z_nth dom 0 0 = 0 /\
            Z.of_nat (length work) = 2 * N + 2 /\
            List.Forall int_bound work /\
            List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat (j - 1)) work) /\
            (forall v : Z, 1 <= v <= N -> z_nth dom v 0 <> 0 -> In v (take (Z.to_nat (j - 1)) work)) /\
            open_v = Z.of_nat (length (shrink_open_vars N dom)) /\
            open_v = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                   (drop 1 (take (Z.to_nat j) lb)))) /\
            (forall v : Z, 1 <= v <= N ->
               (In v (List.map SatModel.lit_var
                        (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                     (drop 1 (take (Z.to_nat j) lb)))) -> z_nth dom v 0 = 2) /\
               (~ In v (List.map SatModel.lit_var (drop 1 (take (Z.to_nat j) lb))) -> z_nth dom v 0 = 0) /\
               (z_nth dom v 0 = 2 ->
                vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
                control_of_core c blevel <= vtrail_of_core c v <= mt) /\
               (z_nth dom v 0 = 1 ->
                vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
                In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
               (z_nth dom v 0 = 0 \/ z_nth dom v 0 = 1 \/ z_nth dom v 0 = 2)) |] **
         denoteModule inc_tu **
         j_p    |-> primR Tint 1$m (Vint j) **
         clen_p |-> primR Tint 1$m (Vint cur_len) **
         blvl_p |-> primR Tint 1$m (Vint blevel) **
         open_p |-> primR Tint 1$m (Vint open_v) **
         mcnt_p |-> primR Tint 1$m (Vint (j - 1)) **
         two_p  |-> primR Tint 1$m (Vint 2) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
         this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
         int_arrR 1 dom_p dom **
         int_arrR 1 work_p work **
         kp |-> structR kernel_cls 1$m **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 learnt_p lb **
         kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
         int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
         (Forall (dom_i work_i : list Z) (open_i : Z),
            [| Z.of_nat (length dom_i)  = N + 1 /\
               List.Forall int_bound dom_i /\
               z_nth dom_i 0 0 = 0 /\
               Z.of_nat (length work_i) = 2 * N + 2 /\
               List.Forall int_bound work_i /\
               List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat (cur_len - 1)) work_i) /\
               (forall v : Z, 1 <= v <= N -> z_nth dom_i v 0 <> 0 -> In v (take (Z.to_nat (cur_len - 1)) work_i)) /\
               open_i = Z.of_nat (length (shrink_open_vars N dom_i)) /\
               open_i = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                      (drop 1 (take (Z.to_nat cur_len) lb)))) /\
               (forall v : Z, 1 <= v <= N ->
                  (z_nth dom_i v 0 = 2 ->
                   vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
                   control_of_core c blevel <= vtrail_of_core c v <= mt) /\
                  (z_nth dom_i v 0 = 1 ->
                   vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
                   In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
                  (z_nth dom_i v 0 = 0 \/ z_nth dom_i v 0 = 1 \/ z_nth dom_i v 0 = 2)) /\
               SatModel.entails F
                 (List.map (shrink_false_lit c) (shrink_open_vars N dom_i) ++
                  shrink_other_lits c blevel cur_len lb) |] -*
            j_p    |-> primR Tint 1$m (Vint cur_len) -*
            clen_p |-> primR Tint 1$m (Vint cur_len) -*
            blvl_p |-> primR Tint 1$m (Vint blevel) -*
            open_p |-> primR Tint 1$m (Vint open_i) -*
            mcnt_p |-> primR Tint 1$m (Vint (cur_len - 1)) -*
            two_p  |-> primR Tint 1$m (Vint 2) -*
            one_p  |-> primR Tint 1$m (Vint 1) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) -*
            this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) -*
            int_arrR 1 dom_p dom_i -*
            int_arrR 1 work_p work_i -*
            kp |-> structR kernel_cls 1$m -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 learnt_p lb -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
            int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
            wp_block inc_tu ρ ss K))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_st (Z.to_nat (cur_len - 1))
              with "[Hj Hclen Hblvl Hopen Hmcnt Htwo Hone Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplb Hllb Hpl Hvlevel Hnext]").
    - unfold I_st.
      iDestruct 1 as (dom work j open_v (Hj_eq & _ & Hop_b & Hld & Hib_d & Hz0_d & Hlw & Hib_w & Hwk_v & Hnz_wk & Hop_ov & Hop_fl & Hdom_p))
        "(#Hm_s & Hj & Hclen & Hblvl & Hopen & Hmcnt & Htwo & Hone & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
      replace j with cur_len in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "cur_len"%pstring j_p clen_p 1 1 cur_len cur_len false)
        with "Hj Hclen";
        [exact Hlj | exact Hlcl | exact Hcl_ib | exact Hcl_ib | solve_cmp |].
      iIntros (ft Hft) "[Hj Hclen]". iSplitR; [done|].
      assert (Hent_init : SatModel.entails F
        (List.map (shrink_false_lit c) (shrink_open_vars N dom) ++ shrink_other_lits c blevel cur_len lb)).
      { intros V HV; pose proof (Hent_lb V HV) as Hsat0.
        unfold SatModel.sat_clause in Hsat0 |- *;
          apply List.Exists_exists in Hsat0 as [l [Hl_in Hev_l]];
          apply List.Exists_exists; exists l; split; [|exact Hev_l].
        rewrite (take_pos_cons_drop1 lb cur_len ltac:(lia)) in Hl_in.
        destruct Hl_in as [<- | Hl_tl].
        - apply in_or_app; right; left; reflexivity.
        - destruct (drop1_take_in_lookup lb cur_len l ltac:(lia) Hl_tl) as [k [Hk Hlk_k]].
          pose proof (z_nth_lookup lb k 0 l ltac:(lia) Hlk_k) as Hz_k.
          destruct (Hlits_ok k Hk) as [Hvl [_ [Hal _]]]; rewrite Hz_k in Hvl, Hal.
          destruct (cwf_false_lit_props _ c l Hcwf Hvl Hal) as [Hv_b [_ [_ [_ Hfl_l]]]].
          destruct (Z.eqb_spec (vlevel_of_core c (SatModel.lit_var l)) blevel) as [Heq_b | Hne_b].
          + rewrite -Hfl_l; apply in_or_app; left; apply in_map, shrink_open_vars_iff.
            split; [exact Hv_b | apply (proj1 (Hdom_p _ Hv_b)), in_map, filter_In; split; [exact Hl_tl | apply Z.eqb_eq; exact Heq_b]].
          + apply in_or_app; right; right; apply filter_In; split;
              [exact Hl_tl | rewrite negb_true_iff; apply Z.eqb_neq; exact Hne_b]. }
      iApply ("Hnext" $! dom work open_v with "[%] Hj Hclen Hblvl Hopen Hmcnt Htwo Hone Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplb Hllb Hpl Hvlevel").
      refine (conj Hld (conj Hib_d (conj Hz0_d (conj Hlw (conj Hib_w (conj Hwk_v (conj Hnz_wk
               (conj Hop_ov (conj Hop_fl (conj (fun v Hv => proj2 (proj2 (Hdom_p v Hv))) Hent_init)))))))))).
    - intros rem_j'. unfold I_st.
      iDestruct 1 as (dom work j open_v (Hj_eq & Hj_b & Hop_b & Hld & Hib_d & Hz0_d & Hlw & Hib_w & Hwk_v & Hnz_wk & Hop_ov & Hop_fl & Hdom_p))
        "(#Hm_s & Hj & Hclen & Hblvl & Hopen & Hmcnt & Htwo & Hone & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
      assert (Hj_lt   : 1 <= j < cur_len)      by lia.
      assert (Hj_ib   : int_bound j)           by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hj1_ib  : int_bound (j + 1))     by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hmc_ib  : int_bound (j - 1))     by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hop_ib  : int_bound open_v)      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hop1_ib : int_bound (open_v + 1))by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      destruct (Hlits_ok j Hj_lt) as [Hv_jlit [Hel_jv [Ha_jlit _]]].
      set (jlit := z_nth lb j 0) in *.
      set (jv   := SatModel.lit_var jlit) in *.
      destruct (cwf_false_lit_props _ c jlit Hcwf Hv_jlit Ha_jlit)
        as [Hjv_b [Ha_jv [Hvt_jv [_ Hfl_jv]]]]; fold jv N in Hjv_b, Ha_jv, Hvt_jv, Hfl_jv.
      assert (Hjv_ib  : int_bound jv)          by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hlk_jlit : lb !! Z.to_nat j = Some jlit) by (apply lookup_lt_z_nth; lia).
      assert (Hjlit_in_cl : In jlit (drop 1 (take (Z.to_nat cur_len) lb)))
        by exact (lookup_in_drop1_take lb cur_len j jlit Hj_lt Hlk_jlit).
      assert (Hjv_fresh : ~ In jv (List.map SatModel.lit_var (drop 1 (take (Z.to_nat j) lb)))).
      { intros Hdup; apply in_map_iff in Hdup as [l0 [Hvar_eq Hl0_in]].
        destruct (drop1_take_in_lookup lb j l0 ltac:(lia) Hl0_in) as [k [Hk Hlk_k]].
        assert (Hlk0_m : (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) !! Z.to_nat k = Some jv)
          by (rewrite list_lookup_fmap lookup_take_lt; [rewrite Hlk_k /=; f_equal; exact Hvar_eq | lia]).
        assert (Hlkj_m : (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) !! Z.to_nat j = Some jv)
          by (rewrite list_lookup_fmap lookup_take_lt; [rewrite Hlk_jlit; reflexivity | lia]).
        pose proof (stdlib_NoDup_lookup _ _ _ jv Hnd_lb Hlk0_m Hlkj_m); lia. }
      assert (Hdom_jv0 : z_nth dom jv 0 = 0)
        by exact (proj1 (proj2 (Hdom_p jv Hjv_b)) Hjv_fresh).
      destruct (lookup_lt_is_Some_2 dom (Z.to_nat jv) ltac:(lia)) as [old_dj Hlk_dj].
      destruct (lookup_lt_is_Some_2 work (Z.to_nat (j - 1)) ltac:(lia)) as [old_wj Hlk_wj].
      set (jlvl := z_nth c.(l_vlevel) jv 0).
      assert (Hjlvl_eq : jlvl = vlevel_of_core c jv).
      { unfold vlevel_of_core, jlvl; replace ((1 <=? jv) && (jv <=? kc_max_var c)) with true by lia; reflexivity. }
      assert (Hlk_jlvl : c.(l_vlevel) !! Z.to_nat jv = Some jlvl) by (apply lookup_lt_z_nth; lia).
      assert (Hib_jlvl : int_bound jlvl)
        by (pose proof (Forall_z_nth _ c.(l_vlevel) jv 0 (cwf_ib_vlevel _ _ Hcwf) ltac:(lia)); unfold jlvl, int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "cur_len"%pstring j_p clen_p 1 1 j cur_len true)
        with "Hj Hclen";
        [exact Hlj | exact Hlcl | exact Hj_ib | exact Hcl_ib | solve_cmp |].
      iIntros (ft Hft) "[Hj Hclen]". iExists true. iSplitR; [done|].
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplb Hllb Hj";
        [discriminate | exact Hth | exact Hlj | lia | exact Hlk_jlit |];
        iIntros (jlit_p) "Hk Hst Hkst Hplb Hllb Hj Hjlit".
      iStep wp_decl_k_abs_lit with "Hm_s Hk Hst Hkst Hjlit";
        [discriminate | exact Hth | reflexivity |
         unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
        iIntros (jv_p) "Hk Hst Hkst Hjlit Hjv".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpl Hvlevel Hjv";
        [discriminate | exact Hth | reflexivity | lia | exact Hlk_jlvl |];
        iIntros (jlvl_p) "Hk Hst Hkst Hpl Hvlevel Hjv Hjlvl".
      set (ρ_s := Rbind "jlvl"%pstring jlvl_p (Rbind "jv"%pstring jv_p (Rbind "jlit"%pstring jlit_p ρ))).
      assert (Hlj_3  : _local ρ_s "j"%pstring       = j_p)    by (unfold ρ_s; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlj).
      assert (Hlbl_3 : _local ρ_s "blevel"%pstring  = blvl_p) by (unfold ρ_s; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlbl).
      assert (Hlop_3 : _local ρ_s "open"%pstring    = open_p) by (unfold ρ_s; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlop).
      assert (Hlmc_3 : _local ρ_s "m_cnt"%pstring   = mcnt_p) by (unfold ρ_s; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlmc).
      assert (Hl2_3  : _local ρ_s "two"%pstring     = two_p)  by (unfold ρ_s; repeat (apply local_Rbind_ne; [discriminate|]); exact Hl2).
      assert (Hl1_3  : _local ρ_s "one"%pstring     = one_p)  by (unfold ρ_s; repeat (apply local_Rbind_ne; [discriminate|]); exact Hl1).
      assert (Hljv_3 : _local ρ_s "jv"%pstring      = jv_p)   by (unfold ρ_s; apply local_Rbind_ne; [discriminate | reflexivity]).
      set (is_bl := bool_decide (jlvl = blevel)).
      set (dval  := if is_bl then 2 else 1).
      set (dom'  := <[Z.to_nat jv := dval]> dom).
      set (open' := if is_bl then open_v + 1 else open_v).
      match goal with |- _ (wp_block _ ?rho_if (_ :: ?ss_if) ?K_if) =>
        set (ρ_if0 := rho_if); set (ss_if0 := ss_if); set (K_if0 := K_if)
      end.
      assert (Hafter_if :
        denoteModule inc_tu **
        open_p |-> primR Tint 1$m (Vint open') **
        int_arrR 1 dom_p dom' **
        this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
        this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
        int_arrR 1 work_p work **
        this |-> structR inc_cls 1$m **
        jlvl_p |-> primR Tint 1$m (Vint jlvl) ** jv_p |-> primR Tint 1$m (Vint jv) **
        jlit_p |-> primR Tint 1$m (Vint jlit) ** j_p |-> primR Tint 1$m (Vint j) **
        clen_p |-> primR Tint 1$m (Vint cur_len) ** blvl_p |-> primR Tint 1$m (Vint blevel) **
        mcnt_p |-> primR Tint 1$m (Vint (j - 1)) ** two_p |-> primR Tint 1$m (Vint 2) **
        one_p  |-> primR Tint 1$m (Vint 1) **
        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
        kp |-> structR kernel_cls 1$m **
        kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
        int_arrR 1 learnt_p lb **
        kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
        int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
        (Forall (dom_i work_i : list Z) (open_i : Z),
           [| Z.of_nat (length dom_i)  = N + 1 /\ List.Forall int_bound dom_i /\ z_nth dom_i 0 0 = 0 /\
              Z.of_nat (length work_i) = 2 * N + 2 /\ List.Forall int_bound work_i /\
              List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat (cur_len - 1)) work_i) /\
              (forall v : Z, 1 <= v <= N -> z_nth dom_i v 0 <> 0 -> In v (take (Z.to_nat (cur_len - 1)) work_i)) /\
              open_i = Z.of_nat (length (shrink_open_vars N dom_i)) /\
              open_i = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                     (drop 1 (take (Z.to_nat cur_len) lb)))) /\
              (forall v : Z, 1 <= v <= N ->
                 (z_nth dom_i v 0 = 2 ->
                  vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
                  control_of_core c blevel <= vtrail_of_core c v <= mt) /\
                 (z_nth dom_i v 0 = 1 ->
                  vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
                  In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
                 (z_nth dom_i v 0 = 0 \/ z_nth dom_i v 0 = 1 \/ z_nth dom_i v 0 = 2)) /\
              SatModel.entails F
                (List.map (shrink_false_lit c) (shrink_open_vars N dom_i) ++
                 shrink_other_lits c blevel cur_len lb) |] -*
           j_p    |-> primR Tint 1$m (Vint cur_len) -*
           clen_p |-> primR Tint 1$m (Vint cur_len) -*
           blvl_p |-> primR Tint 1$m (Vint blevel) -*
           open_p |-> primR Tint 1$m (Vint open_i) -*
           mcnt_p |-> primR Tint 1$m (Vint (cur_len - 1)) -*
           two_p  |-> primR Tint 1$m (Vint 2) -*
           one_p  |-> primR Tint 1$m (Vint 1) -*
           this   |-> structR inc_cls 1$m -*
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
           this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) -*
           this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) -*
           int_arrR 1 dom_p dom_i -*
           int_arrR 1 work_p work_i -*
           kp |-> structR kernel_cls 1$m -*
           kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
           int_arrR 1 learnt_p lb -*
           kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
           int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
           wp_block inc_tu ρ ss K)
        |-- wp_block inc_tu ρ_if0 ss_if0 K_if0).
      2: {
        iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ is_bl
                  (jlvl_p |-> primR Tint 1$m (Vint jlvl) ** blvl_p |-> primR Tint 1$m (Vint blevel)))
          with "Hjlvl Hblvl";
          [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlbl_3 | exact Hib_jlvl | exact Hbl_ib | solve_cmp] |].
        iSplit.
        - iIntros (His_t) "[Hjlvl Hblvl]".
          assert (Hdv_eq : dval = 2) by (unfold dval; rewrite His_t; reflexivity).
          assert (Hop_eq : open' = open_v + 1) by (unfold open'; rewrite His_t; reflexivity).
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpdm Hldm Hst Hjv Htwo";
            [exact cadical_inc_tu_cpp17 | exact Hth | exact Hljv_3 | exact Hl2_3 | lia | exact Hlk_dj |];
            iIntros "Hpdm Hldm Hst Hjv Htwo".
          iStep (wp_stmt_op_local_const inc_tu _ "open"%pstring Badd) with "Hopen";
            [exact cadical_inc_tu_cpp17 | exact Hlop_3 | exact Hop_ib | exact int_bound_1 | exact Hop1_ib | reflexivity |];
            iIntros "Hopen".
          assert (Hdm_eq : dom' = <[Z.to_nat jv := 2]> dom) by (unfold dom'; rewrite Hdv_eq; reflexivity).
          iEval (rewrite -Hdm_eq) in "Hldm"; iEval (rewrite -(f_equal Vint Hop_eq)) in "Hopen".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply Hafter_if; iFrame "∗ #".
        - iIntros (His_f) "[Hjlvl Hblvl]".
          assert (Hdv_eq : dval = 1) by (unfold dval; rewrite His_f; reflexivity).
          assert (Hop_eq : open' = open_v) by (unfold open'; rewrite His_f; reflexivity).
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpdm Hldm Hst Hjv Hone";
            [exact cadical_inc_tu_cpp17 | exact Hth | exact Hljv_3 | exact Hl1_3 | lia | exact Hlk_dj |];
            iIntros "Hpdm Hldm Hst Hjv Hone".
          assert (Hdm_eq : dom' = <[Z.to_nat jv := 1]> dom) by (unfold dom'; rewrite Hdv_eq; reflexivity).
          iEval (rewrite -Hdm_eq) in "Hldm"; iEval (rewrite -(f_equal Vint Hop_eq)) in "Hopen".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply Hafter_if; iFrame "∗ #". }
      unfold ρ_if0, ss_if0, K_if0; clear ρ_if0 ss_if0 K_if0.
      iIntros "(#Hm_if & Hopen & Hldm & Hpdm & Hpwk & Hlwk & Hst & Hjlvl & Hjv & Hjlit & Hj & Hclen & Hblvl & Hmcnt & Htwo & Hone & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
      iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpwk Hlwk Hst Hmcnt Hjv";
        [exact cadical_inc_tu_cpp17 | exact Hth | exact Hlmc_3 | exact Hljv_3 | lia | exact Hlk_wj |];
        iIntros "Hpwk Hlwk Hst Hmcnt Hjv".
      iStep (wp_stmt_op_local_const inc_tu _ "m_cnt"%pstring Badd) with "Hmcnt";
        [exact cadical_inc_tu_cpp17 | exact Hlmc_3 | exact Hmc_ib | exact int_bound_1 | exact Hj_ib | lia |];
        iIntros "Hmcnt".
      iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
        [exact cadical_inc_tu_cpp17 | exact Hlj_3 | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |];
        iIntros "Hj".
      iApply wp_block_nil.
      iApply (Kdel_int_elim jlvl_p jlvl); [exact Logic.I | iFrame "Hjlvl"].
      iApply (Kdel_int_elim jv_p jv);     [exact Logic.I | iFrame "Hjv"].
      iApply (Kdel_int_elim jlit_p jlit); [exact Logic.I | iFrame "Hjlit"].
      iApply Kloop_elim_normal. iNext.
      set (work' := <[Z.to_nat (j - 1) := jv]> work).
      unfold I_st; iExists dom', work', (j + 1), open';
        replace (j + 1 - 1) with j by lia; iFrame "∗ #"; iPureIntro.
      assert (Hib_dv : int_bound dval) by (unfold dval; destruct is_bl; [exact H2_ib | exact int_bound_1]).
      assert (Htake_wk : take (Z.to_nat j) work' = take (Z.to_nat (j - 1)) work ++ [jv]).
      { unfold work'; replace (Z.to_nat j) with (S (Z.to_nat (j - 1))) by lia.
        rewrite (take_S_lookup_Z _ (Z.to_nat (j - 1)) jv) ?take_insert_ge_Z;
          [reflexivity | lia | apply list_lookup_insert_eq; lia]. }
      refine (conj ltac:(lia) (conj ltac:(lia)
               (conj (ltac:(unfold open', is_bl; destruct (bool_decide _); lia))
               (conj (ltac:(unfold dom'; rewrite length_insert; exact Hld))
               (conj (Forall_insert_Z _ _ _ _ Hib_d Hib_dv)
               (conj (ltac:(unfold dom'; rewrite z_nth_insert_ne; [exact Hz0_d | lia..]))
               (conj (ltac:(unfold work'; rewrite length_insert; exact Hlw))
               (conj (Forall_insert_Z _ _ _ _ Hib_w Hjv_ib)
               (conj (ltac:(rewrite Htake_wk; apply Forall_app; split; [exact Hwk_v | constructor; [exact Hjv_b | constructor]]))
               (conj _ (conj _ (conj _ _)))))))))))).
      + intros v Hv Hnz; rewrite Htake_wk; apply in_or_app.
        destruct (Z.eq_dec v jv) as [-> | Hne_v]; [right; left; reflexivity|].
        left; apply (Hnz_wk v Hv); unfold dom' in Hnz; rewrite z_nth_insert_ne in Hnz; [exact Hnz | lia..].
      + unfold open', dom', dval, is_bl.
        destruct (bool_decide (jlvl = blevel));
          [rewrite shrink_open_vars_set2_len; lia | rewrite shrink_open_vars_set1_eq; lia].
      + rewrite (drop1_take_snoc lb j jlit (proj1 Hj_lt) Hlk_jlit) filter_app length_app /=; fold jv.
        unfold open', is_bl.
        destruct (bool_decide (jlvl = blevel)) eqn:Hb_eq;
          [apply bool_decide_eq_true in Hb_eq; replace (vlevel_of_core c jv =? blevel) with true by (symmetry; apply Z.eqb_eq; congruence); cbn [length]; lia |
           apply bool_decide_eq_false in Hb_eq; replace (vlevel_of_core c jv =? blevel) with false by (symmetry; apply Z.eqb_neq; congruence); cbn [length]; lia].
      + intros v Hv.
        rewrite (drop1_take_snoc lb j jlit (proj1 Hj_lt) Hlk_jlit) filter_app !List.map_app /=; fold jv.
        destruct (Z.eq_dec v jv) as [-> | Hne_v].
        * unfold dom'; rewrite z_nth_insert_eq; [|lia].
          unfold dval, is_bl; destruct (bool_decide (jlvl = blevel)) eqn:Hb_eq.
          -- apply bool_decide_eq_true in Hb_eq.
             assert (Hbl_jv : vlevel_of_core c jv = blevel) by congruence.
             pose proof (cwf_level_control _ _ blevel jv Hcwf ltac:(lia) Hjv_b Ha_jv Hbl_jv) as Hctrl_jv.
             pose proof (Hmt_ub jlit Hjlit_in_cl Hbl_jv) as Hmt_jv; fold jv in Hmt_jv.
             refine (conj (fun _ => eq_refl)
                      (conj (fun Hnin => False_ind _ (Hnin (in_or_app _ _ _ (or_intror (in_eq jv [])))))
                      (conj (fun _ => conj Hbl_jv (conj Ha_jv (conj Hctrl_jv Hmt_jv)))
                      (conj (fun Hbad => ltac:(lia)) (or_intror (or_intror eq_refl)))))).
          -- apply bool_decide_eq_false in Hb_eq.
             assert (Hnbl_jv : vlevel_of_core c jv <> blevel) by congruence.
             replace (vlevel_of_core c jv =? blevel) with false by (symmetry; apply Z.eqb_neq; exact Hnbl_jv); simpl.
             rewrite app_nil_r.
             assert (Hin_oth : In (shrink_false_lit c jv) (shrink_other_lits c blevel cur_len lb)).
             { rewrite Hfl_jv; right; apply filter_In; split; [exact Hjlit_in_cl | rewrite negb_true_iff; apply Z.eqb_neq; exact Hnbl_jv]. }
             assert (Hno_in2 : ~ In jv (List.map SatModel.lit_var (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel) (drop 1 (take (Z.to_nat j) lb))))).
             { intros Hin; apply in_map_iff in Hin as [x [<- Hfx]]; apply filter_In in Hfx as [Hx _].
               exact (Hjv_fresh (in_map _ _ _ Hx)). }
             refine (conj (fun Hin => False_ind _ (Hno_in2 Hin))
                      (conj (fun Hnin => False_ind _ (Hnin (in_or_app _ _ _ (or_intror (in_eq jv [])))))
                      (conj (fun Hbad => ltac:(lia))
                      (conj (fun _ => conj Hnbl_jv (conj Ha_jv Hin_oth)) (or_intror (or_introl eq_refl)))))).
        * unfold dom'; rewrite z_nth_insert_ne; [|lia..].
          destruct (Hdom_p v Hv) as (Hp_in2 & Hp_nin & Hp_2 & Hp_1 & Hp_tri).
          refine (conj _ (conj (fun Hnin => Hp_nin (fun Hin => Hnin (in_or_app _ _ _ (or_introl Hin))))
                   (conj Hp_2 (conj Hp_1 Hp_tri)))).
          intros Hin; apply in_app_or in Hin as [Hin0 | Hin1]; [exact (Hp_in2 Hin0)|].
          destruct (vlevel_of_core c jv =? blevel); simpl in Hin1;
            [destruct Hin1 as [Heq | []]; fold jv in Heq; congruence | contradiction].
    - unfold I_st; iExists dom0, work0, 1, 0; iFrame "∗ #"; iPureIntro.
      rewrite drop1_take_1 /=.
      assert (sov_nil : shrink_open_vars N dom0 = []).
      { destruct (shrink_open_vars N dom0) as [|v vs] eqn:Hsov; [reflexivity|].
        assert (Hin : In v (shrink_open_vars N dom0)) by (rewrite Hsov; left; reflexivity).
        apply shrink_open_vars_iff in Hin as [Hv Hz2].
        pose proof (Forall_z_nth _ dom0 v 0 Hz_d0 ltac:(lia)) as Hz0; simpl in Hz0; lia. }
      rewrite sov_nil /=.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hld0 (conj Hib_d0
               (conj Hz0_d0 (conj Hlw0 (conj Hib_w0 (conj (Forall_nil _)
               (conj (fun v Hv Hnz => ltac:(pose proof (Forall_z_nth _ dom0 v 0 Hz_d0 ltac:(lia)) as Hz; simpl in Hz; congruence))
               (conj eq_refl (conj eq_refl _)))))))))))).
      intros v Hv.
      pose proof (eq_sym (Forall_z_nth _ dom0 v 0 Hz_d0 ltac:(lia))) as Hzv; simpl in Hzv; rewrite Hzv.
      refine (conj (fun H => ltac:(contradiction)) (conj (fun _ => eq_refl)
               (conj (fun H => ltac:(lia)) (conj (fun H => ltac:(lia)) (or_introl eq_refl))))).
  Qed.

  (** Helper 3: `while (rk < rlen)` scanning reason clause `rcid` during backward resolution: *)
  Local Lemma wp_shrink_reason_loop (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp dom_p work_p rk_p rlen_p roff_p tv_p blvl_p wlim_p open_p mcnt_p fail_p two_p : ptr)
      (blevel cur_len tidx' rcid roff rlen tv open0 mcnt0 : Z)
      (fail0 : bool) (c : CoreData) (db : DbData) (lb dom0 work0 : list Z) :
    _this ρ = this ->
    _local ρ "rk"%pstring     = rk_p ->
    _local ρ "rlen"%pstring   = rlen_p ->
    _local ρ "roff"%pstring   = roff_p ->
    _local ρ "tv"%pstring     = tv_p ->
    _local ρ "blevel"%pstring = blvl_p ->
    _local ρ "wlim"%pstring   = wlim_p ->
    _local ρ "open"%pstring   = open_p ->
    _local ρ "m_cnt"%pstring  = mcnt_p ->
    _local ρ "failed"%pstring = fail_p ->
    _local ρ "two"%pstring    = two_p ->
    let N := c.(kc_max_var) in
    CoreWF db.(kdb_num_clauses) c ->
    DbWF N (elim_of_core c) db ->
    1 <= blevel <= c.(kc_level) ->
    int_bound blevel ->
    0 <= tidx' < c.(kc_trail_sz) ->
    tv = SatModel.lit_var (z_nth c.(l_trail) tidx' 0) ->
    0 <= rcid < db.(kdb_num_clauses) ->
    z_nth db.(l_cl_garb) rcid 1 = 0 ->
    roff = z_nth db.(l_cl_off) rcid 0 ->
    rlen = z_nth db.(l_cl_len) rcid 0 ->
    In (z_nth c.(l_trail) tidx' 0) (clause_of_db db rcid) ->
    (forall q : Z, In q (clause_of_db db rcid) -> q <> z_nth c.(l_trail) tidx' 0 ->
       assign_of_core c q = -1 /\ vtrail_of_core c (SatModel.lit_var q) < tidx') ->
    Z.of_nat (length dom0) = N + 1 ->
    List.Forall int_bound dom0 ->
    z_nth dom0 0 0 = 0 ->
    z_nth dom0 tv 0 = 0 ->
    Z.of_nat (length work0) = 2 * N + 2 ->
    List.Forall int_bound work0 ->
    0 <= mcnt0 <= 2 * N ->
    List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt0) work0) ->
    (forall v : Z, 1 <= v <= N -> z_nth dom0 v 0 <> 0 -> In v (take (Z.to_nat mcnt0) work0)) ->
    1 <= open0 /\ open0 = Z.of_nat (length (shrink_open_vars N dom0)) ->
    (forall v : Z, 1 <= v <= N ->
       (z_nth dom0 v 0 = 2 ->
        vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
        control_of_core c blevel <= vtrail_of_core c v < tidx') /\
       (z_nth dom0 v 0 = 1 ->
        vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
        In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
       (z_nth dom0 v 0 = 0 \/ z_nth dom0 v 0 = 1 \/ z_nth dom0 v 0 = 2)) ->
    denoteModule inc_tu **
    rk_p   |-> primR Tint 1$m (Vint 0) **
    rlen_p |-> primR Tint 1$m (Vint rlen) **
    roff_p |-> primR Tint 1$m (Vint roff) **
    tv_p   |-> primR Tint 1$m (Vint tv) **
    blvl_p |-> primR Tint 1$m (Vint blevel) **
    wlim_p |-> primR Tint 1$m (Vint (2 * N)) **
    open_p |-> primR Tint 1$m (Vint open0) **
    mcnt_p |-> primR Tint 1$m (Vint mcnt0) **
    fail_p |-> primR Tbool 1$m (Vbool fail0) **
    two_p  |-> primR Tint 1$m (Vint 2) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
    this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
    int_arrR 1 dom_p dom0 **
    int_arrR 1 work_p work0 **
    kp |-> structR kernel_cls 1$m **
    kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
    int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
    int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
    (Forall (dom' work' : list Z) (open' mcnt' : Z) (fail' : bool),
       [| Z.of_nat (length dom')  = N + 1 /\
          List.Forall int_bound dom' /\
          z_nth dom' 0 0 = 0 /\
          z_nth dom' tv 0 = 0 /\
          (forall v : Z, 1 <= v <= N -> z_nth dom0 v 0 = 2 -> z_nth dom' v 0 = 2) /\
          Z.of_nat (length work') = 2 * N + 2 /\
          List.Forall int_bound work' /\
          0 <= mcnt' <= 2 * N /\
          List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt') work') /\
          (forall v : Z, 1 <= v <= N -> z_nth dom' v 0 <> 0 -> In v (take (Z.to_nat mcnt') work')) /\
          1 <= open' /\ open' = Z.of_nat (length (shrink_open_vars N dom')) /\
          (fail0 = true -> fail' = true) /\
          (forall v : Z, 1 <= v <= N ->
             (z_nth dom' v 0 = 2 ->
              vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
              control_of_core c blevel <= vtrail_of_core c v < tidx') /\
             (z_nth dom' v 0 = 1 ->
              vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
              In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
             (z_nth dom' v 0 = 0 \/ z_nth dom' v 0 = 1 \/ z_nth dom' v 0 = 2)) /\
          (fail' = false ->
           forall q : Z, In q (clause_of_db db rcid) -> SatModel.lit_var q <> tv ->
             let qv   := SatModel.lit_var q in
             let qlvl := vlevel_of_core c qv in
             0 < qlvl ->
             (qlvl = blevel -> z_nth dom' qv 0 = 2) /\
             (qlvl <> blevel -> In q (shrink_other_lits c blevel cur_len lb))) |] -*
       rk_p   |-> primR Tint 1$m (Vint rlen) -*
       rlen_p |-> primR Tint 1$m (Vint rlen) -*
       roff_p |-> primR Tint 1$m (Vint roff) -*
       tv_p   |-> primR Tint 1$m (Vint tv) -*
       blvl_p |-> primR Tint 1$m (Vint blevel) -*
       wlim_p |-> primR Tint 1$m (Vint (2 * N)) -*
       open_p |-> primR Tint 1$m (Vint open') -*
       mcnt_p |-> primR Tint 1$m (Vint mcnt') -*
       fail_p |-> primR Tbool 1$m (Vbool fail') -*
       two_p  |-> primR Tint 1$m (Vint 2) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) -*
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) -*
       int_arrR 1 dom_p dom' -*
       int_arrR 1 work_p work' -*
       kp |-> structR kernel_cls 1$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) -*
       int_arrR 1 db.(p_db_lits) db.(l_db_lits) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
       int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
             (Ebinop Blt (Ecast Cl2r (Evar "rk"%pstring Tint)) (Ecast Cl2r (Evar "rlen"%pstring Tint)) Tbool)
             (Sseq [Sdecl [Dvar "rp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "roff"%pstring Tint)) (Ecast Cl2r (Evar "rk"%pstring Tint)) Tint))];
                    Sdecl [Dvar "qlit"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "rp"%pstring Tint)) Tint)))];
                    Sdecl [Dvar "qv"%pstring Tint (Some (Emember_call true (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) k_expr [Ecast Cl2r (Evar "qlit"%pstring Tint)]))];
                    Sif None None (Ebinop Bneq (Ecast Cl2r (Evar "qv"%pstring Tint)) (Ecast Cl2r (Evar "tv"%pstring Tint)) Tbool)
                      (Sseq [Sdecl [Dvar "qlvl"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "var_level") false (Tptr Tint))) (Ecast Cl2r (Evar "qv"%pstring Tint)) Tint)))];
                             Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "qlvl"%pstring Tint)) (Eint 0 Tint) Tbool)
                               (Sseq [Sif None None (Ebinop Beq (Ecast Cl2r (Evar "qlvl"%pstring Tint)) (Ecast Cl2r (Evar "blevel"%pstring Tint)) Tbool)
                                        (Sseq [Sdecl [Dvar "qm"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "dom_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "qv"%pstring Tint)) Tint)))];
                                               Sif None None (Ebinop Bneq (Ecast Cl2r (Evar "qm"%pstring Tint)) (Eint 2 Tint) Tbool)
                                                 (Sseq [Sif None None (Ebinop Blt (Ecast Cl2r (Evar "m_cnt"%pstring Tint)) (Ecast Cl2r (Evar "wlim"%pstring Tint)) Tbool)
                                                          (Sseq [Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "dom_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "qv"%pstring Tint)) Tint) (Ecast Cl2r (Evar "two"%pstring Tint)) Tint);
                                                                 Sexpr (Eassign (Evar "open"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "open"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                                                                 Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "work_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "m_cnt"%pstring Tint)) Tint) (Ecast Cl2r (Evar "qv"%pstring Tint)) Tint);
                                                                 Sexpr (Eassign (Evar "m_cnt"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "m_cnt"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])
                                                          (Sseq [Sexpr (Eassign (Evar "failed"%pstring Tbool) (Ebool true) Tbool)])])
                                                 (Sseq [])])
                                        (Sseq [Sdecl [Dvar "qm"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "dom_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "qv"%pstring Tint)) Tint)))];
                                               Sif None None (Ebinop Beq (Ecast Cl2r (Evar "qm"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                 (Sseq [Sexpr (Eassign (Evar "failed"%pstring Tbool) (Ebool true) Tbool)])
                                                 (Sseq [])])])
                               (Sseq [])])
                      (Sseq []);
                    Sexpr (Eassign (Evar "rk"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "rk"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlrk Hlrl Hlro Hltv Hlbl Hlwl Hlop Hlmc Hlfl Hl2 N
           Hcwf Hdbwf Hbl_rng Hbl_ib Htidx Htv_def Hrcid Hg_r Hroff_def Hrlen_def
           Htlit_in Hreas_q Hld0 Hib_d0 Hz0_d0 Htv_d0 Hlw0 Hib_w0 Hmc0_b Hwk0_v Hnz_wk0
           [Hop0_ge1 Hop0_eq] Hdom0_p.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlvl_len; fold N in Hlvl_len.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf); pose proof (dbwf_lcap_bnd _ _ _ Hdbwf);
    pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hllits.
    destruct (dbwf_active _ _ _ Hdbwf rcid Hrcid Hg_r) as [Hoff_ge [Hrlen_b [Hend_le Hcl_valid]]].
    rewrite -Hroff_def in Hoff_ge, Hend_le; rewrite -Hrlen_def in Hrlen_b, Hend_le.
    rewrite List.Forall_forall in Hcl_valid.
    assert (Hcl_valid_sl : forall x : Z, In x (z_slice db.(l_db_lits) roff rlen) ->
              CdclModel.valid_lit_n N x /\ elim_of_core c (SatModel.lit_var x) = false)
      by (intros x Hx; apply Hcl_valid; unfold clause_of_db; rewrite -Hroff_def -Hrlen_def; exact Hx).
    destruct (cwf_trail_idx_props _ c tidx' Hcwf Htidx) as [Hvtlit [Htv_b _]].
    rewrite -Htv_def in Htv_b; fold N in Htv_b.
    assert (Hib_rlen : int_bound rlen)  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_roff : int_bound roff)  by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hib_tv   : int_bound tv)    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_wlim : int_bound (2*N)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (H2_ib    : int_bound 2)     by (unfold int_bound; lia).
    assert (Hsov_ub  : forall dom : list Z, Z.of_nat (length (shrink_open_vars N dom)) <= N).
    { intros dom; unfold shrink_open_vars.
      pose proof (list_filter_length_le (fun v => Z.eqb (z_nth dom v 0) 2) (List.map Z.of_nat (seq 1 (Z.to_nat N)))) as Hfl_le.
      rewrite List.length_map length_seq in Hfl_le; lia. }
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_rk := Qp) end.
    iIntros "(#Hmod & Hrk & Hrlen & Hroff & Htv & Hblvl & Hwlim & Hopen & Hmcnt & Hfail & Htwo & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplits & Hllits & Hpl & Hvlevel & Hnext)".
    set (I_rk := fun (rem_k : nat) =>
      (Exists (dom work : list Z) (rk open_v mcnt : Z) (fail_b : bool),
         [| rk = rlen - Z.of_nat rem_k /\
            0 <= rk <= rlen /\
            Z.of_nat (length dom)  = N + 1 /\
            List.Forall int_bound dom /\
            z_nth dom 0 0 = 0 /\
            z_nth dom tv 0 = 0 /\
            (forall v : Z, 1 <= v <= N -> z_nth dom0 v 0 = 2 -> z_nth dom v 0 = 2) /\
            Z.of_nat (length work) = 2 * N + 2 /\
            List.Forall int_bound work /\
            0 <= mcnt <= 2 * N /\
            List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt) work) /\
            (forall v : Z, 1 <= v <= N -> z_nth dom v 0 <> 0 -> In v (take (Z.to_nat mcnt) work)) /\
            1 <= open_v /\ open_v = Z.of_nat (length (shrink_open_vars N dom)) /\
            (fail0 = true -> fail_b = true) /\
            (forall v : Z, 1 <= v <= N ->
               (z_nth dom v 0 = 2 ->
                vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
                control_of_core c blevel <= vtrail_of_core c v < tidx') /\
               (z_nth dom v 0 = 1 ->
                vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
                In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
               (z_nth dom v 0 = 0 \/ z_nth dom v 0 = 1 \/ z_nth dom v 0 = 2)) /\
            (fail_b = false ->
             forall k : Z, 0 <= k < rk ->
               let q := z_nth db.(l_db_lits) (roff + k) 0 in
               SatModel.lit_var q <> tv ->
               let qv   := SatModel.lit_var q in
               let qlvl := vlevel_of_core c qv in
               0 < qlvl ->
               (qlvl = blevel -> z_nth dom qv 0 = 2) /\
               (qlvl <> blevel -> In q (shrink_other_lits c blevel cur_len lb))) |] **
         denoteModule inc_tu **
         rk_p   |-> primR Tint 1$m (Vint rk) **
         rlen_p |-> primR Tint 1$m (Vint rlen) **
         roff_p |-> primR Tint 1$m (Vint roff) **
         tv_p   |-> primR Tint 1$m (Vint tv) **
         blvl_p |-> primR Tint 1$m (Vint blevel) **
         wlim_p |-> primR Tint 1$m (Vint (2 * N)) **
         open_p |-> primR Tint 1$m (Vint open_v) **
         mcnt_p |-> primR Tint 1$m (Vint mcnt) **
         fail_p |-> primR Tbool 1$m (Vbool fail_b) **
         two_p  |-> primR Tint 1$m (Vint 2) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
         this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
         int_arrR 1 dom_p dom **
         int_arrR 1 work_p work **
         kp |-> structR kernel_cls 1$m **
         kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
         int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
         int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
         PostQ_rk)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_rk (Z.to_nat rlen)
              with "[Hrk Hrlen Hroff Htv Hblvl Hwlim Hopen Hmcnt Hfail Htwo Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplits Hllits Hpl Hvlevel Hnext]").
    - unfold I_rk, PostQ_rk.
      iDestruct 1 as (dom work rk open_v mcnt fail_b (Hrk_eq & _ & Hld & Hib_d & Hz0_d & Htv_d & Hkeep2 & Hlw & Hib_w & Hmc_b & Hwk_v & Hnz_wk & Hop_ge1 & Hop_eq & Hf_mono & Hdom_p & Hpref_q))
        "(#Hm_r & Hrk & Hrlen & Hroff & Htv & Hblvl & Hwlim & Hopen & Hmcnt & Hfail & Htwo & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplits & Hllits & Hpl & Hvlevel & Hnext)".
      replace rk with rlen in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "rk"%pstring "rlen"%pstring rk_p rlen_p 1 1 rlen rlen false)
        with "Hrk Hrlen";
        [exact Hlrk | exact Hlrl | exact Hib_rlen | exact Hib_rlen | solve_cmp |].
      iIntros (ft Hft) "[Hrk Hrlen]". iSplitR; [done|].
      iApply ("Hnext" $! dom work open_v mcnt fail_b
                with "[%] Hrk Hrlen Hroff Htv Hblvl Hwlim Hopen Hmcnt Hfail Htwo Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplits Hllits Hpl Hvlevel").
      refine (conj Hld (conj Hib_d (conj Hz0_d (conj Htv_d (conj Hkeep2 (conj Hlw (conj Hib_w
               (conj Hmc_b (conj Hwk_v (conj Hnz_wk (conj Hop_ge1 (conj Hop_eq
               (conj Hf_mono (conj Hdom_p _)))))))))))))).
      intros Hf0 q Hq_in Hqv_ne Hql_pos.
      unfold clause_of_db in Hq_in; rewrite -Hroff_def -Hrlen_def in Hq_in.
      destruct (z_slice_in_lookup db.(l_db_lits) roff rlen q Hoff_ge ltac:(lia) Hq_in) as [k [Hk Hlk_k]].
      pose proof (z_nth_lookup db.(l_db_lits) (roff + k) 0 q ltac:(lia) Hlk_k) as Hz_k.
      rewrite -Hz_k; exact (Hpref_q Hf0 k Hk (eq_ind_r (fun x => SatModel.lit_var x <> tv) Hqv_ne Hz_k)
                              (eq_ind_r (fun x => 0 < vlevel_of_core c (SatModel.lit_var x)) Hql_pos Hz_k)).
    - intros rem_k'. unfold I_rk.
      iDestruct 1 as (dom work rk open_v mcnt fail_b (Hrk_eq & Hrk_b & Hld & Hib_d & Hz0_d & Htv_d & Hkeep2 & Hlw & Hib_w & Hmc_b & Hwk_v & Hnz_wk & Hop_ge1 & Hop_eq & Hf_mono & Hdom_p & Hpref_q))
        "(#Hm_r & Hrk & Hrlen & Hroff & Htv & Hblvl & Hwlim & Hopen & Hmcnt & Hfail & Htwo & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplits & Hllits & Hpl & Hvlevel & Hnext)".
      assert (Hrk_lt  : 0 <= rk < rlen)        by lia.
      assert (Hib_rk  : int_bound rk)          by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_rk1 : int_bound (rk + 1))    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_rp  : int_bound (roff + rk)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hib_mc  : int_bound mcnt)        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_mc1 : int_bound (mcnt + 1))  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      pose proof (Hsov_ub dom) as Hop_ub.
      assert (Hib_op  : int_bound open_v)      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_op1 : int_bound (open_v + 1))by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      set (rp_v := roff + rk).
      set (qlit := z_nth db.(l_db_lits) rp_v 0).
      assert (Hlk_qlit : db.(l_db_lits) !! Z.to_nat rp_v = Some qlit) by (apply lookup_lt_z_nth; unfold rp_v; lia).
      assert (Hq_in_cl : In qlit (clause_of_db db rcid)).
      { unfold clause_of_db; rewrite -Hroff_def -Hrlen_def.
        exact (lookup_in_z_slice db.(l_db_lits) roff rlen rk qlit Hoff_ge Hrk_lt Hlk_qlit). }
      destruct (Hcl_valid qlit Hq_in_cl) as [Hv_qlit _].
      set (qv := SatModel.lit_var qlit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_qlit) as Hqv_b; fold qv in Hqv_b.
      assert (Hib_qv : int_bound qv) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "rk"%pstring "rlen"%pstring rk_p rlen_p 1 1 rk rlen true)
        with "Hrk Hrlen";
        [exact Hlrk | exact Hlrl | exact Hib_rk | exact Hib_rlen | solve_cmp |].
      iIntros (ft Hft) "[Hrk Hrlen]". iExists true. iSplitR; [done|].
      iStep (wp_decl_int_op_vars inc_tu _ "rp"%pstring "roff"%pstring "rk"%pstring Badd)
        with "Hroff Hrk";
        [discriminate | discriminate | exact Hlro | exact Hlrk | exact Hib_roff | exact Hib_rk | exact Hib_rp | reflexivity |];
        iIntros (rp_p) "Hroff Hrk Hrp".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hrp";
        [discriminate | exact Hth | reflexivity | unfold rp_v; lia | exact Hlk_qlit |];
        iIntros (qlit_p) "Hk Hst Hkst Hplits Hllits Hrp Hqlit".
      iStep wp_decl_k_abs_lit with "Hm_r Hk Hst Hkst Hqlit";
        [discriminate | exact Hth | reflexivity |
         unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
        iIntros (qv_p) "Hk Hst Hkst Hqlit Hqv".
      set (ρ_q := Rbind "qv"%pstring qv_p (Rbind "qlit"%pstring qlit_p (Rbind "rp"%pstring rp_p ρ))).
      assert (Hlrk_3 : _local ρ_q "rk"%pstring     = rk_p)   by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlrk).
      assert (Hltv_3 : _local ρ_q "tv"%pstring     = tv_p)   by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hltv).
      assert (Hlbl_3 : _local ρ_q "blevel"%pstring = blvl_p) by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlbl).
      assert (Hlwl_3 : _local ρ_q "wlim"%pstring   = wlim_p) by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlwl).
      assert (Hlop_3 : _local ρ_q "open"%pstring   = open_p) by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlop).
      assert (Hlmc_3 : _local ρ_q "m_cnt"%pstring  = mcnt_p) by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlmc).
      assert (Hlfl_3 : _local ρ_q "failed"%pstring = fail_p) by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlfl).
      assert (Hl2_3  : _local ρ_q "two"%pstring    = two_p)  by (unfold ρ_q; repeat (apply local_Rbind_ne; [discriminate|]); exact Hl2).
      match goal with |- _ (wp_block _ ?rho_nx (_ :: ?ss_nx) ?K_nx) =>
        set (ρ_nxq := rho_nx); set (ss_nxq := ss_nx); set (K_nxq := K_nx)
      end.
      assert (Hnext_rk : forall (dom_n work_n : list Z) (open_n mcnt_n : Z) (fail_n : bool),
        Z.of_nat (length dom_n)  = N + 1 ->
        List.Forall int_bound dom_n ->
        z_nth dom_n 0 0 = 0 ->
        z_nth dom_n tv 0 = 0 ->
        (forall v : Z, 1 <= v <= N -> z_nth dom0 v 0 = 2 -> z_nth dom_n v 0 = 2) ->
        Z.of_nat (length work_n) = 2 * N + 2 ->
        List.Forall int_bound work_n ->
        0 <= mcnt_n <= 2 * N ->
        List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt_n) work_n) ->
        (forall v : Z, 1 <= v <= N -> z_nth dom_n v 0 <> 0 -> In v (take (Z.to_nat mcnt_n) work_n)) ->
        1 <= open_n ->
        open_n = Z.of_nat (length (shrink_open_vars N dom_n)) ->
        (fail0 = true -> fail_n = true) ->
        (forall v : Z, 1 <= v <= N ->
           (z_nth dom_n v 0 = 2 ->
            vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
            control_of_core c blevel <= vtrail_of_core c v < tidx') /\
           (z_nth dom_n v 0 = 1 ->
            vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
            In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
           (z_nth dom_n v 0 = 0 \/ z_nth dom_n v 0 = 1 \/ z_nth dom_n v 0 = 2)) ->
        (fail_n = false ->
         forall k : Z, 0 <= k < rk + 1 ->
           let q := z_nth db.(l_db_lits) (roff + k) 0 in
           SatModel.lit_var q <> tv ->
           let qv0   := SatModel.lit_var q in
           let qlvl0 := vlevel_of_core c qv0 in
           0 < qlvl0 ->
           (qlvl0 = blevel -> z_nth dom_n qv0 0 = 2) /\
           (qlvl0 <> blevel -> In q (shrink_other_lits c blevel cur_len lb))) ->
        denoteModule inc_tu **
        qv_p   |-> primR Tint 1$m (Vint qv) **
        qlit_p |-> primR Tint 1$m (Vint qlit) **
        rp_p   |-> primR Tint 1$m (Vint rp_v) **
        rk_p   |-> primR Tint 1$m (Vint rk) **
        rlen_p |-> primR Tint 1$m (Vint rlen) **
        roff_p |-> primR Tint 1$m (Vint roff) **
        tv_p   |-> primR Tint 1$m (Vint tv) **
        blvl_p |-> primR Tint 1$m (Vint blevel) **
        wlim_p |-> primR Tint 1$m (Vint (2 * N)) **
        open_p |-> primR Tint 1$m (Vint open_n) **
        mcnt_p |-> primR Tint 1$m (Vint mcnt_n) **
        fail_p |-> primR Tbool 1$m (Vbool fail_n) **
        two_p  |-> primR Tint 1$m (Vint 2) **
        this   |-> structR inc_cls 1$m **
        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
        this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
        this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
        int_arrR 1 dom_p dom_n **
        int_arrR 1 work_p work_n **
        kp |-> structR kernel_cls 1$m **
        kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
        int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
        kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
        int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
        PostQ_rk
        |-- wp_block inc_tu ρ_nxq ss_nxq K_nxq).
      { unfold ρ_nxq, ss_nxq, K_nxq.
        intros dom_n work_n open_n mcnt_n fail_n Hld_n Hib_dn Hz0_n Htv_n Hk2_n Hlw_n Hib_wn Hmc_n Hwkv_n Hnzw_n Hop_n1 Hop_neq Hf_n Hdp_n Hpf_n.
        iIntros "(#Hm_n & Hqv & Hqlit & Hrp & Hrk & Hrlen & Hroff & Htv & Hblvl & Hwlim & Hopen & Hmcnt & Hfail & Htwo & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplits & Hllits & Hpl & Hvlevel & Hnext)".
        iStep (wp_stmt_op_local_const inc_tu _ "rk"%pstring Badd) with "Hrk";
          [exact cadical_inc_tu_cpp17 | exact Hlrk_3 | exact Hib_rk | exact int_bound_1 | exact Hib_rk1 | reflexivity |];
          iIntros "Hrk".
        iApply wp_block_nil.
        iApply (Kdel_int_elim qv_p qv);     [exact Logic.I | iFrame "Hqv"].
        iApply (Kdel_int_elim qlit_p qlit); [exact Logic.I | iFrame "Hqlit"].
        iApply (Kdel_int_elim rp_p rp_v);   [exact Logic.I | iFrame "Hrp"].
        iApply Kloop_elim_normal. iNext.
        unfold I_rk; iExists dom_n, work_n, (rk + 1), open_n, mcnt_n, fail_n; iFrame "∗ #"; iPureIntro.
        exact (conj ltac:(lia) (conj ltac:(lia) (conj Hld_n (conj Hib_dn (conj Hz0_n (conj Htv_n
                 (conj Hk2_n (conj Hlw_n (conj Hib_wn (conj Hmc_n (conj Hwkv_n (conj Hnzw_n
                 (conj Hop_n1 (conj Hop_neq (conj Hf_n (conj Hdp_n Hpf_n)))))))))))))))). }
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (qv <> tv))
                (qv_p |-> primR Tint 1$m (Vint qv) ** tv_p |-> primR Tint 1$m (Vint tv)))
        with "Hqv Htv";
        [intros ?; apply wp_cmp_locals; [reflexivity | exact Hltv_3 | exact Hib_qv | exact Hib_tv | solve_cmp] |].
      iSplit.
      + iIntros (Hqv_ne) "[Hqv Htv]". apply bool_decide_eq_true in Hqv_ne.
        assert (Hqlit_ne : qlit <> z_nth c.(l_trail) tidx' 0) by (intros Heq; apply Hqv_ne; unfold qv; congruence).
        destruct (Hreas_q qlit Hq_in_cl Hqlit_ne) as [Ha_qlit Hvt_qv]; fold qv in Hvt_qv.
        destruct (cwf_false_lit_props _ c qlit Hcwf Hv_qlit Ha_qlit)
          as [_ [Ha_qv [_ [_ Hfl_qv]]]]; fold qv in Ha_qv, Hfl_qv.
        set (qlvl := z_nth c.(l_vlevel) qv 0).
        assert (Hqlvl_eq : qlvl = vlevel_of_core c qv).
        { unfold vlevel_of_core, qlvl; replace ((1 <=? qv) && (qv <=? kc_max_var c)) with true by lia; reflexivity. }
        assert (Hlk_qlvl : c.(l_vlevel) !! Z.to_nat qv = Some qlvl) by (apply lookup_lt_z_nth; lia).
        assert (Hib_qlvl : int_bound qlvl)
          by (pose proof (Forall_z_nth _ c.(l_vlevel) qv 0 (cwf_ib_vlevel _ _ Hcwf) ltac:(lia)); unfold qlvl, int_bound, MAX_KERNEL_VARS in *; lia).
        set (qm := z_nth dom qv 0).
        assert (Hlk_qm : dom !! Z.to_nat qv = Some qm) by (apply lookup_lt_z_nth; lia).
        assert (Hib_qm : int_bound qm) by (unfold qm; eapply Forall_z_nth; [exact Hib_d | lia]).
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpl Hvlevel Hqv";
          [discriminate | exact Hth | reflexivity | lia | exact Hlk_qlvl |];
          iIntros (qlvl_p) "Hk Hst Hkst Hpl Hvlevel Hqv Hqlvl".
        set (ρ_q4 := Rbind "qlvl"%pstring qlvl_p ρ_q).
        assert (Hlbl_4 : _local ρ_q4 "blevel"%pstring = blvl_p)
          by (unfold ρ_q4; apply local_Rbind_ne; [discriminate | exact Hlbl_3]).
        assert (Hlqv_4 : _local ρ_q4 "qv"%pstring     = qv_p)   by (unfold ρ_q4, ρ_q; apply local_Rbind_ne; [discriminate | reflexivity]).
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (qlvl > 0))
                  (qlvl_p |-> primR Tint 1$m (Vint qlvl)))
          with "Hqlvl";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_qlvl | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hql_gt0) "Hqlvl". apply bool_decide_eq_true in Hql_gt0.
          iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (qlvl = blevel))
                    (qlvl_p |-> primR Tint 1$m (Vint qlvl) ** blvl_p |-> primR Tint 1$m (Vint blevel)))
            with "Hqlvl Hblvl";
            [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlbl_4 | exact Hib_qlvl | exact Hbl_ib | solve_cmp] |].
          iSplit.
          -- (* `qlvl == blevel` *)
             iIntros (Hql_bl) "[Hqlvl Hblvl]". apply bool_decide_eq_true in Hql_bl.
             assert (Hv_bl : vlevel_of_core c qv = blevel) by congruence.
             pose proof (cwf_level_control _ _ blevel qv Hcwf ltac:(lia) Hqv_b Ha_qv Hv_bl) as Hctrl_qv.
             iStep (wp_decl_int_arr_inc inc_tu _ "qm"%pstring inc_cls "dom_buf"%pstring "qv"%pstring false)
               with "Hpdm Hldm Hqv Hst";
               [discriminate | exact Hth | exact Hlqv_4 | lia | exact Hlk_qm |];
               iIntros (qm_p) "Hpdm Hldm Hqv Hst Hqm".
             set (ρ_q5 := Rbind "qm"%pstring qm_p ρ_q4).
             assert (Hlqv_5 : _local ρ_q5 "qv"%pstring     = qv_p)
               by (unfold ρ_q5; apply local_Rbind_ne; [discriminate | exact Hlqv_4]).
             assert (Hlwl_5 : _local ρ_q5 "wlim"%pstring   = wlim_p) by (unfold ρ_q5, ρ_q4; do 2 (apply local_Rbind_ne; [discriminate|]); exact Hlwl_3).
             assert (Hlop_5 : _local ρ_q5 "open"%pstring   = open_p) by (unfold ρ_q5, ρ_q4; do 2 (apply local_Rbind_ne; [discriminate|]); exact Hlop_3).
             assert (Hlmc_5 : _local ρ_q5 "m_cnt"%pstring  = mcnt_p) by (unfold ρ_q5, ρ_q4; do 2 (apply local_Rbind_ne; [discriminate|]); exact Hlmc_3).
             assert (Hlfl_5 : _local ρ_q5 "failed"%pstring = fail_p) by (unfold ρ_q5, ρ_q4; do 2 (apply local_Rbind_ne; [discriminate|]); exact Hlfl_3).
             assert (Hl2_5  : _local ρ_q5 "two"%pstring    = two_p)  by (unfold ρ_q5, ρ_q4; do 2 (apply local_Rbind_ne; [discriminate|]); exact Hl2_3).
             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (qm <> 2))
                       (qm_p |-> primR Tint 1$m (Vint qm)))
               with "Hqm";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_qm | exact H2_ib | solve_cmp] |].
             iSplit.
             ++ iIntros (Hqm_ne2) "Hqm". apply bool_decide_eq_true in Hqm_ne2.
                iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (mcnt < 2 * N))
                          (mcnt_p |-> primR Tint 1$m (Vint mcnt) ** wlim_p |-> primR Tint 1$m (Vint (2 * N))))
                  with "Hmcnt Hwlim";
                  [intros ?; apply wp_cmp_locals; [exact Hlmc_5 | exact Hlwl_5 | exact Hib_mc | exact Hib_wlim | solve_cmp] |].
                iSplit.
                ** iIntros (Hmc_lt) "[Hmcnt Hwlim]". apply bool_decide_eq_true in Hmc_lt.
                   destruct (lookup_lt_is_Some_2 work (Z.to_nat mcnt) ltac:(lia)) as [old_wq Hlk_wq].
                   iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpdm Hldm Hst Hqv Htwo";
                     [exact cadical_inc_tu_cpp17 | exact Hth | exact Hlqv_5 | exact Hl2_5 | lia | exact Hlk_qm |];
                     iIntros "Hpdm Hldm Hst Hqv Htwo".
                   iStep (wp_stmt_op_local_const inc_tu _ "open"%pstring Badd) with "Hopen";
                     [exact cadical_inc_tu_cpp17 | exact Hlop_5 | exact Hib_op | exact int_bound_1 | exact Hib_op1 | reflexivity |];
                     iIntros "Hopen".
                   iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpwk Hlwk Hst Hmcnt Hqv";
                     [exact cadical_inc_tu_cpp17 | exact Hth | exact Hlmc_5 | exact Hlqv_5 | lia | exact Hlk_wq |];
                     iIntros "Hpwk Hlwk Hst Hmcnt Hqv".
                   iStep (wp_stmt_op_local_const inc_tu _ "m_cnt"%pstring Badd) with "Hmcnt";
                     [exact cadical_inc_tu_cpp17 | exact Hlmc_5 | exact Hib_mc | exact int_bound_1 | exact Hib_mc1 | reflexivity |];
                     iIntros "Hmcnt".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim qm_p qm);     [exact Logic.I | iFrame "Hqm"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                   iApply Kseq_elim_normal.
                   set (dom_n  := <[Z.to_nat qv := 2]> dom).
                   set (work_n := <[Z.to_nat mcnt := qv]> work).
                   assert (Htake_wn : take (Z.to_nat (mcnt + 1)) work_n = take (Z.to_nat mcnt) work ++ [qv]).
                   { unfold work_n; replace (Z.to_nat (mcnt + 1)) with (S (Z.to_nat mcnt)) by lia.
                     rewrite (take_S_lookup_Z _ (Z.to_nat mcnt) qv) ?take_insert_ge_Z;
                       [reflexivity | lia | apply list_lookup_insert_eq; lia]. }
                   iApply (Hnext_rk dom_n work_n (open_v + 1) (mcnt + 1) fail_b); try iFrame "∗ #"; try lia.
                   --- unfold dom_n; rewrite length_insert; exact Hld.
                   --- exact (Forall_insert_Z _ _ _ _ Hib_d H2_ib).
                   --- unfold dom_n; rewrite z_nth_insert_ne; [exact Hz0_d | lia..].
                   --- unfold dom_n; rewrite z_nth_insert_ne; [exact Htv_d | lia..].
                   --- intros v Hv Hd0; unfold dom_n; destruct (Z.eq_dec v qv) as [-> | Hne];
                         [apply z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hkeep2 v Hv Hd0) | lia..]].
                   --- unfold work_n; rewrite length_insert; exact Hlw.
                   --- exact (Forall_insert_Z _ _ _ _ Hib_w Hib_qv).
                   --- rewrite Htake_wn; apply Forall_app; split; [exact Hwk_v | constructor; [exact Hqv_b | constructor]].
                   --- intros v Hv Hnz; rewrite Htake_wn; apply in_or_app.
                       destruct (Z.eq_dec v qv) as [-> | Hne]; [right; left; reflexivity|].
                       left; apply (Hnz_wk v Hv); unfold dom_n in Hnz; rewrite z_nth_insert_ne in Hnz; [exact Hnz | lia..].
                   --- unfold dom_n; rewrite shrink_open_vars_set2_len; [lia | exact Hqv_b | exact Hld | exact Hqm_ne2].
                   --- exact Hf_mono.
                   --- intros v Hv; unfold dom_n; destruct (Z.eq_dec v qv) as [-> | Hne].
                       +++ rewrite z_nth_insert_eq; [|lia].
                           refine (conj (fun _ => conj Hv_bl (conj Ha_qv (conj Hctrl_qv Hvt_qv)))
                                    (conj (fun Hbad => ltac:(lia)) (or_intror (or_intror eq_refl)))).
                       +++ rewrite z_nth_insert_ne; [exact (Hdom_p v Hv) | lia..].
                   --- intros Hf0 k Hk Hne_k Hpos_k.
                       destruct (Z.eq_dec k rk) as [-> | Hk_lt].
                       +++ fold rp_v qlit qv; split; [intros _; unfold dom_n; apply z_nth_insert_eq; lia | intros Hbad; congruence].
                       +++ destruct (Hpref_q Hf0 k ltac:(lia) Hne_k Hpos_k) as [Hb_k Hnb_k].
                           split; [|exact Hnb_k]; intros Hbk.
                           unfold dom_n; destruct (Z.eq_dec (SatModel.lit_var (z_nth db.(l_db_lits) (roff + k) 0)) qv) as [-> | Hne_q];
                             [apply z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hb_k Hbk) | pose proof (Hcl_valid_sl _ (lookup_in_z_slice db.(l_db_lits) roff rlen k _ Hoff_ge ltac:(lia) (lookup_lt_z_nth db.(l_db_lits) (roff + k) 0 ltac:(lia)))) as [Hvk _]; pose proof (CdclModel.valid_lit_n_var _ _ Hvk); lia..]].
                ** iIntros (Hmc_ge) "[Hmcnt Hwlim]".
                   iStep (wp_stmt_set_local_bool inc_tu _ "failed"%pstring) with "Hfail";
                     [exact cadical_inc_tu_cpp17 | exact Hlfl_5 |]; iIntros "Hfail".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim qm_p qm);     [exact Logic.I | iFrame "Hqm"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                   iApply Kseq_elim_normal.
                   iApply (Hnext_rk dom work open_v mcnt true Hld Hib_d Hz0_d Htv_d Hkeep2
                             Hlw Hib_w Hmc_b Hwk_v Hnz_wk Hop_ge1 Hop_eq (fun _ => eq_refl) Hdom_p
                             (fun Hbad => ltac:(discriminate))); iFrame "∗ #".
             ++ iIntros (Hqm_eq2) "Hqm". apply bool_decide_eq_false in Hqm_eq2.
                assert (Hqm2 : z_nth dom qv 0 = 2) by (unfold qm in Hqm_eq2; lia).
                iApply wp_block_nil.
                iApply (Kdel_int_elim qm_p qm);     [exact Logic.I | iFrame "Hqm"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                iApply Kseq_elim_normal.
                iApply (Hnext_rk dom work open_v mcnt fail_b Hld Hib_d Hz0_d Htv_d Hkeep2
                          Hlw Hib_w Hmc_b Hwk_v Hnz_wk Hop_ge1 Hop_eq Hf_mono Hdom_p); [|iFrame "∗ #"].
                intros Hf0 k Hk Hne_k Hpos_k.
                destruct (Z.eq_dec k rk) as [-> | Hk_lt];
                  [fold rp_v qlit qv; split; [intros _; exact Hqm2 | intros Hbad; congruence] |
                   exact (Hpref_q Hf0 k ltac:(lia) Hne_k Hpos_k)].
          -- (* `qlvl != blevel` *)
             iIntros (Hql_nbl) "[Hqlvl Hblvl]". apply bool_decide_eq_false in Hql_nbl.
             assert (Hv_nbl : vlevel_of_core c qv <> blevel) by congruence.
             iStep (wp_decl_int_arr_inc inc_tu _ "qm"%pstring inc_cls "dom_buf"%pstring "qv"%pstring false)
               with "Hpdm Hldm Hqv Hst";
               [discriminate | exact Hth | exact Hlqv_4 | lia | exact Hlk_qm |];
               iIntros (qm_p) "Hpdm Hldm Hqv Hst Hqm".
             assert (Hlfl_5 : _local (Rbind "qm"%pstring qm_p ρ_q4) "failed"%pstring = fail_p)
               by (unfold ρ_q4; do 2 (apply local_Rbind_ne; [discriminate|]); exact Hlfl_3).
             iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (qm = 0))
                       (qm_p |-> primR Tint 1$m (Vint qm)))
               with "Hqm";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_qm | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (Hqm_0) "Hqm".
                iStep (wp_stmt_set_local_bool inc_tu _ "failed"%pstring) with "Hfail";
                  [exact cadical_inc_tu_cpp17 | exact Hlfl_5 |]; iIntros "Hfail".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim qm_p qm);     [exact Logic.I | iFrame "Hqm"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                iApply Kseq_elim_normal.
                iApply (Hnext_rk dom work open_v mcnt true Hld Hib_d Hz0_d Htv_d Hkeep2
                          Hlw Hib_w Hmc_b Hwk_v Hnz_wk Hop_ge1 Hop_eq (fun _ => eq_refl) Hdom_p
                          (fun Hbad => ltac:(discriminate))); iFrame "∗ #".
             ++ iIntros (Hqm_nz) "Hqm". apply bool_decide_eq_false in Hqm_nz.
                destruct (Hdom_p qv Hqv_b) as (Hp2_q & Hp1_q & Htri_q).
                assert (Hqm_1 : z_nth dom qv 0 = 1).
                { destruct Htri_q as [Hz | [Ho | Ht]]; [unfold qm in Hqm_nz; lia | exact Ho | exfalso; exact (Hv_nbl (proj1 (Hp2_q Ht)))]. }
                assert (Hin_oth_q : In qlit (shrink_other_lits c blevel cur_len lb))
                  by (rewrite -Hfl_qv; exact (proj2 (proj2 (Hp1_q Hqm_1)))).
                iApply wp_block_nil.
                iApply (Kdel_int_elim qm_p qm);     [exact Logic.I | iFrame "Hqm"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
                iApply Kseq_elim_normal.
                iApply (Hnext_rk dom work open_v mcnt fail_b Hld Hib_d Hz0_d Htv_d Hkeep2
                          Hlw Hib_w Hmc_b Hwk_v Hnz_wk Hop_ge1 Hop_eq Hf_mono Hdom_p); [|iFrame "∗ #"].
                intros Hf0 k Hk Hne_k Hpos_k.
                destruct (Z.eq_dec k rk) as [-> | Hk_lt];
                  [fold rp_v qlit qv; split; [intros Hbad; congruence | intros _; exact Hin_oth_q] |
                   exact (Hpref_q Hf0 k ltac:(lia) Hne_k Hpos_k)].
        * iIntros (Hql_le0) "Hqlvl". apply bool_decide_eq_false in Hql_le0.
          iApply wp_block_nil.
          iApply (Kdel_int_elim qlvl_p qlvl); [exact Logic.I | iFrame "Hqlvl"].
          iApply Kseq_elim_normal.
          iApply (Hnext_rk dom work open_v mcnt fail_b Hld Hib_d Hz0_d Htv_d Hkeep2
                    Hlw Hib_w Hmc_b Hwk_v Hnz_wk Hop_ge1 Hop_eq Hf_mono Hdom_p); [|iFrame "∗ #"].
          intros Hf0 k Hk Hne_k Hpos_k.
          destruct (Z.eq_dec k rk) as [-> | Hk_lt];
            [fold rp_v qlit qv in Hpos_k; lia | exact (Hpref_q Hf0 k ltac:(lia) Hne_k Hpos_k)].
      + iIntros (Hqv_eq) "[Hqv Htv]". apply bool_decide_eq_false in Hqv_eq.
        iApply (Hnext_rk dom work open_v mcnt fail_b Hld Hib_d Hz0_d Htv_d Hkeep2
                  Hlw Hib_w Hmc_b Hwk_v Hnz_wk Hop_ge1 Hop_eq Hf_mono Hdom_p); [|iFrame "∗ #"].
        intros Hf0 k Hk Hne_k Hpos_k.
        destruct (Z.eq_dec k rk) as [-> | Hk_lt];
          [fold rp_v qlit qv in Hne_k; lia | exact (Hpref_q Hf0 k ltac:(lia) Hne_k Hpos_k)].
    - unfold I_rk, PostQ_rk; iExists dom0, work0, 0, open0, mcnt0, fail0; iFrame "∗ #"; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj Hld0 (conj Hib_d0 (conj Hz0_d0 (conj Htv_d0
               (conj (fun _ _ H => H) (conj Hlw0 (conj Hib_w0 (conj Hmc0_b (conj Hwk0_v (conj Hnz_wk0
               (conj Hop0_ge1 (conj Hop0_eq (conj (fun H => H) (conj Hdom0_p (fun _ k Hk => ltac:(lia)))))))))))))))))).
  Qed.

  (** Helper 4: `while (ci < m_cnt) { int cv = work_buf[ci]; dom_buf[cv] = zero; ci = ci + 1; }` *)
  Local Lemma wp_shrink_clear_dom_loop (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this dom_p work_p ci_p mcnt_p zero_p : ptr)
      (N mcnt : Z) (dom0 work : list Z) :
    _this ρ = this ->
    _local ρ "ci"%pstring    = ci_p ->
    _local ρ "m_cnt"%pstring = mcnt_p ->
    _local ρ "zero"%pstring  = zero_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    0 <= mcnt <= 2 * N ->
    Z.of_nat (length dom0) = N + 1 ->
    List.Forall int_bound dom0 ->
    z_nth dom0 0 0 = 0 ->
    Z.of_nat (length work) = 2 * N + 2 ->
    List.Forall int_bound work ->
    List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt) work) ->
    (forall v : Z, 1 <= v <= N -> z_nth dom0 v 0 <> 0 -> In v (take (Z.to_nat mcnt) work)) ->
    ci_p   |-> primR Tint 1$m (Vint 0) **
    mcnt_p |-> primR Tint 1$m (Vint mcnt) **
    zero_p |-> primR Tint 1$m (Vint 0) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
    this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
    int_arrR 1 dom_p dom0 **
    int_arrR 1 work_p work **
    (Forall dom_end : list Z,
       [| Z.of_nat (length dom_end) = N + 1 /\
          List.Forall (eq 0) dom_end |] -*
       ci_p   |-> primR Tint 1$m (Vint mcnt) -*
       mcnt_p |-> primR Tint 1$m (Vint mcnt) -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) -*
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) -*
       int_arrR 1 dom_p dom_end -*
       int_arrR 1 work_p work -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
             (Ebinop Blt (Ecast Cl2r (Evar "ci"%pstring Tint)) (Ecast Cl2r (Evar "m_cnt"%pstring Tint)) Tbool)
             (Sseq [Sdecl [Dvar "cv"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "work_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "ci"%pstring Tint)) Tint)))];
                    Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "dom_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "cv"%pstring Tint)) Tint) (Ecast Cl2r (Evar "zero"%pstring Tint)) Tint);
                    Sexpr (Eassign (Evar "ci"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "ci"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlci Hlmc Hl0 HN_b Hmc_b Hld0 Hib_d0 Hz0_d0 Hlw Hib_w Hwk_v Hnz0.
    assert (Hib_mc : int_bound mcnt) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_cl := Qp) end.
    iIntros "(Hci & Hmcnt & Hzero & Hst & Hpdm & Hpwk & Hldm & Hlwk & Hnext)".
    set (I_cl := fun (rem_c : nat) =>
      (Exists (dom : list Z) (ci : Z),
         [| ci = mcnt - Z.of_nat rem_c /\
            0 <= ci <= mcnt /\
            Z.of_nat (length dom) = N + 1 /\
            z_nth dom 0 0 = 0 /\
            (forall v : Z, 1 <= v <= N -> z_nth dom v 0 <> 0 ->
               In v (drop (Z.to_nat ci) (take (Z.to_nat mcnt) work))) |] **
         ci_p   |-> primR Tint 1$m (Vint ci) **
         mcnt_p |-> primR Tint 1$m (Vint mcnt) **
         zero_p |-> primR Tint 1$m (Vint 0) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
         this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
         int_arrR 1 dom_p dom **
         int_arrR 1 work_p work **
         PostQ_cl)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cl (Z.to_nat mcnt)
              with "[Hci Hmcnt Hzero Hst Hpdm Hpwk Hldm Hlwk Hnext]").
    - unfold I_cl, PostQ_cl.
      iDestruct 1 as (dom ci (Hci_eq & _ & Hld & Hz0 & Hrem))
        "(Hci & Hmcnt & Hzero & Hst & Hpdm & Hpwk & Hldm & Hlwk & Hnext)".
      replace ci with mcnt in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "ci"%pstring "m_cnt"%pstring ci_p mcnt_p 1 1 mcnt mcnt false)
        with "Hci Hmcnt";
        [exact Hlci | exact Hlmc | exact Hib_mc | exact Hib_mc | solve_cmp |].
      iIntros (ft Hft) "[Hci Hmcnt]". iSplitR; [done|].
      assert (Hall0 : List.Forall (eq 0) dom).
      { apply List.Forall_forall; intros x Hx.
        apply In_iff_lookup in Hx as [i Hi].
        pose proof (lookup_lt_Some _ _ _ Hi) as Hi_lt.
        pose proof (z_nth_lookup dom (Z.of_nat i) 0 x ltac:(lia) ltac:(rewrite Nat2Z.id; exact Hi)) as Hzi.
        destruct (Z.eq_dec (Z.of_nat i) 0) as [Hi0 | Hi_pos]; [congruence|].
        destruct (Z.eq_dec x 0) as [-> | Hnz]; [reflexivity|].
        exfalso; pose proof (Hrem (Z.of_nat i) ltac:(lia) ltac:(congruence)) as Hbad.
        rewrite drop_ge in Hbad; [inversion Hbad | rewrite length_take; lia]. }
      iApply ("Hnext" $! dom (conj Hld Hall0) with "Hci Hmcnt Hzero Hst Hpdm Hpwk Hldm Hlwk").
    - intros rem_c'. unfold I_cl.
      iDestruct 1 as (dom ci (Hci_eq & Hci_b & Hld & Hz0 & Hrem))
        "(Hci & Hmcnt & Hzero & Hst & Hpdm & Hpwk & Hldm & Hlwk & Hnext)".
      assert (Hci_lt  : 0 <= ci < mcnt)      by lia.
      assert (Hib_ci  : int_bound ci)        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_ci1 : int_bound (ci + 1))  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      set (cv := z_nth work ci 0).
      assert (Hlk_cv : work !! Z.to_nat ci = Some cv) by (apply lookup_lt_z_nth; lia).
      assert (Hcv_in : In cv (take (Z.to_nat mcnt) work))
        by (apply (lookup_some_In _ (Z.to_nat ci)); rewrite lookup_take_lt; [exact Hlk_cv | lia]).
      assert (Hcv_b : 1 <= cv <= N)
        by (rewrite List.Forall_forall in Hwk_v; exact (Hwk_v cv Hcv_in)).
      destruct (lookup_lt_is_Some_2 dom (Z.to_nat cv) ltac:(lia)) as [old_dc Hlk_dc].
      iStep (wp_cmp_locals inc_tu _ Blt "ci"%pstring "m_cnt"%pstring ci_p mcnt_p 1 1 ci mcnt true)
        with "Hci Hmcnt";
        [exact Hlci | exact Hlmc | exact Hib_ci | exact Hib_mc | solve_cmp |].
      iIntros (ft Hft) "[Hci Hmcnt]". iExists true. iSplitR; [done|].
      iStep (wp_decl_int_arr_inc inc_tu _ "cv"%pstring inc_cls "work_buf"%pstring "ci"%pstring false)
        with "Hpwk Hlwk Hci Hst";
        [discriminate | exact Hth | exact Hlci | lia | exact Hlk_cv |];
        iIntros (cv_p) "Hpwk Hlwk Hci Hst Hcv".
      assert (Hl0_1  : _local (Rbind "cv"%pstring cv_p ρ) "zero"%pstring = zero_p)
        by (apply local_Rbind_ne; [discriminate | exact Hl0]).
      assert (Hlci_1 : _local (Rbind "cv"%pstring cv_p ρ) "ci"%pstring = ci_p)
        by (apply local_Rbind_ne; [discriminate | exact Hlci]).
      iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpdm Hldm Hst Hcv Hzero";
        [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity | exact Hl0_1 | lia | exact Hlk_dc |];
        iIntros "Hpdm Hldm Hst Hcv Hzero".
      iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd) with "Hci";
        [exact cadical_inc_tu_cpp17 | exact Hlci_1 | exact Hib_ci | exact int_bound_1 | exact Hib_ci1 | reflexivity |];
        iIntros "Hci".
      iApply wp_block_nil.
      iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
      iApply Kloop_elim_normal. iNext.
      set (dom' := <[Z.to_nat cv := 0]> dom).
      unfold I_cl; iExists dom', (ci + 1); iFrame; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia)
               (conj (ltac:(unfold dom'; rewrite length_insert; exact Hld))
               (conj (ltac:(unfold dom'; rewrite z_nth_insert_ne; [exact Hz0 | lia..])) _)))).
      intros v Hv Hnz; unfold dom' in Hnz.
      destruct (Z.eq_dec v cv) as [-> | Hne]; [rewrite z_nth_insert_eq in Hnz; lia|].
      rewrite z_nth_insert_ne in Hnz; [|lia..].
      pose proof (Hrem v Hv Hnz) as Hin_ci.
      assert (Hdrop_S : drop (Z.to_nat ci) (take (Z.to_nat mcnt) work) =
                        cv :: drop (Z.to_nat (ci + 1)) (take (Z.to_nat mcnt) work)).
      { replace (Z.to_nat (ci + 1)) with (S (Z.to_nat ci)) by lia.
        apply drop_S; rewrite lookup_take_lt; [exact Hlk_cv | lia]. }
      rewrite Hdrop_S in Hin_ci; destruct Hin_ci as [Heq | Htl]; [congruence | exact Htl].
    - unfold I_cl, PostQ_cl; iExists dom0, 0; iFrame; iPureIntro.
      exact (conj ltac:(lia) (conj ltac:(lia) (conj Hld0 (conj Hz0_d0 Hnz0)))).
  Qed.

  (** Helper 5: `while (r < cur_len)` compacting `learnt_buf` by replacing the `blevel`-block with `neg_uip`: *)
  Local Lemma wp_shrink_compact_loop (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp learnt_p r_p clen_p blvl_p nuip_p w_p pl_p : ptr)
      (F : SatModel.cnf) (nc len cur_len blevel bcnt neg_uip : Z)
      (c : CoreData) (lb0 lb : list Z) :
    _this ρ = this ->
    _local ρ "r"%pstring       = r_p ->
    _local ρ "cur_len"%pstring = clen_p ->
    _local ρ "blevel"%pstring  = blvl_p ->
    _local ρ "neg_uip"%pstring = nuip_p ->
    _local ρ "w"%pstring       = w_p ->
    _local ρ "placed"%pstring  = pl_p ->
    CoreWF nc c ->
    len <= c.(kc_max_var) + 1 ->
    1 <= blevel < c.(kc_level) ->
    int_bound blevel ->
    2 <= bcnt ->
    bcnt = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                         (drop 1 (take (Z.to_nat cur_len) lb)))) ->
    CdclModel.valid_lit_n c.(kc_max_var) neg_uip ->
    elim_of_core c (SatModel.lit_var neg_uip) = false ->
    assign_of_core c neg_uip = -1 ->
    vlevel_of_core c (SatModel.lit_var neg_uip) = blevel ->
    vlevel_of_core c (SatModel.lit_var (z_nth lb0 0 0)) = c.(kc_level) ->
    ShrinkLearntInv F c lb0 len cur_len lb ->
    SatModel.entails F (neg_uip :: shrink_other_lits c blevel cur_len lb) ->
    denoteModule inc_tu **
    r_p    |-> primR Tint 1$m (Vint 1) **
    clen_p |-> primR Tint 1$m (Vint cur_len) **
    blvl_p |-> primR Tint 1$m (Vint blevel) **
    nuip_p |-> primR Tint 1$m (Vint neg_uip) **
    w_p    |-> primR Tint 1$m (Vint 1) **
    pl_p   |-> primR Tbool 1$m (Vbool false) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp |-> structR kernel_cls 1$m **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 learnt_p lb **
    kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
    int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
    (Forall (lb_end : list Z) (w_end : Z),
       [| 2 <= w_end < cur_len /\
          ShrinkLearntInv F c lb0 len w_end lb_end |] -*
       r_p    |-> primR Tint 1$m (Vint cur_len) -*
       clen_p |-> primR Tint 1$m (Vint cur_len) -*
       blvl_p |-> primR Tint 1$m (Vint blevel) -*
       nuip_p |-> primR Tint 1$m (Vint neg_uip) -*
       w_p    |-> primR Tint 1$m (Vint w_end) -*
       pl_p   |-> primR Tbool 1$m (Vbool true) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp |-> structR kernel_cls 1$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p lb_end -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) -*
       int_arrR 1 c.(p_vlevel) c.(l_vlevel) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
             (Ebinop Blt (Ecast Cl2r (Evar "r"%pstring Tint)) (Ecast Cl2r (Evar "cur_len"%pstring Tint)) Tbool)
             (Sseq [Sdecl [Dvar "rlit"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "learnt_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "r"%pstring Tint)) Tint)))];
                    Sdecl [Dvar "rv"%pstring Tint (Some (Emember_call true (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) k_expr [Ecast Cl2r (Evar "rlit"%pstring Tint)]))];
                    Sdecl [Dvar "rlvl"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "var_level") false (Tptr Tint))) (Ecast Cl2r (Evar "rv"%pstring Tint)) Tint)))];
                    Sif None None (Ebinop Beq (Ecast Cl2r (Evar "rlvl"%pstring Tint)) (Ecast Cl2r (Evar "blevel"%pstring Tint)) Tbool)
                      (Sseq [Sif None None (Eunop Unot (Ecast Cl2r (Evar "placed"%pstring Tbool)) Tbool)
                               (Sseq [Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "learnt_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "w"%pstring Tint)) Tint) (Ecast Cl2r (Evar "neg_uip"%pstring Tint)) Tint);
                                      Sexpr (Eassign (Evar "w"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "w"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                                      Sexpr (Eassign (Evar "placed"%pstring Tbool) (Ebool true) Tbool)])
                               (Sseq [])])
                      (Sseq [Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true k_expr (field_name.Id "learnt_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "w"%pstring Tint)) Tint) (Ecast Cl2r (Evar "rlit"%pstring Tint)) Tint);
                             Sexpr (Eassign (Evar "w"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "w"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]);
                    Sexpr (Eassign (Evar "r"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "r"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlr Hlcl Hlbl Hlnu Hlw Hlp Hcwf Hlen_b Hbl_rng Hbl_ib Hbc_ge2 Hbc_eq
           Hv_nuip Hel_nuip Ha_nuip Hlvl_nuip Hlvl_0 Hsinv Hent_uip.
    set (N := c.(kc_max_var)) in *.
    destruct Hsinv as (Hcl_b & Hllb0 & Hib_lb0 & Hz0_lb & Hnd_lb & _ & Hlits_ok & Hlvls_eq).
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlvl_len; fold N in Hlvl_len.
    assert (Hcl_ib   : int_bound cur_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_nuip : int_bound neg_uip) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_cp := Qp) end.
    iIntros "(#Hmod & Hr & Hclen & Hblvl & Hnuip & Hw & Hpl_b & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
    set (seen_blk := fun r : Z =>
      List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                  (drop 1 (take (Z.to_nat r) lb))).
    set (seen_oth := fun r : Z =>
      List.filter (fun l => negb (Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel))
                  (drop 1 (take (Z.to_nat r) lb))).
    set (I_cp := fun (rem_r : nat) =>
      (Exists (lb_r : list Z) (r w : Z) (pl : bool),
         [| r = cur_len - Z.of_nat rem_r /\
            1 <= w <= r /\ r <= cur_len /\
            Z.of_nat (length lb_r) = N + 2 /\
            List.Forall int_bound lb_r /\
            z_nth lb_r 0 0 = z_nth lb 0 0 /\
            (forall k : Z, r <= k < cur_len -> lb_r !! Z.to_nat k = lb !! Z.to_nat k) /\
            pl = negb (Nat.eqb (length (seen_blk r)) 0) /\
            w = 1 + Z.of_nat (length (seen_oth r)) + (if pl then 1 else 0) /\
            (forall l : Z, In l (drop 1 (take (Z.to_nat w) lb_r)) <->
               ((pl = true /\ l = neg_uip) \/ In l (seen_oth r))) /\
            NoDup (List.map SatModel.lit_var (take (Z.to_nat w) lb_r)) |] **
         denoteModule inc_tu **
         r_p    |-> primR Tint 1$m (Vint r) **
         clen_p |-> primR Tint 1$m (Vint cur_len) **
         blvl_p |-> primR Tint 1$m (Vint blevel) **
         nuip_p |-> primR Tint 1$m (Vint neg_uip) **
         w_p    |-> primR Tint 1$m (Vint w) **
         pl_p   |-> primR Tbool 1$m (Vbool pl) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp |-> structR kernel_cls 1$m **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 learnt_p lb_r **
         kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
         int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
         PostQ_cp)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cp (Z.to_nat (cur_len - 1))
              with "[Hr Hclen Hblvl Hnuip Hw Hpl_b Hst Hk Hkst Hplb Hllb Hpl Hvlevel Hnext]").
    - unfold I_cp, PostQ_cp.
      iDestruct 1 as (lb_r r w pl (Hr_eq & Hwr & _ & Hllb_r & Hib_r & Hz0_r & _ & Hpl_eq & Hw_eq & Hmem_w & Hnd_w))
        "(#Hm_cp & Hr & Hclen & Hblvl & Hnuip & Hw & Hpl_b & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
      replace r with cur_len in * by lia.
      pose proof (filter_negb_length_sum
                    (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                    (drop 1 (take (Z.to_nat cur_len) lb))) as Hpart_len.
      fold (seen_blk cur_len) (seen_oth cur_len) in Hpart_len.
      assert (Hlen_d1 : length (drop 1 (take (Z.to_nat cur_len) lb)) = Z.to_nat (cur_len - 1))
        by (rewrite length_drop length_take; lia).
      assert (Hpl_t : pl = true).
      { rewrite Hpl_eq; unfold seen_blk; assert (Hnz : (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel) (drop 1 (take (Z.to_nat cur_len) lb))) <> 0)%nat) by lia.
        destruct (Nat.eqb_spec (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel) (drop 1 (take (Z.to_nat cur_len) lb)))) 0); [lia | reflexivity]. }
      clear Hpl_eq; subst pl.
      assert (Hsum_z : bcnt + Z.of_nat (length (seen_oth cur_len)) = cur_len - 1).
      { rewrite Hbc_eq -Nat2Z.inj_add; unfold seen_oth; cbn beta in Hpart_len.
        unfold seen_blk, seen_oth in Hpart_len; rewrite Hpart_len Hlen_d1 Z2Nat.id; lia. }
      assert (Hw_bnd : 2 <= w < cur_len).
      { assert (Hk_ge0 : 0 <= Z.of_nat (length (seen_oth cur_len))) by apply Nat2Z.is_nonneg.
        assert (Hk_eq  : Z.of_nat (length (seen_oth cur_len)) = cur_len - 1 - bcnt)
          by (exact (proj1 (Z.add_move_l bcnt _ (cur_len - 1)) Hsum_z)).
        rewrite Hk_eq in Hk_ge0; rewrite Hw_eq Hk_eq; lia. }
      iStep (wp_cmp_locals inc_tu _ Blt "r"%pstring "cur_len"%pstring r_p clen_p 1 1 cur_len cur_len false)
        with "Hr Hclen";
        [exact Hlr | exact Hlcl | exact Hcl_ib | exact Hcl_ib | solve_cmp |].
      iIntros (ft Hft) "[Hr Hclen]". iSplitR; [done|].
      assert (Hsinv_w : ShrinkLearntInv F c lb0 len w lb_r).
      { refine (conj ltac:(lia) (conj Hllb_r (conj Hib_r (conj (eq_trans Hz0_r Hz0_lb)
                 (conj Hnd_w (conj _ (conj _ _))))))).
        - intros V HV; pose proof (Hent_uip V HV) as Hsat_u.
          unfold SatModel.sat_clause in Hsat_u |- *;
            apply List.Exists_exists in Hsat_u as [x [Hx Hev_x]];
            apply List.Exists_exists; exists x; split; [|exact Hev_x].
          rewrite (take_pos_cons_drop1 lb_r w ltac:(lia)) Hz0_r.
          destruct Hx as [-> | [-> | Hx_oth]].
          + right; apply Hmem_w; left; exact (conj eq_refl eq_refl).
          + left; reflexivity.
          + right; apply Hmem_w; right; exact Hx_oth.
        - intros idx Hidx.
          assert (Hlk_idx : lb_r !! Z.to_nat idx = Some (z_nth lb_r idx 0)) by (apply lookup_lt_z_nth; lia).
          pose proof (lookup_in_drop1_take lb_r w idx _ Hidx Hlk_idx) as Hin_idx.
          apply Hmem_w in Hin_idx as [[_ ->] | Hin_oth].
          + exact (conj Hv_nuip (conj Hel_nuip (conj Ha_nuip ltac:(lia)))).
          + unfold seen_oth in Hin_oth; apply filter_In in Hin_oth as [Hin_d1 _].
            destruct (drop1_take_in_lookup lb cur_len _ ltac:(lia) Hin_d1) as [k [Hk Hlk_k]].
            pose proof (z_nth_lookup lb k 0 _ ltac:(lia) Hlk_k) as Hz_k.
            rewrite -Hz_k; exact (Hlits_ok k Hk).
        - intros d; rewrite -Hlvls_eq; split; intros Hd.
          + apply in_map_iff in Hd as [l [<- Hl_in]].
            apply Hmem_w in Hl_in as [[_ ->] | Hl_oth].
            * rewrite Hlvl_nuip.
              destruct (seen_blk cur_len) as [|b bs] eqn:Hsb; [unfold seen_blk in Hsb; rewrite Hsb /= in Hbc_eq; lia|].
              assert (Hb_in : In b (seen_blk cur_len)) by (rewrite Hsb; left; reflexivity).
              unfold seen_blk in Hb_in; apply filter_In in Hb_in as [Hb_d1 Hb_eq]; apply Z.eqb_eq in Hb_eq.
              rewrite -Hb_eq; exact (in_map (fun l => vlevel_of_core c (SatModel.lit_var l)) _ b Hb_d1).
            * unfold seen_oth in Hl_oth; apply filter_In in Hl_oth as [Hl_d1 _];
              exact (in_map (fun l => vlevel_of_core c (SatModel.lit_var l)) _ l Hl_d1).
          + apply in_map_iff in Hd as [l [<- Hl_d1]].
            destruct (Z.eqb_spec (vlevel_of_core c (SatModel.lit_var l)) blevel) as [Heq_b | Hne_b].
            * rewrite Heq_b -Hlvl_nuip;
              apply (in_map (fun x => vlevel_of_core c (SatModel.lit_var x))), Hmem_w; left; exact (conj eq_refl eq_refl).
            * apply (in_map (fun x => vlevel_of_core c (SatModel.lit_var x))), Hmem_w; right; unfold seen_oth; apply filter_In; split;
                [exact Hl_d1 | rewrite negb_true_iff; apply Z.eqb_neq; exact Hne_b]. }
      iApply ("Hnext" $! lb_r w (conj Hw_bnd Hsinv_w) with "Hr Hclen Hblvl Hnuip Hw Hpl_b Hst Hk Hkst Hplb Hllb Hpl Hvlevel").
    - intros rem_r'. unfold I_cp.
      iDestruct 1 as (lb_r r w pl (Hr_eq & Hwr & Hr_le & Hllb_r & Hib_r & Hz0_r & Hsuf_r & Hpl_eq & Hw_eq & Hmem_w & Hnd_w))
        "(#Hm_cp & Hr & Hclen & Hblvl & Hnuip & Hw & Hpl_b & Hst & Hk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hnext)".
      assert (Hr_lt  : 1 <= r < cur_len)   by lia.
      assert (Hib_rv : int_bound r)        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_r1 : int_bound (r + 1))  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_wv : int_bound w)        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hib_w1 : int_bound (w + 1))  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      destruct (Hlits_ok r Hr_lt) as [Hv_rlit [_ [Ha_rlit _]]].
      set (rlit := z_nth lb r 0) in *.
      set (rv   := SatModel.lit_var rlit) in *.
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_rlit) as Hrv_b; fold rv N in Hrv_b.
      assert (Hib_rlit : int_bound rlit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hlk_lb_r0 : lb !! Z.to_nat r = Some rlit) by (apply lookup_lt_z_nth; lia).
      assert (Hlk_lbr_r : lb_r !! Z.to_nat r = Some rlit) by (rewrite (Hsuf_r r ltac:(lia)); exact Hlk_lb_r0).
      destruct (lookup_lt_is_Some_2 lb_r (Z.to_nat w) ltac:(lia)) as [old_lw Hlk_lw].
      set (rlvl := z_nth c.(l_vlevel) rv 0).
      assert (Hrlvl_eq : rlvl = vlevel_of_core c rv).
      { unfold vlevel_of_core, rlvl; replace ((1 <=? rv) && (rv <=? kc_max_var c)) with true by lia; reflexivity. }
      assert (Hlk_rlvl : c.(l_vlevel) !! Z.to_nat rv = Some rlvl) by (apply lookup_lt_z_nth; lia).
      assert (Hib_rlvl : int_bound rlvl)
        by (pose proof (Forall_z_nth _ c.(l_vlevel) rv 0 (cwf_ib_vlevel _ _ Hcwf) ltac:(lia)); unfold rlvl, int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hsb_snoc : seen_blk (r + 1) = seen_blk r ++ (if Z.eqb (vlevel_of_core c rv) blevel then [rlit] else []))
        by (unfold seen_blk; rewrite (drop1_take_snoc lb r rlit (proj1 Hr_lt) Hlk_lb_r0) filter_app /=; fold rv; destruct (vlevel_of_core c rv =? blevel); reflexivity).
      assert (Hso_snoc : seen_oth (r + 1) = seen_oth r ++ (if Z.eqb (vlevel_of_core c rv) blevel then [] else [rlit]))
        by (unfold seen_oth; rewrite (drop1_take_snoc lb r rlit (proj1 Hr_lt) Hlk_lb_r0) filter_app /=; fold rv; destruct (vlevel_of_core c rv =? blevel); reflexivity).
      iStep (wp_cmp_locals inc_tu _ Blt "r"%pstring "cur_len"%pstring r_p clen_p 1 1 r cur_len true)
        with "Hr Hclen";
        [exact Hlr | exact Hlcl | exact Hib_rv | exact Hcl_ib | solve_cmp |].
      iIntros (ft Hft) "[Hr Hclen]". iExists true. iSplitR; [done|].
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplb Hllb Hr";
        [discriminate | exact Hth | exact Hlr | lia | exact Hlk_lbr_r |];
        iIntros (rlit_p) "Hk Hst Hkst Hplb Hllb Hr Hrlit".
      iStep wp_decl_k_abs_lit with "Hm_cp Hk Hst Hkst Hrlit";
        [discriminate | exact Hth | reflexivity |
         unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
        iIntros (rv_p) "Hk Hst Hkst Hrlit Hrv".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpl Hvlevel Hrv";
        [discriminate | exact Hth | reflexivity | lia | exact Hlk_rlvl |];
        iIntros (rlvl_p) "Hk Hst Hkst Hpl Hvlevel Hrv Hrlvl".
      set (ρ_c := Rbind "rlvl"%pstring rlvl_p (Rbind "rv"%pstring rv_p (Rbind "rlit"%pstring rlit_p ρ))).
      assert (Hlr_3  : _local ρ_c "r"%pstring       = r_p)    by (unfold ρ_c; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlr).
      assert (Hlbl_3 : _local ρ_c "blevel"%pstring  = blvl_p) by (unfold ρ_c; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlbl).
      assert (Hlnu_3 : _local ρ_c "neg_uip"%pstring = nuip_p) by (unfold ρ_c; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlnu).
      assert (Hlw_3  : _local ρ_c "w"%pstring       = w_p)    by (unfold ρ_c; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlw).
      assert (Hlp_3  : _local ρ_c "placed"%pstring  = pl_p)   by (unfold ρ_c; repeat (apply local_Rbind_ne; [discriminate|]); exact Hlp).
      assert (Hlrl_3 : _local ρ_c "rlit"%pstring    = rlit_p) by (unfold ρ_c; do 2 (apply local_Rbind_ne; [discriminate|]); reflexivity).
      iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (rlvl = blevel))
                (rlvl_p |-> primR Tint 1$m (Vint rlvl) ** blvl_p |-> primR Tint 1$m (Vint blevel)))
        with "Hrlvl Hblvl";
        [intros ?; apply wp_cmp_locals; [reflexivity | exact Hlbl_3 | exact Hib_rlvl | exact Hbl_ib | solve_cmp] |].
      iSplit.
      + (* `rlvl == blevel` *)
        iIntros (Heq_bl) "[Hrlvl Hblvl]". apply bool_decide_eq_true in Heq_bl.
        assert (Hrv_bl : vlevel_of_core c rv = blevel) by congruence.
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (negb pl)
                  (pl_p |-> primR Tbool 1$m (Vbool pl)))
          with "Hpl_b";
          [intros ?; apply wp_cmp_not_local_bool; exact Hlp_3 |].
        iSplit.
        * (* `!placed` (`pl = false`): write `neg_uip` at `w`, `w = w + 1`, `placed = true` *)
          iIntros (Hpl_f0) "Hpl_b". destruct pl; [discriminate|].
          iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Hllb Hw Hnuip";
            [exact Hth | exact Hlw_3 | exact Hlnu_3 | lia | exact Hlk_lw |];
            iIntros "Hk Hst Hkst Hplb Hllb Hw Hnuip".
          iStep (wp_stmt_op_local_const inc_tu _ "w"%pstring Badd) with "Hw";
            [exact cadical_inc_tu_cpp17 | exact Hlw_3 | exact Hib_wv | exact int_bound_1 | exact Hib_w1 | reflexivity |];
            iIntros "Hw".
          iStep (wp_stmt_set_local_bool inc_tu _ "placed"%pstring) with "Hpl_b";
            [exact cadical_inc_tu_cpp17 | exact Hlp_3 |]; iIntros "Hpl_b".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Badd) with "Hr";
            [exact cadical_inc_tu_cpp17 | exact Hlr_3 | exact Hib_rv | exact int_bound_1 | exact Hib_r1 | reflexivity |];
            iIntros "Hr".
          iApply wp_block_nil.
          iApply (Kdel_int_elim rlvl_p rlvl); [exact Logic.I | iFrame "Hrlvl"].
          iApply (Kdel_int_elim rv_p rv);     [exact Logic.I | iFrame "Hrv"].
          iApply (Kdel_int_elim rlit_p rlit); [exact Logic.I | iFrame "Hrlit"].
          iApply Kloop_elim_normal. iNext.
          set (lb_n := <[Z.to_nat w := neg_uip]> lb_r).
          assert (Htake_n : take (Z.to_nat (w + 1)) lb_n = take (Z.to_nat w) lb_r ++ [neg_uip]).
          { unfold lb_n; replace (Z.to_nat (w + 1)) with (S (Z.to_nat w)) by lia.
            rewrite (take_S_lookup_Z _ (Z.to_nat w) neg_uip) ?take_insert_ge_Z;
              [reflexivity | lia | apply list_lookup_insert_eq; lia]. }
          assert (Hd1_n : drop 1 (take (Z.to_nat (w + 1)) lb_n) = drop 1 (take (Z.to_nat w) lb_r) ++ [neg_uip]).
          { unfold lb_n; rewrite (drop1_take_snoc _ w neg_uip ltac:(lia)) ?take_insert_ge_Z;
              [reflexivity | lia | apply list_lookup_insert_eq; lia]. }
          unfold I_cp; iExists lb_n, (r + 1), (w + 1), true; iFrame "∗ #"; iPureIntro.
          rewrite Hsb_snoc Hso_snoc.
          replace (vlevel_of_core c rv =? blevel) with true by (symmetry; apply Z.eqb_eq; exact Hrv_bl).
          rewrite app_nil_r length_app /=.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                   (conj (ltac:(unfold lb_n; rewrite length_insert; exact Hllb_r))
                   (conj (Forall_insert_Z _ _ _ _ Hib_r Hib_nuip)
                   (conj (ltac:(unfold lb_n; rewrite z_nth_insert_ne; [exact Hz0_r | lia..]))
                   (conj (fun k Hk => ltac:(unfold lb_n; rewrite list_lookup_insert_ne; [exact (Hsuf_r k ltac:(lia)) | lia]))
                   (conj (ltac:(rewrite Nat.add_1_r /=; reflexivity))
                   (conj ltac:(lia) (conj _ _)))))))))).
          -- intros l; rewrite Hd1_n; split.
             ++ intros Hl; apply in_app_or in Hl as [Hl0 | [<- | []]];
                  [apply Hmem_w in Hl0 as [[Hbad _] | Hso]; [discriminate | right; exact Hso] |
                   left; exact (conj eq_refl eq_refl)].
             ++ intros [[_ ->] | Hso]; apply in_or_app;
                  [right; left; reflexivity | left; apply Hmem_w; right; exact Hso].
          -- rewrite Htake_n List.map_app /=.
             apply stdlib_NoDup_snoc; [exact Hnd_w | intros Hv1].
             apply in_map_iff in Hv1 as [x [Heq_v Hx_in]].
             rewrite (take_pos_cons_drop1 lb_r w ltac:(lia)) Hz0_r Hz0_lb in Hx_in.
             destruct Hx_in as [<- | Hx_tl].
             ++ pose proof Hlvl_0 as H0l; rewrite Heq_v Hlvl_nuip in H0l; lia.
             ++ apply Hmem_w in Hx_tl as [[Hbad _] | Hx_so]; [discriminate|].
                unfold seen_oth in Hx_so; apply filter_In in Hx_so as [_ Hnb];
                  rewrite negb_true_iff in Hnb; apply Z.eqb_neq in Hnb; rewrite Heq_v Hlvl_nuip in Hnb; exact (Hnb eq_refl).
        * (* `placed == true`: skip duplicate `blevel` literal *)
          iIntros (Hpl_t0) "Hpl_b". destruct pl; [|discriminate].
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Badd) with "Hr";
            [exact cadical_inc_tu_cpp17 | exact Hlr_3 | exact Hib_rv | exact int_bound_1 | exact Hib_r1 | reflexivity |];
            iIntros "Hr".
          iApply wp_block_nil.
          iApply (Kdel_int_elim rlvl_p rlvl); [exact Logic.I | iFrame "Hrlvl"].
          iApply (Kdel_int_elim rv_p rv);     [exact Logic.I | iFrame "Hrv"].
          iApply (Kdel_int_elim rlit_p rlit); [exact Logic.I | iFrame "Hrlit"].
          iApply Kloop_elim_normal. iNext.
          unfold I_cp; iExists lb_r, (r + 1), w, true; iFrame "∗ #"; iPureIntro.
          rewrite Hsb_snoc Hso_snoc.
          replace (vlevel_of_core c rv =? blevel) with true by (symmetry; apply Z.eqb_eq; exact Hrv_bl).
          rewrite app_nil_r length_app /= Nat.add_1_r /=.
          exact (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllb_r (conj Hib_r
                   (conj Hz0_r (conj (fun k Hk => Hsuf_r k ltac:(lia)) (conj eq_refl
                   (conj Hw_eq (conj Hmem_w Hnd_w)))))))))).
      + (* `rlvl != blevel`: copy `rlit` to `w`, `w = w + 1` *)
        iIntros (Hne_bl) "[Hrlvl Hblvl]". apply bool_decide_eq_false in Hne_bl.
        assert (Hrv_nbl : vlevel_of_core c rv <> blevel) by congruence.
        iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Hllb Hw Hrlit";
          [exact Hth | exact Hlw_3 | exact Hlrl_3 | lia | exact Hlk_lw |];
          iIntros "Hk Hst Hkst Hplb Hllb Hw Hrlit".
        iStep (wp_stmt_op_local_const inc_tu _ "w"%pstring Badd) with "Hw";
          [exact cadical_inc_tu_cpp17 | exact Hlw_3 | exact Hib_wv | exact int_bound_1 | exact Hib_w1 | reflexivity |];
          iIntros "Hw".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Badd) with "Hr";
          [exact cadical_inc_tu_cpp17 | exact Hlr_3 | exact Hib_rv | exact int_bound_1 | exact Hib_r1 | reflexivity |];
          iIntros "Hr".
        iApply wp_block_nil.
        iApply (Kdel_int_elim rlvl_p rlvl); [exact Logic.I | iFrame "Hrlvl"].
        iApply (Kdel_int_elim rv_p rv);     [exact Logic.I | iFrame "Hrv"].
        iApply (Kdel_int_elim rlit_p rlit); [exact Logic.I | iFrame "Hrlit"].
        iApply Kloop_elim_normal. iNext.
        set (lb_n := <[Z.to_nat w := rlit]> lb_r).
        assert (Htake_n : take (Z.to_nat (w + 1)) lb_n = take (Z.to_nat w) lb_r ++ [rlit]).
        { unfold lb_n; replace (Z.to_nat (w + 1)) with (S (Z.to_nat w)) by lia.
          rewrite (take_S_lookup_Z _ (Z.to_nat w) rlit) ?take_insert_ge_Z;
            [reflexivity | lia | apply list_lookup_insert_eq; lia]. }
        assert (Hd1_n : drop 1 (take (Z.to_nat (w + 1)) lb_n) = drop 1 (take (Z.to_nat w) lb_r) ++ [rlit]).
        { unfold lb_n; rewrite (drop1_take_snoc _ w rlit ltac:(lia)) ?take_insert_ge_Z;
            [reflexivity | lia | apply list_lookup_insert_eq; lia]. }
        unfold I_cp; iExists lb_n, (r + 1), (w + 1), pl; iFrame "∗ #"; iPureIntro.
        rewrite Hsb_snoc Hso_snoc.
        replace (vlevel_of_core c rv =? blevel) with false by (symmetry; apply Z.eqb_neq; exact Hrv_nbl).
        rewrite app_nil_r length_app /=.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                 (conj (ltac:(unfold lb_n; rewrite length_insert; exact Hllb_r))
                 (conj (Forall_insert_Z _ _ _ _ Hib_r Hib_rlit)
                 (conj (ltac:(unfold lb_n; rewrite z_nth_insert_ne; [exact Hz0_r | lia..]))
                 (conj (fun k Hk => ltac:(unfold lb_n; rewrite list_lookup_insert_ne; [exact (Hsuf_r k ltac:(lia)) | lia]))
                 (conj Hpl_eq (conj ltac:(destruct pl; lia) (conj _ _)))))))))).
        * intros l; rewrite Hd1_n; split.
          -- intros Hl; apply in_app_or in Hl as [Hl0 | [<- | []]];
               [apply Hmem_w in Hl0 as [Hu | Hso]; [left; exact Hu | right; apply in_or_app; left; exact Hso] |
                right; apply in_or_app; right; left; reflexivity].
          -- intros [Hu | Hso].
             ++ apply in_or_app; left; apply Hmem_w; left; exact Hu.
             ++ apply in_app_or in Hso as [Hso0 | [<- | []]]; apply in_or_app;
                  [left; apply Hmem_w; right; exact Hso0 | right; left; reflexivity].
        * rewrite Htake_n List.map_app /=.
          apply stdlib_NoDup_snoc; [exact Hnd_w | intros Hv1]; fold rv in Hv1.
          apply in_map_iff in Hv1 as [x [Heq_v Hx_in]].
          rewrite (take_pos_cons_drop1 lb_r w ltac:(lia)) Hz0_r in Hx_in.
          destruct Hx_in as [<- | Hx_tl].
          -- assert (Hlk0_m : (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) !! 0%nat = Some rv)
               by (rewrite list_lookup_fmap lookup_take_lt; [rewrite (lookup_lt_z_nth lb 0 0 ltac:(lia)) /=; f_equal; exact Heq_v | lia]).
             assert (Hlkr_m : (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) !! Z.to_nat r = Some rv)
               by (rewrite list_lookup_fmap lookup_take_lt; [rewrite Hlk_lb_r0; reflexivity | lia]).
             pose proof (stdlib_NoDup_lookup _ _ _ rv Hnd_lb Hlk0_m Hlkr_m); lia.
          -- apply Hmem_w in Hx_tl as [[_ ->] | Hx_so].
             ++ rewrite Heq_v in Hlvl_nuip; exact (Hrv_nbl Hlvl_nuip).
             ++ unfold seen_oth in Hx_so; apply filter_In in Hx_so as [Hx_d1 _].
                destruct (drop1_take_in_lookup lb r x ltac:(lia) Hx_d1) as [k [Hk Hlk_k]].
                assert (Hlkk_m : (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) !! Z.to_nat k = Some rv)
                  by (rewrite list_lookup_fmap lookup_take_lt; [rewrite Hlk_k /=; f_equal; exact Heq_v | lia]).
                assert (Hlkr_m : (List.map SatModel.lit_var (take (Z.to_nat cur_len) lb)) !! Z.to_nat r = Some rv)
                  by (rewrite list_lookup_fmap lookup_take_lt; [rewrite Hlk_lb_r0; reflexivity | lia]).
                pose proof (stdlib_NoDup_lookup _ _ _ rv Hnd_lb Hlkk_m Hlkr_m); lia.
    - unfold I_cp, PostQ_cp; iExists lb, 1, 1, false; iFrame "∗ #"; iPureIntro.
      unfold seen_blk, seen_oth; rewrite !drop1_take_1 /=.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllb0 (conj Hib_lb0
               (conj eq_refl (conj (fun _ _ => eq_refl) (conj eq_refl (conj eq_refl
               (conj (fun l => conj (fun H => False_ind _ H) (fun H => match H with or_introl (conj Hb _) => ltac:(discriminate) | or_intror Hf => False_ind _ Hf end))
               _)))))))))).
      rewrite (take_pos_cons_drop1 lb 1 ltac:(lia)) drop1_take_1 /=.
      constructor; [intros [] | constructor].
  Qed.

  Local Lemma wp_block_return_local_int (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred)
      (px : ptr) (qx : Qp) (z : Z) :
    get_return_type ρ = Tint ->
    _local ρ x = px ->
    px |-> primR Tint qx$m (Vint z) **
    (Forall rp : ptr,
       px |-> primR Tint qx$m (Vint z) -*
       rp |-> primR Tint 1$m (Vint z) -*
       K (ReturnVal rp))
    |-- wp_block inc_tu ρ (Sreturn (Some (Ecast Cl2r (Evar x Tint))) :: ss) K.
  Proof.
    intros Hrty Hlx. iIntros "[Hx HK]".
    iApply (wp_block_return_int inc_tu ρ _ ss K z
              (px |-> primR Tint qx$m (Vint z) **
               (Forall rp : ptr, px |-> primR Tint qx$m (Vint z) -* rp |-> primR Tint 1$m (Vint z) -* K (ReturnVal rp)))
              with "[$Hx $HK]"); [exact Hrty | reflexivity |].
    intros Ke; iIntros "[[Hx HK] HKe]".
    iApply (wp_op_local_int with "[$Hx HK HKe]"); [exact Hlx|].
    iIntros "Hx".
    iApply ("HKe" with "[%] [Hx HK]"); [exact (ft_nop_id inc_tu)|].
    iIntros (rp) "Hrp"; iApply ("HK" with "Hx Hrp").
  Qed.

  (** Raw modular `IncrementalKernel::shrink_learnt_len(int len)` (`src/incremental_kernel.cpp:2359-2511`),
      framing `var_seen`, `lvl_stamp_buf`, `lit_mark_buf`, `watchR`, `occR`, `extR`, and control/query fields
      so `analyze_with_shrink` can call it directly right after 1-UIP minimization: *)
  Theorem wp_inc_shrink_learnt_len_raw
      (this kp len_p dom_p work_p learnt_p : ptr)
      (F : SatModel.cnf) (len : Z)
      (c : CoreData) (db : DbData) (lb0 dom0 work0 : list Z)
      (Q : ptr -> epred) :
    let N := c.(kc_max_var) in
    CoreWF db.(kdb_num_clauses) c ->
    DbWF N (elim_of_core c) db ->
    (forall cid : Z, 0 <= cid < db.(kdb_num_clauses) ->
       z_nth db.(l_cl_garb) cid 1 = 0 ->
       SatModel.entails F (clause_of_db db cid)) ->
    (forall l : Z, In l (level0_trail_lits c) -> SatModel.entails F [l]) ->
    (forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
       let lit  := z_nth c.(l_trail) idx 0 in
       let v    := SatModel.lit_var lit in
       0 < vlevel_of_core c v ->
       let rcid := vreason_of_core c v in
       0 <= rcid ->
       0 <= rcid < db.(kdb_num_clauses) /\
       z_nth db.(l_cl_garb) rcid 1 = 0 /\
       In lit (clause_of_db db rcid) /\
       (forall q : Z, In q (clause_of_db db rcid) -> q <> lit ->
          assign_of_core c q = -1 /\
          vtrail_of_core c (SatModel.lit_var q) < idx)) ->
    1 <= len <= N + 1 ->
    Z.of_nat (length lb0)   = N + 2 ->
    List.Forall int_bound lb0 ->
    Z.of_nat (length dom0)  = N + 1 ->
    List.Forall (eq 0) dom0 ->
    Z.of_nat (length work0) = 2 * N + 2 ->
    List.Forall int_bound work0 ->
    CdclModel.valid_lit_n N (z_nth lb0 0 0) ->
    elim_of_core c (SatModel.lit_var (z_nth lb0 0 0)) = false ->
    vlevel_of_core c (SatModel.lit_var (z_nth lb0 0 0)) = c.(kc_level) ->
    NoDup (List.map SatModel.lit_var (take (Z.to_nat len) lb0)) ->
    SatModel.entails F (take (Z.to_nat len) lb0) ->
    (forall idx : Z, 1 <= idx < len ->
       let l := z_nth lb0 idx 0 in
       CdclModel.valid_lit_n N l /\
       elim_of_core c (SatModel.lit_var l) = false /\
       assign_of_core c l = -1 /\
       vlevel_of_core c (SatModel.lit_var l) < c.(kc_level)) ->
    this |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
    this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
    int_arrR 1 dom_p dom0 **
    int_arrR 1 work_p work0 **
    kp |-> structR kernel_cls 1$m **
    coreR kp 1 c **
    dbR   kp 1 db **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 learnt_p lb0 **
    len_p |-> primR Tint 1$m (Vint len) **
    (Forall (rp : ptr) (new_len : Z) (lb' dom' work' : list Z),
       [| 1 <= new_len <= len /\
          (2 <= len -> 2 <= new_len <= len) /\
          (len = 1 -> new_len = 1) /\
          Z.of_nat (length lb')   = N + 2 /\
          List.Forall int_bound lb' /\
          Z.of_nat (length dom')  = N + 1 /\
          List.Forall (eq 0) dom' /\
          Z.of_nat (length work') = 2 * N + 2 /\
          List.Forall int_bound work' /\
          z_nth lb' 0 0 = z_nth lb0 0 0 /\
          NoDup (List.map SatModel.lit_var (take (Z.to_nat new_len) lb')) /\
          SatModel.entails F (take (Z.to_nat new_len) lb') /\
          List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c (SatModel.lit_var l) = false)
                      (take (Z.to_nat new_len) lb') /\
          (forall idx : Z, 1 <= idx < new_len ->
             let l := z_nth lb' idx 0 in
             CdclModel.valid_lit_n N l /\
             elim_of_core c (SatModel.lit_var l) = false /\
             assign_of_core c l = -1 /\
             vlevel_of_core c (SatModel.lit_var l) < c.(kc_level)) /\
          (forall d : Z,
             In d (List.map (fun l => vlevel_of_core c (SatModel.lit_var l))
                            (drop 1 (take (Z.to_nat new_len) lb'))) <->
             In d (List.map (fun l => vlevel_of_core c (SatModel.lit_var l))
                            (drop 1 (take (Z.to_nat len) lb0)))) |] -*
       this |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) -*
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) -*
       int_arrR 1 dom_p dom' -*
       int_arrR 1 work_p work' -*
       kp |-> structR kernel_cls 1$m -*
       coreR kp 1 c -*
       dbR   kp 1 db -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p lb' -*
       len_p |-> primR Tint 1$m (Vint len) -*
       rp |-> primR Tint 1$m (Vint new_len) -*
       Q rp)
    |-- wp_method inc_tu m_inc_shrink_learnt [this; len_p] Q.
  Proof.
    intros N Hcwf Hdbwf Hdb_ent Hl0_ent Hreas Hlen_b Hllb0 Hib_lb0 Hld0 Hz_d0 Hlw0 Hib_w0
           Hv_l0 Hel_l0 Hlvl_l0 Hnd0 Hent0 Hlits0.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_vlevel  _ _ Hcwf) as Hlvl_len; fold N in Hlvl_len.
    pose proof (cwf_len_vtrail  _ _ Hcwf) as Hvtr_len; fold N in Hvtr_len.
    pose proof (cwf_len_vreason _ _ Hcwf) as Hvr_len;  fold N in Hvr_len.
    pose proof (cwf_len_control _ _ Hcwf) as Hctr_len; fold N in Hctr_len.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hnc_b.
    pose proof (dbwf_len_off _ _ _ Hdbwf) as Hloff_len.
    pose proof (dbwf_len_len _ _ _ Hdbwf) as Hllen_len.
    assert (Hlen_ib  : int_bound len)   by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (HN_ib    : int_bound N)     by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (H2N_ib   : int_bound (2*N)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (H2_ib    : int_bound 2)     by (unfold int_bound; lia).
    assert (Hvalid_from_inv : forall (cl : Z) (lb : list Z),
      1 <= cl <= len ->
      Z.of_nat (length lb) = N + 2 ->
      z_nth lb 0 0 = z_nth lb0 0 0 ->
      (forall idx : Z, 1 <= idx < cl ->
         CdclModel.valid_lit_n N (z_nth lb idx 0) /\
         elim_of_core c (SatModel.lit_var (z_nth lb idx 0)) = false /\
         assign_of_core c (z_nth lb idx 0) = -1 /\
         vlevel_of_core c (SatModel.lit_var (z_nth lb idx 0)) < c.(kc_level)) ->
      List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c (SatModel.lit_var l) = false)
                  (take (Z.to_nat cl) lb)).
    { intros cl lb Hcl_le Hllb Hz0 Hall.
      rewrite (take_pos_cons_drop1 lb cl ltac:(lia)) Hz0.
      constructor; [exact (conj Hv_l0 Hel_l0)|].
      apply List.Forall_forall; intros l Hl.
      destruct (drop1_take_in_lookup lb cl l ltac:(lia) Hl) as [k [Hk Hlk_k]].
      pose proof (z_nth_lookup lb k 0 l ltac:(lia) Hlk_k) as Hz_k.
      destruct (Hall k Hk) as [H1 [H2 _]]; rewrite -Hz_k; exact (conj H1 H2). }
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_sh := Qp) end.
    unfold m_inc_shrink_learnt.
    apply (wp_method_block1 inc_tu inc_cls QM Tint "len"%pstring (AKInt len) _ this len_p); [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hcore & Hdb & Hplb & Hllb & Hlen & HQ)".
    (* 1. `if (len <= 2) { return len; }` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (len <= 2))
              (len_p |-> primR Tint 1$m (Vint len)))
      with "Hlen";
      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hlen_ib | exact H2_ib | solve_cmp] |].
    iSplit.
    - iIntros (Hle2) "Hlen". apply bool_decide_eq_true in Hle2.
      iStep wp_block_return_local_int with "Hlen"; [reflexivity | reflexivity |].
      iIntros (rp) "Hlen Hrp".
      iApply Kseq_elim_ret_val.
      iApply Kmeth_val_ret.
      unfold PostQ_sh.
      iApply ("HQ" $! rp len lb0 dom0 work0
                with "[%] Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hcore Hdb Hplb Hllb Hlen Hrp").
      refine (conj ltac:(lia) (conj (fun H => conj H ltac:(lia)) (conj (fun H => H)
               (conj Hllb0 (conj Hib_lb0 (conj Hld0 (conj Hz_d0 (conj Hlw0 (conj Hib_w0
               (conj eq_refl (conj Hnd0 (conj Hent0
               (conj (Hvalid_from_inv len lb0 ltac:(lia) Hllb0 eq_refl Hlits0)
               (conj Hlits0 (fun _ => iff_refl _))))))))))))))).
    - iIntros (Hgt2) "Hlen". apply bool_decide_eq_false in Hgt2.
      assert (Hlen_ge3 : 3 <= len) by lia.
      (* 2. Local setup: `zero=0, one=1, two=2, cur_len=len, mv=k->max_var, wlim=2*mv, scan_i=1` *)
      iEval (unfold coreR, dbR) in "Hcore Hdb".
      iDestruct "Hcore" as "(Hm & Hku & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (zero_p) "Hzero".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p)  "Hone".
      iApply (wp_decl_int_const inc_tu); [exact H2_ib|];       iIntros (two_p)  "Htwo".
      iStep wp_decl_int_var with "Hlen"; [discriminate | reflexivity |]; iIntros (clen_p) "Hlen Hclen".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|]; iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
      iStep wp_decl_int_op_const_var_inc with "Hmv_l";
        [discriminate | reflexivity | exact H2_ib | exact HN_ib | exact H2N_ib | reflexivity |];
        iIntros (wlim_p) "Hmv_l Hwlim".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (scani_p) "Hscani".
      set (StaticCoreDb :=
        (len_p  |-> primR Tint 1$m (Vint len) **
         mv_p   |-> primR Tint 1$m (Vint N) **
         kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
         kp ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool 1$m (Vbool c.(kc_unsat)) **
         kp ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint 1$m (Vint c.(kc_level)) **
         kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
         kp ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint 1$m (Vint c.(kc_propagated)) **
         kp ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint 1$m (Vint c.(kc_eliminated_vars)) **
         kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vals)) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vphase)) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_velim)) **
         int_arrR 1 c.(p_vals) c.(l_vals) **
         int_arrR 1 c.(p_vphase) c.(l_vphase) **
         int_arrR 1 c.(p_velim) c.(l_velim) **
         kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
         kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
         kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_lits)) **
         kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
         kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
         kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
         kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
         kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
         kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
         int_arrR 1 db.(p_cl_red) db.(l_cl_red) **
         int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) **
         int_arrR 1 db.(p_cl_glue) db.(l_cl_glue) **
         int_arrR 1 db.(p_cl_pos) db.(l_cl_pos) **
         int_arrR 1 db.(p_remap) db.(l_remap) **
         PostQ_sh)%I).
      (* 3. Outer loop `while (scan_i < cur_len)` (`fuel = S (Z.to_nat (len - 1))`) *)
      set (I_scan := fun (rem_s : nat) =>
        (Exists (lb dom work : list Z) (scan_i cur_len : Z),
           [| 1 <= scan_i <= len /\
              (rem_s = 0%nat -> cur_len <= scan_i) /\
              cur_len - scan_i <= Z.of_nat rem_s /\
              ShrinkLearntInv F c lb0 len cur_len lb /\
              Z.of_nat (length dom)  = N + 1 /\
              List.Forall (eq 0) dom /\
              Z.of_nat (length work) = 2 * N + 2 /\
              List.Forall int_bound work |] **
           denoteModule inc_tu **
           scani_p |-> primR Tint 1$m (Vint scan_i) **
           clen_p  |-> primR Tint 1$m (Vint cur_len) **
           wlim_p  |-> primR Tint 1$m (Vint (2 * N)) **
           two_p   |-> primR Tint 1$m (Vint 2) **
           one_p   |-> primR Tint 1$m (Vint 1) **
           zero_p  |-> primR Tint 1$m (Vint 0) **
           this    |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
           this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
           this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
           int_arrR 1 dom_p dom **
           int_arrR 1 work_p work **
           kp |-> structR kernel_cls 1$m **
           kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
           int_arrR 1 learnt_p lb **
           kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
           int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
           kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
           int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
           kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
           int_arrR 1 c.(p_vreason) c.(l_vreason) **
           kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
           int_arrR 1 c.(p_trail) c.(l_trail) **
           kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
           int_arrR 1 c.(p_control) c.(l_control) **
           kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
           int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
           kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
           int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
           kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
           int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
           StaticCoreDb)%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_scan (S (Z.to_nat (len - 1)))
                with "[Hscani Hclen Hwlim Htwo Hone Hzero Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplb Hllb Hpl Hvlevel Hpt Hvtrail Hpr Hvreason Hptr Htrail Hpc Hctrl Hpoff Hloff Hplen Hllen Hplits Hllits Hlen Hmv_l Hm Hku Hl Hts Hp He Hpv Hpp Hpe Hvals Hvphase Hvelim Hnc Hcc Hnl Hlc Hpred Hpgarb Hpglue Hppos Hprem Hlred Hlgarb Hlglue Hlpos Hlrem HQ]").
      + (* Base `rem_s = 0` (`cur_len <= scan_i`): `return cur_len;` *)
        unfold I_scan, StaticCoreDb, PostQ_sh.
        iDestruct 1 as (lb dom work scan_i cur_len (Hsi_b & Hr0 & _ & Hsinv & Hld & Hz_d & Hlw & Hib_w))
          "(#Hm_s & Hscani & Hclen & Hwlim & Htwo & Hone & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hpr & Hvreason & Hptr & Htrail & Hpc & Hctrl & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hlen & Hmv_l & Hm & Hku & Hl & Hts & Hp & He & Hpv & Hpp & Hpe & Hvals & Hvphase & Hvelim & Hnc & Hcc & Hnl & Hlc & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & HQ)".
        pose proof (Hr0 eq_refl) as Hge_si.
        destruct Hsinv as (Hcl_b & Hllb_c & Hib_c & Hz0_c & Hnd_c & Hent_c & Hlits_c & Hlvls_c).
        assert (Hsi_ib : int_bound scan_i)  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hcl_ib : int_bound cur_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        iStep (wp_cmp_locals inc_tu _ Blt "scan_i"%pstring "cur_len"%pstring scani_p clen_p 1 1 scan_i cur_len false)
          with "Hscani Hclen";
          [reflexivity | reflexivity | exact Hsi_ib | exact Hcl_ib |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_s Hft_s) "[Hscani Hclen]". iSplitR; [done|].
        iStep wp_block_return_local_int with "Hclen"; [reflexivity | reflexivity |].
        iIntros (rp) "Hclen Hrp".
        iApply (Kdel_int_elim scani_p scan_i); [exact Logic.I | iFrame "Hscani"].
        iApply (Kdel_int_elim wlim_p (2 * N)); [exact Logic.I | iFrame "Hwlim"].
        iApply (Kdel_int_elim mv_p N);         [exact Logic.I | iFrame "Hmv_l"].
        iApply (Kdel_int_elim clen_p cur_len); [exact Logic.I | iFrame "Hclen"].
        iApply (Kdel_int_elim two_p 2);        [exact Logic.I | iFrame "Htwo"].
        iApply (Kdel_int_elim one_p 1);        [exact Logic.I | iFrame "Hone"].
        iApply (Kdel_int_elim zero_p 0);       [exact Logic.I | iFrame "Hzero"].
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp cur_len lb dom work
                  with "[%] Hst Hk Hpdm Hpwk Hldm Hlwk Hkst [Hm Hku Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl] [Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits] Hplb Hllb Hlen Hrp").
        * refine (conj ltac:(lia) (conj (fun _ => Hcl_b) (conj (fun H => ltac:(lia))
                   (conj Hllb_c (conj Hib_c (conj Hld (conj Hz_d (conj Hlw (conj Hib_w
                   (conj Hz0_c (conj Hnd_c (conj Hent_c
                   (conj (Hvalid_from_inv cur_len lb ltac:(lia) Hllb_c Hz0_c Hlits_c)
                   (conj Hlits_c Hlvls_c)))))))))))))).
        * unfold coreR; iFrame.
        * unfold dbR; iFrame.
      + (* Step `rem_s = S rem_s'` *)
        intros rem_s'. unfold I_scan.
        iDestruct 1 as (lb dom work scan_i cur_len (Hsi_b & _ & Hrem_s & Hsinv & Hld & Hz_d & Hlw & Hib_w))
          "(#Hm_s & Hscani & Hclen & Hwlim & Htwo & Hone & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hpr & Hvreason & Hptr & Htrail & Hpc & Hctrl & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hstat)".
        pose proof Hsinv as (Hcl_b & Hllb_c & Hib_c & Hz0_c & Hnd_c & Hent_c & Hlits_c & Hlvls_c).
        assert (Hsi_ib : int_bound scan_i)  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hcl_ib : int_bound cur_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        iStep (wp_cmp_locals inc_tu _ Blt "scan_i"%pstring "cur_len"%pstring scani_p clen_p 1 1 scan_i cur_len (bool_decide (scan_i < cur_len)))
          with "Hscani Hclen";
          [reflexivity | reflexivity | exact Hsi_ib | exact Hcl_ib | reflexivity |].
        iIntros (ft_s Hft_s) "[Hscani Hclen]".
        destruct (bool_decide (scan_i < cur_len)) eqn:Hsi_lt.
        * apply bool_decide_eq_true_1 in Hsi_lt.
          iExists true. iSplitR; [done|].
          assert (Hsi1_ib : int_bound (scan_i + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          destruct (Hlits_c scan_i ltac:(lia)) as [Hv_slit [_ [Ha_slit _]]].
          set (seed_lit := z_nth lb scan_i 0) in *.
          set (seed_v   := SatModel.lit_var seed_lit) in *.
          pose proof (CdclModel.valid_lit_n_var _ _ Hv_slit) as Hsv_b; fold seed_v N in Hsv_b.
          assert (Hlk_slit : lb !! Z.to_nat scan_i = Some seed_lit) by (apply lookup_lt_z_nth; lia).
          set (blevel := z_nth c.(l_vlevel) seed_v 0).
          assert (Hlk_blvl : c.(l_vlevel) !! Z.to_nat seed_v = Some blevel) by (apply lookup_lt_z_nth; lia).
          assert (Hib_blvl : int_bound blevel)
            by (pose proof (Forall_z_nth _ c.(l_vlevel) seed_v 0 (cwf_ib_vlevel _ _ Hcwf) ltac:(lia)); unfold blevel, int_bound, MAX_KERNEL_VARS in *; lia).
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplb Hllb Hscani";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_slit |];
            iIntros (slit_p) "Hk Hst Hkst Hplb Hllb Hscani Hslit".
          iStep wp_decl_k_abs_lit with "Hm_s Hk Hst Hkst Hslit";
            [discriminate | reflexivity | reflexivity |
             unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
            iIntros (sv_p) "Hk Hst Hkst Hslit Hsv".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpl Hvlevel Hsv";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_blvl |];
            iIntros (blvl_p) "Hk Hst Hkst Hpl Hvlevel Hsv Hblvl".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (bcnt_p) "Hbcnt".
          iApply (wp_decl_int_neg_const inc_tu); [exact int_bound_1 | exact int_bound_m1 |]; iIntros (mt_p) "Hmt".
          (* Step 3a: `if (blevel > 0) { count loop }` *)
          match goal with |- _ (wp_block _ ?rho_cnt (_ :: ?ss_cnt) ?K_cnt) =>
            set (ρ_cnt0 := rho_cnt); set (ss_cnt0 := ss_cnt); set (K_cnt0 := K_cnt)
          end.
          assert (Hafter_cnt : forall (bcnt mt : Z),
            0 <= bcnt <= cur_len - 1 ->
            int_bound bcnt ->
            int_bound mt ->
            (2 <= bcnt ->
             1 <= blevel < c.(kc_level) /\
             control_of_core c blevel <= mt < c.(kc_trail_sz) /\
             bcnt = Z.of_nat (length (List.filter (fun l => Z.eqb (vlevel_of_core c (SatModel.lit_var l)) blevel)
                                                  (drop 1 (take (Z.to_nat cur_len) lb)))) /\
             (forall l : Z, In l (drop 1 (take (Z.to_nat cur_len) lb)) ->
                vlevel_of_core c (SatModel.lit_var l) = blevel ->
                vtrail_of_core c (SatModel.lit_var l) <= mt)) ->
            denoteModule inc_tu **
            mt_p    |-> primR Tint 1$m (Vint mt) **
            bcnt_p  |-> primR Tint 1$m (Vint bcnt) **
            blvl_p  |-> primR Tint 1$m (Vint blevel) **
            sv_p    |-> primR Tint 1$m (Vint seed_v) **
            slit_p  |-> primR Tint 1$m (Vint seed_lit) **
            scani_p |-> primR Tint 1$m (Vint scan_i) **
            clen_p  |-> primR Tint 1$m (Vint cur_len) **
            wlim_p  |-> primR Tint 1$m (Vint (2 * N)) **
            two_p   |-> primR Tint 1$m (Vint 2) **
            one_p   |-> primR Tint 1$m (Vint 1) **
            zero_p  |-> primR Tint 1$m (Vint 0) **
            this    |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
            this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
            this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
            int_arrR 1 dom_p dom **
            int_arrR 1 work_p work **
            kp |-> structR kernel_cls 1$m **
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
            int_arrR 1 learnt_p lb **
            kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
            int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
            kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
            int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
            kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
            int_arrR 1 c.(p_vreason) c.(l_vreason) **
            kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
            int_arrR 1 c.(p_trail) c.(l_trail) **
            kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
            int_arrR 1 c.(p_control) c.(l_control) **
            kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
            int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
            kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
            int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
            kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
            int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
            StaticCoreDb
            |-- wp_block inc_tu ρ_cnt0 ss_cnt0 K_cnt0).
          2: {
            iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (blevel > 0))
                      (blvl_p |-> primR Tint 1$m (Vint blevel)))
              with "Hblvl";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_blvl | exact int_bound_0 | solve_cmp] |].
            iSplit.
            - iIntros (Hbl_gt0) "Hblvl". apply bool_decide_eq_true in Hbl_gt0.
              iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (j_p) "Hj".
              iApply (wp_shrink_count_loop _ [] _ this kp learnt_p j_p clen_p blvl_p bcnt_p mt_p
                        F db.(kdb_num_clauses) len cur_len blevel c lb0 lb
                        with "[$Hm_s $Hj $Hclen $Hblvl $Hbcnt $Hmt $Hst $Hk $Hkst $Hplb $Hllb $Hpl $Hvlevel $Hpt $Hvtrail Hsv Hslit Hscani Hwlim Htwo Hone Hzero Hpdm Hpwk Hldm Hlwk Hpr Hvreason Hptr Htrail Hpc Hctrl Hpoff Hloff Hplen Hllen Hplits Hllits Hstat]");
                [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                 exact Hcwf | lia | lia | exact Hib_blvl | exact Hsinv |].
              iIntros (bcnt mt (Hbc_b & Hbc_ib & Hmt_ib & Hbc_eq & Hmt_pos & Hmt_ub))
                "Hj Hclen Hblvl Hbcnt Hmt Hst Hk Hkst Hplb Hllb Hpl Hvlevel Hpt Hvtrail".
              iApply wp_block_nil.
              iApply (Kdel_int_elim j_p cur_len); [exact Logic.I | iFrame "Hj"].
              iApply Kseq_elim_normal.
              iApply (Hafter_cnt bcnt mt Hbc_b Hbc_ib Hmt_ib); [|iFrame "∗ #"].
              intros Hge2; destruct (Hmt_pos ltac:(lia)) as [Hbl_lt Hmt_r].
              exact (conj ltac:(lia) (conj Hmt_r (conj Hbc_eq Hmt_ub))).
            - iIntros (Hbl_le0) "Hblvl".
              iApply (Hafter_cnt 0 (-1) ltac:(lia) int_bound_0 int_bound_m1 (fun Hbad => ltac:(lia))); iFrame "∗ #". }
          unfold ρ_cnt0, ss_cnt0, K_cnt0; clear ρ_cnt0 ss_cnt0 K_cnt0.
          iIntros (bcnt mt Hbc_b Hbc_ib Hmt_ib Hbc_ge2_props)
            "(#Hm_c & Hmt & Hbcnt & Hblvl & Hsv & Hslit & Hscani & Hclen & Hwlim & Htwo & Hone & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hpr & Hvreason & Hptr & Htrail & Hpc & Hctrl & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hstat)".
          (* Step 3b: `if (block_cnt >= 2)` + `scan_i = scan_i + 1;` *)
          match goal with |- _ (wp_block _ ?rho_nx (_ :: ?ss_nx) ?K_nx) =>
            set (ρ_nxs := rho_nx); set (ss_nxs := ss_nx); set (K_nxs := K_nx)
          end.
          assert (Hnext_scan : forall (lb_n dom_n work_n : list Z) (clen_n : Z),
            clen_n <= cur_len ->
            ShrinkLearntInv F c lb0 len clen_n lb_n ->
            Z.of_nat (length dom_n)  = N + 1 ->
            List.Forall (eq 0) dom_n ->
            Z.of_nat (length work_n) = 2 * N + 2 ->
            List.Forall int_bound work_n ->
            denoteModule inc_tu **
            mt_p    |-> primR Tint 1$m (Vint mt) **
            bcnt_p  |-> primR Tint 1$m (Vint bcnt) **
            blvl_p  |-> primR Tint 1$m (Vint blevel) **
            sv_p    |-> primR Tint 1$m (Vint seed_v) **
            slit_p  |-> primR Tint 1$m (Vint seed_lit) **
            scani_p |-> primR Tint 1$m (Vint scan_i) **
            clen_p  |-> primR Tint 1$m (Vint clen_n) **
            wlim_p  |-> primR Tint 1$m (Vint (2 * N)) **
            two_p   |-> primR Tint 1$m (Vint 2) **
            one_p   |-> primR Tint 1$m (Vint 1) **
            zero_p  |-> primR Tint 1$m (Vint 0) **
            this    |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
            this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
            this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
            int_arrR 1 dom_p dom_n **
            int_arrR 1 work_p work_n **
            kp |-> structR kernel_cls 1$m **
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
            int_arrR 1 learnt_p lb_n **
            kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
            int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
            kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
            int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
            kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
            int_arrR 1 c.(p_vreason) c.(l_vreason) **
            kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
            int_arrR 1 c.(p_trail) c.(l_trail) **
            kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
            int_arrR 1 c.(p_control) c.(l_control) **
            kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
            int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
            kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
            int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
            kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
            int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
            StaticCoreDb
            |-- wp_block inc_tu ρ_nxs ss_nxs K_nxs).
          { unfold ρ_nxs, ss_nxs, K_nxs.
            intros lb_n dom_n work_n clen_n Hcl_le Hsinv_n Hld_n Hzd_n Hlw_n Hibw_n.
            iIntros "(#Hm_n & Hmt & Hbcnt & Hblvl & Hsv & Hslit & Hscani & Hclen & Hwlim & Htwo & Hone & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hplb & Hllb & Hpl & Hvlevel & Hpt & Hvtrail & Hpr & Hvreason & Hptr & Htrail & Hpc & Hctrl & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hstat)".
            iStep (wp_stmt_op_local_const inc_tu _ "scan_i"%pstring Badd) with "Hscani";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hsi_ib | exact int_bound_1 | exact Hsi1_ib | reflexivity |];
              iIntros "Hscani".
            iApply wp_block_nil.
            iApply (Kdel_int_elim mt_p mt);          [exact Logic.I | iFrame "Hmt"].
            iApply (Kdel_int_elim bcnt_p bcnt);      [exact Logic.I | iFrame "Hbcnt"].
            iApply (Kdel_int_elim blvl_p blevel);    [exact Logic.I | iFrame "Hblvl"].
            iApply (Kdel_int_elim sv_p seed_v);      [exact Logic.I | iFrame "Hsv"].
            iApply (Kdel_int_elim slit_p seed_lit);  [exact Logic.I | iFrame "Hslit"].
            iApply Kloop_elim_normal. iNext.
            unfold I_scan; iExists lb_n, dom_n, work_n, (scan_i + 1), clen_n; iFrame "∗ #"; iPureIntro.
            exact (conj ltac:(lia) (conj (fun Heq_f => ltac:(lia)) (conj ltac:(lia)
                     (conj Hsinv_n (conj Hld_n (conj Hzd_n (conj Hlw_n Hibw_n))))))). }
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (bcnt >= 2))
                    (bcnt_p |-> primR Tint 1$m (Vint bcnt)))
            with "Hbcnt";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hbc_ib | exact H2_ib | solve_cmp] |].
          iSplit.
          -- (* `block_cnt >= 2`: stamp `dom_buf`/`work_buf`, walk trail, clear `dom_buf`, compact if UIP found *)
             iIntros (Hbc_ge2) "Hbcnt". apply bool_decide_eq_true in Hbc_ge2.
             destruct (Hbc_ge2_props ltac:(lia)) as (Hbl_rng & Hmt_rng & Hbc_eq & Hmt_ub).
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (open_p) "Hopen".
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (mcnt_p) "Hmcnt".
             iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (j2_p)   "Hj2".
             iApply (wp_shrink_stamp_loop _ _ _ this kp dom_p work_p learnt_p j2_p clen_p blvl_p open_p mcnt_p two_p one_p
                       F db.(kdb_num_clauses) len cur_len blevel mt c lb0 lb dom work
                       with "[$Hm_c $Hj2 $Hclen $Hblvl $Hopen $Hmcnt $Htwo $Hone $Hst $Hk $Hpdm $Hpwk $Hldm $Hlwk $Hkst $Hplb $Hllb $Hpl $Hvlevel Hmt Hbcnt Hsv Hslit Hscani Hwlim Hzero Hpt Hvtrail Hpr Hvreason Hptr Htrail Hpc Hctrl Hpoff Hloff Hplen Hllen Hplits Hllits Hstat]");
               [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                exact Hcwf | lia | exact Hbl_rng | exact Hib_blvl | exact Hsinv | exact Hmt_ub |
                exact Hld | exact Hz_d | exact Hlw | exact Hib_w |].
             iIntros (dom_i work_i open_i (Hld_i & Hib_di & Hz0_di & Hlw_i & Hib_wi & Hwkv_i & Hnzw_i & Hop_ov_i & Hop_fl_i & Hdom_pi & Hent_i))
               "Hj2 Hclen Hblvl Hopen Hmcnt Htwo Hone Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplb Hllb Hpl Hvlevel".
             assert (Hop_i_eq : open_i = bcnt) by congruence.
             set (min_tpos := control_of_core c blevel) in *.
             assert (Hmin_eq : z_nth c.(l_control) blevel 0 = min_tpos) by reflexivity.
             assert (Hlk_min : c.(l_control) !! Z.to_nat blevel = Some min_tpos)
               by (rewrite -Hmin_eq; apply lookup_lt_z_nth; pose proof (cwf_lvl_bnd _ _ Hcwf); lia).
             pose proof (proj1 (cwf_control_levels _ _ Hcwf blevel ltac:(lia))) as Hmin_b; fold min_tpos in Hmin_b.
             assert (Hib_min : int_bound min_tpos) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hib_mt1 : int_bound (mt + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             iApply (wp_decl_bool_const inc_tu); iIntros (fail_p) "Hfail".
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (uip_p) "Huip".
             iStep (wp_decl_int_op_var_const inc_tu _ "tidx"%pstring "max_tpos"%pstring Badd)
               with "Hmt";
               [discriminate | reflexivity | exact Hmt_ib | exact int_bound_1 | exact Hib_mt1 | reflexivity |];
               iIntros (tidx_p) "Hmt Htidx".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpc Hctrl Hblvl";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_min |];
               iIntros (mint_p) "Hk Hst Hkst Hpc Hctrl Hblvl Hmint".
             (* Backward trail walk `while (tidx > min_tpos)` *)
             set (OutF_tw :=
               (mint_p  |-> primR Tint 1$m (Vint min_tpos) **
                j2_p    |-> primR Tint 1$m (Vint cur_len) **
                mt_p    |-> primR Tint 1$m (Vint mt) **
                bcnt_p  |-> primR Tint 1$m (Vint bcnt) **
                sv_p    |-> primR Tint 1$m (Vint seed_v) **
                slit_p  |-> primR Tint 1$m (Vint seed_lit) **
                scani_p |-> primR Tint 1$m (Vint scan_i) **
                clen_p  |-> primR Tint 1$m (Vint cur_len) **
                one_p   |-> primR Tint 1$m (Vint 1) **
                kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
                int_arrR 1 learnt_p lb **
                kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
                int_arrR 1 c.(p_vtrail) c.(l_vtrail) **
                kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
                int_arrR 1 c.(p_control) c.(l_control) **
                StaticCoreDb)%I).
             set (I_tw := fun (rem_t : nat) =>
               (Exists (dom_t work_t : list Z) (tidx open_t mcnt_t uip_t : Z) (fail_t : bool),
                  [| min_tpos <= tidx <= mt + 1 /\
                     (rem_t = 0%nat -> tidx = min_tpos) /\
                     tidx - min_tpos <= Z.of_nat rem_t /\
                     Z.of_nat (length dom_t)  = N + 1 /\
                     List.Forall int_bound dom_t /\
                     z_nth dom_t 0 0 = 0 /\
                     Z.of_nat (length work_t) = 2 * N + 2 /\
                     List.Forall int_bound work_t /\
                     0 <= mcnt_t <= 2 * N /\
                     List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt_t) work_t) /\
                     (forall v : Z, 1 <= v <= N -> z_nth dom_t v 0 <> 0 -> In v (take (Z.to_nat mcnt_t) work_t)) /\
                     1 <= open_t /\ open_t = Z.of_nat (length (shrink_open_vars N dom_t)) /\
                     int_bound uip_t /\
                     (fail_t = false -> uip_t = 0 ->
                        (forall v : Z, 1 <= v <= N ->
                           (z_nth dom_t v 0 = 2 ->
                            vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
                            min_tpos <= vtrail_of_core c v < tidx) /\
                           (z_nth dom_t v 0 = 1 ->
                            vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
                            In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
                           (z_nth dom_t v 0 = 0 \/ z_nth dom_t v 0 = 1 \/ z_nth dom_t v 0 = 2)) /\
                        SatModel.entails F
                          (List.map (shrink_false_lit c) (shrink_open_vars N dom_t) ++
                           shrink_other_lits c blevel cur_len lb)) /\
                     (fail_t = false -> uip_t <> 0 ->
                        CdclModel.valid_lit_n N (-uip_t) /\
                        elim_of_core c (SatModel.lit_var (-uip_t)) = false /\
                        assign_of_core c (-uip_t) = -1 /\
                        vlevel_of_core c (SatModel.lit_var (-uip_t)) = blevel /\
                        SatModel.entails F ((-uip_t) :: shrink_other_lits c blevel cur_len lb)) |] **
                  denoteModule inc_tu **
                  tidx_p  |-> primR Tint 1$m (Vint tidx) **
                  uip_p   |-> primR Tint 1$m (Vint uip_t) **
                  fail_p  |-> primR Tbool 1$m (Vbool fail_t) **
                  open_p  |-> primR Tint 1$m (Vint open_t) **
                  mcnt_p  |-> primR Tint 1$m (Vint mcnt_t) **
                  blvl_p  |-> primR Tint 1$m (Vint blevel) **
                  wlim_p  |-> primR Tint 1$m (Vint (2 * N)) **
                  two_p   |-> primR Tint 1$m (Vint 2) **
                  zero_p  |-> primR Tint 1$m (Vint 0) **
                  this    |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                  this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
                  this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
                  int_arrR 1 dom_p dom_t **
                  int_arrR 1 work_p work_t **
                  kp |-> structR kernel_cls 1$m **
                  kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
                  int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
                  kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
                  int_arrR 1 c.(p_vreason) c.(l_vreason) **
                  kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
                  int_arrR 1 c.(p_trail) c.(l_trail) **
                  kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
                  int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
                  kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
                  int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
                  kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
                  int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
                  OutF_tw)%I).
             (* Merge point right after `while (tidx > min_tpos)`: clear `dom_buf`, optionally compact `learnt_buf`, then `Hnext_scan` *)
             match goal with |- _ (wp_block _ ?rho_tw (_ :: ?ss_tw) ?K_tw) =>
               set (ρ_tw0 := rho_tw); set (ss_tw0 := ss_tw); set (K_tw0 := K_tw)
             end.
             assert (Hafter_tw : forall (dom_t work_t : list Z) (open_t mcnt_t uip_t : Z) (fail_t : bool),
               Z.of_nat (length dom_t)  = N + 1 ->
               List.Forall int_bound dom_t ->
               z_nth dom_t 0 0 = 0 ->
               Z.of_nat (length work_t) = 2 * N + 2 ->
               List.Forall int_bound work_t ->
               0 <= mcnt_t <= 2 * N ->
               List.Forall (fun v => 1 <= v <= N) (take (Z.to_nat mcnt_t) work_t) ->
               (forall v : Z, 1 <= v <= N -> z_nth dom_t v 0 <> 0 -> In v (take (Z.to_nat mcnt_t) work_t)) ->
               int_bound uip_t ->
               (fail_t = false -> uip_t <> 0 ->
                  CdclModel.valid_lit_n N (-uip_t) /\
                  elim_of_core c (SatModel.lit_var (-uip_t)) = false /\
                  assign_of_core c (-uip_t) = -1 /\
                  vlevel_of_core c (SatModel.lit_var (-uip_t)) = blevel /\
                  SatModel.entails F ((-uip_t) :: shrink_other_lits c blevel cur_len lb)) ->
               denoteModule inc_tu **
               tidx_p  |-> primR Tint 1$m (Vint min_tpos) **
               uip_p   |-> primR Tint 1$m (Vint uip_t) **
               fail_p  |-> primR Tbool 1$m (Vbool fail_t) **
               open_p  |-> primR Tint 1$m (Vint open_t) **
               mcnt_p  |-> primR Tint 1$m (Vint mcnt_t) **
               blvl_p  |-> primR Tint 1$m (Vint blevel) **
               wlim_p  |-> primR Tint 1$m (Vint (2 * N)) **
               two_p   |-> primR Tint 1$m (Vint 2) **
               zero_p  |-> primR Tint 1$m (Vint 0) **
               this    |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr dom_p) **
               this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr work_p) **
               int_arrR 1 dom_p dom_t **
               int_arrR 1 work_p work_t **
               kp |-> structR kernel_cls 1$m **
               kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
               int_arrR 1 c.(p_vlevel) c.(l_vlevel) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
               int_arrR 1 c.(p_vreason) c.(l_vreason) **
               kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
               int_arrR 1 c.(p_trail) c.(l_trail) **
               kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
               int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
               kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
               int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
               kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
               int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
               OutF_tw
               |-- wp_block inc_tu ρ_tw0 ss_tw0 K_tw0).
             { unfold ρ_tw0, ss_tw0, K_tw0, OutF_tw.
               intros dom_t work_t open_t mcnt_t uip_t fail_t Hld_t Hib_dt Hz0_dt Hlw_t Hib_wt Hmc_t Hwkv_t Hnzw_t Hib_uip Huip_ok.
               iIntros "(#Hm_tw & Htidx & Huip & Hfail & Hopen & Hmcnt & Hblvl & Hwlim & Htwo & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hpl & Hvlevel & Hpr & Hvreason & Hptr & Htrail & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hmint & Hj2 & Hmt & Hbcnt & Hsv & Hslit & Hscani & Hclen & Hone & Hplb & Hllb & Hpt & Hvtrail & Hpc & Hctrl & Hstat)".
               (* `int ci = 0; while (ci < m_cnt) { ... }` *)
               iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ci_p) "Hci".
               iApply (wp_shrink_clear_dom_loop _ _ _ this dom_p work_p ci_p mcnt_p zero_p
                         N mcnt_t dom_t work_t
                         with "[$Hci $Hmcnt $Hzero $Hst $Hpdm $Hpwk $Hldm $Hlwk Htidx Huip Hfail Hopen Hblvl Hwlim Htwo Hk Hkst Hpl Hvlevel Hpr Hvreason Hptr Htrail Hpoff Hloff Hplen Hllen Hplits Hllits Hmint Hj2 Hmt Hbcnt Hsv Hslit Hscani Hclen Hone Hplb Hllb Hpt Hvtrail Hpc Hctrl Hstat]");
                 [reflexivity | reflexivity | reflexivity | reflexivity |
                  exact HN_b | exact Hmc_t | exact Hld_t | exact Hib_dt | exact Hz0_dt |
                  exact Hlw_t | exact Hib_wt | exact Hwkv_t | exact Hnzw_t |].
               iIntros (dom_end [Hld_end Hz_end]) "Hci Hmcnt Hzero Hst Hpdm Hpwk Hldm Hlwk".
               (* `if (!failed) { if (uip_true != 0) { ... cur_len = w; } }` *)
               iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (negb fail_t)
                         (fail_p |-> primR Tbool 1$m (Vbool fail_t)))
                 with "Hfail";
                 [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
               iSplit.
               - iIntros (Hnfail) "Hfail". destruct fail_t; [discriminate|].
                 iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (uip_t <> 0))
                           (uip_p |-> primR Tint 1$m (Vint uip_t)))
                   with "Huip";
                   [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_uip | exact int_bound_0 | solve_cmp] |].
                 iSplit.
                 + iIntros (Huip_nz) "Huip". apply bool_decide_eq_true in Huip_nz.
                   destruct (Huip_ok eq_refl Huip_nz) as (Hv_nuip & Hel_nuip & Ha_nuip & Hlvl_nuip & Hent_nuip).
                   assert (Hib_nuip : int_bound (-uip_t))
                     by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep wp_decl_int_neg_var with "Huip";
                     [discriminate | reflexivity | exact Hib_uip | exact Hib_nuip |];
                     iIntros (nuip_p) "Huip Hnuip".
                   iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (w_p)  "Hw".
                   iApply (wp_decl_bool_const inc_tu);                      iIntros (pl_p) "Hpl_b".
                   iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (r_p)  "Hr".
                   iApply (wp_shrink_compact_loop _ _ _ this kp learnt_p r_p clen_p blvl_p nuip_p w_p pl_p
                             F db.(kdb_num_clauses) len cur_len blevel bcnt (-uip_t) c lb0 lb
                             with "[$Hm_tw $Hr $Hclen $Hblvl $Hnuip $Hw $Hpl_b $Hst $Hk $Hkst $Hplb $Hllb $Hpl $Hvlevel Hci Hmcnt Hzero Hpdm Hpwk Hldm Hlwk Htidx Huip Hfail Hopen Hwlim Htwo Hpr Hvreason Hptr Htrail Hpoff Hloff Hplen Hllen Hplits Hllits Hmint Hj2 Hmt Hbcnt Hsv Hslit Hscani Hone Hpt Hvtrail Hpc Hctrl Hstat]");
                     [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                      exact Hcwf | lia | exact Hbl_rng | exact Hib_blvl | lia | exact Hbc_eq |
                      exact Hv_nuip | exact Hel_nuip | exact Ha_nuip | exact Hlvl_nuip | exact Hlvl_l0 |
                      exact Hsinv | exact Hent_nuip |].
                   iIntros (lb_end w_end [Hw_end_b Hsinv_end])
                     "Hr Hclen Hblvl Hnuip Hw Hpl_b Hst Hk Hkst Hplb Hllb Hpl Hvlevel".
                   iStep (wp_stmt_set_local_var inc_tu _ "cur_len"%pstring "w"%pstring) with "Hclen Hw";
                     [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hclen Hw".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim r_p cur_len);       [exact Logic.I | iFrame "Hr"].
                   iApply (Kdel_bool_elim pl_p true);        [exact Logic.I | iFrame "Hpl_b"].
                   iApply (Kdel_int_elim w_p w_end);         [exact Logic.I | iFrame "Hw"].
                   iApply (Kdel_int_elim nuip_p (-uip_t));   [exact Logic.I | iFrame "Hnuip"].
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim ci_p mcnt_t);       [exact Logic.I | iFrame "Hci"].
                   iApply (Kdel_int_elim mint_p min_tpos);   [exact Logic.I | iFrame "Hmint"].
                   iApply (Kdel_int_elim tidx_p min_tpos);   [exact Logic.I | iFrame "Htidx"].
                   iApply (Kdel_int_elim uip_p uip_t);       [exact Logic.I | iFrame "Huip"].
                   iApply (Kdel_bool_elim fail_p false);     [exact Logic.I | iFrame "Hfail"].
                   iApply (Kdel_int_elim j2_p cur_len);      [exact Logic.I | iFrame "Hj2"].
                   iApply (Kdel_int_elim mcnt_p mcnt_t);     [exact Logic.I | iFrame "Hmcnt"].
                   iApply (Kdel_int_elim open_p open_t);     [exact Logic.I | iFrame "Hopen"].
                   iApply Kseq_elim_normal.
                   iApply (Hnext_scan lb_end dom_end work_t w_end ltac:(lia) Hsinv_end
                             Hld_end Hz_end Hlw_t Hib_wt); iFrame "∗ #".
                 + iIntros (_) "Huip".
                   iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim ci_p mcnt_t);       [exact Logic.I | iFrame "Hci"].
                   iApply (Kdel_int_elim mint_p min_tpos);   [exact Logic.I | iFrame "Hmint"].
                   iApply (Kdel_int_elim tidx_p min_tpos);   [exact Logic.I | iFrame "Htidx"].
                   iApply (Kdel_int_elim uip_p uip_t);       [exact Logic.I | iFrame "Huip"].
                   iApply (Kdel_bool_elim fail_p false);     [exact Logic.I | iFrame "Hfail"].
                   iApply (Kdel_int_elim j2_p cur_len);      [exact Logic.I | iFrame "Hj2"].
                   iApply (Kdel_int_elim mcnt_p mcnt_t);     [exact Logic.I | iFrame "Hmcnt"].
                   iApply (Kdel_int_elim open_p open_t);     [exact Logic.I | iFrame "Hopen"].
                   iApply Kseq_elim_normal.
                   iApply (Hnext_scan lb dom_end work_t cur_len ltac:(lia) Hsinv
                             Hld_end Hz_end Hlw_t Hib_wt); iFrame "∗ #".
               - iIntros (_) "Hfail".
                 iApply wp_block_nil.
                 iApply (Kdel_int_elim ci_p mcnt_t);         [exact Logic.I | iFrame "Hci"].
                 iApply (Kdel_int_elim mint_p min_tpos);     [exact Logic.I | iFrame "Hmint"].
                 iApply (Kdel_int_elim tidx_p min_tpos);     [exact Logic.I | iFrame "Htidx"].
                 iApply (Kdel_int_elim uip_p uip_t);         [exact Logic.I | iFrame "Huip"].
                 iApply (Kdel_bool_elim fail_p fail_t);      [exact Logic.I | iFrame "Hfail"].
                 iApply (Kdel_int_elim j2_p cur_len);        [exact Logic.I | iFrame "Hj2"].
                 iApply (Kdel_int_elim mcnt_p mcnt_t);       [exact Logic.I | iFrame "Hmcnt"].
                 iApply (Kdel_int_elim open_p open_t);       [exact Logic.I | iFrame "Hopen"].
                 iApply Kseq_elim_normal.
                 iApply (Hnext_scan lb dom_end work_t cur_len ltac:(lia) Hsinv
                           Hld_end Hz_end Hlw_t Hib_wt); iFrame "∗ #". }
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_tw (S (Z.to_nat (mt + 1 - min_tpos)))
                       with "[Htidx Huip Hfail Hopen Hmcnt Hblvl Hwlim Htwo Hzero Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hpl Hvlevel Hpr Hvreason Hptr Htrail Hpoff Hloff Hplen Hllen Hplits Hllits Hmint Hj2 Hmt Hbcnt Hsv Hslit Hscani Hclen Hone Hplb Hllb Hpt Hvtrail Hpc Hctrl Hstat]").
             ++ (* Base `rem_t = 0` (`tidx = min_tpos`) *)
                unfold I_tw, OutF_tw.
                iDestruct 1 as (dom_t work_t tidx open_t mcnt_t uip_t fail_t
                  (Ht_b & Hr0_t & _ & Hld_t & Hib_dt & Hz0_dt & Hlw_t & Hib_wt & Hmc_t & Hwkv_t & Hnzw_t & _ & _ & Hib_uip & _ & Huip_ok))
                  "(#Hm_tw & Htidx & Huip & Hfail & Hopen & Hmcnt & Hblvl & Hwlim & Htwo & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hpl & Hvlevel & Hpr & Hvreason & Hptr & Htrail & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hmint & Hout_tw)".
                pose proof (Hr0_t eq_refl) as ->.
                iStep (wp_cmp_locals inc_tu _ Bgt "tidx"%pstring "min_tpos"%pstring tidx_p mint_p 1 1 min_tpos min_tpos false)
                  with "Htidx Hmint";
                  [reflexivity | reflexivity | exact Hib_min | exact Hib_min | solve_cmp |].
                iIntros (ft_t Hft_t) "[Htidx Hmint]". iSplitR; [done|].
                iApply (Hafter_tw dom_t work_t open_t mcnt_t uip_t fail_t
                          Hld_t Hib_dt Hz0_dt Hlw_t Hib_wt Hmc_t Hwkv_t Hnzw_t Hib_uip Huip_ok
                          with "[$Hm_tw $Htidx $Huip $Hfail $Hopen $Hmcnt $Hblvl $Hwlim $Htwo $Hzero $Hst $Hk $Hpdm $Hpwk $Hldm $Hlwk $Hkst $Hpl $Hvlevel $Hpr $Hvreason $Hptr $Htrail $Hpoff $Hloff $Hplen $Hllen $Hplits $Hllits Hmint Hout_tw]").
                unfold OutF_tw; iFrame.
             ++ (* Step `rem_t = S rem_t'` *)
                intros rem_t'. unfold I_tw.
                iDestruct 1 as (dom_t work_t tidx open_t mcnt_t uip_t fail_t
                  (Ht_b & _ & Hrem_t & Hld_t & Hib_dt & Hz0_dt & Hlw_t & Hib_wt & Hmc_t & Hwkv_t & Hnzw_t & Hop_t1 & Hop_teq & Hib_uip & Hact_tw & Huip_ok))
                  "(#Hm_tw & Htidx & Huip & Hfail & Hopen & Hmcnt & Hblvl & Hwlim & Htwo & Hzero & Hst & Hk & Hpdm & Hpwk & Hldm & Hlwk & Hkst & Hpl & Hvlevel & Hpr & Hvreason & Hptr & Htrail & Hpoff & Hloff & Hplen & Hllen & Hplits & Hllits & Hout_tw)".
                iDestruct "Hout_tw" as "[Hmint Hout_tw_r]".
                assert (Hib_tidx : int_bound tidx) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_cmp_locals inc_tu _ Bgt "tidx"%pstring "min_tpos"%pstring tidx_p mint_p 1 1 tidx min_tpos (bool_decide (tidx > min_tpos)))
                  with "Htidx Hmint";
                  [reflexivity | reflexivity | exact Hib_tidx | exact Hib_min | reflexivity |].
                iIntros (ft_t Hft_t) "[Htidx Hmint]".
                destruct (bool_decide (tidx > min_tpos)) eqn:Ht_gt.
                ** apply bool_decide_eq_true_1 in Ht_gt.
                   iExists true. iSplitR; [done|].
                   iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ fail_t
                             (fail_p |-> primR Tbool 1$m (Vbool fail_t)))
                     with "Hfail";
                     [intros ?; apply wp_op_local_bool_only; reflexivity |].
                   iSplit.
                   --- iIntros (Hft_true) "Hfail"; subst fail_t.
                       iStep (wp_stmt_set_local_var inc_tu _ "tidx"%pstring "min_tpos"%pstring) with "Htidx Hmint";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Htidx Hmint".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kloop_elim_normal. iNext.
                       unfold I_tw, OutF_tw; iExists dom_t, work_t, min_tpos, open_t, mcnt_t, uip_t, true; iFrame "∗ #"; iPureIntro.
                       exact (conj ltac:(lia) (conj (fun _ => eq_refl) (conj ltac:(lia)
                                (conj Hld_t (conj Hib_dt (conj Hz0_dt (conj Hlw_t (conj Hib_wt
                                (conj Hmc_t (conj Hwkv_t (conj Hnzw_t (conj Hop_t1 (conj Hop_teq
                                (conj Hib_uip (conj (fun H => ltac:(discriminate)) (fun H => ltac:(discriminate))))))))))))))))).
                   --- iIntros (Hft_false) "Hfail"; subst fail_t.
                       iApply (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (uip_t <> 0))
                                 (uip_p |-> primR Tint 1$m (Vint uip_t))
                                 with "[$Huip Htidx Hmint Hfail Hopen Hmcnt Hblvl Hwlim Htwo Hzero Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hpl Hvlevel Hpr Hvreason Hptr Htrail Hpoff Hloff Hplen Hllen Hplits Hllits Hout_tw_r]");
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_uip | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (Huip_nz) "Huip".
                           iStep (wp_stmt_set_local_var inc_tu _ "tidx"%pstring "min_tpos"%pstring) with "Htidx Hmint";
                             [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Htidx Hmint".
                           iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply Kloop_elim_normal. iNext.
                           unfold I_tw, OutF_tw; iExists dom_t, work_t, min_tpos, open_t, mcnt_t, uip_t, false; iFrame "∗ #"; iPureIntro.
                           apply bool_decide_eq_true in Huip_nz.
                           exact (conj ltac:(lia) (conj (fun _ => eq_refl) (conj ltac:(lia)
                                    (conj Hld_t (conj Hib_dt (conj Hz0_dt (conj Hlw_t (conj Hib_wt
                                    (conj Hmc_t (conj Hwkv_t (conj Hnzw_t (conj Hop_t1 (conj Hop_teq
                                    (conj Hib_uip (conj (fun _ H0 => ltac:(congruence)) Huip_ok))))))))))))))).
                       +++ iIntros (Huip_0) "Huip". apply bool_decide_eq_false in Huip_0.
                           assert (Hu0 : uip_t = 0) by lia; subst uip_t.
                           destruct (Hact_tw eq_refl eq_refl) as [Hdom_tw Hent_tw].
                           set (tidx' := tidx - 1).
                           assert (Htidx'_rng : 0 <= tidx' < c.(kc_trail_sz)) by (unfold tidx'; lia).
                           assert (Hib_tidx'  : int_bound tidx') by (unfold tidx', int_bound, MAX_KERNEL_VARS in *; lia).
                           destruct (cwf_trail_idx_props _ c tidx' Hcwf Htidx'_rng)
                             as (Hv_tlit & Htv_b & Hel_tv & Ha_tlit & Ha_ntlit & Hvt_tv & Hfl_tv).
                           set (tlit := z_nth c.(l_trail) tidx' 0) in *.
                           set (tv   := SatModel.lit_var tlit) in *.
                           fold N in Hv_tlit, Htv_b.
                           assert (Hib_tlit : int_bound tlit)
                             by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                           assert (Hlk_tlit : c.(l_trail) !! Z.to_nat tidx' = Some tlit)
                             by (pose proof (cwf_len_trail _ _ Hcwf); apply lookup_lt_z_nth; lia).
                           set (dm := z_nth dom_t tv 0).
                           assert (Hlk_dm : dom_t !! Z.to_nat tv = Some dm) by (apply lookup_lt_z_nth; lia).
                           assert (Hib_dm : int_bound dm) by (unfold dm; eapply Forall_z_nth; [exact Hib_dt | lia]).
                           assert (Hsov_ub : Z.of_nat (length (shrink_open_vars N dom_t)) <= N).
                           { unfold shrink_open_vars.
                             pose proof (list_filter_length_le (fun v => Z.eqb (z_nth dom_t v 0) 2) (List.map Z.of_nat (seq 1 (Z.to_nat N)))) as Hfl_le.
                             rewrite List.length_map length_seq in Hfl_le; lia. }
                           assert (Hib_opt : int_bound open_t) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           iStep (wp_stmt_op_local_const inc_tu _ "tidx"%pstring Bsub) with "Htidx";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_tidx | exact int_bound_1 | exact Hib_tidx' | reflexivity |];
                             iIntros "Htidx".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hptr Htrail Htidx";
                             [discriminate | reflexivity | reflexivity | unfold tidx'; lia | exact Hlk_tlit |];
                             iIntros (tlit_p) "Hk Hst Hkst Hptr Htrail Htidx Htlit".
                           iStep wp_decl_k_abs_lit with "Hm_tw Hk Hst Hkst Htlit";
                             [discriminate | reflexivity | reflexivity |
                              unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |];
                             iIntros (tv_p) "Hk Hst Hkst Htlit Htv".
                           iStep (wp_decl_int_arr_inc inc_tu _ "dm"%pstring inc_cls "dom_buf"%pstring "tv"%pstring false)
                             with "Hpdm Hldm Htv Hst";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_dm |];
                             iIntros (dm_p) "Hpdm Hldm Htv Hst Hdm".
                           iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (dm = 2))
                                     (dm_p |-> primR Tint 1$m (Vint dm)))
                             with "Hdm";
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_dm | exact H2_ib | solve_cmp] |].
                           iSplit.
                           *** (* `dm == 2` *)
                               iIntros (Hdm_2) "Hdm". apply bool_decide_eq_true in Hdm_2.
                               destruct (proj1 (Hdom_tw tv Htv_b) Hdm_2) as [Hbl_tv _].
                               iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (open_t = 1))
                                         (open_p |-> primR Tint 1$m (Vint open_t)))
                                 with "Hopen";
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_opt | exact int_bound_1 | solve_cmp] |].
                               iSplit.
                               ---- (* `open == 1`: block UIP found! `uip_true = tlit;` *)
                                    iIntros (Hop_1) "Hopen". apply bool_decide_eq_true in Hop_1.
                                    iStep (wp_stmt_set_local_var inc_tu _ "uip_true"%pstring "tlit"%pstring) with "Huip Htlit";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Huip Htlit".
                                    iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim dm_p dm);     [exact Logic.I | iFrame "Hdm"].
                                    iApply (Kdel_int_elim tv_p tv);     [exact Logic.I | iFrame "Htv"].
                                    iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply Kloop_elim_normal. iNext.
                                    assert (Hsov_1 : shrink_open_vars N dom_t = [tv]).
                                    { apply shrink_open_vars_singleton; [congruence | apply shrink_open_vars_iff; exact (conj Htv_b Hdm_2)]. }
                                    rewrite Hsov_1 /= Hfl_tv in Hent_tw.
                                    assert (Hvar_nt : SatModel.lit_var (-tlit) = tv) by (unfold tv, SatModel.lit_var; lia).
                                    unfold I_tw, OutF_tw; iExists dom_t, work_t, tidx', open_t, mcnt_t, tlit, false; iFrame "∗ #"; iPureIntro.
                                    refine (conj ltac:(unfold tidx'; lia) (conj (fun Heq_f => ltac:(unfold tidx'; lia))
                                             (conj ltac:(unfold tidx'; lia) (conj Hld_t (conj Hib_dt (conj Hz0_dt
                                             (conj Hlw_t (conj Hib_wt (conj Hmc_t (conj Hwkv_t (conj Hnzw_t
                                             (conj Hop_t1 (conj Hop_teq (conj Hib_tlit
                                             (conj (fun _ H0 => ltac:(exfalso; exact (proj1 Hv_tlit H0))) _))))))))))))))).
                                    intros _ _; rewrite Hvar_nt.
                                    exact (conj (CdclModel.valid_lit_n_neg N tlit Hv_tlit)
                                             (conj Hel_tv (conj Ha_ntlit (conj Hbl_tv Hent_tw)))).
                               ---- (* `open > 1`: resolve `tlit` with `rcid = k->var_reason[tv]` *)
                                    iIntros (Hop_ne1) "Hopen". apply bool_decide_eq_false in Hop_ne1.
                                    assert (Hop_ge2 : 2 <= open_t) by lia.
                                    assert (Hib_opm1 : int_bound (open_t - 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                    set (rcid := z_nth c.(l_vreason) tv (-1)).
                                    assert (Hrcid_eq : rcid = vreason_of_core c tv) by reflexivity.
                                    assert (Hlk_rcid : c.(l_vreason) !! Z.to_nat tv = Some rcid) by (apply lookup_lt_z_nth; lia).
                                    assert (Hib_rcid : int_bound rcid)
                                      by (pose proof (Forall_z_nth _ c.(l_vreason) tv (-1) (cwf_ib_vreason _ _ Hcwf) ltac:(lia));
                                          pose proof (dbwf_cnt_bnd _ _ _ Hdbwf);
                                          pose proof (dbwf_ccap_bnd _ _ _ Hdbwf);
                                          unfold rcid, int_bound, MAX_ARENA_CAP in *; lia).
                                    iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpr Hvreason Htv";
                                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_rcid |];
                                      iIntros (rcid_p) "Hk Hst Hkst Hpr Hvreason Htv Hrcid".
                                    iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (rcid < 0))
                                              (rcid_p |-> primR Tint 1$m (Vint rcid)))
                                      with "Hrcid";
                                      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_rcid | exact int_bound_0 | solve_cmp] |].
                                    iSplit.
                                    ++++ (* `rcid < 0`: decision variable -> `failed = true;` *)
                                         iIntros (Hrc_lt0) "Hrcid".
                                         iStep (wp_stmt_set_local_bool inc_tu _ "failed"%pstring) with "Hfail";
                                           [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hfail".
                                         iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply (Kdel_int_elim rcid_p rcid); [exact Logic.I | iFrame "Hrcid"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply (Kdel_int_elim dm_p dm);     [exact Logic.I | iFrame "Hdm"].
                                         iApply (Kdel_int_elim tv_p tv);     [exact Logic.I | iFrame "Htv"].
                                         iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kloop_elim_normal. iNext.
                                         unfold I_tw, OutF_tw; iExists dom_t, work_t, tidx', open_t, mcnt_t, 0, true; iFrame "∗ #"; iPureIntro.
                                         exact (conj ltac:(unfold tidx'; lia) (conj (fun Heq_f => ltac:(unfold tidx'; lia))
                                                  (conj ltac:(unfold tidx'; lia) (conj Hld_t (conj Hib_dt (conj Hz0_dt
                                                  (conj Hlw_t (conj Hib_wt (conj Hmc_t (conj Hwkv_t (conj Hnzw_t
                                                  (conj Hop_t1 (conj Hop_teq (conj int_bound_0
                                                  (conj (fun H => ltac:(discriminate)) (fun H => ltac:(discriminate))))))))))))))))).
                                    ++++ (* `rcid >= 0`: `open = open - 1; dom_buf[tv] = zero; scan rcid` *)
                                         iIntros (Hrc_ge0) "Hrcid". apply bool_decide_eq_false in Hrc_ge0.
                                         destruct (Hreas tidx' Htidx'_rng ltac:(fold tlit tv; lia) ltac:(fold tlit tv; lia))
                                           as (Hrc_rng & Hg_rc & Htlit_in_rc & Hreas_rc).
                                         rewrite -Hrcid_eq in Hrc_rng, Hg_rc, Htlit_in_rc, Hreas_rc; fold tlit in Htlit_in_rc, Hreas_rc.
                                         set (roff := z_nth db.(l_cl_off) rcid 0).
                                         set (rlen := z_nth db.(l_cl_len) rcid 0).
                                         pose proof (dbwf_ccap_bnd _ _ _ Hdbwf).
                                         assert (Hlk_roff : db.(l_cl_off) !! Z.to_nat rcid = Some roff) by (apply lookup_lt_z_nth; lia).
                                         assert (Hlk_rlen : db.(l_cl_len) !! Z.to_nat rcid = Some rlen) by (apply lookup_lt_z_nth; lia).
                                         iStep (wp_stmt_op_local_const inc_tu _ "open"%pstring Bsub) with "Hopen";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_opt | exact int_bound_1 | exact Hib_opm1 | reflexivity |];
                                           iIntros "Hopen".
                                         iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpdm Hldm Hst Htv Hzero";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_dm |];
                                           iIntros "Hpdm Hldm Hst Htv Hzero".
                                         iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hrcid";
                                           [discriminate | reflexivity | reflexivity | lia | exact Hlk_roff |];
                                           iIntros (roff_p) "Hk Hst Hkst Hpoff Hloff Hrcid Hroff".
                                         iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hrcid";
                                           [discriminate | reflexivity | reflexivity | lia | exact Hlk_rlen |];
                                           iIntros (rlen_p) "Hk Hst Hkst Hplen Hllen Hrcid Hrlen".
                                         iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (rk_p) "Hrk".
                                         set (dom_0 := <[Z.to_nat tv := 0]> dom_t).
                                         assert (Hdom0_ok :
                                           Z.of_nat (length dom_0) = N + 1 /\
                                           List.Forall int_bound dom_0 /\
                                           z_nth dom_0 0 0 = 0 /\
                                           z_nth dom_0 tv 0 = 0 /\
                                           (forall v : Z, 1 <= v <= N -> z_nth dom_0 v 0 <> 0 -> In v (take (Z.to_nat mcnt_t) work_t)) /\
                                           (1 <= open_t - 1 /\ open_t - 1 = Z.of_nat (length (shrink_open_vars N dom_0))) /\
                                           (forall v : Z, 1 <= v <= N ->
                                              (z_nth dom_0 v 0 = 2 ->
                                               vlevel_of_core c v = blevel /\ assign_of_core c v <> 0 /\
                                               min_tpos <= vtrail_of_core c v < tidx') /\
                                              (z_nth dom_0 v 0 = 1 ->
                                               vlevel_of_core c v <> blevel /\ assign_of_core c v <> 0 /\
                                               In (shrink_false_lit c v) (shrink_other_lits c blevel cur_len lb)) /\
                                              (z_nth dom_0 v 0 = 0 \/ z_nth dom_0 v 0 = 1 \/ z_nth dom_0 v 0 = 2))).
                                         { unfold dom_0.
                                           refine (conj (ltac:(rewrite length_insert; exact Hld_t))
                                                    (conj (Forall_insert_Z _ _ _ _ Hib_dt int_bound_0)
                                                    (conj (ltac:(rewrite z_nth_insert_ne; [exact Hz0_dt | lia..]))
                                                    (conj (ltac:(apply z_nth_insert_eq; lia))
                                                    (conj (fun v Hv Hnz => ltac:(destruct (Z.eq_dec v tv) as [-> | Hne]; [rewrite z_nth_insert_eq in Hnz; lia | rewrite z_nth_insert_ne in Hnz; [exact (Hnzw_t v Hv Hnz) | lia..]]))
                                                    (conj (conj ltac:(lia) ltac:(rewrite shrink_open_vars_set0_len; [lia | exact Htv_b | exact Hld_t | exact Hdm_2])) _)))))).
                                           intros v Hv; destruct (Z.eq_dec v tv) as [-> | Hne].
                                           - rewrite z_nth_insert_eq; [|lia].
                                             exact (conj (fun H => ltac:(lia)) (conj (fun H => ltac:(lia)) (or_introl eq_refl))).
                                           - rewrite z_nth_insert_ne; [|lia..].
                                             destruct (Hdom_tw v Hv) as (Hp2 & Hp1 & Htri).
                                             refine (conj _ (conj Hp1 Htri)); intros Hv2.
                                             destruct (Hp2 Hv2) as (Hl_v & Ha_v & Hvt_v).
                                             assert (Hvt_ne : vtrail_of_core c v <> tidx').
                                             { intros Heq_vt.
                                               destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Ha_v) as [_ [Hvt_b Hvar_eq]].
                                               rewrite Heq_vt Hlk_tlit in Hvar_eq; injection Hvar_eq as Hvar_eq.
                                               apply (f_equal SatModel.lit_var) in Hvar_eq; fold tv in Hvar_eq.
                                               destruct (assign_of_core c v =? 1); unfold SatModel.lit_var in Hvar_eq; lia. }
                                             exact (conj Hl_v (conj Ha_v ltac:(unfold tidx' in *; lia))). }
                                         destruct Hdom0_ok as (Hld_0 & Hib_d0 & Hz0_d0 & Htv_d0 & Hnzw_0 & Hop_0 & Hdom0_p).
                                         iApply (wp_shrink_reason_loop _ [] _ this kp dom_p work_p rk_p rlen_p roff_p tv_p blvl_p wlim_p open_p mcnt_p fail_p two_p
                                                   blevel cur_len tidx' rcid roff rlen tv (open_t - 1) mcnt_t false c db lb dom_0 work_t
                                                   with "[$Hm_tw $Hrk $Hrlen $Hroff $Htv $Hblvl $Hwlim $Hopen $Hmcnt $Hfail $Htwo $Hst $Hk $Hpdm $Hpwk $Hldm $Hlwk $Hkst $Hplits $Hllits $Hpl $Hvlevel Hrcid Hdm Htlit Htidx Huip Hzero Hpr Hvreason Hptr Htrail Hpoff Hloff Hplen Hllen Hmint Hout_tw_r]");
                                           [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                            exact Hcwf | exact Hdbwf | lia | exact Hib_blvl | exact Htidx'_rng | reflexivity |
                                            exact Hrc_rng | exact Hg_rc | reflexivity | reflexivity |
                                            exact Htlit_in_rc | exact Hreas_rc |
                                            exact Hld_0 | exact Hib_d0 | exact Hz0_d0 | exact Htv_d0 |
                                            exact Hlw_t | exact Hib_wt | exact Hmc_t | exact Hwkv_t | exact Hnzw_0 |
                                            exact Hop_0 | exact Hdom0_p |].
                                         iIntros (dom' work' open' mcnt' fail'
                                           (Hld' & Hib_d' & Hz0_d' & Htv_d' & Hkeep2' & Hlw' & Hib_w' & Hmc' & Hwkv' & Hnzw' & Hop1' & Hopeq' & _ & Hdom_p' & Hfail0_q))
                                           "Hrk Hrlen Hroff Htv Hblvl Hwlim Hopen Hmcnt Hfail Htwo Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hplits Hllits Hpl Hvlevel".
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim rk_p rlen);     [exact Logic.I | iFrame "Hrk"].
                                         iApply (Kdel_int_elim rlen_p rlen);   [exact Logic.I | iFrame "Hrlen"].
                                         iApply (Kdel_int_elim roff_p roff);   [exact Logic.I | iFrame "Hroff"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply (Kdel_int_elim rcid_p rcid);   [exact Logic.I | iFrame "Hrcid"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply (Kdel_int_elim dm_p dm);       [exact Logic.I | iFrame "Hdm"].
                                         iApply (Kdel_int_elim tv_p tv);       [exact Logic.I | iFrame "Htv"].
                                         iApply (Kdel_int_elim tlit_p tlit);   [exact Logic.I | iFrame "Htlit"].
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kloop_elim_normal. iNext.
                                         unfold I_tw, OutF_tw; iExists dom', work', tidx', open', mcnt', 0, fail'; iFrame "∗ #"; iPureIntro.
                                         refine (conj ltac:(unfold tidx'; lia) (conj (fun Heq_f => ltac:(unfold tidx'; lia))
                                                  (conj ltac:(unfold tidx'; lia) (conj Hld' (conj Hib_d' (conj Hz0_d'
                                                  (conj Hlw' (conj Hib_w' (conj Hmc' (conj Hwkv' (conj Hnzw'
                                                  (conj Hop1' (conj Hopeq' (conj int_bound_0
                                                  (conj _ (fun _ Hbad => ltac:(congruence))))))))))))))))).
                                         intros Hf0 _; refine (conj Hdom_p' _).
                                         apply (shrink_resolve_step_entails_open F c db blevel cur_len tidx' rcid lb dom_t dom'
                                                  Hcwf Hdbwf Hld_t Hld' Htidx'_rng Hdm_2 ltac:(change (z_nth dom' tv 0 <> 2); lia)
                                                  (fun v Hv Hne Hv2 => Hkeep2' v Hv (eq_ind_r (fun x => x = 2) Hv2 (z_nth_insert_ne dom_t (SatModel.lit_var tlit) v 0 0 ltac:(lia) ltac:(lia) (not_eq_sym Hne))))
                                                  Hrc_rng Hg_rc (Hdb_ent rcid Hrc_rng Hg_rc) Hl0_ent
                                                  Htlit_in_rc Hreas_rc (Hfail0_q Hf0) Hent_tw).
                           *** (* `dm != 2`: `tv` is not an open block variable, step `tidx'` *)
                               iIntros (Hdm_ne2) "Hdm". apply bool_decide_eq_false in Hdm_ne2.
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim dm_p dm);     [exact Logic.I | iFrame "Hdm"].
                               iApply (Kdel_int_elim tv_p tv);     [exact Logic.I | iFrame "Htv"].
                               iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kloop_elim_normal. iNext.
                               unfold I_tw, OutF_tw; iExists dom_t, work_t, tidx', open_t, mcnt_t, 0, false; iFrame "∗ #"; iPureIntro.
                               refine (conj ltac:(unfold tidx'; lia) (conj (fun Heq_f => ltac:(unfold tidx'; lia))
                                        (conj ltac:(unfold tidx'; lia) (conj Hld_t (conj Hib_dt (conj Hz0_dt
                                        (conj Hlw_t (conj Hib_wt (conj Hmc_t (conj Hwkv_t (conj Hnzw_t
                                        (conj Hop_t1 (conj Hop_teq (conj int_bound_0
                                        (conj _ (fun _ Hbad => ltac:(congruence))))))))))))))))).
                               intros _ _; split; [|exact Hent_tw]; intros v Hv.
                               destruct (Hdom_tw v Hv) as (Hp2 & Hp1 & Htri).
                               refine (conj _ (conj Hp1 Htri)); intros Hv2.
                               destruct (Hp2 Hv2) as (Hl_v & Ha_v & Hvt_v).
                               assert (Hvt_ne : vtrail_of_core c v <> tidx').
                               { intros Heq_vt.
                                 destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Ha_v) as [_ [_ Hvar_eq]].
                                 rewrite Heq_vt Hlk_tlit in Hvar_eq; injection Hvar_eq as Hvar_eq.
                                 apply (f_equal SatModel.lit_var) in Hvar_eq; fold tv in Hvar_eq.
                                 assert (Heq_v : v = tv)
                                   by (destruct (assign_of_core c v =? 1); unfold SatModel.lit_var in Hvar_eq; lia).
                                 subst v; unfold dm in Hdm_ne2; congruence. }
                               exact (conj Hl_v (conj Ha_v ltac:(unfold tidx' in *; lia))).
                ** (* `tidx <= min_tpos` (`tidx = min_tpos`) in `S rem_t'` *)
                   apply bool_decide_eq_false_1 in Ht_gt.
                   assert (Ht_eq : tidx = min_tpos) by lia; subst tidx.
                   iExists false. iSplitR; [done|].
                   iApply (Hafter_tw dom_t work_t open_t mcnt_t uip_t fail_t
                             Hld_t Hib_dt Hz0_dt Hlw_t Hib_wt Hmc_t Hwkv_t Hnzw_t Hib_uip Huip_ok
                             with "[$Hm_tw $Htidx $Huip $Hfail $Hopen $Hmcnt $Hblvl $Hwlim $Htwo $Hzero $Hst $Hk $Hpdm $Hpwk $Hldm $Hlwk $Hkst $Hpl $Hvlevel $Hpr $Hvreason $Hptr $Htrail $Hpoff $Hloff $Hplen $Hllen $Hplits $Hllits Hmint Hout_tw_r]").
                   unfold OutF_tw; iFrame.
             ++ (* Establish initial `I_tw` at `tidx = mt + 1` *)
                unfold I_tw, OutF_tw.
                iExists dom_i, work_i, (mt + 1), open_i, (cur_len - 1), 0, false; iFrame "∗ #"; iPureIntro.
                refine (conj ltac:(lia) (conj (fun H => ltac:(discriminate)) (conj ltac:(lia)
                         (conj Hld_i (conj Hib_di (conj Hz0_di (conj Hlw_i (conj Hib_wi
                         (conj ltac:(lia) (conj Hwkv_i (conj Hnzw_i (conj ltac:(lia) (conj Hop_ov_i
                         (conj int_bound_0 (conj _ (fun _ Hbad => ltac:(congruence))))))))))))))))).
                intros _ _; split; [|exact Hent_i]; intros v Hv.
                destruct (Hdom_pi v Hv) as (Hp2 & Hp1 & Htri).
                refine (conj (fun Hv2 => let 'conj H1 (conj H2 H3) := Hp2 Hv2 in conj H1 (conj H2 ltac:(lia)))
                         (conj Hp1 Htri)).
          -- (* `block_cnt < 2`: nothing to shrink at `scan_i` *)
             iIntros (_) "Hbcnt".
             iApply (Hnext_scan lb dom work cur_len ltac:(lia) Hsinv Hld Hz_d Hlw Hib_w); iFrame "∗ #".
        * (* `scan_i >= cur_len` in `S rem_s'`: `return cur_len;` *)
          apply bool_decide_eq_false_1 in Hsi_lt.
          iExists false. iSplitR; [done|].
          unfold StaticCoreDb, PostQ_sh.
          iDestruct "Hstat" as "(Hlen & Hmv_l & Hm & Hku & Hl & Hts & Hp & He & Hpv & Hpp & Hpe & Hvals & Hvphase & Hvelim & Hnc & Hcc & Hnl & Hlc & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & HQ)".
          iStep wp_block_return_local_int with "Hclen"; [reflexivity | reflexivity |].
          iIntros (rp) "Hclen Hrp".
          iApply (Kdel_int_elim scani_p scan_i); [exact Logic.I | iFrame "Hscani"].
          iApply (Kdel_int_elim wlim_p (2 * N)); [exact Logic.I | iFrame "Hwlim"].
          iApply (Kdel_int_elim mv_p N);         [exact Logic.I | iFrame "Hmv_l"].
          iApply (Kdel_int_elim clen_p cur_len); [exact Logic.I | iFrame "Hclen"].
          iApply (Kdel_int_elim two_p 2);        [exact Logic.I | iFrame "Htwo"].
          iApply (Kdel_int_elim one_p 1);        [exact Logic.I | iFrame "Hone"].
          iApply (Kdel_int_elim zero_p 0);       [exact Logic.I | iFrame "Hzero"].
          iApply Kmeth_val_ret.
          iApply ("HQ" $! rp cur_len lb dom work
                    with "[%] Hst Hk Hpdm Hpwk Hldm Hlwk Hkst [Hm Hku Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl] [Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits] Hplb Hllb Hlen Hrp").
          -- refine (conj ltac:(lia) (conj (fun _ => Hcl_b) (conj (fun H => ltac:(lia))
                      (conj Hllb_c (conj Hib_c (conj Hld (conj Hz_d (conj Hlw (conj Hib_w
                      (conj Hz0_c (conj Hnd_c (conj Hent_c
                      (conj (Hvalid_from_inv cur_len lb ltac:(lia) Hllb_c Hz0_c Hlits_c)
                      (conj Hlits_c Hlvls_c)))))))))))))).
          -- unfold coreR; iFrame.
          -- unfold dbR; iFrame.
      + (* Establish initial `I_scan (S (Z.to_nat (len - 1)))` *)
        unfold I_scan, StaticCoreDb.
        iExists lb0, dom0, work0, 1, len; iFrame "∗ #"; iPureIntro.
        refine (conj ltac:(lia) (conj (fun H => ltac:(discriminate)) (conj ltac:(lia)
                 (conj _ (conj Hld0 (conj Hz_d0 (conj Hlw0 Hib_w0))))))).
        exact (conj ltac:(lia) (conj Hllb0 (conj Hib_lb0 (conj eq_refl
                 (conj Hnd0 (conj Hent0 (conj Hlits0 (fun _ => iff_refl _)))))))).
  Qed.

  (** `inc_activeR` wrapper `wp_inc_shrink_learnt_len` over `m_inc_shrink_learnt`: *)
  Theorem wp_inc_shrink_learnt_len
      (this len_p : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (len : Z) (Q : ptr -> epred) :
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
    len_p |-> primR Tint 1$m (Vint len) **
    (Forall (rp : ptr) (new_len : Z) (idt' : IncData),
       [| let lb' := idt'.(id_kd).(kd_heur).(l_learnt) in
          1 <= new_len <= len /\
          (2 <= len -> 2 <= new_len <= len) /\
          (len = 1 -> new_len = 1) /\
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
       len_p |-> primR Tint 1$m (Vint len) -*
       rp |-> primR Tint 1$m (Vint new_len) -*
       Q rp)
    |-- wp_method inc_tu m_inc_shrink_learnt [this; len_p] Q.
  Proof.
    intros kd0 c0 N lb0 Hnu0 Hlen_b Hv_l0 Hel_l0 Hlvl_l0 Hnd0 Hent0 Hlits0.
    iIntros "(_ & ([Hraw %Hact] & Hlen & HQ))".
    pose proof (iai_kernel  _ _ _ _ Hact) as Hkinv; fold kd0 in Hkinv.
    pose proof (iai_scratch _ _ _ _ Hact) as Hscwf; fold kd0 c0 N in Hscwf.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c0 in Hcwf.
    pose proof (kinv_heur _ _ Hkinv) as Hhwf; fold c0 N in Hhwf.
    pose proof (kinv_db   _ _ Hkinv) as Hdbwf; fold c0 N in Hdbwf.
    destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu0) as [_ [Hdb_ent Hreas0]].
    assert (Hl0_ent : forall l : Z, In l (level0_trail_lits c0) -> SatModel.entails (F_irred_of kd0) [l]).
    { intros l Hl V HV.
      unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf in HV;
        apply Forall_app in HV as [HV_u _];
        rewrite List.Forall_map List.Forall_forall in HV_u;
        exact (HV_u l Hl). }
    assert (Hreas_rc : forall idx : Z, 0 <= idx < c0.(kc_trail_sz) ->
      let lit := z_nth c0.(l_trail) idx 0 in
      let v   := SatModel.lit_var lit in
      0 < vlevel_of_core c0 v ->
      let rcid := vreason_of_core c0 v in
      0 <= rcid ->
      0 <= rcid < kd0.(kd_db).(kdb_num_clauses) /\
      z_nth kd0.(kd_db).(l_cl_garb) rcid 1 = 0 /\
      In lit (clause_of_db kd0.(kd_db) rcid) /\
      (forall q : Z, In q (clause_of_db kd0.(kd_db) rcid) -> q <> lit ->
         assign_of_core c0 q = -1 /\ vtrail_of_core c0 (SatModel.lit_var q) < idx)).
    { intros idx Hidx lit v Hd_pos rcid Hrc_ge0.
      pose proof (Hreas0 idx Hidx Hd_pos) as Hr_i; cbv zeta in Hr_i.
      fold c0 lit v rcid in Hr_i.
      replace (0 <=? rcid) with true in Hr_i
        by (symmetry; apply Z.leb_le; exact Hrc_ge0).
      exact Hr_i. }
    unfold inc_rawR, incCtrlR, incScratchR, kernel_rawR, heurR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & (Hrc & Hrng & Hnreph & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3) & (Hkst & Hcore & (Hcf & Hri & Hnr & Hnred & Hni & Hrr & Hbt & Hsc & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext))".
    iApply (wp_inc_shrink_learnt_len_raw
              this idt.(id_ctrl).(ic_kp) len_p
              idt.(id_scratch).(p_dom) idt.(id_scratch).(p_work) kd0.(kd_heur).(p_learnt)
              (F_irred_of kd0) len c0 kd0.(kd_db) lb0
              idt.(id_scratch).(l_dom) idt.(id_scratch).(l_work) Q
              Hcwf Hdbwf Hdb_ent Hl0_ent Hreas_rc Hlen_b
              (hwf_len_learnt _ _ Hhwf) (hwf_ib_learnt _ _ Hhwf)
              (iswf_len_dom _ _ Hscwf) (iswf_dom_zero _ _ Hscwf)
              (iswf_len_work _ _ Hscwf) (iswf_ib_work _ _ Hscwf)
              Hv_l0 Hel_l0 Hlvl_l0 Hnd0 Hent0 Hlits0
              with "[$Hst $Hk $Hpdm $Hpwk $Hldm $Hlwk $Hkst $Hcore $Hdb $Hplb $Hllb $Hlen Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnreph Hplm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hcf Hri Hnr Hnred Hni Hrr Hbt Hsc Hpvs Hpva Hpls Hlvs Hlva Hlls Hwatch Hocc Hext HQ]").
    iIntros (rp new_len lb' dom' work'
      (Hnl_b & Hnl_ge2 & Hnl_1 & Hllb' & Hib_lb' & Hld' & Hz_d' & Hlw' & Hib_w' & Hz0' & Hnd' & Hent' & Hval' & Hlits' & Hlvls'))
      "Hst Hk Hpdm Hpwk Hldm Hlwk Hkst Hcore Hdb Hplb Hllb Hlen Hrp".
    set (sc' := {| is_rephase_count := idt.(id_scratch).(is_rephase_count);
                   is_walk_rng      := idt.(id_scratch).(is_walk_rng);
                   is_next_rephase  := idt.(id_scratch).(is_next_rephase);
                   p_lmark := idt.(id_scratch).(p_lmark); l_lmark := idt.(id_scratch).(l_lmark);
                   p_work  := idt.(id_scratch).(p_work);  l_work  := work';
                   p_dom   := idt.(id_scratch).(p_dom);   l_dom   := dom';
                   p_bphs  := idt.(id_scratch).(p_bphs);  l_bphs  := idt.(id_scratch).(l_bphs);
                   p_gt    := idt.(id_scratch).(p_gt);    l_gt    := idt.(id_scratch).(l_gt);
                   p_g1    := idt.(id_scratch).(p_g1);    l_g1    := idt.(id_scratch).(l_g1);
                   p_g2    := idt.(id_scratch).(p_g2);    l_g2    := idt.(id_scratch).(l_g2);
                   p_g3    := idt.(id_scratch).(p_g3);    l_g3    := idt.(id_scratch).(l_g3) |}).
    set (h' := {| kh_conflicts     := kd0.(kd_heur).(kh_conflicts);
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
                  p_learnt := kd0.(kd_heur).(p_learnt); l_learnt := lb' |}).
    set (kd' := {| kd_core := c0; kd_heur := h'; kd_db := kd0.(kd_db);
                   kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |}).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig);
                    id_prot := idt.(id_prot); id_query := idt.(id_query);
                    id_scratch := sc'; id_kd := kd' |}).
    assert (Hscwf' : IncScratchWF N sc') by (destruct Hscwf; constructor; simpl; assumption).
    assert (Hhwf'  : HeurWF N h')        by (destruct Hhwf; constructor; simpl; assumption).
    assert (Hksem' : KernelSemInv (F_kernel_active idt) kd').
    { constructor; simpl; change (F_irred_of kd') with (F_irred_of idt.(id_kd));
        [exact (ksi_unsat _ _ (kinv_sem _ _ Hkinv)) |
         exact (ksi_active _ _ (kinv_sem _ _ Hkinv))]. }
    assert (Hkinv' : KernelInv (F_kernel_active idt') kd').
    { change (F_kernel_active idt') with (F_kernel_active idt).
      constructor; simpl;
        [exact Hcwf | exact Hhwf' | exact Hdbwf |
         exact (kinv_watch _ _ Hkinv) | exact (kinv_occ _ _ Hkinv) |
         exact (kinv_ext _ _ Hkinv) | exact Hksem']. }
    assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
    { destruct Hact; constructor; simpl;
        change (F_irred_of kd') with (F_irred_of idt.(id_kd)); assumption. }
    iApply ("HQ" $! rp new_len idt'
              with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnreph Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hcf Hri Hnr Hnred Hni Hrr Hbt Hsc Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb Hdb Hwatch Hocc Hext] Hlen Hrp").
    - simpl; refine (conj Hnl_b (conj Hnl_ge2 (conj Hnl_1 (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj Hz0' (conj Hnd' (conj Hent' (conj Hval' (conj Hlits' Hlvls')))))))))))))))))))))))))))).
    - unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact'.
  Qed.

End ShrinkLearntProof.

(* ========================================================================== *)
(** ** 5. Variable Instantiation Strengthening (`instantiate_round`)          *)
(* ========================================================================== *)

Section InstantiatePure.

  Fixpoint remove_first_Z (x : Z) (xs : list Z) : list Z :=
    match xs with
    | [] => []
    | y :: ys => if Z.eqb y x then ys else y :: remove_first_Z x ys
    end.

  Lemma remove_first_Z_incl (x : Z) (xs : list Z) :
    incl (remove_first_Z x xs) xs.
  Proof.
    induction xs as [|y ys IH]; simpl; [intros ? H; exact H|].
    destruct (Z.eqb y x); [intros z Hz; right; exact Hz | intros z [-> | Hz]; [left; reflexivity | right; exact (IH z Hz)]].
  Qed.

  Lemma remove_first_Z_in_len (x : Z) (xs : list Z) :
    In x xs ->
    length (remove_first_Z x xs) = (length xs - 1)%nat.
  Proof.
    induction xs as [|y ys IH]; simpl; [intros []|].
    destruct (Z.eqb_spec y x) as [-> | Hne].
    - intros _; lia.
    - intros [Heq | Hin]; [congruence | simpl; rewrite (IH Hin)].
      destruct ys; [inversion Hin | simpl; lia].
  Qed.

  Lemma remove_first_Z_in_neq (x y : Z) (xs : list Z) :
    In y xs ->
    y <> x ->
    In y (remove_first_Z x xs).
  Proof.
    induction xs as [|a xs IH]; simpl; [intros [] _|].
    intros [-> | Hin] Hne.
    - replace (y =? x) with false by (symmetry; apply Z.eqb_neq; exact Hne); left; reflexivity.
    - destruct (Z.eqb a x); [exact Hin | right; exact (IH Hin Hne)].
  Qed.

  Lemma remove_first_Z_snoc (x y : Z) (xs : list Z) :
    remove_first_Z x (xs ++ [y]) =
    if existsb (fun z => Z.eqb z x) xs
    then remove_first_Z x xs ++ [y]
    else if Z.eqb y x then xs else xs ++ [y].
  Proof.
    induction xs as [|a xs IH]; simpl; [destruct (Z.eqb y x); reflexivity|].
    destruct (Z.eqb a x); simpl; [reflexivity|].
    rewrite IH; destruct (existsb (fun z => Z.eqb z x) xs); [reflexivity | destruct (Z.eqb y x); reflexivity].
  Qed.

  Lemma remove_first_Z_dup_lookup (x : Z) (xs : list Z) (i1 i2 : nat) :
    i1 <> i2 ->
    xs !! i1 = Some x ->
    xs !! i2 = Some x ->
    In x (remove_first_Z x xs).
  Proof.
    revert i1 i2; induction xs as [|a xs IH]; intros [|i1] [|i2] Hne H1 H2; simpl in *.
    - discriminate.
    - discriminate.
    - discriminate.
    - discriminate.
    - congruence.
    - injection H1 as ->; rewrite Z.eqb_refl; exact (lookup_some_In xs i2 x H2).
    - injection H2 as ->; rewrite Z.eqb_refl; exact (lookup_some_In xs i1 x H1).
    - destruct (Z.eqb_spec a x) as [-> | Hax];
        [exact (lookup_some_In xs i1 x H1) | right; exact (IH i1 i2 ltac:(lia) H1 H2)].
  Qed.

  Lemma remove_first_Z_not_in (x : Z) (xs : list Z) :
    existsb (fun z => Z.eqb z x) xs = false ->
    remove_first_Z x xs = xs.
  Proof.
    induction xs as [|a xs IH]; [reflexivity|]; simpl.
    destruct (Z.eqb a x); simpl; [discriminate | intros H; f_equal; exact (IH H)].
  Qed.

  Lemma inst_strengthen_entails
      (F : SatModel.cnf) (c_i c_a c_p : CoreData) (db_i db_p : DbData)
      (cid off len idx cand_lit confl : Z) (pre_cf : bool) :
    let N := c_i.(kc_max_var) in
    CoreWF db_i.(kdb_num_clauses) c_i ->
    DbWF N (elim_of_core c_i) db_i ->
    c_i.(kc_level) = 0 ->
    0 <= cid < db_i.(kdb_num_clauses) ->
    z_nth db_i.(l_cl_garb) cid 1 = 0 ->
    off = z_nth db_i.(l_cl_off) cid 0 ->
    len = z_nth db_i.(l_cl_len) cid 0 ->
    3 <= len ->
    0 <= idx < len ->
    cand_lit = z_nth db_i.(l_db_lits) (off + idx) 0 ->
    (forall j : Z, 0 <= j < db_i.(kdb_num_clauses) ->
       z_nth db_i.(l_cl_garb) j 1 = 0 ->
       SatModel.entails F (clause_of_db db_i j)) ->
    (forall l : Z, In l (level0_trail_lits c_i) -> SatModel.entails F [l]) ->
    DbClausePerm db_i db_p ->
    Z.of_nat (length db_p.(l_db_lits)) = db_i.(kdb_lits_cap) ->
    (pre_cf = true -> db_p = db_i /\
       exists r : Z, 0 <= r < len /\ r <> idx /\
         let q := z_nth db_i.(l_db_lits) (off + r) 0 in
         (assign_of_core c_i q = 1 \/ q = cand_lit \/
          exists r0 : Z, 0 <= r0 < r /\ r0 <> idx /\ q = - z_nth db_i.(l_db_lits) (off + r0) 0)) ->
    (forall r : Z, 0 <= r < len -> r <> idx ->
       z_nth db_i.(l_db_lits) (off + r) 0 = cand_lit -> pre_cf = true) ->
    (pre_cf = false ->
       CoreWF db_p.(kdb_num_clauses) c_p /\
       DbWF c_p.(kc_max_var) (elim_of_core c_p) db_p /\
       PropTrailExt c_a db_i c_p /\
       0 <= confl < db_p.(kdb_num_clauses) /\
       z_nth db_p.(l_cl_garb) confl 1 = 0 /\
       List.Forall (fun l => assign_of_core c_p l = -1) (clause_of_db db_p confl) /\
       (forall t : Z, 0 <= t < c_a.(kc_trail_sz) ->
          (t < c_i.(kc_trail_sz) /\ z_nth c_a.(l_trail) t 0 = z_nth c_i.(l_trail) t 0) \/
          z_nth c_a.(l_trail) t 0 = cand_lit \/
          exists r : Z, 0 <= r < len /\ r <> idx /\
            z_nth c_a.(l_trail) t 0 = - z_nth db_i.(l_db_lits) (off + r) 0)) ->
    let cl_post  := clause_of_db db_p cid in
    let cl_short := remove_first_Z cand_lit cl_post in
    In cand_lit cl_post /\
    Z.of_nat (length cl_short) = len - 1 /\
    incl cl_short cl_post /\
    SatModel.entails F cl_short.
  Proof.
    intros N Hcwf_i Hdbwf_i Hlvl_i Hcid Hg_c Hoff_eq Hlen_eq Hlen_ge3 Hidx_b Hcand_eq
           Hdb_ent Hl0_ent Hperm Hll_p Hpre_t Hdup_pre Hpre_f cl_post cl_short.
    destruct (dbwf_active _ _ _ Hdbwf_i cid Hcid Hg_c) as [Hoff_ge [Hlen_b [Hend_le Hcl_valid]]].
    rewrite -Hoff_eq in Hoff_ge, Hend_le, Hcl_valid; rewrite -Hlen_eq in Hlen_b, Hend_le, Hcl_valid.
    rewrite List.Forall_forall in Hcl_valid.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_i); pose proof (dbwf_len_lits _ _ _ Hdbwf_i) as Hll_i.
    pose proof Hperm as (Hnc_eq & _ & _ & _ & Hoff_p_eq & Hlen_p_eq & _ & Hg_p_eq & Hcl_iff).
    destruct (Hcl_iff cid Hcid Hg_c) as [Hincl_ip Hincl_pi].
    assert (Hlk_cand_i : db_i.(l_db_lits) !! Z.to_nat (off + idx) = Some cand_lit)
      by (rewrite Hcand_eq; apply lookup_lt_z_nth; lia).
    assert (Hcand_in_i : In cand_lit (clause_of_db db_i cid)).
    { unfold clause_of_db; rewrite -Hoff_eq -Hlen_eq.
      exact (lookup_in_z_slice db_i.(l_db_lits) off len idx cand_lit Hoff_ge Hidx_b Hlk_cand_i). }
    assert (Hcand_in_p : In cand_lit cl_post) by exact (Hincl_ip cand_lit Hcand_in_i).
    assert (Hlen_post : length cl_post = Z.to_nat len).
    { unfold cl_post, clause_of_db.
      rewrite Hoff_p_eq Hlen_p_eq -Hoff_eq -Hlen_eq; apply z_slice_length; lia. }
    assert (Hlen_sh : Z.of_nat (length cl_short) = len - 1).
    { unfold cl_short; rewrite (remove_first_Z_in_len cand_lit cl_post Hcand_in_p) Hlen_post; lia. }
    refine (conj Hcand_in_p (conj Hlen_sh (conj (remove_first_Z_incl cand_lit cl_post) _))).
    (* Case split on whether `cand_lit` also occurs at some `r <> idx` in `clause_of_db db_i cid`: *)
    assert (Hdup_dec :
      (exists r : Z, 0 <= r < len /\ r <> idx /\ z_nth db_i.(l_db_lits) (off + r) 0 = cand_lit) \/
      (forall r : Z, 0 <= r < len -> r <> idx -> z_nth db_i.(l_db_lits) (off + r) 0 <> cand_lit)).
    { destruct (List.Exists_dec (fun rn : nat => Z.of_nat rn <> idx /\ z_nth db_i.(l_db_lits) (off + Z.of_nat rn) 0 = cand_lit)
                  (seq 0 (Z.to_nat len))) as [Hex | Hnex].
      - intros rn; destruct (Z.eq_dec (Z.of_nat rn) idx); [right; intros [Hbad _]; contradiction|].
        destruct (Z.eq_dec (z_nth db_i.(l_db_lits) (off + Z.of_nat rn) 0) cand_lit); [left; split; assumption | right; intros [_ Hbad]; contradiction].
      - apply List.Exists_exists in Hex as [rn [Hrn [Hne_r Heq_r]]]; apply in_seq in Hrn.
        left; exists (Z.of_nat rn); exact (conj ltac:(lia) (conj Hne_r Heq_r)).
      - right; intros r Hr Hne_r Heq_r; apply Hnex, List.Exists_exists.
        exists (Z.to_nat r); split; [apply in_seq; lia | rewrite Z2Nat.id; [exact (conj Hne_r Heq_r) | lia]]. }
    destruct Hdup_dec as [[r_dup [Hr_dup [Hne_dup Heq_dup]]] | Hno_dup].
    - (* Duplicate `cand_lit` in `db_i`: `pre_cf = true`, `db_p = db_i`, so `cand_lit` STILL in `cl_short`! *)
      pose proof (Hdup_pre r_dup Hr_dup Hne_dup Heq_dup) as Hcf_t.
      destruct (Hpre_t Hcf_t) as [-> _].
      assert (Hcand_in_sh : In cand_lit cl_short).
      { unfold cl_short, cl_post, clause_of_db, z_slice.
        rewrite -Hoff_eq -Hlen_eq.
        apply (remove_first_Z_dup_lookup cand_lit _ (Z.to_nat idx) (Z.to_nat r_dup) ltac:(lia)).
        - rewrite lookup_take_lt; [|lia]; rewrite lookup_drop.
          replace (Z.to_nat off + Z.to_nat idx)%nat with (Z.to_nat (off + idx)) by lia; exact Hlk_cand_i.
        - rewrite lookup_take_lt; [|lia]; rewrite lookup_drop.
          replace (Z.to_nat off + Z.to_nat r_dup)%nat with (Z.to_nat (off + r_dup)) by lia.
          rewrite -Heq_dup; apply lookup_lt_z_nth; lia. }
      intros V HV; pose proof (Hdb_ent cid Hcid Hg_c V HV) as Hsat_i.
      unfold SatModel.sat_clause in Hsat_i |- *;
        apply List.Exists_exists in Hsat_i as [x [Hx_in Hev_x]];
        apply List.Exists_exists; exists x; split; [|exact Hev_x].
      destruct (Z.eq_dec x cand_lit) as [-> | Hx_ne];
        [exact Hcand_in_sh | apply remove_first_Z_in_neq; [exact Hx_in | exact Hx_ne]].
    - (* Unique `cand_lit` at `idx`: every `r <> idx` is in `cl_short`! *)
      assert (Hoth_in_sh : forall r : Z, 0 <= r < len -> r <> idx ->
        In (z_nth db_i.(l_db_lits) (off + r) 0) cl_short).
      { intros r Hr Hne_r.
        set (qr := z_nth db_i.(l_db_lits) (off + r) 0).
        assert (Hlk_qr : db_i.(l_db_lits) !! Z.to_nat (off + r) = Some qr) by (apply lookup_lt_z_nth; lia).
        assert (Hqr_in_i : In qr (clause_of_db db_i cid))
          by (unfold clause_of_db; rewrite -Hoff_eq -Hlen_eq; exact (lookup_in_z_slice _ off len r qr Hoff_ge Hr Hlk_qr)).
        apply remove_first_Z_in_neq; [exact (Hincl_ip qr Hqr_in_i) | exact (Hno_dup r Hr Hne_r)]. }
      intros V HV.
      destruct (SatModel.eval_lit V cand_lit) eqn:Hev_cand.
      + (* `eval_lit V cand_lit = true` *)
        destruct pre_cf eqn:Hpcf.
        * (* `pre_cf = true`: level-0 true literal or tautologous pair in `cl_short` *)
          destruct (Hpre_t eq_refl) as [_ [r [Hr [Hne_r Hcases_r]]]].
          set (qr := z_nth db_i.(l_db_lits) (off + r) 0) in *.
          pose proof (Hoth_in_sh r Hr Hne_r) as Hqr_sh; fold qr in Hqr_sh.
          assert (Hqr_in_i : In qr (clause_of_db db_i cid))
            by (unfold clause_of_db; rewrite -Hoff_eq -Hlen_eq; apply (lookup_in_z_slice _ off len r qr Hoff_ge Hr); apply lookup_lt_z_nth; lia).
          destruct (Hcl_valid qr Hqr_in_i) as [Hv_qr _].
          destruct Hcases_r as [Ha1_qr | [Heq_cand | [r0 [Hr0 [Hne_r0 Heq_neg]]]]].
          -- pose proof (level0_true_in_trail_lits _ c_i qr Hcwf_i Hlvl_i Hv_qr Ha1_qr) as Hqr_l0.
             pose proof (Hl0_ent qr Hqr_l0 V HV) as Hs_qr.
             unfold SatModel.sat_clause in Hs_qr;
               apply List.Exists_exists in Hs_qr as [u [[Heq_u | []] Hev_qr]];
               rewrite -Heq_u in Hev_qr.
             unfold SatModel.sat_clause; apply List.Exists_exists; exists qr; exact (conj Hqr_sh Hev_qr).
          -- exfalso; exact (Hno_dup r Hr Hne_r Heq_cand).
          -- set (qr0 := z_nth db_i.(l_db_lits) (off + r0) 0) in *.
             pose proof (Hoth_in_sh r0 ltac:(lia) Hne_r0) as Hqr0_sh; fold qr0 in Hqr0_sh.
             assert (Hqr0_in_i : In qr0 (clause_of_db db_i cid))
               by (unfold clause_of_db; rewrite -Hoff_eq -Hlen_eq; apply (lookup_in_z_slice _ off len r0 qr0 Hoff_ge ltac:(lia)); apply lookup_lt_z_nth; lia).
             destruct (Hcl_valid qr0 Hqr0_in_i) as [Hv_qr0 _].
             unfold SatModel.sat_clause; apply List.Exists_exists.
             destruct (SatModel.eval_lit V qr0) eqn:Hev_qr0; [exists qr0; exact (conj Hqr0_sh Hev_qr0)|].
             exists qr; split; [exact Hqr_sh|].
             rewrite Heq_neg; pose proof (SatModel.eval_lit_neg V qr0 (proj1 Hv_qr0)) as Hneg0;
               unfold SatModel.lit_neg in Hneg0; rewrite Hneg0 Hev_qr0; reflexivity.
        * (* `pre_cf = false`: conflict `confl >= 0` refutes `V |= F /\ eval_lit V cand_lit = true /\ forall q in cl_short, eval_lit V q = false`! *)
          destruct (existsb (SatModel.eval_lit V) cl_short) eqn:Hex_sh.
          -- apply existsb_exists in Hex_sh as [q [Hq Hev_q]].
             unfold SatModel.sat_clause; apply List.Exists_exists; exists q; exact (conj Hq Hev_q).
          -- exfalso.
             destruct (Hpre_f eq_refl) as (Hcwf_p & Hdbwf_p & Hext_p & Hcf_rng & Hg_cf & Hall_f & Htr_a).
             assert (Hbase_true : forall t : Z, 0 <= t < c_a.(kc_trail_sz) ->
               SatModel.eval_lit V (z_nth c_a.(l_trail) t 0) = true).
             { intros t Ht; destruct (Htr_a t Ht) as [[Ht_lt ->] | [-> | [r [Hr [Hne_r ->]]]]].
               - destruct (cwf_trail_entries _ _ Hcwf_i t ltac:(lia)) as [ti [Hlk_ti [Hvti [_ [Ha_ti _]]]]].
                 pose proof (z_nth_lookup c_i.(l_trail) t 0 ti (proj1 Ht) Hlk_ti) as Hz_ti; rewrite Hz_ti.
                 pose proof (level0_true_in_trail_lits _ c_i ti Hcwf_i Hlvl_i Hvti Ha_ti) as Hti_l0.
                 pose proof (Hl0_ent ti Hti_l0 V HV) as Hs_ti.
                 unfold SatModel.sat_clause in Hs_ti;
                   apply List.Exists_exists in Hs_ti as [u [[Heq_u | []] Hev_ti]];
                   rewrite -Heq_u in Hev_ti; exact Hev_ti.
               - exact Hev_cand.
               - set (qr := z_nth db_i.(l_db_lits) (off + r) 0).
                 pose proof (Hoth_in_sh r Hr Hne_r) as Hqr_sh; fold qr in Hqr_sh.
                 assert (Hqr_in_i : In qr (clause_of_db db_i cid))
                   by (unfold clause_of_db; rewrite -Hoff_eq -Hlen_eq; apply (lookup_in_z_slice _ off len r qr Hoff_ge Hr); apply lookup_lt_z_nth; lia).
                 destruct (Hcl_valid qr Hqr_in_i) as [Hv_qr _].
                 assert (Hev_qr_f : SatModel.eval_lit V qr = false).
                 { destruct (SatModel.eval_lit V qr) eqn:Hev_qr; [|reflexivity].
                   assert (Hex_t : existsb (SatModel.eval_lit V) cl_short = true)
                     by (apply existsb_exists; exists qr; exact (conj Hqr_sh Hev_qr)).
                   congruence. }
                 pose proof (SatModel.eval_lit_neg V qr (proj1 Hv_qr)) as Hneg_r;
                   unfold SatModel.lit_neg in Hneg_r; rewrite Hneg_r Hev_qr_f; reflexivity. }
             exact (prop_trail_ext_conflict_unsat F V c_a c_p db_i db_p confl
                      HV Hcwf_p Hdbwf_p Hperm Hext_p Hdb_ent Hbase_true Hcf_rng Hg_cf Hall_f).
      + (* `eval_lit V cand_lit = false`: satisfied by some `x <> cand_lit` in `clause_of_db db_i cid` *)
        pose proof (Hdb_ent cid Hcid Hg_c V HV) as Hsat_i.
        unfold SatModel.sat_clause in Hsat_i |- *;
          apply List.Exists_exists in Hsat_i as [x [Hx_in Hev_x]];
          apply List.Exists_exists; exists x; split; [|exact Hev_x].
        assert (Hx_ne : x <> cand_lit) by (intros ->; congruence).
        exact (remove_first_Z_in_neq cand_lit x cl_post (Hincl_ip x Hx_in) Hx_ne).
  Qed.

  Lemma db_perm_level0_preserves_inv
      (F_orig : SatModel.cnf) (kd : KernelData)
      (c' : CoreData) (db' : DbData) (w' : WatchData) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_level) = 0 ->
    CoreWF db'.(kdb_num_clauses) c' ->
    c'.(kc_max_var) = kd.(kd_core).(kc_max_var) ->
    c'.(kc_unsat)   = false ->
    c'.(kc_level)   = 0 ->
    level0_trail_lits c' = level0_trail_lits kd.(kd_core) ->
    DbWF c'.(kc_max_var) (elim_of_core c') db' ->
    DbClausePerm kd.(kd_db) db' ->
    WatchWF c'.(kc_max_var) db'.(kdb_num_clauses) w' ->
    let kd' := {| kd_core := c'; kd_heur := kd.(kd_heur); kd_db := db';
                  kd_watch := w'; kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |} in
    KernelInv F_orig kd' /\
    InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd').
  Proof.
    intros Hinv Hnu Hlvl0 Hcwf' Hmv Hnu' Hlvl0' Hl0_eq Hdb' Hperm Hw' kd'.
    destruct Hperm as (Hnc & Hccap & Hnl & Hlcap & Hoff & Hlen & Hred & Hgarb & Hcl_incl).
    assert (Hcids_eq : active_irred_cids db' = active_irred_cids kd.(kd_db)).
    { unfold active_irred_cids; rewrite Hnc.
      apply filter_ext_in; intros j _.
      unfold clause_irred_b, clause_active_b; rewrite Hnc Hgarb Hred; reflexivity. }
    assert (Hu_eq : level0_unit_clauses c' = level0_unit_clauses kd.(kd_core))
      by (unfold level0_unit_clauses; rewrite Hl0_eq; reflexivity).
    assert (Heq : InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd')).
    { intros V; unfold F_irred_of, active_irred_clauses, SatModel.sat_cnf; simpl.
      rewrite Hu_eq Hcids_eq !Forall_app !List.Forall_map !List.Forall_forall; cbv beta.
      split; intros [HVu HVc]; (split; [exact HVu|]); intros j Hj;
        pose proof (HVc j Hj) as Hsj;
        unfold active_irred_cids in Hj; apply filter_In in Hj as [Hj_s Hj_irr];
        apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn;
        unfold clause_irred_b, clause_active_b in Hj_irr;
        apply andb_true_iff in Hj_irr as [Ha_tmp _]; apply andb_true_iff in Ha_tmp as [_ Hgj];
        apply Z.eqb_eq in Hgj;
        destruct (Hcl_incl (Z.of_nat jn) ltac:(lia) Hgj) as [Hi01 Hi10];
        unfold SatModel.sat_clause in Hsj |- *;
        apply List.Exists_exists in Hsj as [x [Hx Hev_x]];
        apply List.Exists_exists; exists x;
        [exact (conj (Hi01 x Hx) Hev_x) | exact (conj (Hi10 x Hx) Hev_x)]. }
    refine (conj _ Heq).
    constructor; simpl;
      [exact Hcwf' |
       rewrite Hmv; exact (kinv_heur _ _ Hinv) |
       exact Hdb' |
       exact Hw' |
       rewrite Hmv Hccap Hlcap; exact (kinv_occ _ _ Hinv) |
       rewrite Hmv; exact (kinv_ext _ _ Hinv) |].
    constructor; simpl; [rewrite Hnu'; discriminate|].
    intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv) Hnu) as [Hpre [Hdb_ent _]].
    change (level0_unit_clauses c' ++ active_irred_clauses db') with (F_irred_of kd').
    split; [exact (InprocessingModel.equiv_cnf_preserves_inv _ _ _ _ Hpre Heq)|].
    split; [|exact (reason_inv_level0 kd' Hcwf' Hlvl0')].
    intros j Hj Hgj; rewrite Hnc in Hj; rewrite Hgarb in Hgj.
    destruct (Hcl_incl j Hj Hgj) as [Hi01 _].
    intros V HV'; pose proof (Hdb_ent j Hj Hgj V (proj2 (Heq V) HV')) as Hsj.
    unfold SatModel.sat_clause in Hsj |- *;
      apply List.Exists_exists in Hsj as [x [Hx Hev_x]];
      apply List.Exists_exists; exists x; exact (conj (Hi01 x Hx) Hev_x).
  Qed.

  Lemma db_set_cl_pos_wf
      (N : Z) (elim_fn : SatModel.var -> bool) (db : DbData) (cid v : Z) :
    DbWF N elim_fn db ->
    int_bound v ->
    let db' :=
      {| kdb_num_clauses := db.(kdb_num_clauses);
         kdb_clause_cap  := db.(kdb_clause_cap);
         kdb_num_lits    := db.(kdb_num_lits);
         kdb_lits_cap    := db.(kdb_lits_cap);
         p_cl_off  := db.(p_cl_off);  l_cl_off  := db.(l_cl_off);
         p_cl_len  := db.(p_cl_len);  l_cl_len  := db.(l_cl_len);
         p_cl_red  := db.(p_cl_red);  l_cl_red  := db.(l_cl_red);
         p_cl_garb := db.(p_cl_garb); l_cl_garb := db.(l_cl_garb);
         p_cl_glue := db.(p_cl_glue); l_cl_glue := db.(l_cl_glue);
         p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := <[Z.to_nat cid := v]> db.(l_cl_pos);
         p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
         p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |} in
    DbWF N elim_fn db'.
  Proof.
    intros Hdb Hib db'; pose proof (dbwf_ib_pos _ _ _ Hdb) as Hib_pos.
    destruct Hdb; constructor; simpl; try assumption.
    - rewrite length_insert; assumption.
    - exact (Forall_insert_Z _ _ _ _ Hib_pos Hib).
  Qed.

  Definition InstAssumpInv
      (c_i : CoreData) (db_i : DbData)
      (off idx cand_lit j : Z) (c_j : CoreData) (pcf : bool) : Prop :=
    CoreWF db_i.(kdb_num_clauses) c_j /\
    c_j.(kc_max_var)         = c_i.(kc_max_var) /\
    c_j.(kc_unsat)           = false /\
    c_j.(kc_level)           = 1 /\
    c_j.(kc_eliminated_vars) = c_i.(kc_eliminated_vars) /\
    (forall u : Z, elim_of_core c_j u = elim_of_core c_i u) /\
    level0_trail_lits c_j    = level0_trail_lits c_i /\
    assign_of_core c_j cand_lit = 1 /\
    (forall r : Z, 0 <= r < j -> r <> idx ->
       z_nth db_i.(l_db_lits) (off + r) 0 = cand_lit -> pcf = true) /\
    (forall t : Z, 0 <= t < c_j.(kc_trail_sz) ->
       (t < c_i.(kc_trail_sz) /\ z_nth c_j.(l_trail) t 0 = z_nth c_i.(l_trail) t 0) \/
       z_nth c_j.(l_trail) t 0 = cand_lit \/
       exists r : Z, 0 <= r < j /\ r <> idx /\
         z_nth c_j.(l_trail) t 0 = - z_nth db_i.(l_db_lits) (off + r) 0) /\
    (pcf = true ->
       exists r : Z, 0 <= r < j /\ r <> idx /\
         let q := z_nth db_i.(l_db_lits) (off + r) 0 in
         (assign_of_core c_i q = 1 \/ q = cand_lit \/
          exists r0 : Z, 0 <= r0 < r /\ r0 <> idx /\
            q = - z_nth db_i.(l_db_lits) (off + r0) 0)).

  Lemma inst_assump_inv_init
      (c_i : CoreData) (db_i : DbData) (off idx cand_lit : Z) :
    CoreWF db_i.(kdb_num_clauses) c_i ->
    c_i.(kc_unsat) = false ->
    c_i.(kc_level) = 0 ->
    CdclModel.valid_lit_n c_i.(kc_max_var) cand_lit ->
    elim_of_core c_i (SatModel.lit_var cand_lit) = false ->
    assign_of_core c_i cand_lit = 0 ->
    InstAssumpInv c_i db_i off idx cand_lit 0
      (core_assign_lit (core_bump_level c_i) cand_lit (-1)) false.
  Proof.
    intros Hcwf Hnu Hlvl0 Hvc Helc Ha0.
    pose proof (core_decision_wf db_i.(kdb_num_clauses) c_i cand_lit Hcwf Hvc Helc Ha0) as Hcwf_dec.
    pose proof (cwf_unassigned_room _ _ _ Hcwf Hvc Helc Ha0) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
    pose proof (cwf_vars_bnd _ _ Hcwf); pose proof (cwf_len_vals _ _ Hcwf);
    pose proof (cwf_len_velim _ _ Hcwf).
    assert (Hl0 : level0_trail_lits (core_assign_lit (core_bump_level c_i) cand_lit (-1)) =
                  level0_trail_lits c_i)
      by exact (proj2 (proj2 (level0_bump_decide_neg_decisions db_i.(kdb_num_clauses) c_i cand_lit Hcwf Hlvl0 Hvc Helc Ha0))).
    assert (Ha_cand : assign_of_core (core_assign_lit (core_bump_level c_i) cand_lit (-1)) cand_lit = 1).
    { unfold assign_of_core, core_assign_lit, core_bump_level; simpl.
      destruct Hvc as [Hc_nz Hc_le].
      replace (cand_lit =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hc_nz).
      replace (Z.abs cand_lit <=? kc_max_var c_i) with true by (symmetry; apply Z.leb_le; lia).
      pose proof (CdclModel.model_lit_index_bounds c_i.(kc_max_var) cand_lit (conj Hc_nz Hc_le)).
      pose proof (CdclModel.model_lit_index_bounds c_i.(kc_max_var) (-cand_lit)
                    (CdclModel.valid_lit_n_neg _ _ (conj Hc_nz Hc_le))).
      pose proof (CdclModel.model_lit_index_neg_disjoint cand_lit Hc_nz).
      rewrite z_nth_insert_ne; [|lia..].
      rewrite z_nth_insert_eq; [reflexivity | lia]. }
    refine (conj Hcwf_dec (conj eq_refl (conj Hnu (conj ltac:(simpl; lia) (conj eq_refl
             (conj (fun _ => eq_refl)
             (conj Hl0 (conj Ha_cand (conj (fun r Hr => ltac:(lia)) (conj _ (fun Hb => ltac:(discriminate)))))))))))).
    intros t Ht; simpl in Ht |- *.
    destruct (Z.eq_dec t c_i.(kc_trail_sz)) as [-> | Hne].
    - right; left; rewrite z_nth_insert_eq; [reflexivity | lia].
    - left; split; [lia | rewrite z_nth_insert_ne; [reflexivity | lia..]].
  Qed.

  Lemma inst_assump_inv_skip
      (c_i : CoreData) (db_i : DbData) (off idx cand_lit j : Z)
      (c_j : CoreData) (pcf : bool) :
    0 <= j ->
    (j = idx \/ assign_of_core c_j (z_nth db_i.(l_db_lits) (off + j) 0) = -1) ->
    InstAssumpInv c_i db_i off idx cand_lit j c_j pcf ->
    InstAssumpInv c_i db_i off idx cand_lit (j + 1) c_j pcf.
  Proof.
    intros Hj_ge Hskip (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & Hdup & Htr & Hwit).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj _ (conj _ _)))))))))).
    - intros r Hr Hne Heq; destruct (Z.eq_dec r j) as [-> | Hlt].
      + destruct Hskip as [Hbad | Ha_m1]; [congruence | rewrite Heq H8 in Ha_m1; discriminate].
      + exact (Hdup r ltac:(lia) Hne Heq).
    - intros t Ht; destruct (Htr t Ht) as [Hc1 | [Hc2 | [r [Hr [Hne Hz]]]]];
        [left; exact Hc1 | right; left; exact Hc2 | right; right; exists r; exact (conj ltac:(lia) (conj Hne Hz))].
    - intros Hpt; destruct (Hwit Hpt) as [r [Hr Hrest]]; exists r; exact (conj ltac:(lia) Hrest).
  Qed.

  Lemma inst_assump_inv_true
      (c_i : CoreData) (db_i : DbData) (off idx cand_lit j : Z)
      (c_j : CoreData) (pcf : bool) :
    CoreWF db_i.(kdb_num_clauses) c_i ->
    0 <= j ->
    j <> idx ->
    CdclModel.valid_lit_n c_i.(kc_max_var) (z_nth db_i.(l_db_lits) (off + j) 0) ->
    assign_of_core c_j (z_nth db_i.(l_db_lits) (off + j) 0) = 1 ->
    InstAssumpInv c_i db_i off idx cand_lit j c_j pcf ->
    InstAssumpInv c_i db_i off idx cand_lit (j + 1) c_j true.
  Proof.
    intros Hcwf_i Hj_ge Hj_ne Hv_oth Ha_oth (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & Htr & _).
    set (oth := z_nth db_i.(l_db_lits) (off + j) 0) in *.
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8
             (conj (fun _ _ _ _ => eq_refl) (conj _ _)))))))))).
    - intros t Ht; destruct (Htr t Ht) as [Hc1 | [Hc2 | [r [Hr [Hne Hz]]]]];
        [left; exact Hc1 | right; left; exact Hc2 | right; right; exists r; exact (conj ltac:(lia) (conj Hne Hz))].
    - intros _; exists j; refine (conj ltac:(lia) (conj Hj_ne _)); fold oth.
      assert (Hv_noth : CdclModel.valid_lit_n c_j.(kc_max_var) (-oth))
        by (rewrite H2; exact (CdclModel.valid_lit_n_neg _ _ Hv_oth)).
      destruct (cwf_vals_sym _ _ H1 oth ltac:(rewrite H2; exact Hv_oth)) as [_ Hsy].
      assert (Ha_noth : assign_of_core c_j (-oth) = -1) by lia.
      destruct (cwf_false_lit_neg_on_trail _ c_j (-oth) H1 Hv_noth Ha_noth) as [t [Ht Hzt]].
      replace (- - oth) with oth in Hzt by lia.
      destruct (Htr t Ht) as [[Ht_i Hz_i] | [Hz_c | [r0 [Hr0 [Hne0 Hz_r0]]]]].
      + left; destruct (cwf_trail_entries _ _ Hcwf_i t ltac:(lia)) as [ti [Hlk_ti [_ [_ [Ha_ti _]]]]].
        pose proof (z_nth_lookup c_i.(l_trail) t 0 ti (proj1 Ht) Hlk_ti) as Hz_ti.
        replace oth with ti by congruence; exact Ha_ti.
      + right; left; congruence.
      + right; right; exists r0; refine (conj Hr0 (conj Hne0 _)); congruence.
  Qed.

  Lemma inst_assump_inv_open
      (c_i : CoreData) (db_i : DbData) (off idx cand_lit j : Z)
      (c_j : CoreData) (pcf : bool) :
    0 <= j ->
    j <> idx ->
    CdclModel.valid_lit_n c_i.(kc_max_var) (z_nth db_i.(l_db_lits) (off + j) 0) ->
    elim_of_core c_i (SatModel.lit_var (z_nth db_i.(l_db_lits) (off + j) 0)) = false ->
    assign_of_core c_j (z_nth db_i.(l_db_lits) (off + j) 0) = 0 ->
    InstAssumpInv c_i db_i off idx cand_lit j c_j pcf ->
    CdclModel.valid_lit_n c_i.(kc_max_var) cand_lit ->
    let oth := z_nth db_i.(l_db_lits) (off + j) 0 in
    CoreWF db_i.(kdb_num_clauses) (core_assign_lit c_j (-oth) (-1)) /\
    InstAssumpInv c_i db_i off idx cand_lit (j + 1) (core_assign_lit c_j (-oth) (-1)) pcf.
  Proof.
    intros Hj_ge Hj_ne Hv_oth Hel_oth Ha_oth
           (Hcwf_j & Hmv_j & Hnu_j & Hlvl_j & Hev_j & Hel_j & Hl0_j & Ha_cand & Hdup & Htr & Hwit)
           Hv_cand oth.
    fold oth in Hv_oth, Hel_oth, Ha_oth.
    assert (Hv_noth : CdclModel.valid_lit_n c_j.(kc_max_var) (-oth))
      by (rewrite Hmv_j; exact (CdclModel.valid_lit_n_neg _ _ Hv_oth)).
    assert (Hel_noth : elim_of_core c_j (SatModel.lit_var (-oth)) = false)
      by (rewrite SatModel.lit_var_neg (Hel_j _); exact Hel_oth).
    destruct (cwf_vals_sym _ _ Hcwf_j oth ltac:(rewrite Hmv_j; exact Hv_oth)) as [_ Hsy].
    assert (Ha_noth : assign_of_core c_j (-oth) = 0) by lia.
    pose proof (core_assign_lit_wf _ c_j (-oth) (-1) Hcwf_j Hv_noth Hel_noth Ha_noth (or_introl eq_refl)) as Hcwf_n.
    pose proof (cwf_unassigned_room _ _ _ Hcwf_j Hv_noth Hel_noth Ha_noth) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf_j); pose proof (cwf_len_trail _ _ Hcwf_j);
    pose proof (cwf_vars_bnd _ _ Hcwf_j); pose proof (cwf_len_vals _ _ Hcwf_j);
    pose proof (cwf_len_velim _ _ Hcwf_j).
    assert (Hl0_n : level0_trail_lits (core_assign_lit c_j (-oth) (-1)) = level0_trail_lits c_i)
      by (rewrite (level0_trail_lits_assign_pos_level _ c_j (-oth) (-1) Hcwf_j ltac:(lia) Hv_noth Hel_noth Ha_noth); exact Hl0_j).
    assert (Ha_cand_n : assign_of_core (core_assign_lit c_j (-oth) (-1)) cand_lit = 1).
    { assert (Hvar_ne : SatModel.lit_var cand_lit <> SatModel.lit_var oth).
      { intros Hveq; destruct (InprocessingModel.lit_var_eq_cases cand_lit oth (proj1 Hv_cand) (proj1 Hv_oth) Hveq)
          as [Heqo | Heqo]; [congruence | rewrite Heqo in Ha_cand; lia]. }
      assert (Hv_cj : CdclModel.valid_lit_n c_j.(kc_max_var) cand_lit) by (rewrite Hmv_j; exact Hv_cand).
      unfold assign_of_core in Ha_cand |- *; unfold core_assign_lit; simpl.
      destruct Hv_cj as [Hc_nz Hc_le].
      replace (cand_lit =? 0) with false in Ha_cand |- * by (symmetry; apply Z.eqb_neq; exact Hc_nz).
      replace (Z.abs cand_lit <=? kc_max_var c_j) with true in Ha_cand |- * by (symmetry; apply Z.leb_le; lia).
      pose proof (CdclModel.model_lit_index_bounds c_j.(kc_max_var) cand_lit (conj Hc_nz Hc_le)).
      pose proof (CdclModel.model_lit_index_bounds c_j.(kc_max_var) (-oth) Hv_noth).
      pose proof (CdclModel.model_lit_index_bounds c_j.(kc_max_var) (- - oth)
                    (CdclModel.valid_lit_n_neg _ _ Hv_noth)).
      assert (Hs1 : CdclModel.model_lit_index cand_lit <> CdclModel.model_lit_index (- - oth)).
      { intros Heq; apply Hvar_ne; pose proof (CdclModel.model_lit_index_inj cand_lit (- - oth) Hc_nz ltac:(destruct Hv_oth; lia) Heq); unfold SatModel.lit_var; lia. }
      assert (Hs2 : CdclModel.model_lit_index cand_lit <> CdclModel.model_lit_index (-oth)).
      { intros Heq; apply Hvar_ne; pose proof (CdclModel.model_lit_index_inj cand_lit (-oth) Hc_nz (proj1 Hv_noth) Heq) as Heqo; rewrite Heqo; apply SatModel.lit_var_neg. }
      rewrite z_nth_insert_ne; [|lia..].
      rewrite z_nth_insert_ne; [exact Ha_cand | lia..]. }
    split; [exact Hcwf_n|].
    refine (conj Hcwf_n (conj Hmv_j (conj Hnu_j (conj Hlvl_j (conj Hev_j
             (conj Hel_j
             (conj Hl0_n (conj Ha_cand_n (conj _ (conj _ _)))))))))).
    - intros r Hr Hne Heq; destruct (Z.eq_dec r j) as [-> | Hlt].
      + exfalso; fold oth in Heq; congruence.
      + exact (Hdup r ltac:(lia) Hne Heq).
    - intros t Ht; simpl in Ht |- *.
      destruct (Z.eq_dec t c_j.(kc_trail_sz)) as [-> | Hne].
      + right; right; exists j; refine (conj ltac:(lia) (conj Hj_ne _));
          rewrite z_nth_insert_eq; [reflexivity | lia].
      + rewrite z_nth_insert_ne; [|lia..].
        destruct (Htr t ltac:(lia)) as [Hc1 | [Hc2 | [r [Hr [Hner Hz]]]]];
          [left; exact Hc1 | right; left; exact Hc2 | right; right; exists r; exact (conj ltac:(lia) (conj Hner Hz))].
    - intros Hpt; destruct (Hwit Hpt) as [r [Hr Hrest]]; exists r; exact (conj ltac:(lia) Hrest).
  Qed.

  Definition InstCompactInv
      (orig_lits : list Z) (lcap off cand_lit r w : Z)
      (skipped : bool) (lits_r : list Z) : Prop :=
    0 <= r /\
    skipped = existsb (fun z => Z.eqb z cand_lit) (z_slice orig_lits off r) /\
    w = (if skipped then r - 1 else r) /\
    0 <= w <= r /\
    z_slice lits_r off w = remove_first_Z cand_lit (z_slice orig_lits off r) /\
    Z.of_nat (length lits_r) = lcap /\
    List.Forall int_bound lits_r /\
    (forall idx_out : Z, (0 <= idx_out < off \/ off + w <= idx_out < lcap) ->
       lits_r !! Z.to_nat idx_out = orig_lits !! Z.to_nat idx_out).

  Lemma inst_compact_inv_init
      (orig_lits : list Z) (lcap off cand_lit : Z) :
    Z.of_nat (length orig_lits) = lcap ->
    List.Forall int_bound orig_lits ->
    InstCompactInv orig_lits lcap off cand_lit 0 0 false orig_lits.
  Proof.
    intros Hlen Hib.
    unfold InstCompactInv; rewrite !z_slice_0; simpl.
    refine (conj ltac:(lia) (conj eq_refl (conj eq_refl (conj ltac:(lia)
             (conj eq_refl (conj Hlen (conj Hib (fun _ _ => eq_refl)))))))).
  Qed.

  Lemma inst_compact_inv_skip
      (orig_lits : list Z) (lcap off cand_lit r w : Z) (lits_r : list Z) :
    0 <= off ->
    orig_lits !! Z.to_nat (off + r) = Some cand_lit ->
    InstCompactInv orig_lits lcap off cand_lit r w false lits_r ->
    InstCompactInv orig_lits lcap off cand_lit (r + 1) w true lits_r.
  Proof.
    intros Hoff Hlk (Hr_ge & Hsk & Hw & Hw_b & Hsl & Hlen & Hib & Hout).
    simpl in Hw; symmetry in Hsk; unfold InstCompactInv; simpl.
    pose proof (z_slice_snoc orig_lits off r cand_lit Hoff Hr_ge Hlk) as Hsnoc.
    refine (conj ltac:(lia) (conj _ (conj ltac:(lia) (conj ltac:(lia)
             (conj _ (conj Hlen (conj Hib Hout))))))).
    - rewrite Hsnoc existsb_app Hsk /= Z.eqb_refl; reflexivity.
    - rewrite Hsnoc remove_first_Z_snoc Hsk Z.eqb_refl Hsl (remove_first_Z_not_in _ _ Hsk); reflexivity.
  Qed.

  Lemma inst_compact_inv_write
      (orig_lits : list Z) (lcap off cand_lit r w keep_l : Z)
      (skipped : bool) (lits_r : list Z) :
    0 <= off ->
    off + r < lcap ->
    int_bound keep_l ->
    orig_lits !! Z.to_nat (off + r) = Some keep_l ->
    (skipped = true \/ keep_l <> cand_lit) ->
    InstCompactInv orig_lits lcap off cand_lit r w skipped lits_r ->
    InstCompactInv orig_lits lcap off cand_lit (r + 1) (w + 1) skipped
      (<[Z.to_nat (off + w) := keep_l]> lits_r).
  Proof.
    intros Hoff Hr_lt Hib_k Hlk Hkeep (Hr_ge & Hsk & Hw & Hw_b & Hsl & Hlen & Hib & Hout).
    unfold InstCompactInv.
    pose proof (z_slice_snoc orig_lits off r keep_l Hoff Hr_ge Hlk) as Hsnoc.
    set (lits_n := <[Z.to_nat (off + w) := keep_l]> lits_r).
    assert (Hsl_n : z_slice lits_n off (w + 1) = z_slice lits_r off w ++ [keep_l]).
    { unfold lits_n.
      rewrite (z_slice_snoc (<[Z.to_nat (off + w) := keep_l]> lits_r) off w keep_l Hoff (proj1 Hw_b));
        [|apply list_lookup_insert_eq; lia].
      rewrite (z_slice_insert_outside lits_r off w (off + w) keep_l Hoff (proj1 Hw_b) ltac:(lia) ltac:(lia)).
      reflexivity. }
    refine (conj ltac:(lia) (conj _ (conj _ (conj _ (conj _
             (conj (ltac:(unfold lits_n; rewrite length_insert; exact Hlen))
             (conj (Forall_insert_Z _ _ _ _ Hib Hib_k) _))))))).
    - rewrite Hsnoc existsb_app -Hsk /=.
      destruct skipped; [reflexivity | destruct Hkeep as [Hbad | Hne]; [discriminate|]].
      replace (keep_l =? cand_lit) with false by (symmetry; apply Z.eqb_neq; exact Hne); reflexivity.
    - destruct skipped; lia.
    - destruct skipped; lia.
    - rewrite Hsl_n Hsnoc remove_first_Z_snoc -Hsk Hsl.
      destruct skipped; [reflexivity|].
      destruct Hkeep as [Hbad | Hne]; [discriminate|].
      replace (keep_l =? cand_lit) with false by (symmetry; apply Z.eqb_neq; exact Hne).
      rewrite (remove_first_Z_not_in _ _ (eq_sym Hsk)); reflexivity.
    - intros idx_out Hbd; unfold lits_n; rewrite list_lookup_insert_ne;
        [apply Hout; lia | lia].
  Qed.

  Lemma inst_compact_inv_end
      (orig_lits : list Z) (lcap off len cand_lit w : Z)
      (skipped : bool) (lits_end : list Z) :
    In cand_lit (z_slice orig_lits off len) ->
    InstCompactInv orig_lits lcap off cand_lit len w skipped lits_end ->
    w = len - 1 /\
    z_slice lits_end off (len - 1) = remove_first_Z cand_lit (z_slice orig_lits off len) /\
    Z.of_nat (length lits_end) = lcap /\
    List.Forall int_bound lits_end /\
    (forall idx_out : Z, (0 <= idx_out < off \/ off + (len - 1) <= idx_out < lcap) ->
       lits_end !! Z.to_nat idx_out = orig_lits !! Z.to_nat idx_out).
  Proof.
    intros Hin (_ & Hsk & Hw & _ & Hsl & Hlen & Hib & Hout).
    assert (Hex : existsb (fun z => Z.eqb z cand_lit) (z_slice orig_lits off len) = true)
      by (apply existsb_exists; exists cand_lit; exact (conj Hin (Z.eqb_refl _))).
    rewrite Hex in Hsk; subst skipped; subst w.
    exact (conj eq_refl (conj Hsl (conj Hlen (conj Hib Hout)))).
  Qed.

End InstantiatePure.

Section InstantiateRoundProof.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Theorem wp_inc_instantiate_round (this : ptr)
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
    |-- wp_method inc_tu m_inc_instantiate [this] Q.
  Proof.
    set (N   := idt.(id_kd).(kd_core).(kc_max_var)).
    set (kp  := idt.(id_ctrl).(ic_kp)).
    set (pu0 := idt.(id_ctrl).(ic_perm_unsat)).
    set (al0 := idt.(id_ctrl).(ic_assump_level)).
    set (F0  := F_kernel_active idt).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_inst := Qp) end.
    unfold m_inc_instantiate.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & (_ & ([Hraw0 %Hact0] & HQ)))".
    pose proof (iai_kernel  _ _ _ _ Hact0) as Hinv0; fold F0 in Hinv0.
    pose proof (iai_scratch _ _ _ _ Hact0) as Hscwf0; fold N in Hscwf0.
    pose proof (iai_perm_sync _ _ _ _ Hact0) as Hsync_pu0; fold pu0 in Hsync_pu0.
    assert (Hsync_ku0 : idt.(id_kd).(kd_core).(kc_unsat) = false -> pu0 = false).
    { intros Hnu0; destruct pu0 eqn:Hp0; [pose proof (Hsync_pu0 eq_refl); congruence | reflexivity]. }
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hinv0)) as HN_b; fold N in HN_b.
    iEval (unfold inc_rawR, incCtrlR) in "Hraw0".
    iDestruct "Hraw0" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & Hkraw0)".
    fold kp pu0 al0.
    (* 1. `simplify_root();` *)
    iApply (wp_stmt_inc_mcall0_void _ fn_inc_simplify_root m_inc_simplify_root _ _ this 1
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu0) **
               this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al0) **
               kernel_rawR kp 1 idt.(id_kd))
              (Exists (pu1 : bool) (al1 : Z) (kd1 : KernelData),
                 [| KernelInv F0 kd1 /\
                    kd1.(kd_core).(kc_max_var) = N /\
                    kd1.(kd_heur) = idt.(id_kd).(kd_heur) /\
                    kd1.(kd_occ)  = idt.(id_kd).(kd_occ) /\
                    kd1.(kd_ext)  = idt.(id_kd).(kd_ext) /\
                    (forall u : Z, elim_of_core kd1.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) /\
                    (idt.(id_kd).(kd_core).(kc_unsat) = true -> pu1 = true /\ al1 = al0 /\ kd1 = idt.(id_kd)) /\
                    (idt.(id_kd).(kd_core).(kc_unsat) = false -> al1 = 0 /\ kd1.(kd_core).(kc_level) = 0) /\
                    (kd1.(kd_core).(kc_unsat) = true -> pu1 = true /\ SatModel.unsatisfiable F0) /\
                    (kd1.(kd_core).(kc_unsat) = false ->
                     idt.(id_kd).(kd_core).(kc_unsat) = false /\
                     pu1 = false /\ al1 = 0 /\ kd1.(kd_core).(kc_level) = 0 /\
                     InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd1)) |] **
                 this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                 this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu1) **
                 this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al1) **
                 kernel_rawR kp 1 kd1)
              with "[$Hmod $Hst $Hk $Hpu $Hal $Hkraw0 Hvc Hac Horig Hprot Hqry Hscr HQ]");
      [reflexivity | exact m_inc_simplify_root_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & (Hk & Hpu & Hal & Hkraw0) & HQm)".
      iApply (wp_inc_simplify_root_raw this kp F0 pu0 al0 idt.(id_kd) Qm Hinv0 Hsync_pu0 Hsync_ku0
                with "[$Hst $Hk $Hpu $Hal $Hkraw0 HQm]").
      iIntros (rp pu1 al1 kd1 Hp1) "Hst Hk Hpu Hal Hkraw1 Hrp".
      iApply ("HQm" with "[$Hst $Hk $Hpu $Hal $Hkraw1] Hrp"); iPureIntro; exact Hp1. }
    iIntros "(%pu1 & %al1 & %kd1 & (%Hinv1 & %Hmv1 & %Hh1 & %Ho1 & %He1 & %Hel1 & %Hu0_1 & %Hal_1 & %Hu1 & %Hnu1) & Hst & Hk & Hpu & Hal & Hkraw1)".
    (* 2. `bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
    iEval (unfold kernel_rawR, coreR) in "Hkraw1".
    iDestruct "Hkraw1" as "(Hkst & (Hm & Hku & Hc_rest1) & Hheur1 & Hdb1 & Hwatch1 & Hocc1 & Hext1)".
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
      iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ kd1.(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool kd1.(kd_core).(kc_unsat))))
      with "Hku0";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - (* `ku0 == true`: early UNSAT exit *)
      iIntros (Hku1_t) "Hku0".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      assert (Hact_u : IncActiveInv F_Added C_pending CB_pending (idt_set_unsat_kd_sc idt al1 idt.(id_scratch) kd1)).
      { destruct (idt.(id_kd).(kd_core).(kc_unsat)) eqn:Hi0u.
        - destruct (Hu0_1 eq_refl) as [_ [-> ->]].
          exact (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt Hact0 Hi0u).
        - destruct (Hal_1 eq_refl) as [-> Hlvl1_u].
          exact (active_unsat_kd_preserves_inv F_Added C_pending CB_pending idt idt.(id_scratch) kd1
                   Hact0 (Hsync_ku0 eq_refl) Hinv1 Hmv1 Hku1_t Hlvl1_u Hscwf0). }
      unfold PostQ_inst.
      iApply ("HQ" $! rp (idt_set_unsat_kd_sc idt al1 idt.(id_scratch) kd1)
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_rest1 Hheur1 Hdb1 Hwatch1 Hocc1 Hext1] Hrp").
      + simpl; rewrite Hh1; refine (conj Hmv1 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj (fun _ => conj eq_refl Hku1_t)
                 (fun Hbad => ltac:(congruence))))))))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u.
    - (* `ku0 == false`: active root-level state `kd1` *)
      iIntros (Hku1_f) "Hku0".
      destruct (Hnu1 Hku1_f) as [Hku0_f [-> [-> [Hlvl1_0 Heq1]]]].
      assert (Hpu0_f : pu0 = false) by exact (Hsync_ku0 Hku0_f).
      (* `int two = 2; int budget = 128; int nc = k->num_clauses; int cid = 0;` *)
      assert (Hib_128 : int_bound 128) by (unfold int_bound; lia).
      iApply (wp_decl_int_const inc_tu); [exact int_bound_2|]; iIntros (two_p) "Htwo".
      iApply (wp_decl_int_const inc_tu); [exact Hib_128|];     iIntros (bud_p) "Hbud".
      set (NC := kd1.(kd_db).(kdb_num_clauses)).
      pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hinv1)) as Hnc1_b; fold NC in Hnc1_b.
      pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hinv1)) as Hcc1_b.
      assert (Hib_nc : int_bound NC) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iEval (unfold dbR) in "Hdb1".
      iDestruct "Hdb1" as "(Hnc1 & Hdb_rest1)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc1"; [reflexivity|];
        iIntros (nc_p) "Hk Hst Hkst Hnc1 Hnc_l".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (cid_p) "Hcid".
      iAssert (kernel_rawR kp 1 kd1)
        with "[Hkst Hm Hku Hc_rest1 Hheur1 Hnc1 Hdb_rest1 Hwatch1 Hocc1 Hext1]" as "Hkraw1".
      { unfold kernel_rawR, coreR, dbR; iFrame. }
      set (OutF_inst :=
        (ku0_p |-> primR Tbool 1$m (Vbool false) **
         this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
         this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
         this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
         this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
         incOrigR this 1 idt.(id_orig) **
         incProtR this 1 idt.(id_prot) **
         incQueryR this 1 idt.(id_query) **
         incScratchR this 1 idt.(id_scratch) **
         PostQ_inst)%I).
      set (I_cid := fun (rem_c : nat) =>
        (Exists (kd_c : KernelData) (cid budget : Z),
           [| 0 <= cid <= NC /\
              (rem_c = 0%nat -> cid = NC) /\
              NC - cid < Z.of_nat rem_c /\
              0 <= budget <= 128 /\
              KernelInv F0 kd_c /\
              InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_c) /\
              kd_c.(kd_core).(kc_max_var) = N /\
              kd_c.(kd_core).(kc_unsat)   = false /\
              kd_c.(kd_core).(kc_level)   = 0 /\
              kd_c.(kd_db).(kdb_num_clauses) = NC /\
              (forall u : Z, elim_of_core kd_c.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) /\
              kd_c.(kd_heur) = idt.(id_kd).(kd_heur) /\
              kd_c.(kd_occ)  = idt.(id_kd).(kd_occ) /\
              kd_c.(kd_ext)  = idt.(id_kd).(kd_ext) |] **
           denoteModule inc_tu **
           cid_p |-> primR Tint 1$m (Vint cid) **
           nc_p  |-> primR Tint 1$m (Vint NC) **
           bud_p |-> primR Tint 1$m (Vint budget) **
           two_p |-> primR Tint 1$m (Vint 2) **
           this  |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
           kernel_rawR kp 1 kd_c **
           OutF_inst)%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ [] _ I_cid (S (Z.to_nat NC))
                with "[Hcid Hnc_l Hbud Htwo Hst Hk Hkraw1 Hku0 Hvc Hpu Hac Hal Horig Hprot Hqry Hscr HQ]").
      + (* `rem_c = 0` (`cid = NC`): exit outer loop *)
        unfold I_cid, OutF_inst, PostQ_inst.
        iDestruct 1 as (kd_c cid budget (Hcid_b & Hcid0 & _ & _ & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & _ & Hel_c & Hh_c & _ & He_c))
          "(#Hm_c & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkraw_c & Hku0 & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & HQ)".
        pose proof (Hcid0 eq_refl) as ->.
        iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 NC NC false)
          with "Hcid Hnc_l";
          [reflexivity | reflexivity | exact Hib_nc | exact Hib_nc | solve_cmp |].
        iIntros (ft_c Hft_c) "[Hcid Hnc_l]". iSplitR; [done|].
        iApply wp_block_nil.
        iApply (Kdel_int_elim cid_p NC);     [exact Logic.I | iFrame "Hcid"].
        iApply (Kdel_int_elim nc_p NC);      [exact Logic.I | iFrame "Hnc_l"].
        iApply (Kdel_int_elim bud_p budget); [exact Logic.I | iFrame "Hbud"].
        iApply (Kdel_int_elim two_p 2);      [exact Logic.I | iFrame "Htwo"].
        iApply (Kdel_bool_elim ku0_p false); [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
        pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                      idt idt.(id_scratch) kd_c Hact0 Hpu0_f Hku0_f Hinv_c
                      Hmv_c Hnu_c Hlvl_c
                      (fun u Hu Hpu => eq_trans (Hel_c u) (Hp2_0 Hpu0_f Hku0_f u Hu Hpu))
                      He_c Hscwf0 Heq_c) as Hact_fin.
        iApply ("HQ" $! rp (idt_update_kd_sc idt idt.(id_scratch) kd_c)
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkraw_c] Hrp").
        * simpl; rewrite Hh_c; refine (conj Hmv_c (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj (fun Hbad => ltac:(congruence))
                   (fun _ => conj eq_refl (conj Hlvl_c eq_refl))))))))))))))).
        * unfold inc_activeR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hact_fin.
      + (* `rem_c = S rem_c'` *)
        intros rem_c'. unfold I_cid.
        iDestruct 1 as (kd_c cid budget (Hcid_b & _ & Hrem_c & Hbud_b & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hnc_c & Hel_c & Hh_c & Ho_c & He_c))
          "(#Hm_c & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkraw_c & Hout_c)".
        assert (Hib_cid : int_bound cid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hib_bud : int_bound budget) by (unfold int_bound; lia).
        iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 cid NC (bool_decide (cid < NC)))
          with "Hcid Hnc_l";
          [reflexivity | reflexivity | exact Hib_cid | exact Hib_nc | reflexivity |].
        iIntros (ft_c Hft_c) "[Hcid Hnc_l]".
        destruct (bool_decide (cid < NC)) eqn:Hcid_lt_b.
        * apply bool_decide_eq_true_1 in Hcid_lt_b.
          assert (Hcid_lt : 0 <= cid < NC) by lia.
          assert (Hib_cid1 : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
          iExists true. iSplitR; [done|].
          iEval (unfold kernel_rawR, coreR) in "Hkraw_c".
          iDestruct "Hkraw_c" as "(Hkst & (Hm & Hku & Hc_rc) & Hheur_c & Hdb_c & Hwatch_c & Hocc_c & Hext_c)".
          iEval (rewrite (f_equal Vbool Hnu_c)) in "Hku".
          iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
            iIntros (kuc_p) "Hk Hst Hkst Hku Hkuc".
          iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (budget <= 0))
                    (bud_p |-> primR Tint 1$m (Vint budget)))
            with "Hbud";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_bud | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `budget <= 0`: `cid = nc;` *)
             iIntros (_) "Hbud".
             iStep (wp_stmt_set_local_var inc_tu _ "cid"%pstring "nc"%pstring) with "Hcid Hnc_l";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hcid Hnc_l".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_bool_elim kuc_p false); [exact Logic.I | iFrame "Hkuc"].
             iApply Kloop_elim_normal. iNext.
             iEval (rewrite -(f_equal Vbool Hnu_c)) in "Hku".
             unfold I_cid; iExists kd_c, NC, budget.
             iSplitR.
             { iPureIntro; refine (conj ltac:(lia) (conj (fun _ => eq_refl) (conj ltac:(lia) (conj Hbud_b
                        (conj Hinv_c (conj Heq_c (conj Hmv_c (conj Hnu_c (conj Hlvl_c
                        (conj Hnc_c (conj Hel_c (conj Hh_c (conj Ho_c He_c))))))))))))). }
             unfold kernel_rawR, coreR; iFrame "∗ #".
          -- (* `budget > 0`: `else if (ku_c)` *)
             iIntros (Hbud_gt0) "Hbud". apply bool_decide_eq_false in Hbud_gt0.
             iApply (wp_if_seq_r_inc _ _ _ _ [] _ false
                       (kuc_p |-> primR Tbool 1$m (Vbool false))
                       with "[$Hkuc Hcid Hnc_l Hbud Htwo Hst Hk Hkst Hm Hku Hc_rc Hheur_c Hdb_c Hwatch_c Hocc_c Hext_c Hout_c]");
               [intros ?; apply wp_op_local_bool_only; reflexivity |].
             iSplit; [iIntros (Hbad); discriminate|].
             iIntros (_) "Hkuc".
             iEval (rewrite -(f_equal Vbool Hnu_c)) in "Hku".
             iAssert (coreR kp 1 kd_c.(kd_core)) with "[Hm Hku Hc_rc]" as "Hcore_c"; [unfold coreR; iFrame|].
             set (db_c := kd_c.(kd_db)) in *.
             pose proof (kinv_db _ _ Hinv_c) as Hdbwf_c; fold db_c in Hdbwf_c.
             pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_c) as Hcnt_c; rewrite Hnc_c in Hcnt_c.
             pose proof (dbwf_len_garb _ _ _ Hdbwf_c) as Hlgarb_c.
             pose proof (dbwf_len_len  _ _ _ Hdbwf_c) as Hllen_c.
             pose proof (dbwf_len_off  _ _ _ Hdbwf_c) as Hloff_c.
             set (garb := z_nth db_c.(l_cl_garb) cid 1).
             set (len  := z_nth db_c.(l_cl_len)  cid 0).
             assert (Hlk_garb : db_c.(l_cl_garb) !! Z.to_nat cid = Some garb) by (apply lookup_lt_z_nth; lia).
             assert (Hlk_len  : db_c.(l_cl_len)  !! Z.to_nat cid = Some len)  by (apply lookup_lt_z_nth; lia).
             assert (Hib_garb : int_bound garb)
               by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_c) | lia]).
             assert (Hib_len  : int_bound len)
               by (unfold len;  eapply Forall_z_nth; [exact (dbwf_ib_len  _ _ _ Hdbwf_c) | lia]).
             iEval (unfold dbR) in "Hdb_c".
             iDestruct "Hdb_c" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |];
               iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |];
               iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
             iAssert (kernel_rawR kp 1 kd_c)
               with "[Hkst Hcore_c Hheur_c Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch_c Hocc_c Hext_c]" as "Hkraw_c".
             { unfold kernel_rawR, dbR; iFrame. }
             (* Factor out `[cid = cid + 1]` continuation `Hfinish_cid`: *)
             match goal with |- _ (wp_block _ ?rho_fc (_ :: ?ss_fc) ?K_fc) =>
               set (ρ_fc0 := rho_fc); set (ss_fc0 := ss_fc); set (K_fc0 := K_fc)
             end.
             assert (Hfinish_cid : forall (kd_n : KernelData) (bud_n : Z),
               0 <= bud_n <= 128 ->
               KernelInv F0 kd_n ->
               InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_n) ->
               kd_n.(kd_core).(kc_max_var) = N ->
               kd_n.(kd_core).(kc_unsat)   = false ->
               kd_n.(kd_core).(kc_level)   = 0 ->
               kd_n.(kd_db).(kdb_num_clauses) = NC ->
               (forall u : Z, elim_of_core kd_n.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) ->
               kd_n.(kd_heur) = idt.(id_kd).(kd_heur) ->
               kd_n.(kd_occ)  = idt.(id_kd).(kd_occ) ->
               kd_n.(kd_ext)  = idt.(id_kd).(kd_ext) ->
               denoteModule inc_tu **
               len_p  |-> primR Tint 1$m (Vint len) **
               garb_p |-> primR Tint 1$m (Vint garb) **
               kuc_p  |-> primR Tbool 1$m (Vbool false) **
               cid_p  |-> primR Tint 1$m (Vint cid) **
               nc_p   |-> primR Tint 1$m (Vint NC) **
               bud_p  |-> primR Tint 1$m (Vint bud_n) **
               two_p  |-> primR Tint 1$m (Vint 2) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               kernel_rawR kp 1 kd_n **
               OutF_inst
               |-- wp_block inc_tu ρ_fc0 ss_fc0 K_fc0).
             { unfold ρ_fc0, ss_fc0, K_fc0.
               intros kd_n bud_n Hbn_b Hinv_n Heq_n Hmv_n Hnu_n Hlvl_n Hnc_n Hel_n Hh_n Ho_n He_n.
               iIntros "(#Hm_n & Hlen & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkraw_n & Hout_c)".
               iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_cid | exact int_bound_1 | exact Hib_cid1 | reflexivity |];
                 iIntros "Hcid".
               iApply wp_block_nil.
               iApply (Kdel_int_elim len_p len);    [exact Logic.I | iFrame "Hlen"].
               iApply (Kdel_int_elim garb_p garb);  [exact Logic.I | iFrame "Hgarb"].
               iApply Kseq_elim_normal. iApply wp_block_nil.
               iApply (Kdel_bool_elim kuc_p false); [exact Logic.I | iFrame "Hkuc"].
               iApply Kloop_elim_normal. iNext.
               unfold I_cid; iExists kd_n, (cid + 1), bud_n; iFrame "∗ #"; iPureIntro.
               exact (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hbn_b
                        (conj Hinv_n (conj Heq_n (conj Hmv_n (conj Hnu_n (conj Hlvl_n
                        (conj Hnc_n (conj Hel_n (conj Hh_n (conj Ho_n He_n))))))))))))). }
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                       (garb_p |-> primR Tint 1$m (Vint garb)))
               with "Hgarb";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ (* `garb == 0` *)
                iIntros (Hg0_b) "Hgarb". apply bool_decide_eq_true in Hg0_b.
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (len >= 3))
                          (len_p |-> primR Tint 1$m (Vint len)))
                  with "Hlen";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_len | unfold int_bound; lia | solve_cmp] |].
                iSplit.
                ** (* `len >= 3` *)
                   iIntros (Hlen_ge3_b) "Hlen". apply bool_decide_eq_true in Hlen_ge3_b.
                   assert (Hib_8 : int_bound 8) by (unfold int_bound; lia).
                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (len <= 8))
                             (len_p |-> primR Tint 1$m (Vint len)))
                     with "Hlen";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_len | exact Hib_8 | solve_cmp] |].
                   iSplit.
                   --- (* `3 <= len <= 8`: inner candidate scan `while (idx < len)` *)
                       iIntros (Hlen_le8_b) "Hlen". apply bool_decide_eq_true in Hlen_le8_b.
                       set (off := z_nth db_c.(l_cl_off) cid 0).
                       destruct (dbwf_active _ _ _ Hdbwf_c cid ltac:(lia) Hg0_b)
                         as [Hoff_ge [_ [Hend_c _]]]; fold off len in Hoff_ge, Hend_c.
                       pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_c) as Hlcnt_c.
                       pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_c) as Hlcap_c.
                       assert (Hlk_off : db_c.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
                       assert (Hib_off : int_bound off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       iEval (unfold kernel_rawR, dbR) in "Hkraw_c".
                       iDestruct "Hkraw_c" as "(Hkst & Hcore_c & Hheur_c & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch_c & Hocc_c & Hext_c)".
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |];
                         iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
                       iApply (wp_decl_bool_const inc_tu); iIntros (str_p) "Hstr".
                       iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (idx_p) "Hidx".
                       iAssert (kernel_rawR kp 1 kd_c)
                         with "[Hkst Hcore_c Hheur_c Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch_c Hocc_c Hext_c]" as "Hkraw_c".
                       { unfold kernel_rawR, dbR; iFrame. }
                       set (I_idx := fun (rem_x : nat) =>
                         (Exists (kd_x : KernelData) (idx bud_x : Z) (str_b : bool),
                            [| 0 <= idx <= len /\
                               (rem_x = 0%nat -> idx = len) /\
                               len - idx < Z.of_nat rem_x /\
                               0 <= bud_x <= 128 /\
                               KernelInv F0 kd_x /\
                               InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_x) /\
                               kd_x.(kd_core).(kc_max_var) = N /\
                               kd_x.(kd_core).(kc_unsat)   = false /\
                               kd_x.(kd_core).(kc_level)   = 0 /\
                               kd_x.(kd_db).(kdb_num_clauses) = NC /\
                               (forall u : Z, elim_of_core kd_x.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) /\
                               kd_x.(kd_heur) = idt.(id_kd).(kd_heur) /\
                               kd_x.(kd_occ)  = idt.(id_kd).(kd_occ) /\
                               kd_x.(kd_ext)  = idt.(id_kd).(kd_ext) /\
                               (str_b = false ->
                                z_nth kd_x.(kd_db).(l_cl_garb) cid 1 = 0 /\
                                z_nth kd_x.(kd_db).(l_cl_len)  cid 0 = len /\
                                z_nth kd_x.(kd_db).(l_cl_off)  cid 0 = off) |] **
                            denoteModule inc_tu **
                            idx_p  |-> primR Tint 1$m (Vint idx) **
                            str_p  |-> primR Tbool 1$m (Vbool str_b) **
                            off_p  |-> primR Tint 1$m (Vint off) **
                            len_p  |-> primR Tint 1$m (Vint len) **
                            garb_p |-> primR Tint 1$m (Vint garb) **
                            kuc_p  |-> primR Tbool 1$m (Vbool false) **
                            cid_p  |-> primR Tint 1$m (Vint cid) **
                            nc_p   |-> primR Tint 1$m (Vint NC) **
                            bud_p  |-> primR Tint 1$m (Vint bud_x) **
                            two_p  |-> primR Tint 1$m (Vint 2) **
                            this   |-> structR inc_cls 1$m **
                            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                            kernel_rawR kp 1 kd_x **
                            OutF_inst)%I).
                       iApply (wp_block_while_fuel inc_tu _ _ _ [] _ I_idx (S (Z.to_nat len))
                                 with "[Hidx Hstr Hoff Hlen Hgarb Hkuc Hcid Hnc_l Hbud Htwo Hst Hk Hkraw_c Hout_c]").
                       +++ (* `rem_x = 0` (`idx = len`): exit inner loop *)
                           unfold I_idx.
                           iDestruct 1 as (kd_x idx bud_x str_b (Hidx_b & Hidx0 & _ & Hbx_b & Hinv_x & Heq_x & Hmv_x & Hnu_x & Hlvl_x & Hnc_x & Hel_x & Hh_x & Ho_x & He_x & _))
                             "(#Hm_x & Hidx & Hstr & Hoff & Hlen & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkraw_x & Hout_c)".
                           pose proof (Hidx0 eq_refl) as ->.
                           iStep (wp_cmp_locals inc_tu _ Blt "idx"%pstring "len"%pstring idx_p len_p 1 1 len len false)
                             with "Hidx Hlen";
                             [reflexivity | reflexivity | exact Hib_len | exact Hib_len | solve_cmp |].
                           iIntros (ft_x Hft_x) "[Hidx Hlen]". iSplitR; [done|].
                           iApply wp_block_nil.
                           iApply (Kdel_int_elim idx_p len);    [exact Logic.I | iFrame "Hidx"].
                           iApply (Kdel_bool_elim str_p str_b); [exact Logic.I | iFrame "Hstr"].
                           iApply (Kdel_int_elim off_p off);    [exact Logic.I | iFrame "Hoff"].
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply Kseq_elim_normal.
                           iApply (Hfinish_cid kd_x bud_x Hbx_b Hinv_x Heq_x Hmv_x Hnu_x Hlvl_x Hnc_x Hel_x Hh_x Ho_x He_x);
                             iFrame "∗ #".
                       +++ (* `rem_x = S rem_x'` *)
                           intros rem_x'. unfold I_idx.
                           iDestruct 1 as (kd_x idx bud_x str_b (Hidx_b & _ & Hrem_x & Hbx_b & Hinv_x & Heq_x & Hmv_x & Hnu_x & Hlvl_x & Hnc_x & Hel_x & Hh_x & Ho_x & He_x & Hstr_f))
                             "(#Hm_x & Hidx & Hstr & Hoff & Hlen & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkraw_x & Hout_c)".
                           assert (Hib_idx : int_bound idx)   by (unfold int_bound; lia).
                           assert (Hib_bx  : int_bound bud_x) by (unfold int_bound; lia).
                           iStep (wp_cmp_locals inc_tu _ Blt "idx"%pstring "len"%pstring idx_p len_p 1 1 idx len (bool_decide (idx < len)))
                             with "Hidx Hlen";
                             [reflexivity | reflexivity | exact Hib_idx | exact Hib_len | reflexivity |].
                           iIntros (ft_x Hft_x) "[Hidx Hlen]".
                           destruct (bool_decide (idx < len)) eqn:Hidx_lt_b.
                           *** apply bool_decide_eq_true_1 in Hidx_lt_b.
                               assert (Hidx_lt : 0 <= idx < len) by lia.
                               assert (Hib_idx1 : int_bound (idx + 1)) by (unfold int_bound; lia).
                               iExists true. iSplitR; [done|].
                               iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ str_b
                                         (str_p |-> primR Tbool 1$m (Vbool str_b)))
                                 with "Hstr";
                                 [intros ?; apply wp_op_local_bool_only; reflexivity |].
                               iSplit.
                               ---- (* `strengthened == true`: `idx = len;` *)
                                    iIntros (_) "Hstr".
                                    iStep (wp_stmt_set_local_var inc_tu _ "idx"%pstring "len"%pstring) with "Hidx Hlen";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hidx Hlen".
                                    iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply Kloop_elim_normal. iNext.
                                    unfold I_idx; iExists kd_x, len, bud_x, str_b; iFrame "∗ #"; iPureIntro.
                                    exact (conj ltac:(lia) (conj (fun _ => eq_refl) (conj ltac:(lia) (conj Hbx_b
                                             (conj Hinv_x (conj Heq_x (conj Hmv_x (conj Hnu_x (conj Hlvl_x
                                             (conj Hnc_x (conj Hel_x (conj Hh_x (conj Ho_x (conj He_x Hstr_f)))))))))))))).
                               ---- (* `strengthened == false`: `else if (budget <= 0)` *)
                                    iIntros (Hstr_eq_f) "Hstr"; subst str_b.
                                    iApply (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (bud_x <= 0))
                                              (bud_p |-> primR Tint 1$m (Vint bud_x))
                                              with "[$Hbud Hidx Hstr Hoff Hlen Hgarb Hkuc Hcid Hnc_l Htwo Hst Hk Hkraw_x Hout_c]");
                                      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_bx | exact int_bound_0 | solve_cmp] |].
                                    iSplit.
                                    ++++ (* `budget <= 0`: `idx = len;` *)
                                         iIntros (_) "Hbud".
                                         iStep (wp_stmt_set_local_var inc_tu _ "idx"%pstring "len"%pstring) with "Hidx Hlen";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hidx Hlen".
                                         iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply Kloop_elim_normal. iNext.
                                         unfold I_idx; iExists kd_x, len, bud_x, false; iFrame "∗ #"; iPureIntro.
                                         exact (conj ltac:(lia) (conj (fun _ => eq_refl) (conj ltac:(lia) (conj Hbx_b
                                                  (conj Hinv_x (conj Heq_x (conj Hmv_x (conj Hnu_x (conj Hlvl_x
                                                  (conj Hnc_x (conj Hel_x (conj Hh_x (conj Ho_x (conj He_x Hstr_f)))))))))))))).
                                    ++++ (* `strengthened == false /\ budget > 0`: probe `cand_lit = k->db_lits[off + idx]` *)
                                         iIntros (Hbx_gt0) "Hbud". apply bool_decide_eq_false in Hbx_gt0.
                                         assert (Hib_bx1 : int_bound (bud_x - 1)) by (unfold int_bound; lia).
                                         destruct (Hstr_f eq_refl) as (Hg_x & Hlen_x & Hoff_x).
                                         set (c_x  := kd_x.(kd_core)) in *.
                                         set (db_x := kd_x.(kd_db)) in *.
                                         pose proof (kinv_core  _ _ Hinv_x) as Hcwf_x;  fold c_x db_x in Hcwf_x.
                                         pose proof (kinv_db    _ _ Hinv_x) as Hdbwf_x; fold c_x db_x in Hdbwf_x.
                                         pose proof (kinv_watch _ _ Hinv_x) as Hwwf_x;  fold c_x db_x in Hwwf_x.
                                         destruct (dbwf_active _ _ _ Hdbwf_x cid ltac:(unfold db_x in *; lia) Hg_x)
                                           as [_ [_ [Hend_x Hcl_vx]]];
                                           rewrite Hoff_x Hlen_x in Hend_x;
                                           pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_x);
                                           pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_x);
                                           pose proof (dbwf_len_lits _ _ _ Hdbwf_x) as Hllits_x.
                                         set (pos_i := off + idx).
                                         set (cand_lit := z_nth db_x.(l_db_lits) pos_i 0).
                                         assert (Hib_posi : int_bound pos_i) by (unfold pos_i, int_bound, MAX_ARENA_CAP in *; lia).
                                         assert (Hlk_cand : db_x.(l_db_lits) !! Z.to_nat pos_i = Some cand_lit)
                                           by (apply lookup_lt_z_nth; unfold pos_i; lia).
                                         assert (Hcand_in_x : In cand_lit (clause_of_db db_x cid)).
                                         { unfold clause_of_db; rewrite Hoff_x Hlen_x.
                                           exact (lookup_in_z_slice _ off len idx cand_lit Hoff_ge Hidx_lt Hlk_cand). }
                                         pose proof Hcl_vx as Hcl_vx'; rewrite List.Forall_forall in Hcl_vx'.
                                         destruct (Hcl_vx' cand_lit Hcand_in_x) as [Hv_cand Hel_cand].
                                         assert (Hib_cand : int_bound cand_lit)
                                           by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                         set (cv := assign_of_core c_x cand_lit).
                                         destruct (cwf_vals_sym _ _ Hcwf_x cand_lit Hv_cand) as [Hcv_tri _]; fold cv in Hcv_tri.
                                         assert (Hib_cv : int_bound cv)
                                           by (destruct Hcv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                         iStep (wp_decl_int_op_vars inc_tu _ "pos_i"%pstring "off"%pstring "idx"%pstring Badd)
                                           with "Hoff Hidx";
                                           [discriminate | discriminate | reflexivity | reflexivity |
                                            exact Hib_off | exact Hib_idx | exact Hib_posi | reflexivity |];
                                           iIntros (posi_p) "Hoff Hidx Hposi".
                                         iEval (unfold kernel_rawR, dbR) in "Hkraw_x".
                                         iDestruct "Hkraw_x" as "(Hkst & Hcore_x & Hheur_x & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch_x & Hocc_x & Hext_x)".
                                         iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hposi";
                                           [discriminate | reflexivity | reflexivity | unfold pos_i; lia | exact Hlk_cand |];
                                           iIntros (cand_p) "Hk Hst Hkst Hplits Hllits Hposi Hcand".
                                         iStep wp_decl_k_val with "Hm_x Hk Hst Hkst Hcore_x Hcand";
                                           [discriminate | reflexivity | reflexivity | exact Hcwf_x | exact Hv_cand |];
                                           iIntros (cv_p) "Hk Hst Hkst Hcore_x Hcand Hcv".
                                         iAssert (kernel_rawR kp 1 kd_x)
                                           with "[Hkst Hcore_x Hheur_x Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch_x Hocc_x Hext_x]" as "Hkraw_x".
                                         { unfold kernel_rawR, dbR; iFrame. }
                                         (* Factor out `[idx = idx + 1]` continuation `Hfinish_idx`: *)
                                         match goal with |- _ (wp_block _ ?rho_fx (_ :: ?ss_fx) ?K_fx) =>
                                           set (ρ_fx0 := rho_fx); set (ss_fx0 := ss_fx); set (K_fx0 := K_fx)
                                         end.
                                         assert (Hfinish_idx : forall (kd_nx : KernelData) (str_nx : bool) (bud_nx : Z),
                                           0 <= bud_nx <= 128 ->
                                           KernelInv F0 kd_nx ->
                                           InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_nx) ->
                                           kd_nx.(kd_core).(kc_max_var) = N ->
                                           kd_nx.(kd_core).(kc_unsat)   = false ->
                                           kd_nx.(kd_core).(kc_level)   = 0 ->
                                           kd_nx.(kd_db).(kdb_num_clauses) = NC ->
                                           (forall u : Z, elim_of_core kd_nx.(kd_core) u = elim_of_core idt.(id_kd).(kd_core) u) ->
                                           kd_nx.(kd_heur) = idt.(id_kd).(kd_heur) ->
                                           kd_nx.(kd_occ)  = idt.(id_kd).(kd_occ) ->
                                           kd_nx.(kd_ext)  = idt.(id_kd).(kd_ext) ->
                                           (str_nx = false ->
                                            z_nth kd_nx.(kd_db).(l_cl_garb) cid 1 = 0 /\
                                            z_nth kd_nx.(kd_db).(l_cl_len)  cid 0 = len /\
                                            z_nth kd_nx.(kd_db).(l_cl_off)  cid 0 = off) ->
                                           denoteModule inc_tu **
                                           cv_p   |-> primR Tint 1$m (Vint cv) **
                                           cand_p |-> primR Tint 1$m (Vint cand_lit) **
                                           posi_p |-> primR Tint 1$m (Vint pos_i) **
                                           idx_p  |-> primR Tint 1$m (Vint idx) **
                                           str_p  |-> primR Tbool 1$m (Vbool str_nx) **
                                           off_p  |-> primR Tint 1$m (Vint off) **
                                           len_p  |-> primR Tint 1$m (Vint len) **
                                           garb_p |-> primR Tint 1$m (Vint garb) **
                                           kuc_p  |-> primR Tbool 1$m (Vbool false) **
                                           cid_p  |-> primR Tint 1$m (Vint cid) **
                                           nc_p   |-> primR Tint 1$m (Vint NC) **
                                           bud_p  |-> primR Tint 1$m (Vint bud_nx) **
                                           two_p  |-> primR Tint 1$m (Vint 2) **
                                           this   |-> structR inc_cls 1$m **
                                           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                           kernel_rawR kp 1 kd_nx **
                                           OutF_inst
                                           |-- wp_block inc_tu ρ_fx0 ss_fx0 K_fx0).
                                         { unfold ρ_fx0, ss_fx0, K_fx0.
                                           intros kd_nx str_nx bud_nx Hbnx_b Hinv_nx Heq_nx Hmv_nx Hnu_nx Hlvl_nx Hnc_nx Hel_nx Hh_nx Ho_nx He_nx Hstr_nx.
                                           iIntros "(#Hm_nx & Hcv & Hcand & Hposi & Hidx & Hstr & Hoff & Hlen & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkraw_nx & Hout_c)".
                                           iStep (wp_stmt_op_local_const inc_tu _ "idx"%pstring Badd) with "Hidx";
                                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_idx | exact int_bound_1 | exact Hib_idx1 | reflexivity |];
                                             iIntros "Hidx".
                                           iApply wp_block_nil.
                                           iApply (Kdel_int_elim cv_p cv);         [exact Logic.I | iFrame "Hcv"].
                                           iApply (Kdel_int_elim cand_p cand_lit); [exact Logic.I | iFrame "Hcand"].
                                           iApply (Kdel_int_elim posi_p pos_i);    [exact Logic.I | iFrame "Hposi"].
                                           iApply Kseq_elim_normal. iApply wp_block_nil.
                                           iApply Kloop_elim_normal. iNext.
                                           unfold I_idx; iExists kd_nx, (idx + 1), bud_nx, str_nx; iFrame "∗ #"; iPureIntro.
                                           exact (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hbnx_b
                                                    (conj Hinv_nx (conj Heq_nx (conj Hmv_nx (conj Hnu_nx (conj Hlvl_nx
                                                    (conj Hnc_nx (conj Hel_nx (conj Hh_nx (conj Ho_nx (conj He_nx Hstr_nx)))))))))))))). }
                                         iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (cv = 0))
                                                   (cv_p |-> primR Tint 1$m (Vint cv)))
                                           with "Hcv";
                                           [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cv | exact int_bound_0 | solve_cmp] |].
                                         iSplit.
                                         **** (* `cv == 0`: probe `cand_lit = true` and all `other = false` at level 1! *)
                                              iIntros (Hcv0_b) "Hcv". apply bool_decide_eq_true in Hcv0_b.
                                              iStep (wp_stmt_op_local_const inc_tu _ "budget"%pstring Bsub) with "Hbud";
                                                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_bx | exact int_bound_1 | exact Hib_bx1 | reflexivity |];
                                                iIntros "Hbud".
                                              iEval (unfold kernel_rawR) in "Hkraw_x".
                                              iDestruct "Hkraw_x" as "(Hkst & Hcore_x & Hheur_x & Hdb_x & Hwatch_x & Hocc_x & Hext_x)".
                                              iApply (wp_probe_decide_level1 _ "cand_lit"%pstring _ _ this kp cand_p 1 1 1 1
                                                        db_x.(kdb_num_clauses) cand_lit c_x
                                                        with "[$Hm_x $Hk $Hst $Hkst $Hcore_x $Hcand Hcv Hposi Hidx Hstr Hoff Hlen Hgarb Hkuc Hcid Hnc_l Hbud Htwo Hheur_x Hdb_x Hwatch_x Hocc_x Hext_x Hout_c]");
                                                [discriminate | discriminate | reflexivity | reflexivity |
                                                 exact Hcwf_x | exact Hlvl_x | exact Hv_cand | exact Hel_cand | exact Hcv0_b |].
                                              iIntros (btsz_p idx1_p _) "Hk Hst Hkst Hcore_dec Hcand Hbtsz Hidx1".
                                              iApply (wp_decl_bool_const inc_tu); iIntros (pcf_p) "Hpcf".
                                              iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (j_p) "Hj".
                                              iEval (unfold dbR) in "Hdb_x".
                                              iDestruct "Hdb_x" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                              (* Assumption loop `while (j < len)`: *)
                                              set (I_j := fun (rem_j : nat) =>
                                                (Exists (j : Z) (c_j : CoreData) (pcf : bool),
                                                   [| j = len - Z.of_nat rem_j /\ 0 <= j <= len /\
                                                      InstAssumpInv c_x db_x off idx cand_lit j c_j pcf |] **
                                                   denoteModule inc_tu **
                                                   j_p   |-> primR Tint 1$m (Vint j) **
                                                   len_p |-> primR Tint 1$m (Vint len) **
                                                   idx_p |-> primR Tint 1$m (Vint idx) **
                                                   off_p |-> primR Tint 1$m (Vint off) **
                                                   pcf_p |-> primR Tbool 1$m (Vbool pcf) **
                                                   this  |-> structR inc_cls 1$m **
                                                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                                   kp    |-> structR kernel_cls 1$m **
                                                   coreR kp 1 c_j **
                                                   kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_db_lits)) **
                                                   int_arrR 1 db_x.(p_db_lits) db_x.(l_db_lits) **
                                                   (idx1_p |-> primR Tint 1$m (Vint 1) **
                                                    btsz_p |-> primR Tint 1$m (Vint c_x.(kc_trail_sz)) **
                                                    cv_p   |-> primR Tint 1$m (Vint cv) **
                                                    cand_p |-> primR Tint 1$m (Vint cand_lit) **
                                                    posi_p |-> primR Tint 1$m (Vint pos_i) **
                                                    str_p  |-> primR Tbool 1$m (Vbool false) **
                                                    garb_p |-> primR Tint 1$m (Vint garb) **
                                                    kuc_p  |-> primR Tbool 1$m (Vbool false) **
                                                    cid_p  |-> primR Tint 1$m (Vint cid) **
                                                    nc_p   |-> primR Tint 1$m (Vint NC) **
                                                    bud_p  |-> primR Tint 1$m (Vint (bud_x - 1)) **
                                                    two_p  |-> primR Tint 1$m (Vint 2) **
                                                    heurR kp 1 kd_x.(kd_heur) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db_x.(kdb_num_clauses)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db_x.(kdb_clause_cap)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db_x.(kdb_num_lits)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db_x.(kdb_lits_cap)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_cl_off)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_cl_len)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_cl_red)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_cl_garb)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_cl_glue)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_cl_pos)) **
                                                    kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_x.(p_remap)) **
                                                    int_arrR 1 db_x.(p_cl_off) db_x.(l_cl_off) **
                                                    int_arrR 1 db_x.(p_cl_len) db_x.(l_cl_len) **
                                                    int_arrR 1 db_x.(p_cl_red) db_x.(l_cl_red) **
                                                    int_arrR 1 db_x.(p_cl_garb) db_x.(l_cl_garb) **
                                                    int_arrR 1 db_x.(p_cl_glue) db_x.(l_cl_glue) **
                                                    int_arrR 1 db_x.(p_cl_pos) db_x.(l_cl_pos) **
                                                    int_arrR 1 db_x.(p_remap) db_x.(l_remap) **
                                                    watchR kp 1 kd_x.(kd_watch) **
                                                    occR kp 1 kd_x.(kd_occ) **
                                                    extR kp 1 kd_x.(kd_ext) **
                                                    OutF_inst))%I).
                                              iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_j (Z.to_nat len)
                                                        with "[Hj Hlen Hidx Hoff Hpcf Hst Hk Hkst Hcore_dec Hplits Hllits Hidx1 Hbtsz Hcv Hcand Hposi Hstr Hgarb Hkuc Hcid Hnc_l Hbud Htwo Hheur_x Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hwatch_x Hocc_x Hext_x Hout_c]").
                                              ----- (* `rem_j = 0` (`j = len`): propagate if `!inst_unsat`, backtrack, compact if `inst_unsat`! *)
                                                    unfold I_j.
                                                    iDestruct 1 as (j c_a pcf (Hj_eq & _ & Hassump_a))
                                                      "(#Hm_a & Hj & Hlen & Hidx & Hoff & Hpcf & Hst & Hk & Hkst & Hcore_a & Hplits & Hllits & Hidx1 & Hbtsz & Hcv & Hcand & Hposi & Hstr & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hheur_x & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch_x & Hocc_x & Hext_x & Hout_c)".
                                                    replace j with len in * by lia.
                                                    destruct Hassump_a as (Hcwf_a & Hmv_a & Hnu_a & Hlvl_a & Hev_a & Hel_a & Hl0_a & _ & Hdup_a & Htr_a & Hwit_a).
                                                    iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "len"%pstring j_p len_p 1 1 len len false)
                                                      with "Hj Hlen";
                                                      [reflexivity | reflexivity | exact Hib_len | exact Hib_len | solve_cmp |].
                                                    iIntros (ft_j Hft_j) "[Hj Hlen]". iSplitR; [done|].
                                                    iAssert (dbR kp 1 db_x)
                                                      with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]" as "Hdb_x".
                                                    { unfold dbR; iFrame. }
                                                    iStep wp_decl_bool_var with "Hpcf";
                                                      [discriminate | reflexivity |];
                                                      iIntros (iu_p) "Hpcf Hiu".
                                                    (* Factor out `[k->backtrack(0); if (inst_unsat) { ... }]` continuation `Hafter_prop`: *)
                                                    match goal with |- _ (wp_block _ ?rho_ap (_ :: ?ss_ap) ?K_ap) =>
                                                      set (ρ_ap0 := rho_ap); set (ss_ap0 := ss_ap); set (K_ap0 := K_ap)
                                                    end.
                                                    assert (Hafter_prop : forall (iu_b : bool) (c_p : CoreData) (db_p : DbData) (w_p : WatchData) (confl : Z),
                                                      CoreWF db_p.(kdb_num_clauses) c_p ->
                                                      c_p.(kc_max_var) = c_x.(kc_max_var) ->
                                                      c_p.(kc_unsat)   = false ->
                                                      c_p.(kc_level)   = 1 ->
                                                      (forall u : Z, elim_of_core c_p u = elim_of_core c_x u) ->
                                                      level0_trail_lits c_p = level0_trail_lits c_x ->
                                                      DbWF c_p.(kc_max_var) (elim_of_core c_p) db_p ->
                                                      DbClausePerm db_x db_p ->
                                                      WatchWF c_p.(kc_max_var) db_p.(kdb_num_clauses) w_p ->
                                                      (pcf = true -> iu_b = true /\ db_p = db_x) ->
                                                      (iu_b = true -> pcf = false ->
                                                       PropTrailExt c_a db_x c_p /\
                                                       0 <= confl < db_p.(kdb_num_clauses) /\
                                                       z_nth db_p.(l_cl_garb) confl 1 = 0 /\
                                                       List.Forall (fun l => assign_of_core c_p l = -1) (clause_of_db db_p confl)) ->
                                                      denoteModule inc_tu **
                                                      iu_p   |-> primR Tbool 1$m (Vbool iu_b) **
                                                      j_p    |-> primR Tint 1$m (Vint len) **
                                                      pcf_p  |-> primR Tbool 1$m (Vbool pcf) **
                                                      idx1_p |-> primR Tint 1$m (Vint 1) **
                                                      btsz_p |-> primR Tint 1$m (Vint c_x.(kc_trail_sz)) **
                                                      cv_p   |-> primR Tint 1$m (Vint cv) **
                                                      cand_p |-> primR Tint 1$m (Vint cand_lit) **
                                                      posi_p |-> primR Tint 1$m (Vint pos_i) **
                                                      idx_p  |-> primR Tint 1$m (Vint idx) **
                                                      str_p  |-> primR Tbool 1$m (Vbool false) **
                                                      off_p  |-> primR Tint 1$m (Vint off) **
                                                      len_p  |-> primR Tint 1$m (Vint len) **
                                                      garb_p |-> primR Tint 1$m (Vint garb) **
                                                      kuc_p  |-> primR Tbool 1$m (Vbool false) **
                                                      cid_p  |-> primR Tint 1$m (Vint cid) **
                                                      nc_p   |-> primR Tint 1$m (Vint NC) **
                                                      bud_p  |-> primR Tint 1$m (Vint (bud_x - 1)) **
                                                      two_p  |-> primR Tint 1$m (Vint 2) **
                                                      this   |-> structR inc_cls 1$m **
                                                      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                                      kp     |-> structR kernel_cls 1$m **
                                                      coreR kp 1 c_p **
                                                      heurR kp 1 kd_x.(kd_heur) **
                                                      dbR kp 1 db_p **
                                                      watchR kp 1 w_p **
                                                      occR kp 1 kd_x.(kd_occ) **
                                                      extR kp 1 kd_x.(kd_ext) **
                                                      OutF_inst
                                                      |-- wp_block inc_tu ρ_ap0 ss_ap0 K_ap0).
                                                    { unfold ρ_ap0, ss_ap0, K_ap0.
                                                      intros iu_b c_p db_p w_p confl Hcwf_p Hmv_p Hnu_p Hlvl_p Hel_p Hl0_p Hdbwf_p Hperm_p Hwwf_p Hpcf_t Hiu_f.
                                                      iIntros "(#Hm_ap & Hiu & Hj & Hpcf & Hidx1 & Hbtsz & Hcv & Hcand & Hposi & Hidx & Hstr & Hoff & Hlen & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hst & Hk & Hkst & Hcore_p & Hheur_x & Hdb_p & Hwatch_p & Hocc_x & Hext_x & Hout_c)".
                                                      iStep wp_stmt_k_backtrack_0 with "Hm_ap Hk Hst Hkst Hcore_p";
                                                        [reflexivity | exact Hcwf_p |].
                                                      iIntros (c_bt (Hcwf_bt & Hmv_bt & Hku_bt & Hlvl_bt & _ & Hel_bt & Hl0_bt))
                                                        "Hk Hst Hkst Hcore_bt".
                                                      rewrite Hmv_p in Hmv_bt; rewrite Hnu_p in Hku_bt; rewrite Hl0_p in Hl0_bt.
                                                      assert (Hdbwf_bt : DbWF c_bt.(kc_max_var) (elim_of_core c_bt) db_p).
                                                      { rewrite Hmv_bt -Hmv_p; apply (DbWF_mono_elim_false _ (elim_of_core c_p));
                                                          [intros u; right; exact (Hel_bt u) | exact Hdbwf_p]. }
                                                      assert (Hwwf_bt : WatchWF c_bt.(kc_max_var) db_p.(kdb_num_clauses) w_p)
                                                        by (rewrite Hmv_bt -Hmv_p; exact Hwwf_p).
                                                      destruct (db_perm_level0_preserves_inv F0 kd_x c_bt db_p w_p
                                                                  Hinv_x Hnu_x Hlvl_x Hcwf_bt Hmv_bt Hku_bt Hlvl_bt Hl0_bt
                                                                  Hdbwf_bt Hperm_p Hwwf_bt)
                                                        as [Hinv_bt Heq_x_bt].
                                                      set (kd_bt := {| kd_core := c_bt; kd_heur := kd_x.(kd_heur); kd_db := db_p;
                                                                       kd_watch := w_p; kd_occ := kd_x.(kd_occ); kd_ext := kd_x.(kd_ext) |}) in *.
                                                      pose proof Hperm_p as (Hnc_p & Hcc_p & Hnl_p & Hlc_p & Hoff_p & Hlen_p & _ & Hg_p & _).
                                                      assert (Hel_bt_id : forall u : Z, elim_of_core c_bt u = elim_of_core idt.(id_kd).(kd_core) u)
                                                        by (intros u; rewrite (Hel_bt u) (Hel_p u); exact (Hel_x u)).
                                                      assert (Heq_id_bt : InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_bt))
                                                        by (intros V; exact (iff_trans (Heq_x V) (Heq_x_bt V))).
                                                      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ iu_b
                                                                (iu_p |-> primR Tbool 1$m (Vbool iu_b)))
                                                        with "Hiu";
                                                        [intros ?; apply wp_op_local_bool_only; reflexivity |].
                                                      iSplit.
                                                      - (* `inst_unsat == true`: compact `db_lits[off .. off + len - 2]`, `cl_len[cid] = w`, `cl_pos[cid] = two`, `rebuild_watches()`, `strengthened = true`! *)
                                                        iIntros (Hiu_t) "Hiu".
                                                        destruct (ksi_active _ _ (kinv_sem _ _ Hinv_x) Hnu_x) as [_ [Hdb_ent_x _]].
                                                        assert (Hl0_ent_x : forall l : Z, In l (level0_trail_lits c_x) ->
                                                                  SatModel.entails (F_irred_of kd_x) [l]).
                                                        { intros l Hl V HV; unfold F_irred_of, SatModel.sat_cnf in HV.
                                                          apply Forall_app in HV as [HV_u _]; rewrite List.Forall_forall in HV_u.
                                                          apply HV_u; unfold level0_unit_clauses; apply in_map_iff; exists l; exact (conj eq_refl Hl). }
                                                        pose proof (inst_strengthen_entails
                                                                      (F_irred_of kd_x) c_x c_a c_p db_x db_p
                                                                      cid off len idx cand_lit confl pcf
                                                                      Hcwf_x Hdbwf_x Hlvl_x ltac:(unfold db_x in *; lia) Hg_x
                                                                      (eq_sym Hoff_x) (eq_sym Hlen_x) ltac:(lia) Hidx_lt eq_refl
                                                                      Hdb_ent_x Hl0_ent_x Hperm_p (eq_trans (dbwf_len_lits _ _ _ Hdbwf_bt) Hlc_p)
                                                                      (fun Hpt => conj (proj2 (Hpcf_t Hpt)) (Hwit_a Hpt))
                                                                      Hdup_a
                                                                      (fun Hpf => let 'conj H1 (conj H2 (conj H3 H4)) := Hiu_f Hiu_t Hpf in
                                                                                  conj Hcwf_p (conj Hdbwf_p (conj H1 (conj H2 (conj H3 (conj H4 Htr_a)))))))
                                                          as (Hcand_in_p & Hlen_sh & Hincl_sh & Hent_sh_x).
                                                        set (cl_post  := clause_of_db db_p cid) in *.
                                                        set (cl_short := remove_first_Z cand_lit cl_post) in *.
                                                        assert (Hcl_post_eq : z_slice db_p.(l_db_lits) off len = cl_post)
                                                          by (unfold cl_post, clause_of_db; rewrite Hoff_p Hlen_p Hoff_x Hlen_x; reflexivity).
                                                        assert (Hent_sh_bt : SatModel.entails (F_irred_of kd_bt) cl_short)
                                                          by (intros V HV; exact (Hent_sh_x V (proj2 (Heq_x_bt V) HV))).
                                                        iApply (wp_decl_bool_const inc_tu); iIntros (sk_p) "Hsk".
                                                        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (w_p_loc) "Hw_l".
                                                        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (r_p) "Hr_l".
                                                        iEval (unfold dbR) in "Hdb_p".
                                                        iDestruct "Hdb_p" as "(Hnc_bp & Hcc_bp & Hnl_bp & Hlc_bp & Hpoff_bp & Hplen_bp & Hpred_bp & Hpgarb_bp & Hpglue_bp & Hppos_bp & Hprem_bp & Hplits_bp & Hloff_bp & Hllen_bp & Hlred_bp & Hlgarb_bp & Hlglue_bp & Hlpos_bp & Hlrem_bp & Hllits_bp)".
                                                        set (I_r := fun (rem_r : nat) =>
                                                          (Exists (r w_idx : Z) (skipped : bool) (lits_r : list Z),
                                                             [| r = len - Z.of_nat rem_r /\ 0 <= r <= len /\
                                                                InstCompactInv db_p.(l_db_lits) db_p.(kdb_lits_cap) off cand_lit r w_idx skipped lits_r |] **
                                                             denoteModule inc_tu **
                                                             r_p     |-> primR Tint 1$m (Vint r) **
                                                             w_p_loc |-> primR Tint 1$m (Vint w_idx) **
                                                             sk_p    |-> primR Tbool 1$m (Vbool skipped) **
                                                             off_p   |-> primR Tint 1$m (Vint off) **
                                                             len_p   |-> primR Tint 1$m (Vint len) **
                                                             cand_p  |-> primR Tint 1$m (Vint cand_lit) **
                                                             this    |-> structR inc_cls 1$m **
                                                             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                                             kp      |-> structR kernel_cls 1$m **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_db_lits)) **
                                                             int_arrR 1 db_p.(p_db_lits) lits_r **
                                                             (iu_p   |-> primR Tbool 1$m (Vbool iu_b) **
                                                              j_p    |-> primR Tint 1$m (Vint len) **
                                                              pcf_p  |-> primR Tbool 1$m (Vbool pcf) **
                                                              idx1_p |-> primR Tint 1$m (Vint 1) **
                                                              btsz_p |-> primR Tint 1$m (Vint c_x.(kc_trail_sz)) **
                                                              cv_p   |-> primR Tint 1$m (Vint cv) **
                                                              posi_p |-> primR Tint 1$m (Vint pos_i) **
                                                              idx_p  |-> primR Tint 1$m (Vint idx) **
                                                              str_p  |-> primR Tbool 1$m (Vbool false) **
                                                              garb_p |-> primR Tint 1$m (Vint garb) **
                                                              kuc_p  |-> primR Tbool 1$m (Vbool false) **
                                                              cid_p  |-> primR Tint 1$m (Vint cid) **
                                                              nc_p   |-> primR Tint 1$m (Vint NC) **
                                                              bud_p  |-> primR Tint 1$m (Vint (bud_x - 1)) **
                                                              two_p  |-> primR Tint 1$m (Vint 2) **
                                                              coreR kp 1 c_bt **
                                                              heurR kp 1 kd_x.(kd_heur) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_num_clauses)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_clause_cap)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_num_lits)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_lits_cap)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_off)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_len)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_red)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_garb)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_glue)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_pos)) **
                                                              kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_remap)) **
                                                              int_arrR 1 db_p.(p_cl_off) db_p.(l_cl_off) **
                                                              int_arrR 1 db_p.(p_cl_len) db_p.(l_cl_len) **
                                                              int_arrR 1 db_p.(p_cl_red) db_p.(l_cl_red) **
                                                              int_arrR 1 db_p.(p_cl_garb) db_p.(l_cl_garb) **
                                                              int_arrR 1 db_p.(p_cl_glue) db_p.(l_cl_glue) **
                                                              int_arrR 1 db_p.(p_cl_pos) db_p.(l_cl_pos) **
                                                              int_arrR 1 db_p.(p_remap) db_p.(l_remap) **
                                                              watchR kp 1 w_p **
                                                              occR kp 1 kd_x.(kd_occ) **
                                                              extR kp 1 kd_x.(kd_ext) **
                                                              OutF_inst))%I).
                                                        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_r (Z.to_nat len)
                                                                  with "[Hr_l Hw_l Hsk Hoff Hlen Hcand Hst Hk Hkst Hplits_bp Hllits_bp Hiu Hj Hpcf Hidx1 Hbtsz Hcv Hposi Hidx Hstr Hgarb Hkuc Hcid Hnc_l Hbud Htwo Hcore_bt Hheur_x Hnc_bp Hcc_bp Hnl_bp Hlc_bp Hpoff_bp Hplen_bp Hpred_bp Hpgarb_bp Hpglue_bp Hppos_bp Hprem_bp Hloff_bp Hllen_bp Hlred_bp Hlgarb_bp Hlglue_bp Hlpos_bp Hlrem_bp Hwatch_p Hocc_x Hext_x Hout_c]").
                                                        + (* `rem_r = 0` (`r = len`): update `cl_len[cid] = w`, `cl_pos[cid] = two`, `rebuild_watches()`, `strengthened = true`! *)
                                                          unfold I_r.
                                                          iDestruct 1 as (r w_end sk_end lits_end (Hr_eq & _ & Hcomp_end))
                                                            "(#Hm_r & Hr_l & Hw_l & Hsk & Hoff & Hlen & Hcand & Hst & Hk & Hkst & Hplits_bp & Hllits_bp & Hiu & Hj & Hpcf & Hidx1 & Hbtsz & Hcv & Hposi & Hidx & Hstr & Hgarb & Hkuc & Hcid & Hnc_l & Hbud & Htwo & Hcore_bt & Hheur_x & Hnc_bp & Hcc_bp & Hnl_bp & Hlc_bp & Hpoff_bp & Hplen_bp & Hpred_bp & Hpgarb_bp & Hpglue_bp & Hppos_bp & Hprem_bp & Hloff_bp & Hllen_bp & Hlred_bp & Hlgarb_bp & Hlglue_bp & Hlpos_bp & Hlrem_bp & Hwatch_p & Hocc_x & Hext_x & Hout_c)".
                                                          replace r with len in * by lia.
                                                          destruct (inst_compact_inv_end db_p.(l_db_lits) db_p.(kdb_lits_cap) off len cand_lit w_end sk_end lits_end
                                                                      (eq_ind_r (In cand_lit) Hcand_in_p Hcl_post_eq) Hcomp_end)
                                                            as (-> & Hsl_end & Hll_end & Hib_end & Hout_end).
                                                          rewrite Hcl_post_eq in Hsl_end; fold cl_short in Hsl_end.
                                                          iStep (wp_cmp_locals inc_tu _ Blt "r"%pstring "len"%pstring r_p len_p 1 1 len len false)
                                                            with "Hr_l Hlen";
                                                            [reflexivity | reflexivity | exact Hib_len | exact Hib_len | solve_cmp |].
                                                          iIntros (ft_r Hft_r) "[Hr_l Hlen]". iSplitR; [done|].
                                                          pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_x) as Hcnt_x;
                                                          pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_bt) as Hcnt_bt.
                                                          assert (Hlk_len_bp : db_p.(l_cl_len) !! Z.to_nat cid = Some len)
                                                            by (rewrite Hlen_p -Hlen_x; apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_x); unfold db_x in *; lia).
                                                          pose proof (dbwf_len_pos _ _ _ Hdbwf_bt) as Hlpos_bp.
                                                          destruct (lookup_lt_is_Some_2 db_p.(l_cl_pos) (Z.to_nat cid) ltac:(lia)) as [old_pos Hlk_pos_bp].
                                                          assert (Hnlen_b : 2 <= len - 1 <= z_nth db_p.(l_cl_len) cid 0)
                                                            by (rewrite Hlen_p Hlen_x; lia).
                                                          assert (Hout_sh : forall idx_o : Z,
                                                            (0 <= idx_o < z_nth db_p.(l_cl_off) cid 0 \/
                                                             z_nth db_p.(l_cl_off) cid 0 + (len - 1) <= idx_o < db_p.(kdb_lits_cap)) ->
                                                            lits_end !! Z.to_nat idx_o = db_p.(l_db_lits) !! Z.to_nat idx_o)
                                                            by (rewrite Hoff_p Hoff_x; exact Hout_end).
                                                          assert (Hincl_sh' : incl (z_slice lits_end (z_nth db_p.(l_cl_off) cid 0) (len - 1))
                                                                                   (clause_of_db db_p cid))
                                                            by (rewrite Hoff_p Hoff_x Hsl_end; exact Hincl_sh).
                                                          assert (Hent_sh' : SatModel.entails (F_irred_of kd_bt)
                                                                               (z_slice lits_end (z_nth db_p.(l_cl_off) cid 0) (len - 1)))
                                                            by (rewrite Hoff_p Hoff_x Hsl_end; exact Hent_sh_bt).
                                                          destruct (inc_shorten_compacted_clause_preserves_inv F0 kd_bt cid (len - 1) lits_end
                                                                      Hinv_bt Hku_bt Hlvl_bt ltac:(simpl; lia)
                                                                      (eq_trans (f_equal (fun l => z_nth l cid 1) Hg_p) Hg_x)
                                                                      Hnlen_b Hll_end Hib_end Hout_sh Hincl_sh' Hent_sh')
                                                            as [Hinv_sh [Heq_sh _]].
                                                          set (db_sh :=
                                                            {| kdb_num_clauses := db_p.(kdb_num_clauses);
                                                               kdb_clause_cap  := db_p.(kdb_clause_cap);
                                                               kdb_num_lits    := db_p.(kdb_num_lits);
                                                               kdb_lits_cap    := db_p.(kdb_lits_cap);
                                                               p_cl_off  := db_p.(p_cl_off);  l_cl_off  := db_p.(l_cl_off);
                                                               p_cl_len  := db_p.(p_cl_len);  l_cl_len  := <[Z.to_nat cid := len - 1]> db_p.(l_cl_len);
                                                               p_cl_red  := db_p.(p_cl_red);  l_cl_red  := db_p.(l_cl_red);
                                                               p_cl_garb := db_p.(p_cl_garb); l_cl_garb := db_p.(l_cl_garb);
                                                               p_cl_glue := db_p.(p_cl_glue); l_cl_glue := db_p.(l_cl_glue);
                                                               p_cl_pos  := db_p.(p_cl_pos);  l_cl_pos  := db_p.(l_cl_pos);
                                                               p_remap   := db_p.(p_remap);   l_remap   := db_p.(l_remap);
                                                               p_db_lits := db_p.(p_db_lits); l_db_lits := lits_end |}) in *.
                                                          set (kd_sh := {| kd_core := c_bt; kd_heur := kd_x.(kd_heur); kd_db := db_sh;
                                                                           kd_watch := w_p; kd_occ := kd_x.(kd_occ); kd_ext := kd_x.(kd_ext) |}) in *.
                                                          pose proof (db_set_cl_pos_wf c_bt.(kc_max_var) (elim_of_core c_bt) db_sh cid 2
                                                                        (kinv_db _ _ Hinv_sh) int_bound_2) as Hdb_pos_wf.
                                                          set (db_pos :=
                                                            {| kdb_num_clauses := db_p.(kdb_num_clauses);
                                                               kdb_clause_cap  := db_p.(kdb_clause_cap);
                                                               kdb_num_lits    := db_p.(kdb_num_lits);
                                                               kdb_lits_cap    := db_p.(kdb_lits_cap);
                                                               p_cl_off  := db_p.(p_cl_off);  l_cl_off  := db_p.(l_cl_off);
                                                               p_cl_len  := db_p.(p_cl_len);  l_cl_len  := <[Z.to_nat cid := len - 1]> db_p.(l_cl_len);
                                                               p_cl_red  := db_p.(p_cl_red);  l_cl_red  := db_p.(l_cl_red);
                                                               p_cl_garb := db_p.(p_cl_garb); l_cl_garb := db_p.(l_cl_garb);
                                                               p_cl_glue := db_p.(p_cl_glue); l_cl_glue := db_p.(l_cl_glue);
                                                               p_cl_pos  := db_p.(p_cl_pos);  l_cl_pos  := <[Z.to_nat cid := 2]> db_p.(l_cl_pos);
                                                               p_remap   := db_p.(p_remap);   l_remap   := db_p.(l_remap);
                                                               p_db_lits := db_p.(p_db_lits); l_db_lits := lits_end |}) in *.
                                                          iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplen_bp Hllen_bp Hcid Hw_l";
                                                            [reflexivity | reflexivity | reflexivity | lia | exact Hlk_len_bp |];
                                                            iIntros "Hk Hst Hkst Hplen_bp Hllen_bp Hcid Hw_l".
                                                          iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hppos_bp Hlpos_bp Hcid Htwo";
                                                            [reflexivity | reflexivity | reflexivity | lia | exact Hlk_pos_bp |];
                                                            iIntros "Hk Hst Hkst Hppos_bp Hlpos_bp Hcid Htwo".
                                                          iAssert (dbR kp 1 db_pos)
                                                            with "[Hnc_bp Hcc_bp Hnl_bp Hlc_bp Hpoff_bp Hplen_bp Hpred_bp Hpgarb_bp Hpglue_bp Hppos_bp Hprem_bp Hplits_bp Hloff_bp Hllen_bp Hlred_bp Hlgarb_bp Hlglue_bp Hlpos_bp Hlrem_bp Hllits_bp]" as "Hdb_pos".
                                                          { unfold dbR, db_pos; simpl; iFrame. }
                                                          iEval (unfold coreR) in "Hcore_bt".
                                                          iDestruct "Hcore_bt" as "[Hm_bt Hc_rbt]".
                                                          iStep wp_stmt_k_rebuild_watches with "Hm_r Hk Hst Hkst Hm_bt Hdb_pos Hwatch_p";
                                                            [reflexivity | rewrite Hmv_bt Hmv_x; exact HN_b | exact Hdb_pos_wf |
                                                             exact (WatchWF_to_RawWF _ _ _ Hwwf_bt) |].
                                                          iIntros (db_rw w_rw (Hdb_rw & Hperm_rw & Hirr_rw & Hcl_rw & Hwwf_rw))
                                                            "Hk Hst Hkst Hm_bt Hdb_rw Hw_rw".
                                                          iStep (wp_stmt_set_local_bool inc_tu _ "strengthened"%pstring) with "Hstr";
                                                            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hstr".
                                                          iApply wp_block_nil.
                                                          iApply (Kdel_int_elim r_p len);            [exact Logic.I | iFrame "Hr_l"].
                                                          iApply (Kdel_int_elim w_p_loc (len - 1));  [exact Logic.I | iFrame "Hw_l"].
                                                          iApply (Kdel_bool_elim sk_p _);            [exact Logic.I | iFrame "Hsk"].
                                                          iApply Kseq_elim_normal. iApply wp_block_nil.
                                                          iApply (Kdel_bool_elim iu_p iu_b);         [exact Logic.I | iFrame "Hiu"].
                                                          iApply (Kdel_int_elim j_p len);            [exact Logic.I | iFrame "Hj"].
                                                          iApply (Kdel_bool_elim pcf_p pcf);         [exact Logic.I | iFrame "Hpcf"].
                                                          iApply (Kdel_int_elim idx1_p 1);           [exact Logic.I | iFrame "Hidx1"].
                                                          iApply (Kdel_int_elim btsz_p _);           [exact Logic.I | iFrame "Hbtsz"].
                                                          iApply Kseq_elim_normal.
                                                          destruct Hperm_rw as (Hnc_rw & Hcc_rw & _ & Hlc_rw & _ & _ & _ & Hg_rw & _).
                                                          set (kd_rw := {| kd_core := c_bt; kd_heur := kd_x.(kd_heur); kd_db := db_rw;
                                                                           kd_watch := w_rw; kd_occ := kd_x.(kd_occ); kd_ext := kd_x.(kd_ext) |}).
                                                          assert (HF_rw : F_irred_of kd_rw = F_irred_of kd_sh)
                                                            by (unfold F_irred_of; simpl; rewrite Hirr_rw; reflexivity).
                                                          assert (Hinv_rw : KernelInv F0 kd_rw).
                                                          { pose proof (kinv_core _ _ Hinv_sh) as Hcwf_sh; simpl in Hcwf_sh.
                                                            change (kdb_num_clauses db_pos) with (kdb_num_clauses db_p) in Hnc_rw, Hwwf_rw.
                                                            rewrite -Hnc_rw in Hcwf_sh, Hwwf_rw.
                                                            constructor; simpl;
                                                              [exact Hcwf_sh | exact (kinv_heur _ _ Hinv_sh) | exact Hdb_rw |
                                                               exact Hwwf_rw |
                                                               change (kdb_clause_cap db_pos) with (kdb_clause_cap db_p) in Hcc_rw;
                                                               change (kdb_lits_cap db_pos) with (kdb_lits_cap db_p) in Hlc_rw;
                                                               rewrite Hcc_rw Hlc_rw; exact (kinv_occ _ _ Hinv_sh) |
                                                               exact (kinv_ext _ _ Hinv_sh) |].
                                                            constructor; simpl; [rewrite Hku_bt; discriminate|].
                                                            intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_sh) Hku_bt) as [Hpre_sh [Hent_sh _]].
                                                            change (level0_unit_clauses c_bt ++ active_irred_clauses db_rw) with (F_irred_of kd_rw).
                                                            rewrite HF_rw; refine (conj Hpre_sh (conj _ (reason_inv_level0 kd_rw Hcwf_sh Hlvl_bt))).
                                                            intros j0 Hj0 Hgj0; rewrite Hnc_rw in Hj0; rewrite Hg_rw in Hgj0.
                                                            rewrite (Hcl_rw j0 Hj0); exact (Hent_sh j0 Hj0 Hgj0). }
                                                          assert (Heq_id_rw : InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd_rw))
                                                            by (intros V; rewrite HF_rw; exact (iff_trans (Heq_id_bt V) (Heq_sh V))).
                                                          iApply (Hfinish_idx kd_rw true (bud_x - 1) ltac:(lia)
                                                                    Hinv_rw Heq_id_rw (eq_trans Hmv_bt Hmv_x) Hku_bt Hlvl_bt
                                                                    (eq_trans Hnc_rw (eq_trans Hnc_p Hnc_x)) Hel_bt_id Hh_x Ho_x He_x
                                                                    (fun Hbad => ltac:(discriminate))
                                                                    with "[$Hm_r $Hcv $Hcand $Hposi $Hidx $Hstr $Hoff $Hlen $Hgarb $Hkuc $Hcid $Hnc_l $Hbud $Htwo $Hst $Hk $Hout_c Hkst Hm_bt Hc_rbt Hheur_x Hdb_rw Hw_rw Hocc_x Hext_x]").
                                                          unfold kernel_rawR, coreR; simpl; iFrame.
                                                        + (* `rem_r = S rem_r'` (`0 <= r < len`) *)
                                                          intros rem_r'. unfold I_r.
                                                          iDestruct 1 as (r w_idx skipped lits_r (Hr_eq & Hr_b & Hcomp_r))
                                                            "(#Hm_r & Hr_l & Hw_l & Hsk & Hoff & Hlen & Hcand & Hst & Hk & Hkst & Hplits_bp & Hllits_bp & Hrest_r)".
                                                          assert (Hr_lt : 0 <= r < len) by lia.
                                                          pose proof Hcomp_r as (_ & _ & _ & Hw_b & _ & Hll_r & Hib_r & Hout_r).
                                                          assert (Hib_r_i  : int_bound r)         by (unfold int_bound; lia).
                                                          assert (Hib_r1_i : int_bound (r + 1))   by (unfold int_bound; lia).
                                                          assert (Hib_w_i  : int_bound w_idx)     by (unfold int_bound; lia).
                                                          assert (Hib_w1_i : int_bound (w_idx + 1)) by (unfold int_bound; lia).
                                                          set (src := off + r).
                                                          set (keep_l := z_nth db_p.(l_db_lits) src 0).
                                                          assert (Hib_src : int_bound src) by (unfold src, int_bound, MAX_ARENA_CAP in *; lia).
                                                          assert (Hsrc_lt : src < db_p.(kdb_lits_cap)) by (unfold src; rewrite Hlc_p; lia).
                                                          assert (Hlk_orig_r : db_p.(l_db_lits) !! Z.to_nat src = Some keep_l)
                                                            by (apply lookup_lt_z_nth; rewrite (dbwf_len_lits _ _ _ Hdbwf_bt); unfold src; lia).
                                                          assert (Hlk_cur_r : lits_r !! Z.to_nat src = Some keep_l)
                                                            by (rewrite (Hout_r src (or_intror ltac:(unfold src; lia))); exact Hlk_orig_r).
                                                          assert (Hib_keepl : int_bound keep_l)
                                                            by (unfold keep_l; eapply Forall_z_nth; [exact (dbwf_ib_lits _ _ _ Hdbwf_bt) | rewrite (dbwf_len_lits _ _ _ Hdbwf_bt); unfold src; lia]).
                                                          iStep (wp_cmp_locals inc_tu _ Blt "r"%pstring "len"%pstring r_p len_p 1 1 r len true)
                                                            with "Hr_l Hlen";
                                                            [reflexivity | reflexivity | exact Hib_r_i | exact Hib_len | solve_cmp |].
                                                          iIntros (ft_r Hft_r) "[Hr_l Hlen]". iExists true. iSplitR; [done|].
                                                          iStep (wp_decl_int_op_vars inc_tu _ "src_p"%pstring "off"%pstring "r"%pstring Badd)
                                                            with "Hoff Hr_l";
                                                            [discriminate | discriminate | reflexivity | reflexivity |
                                                             exact Hib_off | exact Hib_r_i | exact Hib_src | reflexivity |];
                                                            iIntros (srcp_p) "Hoff Hr_l Hsrcp".
                                                          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits_bp Hllits_bp Hsrcp";
                                                            [discriminate | reflexivity | reflexivity | unfold src; lia | exact Hlk_cur_r |];
                                                            iIntros (keepl_p) "Hk Hst Hkst Hplits_bp Hllits_bp Hsrcp Hkeepl".
                                                          iApply (wp_decl_bool_const inc_tu); iIntros (dosk_p) "Hdosk".
                                                          (* Factor out `[if (do_skip) ...; r = r + 1]` continuation `Hafter_dosk`: *)
                                                          match goal with |- _ (wp_block _ ?rho_ds (_ :: ?ss_ds) ?K_ds) =>
                                                            set (ρ_ds0 := rho_ds); set (ss_ds0 := ss_ds); set (K_ds0 := K_ds)
                                                          end.
                                                          assert (Hafter_dosk : forall (dosk_b : bool),
                                                            (dosk_b = true -> skipped = false /\ keep_l = cand_lit) ->
                                                            (dosk_b = false -> skipped = true \/ keep_l <> cand_lit) ->
                                                            denoteModule inc_tu **
                                                            dosk_p  |-> primR Tbool 1$m (Vbool dosk_b) **
                                                            keepl_p |-> primR Tint 1$m (Vint keep_l) **
                                                            srcp_p  |-> primR Tint 1$m (Vint src) **
                                                            r_p     |-> primR Tint 1$m (Vint r) **
                                                            w_p_loc |-> primR Tint 1$m (Vint w_idx) **
                                                            sk_p    |-> primR Tbool 1$m (Vbool skipped) **
                                                            off_p   |-> primR Tint 1$m (Vint off) **
                                                            len_p   |-> primR Tint 1$m (Vint len) **
                                                            cand_p  |-> primR Tint 1$m (Vint cand_lit) **
                                                            this    |-> structR inc_cls 1$m **
                                                            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                                                            kp      |-> structR kernel_cls 1$m **
                                                            kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_db_lits)) **
                                                            int_arrR 1 db_p.(p_db_lits) lits_r **
                                                            (iu_p   |-> primR Tbool 1$m (Vbool iu_b) **
                                                             j_p    |-> primR Tint 1$m (Vint len) **
                                                             pcf_p  |-> primR Tbool 1$m (Vbool pcf) **
                                                             idx1_p |-> primR Tint 1$m (Vint 1) **
                                                             btsz_p |-> primR Tint 1$m (Vint c_x.(kc_trail_sz)) **
                                                             cv_p   |-> primR Tint 1$m (Vint cv) **
                                                             posi_p |-> primR Tint 1$m (Vint pos_i) **
                                                             idx_p  |-> primR Tint 1$m (Vint idx) **
                                                             str_p  |-> primR Tbool 1$m (Vbool false) **
                                                             garb_p |-> primR Tint 1$m (Vint garb) **
                                                             kuc_p  |-> primR Tbool 1$m (Vbool false) **
                                                             cid_p  |-> primR Tint 1$m (Vint cid) **
                                                             nc_p   |-> primR Tint 1$m (Vint NC) **
                                                             bud_p  |-> primR Tint 1$m (Vint (bud_x - 1)) **
                                                             two_p  |-> primR Tint 1$m (Vint 2) **
                                                             coreR kp 1 c_bt **
                                                             heurR kp 1 kd_x.(kd_heur) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_num_clauses)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_clause_cap)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_num_lits)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db_p.(kdb_lits_cap)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_off)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_len)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_red)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_garb)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_glue)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_cl_pos)) **
                                                             kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db_p.(p_remap)) **
                                                             int_arrR 1 db_p.(p_cl_off) db_p.(l_cl_off) **
                                                             int_arrR 1 db_p.(p_cl_len) db_p.(l_cl_len) **
                                                             int_arrR 1 db_p.(p_cl_red) db_p.(l_cl_red) **
                                                             int_arrR 1 db_p.(p_cl_garb) db_p.(l_cl_garb) **
                                                             int_arrR 1 db_p.(p_cl_glue) db_p.(l_cl_glue) **
                                                             int_arrR 1 db_p.(p_cl_pos) db_p.(l_cl_pos) **
                                                             int_arrR 1 db_p.(p_remap) db_p.(l_remap) **
                                                             watchR kp 1 w_p **
                                                             occR kp 1 kd_x.(kd_occ) **
                                                             extR kp 1 kd_x.(kd_ext) **
                                                             OutF_inst)
                                                            |-- wp_block inc_tu ρ_ds0 ss_ds0 K_ds0).
                                                          { unfold ρ_ds0, ss_ds0, K_ds0.
                                                            intros dosk_b Hds_t Hds_f.
                                                            iIntros "(#Hm_ds & Hdosk & Hkeepl & Hsrcp & Hr_l & Hw_l & Hsk & Hoff & Hlen & Hcand & Hst & Hk & Hkst & Hplits_bp & Hllits_bp & Hrest_r)".
                                                            iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ dosk_b
                                                                      (dosk_p |-> primR Tbool 1$m (Vbool dosk_b)))
                                                              with "Hdosk";
                                                              [intros ?; apply wp_op_local_bool_only; reflexivity |].
                                                            iSplit.
                                                            - (* `do_skip == true`: `skipped = true; r = r + 1;` *)
                                                              iIntros (Hds_eq_t) "Hdosk".
                                                              destruct (Hds_t Hds_eq_t) as [Hsk_f Heq_kc]; subst skipped.
                                                              iStep (wp_stmt_set_local_bool inc_tu _ "skipped"%pstring) with "Hsk";
                                                                [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hsk".
                                                              iApply wp_block_nil. iApply Kseq_elim_normal.
                                                              iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Badd) with "Hr_l";
                                                                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_r_i | exact int_bound_1 | exact Hib_r1_i | reflexivity |];
                                                                iIntros "Hr_l".
                                                              iApply wp_block_nil.
                                                              iApply (Kdel_bool_elim dosk_p dosk_b);  [exact Logic.I | iFrame "Hdosk"].
                                                              iApply (Kdel_int_elim keepl_p keep_l);  [exact Logic.I | iFrame "Hkeepl"].
                                                              iApply (Kdel_int_elim srcp_p src);      [exact Logic.I | iFrame "Hsrcp"].
                                                              iApply Kloop_elim_normal. iNext.
                                                              unfold I_r; iExists (r + 1), w_idx, true, lits_r; iFrame "∗ #"; iPureIntro.
                                                              refine (conj ltac:(lia) (conj ltac:(lia) _)).
                                                              apply inst_compact_inv_skip; [exact Hoff_ge | unfold src in Hlk_orig_r; congruence | exact Hcomp_r].
                                                            - (* `do_skip == false`: `int dst_p = off + w; k->db_lits[dst_p] = keep_l; w = w + 1; r = r + 1;` *)
                                                              iIntros (Hds_eq_f) "Hdosk".
                                                              pose proof (Hds_f Hds_eq_f) as Hkeep_ok.
                                                              set (dst := off + w_idx).
                                                              assert (Hib_dst : int_bound dst) by (unfold dst, int_bound, MAX_ARENA_CAP in *; lia).
                                                              destruct (lookup_lt_is_Some_2 lits_r (Z.to_nat dst) ltac:(unfold dst; lia)) as [old_dst Hlk_dst].
                                                              iStep (wp_decl_int_op_vars inc_tu _ "dst_p"%pstring "off"%pstring "w"%pstring Badd)
                                                                with "Hoff Hw_l";
                                                                [discriminate | discriminate | reflexivity | reflexivity |
                                                                 exact Hib_off | exact Hib_w_i | exact Hib_dst | reflexivity |];
                                                                iIntros (dstp_p) "Hoff Hw_l Hdstp".
                                                              iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplits_bp Hllits_bp Hdstp Hkeepl";
                                                                [reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |];
                                                                iIntros "Hk Hst Hkst Hplits_bp Hllits_bp Hdstp Hkeepl".
                                                              iStep (wp_stmt_op_local_const inc_tu _ "w"%pstring Badd) with "Hw_l";
                                                                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_w_i | exact int_bound_1 | exact Hib_w1_i | reflexivity |];
                                                                iIntros "Hw_l".
                                                              iApply wp_block_nil.
                                                              iApply (Kdel_int_elim dstp_p dst); [exact Logic.I | iFrame "Hdstp"].
                                                              iApply Kseq_elim_normal.
                                                              iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Badd) with "Hr_l";
                                                                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_r_i | exact int_bound_1 | exact Hib_r1_i | reflexivity |];
                                                                iIntros "Hr_l".
                                                              iApply wp_block_nil.
                                                              iApply (Kdel_bool_elim dosk_p dosk_b);  [exact Logic.I | iFrame "Hdosk"].
                                                              iApply (Kdel_int_elim keepl_p keep_l);  [exact Logic.I | iFrame "Hkeepl"].
                                                              iApply (Kdel_int_elim srcp_p src);      [exact Logic.I | iFrame "Hsrcp"].
                                                              iApply Kloop_elim_normal. iNext.
                                                              unfold I_r; iExists (r + 1), (w_idx + 1), skipped, (<[Z.to_nat dst := keep_l]> lits_r);
                                                                iFrame "∗ #"; iPureIntro.
                                                              refine (conj ltac:(lia) (conj ltac:(lia) _)).
                                                              exact (inst_compact_inv_write db_p.(l_db_lits) db_p.(kdb_lits_cap) off cand_lit r w_idx keep_l skipped lits_r
                                                                       Hoff_ge Hsrc_lt Hib_keepl Hlk_orig_r Hkeep_ok Hcomp_r). }
                                                          (* Execute `if (!skipped) { if (keep_l == cand_lit) { do_skip = true; } }` *)
                                                          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (negb skipped)
                                                                    (sk_p |-> primR Tbool 1$m (Vbool skipped)))
                                                            with "Hsk";
                                                            [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
                                                          iSplit.
                                                          * iIntros (Hnsk_t) "Hsk".
                                                            assert (Hsk_f : skipped = false) by (destruct skipped; [discriminate | reflexivity]).
                                                            iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (keep_l = cand_lit))
                                                                      (keepl_p |-> primR Tint 1$m (Vint keep_l) ** cand_p |-> primR Tint 1$m (Vint cand_lit)))
                                                              with "Hkeepl Hcand";
                                                              [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_keepl | exact Hib_cand | reflexivity] |].
                                                            iSplit.
                                                            -- iIntros (Heq_kc_b) "[Hkeepl Hcand]". apply bool_decide_eq_true in Heq_kc_b.
                                                               iStep (wp_stmt_set_local_bool inc_tu _ "do_skip"%pstring) with "Hdosk";
                                                                 [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hdosk".
                                                               iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                               iApply Kseq_elim_normal.
                                                               iApply (Hafter_dosk true (fun _ => conj Hsk_f Heq_kc_b) (fun Hbad => ltac:(discriminate)));
                                                                 iFrame "∗ #".
                                                            -- iIntros (Hne_kc_b) "[Hkeepl Hcand]". apply bool_decide_eq_false in Hne_kc_b.
                                                               iApply wp_block_nil. iApply Kseq_elim_normal.
                                                               iApply (Hafter_dosk false (fun Hbad => ltac:(discriminate)) (fun _ => or_intror Hne_kc_b));
                                                                 iFrame "∗ #".
                                                          * iIntros (Hnsk_f) "Hsk".
                                                            assert (Hsk_t : skipped = true) by (destruct skipped; [reflexivity | discriminate]).
                                                            iApply (Hafter_dosk false (fun Hbad => ltac:(discriminate)) (fun _ => or_introl Hsk_t));
                                                              iFrame "∗ #".
                                                        + (* Establish `I_r` at `r = 0, w = 0, skipped = false` *)
                                                          unfold I_r; iExists 0, 0, false, db_p.(l_db_lits); iFrame "∗ #"; iPureIntro.
                                                          exact (conj ltac:(lia) (conj ltac:(lia)
                                                                   (inst_compact_inv_init db_p.(l_db_lits) db_p.(kdb_lits_cap) off cand_lit
                                                                      (dbwf_len_lits _ _ _ Hdbwf_bt) (dbwf_ib_lits _ _ _ Hdbwf_bt)))).
                                                      - (* `inst_unsat == false`: no strengthening, advance `idx` on `kd_bt`! *)
                                                        iIntros (_) "Hiu".
                                                        iApply wp_block_nil.
                                                        iApply (Kdel_bool_elim iu_p iu_b);   [exact Logic.I | iFrame "Hiu"].
                                                        iApply (Kdel_int_elim j_p len);      [exact Logic.I | iFrame "Hj"].
                                                        iApply (Kdel_bool_elim pcf_p pcf);   [exact Logic.I | iFrame "Hpcf"].
                                                        iApply (Kdel_int_elim idx1_p 1);     [exact Logic.I | iFrame "Hidx1"].
                                                        iApply (Kdel_int_elim btsz_p _);     [exact Logic.I | iFrame "Hbtsz"].
                                                        iApply Kseq_elim_normal.
                                                        iApply (Hfinish_idx kd_bt false (bud_x - 1) ltac:(lia)
                                                                  Hinv_bt Heq_id_bt (eq_trans Hmv_bt Hmv_x) Hku_bt Hlvl_bt
                                                                  (eq_trans Hnc_p Hnc_x) Hel_bt_id Hh_x Ho_x He_x
                                                                  (fun _ => conj (eq_trans (f_equal (fun l => z_nth l cid 1) Hg_p) Hg_x)
                                                                            (conj (eq_trans (f_equal (fun l => z_nth l cid 0) Hlen_p) Hlen_x)
                                                                                  (eq_trans (f_equal (fun l => z_nth l cid 0) Hoff_p) Hoff_x)))
                                                                  with "[$Hm_ap $Hcv $Hcand $Hposi $Hidx $Hstr $Hoff $Hlen $Hgarb $Hkuc $Hcid $Hnc_l $Hbud $Htwo $Hst $Hk $Hout_c Hkst Hcore_bt Hheur_x Hdb_p Hwatch_p Hocc_x Hext_x]").
                                                        unfold kernel_rawR; simpl; iFrame. }
                                                    (* Execute `if (!inst_unsat) { int confl = k->propagate(); if (confl >= 0) { inst_unsat = true; } }` *)
                                                    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (negb pcf)
                                                              (iu_p |-> primR Tbool 1$m (Vbool pcf)))
                                                      with "Hiu";
                                                      [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
                                                    iSplit.
                                                    +++++ (* `pcf == false`: run `k->propagate()` *)
                                                          iIntros (Hnpcf_t) "Hiu".
                                                          assert (Hpcf_f : pcf = false) by (destruct pcf; [discriminate | reflexivity]).
                                                          assert (Hdbwf_a : DbWF c_a.(kc_max_var) (elim_of_core c_a) db_x).
                                                          { rewrite Hmv_a; apply (DbWF_mono_elim_false _ (elim_of_core c_x));
                                                              [intros u; right; exact (Hel_a u) | exact Hdbwf_x]. }
                                                          assert (Hwwf_a : WatchWF c_a.(kc_max_var) db_x.(kdb_num_clauses) kd_x.(kd_watch))
                                                            by (rewrite Hmv_a; exact Hwwf_x).
                                                          iStep wp_decl_k_propagate_raw with "Hm_a Hk Hst Hkst Hcore_a Hdb_x Hwatch_x";
                                                            [reflexivity | exact Hcwf_a | exact Hdbwf_a | exact Hwwf_a |].
                                                          iIntros (cf_p confl c_p db_p w_p
                                                                     (Hcwf_p & Hdbwf_p & Hwwf_p & Hmv_p & Hku_p & Hlvl_p & _ & Hel_p & Hl0_p & Hperm_p & Hext_p & Hcf_cases))
                                                            "Hk Hst Hkst Hcore_p Hdb_p Hwatch_p Hcf".
                                                          rewrite Hmv_a in Hmv_p; rewrite Hnu_a in Hku_p; rewrite Hlvl_a in Hlvl_p.
                                                          pose proof (Hl0_p ltac:(lia)) as Hl0_pa; rewrite Hl0_a in Hl0_pa.
                                                          assert (Hel_px : forall u : Z, elim_of_core c_p u = elim_of_core c_x u)
                                                            by (intros u; exact (eq_trans (Hel_p u) (Hel_a u))).
                                                          pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf_p);
                                                          pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_p).
                                                          assert (Hib_cf : int_bound confl)
                                                            by (destruct Hcf_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                                                          iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (confl >= 0))
                                                                    (cf_p |-> primR Tint 1$m (Vint confl)))
                                                            with "Hcf";
                                                            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cf | exact int_bound_0 | solve_cmp] |].
                                                          iSplit.
                                                          ***** (* `confl >= 0`: `inst_unsat = true;` *)
                                                                iIntros (Hcf_ge_b) "Hcf". apply bool_decide_eq_true in Hcf_ge_b.
                                                                destruct Hcf_cases as [[-> _] | [Hcf_lo [Hcf_hi [Hcf_g Hcf_all]]]]; [lia|].
                                                                iStep (wp_stmt_set_local_bool inc_tu _ "inst_unsat"%pstring) with "Hiu";
                                                                  [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hiu".
                                                                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                                iApply (Kdel_int_elim cf_p confl); [exact Logic.I | iFrame "Hcf"].
                                                                iApply Kseq_elim_normal.
                                                                iApply (Hafter_prop true c_p db_p w_p confl
                                                                          Hcwf_p Hmv_p Hku_p Hlvl_p Hel_px Hl0_pa Hdbwf_p Hperm_p Hwwf_p
                                                                          (fun Hbad => ltac:(congruence))
                                                                          (fun _ _ => conj Hext_p (conj (conj Hcf_lo Hcf_hi) (conj Hcf_g Hcf_all))));
                                                                  iFrame "∗ #".
                                                          ***** (* `confl < 0`: `inst_unsat` stays `false` (`pcf = false`) *)
                                                                iIntros (_) "Hcf".
                                                                iApply wp_block_nil.
                                                                iApply (Kdel_int_elim cf_p confl); [exact Logic.I | iFrame "Hcf"].
                                                                iApply Kseq_elim_normal.
                                                                iApply (Hafter_prop pcf c_p db_p w_p confl
                                                                          Hcwf_p Hmv_p Hku_p Hlvl_p Hel_px Hl0_pa Hdbwf_p Hperm_p Hwwf_p
                                                                          (fun Hbad => ltac:(congruence))
                                                                          (fun Hbad _ => ltac:(congruence)));
                                                                  iFrame "∗ #".
                                                    +++++ (* `pcf == true`: skip `k->propagate()`, `inst_unsat` is already `true`! *)
                                                          iIntros (Hnpcf_f) "Hiu".
                                                          assert (Hpcf_t : pcf = true) by (destruct pcf; [reflexivity | discriminate]).
                                                          assert (Hdbwf_a : DbWF c_a.(kc_max_var) (elim_of_core c_a) db_x).
                                                          { rewrite Hmv_a; apply (DbWF_mono_elim_false _ (elim_of_core c_x));
                                                              [intros u; right; exact (Hel_a u) | exact Hdbwf_x]. }
                                                          assert (Hwwf_a : WatchWF c_a.(kc_max_var) db_x.(kdb_num_clauses) kd_x.(kd_watch))
                                                            by (rewrite Hmv_a; exact Hwwf_x).
                                                          iApply (Hafter_prop pcf c_a db_x kd_x.(kd_watch) 0
                                                                    Hcwf_a Hmv_a Hnu_a Hlvl_a Hel_a Hl0_a Hdbwf_a (DbClausePerm_refl db_x) Hwwf_a
                                                                    (fun _ => conj Hpcf_t eq_refl)
                                                                    (fun _ Hbad => ltac:(congruence)));
                                                            iFrame "∗ #".
                                              ----- (* `rem_j = S rem_j'` (`0 <= j < len`): assumption step *)
                                                    intros rem_j'. unfold I_j.
                                                    iDestruct 1 as (j c_j pcf (Hj_eq & Hj_b & Hassump_j))
                                                      "(#Hm_j & Hj & Hlen & Hidx & Hoff & Hpcf & Hst & Hk & Hkst & Hcore_j & Hplits & Hllits & Hrest_j)".
                                                    assert (Hj_lt : 0 <= j < len) by lia.
                                                    assert (Hib_j  : int_bound j)       by (unfold int_bound; lia).
                                                    assert (Hib_j1 : int_bound (j + 1)) by (unfold int_bound; lia).
                                                    pose proof Hassump_j as (Hcwf_j & Hmv_j & _ & _ & _ & Hel_j & _ & _ & _).
                                                    iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "len"%pstring j_p len_p 1 1 j len true)
                                                      with "Hj Hlen";
                                                      [reflexivity | reflexivity | exact Hib_j | exact Hib_len | solve_cmp |].
                                                    iIntros (ft_j Hft_j) "[Hj Hlen]". iExists true. iSplitR; [done|].
                                                    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (j <> idx))
                                                              (j_p |-> primR Tint 1$m (Vint j) ** idx_p |-> primR Tint 1$m (Vint idx)))
                                                      with "Hj Hidx";
                                                      [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_j | exact Hib_idx | reflexivity] |].
                                                    iSplit.
                                                    +++++ (* `j != idx` *)
                                                          iIntros (Hj_ne_b) "[Hj Hidx]". apply bool_decide_eq_true in Hj_ne_b.
                                                          set (pos_j := off + j).
                                                          set (other := z_nth db_x.(l_db_lits) pos_j 0).
                                                          assert (Hib_posj : int_bound pos_j) by (unfold pos_j, int_bound, MAX_ARENA_CAP in *; lia).
                                                          assert (Hlk_oth : db_x.(l_db_lits) !! Z.to_nat pos_j = Some other)
                                                            by (apply lookup_lt_z_nth; unfold pos_j; lia).
                                                          assert (Hoth_in_x : In other (clause_of_db db_x cid)).
                                                          { unfold clause_of_db; rewrite Hoff_x Hlen_x.
                                                            exact (lookup_in_z_slice _ off len j other Hoff_ge Hj_lt Hlk_oth). }
                                                          destruct (Hcl_vx' other Hoth_in_x) as [Hv_oth Hel_oth].
                                                          assert (Hv_oth_j : CdclModel.valid_lit_n c_j.(kc_max_var) other)
                                                            by (rewrite Hmv_j; exact Hv_oth).
                                                          assert (Hib_oth  : int_bound other)
                                                            by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                                          assert (Hib_noth : int_bound (-other))
                                                            by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                                          set (ov := assign_of_core c_j other).
                                                          destruct (cwf_vals_sym _ _ Hcwf_j other Hv_oth_j) as [Hov_tri Hsy_j]; fold ov in Hov_tri, Hsy_j.
                                                          assert (Hib_ov : int_bound ov)
                                                            by (destruct Hov_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                                          iStep (wp_decl_int_op_vars inc_tu _ "pos_j"%pstring "off"%pstring "j"%pstring Badd)
                                                            with "Hoff Hj";
                                                            [discriminate | discriminate | reflexivity | reflexivity |
                                                             exact Hib_off | exact Hib_j | exact Hib_posj | reflexivity |];
                                                            iIntros (posj_p) "Hoff Hj Hposj".
                                                          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hposj";
                                                            [discriminate | reflexivity | reflexivity | unfold pos_j; lia | exact Hlk_oth |];
                                                            iIntros (oth_p) "Hk Hst Hkst Hplits Hllits Hposj Hoth".
                                                          iStep wp_decl_k_val with "Hm_j Hk Hst Hkst Hcore_j Hoth";
                                                            [discriminate | reflexivity | reflexivity | exact Hcwf_j | exact Hv_oth_j |];
                                                            iIntros (ov_p) "Hk Hst Hkst Hcore_j Hoth Hov".
                                                          iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (ov > 0))
                                                                    (ov_p |-> primR Tint 1$m (Vint ov)))
                                                            with "Hov";
                                                            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_ov | exact int_bound_0 | solve_cmp] |].
                                                          iSplit.
                                                          ***** (* `ov > 0`: `pre_confl = true;` *)
                                                                iIntros (Hov_gt_b) "Hov". apply bool_decide_eq_true in Hov_gt_b.
                                                                assert (Ha_oth_1 : assign_of_core c_j other = 1)
                                                                  by (unfold ov in Hov_gt_b; destruct Hov_tri as [He | [He | He]]; lia).
                                                                iStep (wp_stmt_set_local_bool inc_tu _ "pre_confl"%pstring) with "Hpcf";
                                                                  [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpcf".
                                                                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                                iApply (Kdel_int_elim ov_p ov);       [exact Logic.I | iFrame "Hov"].
                                                                iApply (Kdel_int_elim oth_p other);   [exact Logic.I | iFrame "Hoth"].
                                                                iApply (Kdel_int_elim posj_p pos_j);  [exact Logic.I | iFrame "Hposj"].
                                                                iApply Kseq_elim_normal.
                                                                iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                                                                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_j | exact int_bound_1 | exact Hib_j1 | reflexivity |];
                                                                  iIntros "Hj".
                                                                iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                                unfold I_j; iExists (j + 1), c_j, true; iFrame "∗ #"; iPureIntro.
                                                                exact (conj ltac:(lia) (conj ltac:(lia)
                                                                         (inst_assump_inv_true c_x db_x off idx cand_lit j c_j pcf
                                                                            Hcwf_x (proj1 Hj_b) Hj_ne_b Hv_oth Ha_oth_1 Hassump_j))).
                                                          ***** (* `ov <= 0`: `else if (ov == 0)` *)
                                                                iIntros (Hov_le_b) "Hov". apply bool_decide_eq_false in Hov_le_b.
                                                                iApply (wp_if_then_r_inc _ _ _ [] _ (bool_decide (ov = 0))
                                                                          (ov_p |-> primR Tint 1$m (Vint ov))
                                                                          with "[$Hov Hoth Hposj Hj Hlen Hidx Hoff Hpcf Hst Hk Hkst Hcore_j Hplits Hllits Hrest_j]");
                                                                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_ov | exact int_bound_0 | solve_cmp] |].
                                                                iSplit.
                                                                ------ (* `ov == 0`: `int neg_other = -other; k->assign_lit(neg_other, -1);` *)
                                                                       iIntros (Hov_0_b) "Hov". apply bool_decide_eq_true in Hov_0_b.
                                                                       assert (Hv_noth_j : CdclModel.valid_lit_n c_j.(kc_max_var) (-other))
                                                                         by exact (CdclModel.valid_lit_n_neg _ _ Hv_oth_j).
                                                                       assert (Hel_noth_j : elim_of_core c_j (SatModel.lit_var (-other)) = false)
                                                                         by (rewrite SatModel.lit_var_neg (Hel_j _); exact Hel_oth).
                                                                       assert (Ha_noth_0 : assign_of_core c_j (-other) = 0)
                                                                         by (rewrite Hsy_j; unfold ov in Hov_0_b; lia).
                                                                       iStep wp_decl_int_neg_var with "Hoth";
                                                                         [discriminate | reflexivity | exact Hib_oth | exact Hib_noth |];
                                                                         iIntros (noth_p) "Hoth Hnoth".
                                                                       iStep wp_stmt_k_assign_lit_neg1 with "Hm_j Hk Hst Hkst Hcore_j Hnoth";
                                                                         [reflexivity | reflexivity | exact Hcwf_j | exact Hv_noth_j | exact Hel_noth_j | exact Ha_noth_0 |];
                                                                         iIntros "Hk Hst Hkst Hcore_j Hnoth".
                                                                       iApply wp_block_nil.
                                                                       iApply (Kdel_int_elim noth_p (-other)); [exact Logic.I | iFrame "Hnoth"].
                                                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                                                       iApply (Kdel_int_elim ov_p ov);         [exact Logic.I | iFrame "Hov"].
                                                                       iApply (Kdel_int_elim oth_p other);     [exact Logic.I | iFrame "Hoth"].
                                                                       iApply (Kdel_int_elim posj_p pos_j);    [exact Logic.I | iFrame "Hposj"].
                                                                       iApply Kseq_elim_normal.
                                                                       iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                                                                         [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_j | exact int_bound_1 | exact Hib_j1 | reflexivity |];
                                                                         iIntros "Hj".
                                                                       iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                                       unfold I_j; iExists (j + 1), (core_assign_lit c_j (-other) (-1)), pcf; iFrame "∗ #"; iPureIntro.
                                                                       exact (conj ltac:(lia) (conj ltac:(lia)
                                                                                (proj2 (inst_assump_inv_open c_x db_x off idx cand_lit j c_j pcf
                                                                                          (proj1 Hj_b) Hj_ne_b Hv_oth Hel_oth Hov_0_b Hassump_j Hv_cand)))).
                                                                ------ (* `ov < 0` (`assign_of_core c_j other = -1`): already falsified! *)
                                                                       iIntros (Hov_ne0_b) "Hov". apply bool_decide_eq_false in Hov_ne0_b.
                                                                       assert (Ha_oth_m1 : assign_of_core c_j other = -1)
                                                                         by (unfold ov in Hov_le_b, Hov_ne0_b; destruct Hov_tri as [He | [He | He]]; lia).
                                                                       iApply wp_block_nil.
                                                                       iApply (Kdel_int_elim ov_p ov);      [exact Logic.I | iFrame "Hov"].
                                                                       iApply (Kdel_int_elim oth_p other);  [exact Logic.I | iFrame "Hoth"].
                                                                       iApply (Kdel_int_elim posj_p pos_j); [exact Logic.I | iFrame "Hposj"].
                                                                       iApply Kseq_elim_normal.
                                                                       iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                                                                         [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_j | exact int_bound_1 | exact Hib_j1 | reflexivity |];
                                                                         iIntros "Hj".
                                                                       iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                                       unfold I_j; iExists (j + 1), c_j, pcf; iFrame "∗ #"; iPureIntro.
                                                                       exact (conj ltac:(lia) (conj ltac:(lia)
                                                                                (inst_assump_inv_skip c_x db_x off idx cand_lit j c_j pcf
                                                                                   (proj1 Hj_b) (or_intror Ha_oth_m1) Hassump_j))).
                                                    +++++ (* `j == idx`: skip candidate slot *)
                                                          iIntros (Hj_eq_idx_b) "[Hj Hidx]". apply bool_decide_eq_false in Hj_eq_idx_b.
                                                          assert (Hj_eq_idx : j = idx) by lia.
                                                          iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                                                            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hib_j | exact int_bound_1 | exact Hib_j1 | reflexivity |];
                                                            iIntros "Hj".
                                                          iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                          unfold I_j; iExists (j + 1), c_j, pcf; iFrame "∗ #"; iPureIntro.
                                                          exact (conj ltac:(lia) (conj ltac:(lia)
                                                                   (inst_assump_inv_skip c_x db_x off idx cand_lit j c_j pcf
                                                                      (proj1 Hj_b) (or_introl Hj_eq_idx) Hassump_j))).
                                              ----- (* Establish `I_j` at `j = 0` *)
                                                    unfold I_j; iExists 0, (core_assign_lit (core_bump_level c_x) cand_lit (-1)), false;
                                                      iFrame "∗ #"; iPureIntro.
                                                    exact (conj ltac:(lia) (conj ltac:(lia)
                                                             (inst_assump_inv_init c_x db_x off idx cand_lit
                                                                Hcwf_x Hnu_x Hlvl_x Hv_cand Hel_cand Hcv0_b))).
                                         **** (* `cv != 0`: root-assigned literal, advance `idx` *)
                                              iIntros (_) "Hcv".
                                              iApply (Hfinish_idx kd_x false bud_x Hbx_b
                                                        Hinv_x Heq_x Hmv_x Hnu_x Hlvl_x Hnc_x Hel_x Hh_x Ho_x He_x Hstr_f);
                                                iFrame "∗ #".
                           *** (* `idx >= len` in `S rem_x'` (early exit via `idx = len`): exit inner loop *)
                               apply bool_decide_eq_false_1 in Hidx_lt_b.
                               replace idx with len in * by lia.
                               iExists false. iSplitR; [done|].
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim idx_p len);    [exact Logic.I | iFrame "Hidx"].
                               iApply (Kdel_bool_elim str_p str_b); [exact Logic.I | iFrame "Hstr"].
                               iApply (Kdel_int_elim off_p off);    [exact Logic.I | iFrame "Hoff"].
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal.
                               iApply (Hfinish_cid kd_x bud_x Hbx_b Hinv_x Heq_x Hmv_x Hnu_x Hlvl_x Hnc_x Hel_x Hh_x Ho_x He_x);
                                 iFrame "∗ #".
                       +++ (* Establish `I_idx` at `idx = 0, str_b = false` *)
                           unfold I_idx; iExists kd_c, 0, budget, false; iFrame "∗ #"; iPureIntro.
                           exact (conj ltac:(lia) (conj (fun Hbad => ltac:(discriminate)) (conj ltac:(lia) (conj Hbud_b
                                    (conj Hinv_c (conj Heq_c (conj Hmv_c (conj Hnu_c (conj Hlvl_c
                                    (conj Hnc_c (conj Hel_c (conj Hh_c (conj Ho_c (conj He_c
                                    (fun _ => conj Hg0_b (conj eq_refl eq_refl)))))))))))))))).
                   --- (* `len > 8`: skip clause *)
                       iIntros (_) "Hlen".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal.
                       iApply (Hfinish_cid kd_c budget Hbud_b Hinv_c Heq_c Hmv_c Hnu_c Hlvl_c Hnc_c Hel_c Hh_c Ho_c He_c);
                         iFrame "∗ #".
                ** (* `len < 3`: skip clause *)
                   iIntros (_) "Hlen".
                   iApply wp_block_nil. iApply Kseq_elim_normal.
                   iApply (Hfinish_cid kd_c budget Hbud_b Hinv_c Heq_c Hmv_c Hnu_c Hlvl_c Hnc_c Hel_c Hh_c Ho_c He_c);
                     iFrame "∗ #".
             ++ (* `garb != 0`: garbage clause, advance `cid` *)
                iIntros (_) "Hgarb".
                iApply (Hfinish_cid kd_c budget Hbud_b Hinv_c Heq_c Hmv_c Hnu_c Hlvl_c Hnc_c Hel_c Hh_c Ho_c He_c);
                  iFrame "∗ #".
        * (* `cid >= NC` in `S rem_c'` (early exit via `cid = nc`): exit outer loop *)
          apply bool_decide_eq_false_1 in Hcid_lt_b.
          replace cid with NC in * by lia.
          iExists false. iSplitR; [done|].
          unfold OutF_inst, PostQ_inst.
          iDestruct "Hout_c" as "(Hku0 & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & HQ)".
          iApply wp_block_nil.
          iApply (Kdel_int_elim cid_p NC);     [exact Logic.I | iFrame "Hcid"].
          iApply (Kdel_int_elim nc_p NC);      [exact Logic.I | iFrame "Hnc_l"].
          iApply (Kdel_int_elim bud_p budget); [exact Logic.I | iFrame "Hbud"].
          iApply (Kdel_int_elim two_p 2);      [exact Logic.I | iFrame "Htwo"].
          iApply (Kdel_bool_elim ku0_p false); [exact Logic.I | iFrame "Hku0"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          destruct (iai_prot_cover _ _ _ _ Hact0) as [_ [Hp2_0 _]].
          pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                        idt idt.(id_scratch) kd_c Hact0 Hpu0_f Hku0_f Hinv_c
                        Hmv_c Hnu_c Hlvl_c
                        (fun u Hu Hpu => eq_trans (Hel_c u) (Hp2_0 Hpu0_f Hku0_f u Hu Hpu))
                        He_c Hscwf0 Heq_c) as Hact_fin.
          iApply ("HQ" $! rp (idt_update_kd_sc idt idt.(id_scratch) kd_c)
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkraw_c] Hrp").
          -- simpl; rewrite Hh_c; refine (conj Hmv_c (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (conj eq_refl (conj (fun Hbad => ltac:(congruence))
                      (fun _ => conj eq_refl (conj Hlvl_c eq_refl))))))))))))))).
          -- unfold inc_activeR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hact_fin.
      + (* Establish initial `I_cid (S (Z.to_nat NC))` *)
        iEval (rewrite (f_equal Vbool Hku1_f)) in "Hku0".
        unfold I_cid, OutF_inst.
        iExists kd1, 0, 128; iFrame "∗ #"; iPureIntro.
        exact (conj ltac:(lia) (conj (fun Hbad => ltac:(discriminate)) (conj ltac:(lia) (conj ltac:(lia)
                 (conj Hinv1 (conj Heq1 (conj Hmv1 (conj Hku1_f (conj Hlvl1_0
                 (conj eq_refl (conj Hel1 (conj Hh1 (conj Ho1 He1))))))))))))).
  Qed.

End InstantiateRoundProof.

