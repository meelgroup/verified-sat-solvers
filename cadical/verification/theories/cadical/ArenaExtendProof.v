(*
 * Layer 3: Concrete BRiCk Verification of Watch Management, Flat Clause-DB
 *          Mutation & Compaction, and Backward Witness Reconstruction (`extend`)
 *
 * Verifies 8 concrete C++ methods of `CaDiCaL::CdclKernel` directly over the
 * `cpp2v`-generated AST `cadical_core_cpp.source` with ZERO `Admitted` and
 * ZERO `iLöb` (all loops proved via finite-fuel induction `wp_block_while_fuel`):
 *   1. `CdclKernel::add_watch(int, int, int)`          (`wp_m_add_watch`)
 *   2. `CdclKernel::rebuild_watches()`                 (`wp_m_rebuild_watches`)
 *   3. `CdclKernel::append_learnt_buf(int, int, int)`  (`wp_m_append_learnt_buf`)
 *   4. `CdclKernel::drop_redundant_clauses()`          (`wp_m_drop_redundant`)
 *   5. `CdclKernel::push_ext_from_learnt(int, int)`    (`wp_m_push_ext_from_learnt`)
 *   6. `CdclKernel::push_ext_clause_cid(int, int)`     (`wp_m_push_ext_clause_cid`)
 *   7. `CdclKernel::extend_model()`                    (`wp_m_extend_model`)
 *   8. `CdclKernel::compact_clauses(bool)`             (`wp_m_compact_clauses`)
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.compile.
From stdpp Require Import list.
From Stdlib Require Import ZArith List Bool Lia PeanoNat ssreflect.
From CaDiCaLVerif.spec Require Import
  SatModel CdclModel InprocessingModel TerminationModel.
From CaDiCaLVerif.iface Require Import
  CoreIfaces KernelIface InprocessingIface.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac KernelArena TrailProof.

#[local] Set Warnings "-rewrite-rw,-notation-overridden,-notation-incompatible-prefix".
Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Pure Mathematical Lemmas for Watches, DB, & Witness Stack           *)
(* ========================================================================== *)

Record WatchRawWF (N : Z) (w : WatchData) : Prop := {
  wrwf_nw_ib    : int_bound w.(kw_num_watches);
  wrwf_cap_bnd  : 0 <= w.(kw_watch_cap) <= 2 * MAX_ARENA_CAP + 4;
  wrwf_len_head : Z.of_nat (length w.(l_whead)) = 2 * N + 2;
  wrwf_len_blit : Z.of_nat (length w.(l_wblit)) = w.(kw_watch_cap);
  wrwf_len_cid  : Z.of_nat (length w.(l_wcid))  = w.(kw_watch_cap);
  wrwf_len_next : Z.of_nat (length w.(l_wnext)) = w.(kw_watch_cap);
  wrwf_ib_head  : List.Forall int_bound w.(l_whead);
  wrwf_ib_blit  : List.Forall int_bound w.(l_wblit);
  wrwf_ib_cid   : List.Forall int_bound w.(l_wcid);
  wrwf_ib_next  : List.Forall int_bound w.(l_wnext);
}.

Lemma WatchWF_to_RawWF (N nc : Z) (w : WatchData) :
  WatchWF N nc w -> WatchRawWF N w.
Proof.
  intros Hw. pose proof (wwf_cnt_bnd _ _ _ Hw). pose proof (wwf_cap_bnd _ _ _ Hw).
  constructor; try exact (wwf_len_head _ _ _ Hw);
    try exact (wwf_len_blit _ _ _ Hw); try exact (wwf_len_cid _ _ _ Hw);
    try exact (wwf_len_next _ _ _ Hw); try exact (wwf_ib_head _ _ _ Hw);
    try exact (wwf_ib_blit _ _ _ Hw); try exact (wwf_ib_cid _ _ _ Hw);
    try exact (wwf_ib_next _ _ _ Hw);
    unfold int_bound, MAX_ARENA_CAP in *; lia.
Qed.

Lemma WatchWF_mono_nc (N nc1 nc2 : Z) (w : WatchData) :
  nc1 <= nc2 -> WatchWF N nc1 w -> WatchWF N nc2 w.
Proof.
  intros Hle Hw.
  pose proof (wwf_node_rng _ _ _ Hw) as Hnr.
  destruct Hw; constructor; auto.
  intros wid Hwid.
  destruct (Hnr wid Hwid) as [Hb [Hc Hn]].
  split; [exact Hb | split; [lia | exact Hn]].
Qed.

Lemma CoreWF_mono_nc (nc1 nc2 : Z) (c : CoreData) :
  nc1 <= nc2 -> CoreWF nc1 c -> CoreWF nc2 c.
Proof.
  intros Hle Hc.
  pose proof (cwf_ib_vreason _ _ Hc) as Hibr.
  destruct Hc; constructor; auto.
  eapply List.Forall_impl; [|exact Hibr].
  intros r [-> | [H0 Hr]]; [left; reflexivity | right; lia].
Qed.

Definition watch_add_step (w : WatchData) (lit blit cid : Z) : WatchData :=
  if w.(kw_watch_cap) <=? w.(kw_num_watches) then w
  else
    let wid := w.(kw_num_watches) in
    let s   := CdclModel.model_lit_index lit in
    let oh  := z_nth w.(l_whead) s (-1) in
    {| kw_num_watches := wid + 1;
       kw_watch_cap   := w.(kw_watch_cap);
       p_whead := w.(p_whead); l_whead := <[Z.to_nat s := wid]> w.(l_whead);
       p_wblit := w.(p_wblit); l_wblit := <[Z.to_nat wid := blit]> w.(l_wblit);
       p_wcid  := w.(p_wcid);  l_wcid  := <[Z.to_nat wid := cid]> w.(l_wcid);
       p_wnext := w.(p_wnext); l_wnext := <[Z.to_nat wid := oh]> w.(l_wnext) |}.

Lemma watch_add_step_wf (N nc : Z) (w : WatchData) (lit blit cid : Z) :
  0 <= N <= MAX_KERNEL_VARS ->
  nc <= MAX_ARENA_CAP ->
  WatchWF N nc w ->
  CdclModel.valid_lit_n N lit ->
  CdclModel.valid_lit_n N blit ->
  0 <= cid < nc ->
  WatchWF N nc (watch_add_step w lit blit cid).
Proof.
  intros HN Hnc Hwf Hlit Hblit Hcid.
  unfold watch_add_step.
  destruct (Z.leb_spec w.(kw_watch_cap) w.(kw_num_watches)) as [Hge | Hlt]; [exact Hwf|].
  pose proof (wwf_cnt_bnd _ _ _ Hwf) as Hcnt.
  pose proof (wwf_cap_bnd _ _ _ Hwf) as Hcap.
  pose proof (wwf_len_head _ _ _ Hwf) as Hlh.
  pose proof (wwf_len_blit _ _ _ Hwf) as Hlb.
  pose proof (wwf_len_cid  _ _ _ Hwf) as Hlc.
  pose proof (wwf_len_next _ _ _ Hwf) as Hln.
  pose proof (CdclModel.model_lit_index_bounds N lit Hlit) as Hs_bnd.
  set (wid := w.(kw_num_watches)) in *.
  set (s := CdclModel.model_lit_index lit) in *.
  pose proof (wwf_head_rng _ _ _ Hwf s Hs_bnd) as Hoh_bnd.
  set (oh := z_nth w.(l_whead) s (-1)) in *.
  constructor; simpl; try lia.
  - rewrite length_insert; exact Hlh.
  - rewrite length_insert; exact Hlb.
  - rewrite length_insert; exact Hlc.
  - rewrite length_insert; exact Hln.
  - apply Forall_insert_Z; [exact (wwf_ib_head _ _ _ Hwf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
  - apply Forall_insert_Z; [exact (wwf_ib_blit _ _ _ Hwf) | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia].
  - apply Forall_insert_Z; [exact (wwf_ib_cid _ _ _ Hwf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
  - apply Forall_insert_Z; [exact (wwf_ib_next _ _ _ Hwf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
  - intros s' Hs'.
    destruct (Z.eq_dec s' s) as [-> | Hne].
    + rewrite z_nth_insert_eq; lia.
    + rewrite z_nth_insert_ne; [pose proof (wwf_head_rng _ _ _ Hwf s' Hs'); lia | lia..].
  - intros wid' Hwid'.
    destruct (Z.eq_dec wid' wid) as [-> | Hne].
    + rewrite !z_nth_insert_eq; try lia.
      split; [exact Hblit | split; [exact Hcid | lia]].
    + assert (Hlt_w : 0 <= wid' < wid) by lia.
      destruct (wwf_node_rng _ _ _ Hwf wid' Hlt_w) as [H1 [H2 H3]].
      rewrite !z_nth_insert_ne; try lia.
      split; [exact H1 | split; [exact H2 | lia]].
Qed.

Lemma watch_reset_wf (N nc : Z) (w : WatchData) (wh' : list Z) :
  WatchRawWF N w ->
  Z.of_nat (length wh') = 2 * N + 2 ->
  List.Forall int_bound wh' ->
  (forall s : Z, 0 <= s < 2 * N -> z_nth wh' s (-1) = -1) ->
  WatchWF N nc
    {| kw_num_watches := 0;
       kw_watch_cap   := w.(kw_watch_cap);
       p_whead := w.(p_whead); l_whead := wh';
       p_wblit := w.(p_wblit); l_wblit := w.(l_wblit);
       p_wcid  := w.(p_wcid);  l_wcid  := w.(l_wcid);
       p_wnext := w.(p_wnext); l_wnext := w.(l_wnext) |}.
Proof.
  intros Hraw Hlh Hib Hall.
  pose proof (wrwf_cap_bnd _ _ Hraw).
  constructor; simpl; try lia;
    try exact Hlh; try exact Hib;
    try exact (wrwf_len_blit _ _ Hraw); try exact (wrwf_len_cid _ _ Hraw);
    try exact (wrwf_len_next _ _ Hraw); try exact (wrwf_ib_blit _ _ Hraw);
    try exact (wrwf_ib_cid _ _ Hraw); try exact (wrwf_ib_next _ _ Hraw).
  intros s Hs. rewrite (Hall s Hs). lia.
Qed.

Lemma seq_S_end (start len : nat) :
  seq start (S len) = seq start len ++ [ (start + len)%nat ].
Proof.
  exact (seq_S len start).
Qed.

Lemma db_append_wf (N : Z) (elim_fn : SatModel.var -> bool)
    (db : DbData) (l_learnt lits' : list Z) (len red glue : Z) :
  0 <= N <= MAX_KERNEL_VARS ->
  DbWF N elim_fn db ->
  db.(kdb_num_clauses) < db.(kdb_clause_cap) ->
  db.(kdb_num_lits) + len <= db.(kdb_lits_cap) ->
  2 <= len <= N + 1 ->
  int_bound red -> int_bound glue ->
  Z.of_nat (length lits') = db.(kdb_lits_cap) ->
  List.Forall int_bound lits' ->
  z_slice lits' db.(kdb_num_lits) len = take (Z.to_nat len) l_learnt ->
  (forall idx : Z, 0 <= idx < db.(kdb_num_lits) ->
     lits' !! Z.to_nat idx = db.(l_db_lits) !! Z.to_nat idx) ->
  List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
              (take (Z.to_nat len) l_learnt) ->
  let cid := db.(kdb_num_clauses) in
  let off := db.(kdb_num_lits) in
  let db' :=
    {| kdb_num_clauses := cid + 1;
       kdb_clause_cap  := db.(kdb_clause_cap);
       kdb_num_lits    := off + len;
       kdb_lits_cap    := db.(kdb_lits_cap);
       p_cl_off  := db.(p_cl_off);  l_cl_off  := <[Z.to_nat cid := off]> db.(l_cl_off);
       p_cl_len  := db.(p_cl_len);  l_cl_len  := <[Z.to_nat cid := len]> db.(l_cl_len);
       p_cl_red  := db.(p_cl_red);  l_cl_red  := <[Z.to_nat cid := red]> db.(l_cl_red);
       p_cl_garb := db.(p_cl_garb); l_cl_garb := <[Z.to_nat cid := 0]>   db.(l_cl_garb);
       p_cl_glue := db.(p_cl_glue); l_cl_glue := <[Z.to_nat cid := glue]> db.(l_cl_glue);
       p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := <[Z.to_nat cid := 2]>   db.(l_cl_pos);
       p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
       p_db_lits := db.(p_db_lits); l_db_lits := lits' |} in
  DbWF N elim_fn db' /\
  clause_of_db db' cid = take (Z.to_nat len) l_learnt /\
  z_nth db'.(l_cl_garb) cid 1 = 0 /\
  z_nth db'.(l_cl_red) cid 1 = red /\
  (forall j : Z, 0 <= j < cid ->
     z_nth db'.(l_cl_garb) j 1 = z_nth db.(l_cl_garb) j 1 /\
     z_nth db'.(l_cl_red) j 1 = z_nth db.(l_cl_red) j 1 /\
     (z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j)) /\
  (red <> 0 -> active_irred_clauses db' = active_irred_clauses db) /\
  (red = 0 -> active_irred_clauses db' = active_irred_clauses db ++ [take (Z.to_nat len) l_learnt]).
Proof.
  intros HN Hwf Hcc Hlc Hlen Hred Hglue Hlen_lits' Hib_lits' Hslice_new Hprefix Hvalid cid off db'.
  pose proof (dbwf_cnt_bnd  _ _ _ Hwf) as Hcb.
  pose proof (dbwf_ccap_bnd _ _ _ Hwf) as Hccb.
  pose proof (dbwf_lcnt_bnd _ _ _ Hwf) as Hlb.
  pose proof (dbwf_lcap_bnd _ _ _ Hwf) as Hlcb.
  pose proof (dbwf_len_off  _ _ _ Hwf) as Hlo.
  pose proof (dbwf_len_len  _ _ _ Hwf) as Hll.
  pose proof (dbwf_len_red  _ _ _ Hwf) as Hlr.
  pose proof (dbwf_len_garb _ _ _ Hwf) as Hlg.
  pose proof (dbwf_len_glue _ _ _ Hwf) as Hlgl.
  pose proof (dbwf_len_pos  _ _ _ Hwf) as Hlp.
  assert (Hold_cl : forall j : Z, 0 <= j < cid ->
    z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j).
  { intros j Hj Hg.
    destruct (dbwf_active _ _ _ Hwf j Hj Hg) as [Hoff_j [Hlen_j [Hend_j _]]].
    unfold clause_of_db; simpl.
    rewrite !z_nth_insert_ne; try lia.
    set (oj := z_nth db.(l_cl_off) j 0) in *.
    set (lj := z_nth db.(l_cl_len) j 0) in *.
    apply list_eq; intros i.
    unfold z_slice.
    destruct (lt_dec i (Z.to_nat lj)) as [Hi | Hi].
    - rewrite !lookup_take_lt; [|lia..].
      rewrite !lookup_drop.
      replace (Z.to_nat oj + i)%nat with (Z.to_nat (oj + Z.of_nat i)) by lia.
      apply Hprefix; lia.
    - rewrite !lookup_take_ge; [reflexivity | lia..]. }
  assert (Hnew_cl : clause_of_db db' cid = take (Z.to_nat len) l_learnt).
  { unfold clause_of_db; simpl.
    rewrite !z_nth_insert_eq; try lia. exact Hslice_new. }
  assert (Hdb' : DbWF N elim_fn db').
  { constructor; simpl; try lia.
    - rewrite length_insert; exact Hlo.
    - rewrite length_insert; exact Hll.
    - rewrite length_insert; exact Hlr.
    - rewrite length_insert; exact Hlg.
    - rewrite length_insert; exact Hlgl.
    - rewrite length_insert; exact Hlp.
    - exact (dbwf_len_rem _ _ _ Hwf).
    - apply Forall_insert_Z; [exact (dbwf_ib_off _ _ _ Hwf) | unfold off, int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [exact (dbwf_ib_len _ _ _ Hwf) | unfold int_bound, MAX_KERNEL_VARS in *; lia].
    - apply Forall_insert_Z; [exact (dbwf_ib_red _ _ _ Hwf) | exact Hred].
    - apply Forall_insert_Z; [exact (dbwf_ib_garb _ _ _ Hwf) | exact int_bound_0].
    - apply Forall_insert_Z; [exact (dbwf_ib_glue _ _ _ Hwf) | exact Hglue].
    - apply Forall_insert_Z; [exact (dbwf_ib_pos _ _ _ Hwf) | exact int_bound_2].
    - exact (dbwf_ib_rem _ _ _ Hwf).
    - exact Hib_lits'.
    - intros j Hj Hg. cbv zeta.
      destruct (Z.eq_dec j cid) as [-> | Hne].
      + rewrite !z_nth_insert_eq; try lia.
        split; [lia | split; [exact Hlen | split; [lia | rewrite Hnew_cl; exact Hvalid]]].
      + assert (Hj_old : 0 <= j < cid) by lia.
        rewrite z_nth_insert_ne in Hg; [|lia..].
        destruct (dbwf_active _ _ _ Hwf j Hj_old Hg) as [Ho_j [Hl_j [He_j Hv_j]]].
        rewrite !z_nth_insert_ne; try lia.
        split; [exact Ho_j | split; [exact Hl_j | split; [lia | rewrite (Hold_cl j Hj_old Hg); exact Hv_j]]].
    - intros c1 c2 Hc1 H12 Hc2 Hg1 Hg2.
      destruct (Z.eq_dec c2 cid) as [-> | Hne2].
      + assert (Hc1_old : 0 <= c1 < cid) by lia.
        rewrite z_nth_insert_ne in Hg1; [|lia..].
        destruct (dbwf_active _ _ _ Hwf c1 Hc1_old Hg1) as [_ [_ [He1 _]]].
        rewrite z_nth_insert_eq; [|lia].
        rewrite !z_nth_insert_ne; try lia.
      + rewrite !z_nth_insert_ne in Hg1, Hg2 |- *; try lia.
        exact (dbwf_disjoint _ _ _ Hwf c1 c2 Hc1 H12 ltac:(lia) Hg1 Hg2). }
  assert (Hcid_seq :
    active_irred_cids db' =
      active_irred_cids db ++ (if Z.eqb red 0 then [cid] else [])).
  { unfold active_irred_cids.
    replace (Z.to_nat (db'.(kdb_num_clauses))) with (S (Z.to_nat cid)) by (unfold db'; simpl; lia).
    rewrite seq_S_end map_app filter_app. cbn [map filter].
    replace (Z.of_nat (0 + Z.to_nat cid)) with cid by lia.
    assert (Hpref_f :
      filter (clause_irred_b db') (map Z.of_nat (seq 0 (Z.to_nat cid))) =
      filter (clause_irred_b db) (map Z.of_nat (seq 0 (Z.to_nat cid)))).
    { apply filter_ext_in. intros x Hx.
      apply in_map_iff in Hx as [i [<- Hi]]. apply in_seq in Hi.
      unfold clause_irred_b, clause_active_b, db'; cbn [kdb_num_clauses l_cl_garb l_cl_red].
      replace (Z.of_nat i <? cid + 1) with true by lia.
      replace (Z.of_nat i <? cid) with true by lia.
      rewrite !z_nth_insert_ne; try lia; reflexivity. }
    rewrite Hpref_f. f_equal.
    unfold clause_irred_b, clause_active_b, db'; cbn [kdb_num_clauses l_cl_garb l_cl_red].
    replace ((0 <=? cid) && (cid <? cid + 1)) with true by lia.
    rewrite !z_nth_insert_eq; try lia.
    destruct (Z.eqb red 0); reflexivity. }
  assert (Hmap_old :
    map (clause_of_db db') (active_irred_cids db) = active_irred_clauses db).
  { unfold active_irred_clauses. apply map_ext_in.
    intros j Hj. unfold active_irred_cids in Hj.
    apply filter_In in Hj as [Hj_in Hirr].
    apply in_map_iff in Hj_in as [i [<- Hi]]. apply in_seq in Hi.
    unfold clause_irred_b, clause_active_b in Hirr.
    apply andb_true_iff in Hirr as [Hact _].
    apply andb_true_iff in Hact as [_ Hg]. apply Z.eqb_eq in Hg.
    apply Hold_cl; [lia | exact Hg]. }
  refine (conj Hdb' (conj Hnew_cl (conj _ (conj _ (conj _ (conj _ _)))))).
  - unfold db'; simpl; apply z_nth_insert_eq; lia.
  - unfold db'; simpl; apply z_nth_insert_eq; lia.
  - intros j Hj.
    split; [unfold db'; simpl; apply z_nth_insert_ne; lia|].
    split; [unfold db'; simpl; apply z_nth_insert_ne; lia | exact (Hold_cl j Hj)].
  - intros Hnr. unfold active_irred_clauses at 1.
    rewrite Hcid_seq.
    replace (red =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnr).
    rewrite app_nil_r. exact Hmap_old.
  - intros Hr0. unfold active_irred_clauses at 1.
    rewrite Hcid_seq Hr0 /= map_app /= Hmap_old Hnew_cl. reflexivity.
Qed.

Lemma ext_push_wf (N : Z) (e : ExtData) (elits' cl : list Z) (wit len : Z) :
  0 <= N <= MAX_KERNEL_VARS ->
  ExtWF N e ->
  e.(ke_num_ext) < e.(ke_ext_cap) ->
  0 <= len <= N + 2 ->
  e.(ke_num_ext_lits) + len <= e.(ke_ext_lits_cap) ->
  CdclModel.valid_lit_n N wit ->
  Z.of_nat (length elits') = e.(ke_ext_lits_cap) ->
  List.Forall int_bound elits' ->
  z_slice elits' e.(ke_num_ext_lits) len = cl ->
  (forall idx : Z, 0 <= idx < e.(ke_num_ext_lits) ->
     elits' !! Z.to_nat idx = e.(l_elits) !! Z.to_nat idx) ->
  List.Forall (CdclModel.valid_lit_n N) cl ->
  let eid := e.(ke_num_ext) in
  let ofs := e.(ke_num_ext_lits) in
  let e' :=
    {| ke_num_ext      := eid + 1;
       ke_ext_cap      := e.(ke_ext_cap);
       ke_num_ext_lits := ofs + len;
       ke_ext_lits_cap := e.(ke_ext_lits_cap);
       p_mvals := e.(p_mvals); l_mvals := e.(l_mvals);
       p_ewits := e.(p_ewits); l_ewits := <[Z.to_nat eid := wit]> e.(l_ewits);
       p_eoffs := e.(p_eoffs); l_eoffs := <[Z.to_nat eid := ofs]> e.(l_eoffs);
       p_eszs  := e.(p_eszs);  l_eszs  := <[Z.to_nat eid := len]> e.(l_eszs);
       p_elits := e.(p_elits); l_elits := elits' |} in
  ExtWF N e' /\ stk_of_ext e' = (wit, cl) :: stk_of_ext e.
Proof.
  intros HN Hwf Hec Hlen Helc Hwit Hlel' Hib' Hsl Hpref Hvcl eid ofs e'.
  pose proof (ewf_cnt_bnd  _ _ Hwf) as Hcb.
  pose proof (ewf_ecap_bnd _ _ Hwf) as Hecb.
  pose proof (ewf_lcnt_bnd _ _ Hwf) as Hlb.
  pose proof (ewf_lcap_bnd _ _ Hwf) as Hlcb.
  pose proof (ewf_len_ewits _ _ Hwf) as Hlw.
  pose proof (ewf_len_eoffs _ _ Hwf) as Hlo.
  pose proof (ewf_len_eszs  _ _ Hwf) as Hls.
  assert (Hold_entry : forall j : Z, 0 <= j < eid -> ext_entry_at e' j = ext_entry_at e j).
  { intros j Hj.
    destruct (ewf_entries _ _ Hwf j Hj) as [_ [Hoj [Hsj [Hej _]]]].
    unfold ext_entry_at, e'; simpl.
    rewrite !z_nth_insert_ne; try lia.
    f_equal. apply list_eq; intros i. unfold z_slice.
    destruct (lt_dec i (Z.to_nat (z_nth e.(l_eszs) j 0))) as [Hi | Hi].
    - rewrite !lookup_take_lt; [|lia..].
      rewrite !lookup_drop.
      replace (Z.to_nat (z_nth e.(l_eoffs) j 0) + i)%nat
        with (Z.to_nat (z_nth e.(l_eoffs) j 0 + Z.of_nat i)) by lia.
      apply Hpref; lia.
    - rewrite !lookup_take_ge; [reflexivity | lia..]. }
  assert (Hnew_entry : ext_entry_at e' eid = (wit, cl)).
  { unfold ext_entry_at, e'; simpl.
    rewrite !z_nth_insert_eq; try lia. rewrite Hsl. reflexivity. }
  split.
  - unfold e'; constructor; simpl; try lia.
    + exact (ewf_len_mvals _ _ Hwf).
    + rewrite length_insert; exact Hlw.
    + rewrite length_insert; exact Hlo.
    + rewrite length_insert; exact Hls.
    + exact (ewf_ib_mvals _ _ Hwf).
    + apply Forall_insert_Z; [exact (ewf_ib_ewits _ _ Hwf) | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia].
    + apply Forall_insert_Z; [exact (ewf_ib_eoffs _ _ Hwf) | unfold ofs, int_bound, MAX_ARENA_CAP in *; lia].
    + apply Forall_insert_Z; [exact (ewf_ib_eszs _ _ Hwf) | unfold int_bound, MAX_KERNEL_VARS in *; lia].
    + exact Hib'.
    + intros j Hj. cbv zeta.
      destruct (Z.eq_dec j eid) as [-> | Hne].
      * rewrite !z_nth_insert_eq; try lia.
        unfold ofs. rewrite Hsl.
        split; [exact Hwit | split; [lia | split; [exact Hlen | split; [lia | exact Hvcl]]]].
      * assert (Hj_old : 0 <= j < eid) by lia.
        destruct (ewf_entries _ _ Hwf j Hj_old) as [Hwj [Hoj [Hsj [Hej Hvj]]]].
        rewrite !z_nth_insert_ne; try lia.
        pose proof (Hold_entry j Hj_old) as Heq_e.
        unfold ext_entry_at, e' in Heq_e; simpl in Heq_e.
        rewrite !z_nth_insert_ne in Heq_e; try lia.
        inversion Heq_e as [Hsl_eq].
        split; [exact Hwj | split; [exact Hoj | split; [exact Hsj | split; [lia |]]]].
        rewrite Hsl_eq. exact Hvj.
  - unfold stk_of_ext, ext_entries_chron.
    replace (Z.to_nat (e'.(ke_num_ext))) with (S (Z.to_nat eid)) by (unfold e'; simpl; lia).
    rewrite seq_S_end !map_app. cbn [List.map]. rewrite rev_unit.
    replace (Z.of_nat (0 + Z.to_nat eid)) with eid by lia.
    rewrite Hnew_entry. f_equal. f_equal.
    apply map_ext_in. intros j Hj.
    apply in_map_iff in Hj as [i [<- Hi]]. apply in_seq in Hi.
    apply Hold_entry; lia.
Qed.

(* ========================================================================== *)
(** ** 2. BRiCk Proofs for Methods 1–7 (`add_watch` .. `extend_model`)        *)
(* ========================================================================== *)

Section ArenaExtendMethodProofs.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  (** 2a. `CdclKernel::add_watch(int, int, int)`: *)
  Theorem wp_m_add_watch (this lit_p blit_p cid_p : ptr) (qs ql qb qc : Qp)
      (N num_clauses lit blit cid : Z) (w : WatchData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    num_clauses <= MAX_ARENA_CAP ->
    WatchWF N num_clauses w ->
    CdclModel.valid_lit_n N lit ->
    CdclModel.valid_lit_n N blit ->
    0 <= cid < num_clauses ->
    this |-> structR kernel_cls qs$m **
    watchR this 1 w **
    lit_p  |-> primR Tint ql$m (Vint lit) **
    blit_p |-> primR Tint qb$m (Vint blit) **
    cid_p  |-> primR Tint qc$m (Vint cid) **
    (Forall (rp : ptr) (w' : WatchData),
       [| WatchWF N num_clauses w' |] -*
       this |-> structR kernel_cls qs$m -*
       watchR this 1 w' -*
       lit_p  |-> primR Tint ql$m (Vint lit) -*
       blit_p |-> primR Tint qb$m (Vint blit) -*
       cid_p  |-> primR Tint qc$m (Vint cid) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_add_watch [this; lit_p; blit_p; cid_p] Q.
  Proof.
    intros HN Hnc Hwf Hlit Hblit Hcid.
    pose proof (wwf_cnt_bnd _ _ _ Hwf) as Hcnt.
    pose proof (wwf_cap_bnd _ _ _ Hwf) as Hcap.
    pose proof (watch_add_step_wf N num_clauses w lit blit cid HN Hnc Hwf Hlit Hblit Hcid) as Hwf'.
    apply (wp_method_block3 tu kernel_cls QM Tvoid
             "lit"%pstring "blit"%pstring "cid"%pstring
             (AKInt lit) (AKInt blit) (AKInt cid) _
             this lit_p blit_p cid_p); [reflexivity|].
    unfold watchR, int_arrR.
    iIntros "(_ & Hst & (Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn) & Hlit & Hblit & Hcid & HQ)".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (w.(kw_num_watches) >= w.(kw_watch_cap)))
              (this ,, _field (Field kernel_cls (field_name.Id "num_watches")) |-> primR Tint 1$m (Vint w.(kw_num_watches)) **
               this |-> structR kernel_cls qs$m **
               this ,, _field (Field kernel_cls (field_name.Id "watch_cap")) |-> primR Tint 1$m (Vint w.(kw_watch_cap))))
      with "Hnw Hst Hwc";
      [intros ?; apply wp_cmp_fields;
         [reflexivity |
          unfold int_bound, MAX_ARENA_CAP in *; lia |
          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
    iSplit; iIntros (Hc_cond) "(Hnw & Hst & Hwc)".
    - apply bool_decide_eq_true_1 in Hc_cond.
      assert (Heq_w : watch_add_step w lit blit cid = w)
        by (unfold watch_add_step; replace (kw_watch_cap w <=? kw_num_watches w) with true by lia; reflexivity).
      rewrite Heq_w in Hwf'.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp w with "[%] Hst [$Hnw $Hwc $Hpwh $Hpwb $Hpwc $Hpwn $Hlwh $Hlwb $Hlwc $Hlwn] Hlit Hblit Hcid Hrp"); exact Hwf'.
    - apply bool_decide_eq_false_1 in Hc_cond.
      assert (Hlt : w.(kw_num_watches) < w.(kw_watch_cap)) by lia.
      set (wid := w.(kw_num_watches)) in *.
      set (s := CdclModel.model_lit_index lit).
      pose proof (CdclModel.model_lit_index_bounds N lit Hlit) as Hs_bnd.
      fold s in Hs_bnd.
      pose proof (wwf_len_head _ _ _ Hwf) as Hlh.
      pose proof (wwf_len_blit _ _ _ Hwf) as Hlb.
      pose proof (wwf_len_cid  _ _ _ Hwf) as Hlc.
      pose proof (wwf_len_next _ _ _ Hwf) as Hln.
      set (oh := z_nth w.(l_whead) s (-1)).
      assert (Hlook_wh : w.(l_whead) !! Z.to_nat s = Some oh) by (apply lookup_lt_z_nth; lia).
      assert (Hlook_wb : w.(l_wblit) !! Z.to_nat wid = Some (z_nth w.(l_wblit) wid 1)) by (apply lookup_lt_z_nth; lia).
      assert (Hlook_wc : w.(l_wcid)  !! Z.to_nat wid = Some (z_nth w.(l_wcid) wid 0)) by (apply lookup_lt_z_nth; lia).
      assert (Hlook_wn : w.(l_wnext) !! Z.to_nat wid = Some (z_nth w.(l_wnext) wid (-1))) by (apply lookup_lt_z_nth; lia).
      iStep (wp_decl_int_field tu _ "wid"%pstring kernel_cls "num_watches"%pstring) with "Hnw Hst"; [reflexivity|].
      iIntros (wid_p) "Hnw Hst Hwid".
      iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_watches"%pstring "wid"%pstring Badd _ _
                this wid_p qs 1 wid wid 1 (wid + 1)) with "Hnw Hst Hwid";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros "Hnw Hst Hwid".
      iStep (wp_decl_mcall1_local _ "s"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
                this lit_p qs ql lit s emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
        [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
      + intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
        iApply (wp_m_lit_index this p1 1 lit with "[$Hp1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
      + iSplitR; [done|]. iIntros (s_p) "Hst Hlit Hs".
        iStep (wp_decl_int_arr tu _ "old_head"%pstring kernel_cls "watch_head"%pstring "s"%pstring false)
          with "Hpwh Hlwh Hs Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_wh |].
        iIntros (oh_p) "Hpwh Hlwh Hs Hst Hoh".
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "blit"%pstring)
          with "Hpwb Hlwb Hst Hwid Hblit";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_wb |].
        iIntros "Hpwb Hlwb Hst Hwid Hblit".
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_cid"%pstring "wid"%pstring "cid"%pstring)
          with "Hpwc Hlwc Hst Hwid Hcid";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_wc |].
        iIntros "Hpwc Hlwc Hst Hwid Hcid".
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "old_head"%pstring)
          with "Hpwn Hlwn Hst Hwid Hoh";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_wn |].
        iIntros "Hpwn Hlwn Hst Hwid Hoh".
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "s"%pstring "wid"%pstring)
          with "Hpwh Hlwh Hst Hs Hwid";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_wh |].
        iIntros "Hpwh Hlwh Hst Hs Hwid".
        iApply wp_block_nil.
        iApply (Kdel_int_elim oh_p oh); [done|]. iFrame "Hoh".
        iApply (Kdel_int_elim s_p s); [done|]. iFrame "Hs".
        iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        assert (Heq_step :
          watch_add_step w lit blit cid =
            {| kw_num_watches := wid + 1;
               kw_watch_cap   := w.(kw_watch_cap);
               p_whead := w.(p_whead); l_whead := <[Z.to_nat s := wid]> w.(l_whead);
               p_wblit := w.(p_wblit); l_wblit := <[Z.to_nat wid := blit]> w.(l_wblit);
               p_wcid  := w.(p_wcid);  l_wcid  := <[Z.to_nat wid := cid]> w.(l_wcid);
               p_wnext := w.(p_wnext); l_wnext := <[Z.to_nat wid := oh]> w.(l_wnext) |}).
        { unfold watch_add_step; fold wid s oh.
          replace (kw_watch_cap w <=? wid) with false by lia. reflexivity. }
        rewrite Heq_step in Hwf'.
        iApply ("HQ" $! rp _ with "[%] Hst [Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn] Hlit Hblit Hcid Hrp");
          [exact Hwf' | unfold watchR, int_arrR; simpl; iFrame].
  Qed.

  (** 2b. `CdclKernel::rebuild_watches()`: *)
  Theorem wp_m_rebuild_watches (this : ptr) (qs qm : Qp)
      (N : Z) (elim_fn : SatModel.var -> bool)
      (db : DbData) (w0 : WatchData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db ->
    WatchRawWF N w0 ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint qm$m (Vint N) **
    dbR this 1 db **
    watchR this 1 w0 **
    (Forall (rp : ptr) (pos' : list Z) (w' : WatchData),
       [| Z.of_nat (length pos') = db.(kdb_clause_cap) /\
          List.Forall int_bound pos' /\
          WatchWF N db.(kdb_num_clauses) w' |] -*
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint qm$m (Vint N) -*
       dbR this 1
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
            p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |} -*
       watchR this 1 w' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_rebuild_watches [this] Q.
  Proof.
    intros HN Hdb Hwraw.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hnc_bnd.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hccap_bnd.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb) as Hnl_bnd.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb) as Hlcap_bnd.
    pose proof (wrwf_nw_ib    _ _ Hwraw) as Hnw_ib.
    pose proof (wrwf_cap_bnd  _ _ Hwraw) as Hwcap_bnd.
    pose proof (wrwf_len_head _ _ Hwraw) as Hlwh0.
    set (NC := db.(kdb_num_clauses)) in *.
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    unfold watchR, int_arrR.
    iIntros "(_ & Hst & Hm & Hdb & (Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn) & HQ)".
    (* `int slots = 2 * max_var; int neg_one = -1; int s = 0;` *)
    iStep (wp_decl_int_op_const_field tu _ "slots"%pstring kernel_cls "max_var"%pstring Bmul _ _
              this qm qs 2 N (2 * N)) with "Hm Hst";
      [reflexivity | exact int_bound_2 |
       unfold int_bound, MAX_KERNEL_VARS in *; lia |
       unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
    iIntros (slots_p) "Hm Hst Hslots".
    iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (m1_p) "Hm1".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (s_p) "Hs".
    set (I_s := fun (rem : nat) =>
      (Exists (s : Z) (wh_cur : list Z),
         [| s = 2 * N - Z.of_nat rem /\ 0 <= s <= 2 * N /\
            Z.of_nat (length wh_cur) = 2 * N + 2 /\
            List.Forall int_bound wh_cur /\
            (forall j : Z, 0 <= j < s -> z_nth wh_cur j (-1) = -1) |] **
         s_p     |-> primR Tint 1$m (Vint s) **
         m1_p    |-> primR Tint 1$m (Vint (-1)) **
         slots_p |-> primR Tint 1$m (Vint (2 * N)) **
         this |-> structR kernel_cls qs$m **
         this ,, _field (Field kernel_cls (field_name.Id "max_var"))     |-> primR Tint qm$m (Vint N) **
         this ,, _field (Field kernel_cls (field_name.Id "num_watches")) |-> primR Tint 1$m (Vint w0.(kw_num_watches)) **
         this ,, _field (Field kernel_cls (field_name.Id "watch_cap"))   |-> primR Tint 1$m (Vint w0.(kw_watch_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "watch_head"))  |-> primR (Tptr Tint) 1$m (Vptr w0.(p_whead)) **
         this ,, _field (Field kernel_cls (field_name.Id "watch_blit"))  |-> primR (Tptr Tint) 1$m (Vptr w0.(p_wblit)) **
         this ,, _field (Field kernel_cls (field_name.Id "watch_cid"))   |-> primR (Tptr Tint) 1$m (Vptr w0.(p_wcid)) **
         this ,, _field (Field kernel_cls (field_name.Id "watch_next"))  |-> primR (Tptr Tint) 1$m (Vptr w0.(p_wnext)) **
         w0.(p_whead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) wh_cur **
         w0.(p_wblit) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) w0.(l_wblit) **
         w0.(p_wcid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) w0.(l_wcid) **
         w0.(p_wnext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) w0.(l_wnext) **
         dbR this 1 db **
         (Forall (rp : ptr) (pos' : list Z) (w' : WatchData),
            [| Z.of_nat (length pos') = db.(kdb_clause_cap) /\
               List.Forall int_bound pos' /\
               WatchWF N NC w' |] -*
            this |-> structR kernel_cls qs$m -*
            this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint qm$m (Vint N) -*
            dbR this 1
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
                 p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |} -*
            watchR this 1 w' -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_s (Z.to_nat (2 * N))
              with "[Hs Hm1 Hslots Hst Hm Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hdb HQ]").
    - (* Base `s = 2 * N`: *)
      unfold I_s.
      iDestruct 1 as (s wh_cur [Hs_eq [Hs_bnd [Hlwh_c [Hib_c Hall_c]]]])
        "(Hs & Hm1 & Hslots & Hst & Hm & Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn & Hdb & HQ)".
      replace s with (2 * N) in * by lia.
      iStep (wp_cmp_locals tu _ Blt "s"%pstring "slots"%pstring s_p slots_p 1 1 (2 * N) (2 * N) false)
        with "Hs Hslots";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_s Hft_s) "[Hs Hslots]". iSplitR; [done|].
      (* `num_watches = 0; int two = 2; int cid = 0;` *)
      iStep (wp_stmt_set_field_const tu _ kernel_cls "num_watches"%pstring _ _ this qs w0.(kw_num_watches) 0)
        with "Hnw Hst";
        [exact cadical_tu_cpp17 | reflexivity | exact int_bound_0 |].
      iIntros "Hnw Hst".
      iApply wp_decl_int_const; [exact int_bound_2|]. iIntros (two_p) "Htwo".
      iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (cid_p) "Hcid".
      pose proof (watch_reset_wf N NC w0 wh_cur Hwraw Hlwh_c Hib_c Hall_c) as Hwwf_init.
      set (I_cid := fun (rem2 : nat) =>
        (Exists (cid : Z) (pos_cur : list Z) (w_cur : WatchData),
           [| cid = NC - Z.of_nat rem2 /\ 0 <= cid <= NC /\
              Z.of_nat (length pos_cur) = db.(kdb_clause_cap) /\
              List.Forall int_bound pos_cur /\
              WatchWF N NC w_cur |] **
           cid_p   |-> primR Tint 1$m (Vint cid) **
           two_p   |-> primR Tint 1$m (Vint 2) **
           s_p     |-> primR Tint 1$m (Vint (2 * N)) **
           m1_p    |-> primR Tint 1$m (Vint (-1)) **
           slots_p |-> primR Tint 1$m (Vint (2 * N)) **
           this |-> structR kernel_cls qs$m **
           this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint qm$m (Vint N) **
           dbR this 1
             {| kdb_num_clauses := db.(kdb_num_clauses);
                kdb_clause_cap  := db.(kdb_clause_cap);
                kdb_num_lits    := db.(kdb_num_lits);
                kdb_lits_cap    := db.(kdb_lits_cap);
                p_cl_off  := db.(p_cl_off);  l_cl_off  := db.(l_cl_off);
                p_cl_len  := db.(p_cl_len);  l_cl_len  := db.(l_cl_len);
                p_cl_red  := db.(p_cl_red);  l_cl_red  := db.(l_cl_red);
                p_cl_garb := db.(p_cl_garb); l_cl_garb := db.(l_cl_garb);
                p_cl_glue := db.(p_cl_glue); l_cl_glue := db.(l_cl_glue);
                p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := pos_cur;
                p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
                p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |} **
           watchR this 1 w_cur **
           (Forall (rp : ptr) (pos' : list Z) (w' : WatchData),
              [| Z.of_nat (length pos') = db.(kdb_clause_cap) /\
                 List.Forall int_bound pos' /\
                 WatchWF N NC w' |] -*
              this |-> structR kernel_cls qs$m -*
              this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint qm$m (Vint N) -*
              dbR this 1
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
                   p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |} -*
              watchR this 1 w' -*
              rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_cid (Z.to_nat NC)
                with "[Hcid Htwo Hs Hm1 Hslots Hst Hm Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hdb HQ]").
      + (* Base `cid = NC`: *)
        unfold I_cid.
        iDestruct 1 as (cid pos_cur w_cur [Hc_eq [Hc_bnd [Hlp_c [Hibp_c Hwwf_c]]]])
          "(Hcid & Htwo & Hs & Hm1 & Hslots & Hst & Hm & Hdb & Hwatch & HQ)".
        replace cid with NC in * by lia.
        unfold dbR. iDestruct "Hdb" as "[Hnc Hdb_rest]".
        iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                  cid_p this 1 1 qs NC NC false) with "Hcid Hnc Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iSplitR; [done|].
        iApply wp_block_nil.
        iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
        iApply (Kdel_int_elim two_p 2); [done|]. iFrame "Htwo".
        iApply (Kdel_int_elim s_p (2 * N)); [done|]. iFrame "Hs".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply (Kdel_int_elim slots_p (2 * N)); [done|]. iFrame "Hslots".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        iApply ("HQ" $! rp pos_cur w_cur with "[%] Hst Hm [$Hnc $Hdb_rest] Hwatch Hrp").
        exact (conj Hlp_c (conj Hibp_c Hwwf_c)).
      + (* Step `0 <= cid < NC`: *)
        intros rem2'. unfold I_cid.
        iDestruct 1 as (cid pos_cur w_cur [Hc_eq [Hc_bnd [Hlp_c [Hibp_c Hwwf_c]]]])
          "(Hcid & Htwo & Hs & Hm1 & Hslots & Hst & Hm & Hdb & Hwatch & HQ)".
        assert (Hcid_lt : 0 <= cid < NC) by lia.
        unfold dbR, int_arrR.
        iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
        iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                  cid_p this 1 1 qs cid NC true) with "Hcid Hnc Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iExists true. iSplitR; [done|].
        pose proof (dbwf_len_garb _ _ _ Hdb) as Hlen_garb.
        set (garb := z_nth db.(l_cl_garb) cid 1).
        assert (Hlook_garb : db.(l_cl_garb) !! Z.to_nat cid = Some garb) by (apply lookup_lt_z_nth; lia).
        assert (Hib_garb : int_bound garb)
          by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdb) | lia]).
        iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
          with "Hpgarb Hlgarb Hcid Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_garb |].
        iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb = 0))
                  (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hg_cond) "Hgarb".
        * apply bool_decide_eq_true_1 in Hg_cond.
          destruct (dbwf_active _ _ _ Hdb cid Hcid_lt Hg_cond)
            as [Hoff_ge [Hlen_bnd [Hoff_end Hcl_v]]].
          set (off := z_nth db.(l_cl_off) cid 0) in *.
          set (len := z_nth db.(l_cl_len) cid 0) in *.
          pose proof (dbwf_len_len  _ _ _ Hdb) as Hlen_len_arr.
          pose proof (dbwf_len_off  _ _ _ Hdb) as Hlen_off_arr.
          pose proof (dbwf_len_lits _ _ _ Hdb) as Hlen_lits_arr.
          assert (Hlook_len : db.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
          assert (Hlook_off : db.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
          assert (Hlook_pos : pos_cur !! Z.to_nat cid = Some (z_nth pos_cur cid 2)) by (apply lookup_lt_z_nth; lia).
          set (l0 := z_nth db.(l_db_lits) off 0).
          set (l1 := z_nth db.(l_db_lits) (off + 1) 0).
          assert (Hlook_l0 : db.(l_db_lits) !! Z.to_nat off = Some l0) by (apply lookup_lt_z_nth; lia).
          assert (Hlook_l1 : db.(l_db_lits) !! Z.to_nat (off + 1) = Some l1) by (apply lookup_lt_z_nth; lia).
          assert (Hl0_v : CdclModel.valid_lit_n N l0).
          { rewrite Forall_forall in Hcl_v. eapply proj1; apply (Hcl_v l0).
            apply (lookup_in_z_slice db.(l_db_lits) off len 0 l0 Hoff_ge ltac:(lia)).
            replace (off + 0) with off by lia; exact Hlook_l0. }
          assert (Hl1_v : CdclModel.valid_lit_n N l1).
          { rewrite Forall_forall in Hcl_v. eapply proj1; apply (Hcl_v l1).
            exact (lookup_in_z_slice db.(l_db_lits) off len 1 l1 Hoff_ge ltac:(lia) Hlook_l1). }
          iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
            with "Hplen Hllen Hcid Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlook_len |].
          iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len >= 2))
                    (len_p |-> primR Tint 1$m (Vint len))) with "Hlen";
            [intros ?; apply wp_cmp_local_const;
               [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_2 | reflexivity] |].
          iSplit; iIntros (Hl_cond) "Hlen"; [|apply bool_decide_eq_false_1 in Hl_cond; lia].
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_pos"%pstring "cid"%pstring "two"%pstring)
            with "Hppos Hlpos Hst Hcid Htwo";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_pos |].
          iIntros "Hppos Hlpos Hst Hcid Htwo".
          iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
            with "Hpoff Hloff Hcid Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlook_off |].
          iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
          iStep (wp_decl_int_op_var_const tu _ "off1"%pstring "off"%pstring Badd _ _
                    off_p 1 off 1 (off + 1)) with "Hoff";
            [discriminate | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros (off1_p) "Hoff Hoff1".
          iStep (wp_decl_int_arr tu _ "l0"%pstring kernel_cls "db_lits"%pstring "off"%pstring false)
            with "Hplits Hllits Hoff Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlook_l0 |].
          iIntros (l0_p) "Hplits Hllits Hoff Hst Hl0".
          iStep (wp_decl_int_arr tu _ "l1"%pstring kernel_cls "db_lits"%pstring "off1"%pstring false)
            with "Hplits Hllits Hoff1 Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlook_l1 |].
          iIntros (l1_p) "Hplits Hllits Hoff1 Hst Hl1".
          (* `add_watch(l0, l1, cid); add_watch(l1, l0, cid);` *)
          iStep (wp_expr_mcall3_locals _ "l0"%pstring "l1"%pstring "cid"%pstring
                    fn_add_watch m_add_watch _ _
                    this l0_p l1_p cid_p qs 1 1 1 l0 l1 cid
                    (watchR this 1 w_cur)
                    (Exists w1 : WatchData,
                       [| WatchWF N NC w1 |] ** this |-> structR kernel_cls qs$m ** watchR this 1 w1))
            with "Hst Hl0 Hl1 Hcid Hwatch";
            [reflexivity | reflexivity | reflexivity | reflexivity |
             exact m_add_watch_in_tu | reflexivity | done | |].
          -- intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & Hwatch & HQm)".
             iApply (wp_m_add_watch this pa1 pa2 pa3 qs 1 1 1 N NC l0 l1 cid w_cur
                       with "[$Hst $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
               [exact HN | exact Hccap_bnd || lia | exact Hwwf_c | exact Hl0_v | exact Hl1_v | exact Hcid_lt |].
             iIntros (rp w1 Hwwf1) "Hst Hwatch Hpa1 Hpa2 Hpa3 Hrp".
             iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hwatch] Hrp");
               [iExists w1; iFrame; iPureIntro; exact Hwwf1].
          -- iIntros "(%w1 & %Hwwf1 & Hst & Hwatch) Hl0 Hl1 Hcid".
             iStep (wp_expr_mcall3_locals _ "l1"%pstring "l0"%pstring "cid"%pstring
                       fn_add_watch m_add_watch _ _
                       this l1_p l0_p cid_p qs 1 1 1 l1 l0 cid
                       (watchR this 1 w1)
                       (Exists w2 : WatchData,
                          [| WatchWF N NC w2 |] ** this |-> structR kernel_cls qs$m ** watchR this 1 w2))
               with "Hst Hl1 Hl0 Hcid Hwatch";
               [reflexivity | reflexivity | reflexivity | reflexivity |
                exact m_add_watch_in_tu | reflexivity | done | |].
             ++ intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & Hwatch & HQm)".
                iApply (wp_m_add_watch this pa1 pa2 pa3 qs 1 1 1 N NC l1 l0 cid w1
                          with "[$Hst $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
                  [exact HN | lia | exact Hwwf1 | exact Hl1_v | exact Hl0_v | exact Hcid_lt |].
                iIntros (rp w2 Hwwf2) "Hst Hwatch Hpa1 Hpa2 Hpa3 Hrp".
                iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hwatch] Hrp");
                  [iExists w2; iFrame; iPureIntro; exact Hwwf2].
             ++ iIntros "(%w2 & %Hwwf2 & Hst & Hwatch) Hl1 Hl0 Hcid".
                iApply wp_block_nil.
                iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
                iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
                iApply (Kdel_int_elim off1_p (off + 1)); [done|]. iFrame "Hoff1".
                iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros "Hcid". iApply wp_block_nil.
                iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                iApply Kloop_elim_normal. iNext.
                unfold I_cid, dbR, int_arrR.
                iExists (cid + 1), (<[Z.to_nat cid := 2]> pos_cur), w2.
                iFrame. iPureIntro.
                split; [lia | split; [lia | split; [rewrite length_insert; exact Hlp_c |
                  split; [apply Forall_insert_Z; [exact Hibp_c | exact int_bound_2] | exact Hwwf2]]]].
        * iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros "Hcid". iApply wp_block_nil.
          iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
          iApply Kloop_elim_normal. iNext.
          unfold I_cid, dbR, int_arrR.
          iExists (cid + 1), pos_cur, w_cur. iFrame. iPureIntro.
          split; [lia | split; [lia | exact (conj Hlp_c (conj Hibp_c Hwwf_c))]].
      + (* Establish `I_cid`: *)
        unfold I_cid, watchR, int_arrR.
        iExists 0, db.(l_cl_pos),
          {| kw_num_watches := 0;
             kw_watch_cap   := w0.(kw_watch_cap);
             p_whead := w0.(p_whead); l_whead := wh_cur;
             p_wblit := w0.(p_wblit); l_wblit := w0.(l_wblit);
             p_wcid  := w0.(p_wcid);  l_wcid  := w0.(l_wcid);
             p_wnext := w0.(p_wnext); l_wnext := w0.(l_wnext) |}.
        destruct db; simpl in *; iFrame. iPureIntro.
        split; [lia | split; [lia | exact (conj (dbwf_len_pos _ _ _ Hdb) (conj (dbwf_ib_pos _ _ _ Hdb) Hwwf_init))]].
    - (* Step `0 <= s < 2 * N`: *)
      intros rem'. unfold I_s.
      iDestruct 1 as (s wh_cur [Hs_eq [Hs_bnd [Hlwh_c [Hib_c Hall_c]]]])
        "(Hs & Hm1 & Hslots & Hst & Hm & Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn & Hdb & HQ)".
      assert (Hs_lt : 0 <= s < 2 * N) by lia.
      iStep (wp_cmp_locals tu _ Blt "s"%pstring "slots"%pstring s_p slots_p 1 1 s (2 * N) true)
        with "Hs Hslots";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_s Hft_s) "[Hs Hslots]". iExists true. iSplitR; [done|].
      assert (Hlook_s : wh_cur !! Z.to_nat s = Some (z_nth wh_cur s (-1))) by (apply lookup_lt_z_nth; lia).
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "s"%pstring "neg_one"%pstring)
        with "Hpwh Hlwh Hst Hs Hm1";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_s |].
      iIntros "Hpwh Hlwh Hst Hs Hm1".
      iStep (wp_stmt_op_local_const tu _ "s"%pstring Badd _ _ s_p s 1 (s + 1)) with "Hs";
        [exact cadical_tu_cpp17 | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Hs". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
      unfold I_s. iExists (s + 1), (<[Z.to_nat s := -1]> wh_cur). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlwh_c |
        split; [apply Forall_insert_Z; [exact Hib_c | exact int_bound_m1] |]]]].
      intros j Hj.
      destruct (Z.eq_dec j s) as [-> | Hne];
        [apply z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hall_c j ltac:(lia)) | lia..]].
    - (* Establish `I_s`: *)
      unfold I_s. iExists 0, w0.(l_whead). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact Hlwh0 | split; [exact (wrwf_ib_head _ _ Hwraw) | intros j Hj; lia]]]].
  Qed.

  (** 2c. `CdclKernel::append_learnt_buf(int, int, int)`: *)
  Theorem wp_m_append_learnt_buf (this len_p red_p glue_p learnt_p : ptr)
      (qs qpl qa ql qr qg : Qp)
      (N len red glue : Z) (elim_fn : SatModel.var -> bool)
      (l_learnt : list Z) (db : DbData) (w0 : WatchData)
      (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db ->
    WatchWF N db.(kdb_num_clauses) w0 ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    db.(kdb_num_clauses) < db.(kdb_clause_cap) ->
    db.(kdb_num_lits) + len <= db.(kdb_lits_cap) ->
    2 <= len <= N + 1 ->
    int_bound red ->
    int_bound glue ->
    List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
                (take (Z.to_nat len) l_learnt) ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
    int_arrR qa learnt_p l_learnt **
    dbR this 1 db **
    watchR this 1 w0 **
    len_p  |-> primR Tint ql$m (Vint len) **
    red_p  |-> primR Tint qr$m (Vint red) **
    glue_p |-> primR Tint qg$m (Vint glue) **
    (Forall (rp : ptr) (db' : DbData) (w' : WatchData),
       [| let cid := db.(kdb_num_clauses) in
          DbWF N elim_fn db' /\
          WatchWF N db'.(kdb_num_clauses) w' /\
          db'.(kdb_num_clauses) = cid + 1 /\
          db'.(kdb_clause_cap)  = db.(kdb_clause_cap) /\
          db'.(kdb_num_lits)    = db.(kdb_num_lits) + len /\
          db'.(kdb_lits_cap)    = db.(kdb_lits_cap) /\
          clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
          z_nth db'.(l_cl_garb) cid 1 = 0 /\
          z_nth db'.(l_cl_red)  cid 1 = red /\
          (forall j : Z, 0 <= j < cid ->
             z_nth db'.(l_cl_garb) j 1 = z_nth db.(l_cl_garb) j 1 /\
             z_nth db'.(l_cl_red)  j 1 = z_nth db.(l_cl_red)  j 1 /\
             (z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j)) /\
          (red <> 0 -> active_irred_clauses db' = active_irred_clauses db) /\
          (red = 0  -> active_irred_clauses db' = active_irred_clauses db ++ [take (Z.to_nat len) l_learnt]) |] -*
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR qa learnt_p l_learnt -*
       dbR this 1 db' -*
       watchR this 1 w' -*
       len_p  |-> primR Tint ql$m (Vint len) -*
       red_p  |-> primR Tint qr$m (Vint red) -*
       glue_p |-> primR Tint qg$m (Vint glue) -*
       rp |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) -*
       Q rp)
    |-- wp_method tu m_append_learnt_buf [this; len_p; red_p; glue_p] Q.
  Proof.
    intros HN Hdb Hwwf Hlen_lb Hib_lb Hcc Hlc Hlen Hred Hglue Hvalid.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hcb.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hccb.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb) as Hlb_cnt.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb) as Hlcb.
    set (cid := db.(kdb_num_clauses)) in *.
    set (off := db.(kdb_num_lits)) in *.
    apply (wp_method_block3 tu kernel_cls QM Tint
             "len"%pstring "red"%pstring "glue"%pstring
             (AKInt len) (AKInt red) (AKInt glue) _
             this len_p red_p glue_p); [reflexivity|].
    unfold dbR, int_arrR.
    iIntros "(_ & Hst & Hplb & Hllb & (Hnc & Hccap & Hnl & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hlen & Hred & Hglue & HQ)".
    iStep (wp_decl_int_field tu _ "cid"%pstring kernel_cls "num_clauses"%pstring) with "Hnc Hst"; [reflexivity|].
    iIntros (cid_p) "Hnc Hst Hcid".
    iStep (wp_decl_int_field tu _ "off"%pstring kernel_cls "num_lits"%pstring) with "Hnl Hst"; [reflexivity|].
    iIntros (off_p) "Hnl Hst Hoff".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (zero_p) "Hzero".
    iApply wp_decl_int_const; [exact int_bound_2|]. iIntros (two_p) "Htwo".
    pose proof (dbwf_len_off  _ _ _ Hdb) as Hlo_len.
    pose proof (dbwf_len_len  _ _ _ Hdb) as Hll_len.
    pose proof (dbwf_len_red  _ _ _ Hdb) as Hlr_len.
    pose proof (dbwf_len_garb _ _ _ Hdb) as Hlg_len.
    pose proof (dbwf_len_glue _ _ _ Hdb) as Hlgl_len.
    pose proof (dbwf_len_pos  _ _ _ Hdb) as Hlp_len.
    assert (Hlk_o  : db.(l_cl_off)  !! Z.to_nat cid = Some (z_nth db.(l_cl_off)  cid 0)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_l  : db.(l_cl_len)  !! Z.to_nat cid = Some (z_nth db.(l_cl_len)  cid 0)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_r  : db.(l_cl_red)  !! Z.to_nat cid = Some (z_nth db.(l_cl_red)  cid 0)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_g  : db.(l_cl_garb) !! Z.to_nat cid = Some (z_nth db.(l_cl_garb) cid 1)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_gl : db.(l_cl_glue) !! Z.to_nat cid = Some (z_nth db.(l_cl_glue) cid 0)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_p  : db.(l_cl_pos)  !! Z.to_nat cid = Some (z_nth db.(l_cl_pos)  cid 2)) by (apply lookup_lt_z_nth; lia).
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_off"%pstring "cid"%pstring "off"%pstring)
      with "Hpoff Hloff Hst Hcid Hoff";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_o |].
    iIntros "Hpoff Hloff Hst Hcid Hoff".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_len"%pstring "cid"%pstring "len"%pstring)
      with "Hplen Hllen Hst Hcid Hlen";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_l |].
    iIntros "Hplen Hllen Hst Hcid Hlen".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_red"%pstring "cid"%pstring "red"%pstring)
      with "Hpred Hlred Hst Hcid Hred";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_r |].
    iIntros "Hpred Hlred Hst Hcid Hred".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "cid"%pstring "zero"%pstring)
      with "Hpgarb Hlgarb Hst Hcid Hzero";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g |].
    iIntros "Hpgarb Hlgarb Hst Hcid Hzero".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_glue"%pstring "cid"%pstring "glue"%pstring)
      with "Hpglue Hlglue Hst Hcid Hglue";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_gl |].
    iIntros "Hpglue Hlglue Hst Hcid Hglue".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_pos"%pstring "cid"%pstring "two"%pstring)
      with "Hppos Hlpos Hst Hcid Htwo";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_p |].
    iIntros "Hppos Hlpos Hst Hcid Htwo".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (k_p) "Hk".
    set (I_k := fun (rem : nat) =>
      (Exists (k : Z) (lits_cur : list Z),
         [| k = len - Z.of_nat rem /\ 0 <= k <= len /\
            Z.of_nat (length lits_cur) = db.(kdb_lits_cap) /\
            List.Forall int_bound lits_cur /\
            z_slice lits_cur off k = take (Z.to_nat k) l_learnt /\
            (forall idx : Z, 0 <= idx < off ->
               lits_cur !! Z.to_nat idx = db.(l_db_lits) !! Z.to_nat idx) |] **
         k_p    |-> primR Tint 1$m (Vint k) **
         two_p  |-> primR Tint 1$m (Vint 2) **
         zero_p |-> primR Tint 1$m (Vint 0) **
         off_p  |-> primR Tint 1$m (Vint off) **
         cid_p  |-> primR Tint 1$m (Vint cid) **
         len_p  |-> primR Tint ql$m (Vint len) **
         red_p  |-> primR Tint qr$m (Vint red) **
         glue_p |-> primR Tint qg$m (Vint glue) **
         this |-> structR kernel_cls qs$m **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))  |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
         learnt_p |-> arrayR Tint (fun z => primR Tint qa$m (Vint z)) l_learnt **
         this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint cid) **
         this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint off) **
         this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
         this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
         this ,, _field (Field kernel_cls (field_name.Id "db_lits"))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
         db.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := off]>  db.(l_cl_off)) **
         db.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := len]>  db.(l_cl_len)) **
         db.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := red]>  db.(l_cl_red)) **
         db.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := 0]>    db.(l_cl_garb)) **
         db.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := glue]> db.(l_cl_glue)) **
         db.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := 2]>    db.(l_cl_pos)) **
         db.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_remap) **
         db.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_cur **
         watchR this 1 w0 **
         (Forall (rp : ptr) (db' : DbData) (w' : WatchData),
            [| DbWF N elim_fn db' /\
               WatchWF N db'.(kdb_num_clauses) w' /\
               db'.(kdb_num_clauses) = cid + 1 /\
               db'.(kdb_clause_cap)  = db.(kdb_clause_cap) /\
               db'.(kdb_num_lits)    = off + len /\
               db'.(kdb_lits_cap)    = db.(kdb_lits_cap) /\
               clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
               z_nth db'.(l_cl_garb) cid 1 = 0 /\
               z_nth db'.(l_cl_red)  cid 1 = red /\
               (forall j : Z, 0 <= j < cid ->
                  z_nth db'.(l_cl_garb) j 1 = z_nth db.(l_cl_garb) j 1 /\
                  z_nth db'.(l_cl_red)  j 1 = z_nth db.(l_cl_red)  j 1 /\
                  (z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j)) /\
               (red <> 0 -> active_irred_clauses db' = active_irred_clauses db) /\
               (red = 0  -> active_irred_clauses db' = active_irred_clauses db ++ [take (Z.to_nat len) l_learnt]) |] -*
            this |-> structR kernel_cls qs$m -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
            learnt_p |-> arrayR Tint (fun z => primR Tint qa$m (Vint z)) l_learnt -*
            dbR this 1 db' -*
            watchR this 1 w' -*
            len_p  |-> primR Tint ql$m (Vint len) -*
            red_p  |-> primR Tint qr$m (Vint red) -*
            glue_p |-> primR Tint qg$m (Vint glue) -*
            rp |-> primR Tint 1$m (Vint cid) -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
              with "[Hk Htwo Hzero Hoff Hcid Hlen Hred Hglue Hst Hplb Hllb Hnc Hccap Hnl Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch HQ]").
    - (* Base `k = len`: *)
      unfold I_k.
      iDestruct 1 as (k lits_cur [Hk_eq [Hk_bnd [Hlen_lc [Hib_lc [Hsl_lc Hpref_lc]]]]])
        "(Hk & Htwo & Hzero & Hoff & Hcid & Hlen & Hred & Hglue & Hst & Hplb & Hllb & Hnc & Hccap & Hnl & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & HQ)".
      replace k with len in * by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 ql len len false)
        with "Hk Hlen";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
      pose proof (db_append_wf N elim_fn db l_learnt lits_cur len red glue
                    HN Hdb Hcc Hlc Hlen Hred Hglue Hlen_lc Hib_lc Hsl_lc Hpref_lc Hvalid)
        as Hdb_app.
      pose proof (WatchWF_mono_nc N cid (cid + 1) w0 ltac:(lia) Hwwf) as Hwwf_up.
      iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_clauses"%pstring "cid"%pstring Badd _ _
                this cid_p qs 1 cid cid 1 (cid + 1)) with "Hnc Hst Hcid";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros "Hnc Hst Hcid".
      iStep (wp_stmt_set_field_vars tu _ kernel_cls "num_lits"%pstring "off"%pstring "len"%pstring Badd _ _
                this off_p len_p qs 1 ql off off len (off + len)) with "Hnl Hst Hoff Hlen";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros "Hnl Hst Hoff Hlen".
      (* `if (len >= 2) { int l0 = learnt_buf[0]; int l1 = learnt_buf[1]; add_watch... }` *)
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len >= 2))
                (len_p |-> primR Tint ql$m (Vint len))) with "Hlen";
        [intros ?; apply wp_cmp_local_const;
           [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_2 | reflexivity] |].
      iSplit; iIntros (Hl_ge2) "Hlen"; [|apply bool_decide_eq_false_1 in Hl_ge2; lia].
      set (l0 := z_nth l_learnt 0 0).
      set (l1 := z_nth l_learnt 1 0).
      assert (Hlk_lb0 : l_learnt !! 0%nat = Some l0) by (apply (lookup_lt_z_nth l_learnt 0 0); lia).
      assert (Hlk_lb1 : l_learnt !! 1%nat = Some l1) by (apply (lookup_lt_z_nth l_learnt 1 0); lia).
      assert (Hl0_v : CdclModel.valid_lit_n N l0).
      { rewrite Forall_forall in Hvalid. eapply proj1; apply (Hvalid l0).
        apply In_iff_lookup; exists 0%nat; rewrite lookup_take_lt; [exact Hlk_lb0 | lia]. }
      assert (Hl1_v : CdclModel.valid_lit_n N l1).
      { rewrite Forall_forall in Hvalid. eapply proj1; apply (Hvalid l1).
        apply In_iff_lookup; exists 1%nat; rewrite lookup_take_lt; [exact Hlk_lb1 | lia]. }
      iStep (wp_decl_int_arr_const tu _ "l0"%pstring kernel_cls "learnt_buf"%pstring false
                _ _ this learnt_p qpl qa qs l_learnt 0 l0) with "Hplb Hllb Hst";
        [reflexivity | lia | exact int_bound_0 | exact Hlk_lb0 |].
      iIntros (l0_p) "Hplb Hllb Hst Hl0".
      iStep (wp_decl_int_arr_const tu _ "l1"%pstring kernel_cls "learnt_buf"%pstring false
                _ _ this learnt_p qpl qa qs l_learnt 1 l1) with "Hplb Hllb Hst";
        [reflexivity | lia | exact int_bound_1 | exact Hlk_lb1 |].
      iIntros (l1_p) "Hplb Hllb Hst Hl1".
      iStep (wp_expr_mcall3_locals _ "l0"%pstring "l1"%pstring "cid"%pstring
                fn_add_watch m_add_watch _ _
                this l0_p l1_p cid_p qs 1 1 1 l0 l1 cid
                (watchR this 1 w0)
                (Exists w1 : WatchData,
                   [| WatchWF N (cid + 1) w1 |] ** this |-> structR kernel_cls qs$m ** watchR this 1 w1))
        with "Hst Hl0 Hl1 Hcid Hwatch";
        [reflexivity | reflexivity | reflexivity | reflexivity |
         exact m_add_watch_in_tu | reflexivity | done | |].
      + intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & Hwatch & HQm)".
        iApply (wp_m_add_watch this pa1 pa2 pa3 qs 1 1 1 N (cid + 1) l0 l1 cid w0
                  with "[$Hst $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
          [exact HN | lia | exact Hwwf_up | exact Hl0_v | exact Hl1_v | lia |].
        iIntros (rp w1 Hwwf1) "Hst Hwatch Hpa1 Hpa2 Hpa3 Hrp".
        iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hwatch] Hrp");
          [iExists w1; iFrame; iPureIntro; exact Hwwf1].
      + iIntros "(%w1 & %Hwwf1 & Hst & Hwatch) Hl0 Hl1 Hcid".
        iStep (wp_expr_mcall3_locals _ "l1"%pstring "l0"%pstring "cid"%pstring
                  fn_add_watch m_add_watch _ _
                  this l1_p l0_p cid_p qs 1 1 1 l1 l0 cid
                  (watchR this 1 w1)
                  (Exists w2 : WatchData,
                     [| WatchWF N (cid + 1) w2 |] ** this |-> structR kernel_cls qs$m ** watchR this 1 w2))
          with "Hst Hl1 Hl0 Hcid Hwatch";
          [reflexivity | reflexivity | reflexivity | reflexivity |
           exact m_add_watch_in_tu | reflexivity | done | |].
        * intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & Hwatch & HQm)".
          iApply (wp_m_add_watch this pa1 pa2 pa3 qs 1 1 1 N (cid + 1) l1 l0 cid w1
                    with "[$Hst $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
            [exact HN | lia | exact Hwwf1 | exact Hl1_v | exact Hl0_v | lia |].
          iIntros (rp w2 Hwwf2) "Hst Hwatch Hpa1 Hpa2 Hpa3 Hrp".
          iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hwatch] Hrp");
            [iExists w2; iFrame; iPureIntro; exact Hwwf2].
        * iIntros "(%w2 & %Hwwf2 & Hst & Hwatch) Hl1 Hl0 Hcid".
          iApply wp_block_nil.
          iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
          iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
          iApply Kseq_elim_normal.
          iStep (wp_block_return_int_r tu _ _ _ _ cid (cid_p |-> primR Tint 1$m (Vint cid))) with "Hcid";
            [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
          iIntros (rp) "Hcid Hrp".
          iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
          iApply (Kdel_int_elim two_p 2); [done|]. iFrame "Htwo".
          iApply (Kdel_int_elim zero_p 0); [done|]. iFrame "Hzero".
          iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
          iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
          iApply Kmeth_val_ret.
          destruct Hdb_app as [Hdb' [Hcl' [Hg' [Hr' [Hj' [Hnr' Hr0']]]]]].
          iApply ("HQ" $! rp _ w2 with "[%] Hst Hplb Hllb [Hnc Hccap Hnl Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits] Hwatch Hlen Hred Hglue Hrp");
            [exact (conj Hdb' (conj Hwwf2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj Hcl' (conj Hg' (conj Hr' (conj Hj' (conj Hnr' Hr0'))))))))))) |
             unfold dbR, int_arrR; simpl; iFrame].
    - (* Step `0 <= k < len`: *)
      intros rem'. unfold I_k.
      iDestruct 1 as (k lits_cur [Hk_eq [Hk_bnd [Hlen_lc [Hib_lc [Hsl_lc Hpref_lc]]]]])
        "(Hk & Htwo & Hzero & Hoff & Hcid & Hlen & Hred & Hglue & Hst & Hplb & Hllb & Hnc & Hccap & Hnl & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & HQ)".
      assert (Hk_lt : 0 <= k < len) by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 ql k len true)
        with "Hk Hlen";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
      set (lit := z_nth l_learnt k 0).
      set (dst := off + k).
      assert (Hlk_lit : l_learnt !! Z.to_nat k = Some lit) by (apply lookup_lt_z_nth; lia).
      assert (Hib_lit : int_bound lit) by (unfold lit; eapply Forall_z_nth; [exact Hib_lb | lia]).
      assert (Hlk_dst : lits_cur !! Z.to_nat dst = Some (z_nth lits_cur dst 0))
        by (apply lookup_lt_z_nth; unfold dst; lia).
      iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "learnt_buf"%pstring "k"%pstring false)
        with "Hplb Hllb Hk Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_lit |].
      iIntros (lit_p) "Hplb Hllb Hk Hst Hlit".
      iStep (wp_decl_int_op_vars tu _ "dst"%pstring "off"%pstring "k"%pstring Badd _ _
                off_p k_p 1 1 off k dst) with "Hoff Hk";
        [discriminate | discriminate | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold dst, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (dst_p) "Hoff Hk Hdst".
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "dst"%pstring "lit"%pstring)
        with "Hplits Hllits Hst Hdst Hlit";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
      iIntros "Hplits Hllits Hst Hdst Hlit".
      iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
        [exact cadical_tu_cpp17 | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Hk". iApply wp_block_nil.
      iApply (Kdel_int_elim dst_p dst); [done|]. iFrame "Hdst".
      iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
      iApply Kloop_elim_normal. iNext.
      unfold I_k. iExists (k + 1), (<[Z.to_nat dst := lit]> lits_cur). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_lc |
        split; [apply Forall_insert_Z; [exact Hib_lc | exact Hib_lit] | split]]]].
      + rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> lits_cur) off k lit ltac:(lia) ltac:(lia));
          [|unfold dst; apply list_lookup_insert_eq; lia].
        rewrite (z_slice_insert_outside lits_cur off k dst lit ltac:(lia) ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
        replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
        rewrite Hsl_lc (take_S_lookup_Z l_learnt (Z.to_nat k) lit Hlk_lit). reflexivity.
      + intros idx Hidx. rewrite list_lookup_insert_ne; [exact (Hpref_lc idx Hidx) | unfold dst; lia].
    - (* Establish `I_k`: *)
      unfold I_k. iExists 0, db.(l_db_lits). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact (dbwf_len_lits _ _ _ Hdb) |
        split; [exact (dbwf_ib_lits _ _ _ Hdb) |
        split; [rewrite z_slice_0; reflexivity | intros; reflexivity]]]]].
  Qed.

  (** 2d. `CdclKernel::drop_redundant_clauses()`: *)
  Theorem wp_m_drop_redundant (this : ptr) (qs : Qp)
      (N : Z) (elim_fn : SatModel.var -> bool) (db : DbData) (Q : ptr -> epred) :
    DbWF N elim_fn db ->
    this |-> structR kernel_cls qs$m **
    dbR this 1 db **
    (Forall (rp : ptr) (db' : DbData),
       [| DbWF N elim_fn db' /\
          db'.(kdb_num_clauses) = db.(kdb_num_clauses) /\
          db'.(kdb_clause_cap)  = db.(kdb_clause_cap) /\
          db'.(kdb_num_lits)    = db.(kdb_num_lits) /\
          db'.(kdb_lits_cap)    = db.(kdb_lits_cap) /\
          active_irred_clauses db' = active_irred_clauses db /\
          (forall j : Z, 0 <= j < db.(kdb_num_clauses) ->
             z_nth db'.(l_cl_garb) j 1 = 0 ->
             z_nth db.(l_cl_garb) j 1 = 0 /\
             z_nth db'.(l_cl_red) j 1 = 0 /\
             clause_of_db db' j = clause_of_db db j) |] -*
       this |-> structR kernel_cls qs$m -*
       dbR this 1 db' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_drop_redundant [this] Q.
  Proof.
    intros Hdb.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hcb.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hccb.
    pose proof (dbwf_len_red  _ _ _ Hdb) as Hlr.
    pose proof (dbwf_len_garb _ _ _ Hdb) as Hlg.
    set (NC := db.(kdb_num_clauses)) in *.
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    unfold dbR, int_arrR.
    iIntros "(_ & Hst & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & HQ)".
    iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (one_p) "Hone".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (cid_p) "Hcid".
    set (I_cid := fun (rem : nat) =>
      (Exists (cid : Z) (garb_cur : list Z),
         [| cid = NC - Z.of_nat rem /\ 0 <= cid <= NC /\
            Z.of_nat (length garb_cur) = db.(kdb_clause_cap) /\
            List.Forall int_bound garb_cur /\
            (forall j : Z, 0 <= j < cid ->
               z_nth garb_cur j 1 =
                 if Z.eqb (z_nth db.(l_cl_red) j 1) 0 then z_nth db.(l_cl_garb) j 1 else 1) /\
            (forall j : Z, cid <= j < NC ->
               z_nth garb_cur j 1 = z_nth db.(l_cl_garb) j 1) |] **
         cid_p |-> primR Tint 1$m (Vint cid) **
         one_p |-> primR Tint 1$m (Vint 1) **
         this |-> structR kernel_cls qs$m **
         this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC) **
         this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db.(kdb_num_lits)) **
         this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
         this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
         this ,, _field (Field kernel_cls (field_name.Id "db_lits"))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
         db.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_cl_off) **
         db.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_cl_len) **
         db.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_cl_red) **
         db.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) garb_cur **
         db.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_cl_glue) **
         db.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_cl_pos) **
         db.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_remap) **
         db.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_db_lits) **
         (Forall (rp : ptr) (db' : DbData),
            [| DbWF N elim_fn db' /\
               db'.(kdb_num_clauses) = NC /\
               db'.(kdb_clause_cap)  = db.(kdb_clause_cap) /\
               db'.(kdb_num_lits)    = db.(kdb_num_lits) /\
               db'.(kdb_lits_cap)    = db.(kdb_lits_cap) /\
               active_irred_clauses db' = active_irred_clauses db /\
               (forall j : Z, 0 <= j < NC ->
                  z_nth db'.(l_cl_garb) j 1 = 0 ->
                  z_nth db.(l_cl_garb) j 1 = 0 /\
                  z_nth db'.(l_cl_red) j 1 = 0 /\
                  clause_of_db db' j = clause_of_db db j) |] -*
            this |-> structR kernel_cls qs$m -*
            dbR this 1 db' -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_cid (Z.to_nat NC)
              with "[Hcid Hone Hst Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
    - (* Base `cid = NC`: *)
      unfold I_cid.
      iDestruct 1 as (cid garb_cur [Hc_eq [Hc_bnd [Hlg_c [Hibg_c [Hdone Hrem]]]]])
        "(Hcid & Hone & Hst & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
      replace cid with NC in * by lia.
      iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                cid_p this 1 1 qs NC NC false) with "Hcid Hnc Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
      iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      set (db' :=
        {| kdb_num_clauses := NC;
           kdb_clause_cap  := db.(kdb_clause_cap);
           kdb_num_lits    := db.(kdb_num_lits);
           kdb_lits_cap    := db.(kdb_lits_cap);
           p_cl_off  := db.(p_cl_off);  l_cl_off  := db.(l_cl_off);
           p_cl_len  := db.(p_cl_len);  l_cl_len  := db.(l_cl_len);
           p_cl_red  := db.(p_cl_red);  l_cl_red  := db.(l_cl_red);
           p_cl_garb := db.(p_cl_garb); l_cl_garb := garb_cur;
           p_cl_glue := db.(p_cl_glue); l_cl_glue := db.(l_cl_glue);
           p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := db.(l_cl_pos);
           p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
           p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |}).
      assert (Hact_imp : forall j : Z, 0 <= j < NC ->
        z_nth garb_cur j 1 = 0 -> z_nth db.(l_cl_garb) j 1 = 0 /\ z_nth db.(l_cl_red) j 1 = 0).
      { intros j Hj Hg0. rewrite (Hdone j Hj) in Hg0.
        destruct (Z.eqb_spec (z_nth db.(l_cl_red) j 1) 0); [exact (conj Hg0 e) | discriminate]. }
      assert (Hdb' : DbWF N elim_fn db').
      { pose proof (dbwf_active _ _ _ Hdb) as Hact_db.
        pose proof (dbwf_disjoint _ _ _ Hdb) as Hdisj_db.
        destruct Hdb; constructor; simpl; auto.
        - intros j Hj Hg0. exact (Hact_db j Hj (proj1 (Hact_imp j Hj Hg0))).
        - intros c1 c2 Hc1 H12 Hc2 Hg1 Hg2.
          assert (Hb1 : 0 <= c1 < NC) by lia.
          assert (Hb2 : 0 <= c2 < NC) by lia.
          exact (Hdisj_db c1 c2 Hc1 H12 Hc2
                   (proj1 (Hact_imp c1 Hb1 Hg1))
                   (proj1 (Hact_imp c2 Hb2 Hg2))). }
      assert (Hirr_eq : active_irred_clauses db' = active_irred_clauses db).
      { unfold active_irred_clauses, active_irred_cids.
        assert (Hcids :
          filter (clause_irred_b db') (map Z.of_nat (seq 0 (Z.to_nat NC))) =
          filter (clause_irred_b db)  (map Z.of_nat (seq 0 (Z.to_nat NC)))).
        { apply filter_ext_in. intros j Hj.
          apply in_map_iff in Hj as [i [<- Hi]]. apply in_seq in Hi.
          unfold clause_irred_b, clause_active_b; simpl.
          rewrite (Hdone (Z.of_nat i) ltac:(lia)).
          destruct (Z.eqb (z_nth (l_cl_red db) (Z.of_nat i) 1) 0);
            [reflexivity | rewrite !andb_false_r; reflexivity]. }
        rewrite Hcids. reflexivity. }
      iApply ("HQ" $! rp db' with "[%] Hst [$Hnc $Hcc $Hnl $Hlc $Hpoff $Hplen $Hpred $Hpgarb $Hpglue $Hppos $Hprem $Hplits $Hloff $Hllen $Hlred $Hlgarb $Hlglue $Hlpos $Hlrem $Hllits] Hrp").
      refine (conj Hdb' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Hirr_eq _)))))).
      intros j Hj Hg0. destruct (Hact_imp j Hj Hg0) as [Hg_old Hr_old].
      exact (conj Hg_old (conj Hr_old eq_refl)).
    - (* Step `0 <= cid < NC`: *)
      intros rem'. unfold I_cid.
      iDestruct 1 as (cid garb_cur [Hc_eq [Hc_bnd [Hlg_c [Hibg_c [Hdone Hrem]]]]])
        "(Hcid & Hone & Hst & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
      assert (Hcid_lt : 0 <= cid < NC) by lia.
      iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                cid_p this 1 1 qs cid NC true) with "Hcid Hnc Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iExists true. iSplitR; [done|].
      set (red := z_nth db.(l_cl_red) cid 1).
      assert (Hlk_red : db.(l_cl_red) !! Z.to_nat cid = Some red) by (apply lookup_lt_z_nth; lia).
      assert (Hib_red : int_bound red) by (unfold red; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdb) | lia]).
      assert (Hlk_gc : garb_cur !! Z.to_nat cid = Some (z_nth garb_cur cid 1)) by (apply lookup_lt_z_nth; lia).
      iStep (wp_decl_int_arr tu _ "red"%pstring kernel_cls "cl_red"%pstring "cid"%pstring false)
        with "Hpred Hlred Hcid Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_red |].
      iIntros (red_p) "Hpred Hlred Hcid Hst Hred".
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (red <> 0))
                (red_p |-> primR Tint 1$m (Vint red))) with "Hred";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_red | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hr_cond) "Hred".
      + apply bool_decide_eq_true_1 in Hr_cond.
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "cid"%pstring "one"%pstring)
          with "Hpgarb Hlgarb Hst Hcid Hone";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_gc |].
        iIntros "Hpgarb Hlgarb Hst Hcid Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
          [exact cadical_tu_cpp17 | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
        iApply Kloop_elim_normal. iNext.
        unfold I_cid. iExists (cid + 1), (<[Z.to_nat cid := 1]> garb_cur). iFrame. iPureIntro.
        split; [lia | split; [lia | split; [rewrite length_insert; exact Hlg_c |
          split; [apply Forall_insert_Z; [exact Hibg_c | exact int_bound_1] | split]]]].
        * intros j Hj. destruct (Z.eq_dec j cid) as [-> | Hne].
          -- rewrite z_nth_insert_eq; [|lia].
             replace (z_nth (l_cl_red db) cid 1 =? 0) with false
               by (symmetry; apply Z.eqb_neq; exact Hr_cond). reflexivity.
          -- rewrite z_nth_insert_ne; [exact (Hdone j ltac:(lia)) | lia..].
        * intros j Hj. rewrite z_nth_insert_ne; [exact (Hrem j ltac:(lia)) | lia..].
      + apply bool_decide_eq_false_1 in Hr_cond.
        assert (Hr0 : red = 0) by lia.
        iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
          [exact cadical_tu_cpp17 | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
        iApply Kloop_elim_normal. iNext.
        unfold I_cid. iExists (cid + 1), garb_cur. iFrame. iPureIntro.
        split; [lia | split; [lia | split; [exact Hlg_c | split; [exact Hibg_c | split]]]].
        * intros j Hj. destruct (Z.eq_dec j cid) as [-> | Hne].
          -- unfold red in Hr0; rewrite Hr0 Z.eqb_refl. exact (Hrem cid ltac:(lia)).
          -- exact (Hdone j ltac:(lia)).
        * intros j Hj. exact (Hrem j ltac:(lia)).
    - (* Establish `I_cid`: *)
      unfold I_cid. iExists 0, db.(l_cl_garb). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact Hlg | split; [exact (dbwf_ib_garb _ _ _ Hdb) |
        split; [intros j Hj; lia | intros; reflexivity]]]]].
  Qed.

  (** 2e. `CdclKernel::push_ext_from_learnt(int, int)`: *)
  Theorem wp_m_push_ext_from_learnt (this wit_p len_p learnt_p : ptr)
      (qs qpl qa qw ql : Qp)
      (N wit len : Z) (l_learnt : list Z) (e : ExtData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    ExtWF N e ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    e.(ke_num_ext) < e.(ke_ext_cap) ->
    0 <= len <= N + 2 ->
    e.(ke_num_ext_lits) + len <= e.(ke_ext_lits_cap) ->
    CdclModel.valid_lit_n N wit ->
    List.Forall (CdclModel.valid_lit_n N) (take (Z.to_nat len) l_learnt) ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
    int_arrR qa learnt_p l_learnt **
    extR this 1 e **
    wit_p |-> primR Tint qw$m (Vint wit) **
    len_p |-> primR Tint ql$m (Vint len) **
    (Forall (rp : ptr) (e' : ExtData),
       [| ExtWF N e' /\
          e'.(ke_num_ext)      = e.(ke_num_ext) + 1 /\
          e'.(ke_ext_cap)      = e.(ke_ext_cap) /\
          e'.(ke_num_ext_lits) = e.(ke_num_ext_lits) + len /\
          e'.(ke_ext_lits_cap) = e.(ke_ext_lits_cap) /\
          stk_of_ext e' = (wit, take (Z.to_nat len) l_learnt) :: stk_of_ext e |] -*
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR qa learnt_p l_learnt -*
       extR this 1 e' -*
       wit_p |-> primR Tint qw$m (Vint wit) -*
       len_p |-> primR Tint ql$m (Vint len) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_push_ext_from_learnt [this; wit_p; len_p] Q.
  Proof.
    intros HN Hewf Hlen_lb Hib_lb Hec Hlen Helc Hwit Hvalid.
    pose proof (ewf_cnt_bnd   _ _ Hewf) as Hcb.
    pose proof (ewf_ecap_bnd  _ _ Hewf) as Hecb.
    pose proof (ewf_lcnt_bnd  _ _ Hewf) as Hlb.
    pose proof (ewf_lcap_bnd  _ _ Hewf) as Hlcb.
    pose proof (ewf_len_ewits _ _ Hewf) as Hlw.
    pose proof (ewf_len_eoffs _ _ Hewf) as Hlo.
    pose proof (ewf_len_eszs  _ _ Hewf) as Hls.
    set (eid := e.(ke_num_ext)) in *.
    set (ofs := e.(ke_num_ext_lits)) in *.
    apply (wp_method_block2 tu kernel_cls QM Tvoid "wit"%pstring "len"%pstring
             (AKInt wit) (AKInt len) _ this wit_p len_p); [reflexivity|].
    unfold extR, int_arrR.
    iIntros "(_ & Hst & Hplb & Hllb & (Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits) & Hwit & Hlen & HQ)".
    (* `if (num_ext >= ext_cap) return;` *)
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (eid >= e.(ke_ext_cap)))
              (this ,, _field (Field kernel_cls (field_name.Id "num_ext")) |-> primR Tint 1$m (Vint eid) **
               this |-> structR kernel_cls qs$m **
               this ,, _field (Field kernel_cls (field_name.Id "ext_cap")) |-> primR Tint 1$m (Vint e.(ke_ext_cap))))
      with "Hne Hst Hecap";
      [intros ?; apply wp_cmp_fields;
         [reflexivity |
          unfold int_bound, MAX_ARENA_CAP in *; lia |
          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
    iSplit; iIntros (He_cond) "(Hne & Hst & Hecap)"; [apply bool_decide_eq_true_1 in He_cond; lia|].
    (* `int end_lits = num_ext_lits + len; if (end_lits > ext_lits_cap) return;` *)
    iStep (wp_decl_int_op_field_var tu _ "end_lits"%pstring kernel_cls "num_ext_lits"%pstring "len"%pstring Badd _ _
              this len_p 1 qs ql ofs len (ofs + len)) with "Hnel Hst Hlen";
      [discriminate | reflexivity | reflexivity |
       unfold int_bound, MAX_ARENA_CAP in *; lia |
       unfold int_bound, MAX_KERNEL_VARS in *; lia |
       unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
    iIntros (end_p) "Hnel Hst Hlen Hend".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (ofs + len > e.(ke_ext_lits_cap)))
              (end_p |-> primR Tint 1$m (Vint (ofs + len)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap")) |-> primR Tint 1$m (Vint e.(ke_ext_lits_cap)) **
               this |-> structR kernel_cls qs$m))
      with "Hend Helcap Hst";
      [intros ?; apply wp_cmp_local_field;
         [reflexivity | reflexivity |
          unfold int_bound, MAX_ARENA_CAP in *; lia |
          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
    iSplit; iIntros (Hel_cond) "(Hend & Helcap & Hst)"; [apply bool_decide_eq_true_1 in Hel_cond; lia|].
    iStep (wp_decl_int_field tu _ "eid"%pstring kernel_cls "num_ext"%pstring) with "Hne Hst"; [reflexivity|].
    iIntros (eid_p) "Hne Hst Heid".
    iStep (wp_decl_int_field tu _ "ofs"%pstring kernel_cls "num_ext_lits"%pstring) with "Hnel Hst"; [reflexivity|].
    iIntros (ofs_p) "Hnel Hst Hofs".
    assert (Hlk_w : e.(l_ewits) !! Z.to_nat eid = Some (z_nth e.(l_ewits) eid 1)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_o : e.(l_eoffs) !! Z.to_nat eid = Some (z_nth e.(l_eoffs) eid 0)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_s : e.(l_eszs)  !! Z.to_nat eid = Some (z_nth e.(l_eszs)  eid 0)) by (apply lookup_lt_z_nth; lia).
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_wits"%pstring "eid"%pstring "wit"%pstring)
      with "Hpew Hewits Hst Heid Hwit";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_w |].
    iIntros "Hpew Hewits Hst Heid Hwit".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_offsets"%pstring "eid"%pstring "ofs"%pstring)
      with "Hpeo Heoffs Hst Heid Hofs";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_o |].
    iIntros "Hpeo Heoffs Hst Heid Hofs".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_sizes"%pstring "eid"%pstring "len"%pstring)
      with "Hpes Heszs Hst Heid Hlen";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_s |].
    iIntros "Hpes Heszs Hst Heid Hlen".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (k_p) "Hk".
    set (I_k := fun (rem : nat) =>
      (Exists (k : Z) (elits_cur : list Z),
         [| k = len - Z.of_nat rem /\ 0 <= k <= len /\
            Z.of_nat (length elits_cur) = e.(ke_ext_lits_cap) /\
            List.Forall int_bound elits_cur /\
            z_slice elits_cur ofs k = take (Z.to_nat k) l_learnt /\
            (forall idx : Z, 0 <= idx < ofs ->
               elits_cur !! Z.to_nat idx = e.(l_elits) !! Z.to_nat idx) |] **
         k_p   |-> primR Tint 1$m (Vint k) **
         ofs_p |-> primR Tint 1$m (Vint ofs) **
         eid_p |-> primR Tint 1$m (Vint eid) **
         end_p |-> primR Tint 1$m (Vint (ofs + len)) **
         wit_p |-> primR Tint qw$m (Vint wit) **
         len_p |-> primR Tint ql$m (Vint len) **
         this |-> structR kernel_cls qs$m **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))     |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
         learnt_p |-> arrayR Tint (fun z => primR Tint qa$m (Vint z)) l_learnt **
         this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint 1$m (Vint eid) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint 1$m (Vint e.(ke_ext_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint 1$m (Vint ofs) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint 1$m (Vint e.(ke_ext_lits_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) 1$m (Vptr e.(p_mvals)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) 1$m (Vptr e.(p_ewits)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) 1$m (Vptr e.(p_eoffs)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) 1$m (Vptr e.(p_eszs)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) 1$m (Vptr e.(p_elits)) **
         e.(p_mvals) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e.(l_mvals) **
         e.(p_ewits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat eid := wit]> e.(l_ewits)) **
         e.(p_eoffs) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat eid := ofs]> e.(l_eoffs)) **
         e.(p_eszs)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat eid := len]> e.(l_eszs)) **
         e.(p_elits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) elits_cur **
         (Forall (rp : ptr) (e' : ExtData),
            [| ExtWF N e' /\
               e'.(ke_num_ext)      = eid + 1 /\
               e'.(ke_ext_cap)      = e.(ke_ext_cap) /\
               e'.(ke_num_ext_lits) = ofs + len /\
               e'.(ke_ext_lits_cap) = e.(ke_ext_lits_cap) /\
               stk_of_ext e' = (wit, take (Z.to_nat len) l_learnt) :: stk_of_ext e |] -*
            this |-> structR kernel_cls qs$m -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
            learnt_p |-> arrayR Tint (fun z => primR Tint qa$m (Vint z)) l_learnt -*
            extR this 1 e' -*
            wit_p |-> primR Tint qw$m (Vint wit) -*
            len_p |-> primR Tint ql$m (Vint len) -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
              with "[Hk Hofs Heid Hend Hwit Hlen Hst Hplb Hllb Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits HQ]").
    - (* Base `k = len`: *)
      unfold I_k.
      iDestruct 1 as (k elits_cur [Hk_eq [Hk_bnd [Hlel_c [Hibel_c [Hsl_c Hpref_c]]]]])
        "(Hk & Hofs & Heid & Hend & Hwit & Hlen & Hst & Hplb & Hllb & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
      replace k with len in * by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 ql len len false)
        with "Hk Hlen";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
      destruct (ext_push_wf N e elits_cur (take (Z.to_nat len) l_learnt) wit len
                  HN Hewf Hec Hlen Helc Hwit Hlel_c Hibel_c Hsl_c Hpref_c Hvalid)
        as [Hewf' Hstk'].
      iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_ext"%pstring "eid"%pstring Badd _ _
                this eid_p qs 1 eid eid 1 (eid + 1)) with "Hne Hst Heid";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros "Hne Hst Heid".
      iStep (wp_stmt_set_field_var tu _ kernel_cls "num_ext_lits"%pstring "end_lits"%pstring [] _
                this end_p qs 1 ofs (ofs + len)) with "Hnel Hst Hend";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
      iIntros "Hnel Hst Hend". iApply wp_block_nil.
      iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
      iApply (Kdel_int_elim ofs_p ofs); [done|]. iFrame "Hofs".
      iApply (Kdel_int_elim eid_p eid); [done|]. iFrame "Heid".
      iApply (Kdel_int_elim end_p (ofs + len)); [done|]. iFrame "Hend".
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp _ with "[%] Hst Hplb Hllb [Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits] Hwit Hlen Hrp");
        [exact (conj Hewf' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Hstk'))))) |
         unfold extR, int_arrR; simpl; iFrame].
    - (* Step `0 <= k < len`: *)
      intros rem'. unfold I_k.
      iDestruct 1 as (k elits_cur [Hk_eq [Hk_bnd [Hlel_c [Hibel_c [Hsl_c Hpref_c]]]]])
        "(Hk & Hofs & Heid & Hend & Hwit & Hlen & Hst & Hplb & Hllb & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
      assert (Hk_lt : 0 <= k < len) by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 ql k len true)
        with "Hk Hlen";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
      set (lit := z_nth l_learnt k 0).
      set (dst := ofs + k).
      assert (Hlk_lit : l_learnt !! Z.to_nat k = Some lit) by (apply lookup_lt_z_nth; lia).
      assert (Hib_lit : int_bound lit) by (unfold lit; eapply Forall_z_nth; [exact Hib_lb | lia]).
      assert (Hlk_dst : elits_cur !! Z.to_nat dst = Some (z_nth elits_cur dst 0))
        by (apply lookup_lt_z_nth; unfold dst; lia).
      iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "learnt_buf"%pstring "k"%pstring false)
        with "Hplb Hllb Hk Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_lit |].
      iIntros (lit_p) "Hplb Hllb Hk Hst Hlit".
      iStep (wp_decl_int_op_vars tu _ "dst"%pstring "ofs"%pstring "k"%pstring Badd _ _
                ofs_p k_p 1 1 ofs k dst) with "Hofs Hk";
        [discriminate | discriminate | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold dst, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (dst_p) "Hofs Hk Hdst".
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_lits"%pstring "dst"%pstring "lit"%pstring)
        with "Hpel Helits Hst Hdst Hlit";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
      iIntros "Hpel Helits Hst Hdst Hlit".
      iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
        [exact cadical_tu_cpp17 | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Hk". iApply wp_block_nil.
      iApply (Kdel_int_elim dst_p dst); [done|]. iFrame "Hdst".
      iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
      iApply Kloop_elim_normal. iNext.
      unfold I_k. iExists (k + 1), (<[Z.to_nat dst := lit]> elits_cur). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlel_c |
        split; [apply Forall_insert_Z; [exact Hibel_c | exact Hib_lit] | split]]]].
      + rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> elits_cur) ofs k lit ltac:(lia) ltac:(lia));
          [|unfold dst; apply list_lookup_insert_eq; lia].
        rewrite (z_slice_insert_outside elits_cur ofs k dst lit ltac:(lia) ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
        replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
        rewrite Hsl_c (take_S_lookup_Z l_learnt (Z.to_nat k) lit Hlk_lit). reflexivity.
      + intros idx Hidx. rewrite list_lookup_insert_ne; [exact (Hpref_c idx Hidx) | unfold dst; lia].
    - (* Establish `I_k`: *)
      unfold I_k. iExists 0, e.(l_elits). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact (ewf_len_elits _ _ Hewf) |
        split; [exact (ewf_ib_elits _ _ Hewf) |
        split; [rewrite z_slice_0; reflexivity | intros; reflexivity]]]]].
  Qed.

  (** 2f. `CdclKernel::push_ext_clause_cid(int, int)`: *)
  Theorem wp_m_push_ext_clause_cid (this wit_p cid_p : ptr)
      (qs qd qw qc : Qp)
      (N wit cid : Z) (elim_fn : SatModel.var -> bool)
      (db : DbData) (e : ExtData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db ->
    ExtWF N e ->
    0 <= cid < db.(kdb_num_clauses) ->
    z_nth db.(l_cl_garb) cid 1 = 0 ->
    e.(ke_num_ext) < e.(ke_ext_cap) ->
    e.(ke_num_ext_lits) + z_nth db.(l_cl_len) cid 0 <= e.(ke_ext_lits_cap) ->
    CdclModel.valid_lit_n N wit ->
    this |-> structR kernel_cls qs$m **
    dbR this qd db **
    extR this 1 e **
    wit_p |-> primR Tint qw$m (Vint wit) **
    cid_p |-> primR Tint qc$m (Vint cid) **
    (Forall (rp : ptr) (e' : ExtData),
       [| ExtWF N e' /\
          e'.(ke_num_ext)      = e.(ke_num_ext) + 1 /\
          e'.(ke_ext_cap)      = e.(ke_ext_cap) /\
          e'.(ke_num_ext_lits) = e.(ke_num_ext_lits) + z_nth db.(l_cl_len) cid 0 /\
          e'.(ke_ext_lits_cap) = e.(ke_ext_lits_cap) /\
          stk_of_ext e' = (wit, clause_of_db db cid) :: stk_of_ext e |] -*
       this |-> structR kernel_cls qs$m -*
       dbR this qd db -*
       extR this 1 e' -*
       wit_p |-> primR Tint qw$m (Vint wit) -*
       cid_p |-> primR Tint qc$m (Vint cid) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_push_ext_clause_cid [this; wit_p; cid_p] Q.
  Proof.
    intros HN Hdb Hewf Hcid Hg0 Hec Helc Hwit.
    destruct (dbwf_active _ _ _ Hdb cid Hcid Hg0) as [Hoff_ge [Hlen_bnd [Hoff_end Hcl_v]]].
    set (off := z_nth db.(l_cl_off) cid 0) in *.
    set (len := z_nth db.(l_cl_len) cid 0) in *.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hcc_b.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb) as Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb) as Hlc_b.
    pose proof (dbwf_len_off  _ _ _ Hdb) as Hlo_db.
    pose proof (dbwf_len_len  _ _ _ Hdb) as Hll_db.
    pose proof (dbwf_len_lits _ _ _ Hdb) as Hllits_db.
    pose proof (ewf_cnt_bnd   _ _ Hewf) as Hcb.
    pose proof (ewf_ecap_bnd  _ _ Hewf) as Hecb.
    pose proof (ewf_lcnt_bnd  _ _ Hewf) as Hlb.
    pose proof (ewf_lcap_bnd  _ _ Hewf) as Hlcb.
    pose proof (ewf_len_ewits _ _ Hewf) as Hlw.
    pose proof (ewf_len_eoffs _ _ Hewf) as Hlo.
    pose proof (ewf_len_eszs  _ _ Hewf) as Hls.
    set (eid := e.(ke_num_ext)) in *.
    set (dst_ofs := e.(ke_num_ext_lits)) in *.
    assert (Hvalid_cl : List.Forall (CdclModel.valid_lit_n N) (clause_of_db db cid)).
    { eapply List.Forall_impl; [|exact Hcl_v]. intros l [Hv _]; exact Hv. }
    apply (wp_method_block2 tu kernel_cls QM Tvoid "wit"%pstring "cid"%pstring
             (AKInt wit) (AKInt cid) _ this wit_p cid_p); [reflexivity|].
    unfold dbR, extR, int_arrR.
    iIntros "(_ & Hst & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & (Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits) & Hwit & Hcid & HQ)".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (eid >= e.(ke_ext_cap)))
              (this ,, _field (Field kernel_cls (field_name.Id "num_ext")) |-> primR Tint 1$m (Vint eid) **
               this |-> structR kernel_cls qs$m **
               this ,, _field (Field kernel_cls (field_name.Id "ext_cap")) |-> primR Tint 1$m (Vint e.(ke_ext_cap))))
      with "Hne Hst Hecap";
      [intros ?; apply wp_cmp_fields;
         [reflexivity |
          unfold int_bound, MAX_ARENA_CAP in *; lia |
          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
    iSplit; iIntros (He_cond) "(Hne & Hst & Hecap)"; [apply bool_decide_eq_true_1 in He_cond; lia|].
    assert (Hlk_off : db.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_len : db.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
    iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
      with "Hpoff Hloff Hcid Hst";
      [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
    iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
    iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
      with "Hplen Hllen Hcid Hst";
      [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
    iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
    iStep (wp_decl_int_op_field_var tu _ "end_lits"%pstring kernel_cls "num_ext_lits"%pstring "len"%pstring Badd _ _
              this len_p 1 qs 1 dst_ofs len (dst_ofs + len)) with "Hnel Hst Hlen";
      [discriminate | reflexivity | reflexivity |
       unfold int_bound, MAX_ARENA_CAP in *; lia |
       unfold int_bound, MAX_KERNEL_VARS in *; lia |
       unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
    iIntros (end_p) "Hnel Hst Hlen Hend".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (dst_ofs + len > e.(ke_ext_lits_cap)))
              (end_p |-> primR Tint 1$m (Vint (dst_ofs + len)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap")) |-> primR Tint 1$m (Vint e.(ke_ext_lits_cap)) **
               this |-> structR kernel_cls qs$m))
      with "Hend Helcap Hst";
      [intros ?; apply wp_cmp_local_field;
         [reflexivity | reflexivity |
          unfold int_bound, MAX_ARENA_CAP in *; lia |
          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
    iSplit; iIntros (Hel_cond) "(Hend & Helcap & Hst)"; [apply bool_decide_eq_true_1 in Hel_cond; lia|].
    iStep (wp_decl_int_field tu _ "eid"%pstring kernel_cls "num_ext"%pstring) with "Hne Hst"; [reflexivity|].
    iIntros (eid_p) "Hne Hst Heid".
    iStep (wp_decl_int_field tu _ "dst_ofs"%pstring kernel_cls "num_ext_lits"%pstring) with "Hnel Hst"; [reflexivity|].
    iIntros (dofs_p) "Hnel Hst Hdofs".
    assert (Hlk_w : e.(l_ewits) !! Z.to_nat eid = Some (z_nth e.(l_ewits) eid 1)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_o : e.(l_eoffs) !! Z.to_nat eid = Some (z_nth e.(l_eoffs) eid 0)) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_s : e.(l_eszs)  !! Z.to_nat eid = Some (z_nth e.(l_eszs)  eid 0)) by (apply lookup_lt_z_nth; lia).
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_wits"%pstring "eid"%pstring "wit"%pstring)
      with "Hpew Hewits Hst Heid Hwit";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_w |].
    iIntros "Hpew Hewits Hst Heid Hwit".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_offsets"%pstring "eid"%pstring "dst_ofs"%pstring)
      with "Hpeo Heoffs Hst Heid Hdofs";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_o |].
    iIntros "Hpeo Heoffs Hst Heid Hdofs".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_sizes"%pstring "eid"%pstring "len"%pstring)
      with "Hpes Heszs Hst Heid Hlen";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_s |].
    iIntros "Hpes Heszs Hst Heid Hlen".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (k_p) "Hk".
    set (I_k := fun (rem : nat) =>
      (Exists (k : Z) (elits_cur : list Z),
         [| k = len - Z.of_nat rem /\ 0 <= k <= len /\
            Z.of_nat (length elits_cur) = e.(ke_ext_lits_cap) /\
            List.Forall int_bound elits_cur /\
            z_slice elits_cur dst_ofs k = z_slice db.(l_db_lits) off k /\
            (forall idx : Z, 0 <= idx < dst_ofs ->
               elits_cur !! Z.to_nat idx = e.(l_elits) !! Z.to_nat idx) |] **
         k_p    |-> primR Tint 1$m (Vint k) **
         dofs_p |-> primR Tint 1$m (Vint dst_ofs) **
         eid_p  |-> primR Tint 1$m (Vint eid) **
         end_p  |-> primR Tint 1$m (Vint (dst_ofs + len)) **
         len_p  |-> primR Tint 1$m (Vint len) **
         off_p  |-> primR Tint 1$m (Vint off) **
         wit_p  |-> primR Tint qw$m (Vint wit) **
         cid_p  |-> primR Tint qc$m (Vint cid) **
         this |-> structR kernel_cls qs$m **
         dbR this qd db **
         this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint 1$m (Vint eid) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint 1$m (Vint e.(ke_ext_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint 1$m (Vint dst_ofs) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint 1$m (Vint e.(ke_ext_lits_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) 1$m (Vptr e.(p_mvals)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) 1$m (Vptr e.(p_ewits)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) 1$m (Vptr e.(p_eoffs)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) 1$m (Vptr e.(p_eszs)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) 1$m (Vptr e.(p_elits)) **
         e.(p_mvals) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e.(l_mvals) **
         e.(p_ewits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat eid := wit]>     e.(l_ewits)) **
         e.(p_eoffs) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat eid := dst_ofs]> e.(l_eoffs)) **
         e.(p_eszs)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat eid := len]>     e.(l_eszs)) **
         e.(p_elits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) elits_cur **
         (Forall (rp : ptr) (e' : ExtData),
            [| ExtWF N e' /\
               e'.(ke_num_ext)      = eid + 1 /\
               e'.(ke_ext_cap)      = e.(ke_ext_cap) /\
               e'.(ke_num_ext_lits) = dst_ofs + len /\
               e'.(ke_ext_lits_cap) = e.(ke_ext_lits_cap) /\
               stk_of_ext e' = (wit, clause_of_db db cid) :: stk_of_ext e |] -*
            this |-> structR kernel_cls qs$m -*
            dbR this qd db -*
            extR this 1 e' -*
            wit_p |-> primR Tint qw$m (Vint wit) -*
            cid_p |-> primR Tint qc$m (Vint cid) -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
              with "[Hk Hdofs Heid Hend Hlen Hoff Hwit Hcid Hst Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits HQ]").
    - (* Base `k = len`: *)
      unfold I_k.
      iDestruct 1 as (k elits_cur [Hk_eq [Hk_bnd [Hlel_c [Hibel_c [Hsl_c Hpref_c]]]]])
        "(Hk & Hdofs & Heid & Hend & Hlen & Hoff & Hwit & Hcid & Hst & Hdb & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
      replace k with len in * by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
        with "Hk Hlen";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
      assert (Hsl_cl : z_slice elits_cur dst_ofs len = clause_of_db db cid)
        by (unfold clause_of_db; fold off len; exact Hsl_c).
      destruct (ext_push_wf N e elits_cur (clause_of_db db cid) wit len
                  HN Hewf Hec ltac:(lia) Helc Hwit Hlel_c Hibel_c Hsl_cl Hpref_c Hvalid_cl)
        as [Hewf' Hstk'].
      iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_ext"%pstring "eid"%pstring Badd _ _
                this eid_p qs 1 eid eid 1 (eid + 1)) with "Hne Hst Heid";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros "Hne Hst Heid".
      iStep (wp_stmt_set_field_var tu _ kernel_cls "num_ext_lits"%pstring "end_lits"%pstring [] _
                this end_p qs 1 dst_ofs (dst_ofs + len)) with "Hnel Hst Hend";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
      iIntros "Hnel Hst Hend". iApply wp_block_nil.
      iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
      iApply (Kdel_int_elim dofs_p dst_ofs); [done|]. iFrame "Hdofs".
      iApply (Kdel_int_elim eid_p eid); [done|]. iFrame "Heid".
      iApply (Kdel_int_elim end_p (dst_ofs + len)); [done|]. iFrame "Hend".
      iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
      iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp _ with "[%] Hst Hdb [Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits] Hwit Hcid Hrp");
        [exact (conj Hewf' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Hstk'))))) |
         unfold extR, int_arrR; simpl; iFrame].
    - (* Step `0 <= k < len`: *)
      intros rem'. unfold I_k.
      iDestruct 1 as (k elits_cur [Hk_eq [Hk_bnd [Hlel_c [Hibel_c [Hsl_c Hpref_c]]]]])
        "(Hk & Hdofs & Heid & Hend & Hlen & Hoff & Hwit & Hcid & Hst & Hdb & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
      assert (Hk_lt : 0 <= k < len) by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
        with "Hk Hlen";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
      set (src := off + k).
      set (dst := dst_ofs + k).
      set (lit := z_nth db.(l_db_lits) src 0).
      assert (Hlk_src : db.(l_db_lits) !! Z.to_nat src = Some lit)
        by (apply lookup_lt_z_nth; unfold src; lia).
      assert (Hib_lit : int_bound lit)
        by (eapply Forall_z_nth; [exact (dbwf_ib_lits _ _ _ Hdb) | unfold src; lia]).
      assert (Hlk_dst : elits_cur !! Z.to_nat dst = Some (z_nth elits_cur dst 0))
        by (apply lookup_lt_z_nth; unfold dst; lia).
      iStep (wp_decl_int_op_vars tu _ "src"%pstring "off"%pstring "k"%pstring Badd _ _
                off_p k_p 1 1 off k src) with "Hoff Hk";
        [discriminate | discriminate | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold src, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (src_p) "Hoff Hk Hsrc".
      iStep (wp_decl_int_op_vars tu _ "dst"%pstring "dst_ofs"%pstring "k"%pstring Badd _ _
                dofs_p k_p 1 1 dst_ofs k dst) with "Hdofs Hk";
        [discriminate | discriminate | reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold dst, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (dst_p) "Hdofs Hk Hdst".
      unfold dbR, int_arrR.
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "db_lits"%pstring "src"%pstring false)
        with "Hplits Hllits Hsrc Hst";
        [discriminate | reflexivity | reflexivity | unfold src; lia | exact Hlk_src |].
      iIntros (lit_p) "Hplits Hllits Hsrc Hst Hlit".
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "ext_lits"%pstring "dst"%pstring "lit"%pstring)
        with "Hpel Helits Hst Hdst Hlit";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
      iIntros "Hpel Helits Hst Hdst Hlit".
      iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
        [exact cadical_tu_cpp17 | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Hk". iApply wp_block_nil.
      iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
      iApply (Kdel_int_elim dst_p dst); [done|]. iFrame "Hdst".
      iApply (Kdel_int_elim src_p src); [done|]. iFrame "Hsrc".
      iApply Kloop_elim_normal. iNext.
      unfold I_k, dbR, int_arrR. iExists (k + 1), (<[Z.to_nat dst := lit]> elits_cur).
      iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlel_c |
        split; [apply Forall_insert_Z; [exact Hibel_c | exact Hib_lit] | split]]]].
      + rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> elits_cur) dst_ofs k lit ltac:(lia) ltac:(lia));
          [|unfold dst; apply list_lookup_insert_eq; lia].
        rewrite (z_slice_insert_outside elits_cur dst_ofs k dst lit ltac:(lia) ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
        rewrite Hsl_c -(z_slice_snoc db.(l_db_lits) off k lit ltac:(lia) ltac:(lia) Hlk_src).
        reflexivity.
      + intros idx Hidx. rewrite list_lookup_insert_ne; [exact (Hpref_c idx Hidx) | unfold dst; lia].
    - (* Establish `I_k`: *)
      unfold I_k, dbR, int_arrR. iExists 0, e.(l_elits). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact (ewf_len_elits _ _ Hewf) |
        split; [exact (ewf_ib_elits _ _ Hewf) |
        split; [rewrite !z_slice_0; reflexivity | intros; reflexivity]]]]].
  Qed.

  (** 2g. `CdclKernel::extend_model()`: *)
  Local Definition ext_processed_above (e : ExtData) (i : Z)
      : list (SatModel.lit * SatModel.clause) :=
    rev (map (ext_entry_at e)
             (map Z.of_nat (seq (Z.to_nat i) (Z.to_nat (e.(ke_num_ext) - i))))).

  Local Lemma ext_processed_above_top (e : ExtData) :
    0 <= e.(ke_num_ext) ->
    ext_processed_above e e.(ke_num_ext) = [].
  Proof.
    intros Hge. unfold ext_processed_above.
    replace (Z.to_nat (ke_num_ext e - ke_num_ext e)) with 0%nat by lia.
    reflexivity.
  Qed.

  Local Lemma ext_processed_above_zero (e : ExtData) :
    ext_processed_above e 0 = stk_of_ext e.
  Proof.
    unfold ext_processed_above, stk_of_ext, ext_entries_chron.
    replace (ke_num_ext e - 0) with (ke_num_ext e) by lia.
    reflexivity.
  Qed.

  Local Lemma ext_processed_above_step (e : ExtData) (i : Z) :
    0 <= i < e.(ke_num_ext) ->
    ext_processed_above e i = ext_processed_above e (i + 1) ++ [ext_entry_at e i].
  Proof.
    intros Hi. unfold ext_processed_above.
    replace (Z.to_nat (ke_num_ext e - i)) with (S (Z.to_nat (ke_num_ext e - (i + 1)))) by lia.
    cbn [seq List.map rev]. replace (Z.of_nat (Z.to_nat i)) with i by lia.
    replace (S (Z.to_nat i)) with (Z.to_nat (i + 1)) by lia.
    reflexivity.
  Qed.

  Theorem wp_m_extend_model (this : ptr) (qs qc : Qp)
      (num_clauses : Z) (c : CoreData) (e0 : ExtData) (Q : ptr -> epred) :
    CoreWF num_clauses c ->
    ExtWF c.(kc_max_var) e0 ->
    this |-> structR kernel_cls qs$m **
    coreR this qc c **
    extR this 1 e0 **
    (Forall (rp : ptr) (e' : ExtData),
       [| ExtWF c.(kc_max_var) e' /\
          stk_of_ext e' = stk_of_ext e0 /\
          forall v : Z, 1 <= v <= c.(kc_max_var) ->
            model_of_ext c.(kc_max_var) e' v =
            InprocessingModel.reconstructed_model
              (stk_of_ext e0) (assign_of_core c) v |] -*
       this |-> structR kernel_cls qs$m -*
       coreR this qc c -*
       extR this 1 e' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_extend_model [this] Q.
  Proof.
    intros Hcwf Hewf.
    set (N := c.(kc_max_var)) in *.
    set (NE := e0.(ke_num_ext)) in *.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (cwf_len_vals _ _ Hcwf) as Hlen_vals.
    pose proof (ewf_cnt_bnd   _ _ Hewf) as Hne_bnd.
    pose proof (ewf_ecap_bnd  _ _ Hewf) as Hec_bnd.
    pose proof (ewf_lcnt_bnd  _ _ Hewf) as Hnel_bnd.
    pose proof (ewf_lcap_bnd  _ _ Hewf) as Helc_bnd.
    pose proof (ewf_len_mvals _ _ Hewf) as Hlm0.
    pose proof (ewf_len_ewits _ _ Hewf) as Hlw0.
    pose proof (ewf_len_eoffs _ _ Hewf) as Hlo0.
    pose proof (ewf_len_eszs  _ _ Hewf) as Hls0.
    pose proof (ewf_len_elits _ _ Hewf) as Hlel0.
    destruct (ewf_ib_mvals _ _ Hewf) as [[z0 [Hz0_lk _]] Hv_pm0].
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    unfold coreR, extR, int_arrR.
    iIntros "(_ & Hst & (Hm & Hcore_rest) & (Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits) & HQ)".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (z0_p) "Hz0".
    iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (one_p) "Hone".
    iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (m1_p) "Hm1".
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "model_vals_buf"%pstring "zero_idx"%pstring "one"%pstring)
      with "Hpm Hmvals Hst Hz0 Hone";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hz0_lk |].
    iIntros "Hpm Hmvals Hst Hz0 Hone".
    iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (v_p) "Hv".
    (* Loop 1 (`v = 1 .. N`): initialize `model_vals_buf[v]` from `vals_buf[lit_index(v)]` *)
    set (I_v := fun (rem : nat) =>
      (Exists (v : Z) (mv_cur : list Z),
         [| v = N + 1 - Z.of_nat rem /\ 1 <= v <= N + 1 /\
            Z.of_nat (length mv_cur) = N + 1 /\
            mv_cur !! 0%nat = Some 1 /\
            (forall u : Z, 1 <= u <= N ->
               z_nth mv_cur u 1 = 1 \/ z_nth mv_cur u 1 = -1) /\
            (forall u : Z, 1 <= u < v ->
               (0 <=? z_nth mv_cur u 1) =
               InprocessingModel.init_model_of_assign (assign_of_core c) u) |] **
         v_p   |-> primR Tint 1$m (Vint v) **
         m1_p  |-> primR Tint 1$m (Vint (-1)) **
         one_p |-> primR Tint 1$m (Vint 1) **
         z0_p  |-> primR Tint 1$m (Vint 0) **
         this |-> structR kernel_cls qs$m **
         coreR this qc c **
         this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint 1$m (Vint NE) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint 1$m (Vint e0.(ke_ext_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint 1$m (Vint e0.(ke_num_ext_lits)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint 1$m (Vint e0.(ke_ext_lits_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) 1$m (Vptr e0.(p_mvals)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
         this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
         e0.(p_mvals) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) mv_cur **
         e0.(p_ewits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_ewits) **
         e0.(p_eoffs) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eoffs) **
         e0.(p_eszs)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eszs) **
         e0.(p_elits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_elits) **
         (Forall (rp : ptr) (e' : ExtData),
            [| ExtWF N e' /\
               stk_of_ext e' = stk_of_ext e0 /\
               forall u : Z, 1 <= u <= N ->
                 model_of_ext N e' u =
                 InprocessingModel.reconstructed_model (stk_of_ext e0) (assign_of_core c) u |] -*
            this |-> structR kernel_cls qs$m -*
            coreR this qc c -*
            extR this 1 e' -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_v (Z.to_nat N)
              with "[Hv Hm1 Hone Hz0 Hst Hm Hcore_rest Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits HQ]").
    - (* Base `v = N + 1`: enter Loop 2 (`i = num_ext` down to `0`)! *)
      unfold I_v.
      iDestruct 1 as (v mv1 [Hv_eq [Hv_bnd [Hlm1 [Hz0_1 [Hpm1 Hinit1]]]]])
        "(Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
      replace v with (N + 1) in * by lia.
      unfold coreR. iDestruct "Hcore" as "[Hm Hcore_rest]".
      iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                v_p this 1 qc qs (N + 1) N false) with "Hv Hm Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_v Hft_v) "(Hv & Hm & Hst)". iSplitR; [done|].
      (* `int i = num_ext;` *)
      iStep (wp_decl_int_field tu _ "i"%pstring kernel_cls "num_ext"%pstring) with "Hne Hst"; [reflexivity|].
      iIntros (i_p) "Hne Hst Hi".
      set (V0 := InprocessingModel.init_model_of_assign (assign_of_core c)).
      set (I_i := fun (rem2 : nat) =>
        (Exists (i : Z) (mv_cur : list Z),
           [| i = Z.of_nat rem2 /\ 0 <= i <= NE /\
              Z.of_nat (length mv_cur) = N + 1 /\
              mv_cur !! 0%nat = Some 1 /\
              (forall u : Z, 1 <= u <= N ->
                 z_nth mv_cur u 1 = 1 \/ z_nth mv_cur u 1 = -1) /\
              (forall u : Z, 1 <= u <= N ->
                 (0 <=? z_nth mv_cur u 1) =
                 InprocessingModel.extend_stack (ext_processed_above e0 i) V0 u) |] **
           i_p   |-> primR Tint 1$m (Vint i) **
           v_p   |-> primR Tint 1$m (Vint (N + 1)) **
           m1_p  |-> primR Tint 1$m (Vint (-1)) **
           one_p |-> primR Tint 1$m (Vint 1) **
           z0_p  |-> primR Tint 1$m (Vint 0) **
           this |-> structR kernel_cls qs$m **
           coreR this qc c **
           this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint 1$m (Vint NE) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint 1$m (Vint e0.(ke_ext_cap)) **
           this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint 1$m (Vint e0.(ke_num_ext_lits)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint 1$m (Vint e0.(ke_ext_lits_cap)) **
           this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) 1$m (Vptr e0.(p_mvals)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
           e0.(p_mvals) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) mv_cur **
           e0.(p_ewits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_ewits) **
           e0.(p_eoffs) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eoffs) **
           e0.(p_eszs)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eszs) **
           e0.(p_elits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_elits) **
           (Forall (rp : ptr) (e' : ExtData),
              [| ExtWF N e' /\
                 stk_of_ext e' = stk_of_ext e0 /\
                 forall u : Z, 1 <= u <= N ->
                   model_of_ext N e' u =
                   InprocessingModel.reconstructed_model (stk_of_ext e0) (assign_of_core c) u |] -*
              this |-> structR kernel_cls qs$m -*
              coreR this qc c -*
              extR this 1 e' -*
              rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_i (Z.to_nat NE)
                with "[Hi Hv Hm1 Hone Hz0 Hst Hm Hcore_rest Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits HQ]").
      + (* Base `i = 0`: *)
        unfold I_i.
        iDestruct 1 as (i mv_fin [Hi_eq [Hi_bnd [Hlm_f [Hz0_f [Hpm_f Hext_f]]]]])
          "(Hi & Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
        replace i with 0 in * by lia.
        iStep (wp_cmp_local_const tu _ Bgt "i"%pstring i_p 1 0 0 false) with "Hi";
          [reflexivity | exact int_bound_0 | exact int_bound_0 | reflexivity |].
        iIntros (ft_i Hft_i) "Hi". iSplitR; [done|].
        iApply wp_block_nil.
        iApply (Kdel_int_elim i_p 0); [done|]. iFrame "Hi".
        iApply (Kdel_int_elim v_p (N + 1)); [done|]. iFrame "Hv".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
        iApply (Kdel_int_elim z0_p 0); [done|]. iFrame "Hz0".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        set (e' :=
          {| ke_num_ext      := NE;
             ke_ext_cap      := e0.(ke_ext_cap);
             ke_num_ext_lits := e0.(ke_num_ext_lits);
             ke_ext_lits_cap := e0.(ke_ext_lits_cap);
             p_mvals := e0.(p_mvals); l_mvals := mv_fin;
             p_ewits := e0.(p_ewits); l_ewits := e0.(l_ewits);
             p_eoffs := e0.(p_eoffs); l_eoffs := e0.(l_eoffs);
             p_eszs  := e0.(p_eszs);  l_eszs  := e0.(l_eszs);
             p_elits := e0.(p_elits); l_elits := e0.(l_elits) |}).
        assert (Hewf' : ExtWF N e').
        { destruct Hewf; constructor; simpl; auto.
          split; [exists 1; exact (conj Hz0_f int_bound_1) | exact Hpm_f]. }
        iApply ("HQ" $! rp e' with "[%] Hst Hcore [$Hne $Hecap $Hnel $Helcap $Hpm $Hpew $Hpeo $Hpes $Hpel $Hmvals $Hewits $Heoffs $Heszs $Helits] Hrp").
        split; [exact Hewf'|]. split; [reflexivity|].
        intros u Hu. unfold model_of_ext; simpl.
        replace ((1 <=? u) && (u <=? N)) with true by lia.
        rewrite (Hext_f u Hu) ext_processed_above_zero. reflexivity.
      + (* Step `i = S rem2' > 0`: *)
        intros rem2'. unfold I_i.
        iDestruct 1 as (i0 mv_cur [Hi0_eq [Hi0_bnd [Hlm_c [Hz0_c [Hpm_c Hext_c]]]]])
          "(Hi & Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
        set (i := i0 - 1).
        assert (Hi_lt : 0 <= i < NE) by (unfold i; lia).
        iStep (wp_cmp_local_const tu _ Bgt "i"%pstring i_p 1 i0 0 true) with "Hi";
          [reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft_i Hft_i) "Hi". iExists true. iSplitR; [done|].
        iStep (wp_stmt_op_local_const tu _ "i"%pstring Bsub _ _ i_p i0 1 i) with "Hi";
          [exact cadical_tu_cpp17 | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
           unfold i, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros "Hi".
        destruct (ewf_entries _ _ Hewf i Hi_lt) as [Hwit_v [Hofs_ge [Hlen_b [Hofs_end Hcl_v]]]].
        set (wit := z_nth e0.(l_ewits) i 1) in *.
        set (ofs := z_nth e0.(l_eoffs) i 0) in *.
        set (len := z_nth e0.(l_eszs)  i 0) in *.
        assert (Hlk_w : e0.(l_ewits) !! Z.to_nat i = Some wit) by (apply lookup_lt_z_nth; lia).
        assert (Hlk_o : e0.(l_eoffs) !! Z.to_nat i = Some ofs) by (apply lookup_lt_z_nth; lia).
        assert (Hlk_s : e0.(l_eszs)  !! Z.to_nat i = Some len) by (apply lookup_lt_z_nth; lia).
        iStep (wp_decl_int_arr tu _ "wit"%pstring kernel_cls "ext_wits"%pstring "i"%pstring false)
          with "Hpew Hewits Hi Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_w |].
        iIntros (wit_p) "Hpew Hewits Hi Hst Hwit".
        iStep (wp_decl_int_arr tu _ "ofs"%pstring kernel_cls "ext_offsets"%pstring "i"%pstring false)
          with "Hpeo Heoffs Hi Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_o |].
        iIntros (ofs_p) "Hpeo Heoffs Hi Hst Hofs".
        iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "ext_sizes"%pstring "i"%pstring false)
          with "Hpes Heszs Hi Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_s |].
        iIntros (len_p) "Hpes Heszs Hi Hst Hlen".
        iApply wp_decl_bool_const. iIntros (sat_p) "Hsat".
        iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (k_p) "Hk".
        set (V_cur := InprocessingModel.extend_stack (ext_processed_above e0 (i + 1)) V0).
        assert (Hmv_Vcur : forall u : Z, 1 <= u <= N -> (0 <=? z_nth mv_cur u 1) = V_cur u).
        { intros u Hu. unfold V_cur. replace (i + 1) with i0 by (unfold i; lia). exact (Hext_c u Hu). }
        set (I_k := fun (krem : nat) =>
          (Exists (k : Z) (sat_b : bool),
             [| k = len - Z.of_nat krem /\ 0 <= k <= len /\
                sat_b = InprocessingModel.eval_clause_b V_cur (z_slice e0.(l_elits) ofs k) |] **
             k_p   |-> primR Tint 1$m (Vint k) **
             sat_p |-> primR Tbool 1$m (Vbool sat_b) **
             len_p |-> primR Tint 1$m (Vint len) **
             ofs_p |-> primR Tint 1$m (Vint ofs) **
             wit_p |-> primR Tint 1$m (Vint wit) **
             i_p   |-> primR Tint 1$m (Vint i) **
             v_p   |-> primR Tint 1$m (Vint (N + 1)) **
             m1_p  |-> primR Tint 1$m (Vint (-1)) **
             one_p |-> primR Tint 1$m (Vint 1) **
             z0_p  |-> primR Tint 1$m (Vint 0) **
             this |-> structR kernel_cls qs$m **
             coreR this qc c **
             this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint 1$m (Vint NE) **
             this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint 1$m (Vint e0.(ke_ext_cap)) **
             this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint 1$m (Vint e0.(ke_num_ext_lits)) **
             this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint 1$m (Vint e0.(ke_ext_lits_cap)) **
             this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) 1$m (Vptr e0.(p_mvals)) **
             this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
             this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
             this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
             this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
             e0.(p_mvals) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) mv_cur **
             e0.(p_ewits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_ewits) **
             e0.(p_eoffs) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eoffs) **
             e0.(p_eszs)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eszs) **
             e0.(p_elits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_elits) **
             (Forall (rp : ptr) (e' : ExtData),
                [| ExtWF N e' /\
                   stk_of_ext e' = stk_of_ext e0 /\
                   forall u : Z, 1 <= u <= N ->
                     model_of_ext N e' u =
                     InprocessingModel.reconstructed_model (stk_of_ext e0) (assign_of_core c) u |] -*
                this |-> structR kernel_cls qs$m -*
                coreR this qc c -*
                extR this 1 e' -*
                rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
                  with "[Hk Hsat Hlen Hofs Hwit Hi Hv Hm1 Hone Hz0 Hst Hcore Hne Hecap Hnel Helcap Hpm Hpew Hpeo Hpes Hpel Hmvals Hewits Heoffs Heszs Helits HQ]").
        * (* Base `k = len`: *)
          unfold I_k.
          iDestruct 1 as (k sat_b [Hk_eq [Hk_bnd Hsat_eq]])
            "(Hk & Hsat & Hlen & Hofs & Hwit & Hi & Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
          replace k with len in * by lia.
          iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
            with "Hk Hlen";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
          iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
          assert (Hstep_stk :
            InprocessingModel.extend_stack (ext_processed_above e0 i) V0 =
            InprocessingModel.extend_entry V_cur (wit, z_slice e0.(l_elits) ofs len)).
          { rewrite (ext_processed_above_step e0 i Hi_lt) InprocessingModel.extend_stack_app /=.
            unfold ext_entry_at; fold wit ofs len V_cur. reflexivity. }
          iStep (wp_block_if_then_r tu _ _ _ _ _ (negb sat_b)
                    (sat_p |-> primR Tbool 1$m (Vbool sat_b))) with "Hsat";
            [intros ?; apply (wp_op_not_bool_ft _ _ _ sat_b);
               [reflexivity | intros ?; apply wp_op_local_bool_only; reflexivity] |].
          iSplit; iIntros (Hns) "Hsat".
          -- destruct sat_b; [discriminate|].
             set (wv := Z.abs wit).
             pose proof (CdclModel.valid_lit_n_var N wit Hwit_v) as Hwv_bnd.
             change (SatModel.lit_var wit) with wv in Hwv_bnd.
             assert (Hlk_wv : mv_cur !! Z.to_nat wv = Some (z_nth mv_cur wv 1)) by (apply lookup_lt_z_nth; lia).
             iStep (wp_decl_mcall1_local _ "wv"%pstring "wit"%pstring fn_abs_lit m_abs_lit _ _
                       this wit_p qs 1 wit wv emp (this |-> structR kernel_cls qs$m)) with "Hst Hwit";
               [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
             ++ intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                iApply (wp_m_abs_lit this p1 1 wit with "[$Hp1 Hst HQm]");
                  [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
             ++ iSplitR; [done|]. iIntros (wv_p) "Hst Hwit Hwv".
                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (wit > 0))
                          (wit_p |-> primR Tint 1$m (Vint wit))) with "Hwit";
                  [intros ?; apply wp_cmp_local_const;
                     [reflexivity | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hw_pos) "Hwit".
                ** apply bool_decide_eq_true_1 in Hw_pos.
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "model_vals_buf"%pstring "wv"%pstring "one"%pstring)
                     with "Hpm Hmvals Hst Hwv Hone";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_wv |].
                   iIntros "Hpm Hmvals Hst Hwv Hone".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim wv_p wv); [done|]. iFrame "Hwv".
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                   iApply (Kdel_bool_elim sat_p false); [done|]. iFrame "Hsat".
                   iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                   iApply (Kdel_int_elim ofs_p ofs); [done|]. iFrame "Hofs".
                   iApply (Kdel_int_elim wit_p wit); [done|]. iFrame "Hwit".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_i. iExists i, (<[Z.to_nat wv := 1]> mv_cur). iFrame. iPureIntro.
                   split; [unfold i; lia | split; [lia | split; [rewrite length_insert; exact Hlm_c |
                     split; [rewrite list_lookup_insert_ne; [exact Hz0_c | lia] | split]]]].
                   --- intros u Hu. destruct (Z.eq_dec u wv) as [-> | Hne];
                         [rewrite z_nth_insert_eq; [left; reflexivity | lia] |
                          rewrite z_nth_insert_ne; [exact (Hpm_c u Hu) | lia..]].
                   --- intros u Hu. rewrite Hstep_stk /= -Hsat_eq /InprocessingModel.set_lit_true.
                       change (SatModel.lit_var wit) with wv.
                       destruct (Z.eqb_spec u wv) as [-> | Hne].
                       +++ rewrite z_nth_insert_eq; [|lia].
                           replace (0 <? wit) with true by lia. reflexivity.
                       +++ rewrite z_nth_insert_ne; [exact (Hmv_Vcur u Hu) | lia..].
                ** apply bool_decide_eq_false_1 in Hw_pos.
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "model_vals_buf"%pstring "wv"%pstring "neg_one"%pstring)
                     with "Hpm Hmvals Hst Hwv Hm1";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_wv |].
                   iIntros "Hpm Hmvals Hst Hwv Hm1".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim wv_p wv); [done|]. iFrame "Hwv".
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                   iApply (Kdel_bool_elim sat_p false); [done|]. iFrame "Hsat".
                   iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                   iApply (Kdel_int_elim ofs_p ofs); [done|]. iFrame "Hofs".
                   iApply (Kdel_int_elim wit_p wit); [done|]. iFrame "Hwit".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_i. iExists i, (<[Z.to_nat wv := -1]> mv_cur). iFrame. iPureIntro.
                   split; [unfold i; lia | split; [lia | split; [rewrite length_insert; exact Hlm_c |
                     split; [rewrite list_lookup_insert_ne; [exact Hz0_c | lia] | split]]]].
                   --- intros u Hu. destruct (Z.eq_dec u wv) as [-> | Hne];
                         [rewrite z_nth_insert_eq; [right; reflexivity | lia] |
                          rewrite z_nth_insert_ne; [exact (Hpm_c u Hu) | lia..]].
                   --- intros u Hu. rewrite Hstep_stk /= -Hsat_eq /InprocessingModel.set_lit_true.
                       change (SatModel.lit_var wit) with wv.
                       destruct (Z.eqb_spec u wv) as [-> | Hne].
                       +++ rewrite z_nth_insert_eq; [|lia].
                           replace (0 <? wit) with false by lia. reflexivity.
                       +++ rewrite z_nth_insert_ne; [exact (Hmv_Vcur u Hu) | lia..].
          -- destruct sat_b; [|discriminate].
             iApply wp_block_nil.
             iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
             iApply (Kdel_bool_elim sat_p true); [done|]. iFrame "Hsat".
             iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
             iApply (Kdel_int_elim ofs_p ofs); [done|]. iFrame "Hofs".
             iApply (Kdel_int_elim wit_p wit); [done|]. iFrame "Hwit".
             iApply Kloop_elim_normal. iNext.
             unfold I_i. iExists i, mv_cur. iFrame. iPureIntro.
             split; [unfold i; lia | split; [lia | split; [exact Hlm_c | split; [exact Hz0_c | split; [exact Hpm_c|]]]]].
             intros u Hu. rewrite Hstep_stk /= -Hsat_eq. exact (Hmv_Vcur u Hu).
        * (* Step `0 <= k < len` of inner clause evaluation loop: *)
          intros krem'. unfold I_k.
          iDestruct 1 as (k sat_b [Hk_eq [Hk_bnd Hsat_eq]])
            "(Hk & Hsat & Hlen & Hofs & Hwit & Hi & Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
          assert (Hk_lt : 0 <= k < len) by lia.
          iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
            with "Hk Hlen";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
          iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
          set (pos_idx := ofs + k).
          set (lit := z_nth e0.(l_elits) pos_idx 0).
          assert (Hlk_lit : e0.(l_elits) !! Z.to_nat pos_idx = Some lit)
            by (apply lookup_lt_z_nth; unfold pos_idx; lia).
          assert (Hvlit : CdclModel.valid_lit_n N lit).
          { rewrite Forall_forall in Hcl_v. apply Hcl_v.
            exact (lookup_in_z_slice e0.(l_elits) ofs len k lit Hofs_ge Hk_lt Hlk_lit). }
          set (lv := Z.abs lit).
          pose proof (CdclModel.valid_lit_n_var N lit Hvlit) as Hlv_bnd.
          change (SatModel.lit_var lit) with lv in Hlv_bnd.
          set (mv0 := z_nth mv_cur lv 1).
          assert (Hlk_mv : mv_cur !! Z.to_nat lv = Some mv0) by (apply lookup_lt_z_nth; lia).
          pose proof (Hpm_c lv Hlv_bnd) as Hmv0_or; fold mv0 in Hmv0_or.
          iStep (wp_decl_int_op_vars tu _ "pos_idx"%pstring "ofs"%pstring "k"%pstring Badd _ _
                    ofs_p k_p 1 1 ofs k pos_idx) with "Hofs Hk";
            [discriminate | discriminate | reflexivity | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold pos_idx, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros (pos_p) "Hofs Hk Hpos".
          iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "ext_lits"%pstring "pos_idx"%pstring false)
            with "Hpel Helits Hpos Hst";
            [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_lit |].
          iIntros (lit_p) "Hpel Helits Hpos Hst Hlit".
          iStep (wp_decl_mcall1_local _ "lv"%pstring "lit"%pstring fn_abs_lit m_abs_lit _ _
                    this lit_p qs 1 lit lv emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
            [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
          -- intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
             iApply (wp_m_abs_lit this p1 1 lit with "[$Hp1 Hst HQm]");
               [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
             iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
          -- iSplitR; [done|]. iIntros (lv_p) "Hst Hlit Hlv".
             iStep (wp_decl_int_arr tu _ "mv"%pstring kernel_cls "model_vals_buf"%pstring "lv"%pstring false)
               with "Hpm Hmvals Hlv Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_mv |].
             iIntros (mv_p) "Hpm Hmvals Hlv Hst Hmv".
             set (mv_signed := if lit <? 0 then -mv0 else mv0).
             assert (Heval_lit : bool_decide (mv_signed > 0) = SatModel.eval_lit V_cur lit).
             { unfold SatModel.eval_lit, mv_signed.
               change (SatModel.lit_var lit) with lv.
               rewrite -(Hmv_Vcur lv Hlv_bnd); fold mv0.
               destruct Hvlit as [Hnz_lit _].
               destruct Hmv0_or as [Hm_eq | Hm_eq]; rewrite Hm_eq;
                 destruct (Z.ltb_spec lit 0); destruct (Z.ltb_spec 0 lit); try lia; reflexivity. }
             assert (Hsl_step :
               InprocessingModel.eval_clause_b V_cur (z_slice e0.(l_elits) ofs (k + 1)) =
               orb sat_b (bool_decide (mv_signed > 0))).
             { rewrite (z_slice_snoc e0.(l_elits) ofs k lit Hofs_ge ltac:(lia) Hlk_lit).
               unfold InprocessingModel.eval_clause_b in Hsat_eq |- *.
               rewrite existsb_app /= orb_false_r Heval_lit -Hsat_eq. reflexivity. }
             (* Shared continuation once `mv_p |-> Vint mv_signed`: *)
             assert (Hcont_mv : forall ss_mv (K_k : Kpred),
               ss_mv =
                 [Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "mv"%pstring Tint)) (Eint 0 Tint) Tbool)
                    (Sseq [Sexpr (Eassign (Evar "sat"%pstring Tbool) (Ebool true) Tbool)]) (Sseq []);
                  Sexpr (Eassign (Evar "k"%pstring Tint)
                    (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)] ->
               mv_p  |-> primR Tint 1$m (Vint mv_signed) **
               lv_p  |-> primR Tint 1$m (Vint lv) **
               lit_p |-> primR Tint 1$m (Vint lit) **
               pos_p |-> primR Tint 1$m (Vint pos_idx) **
               k_p   |-> primR Tint 1$m (Vint k) **
               sat_p |-> primR Tbool 1$m (Vbool sat_b) **
               len_p |-> primR Tint 1$m (Vint len) **
               ofs_p |-> primR Tint 1$m (Vint ofs) **
               wit_p |-> primR Tint 1$m (Vint wit) **
               i_p   |-> primR Tint 1$m (Vint i) **
               v_p   |-> primR Tint 1$m (Vint (N + 1)) **
               m1_p  |-> primR Tint 1$m (Vint (-1)) **
               one_p |-> primR Tint 1$m (Vint 1) **
               z0_p  |-> primR Tint 1$m (Vint 0) **
               this |-> structR kernel_cls qs$m **
               coreR this qc c **
               this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint 1$m (Vint NE) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint 1$m (Vint e0.(ke_ext_cap)) **
               this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint 1$m (Vint e0.(ke_num_ext_lits)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint 1$m (Vint e0.(ke_ext_lits_cap)) **
               this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) 1$m (Vptr e0.(p_mvals)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
               this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
               e0.(p_mvals) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) mv_cur **
               e0.(p_ewits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_ewits) **
               e0.(p_eoffs) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eoffs) **
               e0.(p_eszs)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_eszs) **
               e0.(p_elits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) e0.(l_elits) **
               (Forall (rp : ptr) (e' : ExtData),
                  [| ExtWF N e' /\
                     stk_of_ext e' = stk_of_ext e0 /\
                     forall u : Z, 1 <= u <= N ->
                       model_of_ext N e' u =
                       InprocessingModel.reconstructed_model (stk_of_ext e0) (assign_of_core c) u |] -*
                  this |-> structR kernel_cls qs$m -*
                  coreR this qc c -*
                  extR this 1 e' -*
                  rp |-> primR Tvoid 1$m Vvoid -* Q rp)
               |-- wp_block tu
                     (Rbind "mv"%pstring mv_p (Rbind "lv"%pstring lv_p (Rbind "lit"%pstring lit_p
                       (Rbind "pos_idx"%pstring pos_p (Rbind "k"%pstring k_p (Rbind "sat"%pstring sat_p
                         (Rbind "len"%pstring len_p (Rbind "ofs"%pstring ofs_p (Rbind "wit"%pstring wit_p
                           (Rbind "i"%pstring i_p (Rbind "v"%pstring v_p (Rbind "neg_one"%pstring m1_p
                             (Rbind "one"%pstring one_p (Rbind "zero_idx"%pstring z0_p
                               (Remp (Some this) None Tvoid)))))))))))))))
                     ss_mv
                     (Kdel_int mv_p (Kdel_int lv_p (Kdel_int lit_p (Kdel_int pos_p
                       (Kloop (|> I_k krem') K_k)))))).
             { intros ss_mv K_k ->.
               iIntros "(Hmv & Hlv & Hlit & Hpos & Hk & Hsat & Hlen & Hofs & Hwit & Hi & Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
               assert (Hib_mvs : int_bound mv_signed)
                 by (unfold mv_signed; destruct Hmv0_or as [-> | ->]; destruct (lit <? 0); unfold int_bound; lia).
               iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (mv_signed > 0))
                         (mv_p |-> primR Tint 1$m (Vint mv_signed))) with "Hmv";
                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_mvs | exact int_bound_0 | reflexivity] |].
               iSplit; iIntros (Hm_gt) "Hmv".
               - iStep (wp_stmt_set_local_bool tu _ "sat"%pstring [] _ sat_p sat_b true) with "Hsat";
                   [exact cadical_tu_cpp17 | reflexivity |].
                 iIntros "Hsat". iApply wp_block_nil. iApply Kseq_elim_normal.
                 iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                   [exact cadical_tu_cpp17 | reflexivity |
                    unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                    unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                 iIntros "Hk". iApply wp_block_nil.
                 iApply (Kdel_int_elim mv_p mv_signed); [done|]. iFrame "Hmv".
                 iApply (Kdel_int_elim lv_p lv); [done|]. iFrame "Hlv".
                 iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                 iApply (Kdel_int_elim pos_p pos_idx); [done|]. iFrame "Hpos".
                 iApply Kloop_elim_normal. iNext.
                 unfold I_k. iExists (k + 1), true. iFrame. iPureIntro.
                 split; [lia | split; [lia | rewrite Hsl_step Hm_gt orb_true_r; reflexivity]].
               - iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                   [exact cadical_tu_cpp17 | reflexivity |
                    unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                    unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                 iIntros "Hk". iApply wp_block_nil.
                 iApply (Kdel_int_elim mv_p mv_signed); [done|]. iFrame "Hmv".
                 iApply (Kdel_int_elim lv_p lv); [done|]. iFrame "Hlv".
                 iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                 iApply (Kdel_int_elim pos_p pos_idx); [done|]. iFrame "Hpos".
                 iApply Kloop_elim_normal. iNext.
                 unfold I_k. iExists (k + 1), sat_b. iFrame. iPureIntro.
                 split; [lia | split; [lia | rewrite Hsl_step Hm_gt orb_false_r; reflexivity]]. }
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (lit < 0))
                       (lit_p |-> primR Tint 1$m (Vint lit))) with "Hlit";
               [intros ?; apply wp_cmp_local_const;
                  [reflexivity | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hl_neg) "Hlit".
             ++ apply bool_decide_eq_true_1 in Hl_neg.
                assert (Hmvs_neg : mv_signed = -mv0)
                  by (unfold mv_signed; replace (lit <? 0) with true by lia; reflexivity).
                iStep (wp_stmt_neg_local tu _ "mv"%pstring [] _ mv_p mv0) with "Hmv";
                  [exact cadical_tu_cpp17 | reflexivity |
                   destruct Hmv0_or as [-> | ->]; unfold int_bound; lia |
                   destruct Hmv0_or as [-> | ->]; unfold int_bound; lia |].
                iIntros "Hmv". iEval (rewrite -Hmvs_neg) in "Hmv".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply (Hcont_mv _ _ eq_refl). iFrame.
             ++ apply bool_decide_eq_false_1 in Hl_neg.
                assert (Hmvs_pos : mv_signed = mv0)
                  by (unfold mv_signed; replace (lit <? 0) with false by lia; reflexivity).
                iEval (rewrite -Hmvs_pos) in "Hmv".
                iApply (Hcont_mv _ _ eq_refl). iFrame.
        * (* Establish `I_k`: *)
          unfold I_k. iExists 0, false. iFrame. iPureIntro.
          split; [lia | split; [lia | rewrite z_slice_0; reflexivity]].
      + (* Establish `I_i`: *)
        unfold I_i, coreR. iExists NE, mv1. iFrame. iPureIntro.
        split; [lia | split; [lia | split; [exact Hlm1 | split; [exact Hz0_1 | split; [exact Hpm1|]]]]].
        intros u Hu. rewrite (ext_processed_above_top e0 (proj1 Hne_bnd)) /=.
        exact (Hinit1 u ltac:(lia)).
    - (* Step `1 <= v <= N` of Loop 1: *)
      intros rem'. unfold I_v.
      iDestruct 1 as (v mv_cur [Hv_eq [Hv_bnd [Hlm_c [Hz0_c [Hpm_c Hinit_c]]]]])
        "(Hv & Hm1 & Hone & Hz0 & Hst & Hcore & Hne & Hecap & Hnel & Helcap & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmvals & Hewits & Heoffs & Heszs & Helits & HQ)".
      assert (Hv_le : 1 <= v <= N) by lia.
      unfold coreR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                v_p this 1 qc qs v N true) with "Hv Hm Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_v Hft_v) "(Hv & Hm & Hst)". iExists true. iSplitR; [done|].
      assert (Hvv : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
      set (s := CdclModel.model_lit_index v).
      pose proof (CdclModel.model_lit_index_bounds N v Hvv) as Hs_bnd; fold s in Hs_bnd.
      set (a := z_nth c.(l_vals) s 0).
      assert (Hlk_a : c.(l_vals) !! Z.to_nat s = Some a) by (apply lookup_lt_z_nth; lia).
      assert (Hib_a : int_bound a) by (unfold a; eapply Forall_z_nth; [exact (cwf_ib_vals _ _ Hcwf) | lia]).
      assert (Ha_eq : a = assign_of_core c v).
      { unfold assign_of_core, a, s.
        destruct (Z.eqb_spec v 0); [lia|].
        fold N. replace (Z.abs v <=? N) with true by lia. reflexivity. }
      assert (Hlk_mv : mv_cur !! Z.to_nat v = Some (z_nth mv_cur v 1)) by (apply lookup_lt_z_nth; lia).
      iStep (wp_decl_mcall1_local _ "s"%pstring "v"%pstring fn_lit_index m_lit_index _ _
                this v_p qs 1 v s emp (this |-> structR kernel_cls qs$m)) with "Hst Hv";
        [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
      + intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
        iApply (wp_m_lit_index this p1 1 v with "[$Hp1 Hst HQm]");
          [unfold MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
      + iSplitR; [done|]. iIntros (s_p) "Hst Hv Hs".
        iStep (wp_decl_int_arr tu _ "a"%pstring kernel_cls "vals_buf"%pstring "s"%pstring false)
          with "Hpv Hvals Hs Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_a |].
        iIntros (a_p) "Hpv Hvals Hs Hst Ha".
        iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (a >= 0))
                  (a_p |-> primR Tint 1$m (Vint a))) with "Ha";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_a | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Ha_ge) "Ha".
        * apply bool_decide_eq_true_1 in Ha_ge.
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "model_vals_buf"%pstring "v"%pstring "one"%pstring)
            with "Hpm Hmvals Hst Hv Hone";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_mv |].
          iIntros "Hpm Hmvals Hst Hv Hone".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hv". iApply wp_block_nil.
          iApply (Kdel_int_elim a_p a); [done|]. iFrame "Ha".
          iApply (Kdel_int_elim s_p s); [done|]. iFrame "Hs".
          iApply Kloop_elim_normal. iNext.
          unfold I_v, coreR, int_arrR. iExists (v + 1), (<[Z.to_nat v := 1]> mv_cur).
          iFrame. iPureIntro.
          split; [lia | split; [lia | split; [rewrite length_insert; exact Hlm_c |
            split; [rewrite list_lookup_insert_ne; [exact Hz0_c | lia] | split]]]].
          -- intros u Hu. destruct (Z.eq_dec u v) as [-> | Hne];
               [rewrite z_nth_insert_eq; [left; reflexivity | lia] |
                rewrite z_nth_insert_ne; [exact (Hpm_c u Hu) | lia..]].
          -- intros u Hu. destruct (Z.eq_dec u v) as [-> | Hne].
             ++ rewrite z_nth_insert_eq; [|lia].
                unfold InprocessingModel.init_model_of_assign; rewrite -Ha_ge || idtac.
                replace (0 <=? assign_of_core c v) with true by lia. reflexivity.
             ++ rewrite z_nth_insert_ne; [exact (Hinit_c u ltac:(lia)) | lia..].
        * apply bool_decide_eq_false_1 in Ha_ge.
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "model_vals_buf"%pstring "v"%pstring "neg_one"%pstring)
            with "Hpm Hmvals Hst Hv Hm1";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_mv |].
          iIntros "Hpm Hmvals Hst Hv Hm1".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hv". iApply wp_block_nil.
          iApply (Kdel_int_elim a_p a); [done|]. iFrame "Ha".
          iApply (Kdel_int_elim s_p s); [done|]. iFrame "Hs".
          iApply Kloop_elim_normal. iNext.
          unfold I_v, coreR, int_arrR. iExists (v + 1), (<[Z.to_nat v := -1]> mv_cur).
          iFrame. iPureIntro.
          split; [lia | split; [lia | split; [rewrite length_insert; exact Hlm_c |
            split; [rewrite list_lookup_insert_ne; [exact Hz0_c | lia] | split]]]].
          -- intros u Hu. destruct (Z.eq_dec u v) as [-> | Hne];
               [rewrite z_nth_insert_eq; [right; reflexivity | lia] |
                rewrite z_nth_insert_ne; [exact (Hpm_c u Hu) | lia..]].
          -- intros u Hu. destruct (Z.eq_dec u v) as [-> | Hne].
             ++ rewrite z_nth_insert_eq; [|lia].
                unfold InprocessingModel.init_model_of_assign.
                replace (0 <=? assign_of_core c v) with false by lia. reflexivity.
             ++ rewrite z_nth_insert_ne; [exact (Hinit_c u ltac:(lia)) | lia..].
    - (* Establish `I_v`: *)
      unfold I_v, coreR, int_arrR. iExists 1, (<[0%nat := 1]> e0.(l_mvals)).
      iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlm0 |
        split; [apply list_lookup_insert_eq; lia | split]]]].
      + intros u Hu. change 0%nat with (Z.to_nat 0); rewrite z_nth_insert_ne; [exact (Hv_pm0 u Hu) | lia..].
      + intros u Hu; lia.
  Qed.

  (* ======================================================================== *)
  (** ** 2h. Pure In-Place Clause Compaction Invariant & `compact_clauses`    *)
  (* ======================================================================== *)

  Record CompactLoopInv (N : Z) (elim_fn : SatModel.var -> bool) (db3 : DbData)
      (cid new_cid new_lits : Z)
      (off_c len_c red_c garb_c glue_c pos_c rem_c lits_c : list Z) : Prop := {
    cli_bnds :
      0 <= new_cid <= cid /\ cid <= db3.(kdb_num_clauses) /\
      0 <= new_lits <= db3.(kdb_num_lits);
    cli_lens :
      Z.of_nat (length off_c)  = db3.(kdb_clause_cap) /\
      Z.of_nat (length len_c)  = db3.(kdb_clause_cap) /\
      Z.of_nat (length red_c)  = db3.(kdb_clause_cap) /\
      Z.of_nat (length garb_c) = db3.(kdb_clause_cap) /\
      Z.of_nat (length glue_c) = db3.(kdb_clause_cap) /\
      Z.of_nat (length pos_c)  = db3.(kdb_clause_cap) /\
      Z.of_nat (length rem_c)  = db3.(kdb_clause_cap) /\
      Z.of_nat (length lits_c) = db3.(kdb_lits_cap);
    cli_ibs :
      List.Forall int_bound off_c  /\ List.Forall int_bound len_c /\
      List.Forall int_bound red_c  /\ List.Forall int_bound garb_c /\
      List.Forall int_bound glue_c /\ List.Forall int_bound pos_c /\
      List.Forall int_bound rem_c  /\ List.Forall int_bound lits_c;
    cli_suffix_meta :
      forall j : Z, cid <= j < db3.(kdb_num_clauses) ->
        z_nth off_c  j 0 = z_nth db3.(l_cl_off)  j 0 /\
        z_nth len_c  j 0 = z_nth db3.(l_cl_len)  j 0 /\
        z_nth red_c  j 1 = z_nth db3.(l_cl_red)  j 1 /\
        z_nth garb_c j 1 = z_nth db3.(l_cl_garb) j 1 /\
        z_nth glue_c j 0 = z_nth db3.(l_cl_glue) j 0;
    cli_suffix_lits :
      forall j : Z, cid <= j < db3.(kdb_num_clauses) ->
        z_nth db3.(l_cl_garb) j 1 = 0 ->
        new_lits <= z_nth db3.(l_cl_off) j 0 /\
        z_slice lits_c (z_nth db3.(l_cl_off) j 0) (z_nth db3.(l_cl_len) j 0) =
          clause_of_db db3 j;
    cli_prefix_active :
      forall nc : Z, 0 <= nc < new_cid ->
        z_nth garb_c nc 1 = 0 /\
        0 <= z_nth off_c nc 0 /\
        2 <= z_nth len_c nc 0 <= N + 1 /\
        z_nth off_c nc 0 + z_nth len_c nc 0 <= new_lits /\
        List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
                    (z_slice lits_c (z_nth off_c nc 0) (z_nth len_c nc 0)) /\
        (exists j0 : Z, 0 <= j0 < cid /\ z_nth db3.(l_cl_garb) j0 1 = 0 /\
           z_slice lits_c (z_nth off_c nc 0) (z_nth len_c nc 0) = clause_of_db db3 j0);
    cli_prefix_disj :
      forall nc1 nc2 : Z, 0 <= nc1 -> nc1 < nc2 -> nc2 < new_cid ->
        z_nth off_c nc1 0 + z_nth len_c nc1 0 <= z_nth off_c nc2 0;
    cli_irred_eq :
      map (fun nc => z_slice lits_c (z_nth off_c nc 0) (z_nth len_c nc 0))
          (filter (fun nc => Z.eqb (z_nth red_c nc 1) 0)
                  (map Z.of_nat (seq 0 (Z.to_nat new_cid)))) =
      map (clause_of_db db3)
          (filter (clause_irred_b db3)
                  (map Z.of_nat (seq 0 (Z.to_nat cid))));
    cli_remap :
      forall j : Z, 0 <= j < cid ->
        if Z.eqb (z_nth db3.(l_cl_garb) j 1) 0 then
          0 <= z_nth rem_c j (-1) < new_cid /\
          z_slice lits_c (z_nth off_c (z_nth rem_c j (-1)) 0)
                         (z_nth len_c (z_nth rem_c j (-1)) 0) =
            clause_of_db db3 j
        else
          z_nth rem_c j (-1) = -1;
  }.

  Local Lemma cli_init (N : Z) (elim_fn : SatModel.var -> bool) (db3 : DbData) :
    DbWF N elim_fn db3 ->
    CompactLoopInv N elim_fn db3 0 0 0
      db3.(l_cl_off) db3.(l_cl_len) db3.(l_cl_red) db3.(l_cl_garb)
      db3.(l_cl_glue) db3.(l_cl_pos) db3.(l_remap) db3.(l_db_lits).
  Proof.
    intros Hdb.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb).
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb).
    constructor.
    - lia.
    - exact (conj (dbwf_len_off _ _ _ Hdb) (conj (dbwf_len_len _ _ _ Hdb)
        (conj (dbwf_len_red _ _ _ Hdb) (conj (dbwf_len_garb _ _ _ Hdb)
        (conj (dbwf_len_glue _ _ _ Hdb) (conj (dbwf_len_pos _ _ _ Hdb)
        (conj (dbwf_len_rem _ _ _ Hdb) (dbwf_len_lits _ _ _ Hdb)))))))).
    - exact (conj (dbwf_ib_off _ _ _ Hdb) (conj (dbwf_ib_len _ _ _ Hdb)
        (conj (dbwf_ib_red _ _ _ Hdb) (conj (dbwf_ib_garb _ _ _ Hdb)
        (conj (dbwf_ib_glue _ _ _ Hdb) (conj (dbwf_ib_pos _ _ _ Hdb)
        (conj (dbwf_ib_rem _ _ _ Hdb) (dbwf_ib_lits _ _ _ Hdb)))))))).
    - intros; repeat split; reflexivity.
    - intros j Hj Hg.
      destruct (dbwf_active _ _ _ Hdb j Hj Hg) as [Ho _].
      exact (conj Ho eq_refl).
    - intros nc Hnc; lia.
    - intros nc1 nc2 H1 H2 H3; lia.
    - reflexivity.
    - intros j Hj; lia.
  Qed.

  Local Lemma cli_step_garb (N : Z) (elim_fn : SatModel.var -> bool) (db3 : DbData)
      (cid new_cid new_lits : Z)
      (off_c len_c red_c garb_c glue_c pos_c rem_c lits_c : list Z) :
    DbWF N elim_fn db3 ->
    CompactLoopInv N elim_fn db3 cid new_cid new_lits
      off_c len_c red_c garb_c glue_c pos_c rem_c lits_c ->
    cid < db3.(kdb_num_clauses) ->
    z_nth db3.(l_cl_garb) cid 1 <> 0 ->
    CompactLoopInv N elim_fn db3 (cid + 1) new_cid new_lits
      off_c len_c red_c garb_c glue_c pos_c
      (<[Z.to_nat cid := -1]> rem_c) lits_c.
  Proof.
    intros Hdb Hcli Hlt Hgnz.
    pose proof (dbwf_cnt_bnd _ _ _ Hdb) as Hcb.
    destruct (cli_bnds _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli) as [Hb1 [Hb2 Hb3]].
    destruct (cli_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli)
      as (Hlo & Hll & Hlr & Hlg & Hlgl & Hlp & Hlrem & Hllits).
    destruct (cli_ibs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli)
      as (Hio & Hil & Hir & Hig & Higl & Hip & Hirem & Hilits).
    constructor.
    - lia.
    - rewrite length_insert; repeat split; assumption.
    - repeat split; try assumption.
      apply Forall_insert_Z; [exact Hirem | exact int_bound_m1].
    - intros j Hj. exact (cli_suffix_meta _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli j ltac:(lia)).
    - intros j Hj Hg. exact (cli_suffix_lits _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli j ltac:(lia) Hg).
    - intros nc Hnc.
      destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli nc Hnc)
        as (Hg_nc & Ho_nc & Hl_nc & He_nc & Hv_nc & [j0 [Hj0 [Hg0 Hcl0]]]).
      refine (conj Hg_nc (conj Ho_nc (conj Hl_nc (conj He_nc (conj Hv_nc _))))).
      exists j0; split; [lia | exact (conj Hg0 Hcl0)].
    - exact (cli_prefix_disj _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli).
    - rewrite (cli_irred_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli).
      replace (Z.to_nat (cid + 1)) with (S (Z.to_nat cid)) by lia.
      rewrite seq_S_end map_app filter_app. cbn [map filter].
      replace (Z.of_nat (0 + Z.to_nat cid)) with cid by lia.
      unfold clause_irred_b, clause_active_b.
      replace (z_nth (l_cl_garb db3) cid 1 =? 0) with false
        by (symmetry; apply Z.eqb_neq; exact Hgnz).
      rewrite andb_false_r /= !app_nil_r. reflexivity.
    - intros j Hj.
      destruct (Z.eq_dec j cid) as [-> | Hne].
      + replace (z_nth (l_cl_garb db3) cid 1 =? 0) with false
          by (symmetry; apply Z.eqb_neq; exact Hgnz).
        apply z_nth_insert_eq; lia.
      + rewrite z_nth_insert_ne; [exact (cli_remap _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli j ltac:(lia)) | lia..].
  Qed.

  Local Lemma cli_step_active (N : Z) (elim_fn : SatModel.var -> bool) (db3 : DbData)
      (cid new_cid new_lits : Z)
      (off_c len_c red_c garb_c glue_c pos_c rem_c lits_c lits' : list Z) :
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db3 ->
    CompactLoopInv N elim_fn db3 cid new_cid new_lits
      off_c len_c red_c garb_c glue_c pos_c rem_c lits_c ->
    cid < db3.(kdb_num_clauses) ->
    z_nth db3.(l_cl_garb) cid 1 = 0 ->
    let len := z_nth db3.(l_cl_len) cid 0 in
    let red := z_nth db3.(l_cl_red) cid 1 in
    let glue := z_nth db3.(l_cl_glue) cid 0 in
    Z.of_nat (length lits') = db3.(kdb_lits_cap) ->
    List.Forall int_bound lits' ->
    z_slice lits' new_lits len = clause_of_db db3 cid ->
    (forall idx : Z, 0 <= idx < db3.(kdb_lits_cap) ->
       (idx < new_lits \/ new_lits + len <= idx) ->
       lits' !! Z.to_nat idx = lits_c !! Z.to_nat idx) ->
    CompactLoopInv N elim_fn db3 (cid + 1) (new_cid + 1) (new_lits + len)
      (<[Z.to_nat new_cid := new_lits]> off_c)
      (<[Z.to_nat new_cid := len]>      len_c)
      (<[Z.to_nat new_cid := red]>      red_c)
      (<[Z.to_nat new_cid := 0]>        garb_c)
      (<[Z.to_nat new_cid := glue]>     glue_c)
      (<[Z.to_nat new_cid := 2]>        pos_c)
      (<[Z.to_nat cid     := new_cid]>  rem_c)
      lits'.
  Proof.
    intros HN Hdb Hcli Hlt Hg0 len red glue Hllits' Hilits' Hsl_new Hframe_lits.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hcb.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hccb.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb) as Hlb.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb) as Hlcb.
    destruct (cli_bnds _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli) as [Hb1 [Hb2 Hb3]].
    destruct (cli_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli)
      as (Hlo & Hll & Hlr & Hlg & Hlgl & Hlp & Hlrem & Hllits).
    destruct (cli_ibs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli)
      as (Hio & Hil & Hir & Hig & Higl & Hip & Hirem & Hilits).
    assert (Hcid_b : 0 <= cid < db3.(kdb_num_clauses)) by lia.
    destruct (dbwf_active _ _ _ Hdb cid Hcid_b Hg0)
      as [Hoff_cid [Hlen_cid [Hend_cid Hv_cid]]].
    fold len in Hlen_cid, Hend_cid.
    destruct (cli_suffix_lits _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli cid (conj (Z.le_refl _) Hlt) Hg0)
      as [Hnl_le_off _].
    assert (Hib_red : int_bound red)
      by (unfold red; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdb) | pose proof (dbwf_len_red _ _ _ Hdb); lia]).
    assert (Hib_glue : int_bound glue)
      by (unfold glue; eapply Forall_z_nth; [exact (dbwf_ib_glue _ _ _ Hdb) | pose proof (dbwf_len_glue _ _ _ Hdb); lia]).
    assert (Hslice_frame : forall o l : Z,
      0 <= o -> 0 <= l -> o + l <= db3.(kdb_lits_cap) ->
      (o + l <= new_lits \/ new_lits + len <= o) ->
      z_slice lits' o l = z_slice lits_c o l).
    { intros o l Ho Hl Hcap Hdisj.
      apply list_eq; intros i; unfold z_slice.
      destruct (lt_dec i (Z.to_nat l)) as [Hi | Hi].
      - rewrite !lookup_take_lt; [|lia..].
        rewrite !lookup_drop.
        replace (Z.to_nat o + i)%nat with (Z.to_nat (o + Z.of_nat i)) by lia.
        apply Hframe_lits; lia.
      - rewrite !lookup_take_ge; [reflexivity | lia..]. }
    constructor.
    - lia.
    - rewrite !length_insert; repeat split; try assumption; exact Hllits'.
    - repeat split.
      + apply Forall_insert_Z; [exact Hio | unfold int_bound, MAX_ARENA_CAP in *; lia].
      + apply Forall_insert_Z; [exact Hil | unfold int_bound, MAX_KERNEL_VARS in *; lia].
      + apply Forall_insert_Z; [exact Hir | exact Hib_red].
      + apply Forall_insert_Z; [exact Hig | exact int_bound_0].
      + apply Forall_insert_Z; [exact Higl | exact Hib_glue].
      + apply Forall_insert_Z; [exact Hip | exact int_bound_2].
      + apply Forall_insert_Z; [exact Hirem | unfold int_bound, MAX_ARENA_CAP in *; lia].
      + exact Hilits'.
    - intros j Hj.
      rewrite !z_nth_insert_ne; try lia.
      exact (cli_suffix_meta _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli j ltac:(lia)).
    - intros j Hj Hg_j.
      pose proof (dbwf_disjoint _ _ _ Hdb cid j ltac:(lia) ltac:(lia) (proj2 Hj) Hg0 Hg_j)
        as Hdisj_cj; fold len in Hdisj_cj.
      assert (Hj_b : 0 <= j < db3.(kdb_num_clauses)) by lia.
      destruct (dbwf_active _ _ _ Hdb j Hj_b Hg_j)
        as [Ho_j [Hl_j [He_j _]]].
      destruct (cli_suffix_lits _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli j ltac:(lia) Hg_j)
        as [_ Hsl_j].
      split; [lia|].
      rewrite Hslice_frame; [exact Hsl_j | exact Ho_j | lia..].
    - intros nc Hnc.
      destruct (Z.eq_dec nc new_cid) as [-> | Hne_nc].
      + rewrite !z_nth_insert_eq; try lia.
        rewrite Hsl_new.
        split; [reflexivity | split; [lia | split; [exact Hlen_cid | split; [lia | split; [exact Hv_cid |]]]]].
        exists cid; split; [lia | exact (conj Hg0 eq_refl)].
      + assert (Hnc_old : 0 <= nc < new_cid) by lia.
        destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli nc Hnc_old)
          as (Hg_nc & Ho_nc & Hl_nc & He_nc & Hv_nc & [j0 [Hj0 [Hg0_j0 Hcl_j0]]]).
        rewrite !z_nth_insert_ne; try lia.
        rewrite Hslice_frame; [| exact Ho_nc | lia..].
        split; [exact Hg_nc | split; [exact Ho_nc | split; [exact Hl_nc | split; [lia | split; [exact Hv_nc |]]]]].
        exists j0; split; [lia | exact (conj Hg0_j0 Hcl_j0)].
    - intros nc1 nc2 H1 H12 H2.
      destruct (Z.eq_dec nc2 new_cid) as [-> | Hne2].
      + destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli nc1 ltac:(lia))
          as (_ & _ & _ & He_nc1 & _).
        rewrite z_nth_insert_eq; [|lia].
        rewrite !z_nth_insert_ne; try lia.
      + rewrite !z_nth_insert_ne; try lia.
        exact (cli_prefix_disj _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli nc1 nc2 H1 H12 ltac:(lia)).
    - replace (Z.to_nat (new_cid + 1)) with (S (Z.to_nat new_cid)) by lia.
      replace (Z.to_nat (cid + 1)) with (S (Z.to_nat cid)) by lia.
      rewrite !seq_S_end !map_app !filter_app !map_app. cbn [map filter].
      replace (Z.of_nat (0 + Z.to_nat new_cid)) with new_cid by lia.
      replace (Z.of_nat (0 + Z.to_nat cid)) with cid by lia.
      assert (Hlhs_pref :
        map (fun nc => z_slice lits' (z_nth (<[Z.to_nat new_cid := new_lits]> off_c) nc 0)
                                     (z_nth (<[Z.to_nat new_cid := len]> len_c) nc 0))
            (filter (fun nc => Z.eqb (z_nth (<[Z.to_nat new_cid := red]> red_c) nc 1) 0)
                    (map Z.of_nat (seq 0 (Z.to_nat new_cid)))) =
        map (fun nc => z_slice lits_c (z_nth off_c nc 0) (z_nth len_c nc 0))
            (filter (fun nc => Z.eqb (z_nth red_c nc 1) 0)
                    (map Z.of_nat (seq 0 (Z.to_nat new_cid))))).
      { assert (Hf_eq :
          filter (fun nc => Z.eqb (z_nth (<[Z.to_nat new_cid := red]> red_c) nc 1) 0)
                 (map Z.of_nat (seq 0 (Z.to_nat new_cid))) =
          filter (fun nc => Z.eqb (z_nth red_c nc 1) 0)
                 (map Z.of_nat (seq 0 (Z.to_nat new_cid)))).
        { apply filter_ext_in; intros nc Hnc.
          apply in_map_iff in Hnc as [i [<- Hi]]; apply in_seq in Hi.
          rewrite z_nth_insert_ne; [reflexivity | lia..]. }
        rewrite Hf_eq. apply map_ext_in; intros nc Hnc.
        apply filter_In in Hnc as [Hnc _].
        apply in_map_iff in Hnc as [i [<- Hi]]; apply in_seq in Hi.
        destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli (Z.of_nat i) ltac:(lia))
          as (_ & Ho_i & Hl_i & He_i & _).
        rewrite !z_nth_insert_ne; try lia.
        rewrite Hslice_frame; [reflexivity | exact Ho_i | lia..]. }
      rewrite Hlhs_pref (cli_irred_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli).
      f_equal.
      rewrite z_nth_insert_eq; [|lia].
      unfold clause_irred_b, clause_active_b, clause_of_db.
      replace ((0 <=? cid) && (cid <? kdb_num_clauses db3)) with true by lia.
      rewrite Hg0 Z.eqb_refl andb_true_l; fold red.
      destruct (Z.eqb red 0); cbn [List.map]; [|reflexivity].
      rewrite !z_nth_insert_eq; try lia. rewrite Hsl_new. reflexivity.
    - intros j Hj.
      destruct (Z.eq_dec j cid) as [-> | Hne_j].
      + rewrite Hg0 Z.eqb_refl.
        rewrite !z_nth_insert_eq; try lia.
        split; [lia | exact Hsl_new].
      + assert (Hj_old : 0 <= j < cid) by lia.
        pose proof (cli_remap _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli j Hj_old) as Hrj.
        rewrite z_nth_insert_ne; [|lia..].
        destruct (Z.eqb (z_nth (l_cl_garb db3) j 1) 0); [|exact Hrj].
        destruct Hrj as [Hr_bnd Hr_sl].
        destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli (z_nth rem_c j (-1)) Hr_bnd)
          as (_ & Ho_r & Hl_r & He_r & _).
        rewrite !z_nth_insert_ne; try lia.
        split; [lia|].
        rewrite Hslice_frame; [exact Hr_sl | exact Ho_r | lia..].
  Qed.

  (** 2i. `CdclKernel::compact_clauses(bool)`: *)
  Theorem wp_m_compact_clauses (this drop_p : ptr) (qd : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) (drop_b : bool)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    drop_p |-> primR Tbool qd$m (Vbool drop_b) **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)         = kd0.(kd_core).(kc_max_var) /\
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
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
       kernel_stateR this 1 F_orig kd' -*
       drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_compact_clauses [this; drop_p] Q.
  Proof.
    set (c0  := kd0.(kd_core)).
    set (db0 := kd0.(kd_db)).
    set (w0  := kd0.(kd_watch)).
    set (N   := c0.(kc_max_var)).
    set (NC  := db0.(kdb_num_clauses)).
    apply (wp_method_block1 tu kernel_cls QM Tvoid "drop_all_learnt"%pstring (AKBool drop_b)
             _ this drop_p); [reflexivity|].
    unfold kernel_stateR, kernel_rawR.
    iIntros "(_ & ([Hst (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)] & %Hinv) & Hdrop & HQ)".
    pose proof (kinv_core  F_orig kd0 Hinv) as Hcwf0;  fold c0 db0 NC in Hcwf0.
    pose proof (kinv_heur  F_orig kd0 Hinv) as Hhwf0;  fold c0 N in Hhwf0.
    pose proof (kinv_db    F_orig kd0 Hinv) as Hdbwf0; fold c0 db0 N in Hdbwf0.
    pose proof (kinv_watch F_orig kd0 Hinv) as Hwwf0;  fold c0 db0 w0 N NC in Hwwf0.
    pose proof (kinv_occ   F_orig kd0 Hinv) as Howf0;  fold c0 db0 N in Howf0.
    pose proof (kinv_ext   F_orig kd0 Hinv) as Hewf0;  fold c0 N in Hewf0.
    pose proof (kinv_sem   F_orig kd0 Hinv) as Hsem0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf0) as Hnc_bnd; fold NC in Hnc_bnd.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf0) as Hcc_bnd.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf0) as Hnl_bnd.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf0) as Hlc_bnd.
    pose proof (dbwf_len_rem  _ _ _ Hdbwf0) as Hlrem0.
    (* Declarations: `int neg_one = -1; int neg_two = -2; int one = 1; int i = 0;` *)
    iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (m1_p) "Hm1".
    iApply wp_decl_int_neg_const; [exact int_bound_2 | unfold int_bound; lia |]. iIntros (m2_p) "Hm2".
    iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (one_p) "Hone".
    iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (i_p) "Hi".
    unfold dbR, int_arrR.
    iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
    (* Loop 1 (`i = 0 .. NC - 1`): `remap_buf[i] = -1;` *)
    set (I_i := fun (rem : nat) =>
      (Exists (i : Z) (rem_cur : list Z),
         [| i = NC - Z.of_nat rem /\ 0 <= i <= NC /\
            Z.of_nat (length rem_cur) = db0.(kdb_clause_cap) /\
            List.Forall int_bound rem_cur |] **
         i_p    |-> primR Tint 1$m (Vint i) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         m2_p   |-> primR Tint 1$m (Vint (-2)) **
         m1_p   |-> primR Tint 1$m (Vint (-1)) **
         drop_p |-> primR Tbool qd$m (Vbool drop_b) **
         this |-> structR kernel_cls 1$m **
         coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) **
         watchR this 1 w0 ** occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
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
         db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) rem_cur **
         db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_db_lits) **
         (Forall (rp : ptr) (kd' : KernelData),
            [| kd'.(kd_core).(kc_max_var)         = N /\
               kd'.(kd_core).(kc_unsat)           = c0.(kc_unsat) /\
               kd'.(kd_core).(kc_level)           = c0.(kc_level) /\
               kd'.(kd_core).(kc_trail_sz)        = c0.(kc_trail_sz) /\
               kd'.(kd_core).(kc_propagated)      = c0.(kc_propagated) /\
               kd'.(kd_core).(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
               (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core c0 l) /\
               (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core c0 v) /\
               (forall v : Z, vlevel_of_core kd'.(kd_core) v = vlevel_of_core c0 v) /\
               kd'.(kd_heur) = kd0.(kd_heur) /\
               kd'.(kd_occ)  = kd0.(kd_occ) /\
               kd'.(kd_ext)  = kd0.(kd_ext) /\
               F_irred_of kd' = F_irred_of kd0 /\
               kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
               kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
           kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
            kernel_stateR this 1 F_orig kd' -*
            drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_i (Z.to_nat NC)
              with "[Hi Hone Hm2 Hm1 Hdrop Hst Hcore Hheur Hwatch Hocc Hext Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
    - (* Base of Loop 1 (`i = NC`): enter Loop 2 (`v = 1 .. N`) *)
      unfold I_i.
      iDestruct 1 as (i rem1 [Hi_eq [Hi_bnd [Hlrem1 Hibrem1]]])
        "(Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
      replace i with NC in * by lia.
      iStep (wp_cmp_local_field tu _ Blt "i"%pstring kernel_cls "num_clauses"%pstring
                i_p this 1 1 1 NC NC false) with "Hi Hnc Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_i Hft_i) "(Hi & Hnc & Hst)". iSplitR; [done|].
      iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (v_p) "Hv".
      set (I_v2 := fun (rem_v : nat) =>
        (Exists (v : Z) (rem_cur : list Z),
           [| v = N + 1 - Z.of_nat rem_v /\ 1 <= v <= N + 1 /\
              Z.of_nat (length rem_cur) = db0.(kdb_clause_cap) /\
              List.Forall int_bound rem_cur /\
              (forall u : Z, 1 <= u < v ->
                 0 <= vreason_of_core c0 u ->
                 z_nth rem_cur (vreason_of_core c0 u) 0 = -2) |] **
           v_p    |-> primR Tint 1$m (Vint v) **
           i_p    |-> primR Tint 1$m (Vint NC) **
           one_p  |-> primR Tint 1$m (Vint 1) **
           m2_p   |-> primR Tint 1$m (Vint (-2)) **
           m1_p   |-> primR Tint 1$m (Vint (-1)) **
           drop_p |-> primR Tbool qd$m (Vbool drop_b) **
           this |-> structR kernel_cls 1$m **
           coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) **
           watchR this 1 w0 ** occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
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
           db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) rem_cur **
           db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_db_lits) **
           (Forall (rp : ptr) (kd' : KernelData),
              [| kd'.(kd_core).(kc_max_var)         = N /\
                 kd'.(kd_core).(kc_unsat)           = c0.(kc_unsat) /\
                 kd'.(kd_core).(kc_level)           = c0.(kc_level) /\
                 kd'.(kd_core).(kc_trail_sz)        = c0.(kc_trail_sz) /\
                 kd'.(kd_core).(kc_propagated)      = c0.(kc_propagated) /\
                 kd'.(kd_core).(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                 (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core c0 l) /\
                 (forall v0 : Z, elim_of_core kd'.(kd_core) v0 = elim_of_core c0 v0) /\
                 (forall v0 : Z, vlevel_of_core kd'.(kd_core) v0 = vlevel_of_core c0 v0) /\
                 kd'.(kd_heur) = kd0.(kd_heur) /\
                 kd'.(kd_occ)  = kd0.(kd_occ) /\
                 kd'.(kd_ext)  = kd0.(kd_ext) /\
                 F_irred_of kd' = F_irred_of kd0 /\
                 kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
                 kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
           kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
              kernel_stateR this 1 F_orig kd' -*
              drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
              rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_v2 (Z.to_nat N)
                with "[Hv Hi Hone Hm2 Hm1 Hdrop Hst Hcore Hheur Hwatch Hocc Hext Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
      + (* Base of Loop 2 (`v = N + 1`): enter Loop 3 (`cid = NC` down to `0`) *)
        unfold I_v2.
        iDestruct 1 as (v rem2 [Hv_eq [Hv_bnd [Hlrem2 [Hibrem2 Hrmark2]]]])
          "(Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
        replace v with (N + 1) in * by lia.
        unfold coreR. iDestruct "Hcore" as "[Hm Hcore_rest]".
        iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                  v_p this 1 1 1 (N + 1) N false) with "Hv Hm Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_v2 Hft_v2) "(Hv & Hm & Hst)". iSplitR; [done|].
        (* `int kept_red = 0; int cid = num_clauses;` *)
        iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (kred_p) "Hkred".
        iStep (wp_decl_int_field tu _ "cid"%pstring kernel_cls "num_clauses"%pstring) with "Hnc Hst"; [reflexivity|].
        iIntros (cid_p) "Hnc Hst Hcid".
        set (I_c3 := fun (rem3 : nat) =>
          (Exists (cid kept_red : Z) (garb_cur : list Z),
             [| cid = Z.of_nat rem3 /\ 0 <= cid <= NC /\
                0 <= kept_red <= NC - cid /\
                Z.of_nat (length garb_cur) = db0.(kdb_clause_cap) /\
                List.Forall int_bound garb_cur /\
                (forall j : Z, 0 <= j < NC ->
                   z_nth garb_cur j 1 = 0 -> z_nth db0.(l_cl_garb) j 1 = 0) /\
                (forall j : Z, 0 <= j < NC ->
                   z_nth db0.(l_cl_red) j 1 = 0 -> z_nth garb_cur j 1 = z_nth db0.(l_cl_garb) j 1) /\
                (forall j : Z, 0 <= j < NC ->
                   z_nth rem2 j 0 = -2 -> z_nth garb_cur j 1 = z_nth db0.(l_cl_garb) j 1) |] **
             cid_p  |-> primR Tint 1$m (Vint cid) **
             kred_p |-> primR Tint 1$m (Vint kept_red) **
             v_p    |-> primR Tint 1$m (Vint (N + 1)) **
             i_p    |-> primR Tint 1$m (Vint NC) **
             one_p  |-> primR Tint 1$m (Vint 1) **
             m2_p   |-> primR Tint 1$m (Vint (-2)) **
             m1_p   |-> primR Tint 1$m (Vint (-1)) **
             drop_p |-> primR Tbool qd$m (Vbool drop_b) **
             this |-> structR kernel_cls 1$m **
             coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) **
             watchR this 1 w0 ** occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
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
             db0.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) garb_cur **
             db0.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_glue) **
             db0.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_pos) **
             db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) rem2 **
             db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_db_lits) **
             (Forall (rp : ptr) (kd' : KernelData),
                [| kd'.(kd_core).(kc_max_var)         = N /\
                   kd'.(kd_core).(kc_unsat)           = c0.(kc_unsat) /\
                   kd'.(kd_core).(kc_level)           = c0.(kc_level) /\
                   kd'.(kd_core).(kc_trail_sz)        = c0.(kc_trail_sz) /\
                   kd'.(kd_core).(kc_propagated)      = c0.(kc_propagated) /\
                   kd'.(kd_core).(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                   (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core c0 l) /\
                   (forall v0 : Z, elim_of_core kd'.(kd_core) v0 = elim_of_core c0 v0) /\
                   (forall v0 : Z, vlevel_of_core kd'.(kd_core) v0 = vlevel_of_core c0 v0) /\
                   kd'.(kd_heur) = kd0.(kd_heur) /\
                   kd'.(kd_occ)  = kd0.(kd_occ) /\
                   kd'.(kd_ext)  = kd0.(kd_ext) /\
                   F_irred_of kd' = F_irred_of kd0 /\
                   kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
                   kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
           kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
                kernel_stateR this 1 F_orig kd' -*
                drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
                rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_c3 (Z.to_nat NC)
                  with "[Hcid Hkred Hv Hi Hone Hm2 Hm1 Hdrop Hst Hm Hcore_rest Hheur Hwatch Hocc Hext Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
        * (* Base of Loop 3 (`cid = 0`): enter Loop 4 (`cid = 0 .. NC - 1`)! *)
          unfold I_c3.
          iDestruct 1 as (cid3 kept_red3 garb3 [Hc3_eq [Hc3_bnd [Hkr3 [Hlg3 [Hibg3 [Hact3 [Hirr3 Hrm3]]]]]]])
            "(Hcid & Hkred & Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
          replace cid3 with 0 in * by lia.
          iStep (wp_cmp_local_const tu _ Bgt "cid"%pstring cid_p 1 0 0 false) with "Hcid";
            [reflexivity | exact int_bound_0 | exact int_bound_0 | reflexivity |].
          iIntros (ft_c3 Hft_c3) "Hcid". iSplitR; [done|].
          set (db3 :=
            {| kdb_num_clauses := NC;
               kdb_clause_cap  := db0.(kdb_clause_cap);
               kdb_num_lits    := db0.(kdb_num_lits);
               kdb_lits_cap    := db0.(kdb_lits_cap);
               p_cl_off  := db0.(p_cl_off);  l_cl_off  := db0.(l_cl_off);
               p_cl_len  := db0.(p_cl_len);  l_cl_len  := db0.(l_cl_len);
               p_cl_red  := db0.(p_cl_red);  l_cl_red  := db0.(l_cl_red);
               p_cl_garb := db0.(p_cl_garb); l_cl_garb := garb3;
               p_cl_glue := db0.(p_cl_glue); l_cl_glue := db0.(l_cl_glue);
               p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := db0.(l_cl_pos);
               p_remap   := db0.(p_remap);   l_remap   := rem2;
               p_db_lits := db0.(p_db_lits); l_db_lits := db0.(l_db_lits) |}).
          assert (Hdbwf3 : DbWF N (elim_of_core c0) db3).
          { pose proof (dbwf_active _ _ _ Hdbwf0) as Hact_db0.
            pose proof (dbwf_disjoint _ _ _ Hdbwf0) as Hdisj_db0.
            destruct Hdbwf0; constructor; simpl; auto.
            intros c1 c2 H1 H12 H2 Hg1 Hg2.
            assert (Hb1 : 0 <= c1 < NC) by lia.
            assert (Hb2 : 0 <= c2 < NC) by lia.
            exact (Hdisj_db0 c1 c2 H1 H12 H2
                     (Hact3 c1 Hb1 Hg1)
                     (Hact3 c2 Hb2 Hg2)). }
          assert (Hirr_db3 : active_irred_clauses db3 = active_irred_clauses db0).
          { unfold active_irred_clauses, active_irred_cids.
            assert (Hf3 :
              filter (clause_irred_b db3) (map Z.of_nat (seq 0 (Z.to_nat NC))) =
              filter (clause_irred_b db0) (map Z.of_nat (seq 0 (Z.to_nat NC)))).
            { apply filter_ext_in; intros j Hj.
              apply in_map_iff in Hj as [k [<- Hk]]; apply in_seq in Hk.
              unfold clause_irred_b, clause_active_b; simpl.
              destruct (Z.eqb_spec (z_nth (l_cl_red db0) (Z.of_nat k) 1) 0) as [Hr0 | _];
                [rewrite (Hirr3 (Z.of_nat k) ltac:(lia) Hr0); reflexivity |
                 rewrite !andb_false_r; reflexivity]. }
            rewrite Hf3. reflexivity. }
          (* `int new_cid = 0; int new_lits = 0; int two = 2; cid = 0;` *)
          iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (ncid_p) "Hncid".
          iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (nlits_p) "Hnlits".
          iApply wp_decl_int_const; [exact int_bound_2|]. iIntros (two_p) "Htwo".
          iStep (wp_stmt_set_local_const tu _ "cid"%pstring _ _ cid_p 0 0) with "Hcid";
            [exact cadical_tu_cpp17 | reflexivity | exact int_bound_0 |].
          iIntros "Hcid".
          set (I_c4 := fun (rem4 : nat) =>
            (Exists (cid new_cid new_lits : Z)
                    (off_c len_c red_c garb_c glue_c pos_c rem_c lits_c : list Z),
               [| cid = NC - Z.of_nat rem4 /\ 0 <= cid <= NC /\
                  CompactLoopInv N (elim_of_core c0) db3 cid new_cid new_lits
                    off_c len_c red_c garb_c glue_c pos_c rem_c lits_c |] **
               two_p   |-> primR Tint 1$m (Vint 2) **
               nlits_p |-> primR Tint 1$m (Vint new_lits) **
               ncid_p  |-> primR Tint 1$m (Vint new_cid) **
               cid_p   |-> primR Tint 1$m (Vint cid) **
               kred_p  |-> primR Tint 1$m (Vint kept_red3) **
               v_p     |-> primR Tint 1$m (Vint (N + 1)) **
               i_p     |-> primR Tint 1$m (Vint NC) **
               one_p   |-> primR Tint 1$m (Vint 1) **
               m2_p    |-> primR Tint 1$m (Vint (-2)) **
               m1_p    |-> primR Tint 1$m (Vint (-1)) **
               drop_p  |-> primR Tbool qd$m (Vbool drop_b) **
               this |-> structR kernel_cls 1$m **
               coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) **
               watchR this 1 w0 ** occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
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
               db0.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) off_c **
               db0.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) len_c **
               db0.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) red_c **
               db0.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) garb_c **
               db0.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) glue_c **
               db0.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) pos_c **
               db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) rem_c **
               db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_c **
               (Forall (rp : ptr) (kd' : KernelData),
                  [| kd'.(kd_core).(kc_max_var)         = N /\
                     kd'.(kd_core).(kc_unsat)           = c0.(kc_unsat) /\
                     kd'.(kd_core).(kc_level)           = c0.(kc_level) /\
                     kd'.(kd_core).(kc_trail_sz)        = c0.(kc_trail_sz) /\
                     kd'.(kd_core).(kc_propagated)      = c0.(kc_propagated) /\
                     kd'.(kd_core).(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                     (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core c0 l) /\
                     (forall v0 : Z, elim_of_core kd'.(kd_core) v0 = elim_of_core c0 v0) /\
                     (forall v0 : Z, vlevel_of_core kd'.(kd_core) v0 = vlevel_of_core c0 v0) /\
                     kd'.(kd_heur) = kd0.(kd_heur) /\
                     kd'.(kd_occ)  = kd0.(kd_occ) /\
                     kd'.(kd_ext)  = kd0.(kd_ext) /\
                     F_irred_of kd' = F_irred_of kd0 /\
                     kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
                     kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
           kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
                  kernel_stateR this 1 F_orig kd' -*
                  drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
                  rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_c4 (Z.to_nat NC)
                    with "[Htwo Hnlits Hncid Hcid Hkred Hv Hi Hone Hm2 Hm1 Hdrop Hst Hcore Hheur Hwatch Hocc Hext Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
          -- (* Base of Loop 4 (`cid = NC`): finalize `num_clauses = new_cid; num_lits = new_lits;`, run Loop 5 + `rebuild_watches()`! *)
             unfold I_c4.
             iDestruct 1 as (cid4 new_cid new_lits off4 len4 red4 garb4 glue4 pos4 rem4 lits4
                               [Hc4_eq [Hc4_bnd Hcli4]])
               "(Htwo & Hnlits & Hncid & Hcid & Hkred & Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
             replace cid4 with NC in * by lia.
             destruct (cli_bnds _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4) as [Hncid_b [_ Hnlits_b]];
               simpl in Hnlits_b.
             destruct (cli_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4)
               as (Hlo4 & Hll4 & Hlr4 & Hlg4 & Hlgl4 & Hlp4 & Hlrem4 & Hllits4);
               simpl in Hlo4, Hll4, Hlr4, Hlg4, Hlgl4, Hlp4, Hlrem4, Hllits4.
             destruct (cli_ibs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4)
               as (Hio4 & Hil4 & Hir4 & Hig4 & Higl4 & Hip4 & Hirem4 & Hilits4).
             iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                       cid_p this 1 1 1 NC NC false) with "Hcid Hnc Hst";
               [reflexivity | reflexivity |
                unfold int_bound, MAX_ARENA_CAP in *; lia |
                unfold int_bound, MAX_ARENA_CAP in *; lia |
                unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
             iIntros (ft_c4 Hft_c4) "(Hcid & Hnc & Hst)". iSplitR; [done|].
             iStep (wp_stmt_set_field_var tu _ kernel_cls "num_clauses"%pstring "new_cid"%pstring _ _
                       this ncid_p 1 1 NC new_cid) with "Hnc Hst Hncid";
               [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
             iIntros "Hnc Hst Hncid".
             iStep (wp_stmt_set_field_var tu _ kernel_cls "num_lits"%pstring "new_lits"%pstring _ _
                       this nlits_p 1 1 db0.(kdb_num_lits) new_lits) with "Hnl Hst Hnlits";
               [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
             iIntros "Hnl Hst Hnlits".
             iStep (wp_stmt_set_local_const tu _ "v"%pstring _ _ v_p (N + 1) 1) with "Hv";
               [exact cadical_tu_cpp17 | reflexivity | exact int_bound_1 |].
             iIntros "Hv".
             set (db4 :=
               {| kdb_num_clauses := new_cid;
                  kdb_clause_cap  := db0.(kdb_clause_cap);
                  kdb_num_lits    := new_lits;
                  kdb_lits_cap    := db0.(kdb_lits_cap);
                  p_cl_off  := db0.(p_cl_off);  l_cl_off  := off4;
                  p_cl_len  := db0.(p_cl_len);  l_cl_len  := len4;
                  p_cl_red  := db0.(p_cl_red);  l_cl_red  := red4;
                  p_cl_garb := db0.(p_cl_garb); l_cl_garb := garb4;
                  p_cl_glue := db0.(p_cl_glue); l_cl_glue := glue4;
                  p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := pos4;
                  p_remap   := db0.(p_remap);   l_remap   := rem4;
                  p_db_lits := db0.(p_db_lits); l_db_lits := lits4 |}).
             assert (Hdbwf4 : DbWF N (elim_of_core c0) db4).
             { constructor; simpl; try lia;
                 try exact Hlo4; try exact Hll4; try exact Hlr4; try exact Hlg4;
                 try exact Hlgl4; try exact Hlp4; try exact Hlrem4; try exact Hllits4;
                 try exact Hio4; try exact Hil4; try exact Hir4; try exact Hig4;
                 try exact Higl4; try exact Hip4; try exact Hirem4; try exact Hilits4.
               - intros nc Hnc _.
                 destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 nc Hnc)
                   as (_ & Ho & Hl & He & Hv & _).
                 exact (conj Ho (conj Hl (conj He Hv))).
               - intros nc1 nc2 H1 H12 H2 _ _.
                 exact (cli_prefix_disj _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 nc1 nc2 H1 H12 H2). }
             assert (Hirr_db4 : active_irred_clauses db4 = active_irred_clauses db0).
             { rewrite -Hirr_db3.
               unfold active_irred_clauses, active_irred_cids; cbn [kdb_num_clauses].
               rewrite -(cli_irred_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4).
               unfold clause_of_db; simpl.
               f_equal. apply filter_ext_in; intros nc Hnc.
               apply in_map_iff in Hnc as [k [<- Hk]]; apply in_seq in Hk.
               destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 (Z.of_nat k) ltac:(lia))
                 as [Hg_nc _].
               unfold clause_irred_b, clause_active_b; simpl.
               replace ((0 <=? Z.of_nat k) && (Z.of_nat k <? new_cid)) with true by lia.
               rewrite Hg_nc /=. reflexivity. }
             (* Loop 5 (`v = 1 .. N`): remap `var_reason[v]`! *)
             unfold coreR, int_arrR.
             iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
             set (I_v5 := fun (rem5 : nat) =>
               (Exists (v : Z) (vr_cur : list Z),
                  [| v = N + 1 - Z.of_nat rem5 /\ 1 <= v <= N + 1 /\
                     Z.of_nat (length vr_cur) = N + 1 /\
                     z_nth vr_cur 0 (-1) = -1 /\
                     (forall u : Z, 1 <= u < v ->
                        z_nth vr_cur u (-1) =
                          if 0 <=? vreason_of_core c0 u
                          then z_nth rem4 (vreason_of_core c0 u) (-1)
                          else vreason_of_core c0 u) /\
                     (forall u : Z, v <= u <= N ->
                        z_nth vr_cur u (-1) = vreason_of_core c0 u) |] **
                  v_p     |-> primR Tint 1$m (Vint v) **
                  two_p   |-> primR Tint 1$m (Vint 2) **
                  nlits_p |-> primR Tint 1$m (Vint new_lits) **
                  ncid_p  |-> primR Tint 1$m (Vint new_cid) **
                  cid_p   |-> primR Tint 1$m (Vint NC) **
                  kred_p  |-> primR Tint 1$m (Vint kept_red3) **
                  i_p     |-> primR Tint 1$m (Vint NC) **
                  one_p   |-> primR Tint 1$m (Vint 1) **
                  m2_p    |-> primR Tint 1$m (Vint (-2)) **
                  m1_p    |-> primR Tint 1$m (Vint (-1)) **
                  drop_p  |-> primR Tbool qd$m (Vbool drop_b) **
                  this |-> structR kernel_cls 1$m **
                  this ,, _field (Field kernel_cls (field_name.Id "max_var"))         |-> primR Tint 1$m (Vint N) **
                  this ,, _field (Field kernel_cls (field_name.Id "unsat"))           |-> primR Tbool 1$m (Vbool c0.(kc_unsat)) **
                  this ,, _field (Field kernel_cls (field_name.Id "level"))           |-> primR Tint 1$m (Vint c0.(kc_level)) **
                  this ,, _field (Field kernel_cls (field_name.Id "trail_sz"))        |-> primR Tint 1$m (Vint c0.(kc_trail_sz)) **
                  this ,, _field (Field kernel_cls (field_name.Id "propagated"))      |-> primR Tint 1$m (Vint c0.(kc_propagated)) **
                  this ,, _field (Field kernel_cls (field_name.Id "eliminated_vars")) |-> primR Tint 1$m (Vint c0.(kc_eliminated_vars)) **
                  this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))        |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vals)) **
                  this ,, _field (Field kernel_cls (field_name.Id "var_level"))       |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vlevel)) **
                  this ,, _field (Field kernel_cls (field_name.Id "var_trail"))       |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vtrail)) **
                  this ,, _field (Field kernel_cls (field_name.Id "var_reason"))      |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vreason)) **
                  this ,, _field (Field kernel_cls (field_name.Id "var_phase"))       |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vphase)) **
                  this ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"))    |-> primR (Tptr Tint) 1$m (Vptr c0.(p_velim)) **
                  this ,, _field (Field kernel_cls (field_name.Id "trail_buf"))       |-> primR (Tptr Tint) 1$m (Vptr c0.(p_trail)) **
                  this ,, _field (Field kernel_cls (field_name.Id "control_buf"))     |-> primR (Tptr Tint) 1$m (Vptr c0.(p_control)) **
                  c0.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_vals) **
                  c0.(p_vlevel)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_vlevel) **
                  c0.(p_vtrail)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_vtrail) **
                  c0.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) vr_cur **
                  c0.(p_vphase)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_vphase) **
                  c0.(p_velim)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_velim) **
                  c0.(p_trail)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_trail) **
                  c0.(p_control) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c0.(l_control) **
                  dbR this 1 db4 **
                  heurR this 1 kd0.(kd_heur) **
                  watchR this 1 w0 ** occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
                  (Forall (rp : ptr) (kd' : KernelData),
                     [| kd'.(kd_core).(kc_max_var)         = N /\
                        kd'.(kd_core).(kc_unsat)           = c0.(kc_unsat) /\
                        kd'.(kd_core).(kc_level)           = c0.(kc_level) /\
                        kd'.(kd_core).(kc_trail_sz)        = c0.(kc_trail_sz) /\
                        kd'.(kd_core).(kc_propagated)      = c0.(kc_propagated) /\
                        kd'.(kd_core).(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                        (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core c0 l) /\
                        (forall v0 : Z, elim_of_core kd'.(kd_core) v0 = elim_of_core c0 v0) /\
                        (forall v0 : Z, vlevel_of_core kd'.(kd_core) v0 = vlevel_of_core c0 v0) /\
                        kd'.(kd_heur) = kd0.(kd_heur) /\
                        kd'.(kd_occ)  = kd0.(kd_occ) /\
                        kd'.(kd_ext)  = kd0.(kd_ext) /\
                        F_irred_of kd' = F_irred_of kd0 /\
                        kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
                        kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
           kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
                     kernel_stateR this 1 F_orig kd' -*
                     drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
                     rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
             iApply (wp_block_while_fuel tu _ _ _ _ _ I_v5 (Z.to_nat N)
                       with "[Hv Htwo Hnlits Hncid Hcid Hkred Hi Hone Hm2 Hm1 Hdrop Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hheur Hwatch Hocc Hext HQ]").
             ++ (* Base of Loop 5 (`v = N + 1`): call `rebuild_watches()` and finish! *)
                unfold I_v5.
                iDestruct 1 as (v5 vr5 [Hv5_eq [Hv5_bnd [Hlvr5 [Hvr5_0 [Hvr5_map _]]]]])
                  "(Hv & Htwo & Hnlits & Hncid & Hcid & Hkred & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl & Hdb & Hheur & Hwatch & Hocc & Hext & HQ)".
                replace v5 with (N + 1) in * by lia.
                iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                          v_p this 1 1 1 (N + 1) N false) with "Hv Hm Hst";
                  [reflexivity | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                iIntros (ft_v5 Hft_v5) "(Hv & Hm & Hst)". iSplitR; [done|].
                iStep (wp_expr_mcall0 _ fn_rebuild_watches m_rebuild_watches [] _ this 1
                          (this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint 1$m (Vint N) **
                           dbR this 1 db4 ** watchR this 1 w0)
                          (Exists (pos5 : list Z) (w5 : WatchData),
                             [| Z.of_nat (length pos5) = db0.(kdb_clause_cap) /\
                                List.Forall int_bound pos5 /\
                                WatchWF N new_cid w5 |] **
                             this |-> structR kernel_cls 1$m **
                             this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint 1$m (Vint N) **
                             dbR this 1
                               {| kdb_num_clauses := new_cid;
                                  kdb_clause_cap  := db0.(kdb_clause_cap);
                                  kdb_num_lits    := new_lits;
                                  kdb_lits_cap    := db0.(kdb_lits_cap);
                                  p_cl_off  := db0.(p_cl_off);  l_cl_off  := off4;
                                  p_cl_len  := db0.(p_cl_len);  l_cl_len  := len4;
                                  p_cl_red  := db0.(p_cl_red);  l_cl_red  := red4;
                                  p_cl_garb := db0.(p_cl_garb); l_cl_garb := garb4;
                                  p_cl_glue := db0.(p_cl_glue); l_cl_glue := glue4;
                                  p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := pos5;
                                  p_remap   := db0.(p_remap);   l_remap   := rem4;
                                  p_db_lits := db0.(p_db_lits); l_db_lits := lits4 |} **
                             watchR this 1 w5))
                  with "Hst Hm Hdb Hwatch";
                  [reflexivity | exact m_rebuild_watches_in_tu | reflexivity | done | |].
                ** intros Qm. iIntros "(Hst & (Hm & Hdb & Hwatch) & HQm)".
                   iApply (wp_m_rebuild_watches this 1 1 N (elim_of_core c0) db4 w0
                             with "[$Hst $Hm $Hdb $Hwatch HQm]");
                     [exact HN | exact Hdbwf4 | exact (WatchWF_to_RawWF N NC w0 Hwwf0) |].
                   iIntros (rp pos5 w5 Hpost_rw) "Hst Hm Hdb Hwatch Hrp".
                   iApply ("HQm" with "[Hst Hm Hdb Hwatch] Hrp");
                     [iExists pos5, w5; iFrame; iPureIntro; exact Hpost_rw].
                ** iIntros "(%pos5 & %w5 & [%Hlp5 [%Hibp5 %Hwwf5]] & Hst & Hm & Hdb & Hwatch)".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim two_p 2); [done|]. iFrame "Htwo".
                   iApply (Kdel_int_elim nlits_p new_lits); [done|]. iFrame "Hnlits".
                   iApply (Kdel_int_elim ncid_p new_cid); [done|]. iFrame "Hncid".
                   iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
                   iApply (Kdel_int_elim kred_p kept_red3); [done|]. iFrame "Hkred".
                   iApply (Kdel_int_elim v_p (N + 1)); [done|]. iFrame "Hv".
                   iApply (Kdel_int_elim i_p NC); [done|]. iFrame "Hi".
                   iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
                   iApply (Kdel_int_elim m2_p (-2)); [done|]. iFrame "Hm2".
                   iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
                   iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                   set (c5 :=
                     {| kc_max_var         := N;
                        kc_unsat           := c0.(kc_unsat);
                        kc_level           := c0.(kc_level);
                        kc_trail_sz        := c0.(kc_trail_sz);
                        kc_propagated      := c0.(kc_propagated);
                        kc_eliminated_vars := c0.(kc_eliminated_vars);
                        p_vals    := c0.(p_vals);    l_vals    := c0.(l_vals);
                        p_vlevel  := c0.(p_vlevel);  l_vlevel  := c0.(l_vlevel);
                        p_vtrail  := c0.(p_vtrail);  l_vtrail  := c0.(l_vtrail);
                        p_vreason := c0.(p_vreason); l_vreason := vr5;
                        p_vphase  := c0.(p_vphase);  l_vphase  := c0.(l_vphase);
                        p_velim   := c0.(p_velim);   l_velim   := c0.(l_velim);
                        p_trail   := c0.(p_trail);   l_trail   := c0.(l_trail);
                        p_control := c0.(p_control); l_control := c0.(l_control) |}).
                   set (db5 :=
                     {| kdb_num_clauses := new_cid;
                        kdb_clause_cap  := db0.(kdb_clause_cap);
                        kdb_num_lits    := new_lits;
                        kdb_lits_cap    := db0.(kdb_lits_cap);
                        p_cl_off  := db0.(p_cl_off);  l_cl_off  := off4;
                        p_cl_len  := db0.(p_cl_len);  l_cl_len  := len4;
                        p_cl_red  := db0.(p_cl_red);  l_cl_red  := red4;
                        p_cl_garb := db0.(p_cl_garb); l_cl_garb := garb4;
                        p_cl_glue := db0.(p_cl_glue); l_cl_glue := glue4;
                        p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := pos5;
                        p_remap   := db0.(p_remap);   l_remap   := rem4;
                        p_db_lits := db0.(p_db_lits); l_db_lits := lits4 |}).
                   set (kd5 :=
                     {| kd_core  := c5;
                        kd_heur  := kd0.(kd_heur);
                        kd_db    := db5;
                        kd_watch := w5;
                        kd_occ   := kd0.(kd_occ);
                        kd_ext   := kd0.(kd_ext) |}).
                   assert (Hcwf5 : CoreWF new_cid c5).
                   { pose proof (cwf_ib_vreason _ _ Hcwf0) as Hibr0.
                     pose proof (cwf_unassigned_reason _ _ Hcwf0) as Hur_c0.
                     destruct Hcwf0; constructor; simpl; auto.
                     - apply List.Forall_forall; intros r Hr.
                       apply In_iff_lookup in Hr as [idx Hidx].
                       assert (Hlt_idx : (idx < length vr5)%nat)
                         by (apply lookup_lt_Some in Hidx; exact Hidx).
                       destruct idx as [|idx'].
                       + pose proof Hvr5_0 as Hz0; unfold z_nth in Hz0; rewrite Hidx /= in Hz0.
                         left; exact Hz0.
                       + set (u := Z.of_nat (S idx')).
                         assert (Hu : 1 <= u <= N) by (unfold u; lia).
                         pose proof (Hvr5_map u ltac:(lia)) as Hmu.
                         unfold z_nth in Hmu at 1.
                         replace (Z.to_nat u) with (S idx') in Hmu by (unfold u; lia).
                         rewrite Hidx /= in Hmu. rewrite Hmu.
                         destruct (Z.leb_spec 0 (vreason_of_core c0 u)) as [Hr_ge0 | Hr_neg].
                         * assert (Hr_lt : vreason_of_core c0 u < NC).
                           { pose proof (Forall_z_nth _ (l_vreason c0) u (-1) Hibr0 ltac:(lia)) as Hor.
                             change (z_nth (l_vreason c0) u (-1)) with (vreason_of_core c0 u) in Hor.
                             destruct Hor as [Hbad | [_ Hlt_nc]]; [lia | exact Hlt_nc]. }
                           pose proof (cli_remap _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 (vreason_of_core c0 u) (conj Hr_ge0 Hr_lt)) as Hrm_u.
                           destruct (Z.eqb (z_nth (l_cl_garb db3) (vreason_of_core c0 u) 1) 0);
                             [right; exact (proj1 Hrm_u) | left; exact Hrm_u].
                         * pose proof (Forall_z_nth _ (l_vreason c0) u (-1) Hibr0 ltac:(lia)) as Hor.
                           change (z_nth (l_vreason c0) u (-1)) with (vreason_of_core c0 u) in Hor.
                           destruct Hor as [Hm1 | [Hbad _]]; [left; exact Hm1 | lia].
                     - intros u Hu Hcond.
                       unfold vreason_of_core; simpl.
                       rewrite (Hvr5_map u ltac:(lia)).
                       pose proof (Hur_c0 u Hu Hcond) as Hur0.
                       rewrite Hur0. reflexivity. }
                   assert (Hdbwf5 : DbWF N (elim_of_core c5) db5).
                   { change (elim_of_core c5) with (elim_of_core c0).
                     destruct Hdbwf4; constructor; simpl; auto. }
                   assert (HF_eq : F_irred_of kd5 = F_irred_of kd0).
                   { unfold F_irred_of; simpl. f_equal.
                     change (active_irred_clauses db5) with (active_irred_clauses db4).
                     exact Hirr_db4. }
                   assert (Hsem5 : KernelSemInv F_orig kd5).
                   { constructor.
                     - intros Huns5; simpl in Huns5.
                       exact (ksi_unsat F_orig kd0 Hsem0 Huns5).
                     - intros Hnu5; simpl in Hnu5.
                       destruct (ksi_active F_orig kd0 Hsem0 Hnu5) as [Hpre0 [Hent0 Hrinv0]].
                       rewrite HF_eq. split; [exact Hpre0|]. split.
                       + intros nc Hnc _.
                         destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 nc Hnc)
                           as (_ & _ & _ & _ & _ & [j0 [Hj0 [Hg0_j0 Hcl_j0]]]).
                         change (clause_of_db (kd_db kd5) nc)
                           with (z_slice lits4 (z_nth off4 nc 0) (z_nth len4 nc 0)).
                         rewrite Hcl_j0.
                         exact (Hent0 j0 Hj0 (Hact3 j0 Hj0 Hg0_j0)).
                       + unfold ReasonInv in Hrinv0 |- *; simpl.
                         intros idx Hidx Hd_pos.
                         pose proof (Hrinv0 idx Hidx Hd_pos) as Hr_idx.
                         fold c0 db0 in Hr_idx.
                         set (lit := z_nth c0.(l_trail) idx 0) in *.
                         set (u := SatModel.lit_var lit) in *.
                         destruct (cwf_trail_entries _ _ Hcwf0 idx Hidx)
                           as [li [Hli [Hvli _]]].
                         assert (Hlit_li : lit = li) by (apply z_nth_lookup; [lia | exact Hli]).
                         subst li.
                         pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hu_bnd; fold u in Hu_bnd.
                         assert (Hvr_c5_u : vreason_of_core c5 u =
                           if 0 <=? vreason_of_core c0 u
                           then z_nth rem4 (vreason_of_core c0 u) (-1)
                           else vreason_of_core c0 u)
                           by (unfold vreason_of_core at 1; simpl; exact (Hvr5_map u ltac:(lia))).
                         rewrite !Hvr_c5_u.
                         destruct (Z.leb_spec 0 (vreason_of_core c0 u)) as [Hr_ge0 | Hr_neg].
                         * destruct Hr_idx as [Hr_bnd [Hg_r [Hin_r Hoth_r]]].
                           pose proof (Hrmark2 u ltac:(lia) Hr_ge0) as Hmk2.
                           pose proof (Hrm3 _ Hr_bnd Hmk2) as Hg3_eq.
                           rewrite Hg_r in Hg3_eq.
                           pose proof (cli_remap _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 _ Hr_bnd) as Hrm4.
                           change (z_nth (l_cl_garb db3) (vreason_of_core c0 u) 1) with (z_nth garb3 (vreason_of_core c0 u) 1) in Hrm4.
                           rewrite Hg3_eq Z.eqb_refl in Hrm4.
                           destruct Hrm4 as [Hmap_bnd Hmap_cl].
                           replace (0 <=? z_nth rem4 (vreason_of_core c0 u) (-1)) with true by lia.
                           destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 _ Hmap_bnd)
                             as [Hg4_m _].
                           refine (conj Hmap_bnd (conj Hg4_m _)).
                           change (clause_of_db db5 (z_nth rem4 (vreason_of_core c0 u) (-1)))
                             with (z_slice lits4 (z_nth off4 (z_nth rem4 (vreason_of_core c0 u) (-1)) 0)
                                                 (z_nth len4 (z_nth rem4 (vreason_of_core c0 u) (-1)) 0)).
                           rewrite Hmap_cl. exact (conj Hin_r Hoth_r).
                         * replace (0 <=? vreason_of_core c0 u) with false by lia.
                           rewrite HF_eq. exact Hr_idx. }
                   assert (Hinv5 : KernelInv F_orig kd5).
                   { constructor; simpl;
                       [exact Hcwf5 | exact Hhwf0 | exact Hdbwf5 | exact Hwwf5 | exact Howf0 | exact Hewf0 | exact Hsem5]. }
                   assert (Hact_out :
                     forall nc : Z, 0 <= nc < kd5.(kd_db).(kdb_num_clauses) ->
                       z_nth kd5.(kd_db).(l_cl_garb) nc 1 = 0 /\
                       exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                         z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                         clause_of_db kd5.(kd_db) nc = clause_of_db kd0.(kd_db) j0).
                   { intros nc Hnc; simpl in Hnc |- *.
                     destruct (cli_prefix_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli4 nc Hnc)
                       as (Hg4_nc & _ & _ & _ & _ & [j0 [Hj0 [Hg3_j0 Hcl_j0]]]).
                     split; [exact Hg4_nc|].
                     exists j0; split; [exact Hj0|].
                     split; [exact (Hact3 j0 Hj0 Hg3_j0) | exact Hcl_j0]. }
                   iApply ("HQ" $! rp kd5 with "[%] [Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hdb Hheur Hwatch Hocc Hext] Hdrop Hrp").
                   --- refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                         (conj eq_refl (conj (fun _ => eq_refl) (conj (fun _ => eq_refl)
                         (conj (fun _ => eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
                         (conj HF_eq (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Hact_out))))))))))))))))).
                   --- unfold kernel_stateR, kernel_rawR, coreR, int_arrR; simpl.
                       iFrame. iPureIntro. exact Hinv5.
             ++ (* Step of Loop 5 (`1 <= v <= N`): *)
                intros rem5'. clear Hv_eq Hv_bnd v. unfold I_v5.
                iDestruct 1 as (v vr_cur [Hv_eq [Hv_bnd [Hlvr [Hvr0 [Hvr_done Hvr_rem]]]]])
                  "(Hv & Htwo & Hnlits & Hncid & Hcid & Hkred & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl & Hdb & Hheur & Hwatch & Hocc & Hext & HQ)".
                assert (Hv_le : 1 <= v <= N) by lia.
                iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                          v_p this 1 1 1 v N true) with "Hv Hm Hst";
                  [reflexivity | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                iIntros (ft_v5 Hft_v5) "(Hv & Hm & Hst)". iExists true. iSplitR; [done|].
                set (rcid := vreason_of_core c0 v).
                assert (Hlk_vr : vr_cur !! Z.to_nat v = Some rcid).
                { unfold rcid; rewrite -(Hvr_rem v ltac:(lia)). apply lookup_lt_z_nth; lia. }
                pose proof (Forall_z_nth _ c0.(l_vreason) v (-1) (cwf_ib_vreason _ _ Hcwf0)
                              ltac:(pose proof (cwf_len_vreason _ _ Hcwf0); lia)) as Hrcid_or.
                change (z_nth (l_vreason c0) v (-1)) with rcid in Hrcid_or.
                assert (Hib_rcid : int_bound rcid)
                  by (destruct Hrcid_or as [-> | [? ?]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                iStep (wp_decl_int_arr tu _ "rcid"%pstring kernel_cls "var_reason"%pstring "v"%pstring false)
                  with "Hpr Hvreason Hv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_vr |].
                iIntros (rcid_p) "Hpr Hvreason Hv Hst Hrcid".
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (rcid >= 0))
                          (rcid_p |-> primR Tint 1$m (Vint rcid))) with "Hrcid";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_rcid | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hrc_ge) "Hrcid".
                ** apply bool_decide_eq_true_1 in Hrc_ge.
                   assert (Hrc_lt : 0 <= rcid < NC)
                     by (destruct Hrcid_or as [Hbad | Hb]; [lia | exact Hb]).
                   set (mapped := z_nth rem4 rcid (-1)).
                   assert (Hlk_rem : rem4 !! Z.to_nat rcid = Some mapped) by (apply lookup_lt_z_nth; lia).
                   unfold dbR, int_arrR.
                   iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                   iStep (wp_decl_int_arr tu _ "mapped"%pstring kernel_cls "remap_buf"%pstring "rcid"%pstring false)
                     with "Hprem Hlrem Hrcid Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_rem |].
                   iIntros (map_p) "Hprem Hlrem Hrcid Hst Hmap".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_reason"%pstring "v"%pstring "mapped"%pstring)
                     with "Hpr Hvreason Hst Hv Hmap";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_vr |].
                   iIntros "Hpr Hvreason Hst Hv Hmap".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim map_p mapped); [done|]. iFrame "Hmap".
                   iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hv". iApply wp_block_nil.
                   iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_v5, dbR, int_arrR. iExists (v + 1), (<[Z.to_nat v := mapped]> vr_cur).
                   iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvr |
                     split; [rewrite z_nth_insert_ne; [exact Hvr0 | lia..] | split]]]].
                   --- intros u Hu. destruct (Z.eq_dec u v) as [-> | Hne].
                       +++ rewrite z_nth_insert_eq; [|lia].
                           fold rcid; replace (0 <=? rcid) with true by lia. reflexivity.
                       +++ rewrite z_nth_insert_ne; [exact (Hvr_done u ltac:(lia)) | lia..].
                   --- intros u Hu. rewrite z_nth_insert_ne; [exact (Hvr_rem u ltac:(lia)) | lia..].
                ** apply bool_decide_eq_false_1 in Hrc_ge.
                   iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hv". iApply wp_block_nil.
                   iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_v5. iExists (v + 1), vr_cur. iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [exact Hlvr | split; [exact Hvr0 | split]]]].
                   --- intros u Hu. destruct (Z.eq_dec u v) as [-> | Hne].
                       +++ fold rcid; replace (0 <=? rcid) with false by lia. exact (Hvr_rem v ltac:(lia)).
                       +++ exact (Hvr_done u ltac:(lia)).
                   --- intros u Hu. exact (Hvr_rem u ltac:(lia)).
             ++ (* Establish `I_v5`: *)
                unfold I_v5, dbR, int_arrR. iExists 1, c0.(l_vreason). iFrame. iPureIntro.
                split; [lia | split; [lia | split; [exact (cwf_len_vreason _ _ Hcwf0) |
                  split; [exact (cwf_vreason_0 _ _ Hcwf0) |
                  split; [intros u Hu; lia | intros; reflexivity]]]]].
          -- (* Step of Loop 4 (`0 <= cid < NC`): *)
             intros rem4'. unfold I_c4.
             iDestruct 1 as (cid new_cid new_lits off_c len_c red_c garb_c glue_c pos_c rem_c lits_c
                               [Hc4_eq [Hc4_bnd Hcli]])
               "(Htwo & Hnlits & Hncid & Hcid & Hkred & Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
             assert (Hcid_lt : 0 <= cid < NC) by lia.
             destruct (cli_bnds _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli) as [Hncid_b [_ Hnlits_b]].
             destruct (cli_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli)
               as (Hlo_c & Hll_c & Hlr_c & Hlg_c & Hlgl_c & Hlp_c & Hlrem_c & Hllits_c).
             simpl in Hncid_b, Hnlits_b, Hlo_c, Hll_c, Hlr_c, Hlg_c, Hlgl_c, Hlp_c, Hlrem_c, Hllits_c.
             destruct (cli_ibs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli)
               as (Hio_c & Hil_c & Hir_c & Hig_c & Higl_c & Hip_c & Hirem_c & Hilits_c).
             destruct (cli_suffix_meta _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli cid (conj (Z.le_refl _) (proj2 Hcid_lt)))
               as (Hm_off & Hm_len & Hm_red & Hm_garb & Hm_glue).
             iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                       cid_p this 1 1 1 cid NC true) with "Hcid Hnc Hst";
               [reflexivity | reflexivity |
                unfold int_bound, MAX_ARENA_CAP in *; lia |
                unfold int_bound, MAX_ARENA_CAP in *; lia |
                unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
             iIntros (ft_c4 Hft_c4) "(Hcid & Hnc & Hst)". iExists true. iSplitR; [done|].
             set (garb := z_nth db3.(l_cl_garb) cid 1).
             set (len  := z_nth db3.(l_cl_len)  cid 0).
             assert (Hlk_garb : garb_c !! Z.to_nat cid = Some garb)
               by (unfold garb; rewrite -Hm_garb; apply lookup_lt_z_nth; lia).
             assert (Hlk_len  : len_c  !! Z.to_nat cid = Some len)
               by (unfold len; rewrite -Hm_len; apply lookup_lt_z_nth; lia).
             assert (Hib_garb : int_bound garb)
               by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf3) | pose proof (dbwf_len_garb _ _ _ Hdbwf3) as Hlg3_tmp; simpl in Hlg3_tmp |- *; lia]).
             assert (Hib_len  : int_bound len)
               by (unfold len; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf3) | pose proof (dbwf_len_len _ _ _ Hdbwf3) as Hll3_tmp; simpl in Hll3_tmp |- *; lia]).
             assert (Hlk_rem_c : rem_c !! Z.to_nat cid = Some (z_nth rem_c cid (-1)))
               by (apply lookup_lt_z_nth; lia).
             iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
               with "Hpgarb Hlgarb Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
             iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
             iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
               with "Hplen Hllen Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
             iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
             iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (garb = 0))
                       (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hg_cond) "Hgarb".
             ++ (* Active clause `garb = 0`: *)
                apply bool_decide_eq_true_1 in Hg_cond.
                set (old_off := z_nth db3.(l_cl_off)  cid 0).
                destruct (dbwf_active _ _ _ Hdbwf3 cid Hcid_lt Hg_cond)
                  as [Hoff_ge [Hlen_b [Hoff_end _]]];
                  fold old_off in Hoff_ge, Hoff_end;
                  fold len in Hlen_b, Hoff_end;
                  simpl in Hoff_ge, Hlen_b, Hoff_end.
                destruct (cli_suffix_lits _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcli cid (conj (Z.le_refl _) (proj2 Hcid_lt)) Hg_cond)
                  as [Hnl_le_old Hsl_old];
                  fold old_off in Hnl_le_old, Hsl_old;
                  fold len in Hsl_old.
                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (len >= 2))
                          (len_p |-> primR Tint 1$m (Vint len))) with "Hlen";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_len | exact int_bound_2 | reflexivity] |].
                iSplit; iIntros (Hl_ge2) "Hlen"; [|apply bool_decide_eq_false_1 in Hl_ge2; lia].
                set (red     := z_nth db3.(l_cl_red)  cid 1).
                set (glue    := z_nth db3.(l_cl_glue) cid 0).
                assert (Hlk_off  : off_c  !! Z.to_nat cid = Some old_off)
                  by (unfold old_off; rewrite -Hm_off; apply lookup_lt_z_nth; lia).
                assert (Hlk_red  : red_c  !! Z.to_nat cid = Some red)
                  by (unfold red; rewrite -Hm_red; apply lookup_lt_z_nth; lia).
                assert (Hlk_glue : glue_c !! Z.to_nat cid = Some glue)
                  by (unfold glue; rewrite -Hm_glue; apply lookup_lt_z_nth; lia).
                iStep (wp_decl_int_arr tu _ "old_off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
                  with "Hpoff Hloff Hcid Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
                iIntros (ooff_p) "Hpoff Hloff Hcid Hst Hooff".
                iStep (wp_decl_int_arr tu _ "red"%pstring kernel_cls "cl_red"%pstring "cid"%pstring false)
                  with "Hpred Hlred Hcid Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_red |].
                iIntros (red_p) "Hpred Hlred Hcid Hst Hred".
                iStep (wp_decl_int_arr tu _ "glue"%pstring kernel_cls "cl_glue"%pstring "cid"%pstring false)
                  with "Hpglue Hlglue Hcid Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_glue |].
                iIntros (glue_p) "Hpglue Hlglue Hcid Hst Hglue".
                iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (k_p) "Hk".
                (* Copy loop `k = 0 .. len - 1` from `old_off + k` to `new_lits + k` (`new_lits <= old_off`!): *)
                set (I_k4 := fun (krem : nat) =>
                  (Exists (k : Z) (lits_k : list Z),
                     [| k = len - Z.of_nat krem /\ 0 <= k <= len /\
                        Z.of_nat (length lits_k) = db0.(kdb_lits_cap) /\
                        List.Forall int_bound lits_k /\
                        z_slice lits_k new_lits k = z_slice db3.(l_db_lits) old_off k /\
                        (forall idx : Z, 0 <= idx < db0.(kdb_lits_cap) ->
                           (idx < new_lits \/ new_lits + k <= idx) ->
                           lits_k !! Z.to_nat idx = lits_c !! Z.to_nat idx) |] **
                     k_p     |-> primR Tint 1$m (Vint k) **
                     glue_p  |-> primR Tint 1$m (Vint glue) **
                     red_p   |-> primR Tint 1$m (Vint red) **
                     ooff_p  |-> primR Tint 1$m (Vint old_off) **
                     len_p   |-> primR Tint 1$m (Vint len) **
                     garb_p  |-> primR Tint 1$m (Vint garb) **
                     two_p   |-> primR Tint 1$m (Vint 2) **
                     nlits_p |-> primR Tint 1$m (Vint new_lits) **
                     ncid_p  |-> primR Tint 1$m (Vint new_cid) **
                     cid_p   |-> primR Tint 1$m (Vint cid) **
                     kred_p  |-> primR Tint 1$m (Vint kept_red3) **
                     v_p     |-> primR Tint 1$m (Vint (N + 1)) **
                     i_p     |-> primR Tint 1$m (Vint NC) **
                     one_p   |-> primR Tint 1$m (Vint 1) **
                     m2_p    |-> primR Tint 1$m (Vint (-2)) **
                     m1_p    |-> primR Tint 1$m (Vint (-1)) **
                     drop_p  |-> primR Tbool qd$m (Vbool drop_b) **
                     this |-> structR kernel_cls 1$m **
                     coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) **
                     watchR this 1 w0 ** occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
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
                     db0.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) off_c **
                     db0.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) len_c **
                     db0.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) red_c **
                     db0.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) garb_c **
                     db0.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) glue_c **
                     db0.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) pos_c **
                     db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) rem_c **
                     db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_k **
                     (Forall (rp : ptr) (kd' : KernelData),
                        [| kd'.(kd_core).(kc_max_var)         = N /\
                           kd'.(kd_core).(kc_unsat)           = c0.(kc_unsat) /\
                           kd'.(kd_core).(kc_level)           = c0.(kc_level) /\
                           kd'.(kd_core).(kc_trail_sz)        = c0.(kc_trail_sz) /\
                           kd'.(kd_core).(kc_propagated)      = c0.(kc_propagated) /\
                           kd'.(kd_core).(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                           (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core c0 l) /\
                           (forall v0 : Z, elim_of_core kd'.(kd_core) v0 = elim_of_core c0 v0) /\
                           (forall v0 : Z, vlevel_of_core kd'.(kd_core) v0 = vlevel_of_core c0 v0) /\
                           kd'.(kd_heur) = kd0.(kd_heur) /\
                           kd'.(kd_occ)  = kd0.(kd_occ) /\
                           kd'.(kd_ext)  = kd0.(kd_ext) /\
                           F_irred_of kd' = F_irred_of kd0 /\
                           kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
                           kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
           kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
           kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) /\
           (forall nc : Z, 0 <= nc < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) nc 1 = 0 /\
              exists j0 : Z, 0 <= j0 < kd0.(kd_db).(kdb_num_clauses) /\
                z_nth kd0.(kd_db).(l_cl_garb) j0 1 = 0 /\
                clause_of_db kd'.(kd_db) nc = clause_of_db kd0.(kd_db) j0) |] -*
                        kernel_stateR this 1 F_orig kd' -*
                        drop_p |-> primR Tbool qd$m (Vbool drop_b) -*
                        rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
                iApply (wp_block_while_fuel tu _ _ _ _ _ I_k4 (Z.to_nat len)
                          with "[Hk Hglue Hred Hooff Hlen Hgarb Htwo Hnlits Hncid Hcid Hkred Hv Hi Hone Hm2 Hm1 Hdrop Hst Hcore Hheur Hwatch Hocc Hext Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
                ** (* Base of copy loop (`k = len`): write compacted metadata at `new_cid`! *)
                   unfold I_k4.
                   iDestruct 1 as (k lits_fin [Hk_eq [Hk_bnd [Hll_f [Hibl_f [Hsl_f Hfr_f]]]]])
                     "(Hk & Hglue & Hred & Hooff & Hlen & Hgarb & Htwo & Hnlits & Hncid & Hcid & Hkred & Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
                   replace k with len in * by lia.
                   iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
                     with "Hk Hlen";
                     [reflexivity | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                   iIntros (ft_k4 Hft_k4) "[Hk Hlen]". iSplitR; [done|].
                   assert (Hlk_no  : off_c  !! Z.to_nat new_cid = Some (z_nth off_c  new_cid 0)) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_nl  : len_c  !! Z.to_nat new_cid = Some (z_nth len_c  new_cid 0)) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_nr  : red_c  !! Z.to_nat new_cid = Some (z_nth red_c  new_cid 1)) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_ng  : garb_c !! Z.to_nat new_cid = Some (z_nth garb_c new_cid 1)) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_ngl : glue_c !! Z.to_nat new_cid = Some (z_nth glue_c new_cid 0)) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_np  : pos_c  !! Z.to_nat new_cid = Some (z_nth pos_c  new_cid 2)) by (apply lookup_lt_z_nth; lia).
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_off"%pstring "new_cid"%pstring "new_lits"%pstring)
                     with "Hpoff Hloff Hst Hncid Hnlits";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_no |].
                   iIntros "Hpoff Hloff Hst Hncid Hnlits".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_len"%pstring "new_cid"%pstring "len"%pstring)
                     with "Hplen Hllen Hst Hncid Hlen";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nl |].
                   iIntros "Hplen Hllen Hst Hncid Hlen".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_red"%pstring "new_cid"%pstring "red"%pstring)
                     with "Hpred Hlred Hst Hncid Hred";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nr |].
                   iIntros "Hpred Hlred Hst Hncid Hred".
                   iStep (wp_stmt_set_arr_const tu _ kernel_cls "cl_garb"%pstring "new_cid"%pstring _ _
                             this db0.(p_cl_garb) ncid_p 1 1 1 garb_c new_cid (z_nth garb_c new_cid 1) 0)
                     with "Hpgarb Hlgarb Hst Hncid";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | lia | exact int_bound_0 | exact Hlk_ng |].
                   iIntros "Hpgarb Hlgarb Hst Hncid".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_glue"%pstring "new_cid"%pstring "glue"%pstring)
                     with "Hpglue Hlglue Hst Hncid Hglue";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ngl |].
                   iIntros "Hpglue Hlglue Hst Hncid Hglue".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_pos"%pstring "new_cid"%pstring "two"%pstring)
                     with "Hppos Hlpos Hst Hncid Htwo";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_np |].
                   iIntros "Hppos Hlpos Hst Hncid Htwo".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "remap_buf"%pstring "cid"%pstring "new_cid"%pstring)
                     with "Hprem Hlrem Hst Hcid Hncid";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_rem_c |].
                   iIntros "Hprem Hlrem Hst Hcid Hncid".
                   iStep (wp_stmt_op_local_const tu _ "new_cid"%pstring Badd _ _ ncid_p new_cid 1 (new_cid + 1))
                     with "Hncid";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros "Hncid".
                   iStep (wp_stmt_op_local_var tu _ "new_lits"%pstring "len"%pstring Badd _ _
                             nlits_p len_p 1 new_lits len (new_lits + len))
                     with "Hnlits Hlen";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros "Hnlits Hlen".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                   iApply (Kdel_int_elim glue_p glue); [done|]. iFrame "Hglue".
                   iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                   iApply (Kdel_int_elim ooff_p old_off); [done|]. iFrame "Hooff".
                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1))
                     with "Hcid";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros "Hcid". iApply wp_block_nil.
                   iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                   iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                   iApply Kloop_elim_normal. iNext.
                   pose proof (cli_step_active N (elim_of_core c0) db3 cid new_cid new_lits
                                 off_c len_c red_c garb_c glue_c pos_c rem_c lits_c lits_fin
                                 HN Hdbwf3 Hcli (proj2 Hcid_lt) Hg_cond Hll_f Hibl_f Hsl_f Hfr_f)
                     as Hcli_next.
                   unfold I_c4.
                   iExists (cid + 1), (new_cid + 1), (new_lits + len),
                           (<[Z.to_nat new_cid := new_lits]> off_c),
                           (<[Z.to_nat new_cid := len]> len_c),
                           (<[Z.to_nat new_cid := red]> red_c),
                           (<[Z.to_nat new_cid := 0]> garb_c),
                           (<[Z.to_nat new_cid := glue]> glue_c),
                           (<[Z.to_nat new_cid := 2]> pos_c),
                           (<[Z.to_nat cid := new_cid]> rem_c),
                           lits_fin.
                   iFrame. iPureIntro. split; [lia | split; [lia | exact Hcli_next]].
                ** (* Step of copy loop (`0 <= k < len`): *)
                   intros krem'. unfold I_k4.
                   iDestruct 1 as (k lits_k [Hk_eq [Hk_bnd [Hll_k [Hibl_k [Hsl_k Hfr_k]]]]])
                     "(Hk & Hglue & Hred & Hooff & Hlen & Hgarb & Htwo & Hnlits & Hncid & Hcid & Hkred & Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
                   assert (Hk_lt : 0 <= k < len) by lia.
                   iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
                     with "Hk Hlen";
                     [reflexivity | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                   iIntros (ft_k4 Hft_k4) "[Hk Hlen]". iExists true. iSplitR; [done|].
                   set (src := old_off + k).
                   set (dst := new_lits + k).
                   set (lit := z_nth db3.(l_db_lits) src 0).
                   assert (Hlk_db3 : db3.(l_db_lits) !! Z.to_nat src = Some lit)
                     by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf3) as Hllits3_tmp; simpl in Hllits3_tmp |- *; unfold src; lia).
                   assert (Hlk_src : lits_k !! Z.to_nat src = Some lit).
                   { rewrite (Hfr_k src ltac:(unfold src; lia) ltac:(right; unfold dst, src; lia)).
                     assert (Hsl_in : z_slice lits_c old_off len !! Z.to_nat k =
                                      z_slice db3.(l_db_lits) old_off len !! Z.to_nat k)
                       by (unfold clause_of_db in Hsl_old; fold old_off len in Hsl_old; rewrite Hsl_old; reflexivity).
                     unfold z_slice in Hsl_in.
                     rewrite !lookup_take_lt in Hsl_in; [|lia..].
                     rewrite !lookup_drop in Hsl_in.
                     replace (Z.to_nat old_off + Z.to_nat k)%nat with (Z.to_nat src) in Hsl_in by (unfold src; lia).
                     rewrite Hlk_db3 in Hsl_in; exact Hsl_in. }
                   assert (Hib_lit : int_bound lit)
                     by (unfold lit; pose proof (dbwf_len_lits _ _ _ Hdbwf3) as Hllits3_tmp; eapply Forall_z_nth; [exact (dbwf_ib_lits _ _ _ Hdbwf3) | simpl in Hllits3_tmp |- *; unfold src; lia]).
                   assert (Hlk_dst : lits_k !! Z.to_nat dst = Some (z_nth lits_k dst 0))
                     by (apply lookup_lt_z_nth; unfold dst; lia).
                   iStep (wp_decl_int_op_vars tu _ "src"%pstring "old_off"%pstring "k"%pstring Badd _ _
                             ooff_p k_p 1 1 old_off k src) with "Hooff Hk";
                     [discriminate | discriminate | reflexivity | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold src, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros (src_p) "Hooff Hk Hsrc".
                   iStep (wp_decl_int_op_vars tu _ "dst"%pstring "new_lits"%pstring "k"%pstring Badd _ _
                             nlits_p k_p 1 1 new_lits k dst) with "Hnlits Hk";
                     [discriminate | discriminate | reflexivity | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold dst, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros (dst_p) "Hnlits Hk Hdst".
                   iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "db_lits"%pstring "src"%pstring false)
                     with "Hplits Hllits Hsrc Hst";
                     [discriminate | reflexivity | reflexivity | unfold src; lia | exact Hlk_src |].
                   iIntros (lit_p) "Hplits Hllits Hsrc Hst Hlit".
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "dst"%pstring "lit"%pstring)
                     with "Hplits Hllits Hst Hdst Hlit";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
                   iIntros "Hplits Hllits Hst Hdst Hlit".
                   iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hk". iApply wp_block_nil.
                   iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                   iApply (Kdel_int_elim dst_p dst); [done|]. iFrame "Hdst".
                   iApply (Kdel_int_elim src_p src); [done|]. iFrame "Hsrc".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_k4. iExists (k + 1), (<[Z.to_nat dst := lit]> lits_k). iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [rewrite length_insert; exact Hll_k |
                     split; [apply Forall_insert_Z; [exact Hibl_k | exact Hib_lit] | split]]]].
                   --- rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> lits_k) new_lits k lit ltac:(lia) ltac:(lia));
                         [|unfold dst; apply list_lookup_insert_eq; lia].
                       rewrite (z_slice_insert_outside lits_k new_lits k dst lit ltac:(lia) ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
                       rewrite Hsl_k -(z_slice_snoc db3.(l_db_lits) old_off k lit ltac:(lia) ltac:(lia) Hlk_db3).
                       reflexivity.
                   --- intros idx Hidx Hout.
                       rewrite list_lookup_insert_ne; [apply Hfr_k; [exact Hidx | lia] | unfold dst; lia].
                ** (* Establish `I_k4`: *)
                   unfold I_k4. iExists 0, lits_c. iFrame. iPureIntro.
                   split; [lia | split; [lia | split; [exact Hllits_c | split; [exact Hilits_c |
                     split; [rewrite !z_slice_0; reflexivity | intros; reflexivity]]]]].
             ++ (* Garbage clause `garb <> 0`: `remap_buf[cid] = -1;` *)
                apply bool_decide_eq_false_1 in Hg_cond.
                iStep (wp_stmt_set_arr_vars tu _ kernel_cls "remap_buf"%pstring "cid"%pstring "neg_one"%pstring)
                  with "Hprem Hlrem Hst Hcid Hm1";
                  [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_rem_c |].
                iIntros "Hprem Hlrem Hst Hcid Hm1".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros "Hcid". iApply wp_block_nil.
                iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                iApply Kloop_elim_normal. iNext.
                pose proof (cli_step_garb N (elim_of_core c0) db3 cid new_cid new_lits
                              off_c len_c red_c garb_c glue_c pos_c rem_c lits_c Hdbwf3 Hcli
                              (proj2 Hcid_lt) Hg_cond) as Hcli_next.
                unfold I_c4.
                iExists (cid + 1), new_cid, new_lits, off_c, len_c, red_c, garb_c, glue_c, pos_c,
                        (<[Z.to_nat cid := -1]> rem_c), lits_c.
                iFrame. iPureIntro. split; [lia | split; [lia | exact Hcli_next]].
          -- (* Establish `I_c4`: *)
             unfold I_c4.
             iExists 0, 0, 0, db0.(l_cl_off), db0.(l_cl_len), db0.(l_cl_red), garb3,
                     db0.(l_cl_glue), db0.(l_cl_pos), rem2, db0.(l_db_lits).
             iFrame. iPureIntro.
             split; [lia | split; [lia | exact (cli_init N (elim_of_core c0) db3 Hdbwf3)]].
        * (* Step of Loop 3 (`cid = S rem3' > 0`): *)
          intros rem3'. unfold I_c3.
          iDestruct 1 as (cid0 kept_red garb_cur [Hc0_eq [Hc0_bnd [Hkr_b [Hlg_c [Hibg_c [Hact_c [Hirr_c Hrm_c]]]]]]])
            "(Hcid & Hkred & Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
          set (cid := cid0 - 1).
          assert (Hcid_lt : 0 <= cid < NC) by (unfold cid; lia).
          iStep (wp_cmp_local_const tu _ Bgt "cid"%pstring cid_p 1 cid0 0 true) with "Hcid";
            [reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
             unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
          iIntros (ft_c3 Hft_c3) "Hcid". iExists true. iSplitR; [done|].
          iStep (wp_stmt_op_local_const tu _ "cid"%pstring Bsub _ _ cid_p cid0 1 cid) with "Hcid";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
             unfold cid, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros "Hcid".
          set (garb := z_nth garb_cur cid 1).
          assert (Hlk_g : garb_cur !! Z.to_nat cid = Some garb) by (apply lookup_lt_z_nth; lia).
          assert (Hib_g : int_bound garb) by (unfold garb; eapply Forall_z_nth; [exact Hibg_c | lia]).
          iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
            with "Hpgarb Hlgarb Hcid Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_g |].
          iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
          (* Helper to close Loop 3 step for unchanged `(kept_red', garb_cur)`: *)
          assert (Hg_mark_ok : forall kr' : Z,
            0 <= kr' <= NC - cid ->
            z_nth db0.(l_cl_red) cid 1 <> 0 ->
            z_nth rem2 cid 0 <> -2 ->
            (forall j : Z, 0 <= j < NC ->
               z_nth (<[Z.to_nat cid := 1]> garb_cur) j 1 = 0 -> z_nth db0.(l_cl_garb) j 1 = 0) /\
            (forall j : Z, 0 <= j < NC ->
               z_nth db0.(l_cl_red) j 1 = 0 ->
               z_nth (<[Z.to_nat cid := 1]> garb_cur) j 1 = z_nth db0.(l_cl_garb) j 1) /\
            (forall j : Z, 0 <= j < NC ->
               z_nth rem2 j 0 = -2 ->
               z_nth (<[Z.to_nat cid := 1]> garb_cur) j 1 = z_nth db0.(l_cl_garb) j 1)).
          { intros kr' _ Hr_nz Hrm_nz. repeat split; intros j Hj.
            - destruct (Z.eq_dec j cid) as [-> | Hne];
                [rewrite z_nth_insert_eq; [discriminate | lia] |
                 rewrite z_nth_insert_ne; [exact (Hact_c j Hj) | lia..]].
            - intros Hr0. destruct (Z.eq_dec j cid) as [-> | Hne];
                [congruence | rewrite z_nth_insert_ne; [exact (Hirr_c j Hj Hr0) | lia..]].
            - intros Hrm2. destruct (Z.eq_dec j cid) as [-> | Hne];
                [congruence | rewrite z_nth_insert_ne; [exact (Hrm_c j Hj Hrm2) | lia..]]. }
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb = 0))
                    (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_g | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hg_eq0) "Hgarb".
          -- apply bool_decide_eq_true_1 in Hg_eq0.
             set (red := z_nth db0.(l_cl_red) cid 1).
             assert (Hlk_r : db0.(l_cl_red) !! Z.to_nat cid = Some red)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_red _ _ _ Hdbwf0); lia).
             assert (Hib_r : int_bound red) by (unfold red; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdbwf0) | pose proof (dbwf_len_red _ _ _ Hdbwf0); lia]).
             iStep (wp_decl_int_arr tu _ "red"%pstring kernel_cls "cl_red"%pstring "cid"%pstring false)
               with "Hpred Hlred Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_r |].
             iIntros (red_p) "Hpred Hlred Hcid Hst Hred".
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (red <> 0))
                       (red_p |-> primR Tint 1$m (Vint red))) with "Hred";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_r | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hr_nz) "Hred".
             ++ apply bool_decide_eq_true_1 in Hr_nz.
                set (rmark := z_nth rem2 cid 0).
                assert (Hlk_rm : rem2 !! Z.to_nat cid = Some rmark) by (apply lookup_lt_z_nth; lia).
                assert (Hib_rm : int_bound rmark) by (unfold rmark; eapply Forall_z_nth; [exact Hibrem2 | lia]).
                iStep (wp_decl_int_arr tu _ "rmark"%pstring kernel_cls "remap_buf"%pstring "cid"%pstring false)
                  with "Hprem Hlrem Hcid Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_rm |].
                iIntros (rm_p) "Hprem Hlrem Hcid Hst Hrm".
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (rmark <> -2))
                          (rm_p |-> primR Tint 1$m (Vint rmark))) with "Hrm";
                  [intros ?; apply (wp_cmp_local_neg_const tu _ Bneq "rmark"%pstring rm_p 1 rmark 2);
                     [reflexivity | exact Hib_rm | exact int_bound_2 | unfold int_bound; lia | reflexivity] |].
                iSplit; iIntros (Hrm_nz) "Hrm".
                ** apply bool_decide_eq_true_1 in Hrm_nz.
                   iStep (wp_block_if_seq_r tu _ _ _ _ _ _ drop_b
                             (drop_p |-> primR Tbool qd$m (Vbool drop_b))) with "Hdrop";
                     [intros ?; apply wp_op_local_bool_only; reflexivity |].
                   iSplit; iIntros (Hdb_cond) "Hdrop".
                   --- iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "cid"%pstring "one"%pstring)
                         with "Hpgarb Hlgarb Hst Hcid Hone";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g |].
                       iIntros "Hpgarb Hlgarb Hst Hcid Hone".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim rm_p rmark); [done|]. iFrame "Hrm".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                       iApply Kloop_elim_normal. iNext.
                       destruct (Hg_mark_ok kept_red ltac:(unfold cid; lia) Hr_nz Hrm_nz) as [Hm_a [Hm_i Hm_r]].
                       unfold I_c3. iExists cid, kept_red, (<[Z.to_nat cid := 1]> garb_cur). iFrame. iPureIntro.
                       split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                         split; [rewrite length_insert; exact Hlg_c |
                         split; [apply Forall_insert_Z; [exact Hibg_c | exact int_bound_1] |
                         exact (conj Hm_a (conj Hm_i Hm_r))]]]]].
                   --- set (glue := z_nth db0.(l_cl_glue) cid 0).
                       set (len  := z_nth db0.(l_cl_len)  cid 0).
                       assert (Hlk_gl : db0.(l_cl_glue) !! Z.to_nat cid = Some glue)
                         by (apply lookup_lt_z_nth; pose proof (dbwf_len_glue _ _ _ Hdbwf0); lia).
                       assert (Hlk_ln : db0.(l_cl_len)  !! Z.to_nat cid = Some len)
                         by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf0); lia).
                       assert (Hib_gl : int_bound glue)
                         by (unfold glue; eapply Forall_z_nth; [exact (dbwf_ib_glue _ _ _ Hdbwf0) | pose proof (dbwf_len_glue _ _ _ Hdbwf0); lia]).
                       assert (Hib_ln : int_bound len)
                         by (unfold len; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf0) | pose proof (dbwf_len_len _ _ _ Hdbwf0); lia]).
                       iStep (wp_decl_int_arr tu _ "glue"%pstring kernel_cls "cl_glue"%pstring "cid"%pstring false)
                         with "Hpglue Hlglue Hcid Hst";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_gl |].
                       iIntros (glue_p) "Hpglue Hlglue Hcid Hst Hglue".
                       iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
                         with "Hplen Hllen Hcid Hst";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_ln |].
                       iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
                       iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (glue > 2))
                                 (glue_p |-> primR Tint 1$m (Vint glue))) with "Hglue";
                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_gl | exact int_bound_2 | reflexivity] |].
                       iSplit; iIntros (Hgl_gt) "Hglue".
                       +++ iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len > 3))
                                   (len_p |-> primR Tint 1$m (Vint len))) with "Hlen";
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_ln | unfold int_bound; lia | reflexivity] |].
                           iSplit; iIntros (Hln_gt) "Hlen".
                           *** iStep (wp_stmt_op_local_const tu _ "kept_red"%pstring Badd _ _ kred_p kept_red 1 (kept_red + 1))
                                 with "Hkred";
                                 [exact cadical_tu_cpp17 | reflexivity |
                                  unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                  unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                               iIntros "Hkred".
                               iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (kept_red + 1 > 2500))
                                         (kred_p |-> primR Tint 1$m (Vint (kept_red + 1)))) with "Hkred";
                                 [intros ?; apply wp_cmp_local_const;
                                    [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | unfold int_bound; lia | reflexivity] |].
                               iSplit; iIntros (Hkr_gt) "Hkred".
                               ---- iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "cid"%pstring "one"%pstring)
                                      with "Hpgarb Hlgarb Hst Hcid Hone";
                                      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g |].
                                    iIntros "Hpgarb Hlgarb Hst Hcid Hone".
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply wp_block_nil.
                                    iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                    iApply (Kdel_int_elim glue_p glue); [done|]. iFrame "Hglue".
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim rm_p rmark); [done|]. iFrame "Hrm".
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                                    iApply Kloop_elim_normal. iNext.
                                    destruct (Hg_mark_ok (kept_red + 1) ltac:(unfold cid; lia) Hr_nz Hrm_nz) as [Hm_a [Hm_i Hm_r]].
                                    unfold I_c3. iExists cid, (kept_red + 1), (<[Z.to_nat cid := 1]> garb_cur).
                                    iFrame. iPureIntro.
                                    split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                                      split; [rewrite length_insert; exact Hlg_c |
                                      split; [apply Forall_insert_Z; [exact Hibg_c | exact int_bound_1] |
                                      exact (conj Hm_a (conj Hm_i Hm_r))]]]]].
                               ---- iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply wp_block_nil.
                                    iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                    iApply (Kdel_int_elim glue_p glue); [done|]. iFrame "Hglue".
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim rm_p rmark); [done|]. iFrame "Hrm".
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                                    iApply Kseq_elim_normal. iApply wp_block_nil.
                                    iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                                    iApply Kloop_elim_normal. iNext.
                                    unfold I_c3. iExists cid, (kept_red + 1), garb_cur. iFrame. iPureIntro.
                                    split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                                      exact (conj Hlg_c (conj Hibg_c (conj Hact_c (conj Hirr_c Hrm_c))))]]].
                           *** iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                               iApply (Kdel_int_elim glue_p glue); [done|]. iFrame "Hglue".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim rm_p rmark); [done|]. iFrame "Hrm".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                               iApply Kloop_elim_normal. iNext.
                               unfold I_c3. iExists cid, kept_red, garb_cur. iFrame. iPureIntro.
                               split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                                 exact (conj Hlg_c (conj Hibg_c (conj Hact_c (conj Hirr_c Hrm_c))))]]].
                       +++ iApply wp_block_nil.
                           iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                           iApply (Kdel_int_elim glue_p glue); [done|]. iFrame "Hglue".
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_int_elim rm_p rmark); [done|]. iFrame "Hrm".
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                           iApply Kloop_elim_normal. iNext.
                           unfold I_c3. iExists cid, kept_red, garb_cur. iFrame. iPureIntro.
                           split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                             exact (conj Hlg_c (conj Hibg_c (conj Hact_c (conj Hirr_c Hrm_c))))]]].
                ** iApply wp_block_nil.
                   iApply (Kdel_int_elim rm_p rmark); [done|]. iFrame "Hrm".
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_c3. iExists cid, kept_red, garb_cur. iFrame. iPureIntro.
                   split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                     exact (conj Hlg_c (conj Hibg_c (conj Hact_c (conj Hirr_c Hrm_c))))]]].
             ++ iApply wp_block_nil.
                iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                iApply Kloop_elim_normal. iNext.
                unfold I_c3. iExists cid, kept_red, garb_cur. iFrame. iPureIntro.
                split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
                  exact (conj Hlg_c (conj Hibg_c (conj Hact_c (conj Hirr_c Hrm_c))))]]].
          -- iApply wp_block_nil.
             iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
             iApply Kloop_elim_normal. iNext.
             unfold I_c3. iExists cid, kept_red, garb_cur. iFrame. iPureIntro.
             split; [unfold cid; lia | split; [lia | split; [unfold cid; lia |
               exact (conj Hlg_c (conj Hibg_c (conj Hact_c (conj Hirr_c Hrm_c))))]]].
        * (* Establish `I_c3`: *)
          unfold I_c3, coreR. iExists NC, 0, db0.(l_cl_garb). iFrame. iPureIntro.
          split; [lia | split; [lia | split; [lia |
            split; [exact (dbwf_len_garb _ _ _ Hdbwf0) |
            split; [exact (dbwf_ib_garb _ _ _ Hdbwf0) |
            repeat split; auto]]]]].
      + (* Step of Loop 2 (`1 <= v <= N`): *)
        intros rem_v'. unfold I_v2.
        iDestruct 1 as (v rem_cur [Hv_eq [Hv_bnd [Hlrem_c [Hibrem_c Hrm_c]]]])
          "(Hv & Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
        assert (Hv_le : 1 <= v <= N) by lia.
        assert (Hvv : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
        unfold coreR. iDestruct "Hcore" as "[Hm Hcore_rest]".
        iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                  v_p this 1 1 1 v N true) with "Hv Hm Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft_v2 Hft_v2) "(Hv & Hm & Hst)". iExists true. iSplitR; [done|].
        set (vval := assign_of_core c0 v).
        assert (Hib_vval : int_bound vval)
          by (destruct (cwf_vals_sym _ _ Hcwf0 v Hvv) as [Htri _]; unfold vval, int_bound; lia).
        iStep (wp_decl_mcall1_local _ "vval"%pstring "v"%pstring fn_val m_val _ _
                  this v_p 1 1 v vval (coreR this 1 c0) (this |-> structR kernel_cls 1$m ** coreR this 1 c0))
          with "Hst Hv Hm Hcore_rest";
          [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
          iApply (wp_m_val this p1 1 1 1 NC v c0 with "[$Hst $Hcore $Hp1 HQm]");
            [exact Hcwf0 | exact Hvv |].
          iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
        * iIntros (vv_p) "[Hst Hcore] Hv Hvv".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (vval <> 0))
                    (vv_p |-> primR Tint 1$m (Vint vval))) with "Hvv";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vval | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hvv_nz) "Hvv".
          -- apply bool_decide_eq_true_1 in Hvv_nz.
             set (rcid := vreason_of_core c0 v).
             pose proof (Forall_z_nth _ c0.(l_vreason) v (-1) (cwf_ib_vreason _ _ Hcwf0)
                           ltac:(pose proof (cwf_len_vreason _ _ Hcwf0); lia)) as Hrc_or.
             change (z_nth (l_vreason c0) v (-1)) with rcid in Hrc_or.
             assert (Hlk_vr : c0.(l_vreason) !! Z.to_nat v = Some rcid)
               by (apply lookup_lt_z_nth; pose proof (cwf_len_vreason _ _ Hcwf0); lia).
             assert (Hib_rc : int_bound rcid)
               by (destruct Hrc_or as [-> | [? ?]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
             unfold coreR, int_arrR.
             iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
             iStep (wp_decl_int_arr tu _ "rcid"%pstring kernel_cls "var_reason"%pstring "v"%pstring false)
               with "Hpr Hvreason Hv Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_vr |].
             iIntros (rcid_p) "Hpr Hvreason Hv Hst Hrcid".
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (rcid >= 0))
                       (rcid_p |-> primR Tint 1$m (Vint rcid))) with "Hrcid";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_rc | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hrc_ge) "Hrcid".
             ++ apply bool_decide_eq_true_1 in Hrc_ge.
                assert (Hrc_lt : rcid < NC) by (destruct Hrc_or as [Hbad | [_ Hlt]]; [lia | exact Hlt]).
                assert (Hlk_rm : rem_cur !! Z.to_nat rcid = Some (z_nth rem_cur rcid 0))
                  by (apply lookup_lt_z_nth; lia).
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (rcid < NC))
                          (rcid_p |-> primR Tint 1$m (Vint rcid) **
                           this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC) **
                           this |-> structR kernel_cls 1$m))
                  with "Hrcid Hnc Hst";
                  [intros ?; apply wp_cmp_local_field;
                     [reflexivity | reflexivity | exact Hib_rc | unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
                iSplit; iIntros (Hrc_lt_b) "(Hrcid & Hnc & Hst)"; [|apply bool_decide_eq_false_1 in Hrc_lt_b; lia].
                iStep (wp_stmt_set_arr_vars tu _ kernel_cls "remap_buf"%pstring "rcid"%pstring "neg_two"%pstring)
                  with "Hprem Hlrem Hst Hrcid Hm2";
                  [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_rm |].
                iIntros "Hprem Hlrem Hst Hrcid Hm2".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply wp_block_nil.
                iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
                iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hv". iApply wp_block_nil.
                iApply (Kdel_int_elim vv_p vval); [done|]. iFrame "Hvv".
                iApply Kloop_elim_normal. iNext.
                unfold I_v2, coreR, int_arrR. iExists (v + 1), (<[Z.to_nat rcid := -2]> rem_cur).
                iFrame. iPureIntro.
                split; [lia | split; [lia | split; [rewrite length_insert; exact Hlrem_c |
                  split; [apply Forall_insert_Z; [exact Hibrem_c | unfold int_bound; lia] |]]]].
                intros u Hu Hru_ge.
                destruct (Z.eq_dec (vreason_of_core c0 u) rcid) as [Heq_r | Hne_r].
                ** rewrite Heq_r z_nth_insert_eq; [reflexivity | lia].
                ** assert (Hu_lt : u < v) by (destruct (Z.eq_dec u v) as [-> | ?]; [exfalso; exact (Hne_r eq_refl) | lia]).
                   pose proof (Forall_z_nth _ c0.(l_vreason) u (-1) (cwf_ib_vreason _ _ Hcwf0)
                                 ltac:(pose proof (cwf_len_vreason _ _ Hcwf0); lia)) as Hru_or.
                   change (z_nth (l_vreason c0) u (-1)) with (vreason_of_core c0 u) in Hru_or.
                   assert (Hru_lt : vreason_of_core c0 u < NC) by (destruct Hru_or as [? | [_ ?]]; lia).
                   rewrite z_nth_insert_ne; [exact (Hrm_c u ltac:(lia) Hru_ge) | lia..].
             ++ apply bool_decide_eq_false_1 in Hrc_ge.
                iApply wp_block_nil.
                iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
                iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hv". iApply wp_block_nil.
                iApply (Kdel_int_elim vv_p vval); [done|]. iFrame "Hvv".
                iApply Kloop_elim_normal. iNext.
                unfold I_v2, coreR, int_arrR. iExists (v + 1), rem_cur. iFrame. iPureIntro.
                split; [lia | split; [lia | split; [exact Hlrem_c | split; [exact Hibrem_c |]]]].
                intros u Hu Hru_ge.
                destruct (Z.eq_dec u v) as [-> | ?]; [unfold rcid in Hrc_ge; lia | exact (Hrm_c u ltac:(lia) Hru_ge)].
          -- apply bool_decide_eq_false_1 in Hvv_nz.
             assert (Ha0_v : assign_of_core c0 v = 0) by (unfold vval in Hvv_nz; lia).
             pose proof (cwf_unassigned_reason _ _ Hcwf0 v Hv_le (or_introl Ha0_v)) as Hr_m1.
             iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
               [exact cadical_tu_cpp17 | reflexivity |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
             iIntros "Hv". iApply wp_block_nil.
             iApply (Kdel_int_elim vv_p vval); [done|]. iFrame "Hvv".
             iApply Kloop_elim_normal. iNext.
             unfold I_v2. iExists (v + 1), rem_cur. iFrame. iPureIntro.
             split; [lia | split; [lia | split; [exact Hlrem_c | split; [exact Hibrem_c |]]]].
             intros u Hu Hru_ge.
             destruct (Z.eq_dec u v) as [-> | ?]; [unfold vreason_of_core in Hr_m1, Hru_ge; lia | exact (Hrm_c u ltac:(lia) Hru_ge)].
      + (* Establish `I_v2`: *)
        unfold I_v2. iExists 1, rem1. iFrame. iPureIntro.
        split; [lia | split; [lia | split; [exact Hlrem1 | split; [exact Hibrem1 | intros u Hu; lia]]]].
    - (* Step of Loop 1 (`0 <= i < NC`): *)
      intros rem'. unfold I_i.
      iDestruct 1 as (i rem_cur [Hi_eq [Hi_bnd [Hlrem_c Hibrem_c]]])
        "(Hi & Hone & Hm2 & Hm1 & Hdrop & Hst & Hcore & Hheur & Hwatch & Hocc & Hext & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & HQ)".
      assert (Hi_lt : 0 <= i < NC) by lia.
      iStep (wp_cmp_local_field tu _ Blt "i"%pstring kernel_cls "num_clauses"%pstring
                i_p this 1 1 1 i NC true) with "Hi Hnc Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_i Hft_i) "(Hi & Hnc & Hst)". iExists true. iSplitR; [done|].
      assert (Hlk_i : rem_cur !! Z.to_nat i = Some (z_nth rem_cur i 0)) by (apply lookup_lt_z_nth; lia).
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "remap_buf"%pstring "i"%pstring "neg_one"%pstring)
        with "Hprem Hlrem Hst Hi Hm1";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_i |].
      iIntros "Hprem Hlrem Hst Hi Hm1".
      iStep (wp_stmt_op_local_const tu _ "i"%pstring Badd _ _ i_p i 1 (i + 1)) with "Hi";
        [exact cadical_tu_cpp17 | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros "Hi". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
      unfold I_i. iExists (i + 1), (<[Z.to_nat i := -1]> rem_cur). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlrem_c |
        apply Forall_insert_Z; [exact Hibrem_c | exact int_bound_m1]]]].
    - (* Establish `I_i`: *)
      unfold I_i. iExists 0, db0.(l_remap). iFrame. iPureIntro.
      split; [lia | split; [lia | exact (conj Hlrem0 (dbwf_ib_rem _ _ _ Hdbwf0))]].
  Qed.

End ArenaExtendMethodProofs.
