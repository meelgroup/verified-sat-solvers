(*
 * Layer 3 Incremental Foundation: SAT'19 Witness Restoration, Clause Sync,
 *                                 Root Simplification, Occurrence Lists,
 *                                 Redundant Deletion, & Equivalence Substitution
 *                                 (`IncRestoreProof.v`)
 *
 * Proves reusable `this->k->...` and `this->...` statement/call combinators,
 * pure mathematical restoration/capacity/substitution lemmas, and total-correctness
 * BRiCk `wp_method inc_tu` specifications (ZERO `Admitted`, ZERO `Abort`,
 * ZERO custom `Axiom`/`Parameter`, ZERO `iLöb`) for all 8 shared incremental
 * & inprocessing infrastructure methods of `CaDiCaL::IncrementalKernel`:
 *   1. `assign_root_unit(int)`
 *   2. `ingest_clause_slice(int, int, int)`
 *   3. `push_tagged_ext_cid(int, int, int)`
 *   4. `restore_and_sync()`
 *   5. `simplify_root()`
 *   6. `build_occ(bool)`
 *   7. `drop_redundant()`
 *   8. `subst_equiv(int, int)`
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

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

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

#[local] Ltac find_last_sep P :=
  lazymatch P with
  | (_ ** ?R)%I => find_last_sep R
  | ?R => R
  end.

Abbreviation WatchWF_to_raw := WatchWF_to_RawWF.

(* ========================================================================== *)
(** ** 1. Strengthened `add_watch` & `append_learnt_buf` (Watch Count Bound)  *)
(* ========================================================================== *)

Section CoreWatchBound.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  Lemma watch_add_step_cnt_cap (w : WatchData) (lit blit cid : Z) :
    let w' := watch_add_step w lit blit cid in
    w'.(kw_watch_cap) = w.(kw_watch_cap) /\
    w'.(kw_num_watches) <= w.(kw_num_watches) + 1.
  Proof.
    unfold watch_add_step.
    destruct (kw_watch_cap w <=? kw_num_watches w); simpl; lia.
  Qed.

  Theorem wp_m_add_watch_inc (this lit_p blit_p cid_p : ptr) (qs ql qb qc : Qp)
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
       [| WatchWF N num_clauses w' /\
          w'.(kw_watch_cap) = w.(kw_watch_cap) /\
          w'.(kw_num_watches) <= w.(kw_num_watches) + 1 |] -*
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
    pose proof (watch_add_step_cnt_cap w lit blit cid) as [Hcap' Hcnt'].
    apply (wp_method_block3 tu kernel_cls QM Tvoid
             "lit"%pstring "blit"%pstring "cid"%pstring
             (AKInt lit) (AKInt blit) (AKInt cid) _
             this lit_p blit_p cid_p); [reflexivity|].
    unfold watchR, int_arrR.
    iIntros "(_ & Hst & (Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn) & Hlit & Hblit & Hcid & HQ)".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (w.(kw_num_watches) >= w.(kw_watch_cap)))
              (this ,, _field (Field kernel_cls (field_name.Id "num_watches"%pstring)) |-> primR Tint 1$m (Vint w.(kw_num_watches)) **
               this |-> structR kernel_cls qs$m **
               this ,, _field (Field kernel_cls (field_name.Id "watch_cap"%pstring)) |-> primR Tint 1$m (Vint w.(kw_watch_cap))))
      with "Hnw Hst Hwc";
      [intros ?; apply wp_cmp_fields;
         [reflexivity |
          unfold int_bound, MAX_ARENA_CAP in *; lia |
          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
    iSplit; iIntros (Hc_cond) "(Hnw & Hst & Hwc)".
    - apply bool_decide_eq_true_1 in Hc_cond.
      assert (Heq_w : watch_add_step w lit blit cid = w)
        by (unfold watch_add_step; replace (kw_watch_cap w <=? kw_num_watches w) with true by lia; reflexivity).
      rewrite Heq_w in Hwf', Hcap', Hcnt'.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp w with "[%] Hst [$Hnw $Hwc $Hpwh $Hpwb $Hpwc $Hpwn $Hlwh $Hlwb $Hlwc $Hlwn] Hlit Hblit Hcid Hrp");
        exact (conj Hwf' (conj Hcap' Hcnt')).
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
      assert (Hwid_ib : int_bound wid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hwid1_ib : int_bound (wid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_decl_int_field tu _ "wid"%pstring kernel_cls "num_watches"%pstring) with "Hnw Hst"; [reflexivity|].
      iIntros (wid_p) "Hnw Hst Hwid".
      iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_watches"%pstring "wid"%pstring Badd _ _
                this wid_p qs 1 wid wid 1 (wid + 1)) with "Hnw Hst Hwid";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |
         exact Hwid_ib | exact int_bound_1 | exact Hwid1_ib | reflexivity |].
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
        iApply (Kdel_int_elim oh_p oh); [exact Logic.I | iFrame "Hoh"].
        iApply (Kdel_int_elim s_p s); [exact Logic.I | iFrame "Hs"].
        iApply (Kdel_int_elim wid_p wid); [exact Logic.I | iFrame "Hwid"].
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
        rewrite Heq_step in Hwf', Hcap', Hcnt'.
        iApply ("HQ" $! rp _ with "[%] Hst [Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn] Hlit Hblit Hcid Hrp");
          [exact (conj Hwf' (conj Hcap' Hcnt')) | unfold watchR, int_arrR; simpl; iFrame].
  Qed.

  Theorem wp_m_append_learnt_buf_inc (this len_p red_p glue_p learnt_p : ptr)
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
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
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
          w'.(kw_watch_cap) = w0.(kw_watch_cap) /\
          w'.(kw_num_watches) <= w0.(kw_num_watches) + 2 /\
          db'.(kdb_num_clauses) = cid + 1 /\
          db'.(kdb_clause_cap)  = db.(kdb_clause_cap) /\
          db'.(kdb_num_lits)    = db.(kdb_num_lits) + len /\
          db'.(kdb_lits_cap)    = db.(kdb_lits_cap) /\
          clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
          z_nth db'.(l_cl_garb) cid 1 = 0 /\
          z_nth db'.(l_cl_red)  cid 1 = red /\
          (forall j : Z, 0 <= j < cid ->
             z_nth db'.(l_cl_off)  j 0 = z_nth db.(l_cl_off)  j 0 /\
             z_nth db'.(l_cl_len)  j 0 = z_nth db.(l_cl_len)  j 0 /\
             z_nth db'.(l_cl_garb) j 1 = z_nth db.(l_cl_garb) j 1 /\
             z_nth db'.(l_cl_red)  j 1 = z_nth db.(l_cl_red)  j 1 /\
             (z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j)) /\
          (forall idx : Z, 0 <= idx < db.(kdb_num_lits) ->
             db'.(l_db_lits) !! Z.to_nat idx = db.(l_db_lits) !! Z.to_nat idx) /\
          (red <> 0 -> active_irred_clauses db' = active_irred_clauses db) /\
          (red = 0  -> active_irred_clauses db' = active_irred_clauses db ++ [take (Z.to_nat len) l_learnt]) |] -*
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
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
    assert (Hcid_ib  : int_bound cid)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hoff_ib  : int_bound off)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hlen_ib  : int_bound len)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hofl_ib  : int_bound (off + len)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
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
    set (PostQ_app :=
      (Forall (rp : ptr) (db' : DbData) (w' : WatchData),
         [| DbWF N elim_fn db' /\
            WatchWF N db'.(kdb_num_clauses) w' /\
            w'.(kw_watch_cap) = w0.(kw_watch_cap) /\
            w'.(kw_num_watches) <= w0.(kw_num_watches) + 2 /\
            db'.(kdb_num_clauses) = cid + 1 /\
            db'.(kdb_clause_cap)  = db.(kdb_clause_cap) /\
            db'.(kdb_num_lits)    = off + len /\
            db'.(kdb_lits_cap)    = db.(kdb_lits_cap) /\
            clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
            z_nth db'.(l_cl_garb) cid 1 = 0 /\
            z_nth db'.(l_cl_red)  cid 1 = red /\
            (forall j : Z, 0 <= j < cid ->
               z_nth db'.(l_cl_off)  j 0 = z_nth db.(l_cl_off)  j 0 /\
               z_nth db'.(l_cl_len)  j 0 = z_nth db.(l_cl_len)  j 0 /\
               z_nth db'.(l_cl_garb) j 1 = z_nth db.(l_cl_garb) j 1 /\
               z_nth db'.(l_cl_red)  j 1 = z_nth db.(l_cl_red)  j 1 /\
               (z_nth db.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db j)) /\
            (forall idx : Z, 0 <= idx < off ->
               db'.(l_db_lits) !! Z.to_nat idx = db.(l_db_lits) !! Z.to_nat idx) /\
            (red <> 0 -> active_irred_clauses db' = active_irred_clauses db) /\
            (red = 0  -> active_irred_clauses db' = active_irred_clauses db ++ [take (Z.to_nat len) l_learnt]) |] -*
         this |-> structR kernel_cls qs$m -*
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
         learnt_p |-> arrayR Tint (fun z => primR Tint qa$m (Vint z)) l_learnt -*
         dbR this 1 db' -*
         watchR this 1 w' -*
         len_p  |-> primR Tint ql$m (Vint len) -*
         red_p  |-> primR Tint qr$m (Vint red) -*
         glue_p |-> primR Tint qg$m (Vint glue) -*
         rp |-> primR Tint 1$m (Vint cid) -* Q rp)%I).
    set (Inv_k := fun (rem : nat) =>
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
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))  |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
         learnt_p |-> arrayR Tint (fun z => primR Tint qa$m (Vint z)) l_learnt **
         this ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint cid) **
         this ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring))  |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring))    |-> primR Tint 1$m (Vint off) **
         this ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring))    |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
         this ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
         this ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
         this ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
         db.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := off]>  db.(l_cl_off)) **
         db.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := len]>  db.(l_cl_len)) **
         db.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := red]>  db.(l_cl_red)) **
         db.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := 0]>    db.(l_cl_garb)) **
         db.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := glue]> db.(l_cl_glue)) **
         db.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat cid := 2]>    db.(l_cl_pos)) **
         db.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db.(l_remap) **
         db.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_cur **
         watchR this 1 w0 ** PostQ_app)%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ Inv_k (Z.to_nat len)
              with "[Hk Htwo Hzero Hoff Hcid Hlen Hred Hglue Hst Hplb Hllb Hnc Hccap Hnl Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch HQ]").
    - unfold Inv_k.
      iDestruct 1 as (k lits_cur [Hk_eq [Hk_bnd [Hlen_lc [Hib_lc [Hsl_lc Hpref_lc]]]]])
        "(Hk & Htwo & Hzero & Hoff & Hcid & Hlen & Hred & Hglue & Hst & Hplb & Hllb & Hnc & Hccap & Hnl & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & HQ)".
      replace k with len in * by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 ql len len false)
        with "Hk Hlen";
        [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
      pose proof (db_append_wf N elim_fn db l_learnt lits_cur len red glue
                    HN Hdb Hcc Hlc Hlen Hred Hglue Hlen_lc Hib_lc Hsl_lc Hpref_lc Hvalid)
        as Hdb_app.
      pose proof (WatchWF_mono_nc N cid (cid + 1) w0 ltac:(lia) Hwwf) as Hwwf_up.
      iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_clauses"%pstring "cid"%pstring Badd _ _
                this cid_p qs 1 cid cid 1 (cid + 1)) with "Hnc Hst Hcid";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity |
         exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
      iIntros "Hnc Hst Hcid".
      iStep (wp_stmt_set_field_vars tu _ kernel_cls "num_lits"%pstring "off"%pstring "len"%pstring Badd _ _
                this off_p len_p qs 1 ql off off len (off + len)) with "Hnl Hst Hoff Hlen";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity |
         exact Hoff_ib | exact Hlen_ib | exact Hofl_ib | reflexivity |].
      iIntros "Hnl Hst Hoff Hlen".
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len >= 2))
                (len_p |-> primR Tint ql$m (Vint len))) with "Hlen";
        [intros ?; apply wp_cmp_local_const;
           [reflexivity | exact Hlen_ib | exact int_bound_2 | solve_cmp] |].
      iSplit; iIntros (Hl_ge2) "Hlen"; [|apply bool_decide_eq_false_1 in Hl_ge2; lia].
      set (l0 := z_nth l_learnt 0 0).
      set (l1 := z_nth l_learnt 1 0).
      assert (Hlk_lb0 : l_learnt !! 0%nat = Some l0) by (apply (lookup_lt_z_nth l_learnt 0 0); lia).
      assert (Hlk_lb1 : l_learnt !! 1%nat = Some l1) by (apply (lookup_lt_z_nth l_learnt 1 0); lia).
      assert (Hl0_v : CdclModel.valid_lit_n N l0).
      { rewrite List.Forall_forall in Hvalid; eapply proj1; apply (Hvalid l0).
        apply In_iff_lookup; exists 0%nat; rewrite lookup_take_lt; [exact Hlk_lb0 | lia]. }
      assert (Hl1_v : CdclModel.valid_lit_n N l1).
      { rewrite List.Forall_forall in Hvalid; eapply proj1; apply (Hvalid l1).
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
                   [| WatchWF N (cid + 1) w1 /\
                      w1.(kw_watch_cap) = w0.(kw_watch_cap) /\
                      w1.(kw_num_watches) <= w0.(kw_num_watches) + 1 |] **
                   this |-> structR kernel_cls qs$m ** watchR this 1 w1))
        with "Hst Hl0 Hl1 Hcid Hwatch";
        [reflexivity | reflexivity | reflexivity | reflexivity |
         exact m_add_watch_in_tu | reflexivity | eexists; reflexivity | |].
      + intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & Hwatch & HQm)".
        iApply (wp_m_add_watch_inc this pa1 pa2 pa3 qs 1 1 1 N (cid + 1) l0 l1 cid w0
                  with "[$Hst $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
          [exact HN | lia | exact Hwwf_up | exact Hl0_v | exact Hl1_v | lia |].
        iIntros (rp w1 Hw1) "Hst Hwatch Hpa1 Hpa2 Hpa3 Hrp".
        iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hwatch] Hrp").
        iExists w1; iFrame; iPureIntro; exact Hw1.
      + iIntros "(%w1 & (%Hwwf1 & %Hwcap1 & %Hwcnt1) & Hst & Hwatch) Hl0 Hl1 Hcid".
        iStep (wp_expr_mcall3_locals _ "l1"%pstring "l0"%pstring "cid"%pstring
                  fn_add_watch m_add_watch _ _
                  this l1_p l0_p cid_p qs 1 1 1 l1 l0 cid
                  (watchR this 1 w1)
                  (Exists w2 : WatchData,
                     [| WatchWF N (cid + 1) w2 /\
                        w2.(kw_watch_cap) = w1.(kw_watch_cap) /\
                        w2.(kw_num_watches) <= w1.(kw_num_watches) + 1 |] **
                     this |-> structR kernel_cls qs$m ** watchR this 1 w2))
          with "Hst Hl1 Hl0 Hcid Hwatch";
          [reflexivity | reflexivity | reflexivity | reflexivity |
           exact m_add_watch_in_tu | reflexivity | eexists; reflexivity | |].
        * intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & Hwatch & HQm)".
          iApply (wp_m_add_watch_inc this pa1 pa2 pa3 qs 1 1 1 N (cid + 1) l1 l0 cid w1
                    with "[$Hst $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
            [exact HN | lia | exact Hwwf1 | exact Hl1_v | exact Hl0_v | lia |].
          iIntros (rp w2 Hw2) "Hst Hwatch Hpa1 Hpa2 Hpa3 Hrp".
          iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hwatch] Hrp").
          iExists w2; iFrame; iPureIntro; exact Hw2.
        * iIntros "(%w2 & (%Hwwf2 & %Hwcap2 & %Hwcnt2) & Hst & Hwatch) Hl1 Hl0 Hcid".
          iApply wp_block_nil.
          iApply (Kdel_int_elim l1_p l1); [exact Logic.I | iFrame "Hl1"].
          iApply (Kdel_int_elim l0_p l0); [exact Logic.I | iFrame "Hl0"].
          iApply Kseq_elim_normal.
          iStep (wp_block_return_int_r tu _ _ _ _ cid (cid_p |-> primR Tint 1$m (Vint cid))) with "Hcid";
            [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
          iIntros (rp) "Hcid Hrp".
          iApply (Kdel_int_elim k_p len); [exact Logic.I | iFrame "Hk"].
          iApply (Kdel_int_elim two_p 2); [exact Logic.I | iFrame "Htwo"].
          iApply (Kdel_int_elim zero_p 0); [exact Logic.I | iFrame "Hzero"].
          iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
          iApply (Kdel_int_elim cid_p cid); [exact Logic.I | iFrame "Hcid"].
          iApply Kmeth_val_ret.
          destruct Hdb_app as [Hdb' [Hcl' [Hg' [Hr' [Hj' [Hrnz' Hr0']]]]]]; cbv zeta in Hdb'.
          match type of Hdb' with DbWF _ _ ?db2 =>
            iApply ("HQ" $! rp db2 w2 with "[%] Hst Hplb Hllb [Hnc Hccap Hnl Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits] Hwatch Hlen Hred Hglue Hrp")
          end;
            [|unfold dbR, int_arrR; simpl; iFrame].
          split; [exact Hdb'|].
          split; [exact Hwwf2|].
          split; [lia|].
          split; [lia|].
          split; [reflexivity|].
          split; [reflexivity|].
          split; [reflexivity|].
          split; [reflexivity|].
          split; [exact Hcl'|].
          split; [exact Hg'|].
          split; [exact Hr'|].
          split.
          -- intros j Hj; simpl; destruct (Hj' j Hj) as (Hgj & Hrj & Hclj).
             rewrite z_nth_insert_ne; [|lia..]; rewrite z_nth_insert_ne; [|lia..].
             exact (conj eq_refl (conj eq_refl (conj Hgj (conj Hrj Hclj)))).
          -- exact (conj Hpref_lc (conj Hrnz' Hr0')).
    - intros rem'. unfold Inv_k.
      iDestruct 1 as (k lits_cur [Hk_eq [Hk_bnd [Hlen_lc [Hib_lc [Hsl_lc Hpref_lc]]]]])
        "(Hk & Htwo & Hzero & Hoff & Hcid & Hlen & Hred & Hglue & Hst & Hplb & Hllb & Hnc & Hccap & Hnl & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & HQ)".
      assert (Hk_lt : 0 <= k < len) by lia.
      assert (Hk_ib  : int_bound k)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hk1_ib : int_bound (k + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 ql k len true)
        with "Hk Hlen";
        [reflexivity | reflexivity | exact Hk_ib | exact Hlen_ib | solve_cmp |].
      iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
      set (lit := z_nth l_learnt k 0).
      set (dst := off + k).
      assert (Hdst_ib : int_bound dst) by (unfold dst, int_bound, MAX_ARENA_CAP in *; lia).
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
         exact Hoff_ib | exact Hk_ib | exact Hdst_ib | reflexivity |].
      iIntros (dst_p) "Hoff Hk Hdst".
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "dst"%pstring "lit"%pstring)
        with "Hplits Hllits Hst Hdst Hlit";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
      iIntros "Hplits Hllits Hst Hdst Hlit".
      iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
        [exact cadical_tu_cpp17 | reflexivity | exact Hk_ib | exact int_bound_1 | exact Hk1_ib | reflexivity |].
      iIntros "Hk". iApply wp_block_nil.
      iApply (Kdel_int_elim dst_p dst); [exact Logic.I | iFrame "Hdst"].
      iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
      iApply Kloop_elim_normal. iNext.
      unfold Inv_k. iExists (k + 1), (<[Z.to_nat dst := lit]> lits_cur). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_lc |
        split; [apply Forall_insert_Z; [exact Hib_lc | exact Hib_lit] | split]]]].
      + rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> lits_cur) off k lit ltac:(lia) ltac:(lia));
          [|unfold dst; apply list_lookup_insert_eq; lia].
        rewrite (z_slice_insert_outside lits_cur off k dst lit ltac:(lia) ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
        replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
        rewrite Hsl_lc (take_S_lookup_Z l_learnt (Z.to_nat k) lit Hlk_lit). reflexivity.
      + intros idx Hidx. rewrite list_lookup_insert_ne; [exact (Hpref_lc idx Hidx) | unfold dst; lia].
    - unfold Inv_k, PostQ_app. iExists 0, db.(l_db_lits). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact (dbwf_len_lits _ _ _ Hdb) |
        split; [exact (dbwf_ib_lits _ _ _ Hdb) |
        split; [rewrite z_slice_0; reflexivity | intros; reflexivity]]]]].
  Qed.

End CoreWatchBound.

(* ========================================================================== *)
(** ** 2. Complete `IncrementalKernel` & `this->k->...` Statement Steppers    *)
(* ========================================================================== *)

Section IncRestoreSteppers.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** Bare `Sif` & `else if` combinators for `inc_tu`: *)
  Lemma wp_if_r_inc (ρ : region)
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

  Lemma wp_if_seq_r_inc (ρ : region)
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
    iApply (wp_if_r_inc ρ cond (Sseq thn_ss) (Sseq els_ss) (Kseq (wp_block inc_tu ρ ss) K) b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Ht _]". iIntros (Hb) "HP". iApply wp_seq. iApply ("Ht" $! Hb with "HP").
    - iDestruct "Hbr" as "[_ He]". iIntros (Hb) "HP". iApply wp_seq. iApply ("He" $! Hb with "HP").
  Qed.

  Lemma wp_if_then_r_inc (ρ : region)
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
    iApply (wp_if_seq_r_inc ρ cond thn_ss [] ss K b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Ht _]". iExact "Ht".
    - iDestruct "Hbr" as "[_ He]". iIntros (Hb) "HP".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("He" $! Hb with "HP").
  Qed.

  Lemma wp_block_if_elif_r_inc (ρ : region)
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

  (** `bool x = y;` *)
  Lemma wp_decl_bool_var (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (by_v : bool) :
    x <> y ->
    _local ρ y = py ->
    py |-> primR Tbool qy$m (Vbool by_v) **
    (Forall addr : ptr,
       py |-> primR Tbool qy$m (Vbool by_v) -*
       addr |-> primR Tbool 1$m (Vbool by_v) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block inc_tu ρ (Sdecl [Dvar x Tbool (Some (Ecast Cl2r (Evar y Tbool)))] :: ss) K.
  Proof.
    intros Hne Hly. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_bool_r inc_tu ρ x _ ss K by_v (py |-> primR Tbool qy$m (Vbool by_v))
              with "[$Hy Hnext]"); [reflexivity| |].
    - intros addr Kop. apply wp_op_local_bool_only. exact (local_Rbind_ne ρ x y addr py Hne Hly).
    - iIntros (addr) "Hy Ha". iApply ("Hnext" with "Hy Ha").
  Qed.

  (** `int x = c <op> y;` *)
  Lemma wp_decl_int_op_const_var_inc (ρ : region)
      (x y : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (c zy res : Z) :
    x <> y ->
    _local ρ y = py ->
    int_bound c -> int_bound zy -> int_bound res ->
    match op with
    | Badd => res = c + zy
    | Bsub => res = c - zy
    | Bmul => res = c * zy
    | Bdiv => zy <> 0 /\ res = Z.quot c zy
    | _    => False
    end ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op (Eint c Tint) (Ecast Cl2r (Evar y Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne Hly Hc Hzy Hr Hop. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r inc_tu ρ x _ ss K res (py |-> primR Tint qy$m (Vint zy))
              with "[$Hy Hnext]"); [destruct op; try contradiction; reflexivity | |].
    - intros addr Kop.
      apply (wp_op_bin_int inc_tu (Rbind x addr ρ) op _ _ c zy res _);
        [reflexivity | reflexivity | exact Hc | exact Hzy | exact Hr | exact Hop |
         intros K1; apply wp_op_int_ft; exact Hc |
         intros K2; apply wp_op_local_int_only; exact (local_Rbind_ne ρ x y addr py Hne Hly)].
    - iIntros (addr) "Hy Ha". iApply ("Hnext" with "Hy Ha").
  Qed.

  (** `x = -c;` *)
  Lemma wp_stmt_set_local_neg_const_inc (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred)
      (px : ptr) (old_z c : Z) :
    _local ρ x = px ->
    int_bound c -> int_bound (-c) ->
    px |-> primR Tint 1$m (Vint old_z) **
    (px |-> primR Tint 1$m (Vint (-c)) -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint) (Eunop Uminus (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hc Hnc. iIntros "[Hx Hnext]".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z (-c) emp
              with "[$Hx Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | | iSplitR; [done | iIntros "Hx _"; iApply ("Hnext" with "Hx")]].
    intros Kr. apply (wp_op_neg_int_ft inc_tu ρ _ c);
      [reflexivity | exact Hc | exact Hnc | intros ?; apply wp_op_int_ft; exact Hc].
  Qed.

  (** `x = -y;` *)
  Lemma wp_stmt_set_local_neg_var_inc (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (old_z zy : Z) :
    _local ρ x = px -> _local ρ y = py ->
    int_bound zy -> int_bound (-zy) ->
    px |-> primR Tint 1$m (Vint old_z) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint (-zy)) -*
     py |-> primR Tint qy$m (Vint zy) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint) (Eunop Uminus (Ecast Cl2r (Evar y Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hly Hz Hnz. iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z (-zy)
              (py |-> primR Tint qy$m (Vint zy))
              with "[$Hx $Hy Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | | iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr. apply (wp_op_neg_int_ft inc_tu ρ _ zy);
      [reflexivity | exact Hz | exact Hnz |].
    intros Ke. iIntros "[[Hx Hy] HKe]".
    iApply (wp_op_local_int with "[$Hy Hx HKe]"); [exact Hly|].
    iIntros "Hy". iApply ("HKe" with "[%] [$Hx $Hy]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `x = this->fnm;` *)
  Lemma wp_stmt_set_local_field_inc (ρ : region)
      (x : ident) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (px this : ptr) (qf qs : Qp) (old_z zf : Z) :
    _local ρ x = px -> _this ρ = this ->
    px |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR inc_cls qs$m **
    (px |-> primR Tint 1$m (Vint zf) -*
     this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
     this |-> structR inc_cls qs$m -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id fnm) false Tint))
            Tint) :: ss) K.
  Proof.
    intros Hlx Hth. iIntros "(Hx & Hf & Hst & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z zf
              (this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR inc_cls qs$m)
              with "[$Hx $Hf $Hst Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx [Hf Hst]"; iApply ("Hnext" with "Hx Hf Hst")].
    intros Kr. iIntros "[[Hx [Hf Hst]] HKr]".
    iApply (wp_op_field_int _ _ inc_cls fnm false with "[$Hf $Hst Hx HKr]"); [exact Hth|].
    iIntros "Hf Hst". iApply ("HKr" with "[%] [$Hx $Hf $Hst]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `x = this->arr[idx];` (for distinct `x` and `idx`): *)
  Lemma wp_stmt_set_local_arr_inc (ρ : region)
      (x : ident) (arr_nm : PrimString.string) (idx_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (px this arr_p idx_p : ptr) (qf qa qi qs : Qp)
      (xs : list Z) (old_z idx z : Z) :
    _local ρ x = px -> _this ρ = this -> _local ρ idx_nm = idx_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some z ->
    px |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field inc_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR qa arr_p xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this |-> structR inc_cls qs$m **
    (px |-> primR Tint 1$m (Vint z) -*
     this ,, _field (Field inc_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR qa arr_p xs -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     this |-> structR inc_cls qs$m -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint))
            Tint) :: ss) K.
  Proof.
    intros Hlx Hth Hli Hge Hlook.
    iIntros "(Hx & Hfp & Harr & Hidx & Hst & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z z
              (this ,, _field (Field inc_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               int_arrR qa arr_p xs **
               idx_p |-> primR Tint qi$m (Vint idx) **
               this |-> structR inc_cls qs$m)
              with "[$Hx $Hfp $Harr $Hidx $Hst Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx (Hfp & Harr & Hidx & Hst)"; iApply ("Hnext" with "Hx Hfp Harr Hidx Hst")].
    intros Kr. unfold int_arrR.
    iIntros "[[Hx (Hfp & Harr & Hidx & Hst)] HKr]".
    iApply (wp_op_arr_local_int_ft inc_tu ρ inc_cls arr_nm idx_nm false
              this arr_p idx_p qf qa qi qs xs idx z Kr
              with "[$Hfp $Harr $Hidx $Hst Hx HKr]");
      [exact Hth | exact Hli | exact Hge | exact Hlook |].
    iIntros (ft Hft) "(Hfp & Harr & Hidx & Hst)".
    iApply ("HKr" with "[%] [$Hx $Hfp $Harr $Hidx $Hst]"); exact Hft.
  Qed.

  (** `x = this->k->arr[idx];` (for distinct `x` and `idx`): *)
  Lemma wp_stmt_set_local_k_arr (ρ : region)
      (x : ident) (arr_nm : PrimString.string) (idx_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (px this kp arr_p idx_p : ptr) (qfk qs qks qf qa qi : Qp)
      (xs : list Z) (old_z idx z : Z) :
    _local ρ x = px -> _this ρ = this -> _local ρ idx_nm = idx_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some z ->
    px |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR qa arr_p xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    (px |-> primR Tint 1$m (Vint z) -*
     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR qa arr_p xs -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint))
            Tint) :: ss) K.
  Proof.
    intros Hlx Hth Hli Hge Hlook.
    iIntros "(Hx & Hk & Hst & Hkst & Hfp & Harr & Hidx & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px old_z z
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               int_arrR qa arr_p xs **
               idx_p |-> primR Tint qi$m (Vint idx))
              with "[$Hx $Hk $Hst $Hkst $Hfp $Harr $Hidx Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx (Hk & Hst & Hkst & Hfp & Harr & Hidx)";
       iApply ("Hnext" with "Hx Hk Hst Hkst Hfp Harr Hidx")].
    intros Kr. unfold int_arrR.
    iIntros "[[Hx (Hk & Hst & Hkst & Hfp & Harr & Hidx)] HKr]".
    iApply (wp_op_k_arr_local_int_ft inc_tu ρ arr_nm idx_nm
              this kp arr_p idx_p qfk qs qks qf qa qi xs idx z
              (px |-> primR Tint 1$m (Vint old_z))
              with "[$Hk $Hst $Hkst $Hfp $Harr $Hidx $Hx HKr]");
      [exact Hth | exact Hli | exact Hge | exact Hlook |].
    iIntros (ft Hft) "(Hk & Hst & Hkst & Hfp & Harr & Hidx & Hx)".
    iApply ("HKr" with "[%] [$Hx $Hk $Hst $Hkst $Hfp $Harr $Hidx]"); exact Hft.
  Qed.

  (** `oid = this->k->arr[oid];` (same local variable on LHS and index!): *)
  Lemma wp_stmt_set_same_local_k_arr (ρ : region)
      (x : ident) (arr_nm : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (px this kp arr_p : ptr) (qfk qs qks qf qa : Qp)
      (xs : list Z) (idx z : Z) :
    _local ρ x = px -> _this ρ = this ->
    0 <= idx -> xs !! Z.to_nat idx = Some z ->
    px |-> primR Tint 1$m (Vint idx) **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR qa arr_p xs **
    (px |-> primR Tint 1$m (Vint z) -*
     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR qa arr_p xs -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar x Tint)) Tint))
            Tint) :: ss) K.
  Proof.
    intros Hlx Hth Hge Hlook.
    iIntros "(Hx & Hk & Hst & Hkst & Hfp & Harr & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x _ ss K px idx z
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               int_arrR qa arr_p xs)
              with "[$Hx $Hk $Hst $Hkst $Hfp $Harr Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx (Hk & Hst & Hkst & Hfp & Harr)";
       iApply ("Hnext" with "Hx Hk Hst Hkst Hfp Harr")].
    intros Kr. unfold int_arrR.
    iIntros "[[Hx (Hk & Hst & Hkst & Hfp & Harr)] HKr]".
    iApply (wp_op_k_arr_local_int_ft inc_tu ρ arr_nm x
              this kp arr_p px qfk qs qks qf qa 1 xs idx z emp
              with "[$Hk $Hst $Hkst $Hfp $Harr $Hx HKr]");
      [exact Hth | exact Hlx | exact Hge | exact Hlook |].
    iIntros (ft Hft) "(Hk & Hst & Hkst & Hfp & Harr & Hx & _)".
    iApply ("HKr" with "[%] [$Hx $Hk $Hst $Hkst $Hfp $Harr]"); exact Hft.
  Qed.

  (** `this->k->fnm = c;` (`int` constant): *)
  Lemma wp_stmt_set_k_field_int_const (ρ : region)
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

  (** `this->k->fnm = x;` (local `int` variable): *)
  Lemma wp_stmt_set_k_field_int_var (ρ : region)
      (fnm : PrimString.string) (x : ident) (ss : list Stmt) (K : Kpred)
      (this kp px : ptr) (qfk qs qks qx : Qp) (old_z zx : Z) :
    _this ρ = this -> _local ρ x = px ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    px |-> primR Tint qx$m (Vint zx) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint zx) -*
     px |-> primR Tint qx$m (Vint zx) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Emember true k_expr (field_name.Id fnm) false Tint)
                          (Ecast Cl2r (Evar x Tint)) Tint) :: ss) K.
  Proof.
    intros Hth Hlx. iIntros "(Hk & Hst & Hkst & Hf & Hx & Hnext)".
    iApply (wp_block_assign_k_field_int_r inc_tu ρ fnm _ ss K this kp qfk qs qks old_z zx
              (px |-> primR Tint qx$m (Vint zx))
              with "[$Hk $Hst $Hkst $Hf $Hx Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | |
       iIntros "Hk Hst Hkst Hf Hx"; iApply ("Hnext" with "Hk Hst Hkst Hf Hx")].
    intros Kr. iIntros "[(Hk & Hst & Hkst & Hf & Hx) HKr]".
    iApply (wp_op_local_int with "[$Hx Hk Hst Hkst Hf HKr]"); [exact Hlx|].
    iIntros "Hx". iApply ("HKr" with "[%] [$Hk $Hst $Hkst $Hf $Hx]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `this->k->fnm = x <op> c;` *)
  Lemma wp_stmt_set_k_field_var_const (ρ : region)
      (fnm : PrimString.string) (x : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred)
      (this kp px : ptr) (qfk qs qks qx : Qp) (old_z zx c res : Z) :
    _this ρ = this -> _local ρ x = px ->
    int_bound zx -> int_bound c -> int_bound res ->
    match op with
    | Badd => res = zx + c
    | Bsub => res = zx - c
    | Bmul => res = zx * c
    | Bdiv => c <> 0 /\ res = Z.quot zx c
    | _    => False
    end ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    px |-> primR Tint qx$m (Vint zx) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint res) -*
     px |-> primR Tint qx$m (Vint zx) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Emember true k_expr (field_name.Id fnm) false Tint)
                          (Ebinop op (Ecast Cl2r (Evar x Tint)) (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hlx Hzx Hc Hr Hop. iIntros "(Hk & Hst & Hkst & Hf & Hx & Hnext)".
    iApply (wp_block_assign_k_field_int_r inc_tu ρ fnm _ ss K this kp qfk qs qks old_z res
              (px |-> primR Tint qx$m (Vint zx))
              with "[$Hk $Hst $Hkst $Hf $Hx Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | |
       iIntros "Hk Hst Hkst Hf Hx"; iApply ("Hnext" with "Hk Hst Hkst Hf Hx")].
    intros Kr.
    apply (wp_op_bin_int inc_tu ρ op _ _ zx c res _);
      [reflexivity | reflexivity | exact Hzx | exact Hc | exact Hr | exact Hop | |
       intros K2; apply wp_op_int_ft; exact Hc].
    intros K1. iIntros "[(Hk & Hst & Hkst & Hf & Hx) HK1]".
    iApply (wp_op_local_int with "[$Hx Hk Hst Hkst Hf HK1]"); [exact Hlx|].
    iIntros "Hx". iApply ("HK1" with "[%] [$Hk $Hst $Hkst $Hf $Hx]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `this->k->arr[idx_nm] = rhs_nm;` with `int_arrR 1`: *)
  Lemma wp_stmt_set_k_arr_vars_inc (ρ : region)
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
  Lemma wp_decl_k_val (ρ : region)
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

  (** `this->k->assign_lit(lit_nm, -1);` *)
  Lemma wp_stmt_k_assign_lit_neg1 (ρ : region)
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
    coreR kp 1 c0 **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     coreR kp 1 (core_assign_lit c0 lit (-1)) -*
     lit_p |-> primR Tint ql$m (Vint lit) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            k_expr [Ecast Cl2r (Evar lit_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) :: ss) K.
  Proof.
    intros Hth Hll Hcwf Hvlit Hel0 Ha0.
    pose proof (cwf_unassigned_room num_clauses c0 lit Hcwf Hvlit Hel0 Ha0) as Hroom.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlv.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Hts.
    pose proof (cwf_elim_bnd _ _ Hcwf) as Helb.
    assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hlit & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 c0 **
               lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 (core_assign_lit c0 lit (-1)) **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hlit Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hk & Hst & Hkst & Hcore & Hlit)"; iApply ("Hnext" with "Hk Hst Hkst Hcore Hlit")].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hlit) HKe]".
    iApply (wp_op_k_core_mcall2 ρ fn_assign_lit m_assign_lit
              (AKInt lit) (AKInt (-1)) RKVoid
              (Ecast Cl2r (Evar lit_nm Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
              this kp qfk qs qks
              (lit_p |-> primR Tint ql$m (Vint lit) ** coreR kp 1 c0)
              (kp |-> structR kernel_cls qks$m ** coreR kp 1 (core_assign_lit c0 lit (-1)) **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hlit $Hcore HKe]");
      [exact Hth | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ lit_nm lit_p ql lit _); exact Hll |
       intros K2; apply (wp_op_neg_int_ft inc_tu ρ _ 1);
         [reflexivity | exact int_bound_1 | exact Hm1_ib | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Hlit Hcore] & HQm)".
      iApply (wp_m_assign_lit kp p1 p2 qks 1 1 c0 lit (-1) Qm
                HN Hlv ltac:(lia)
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

  (** `this->k->assign_lit(lit_nm, rcid_nm);` *)
  Lemma wp_stmt_k_assign_lit_vars (ρ : region)
      (lit_nm rcid_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p rcid_p : ptr) (qfk qs qks ql qr : Qp)
      (num_clauses lit rcid : Z) (c0 : CoreData) :
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    _local ρ rcid_nm = rcid_p ->
    CoreWF num_clauses c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) lit ->
    elim_of_core c0 (SatModel.lit_var lit) = false ->
    assign_of_core c0 lit = 0 ->
    int_bound rcid ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 c0 **
    lit_p  |-> primR Tint ql$m (Vint lit) **
    rcid_p |-> primR Tint qr$m (Vint rcid) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     coreR kp 1 (core_assign_lit c0 lit rcid) -*
     lit_p  |-> primR Tint ql$m (Vint lit) -*
     rcid_p |-> primR Tint qr$m (Vint rcid) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            k_expr [Ecast Cl2r (Evar lit_nm Tint); Ecast Cl2r (Evar rcid_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hll Hlr Hcwf Hvlit Hel0 Ha0 Hrc_ib.
    pose proof (cwf_unassigned_room num_clauses c0 lit Hcwf Hvlit Hel0 Ha0) as Hroom.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlv.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Hts.
    pose proof (cwf_elim_bnd _ _ Hcwf) as Helb.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hlit & Hrcid & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 c0 **
               lit_p |-> primR Tint ql$m (Vint lit) **
               rcid_p |-> primR Tint qr$m (Vint rcid))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 (core_assign_lit c0 lit rcid) **
               lit_p |-> primR Tint ql$m (Vint lit) **
               rcid_p |-> primR Tint qr$m (Vint rcid))
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hlit $Hrcid Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hk & Hst & Hkst & Hcore & Hlit & Hrcid)";
       iApply ("Hnext" with "Hk Hst Hkst Hcore Hlit Hrcid")].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hlit & Hrcid) HKe]".
    iApply (wp_op_k_core_mcall2 ρ fn_assign_lit m_assign_lit
              (AKInt lit) (AKInt rcid) RKVoid
              (Ecast Cl2r (Evar lit_nm Tint)) (Ecast Cl2r (Evar rcid_nm Tint))
              this kp qfk qs qks
              (lit_p |-> primR Tint ql$m (Vint lit) **
               rcid_p |-> primR Tint qr$m (Vint rcid) ** coreR kp 1 c0)
              (kp |-> structR kernel_cls qks$m ** coreR kp 1 (core_assign_lit c0 lit rcid) **
               lit_p |-> primR Tint ql$m (Vint lit) ** rcid_p |-> primR Tint qr$m (Vint rcid))
              with "[$Hmod $Hk $Hst $Hkst $Hlit $Hrcid $Hcore HKe]");
      [exact Hth | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ lit_nm lit_p ql lit _); exact Hll | | |].
    - intros K2. iIntros "[(Hlit & Hrcid & Hcore) HK2]".
      iApply (wp_op_local_int with "[$Hrcid Hlit Hcore HK2]"); [exact Hlr|].
      iIntros "Hrcid". iApply ("HK2" with "[%] [$Hlit $Hrcid $Hcore]"); exact (ft_nop_id inc_tu).
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & (Hlit & Hrcid & Hcore) & HQm)".
      iApply (wp_m_assign_lit kp p1 p2 qks 1 1 c0 lit rcid Qm
                HN Hlv ltac:(lia)
                (cwf_len_vals _ _ Hcwf) (cwf_len_vlevel _ _ Hcwf)
                (cwf_len_vtrail _ _ Hcwf) (cwf_len_vreason _ _ Hcwf)
                (cwf_len_vphase _ _ Hcwf) (cwf_len_trail _ _ Hcwf)
                Hvlit Hrc_ib
                with "[$Hkst $Hcore $Hp1 $Hp2 Hlit Hrcid HQm]").
      iIntros (rp) "Hkst Hcore Hp1 Hp2 Hrp".
      iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore $Hlit $Hrcid] Hrp").
    - iIntros (ft Hft) "Hk Hst (Hkst & Hcore & Hlit & Hrcid)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore $Hlit $Hrcid]"); exact Hft.
  Qed.

  (** `this->k->unassign_lit(lit_nm);` *)
  Lemma wp_stmt_k_unassign_lit_var (ρ : region)
      (lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p vals_p vr_p : ptr) (qfk qs qks qpv qpr ql : Qp)
      (N lit : Z) (vals_xs vr_xs : list Z) :
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    Z.of_nat (length vals_xs) = 2 * N + 2 ->
    Z.of_nat (length vr_xs) = N + 1 ->
    CdclModel.valid_lit_n N lit ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) **
    int_arrR 1 vals_p vals_xs **
    int_arrR 1 vr_p vr_xs **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) -*
     kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) -*
     int_arrR 1 vals_p
       (<[Z.to_nat (CdclModel.model_lit_index (-lit)) := 0]>
         (<[Z.to_nat (CdclModel.model_lit_index lit) := 0]> vals_xs)) -*
     int_arrR 1 vr_p (<[Z.to_nat (Z.abs lit) := -1]> vr_xs) -*
     lit_p |-> primR Tint ql$m (Vint lit) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_unassign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            k_expr [Ecast Cl2r (Evar lit_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hll HN Hlv Hlvr Hvlit.
    set (vals' := <[Z.to_nat (CdclModel.model_lit_index (-lit)) := 0]>
                    (<[Z.to_nat (CdclModel.model_lit_index lit) := 0]> vals_xs)).
    set (vr' := <[Z.to_nat (Z.abs lit) := -1]> vr_xs).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hpv & Hpr & Hvals & Hvr & Hlit & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) **
               int_arrR 1 vals_p vals_xs ** int_arrR 1 vr_p vr_xs **
               lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) **
               int_arrR 1 vals_p vals' ** int_arrR 1 vr_p vr' **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hpv $Hpr $Hvals $Hvr $Hlit Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hk & Hst & Hkst & Hpv & Hpr & Hvals & Hvr & Hlit)";
       iApply ("Hnext" with "Hk Hst Hkst Hpv Hpr Hvals Hvr Hlit")].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hpv & Hpr & Hvals & Hvr & Hlit) HKe]".
    iApply (wp_op_k_core_mcall1_ft ρ fn_unassign_lit m_unassign_lit
              (AKInt lit) RKVoid (Ecast Cl2r (Evar lit_nm Tint))
              this kp qfk qs qks
              (lit_p |-> primR Tint ql$m (Vint lit) **
               kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) **
               int_arrR 1 vals_p vals_xs ** int_arrR 1 vr_p vr_xs)
              (kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) **
               int_arrR 1 vals_p vals' ** int_arrR 1 vr_p vr' **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hlit $Hpv $Hpr $Hvals $Hvr HKe]");
      [exact Hth | exact m_unassign_lit_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ lit_nm lit_p ql lit _); exact Hll | |].
    - intros p1 Qm. iIntros "(Hkst & Hp1 & (Hlit & Hpv & Hpr & Hvals & Hvr) & HQm)".
      iApply (wp_m_unassign_lit kp p1 vals_p vr_p qks qpv qpr 1 N lit vals_xs vr_xs Qm
                HN Hlv Hlvr Hvlit
                with "[$Hkst $Hpv $Hpr $Hvals $Hvr $Hp1 Hlit HQm]").
      iIntros (rp) "Hkst Hpv Hpr Hvals Hvr Hp1 Hrp".
      iApply ("HQm" with "Hp1 [$Hkst $Hpv $Hpr $Hvals $Hvr $Hlit] Hrp").
    - iIntros (ft Hft) "Hk Hst (Hkst & Hpv & Hpr & Hvals & Hvr & Hlit)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hpv $Hpr $Hvals $Hvr $Hlit]"); exact Hft.
  Qed.

  (** `this->k->rebuild_watches();` *)
  Lemma wp_stmt_k_rebuild_watches (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qm : Qp)
      (N : Z) (elim_fn : SatModel.var -> bool) (db0 : DbData) (w0 : WatchData) :
    _this ρ = this ->
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db0 ->
    WatchRawWF N w0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
    dbR kp 1 db0 **
    watchR kp 1 w0 **
    (Forall (db' : DbData) (w' : WatchData),
       [| DbWF N elim_fn db' /\
          DbClausePerm db0 db' /\
          active_irred_clauses db' = active_irred_clauses db0 /\
          (forall j : Z, 0 <= j < db0.(kdb_num_clauses) ->
             clause_of_db db' j = clause_of_db db0 j) /\
          WatchWF N db0.(kdb_num_clauses) w' |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) -*
       dbR kp 1 db' -*
       watchR kp 1 w' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_rebuild_watches, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            k_expr []) :: ss) K.
  Proof.
    intros Hth HN Hdb Hwraw.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hmv & Hdb & Hwatch & Hnext)".
    set (Qpost :=
      (Exists (db' : DbData) (w' : WatchData),
         [| DbWF N elim_fn db' /\
            DbClausePerm db0 db' /\
            active_irred_clauses db' = active_irred_clauses db0 /\
            (forall j : Z, 0 <= j < db0.(kdb_num_clauses) ->
               clause_of_db db' j = clause_of_db db0 j) /\
            WatchWF N db0.(kdb_num_clauses) w' |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
         dbR kp 1 db' **
         watchR kp 1 w')%I).
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
               dbR kp 1 db0 ** watchR kp 1 w0)
              Qpost
              with "[$Hmod $Hk $Hst $Hkst $Hmv $Hdb $Hwatch Hnext]");
      [reflexivity | reflexivity | |
       unfold Qpost; iIntros "(%db' & %w' & %Hp & Hk & Hst & Hkst & Hmv & Hdb' & Hw')";
       iApply ("Hnext" $! db' w' with "[%] Hk Hst Hkst Hmv Hdb' Hw'"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hmv & Hdb & Hwatch) HKe]".
    iApply (wp_op_k_core_mcall0_ft ρ fn_rebuild_watches m_rebuild_watches RKVoid
              this kp qfk qs qks
              (kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
               dbR kp 1 db0 ** watchR kp 1 w0)
              (Exists (db' : DbData) (w' : WatchData),
                 [| DbWF N elim_fn db' /\
                    DbClausePerm db0 db' /\
                    active_irred_clauses db' = active_irred_clauses db0 /\
                    (forall j : Z, 0 <= j < db0.(kdb_num_clauses) ->
                       clause_of_db db' j = clause_of_db db0 j) /\
                    WatchWF N db0.(kdb_num_clauses) w' |] **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
                 dbR kp 1 db' ** watchR kp 1 w')
              with "[$Hmod $Hk $Hst $Hkst $Hmv $Hdb $Hwatch HKe]");
      [exact Hth | exact m_rebuild_watches_in_inc_tu | reflexivity | eexists; reflexivity | |].
    - intros Qm. iIntros "(Hkst & (Hmv & Hdb & Hwatch) & HQm)".
      iApply (wp_m_rebuild_watches kp qks qm N elim_fn db0 w0 Qm HN Hdb Hwraw
                with "[$Hkst $Hmv $Hdb $Hwatch HQm]").
      iIntros (rp pos' w' [Hlp' [Hibp' Hwwf']]) "Hkst Hmv Hdb' Hw' Hrp".
      set (db' :=
        {| kdb_num_clauses := db0.(kdb_num_clauses);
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
           p_db_lits := db0.(p_db_lits); l_db_lits := db0.(l_db_lits) |}).
      assert (Hdb' : DbWF N elim_fn db').
      { destruct Hdb; constructor; simpl; assumption. }
      assert (Hperm : DbClausePerm db0 db') by exact (DbClausePerm_pos_only db0 pos').
      iApply ("HQm" with "[$Hkst $Hmv $Hdb' $Hw'] Hrp").
      iPureIntro.
      refine (conj Hdb' (conj Hperm (conj eq_refl (conj (fun _ _ => eq_refl) Hwwf')))).
    - iIntros (ft Hft) "Hk Hst (%db' & %w' & %Hp & Hkst & Hmv & Hdb' & Hw')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hmv $Hdb' $Hw']"); [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `int c = this->k->propagate();` *)
  Lemma wp_decl_k_propagate (ρ : region)
      (c_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_unsat) = false ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kernel_rawR kp 1 kd0 **
    (Forall (c_p : ptr) (ret : Z) (kd' : KernelData),
       [| KernelInv F_orig kd' /\
          kd'.(kd_core).(kc_max_var)         = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)           = false /\
          kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
          kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
          kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          DbClausePerm kd0.(kd_db) kd'.(kd_db) /\
          neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
            neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
          InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
          (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
          ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
           (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
            z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
            List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                        (clause_of_db kd'.(kd_db) ret))) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kernel_rawR kp 1 kd' -*
       c_p |-> primR Tint 1$m (Vint ret) -*
       wp_block inc_tu (Rbind c_nm c_p ρ) ss (Kdel_int c_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar c_nm Tint
            (Some (Emember_call true
              (inl (fn_propagate, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              k_expr []))] :: ss) K.
  Proof.
    intros Hth Hinv0 Hnu0.
    apply (wp_block_decl_int inc_tu ρ c_nm _ ss K _); [reflexivity|].
    intros c_p Kop.
    iIntros "[(#Hmod & Hk & Hst & [Hkst Hkrest] & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_k_read_arrow inc_tu (Rbind c_nm c_p ρ) this kp qfk qs 1
              with "[$Hk $Hst $Hkst Hkrest Hnext HKop]"); [exact Hth|].
    iIntros "Hk Hst Hkst". simpl. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_propagate m_propagate kernel_cls Tint [] [kp]
              with "[$Hmod Hk Hst Hkst Hkrest Hnext HKop]");
      [exact m_propagate_in_inc_tu | reflexivity | eexists; reflexivity |].
    iApply wp_method_lift_inc.
    iApply (wp_m_propagate_db kp F_orig kd0 _ Hnu0 with "[Hkst Hkrest Hk Hst Hnext HKop]").
    iSplitL "Hkst Hkrest".
    - unfold kernel_stateR, kernel_rawR. iFrame. iPureIntro; exact Hinv0.
    - iIntros (rp ret kd' Hp) "[Hraw' %Hinv'] Hrp".
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists (Vint ret).
      iDestruct (rk_primR_fuzzy (RKInt ret) rp with "Hrp") as "Hrp". simpl.
      iSplitL "Hrp"; [iExact "Hrp"|].
      iApply ("HKop" $! ret _ with "[%] [Hk Hst Hraw' Hnext]");
        [exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu)) |].
      iIntros "Hc".
      iApply ("Hnext" $! c_p ret kd' with "[%] Hk Hst Hraw' Hc").
      exact (conj Hinv' Hp).
  Qed.

  (** `this->k->append_learnt_buf(len_nm, 0, len_nm);` (discarding return): *)
  Lemma wp_stmt_k_append_learnt_var_0_var (ρ : region)
      (len_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp len_p learnt_p : ptr) (qfk qs qks qpl qa ql : Qp)
      (N len : Z) (elim_fn : SatModel.var -> bool)
      (l_learnt : list Z) (db0 : DbData) (w0 : WatchData) :
    _this ρ = this ->
    _local ρ len_nm = len_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db0 ->
    WatchWF N db0.(kdb_num_clauses) w0 ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    db0.(kdb_num_clauses) < db0.(kdb_clause_cap) ->
    db0.(kdb_num_lits) + len <= db0.(kdb_lits_cap) ->
    2 <= len <= N + 1 ->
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
    len_p |-> primR Tint ql$m (Vint len) **
    (Forall (db' : DbData) (w' : WatchData),
       [| let cid := db0.(kdb_num_clauses) in
          DbWF N elim_fn db' /\
          WatchWF N db'.(kdb_num_clauses) w' /\
          w'.(kw_watch_cap) = w0.(kw_watch_cap) /\
          w'.(kw_num_watches) <= w0.(kw_num_watches) + 2 /\
          db'.(kdb_num_clauses) = cid + 1 /\
          db'.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
          db'.(kdb_num_lits)    = db0.(kdb_num_lits) + len /\
          db'.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
          clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
          z_nth db'.(l_cl_garb) cid 1 = 0 /\
          z_nth db'.(l_cl_red)  cid 1 = 0 /\
          (forall j : Z, 0 <= j < cid ->
             z_nth db'.(l_cl_off)  j 0 = z_nth db0.(l_cl_off)  j 0 /\
             z_nth db'.(l_cl_len)  j 0 = z_nth db0.(l_cl_len)  j 0 /\
             z_nth db'.(l_cl_garb) j 1 = z_nth db0.(l_cl_garb) j 1 /\
             z_nth db'.(l_cl_red)  j 1 = z_nth db0.(l_cl_red)  j 1 /\
             (z_nth db0.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db0 j)) /\
          (forall idx : Z, 0 <= idx < db0.(kdb_num_lits) ->
             db'.(l_db_lits) !! Z.to_nat idx = db0.(l_db_lits) !! Z.to_nat idx) /\
          active_irred_clauses db' = active_irred_clauses db0 ++ [take (Z.to_nat len) l_learnt] |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR qa learnt_p l_learnt -*
       dbR kp 1 db' -*
       watchR kp 1 w' -*
       len_p |-> primR Tint ql$m (Vint len) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_append_learnt_buf, Direct,
                  Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
            k_expr
            [Ecast Cl2r (Evar len_nm Tint); Eint 0 Tint; Ecast Cl2r (Evar len_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hll HN Hdb Hwwf Hllb Hiblb Hcc Hlc Hlen Hvalid.
    assert (Hlen_ib : int_bound len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    set (Papp := fun (db' : DbData) (w' : WatchData) =>
      let cid := db0.(kdb_num_clauses) in
      DbWF N elim_fn db' /\
      WatchWF N db'.(kdb_num_clauses) w' /\
      w'.(kw_watch_cap) = w0.(kw_watch_cap) /\
      w'.(kw_num_watches) <= w0.(kw_num_watches) + 2 /\
      db'.(kdb_num_clauses) = cid + 1 /\
      db'.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
      db'.(kdb_num_lits)    = db0.(kdb_num_lits) + len /\
      db'.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
      clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
      z_nth db'.(l_cl_garb) cid 1 = 0 /\
      z_nth db'.(l_cl_red)  cid 1 = 0 /\
      (forall j : Z, 0 <= j < cid ->
         z_nth db'.(l_cl_off)  j 0 = z_nth db0.(l_cl_off)  j 0 /\
         z_nth db'.(l_cl_len)  j 0 = z_nth db0.(l_cl_len)  j 0 /\
         z_nth db'.(l_cl_garb) j 1 = z_nth db0.(l_cl_garb) j 1 /\
         z_nth db'.(l_cl_red)  j 1 = z_nth db0.(l_cl_red)  j 1 /\
         (z_nth db0.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db0 j)) /\
      (forall idx : Z, 0 <= idx < db0.(kdb_num_lits) ->
         db'.(l_db_lits) !! Z.to_nat idx = db0.(l_db_lits) !! Z.to_nat idx) /\
      active_irred_clauses db' = active_irred_clauses db0 ++ [take (Z.to_nat len) l_learnt]).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hdb & Hwatch & Hlen & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K (Vint db0.(kdb_num_clauses))
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt **
               dbR kp 1 db0 ** watchR kp 1 w0 **
               len_p |-> primR Tint ql$m (Vint len))
              (Exists (db' : DbData) (w' : WatchData),
                 [| Papp db' w' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt **
                 dbR kp 1 db' ** watchR kp 1 w' **
                 len_p |-> primR Tint ql$m (Vint len))
              with "[$Hmod $Hk $Hst $Hkst $Hplb $Hllb $Hdb $Hwatch $Hlen Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%db' & %w' & %Hp & Hk & Hst & Hkst & Hplb & Hllb & Hdb' & Hw' & Hlen)";
       iApply ("Hnext" $! db' w' with "[%] Hk Hst Hkst Hplb Hllb Hdb' Hw' Hlen"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hdb & Hwatch & Hlen) HKe]".
    iApply (wp_op_k_core_mcall3 ρ fn_append_learnt_buf m_append_learnt_buf
              (AKInt len) (AKInt 0) (AKInt len) (RKInt db0.(kdb_num_clauses))
              (Ecast Cl2r (Evar len_nm Tint)) (Eint 0 Tint) (Ecast Cl2r (Evar len_nm Tint))
              this kp qfk qs qks
              (len_p |-> primR Tint ql$m (Vint len) **
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt ** dbR kp 1 db0 ** watchR kp 1 w0)
              (Exists (db' : DbData) (w' : WatchData),
                 [| Papp db' w' |] **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt ** dbR kp 1 db' ** watchR kp 1 w' **
                 len_p |-> primR Tint ql$m (Vint len))
              with "[$Hmod $Hk $Hst $Hkst $Hlen $Hplb $Hllb $Hdb $Hwatch HKe]");
      [exact Hth | exact m_append_learnt_buf_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ len_nm len_p ql len _); exact Hll |
       intros K2; apply wp_op_int_ft; exact int_bound_0 |
       intros K3; apply (wp_op_local_int_ft inc_tu ρ len_nm len_p ql len _); exact Hll | |].
    - intros p1 p2 p3 Qm. iIntros "(Hkst & Hp1 & Hp2 & Hp3 & (Hlen & Hplb & Hllb & Hdb & Hwatch) & HQm)".
      iApply (wp_m_append_learnt_buf_inc kp p1 p2 p3 learnt_p qks qpl qa 1 1 1
                N len 0 len elim_fn l_learnt db0 w0 Qm
                HN Hdb Hwwf Hllb Hiblb Hcc Hlc Hlen int_bound_0 Hlen_ib Hvalid
                with "[$Hkst $Hplb $Hllb $Hdb $Hwatch $Hp1 $Hp2 $Hp3 Hlen HQm]").
      iIntros (rp db' w' Hp) "Hkst Hplb Hllb Hdb' Hw' Hp1 Hp2 Hp3 Hrp".
      destruct Hp as (Hd' & Hw' & Hwc' & Hwn' & Hnc' & Hcc' & Hnl' & Hlc' & Hcl' & Hg' & Hr' & Hj' & Hidx' & _ & Hir').
      iApply ("HQm" with "Hp1 Hp2 Hp3 [$Hkst $Hplb $Hllb $Hdb' $Hw' $Hlen] Hrp").
      iPureIntro. unfold Papp.
      exact (conj Hd' (conj Hw' (conj Hwc' (conj Hwn' (conj Hnc' (conj Hcc' (conj Hnl'
               (conj Hlc' (conj Hcl' (conj Hg' (conj Hr' (conj Hj' (conj Hidx' (Hir' eq_refl)))))))))))))).
    - iIntros (ft Hft) "Hk Hst (%db' & %w' & %Hp & Hkst & Hplb & Hllb & Hdb' & Hw' & Hlen)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hplb $Hllb $Hdb' $Hw' $Hlen]");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `this->k->append_learnt_buf(c_len, c_red, c_glue);` (all 3 constants, discarding return): *)
  Lemma wp_stmt_k_append_learnt_consts (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp learnt_p : ptr) (qfk qs qks qpl qa : Qp)
      (N c_len c_red c_glue : Z) (elim_fn : SatModel.var -> bool)
      (l_learnt : list Z) (db0 : DbData) (w0 : WatchData) :
    _this ρ = this ->
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db0 ->
    WatchWF N db0.(kdb_num_clauses) w0 ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    db0.(kdb_num_clauses) < db0.(kdb_clause_cap) ->
    db0.(kdb_num_lits) + c_len <= db0.(kdb_lits_cap) ->
    2 <= c_len <= N + 1 ->
    int_bound c_red ->
    int_bound c_glue ->
    List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
                (take (Z.to_nat c_len) l_learnt) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
    int_arrR qa learnt_p l_learnt **
    dbR kp 1 db0 **
    watchR kp 1 w0 **
    (Forall (db' : DbData) (w' : WatchData),
       [| let cid := db0.(kdb_num_clauses) in
          DbWF N elim_fn db' /\
          WatchWF N db'.(kdb_num_clauses) w' /\
          w'.(kw_watch_cap) = w0.(kw_watch_cap) /\
          w'.(kw_num_watches) <= w0.(kw_num_watches) + 2 /\
          db'.(kdb_num_clauses) = cid + 1 /\
          db'.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
          db'.(kdb_num_lits)    = db0.(kdb_num_lits) + c_len /\
          db'.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
          clause_of_db db' cid  = take (Z.to_nat c_len) l_learnt /\
          z_nth db'.(l_cl_garb) cid 1 = 0 /\
          z_nth db'.(l_cl_red)  cid 1 = c_red /\
          (forall j : Z, 0 <= j < cid ->
             z_nth db'.(l_cl_off)  j 0 = z_nth db0.(l_cl_off)  j 0 /\
             z_nth db'.(l_cl_len)  j 0 = z_nth db0.(l_cl_len)  j 0 /\
             z_nth db'.(l_cl_garb) j 1 = z_nth db0.(l_cl_garb) j 1 /\
             z_nth db'.(l_cl_red)  j 1 = z_nth db0.(l_cl_red)  j 1 /\
             (z_nth db0.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db0 j)) /\
          (forall idx : Z, 0 <= idx < db0.(kdb_num_lits) ->
             db'.(l_db_lits) !! Z.to_nat idx = db0.(l_db_lits) !! Z.to_nat idx) /\
          (c_red <> 0 -> active_irred_clauses db' = active_irred_clauses db0) /\
          (c_red = 0  -> active_irred_clauses db' = active_irred_clauses db0 ++ [take (Z.to_nat c_len) l_learnt]) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR qa learnt_p l_learnt -*
       dbR kp 1 db' -*
       watchR kp 1 w' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_append_learnt_buf, Direct,
                  Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
            k_expr
            [Eint c_len Tint; Eint c_red Tint; Eint c_glue Tint]) :: ss) K.
  Proof.
    intros Hth HN Hdb Hwwf Hllb Hiblb Hcc Hlc Hlen Hred Hglue Hvalid.
    assert (Hlen_ib : int_bound c_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    set (Papp := fun (db' : DbData) (w' : WatchData) =>
      let cid := db0.(kdb_num_clauses) in
      DbWF N elim_fn db' /\
      WatchWF N db'.(kdb_num_clauses) w' /\
      w'.(kw_watch_cap) = w0.(kw_watch_cap) /\
      w'.(kw_num_watches) <= w0.(kw_num_watches) + 2 /\
      db'.(kdb_num_clauses) = cid + 1 /\
      db'.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
      db'.(kdb_num_lits)    = db0.(kdb_num_lits) + c_len /\
      db'.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
      clause_of_db db' cid  = take (Z.to_nat c_len) l_learnt /\
      z_nth db'.(l_cl_garb) cid 1 = 0 /\
      z_nth db'.(l_cl_red)  cid 1 = c_red /\
      (forall j : Z, 0 <= j < cid ->
         z_nth db'.(l_cl_off)  j 0 = z_nth db0.(l_cl_off)  j 0 /\
         z_nth db'.(l_cl_len)  j 0 = z_nth db0.(l_cl_len)  j 0 /\
         z_nth db'.(l_cl_garb) j 1 = z_nth db0.(l_cl_garb) j 1 /\
         z_nth db'.(l_cl_red)  j 1 = z_nth db0.(l_cl_red)  j 1 /\
         (z_nth db0.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db0 j)) /\
      (forall idx : Z, 0 <= idx < db0.(kdb_num_lits) ->
         db'.(l_db_lits) !! Z.to_nat idx = db0.(l_db_lits) !! Z.to_nat idx) /\
      (c_red <> 0 -> active_irred_clauses db' = active_irred_clauses db0) /\
      (c_red = 0  -> active_irred_clauses db' = active_irred_clauses db0 ++ [take (Z.to_nat c_len) l_learnt])).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hdb & Hwatch & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K (Vint db0.(kdb_num_clauses))
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt **
               dbR kp 1 db0 ** watchR kp 1 w0)
              (Exists (db' : DbData) (w' : WatchData),
                 [| Papp db' w' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt **
                 dbR kp 1 db' ** watchR kp 1 w')
              with "[$Hmod $Hk $Hst $Hkst $Hplb $Hllb $Hdb $Hwatch Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%db' & %w' & %Hp & Hk & Hst & Hkst & Hplb & Hllb & Hdb' & Hw')";
       iApply ("Hnext" $! db' w' with "[%] Hk Hst Hkst Hplb Hllb Hdb' Hw'"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hdb & Hwatch) HKe]".
    iApply (wp_op_k_core_mcall3 ρ fn_append_learnt_buf m_append_learnt_buf
              (AKInt c_len) (AKInt c_red) (AKInt c_glue) (RKInt db0.(kdb_num_clauses))
              (Eint c_len Tint) (Eint c_red Tint) (Eint c_glue Tint)
              this kp qfk qs qks
              (kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt ** dbR kp 1 db0 ** watchR kp 1 w0)
              (Exists (db' : DbData) (w' : WatchData),
                 [| Papp db' w' |] **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt ** dbR kp 1 db' ** watchR kp 1 w')
              with "[$Hmod $Hk $Hst $Hkst $Hplb $Hllb $Hdb $Hwatch HKe]");
      [exact Hth | exact m_append_learnt_buf_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply wp_op_int_ft; exact Hlen_ib |
       intros K2; apply wp_op_int_ft; exact Hred |
       intros K3; apply wp_op_int_ft; exact Hglue | |].
    - intros p1 p2 p3 Qm. iIntros "(Hkst & Hp1 & Hp2 & Hp3 & (Hplb & Hllb & Hdb & Hwatch) & HQm)".
      iApply (wp_m_append_learnt_buf_inc kp p1 p2 p3 learnt_p qks qpl qa 1 1 1
                N c_len c_red c_glue elim_fn l_learnt db0 w0 Qm
                HN Hdb Hwwf Hllb Hiblb Hcc Hlc Hlen Hred Hglue Hvalid
                with "[$Hkst $Hplb $Hllb $Hdb $Hwatch $Hp1 $Hp2 $Hp3 HQm]").
      iIntros (rp db' w' Hp) "Hkst Hplb Hllb Hdb' Hw' Hp1 Hp2 Hp3 Hrp".
      iApply ("HQm" with "Hp1 Hp2 Hp3 [$Hkst $Hplb $Hllb $Hdb' $Hw'] Hrp").
      iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%db' & %w' & %Hp & Hkst & Hplb & Hllb & Hdb' & Hw')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hplb $Hllb $Hdb' $Hw']");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `this->k->push_ext_from_learnt(wit_nm, c_len);` *)
  Lemma wp_stmt_k_push_ext_from_learnt_var_const (ρ : region)
      (wit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp wit_p learnt_p : ptr) (qfk qs qks qpl qa qw : Qp)
      (N wit c_len : Z) (l_learnt : list Z) (e0 : ExtData) :
    _this ρ = this ->
    _local ρ wit_nm = wit_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    ExtWF N e0 ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    e0.(ke_num_ext) < e0.(ke_ext_cap) ->
    0 <= c_len <= N + 2 ->
    e0.(ke_num_ext_lits) + c_len <= e0.(ke_ext_lits_cap) ->
    CdclModel.valid_lit_n N wit ->
    List.Forall (CdclModel.valid_lit_n N) (take (Z.to_nat c_len) l_learnt) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
    int_arrR qa learnt_p l_learnt **
    extR kp 1 e0 **
    wit_p |-> primR Tint qw$m (Vint wit) **
    (Forall e' : ExtData,
       [| ExtWF N e' /\
          e'.(ke_num_ext)      = e0.(ke_num_ext) + 1 /\
          e'.(ke_ext_cap)      = e0.(ke_ext_cap) /\
          e'.(ke_num_ext_lits) = e0.(ke_num_ext_lits) + c_len /\
          e'.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
          stk_of_ext e' = (wit, take (Z.to_nat c_len) l_learnt) :: stk_of_ext e0 |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR qa learnt_p l_learnt -*
       extR kp 1 e' -*
       wit_p |-> primR Tint qw$m (Vint wit) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_push_ext_from_learnt, Direct,
                  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            k_expr [Ecast Cl2r (Evar wit_nm Tint); Eint c_len Tint]) :: ss) K.
  Proof.
    intros Hth Hlw HN Hewf Hllb Hiblb Hec Hclen Helc Hwit Hvalid.
    assert (Hclen_ib : int_bound c_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    set (Pext := fun e' : ExtData =>
      ExtWF N e' /\
      e'.(ke_num_ext)      = e0.(ke_num_ext) + 1 /\
      e'.(ke_ext_cap)      = e0.(ke_ext_cap) /\
      e'.(ke_num_ext_lits) = e0.(ke_num_ext_lits) + c_len /\
      e'.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
      stk_of_ext e' = (wit, take (Z.to_nat c_len) l_learnt) :: stk_of_ext e0).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hext & Hwit & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt **
               extR kp 1 e0 ** wit_p |-> primR Tint qw$m (Vint wit))
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt **
                 extR kp 1 e' ** wit_p |-> primR Tint qw$m (Vint wit))
              with "[$Hmod $Hk $Hst $Hkst $Hplb $Hllb $Hext $Hwit Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%e' & %Hp & Hk & Hst & Hkst & Hplb & Hllb & Hext' & Hwit)";
       iApply ("Hnext" $! e' with "[%] Hk Hst Hkst Hplb Hllb Hext' Hwit"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hext & Hwit) HKe]".
    iApply (wp_op_k_core_mcall2 ρ fn_push_ext_from_learnt m_push_ext_from_learnt
              (AKInt wit) (AKInt c_len) RKVoid
              (Ecast Cl2r (Evar wit_nm Tint)) (Eint c_len Tint)
              this kp qfk qs qks
              (wit_p |-> primR Tint qw$m (Vint wit) **
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt ** extR kp 1 e0)
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt ** extR kp 1 e' **
                 wit_p |-> primR Tint qw$m (Vint wit))
              with "[$Hmod $Hk $Hst $Hkst $Hwit $Hplb $Hllb $Hext HKe]");
      [exact Hth | exact m_push_ext_from_learnt_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ wit_nm wit_p qw wit _); exact Hlw |
       intros K2; apply wp_op_int_ft; exact Hclen_ib | |].
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & (Hwit & Hplb & Hllb & Hext) & HQm)".
      iApply (wp_m_push_ext_from_learnt kp p1 p2 learnt_p qks qpl qa 1 1
                N wit c_len l_learnt e0 Qm
                HN Hewf Hllb Hiblb Hec Hclen Helc Hwit Hvalid
                with "[$Hkst $Hplb $Hllb $Hext $Hp1 $Hp2 Hwit HQm]").
      iIntros (rp e' Hp) "Hkst Hplb Hllb Hext' Hp1 Hp2 Hrp".
      iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hplb $Hllb $Hext' $Hwit] Hrp").
      iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%e' & %Hp & Hkst & Hplb & Hllb & Hext' & Hwit)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hplb $Hllb $Hext' $Hwit]");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `this->k->push_ext_clause_cid(wit_nm, cid_nm);` *)
  Lemma wp_stmt_k_push_ext_clause_cid_vars (ρ : region)
      (wit_nm cid_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp wit_p cid_p : ptr) (qfk qs qks qd qw qc : Qp)
      (N wit cid : Z) (elim_fn : SatModel.var -> bool)
      (db0 : DbData) (e0 : ExtData) :
    _this ρ = this ->
    _local ρ wit_nm = wit_p ->
    _local ρ cid_nm = cid_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db0 ->
    ExtWF N e0 ->
    0 <= cid < db0.(kdb_num_clauses) ->
    z_nth db0.(l_cl_garb) cid 1 = 0 ->
    e0.(ke_num_ext) < e0.(ke_ext_cap) ->
    e0.(ke_num_ext_lits) + z_nth db0.(l_cl_len) cid 0 <= e0.(ke_ext_lits_cap) ->
    CdclModel.valid_lit_n N wit ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    dbR kp qd db0 **
    extR kp 1 e0 **
    wit_p |-> primR Tint qw$m (Vint wit) **
    cid_p |-> primR Tint qc$m (Vint cid) **
    (Forall e' : ExtData,
       [| ExtWF N e' /\
          e'.(ke_num_ext)      = e0.(ke_num_ext) + 1 /\
          e'.(ke_ext_cap)      = e0.(ke_ext_cap) /\
          e'.(ke_num_ext_lits) = e0.(ke_num_ext_lits) + z_nth db0.(l_cl_len) cid 0 /\
          e'.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
          stk_of_ext e' = (wit, clause_of_db db0 cid) :: stk_of_ext e0 |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       dbR kp qd db0 -*
       extR kp 1 e' -*
       wit_p |-> primR Tint qw$m (Vint wit) -*
       cid_p |-> primR Tint qc$m (Vint cid) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_push_ext_clause_cid, Direct,
                  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            k_expr [Ecast Cl2r (Evar wit_nm Tint); Ecast Cl2r (Evar cid_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hlw Hlc HN Hdb Hewf Hcid Hg0 Hec Helc Hwit.
    set (Pext := fun e' : ExtData =>
      ExtWF N e' /\
      e'.(ke_num_ext)      = e0.(ke_num_ext) + 1 /\
      e'.(ke_ext_cap)      = e0.(ke_ext_cap) /\
      e'.(ke_num_ext_lits) = e0.(ke_num_ext_lits) + z_nth db0.(l_cl_len) cid 0 /\
      e'.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
      stk_of_ext e' = (wit, clause_of_db db0 cid) :: stk_of_ext e0).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hdb & Hext & Hwit & Hcid & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               dbR kp qd db0 ** extR kp 1 e0 **
               wit_p |-> primR Tint qw$m (Vint wit) **
               cid_p |-> primR Tint qc$m (Vint cid))
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 dbR kp qd db0 ** extR kp 1 e' **
                 wit_p |-> primR Tint qw$m (Vint wit) **
                 cid_p |-> primR Tint qc$m (Vint cid))
              with "[$Hmod $Hk $Hst $Hkst $Hdb $Hext $Hwit $Hcid Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%e' & %Hp & Hk & Hst & Hkst & Hdb & Hext' & Hwit & Hcid)";
       iApply ("Hnext" $! e' with "[%] Hk Hst Hkst Hdb Hext' Hwit Hcid"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hdb & Hext & Hwit & Hcid) HKe]".
    iApply (wp_op_k_core_mcall2 ρ fn_push_ext_clause_cid m_push_ext_clause_cid
              (AKInt wit) (AKInt cid) RKVoid
              (Ecast Cl2r (Evar wit_nm Tint)) (Ecast Cl2r (Evar cid_nm Tint))
              this kp qfk qs qks
              (wit_p |-> primR Tint qw$m (Vint wit) **
               cid_p |-> primR Tint qc$m (Vint cid) **
               dbR kp qd db0 ** extR kp 1 e0)
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 kp |-> structR kernel_cls qks$m **
                 dbR kp qd db0 ** extR kp 1 e' **
                 wit_p |-> primR Tint qw$m (Vint wit) **
                 cid_p |-> primR Tint qc$m (Vint cid))
              with "[$Hmod $Hk $Hst $Hkst $Hwit $Hcid $Hdb $Hext HKe]");
      [exact Hth | exact m_push_ext_clause_cid_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ wit_nm wit_p qw wit _); exact Hlw | | |].
    - intros K2. iIntros "[(Hwit & Hcid & Hdb & Hext) HK2]".
      iApply (wp_op_local_int with "[$Hcid Hwit Hdb Hext HK2]"); [exact Hlc|].
      iIntros "Hcid". iApply ("HK2" with "[%] [$Hwit $Hcid $Hdb $Hext]"); exact (ft_nop_id inc_tu).
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & (Hwit & Hcid & Hdb & Hext) & HQm)".
      iApply (wp_m_push_ext_clause_cid kp p1 p2 qks qd 1 1 N wit cid elim_fn db0 e0 Qm
                HN Hdb Hewf Hcid Hg0 Hec Helc Hwit
                with "[$Hkst $Hdb $Hext $Hp1 $Hp2 Hwit Hcid HQm]").
      iIntros (rp e' Hp) "Hkst Hdb Hext' Hp1 Hp2 Hrp".
      iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hdb $Hext' $Hwit $Hcid] Hrp").
      iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%e' & %Hp & Hkst & Hdb & Hext' & Hwit & Hcid)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hdb $Hext' $Hwit $Hcid]");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `this->fn(b);` (`void` 1-bool-constant call on `IncrementalKernel`, e.g., `build_occ(false)`): *)
  Lemma wp_stmt_inc_mcall1_bool_const_void (ρ : region)
      (fn : obj_name) (m : Method) (b : bool) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (P Qpost : mpred) :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR inc_cls qs$m **
       p1 |-> primR Tbool 1$m (Vbool b) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tbool 1$m (Vbool b) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this; p1] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m ** P **
    (Qpost -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool])))
            (Ethis (Tptr (Tnamed inc_cls))) [Ebool b]) :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & HP & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m ** P) Qpost
              with "[$Hmod $Hst $HP Hnext]");
      [reflexivity | reflexivity | | iExact "Hnext"].
    intros Ke. iIntros "[(#Hmod & Hst & HP) HKe]".
    iApply (wp_op_mcall1_ft inc_tu ρ inc_cls fn m (AKBool b) RKVoid
              (Ebool b) this qs P Qpost Ke
              with "[$Hmod $Hst $HP HKe]");
      [exact cadical_inc_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
       intros K1; apply wp_op_bool_ft | exact Hmwp | iExact "HKe"].
  Qed.

  (** `this->fn(a1_nm, a2_nm);` (`void` 2-local-int call on `IncrementalKernel`, e.g., `subst_equiv(u, w)`): *)
  Lemma wp_stmt_inc_mcall2_vars_void (ρ : region)
      (fn : obj_name) (m : Method) (a1_nm a2_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this p1_loc p2_loc : ptr) (qs q1 q2 : Qp) (z1 z2 : Z) (P Qpost : mpred) :
    _this ρ = this ->
    _local ρ a1_nm = p1_loc ->
    _local ρ a2_nm = p2_loc ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 : ptr) (Qm : ptr -> epred),
       this |-> structR inc_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint z2) **
       (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P) **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint z2) -*
          (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** Qpost) -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this; pa1; pa2] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) **
    p2_loc |-> primR Tint q2$m (Vint z2) ** P **
    (p1_loc |-> primR Tint q1$m (Vint z1) -*
     p2_loc |-> primR Tint q2$m (Vint z2) -*
     Qpost -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            (Ethis (Tptr (Tnamed inc_cls)))
            [Ecast Cl2r (Evar a1_nm Tint); Ecast Cl2r (Evar a2_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hl1 Hl2 Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & Ha1 & Ha2 & HP & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m **
               (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P))
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** Qpost)
              with "[$Hmod $Hst $Ha1 $Ha2 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Ha1 & Ha2 & HQ)"; iApply ("Hnext" with "Ha1 Ha2 HQ")].
    intros Ke. iIntros "[(#Hmod & Hst & Ha1 & Ha2 & HP) HKe]".
    iApply (wp_op_mcall2 inc_tu ρ inc_cls fn m (AKInt z1) (AKInt z2) RKVoid
              (Ecast Cl2r (Evar a1_nm Tint)) (Ecast Cl2r (Evar a2_nm Tint)) this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P)
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** Qpost) Ke
              with "[$Hmod $Hst $Ha1 $Ha2 $HP HKe]");
      [exact cadical_inc_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ a1_nm p1_loc q1 z1 _); exact Hl1 | |
       exact Hmwp | iExact "HKe"].
    intros K2. iIntros "[(Ha1 & Ha2 & HP) HK2]".
    iApply (wp_op_local_int with "[$Ha2 Ha1 HP HK2]"); [exact Hl2|].
    iIntros "Ha2". iApply ("HK2" with "[%] [$Ha1 $Ha2 $HP]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `this->fn(c1, a2_nm, a3_nm);` (`void` const + 2 locals, e.g., `ingest_clause_slice(1, eoff, esz)`): *)
  Lemma wp_stmt_inc_mcall3_const_vars_void (ρ : region)
      (fn : obj_name) (m : Method) (c1 : Z) (a2_nm a3_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this p2_loc p3_loc : ptr) (qs q2 q3 : Qp) (z2 z3 : Z) (P Qpost : mpred) :
    _this ρ = this ->
    int_bound c1 ->
    _local ρ a2_nm = p2_loc ->
    _local ρ a3_nm = p3_loc ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR inc_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint c1) **
       pa2 |-> primR Tint 1$m (Vint z2) **
       pa3 |-> primR Tint 1$m (Vint z3) **
       (p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3) ** P) **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint c1) -*
          pa2 |-> primR Tint 1$m (Vint z2) -*
          pa3 |-> primR Tint 1$m (Vint z3) -*
          (p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3) ** Qpost) -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this; pa1; pa2; pa3] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m **
    p2_loc |-> primR Tint q2$m (Vint z2) **
    p3_loc |-> primR Tint q3$m (Vint z3) ** P **
    (p2_loc |-> primR Tint q2$m (Vint z2) -*
     p3_loc |-> primR Tint q3$m (Vint z3) -*
     Qpost -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint; Tint])))
            (Ethis (Tptr (Tnamed inc_cls)))
            [Eint c1 Tint; Ecast Cl2r (Evar a2_nm Tint); Ecast Cl2r (Evar a3_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hc1 Hl2 Hl3 Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & Ha2 & Ha3 & HP & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m **
               (p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3) ** P))
              (p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3) ** Qpost)
              with "[$Hmod $Hst $Ha2 $Ha3 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Ha2 & Ha3 & HQ)"; iApply ("Hnext" with "Ha2 Ha3 HQ")].
    intros Ke. iIntros "[(#Hmod & Hst & Ha2 & Ha3 & HP) HKe]".
    iApply (wp_op_mcall3 inc_tu ρ inc_cls fn m (AKInt c1) (AKInt z2) (AKInt z3) RKVoid
              (Eint c1 Tint) (Ecast Cl2r (Evar a2_nm Tint)) (Ecast Cl2r (Evar a3_nm Tint)) this qs
              (p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3) ** Qpost) Ke
              with "[$Hmod $Hst $Ha2 $Ha3 $HP HKe]");
      [exact cadical_inc_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply wp_op_int_ft; exact Hc1 |
       intros K2; apply (wp_op_local_int_ft inc_tu ρ a2_nm p2_loc q2 z2 _); exact Hl2 | |
       exact Hmwp | iExact "HKe"].
    intros K3. iIntros "[(Ha2 & Ha3 & HP) HK3]".
    iApply (wp_op_local_int with "[$Ha3 Ha2 HP HK3]"); [exact Hl3|].
    iIntros "Ha3". iApply ("HK3" with "[%] [$Ha2 $Ha3 $HP]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `this->fn(a1_nm, a2_nm, c3);` (`void` 2 locals + const, e.g., `push_tagged_ext_cid(w1, cid, 1)`): *)
  Lemma wp_stmt_inc_mcall3_vars_const_void (ρ : region)
      (fn : obj_name) (m : Method) (a1_nm a2_nm : ident) (c3 : Z)
      (ss : list Stmt) (K : Kpred)
      (this p1_loc p2_loc : ptr) (qs q1 q2 : Qp) (z1 z2 : Z) (P Qpost : mpred) :
    _this ρ = this ->
    _local ρ a1_nm = p1_loc ->
    _local ρ a2_nm = p2_loc ->
    int_bound c3 ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR inc_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint z2) **
       pa3 |-> primR Tint 1$m (Vint c3) **
       (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P) **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint z2) -*
          pa3 |-> primR Tint 1$m (Vint c3) -*
          (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** Qpost) -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this; pa1; pa2; pa3] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) **
    p2_loc |-> primR Tint q2$m (Vint z2) ** P **
    (p1_loc |-> primR Tint q1$m (Vint z1) -*
     p2_loc |-> primR Tint q2$m (Vint z2) -*
     Qpost -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint; Tint])))
            (Ethis (Tptr (Tnamed inc_cls)))
            [Ecast Cl2r (Evar a1_nm Tint); Ecast Cl2r (Evar a2_nm Tint); Eint c3 Tint]) :: ss) K.
  Proof.
    intros Hth Hl1 Hl2 Hc3 Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & Ha1 & Ha2 & HP & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m **
               (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P))
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** Qpost)
              with "[$Hmod $Hst $Ha1 $Ha2 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Ha1 & Ha2 & HQ)"; iApply ("Hnext" with "Ha1 Ha2 HQ")].
    intros Ke. iIntros "[(#Hmod & Hst & Ha1 & Ha2 & HP) HKe]".
    iApply (wp_op_mcall3 inc_tu ρ inc_cls fn m (AKInt z1) (AKInt z2) (AKInt c3) RKVoid
              (Ecast Cl2r (Evar a1_nm Tint)) (Ecast Cl2r (Evar a2_nm Tint)) (Eint c3 Tint) this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P)
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** Qpost) Ke
              with "[$Hmod $Hst $Ha1 $Ha2 $HP HKe]");
      [exact cadical_inc_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ a1_nm p1_loc q1 z1 _); exact Hl1 | |
       intros K3; apply wp_op_int_ft; exact Hc3 |
       exact Hmwp | iExact "HKe"].
    intros K2. iIntros "[(Ha1 & Ha2 & HP) HK2]".
    iApply (wp_op_local_int with "[$Ha2 Ha1 HP HK2]"); [exact Hl2|].
    iIntros "Ha2". iApply ("HK2" with "[%] [$Ha1 $Ha2 $HP]"); exact (ft_nop_id inc_tu).
  Qed.

End IncRestoreSteppers.

(* ========================================================================== *)
(** ** 3. Pure Mathematical Lemmas for Restoration, Occurrence & Substitution *)
(* ========================================================================== *)

Fixpoint sum_slice_lens (lens : list Z) (start cnt : nat) : Z :=
  match cnt with
  | 0%nat => 0
  | S k => z_nth lens (Z.of_nat start) 0 + sum_slice_lens lens (S start) k
  end.

Lemma sum_slice_lens_snoc (lens : list Z) (start cnt : nat) :
  sum_slice_lens lens start (cnt + 1)%nat =
  sum_slice_lens lens start cnt + z_nth lens (Z.of_nat (start + cnt)%nat) 0.
Proof.
  revert start; induction cnt as [|k IH]; intros start; simpl.
  - replace (start + 0)%nat with start by lia; lia.
  - rewrite IH. replace (S start + k)%nat with (start + S k)%nat by lia; lia.
Qed.

Lemma sum_slice_lens_nonneg (lens : list Z) (start cnt : nat) :
  (forall i : Z, Z.of_nat start <= i < Z.of_nat (start + cnt)%nat -> 0 <= z_nth lens i 0) ->
  0 <= sum_slice_lens lens start cnt.
Proof.
  revert start; induction cnt as [|k IH]; intros start Hnn; simpl; [lia|].
  pose proof (Hnn (Z.of_nat start) ltac:(lia)) as H0.
  pose proof (IH (S start) (fun i Hi => Hnn i ltac:(lia))) as Hrest.
  lia.
Qed.

Lemma sum_slice_lens_app (lens : list Z) (s a b : nat) :
  sum_slice_lens lens s (a + b)%nat =
  sum_slice_lens lens s a + sum_slice_lens lens (s + a)%nat b.
Proof.
  revert s; induction a as [|a IH]; intros s; simpl.
  - replace (s + 0)%nat with s by lia; reflexivity.
  - rewrite IH. replace (S s + a)%nat with (s + S a)%nat by lia; lia.
Qed.

Definition sum_orig_lens (io : IncOrigData) : Z :=
  sum_slice_lens io.(l_orig_len) 0 (Z.to_nat io.(io_num_orig_clauses)).

Definition sum_delta_orig_lens (io : IncOrigData) : Z :=
  sum_slice_lens io.(l_orig_len)
    (Z.to_nat io.(io_synced_orig_clauses))
    (Z.to_nat (io.(io_num_orig_clauses) - io.(io_synced_orig_clauses))).

Definition sum_ext_sizes (e : ExtData) : Z :=
  sum_slice_lens e.(l_eszs) 0 (Z.to_nat e.(ke_num_ext)).

(** Arena readiness invariant guaranteed by `IncrementalKernel::host_prepare_arenas()`: *)
Record IncPrepared (idt : IncData) : Prop := {
  iprep_orig_cl   : idt.(id_orig).(io_num_orig_clauses) <= idt.(id_kd).(kd_db).(kdb_clause_cap);
  iprep_orig_lits : sum_orig_lens idt.(id_orig) <= idt.(id_kd).(kd_db).(kdb_lits_cap);
  iprep_orig_w    : 2 * idt.(id_orig).(io_num_orig_clauses) <= idt.(id_kd).(kd_watch).(kw_watch_cap);
  iprep_ext_lits  : sum_ext_sizes idt.(id_kd).(kd_ext) <= MAX_ARENA_CAP;
  iprep_ext_ent   : idt.(id_kd).(kd_ext).(ke_num_ext) <= idt.(id_prot).(ip_ext_ent_cap);
}.

Lemma sum_delta_le_sum_orig (N : Z) (uvar_fn : SatModel.var -> bool) (io : IncOrigData) :
  IncOrigWF N uvar_fn io ->
  0 <= sum_delta_orig_lens io /\
  sum_delta_orig_lens io <= sum_orig_lens io.
Proof.
  intros Hwf.
  pose proof (iowf_sync_bnd _ _ _ Hwf) as Hsb.
  pose proof (iowf_clauses  _ _ _ Hwf) as Hcl.
  unfold sum_orig_lens, sum_delta_orig_lens.
  replace (Z.to_nat io.(io_num_orig_clauses)) with
    (Z.to_nat io.(io_synced_orig_clauses) +
     Z.to_nat (io.(io_num_orig_clauses) - io.(io_synced_orig_clauses)))%nat by lia.
  rewrite sum_slice_lens_app.
  replace (0 + Z.to_nat io.(io_synced_orig_clauses))%nat with
    (Z.to_nat io.(io_synced_orig_clauses)) by lia.
  assert (H0 : 0 <= sum_slice_lens io.(l_orig_len) 0 (Z.to_nat io.(io_synced_orig_clauses))).
  { apply sum_slice_lens_nonneg; intros i Hi.
    destruct (Hcl i ltac:(lia)) as [_ [[Hlen1 _] _]]; lia. }
  assert (H1 : 0 <= sum_slice_lens io.(l_orig_len)
                      (Z.to_nat io.(io_synced_orig_clauses))
                      (Z.to_nat (io.(io_num_orig_clauses) - io.(io_synced_orig_clauses)))).
  { apply sum_slice_lens_nonneg; intros i Hi.
    destruct (Hcl i ltac:(lia)) as [_ [[Hlen1 _] _]]; lia. }
  lia.
Qed.

(** Key bridge: `entails_cnf F_old F_cur` + `PreInprocInv F_old F_cur stk`
    immediately yields `UserStrongPreInprocInv V_user F_old F_cur stk`! *)
Lemma uspi_from_entails_and_pre_inproc
    (V_user : SatModel.var -> bool) (F_old F_cur : SatModel.cnf)
    (stk : list (SatModel.lit * SatModel.clause)) :
  entails_cnf F_old F_cur ->
  InprocessingModel.PreInprocInv F_old F_cur stk ->
  AdvancedInprocModel.UserStrongPreInprocInv V_user F_old F_cur stk.
Proof.
  intros Hent Hpre.
  constructor.
  - intros V HV. exists V. split; [intros u _; reflexivity | exact (Hent V HV)].
  - exact (InprocessingModel.pi_extend_sound _ _ _ Hpre).
Qed.

(** LIFO Witness Stack Entry Lookup Lemma (`stk_of_ext e' = (wit, c) :: stk_of_ext e`): *)
Lemma ext_entries_chron_nth (e : ExtData) (ei : Z) :
  0 <= ei < e.(ke_num_ext) ->
  ext_entries_chron e !! Z.to_nat ei = Some (ext_entry_at e ei).
Proof.
  intros Hei.
  unfold ext_entries_chron.
  rewrite list_lookup_fmap list_lookup_fmap lookup_seq_lt; [|lia].
  simpl. replace (Z.of_nat (Z.to_nat ei)) with ei by lia. reflexivity.
Qed.

Lemma ext_entry_at_from_stk_cons (e0 e' : ExtData) (wit : SatModel.lit) (c : SatModel.clause) :
  0 <= e0.(ke_num_ext) ->
  e'.(ke_num_ext) = e0.(ke_num_ext) + 1 ->
  stk_of_ext e' = (wit, c) :: stk_of_ext e0 ->
  ext_entry_at e' e0.(ke_num_ext) = (wit, c) /\
  (forall ei : Z, 0 <= ei < e0.(ke_num_ext) ->
     ext_entry_at e' ei = ext_entry_at e0 ei).
Proof.
  intros Hge Hne Hstk.
  assert (Hchron : ext_entries_chron e' = ext_entries_chron e0 ++ [(wit, c)]).
  { pose proof (f_equal (@List.rev _) Hstk) as Hrev.
    unfold stk_of_ext in Hrev.
    rewrite List.rev_involutive in Hrev.
    cbn [List.rev] in Hrev.
    rewrite List.rev_involutive in Hrev.
    exact Hrev. }
  assert (Hlen0 : length (ext_entries_chron e0) = Z.to_nat e0.(ke_num_ext)).
  { unfold ext_entries_chron; rewrite !length_map length_seq; reflexivity. }
  split.
  - pose proof (ext_entries_chron_nth e' e0.(ke_num_ext) ltac:(lia)) as Hlk'.
    rewrite Hchron lookup_app_r in Hlk'; [|lia].
    rewrite Hlen0 Nat.sub_diag /= in Hlk'.
    inversion Hlk'; reflexivity.
  - intros ei Hei.
    pose proof (ext_entries_chron_nth e' ei ltac:(lia)) as Hlk'.
    pose proof (ext_entries_chron_nth e0 ei Hei) as Hlk0.
    rewrite Hchron lookup_app_l in Hlk'; [|lia].
    congruence.
Qed.

(** LIFO Equivalence Substitution under `UserStrongPreInprocInv` (`uspi_subst_lifo`): *)
Lemma uspi_subst_lifo
    (V_user : SatModel.var -> bool) (F_orig F_cur : SatModel.cnf)
    (stk : list (SatModel.lit * SatModel.clause)) (v target : Z) :
  0 < v ->
  target <> 0 ->
  SatModel.lit_var target <> v ->
  List.Forall (List.Forall (fun l => l <> 0)) F_cur ->
  SatModel.entails F_cur [v; -target] ->
  SatModel.entails F_cur [-v; target] ->
  AdvancedInprocModel.UserStrongPreInprocInv V_user F_orig F_cur stk ->
  AdvancedInprocModel.UserStrongPreInprocInv V_user F_orig
    (InprocessingModel.subst_cnf v target F_cur)
    ((-v, [-v; target]) :: (v, [v; -target]) :: stk).
Proof.
  intros Hv Htnz Hvar Hnz Hent1 Hent2 Huspi.
  pose proof (AdvancedInprocModel.uspi_implies_pre_inproc _ _ _ _ Huspi) as Hpre.
  pose proof (decompose_subst_lifo_preserves_inv F_orig F_cur stk v target
                Hv Htnz Hvar Hnz Hent1 Hent2 Hpre) as Hpre'.
  pose proof (AdvancedInprocModel.uspi_decompose_subst V_user F_orig F_cur stk v target
                Hv Htnz Hvar Hnz Hent1 Hent2 Huspi) as Huspi_fwd.
  constructor.
  - exact (AdvancedInprocModel.uspi_forward _ _ _ _ Huspi_fwd).
  - exact (InprocessingModel.pi_extend_sound _ _ _ Hpre').
Qed.

Lemma entails_cnf_subst_equiv (F_base F_cur : SatModel.cnf) (v target : Z) :
  0 < v ->
  target <> 0 ->
  entails_cnf F_base F_cur ->
  SatModel.entails F_cur [v; -target] ->
  SatModel.entails F_cur [-v; target] ->
  entails_cnf F_base (InprocessingModel.subst_cnf v target F_cur).
Proof.
  intros Hv Htnz Hent H1 H2 V HV_base.
  pose proof (Hent V HV_base) as HV_cur.
  pose proof (H1 V HV_cur) as Hc1.
  pose proof (H2 V HV_cur) as Hc2.
  assert (Heq_vt : V v = SatModel.eval_lit V target).
  { pose proof (SatModel.eval_lit_neg V target Htnz) as Hnt; unfold SatModel.lit_neg in Hnt.
    assert (Hvv : SatModel.eval_lit V v = V v)
      by (unfold SatModel.eval_lit, SatModel.lit_var;
          replace (0 <? v) with true by lia; replace (Z.abs v) with v by lia; reflexivity).
    assert (Hvnv : SatModel.eval_lit V (-v) = negb (V v))
      by (unfold SatModel.eval_lit, SatModel.lit_var;
          replace (0 <? -v) with false by lia; replace (Z.abs (-v)) with v by lia; reflexivity).
    apply InprocessingModel.eval_clause_b_spec in Hc1.
    apply InprocessingModel.eval_clause_b_spec in Hc2.
    unfold InprocessingModel.eval_clause_b in Hc1, Hc2; simpl in Hc1, Hc2.
    rewrite Hvv Hnt in Hc1; rewrite Hvnv in Hc2.
    destruct (V v), (SatModel.eval_lit V target); simpl in *; congruence. }
  unfold InprocessingModel.subst_cnf, SatModel.sat_cnf in *.
  rewrite List.Forall_forall in HV_cur.
  apply List.Forall_forall; intros d Hd.
  apply in_map_iff in Hd as [c [<- Hc]]; specialize (HV_cur c Hc).
  cbv beta in *.
  unfold SatModel.sat_clause, InprocessingModel.subst_clause in *.
  apply List.Exists_exists in HV_cur as [l [Hl Hevl]].
  apply List.Exists_exists.
  exists (InprocessingModel.subst_lit v target l).
  split; [apply in_map; exact Hl|].
  unfold InprocessingModel.subst_lit.
  destruct (Z.eqb_spec l v) as [-> | Hnev].
  - rewrite -Heq_vt.
    unfold SatModel.eval_lit, SatModel.lit_var in Hevl.
    replace (0 <? v) with true in Hevl by lia; replace (Z.abs v) with v in Hevl by lia; exact Hevl.
  - destruct (Z.eqb_spec l (-v)) as [-> | Hnenv].
    + pose proof (SatModel.eval_lit_neg V target Htnz) as Hnt; unfold SatModel.lit_neg in Hnt.
      rewrite Hnt -Heq_vt.
      unfold SatModel.eval_lit, SatModel.lit_var in Hevl.
      replace (0 <? -v) with false in Hevl by lia; replace (Z.abs (-v)) with v in Hevl by lia; exact Hevl.
    + exact Hevl.
Qed.

(** Reactivating an eliminated variable (`var_elim_buf[v] = 0; eliminated_vars--`)
    preserves `CoreWF` and `DbWF`! *)
Definition core_reactivate_var (c : CoreData) (v : Z) : CoreData :=
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := c.(kc_unsat);
     kc_level           := c.(kc_level);
     kc_trail_sz        := c.(kc_trail_sz);
     kc_propagated      := c.(kc_propagated);
     kc_eliminated_vars := c.(kc_eliminated_vars) - 1;
     p_vals    := c.(p_vals);    l_vals    := c.(l_vals);
     p_vlevel  := c.(p_vlevel);  l_vlevel  := c.(l_vlevel);
     p_vtrail  := c.(p_vtrail);  l_vtrail  := c.(l_vtrail);
     p_vreason := c.(p_vreason); l_vreason := c.(l_vreason);
     p_vphase  := c.(p_vphase);  l_vphase  := c.(l_vphase);
     p_velim   := c.(p_velim);   l_velim   := <[Z.to_nat v := 0]> c.(l_velim);
     p_trail   := c.(p_trail);   l_trail   := c.(l_trail);
     p_control := c.(p_control); l_control := c.(l_control) |}.

Lemma elim_of_core_reactivate (c : CoreData) (v u : Z) :
  1 <= v <= c.(kc_max_var) ->
  Z.of_nat (length c.(l_velim)) = c.(kc_max_var) + 1 ->
  elim_of_core (core_reactivate_var c v) u =
    if Z.eqb u v then false else elim_of_core c u.
Proof.
  intros Hv Hlen.
  unfold elim_of_core, core_reactivate_var; simpl.
  destruct (Z.eq_dec u v) as [-> | Hne].
  - rewrite Z.eqb_refl.
    replace ((1 <=? v) && (v <=? kc_max_var c)) with true by lia.
    rewrite z_nth_insert_eq; [reflexivity | lia].
  - replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    destruct ((1 <=? u) && (u <=? kc_max_var c)) eqn:Hb; [|reflexivity].
    apply andb_true_iff in Hb as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
    rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Lemma filter_point_false_length (f g : nat -> bool) (k : nat) (l : list nat) :
  NoDup l ->
  In k l ->
  f k = true ->
  g k = false ->
  (forall x, In x l -> x <> k -> g x = f x) ->
  (length (filter f l) = S (length (filter g l)))%nat.
Proof.
  intros Hnd Hin Hfk Hgk Hoth.
  symmetry; apply eq_sym.
  exact (filter_point_true_length g f k l Hnd Hin Hgk Hfk (fun x Hx Hne => eq_sym (Hoth x Hx Hne))).
Qed.

Lemma core_reactivate_var_wf (nc : Z) (c : CoreData) (v : Z) :
  CoreWF nc c ->
  1 <= v <= c.(kc_max_var) ->
  elim_of_core c v = true ->
  CoreWF nc (core_reactivate_var c v) /\
  1 <= c.(kc_eliminated_vars) /\
  level0_trail_lits (core_reactivate_var c v) = level0_trail_lits c.
Proof.
  intros Hwf Hv Hel1.
  pose proof (cwf_vars_bnd _ _ Hwf); pose proof (cwf_lvl_bnd _ _ Hwf);
  pose proof (cwf_tsz_bnd _ _ Hwf);  pose proof (cwf_prop_bnd _ _ Hwf);
  pose proof (cwf_elim_bnd _ _ Hwf); pose proof (cwf_sum_bnd _ _ Hwf);
  pose proof (cwf_len_velim _ _ Hwf) as Hlve.
  assert (Hcnt_dec :
    (length (filter (fun vn => elim_of_core c (Z.of_nat vn)) (seq 1 (Z.to_nat c.(kc_max_var)))) =
     S (length (filter (fun vn => elim_of_core (core_reactivate_var c v) (Z.of_nat vn))
                       (seq 1 (Z.to_nat c.(kc_max_var))))))%nat).
  { apply (filter_point_false_length
             (fun vn => elim_of_core c (Z.of_nat vn))
             (fun vn => elim_of_core (core_reactivate_var c v) (Z.of_nat vn))
             (Z.to_nat v) (seq 1 (Z.to_nat c.(kc_max_var)))).
    - apply seq_NoDup.
    - apply in_seq; lia.
    - replace (Z.of_nat (Z.to_nat v)) with v by lia; exact Hel1.
    - rewrite (elim_of_core_reactivate c v _ Hv Hlve).
      replace (Z.of_nat (Z.to_nat v) =? v) with true by lia; reflexivity.
    - intros x Hx Hne.
      rewrite (elim_of_core_reactivate c v _ Hv Hlve).
      replace (Z.of_nat x =? v) with false by (symmetry; apply Z.eqb_neq; lia).
      reflexivity. }
  pose proof (cwf_elim_count _ _ Hwf) as Hec0.
  assert (Hev_ge1 : 1 <= c.(kc_eliminated_vars)) by lia.
  refine (conj _ (conj Hev_ge1 eq_refl)).
  constructor; simpl; try lia;
    try exact (cwf_len_vals _ _ Hwf);
    try exact (cwf_len_vlevel _ _ Hwf);
    try exact (cwf_len_vtrail _ _ Hwf);
    try exact (cwf_len_vreason _ _ Hwf);
    try exact (cwf_len_vphase _ _ Hwf);
    try exact (cwf_len_trail _ _ Hwf);
    try exact (cwf_len_control _ _ Hwf);
    try exact (cwf_ib_vals _ _ Hwf);
    try exact (cwf_ib_vlevel _ _ Hwf);
    try exact (cwf_ib_vtrail _ _ Hwf);
    try exact (cwf_ib_vreason _ _ Hwf);
    try exact (cwf_vreason_0 _ _ Hwf);
    try exact (cwf_ib_vphase _ _ Hwf);
    try exact (cwf_ib_trail _ _ Hwf);
    try exact (cwf_ib_control _ _ Hwf);
    try exact (cwf_vals_sym _ _ Hwf);
    try exact (cwf_unassigned_reason _ _ Hwf);
    try exact (cwf_control_levels _ _ Hwf).
  - rewrite length_insert; exact Hlve.
  - apply Forall_insert_Z; [exact (cwf_ib_velim _ _ Hwf) | left; reflexivity].
  - intros idx Hidx.
    destruct (cwf_trail_entries _ _ Hwf idx Hidx) as [li [He1 [He2 [He3 [He4 [He5 He6]]]]]].
    exists li; refine (conj He1 (conj He2 (conj _ (conj He4 (conj He5 He6))))).
    rewrite (elim_of_core_reactivate c v _ Hv Hlve).
    destruct (Z.eqb_spec (SatModel.lit_var li) v); [reflexivity | exact He3].
  - intros u Hu Hanz.
    destruct (cwf_assigned_on_trail _ _ Hwf u Hu Hanz) as [Helu Hrest].
    split; [|exact Hrest].
    rewrite (elim_of_core_reactivate c v _ Hv Hlve).
    destruct (Z.eqb_spec u v); [reflexivity | exact Helu].
Qed.

Lemma DbWF_mono_elim_false (N : Z) (e1 e2 : SatModel.var -> bool) (db : DbData) :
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

(** Generalized occurrence-list soundness (`IncOccSound include_red`) for `build_occ(bool)`: *)
Definition IncOccSound (include_red : bool) (N : Z) (db : DbData) (o : OccData) : Prop :=
  forall (l cid : Z),
    CdclModel.valid_lit_n N l ->
    In cid (occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
                      (z_nth o.(l_ohead) (CdclModel.model_lit_index l) (-1))) ->
    0 <= cid < db.(kdb_num_clauses) /\
    (z_nth db.(l_cl_garb) cid 1 = 0 ->
       (include_red = false -> z_nth db.(l_cl_red) cid 1 = 0) /\
       In l (clause_of_db db cid)).

Lemma IncOccSound_false_to_OccChainSound (N : Z) (db : DbData) (o : OccData) :
  IncOccSound false N db o ->
  OccChainSound N db o.
Proof.
  intros Hinc l cid Hvl Hin.
  destruct (Hinc l cid Hvl Hin) as [Hb Hact].
  split; [exact Hb|].
  intros Hg0; destruct (Hact Hg0) as [Hr Hin_cl].
  exact (conj (Hr eq_refl) Hin_cl).
Qed.

(* ========================================================================== *)
(** ** 4. Total-Correctness Proofs of `assign_root_unit`,                     *)
(**       `ingest_clause_slice`, & `push_tagged_ext_cid`                      *)
(* ========================================================================== *)

Section SharedIngestAndExtProofs.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (* ------------------------------------------------------------------------ *)
  (** *** 4.1 `IncrementalKernel::assign_root_unit(int lit)`                  *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_assign_root_unit_raw (this kp lit_p : ptr) (qs qfk qks ql : Qp)
      (pu : bool) (nc lit : Z) (c0 : CoreData) (Q : ptr -> epred) :
    CoreWF nc c0 ->
    c0.(kc_level) = 0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) lit ->
    elim_of_core c0 (SatModel.lit_var lit) = false ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu) **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 c0 **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (pu' : bool) (c' : CoreData),
       [| CoreWF nc c' /\
          c'.(kc_max_var) = c0.(kc_max_var) /\
          c'.(kc_level) = 0 /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          (pu = true -> pu' = true /\ c' = c0) /\
          (pu = false -> c0.(kc_unsat) = true -> pu' = true /\ c' = c0) /\
          (pu = false -> c0.(kc_unsat) = false ->
             (assign_of_core c0 lit = -1 /\ pu' = true /\ c' = core_set_unsat_true c0) \/
             (assign_of_core c0 lit = 1  /\ pu' = false /\ c' = c0) \/
             (assign_of_core c0 lit = 0  /\ pu' = false /\ c' = core_assign_lit c0 lit (-1))) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp 1 c' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_assign_root_unit [this; lit_p] Q.
  Proof.
    intros Hcwf Hlvl0 Hvlit Hel0.
    unfold m_inc_assign_root_unit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hpu & Hkst & Hcore & Hlit & HQ)".
    (* `if (perm_unsat) { return; }` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ pu
              (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu) **
               this |-> structR inc_cls qs$m))
      with "Hpu Hst";
      [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
    iSplit.
    - iIntros (Hpu_t) "[Hpu Hst]". subst pu.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp true c0 with "[%] Hst Hk Hpu Hkst Hcore Hlit Hrp").
      split; [exact Hcwf|].
      split; [reflexivity | split; [exact Hlvl0 | split; [reflexivity | split; [intros; reflexivity |]]]].
      split; [intros _; exact (conj eq_refl eq_refl) | split; intros Hbad; discriminate].
    - iIntros (Hpu_f) "[Hpu Hst]". subst pu.
      (* `bool ku = k->unsat;` *)
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hku & Hcore_rest)".
      iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
      iIntros (ku_p) "Hk Hst Hkst Hku Hku_l".
      (* `if (ku) { perm_unsat = true; return; }` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ c0.(kc_unsat)
                (ku_p |-> primR Tbool 1$m (Vbool c0.(kc_unsat))))
        with "Hku_l";
        [intros ?; apply wp_op_local_bool_only; reflexivity |].
      iSplit.
      + iIntros (Hku_t) "Hku_l".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_bool_elim ku_p c0.(kc_unsat)); [exact Logic.I | iFrame "Hku_l"].
        iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
        iApply ("HQ" $! rp true c0 with "[%] Hst Hk Hpu Hkst [$Hm $Hku $Hcore_rest] Hlit Hrp").
        split; [exact Hcwf|].
        split; [reflexivity | split; [exact Hlvl0 | split; [reflexivity | split; [intros; reflexivity |]]]].
        split; [intros Hbad; discriminate | split; [intros _ _; exact (conj eq_refl eq_refl) |
                intros _ Hbad; congruence]].
      + iIntros (Hnu0) "Hku_l".
        iAssert (coreR kp 1 c0) with "[Hm Hku Hcore_rest]" as "Hcore".
        { unfold coreR; iFrame. }
        (* `int cur = k->val(lit);` *)
        iStep wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hlit";
          [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hvlit |].
        iIntros (cur_p) "Hk Hst Hkst Hcore Hlit Hcur".
        set (cur := assign_of_core c0 lit).
        destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [Hcur_3 _]; fold cur in Hcur_3.
        assert (Hcur_ib : int_bound cur) by (unfold int_bound; lia).
        (* `if (cur < 0) { perm_unsat = true; k->unsat = true; } else if (cur == 0) { k->assign_lit(lit, -1); }` *)
        iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ (bool_decide (cur < 0))
                  (cur_p |-> primR Tint 1$m (Vint cur)))
          with "Hcur";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hcur_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hlt0) "Hcur". apply bool_decide_eq_true in Hlt0.
          assert (Hcur_m1 : cur = -1) by lia.
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
          iEval (unfold coreR) in "Hcore".
          iDestruct "Hcore" as "(Hm & Hku & Hcore_rest)".
          iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hku";
            [reflexivity|]; iIntros "Hk Hst Hkst Hku".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
          iApply (Kdel_bool_elim ku_p c0.(kc_unsat)); [exact Logic.I | iFrame "Hku_l"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          assert (Hcwf_u : CoreWF nc (core_set_unsat_true c0))
            by (destruct Hcwf; constructor; simpl; assumption).
          iApply ("HQ" $! rp true (core_set_unsat_true c0)
                    with "[%] Hst Hk Hpu Hkst [Hm Hku Hcore_rest] Hlit Hrp");
            [|unfold coreR; simpl; iFrame].
          split; [exact Hcwf_u|].
          split; [reflexivity | split; [exact Hlvl0 | split; [reflexivity | split; [intros; reflexivity |]]]].
          split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
          intros _ _; left; exact (conj Hcur_m1 (conj eq_refl eq_refl)).
        * iIntros (Hge0) "Hcur". apply bool_decide_eq_false in Hge0.
          iStep (wp_if_then_r_inc _ _ _ [] _ (bool_decide (cur = 0))
                    (cur_p |-> primR Tint 1$m (Vint cur)))
            with "Hcur";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hcur_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Heq0) "Hcur". apply bool_decide_eq_true in Heq0.
             iStep wp_stmt_k_assign_lit_neg1 with "Hmod Hk Hst Hkst Hcore Hlit";
               [reflexivity | reflexivity | exact Hcwf | exact Hvlit | exact Hel0 | exact Heq0 |].
             iIntros "Hk Hst Hkst Hcore Hlit".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
             iApply (Kdel_bool_elim ku_p c0.(kc_unsat)); [exact Logic.I | iFrame "Hku_l"].
             iApply Kmeth_void_direct. iIntros (rp) "Hrp".
             pose proof (core_assign_lit_wf nc c0 lit (-1) Hcwf Hvlit Hel0 Heq0 (or_introl eq_refl)) as Hcwf'.
             iApply ("HQ" $! rp false (core_assign_lit c0 lit (-1))
                       with "[%] Hst Hk Hpu Hkst Hcore Hlit Hrp").
             split; [exact Hcwf'|].
             split; [reflexivity | split; [exact Hlvl0 | split; [reflexivity | split; [intros; reflexivity |]]]].
             split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
             intros _ _; right; right; exact (conj Heq0 (conj eq_refl eq_refl)).
          -- iIntros (Hne0) "Hcur". apply bool_decide_eq_false in Hne0.
             assert (Hcur_1 : cur = 1) by lia.
             iApply wp_block_nil.
             iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
             iApply (Kdel_bool_elim ku_p c0.(kc_unsat)); [exact Logic.I | iFrame "Hku_l"].
             iApply Kmeth_void_direct. iIntros (rp) "Hrp".
             iApply ("HQ" $! rp false c0 with "[%] Hst Hk Hpu Hkst Hcore Hlit Hrp").
             split; [exact Hcwf|].
             split; [reflexivity | split; [exact Hlvl0 | split; [reflexivity | split; [intros; reflexivity |]]]].
             split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
             intros _ _; right; left; exact (conj Hcur_1 (conj eq_refl eq_refl)).
  Qed.

  (** Active-invariant corollary when `[lit]` is entailed by `F_irred_of idt.(id_kd)`
      at decision level `0` (used across all 14 preprocessing/inprocessing passes!): *)
  Lemma level0_assign_unit_preserves_kernel_inv
      (F_orig : SatModel.cnf) (kd0 : KernelData) (u : Z) :
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_unsat) = false ->
    kd0.(kd_core).(kc_level) = 0 ->
    CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) u ->
    elim_of_core kd0.(kd_core) (SatModel.lit_var u) = false ->
    assign_of_core kd0.(kd_core) u = 0 ->
    SatModel.entails (F_irred_of kd0) [u] ->
    let c' := core_assign_lit kd0.(kd_core) u (-1) in
    let kd' := {| kd_core  := c';
                  kd_heur  := kd0.(kd_heur);
                  kd_db    := kd0.(kd_db);
                  kd_watch := kd0.(kd_watch);
                  kd_occ   := kd0.(kd_occ);
                  kd_ext   := kd0.(kd_ext) |} in
    KernelInv F_orig kd' /\
    InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd').
  Proof.
    intros Hinv Hnu Hlvl0 Hvu Helu Ha0 Hent_u c' kd'.
    set (c := kd0.(kd_core)) in *.
    set (db := kd0.(kd_db)) in *.
    set (N := c.(kc_max_var)) in *.
    pose proof (kinv_core F_orig kd0 Hinv) as Hcwf; fold c db in Hcwf.
    pose proof (core_assign_lit_wf db.(kdb_num_clauses) c u (-1) Hcwf Hvu Helu Ha0 (or_introl eq_refl)) as Hcwf'; fold c' in Hcwf'.
    pose proof (cwf_unassigned_room _ _ _ Hcwf Hvu Helu Ha0) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
    pose proof (cwf_len_vlevel _ _ Hcwf); pose proof (cwf_vars_bnd _ _ Hcwf);
    pose proof (CdclModel.valid_lit_n_var _ _ Hvu).
    destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre [Hdb_ent _]].
    assert (Htr_c' : trail_list c' = trail_list c ++ [u]).
    { unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c + 1)) with (S (Z.to_nat (kc_trail_sz c))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c) := u]> (l_trail c))
                 (Z.to_nat (kc_trail_sz c)) u);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    assert (Hl0_c' : level0_trail_lits c' = level0_trail_lits c ++ [u]).
    { unfold level0_trail_lits; rewrite Htr_c' filter_app; cbn [List.filter].
      assert (Hlvl_u : vlevel_of_core c' (SatModel.lit_var u) = 0).
      { unfold vlevel_of_core, c', core_assign_lit; simpl; fold N.
        replace ((1 <=? SatModel.lit_var u) && (SatModel.lit_var u <=? N)) with true by lia.
        change (Z.abs u) with (SatModel.lit_var u); rewrite z_nth_insert_eq; unfold N in *; lia. }
      rewrite Hlvl_u Z.eqb_refl; f_equal.
      apply filter_ext_in; intros x Hx.
      unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
      destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
        as [li [Hli [Hvli [_ [Hali _]]]]].
      rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
      assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var u).
      { intros Heq; destruct (cwf_vals_sym _ _ Hcwf x Hvli) as [_ Hsyx];
          destruct (cwf_vals_sym _ _ Hcwf u Hvu) as [_ Hsyu];
          unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvu;
          assert (Hx_pm : x = u \/ x = -u) by lia;
          destruct Hx_pm as [-> | ->]; [lia | replace (- - u) with u in Hsyx by lia; lia]. }
      pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
      unfold vlevel_of_core, c', core_assign_lit; simpl; fold N.
      replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
      change (Z.abs u) with (SatModel.lit_var u); rewrite z_nth_insert_ne; [reflexivity | unfold N in *; lia..]. }
    assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
    { intros V; unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf; simpl.
      rewrite Hl0_c' map_app !Forall_app.
      split.
      - intros [HV_u HV_irr].
        pose proof (Hent_u V (proj2 (Forall_app _ _ _) (conj HV_u HV_irr))) as Hsu.
        refine (conj (conj HV_u _) HV_irr); constructor; [exact Hsu | constructor].
      - intros [[HV_u _] HV_irr]; exact (conj HV_u HV_irr). }
    split; [|exact Hequiv].
    constructor; simpl;
      [exact Hcwf' | exact (kinv_heur F_orig kd0 Hinv) | exact (kinv_db F_orig kd0 Hinv) |
       exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
       exact (kinv_ext F_orig kd0 Hinv) |].
    constructor; simpl.
    - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
    - intros _.
      split; [exact (InprocessingModel.equiv_cnf_preserves_inv _ _ _ _ Hpre Hequiv) | split].
      + intros j Hj Hgj V HV'; apply (Hdb_ent j Hj Hgj V), (proj2 (Hequiv V)), HV'.
      + exact (reason_inv_level0 kd' Hcwf' Hlvl0).
  Qed.

  Theorem wp_inc_assign_root_unit_active (this lit_p : ptr) (ql : Qp)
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
       [| idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_kd).(kd_core).(kc_level) = 0 /\
          idt'.(id_ctrl).(ic_assump_level) = 0 /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_db)    = idt.(id_kd).(kd_db) /\
          idt'.(id_kd).(kd_occ)   = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)   = idt.(id_kd).(kd_ext) /\
          (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v = elim_of_core idt.(id_kd).(kd_core) v) |] -*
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
    iIntros (rp pu' c' (Hcwf' & Hmv' & Hlvl' & Hev' & Hel' & Hpu1 & Hpu2 & Hpu3))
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
    assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
    { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu0.
      - destruct (Hpu1 eq_refl) as [-> ->].
        assert (Hidt_eq : idt' = idt).
        { unfold idt', ic', kd'; destruct idt as [ic io ip iq sc [c h db w o e]];
            destruct ic; simpl in *; subst; reflexivity. }
        rewrite Hidt_eq; exact Hact.
      - destruct (idt.(id_kd).(kd_core).(kc_unsat)) eqn:Hku0.
        + destruct (Hpu2 eq_refl eq_refl) as [-> ->].
          unfold F_kernel_active in Hkinv0; rewrite Hpu0 in Hkinv0.
          pose proof (ksi_unsat _ _ (kinv_sem _ _ Hkinv0) Hku0) as Huns_fin.
          pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0) as Heq_add.
          assert (Huns_add : SatModel.unsatisfiable F_Added).
          { intros [V HV]; apply Huns_fin; exists V; exact (proj1 (Heq_add V) HV). }
          assert (Hicwf' : IncCtrlWF (kc_max_var (kd_core (id_kd idt))) ic')
            by (destruct (iai_ctrl _ _ _ _ Hact); constructor; simpl; assumption).
          constructor; simpl;
            try exact (iai_synced _ _ _ _ Hact);
            try exact (iai_al_bnd _ _ _ _ Hact);
            try exact Hicwf';
            try exact (iai_orig _ _ _ _ Hact);
            try exact (iai_prot _ _ _ _ Hact);
            try exact (iai_query _ _ _ _ Hact);
            try exact (iai_scratch _ _ _ _ Hact);
            try exact (iai_abuf_sem _ _ _ _ Hact);
            try exact (iai_cbld_sem _ _ _ _ Hact).
          * unfold F_kernel_active; simpl.
            assert (Hkd_eq : kd' = kd_set_unsat idt.(id_kd)).
            { unfold kd', kd_set_unsat, core_set_unsat.
              destruct (idt.(id_kd).(kd_core)); simpl in *; subst; reflexivity. }
            rewrite Hkd_eq.
            exact (KernelInv_set_unsat_singleton_nil _ _ Hkinv0).
          * intros _; exact Hku0.
          * split; [intros _; exact Huns_add | intros Hbad; discriminate].
          * destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
            refine (conj Hp1 (conj (fun Hbad => _) (conj Hp3 (conj Hp4 Hp5)))); discriminate.
          * intros d Hd; lia.
          * simpl; intros Hbad; lia.
          * intros Hbad; discriminate.
          * intros Hbad; discriminate.
        + destruct (Hpu3 eq_refl eq_refl) as [[Ha_m1 [-> ->]] | [[Ha_1 [-> ->]] | [Ha_0 [-> ->]]]].
          * (* `assign_of_core c0 lit = -1` -> UNSAT! *)
            unfold F_kernel_active in Hkinv0; rewrite Hpu0 in Hkinv0.
            pose proof (entailed_unit_falsified_level0_unsat _ _ lit Hkinv0 Hku0 Hlvl0 Hvlit Ha_m1
                          (Hent eq_refl eq_refl)) as Huns_fin.
            pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0) as Heq_add.
            assert (Huns_add : SatModel.unsatisfiable F_Added).
            { intros [V HV]; apply Huns_fin; exists V; exact (proj1 (Heq_add V) HV). }
            assert (Hicwf' : IncCtrlWF (kc_max_var (kd_core (id_kd idt))) ic')
              by (destruct (iai_ctrl _ _ _ _ Hact); constructor; simpl; assumption).
            constructor; simpl;
              try exact (iai_synced _ _ _ _ Hact);
              try exact (iai_al_bnd _ _ _ _ Hact);
              try exact Hicwf';
              try exact (iai_orig _ _ _ _ Hact);
              try exact (iai_prot _ _ _ _ Hact);
              try exact (iai_query _ _ _ _ Hact);
              try exact (iai_scratch _ _ _ _ Hact);
              try exact (iai_abuf_sem _ _ _ _ Hact);
              try exact (iai_cbld_sem _ _ _ _ Hact).
            -- unfold F_kernel_active; simpl.
               exact (KernelInv_set_unsat_singleton_nil _ _ Hkinv0).
            -- intros _; reflexivity.
            -- split; [intros _; exact Huns_add | intros Hbad; discriminate].
            -- destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
               refine (conj Hp1 (conj (fun Hbad => _) (conj Hp3 (conj Hp4 Hp5)))); discriminate.
            -- intros d Hd; lia.
            -- simpl; intros Hbad; lia.
            -- intros Hbad; discriminate.
            -- intros Hbad; discriminate.
          * (* `assign_of_core c0 lit = 1` -> identity! *)
            assert (Hidt_eq : idt' = idt).
            { unfold idt', ic', kd'; destruct idt as [ic io ip iq sc [c h db w o e]];
                destruct ic; simpl in *; subst; reflexivity. }
            rewrite Hidt_eq; exact Hact.
          * (* `assign_of_core c0 lit = 0` -> `core_assign_lit c0 lit (-1)`! *)
            unfold F_kernel_active in Hkinv0; rewrite Hpu0 in Hkinv0.
            destruct (level0_assign_unit_preserves_kernel_inv
                        (F_finalized_of idt.(id_orig)) idt.(id_kd) lit
                        Hkinv0 Hku0 Hlvl0 Hvlit Hel0 Ha_0 (Hent eq_refl eq_refl))
              as [Hkinv' Hequiv'].
            assert (Hicwf' : IncCtrlWF (kc_max_var (kd_core (id_kd idt))) ic')
              by (destruct (iai_ctrl _ _ _ _ Hact); constructor; simpl; assumption).
            constructor; simpl;
              try exact (iai_synced _ _ _ _ Hact);
              try exact (iai_al_bnd _ _ _ _ Hact);
              try exact Hicwf';
              try exact (iai_orig _ _ _ _ Hact);
              try exact (iai_prot _ _ _ _ Hact);
              try exact (iai_query _ _ _ _ Hact);
              try exact (iai_scratch _ _ _ _ Hact);
              try exact (iai_abuf_sem _ _ _ _ Hact);
              try exact (iai_cbld_sem _ _ _ _ Hact).
            -- unfold F_kernel_active; simpl; exact Hkinv'.
            -- intros Hbad; discriminate.
            -- split; [intros Hbad; discriminate | intros _; exact (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0)].
            -- destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
               refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
               intros _ _ v Hv Hpv; rewrite (Hel' v); exact (Hp2 Hpu0 Hku0 v Hv Hpv).
            -- intros d Hd; lia.
            -- simpl; intros Hbad; lia.
            -- intros _ _ Hpos.
               destruct (iai_uspi_protected _ _ _ _ Hact Hpu0 Hku0 Hpos) as [Huspi0 Haw0].
               split; [exact (AdvancedInprocModel.uspi_equiv_cnf _ _ _ _ _ Huspi0 Hequiv') | exact Haw0].
            -- intros _ _ Hirr.
               destruct (iai_restore_sem _ _ _ _ Hact Hpu0 Hku0 Hirr) as [Hent_f0 Hext_f0].
               split; [intros V HV; exact (proj1 (Hequiv' V) (Hent_f0 V HV)) | exact Hext_f0]. }
    iApply ("HQ" $! rp idt' with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext] Hlit Hrp").
    - exact (conj Hmv' (conj Hlvl' (conj Hal0 (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Hel')))))))))).
    - unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame.
      iPureIntro; exact Hact'.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 4.2 `IncrementalKernel::ingest_clause_slice(int, int, int)`         *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_ingest_clause_slice (this kp src_p off_p len_p : ptr)
      (qs qfk qks qpo qo qpe qe qpl qsrc qoff qlen : Qp)
      (pu : bool) (N src_kind off len : Z)
      (orig_p elits_p learnt_p : ptr)
      (l_orig_lits l_elits l_learnt : list Z)
      (c0 : CoreData) (db0 : DbData) (w0 : WatchData)
      (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    c0.(kc_max_var) = N ->
    CoreWF db0.(kdb_num_clauses) c0 ->
    c0.(kc_level) = 0 ->
    DbWF N (elim_of_core c0) db0 ->
    WatchWF N db0.(kdb_num_clauses) w0 ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    (src_kind = 0 \/ src_kind = 1) ->
    0 <= off ->
    0 <= len <= N + 2 ->
    off + len <= Z.of_nat (length (if Z.eqb src_kind 0 then l_orig_lits else l_elits)) ->
    Z.of_nat (length (if Z.eqb src_kind 0 then l_orig_lits else l_elits)) <= MAX_ARENA_CAP ->
    let cl_in := z_slice (if Z.eqb src_kind 0 then l_orig_lits else l_elits) off len in
    List.Forall (fun l => CdclModel.valid_lit_n N l /\
                          elim_of_core c0 (SatModel.lit_var l) = false) cl_in ->
    (src_kind = 0 -> NoDup (map SatModel.lit_var cl_in)) ->
    db0.(kdb_num_clauses) + 1 <= db0.(kdb_clause_cap) ->
    db0.(kdb_num_lits) + len <= db0.(kdb_lits_cap) ->
    w0.(kw_num_watches) + 2 <= w0.(kw_watch_cap) ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu) **
    this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qpo$m (Vptr orig_p) **
    int_arrR qo orig_p l_orig_lits **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) qpe$m (Vptr elits_p) **
    int_arrR qe elits_p l_elits **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
    int_arrR 1 learnt_p l_learnt **
    coreR kp 1 c0 **
    dbR kp 1 db0 **
    watchR kp 1 w0 **
    src_p |-> primR Tint qsrc$m (Vint src_kind) **
    off_p |-> primR Tint qoff$m (Vint off) **
    len_p |-> primR Tint qlen$m (Vint len) **
    (Forall (rp : ptr) (pu' : bool) (l_learnt' : list Z)
            (c' : CoreData) (db' : DbData) (w' : WatchData),
       [| CoreWF db'.(kdb_num_clauses) c' /\
          c'.(kc_max_var) = N /\
          c'.(kc_level) = 0 /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          DbWF N (elim_of_core c') db' /\
          WatchWF N db'.(kdb_num_clauses) w' /\
          Z.of_nat (length l_learnt') = N + 2 /\
          List.Forall int_bound l_learnt' /\
          db'.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
          db'.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
          w'.(kw_watch_cap)    = w0.(kw_watch_cap) /\
          db'.(kdb_num_clauses) <= db0.(kdb_num_clauses) + 1 /\
          db'.(kdb_num_lits)    <= db0.(kdb_num_lits) + len /\
          w'.(kw_num_watches)   <= w0.(kw_num_watches) + 2 /\
          (forall j : Z, 0 <= j < db'.(kdb_num_clauses) ->
             z_nth db'.(l_cl_garb) j 1 = 0 ->
             (j < db0.(kdb_num_clauses) /\ z_nth db0.(l_cl_garb) j 1 = 0 /\
              z_nth db'.(l_cl_red) j 1 = z_nth db0.(l_cl_red) j 1 /\
              clause_of_db db' j = clause_of_db db0 j) \/
             (j = db0.(kdb_num_clauses) /\ z_nth db'.(l_cl_red) j 1 = 0)) /\
          (pu = true -> pu' = true /\ c' = c0) /\
          (pu = false -> c0.(kc_unsat) = true -> pu' = true /\ c' = c0) /\
          (pu = false -> c0.(kc_unsat) = false ->
             (pu' = true <-> c'.(kc_unsat) = true) /\
             let F0 := level0_unit_clauses c0 ++ active_irred_clauses db0 in
             let F' := level0_unit_clauses c' ++ active_irred_clauses db' in
             (pu' = true /\ SatModel.unsatisfiable (F0 ++ [cl_in])) \/
             (pu' = false /\ InprocessingModel.equiv_cnf (F0 ++ [cl_in]) F')) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') -*
       this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qpo$m (Vptr orig_p) -*
       int_arrR qo orig_p l_orig_lits -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) qpe$m (Vptr elits_p) -*
       int_arrR qe elits_p l_elits -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p l_learnt' -*
       coreR kp 1 c' -*
       dbR kp 1 db' -*
       watchR kp 1 w' -*
       src_p |-> primR Tint qsrc$m (Vint src_kind) -*
       off_p |-> primR Tint qoff$m (Vint off) -*
       len_p |-> primR Tint qlen$m (Vint len) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_ingest_clause_slice [this; src_p; off_p; len_p] Q.
  Proof.
    intros HN Hmv_eq Hcwf Hlvl0 Hdb Hwwf Hllb Hiblb Hsk Hoff Hlen Hend Hcap_arr
           cl_in Hcl_v Hcanon Hrem_c Hrem_l Hrem_w.
    subst N; set (N := c0.(kc_max_var)) in *.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hccb.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb) as Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb) as Hlcb.
    pose proof (wwf_cnt_bnd   _ _ _ Hwwf) as Hnw_b.
    pose proof (wwf_cap_bnd   _ _ _ Hwwf) as Hwcb.
    assert (Hsk_ib  : int_bound src_kind) by (unfold int_bound; lia).
    assert (Hoff_ib : int_bound off)      by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hlen_ib : int_bound len)      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hid_nc  : db0.(kdb_num_clauses) <= db0.(kdb_num_clauses) + 1) by lia.
    assert (Hid_nl  : db0.(kdb_num_lits)    <= db0.(kdb_num_lits) + len)  by lia.
    assert (Hid_nw  : w0.(kw_num_watches)   <= w0.(kw_num_watches) + 2)   by lia.
    set (PostP := fun (pu' : bool) (lb' : list Z) (c' : CoreData) (db' : DbData) (w' : WatchData) =>
      CoreWF db'.(kdb_num_clauses) c' /\
      c'.(kc_max_var) = N /\
      c'.(kc_level) = 0 /\
      c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
      (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
      DbWF N (elim_of_core c') db' /\
      WatchWF N db'.(kdb_num_clauses) w' /\
      Z.of_nat (length lb') = N + 2 /\
      List.Forall int_bound lb' /\
      db'.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
      db'.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
      w'.(kw_watch_cap)    = w0.(kw_watch_cap) /\
      db'.(kdb_num_clauses) <= db0.(kdb_num_clauses) + 1 /\
      db'.(kdb_num_lits)    <= db0.(kdb_num_lits) + len /\
      w'.(kw_num_watches)   <= w0.(kw_num_watches) + 2 /\
      (forall j : Z, 0 <= j < db'.(kdb_num_clauses) ->
         z_nth db'.(l_cl_garb) j 1 = 0 ->
         (j < db0.(kdb_num_clauses) /\ z_nth db0.(l_cl_garb) j 1 = 0 /\
          z_nth db'.(l_cl_red) j 1 = z_nth db0.(l_cl_red) j 1 /\
          clause_of_db db' j = clause_of_db db0 j) \/
         (j = db0.(kdb_num_clauses) /\ z_nth db'.(l_cl_red) j 1 = 0)) /\
      (pu = true -> pu' = true /\ c' = c0) /\
      (pu = false -> c0.(kc_unsat) = true -> pu' = true /\ c' = c0) /\
      (pu = false -> c0.(kc_unsat) = false ->
         (pu' = true <-> c'.(kc_unsat) = true) /\
         let F0 := level0_unit_clauses c0 ++ active_irred_clauses db0 in
         let F' := level0_unit_clauses c' ++ active_irred_clauses db' in
         (pu' = true /\ SatModel.unsatisfiable (F0 ++ [cl_in])) \/
         (pu' = false /\ InprocessingModel.equiv_cnf (F0 ++ [cl_in]) F'))).
    unfold m_inc_ingest_clause_slice.
    apply wp_method_block3 with (ak1 := AKInt src_kind) (ak2 := AKInt off) (ak3 := AKInt len); [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hpu & Hpo & Hao & Hkst & Hpe & Hae & Hplb & Halb & Hcore & Hdb & Hwatch & Hsrc & Hoff & Hlen & HQ)".
    (* `if (perm_unsat) { return; }` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ pu
              (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu) **
               this |-> structR inc_cls qs$m))
      with "Hpu Hst";
      [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
    iSplit.
    - iIntros (Hpu_t) "[Hpu Hst]". subst pu.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp true l_learnt c0 db0 w0
                with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb Hwatch Hsrc Hoff Hlen Hrp").
      unfold PostP.
      refine (conj Hcwf (conj eq_refl (conj Hlvl0 (conj eq_refl (conj (fun _ => eq_refl)
               (conj Hdb (conj Hwwf (conj Hllb (conj Hiblb (conj eq_refl (conj eq_refl (conj eq_refl
               (conj Hid_nc (conj Hid_nl (conj Hid_nw (conj _ _)))))))))))))))).
      + intros j Hj Hg; left; exact (conj (proj2 Hj) (conj Hg (conj eq_refl eq_refl))).
      + split; [intros _; exact (conj eq_refl eq_refl) | split; intros Hbad; discriminate].
    - iIntros (Hpu_f) "[Hpu Hst]". subst pu.
      (* `bool ku = k->unsat;` *)
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hku & Hcore_rest)".
      iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
      iIntros (ku_p) "Hk Hst Hkst Hku Hku_l".
      (* `if (ku) { perm_unsat = true; return; }` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ c0.(kc_unsat)
                (ku_p |-> primR Tbool 1$m (Vbool c0.(kc_unsat))))
        with "Hku_l";
        [intros ?; apply wp_op_local_bool_only; reflexivity |].
      iSplit.
      + iIntros (Hku_t) "Hku_l".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_bool_elim ku_p c0.(kc_unsat)); [exact Logic.I | iFrame "Hku_l"].
        iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
        iApply ("HQ" $! rp true l_learnt c0 db0 w0
                  with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb [$Hm $Hku $Hcore_rest] Hdb Hwatch Hsrc Hoff Hlen Hrp").
        unfold PostP.
        refine (conj Hcwf (conj eq_refl (conj Hlvl0 (conj eq_refl (conj (fun _ => eq_refl)
                 (conj Hdb (conj Hwwf (conj Hllb (conj Hiblb (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj Hid_nc (conj Hid_nl (conj Hid_nw (conj _ _)))))))))))))))).
        * intros j Hj Hg; left; exact (conj (proj2 Hj) (conj Hg (conj eq_refl eq_refl))).
        * split; [intros Hbad; discriminate | split; [intros _ _; exact (conj eq_refl eq_refl) |
                  intros _ Hbad; congruence]].
      + iIntros (Hnu0) "Hku_l".
        iAssert (coreR kp 1 c0) with "[Hm Hku Hcore_rest]" as "Hcore".
        { unfold coreR; iFrame. }
        set (F0 := level0_unit_clauses c0 ++ active_irred_clauses db0).
        assert (Hid_sat_equiv : forall lb_cur : list Z,
          Z.of_nat (length lb_cur) = N + 2 ->
          List.Forall int_bound lb_cur ->
          (forall V, SatModel.sat_cnf V F0 -> SatModel.sat_clause V cl_in) ->
          PostP false lb_cur c0 db0 w0).
        { intros lb_cur Hllbc Hiblbc Hsat_cl.
          unfold PostP.
          refine (conj Hcwf (conj eq_refl (conj Hlvl0 (conj eq_refl (conj (fun _ => eq_refl)
                   (conj Hdb (conj Hwwf (conj Hllbc (conj Hiblbc (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj Hid_nc (conj Hid_nl (conj Hid_nw (conj _ _)))))))))))))))).
          - intros j Hj Hg; left; exact (conj (proj2 Hj) (conj Hg (conj eq_refl eq_refl))).
          - split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
            intros _ _.
            split; [split; [discriminate | rewrite Hnu0; discriminate] | right].
            split; [reflexivity|].
            intros V; unfold SatModel.sat_cnf; rewrite Forall_app; fold F0.
            split.
            + intros [HV0 _]; exact HV0.
            + intros HV0; refine (conj HV0 _); constructor; [exact (Hsat_cl V HV0) | constructor]. }
        (* `int rlen = 0; int i = 0;` *)
        iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (rlen_p) "Hrlen".
        iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (i_p) "Hi".
        set (arr_src := if Z.eqb src_kind 0 then l_orig_lits else l_elits) in *.
        set (PostQ_in :=
          (Forall (rp : ptr) (pu' : bool) (lb' : list Z)
                  (c' : CoreData) (db' : DbData) (w' : WatchData),
             [| PostP pu' lb' c' db' w' |] -*
             this |-> structR inc_cls qs$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') -*
             this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qpo$m (Vptr orig_p) -*
             int_arrR qo orig_p l_orig_lits -*
             kp |-> structR kernel_cls qks$m -*
             kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) qpe$m (Vptr elits_p) -*
             int_arrR qe elits_p l_elits -*
             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
             int_arrR 1 learnt_p lb' -*
             coreR kp 1 c' -*
             dbR kp 1 db' -*
             watchR kp 1 w' -*
             src_p |-> primR Tint qsrc$m (Vint src_kind) -*
             off_p |-> primR Tint qoff$m (Vint off) -*
             len_p |-> primR Tint qlen$m (Vint len) -*
             rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
        set (Inv_i := fun (rem : nat) =>
          (Exists (i rlen : Z) (lb_cur : list Z),
             [| i = len - Z.of_nat rem /\
                0 <= i <= len /\
                0 <= rlen <= i /\
                rlen <= N /\
                Z.of_nat (length lb_cur) = N + 2 /\
                List.Forall int_bound lb_cur /\
                NoDup (map SatModel.lit_var (take (Z.to_nat rlen) lb_cur)) /\
                List.Forall (fun l => In l (z_slice arr_src off i) /\
                                      CdclModel.valid_lit_n N l /\
                                      elim_of_core c0 (SatModel.lit_var l) = false /\
                                      assign_of_core c0 l = 0)
                            (take (Z.to_nat rlen) lb_cur) /\
                (forall x : Z, In x (z_slice arr_src off i) ->
                   In x (take (Z.to_nat rlen) lb_cur) \/ assign_of_core c0 x = -1) |] **
             denoteModule inc_tu **
             i_p    |-> primR Tint 1$m (Vint i) **
             rlen_p |-> primR Tint 1$m (Vint rlen) **
             ku_p   |-> primR Tbool 1$m (Vbool false) **
             this |-> structR inc_cls qs$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
             this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qpo$m (Vptr orig_p) **
             int_arrR qo orig_p l_orig_lits **
             kp |-> structR kernel_cls qks$m **
             kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) qpe$m (Vptr elits_p) **
             int_arrR qe elits_p l_elits **
             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
             int_arrR 1 learnt_p lb_cur **
             coreR kp 1 c0 **
             dbR kp 1 db0 **
             watchR kp 1 w0 **
             src_p |-> primR Tint qsrc$m (Vint src_kind) **
             off_p |-> primR Tint qoff$m (Vint off) **
             len_p |-> primR Tint qlen$m (Vint len) **
             PostQ_in)%I).
        iEval (rewrite Hnu0) in "Hku_l".
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_i (Z.to_nat len)
                  with "[Hi Hrlen Hku_l Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb Hwatch Hsrc Hoff Hlen HQ]").
        * (* `rem = 0` (`i = len`): finish `rlen == 0` / `rlen == 1` / `rlen >= 2` *)
          unfold Inv_i.
          iDestruct 1 as (i rlen lb_cur
            (Hi_eq & Hi_b & Hrlen_b & Hrlen_N & Hllbc & Hiblbc & Hnd_r & Hall_r & Hcov_r))
            "(#Hmod' & Hi & Hrlen & Hku_l & Hst & Hk & Hpu & Hpo & Hao & Hkst & Hpe & Hae & Hplb & Halb & Hcore & Hdb & Hwatch & Hsrc & Hoff & Hlen & HQ)".
          replace i with len in * by lia.
          fold cl_in in Hcov_r, Hall_r.
          assert (Hrlen_ib : int_bound rlen) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          iStep (wp_cmp_locals inc_tu _ Blt "i"%pstring "len"%pstring i_p len_p 1 qlen len len false)
            with "Hi Hlen";
            [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
          iIntros (ft_i Hft_i) "[Hi Hlen]". iSplitR; [done|].
          set (r_lits := take (Z.to_nat rlen) lb_cur) in *.
          (* Key equivalence between `cl_in` and `r_lits` under `sat_cnf V F0`: *)
          assert (Heq_cl_r : forall V, SatModel.sat_cnf V F0 ->
            (SatModel.sat_clause V cl_in <-> SatModel.sat_clause V r_lits)).
          { intros V HV0.
            unfold SatModel.sat_clause.
            split; intros Hex; apply List.Exists_exists in Hex; apply List.Exists_exists.
            - destruct Hex as [x [Hx Hevx]].
              destruct (Hcov_r x Hx) as [Hx_r | Hx_m1].
              + exists x; exact (conj Hx_r Hevx).
              + exfalso.
                rewrite List.Forall_forall in Hcl_v.
                destruct (Hcl_v x Hx) as [Hvx _].
                destruct (cwf_vals_sym _ _ Hcwf x Hvx) as [_ Hsyx].
                assert (Ha_nx : assign_of_core c0 (-x) = 1) by lia.
                pose proof (level0_true_in_trail_lits _ c0 (-x) Hcwf Hlvl0
                              (CdclModel.valid_lit_n_neg _ _ Hvx) Ha_nx) as Hnx_tr.
                unfold F0, level0_unit_clauses, SatModel.sat_cnf in HV0.
                apply Forall_app in HV0 as [HV_u _].
                rewrite List.Forall_map List.Forall_forall in HV_u; cbv beta in HV_u.
                pose proof (HV_u (-x) Hnx_tr) as Hsnx.
                inversion Hsnx as [? ? Hevnx | ? ? Hnil]; subst; [|inversion Hnil].
                pose proof (SatModel.eval_lit_neg V x (proj1 Hvx)) as Hneg.
                unfold SatModel.lit_neg in Hneg; rewrite Hevx in Hneg; simpl in Hneg; congruence.
            - destruct Hex as [x [Hx Hevx]].
              rewrite List.Forall_forall in Hall_r.
              exists x; exact (conj (proj1 (Hall_r x Hx)) Hevx). }
          (* `if (rlen == 0)` *)
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (rlen = 0))
                    (rlen_p |-> primR Tint 1$m (Vint rlen)))
            with "Hrlen";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hrlen_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `rlen == 0`: `perm_unsat = true; k->unsat = true; return;` *)
             iIntros (Hr0) "Hrlen". apply bool_decide_eq_true in Hr0; subst rlen.
             iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
               [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
             iEval (unfold coreR) in "Hcore".
             iDestruct "Hcore" as "(Hm & Hku & Hcore_rest)".
             iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hku";
               [reflexivity|]; iIntros "Hk Hst Hkst Hku".
             iApply wp_block_return_void; [reflexivity|].
             iApply Kseq_elim_ret_void.
             iApply (Kdel_int_elim i_p len); [exact Logic.I | iFrame "Hi"].
             iApply (Kdel_int_elim rlen_p 0); [exact Logic.I | iFrame "Hrlen"].
             iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
             iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
             assert (Hcwf_u : CoreWF db0.(kdb_num_clauses) (core_set_unsat_true c0))
               by (destruct Hcwf; constructor; simpl; assumption).
             assert (Huns_f0 : SatModel.unsatisfiable (F0 ++ [cl_in])).
             { intros [V HV].
               unfold SatModel.sat_cnf in HV; apply Forall_app in HV as [HV0 HVc].
               inversion HVc as [| ? ? Hsc _]; subst.
               pose proof (proj1 (Heq_cl_r V HV0) Hsc) as Hbad.
               unfold r_lits in Hbad; simpl in Hbad; inversion Hbad. }
             iApply ("HQ" $! rp true lb_cur (core_set_unsat_true c0) db0 w0
                       with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb [Hm Hku Hcore_rest] Hdb Hwatch Hsrc Hoff Hlen Hrp");
               [|unfold coreR; simpl; iFrame].
             unfold PostP; simpl.
             refine (conj Hcwf_u (conj eq_refl (conj Hlvl0 (conj eq_refl (conj (fun _ => eq_refl)
                      (conj Hdb (conj Hwwf (conj Hllbc (conj Hiblbc (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj Hid_nc (conj Hid_nl (conj Hid_nw (conj _ _)))))))))))))))).
             ++ intros j Hj Hg; left; exact (conj (proj2 Hj) (conj Hg (conj eq_refl eq_refl))).
             ++ split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
                intros _ _; split; [tauto | left; exact (conj eq_refl Huns_f0)].
          -- (* `rlen != 0`: check `if (rlen == 1)` *)
             iIntros (Hr_nz) "Hrlen". apply bool_decide_eq_false in Hr_nz.
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (rlen = 1))
                       (rlen_p |-> primR Tint 1$m (Vint rlen)))
               with "Hrlen";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hrlen_ib | exact int_bound_1 | solve_cmp] |].
             iSplit.
             ++ (* `rlen == 1`: `int zidx = 0; int u = k->learnt_buf[zidx]; assign_root_unit(u); return;` *)
                iIntros (Hr1) "Hrlen". apply bool_decide_eq_true in Hr1; subst rlen.
                set (u := z_nth lb_cur 0 0).
                assert (Hlk_u : lb_cur !! 0%nat = Some u) by (apply (lookup_lt_z_nth lb_cur 0 0); lia).
                assert (Hr_eq_u : r_lits = [u]).
                { unfold r_lits. change (Z.to_nat 1) with 1%nat.
                  rewrite (take_S_lookup_Z lb_cur 0 u Hlk_u); reflexivity. }
                rewrite Hr_eq_u in Hall_r, Heq_cl_r.
                inversion Hall_r as [| ? ? [_ [Hvu [Helu Hau0]]] _]; subst.
                iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (zidx_p) "Hzidx".
                iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplb Halb Hzidx";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_u |].
                iIntros (u_p) "Hk Hst Hkst Hplb Halb Hzidx Hu".
                iStep (wp_stmt_inc_mcall1_var_void _ fn_inc_assign_root_unit m_inc_assign_root_unit "u"%pstring _ _
                          this u_p qs 1 u
                          (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                           this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                           kp |-> structR kernel_cls qks$m **
                           coreR kp 1 c0)
                          (Exists (pu' : bool) (c' : CoreData),
                             [| CoreWF db0.(kdb_num_clauses) c' /\
                                c'.(kc_max_var) = N /\
                                c'.(kc_level) = 0 /\
                                c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                                (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
                                pu' = false /\ c' = core_assign_lit c0 u (-1) |] **
                             this |-> structR inc_cls qs$m **
                             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') **
                             kp |-> structR kernel_cls qks$m **
                             coreR kp 1 c'))
                  with "Hmod' Hst Hu Hk Hpu Hkst Hcore";
                  [reflexivity | reflexivity | exact m_inc_assign_root_unit_in_tu | reflexivity | eexists; reflexivity | |].
                ** intros pa1 Qm. iIntros "(Hst & Hpa1 & [Hu (Hk & Hpu & Hkst & Hcore)] & HQm)".
                   iApply (wp_inc_assign_root_unit_raw this kp pa1 qs qfk qks 1 false
                             db0.(kdb_num_clauses) u c0 Qm Hcwf Hlvl0 Hvu Helu
                             with "[$Hst $Hk $Hpu $Hkst $Hcore $Hpa1 Hu HQm]").
                   iIntros (rp pu' c' (Hcwf' & Hmv' & Hlvl' & Hev' & Hel' & _ & _ & Hc3))
                     "Hst Hk Hpu Hkst Hcore Hpa1 Hrp".
                   destruct (Hc3 eq_refl Hnu0) as [[Hbad _] | [[Hbad _] | [_ [Hpu' Hc']]]];
                     [congruence | congruence |].
                   iApply ("HQm" with "Hpa1 [$Hu Hst Hk Hpu Hkst Hcore] Hrp").
                   iExists pu', c'; iFrame.
                   iPureIntro; exact (conj Hcwf' (conj Hmv' (conj Hlvl' (conj Hev' (conj Hel' (conj Hpu' Hc')))))).
                ** iIntros "Hu (%pu' & %c' & (%Hcwf' & %Hmv' & %Hlvl' & %Hev' & %Hel' & -> & ->) & Hst & Hk & Hpu & Hkst & Hcore)".
                   iApply wp_block_return_void; [reflexivity|].
                   iApply (Kdel_int_elim u_p u); [exact Logic.I | iFrame "Hu"].
                   iApply (Kdel_int_elim zidx_p 0); [exact Logic.I | iFrame "Hzidx"].
                   iApply Kseq_elim_ret_void.
                   iApply (Kdel_int_elim i_p len); [exact Logic.I | iFrame "Hi"].
                   iApply (Kdel_int_elim rlen_p 1); [exact Logic.I | iFrame "Hrlen"].
                   iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
                   iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                   set (c1 := core_assign_lit c0 u (-1)) in *.
                   pose proof (cwf_unassigned_room _ _ _ Hcwf Hvu Helu Hau0) as Hroom.
                   pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
                   pose proof (cwf_len_vlevel _ _ Hcwf); pose proof (cwf_vars_bnd _ _ Hcwf);
                   pose proof (CdclModel.valid_lit_n_var _ _ Hvu).
                   assert (Htr_c1 : trail_list c1 = trail_list c0 ++ [u]).
                   { unfold trail_list, c1; simpl.
                     replace (Z.to_nat (kc_trail_sz c0 + 1)) with (S (Z.to_nat (kc_trail_sz c0))) by lia.
                     rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c0) := u]> (l_trail c0))
                                (Z.to_nat (kc_trail_sz c0)) u);
                       [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
                   assert (Hl0_c1 : level0_trail_lits c1 = level0_trail_lits c0 ++ [u]).
                   { unfold level0_trail_lits; rewrite Htr_c1 filter_app; cbn [List.filter].
                     assert (Hlvl_u : vlevel_of_core c1 (SatModel.lit_var u) = 0).
                     { unfold vlevel_of_core, c1, core_assign_lit; simpl; fold N.
                       replace ((1 <=? SatModel.lit_var u) && (SatModel.lit_var u <=? N)) with true by lia.
                       change (Z.abs u) with (SatModel.lit_var u); rewrite z_nth_insert_eq; unfold N in *; lia. }
                     rewrite Hlvl_u Z.eqb_refl; f_equal.
                     apply filter_ext_in; intros x Hx.
                     unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
                     apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
                     destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
                       as [li [Hli [Hvli [_ [Hali _]]]]].
                     rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
                     assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var u).
                     { intros Heq; destruct (cwf_vals_sym _ _ Hcwf x Hvli) as [_ Hsyx];
                         destruct (cwf_vals_sym _ _ Hcwf u Hvu) as [_ Hsyu];
                         unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvu;
                         assert (Hx_pm : x = u \/ x = -u) by lia;
                         destruct Hx_pm as [-> | ->]; [lia | replace (- - u) with u in Hsyx by lia; lia]. }
                     pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
                     unfold vlevel_of_core, c1, core_assign_lit; simpl; fold N.
                     replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
                     change (Z.abs u) with (SatModel.lit_var u); rewrite z_nth_insert_ne; [reflexivity | unfold N in *; lia..]. }
                   assert (Hdb1 : DbWF N (elim_of_core c1) db0)
                     by (apply (DbWF_ext_elim N (elim_of_core c0)); [intros v; symmetry; exact (Hel' v) | exact Hdb]).
                   iApply ("HQ" $! rp false lb_cur c1 db0 w0
                             with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb Hwatch Hsrc Hoff Hlen Hrp").
                   unfold PostP.
                   refine (conj Hcwf' (conj Hmv' (conj Hlvl' (conj Hev' (conj Hel'
                            (conj Hdb1 (conj Hwwf (conj Hllbc (conj Hiblbc (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj Hid_nc (conj Hid_nl (conj Hid_nw (conj _ _)))))))))))))))).
                   --- intros j Hj Hg; left; exact (conj (proj2 Hj) (conj Hg (conj eq_refl eq_refl))).
                   --- split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
                       intros _ _; split; [simpl; rewrite Hnu0; split; discriminate | right].
                       split; [reflexivity|].
                       intros V; fold F0.
                       split.
                       +++ intros HV; unfold SatModel.sat_cnf in HV; apply Forall_app in HV as [HV0 HVcl].
                           inversion HVcl as [| ? ? Hsc _]; subst.
                           pose proof (proj1 (Heq_cl_r V HV0) Hsc) as Hsu.
                           unfold F0, SatModel.sat_cnf in HV0; apply Forall_app in HV0 as [HV_u HV_irr].
                           unfold SatModel.sat_cnf, level0_unit_clauses; rewrite Hl0_c1 map_app !Forall_app.
                           refine (conj (conj HV_u _) HV_irr); constructor; [exact Hsu | constructor].
                       +++ intros HV'; unfold SatModel.sat_cnf, level0_unit_clauses in HV';
                             rewrite Hl0_c1 map_app !Forall_app in HV'.
                           destruct HV' as [[HV_u Hsu_l] HV_irr].
                           assert (HV0 : SatModel.sat_cnf V F0)
                             by (unfold F0, SatModel.sat_cnf, level0_unit_clauses; rewrite Forall_app; exact (conj HV_u HV_irr)).
                           inversion Hsu_l as [| ? ? Hsu _]; subst.
                           unfold SatModel.sat_cnf; rewrite Forall_app.
                           refine (conj HV0 _); constructor; [exact (proj2 (Heq_cl_r V HV0) Hsu) | constructor].
             ++ (* `rlen >= 2`: read capacities & call `k->append_learnt_buf(rlen, 0, rlen)`! *)
                iIntros (Hr_ne1) "Hrlen". apply bool_decide_eq_false in Hr_ne1.
                assert (Hr_ge2 : 2 <= rlen <= N) by lia.
                iEval (unfold dbR, watchR) in "Hdb Hwatch".
                iDestruct "Hdb" as "(Hnc & Hccap & Hnl & Hlcap & Hdb_rest)".
                iDestruct "Hwatch" as "(Hnw & Hwcap & Hw_rest)".
                assert (Hccap_ib : int_bound db0.(kdb_clause_cap)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hncl_ib  : int_bound db0.(kdb_num_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hremc_ib : int_bound (db0.(kdb_clause_cap) - db0.(kdb_num_clauses))) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hlcap_ib : int_bound db0.(kdb_lits_cap)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hnl_ib   : int_bound db0.(kdb_num_lits)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hreml_ib : int_bound (db0.(kdb_lits_cap) - db0.(kdb_num_lits))) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hwcap_ib : int_bound w0.(kw_watch_cap)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hnw_ib   : int_bound w0.(kw_num_watches)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hremw_ib : int_bound (w0.(kw_watch_cap) - w0.(kw_num_watches))) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hccap"; [reflexivity|]; iIntros (ccap_p) "Hk Hst Hkst Hccap Hccap_l".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc";   [reflexivity|]; iIntros (ncl_p)  "Hk Hst Hkst Hnc Hncl_l".
                iStep (wp_decl_int_op_vars inc_tu _ "rem_c"%pstring "ccap"%pstring "ncl"%pstring Bsub)
                  with "Hccap_l Hncl_l";
                  [discriminate | discriminate | reflexivity | reflexivity |
                   exact Hccap_ib | exact Hncl_ib | exact Hremc_ib | reflexivity |];
                  iIntros (remc_p) "Hccap_l Hncl_l Hremc_l".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hlcap"; [reflexivity|]; iIntros (lcap_p)  "Hk Hst Hkst Hlcap Hlcap_l".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hnl";   [reflexivity|]; iIntros (nlits_p) "Hk Hst Hkst Hnl Hnlits_l".
                iStep (wp_decl_int_op_vars inc_tu _ "rem_l"%pstring "lcap"%pstring "nlits"%pstring Bsub)
                  with "Hlcap_l Hnlits_l";
                  [discriminate | discriminate | reflexivity | reflexivity |
                   exact Hlcap_ib | exact Hnl_ib | exact Hreml_ib | reflexivity |];
                  iIntros (reml_p) "Hlcap_l Hnlits_l Hreml_l".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hwcap"; [reflexivity|]; iIntros (wcap_p) "Hk Hst Hkst Hwcap Hwcap_l".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hnw";   [reflexivity|]; iIntros (nw_p)   "Hk Hst Hkst Hnw Hnw_l".
                iStep (wp_decl_int_op_vars inc_tu _ "rem_w"%pstring "wcap"%pstring "nw"%pstring Bsub)
                  with "Hwcap_l Hnw_l";
                  [discriminate | discriminate | reflexivity | reflexivity |
                   exact Hwcap_ib | exact Hnw_ib | exact Hremw_ib | reflexivity |];
                  iIntros (remw_p) "Hwcap_l Hnw_l Hremw_l".
                iAssert (dbR kp 1 db0) with "[Hnc Hccap Hnl Hlcap Hdb_rest]" as "Hdb".
                { unfold dbR; iFrame. }
                iAssert (watchR kp 1 w0) with "[Hnw Hwcap Hw_rest]" as "Hwatch".
                { unfold watchR; iFrame. }
                (* All 3 capacity guards are `true` by `Hrem_c`, `Hrem_l`, `Hrem_w`! *)
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                          (remc_p |-> primR Tint 1$m (Vint (db0.(kdb_clause_cap) - db0.(kdb_num_clauses)))))
                  with "Hremc_l";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hremc_ib | exact int_bound_1 | solve_cmp] |].
                iSplit; [|iIntros (Hbad); discriminate].
                iIntros (_) "Hremc_l".
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                          (rlen_p |-> primR Tint 1$m (Vint rlen) **
                           reml_p |-> primR Tint 1$m (Vint (db0.(kdb_lits_cap) - db0.(kdb_num_lits)))))
                  with "Hrlen Hreml_l";
                  [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hrlen_ib | exact Hreml_ib | solve_cmp] |].
                iSplit; [|iIntros (Hbad); discriminate].
                iIntros (_) "[Hrlen Hreml_l]".
                iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                          (remw_p |-> primR Tint 1$m (Vint (w0.(kw_watch_cap) - w0.(kw_num_watches)))))
                  with "Hremw_l";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hremw_ib | exact int_bound_2 | solve_cmp] |].
                iSplit; [|iIntros (Hbad); discriminate].
                iIntros (_) "Hremw_l".
                assert (Hr_v : List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c0 (SatModel.lit_var l) = false) r_lits).
                { eapply List.Forall_impl; [|exact Hall_r].
                  intros l [_ [Hvl [Hel _]]]; exact (conj Hvl Hel). }
                iStep wp_stmt_k_append_learnt_var_0_var
                  with "Hmod' Hk Hst Hkst Hplb Halb Hdb Hwatch Hrlen";
                  [reflexivity | reflexivity | exact (cwf_vars_bnd _ _ Hcwf) |
                   exact Hdb | exact Hwwf | exact Hllbc | exact Hiblbc |
                   lia | lia | lia | exact Hr_v |].
                iIntros (db' w' (Hdb' & Hwwf' & Hwc' & Hwn' & Hnc' & Hcc' & Hnl' & Hlc' & _ & Hg' & Hr' & Hj' & _ & Hir'))
                  "Hk Hst Hkst Hplb Halb Hdb' Hw' Hrlen".
                iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim remw_p _); [exact Logic.I | iFrame "Hremw_l"].
                iApply (Kdel_int_elim nw_p _); [exact Logic.I | iFrame "Hnw_l"].
                iApply (Kdel_int_elim wcap_p _); [exact Logic.I | iFrame "Hwcap_l"].
                iApply (Kdel_int_elim reml_p _); [exact Logic.I | iFrame "Hreml_l"].
                iApply (Kdel_int_elim nlits_p _); [exact Logic.I | iFrame "Hnlits_l"].
                iApply (Kdel_int_elim lcap_p _); [exact Logic.I | iFrame "Hlcap_l"].
                iApply (Kdel_int_elim remc_p _); [exact Logic.I | iFrame "Hremc_l"].
                iApply (Kdel_int_elim ncl_p _); [exact Logic.I | iFrame "Hncl_l"].
                iApply (Kdel_int_elim ccap_p _); [exact Logic.I | iFrame "Hccap_l"].
                iApply (Kdel_int_elim i_p len); [exact Logic.I | iFrame "Hi"].
                iApply (Kdel_int_elim rlen_p rlen); [exact Logic.I | iFrame "Hrlen"].
                iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
                iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                pose proof (CoreWF_mono_nc db0.(kdb_num_clauses) db'.(kdb_num_clauses) c0 ltac:(lia) Hcwf) as Hcwf'.
                assert (Hnc_le' : db'.(kdb_num_clauses) <= db0.(kdb_num_clauses) + 1) by lia.
                assert (Hnl_le' : db'.(kdb_num_lits)    <= db0.(kdb_num_lits) + len)  by lia.
                iApply ("HQ" $! rp false lb_cur c0 db' w'
                          with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb' Hw' Hsrc Hoff Hlen Hrp").
                unfold PostP.
                refine (conj Hcwf' (conj eq_refl (conj Hlvl0 (conj eq_refl (conj (fun _ => eq_refl)
                         (conj Hdb' (conj Hwwf' (conj Hllbc (conj Hiblbc (conj Hcc' (conj Hlc' (conj Hwc'
                         (conj Hnc_le' (conj Hnl_le' (conj Hwn' (conj _ _)))))))))))))))).
                ** intros j Hj Hg_j.
                   destruct (Z.eq_dec j db0.(kdb_num_clauses)) as [-> | Hne_j].
                   --- right; exact (conj eq_refl Hr').
                   --- left. assert (Hj_lt : 0 <= j < db0.(kdb_num_clauses)) by lia.
                       destruct (Hj' j Hj_lt) as (_ & _ & Hgj0 & Hrj0 & Hclj0).
                       rewrite Hgj0 in Hg_j.
                       exact (conj (proj2 Hj_lt) (conj Hg_j (conj Hrj0 (Hclj0 Hg_j)))).
                ** split; [intros Hbad; discriminate | split; [intros _ Hbad; congruence |]].
                   intros _ _; split; [rewrite Hnu0; split; discriminate | right].
                   split; [reflexivity|].
                   intros V; cbv zeta; fold F0; rewrite Hir'.
                   replace (level0_unit_clauses c0 ++ active_irred_clauses db0 ++ [take (Z.to_nat rlen) lb_cur])
                     with (F0 ++ [r_lits])
                     by (unfold F0, r_lits; rewrite -app_assoc; reflexivity).
                   split.
                   --- intros HV; unfold SatModel.sat_cnf in HV |- *;
                         apply Forall_app in HV as [HV0 HVcl]; apply Forall_app.
                       inversion HVcl as [| ? ? Hsc _]; subst.
                       refine (conj HV0 _); constructor; [exact (proj1 (Heq_cl_r V HV0) Hsc) | constructor].
                   --- intros HV; unfold SatModel.sat_cnf in HV |- *;
                         apply Forall_app in HV as [HV0 HVr]; apply Forall_app.
                       inversion HVr as [| ? ? Hsr _]; subst.
                       refine (conj HV0 _); constructor; [exact (proj2 (Heq_cl_r V HV0) Hsr) | constructor].
        * (* Loop step `S rem'` (`0 <= i < len`): *)
          intros rem'. unfold Inv_i.
          iDestruct 1 as (i rlen lb_cur
            (Hi_eq & Hi_b & Hrlen_b & Hrlen_N & Hllbc & Hiblbc & Hnd_r & Hall_r & Hcov_r))
            "(#Hmod' & Hi & Hrlen & Hku_l & Hst & Hk & Hpu & Hpo & Hao & Hkst & Hpe & Hae & Hplb & Halb & Hcore & Hdb & Hwatch & Hsrc & Hoff & Hlen & HQ)".
          assert (Hi_lt : 0 <= i < len) by lia.
          assert (Hi_ib   : int_bound i)         by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hi1_ib  : int_bound (i + 1))   by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hpos_ib : int_bound (off + i)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
          assert (Hrlen_ib : int_bound rlen)     by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          iStep (wp_cmp_locals inc_tu _ Blt "i"%pstring "len"%pstring i_p len_p 1 qlen i len true)
            with "Hi Hlen";
            [reflexivity | reflexivity | exact Hi_ib | exact Hlen_ib | solve_cmp |].
          iIntros (ft_i Hft_i) "[Hi Hlen]". iExists true. iSplitR; [done|].
          (* `int pos = off + i; int lit = 0;` *)
          iStep (wp_decl_int_op_vars inc_tu _ "pos"%pstring "off"%pstring "i"%pstring Badd)
            with "Hoff Hi";
            [discriminate | discriminate | reflexivity | reflexivity |
             exact Hoff_ib | exact Hi_ib | exact Hpos_ib | reflexivity |];
            iIntros (pos_p) "Hoff Hi Hpos".
          iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (lit_p) "Hlit".
          set (lit := z_nth arr_src (off + i) 0).
          assert (Hlk_src : arr_src !! Z.to_nat (off + i) = Some lit) by (apply lookup_lt_z_nth; lia).
          assert (Hsnoc : z_slice arr_src off (i + 1) = z_slice arr_src off i ++ [lit])
            by (apply z_slice_snoc; [exact Hoff | lia | exact Hlk_src]).
          assert (Hprefix : take (Z.to_nat (i + 1)) cl_in = z_slice arr_src off (i + 1)).
          { unfold cl_in, z_slice. rewrite take_take Nat.min_l; [reflexivity | lia]. }
          assert (Hseen_prefix : forall x, In x (z_slice arr_src off i) ->
                                           In x (z_slice arr_src off (i + 1))).
          { intros x Hx; rewrite Hsnoc; apply in_or_app; left; exact Hx. }
          assert (Hprefix_full : forall x, In x (z_slice arr_src off i) -> In x cl_in).
          { intros x Hx. rewrite -{1}(take_drop (Z.to_nat (i + 1)) cl_in) Hprefix.
            apply in_or_app; left; exact (Hseen_prefix x Hx). }
          assert (Hfresh : src_kind = 0 ->
            ~ In (SatModel.lit_var lit) (map SatModel.lit_var (z_slice arr_src off i))).
          { intros Hsk0. pose proof (Hcanon Hsk0) as Hnd.
            rewrite -{1}(take_drop (Z.to_nat (i + 1)) cl_in) Hprefix Hsnoc !map_app in Hnd.
            apply NoDup_app_iff_In in Hnd as [Hnd _].
            apply NoDup_remove_2 in Hnd. rewrite app_nil_r in Hnd. exact Hnd. }
          assert (Hall_next : List.Forall
            (fun l => In l (z_slice arr_src off (i + 1)) /\ CdclModel.valid_lit_n N l /\
                      elim_of_core c0 (SatModel.lit_var l) = false /\ assign_of_core c0 l = 0)
            (take (Z.to_nat rlen) lb_cur)).
          { eapply List.Forall_impl; [|exact Hall_r].
            intros x [Hin Hx]; exact (conj (Hseen_prefix x Hin) Hx). }
          assert (Hlit_in : In lit cl_in)
            by (exact (lookup_in_z_slice arr_src off len i lit Hoff Hi_lt Hlk_src)).
          assert (Hlit_ve : CdclModel.valid_lit_n N lit /\ elim_of_core c0 (SatModel.lit_var lit) = false).
          { pose proof Hcl_v as Hcl_v'; rewrite List.Forall_forall in Hcl_v'; exact (Hcl_v' lit Hlit_in). }
          destruct Hlit_ve as [Hvlit Hel_lit].
          assert (Hlit_ib  : int_bound lit)   by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hnlit_ib : int_bound (-lit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
          (* Continuation after `if (src_kind == 0) lit = orig_lits[pos]; else lit = k->ext_lits[pos];` *)
          match goal with |- _ (wp_block _ ?rho_l0 (_ :: ?ss_l0) ?K_l0) =>
            set (ρ_l := rho_l0); set (ss_l := ss_l0); set (K_l := K_l0)
          end.
          iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (src_kind = 0))
                    (src_p |-> primR Tint qsrc$m (Vint src_kind)))
            with "Hsrc";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hsk_ib | exact int_bound_0 | solve_cmp] |].
          assert (Hafter_lit :
            denoteModule inc_tu **
            lit_p  |-> primR Tint 1$m (Vint lit) **
            pos_p  |-> primR Tint 1$m (Vint (off + i)) **
            i_p    |-> primR Tint 1$m (Vint i) **
            rlen_p |-> primR Tint 1$m (Vint rlen) **
            ku_p   |-> primR Tbool 1$m (Vbool false) **
            this |-> structR inc_cls qs$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
            this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
            this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qpo$m (Vptr orig_p) **
            int_arrR qo orig_p l_orig_lits **
            kp |-> structR kernel_cls qks$m **
            kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) qpe$m (Vptr elits_p) **
            int_arrR qe elits_p l_elits **
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
            int_arrR 1 learnt_p lb_cur **
            coreR kp 1 c0 **
            dbR kp 1 db0 **
            watchR kp 1 w0 **
            src_p |-> primR Tint qsrc$m (Vint src_kind) **
            off_p |-> primR Tint qoff$m (Vint off) **
            len_p |-> primR Tint qlen$m (Vint len) **
            PostQ_in
            |-- wp_block inc_tu ρ_l ss_l K_l).
          2: {
            iSplit; iIntros (Hsk0) "Hsrc".
            - apply bool_decide_eq_true in Hsk0.
              assert (Hlk_o : l_orig_lits !! Z.to_nat (off + i) = Some lit)
                by (unfold arr_src in Hlk_src; rewrite Hsk0 /= in Hlk_src; exact Hlk_src).
              iStep wp_stmt_set_local_arr_inc with "Hlit Hpo Hao Hpos Hst";
                [reflexivity | reflexivity | reflexivity | lia | exact Hlk_o |].
              iIntros "Hlit Hpo Hao Hpos Hst".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iApply Hafter_lit. iFrame "∗ #".
            - apply bool_decide_eq_false in Hsk0.
              assert (Hsk1 : src_kind = 1) by lia.
              assert (Hlk_e : l_elits !! Z.to_nat (off + i) = Some lit)
                by (unfold arr_src in Hlk_src; rewrite Hsk1 /= in Hlk_src; exact Hlk_src).
              iStep wp_stmt_set_local_k_arr with "Hlit Hk Hst Hkst Hpe Hae Hpos";
                [reflexivity | reflexivity | reflexivity | lia | exact Hlk_e |].
              iIntros "Hlit Hk Hst Hkst Hpe Hae Hpos".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iApply Hafter_lit. iFrame "∗ #". }
          unfold ρ_l, ss_l, K_l; clear ρ_l ss_l K_l.
          iIntros "(#Hmod'' & Hlit & Hpos & Hi & Hrlen & Hku_l & Hst & Hk & Hpu & Hpo & Hao & Hkst & Hpe & Hae & Hplb & Halb & Hcore & Hdb & Hwatch & Hsrc & Hoff & Hlen & HQ)".
          (* `int cur = k->val(lit);` *)
          iStep wp_decl_k_val with "Hmod'' Hk Hst Hkst Hcore Hlit";
            [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hvlit |].
          iIntros (cur_p) "Hk Hst Hkst Hcore Hlit Hcur".
          set (cur := assign_of_core c0 lit).
          destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [Hcur_3 _]; fold cur in Hcur_3.
          assert (Hcur_ib : int_bound cur) by (unfold int_bound; lia).
          (* `if (cur > 0) { return; }` *)
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (cur > 0))
                    (cur_p |-> primR Tint 1$m (Vint cur)))
            with "Hcur";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hcur_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `cur > 0`: satisfied at level 0 -> return early! *)
             iIntros (Hgt0) "Hcur". apply bool_decide_eq_true in Hgt0.
             assert (Hcur_1 : cur = 1) by lia.
             iApply wp_block_return_void; [reflexivity|].
             iApply Kseq_elim_ret_void.
             iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
             iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
             iApply (Kdel_int_elim pos_p (off + i)); [exact Logic.I | iFrame "Hpos"].
             iApply Kloop_elim_ret_void.
             iApply (Kdel_int_elim i_p i); [exact Logic.I | iFrame "Hi"].
             iApply (Kdel_int_elim rlen_p rlen); [exact Logic.I | iFrame "Hrlen"].
             iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
             iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
             assert (Hsat_cl : forall V, SatModel.sat_cnf V F0 -> SatModel.sat_clause V cl_in).
             { intros V HV0.
               pose proof (level0_true_in_trail_lits _ c0 lit Hcwf Hlvl0 Hvlit Hcur_1) as Htr_l.
               unfold F0, level0_unit_clauses, SatModel.sat_cnf in HV0.
               apply Forall_app in HV0 as [HV_u _].
               rewrite List.Forall_map List.Forall_forall in HV_u; cbv beta in HV_u.
               pose proof (HV_u lit Htr_l) as Hsl; inversion Hsl as [? ? Hevl | ? ? Hnil]; subst; [|inversion Hnil].
               unfold SatModel.sat_clause; apply List.Exists_exists; exists lit; exact (conj Hlit_in Hevl). }
             iApply ("HQ" $! rp false lb_cur c0 db0 w0
                       with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb Hwatch Hsrc Hoff Hlen Hrp");
               exact (Hid_sat_equiv lb_cur Hllbc Hiblbc Hsat_cl).
          -- (* `cur <= 0`: check `if (cur == 0)` *)
             iIntros (Hle0) "Hcur". apply bool_decide_eq_false in Hle0.
             iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (cur = 0))
                       (cur_p |-> primR Tint 1$m (Vint cur)))
               with "Hcur";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hcur_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ (* `cur == 0`: inner `j = 0 .. rlen - 1` duplicate/tautology loop *)
                iIntros (Heq0) "Hcur". apply bool_decide_eq_true in Heq0.
                iApply wp_decl_bool_const; iIntros (dup_p) "Hdup".
                iStep wp_decl_int_neg_var with "Hlit";
                  [discriminate | reflexivity | exact Hlit_ib | exact Hnlit_ib |].
                iIntros (nlit_p) "Hlit Hnlit".
                iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (j_p) "Hj".
                set (j0 := if Z.eqb src_kind 0 then rlen else 0).
                match goal with |- context [wp_block inc_tu ?rho (_ :: ?ss) ?K] =>
                  set (rho_j := rho); set (ss_j := ss); set (K_j := K)
                end.
                iAssert (src_p |-> primR Tint qsrc$m (Vint src_kind) -*
                         rlen_p |-> primR Tint 1$m (Vint rlen) -*
                         j_p |-> primR Tint 1$m (Vint j0) -*
                         wp_block inc_tu rho_j ss_j K_j)%I
                  with "[- Hsrc Hrlen Hj]" as "Hjoin_j"; last first.
                { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (Z.eqb src_kind 0)
                            (src_p |-> primR Tint qsrc$m (Vint src_kind)))
                    with "Hsrc";
                    [intros ?; apply wp_cmp_local_const;
                     [reflexivity | exact Hsk_ib | exact int_bound_0 |
                      simpl; destruct (Z.eqb_spec src_kind 0); solve_cmp] |].
                  iSplit; iIntros (Hbranch) "Hsrc".
                  - subst j0; rewrite Hbranch.
                    iStep (wp_stmt_set_local_var inc_tu _ "j"%pstring "rlen"%pstring _ _
                             j_p rlen_p 1 0 rlen) with "Hj Hrlen";
                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                    iIntros "Hj Hrlen". iApply wp_block_nil. iApply Kseq_elim_normal.
                    iApply ("Hjoin_j" with "Hsrc Hrlen Hj").
                  - subst j0; rewrite Hbranch.
                    iApply ("Hjoin_j" with "Hsrc Hrlen Hj"). }
                iIntros "Hsrc Hrlen Hj".
                unfold rho_j, ss_j, K_j; clear rho_j ss_j K_j.
                set (Inv_j := fun (rem_j : nat) =>
                  (Exists (j : Z) (dup_b : bool),
                     [| j = rlen - Z.of_nat rem_j /\
                        0 <= j <= rlen /\
                        (dup_b = true <-> In lit (take (Z.to_nat j) lb_cur)) /\
                        ~ In (-lit) (take (Z.to_nat j) lb_cur) |] **
                     denoteModule inc_tu **
                     j_p    |-> primR Tint 1$m (Vint j) **
                     dup_p  |-> primR Tbool 1$m (Vbool dup_b) **
                     nlit_p |-> primR Tint 1$m (Vint (-lit)) **
                     cur_p  |-> primR Tint 1$m (Vint cur) **
                     lit_p  |-> primR Tint 1$m (Vint lit) **
                     pos_p  |-> primR Tint 1$m (Vint (off + i)) **
                     i_p    |-> primR Tint 1$m (Vint i) **
                     rlen_p |-> primR Tint 1$m (Vint rlen) **
                     ku_p   |-> primR Tbool 1$m (Vbool false) **
                     this |-> structR inc_cls qs$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                     this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                     this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qpo$m (Vptr orig_p) **
                     int_arrR qo orig_p l_orig_lits **
                     kp |-> structR kernel_cls qks$m **
                     kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) qpe$m (Vptr elits_p) **
                     int_arrR qe elits_p l_elits **
                     kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                     int_arrR 1 learnt_p lb_cur **
                     coreR kp 1 c0 **
                     dbR kp 1 db0 **
                     watchR kp 1 w0 **
                     src_p |-> primR Tint qsrc$m (Vint src_kind) **
                     off_p |-> primR Tint qoff$m (Vint off) **
                     len_p |-> primR Tint qlen$m (Vint len) **
                     PostQ_in)%I).
                iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_j (Z.to_nat (rlen - j0))
                          with "[Hj Hdup Hnlit Hcur Hlit Hpos Hi Hrlen Hku_l Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb Hwatch Hsrc Hoff Hlen HQ]").
                ** (* `rem_j = 0` (`j = rlen`): `if (!dup) { k->learnt_buf[rlen] = lit; rlen = rlen + 1; }` *)
                   unfold Inv_j.
                   iDestruct 1 as (j dup_b (Hj_eq & Hj_b & Hdup_iff & Hnnlit))
                     "(#Hm_j & Hj & Hdup & Hnlit & Hcur & Hlit & Hpos & Hi & Hrlen & Hku_l & Hst & Hk & Hpu & Hpo & Hao & Hkst & Hpe & Hae & Hplb & Halb & Hcore & Hdb & Hwatch & Hsrc & Hoff & Hlen & HQ)".
                   replace j with rlen in * by lia.
                   iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "rlen"%pstring j_p rlen_p 1 1 rlen rlen false)
                     with "Hj Hrlen";
                     [reflexivity | reflexivity | exact Hrlen_ib | exact Hrlen_ib | solve_cmp |].
                   iIntros (ft_j Hft_j) "[Hj Hrlen]". iSplitR; [done|].
                   iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (negb dup_b)
                             (dup_p |-> primR Tbool 1$m (Vbool dup_b)))
                     with "Hdup";
                     [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
                   iSplit.
                   --- (* `!dup == true` (`dup_b = false`): append `lit` to `learnt_buf[rlen]`! *)
                       iIntros (Hndup) "Hdup".
                       assert (Hdup_f : dup_b = false) by (destruct dup_b; [discriminate | reflexivity]).
                       subst dup_b.
                       assert (Hnin_lit : ~ In lit (take (Z.to_nat rlen) lb_cur))
                         by (intros Hin; pose proof (proj2 Hdup_iff Hin); discriminate).
                       assert (Hnd_snoc : NoDup (map SatModel.lit_var (take (Z.to_nat rlen) lb_cur ++ [lit]))).
                       { rewrite map_app.
                         assert (Hnvar : ~ In (SatModel.lit_var lit) (map SatModel.lit_var (take (Z.to_nat rlen) lb_cur))).
                         { intros Hv0.
                           apply in_map_iff in Hv0 as [q [Heq_v Hq]].
                           pose proof Hall_r as Hall_r'; rewrite List.Forall_forall in Hall_r'.
                           destruct (Hall_r' q Hq) as [_ [Hvq _]].
                           destruct Hvlit as [Hlnz _]; destruct Hvq as [Hqnz _].
                           unfold SatModel.lit_var in Heq_v.
                           assert (Hq_pm : q = lit \/ q = -lit) by lia.
                           destruct Hq_pm as [-> | ->]; [exact (Hnin_lit Hq) | exact (Hnnlit Hq)]. }
                         clear -Hnd_r Hnvar.
                         induction Hnd_r as [|a xs Hna Hnd IH]; simpl in *.
                         - constructor; [intros Hbad; inversion Hbad | constructor].
                         - constructor.
                           + intros Hin; apply in_app_or in Hin as [Hin | [<- | []]];
                               [exact (Hna Hin) | apply Hnvar; left; reflexivity].
                           + apply IH; intros Hy; apply Hnvar; right; exact Hy. }
                       pose proof (nodup_lit_var_length_le_N N (take (Z.to_nat rlen) lb_cur ++ [lit])
                                     (proj1 (cwf_vars_bnd _ _ Hcwf)) Hnd_snoc) as Hlen_snoc.
                       assert (Hrlen_lt_N : rlen + 1 <= N).
                       { assert (Hv_snoc : List.Forall (CdclModel.valid_lit_n N) (take (Z.to_nat rlen) lb_cur ++ [lit])).
                         { apply Forall_app; split;
                             [eapply List.Forall_impl; [|exact Hall_r]; intros ? [_ [Hv _]]; exact Hv |
                              constructor; [exact Hvlit | constructor]]. }
                         specialize (Hlen_snoc Hv_snoc).
                         rewrite length_app length_take in Hlen_snoc; simpl in Hlen_snoc; lia. }
                       assert (Hrlen1_ib : int_bound (rlen + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hlk_rlen : lb_cur !! Z.to_nat rlen = Some (z_nth lb_cur rlen 0))
                         by (apply lookup_lt_z_nth; lia).
                       iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hplb Halb Hrlen Hlit";
                         [reflexivity | reflexivity | reflexivity | lia | exact Hlk_rlen |].
                       iIntros "Hk Hst Hkst Hplb Halb Hrlen Hlit".
                       iStep (wp_stmt_op_local_const inc_tu _ "rlen"%pstring Badd) with "Hrlen";
                         [exact cadical_inc_tu_cpp17 | reflexivity |
                          exact Hrlen_ib | exact int_bound_1 | exact Hrlen1_ib | reflexivity |].
                       iIntros "Hrlen". iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim j_p rlen); [exact Logic.I | iFrame "Hj"].
                       iApply (Kdel_int_elim nlit_p (-lit)); [exact Logic.I | iFrame "Hnlit"].
                       iApply (Kdel_bool_elim dup_p false); [exact Logic.I | iFrame "Hdup"].
                       iApply Kseq_elim_normal.
                       iStep (wp_stmt_op_local_const inc_tu _ "i"%pstring Badd) with "Hi";
                         [exact cadical_inc_tu_cpp17 | reflexivity |
                          exact Hi_ib | exact int_bound_1 | exact Hi1_ib | reflexivity |].
                       iIntros "Hi". iApply wp_block_nil.
                       iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
                       iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
                       iApply (Kdel_int_elim pos_p (off + i)); [exact Logic.I | iFrame "Hpos"].
                       iApply Kloop_elim_normal. iNext.
                       unfold Inv_i.
                       set (lb_next := <[Z.to_nat rlen := lit]> lb_cur).
                       assert (Htk_next : take (Z.to_nat (rlen + 1)) lb_next = take (Z.to_nat rlen) lb_cur ++ [lit]).
                       { unfold lb_next.
                         replace (Z.to_nat (rlen + 1)) with (S (Z.to_nat rlen)) by lia.
                         rewrite (take_S_lookup_Z (<[Z.to_nat rlen := lit]> lb_cur) (Z.to_nat rlen) lit);
                           [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
                       iExists (i + 1), (rlen + 1), lb_next. iFrame "∗ #". iPureIntro.
                       split; [lia | split; [lia | split; [lia | split; [exact Hrlen_lt_N |]]]].
                       split; [unfold lb_next; rewrite length_insert; exact Hllbc |].
                       split; [unfold lb_next; apply Forall_insert_Z; [exact Hiblbc | exact Hlit_ib] |].
                       rewrite Htk_next.
                       split; [exact Hnd_snoc | split].
                       +++ apply Forall_app; split; [exact Hall_next |].
                           constructor; [|constructor].
                           split; [rewrite Hsnoc; apply in_or_app; right; simpl; auto |].
                           exact (conj Hvlit (conj Hel_lit Heq0)).
                       +++ intros x Hx.
                           rewrite (z_slice_snoc arr_src off i lit Hoff ltac:(lia) Hlk_src) in Hx.
                           apply in_app_or in Hx as [Hx_prev | [<- | []]].
                           *** destruct (Hcov_r x Hx_prev) as [Hx_in | Hx_m1];
                                 [left; apply in_or_app; left; exact Hx_in | right; exact Hx_m1].
                           *** left; apply in_or_app; right; left; reflexivity.
                   --- (* `!dup == false` (`dup_b = true`): duplicate literal -> skip! *)
                       iIntros (Hdup_t) "Hdup".
                       assert (Hdup_b1 : dup_b = true) by (destruct dup_b; [reflexivity | discriminate]).
                       subst dup_b.
                       pose proof (proj1 Hdup_iff eq_refl) as Hin_lit.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim j_p rlen); [exact Logic.I | iFrame "Hj"].
                       iApply (Kdel_int_elim nlit_p (-lit)); [exact Logic.I | iFrame "Hnlit"].
                       iApply (Kdel_bool_elim dup_p true); [exact Logic.I | iFrame "Hdup"].
                       iApply Kseq_elim_normal.
                       iStep (wp_stmt_op_local_const inc_tu _ "i"%pstring Badd) with "Hi";
                         [exact cadical_inc_tu_cpp17 | reflexivity |
                          exact Hi_ib | exact int_bound_1 | exact Hi1_ib | reflexivity |].
                       iIntros "Hi". iApply wp_block_nil.
                       iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
                       iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
                       iApply (Kdel_int_elim pos_p (off + i)); [exact Logic.I | iFrame "Hpos"].
                       iApply Kloop_elim_normal. iNext.
                       unfold Inv_i. iExists (i + 1), rlen, lb_cur. iFrame "∗ #". iPureIntro.
                       split; [lia | split; [lia | split; [lia | split; [exact Hrlen_N |
                         split; [exact Hllbc | split; [exact Hiblbc | split; [exact Hnd_r | split; [exact Hall_next |]]]]]]]].
                       intros x Hx.
                       rewrite (z_slice_snoc arr_src off i lit Hoff ltac:(lia) Hlk_src) in Hx.
                       apply in_app_or in Hx as [Hx_prev | [<- | []]];
                         [exact (Hcov_r x Hx_prev) | left; exact Hin_lit].
                ** (* Inner loop step `S rem_j` (`0 <= j < rlen`): *)
                   intros rem_j'. unfold Inv_j.
                   iDestruct 1 as (j dup_b (Hj_eq & Hj_b & Hdup_iff & Hnnlit))
                     "(#Hm_j & Hj & Hdup & Hnlit & Hcur & Hlit & Hpos & Hi & Hrlen & Hku_l & Hst & Hk & Hpu & Hpo & Hao & Hkst & Hpe & Hae & Hplb & Halb & Hcore & Hdb & Hwatch & Hsrc & Hoff & Hlen & HQ)".
                   assert (Hj_lt : 0 <= j < rlen) by lia.
                   assert (Hj_ib  : int_bound j)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "rlen"%pstring j_p rlen_p 1 1 j rlen true)
                     with "Hj Hrlen";
                     [reflexivity | reflexivity | exact Hj_ib | exact Hrlen_ib | solve_cmp |].
                   iIntros (ft_j Hft_j) "[Hj Hrlen]". iExists true. iSplitR; [done|].
                   set (prev := z_nth lb_cur j 0).
                   assert (Hlk_prev : lb_cur !! Z.to_nat j = Some prev) by (apply lookup_lt_z_nth; lia).
                   assert (Hprev_ib : int_bound prev) by (unfold prev; eapply Forall_z_nth; [exact Hiblbc | lia]).
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplb Halb Hj";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_prev |].
                   iIntros (prev_p) "Hk Hst Hkst Hplb Halb Hj Hprev".
                   (* `if (prev == neg_lit) { return; }` *)
                   iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev = -lit))
                             (prev_p |-> primR Tint 1$m (Vint prev) **
                              nlit_p |-> primR Tint 1$m (Vint (-lit))))
                     with "Hprev Hnlit";
                     [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hprev_ib | exact Hnlit_ib | solve_cmp] |].
                   iSplit.
                   --- (* `prev == -lit`: tautological clause (`lit` and `-lit` in `cl_in`) -> return early! *)
                       iIntros (Htaut) "[Hprev Hnlit]". apply bool_decide_eq_true in Htaut.
                       iApply wp_block_return_void; [reflexivity|].
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim prev_p prev); [exact Logic.I | iFrame "Hprev"].
                       iApply Kloop_elim_ret_void.
                       iApply (Kdel_int_elim j_p j); [exact Logic.I | iFrame "Hj"].
                       iApply (Kdel_int_elim nlit_p (-lit)); [exact Logic.I | iFrame "Hnlit"].
                       iApply (Kdel_bool_elim dup_p dup_b); [exact Logic.I | iFrame "Hdup"].
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
                       iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
                       iApply (Kdel_int_elim pos_p (off + i)); [exact Logic.I | iFrame "Hpos"].
                       iApply Kloop_elim_ret_void.
                       iApply (Kdel_int_elim i_p i); [exact Logic.I | iFrame "Hi"].
                       iApply (Kdel_int_elim rlen_p rlen); [exact Logic.I | iFrame "Hrlen"].
                       iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
                       iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
                       assert (Hnlit_in : In (-lit) cl_in).
                       { assert (Hprev_in_r : In prev (take (Z.to_nat rlen) lb_cur)).
                         { apply In_iff_lookup; exists (Z.to_nat j).
                           rewrite lookup_take_lt; [exact Hlk_prev | lia]. }
                         rewrite List.Forall_forall in Hall_r.
                         rewrite -Htaut; apply Hprefix_full; exact (proj1 (Hall_r prev Hprev_in_r)). }
                       assert (Hsat_taut : forall V, SatModel.sat_cnf V F0 -> SatModel.sat_clause V cl_in).
                       { intros V _. unfold SatModel.sat_clause; apply List.Exists_exists.
                         destruct (SatModel.eval_lit V lit) eqn:Hevl;
                           [exists lit; exact (conj Hlit_in Hevl) |
                            exists (-lit); split; [exact Hnlit_in |]].
                         pose proof (SatModel.eval_lit_neg V lit (proj1 Hvlit)) as Hneg.
                         unfold SatModel.lit_neg in Hneg; rewrite Hneg Hevl; reflexivity. }
                       iApply ("HQ" $! rp false lb_cur c0 db0 w0
                                 with "[%] Hst Hk Hpu Hpo Hao Hkst Hpe Hae Hplb Halb Hcore Hdb Hwatch Hsrc Hoff Hlen Hrp");
                         exact (Hid_sat_equiv lb_cur Hllbc Hiblbc Hsat_taut).
                   --- (* `prev != -lit`: `if (prev == lit) { dup = true; } j = j + 1;` *)
                       iIntros (Hntaut) "[Hprev Hnlit]". apply bool_decide_eq_false in Hntaut.
                       iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev = lit))
                                 (prev_p |-> primR Tint 1$m (Vint prev) **
                                  lit_p  |-> primR Tint 1$m (Vint lit)))
                         with "Hprev Hlit";
                         [intros ?; apply wp_cmp_locals;
                            [reflexivity | reflexivity | exact Hprev_ib | exact Hlit_ib | solve_cmp] |].
                       assert (Htk_j1 : take (Z.to_nat (j + 1)) lb_cur = take (Z.to_nat j) lb_cur ++ [prev]).
                       { replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
                         exact (take_S_lookup_Z lb_cur (Z.to_nat j) prev Hlk_prev). }
                       iSplit.
                       +++ iIntros (Heql) "[Hprev Hlit]". apply bool_decide_eq_true in Heql.
                           iStep (wp_stmt_set_local_bool inc_tu _ "dup"%pstring) with "Hdup";
                             [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hdup".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                           iIntros "Hj". iApply wp_block_nil.
                           iApply (Kdel_int_elim prev_p prev); [exact Logic.I | iFrame "Hprev"].
                           iApply Kloop_elim_normal. iNext.
                           unfold Inv_j. iExists (j + 1), true. iFrame "∗ #". iPureIntro.
                           rewrite Htk_j1.
                           split; [lia | split; [lia | split]].
                           *** split; [intros _; apply in_or_app; right; left; exact Heql | intros _; reflexivity].
                           *** intros Hin; apply in_app_or in Hin as [Hin | [Hbad | []]];
                                 [exact (Hnnlit Hin) | congruence].
                       +++ iIntros (Hnel) "[Hprev Hlit]". apply bool_decide_eq_false in Hnel.
                           iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                           iIntros "Hj". iApply wp_block_nil.
                           iApply (Kdel_int_elim prev_p prev); [exact Logic.I | iFrame "Hprev"].
                           iApply Kloop_elim_normal. iNext.
                           unfold Inv_j. iExists (j + 1), dup_b. iFrame "∗ #". iPureIntro.
                           rewrite Htk_j1.
                           split; [lia | split; [lia | split]].
                           *** split; [intros Hd; apply in_or_app; left; exact (proj1 Hdup_iff Hd) |
                                       intros Hin; apply in_app_or in Hin as [Hin | [Hbad | []]];
                                         [exact (proj2 Hdup_iff Hin) | congruence]].
                           *** intros Hin; apply in_app_or in Hin as [Hin | [Hbad | []]];
                                 [exact (Hnnlit Hin) | congruence].
                ** (* Establish `Inv_j`: *)
                   unfold Inv_j. iExists j0, false. iFrame "∗ #". iPureIntro.
                   unfold j0; destruct (Z.eqb_spec src_kind 0) as [Hsk0 | Hskn].
                   --- split; [lia | split; [lia |]].
                       rewrite List.Forall_forall in Hall_r.
                       assert (Hmiss : forall x, SatModel.lit_var x = SatModel.lit_var lit ->
                                                   ~ In x (take (Z.to_nat rlen) lb_cur)).
                       { intros x Hvar Hin. apply (Hfresh Hsk0).
                         rewrite <- Hvar; apply in_map; exact (proj1 (Hall_r x Hin)). }
                       split.
                       +++ split; [discriminate | intros Hin; exfalso; exact (Hmiss lit eq_refl Hin)].
                       +++ apply Hmiss. unfold SatModel.lit_var. apply Z.abs_opp.
                   --- split; [lia | split; [lia | split; [simpl; split; [discriminate | intros []] | simpl; intros []]]].
             ++ (* `cur != 0` (so `cur = -1`): falsified at level 0 -> `i = i + 1`! *)
                iIntros (Hne0) "Hcur". apply bool_decide_eq_false in Hne0.
                assert (Hcur_m1 : cur = -1) by lia.
                iStep (wp_stmt_op_local_const inc_tu _ "i"%pstring Badd) with "Hi";
                  [exact cadical_inc_tu_cpp17 | reflexivity |
                   exact Hi_ib | exact int_bound_1 | exact Hi1_ib | reflexivity |].
                iIntros "Hi". iApply wp_block_nil.
                iApply (Kdel_int_elim cur_p cur); [exact Logic.I | iFrame "Hcur"].
                iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
                iApply (Kdel_int_elim pos_p (off + i)); [exact Logic.I | iFrame "Hpos"].
                iApply Kloop_elim_normal. iNext.
                unfold Inv_i. iExists (i + 1), rlen, lb_cur. iFrame "∗ #". iPureIntro.
                split; [lia | split; [lia | split; [lia | split; [exact Hrlen_N |
                  split; [exact Hllbc | split; [exact Hiblbc | split; [exact Hnd_r | split; [exact Hall_next |]]]]]]]].
                intros x Hx.
                rewrite (z_slice_snoc arr_src off i lit Hoff ltac:(lia) Hlk_src) in Hx.
                apply in_app_or in Hx as [Hx_prev | [<- | []]];
                  [exact (Hcov_r x Hx_prev) | right; exact Hcur_m1].
        * (* Establish `Inv_i`: *)
          unfold Inv_i, PostQ_in. iExists 0, 0, l_learnt. iFrame "∗ #". iPureIntro.
          split; [lia | split; [lia | split; [lia | split; [exact (proj1 (cwf_vars_bnd _ _ Hcwf)) |
            split; [exact Hllb | split; [exact Hiblb | split; [simpl; constructor |
              split; [simpl; constructor | rewrite z_slice_0; intros _ []]]]]]]]].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 4.3 `IncrementalKernel::push_tagged_ext_cid(int, int, int)`         *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_push_tagged_ext_cid (this kp wit_p cid_p ef_p : ptr)
      (qs qfk qks qd qw qc qef : Qp)
      (N wit cid ent_flag : Z) (elim_fn : SatModel.var -> bool)
      (ip0 : IncProtData) (db0 : DbData) (e0 : ExtData)
      (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    IncProtWF N ip0 ->
    DbWF N elim_fn db0 ->
    ExtWF N e0 ->
    0 <= cid < db0.(kdb_num_clauses) ->
    z_nth db0.(l_cl_garb) cid 1 = 0 ->
    e0.(ke_num_ext) < e0.(ke_ext_cap) ->
    e0.(ke_num_ext_lits) + z_nth db0.(l_cl_len) cid 0 <= e0.(ke_ext_lits_cap) ->
    CdclModel.valid_lit_n N wit ->
    (ent_flag = 0 \/ ent_flag = 1) ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    incProtR this 1 ip0 **
    kp |-> structR kernel_cls qks$m **
    dbR kp qd db0 **
    extR kp 1 e0 **
    wit_p |-> primR Tint qw$m (Vint wit) **
    cid_p |-> primR Tint qc$m (Vint cid) **
    ef_p  |-> primR Tint qef$m (Vint ent_flag) **
    (Forall (rp : ptr) (ip' : IncProtData) (e' : ExtData),
       [| IncProtWF N ip' /\
          ExtWF N e' /\
          ip'.(ip_num_protected) = ip0.(ip_num_protected) /\
          ip'.(ip_ext_ent_cap)   = ip0.(ip_ext_ent_cap) /\
          ip'.(l_uvar)           = ip0.(l_uvar) /\
          ip'.(l_frozen)         = ip0.(l_frozen) /\
          ip'.(l_prot)           = ip0.(l_prot) /\
          ip'.(l_tainted)        = ip0.(l_tainted) /\
          ip'.(ip_irred_entailed) =
            (if Z.eqb ent_flag 0 then false else ip0.(ip_irred_entailed)) /\
          ip'.(l_ext_ent) =
            (if e0.(ke_num_ext) <? ip0.(ip_ext_ent_cap)
             then <[Z.to_nat e0.(ke_num_ext) := ent_flag]> ip0.(l_ext_ent)
             else ip0.(l_ext_ent)) /\
          e'.(ke_num_ext)      = e0.(ke_num_ext) + 1 /\
          e'.(ke_ext_cap)      = e0.(ke_ext_cap) /\
          e'.(ke_num_ext_lits) = e0.(ke_num_ext_lits) + z_nth db0.(l_cl_len) cid 0 /\
          e'.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
          stk_of_ext e' = (wit, clause_of_db db0 cid) :: stk_of_ext e0 /\
          ext_entry_at e' e0.(ke_num_ext) = (wit, clause_of_db db0 cid) /\
          (forall ei : Z, 0 <= ei < e0.(ke_num_ext) ->
             ext_entry_at e' ei = ext_entry_at e0 ei) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       incProtR this 1 ip' -*
       kp |-> structR kernel_cls qks$m -*
       dbR kp qd db0 -*
       extR kp 1 e' -*
       wit_p |-> primR Tint qw$m (Vint wit) -*
       cid_p |-> primR Tint qc$m (Vint cid) -*
       ef_p  |-> primR Tint qef$m (Vint ent_flag) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_push_tagged_ext_cid [this; wit_p; cid_p; ef_p] Q.
  Proof.
    intros HN Hpwf Hdb Hewf Hcid Hg0 Hec Helc Hwit Hef.
    pose proof (ewf_cnt_bnd   _ _ Hewf) as Hne_b.
    pose proof (ewf_ecap_bnd  _ _ Hewf) as Hec_b.
    pose proof (ipwf_ecap_bnd _ _ Hpwf) as Heec_b.
    pose proof (ipwf_len_ext_ent _ _ Hpwf) as Hlee.
    set (idx := e0.(ke_num_ext)) in *.
    assert (Hidx_ib  : int_bound idx)                  by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Heec_ib  : int_bound ip0.(ip_ext_ent_cap)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hef_ib   : int_bound ent_flag)             by (unfold int_bound; lia).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_pt := Qp) end.
    unfold m_inc_push_tagged_ext_cid.
    apply wp_method_block3 with (ak1 := AKInt wit) (ak2 := AKInt cid) (ak3 := AKInt ent_flag); [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hprot & Hkst & Hdb & Hext & Hwit & Hcid & Hef & HQ)".
    iEval (unfold incProtR) in "Hprot".
    iDestruct "Hprot" as "(Hnp & Hief & Heecap & Hpu & Hpf & Hpp & Hpt & Hpee & Hau & Haf & Hap & Hat & Haee)".
    iEval (unfold extR) in "Hext".
    iDestruct "Hext" as "(Hne & Hext_rest)".
    (* `int idx = k->num_ext;` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hne"; [reflexivity|].
    iIntros (idx_p) "Hk Hst Hkst Hne Hidx".
    iAssert (extR kp 1 e0) with "[Hne Hext_rest]" as "Hext".
    { unfold extR; iFrame. }
    set (le1 := if idx <? ip0.(ip_ext_ent_cap)
                then <[Z.to_nat idx := ent_flag]> ip0.(l_ext_ent)
                else ip0.(l_ext_ent)).
    (* `if (idx < ext_ent_cap) { ext_entailed_buf[idx] = ent_flag; }` *)
    match goal with |- _ (wp_block _ ?rho_ee0 (_ :: ?ss_ee0) ?K_ee0) =>
      set (ρ_ee := rho_ee0); set (ss_ee := ss_ee0); set (K_ee := K_ee0)
    end.
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idx < ip0.(ip_ext_ent_cap)))
              (idx_p |-> primR Tint 1$m (Vint idx) **
               this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
               this |-> structR inc_cls qs$m))
      with "Hidx Heecap Hst";
      [intros ?; apply wp_cmp_local_field;
         [reflexivity | reflexivity | exact Hidx_ib | exact Heec_ib | solve_cmp] |].
    assert (Hafter_ee :
      denoteModule inc_tu **
      int_arrR 1 ip0.(p_ext_ent) le1 **
      idx_p |-> primR Tint 1$m (Vint idx) **
      this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
      this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool ip0.(ip_irred_entailed)) **
      this |-> structR inc_cls qs$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
      this ,, _field (Field inc_cls (field_name.Id "num_protected"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_num_protected)) **
      this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
      this ,, _field (Field inc_cls (field_name.Id "frozen_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_frozen)) **
      this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
      this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
      int_arrR 1 ip0.(p_uvar) ip0.(l_uvar) **
      int_arrR 1 ip0.(p_frozen) ip0.(l_frozen) **
      int_arrR 1 ip0.(p_prot) ip0.(l_prot) **
      int_arrR 1 ip0.(p_tainted) ip0.(l_tainted) **
      kp |-> structR kernel_cls qks$m **
      dbR kp qd db0 **
      extR kp 1 e0 **
      wit_p |-> primR Tint qw$m (Vint wit) **
      cid_p |-> primR Tint qc$m (Vint cid) **
      ef_p  |-> primR Tint qef$m (Vint ent_flag) **
      PostQ_pt
      |-- wp_block inc_tu ρ_ee ss_ee K_ee).
    2: {
      iSplit.
      - iIntros (Hlt_ee) "(Hidx & Heecap & Hst)". apply bool_decide_eq_true in Hlt_ee.
        assert (Hlk_ee : ip0.(l_ext_ent) !! Z.to_nat idx = Some (z_nth ip0.(l_ext_ent) idx 0))
          by (apply lookup_lt_z_nth; lia).
        iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpee Haee Hst Hidx Hef";
          [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ee |].
        iIntros "Hpee Haee Hst Hidx Hef".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        assert (Hle1 : <[Z.to_nat idx := ent_flag]> ip0.(l_ext_ent) = le1)
          by (unfold le1; replace (idx <? ip_ext_ent_cap ip0) with true by lia; reflexivity).
        iEval (rewrite Hle1) in "Haee".
        iApply Hafter_ee. iFrame "∗ #".
      - iIntros (Hge_ee) "(Hidx & Heecap & Hst)". apply bool_decide_eq_false in Hge_ee.
        assert (Hle1 : ip0.(l_ext_ent) = le1)
          by (unfold le1; replace (idx <? ip_ext_ent_cap ip0) with false by lia; reflexivity).
        iEval (rewrite Hle1) in "Haee".
        iApply Hafter_ee. iFrame "∗ #". }
    unfold ρ_ee, ss_ee, K_ee; clear ρ_ee ss_ee K_ee.
    iIntros "(#Hmod' & Haee & Hidx & Heecap & Hpee & Hief & Hst & Hk & Hnp & Hpu & Hpf & Hpp & Hpt & Hau & Haf & Hap & Hat & Hkst & Hdb & Hext & Hwit & Hcid & Hef & HQ)".
    set (ief1 := if Z.eqb ent_flag 0 then false else ip0.(ip_irred_entailed)).
    (* `if (ent_flag == 0) { irred_entailed_flag = false; }` *)
    match goal with |- _ (wp_block _ ?rho_if0 (_ :: ?ss_if0) ?K_if0) =>
      set (ρ_if := rho_if0); set (ss_if := ss_if0); set (K_if := K_if0)
    end.
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (ent_flag = 0))
              (ef_p |-> primR Tint qef$m (Vint ent_flag)))
      with "Hef";
      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hef_ib | exact int_bound_0 | solve_cmp] |].
    assert (Hafter_ief :
      denoteModule inc_tu **
      this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool ief1) **
      int_arrR 1 ip0.(p_ext_ent) le1 **
      idx_p |-> primR Tint 1$m (Vint idx) **
      this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
      this |-> structR inc_cls qs$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
      this ,, _field (Field inc_cls (field_name.Id "num_protected"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_num_protected)) **
      this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
      this ,, _field (Field inc_cls (field_name.Id "frozen_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_frozen)) **
      this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
      this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
      int_arrR 1 ip0.(p_uvar) ip0.(l_uvar) **
      int_arrR 1 ip0.(p_frozen) ip0.(l_frozen) **
      int_arrR 1 ip0.(p_prot) ip0.(l_prot) **
      int_arrR 1 ip0.(p_tainted) ip0.(l_tainted) **
      kp |-> structR kernel_cls qks$m **
      dbR kp qd db0 **
      extR kp 1 e0 **
      wit_p |-> primR Tint qw$m (Vint wit) **
      cid_p |-> primR Tint qc$m (Vint cid) **
      ef_p  |-> primR Tint qef$m (Vint ent_flag) **
      PostQ_pt
      |-- wp_block inc_tu ρ_if ss_if K_if).
    2: {
      iSplit.
      - iIntros (Hef0) "Hef". apply bool_decide_eq_true in Hef0.
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "irred_entailed_flag"%pstring) with "Hief Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hief Hst".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        assert (Hief1 : Vbool false = Vbool ief1) by (f_equal; unfold ief1; rewrite Hef0 /=; reflexivity).
        iEval (rewrite Hief1) in "Hief".
        iApply Hafter_ief. iFrame "∗ #".
      - iIntros (Hef_nz) "Hef". apply bool_decide_eq_false in Hef_nz.
        assert (Hief1 : Vbool ip0.(ip_irred_entailed) = Vbool ief1)
          by (f_equal; unfold ief1; replace (ent_flag =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hef_nz); reflexivity).
        iEval (rewrite Hief1) in "Hief".
        iApply Hafter_ief. iFrame "∗ #". }
    unfold ρ_if, ss_if, K_if, PostQ_pt; clear ρ_if ss_if K_if PostQ_pt.
    iIntros "(#Hmod'' & Hief & Haee & Hidx & Heecap & Hpee & Hst & Hk & Hnp & Hpu & Hpf & Hpp & Hpt & Hau & Haf & Hap & Hat & Hkst & Hdb & Hext & Hwit & Hcid & Hef & HQ)".
    (* `k->push_ext_clause_cid(wit, cid);` *)
    iStep wp_stmt_k_push_ext_clause_cid_vars
      with "Hmod'' Hk Hst Hkst Hdb Hext Hwit Hcid";
      [reflexivity | reflexivity | reflexivity | exact HN | exact Hdb | exact Hewf |
       exact Hcid | exact Hg0 | exact Hec | exact Helc | exact Hwit |].
    iIntros (e' (Hewf' & Hne' & Hec' & Hnel' & Helc' & Hstk')) "Hk Hst Hkst Hdb Hext' Hwit Hcid".
    iApply wp_block_nil.
    iApply (Kdel_int_elim idx_p idx); [exact Logic.I | iFrame "Hidx"].
    iApply Kmeth_void_direct. iIntros (rp) "Hrp".
    set (ip' :=
      {| ip_num_protected  := ip0.(ip_num_protected);
         ip_irred_entailed := ief1;
         ip_ext_ent_cap    := ip0.(ip_ext_ent_cap);
         p_uvar    := ip0.(p_uvar);    l_uvar    := ip0.(l_uvar);
         p_frozen  := ip0.(p_frozen);  l_frozen  := ip0.(l_frozen);
         p_prot    := ip0.(p_prot);    l_prot    := ip0.(l_prot);
         p_tainted := ip0.(p_tainted); l_tainted := ip0.(l_tainted);
         p_ext_ent := ip0.(p_ext_ent); l_ext_ent := le1 |}).
    assert (Hpwf' : IncProtWF N ip').
    { pose proof (ipwf_len_ext_ent _ _ Hpwf) as Hlee0.
      pose proof (ipwf_ib_ext_ent _ _ Hpwf) as Hibe0.
      assert (Hlee1 : Z.of_nat (length le1) = ip0.(ip_ext_ent_cap))
        by (unfold le1; destruct (idx <? ip_ext_ent_cap ip0); [rewrite length_insert |]; exact Hlee0).
      assert (Hibe1 : List.Forall (fun x => x = 0 \/ x = 1) le1)
        by (unfold le1; destruct (idx <? ip_ext_ent_cap ip0); [apply Forall_insert_Z; [exact Hibe0 | exact Hef] | exact Hibe0]).
      destruct Hpwf; constructor; simpl; assumption. }
    destruct (ext_entry_at_from_stk_cons e0 e' wit (clause_of_db db0 cid) (proj1 Hne_b) Hne' Hstk')
      as [Hent_new Hent_old].
    iApply ("HQ" $! rp ip' e'
              with "[%] Hst Hk [Hnp Hief Heecap Hpu Hpf Hpp Hpt Hpee Hau Haf Hap Hat Haee] Hkst Hdb Hext' Hwit Hcid Hef Hrp");
      [|unfold incProtR; simpl; iFrame].
    exact (conj Hpwf' (conj Hewf' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Hne' (conj Hec'
             (conj Hnel' (conj Helc' (conj Hstk' (conj Hent_new Hent_old)))))))))))))))).
  Qed.

End SharedIngestAndExtProofs.


(* ========================================================================== *)
(** ** 5. Active-Invariant Transition Helpers, `drop_redundant`,              *)
(**       `build_occ`, `subst_equiv`, `simplify_root`, & `restore_and_sync`   *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(** *** 5.0 Reusable Pure `IncActiveInv` & `KernelInv` Transition Lemmas      *)
(* -------------------------------------------------------------------------- *)

Lemma active_clause_irred_in_F_irred (kd : KernelData) (j : Z) :
  0 <= j < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 ->
  z_nth kd.(kd_db).(l_cl_red)  j 1 = 0 ->
  In (clause_of_db kd.(kd_db) j) (F_irred_of kd).
Proof.
  intros Hj Hg0 Hr0.
  unfold F_irred_of; apply in_or_app; right.
  unfold active_irred_clauses; apply in_map.
  unfold active_irred_cids; apply filter_In; split.
  - apply in_map_iff; exists (Z.to_nat j); split; [lia | apply in_seq; lia].
  - unfold clause_irred_b, clause_active_b.
    rewrite Hg0 Hr0 !Z.eqb_refl !andb_true_r.
    apply andb_true_iff; split; apply Z.leb_le || apply Z.ltb_lt; lia.
Qed.

Lemma active_clause_irred_entailed (kd : KernelData) (j : Z) :
  0 <= j < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 ->
  z_nth kd.(kd_db).(l_cl_red)  j 1 = 0 ->
  SatModel.entails (F_irred_of kd) (clause_of_db kd.(kd_db) j).
Proof.
  intros Hj Hg0 Hr0 V HV.
  pose proof (active_clause_irred_in_F_irred kd j Hj Hg0 Hr0) as Hin.
  unfold SatModel.sat_cnf in HV; rewrite List.Forall_forall in HV.
  exact (HV _ Hin).
Qed.

Definition idt_backtrack_0 (idt : IncData) (c' : CoreData) : IncData :=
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

Lemma active_backtrack_0_preserves_inv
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
  let idt1 := idt_backtrack_0 idt c' in
  IncActiveInv F_Added C_pending CB_pending idt1 /\
  F_irred_of idt1.(id_kd) = F_irred_of idt.(id_kd).
Proof.
  intros Hact Hcwf' Hmv' Hku' Hlvl' Hev' Hel' Hl0' idt1.
  pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
  pose proof (cwf_vars_bnd _ _ Hcwf') as HN_b.
  assert (HF_irr : F_irred_of idt1.(id_kd) = F_irred_of idt.(id_kd))
    by (unfold F_irred_of, level0_unit_clauses, idt1, idt_backtrack_0; simpl; rewrite Hl0'; reflexivity).
  assert (HF_ka : F_kernel_active idt1 = F_kernel_active idt)
    by reflexivity.
  assert (Hdb' : DbWF c'.(kc_max_var) (elim_of_core c') idt.(id_kd).(kd_db)).
  { rewrite Hmv'.
    apply (DbWF_mono_elim_false _ (elim_of_core idt.(id_kd).(kd_core)));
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

Definition idt_set_perm_unsat (idt : IncData) : IncData :=
  {| id_ctrl :=
       {| ic_kp              := idt.(id_ctrl).(ic_kp);
          ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
          ic_perm_unsat      := true;
          ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
          ic_assump_level    := idt.(id_ctrl).(ic_assump_level) |};
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := idt.(id_scratch);
     id_kd      := idt.(id_kd) |}.

Lemma active_sync_perm_unsat_from_kc_unsat
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_kd).(kd_core).(kc_unsat) = true ->
  IncActiveInv F_Added C_pending CB_pending (idt_set_perm_unsat idt).
Proof.
  intros Hact Hku.
  destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu0.
  - assert (Heq : idt_set_perm_unsat idt = idt)
      by (unfold idt_set_perm_unsat; destruct idt as [ic ? ? ? ? ?]; destruct ic; simpl in *; subst; reflexivity).
    rewrite Heq; exact Hact.
  - pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    unfold F_kernel_active in Hkinv0; rewrite Hpu0 in Hkinv0.
    pose proof (ksi_unsat _ _ (kinv_sem _ _ Hkinv0) Hku) as Huns_fin.
    pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0) as Heq_add.
    assert (Huns_add : SatModel.unsatisfiable F_Added)
      by (intros [V HV]; apply Huns_fin; exists V; exact (proj1 (Heq_add V) HV)).
    assert (Hkd_eq : idt.(id_kd) = kd_set_unsat idt.(id_kd)).
    { unfold kd_set_unsat, core_set_unsat.
      destruct (idt.(id_kd)) as [c h db w o e]; destruct c; simpl in *; subst; reflexivity. }
    assert (Hic' : IncCtrlWF idt.(id_kd).(kd_core).(kc_max_var) (idt_set_perm_unsat idt).(id_ctrl))
      by (destruct (iai_ctrl _ _ _ _ Hact); constructor; simpl; assumption).
    constructor; simpl;
      try exact (iai_synced _ _ _ _ Hact);
      try exact (iai_al_bnd _ _ _ _ Hact);
      try exact Hic';
      try exact (iai_orig _ _ _ _ Hact);
      try exact (iai_prot _ _ _ _ Hact);
      try exact (iai_query _ _ _ _ Hact);
      try exact (iai_scratch _ _ _ _ Hact);
      try exact (iai_abuf_sem _ _ _ _ Hact);
      try exact (iai_cbld_sem _ _ _ _ Hact);
      try exact (iai_assump_levels _ _ _ _ Hact);
      try exact (iai_above_assump _ _ _ _ Hact).
    + unfold F_kernel_active; simpl.
      rewrite Hkd_eq.
      exact (KernelInv_set_unsat_singleton_nil _ _ Hkinv0).
    + intros _; exact Hku.
    + split; [intros _; exact Huns_add | intros Hbad; discriminate].
    + destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
      refine (conj Hp1 (conj (fun Hbad => _) (conj Hp3 (conj Hp4 Hp5)))); discriminate.
    + intros Hbad; discriminate.
    + intros Hbad; discriminate.
Qed.

Definition idt_set_both_unsat
    (idt : IncData) (sc' : IncScratchData) (kd_base : KernelData) : IncData :=
  {| id_ctrl :=
       {| ic_kp              := idt.(id_ctrl).(ic_kp);
          ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
          ic_perm_unsat      := true;
          ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
          ic_assump_level    := 0 |};
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := sc';
     id_kd      := kd_set_unsat kd_base |}.

Lemma active_level0_unsat_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (sc' : IncScratchData) (kd_base : KernelData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  KernelInv (F_kernel_active idt) kd_base ->
  kd_base.(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) ->
  kd_base.(kd_core).(kc_unsat)   = false ->
  kd_base.(kd_core).(kc_level)   = 0 ->
  IncScratchWF idt.(id_kd).(kd_core).(kc_max_var) sc' ->
  SatModel.unsatisfiable (F_irred_of kd_base) ->
  IncActiveInv F_Added C_pending CB_pending (idt_set_both_unsat idt sc' kd_base).
Proof.
  intros Hact Hpu0 Hkinv_b Hmv_b Hku_b Hlvl_b Hsc' Huns_irr.
  unfold F_kernel_active in Hkinv_b; rewrite Hpu0 in Hkinv_b.
  destruct (ksi_active _ _ (kinv_sem _ _ Hkinv_b) Hku_b) as [Hpre_b _].
  assert (Huns_fin : SatModel.unsatisfiable (F_finalized_of (id_orig idt)))
    by (intros Hsat_f; exact (Huns_irr (InprocessingModel.pi_unsat_sound _ _ _ Hpre_b Hsat_f))).
  pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0) as Heq_add.
  assert (Huns_add : SatModel.unsatisfiable F_Added)
    by (intros [V HV]; apply Huns_fin; exists V; exact (proj1 (Heq_add V) HV)).
  pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv_b)) as HN_b.
  assert (Hic' : IncCtrlWF kd_base.(kd_core).(kc_max_var)
                           (idt_set_both_unsat idt sc' kd_base).(id_ctrl)).
  { constructor; simpl; [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)) | lia]. }
  constructor; simpl;
    try exact (iai_synced _ _ _ _ Hact);
    try (rewrite Hlvl_b; lia);
    try exact Hic';
    try (rewrite Hmv_b; exact (iai_orig _ _ _ _ Hact));
    try (rewrite Hmv_b; exact (iai_prot _ _ _ _ Hact));
    try (rewrite Hmv_b; exact (iai_query _ _ _ _ Hact));
    try (rewrite Hmv_b; exact Hsc');
    try exact (iai_abuf_sem _ _ _ _ Hact);
    try exact (iai_cbld_sem _ _ _ _ Hact).
  - unfold F_kernel_active; simpl.
    exact (KernelInv_set_unsat_singleton_nil _ _ Hkinv_b).
  - intros _; reflexivity.
  - split; [intros _; exact Huns_add | intros Hbad; discriminate].
  - cbv zeta; simpl; rewrite Hmv_b.
    destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
    refine (conj Hp1 (conj (fun Hbad => _) (conj Hp3 (conj Hp4 Hp5)))); discriminate.
  - intros d Hd; lia.
  - intros Hbad; discriminate.
  - intros Hbad; discriminate.
Qed.

Definition idt_update_kd_sc
    (idt : IncData) (sc' : IncScratchData) (kd' : KernelData) : IncData :=
  {| id_ctrl :=
       {| ic_kp              := idt.(id_ctrl).(ic_kp);
          ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
          ic_perm_unsat      := false;
          ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
          ic_assump_level    := 0 |};
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := sc';
     id_kd      := kd' |}.

Lemma active_level0_equiv_step_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (sc' : IncScratchData) (kd' : KernelData) :
  let N := idt.(id_kd).(kd_core).(kc_max_var) in
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  idt.(id_kd).(kd_core).(kc_unsat) = false ->
  KernelInv (F_kernel_active idt) kd' ->
  kd'.(kd_core).(kc_max_var) = N ->
  kd'.(kd_core).(kc_unsat)   = false ->
  kd'.(kd_core).(kc_level)   = 0 ->
  (forall v : Z, 1 <= v <= N -> prot_fn_of N idt.(id_prot) v = true ->
     elim_of_core kd'.(kd_core) v = false) ->
  kd'.(kd_ext) = idt.(id_kd).(kd_ext) ->
  IncScratchWF N sc' ->
  InprocessingModel.equiv_cnf (F_irred_of idt.(id_kd)) (F_irred_of kd') ->
  IncActiveInv F_Added C_pending CB_pending (idt_update_kd_sc idt sc' kd').
Proof.
  intros N Hact Hpu0 Hku0 Hkinv' Hmv' Hku' Hlvl' Hel_prot He' Hsc' Hequiv.
  pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv')) as HN_b.
  assert (HF_ka : F_kernel_active (idt_update_kd_sc idt sc' kd') = F_kernel_active idt)
    by (unfold F_kernel_active; simpl; rewrite Hpu0; reflexivity).
  assert (Hic' : IncCtrlWF kd'.(kd_core).(kc_max_var)
                           (idt_update_kd_sc idt sc' kd').(id_ctrl)).
  { constructor; simpl; [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)) | lia]. }
  constructor; simpl;
    try (rewrite HF_ka; exact Hkinv');
    try (intros Hbad; discriminate);
    try exact (iai_synced _ _ _ _ Hact);
    try (rewrite Hlvl'; lia);
    try exact Hic';
    try (rewrite Hmv'; exact (iai_orig _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_prot _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_query _ _ _ _ Hact));
    try (rewrite Hmv'; exact Hsc');
    try exact (iai_abuf_sem _ _ _ _ Hact);
    try exact (iai_cbld_sem _ _ _ _ Hact).
  - split; [intros Hbad; discriminate | intros _; exact (proj2 (iai_added_sem _ _ _ _ Hact) Hpu0)].
  - cbv zeta; simpl; rewrite Hmv'; fold N.
    destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
    refine (conj Hp1 (conj (fun _ _ => Hel_prot) (conj Hp3 (conj Hp4 Hp5)))).
  - intros d Hd; lia.
  - cbv zeta; simpl; rewrite Hmv' He'; fold N.
    intros _ _ Hpos.
    destruct (iai_uspi_protected _ _ _ _ Hact Hpu0 Hku0 Hpos) as [Huspi0 Haw0].
    split; [exact (AdvancedInprocModel.uspi_equiv_cnf _ _ _ _ _ Huspi0 Hequiv) | exact Haw0].
  - rewrite He'.
    intros _ _ Hirr.
    destruct (iai_restore_sem _ _ _ _ Hact Hpu0 Hku0 Hirr) as [Hent0 Hext0].
    split; [intros V HV; exact (proj1 (Hequiv V) (Hent0 V HV)) | exact Hext0].
Qed.

(* -------------------------------------------------------------------------- *)
(** *** 5.1 Pure Helpers for `drop_redundant`, `build_occ`, `subst_equiv`,    *)
(**         & `simplify_root`                                                 *)
(* -------------------------------------------------------------------------- *)

Lemma db_mark_red_garb_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_red) cid 1 <> 0 ->
  let db' := db_mark_garb kd.(kd_db) cid in
  let kd' := {| kd_core  := kd.(kd_core);
                kd_heur  := kd.(kd_heur);
                kd_db    := db';
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := kd.(kd_ext) |} in
  KernelInv F_orig kd' /\
  F_irred_of kd' = F_irred_of kd /\
  (SimplifiedInv kd -> SimplifiedInv kd') /\
  (forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
     z_nth db'.(l_cl_garb) j 1 = 0 ->
     j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
     clause_of_db db' j = clause_of_db kd.(kd_db) j).
Proof.
  intros Hinv Hlvl0 Hcid Hred_nz db' kd'.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd Hinv) as Hdb.
  pose proof (db_mark_garb_wf _ _ _ cid Hdb Hcid) as Hdb'; fold db' in Hdb'.
  pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hcnt_b.
  pose proof (dbwf_len_garb _ _ _ Hdb) as Hlg.
  assert (Hsurv : forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
    z_nth db'.(l_cl_garb) j 1 = 0 ->
    j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
    clause_of_db db' j = clause_of_db kd.(kd_db) j).
  { intros j Hj Hgj; unfold db', db_mark_garb in Hgj; simpl in Hgj.
    destruct (Z.eq_dec j cid) as [-> | Hne]; [rewrite z_nth_insert_eq in Hgj; lia|].
    rewrite z_nth_insert_ne in Hgj; [|lia..].
    exact (conj Hne (conj Hgj eq_refl)). }
  assert (Hcids_eq : active_irred_cids db' = active_irred_cids kd.(kd_db)).
  { unfold active_irred_cids; simpl.
    apply filter_ext_in; intros j Hj.
    apply in_map_iff in Hj as [jn [<- Hjn]]; apply in_seq in Hjn.
    unfold clause_irred_b, clause_active_b; simpl.
    destruct (Z.eq_dec (Z.of_nat jn) cid) as [-> | Hne].
    - replace (z_nth (l_cl_red (kd_db kd)) cid 1 =? 0) with false
        by (symmetry; apply Z.eqb_neq; exact Hred_nz).
      rewrite !andb_false_r; reflexivity.
    - rewrite z_nth_insert_ne; [reflexivity | lia..]. }
  assert (HF_eq : F_irred_of kd' = F_irred_of kd).
  { unfold F_irred_of, active_irred_clauses; simpl.
    rewrite Hcids_eq; reflexivity. }
  assert (Hsimp : SimplifiedInv kd -> SimplifiedInv kd').
  { intros [Hs1 [Hs2 Hs3]].
    refine (conj Hs1 (conj Hs2 _)).
    intros j Hj Hgj; simpl in Hj, Hgj.
    destruct (Hsurv j Hj Hgj) as [_ [Hgj0 _]].
    exact (Hs3 j Hj Hgj0). }
  assert (Hinv' : KernelInv F_orig kd').
  { constructor; simpl;
      [exact Hcwf | exact (kinv_heur F_orig kd Hinv) | exact Hdb' |
       exact (kinv_watch F_orig kd Hinv) | exact (kinv_occ F_orig kd Hinv) |
       exact (kinv_ext F_orig kd Hinv) |].
    constructor; simpl.
    - exact (ksi_unsat F_orig kd (kinv_sem F_orig kd Hinv)).
    - intros Hnu.
      destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [Hpre [Hent _]].
      change (level0_unit_clauses (kd_core kd) ++ active_irred_clauses db') with (F_irred_of kd').
      rewrite HF_eq.
      refine (conj Hpre (conj _ (reason_inv_level0 kd' Hcwf Hlvl0))).
      intros j Hj Hgj; destruct (Hsurv j Hj Hgj) as [_ [Hgj0 _]].
      exact (Hent j Hj Hgj0). }
  exact (conj Hinv' (conj HF_eq (conj Hsimp Hsurv))).
Qed.

Lemma inc_occ_chain_unchanged_above
    (ocid onext : list Z) (num_occ idx_upd cid_v nxt_v : Z)
    (fuel : nat) (oid : Z) :
  (forall u : Z, 0 <= u < num_occ -> -1 <= z_nth onext u (-1) < u) ->
  num_occ <= idx_upd ->
  -1 <= oid < num_occ ->
  occ_chain (<[Z.to_nat idx_upd := cid_v]> ocid)
            (<[Z.to_nat idx_upd := nxt_v]> onext) fuel oid =
  occ_chain ocid onext fuel oid.
Proof.
  intros Hnext Hupd.
  revert oid.
  induction fuel as [|f IH]; intros oid Hoid; [reflexivity|].
  cbn [occ_chain].
  destruct (Z.ltb_spec oid 0) as [_ | H0]; [reflexivity|].
  rewrite !list_lookup_insert_ne; [|lia..].
  destruct (ocid !! Z.to_nat oid) as [c|]; [|reflexivity].
  destruct (onext !! Z.to_nat oid) as [nxt|] eqn:Hon; [|reflexivity].
  pose proof (z_nth_lookup onext oid (-1) nxt H0 Hon) as Hzn.
  destruct (Hnext oid ltac:(lia)) as [Hn_lo Hn_hi].
  f_equal; apply IH; lia.
Qed.

Lemma inc_occ_chain_fuel_ext
    (ocid onext : list Z) (num_occ : Z) (f1 f2 : nat) (oid : Z) :
  (forall u : Z, 0 <= u < num_occ -> -1 <= z_nth onext u (-1) < u) ->
  -1 <= oid < Z.of_nat f1 ->
  Z.of_nat f1 <= num_occ ->
  (f1 <= f2)%nat ->
  occ_chain ocid onext f2 oid = occ_chain ocid onext f1 oid.
Proof.
  intros Hnext.
  revert f2 oid.
  induction f1 as [|f1' IH]; intros f2 oid Hoid Hf1 Hle.
  - destruct f2; cbn [occ_chain]; [reflexivity|].
    replace (oid <? 0) with true by lia; reflexivity.
  - destruct f2 as [|f2']; [lia|].
    cbn [occ_chain].
    destruct (Z.ltb_spec oid 0) as [_ | H0]; [reflexivity|].
    destruct (ocid !! Z.to_nat oid) as [c|]; [|reflexivity].
    destruct (onext !! Z.to_nat oid) as [nxt|] eqn:Hon; [|reflexivity].
    pose proof (z_nth_lookup onext oid (-1) nxt H0 Hon) as Hzn.
    destruct (Hnext oid ltac:(lia)) as [Hn_lo Hn_hi].
    f_equal; apply IH; lia.
Qed.

Definition inc_occ_push_node (o : OccData) (ls cid : Z) : OccData :=
  let oid    := o.(ko_num_occ) in
  let prev_h := z_nth o.(l_ohead) ls (-1) in
  {| ko_num_occ := oid + 1;
     p_ohead := o.(p_ohead); l_ohead := <[Z.to_nat ls  := oid]>    o.(l_ohead);
     p_ocid  := o.(p_ocid);  l_ocid  := <[Z.to_nat oid := cid]>    o.(l_ocid);
     p_onext := o.(p_onext); l_onext := <[Z.to_nat oid := prev_h]> o.(l_onext);
     p_pbuf  := o.(p_pbuf);  l_pbuf  := o.(l_pbuf);
     p_nbuf  := o.(p_nbuf);  l_nbuf  := o.(l_nbuf) |}.

Lemma inc_occ_push_node_spec (N NC CCAP LCAP : Z) (o : OccData) (ls cid : Z) :
  0 <= N <= MAX_KERNEL_VARS ->
  NC <= MAX_ARENA_CAP ->
  LCAP <= MAX_ARENA_CAP ->
  OccWF N CCAP LCAP o ->
  OccActiveWF N NC o ->
  o.(ko_num_occ) < LCAP ->
  0 <= ls < 2 * N ->
  0 <= cid < NC ->
  let o' := inc_occ_push_node o ls cid in
  OccWF N CCAP LCAP o' /\
  OccActiveWF N NC o' /\
  occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
            (z_nth o'.(l_ohead) ls (-1)) =
    cid :: occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
                     (z_nth o.(l_ohead) ls (-1)) /\
  (forall s : Z, 0 <= s < 2 * N -> s <> ls ->
     occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
               (z_nth o'.(l_ohead) s (-1)) =
     occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
               (z_nth o.(l_ohead) s (-1))).
Proof.
  intros HN HNC HLC Howf Haowf Hlt_cap Hls Hcid o'.
  set (oid    := o.(ko_num_occ)) in *.
  set (prev_h := z_nth o.(l_ohead) ls (-1)) in *.
  pose proof (owf_cnt_bnd  _ _ _ _ Howf) as Hcnt_b; fold oid in Hcnt_b.
  pose proof (owf_len_head _ _ _ _ Howf) as Hlh.
  pose proof (owf_len_cid  _ _ _ _ Howf) as Hlc.
  pose proof (owf_len_next _ _ _ _ Howf) as Hln.
  pose proof (oawf_head_rng _ _ _ Haowf ls Hls) as Hph_b; fold oid prev_h in Hph_b.
  assert (Howf' : OccWF N CCAP LCAP o').
  { unfold o', inc_occ_push_node; fold oid prev_h.
    constructor; simpl; try lia;
      try exact (owf_len_pbuf _ _ _ _ Howf);
      try exact (owf_len_nbuf _ _ _ _ Howf);
      try exact (owf_ib_pbuf _ _ _ _ Howf);
      try exact (owf_ib_nbuf _ _ _ _ Howf).
    - rewrite length_insert; exact Hlh.
    - rewrite length_insert; exact Hlc.
    - rewrite length_insert; exact Hln.
    - apply Forall_insert_Z; [exact (owf_ib_head _ _ _ _ Howf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [exact (owf_ib_cid  _ _ _ _ Howf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [exact (owf_ib_next _ _ _ _ Howf) | unfold int_bound, MAX_ARENA_CAP in *; lia]. }
  assert (Haowf' : OccActiveWF N NC o').
  { unfold o', inc_occ_push_node; fold oid prev_h.
    constructor; simpl.
    - intros s Hs.
      destruct (Z.eq_dec s ls) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia |
         rewrite z_nth_insert_ne; [pose proof (oawf_head_rng _ _ _ Haowf s Hs); lia | lia..]].
    - intros u Hu.
      destruct (Z.eq_dec u oid) as [-> | Hne].
      + rewrite !z_nth_insert_eq; [exact (conj Hcid Hph_b) | lia..].
      + assert (Hu0 : 0 <= u < oid) by lia.
        destruct (oawf_node_rng _ _ _ Haowf u Hu0) as [Hc_u Hn_u].
        rewrite !z_nth_insert_ne; [exact (conj Hc_u Hn_u) | lia..]. }
  assert (Hnext0 : forall u : Z, 0 <= u < oid -> -1 <= z_nth o.(l_onext) u (-1) < u)
    by (intros u Hu; exact (proj2 (oawf_node_rng _ _ _ Haowf u Hu))).
  split; [exact Howf' | split; [exact Haowf' | split]].
  - unfold o', inc_occ_push_node; simpl; fold oid prev_h.
    replace (Z.to_nat (oid + 1)) with (S (Z.to_nat oid)) by lia.
    rewrite z_nth_insert_eq; [|lia].
    cbn [occ_chain].
    replace (oid <? 0) with false by lia.
    rewrite !list_lookup_insert_eq; [|lia..].
    f_equal.
    exact (inc_occ_chain_unchanged_above o.(l_ocid) o.(l_onext) oid oid cid prev_h
             (Z.to_nat oid) prev_h Hnext0 ltac:(lia) Hph_b).
  - intros s Hs Hne.
    unfold o', inc_occ_push_node; simpl; fold oid prev_h.
    rewrite z_nth_insert_ne; [|lia..].
    pose proof (oawf_head_rng _ _ _ Haowf s Hs) as Hs_b; fold oid in Hs_b.
    rewrite (inc_occ_chain_unchanged_above o.(l_ocid) o.(l_onext) oid oid cid prev_h
               (Z.to_nat (oid + 1)) (z_nth o.(l_ohead) s (-1)) Hnext0 ltac:(lia) Hs_b).
    apply (inc_occ_chain_fuel_ext o.(l_ocid) o.(l_onext) oid (Z.to_nat oid) (Z.to_nat (oid + 1))
             (z_nth o.(l_ohead) s (-1)) Hnext0); lia.
Qed.

Lemma inc_take_2_insert_0_1 (xs : list Z) (a b : Z) :
  (2 <= length xs)%nat ->
  take 2 (<[1%nat := b]> (<[0%nat := a]> xs)) = [a; b].
Proof.
  destruct xs as [|x0 [|x1 rest]]; simpl; [lia | lia | reflexivity].
Qed.

Lemma inc_z_slice_disjoint_eq
    (l1 l2 : list Z) (c_off c_len off len : Z) :
  0 <= off ->
  0 <= len ->
  (off + len <= c_off \/ c_off + c_len <= off) ->
  (forall idx : Z, 0 <= idx -> (idx < c_off \/ c_off + c_len <= idx) ->
     l1 !! Z.to_nat idx = l2 !! Z.to_nat idx) ->
  z_slice l1 off len = z_slice l2 off len.
Proof.
  intros Hoff Hlen Hdisj Hout.
  unfold z_slice.
  apply list_eq; intros i.
  destruct (lt_dec i (Z.to_nat len)) as [Hi | Hi];
    [|rewrite !lookup_take_ge; [reflexivity | lia..]].
  rewrite !lookup_take_lt; [|lia..].
  rewrite !lookup_drop.
  replace (Z.to_nat off + i)%nat with (Z.to_nat (off + Z.of_nat i)) by lia.
  apply Hout; lia.
Qed.

Lemma inc_extend_equiv_pair_lifo_spec
    (V : SatModel.valuation) (v repr_lit : Z) :
  0 < v ->
  repr_lit <> 0 ->
  SatModel.lit_var repr_lit <> v ->
  let V2 := InprocessingModel.extend_entry
              (InprocessingModel.extend_entry V (-v, [-v; repr_lit]))
              (v, [v; -repr_lit]) in
  V2 v = SatModel.eval_lit V repr_lit /\
  (forall u : Z, u <> v -> V2 u = V u).
Proof.
  intros Hv Hrnz Hvar_ne V2.
  set (V1 := InprocessingModel.extend_entry V (-v, [-v; repr_lit])) in *.
  assert (HV1_oth : forall u : Z, u <> v -> V1 u = V u).
  { intros u Hu. unfold V1, InprocessingModel.extend_entry.
    destruct (InprocessingModel.eval_clause_b V [-v; repr_lit]); [reflexivity|].
    unfold InprocessingModel.set_lit_true, SatModel.lit_var.
    replace (Z.abs (-v)) with v by lia.
    replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hu); reflexivity. }
  assert (HV2_oth : forall u : Z, u <> v -> V2 u = V u).
  { intros u Hu. unfold V2, InprocessingModel.extend_entry.
    destruct (InprocessingModel.eval_clause_b V1 [v; -repr_lit]); [exact (HV1_oth u Hu)|].
    unfold InprocessingModel.set_lit_true, SatModel.lit_var.
    replace (Z.abs v) with v by lia.
    replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hu).
    exact (HV1_oth u Hu). }
  split; [|exact HV2_oth].
  assert (Hev_r1 : SatModel.eval_lit V1 repr_lit = SatModel.eval_lit V repr_lit)
    by (unfold SatModel.eval_lit; rewrite (HV1_oth _ Hvar_ne); reflexivity).
  assert (Hev_nr1 : SatModel.eval_lit V1 (-repr_lit) = negb (SatModel.eval_lit V repr_lit)).
  { pose proof (SatModel.eval_lit_neg V1 repr_lit Hrnz) as Hn1.
    unfold SatModel.lit_neg in Hn1; rewrite Hn1 Hev_r1; reflexivity. }
  assert (HV1_v : V1 v = SatModel.eval_lit V repr_lit -> V2 v = SatModel.eval_lit V repr_lit).
  { intros H1v. unfold V2, InprocessingModel.extend_entry, InprocessingModel.eval_clause_b; simpl.
    assert (Hev_v1 : SatModel.eval_lit V1 v = V1 v)
      by (unfold SatModel.eval_lit, SatModel.lit_var; replace (0 <? v) with true by lia;
          replace (Z.abs v) with v by lia; reflexivity).
    rewrite Hev_v1 H1v Hev_nr1 orb_false_r.
    destruct (SatModel.eval_lit V repr_lit); simpl; exact H1v. }
  assert (Hev_nv : SatModel.eval_lit V (-v) = negb (V v))
    by (unfold SatModel.eval_lit, SatModel.lit_var; replace (0 <? -v) with false by lia;
        replace (Z.abs (-v)) with v by lia; reflexivity).
  destruct (SatModel.eval_lit V repr_lit) eqn:Hevr.
  - unfold V2, V1, InprocessingModel.extend_entry, InprocessingModel.eval_clause_b; simpl.
    rewrite Hev_nv Hevr orb_true_r /=.
    assert (Hev_v : SatModel.eval_lit V v = V v)
      by (unfold SatModel.eval_lit, SatModel.lit_var; replace (0 <? v) with true by lia;
          replace (Z.abs v) with v by lia; reflexivity).
    pose proof (SatModel.eval_lit_neg V repr_lit Hrnz) as Hnr0; unfold SatModel.lit_neg in Hnr0.
    rewrite Hev_v Hnr0 Hevr /= !orb_false_r.
    destruct (V v) eqn:HVv; [exact HVv|].
    unfold InprocessingModel.set_lit_true, SatModel.lit_var.
    replace (Z.abs v) with v by lia; rewrite Z.eqb_refl.
    replace (0 <? v) with true by lia; reflexivity.
  - apply HV1_v.
    unfold V1, InprocessingModel.extend_entry, InprocessingModel.eval_clause_b; simpl.
    rewrite Hev_nv Hevr !orb_false_r.
    destruct (V v) eqn:HVv; simpl.
    + unfold InprocessingModel.set_lit_true, SatModel.lit_var.
      replace (Z.abs (-v)) with v by lia; rewrite Z.eqb_refl.
      replace (0 <? -v) with false by lia; reflexivity.
    + exact HVv.
Qed.

Lemma inc_sat_clause_subst_pullback
    (V V2 : SatModel.valuation) (v repr_lit : Z) (cl : SatModel.clause) :
  0 < v ->
  repr_lit <> 0 ->
  SatModel.lit_var repr_lit <> v ->
  V2 v = SatModel.eval_lit V repr_lit ->
  (forall u : Z, u <> v -> V2 u = V u) ->
  List.Forall (fun l => l <> 0) cl ->
  (SatModel.sat_clause V (InprocessingModel.subst_clause v repr_lit cl) <->
   SatModel.sat_clause V2 cl).
Proof.
  intros Hv Hrnz Hvar_ne HV2_v HV2_oth Hnz.
  assert (Hev_eq : forall q : Z, q <> 0 ->
    SatModel.eval_lit V (InprocessingModel.subst_lit v repr_lit q) = SatModel.eval_lit V2 q).
  { intros q Hqnz. unfold InprocessingModel.subst_lit.
    destruct (Z.eqb_spec q v) as [-> | Hqv].
    - unfold SatModel.eval_lit at 2, SatModel.lit_var.
      replace (0 <? v) with true by lia; replace (Z.abs v) with v by lia; symmetry; exact HV2_v.
    - destruct (Z.eqb_spec q (-v)) as [-> | Hqnv].
      + pose proof (SatModel.eval_lit_neg V repr_lit Hrnz) as Hnr; unfold SatModel.lit_neg in Hnr.
        unfold SatModel.eval_lit at 2, SatModel.lit_var.
        replace (0 <? -v) with false by lia; replace (Z.abs (-v)) with v by lia.
        rewrite HV2_v Hnr; reflexivity.
      + assert (Hqvar : SatModel.lit_var q <> v) by (unfold SatModel.lit_var; lia).
        unfold SatModel.eval_lit; rewrite (HV2_oth _ Hqvar); reflexivity. }
  unfold SatModel.sat_clause, InprocessingModel.subst_clause.
  rewrite !List.Exists_exists; rewrite List.Forall_forall in Hnz.
  split.
  - intros [y [Hy Hevy]]; apply in_map_iff in Hy as [q [<- Hq]].
    exists q; split; [exact Hq | rewrite -(Hev_eq q (Hnz q Hq)); exact Hevy].
  - intros [q [Hq Hevq]].
    exists (InprocessingModel.subst_lit v repr_lit q); split;
      [apply in_map; exact Hq | rewrite (Hev_eq q (Hnz q Hq)); exact Hevq].
Qed.

Lemma inc_subst_equiv_preserves_kernel_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (v repr_lit : Z)
    (lb2 lits_fin : list Z) (e2 : ExtData) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  kd0.(kd_core).(kc_level) = 0 ->
  1 <= v <= kd0.(kd_core).(kc_max_var) ->
  elim_of_core kd0.(kd_core) v = false ->
  assign_of_core kd0.(kd_core) v = 0 ->
  CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) repr_lit ->
  SatModel.lit_var repr_lit <> v ->
  elim_of_core kd0.(kd_core) (SatModel.lit_var repr_lit) = false ->
  SatModel.entails (F_irred_of kd0) [v; -repr_lit] ->
  SatModel.entails (F_irred_of kd0) [-v; repr_lit] ->
  Z.of_nat (length lb2) = kd0.(kd_core).(kc_max_var) + 2 ->
  List.Forall int_bound lb2 ->
  ExtWF kd0.(kd_core).(kc_max_var) e2 ->
  stk_of_ext e2 = (-v, [-v; repr_lit]) :: (v, [v; -repr_lit]) :: stk_of_ext kd0.(kd_ext) ->
  Z.of_nat (length lits_fin) = kd0.(kd_db).(kdb_lits_cap) ->
  List.Forall int_bound lits_fin ->
  (forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) ->
     z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0 ->
     z_slice lits_fin (z_nth kd0.(kd_db).(l_cl_off) j 0) (z_nth kd0.(kd_db).(l_cl_len) j 0) =
     InprocessingModel.subst_clause v repr_lit (clause_of_db kd0.(kd_db) j)) ->
  let c' := core_eliminate_var kd0.(kd_core) v in
  let h' :=
    {| kh_conflicts     := kd0.(kd_heur).(kh_conflicts);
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
       p_learnt := kd0.(kd_heur).(p_learnt); l_learnt := lb2 |} in
  let db' := db_replace_lits kd0.(kd_db) lits_fin in
  let kd' := {| kd_core := c'; kd_heur := h'; kd_db := db';
                kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := e2 |} in
  KernelInv F_orig kd' /\
  F_irred_of kd' = InprocessingModel.subst_cnf v repr_lit (F_irred_of kd0) /\
  List.Forall (List.Forall (fun l => l <> 0)) (F_irred_of kd0).
Proof.
  intros Hinv0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hv_repr Hvar_ne Hel_repr Hent1 Hent2
         Hllb2 Hib_lb2 Hewf2 Hstk2 Hllits_f Hiblits_f Hsub_done c' h' db' kd'.
  set (c0  := kd0.(kd_core)) in *.
  set (db0 := kd0.(kd_db))   in *.
  set (N   := c0.(kc_max_var)) in *.
  set (NC  := db0.(kdb_num_clauses)) in *.
  pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 NC in Hcwf0.
  pose proof (kinv_heur F_orig kd0 Hinv0) as Hhwf0; fold N in Hhwf0.
  pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold c0 db0 N in Hdb0.
  pose proof (dbwf_cnt_bnd _ _ _ Hdb0) as Hnc_b; fold NC in Hnc_b.
  pose proof (cwf_len_velim _ _ Hcwf0) as Hlve0.
  destruct (core_eliminate_var_wf NC c0 v Hcwf0 Hv_bnd Hel_v Ha_v) as [Hcwf' Hl0_eq];
    fold c' in Hcwf', Hl0_eq.
  assert (Hhwf' : HeurWF N h') by (destruct Hhwf0; constructor; simpl; auto).
  pose proof (CdclModel.valid_lit_n_neg N repr_lit Hv_repr) as Hvn_repr.
  assert (Hvar_nrepr : SatModel.lit_var (-repr_lit) = SatModel.lit_var repr_lit)
    by (unfold SatModel.lit_var; lia).
  assert (Hsubst_lit_wf : forall q : Z,
    CdclModel.valid_lit_n N q ->
    elim_of_core c0 (SatModel.lit_var q) = false ->
    CdclModel.valid_lit_n N (InprocessingModel.subst_lit v repr_lit q) /\
    elim_of_core c' (SatModel.lit_var (InprocessingModel.subst_lit v repr_lit q)) = false).
  { intros q Hvq Helq.
    unfold InprocessingModel.subst_lit.
    destruct (Z.eqb_spec q v) as [-> | Hqv].
    - split; [exact Hv_repr|].
      unfold c'; rewrite (elim_of_core_eliminate c0 v _ Hv_bnd Hlve0).
      replace (SatModel.lit_var repr_lit =? v) with false by (symmetry; apply Z.eqb_neq; exact Hvar_ne).
      exact Hel_repr.
    - destruct (Z.eqb_spec q (-v)) as [-> | Hqnv].
      + split; [exact Hvn_repr|].
        unfold c'; rewrite Hvar_nrepr (elim_of_core_eliminate c0 v _ Hv_bnd Hlve0).
        replace (SatModel.lit_var repr_lit =? v) with false by (symmetry; apply Z.eqb_neq; exact Hvar_ne).
        exact Hel_repr.
      + split; [exact Hvq|].
        assert (Hqvar_ne : SatModel.lit_var q <> v) by (unfold SatModel.lit_var; destruct Hvq; lia).
        unfold c'; rewrite (elim_of_core_eliminate c0 v _ Hv_bnd Hlve0).
        replace (SatModel.lit_var q =? v) with false by (symmetry; apply Z.eqb_neq; exact Hqvar_ne).
        exact Helq. }
  assert (Hdb' : DbWF N (elim_of_core c') db').
  { constructor; simpl;
      try exact (dbwf_cnt_bnd _ _ _ Hdb0);
      try exact (dbwf_ccap_bnd _ _ _ Hdb0);
      try exact (dbwf_lcnt_bnd _ _ _ Hdb0);
      try exact (dbwf_lcap_bnd _ _ _ Hdb0);
      try exact (dbwf_len_off _ _ _ Hdb0);
      try exact (dbwf_len_len _ _ _ Hdb0);
      try exact (dbwf_len_red _ _ _ Hdb0);
      try exact (dbwf_len_garb _ _ _ Hdb0);
      try exact (dbwf_len_glue _ _ _ Hdb0);
      try exact (dbwf_len_pos _ _ _ Hdb0);
      try exact (dbwf_len_rem _ _ _ Hdb0);
      try exact Hllits_f;
      try exact (dbwf_ib_off _ _ _ Hdb0);
      try exact (dbwf_ib_len _ _ _ Hdb0);
      try exact (dbwf_ib_red _ _ _ Hdb0);
      try exact (dbwf_ib_garb _ _ _ Hdb0);
      try exact (dbwf_ib_glue _ _ _ Hdb0);
      try exact (dbwf_ib_pos _ _ _ Hdb0);
      try exact (dbwf_ib_rem _ _ _ Hdb0);
      try exact Hiblits_f;
      try exact (dbwf_disjoint _ _ _ Hdb0).
    intros j Hj Hgj.
    destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [Hoj [Hlj [Hej Hvj]]].
    unfold clause_of_db, db'; simpl; rewrite (Hsub_done j Hj Hgj).
    refine (conj Hoj (conj Hlj (conj Hej _))).
    unfold InprocessingModel.subst_clause; rewrite List.Forall_map.
    eapply List.Forall_impl; [|exact Hvj]; intros q [Hvq Helq]; exact (Hsubst_lit_wf q Hvq Helq). }
  assert (Hl0_trail_valid : forall l : Z, In l (level0_trail_lits c0) ->
    CdclModel.valid_lit_n N l /\ SatModel.lit_var l <> v).
  { intros l Hl.
    unfold level0_trail_lits, trail_list in Hl; apply filter_In in Hl as [Hl _].
    apply In_iff_lookup in Hl as [idx Hidx].
    apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
    pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_len_trail _ _ Hcwf0).
    destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
      as [li [Hli [Hvli [_ [Hali _]]]]].
    rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
    split; [exact Hvli|].
    intros Heq_var; unfold SatModel.lit_var in Heq_var;
      destruct (cwf_vals_sym _ _ Hcwf0 l Hvli) as [_ Hsyl];
      assert (Hl_pm : l = v \/ l = -v) by (destruct Hvli; lia);
      destruct Hl_pm as [-> | ->]; [congruence | replace (- - v) with v in Hsyl by lia; lia]. }
  assert (HF_eq : F_irred_of kd' = InprocessingModel.subst_cnf v repr_lit (F_irred_of kd0)).
  { unfold F_irred_of, InprocessingModel.subst_cnf; simpl.
    rewrite List.map_app; f_equal.
    - unfold level0_unit_clauses; rewrite Hl0_eq map_map.
      apply map_ext_in; intros l Hl.
      destruct (Hl0_trail_valid l Hl) as [_ Hlv_ne].
      unfold InprocessingModel.subst_clause, InprocessingModel.subst_lit; simpl.
      destruct (Z.eqb_spec l v) as [-> | _]; [unfold SatModel.lit_var in Hlv_ne; lia|].
      destruct (Z.eqb_spec l (-v)) as [-> | _]; [unfold SatModel.lit_var in Hlv_ne; lia | reflexivity].
    - unfold active_irred_clauses; simpl.
      replace (active_irred_cids db') with (active_irred_cids db0) by reflexivity.
      unfold active_irred_cids; rewrite map_map.
      apply map_ext_in; intros j Hj.
      apply filter_In in Hj as [Hj_s Hirr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hirr.
      apply andb_true_iff in Hirr as [Hact_tmp _]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      exact (Hsub_done (Z.of_nat jn) ltac:(unfold NC, db0 in *; lia) Hgj). }
  assert (HF_nz : List.Forall (List.Forall (fun l => l <> 0)) (F_irred_of kd0)).
  { unfold F_irred_of; apply Forall_app; split.
    - unfold level0_unit_clauses; rewrite List.Forall_map; apply List.Forall_forall.
      intros l Hl; cbv beta; destruct (Hl0_trail_valid l Hl) as [[Hnz _] _]; constructor; [exact Hnz | constructor].
    - unfold active_irred_clauses; rewrite List.Forall_map; apply List.Forall_forall.
      intros j Hj; cbv beta; unfold active_irred_cids in Hj; apply filter_In in Hj as [Hj_s Hirr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hirr.
      apply andb_true_iff in Hirr as [Hact_tmp _]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (dbwf_active _ _ _ Hdb0 (Z.of_nat jn) ltac:(unfold NC, db0 in *; lia) Hgj) as [_ [_ [_ Hvj]]].
      eapply List.Forall_impl; [|exact Hvj]; intros q [[Hnz _] _]; exact Hnz. }
  destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv0) Hnu0) as [Hpre0 [Hdb_ent0 _]].
  refine (conj _ (conj HF_eq HF_nz)).
  constructor; simpl;
    [exact Hcwf' | exact Hhwf' | exact Hdb' |
     exact (kinv_watch F_orig kd0 Hinv0) | exact (kinv_occ F_orig kd0 Hinv0) |
     exact Hewf2 |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv0)).
  - intros _.
    change (level0_unit_clauses c' ++ active_irred_clauses db') with (F_irred_of kd').
    rewrite HF_eq Hstk2.
    split.
    + exact (decompose_subst_lifo_preserves_inv F_orig (F_irred_of kd0) (stk_of_ext kd0.(kd_ext))
               v repr_lit ltac:(lia) (proj1 Hv_repr) Hvar_ne HF_nz Hent1 Hent2 Hpre0).
    + split; [|exact (reason_inv_level0 kd' Hcwf' Hlvl0)].
      intros j Hj Hgj V HV_sub.
      change (clause_of_db db' j) with (z_slice lits_fin (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0)).
      rewrite (Hsub_done j Hj Hgj).
      destruct (inc_extend_equiv_pair_lifo_spec V v repr_lit ltac:(lia) (proj1 Hv_repr) Hvar_ne)
        as [HV2_v HV2_oth].
      set (V2 := InprocessingModel.extend_entry (InprocessingModel.extend_entry V (-v, [-v; repr_lit])) (v, [v; -repr_lit])) in *.
      assert (HV2_F0 : SatModel.sat_cnf V2 (F_irred_of kd0)).
      { unfold SatModel.sat_cnf, InprocessingModel.subst_cnf in *;
          rewrite !List.Forall_forall in HV_sub HF_nz *.
        intros cl Hcl.
        apply (proj1 (inc_sat_clause_subst_pullback V V2 v repr_lit cl ltac:(lia) (proj1 Hv_repr) Hvar_ne HV2_v HV2_oth (HF_nz cl Hcl))).
        exact (HV_sub _ (in_map _ _ _ Hcl)). }
      destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [_ [_ [_ Hvj]]].
      assert (Hcl_nz : List.Forall (fun l => l <> 0) (clause_of_db db0 j))
        by (eapply List.Forall_impl; [|exact Hvj]; intros q [[Hnz _] _]; exact Hnz).
      apply (proj2 (inc_sat_clause_subst_pullback V V2 v repr_lit (clause_of_db db0 j) ltac:(lia) (proj1 Hv_repr) Hvar_ne HV2_v HV2_oth Hcl_nz)).
      exact (Hdb_ent0 j Hj Hgj V2 HV2_F0).
Qed.

Lemma inc_level0_false_lit_eval_false
    (nc : Z) (c : CoreData) (x : Z) (V : SatModel.valuation) :
  CoreWF nc c ->
  c.(kc_level) = 0 ->
  CdclModel.valid_lit_n c.(kc_max_var) x ->
  assign_of_core c x = -1 ->
  List.Forall (SatModel.sat_clause V) (level0_unit_clauses c) ->
  SatModel.eval_lit V x = false.
Proof.
  intros Hcwf Hlvl0 Hvx Hx_m1 HV_u.
  destruct (cwf_vals_sym _ _ Hcwf x Hvx) as [_ Hsyx].
  assert (Ha_nx : assign_of_core c (-x) = 1) by lia.
  pose proof (level0_true_in_trail_lits _ c (-x) Hcwf Hlvl0
                (CdclModel.valid_lit_n_neg _ _ Hvx) Ha_nx) as Hnx_tr.
  unfold level0_unit_clauses in HV_u; rewrite List.Forall_map List.Forall_forall in HV_u.
  cbv beta in HV_u.
  pose proof (HV_u (-x) Hnx_tr) as Hsnx.
  inversion Hsnx as [? ? Hevnx | ? ? Hnil]; subst; [|inversion Hnil].
  pose proof (SatModel.eval_lit_neg V x (proj1 Hvx)) as Hneg.
  unfold SatModel.lit_neg in Hneg.
  destruct (SatModel.eval_lit V x); simpl in *; congruence.
Qed.

Lemma inc_level0_falsified_clause_unsat
    (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  List.Forall (fun l => assign_of_core kd.(kd_core) l = -1) (clause_of_db kd.(kd_db) cid) ->
  SatModel.unsatisfiable (F_irred_of kd).
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 Hall_m1 [V HV].
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd Hinv) as Hdb.
  destruct (dbwf_active _ _ _ Hdb cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [Hdb_ent _]].
  pose proof (Hdb_ent cid Hcid Hg0 V HV) as Hsat_cl.
  unfold F_irred_of, SatModel.sat_cnf in HV; apply Forall_app in HV as [HV_u _].
  unfold SatModel.sat_clause in Hsat_cl; apply List.Exists_exists in Hsat_cl as [x [Hx Hevx]].
  rewrite List.Forall_forall in Hcl_v; rewrite List.Forall_forall in Hall_m1.
  pose proof (inc_level0_false_lit_eval_false _ _ x V Hcwf Hlvl0
                (proj1 (Hcl_v x Hx)) (Hall_m1 x Hx) HV_u) as Hevf.
  congruence.
Qed.

Lemma inc_drop_compacted_clause_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) (lits_f : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  Z.of_nat (length lits_f) = kd.(kd_db).(kdb_lits_cap) ->
  List.Forall int_bound lits_f ->
  (forall idx : Z, 0 <= idx ->
     (idx < z_nth kd.(kd_db).(l_cl_off) cid 0 \/
      z_nth kd.(kd_db).(l_cl_off) cid 0 + z_nth kd.(kd_db).(l_cl_len) cid 0 <= idx) ->
     lits_f !! Z.to_nat idx = kd.(kd_db).(l_db_lits) !! Z.to_nat idx) ->
  (exists x : Z, In x (clause_of_db kd.(kd_db) cid) /\
     (assign_of_core kd.(kd_core) x = 1 \/ In (-x) (clause_of_db kd.(kd_db) cid))) ->
  let db' := db_replace_lits (db_mark_garb kd.(kd_db) cid) lits_f in
  let kd' := {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur); kd_db := db';
                kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |} in
  KernelInv F_orig kd' /\
  InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd') /\
  (forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
     z_nth db'.(l_cl_garb) j 1 = 0 ->
     j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
     clause_of_db db' j = clause_of_db kd.(kd_db) j).
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 Hllf Hibf Hout Hwit db' kd'.
  pose proof (simplify_drop_clause_preserves_inv F_orig kd cid Hinv Hnu Hlvl0 Hcid Hg0 Hwit) as Hinv_g.
  set (kd_g := {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur);
                  kd_db := db_mark_garb kd.(kd_db) cid;
                  kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}) in *.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd Hinv) as Hdb0.
  pose proof (dbwf_cnt_bnd  _ _ _ Hdb0) as Hcnt_b0.
  pose proof (dbwf_len_garb _ _ _ Hdb0) as Hlg0.
  destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [Hoff_c0 [Hlen_c0 _]].
  destruct (kernel_inv_replace_garb_lits F_orig kd kd_g cid lits_f
              Hdb0 Hcid Hg0 eq_refl Hlvl0 Hinv_g Hllf Hibf
              (fun idx Hbd => Hout idx ltac:(lia) ltac:(lia)))
    as [Hinv' Hcl_eq]; fold db' kd' in Hinv', Hcl_eq.
  assert (Hsurv : forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
    z_nth db'.(l_cl_garb) j 1 = 0 ->
    j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
    clause_of_db db' j = clause_of_db kd.(kd_db) j).
  { intros j Hj Hgj; pose proof (Hcl_eq j Hj Hgj) as Hcj.
    unfold db', db_replace_lits, db_mark_garb in Hgj; simpl in Hgj.
    destruct (Z.eq_dec j cid) as [-> | Hne]; [rewrite z_nth_insert_eq in Hgj; lia|].
    rewrite z_nth_insert_ne in Hgj; [exact (conj Hne (conj Hgj Hcj)) | lia..]. }
  assert (Hsat_cid : forall V, SatModel.sat_cnf V (F_irred_of kd') ->
    SatModel.sat_clause V (clause_of_db kd.(kd_db) cid)).
  { intros V HV'.
    destruct Hwit as [x [Hx_in [Ha1 | Hnx_in]]].
    - destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
      rewrite List.Forall_forall in Hcl_v.
      pose proof (level0_true_in_trail_lits _ _ x Hcwf Hlvl0 (proj1 (Hcl_v x Hx_in)) Ha1) as Hx_tr.
      unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf in HV'; simpl in HV'.
      apply Forall_app in HV' as [HV_u _].
      rewrite List.Forall_map List.Forall_forall in HV_u; cbv beta in HV_u.
      pose proof (HV_u x Hx_tr) as Hsx; inversion Hsx as [? ? Hevx | ? ? Hnil]; subst; [|inversion Hnil].
      unfold SatModel.sat_clause; apply List.Exists_exists; exists x; exact (conj Hx_in Hevx).
    - destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
      rewrite List.Forall_forall in Hcl_v.
      unfold SatModel.sat_clause; apply List.Exists_exists.
      destruct (SatModel.eval_lit V x) eqn:Hevx; [exists x; exact (conj Hx_in Hevx)|].
      exists (-x); split; [exact Hnx_in|].
      pose proof (SatModel.eval_lit_neg V x (proj1 (proj1 (Hcl_v x Hx_in)))) as Hneg.
      unfold SatModel.lit_neg in Hneg; rewrite Hneg Hevx; reflexivity. }
  assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd')).
  { intros V; split.
    - intros HV.
      unfold F_irred_of, active_irred_clauses, active_irred_cids, SatModel.sat_cnf in HV |- *;
        unfold kd', db' in HV |- *; simpl in *.
      apply Forall_app in HV as [HV_u HV_irr]; apply Forall_app; split; [exact HV_u|].
      rewrite !List.Forall_map !List.Forall_forall in HV_irr *; cbv beta in *.
      intros j Hj; apply filter_In in Hj as [Hj_s Hj_irr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; simpl in Hjn; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hj_irr; simpl in Hj_irr.
      apply andb_true_iff in Hj_irr as [Hact_tmp Hrj]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (Hsurv (Z.of_nat jn) ltac:(lia) Hgj) as [_ [Hgj0 Hcj]].
      rewrite Hcj; apply (HV_irr (Z.of_nat jn)); apply filter_In; split;
        [apply in_map_iff; exists jn; split; [reflexivity | apply in_seq; exact Hjn] |
         unfold clause_irred_b, clause_active_b; simpl in Hrj; rewrite Hgj0 Z.eqb_refl Hrj !andb_true_r;
         apply andb_true_iff; split; apply Z.leb_le || apply Z.ltb_lt; lia].
    - intros HV'. pose proof (Hsat_cid V HV') as Hsc.
      unfold F_irred_of, active_irred_clauses, active_irred_cids, SatModel.sat_cnf in HV' |- *;
        unfold kd', db' in HV' |- *; simpl in *.
      apply Forall_app in HV' as [HV_u HV_irr']; apply Forall_app; split; [exact HV_u|].
      rewrite !List.Forall_map !List.Forall_forall in HV_irr' *; cbv beta in *.
      intros j Hj; apply filter_In in Hj as [Hj_s Hj_irr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hj_irr.
      apply andb_true_iff in Hj_irr as [Hact_tmp Hrj]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (Z.eq_dec (Z.of_nat jn) cid) as [-> | Hne]; [exact Hsc|].
      assert (Hgj' : z_nth db'.(l_cl_garb) (Z.of_nat jn) 1 = 0)
        by (unfold db'; simpl; rewrite z_nth_insert_ne; [exact Hgj | lia..]).
      rewrite -(Hcl_eq (Z.of_nat jn) ltac:(lia) Hgj').
      apply (HV_irr' (Z.of_nat jn)); apply filter_In; split;
        [apply in_map_iff; exists jn; split; [reflexivity | apply in_seq; exact Hjn] |
         unfold clause_irred_b, clause_active_b; simpl; unfold db' in Hgj'; simpl in Hgj';
         rewrite Hgj' Z.eqb_refl /= Hrj !andb_true_r;
         apply andb_true_iff; split; apply Z.leb_le || apply Z.ltb_lt; lia]. }
  exact (conj Hinv' (conj Hequiv Hsurv)).
Qed.

Lemma inc_unit_compacted_clause_assign_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (cid u : Z) (lits_f : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  In u (clause_of_db kd.(kd_db) cid) ->
  assign_of_core kd.(kd_core) u = 0 ->
  SatModel.entails (F_irred_of kd) [u] ->
  Z.of_nat (length lits_f) = kd.(kd_db).(kdb_lits_cap) ->
  List.Forall int_bound lits_f ->
  (forall idx : Z, 0 <= idx ->
     (idx < z_nth kd.(kd_db).(l_cl_off) cid 0 \/
      z_nth kd.(kd_db).(l_cl_off) cid 0 + z_nth kd.(kd_db).(l_cl_len) cid 0 <= idx) ->
     lits_f !! Z.to_nat idx = kd.(kd_db).(l_db_lits) !! Z.to_nat idx) ->
  let c'  := core_assign_lit kd.(kd_core) u (-1) in
  let db' := db_replace_lits (db_mark_garb kd.(kd_db) cid) lits_f in
  let kd' := {| kd_core := c'; kd_heur := kd.(kd_heur); kd_db := db';
                kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |} in
  KernelInv F_orig kd' /\
  InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd') /\
  (forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
     z_nth db'.(l_cl_garb) j 1 = 0 ->
     j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
     clause_of_db db' j = clause_of_db kd.(kd_db) j).
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 Hu_in Ha0 Hent_u Hllf Hibf Hout c' db' kd'.
  pose proof (delete_unit_parent_and_assign_preserves_inv F_orig kd cid u Hinv Hnu Hlvl0 Hcid Hg0 Hu_in Ha0 Hent_u) as Hinv_g.
  set (kd_g := {| kd_core := c'; kd_heur := kd.(kd_heur);
                  kd_db := db_mark_garb kd.(kd_db) cid;
                  kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}) in *.
  set (kd_base := {| kd_core := c'; kd_heur := kd.(kd_heur);
                     kd_db := kd.(kd_db);
                     kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}).
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd Hinv) as Hdb0.
  pose proof (dbwf_cnt_bnd  _ _ _ Hdb0) as Hcnt_b0.
  pose proof (dbwf_len_garb _ _ _ Hdb0) as Hlg0.
  destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [Hoff_c0 [Hlen_c0 [_ Hcl_v]]].
  destruct (kernel_inv_replace_garb_lits F_orig kd_base kd_g cid lits_f
              Hdb0 Hcid Hg0 eq_refl Hlvl0 Hinv_g Hllf Hibf
              (fun idx Hbd => Hout idx ltac:(unfold kd_base in *; simpl in *; lia)
                                       ltac:(unfold kd_base in *; simpl in *; lia)))
    as [Hinv' Hcl_eq]; fold db' kd' in Hinv', Hcl_eq.
  assert (Hsurv : forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
    z_nth db'.(l_cl_garb) j 1 = 0 ->
    j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
    clause_of_db db' j = clause_of_db kd.(kd_db) j).
  { intros j Hj Hgj; pose proof (Hcl_eq j Hj Hgj) as Hcj.
    unfold db', db_replace_lits, db_mark_garb in Hgj; simpl in Hgj.
    destruct (Z.eq_dec j cid) as [-> | Hne]; [rewrite z_nth_insert_eq in Hgj; lia|].
    rewrite z_nth_insert_ne in Hgj; [exact (conj Hne (conj Hgj Hcj)) | lia..]. }
  rewrite List.Forall_forall in Hcl_v; destruct (Hcl_v u Hu_in) as [Hvu Helu].
  destruct (level0_assign_unit_preserves_kernel_inv F_orig kd u Hinv Hnu Hlvl0 Hvu Helu Ha0 Hent_u)
    as [_ Hequiv_u].
  set (kd_u := {| kd_core := c'; kd_heur := kd.(kd_heur); kd_db := kd.(kd_db);
                  kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}) in *.
  assert (Hequiv_g : InprocessingModel.equiv_cnf (F_irred_of kd_u) (F_irred_of kd')).
  { intros V; split.
    - intros HV.
      unfold F_irred_of, active_irred_clauses, active_irred_cids, SatModel.sat_cnf in HV |- *;
        unfold kd_u, kd', db' in HV |- *; simpl in *.
      apply Forall_app in HV as [HV_u HV_irr]; apply Forall_app; split; [exact HV_u|].
      rewrite !List.Forall_map !List.Forall_forall in HV_irr *; cbv beta in *.
      intros j Hj; apply filter_In in Hj as [Hj_s Hj_irr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; simpl in Hjn; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hj_irr; simpl in Hj_irr.
      apply andb_true_iff in Hj_irr as [Hact_tmp Hrj]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (Hsurv (Z.of_nat jn) ltac:(lia) Hgj) as [_ [Hgj0 Hcj]].
      rewrite Hcj; apply (HV_irr (Z.of_nat jn)); apply filter_In; split;
        [apply in_map_iff; exists jn; split; [reflexivity | apply in_seq; exact Hjn] |
         unfold clause_irred_b, clause_active_b; simpl in Hrj; rewrite Hgj0 Z.eqb_refl Hrj !andb_true_r;
         apply andb_true_iff; split; apply Z.leb_le || apply Z.ltb_lt; lia].
    - intros HV'.
      pose proof (kinv_core F_orig kd_g Hinv_g) as Hcwf'.
      assert (Ha1' : assign_of_core c' u = 1).
      { unfold assign_of_core, c', core_assign_lit; simpl.
        destruct Hvu as [Hunz Hub]; replace (u =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hunz).
        replace (Z.abs u <=? kc_max_var (kd_core kd)) with true by lia.
        pose proof (cwf_vars_bnd _ _ Hcwf); pose proof (cwf_len_vals _ _ Hcwf).
        pose proof (CdclModel.model_lit_index_bounds _ _ (conj Hunz Hub)).
        pose proof (CdclModel.model_lit_index_bounds _ _ (CdclModel.valid_lit_n_neg _ _ (conj Hunz Hub))).
        rewrite z_nth_insert_ne; [|lia | lia | apply CdclModel.model_lit_index_neg_disjoint; exact Hunz].
        rewrite z_nth_insert_eq; lia. }
      pose proof (level0_true_in_trail_lits _ c' u Hcwf' Hlvl0 Hvu Ha1') as Hu_tr.
      unfold F_irred_of, active_irred_clauses, active_irred_cids, SatModel.sat_cnf in HV' |- *;
        unfold kd_u, kd', db' in HV' |- *; simpl in *.
      apply Forall_app in HV' as [HV_u HV_irr']; apply Forall_app; split; [exact HV_u|].
      assert (Hevu : SatModel.eval_lit V u = true).
      { unfold level0_unit_clauses in HV_u; rewrite List.Forall_map List.Forall_forall in HV_u; cbv beta in HV_u.
        pose proof (HV_u u Hu_tr) as Hsu; inversion Hsu as [? ? Hev | ? ? Hnil]; subst; [exact Hev | inversion Hnil]. }
      rewrite !List.Forall_map !List.Forall_forall in HV_irr' *; cbv beta in *.
      intros j Hj; apply filter_In in Hj as [Hj_s Hj_irr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hj_irr.
      apply andb_true_iff in Hj_irr as [Hact_tmp Hrj]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (Z.eq_dec (Z.of_nat jn) cid) as [-> | Hne].
      + unfold SatModel.sat_clause; apply List.Exists_exists; exists u; exact (conj Hu_in Hevu).
      + assert (Hgj' : z_nth db'.(l_cl_garb) (Z.of_nat jn) 1 = 0)
          by (unfold db'; simpl; rewrite z_nth_insert_ne; [exact Hgj | lia..]).
        rewrite -(Hcl_eq (Z.of_nat jn) ltac:(lia) Hgj').
        apply (HV_irr' (Z.of_nat jn)); apply filter_In; split;
          [apply in_map_iff; exists jn; split; [reflexivity | apply in_seq; exact Hjn] |
           unfold clause_irred_b, clause_active_b; simpl; unfold db' in Hgj'; simpl in Hgj';
           rewrite Hgj' Z.eqb_refl /= Hrj !andb_true_r;
           apply andb_true_iff; split; apply Z.leb_le || apply Z.ltb_lt; lia]. }
  refine (conj Hinv' (conj _ Hsurv)).
  intros V; exact (iff_trans (Hequiv_u V) (Hequiv_g V)).
Qed.

Lemma inc_shorten_compacted_clause_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (cid new_len : Z) (lits' : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  let db := kd.(kd_db) in
  let off := z_nth db.(l_cl_off) cid 0 in
  let old_len := z_nth db.(l_cl_len) cid 0 in
  let cl_short := z_slice lits' off new_len in
  2 <= new_len <= old_len ->
  Z.of_nat (length lits') = db.(kdb_lits_cap) ->
  List.Forall int_bound lits' ->
  (forall idx : Z, (0 <= idx < off \/ off + new_len <= idx < db.(kdb_lits_cap)) ->
     lits' !! Z.to_nat idx = db.(l_db_lits) !! Z.to_nat idx) ->
  incl cl_short (clause_of_db db cid) ->
  SatModel.entails (F_irred_of kd) cl_short ->
  let db' :=
    {| kdb_num_clauses := db.(kdb_num_clauses);
       kdb_clause_cap  := db.(kdb_clause_cap);
       kdb_num_lits    := db.(kdb_num_lits);
       kdb_lits_cap    := db.(kdb_lits_cap);
       p_cl_off  := db.(p_cl_off);  l_cl_off  := db.(l_cl_off);
       p_cl_len  := db.(p_cl_len);  l_cl_len  := <[Z.to_nat cid := new_len]> db.(l_cl_len);
       p_cl_red  := db.(p_cl_red);  l_cl_red  := db.(l_cl_red);
       p_cl_garb := db.(p_cl_garb); l_cl_garb := db.(l_cl_garb);
       p_cl_glue := db.(p_cl_glue); l_cl_glue := db.(l_cl_glue);
       p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := db.(l_cl_pos);
       p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
       p_db_lits := db.(p_db_lits); l_db_lits := lits' |} in
  let kd' := {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur); kd_db := db';
                kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |} in
  KernelInv F_orig kd' /\
  InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd') /\
  clause_of_db db' cid = cl_short /\
  (forall c2 : Z, 0 <= c2 < db.(kdb_num_clauses) -> c2 <> cid ->
     z_nth db.(l_cl_garb) c2 1 = 0 ->
     clause_of_db db' c2 = clause_of_db db c2).
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 db off old_len cl_short Hnlen Hll' Hibl' Hout Hincl Hent db' kd'.
  destruct (shorten_entailed_clause_preserves_inv F_orig kd cid new_len lits' cl_short
              Hinv Hnu Hlvl0 Hcid Hg0 Hnlen Hll' Hibl' eq_refl Hout Hincl Hent)
    as [Hinv' [Hcl_cid Hcl_oth]]; fold db' kd' in Hinv', Hcl_cid, Hcl_oth.
  assert (Hcids_eq : active_irred_cids db' = active_irred_cids db) by reflexivity.
  assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd')).
  { intros V; split.
    - intros HV. pose proof (Hent V HV) as Hs_short.
      unfold F_irred_of, active_irred_clauses, SatModel.sat_cnf in HV |- *; cbn [kd_core kd_db] in *; fold db in HV |- *.
      rewrite !Hcids_eq !Forall_app in HV *; destruct HV as [HV_u HV_irr]; split; [exact HV_u|].
      rewrite !List.Forall_map !List.Forall_forall in HV_irr *; cbv beta in *.
      intros j Hj; pose proof (HV_irr j Hj) as Hsj.
      unfold active_irred_cids in Hj; fold db in Hj; apply filter_In in Hj as [Hj_s Hj_irr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hj_irr; apply andb_true_iff in Hj_irr as [Hact_tmp _]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (Z.eq_dec (Z.of_nat jn) cid) as [Heq_jn | Hne];
        [rewrite Heq_jn Hcl_cid; exact Hs_short | rewrite (Hcl_oth (Z.of_nat jn) ltac:(unfold db in *; lia) Hne Hgj); exact Hsj].
    - intros HV'.
      unfold F_irred_of, active_irred_clauses, SatModel.sat_cnf in HV' |- *; cbn [kd_core kd_db] in *; fold db in HV' |- *.
      rewrite !Hcids_eq !Forall_app in HV' *; destruct HV' as [HV_u HV_irr']; split; [exact HV_u|].
      rewrite !List.Forall_map !List.Forall_forall in HV_irr' *; cbv beta in *.
      intros j Hj; pose proof (HV_irr' j Hj) as Hsj'.
      unfold active_irred_cids in Hj; fold db in Hj; apply filter_In in Hj as [Hj_s Hj_irr].
      apply in_map_iff in Hj_s as [jn [<- Hjn]]; apply in_seq in Hjn.
      unfold clause_irred_b, clause_active_b in Hj_irr; apply andb_true_iff in Hj_irr as [Hact_tmp _]; apply andb_true_iff in Hact_tmp as [_ Hgj]; apply Z.eqb_eq in Hgj.
      destruct (Z.eq_dec (Z.of_nat jn) cid) as [Heq_jn | Hne].
      + rewrite Heq_jn Hcl_cid in Hsj'; rewrite Heq_jn.
        unfold SatModel.sat_clause in *; apply List.Exists_exists in Hsj' as [x [Hx Hev]].
        apply List.Exists_exists; exists x; exact (conj (Hincl x Hx) Hev).
      + rewrite (Hcl_oth (Z.of_nat jn) ltac:(unfold db in *; lia) Hne Hgj) in Hsj'; exact Hsj'. }
  exact (conj Hinv' (conj Hequiv (conj Hcl_cid Hcl_oth))).
Qed.

Lemma inc_z_slice_1 (xs : list Z) (off u : Z) :
  0 <= off ->
  xs !! Z.to_nat off = Some u ->
  z_slice xs off 1 = [u].
Proof.
  intros Hoff Hlk.
  unfold z_slice. change (Z.to_nat 1) with 1%nat.
  destruct (drop (Z.to_nat off) xs) as [|y ys] eqn:Hd.
  - exfalso.
    assert (Hnone : (drop (Z.to_nat off) xs) !! 0%nat = None) by (rewrite Hd; reflexivity).
    rewrite lookup_drop Nat.add_0_r Hlk in Hnone; discriminate.
  - assert (Hsome : (drop (Z.to_nat off) xs) !! 0%nat = Some y) by (rewrite Hd; reflexivity).
    rewrite lookup_drop Nat.add_0_r Hlk in Hsome; inversion Hsome; reflexivity.
Qed.

(* ========================================================================== *)
(** ** 5.2 BRiCk Method Proofs: `drop_redundant`, `build_occ`,                *)
(**        `subst_equiv`, & `simplify_root`                                   *)
(* ========================================================================== *)

Section IncSharedPassMethods.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Lemma wp_stmt_set_field_other_field (ρ : region)
      (fnm1 fnm2 : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs qf2 : Qp) (old_z z2 : Z) :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field inc_cls (field_name.Id fnm2)) |-> primR Tint qf2$m (Vint z2) **
    this |-> structR inc_cls qs$m **
    (this ,, _field (Field inc_cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint z2) -*
     this ,, _field (Field inc_cls (field_name.Id fnm2)) |-> primR Tint qf2$m (Vint z2) -*
     this |-> structR inc_cls qs$m -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id fnm1) false Tint)
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id fnm2) false Tint))
            Tint) :: ss) K.
  Proof.
    intros Hth. iIntros "(Hf1 & Hf2 & Hst & Hnext)".
    iApply (wp_block_assign_field_int_r inc_tu ρ inc_cls fnm1 _ ss K this qs old_z z2
              (this ,, _field (Field inc_cls (field_name.Id fnm2)) |-> primR Tint qf2$m (Vint z2))
              with "[$Hf1 $Hst $Hf2 Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | |
       iIntros "Hf1 Hst Hf2"; iApply ("Hnext" with "Hf1 Hf2 Hst")].
    intros Kr. iIntros "[(Hf1 & Hst & Hf2) HKr]".
    iApply (wp_op_field_int _ _ _ _ false with "[$Hf2 $Hst Hf1 HKr]"); [exact Hth|].
    iIntros "Hf2 Hst". iApply ("HKr" with "[%] [$Hf1 $Hst $Hf2]"); exact (ft_nop_id inc_tu).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.2.1 `IncrementalKernel::drop_redundant()`                         *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_drop_redundant_raw (this kp : ptr) (qs qfk : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) (Q : ptr -> epred) :
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_level) = 0 ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kernel_rawR kp 1 kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| KernelInv F_orig kd' /\
          kd'.(kd_core)  = kd0.(kd_core) /\
          kd'.(kd_heur)  = kd0.(kd_heur) /\
          kd'.(kd_watch) = kd0.(kd_watch) /\
          kd'.(kd_occ)   = kd0.(kd_occ) /\
          kd'.(kd_ext)   = kd0.(kd_ext) /\
          kd'.(kd_db).(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) /\
          kd'.(kd_db).(kdb_clause_cap)  = kd0.(kd_db).(kdb_clause_cap) /\
          kd'.(kd_db).(kdb_num_lits)    = kd0.(kd_db).(kdb_num_lits) /\
          kd'.(kd_db).(kdb_lits_cap)    = kd0.(kd_db).(kdb_lits_cap) /\
          kd'.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
          F_irred_of kd' = F_irred_of kd0 /\
          (SimplifiedInv kd0 -> SimplifiedInv kd') /\
          (forall cid : Z, 0 <= cid < kd'.(kd_db).(kdb_num_clauses) ->
             z_nth kd'.(kd_db).(l_cl_garb) cid 1 = 0 ->
             z_nth kd'.(kd_db).(l_cl_red)  cid 1 = 0 /\
             z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 /\
             clause_of_db kd'.(kd_db) cid = clause_of_db kd0.(kd_db) cid) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kernel_rawR kp 1 kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_drop_redundant [this] Q.
  Proof.
    intros Hinv0 Hlvl0.
    set (NC := kd0.(kd_db).(kdb_num_clauses)) in *.
    pose proof (kinv_db F_orig kd0 Hinv0) as Hdb0.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb0) as Hnc_b; fold NC in Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb0) as Hcc_b.
    assert (Hnc_ib : int_bound NC) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_dr := Qp) end.
    unfold m_inc_drop_redundant.
    apply wp_method_block0; [reflexivity|].
    iIntros "(_ & Hst & Hk & Hraw0 & HQ)".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p) "Hone".
    iEval (unfold kernel_rawR, dbR) in "Hraw0".
    iDestruct "Hraw0" as "(Hkst & Hcore & Hheur & (Hnc & Hdb_rest) & Hwatch & Hocc & Hext)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc"; [reflexivity|].
    iIntros (ncl_p) "Hk Hst Hkst Hnc Hncl".
    iAssert (kernel_rawR kp 1 kd0) with "[Hkst Hcore Hheur Hnc Hdb_rest Hwatch Hocc Hext]" as "Hraw0".
    { unfold kernel_rawR, dbR; iFrame. }
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (cid_p) "Hcid".
    set (Inv_dr := fun (rem : nat) =>
      (Exists (kd_c : KernelData) (cid : Z),
         [| cid = NC - Z.of_nat rem /\
            0 <= cid <= NC /\
            KernelInv F_orig kd_c /\
            kd_c.(kd_core)  = kd0.(kd_core) /\
            kd_c.(kd_heur)  = kd0.(kd_heur) /\
            kd_c.(kd_watch) = kd0.(kd_watch) /\
            kd_c.(kd_occ)   = kd0.(kd_occ) /\
            kd_c.(kd_ext)   = kd0.(kd_ext) /\
            kd_c.(kd_db).(kdb_num_clauses) = NC /\
            kd_c.(kd_db).(kdb_clause_cap)  = kd0.(kd_db).(kdb_clause_cap) /\
            kd_c.(kd_db).(kdb_num_lits)    = kd0.(kd_db).(kdb_num_lits) /\
            kd_c.(kd_db).(kdb_lits_cap)    = kd0.(kd_db).(kdb_lits_cap) /\
            kd_c.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
            F_irred_of kd_c = F_irred_of kd0 /\
            (SimplifiedInv kd0 -> SimplifiedInv kd_c) /\
            (forall j : Z, 0 <= j < cid ->
               z_nth kd_c.(kd_db).(l_cl_garb) j 1 = 0 ->
               z_nth kd_c.(kd_db).(l_cl_red)  j 1 = 0) /\
            (forall j : Z, 0 <= j < NC ->
               z_nth kd_c.(kd_db).(l_cl_garb) j 1 = 0 ->
               z_nth kd0.(kd_db).(l_cl_garb)  j 1 = 0 /\
               clause_of_db kd_c.(kd_db) j = clause_of_db kd0.(kd_db) j) |] **
         cid_p |-> primR Tint 1$m (Vint cid) **
         ncl_p |-> primR Tint 1$m (Vint NC) **
         one_p |-> primR Tint 1$m (Vint 1) **
         this  |-> structR inc_cls qs$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         kernel_rawR kp 1 kd_c **
         PostQ_dr)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_dr (Z.to_nat NC)
              with "[Hcid Hncl Hone Hst Hk Hraw0 HQ]").
    - (* Base `cid = NC`: *)
      unfold Inv_dr, PostQ_dr.
      iDestruct 1 as (kd_c cid (Hc_eq & _ & Hinv_c & Hco & Hhe & Hwa & Hoc & Hex & Hnc_c & Hcc_c & Hnl_c & Hlc_c & Hrd_c & HF_c & Hsi_c & Hno_red & Hsurv_c))
        "(Hcid & Hncl & Hone & Hst & Hk & Hraw_c & HQ)".
      replace cid with NC in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 NC NC false)
        with "Hcid Hncl";
        [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
      iIntros (ft Hft) "[Hcid Hncl]". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim cid_p NC); [exact Logic.I | iFrame "Hcid"].
      iApply (Kdel_int_elim ncl_p NC); [exact Logic.I | iFrame "Hncl"].
      iApply (Kdel_int_elim one_p 1);  [exact Logic.I | iFrame "Hone"].
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp kd_c with "[%] Hst Hk Hraw_c Hrp").
      refine (conj Hinv_c (conj Hco (conj Hhe (conj Hwa (conj Hoc (conj Hex
               (conj Hnc_c (conj Hcc_c (conj Hnl_c (conj Hlc_c (conj Hrd_c
               (conj HF_c (conj Hsi_c _))))))))))))).
      intros j Hj Hgj; rewrite Hnc_c in Hj.
      exact (conj (Hno_red j Hj Hgj) (Hsurv_c j Hj Hgj)).
    - (* Step `0 <= cid < NC`: *)
      intros rem'. unfold Inv_dr.
      iDestruct 1 as (kd_c cid (Hc_eq & Hc_b & Hinv_c & Hco & Hhe & Hwa & Hoc & Hex & Hnc_c & Hcc_c & Hnl_c & Hlc_c & Hrd_c & HF_c & Hsi_c & Hno_red & Hsurv_c))
        "(Hcid & Hncl & Hone & Hst & Hk & Hraw_c & HQ)".
      assert (Hcid_lt : 0 <= cid < NC) by lia.
      assert (Hcid_ib : int_bound cid)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 cid NC true)
        with "Hcid Hncl";
        [reflexivity | reflexivity | exact Hcid_ib | exact Hnc_ib | solve_cmp |].
      iIntros (ft Hft) "[Hcid Hncl]". iExists true. iSplitR; [done|].
      pose proof (kinv_db F_orig kd_c Hinv_c) as Hdb_c.
      pose proof (dbwf_len_red  _ _ _ Hdb_c) as Hlred_c.
      pose proof (dbwf_len_garb _ _ _ Hdb_c) as Hlgarb_c.
      set (red := z_nth kd_c.(kd_db).(l_cl_red) cid 1).
      assert (Hlk_red : kd_c.(kd_db).(l_cl_red) !! Z.to_nat cid = Some red)
        by (apply lookup_lt_z_nth; lia).
      assert (Hib_red : int_bound red)
        by (unfold red; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdb_c) | lia]).
      assert (Hlk_garb : kd_c.(kd_db).(l_cl_garb) !! Z.to_nat cid = Some (z_nth kd_c.(kd_db).(l_cl_garb) cid 1))
        by (apply lookup_lt_z_nth; lia).
      iEval (unfold kernel_rawR, dbR) in "Hraw_c".
      iDestruct "Hraw_c" as "(Hkst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext)".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpred Hlred Hcid";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_red |].
      iIntros (red_p) "Hk Hst Hkst Hpred Hlred Hcid Hred".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (red <> 0))
                (red_p |-> primR Tint 1$m (Vint red)))
        with "Hred";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_red | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (Hred_nz) "Hred". apply bool_decide_eq_true in Hred_nz.
        assert (Hlvl_c : kd_c.(kd_core).(kc_level) = 0) by (rewrite Hco; exact Hlvl0).
        assert (Hcid_db : 0 <= cid < kd_c.(kd_db).(kdb_num_clauses)) by lia.
        destruct (db_mark_red_garb_preserves_inv F_orig kd_c cid Hinv_c Hlvl_c Hcid_db Hred_nz)
          as [Hinv' [HF' [Hsi' Hsurv']]].
        iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone";
          [reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |].
        iIntros "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim red_p red); [exact Logic.I | iFrame "Hred"].
        iApply Kloop_elim_normal. iNext.
        set (kd_next := {| kd_core := kd_c.(kd_core); kd_heur := kd_c.(kd_heur);
                           kd_db := db_mark_garb kd_c.(kd_db) cid;
                           kd_watch := kd_c.(kd_watch); kd_occ := kd_c.(kd_occ); kd_ext := kd_c.(kd_ext) |}).
        unfold Inv_dr. iExists kd_next, (cid + 1).
        iSplitR.
        * iPureIntro; simpl.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv' (conj Hco (conj Hhe (conj Hwa (conj Hoc (conj Hex
                   (conj Hnc_c (conj Hcc_c (conj Hnl_c (conj Hlc_c (conj Hrd_c
                   (conj (eq_trans HF' HF_c) (conj (fun Hs0 => Hsi' (Hsi_c Hs0)) (conj _ _)))))))))))))))).
          -- intros j Hj Hgj; destruct (Hsurv' j ltac:(lia) Hgj) as [Hne [Hgj0 _]].
             exact (Hno_red j ltac:(lia) Hgj0).
          -- intros j Hj Hgj; destruct (Hsurv' j ltac:(lia) Hgj) as [_ [Hgj0 Hcj]].
             destruct (Hsurv_c j Hj Hgj0) as [Hg0 Hc0].
             exact (conj Hg0 (eq_trans Hcj Hc0)).
        * unfold kernel_rawR, dbR; simpl; iFrame.
      + iIntros (Hred_z) "Hred". apply bool_decide_eq_false in Hred_z.
        assert (Hred0 : red = 0) by lia.
        iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim red_p red); [exact Logic.I | iFrame "Hred"].
        iApply Kloop_elim_normal. iNext.
        unfold Inv_dr. iExists kd_c, (cid + 1).
        iSplitR.
        * iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_c (conj Hco (conj Hhe (conj Hwa (conj Hoc (conj Hex
                   (conj Hnc_c (conj Hcc_c (conj Hnl_c (conj Hlc_c (conj Hrd_c
                   (conj HF_c (conj Hsi_c (conj _ Hsurv_c)))))))))))))))).
          intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne];
            [exact Hred0 | exact (Hno_red j ltac:(lia) Hgj)].
        * unfold kernel_rawR, dbR; iFrame.
    - (* Establish `Inv_dr`: *)
      unfold Inv_dr. iExists kd0, 0; iFrame. iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv0 (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj (fun H => H)
               (conj (fun j Hj => ltac:(lia)) (fun j _ Hg => conj Hg eq_refl))))))))))))))))).
  Qed.

  Theorem wp_inc_drop_redundant (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    idt.(id_kd).(kd_core).(kc_level) = 0 ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_core)  = idt.(id_kd).(kd_core) /\
          idt'.(id_kd).(kd_heur)  = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_watch) = idt.(id_kd).(kd_watch) /\
          idt'.(id_kd).(kd_occ)   = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)   = idt.(id_kd).(kd_ext) /\
          idt'.(id_kd).(kd_db).(kdb_num_clauses) = idt.(id_kd).(kd_db).(kdb_num_clauses) /\
          idt'.(id_kd).(kd_db).(kdb_lits_cap)    = idt.(id_kd).(kd_db).(kdb_lits_cap) /\
          F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd) /\
          (SimplifiedInv idt.(id_kd) -> SimplifiedInv idt'.(id_kd)) /\
          (forall cid : Z, 0 <= cid < idt'.(id_kd).(kd_db).(kdb_num_clauses) ->
             z_nth idt'.(id_kd).(kd_db).(l_cl_garb) cid 1 = 0 ->
             z_nth idt'.(id_kd).(kd_db).(l_cl_red)  cid 1 = 0 /\
             z_nth idt.(id_kd).(kd_db).(l_cl_garb)  cid 1 = 0 /\
             clause_of_db idt'.(id_kd).(kd_db) cid = clause_of_db idt.(id_kd).(kd_db) cid) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_drop_redundant [this] Q.
  Proof.
    intros Hlvl0.
    unfold inc_activeR, inc_rawR, incCtrlR.
    iIntros "([(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & Hraw) %Hact] & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    iApply (wp_inc_drop_redundant_raw this idt.(id_ctrl).(ic_kp) 1 1
              (F_kernel_active idt) idt.(id_kd) Q Hkinv0 Hlvl0
              with "[$Hst $Hk $Hraw Hctrl_r Horig Hprot Hqry Hscr HQ]").
    iIntros (rp kd' (Hkinv' & Hco & Hhe & Hwa & Hoc & Hex & Hnc & _ & _ & Hlc & _ & HF_eq & Hsi & Hsurv))
      "Hst Hk Hraw' Hrp".
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig);
                    id_prot := idt.(id_prot); id_query := idt.(id_query);
                    id_scratch := idt.(id_scratch); id_kd := kd' |}).
    assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
    { constructor; simpl;
        try exact Hkinv';
        try (rewrite Hco; exact (iai_perm_sync _ _ _ _ Hact));
        try exact (iai_synced _ _ _ _ Hact);
        try (rewrite Hco; exact (iai_al_bnd _ _ _ _ Hact));
        try (rewrite Hco; exact (iai_ctrl _ _ _ _ Hact));
        try (rewrite Hco; exact (iai_orig _ _ _ _ Hact));
        try (rewrite Hco; exact (iai_prot _ _ _ _ Hact));
        try (rewrite Hco; exact (iai_query _ _ _ _ Hact));
        try (rewrite Hco; exact (iai_scratch _ _ _ _ Hact));
        try exact (iai_added_sem _ _ _ _ Hact);
        try exact (iai_abuf_sem _ _ _ _ Hact);
        try exact (iai_cbld_sem _ _ _ _ Hact);
        try (cbv zeta; simpl; rewrite Hco; exact (iai_prot_cover _ _ _ _ Hact));
        try (cbv zeta; simpl; rewrite Hco; exact (iai_assump_levels _ _ _ _ Hact));
        try (cbv zeta; simpl; rewrite Hco; exact (iai_above_assump _ _ _ _ Hact)).
      - cbv zeta; simpl; rewrite Hco Hex; intros Hpu Hnu Hpos.
        change (level0_unit_clauses (kd_core (id_kd idt)) ++ active_irred_clauses (kd_db kd'))
          with (F_irred_of kd').
        rewrite HF_eq; exact (iai_uspi_protected _ _ _ _ Hact Hpu Hnu Hpos).
      - cbv zeta; simpl; rewrite Hco Hex; intros Hpu Hnu Hirr.
        change (level0_unit_clauses (kd_core (id_kd idt)) ++ active_irred_clauses (kd_db kd'))
          with (F_irred_of kd').
        rewrite HF_eq; exact (iai_restore_sem _ _ _ _ Hact Hpu Hnu Hirr). }
    iApply ("HQ" $! rp idt'
              with "[%] [Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hraw'] Hrp").
    - exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj Hco (conj Hhe (conj Hwa (conj Hoc (conj Hex
               (conj Hnc (conj Hlc (conj HF_eq (conj Hsi Hsurv)))))))))))))).
    - unfold inc_activeR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hact'.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.2.2 `IncrementalKernel::build_occ(bool include_red)`              *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_build_occ_raw (this kp inc_p : ptr) (qs qfk qks qm qd qir : Qp)
      (include_red : bool) (N : Z) (elim_fn : SatModel.var -> bool)
      (db : DbData) (o0 : OccData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db ->
    OccWF N db.(kdb_clause_cap) db.(kdb_lits_cap) o0 ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
    dbR kp qd db **
    occR kp 1 o0 **
    inc_p |-> primR Tbool qir$m (Vbool include_red) **
    (Forall (rp : ptr) (o' : OccData),
       [| OccWF N db.(kdb_clause_cap) db.(kdb_lits_cap) o' /\
          OccActiveWF N db.(kdb_num_clauses) o' /\
          IncOccSound include_red N db o' /\
          (include_red = false -> OccChainSound N db o') /\
          (o'.(ko_num_occ) < db.(kdb_lits_cap) ->
           forall (l cid : Z),
             CdclModel.valid_lit_n N l ->
             0 <= cid < db.(kdb_num_clauses) ->
             z_nth db.(l_cl_garb) cid 1 = 0 ->
             (include_red = true \/ z_nth db.(l_cl_red) cid 1 = 0) ->
             In l (clause_of_db db cid) ->
             In cid (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                               (z_nth o'.(l_ohead) (CdclModel.model_lit_index l) (-1)))) /\
          ((forall j : Z, 0 <= j < db.(kdb_num_clauses) ->
              z_nth db.(l_cl_garb) j 1 = 0 ->
              (include_red = true \/ z_nth db.(l_cl_red) j 1 = 0) ->
              NoDup (List.map SatModel.lit_var (clause_of_db db j))) ->
           forall l : Z, CdclModel.valid_lit_n N l ->
             NoDup (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                              (z_nth o'.(l_ohead) (CdclModel.model_lit_index l) (-1)))) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) -*
       dbR kp qd db -*
       occR kp 1 o' -*
       inc_p |-> primR Tbool qir$m (Vbool include_red) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_build_occ [this; inc_p] Q.
  Proof.
    intros HN Hdb Howf0.
    set (NC   := db.(kdb_num_clauses)) in *.
    set (CCAP := db.(kdb_clause_cap))  in *.
    set (LCAP := db.(kdb_lits_cap))    in *.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb) as Hnc_b; fold NC CCAP in Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb) as Hcc_b; fold CCAP in Hcc_b.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb) as Hnl_b; fold LCAP in Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb) as Hlc_b; fold LCAP in Hlc_b.
    pose proof (owf_len_head  _ _ _ _ Howf0) as Hloh0.
    assert (HN_ib    : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (H2N_ib   : int_bound (2 * N)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hnc_ib   : int_bound NC)      by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hlcap_ib : int_bound LCAP)    by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_bo := Qp) end.
    unfold m_inc_build_occ.
    apply wp_method_block1 with (ak1 := AKBool include_red); [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
    (* `int mv = k->max_var; int slots = 2 * mv; int neg_one = -1; int s = 0;` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv_f"; [reflexivity|].
    iIntros (mv_p) "Hk Hst Hkst Hmv_f Hmv".
    iStep (wp_decl_int_op_const_var_inc _ "slots"%pstring "mv"%pstring Bmul _ _ mv_p 1 2 N (2 * N)) with "Hmv";
      [discriminate | reflexivity | exact int_bound_2 | exact HN_ib | exact H2N_ib | reflexivity |].
    iIntros (slots_p) "Hmv Hslots".
    iApply (wp_decl_int_neg_const inc_tu); [exact int_bound_1 | exact int_bound_m1 |].
    iIntros (m1_p) "Hm1".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (s_p) "Hs".
    iEval (unfold occR) in "Hocc".
    iDestruct "Hocc" as "(Hnocc & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb)".
    (* Loop 1: `while (s < slots) { k->occ_head[s] = neg_one; s = s + 1; }` *)
    set (Inv_s := fun (rem_s : nat) =>
      (Exists (s : Z) (oh_cur : list Z),
         [| s = 2 * N - Z.of_nat rem_s /\
            0 <= s <= 2 * N /\
            Z.of_nat (length oh_cur) = 2 * N + 2 /\
            List.Forall int_bound oh_cur /\
            (forall u : Z, 0 <= u < s -> z_nth oh_cur u (-1) = -1) |] **
         denoteModule inc_tu **
         s_p     |-> primR Tint 1$m (Vint s) **
         slots_p |-> primR Tint 1$m (Vint (2 * N)) **
         m1_p    |-> primR Tint 1$m (Vint (-1)) **
         mv_p    |-> primR Tint 1$m (Vint N) **
         this    |-> structR inc_cls qs$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         kp      |-> structR kernel_cls qks$m **
         kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))  |-> primR Tint qm$m (Vint N) **
         kp ,, _field (Field kernel_cls (field_name.Id "num_occ"%pstring))  |-> primR Tint 1$m (Vint o0.(ko_num_occ)) **
         kp ,, _field (Field kernel_cls (field_name.Id "occ_head"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr o0.(p_ohead)) **
         kp ,, _field (Field kernel_cls (field_name.Id "occ_cid"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr o0.(p_ocid)) **
         kp ,, _field (Field kernel_cls (field_name.Id "occ_next"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr o0.(p_onext)) **
         kp ,, _field (Field kernel_cls (field_name.Id "pos_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr o0.(p_pbuf)) **
         kp ,, _field (Field kernel_cls (field_name.Id "neg_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr o0.(p_nbuf)) **
         int_arrR 1 o0.(p_ohead) oh_cur **
         int_arrR 1 o0.(p_ocid)  o0.(l_ocid) **
         int_arrR 1 o0.(p_onext) o0.(l_onext) **
         int_arrR 1 o0.(p_pbuf)  o0.(l_pbuf) **
         int_arrR 1 o0.(p_nbuf)  o0.(l_nbuf) **
         dbR kp qd db **
         inc_p   |-> primR Tbool qir$m (Vbool include_red) **
         PostQ_bo)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_s (Z.to_nat (2 * N))
              with "[Hs Hslots Hm1 Hmv Hst Hk Hkst Hmv_f Hnocc Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb Hdb Hinc HQ]").
    - (* Base `s = 2 * N`: *)
      unfold Inv_s.
      iDestruct 1 as (s oh_zero (Hs_eq & _ & Hloh_z & Hiboh_z & Hall_m1))
        "(#Hm_s0 & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hnocc & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb & Hdb & Hinc & HQ)".
      replace s with (2 * N) in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "s"%pstring "slots"%pstring s_p slots_p 1 1 (2 * N) (2 * N) false)
        with "Hs Hslots";
        [reflexivity | reflexivity | exact H2N_ib | exact H2N_ib | solve_cmp |].
      iIntros (ft_s Hft_s) "[Hs Hslots]". iSplitR; [done|].
      (* `k->num_occ = 0;` *)
      iStep wp_stmt_set_k_field_int_const with "Hk Hst Hkst Hnocc";
        [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hnocc".
      set (o_zero :=
        {| ko_num_occ := 0;
           p_ohead := o0.(p_ohead); l_ohead := oh_zero;
           p_ocid  := o0.(p_ocid);  l_ocid  := o0.(l_ocid);
           p_onext := o0.(p_onext); l_onext := o0.(l_onext);
           p_pbuf  := o0.(p_pbuf);  l_pbuf  := o0.(l_pbuf);
           p_nbuf  := o0.(p_nbuf);  l_nbuf  := o0.(l_nbuf) |}).
      assert (Howf_z : OccWF N CCAP LCAP o_zero)
        by (destruct Howf0; constructor; simpl; try lia; assumption).
      assert (Haowf_z : OccActiveWF N NC o_zero)
        by (constructor; simpl; [intros u Hu; rewrite (Hall_m1 u Hu); lia | intros u Hu; lia]).
      iAssert (occR kp 1 o_zero)
        with "[Hnocc Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb]" as "Hocc".
      { unfold occR; simpl; iFrame. }
      (* `int ncl = k->num_clauses; int lcap = k->lits_cap; int cid = 0;` *)
      iEval (unfold dbR) in "Hdb".
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hdb_r)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc"; [reflexivity|]; iIntros (ncl_p)  "Hk Hst Hkst Hnc Hncl".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hlc"; [reflexivity|]; iIntros (lcap_p) "Hk Hst Hkst Hlc Hlcap".
      iAssert (dbR kp qd db) with "[Hnc Hcc Hnl Hlc Hdb_r]" as "Hdb".
      { unfold dbR; iFrame. }
      iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (cid_p) "Hcid".
      (* Loop 2: `while (cid < ncl)` *)
      set (Inv_c := fun (rem_c : nat) =>
        (Exists (cid : Z) (o_c : OccData),
           [| cid = NC - Z.of_nat rem_c /\
              0 <= cid <= NC /\
              OccWF N CCAP LCAP o_c /\
              OccActiveWF N NC o_c /\
              (forall (s c2 : Z), 0 <= s < 2 * N ->
                 In c2 (occ_chain o_c.(l_ocid) o_c.(l_onext) (Z.to_nat o_c.(ko_num_occ))
                                  (z_nth o_c.(l_ohead) s (-1))) ->
                 0 <= c2 < cid /\
                 z_nth db.(l_cl_garb) c2 1 = 0 /\
                 (include_red = true \/ z_nth db.(l_cl_red) c2 1 = 0) /\
                 exists l : Z, CdclModel.valid_lit_n N l /\
                               CdclModel.model_lit_index l = s /\
                               In l (clause_of_db db c2)) /\
              (o_c.(ko_num_occ) < LCAP ->
               forall (l c2 : Z),
                 CdclModel.valid_lit_n N l ->
                 0 <= c2 < cid ->
                 z_nth db.(l_cl_garb) c2 1 = 0 ->
                 (include_red = true \/ z_nth db.(l_cl_red) c2 1 = 0) ->
                 In l (clause_of_db db c2) ->
                 In c2 (occ_chain o_c.(l_ocid) o_c.(l_onext) (Z.to_nat o_c.(ko_num_occ))
                                  (z_nth o_c.(l_ohead) (CdclModel.model_lit_index l) (-1)))) /\
              ((forall j : Z, 0 <= j < cid ->
                  z_nth db.(l_cl_garb) j 1 = 0 ->
                  (include_red = true \/ z_nth db.(l_cl_red) j 1 = 0) ->
                  NoDup (List.map SatModel.lit_var (clause_of_db db j))) ->
               forall s : Z, 0 <= s < 2 * N ->
                 NoDup (occ_chain o_c.(l_ocid) o_c.(l_onext) (Z.to_nat o_c.(ko_num_occ))
                                  (z_nth o_c.(l_ohead) s (-1)))) |] **
           denoteModule inc_tu **
           cid_p   |-> primR Tint 1$m (Vint cid) **
           lcap_p  |-> primR Tint 1$m (Vint LCAP) **
           ncl_p   |-> primR Tint 1$m (Vint NC) **
           s_p     |-> primR Tint 1$m (Vint (2 * N)) **
           slots_p |-> primR Tint 1$m (Vint (2 * N)) **
           m1_p    |-> primR Tint 1$m (Vint (-1)) **
           mv_p    |-> primR Tint 1$m (Vint N) **
           this    |-> structR inc_cls qs$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           kp      |-> structR kernel_cls qks$m **
           kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
           dbR kp qd db **
           occR kp 1 o_c **
           inc_p   |-> primR Tbool qir$m (Vbool include_red) **
           PostQ_bo)%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_c (Z.to_nat NC)
                with "[Hcid Hlcap Hncl Hs Hslots Hm1 Hmv Hst Hk Hkst Hmv_f Hdb Hocc Hinc HQ]").
      + (* Base `cid = NC`: *)
        unfold Inv_c, PostQ_bo.
        iDestruct 1 as (cid o_fin (Hc_eq & _ & Howf_f & Haowf_f & Hsnd_f & Hcmp_f & Hnd_f))
          "(_ & Hcid & Hlcap & Hncl & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
        replace cid with NC in * by lia.
        iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 NC NC false)
          with "Hcid Hncl";
          [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
        iIntros (ft_c Hft_c) "[Hcid Hncl]". iSplitR; [done|].
        iApply wp_block_nil.
        iApply (Kdel_int_elim cid_p NC);       [exact Logic.I | iFrame "Hcid"].
        iApply (Kdel_int_elim lcap_p LCAP);    [exact Logic.I | iFrame "Hlcap"].
        iApply (Kdel_int_elim ncl_p NC);       [exact Logic.I | iFrame "Hncl"].
        iApply (Kdel_int_elim s_p (2 * N));    [exact Logic.I | iFrame "Hs"].
        iApply (Kdel_int_elim m1_p (-1));      [exact Logic.I | iFrame "Hm1"].
        iApply (Kdel_int_elim slots_p (2 * N));[exact Logic.I | iFrame "Hslots"].
        iApply (Kdel_int_elim mv_p N);         [exact Logic.I | iFrame "Hmv"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        assert (Hios : IncOccSound include_red N db o_fin).
        { intros l c2 Hvl Hin.
          pose proof (CdclModel.model_lit_index_bounds N l Hvl) as Hls_b.
          destruct (Hsnd_f _ c2 Hls_b Hin) as [Hc2_b [_ [Htr [l' [Hvl' [Heq_s Hin_l']]]]]].
          pose proof (CdclModel.model_lit_index_inj l' l (proj1 Hvl') (proj1 Hvl) Heq_s) as ->.
          split; [exact Hc2_b|].
          intros _; split; [intros Hir0; destruct Htr as [Hbad | Hr0]; [congruence | exact Hr0] | exact Hin_l']. }
        iApply ("HQ" $! rp o_fin with "[%] Hst Hk Hkst Hmv_f Hdb Hocc Hinc Hrp").
        refine (conj Howf_f (conj Haowf_f (conj Hios
                 (conj (fun Hir0 => eq_ind_r (fun b => IncOccSound b N db o_fin -> OccChainSound N db o_fin)
                                      (IncOccSound_false_to_OccChainSound N db o_fin) Hir0 Hios)
                 (conj Hcmp_f _))))).
        intros Hnd_all l Hvl.
        exact (Hnd_f Hnd_all _ (CdclModel.model_lit_index_bounds N l Hvl)).
      + (* Step `0 <= cid < NC`: *)
        intros rem_c'. unfold Inv_c.
        iDestruct 1 as (cid o_c (Hc_eq & Hc_b & Howf_c & Haowf_c & Hsnd_c & Hcmp_c & Hnd_c))
          "(#Hmod_c & Hcid & Hlcap & Hncl & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
        assert (Hcid_lt : 0 <= cid < NC) by lia.
        assert (Hcid_ib : int_bound cid)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 cid NC true)
          with "Hcid Hncl";
          [reflexivity | reflexivity | exact Hcid_ib | exact Hnc_ib | solve_cmp |].
        iIntros (ft_c Hft_c) "[Hcid Hncl]". iExists true. iSplitR; [done|].
        set (garb := z_nth db.(l_cl_garb) cid 1).
        assert (Hlk_garb : db.(l_cl_garb) !! Z.to_nat cid = Some garb)
          by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdb); lia).
        assert (Hib_garb : int_bound garb)
          by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdb) | pose proof (dbwf_len_garb _ _ _ Hdb); lia]).
        iEval (unfold dbR) in "Hdb".
        iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
        iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
        (* Helper for skipping clause `cid` (when `garb != 0` or `take == false`): *)
        match goal with |- _ (wp_block _ ?rho_gc (_ :: ?ss_gc) ?K_gc) =>
          set (ρ_g := rho_gc); set (ss_g := ss_gc); set (K_g := K_gc)
        end.
        assert (Hskip_cid :
          (z_nth db.(l_cl_garb) cid 1 = 0 -> include_red = false /\ z_nth db.(l_cl_red) cid 1 <> 0) ->
          denoteModule inc_tu **
          garb_p  |-> primR Tint 1$m (Vint garb) **
          cid_p   |-> primR Tint 1$m (Vint cid) **
          lcap_p  |-> primR Tint 1$m (Vint LCAP) **
          ncl_p   |-> primR Tint 1$m (Vint NC) **
          s_p     |-> primR Tint 1$m (Vint (2 * N)) **
          slots_p |-> primR Tint 1$m (Vint (2 * N)) **
          m1_p    |-> primR Tint 1$m (Vint (-1)) **
          mv_p    |-> primR Tint 1$m (Vint N) **
          this    |-> structR inc_cls qs$m **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
          kp      |-> structR kernel_cls qks$m **
          kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
          dbR kp qd db **
          occR kp 1 o_c **
          inc_p   |-> primR Tbool qir$m (Vbool include_red) **
          PostQ_bo
          |-- wp_block inc_tu ρ_g ss_g K_g).
        { intros Hnot_taken. unfold ρ_g, ss_g, K_g.
          iIntros "(#Hm' & Hgarb & Hcid & Hlcap & Hncl & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
          iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
          iIntros "Hcid". iApply wp_block_nil.
          iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
          iApply Kloop_elim_normal. iNext.
          unfold Inv_c. iExists (cid + 1), o_c. iFrame "∗ #". iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_c (conj Haowf_c (conj _ (conj _ _)))))).
          - intros s0 c2 Hs0 Hin; destruct (Hsnd_c s0 c2 Hs0 Hin) as [Hb Hrest]; exact (conj ltac:(lia) Hrest).
          - intros Hlt_oc l c2 Hvl Hc2 Hg2 Htr2 Hin2.
            destruct (Z.eq_dec c2 cid) as [-> | Hne];
              [destruct (Hnot_taken Hg2) as [Hir0 Hrnz]; destruct Htr2; congruence |
               exact (Hcmp_c Hlt_oc l c2 Hvl ltac:(lia) Hg2 Htr2 Hin2)].
          - intros Hnd_sub; apply Hnd_c; intros j Hj Hgj Htrj; exact (Hnd_sub j ltac:(lia) Hgj Htrj). }
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                  (garb_p |-> primR Tint 1$m (Vint garb)))
          with "Hgarb";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * (* `garb == 0`: *)
          iIntros (Hg0_b) "Hgarb". apply bool_decide_eq_true in Hg0_b.
          set (red := z_nth db.(l_cl_red) cid 1).
          assert (Hlk_red : db.(l_cl_red) !! Z.to_nat cid = Some red)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_red _ _ _ Hdb); lia).
          assert (Hib_red : int_bound red)
            by (unfold red; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdb) | pose proof (dbwf_len_red _ _ _ Hdb); lia]).
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpred Hlred Hcid";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_red |].
          iIntros (red_p) "Hk Hst Hkst Hpred Hlred Hcid Hred".
          iStep wp_decl_bool_var with "Hinc"; [discriminate | reflexivity |].
          iIntros (take_p) "Hinc Htake".
          set (take_b := orb include_red (Z.eqb red 0)).
          match goal with |- _ (wp_block _ ?rho_tk (_ :: ?ss_tk) ?K_tk) =>
            set (ρ_t := rho_tk); set (ss_t := ss_tk); set (K_t := K_tk)
          end.
          assert (Hafter_take :
            denoteModule inc_tu **
            take_p  |-> primR Tbool 1$m (Vbool take_b) **
            red_p   |-> primR Tint 1$m (Vint red) **
            garb_p  |-> primR Tint 1$m (Vint garb) **
            cid_p   |-> primR Tint 1$m (Vint cid) **
            lcap_p  |-> primR Tint 1$m (Vint LCAP) **
            ncl_p   |-> primR Tint 1$m (Vint NC) **
            s_p     |-> primR Tint 1$m (Vint (2 * N)) **
            slots_p |-> primR Tint 1$m (Vint (2 * N)) **
            m1_p    |-> primR Tint 1$m (Vint (-1)) **
            mv_p    |-> primR Tint 1$m (Vint N) **
            this    |-> structR inc_cls qs$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
            kp      |-> structR kernel_cls qks$m **
            kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
            dbR kp qd db **
            occR kp 1 o_c **
            inc_p   |-> primR Tbool qir$m (Vbool include_red) **
            PostQ_bo
            |-- wp_block inc_tu ρ_t ss_t K_t).
          2: {
            iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (red = 0))
                      (red_p |-> primR Tint 1$m (Vint red)))
              with "Hred";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_red | exact int_bound_0 | solve_cmp] |].
            iSplit.
            - iIntros (Hr0_b) "Hred". apply bool_decide_eq_true in Hr0_b.
              iStep (wp_stmt_set_local_bool inc_tu _ "take"%pstring) with "Htake";
                [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Htake".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              assert (Htb : Vbool true = Vbool take_b) by (f_equal; unfold take_b; rewrite Hr0_b Z.eqb_refl orb_true_r; reflexivity).
              iEval (rewrite Htb) in "Htake".
              iApply Hafter_take. unfold dbR; iFrame "∗ #".
            - iIntros (Hr_nz) "Hred". apply bool_decide_eq_false in Hr_nz.
              assert (Htb : Vbool include_red = Vbool take_b)
                by (f_equal; unfold take_b; replace (red =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hr_nz); rewrite orb_false_r; reflexivity).
              iEval (rewrite Htb) in "Htake".
              iApply Hafter_take. unfold dbR; iFrame "∗ #". }
          unfold ρ_t, ss_t, K_t; clear ρ_t ss_t K_t Hskip_cid.
          iIntros "(#Hm' & Htake & Hred & Hgarb & Hcid & Hlcap & Hncl & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ take_b
                    (take_p |-> primR Tbool 1$m (Vbool take_b)))
            with "Htake";
            [intros ?; apply wp_op_local_bool_only; reflexivity |].
          iSplit.
          -- (* `take_b == true`: scan `idx_k = 0 .. len - 1` *)
             iIntros (Htk_t) "Htake".
             assert (Htr_cid : include_red = true \/ z_nth db.(l_cl_red) cid 1 = 0).
             { unfold take_b in Htk_t; apply orb_true_iff in Htk_t as [Hir1 | Hr1];
                 [left; exact Hir1 | right; apply Z.eqb_eq in Hr1; exact Hr1]. }
             destruct (dbwf_active _ _ _ Hdb cid Hcid_lt Hg0_b) as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
             set (off := z_nth db.(l_cl_off) cid 0) in *.
             set (len := z_nth db.(l_cl_len) cid 0) in *.
             assert (Hlk_off : db.(l_cl_off) !! Z.to_nat cid = Some off)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdb); lia).
             assert (Hlk_len : db.(l_cl_len) !! Z.to_nat cid = Some len)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdb); lia).
             assert (Hoff_ib : int_bound off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
             assert (Hlen_ib : int_bound len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             iEval (unfold dbR) in "Hdb".
             iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
             iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
             iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
             iAssert (dbR kp qd db)
               with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]" as "Hdb".
             { unfold dbR; iFrame. }
             iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ik_p) "Hik".
             set (Inv_k := fun (rem_k : nat) =>
               (Exists (ik : Z) (o_k : OccData),
                  [| ik = len - Z.of_nat rem_k /\
                     0 <= ik <= len /\
                     OccWF N CCAP LCAP o_k /\
                     OccActiveWF N NC o_k /\
                     o_c.(ko_num_occ) <= o_k.(ko_num_occ) /\
                     (forall (s c2 : Z), 0 <= s < 2 * N ->
                        In c2 (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                         (z_nth o_k.(l_ohead) s (-1))) ->
                        In c2 (occ_chain o_c.(l_ocid) o_c.(l_onext) (Z.to_nat o_c.(ko_num_occ))
                                         (z_nth o_c.(l_ohead) s (-1))) \/
                        (c2 = cid /\
                         exists j : Z, 0 <= j < ik /\
                           CdclModel.model_lit_index (z_nth db.(l_db_lits) (off + j) 0) = s)) /\
                     (o_k.(ko_num_occ) < LCAP ->
                      (forall (s c2 : Z), 0 <= s < 2 * N ->
                         In c2 (occ_chain o_c.(l_ocid) o_c.(l_onext) (Z.to_nat o_c.(ko_num_occ))
                                          (z_nth o_c.(l_ohead) s (-1))) ->
                         In c2 (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                          (z_nth o_k.(l_ohead) s (-1)))) /\
                      (forall j : Z, 0 <= j < ik ->
                         let lj := z_nth db.(l_db_lits) (off + j) 0 in
                         In cid (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                           (z_nth o_k.(l_ohead) (CdclModel.model_lit_index lj) (-1))))) /\
                     (NoDup (List.map SatModel.lit_var (clause_of_db db cid)) ->
                      (forall s : Z, 0 <= s < 2 * N ->
                         NoDup (occ_chain o_c.(l_ocid) o_c.(l_onext) (Z.to_nat o_c.(ko_num_occ))
                                          (z_nth o_c.(l_ohead) s (-1)))) ->
                      forall s : Z, 0 <= s < 2 * N ->
                        NoDup (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                         (z_nth o_k.(l_ohead) s (-1)))) |] **
                  denoteModule inc_tu **
                  ik_p    |-> primR Tint 1$m (Vint ik) **
                  len_p   |-> primR Tint 1$m (Vint len) **
                  off_p   |-> primR Tint 1$m (Vint off) **
                  take_p  |-> primR Tbool 1$m (Vbool take_b) **
                  red_p   |-> primR Tint 1$m (Vint red) **
                  garb_p  |-> primR Tint 1$m (Vint garb) **
                  cid_p   |-> primR Tint 1$m (Vint cid) **
                  lcap_p  |-> primR Tint 1$m (Vint LCAP) **
                  ncl_p   |-> primR Tint 1$m (Vint NC) **
                  s_p     |-> primR Tint 1$m (Vint (2 * N)) **
                  slots_p |-> primR Tint 1$m (Vint (2 * N)) **
                  m1_p    |-> primR Tint 1$m (Vint (-1)) **
                  mv_p    |-> primR Tint 1$m (Vint N) **
                  this    |-> structR inc_cls qs$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                  kp      |-> structR kernel_cls qks$m **
                  kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
                  dbR kp qd db **
                  occR kp 1 o_k **
                  inc_p   |-> primR Tbool qir$m (Vbool include_red) **
                  PostQ_bo)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_k (Z.to_nat len)
                       with "[Hik Hlen Hoff Htake Hred Hgarb Hcid Hlcap Hncl Hs Hslots Hm1 Hmv Hst Hk Hkst Hmv_f Hdb Hocc Hinc HQ]").
             ++ (* Base `ik = len`: *)
                unfold Inv_k.
                iDestruct 1 as (ik o_k (Hik_eq & _ & Howf_k & Haowf_k & Hge_k & Hsnd_k & Hcmp_k & Hnd_k))
                  "(#Hm_k & Hik & Hlen & Hoff & Htake & Hred & Hgarb & Hcid & Hlcap & Hncl & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
                replace ik with len in * by lia.
                iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 len len false)
                  with "Hik Hlen";
                  [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
                iIntros (ft_k Hft_k) "[Hik Hlen]". iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim ik_p len);  [exact Logic.I | iFrame "Hik"].
                iApply (Kdel_int_elim len_p len); [exact Logic.I | iFrame "Hlen"].
                iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_bool_elim take_p take_b); [exact Logic.I | iFrame "Htake"].
                iApply (Kdel_int_elim red_p red);      [exact Logic.I | iFrame "Hred"].
                iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
                iIntros "Hcid". iApply wp_block_nil.
                iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
                iApply Kloop_elim_normal. iNext.
                unfold Inv_c. iExists (cid + 1), o_k. iFrame "∗ #". iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_k (conj Haowf_k (conj _ (conj _ _)))))).
                ** intros s0 c2 Hs0 Hin.
                   destruct (Hsnd_k s0 c2 Hs0 Hin) as [Hin_old | [-> [j [Hj Heq_s]]]].
                   --- destruct (Hsnd_c s0 c2 Hs0 Hin_old) as [Hb Hrest]; exact (conj ltac:(lia) Hrest).
                   --- split; [lia | split; [exact Hg0_b | split; [exact Htr_cid|]]].
                       set (lj := z_nth db.(l_db_lits) (off + j) 0).
                       assert (Hlk_lj : db.(l_db_lits) !! Z.to_nat (off + j) = Some lj)
                         by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdb); lia).
                       pose proof (lookup_in_z_slice db.(l_db_lits) off len j lj Hoff_ge Hj Hlk_lj) as Hlj_in.
                       rewrite List.Forall_forall in Hcl_v.
                       exists lj; exact (conj (proj1 (Hcl_v lj Hlj_in)) (conj Heq_s Hlj_in)).
                ** intros Hlt_ok l c2 Hvl Hc2 Hg2 Htr2 Hin2.
                   pose proof (CdclModel.model_lit_index_bounds N l Hvl) as Hls_b.
                   destruct (Hcmp_k Hlt_ok) as [Hkeep Hnew].
                   destruct (Z.eq_dec c2 cid) as [-> | Hne].
                   --- destruct (z_slice_in_lookup db.(l_db_lits) off len l Hoff_ge ltac:(lia) Hin2)
                         as [j [Hj Hlk_j]].
                       pose proof (z_nth_lookup db.(l_db_lits) (off + j) 0 l ltac:(lia) Hlk_j) as Hzj.
                       pose proof (Hnew j Hj) as Hinj; cbv zeta in Hinj; rewrite Hzj in Hinj; exact Hinj.
                   --- apply (Hkeep _ c2 Hls_b).
                       exact (Hcmp_c ltac:(lia) l c2 Hvl ltac:(lia) Hg2 Htr2 Hin2).
                ** intros Hnd_all.
                   apply Hnd_k; [exact (Hnd_all cid ltac:(lia) Hg0_b Htr_cid) |
                                 apply Hnd_c; intros j Hj; exact (Hnd_all j ltac:(lia))].
             ++ (* Step `0 <= ik < len`: *)
                intros rem_k'. unfold Inv_k.
                iDestruct 1 as (ik o_k (Hik_eq & Hik_b & Howf_k & Haowf_k & Hge_k & Hsnd_k & Hcmp_k & Hnd_k))
                  "(#Hm_k & Hik & Hlen & Hoff & Htake & Hred & Hgarb & Hcid & Hlcap & Hncl & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hdb & Hocc & Hinc & HQ)".
                assert (Hik_lt : 0 <= ik < len) by lia.
                assert (Hik_ib  : int_bound ik)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hik1_ib : int_bound (ik + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 ik len true)
                  with "Hik Hlen";
                  [reflexivity | reflexivity | exact Hik_ib | exact Hlen_ib | solve_cmp |].
                iIntros (ft_k Hft_k) "[Hik Hlen]". iExists true. iSplitR; [done|].
                pose proof (owf_cnt_bnd _ _ _ _ Howf_k) as Hnocc_b.
                assert (Hnocc_ib : int_bound o_k.(ko_num_occ)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                iEval (unfold occR) in "Hocc".
                iDestruct "Hocc" as "(Hnocc & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb)".
                iStep wp_decl_k_field_int with "Hk Hst Hkst Hnocc"; [reflexivity|].
                iIntros (co_p) "Hk Hst Hkst Hnocc Hco".
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (o_k.(ko_num_occ) < LCAP))
                          (co_p   |-> primR Tint 1$m (Vint o_k.(ko_num_occ)) **
                           lcap_p |-> primR Tint 1$m (Vint LCAP)))
                  with "Hco Hlcap";
                  [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hnocc_ib | exact Hlcap_ib | solve_cmp] |].
                iSplit.
                ** (* `cur_occ < lcap`: push occurrence node *)
                   iIntros (Hlt_lc) "[Hco Hlcap]". apply bool_decide_eq_true in Hlt_lc.
                   set (pos_idx := off + ik).
                   set (lit := z_nth db.(l_db_lits) pos_idx 0).
                   assert (Hlk_lit : db.(l_db_lits) !! Z.to_nat pos_idx = Some lit)
                     by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdb); unfold pos_idx; lia).
                   pose proof (lookup_in_z_slice db.(l_db_lits) off len ik lit Hoff_ge Hik_lt Hlk_lit) as Hlit_in.
                   pose proof Hcl_v as Hcl_v'; rewrite List.Forall_forall in Hcl_v'.
                   pose proof (proj1 (Hcl_v' lit Hlit_in)) as Hvlit.
                   set (ls := CdclModel.model_lit_index lit).
                   pose proof (CdclModel.model_lit_index_bounds N lit Hvlit) as Hls_b; fold ls in Hls_b.
                   assert (Hpos_ib : int_bound pos_idx) by (unfold pos_idx, int_bound, MAX_ARENA_CAP in *; lia).
                   assert (Hco1_ib : int_bound (o_k.(ko_num_occ) + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                   assert (Hlk_oh : o_k.(l_ohead) !! Z.to_nat ls = Some (z_nth o_k.(l_ohead) ls (-1)))
                     by (apply lookup_lt_z_nth; pose proof (owf_len_head _ _ _ _ Howf_k); lia).
                   assert (Hlk_oc : o_k.(l_ocid) !! Z.to_nat o_k.(ko_num_occ) = Some (z_nth o_k.(l_ocid) o_k.(ko_num_occ) 0))
                     by (apply lookup_lt_z_nth; pose proof (owf_len_cid _ _ _ _ Howf_k); lia).
                   assert (Hlk_on : o_k.(l_onext) !! Z.to_nat o_k.(ko_num_occ) = Some (z_nth o_k.(l_onext) o_k.(ko_num_occ) (-1)))
                     by (apply lookup_lt_z_nth; pose proof (owf_len_next _ _ _ _ Howf_k); lia).
                   iStep (wp_decl_int_op_vars inc_tu _ "pos_idx"%pstring "off"%pstring "idx_k"%pstring Badd)
                     with "Hoff Hik";
                     [discriminate | discriminate | reflexivity | reflexivity |
                      exact Hoff_ib | exact Hik_ib | exact Hpos_ib | reflexivity |].
                   iIntros (pos_p) "Hoff Hik Hpos".
                   iEval (unfold dbR) in "Hdb".
                   iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hpos";
                     [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_lit |].
                   iIntros (lit_p) "Hk Hst Hkst Hplits Hllits Hpos Hlit".
                   iAssert (dbR kp qd db)
                     with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]" as "Hdb".
                   { unfold dbR; iFrame. }
                   iStep wp_decl_k_lit_index with "Hm_k Hk Hst Hkst Hlit";
                     [discriminate | reflexivity | reflexivity |
                      unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |].
                   iIntros (ls_p) "Hk Hst Hkst Hlit Hls".
                   iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoh Hloh Hls";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_oh |].
                   iIntros (ph_p) "Hk Hst Hkst Hpoh Hloh Hls Hph".
                   iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpoc Hloc Hco Hcid";
                     [reflexivity | reflexivity | reflexivity | lia | exact Hlk_oc |].
                   iIntros "Hk Hst Hkst Hpoc Hloc Hco Hcid".
                   iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpon Hlon Hco Hph";
                     [reflexivity | reflexivity | reflexivity | lia | exact Hlk_on |].
                   iIntros "Hk Hst Hkst Hpon Hlon Hco Hph".
                   iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpoh Hloh Hls Hco";
                     [reflexivity | reflexivity | reflexivity | lia | exact Hlk_oh |].
                   iIntros "Hk Hst Hkst Hpoh Hloh Hls Hco".
                   iStep (wp_stmt_set_k_field_var_const _ "num_occ"%pstring "cur_occ"%pstring Badd)
                     with "Hk Hst Hkst Hnocc Hco";
                     [reflexivity | reflexivity | exact Hnocc_ib | exact int_bound_1 | exact Hco1_ib | reflexivity |].
                   iIntros "Hk Hst Hkst Hnocc Hco".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim ph_p _);  [exact Logic.I | iFrame "Hph"].
                   iApply (Kdel_int_elim ls_p ls); [exact Logic.I | iFrame "Hls"].
                   iApply (Kdel_int_elim lit_p lit);[exact Logic.I | iFrame "Hlit"].
                   iApply (Kdel_int_elim pos_p pos_idx);[exact Logic.I | iFrame "Hpos"].
                   iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |].
                   iIntros "Hik". iApply wp_block_nil.
                   iApply (Kdel_int_elim co_p _); [exact Logic.I | iFrame "Hco"].
                   iApply Kloop_elim_normal. iNext.
                   destruct (inc_occ_push_node_spec N NC CCAP LCAP o_k ls cid
                               HN ltac:(lia) Hlc_b Howf_k Haowf_k Hlt_lc Hls_b Hcid_lt)
                     as (Howf_n & Haowf_n & Hch_ls & Hch_oth).
                   set (o_next := inc_occ_push_node o_k ls cid) in *.
                   unfold Inv_k. iExists (ik + 1), o_next.
                   iSplitR; [|unfold occR; simpl; iFrame "∗ #"].
                   iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_n (conj Haowf_n (conj ltac:(simpl; lia) (conj _ (conj _ _))))))).
                   --- intros s0 c2 Hs0 Hin.
                       destruct (Z.eq_dec s0 ls) as [-> | Hne].
                       +++ rewrite Hch_ls in Hin; destruct Hin as [-> | Hin].
                           *** right; split; [reflexivity | exists ik; exact (conj ltac:(lia) eq_refl)].
                           *** destruct (Hsnd_k ls c2 Hls_b Hin) as [Hold | [-> [j [Hj Heq_s]]]];
                                 [left; exact Hold | right; split; [reflexivity | exists j; exact (conj ltac:(lia) Heq_s)]].
                       +++ rewrite (Hch_oth s0 Hs0 Hne) in Hin.
                           destruct (Hsnd_k s0 c2 Hs0 Hin) as [Hold | [-> [j [Hj Heq_s]]]];
                             [left; exact Hold | right; split; [reflexivity | exists j; exact (conj ltac:(lia) Heq_s)]].
                   --- intros Hlt_next.
                       destruct (Hcmp_k Hlt_lc) as [Hkeep_k Hnew_k].
                       split.
                       +++ intros s0 c2 Hs0 Hin0.
                           destruct (Z.eq_dec s0 ls) as [-> | Hne];
                             [rewrite Hch_ls; right; exact (Hkeep_k ls c2 Hls_b Hin0) |
                              rewrite (Hch_oth s0 Hs0 Hne); exact (Hkeep_k s0 c2 Hs0 Hin0)].
                       +++ intros j Hj; cbv zeta.
                           destruct (Z.eq_dec j ik) as [-> | Hne_j].
                           *** fold pos_idx lit ls; rewrite Hch_ls; left; reflexivity.
                           *** assert (Hj_lt : 0 <= j < ik) by lia.
                               pose proof (Hnew_k j Hj_lt) as Hprev_j; cbv zeta in Hprev_j.
                               set (lj := z_nth db.(l_db_lits) (off + j) 0) in *.
                               assert (Hlk_lj : db.(l_db_lits) !! Z.to_nat (off + j) = Some lj)
                                 by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdb); lia).
                               pose proof (lookup_in_z_slice db.(l_db_lits) off len j lj Hoff_ge ltac:(lia) Hlk_lj) as Hlj_in.
                               pose proof (CdclModel.model_lit_index_bounds N lj (proj1 (Hcl_v' lj Hlj_in))) as Hlsj_b.
                               destruct (Z.eq_dec (CdclModel.model_lit_index lj) ls) as [Heq_ls | Hne_ls];
                                 [rewrite Heq_ls Hch_ls; right; rewrite -Heq_ls; exact Hprev_j |
                                  rewrite (Hch_oth _ Hlsj_b Hne_ls); exact Hprev_j].
                   --- intros Hnd_cl Hnd_oc s0 Hs0.
                       pose proof (Hnd_k Hnd_cl Hnd_oc) as Hnd_ok.
                       destruct (Z.eq_dec s0 ls) as [-> | Hne];
                         [|rewrite (Hch_oth s0 Hs0 Hne); exact (Hnd_ok s0 Hs0)].
                       rewrite Hch_ls; constructor; [|exact (Hnd_ok ls Hls_b)].
                       intros Hin_cid.
                       destruct (Hsnd_k ls cid Hls_b Hin_cid) as [Hin_oc | [_ [j [Hj Heq_ls]]]].
                       +++ destruct (Hsnd_c ls cid Hls_b Hin_oc) as [Hbad _]; lia.
                       +++ set (lj := z_nth db.(l_db_lits) (off + j) 0) in *.
                           assert (Hlk_lj : db.(l_db_lits) !! Z.to_nat (off + j) = Some lj)
                             by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdb); lia).
                           pose proof (lookup_in_z_slice db.(l_db_lits) off len j lj Hoff_ge ltac:(lia) Hlk_lj) as Hlj_in.
                           pose proof (CdclModel.model_lit_index_inj lj lit (proj1 (proj1 (Hcl_v' lj Hlj_in))) (proj1 Hvlit) Heq_ls) as Heq_l.
                           assert (Hcl_lu_j : (clause_of_db db cid) !! Z.to_nat j = Some lj).
                           { unfold clause_of_db, z_slice; fold off len; rewrite lookup_take_lt; [|lia].
                             rewrite lookup_drop; replace (Z.to_nat off + Z.to_nat j)%nat with (Z.to_nat (off + j)) by lia; exact Hlk_lj. }
                           assert (Hcl_lu_ik : (clause_of_db db cid) !! Z.to_nat ik = Some lit).
                           { unfold clause_of_db, z_slice; fold off len; rewrite lookup_take_lt; [|lia].
                             rewrite lookup_drop; replace (Z.to_nat off + Z.to_nat ik)%nat with (Z.to_nat pos_idx) by (unfold pos_idx; lia); exact Hlk_lit. }
                           assert (Hm_lu_j : (List.map SatModel.lit_var (clause_of_db db cid)) !! Z.to_nat j = Some (SatModel.lit_var lit))
                             by (rewrite list_lookup_fmap Hcl_lu_j /= Heq_l; reflexivity).
                           assert (Hm_lu_ik : (List.map SatModel.lit_var (clause_of_db db cid)) !! Z.to_nat ik = Some (SatModel.lit_var lit))
                             by (rewrite list_lookup_fmap Hcl_lu_ik /=; reflexivity).
                           pose proof (stdlib_NoDup_lookup _ (Z.to_nat j) (Z.to_nat ik) (SatModel.lit_var lit) Hnd_cl Hm_lu_j Hm_lu_ik) as Heq_idx.
                           lia.
                ** (* `cur_occ >= lcap`: saturated, skip push *)
                   iIntros (Hge_lc) "[Hco Hlcap]". apply bool_decide_eq_false in Hge_lc.
                   iStep (wp_stmt_op_local_const inc_tu _ "idx_k"%pstring Badd) with "Hik";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hik_ib | exact int_bound_1 | exact Hik1_ib | reflexivity |].
                   iIntros "Hik". iApply wp_block_nil.
                   iApply (Kdel_int_elim co_p _); [exact Logic.I | iFrame "Hco"].
                   iApply Kloop_elim_normal. iNext.
                   unfold Inv_k. iExists (ik + 1), o_k.
                   iSplitR; [|unfold occR; iFrame "∗ #"].
                   iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_k (conj Haowf_k (conj Hge_k (conj _ (conj (fun Hbad => ltac:(lia)) Hnd_k))))))).
                   intros s0 c2 Hs0 Hin; destruct (Hsnd_k s0 c2 Hs0 Hin) as [Hold | [-> [j [Hj Heq_s]]]];
                     [left; exact Hold | right; split; [reflexivity | exists j; exact (conj ltac:(lia) Heq_s)]].
             ++ (* Establish `Inv_k`: *)
                unfold Inv_k. iExists 0, o_c. iFrame "∗ #". iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_c (conj Haowf_c (conj ltac:(lia) (conj _ (conj _ _))))))).
                ** intros s0 c2 Hs0 Hin; left; exact Hin.
                ** intros _; split; [intros s0 c2 _ H; exact H | intros j Hj; lia].
                ** intros _ Hnd_oc; exact Hnd_oc.
          -- (* `take_b == false`: `include_red = false` and `red != 0` *)
             iIntros (Htk_f) "Htake".
             assert (Hnot_tk : include_red = false /\ z_nth db.(l_cl_red) cid 1 <> 0).
             { unfold take_b in Htk_f; apply orb_false_iff in Htk_f as [Hir0 Hr_f].
               apply Z.eqb_neq in Hr_f; exact (conj Hir0 Hr_f). }
             iApply wp_block_nil.
             iApply (Kdel_bool_elim take_p take_b); [exact Logic.I | iFrame "Htake"].
             iApply (Kdel_int_elim red_p red);      [exact Logic.I | iFrame "Hred"].
             iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
             iIntros "Hcid". iApply wp_block_nil.
             iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
             iApply Kloop_elim_normal. iNext.
             unfold Inv_c. iExists (cid + 1), o_c. iFrame "∗ #". iPureIntro.
             refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_c (conj Haowf_c (conj _ (conj _ _)))))).
             ++ intros s0 c2 Hs0 Hin; destruct (Hsnd_c s0 c2 Hs0 Hin) as [Hb Hrest]; exact (conj ltac:(lia) Hrest).
             ++ intros Hlt_oc l c2 Hvl Hc2 Hg2 Htr2 Hin2.
                destruct (Z.eq_dec c2 cid) as [-> | Hne];
                  [destruct Hnot_tk; destruct Htr2; congruence |
                   exact (Hcmp_c Hlt_oc l c2 Hvl ltac:(lia) Hg2 Htr2 Hin2)].
             ++ intros Hnd_sub; apply Hnd_c; intros j Hj Hgj Htrj; exact (Hnd_sub j ltac:(lia) Hgj Htrj).
        * (* `garb != 0`: *)
          iIntros (Hgnz) "Hgarb". apply bool_decide_eq_false in Hgnz.
          iApply Hskip_cid; [intros Hbad; unfold garb in Hgnz; congruence | unfold dbR; iFrame "∗ #"].
      + (* Establish `Inv_c` at `cid = 0`, `o_zero`: *)
        unfold Inv_c. iExists 0, o_zero. iFrame "∗ #". iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_z (conj Haowf_z (conj _ (conj _ _)))))).
        * intros s0 c2 _ Hin; simpl in Hin; contradiction.
        * intros _ l c2 _ Hc2; lia.
        * intros _ s0 _; simpl; constructor.
    - (* Step `0 <= s < 2 * N` of `Inv_s`: *)
      intros rem_s'. unfold Inv_s.
      iDestruct 1 as (s oh_cur (Hs_eq & Hs_b & Hloh_c & Hiboh_c & Hall_c))
        "(#Hm_s & Hs & Hslots & Hm1 & Hmv & Hst & Hk & Hkst & Hmv_f & Hnocc & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb & Hdb & Hinc & HQ)".
      assert (Hs_lt : 0 <= s < 2 * N) by lia.
      assert (Hs_ib  : int_bound s)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hs1_ib : int_bound (s + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hlk_oh : oh_cur !! Z.to_nat s = Some (z_nth oh_cur s (-1))) by (apply lookup_lt_z_nth; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "s"%pstring "slots"%pstring s_p slots_p 1 1 s (2 * N) true)
        with "Hs Hslots";
        [reflexivity | reflexivity | exact Hs_ib | exact H2N_ib | solve_cmp |].
      iIntros (ft_s Hft_s) "[Hs Hslots]". iExists true. iSplitR; [done|].
      iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpoh Hloh Hs Hm1";
        [reflexivity | reflexivity | reflexivity | lia | exact Hlk_oh |].
      iIntros "Hk Hst Hkst Hpoh Hloh Hs Hm1".
      iStep (wp_stmt_op_local_const inc_tu _ "s"%pstring Badd) with "Hs";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact Hs_ib | exact int_bound_1 | exact Hs1_ib | reflexivity |].
      iIntros "Hs". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
      unfold Inv_s. iExists (s + 1), (<[Z.to_nat s := -1]> oh_cur). iFrame "∗ #". iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj (ltac:(rewrite length_insert; exact Hloh_c))
               (conj (Forall_insert_Z _ _ _ _ Hiboh_c int_bound_m1) _)))).
      intros u Hu; destruct (Z.eq_dec u s) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hall_c u ltac:(lia)) | lia..]].
    - (* Establish `Inv_s`: *)
      unfold Inv_s. iExists 0, o0.(l_ohead). iFrame "∗ #". iPureIntro.
      exact (conj ltac:(lia) (conj ltac:(lia) (conj Hloh0 (conj (owf_ib_head _ _ _ _ Howf0) (fun u Hu => ltac:(lia)))))).
  Qed.

  Theorem wp_inc_build_occ (this inc_p : ptr) (qir : Qp)
      (include_red : bool)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    inc_p |-> primR Tbool qir$m (Vbool include_red) **
    (Forall (rp : ptr) (o' : OccData),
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
          (include_red = false -> OccChainSound N db o') /\
          (o'.(ko_num_occ) < db.(kdb_lits_cap) ->
           forall (l cid : Z),
             CdclModel.valid_lit_n N l ->
             0 <= cid < db.(kdb_num_clauses) ->
             z_nth db.(l_cl_garb) cid 1 = 0 ->
             (include_red = true \/ z_nth db.(l_cl_red) cid 1 = 0) ->
             In l (clause_of_db db cid) ->
             In cid (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                               (z_nth o'.(l_ohead) (CdclModel.model_lit_index l) (-1)))) /\
          ((forall j : Z, 0 <= j < db.(kdb_num_clauses) ->
              z_nth db.(l_cl_garb) j 1 = 0 ->
              (include_red = true \/ z_nth db.(l_cl_red) j 1 = 0) ->
              NoDup (List.map SatModel.lit_var (clause_of_db db j))) ->
           forall l : Z, CdclModel.valid_lit_n N l ->
             NoDup (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                              (z_nth o'.(l_ohead) (CdclModel.model_lit_index l) (-1)))) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       inc_p |-> primR Tbool qir$m (Vbool include_red) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_build_occ [this; inc_p] Q.
  Proof.
    unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR.
    iIntros "([(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hmv & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)) %Hact] & Hinc & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv0)) as HN_b.
    iApply (wp_inc_build_occ_raw this idt.(id_ctrl).(ic_kp) inc_p 1 1 1 1 1 qir
              include_red idt.(id_kd).(kd_core).(kc_max_var)
              (elim_of_core idt.(id_kd).(kd_core)) idt.(id_kd).(kd_db) idt.(id_kd).(kd_occ) Q
              HN_b (kinv_db _ _ Hkinv0) (kinv_occ _ _ Hkinv0)
              with "[$Hst $Hk $Hkst $Hmv $Hdb $Hocc $Hinc Hctrl_r Horig Hprot Hqry Hscr Hcore_r Hheur Hwatch Hext HQ]").
    iIntros (rp o' Ho_post) "Hst Hk Hkst Hmv Hdb Hocc' Hinc Hrp".
    assert (Hkinv' : KernelInv (F_kernel_active idt)
                       {| kd_core := idt.(id_kd).(kd_core); kd_heur := idt.(id_kd).(kd_heur);
                          kd_db := idt.(id_kd).(kd_db); kd_watch := idt.(id_kd).(kd_watch);
                          kd_occ := o'; kd_ext := idt.(id_kd).(kd_ext) |}).
    { destruct Hkinv0 as [? ? ? ? ? ? [Hs_u Hs_a]]; constructor; simpl; try assumption;
        [exact (proj1 Ho_post) | constructor; unfold F_irred_of, ReasonInv in *; simpl in *; assumption]. }
    iApply ("HQ" $! rp o' with "[%] [Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hmv Hcore_r Hheur Hdb Hwatch Hocc' Hext] Hinc Hrp");
      [exact Ho_post|].
    iSplitL; [unfold inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame | iPureIntro].
    destruct Hact; constructor; cbv zeta; unfold F_irred_of in *; simpl in *; assumption.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.2.3 `IncrementalKernel::subst_equiv(int v, int repr_lit)`         *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_subst_equiv (this v_p repr_p : ptr) (qv qr : Qp)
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
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_prot).(ip_num_protected)  = idt.(id_prot).(ip_num_protected) /\
          idt'.(id_prot).(ip_irred_entailed) = idt.(id_prot).(ip_irred_entailed) /\
          idt'.(id_prot).(l_uvar)   = idt.(id_prot).(l_uvar) /\
          idt'.(id_prot).(l_frozen) = idt.(id_prot).(l_frozen) /\
          idt'.(id_prot).(l_prot)   = idt.(id_prot).(l_prot) /\
          idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_kd).(kd_core).(kc_unsat)   = false /\
          idt'.(id_kd).(kd_core).(kc_level)   = 0 /\
          (forall u : Z, elim_of_core idt'.(id_kd).(kd_core) u =
             if Z.eqb u v then true else elim_of_core c0 u) /\
          (forall q : Z, assign_of_core idt'.(id_kd).(kd_core) q = assign_of_core c0 q) /\
          idt'.(id_kd).(kd_db).(kdb_num_clauses) = idt.(id_kd).(kd_db).(kdb_num_clauses) /\
          idt'.(id_kd).(kd_db).(kdb_lits_cap)    = idt.(id_kd).(kd_db).(kdb_lits_cap) /\
          idt'.(id_kd).(kd_ext).(ke_num_ext)      = e0.(ke_num_ext) + 2 /\
          idt'.(id_kd).(kd_ext).(ke_ext_cap)      = e0.(ke_ext_cap) /\
          idt'.(id_kd).(kd_ext).(ke_num_ext_lits) = e0.(ke_num_ext_lits) + 4 /\
          idt'.(id_kd).(kd_ext).(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) |] -*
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
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold c0 db0 NC in Hcwf0.
    pose proof (kinv_heur _ _ Hkinv0) as Hhwf0; fold N c0 h0 in Hhwf0.
    pose proof (kinv_db   _ _ Hkinv0) as Hdb0;  fold N c0 db0 in Hdb0.
    pose proof (kinv_ext  _ _ Hkinv0) as Hewf0; fold N c0 e0 in Hewf0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b; change (c0.(kc_max_var)) with N in HN_b.
    pose proof (cwf_elim_bnd  _ _ Hcwf0) as Helim0_b; change (c0.(kc_max_var)) with N in Helim0_b.
    pose proof (cwf_len_velim _ _ Hcwf0) as Hlvel0; change (c0.(kc_max_var)) with N in Hlvel0.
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
    pose proof (cwf_unassigned_room NC c0 v Hcwf0 Hvv ltac:(replace (SatModel.lit_var v) with v by (unfold SatModel.lit_var; lia); exact Hel_v) Ha_v) as Hroom_v.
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
    fold N kp ip0 h0 db0 c0 e0.
    (* Local decls: `zero_idx`, `one_idx`, `one`, `neg_v`, `neg_repr`, `idx0`, `idx1` *)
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
    (* `if (idx0 < ext_ent_cap) { ext_entailed_buf[idx0] = one; }` *)
    set (le1 := if idx0 <? ip0.(ip_ext_ent_cap) then <[Z.to_nat idx0 := 1]> ip0.(l_ext_ent) else ip0.(l_ext_ent)).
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
      (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level))) **
      incOrigR this 1 idt.(id_orig) **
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
      incQueryR this 1 idt.(id_query) **
      incScratchR this 1 idt.(id_scratch) **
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
      dbR kp 1 db0 ** watchR kp 1 idt.(id_kd).(kd_watch) ** occR kp 1 idt.(id_kd).(kd_occ) ** extR kp 1 e0 **
      v_p |-> primR Tint qv$m (Vint v) ** repr_p |-> primR Tint qr$m (Vint repr_lit) **
      PostQ_se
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
    iIntros "(#Hmod0 & Haee & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Heecap & Hpee & Hctrl_r & Horig & Hnp & Hief & Hpu & Hpf & Hpp & Hpt & Hau & Haf & Hap & Hat & Hqry & Hscr & Hkst & Hcore & (Hconf & Hridx & Hnrest & Hnred & Hninp & Hrrem & Hbump & Hscnt & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Halb) & Hdb & Hwatch & Hocc & Hext & Hv & Hrepr & HQ)".
    assert (Hlee1 : Z.of_nat (length le1) = ip0.(ip_ext_ent_cap))
      by (unfold le1; destruct (idx0 <? ip_ext_ent_cap ip0); [rewrite length_insert |]; exact Hlee0).
    (* `if (idx1 < ext_ent_cap) { ext_entailed_buf[idx1] = one; }` *)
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
      (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level))) **
      incOrigR this 1 idt.(id_orig) **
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
      incQueryR this 1 idt.(id_query) **
      incScratchR this 1 idt.(id_scratch) **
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
      dbR kp 1 db0 ** watchR kp 1 idt.(id_kd).(kd_watch) ** occR kp 1 idt.(id_kd).(kd_occ) ** extR kp 1 e0 **
      v_p |-> primR Tint qv$m (Vint v) ** repr_p |-> primR Tint qr$m (Vint repr_lit) **
      PostQ_se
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
    iIntros "(#Hmod1 & Haee & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Heecap & Hpee & Hctrl_r & Horig & Hnp & Hief & Hpu & Hpf & Hpp & Hpt & Hau & Haf & Hap & Hat & Hqry & Hscr & Hkst & Hcore & (Hconf & Hridx & Hnrest & Hnred & Hninp & Hrrem & Hbump & Hscnt & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Halb) & Hdb & Hwatch & Hocc & Hext & Hv & Hrepr & HQ)".
    (* Push `(v, [v; -repr_lit])` then `(-v, [-v; repr_lit])`: *)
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
      by (unfold lb2, lb_b; rewrite !length_insert; exact Hllb0).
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
    (* `int ncl = k->num_clauses; int cid = 0;` *)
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
    (* Loop `while (cid < ncl)`: rewrite occurrences of `v` / `-v` in active clauses *)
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
         (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
          this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
          this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
          this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level))) **
         incOrigR this 1 idt.(id_orig) **
         incProtR this 1 ip' **
         incQueryR this 1 idt.(id_query) **
         incScratchR this 1 idt.(id_scratch) **
         kp |-> structR kernel_cls 1$m **
         coreR kp 1 c0 **
         heurR kp 1 h' **
         dbR kp 1 (db_replace_lits db0 lits_c) **
         watchR kp 1 idt.(id_kd).(kd_watch) **
         occR kp 1 idt.(id_kd).(kd_occ) **
         extR kp 1 e2 **
         v_p    |-> primR Tint qv$m (Vint v) **
         repr_p |-> primR Tint qr$m (Vint repr_lit) **
         PostQ_se)%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_sub (Z.to_nat NC)
              with "[Hcid Hncl Hi1 Hi0 Hnr Hnv Hone Ho1 Hz0 Hst Hk Hctrl_r Horig Hprot' Hqry Hscr Hkst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2 Hv Hrepr HQ]").
    - (* Base `cid = NC`: mark `var_elim_buf[v] = 1`, `eliminated_vars++` *)
      unfold Inv_sub, PostQ_se.
      iDestruct 1 as (cid lits_fin (Hc_eq & _ & Hllf & Hibf & Hsub_done & _))
        "(Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hctrl_r & Horig & Hprot' & Hqry & Hscr & Hkst & Hcore & Hheur' & Hdb' & Hwatch & Hocc & Hext2 & Hv & Hrepr & HQ)".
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
      { pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b; change (idt.(id_kd).(kd_core)) with c0 in Hal_b.
        assert (Hal0 : idt.(id_ctrl).(ic_assump_level) = 0) by lia.
        destruct (ext_entry_at_from_stk_cons e0 e1 v [v; -repr_lit] (proj1 Hne_b) Hne1 Hstk1)
          as [He1_idx0 He1_old].
        destruct (ext_entry_at_from_stk_cons e1 e2 (-v) [-v; repr_lit] ltac:(lia) Hne2
                    ltac:(rewrite Hstk2 -Hstk1; reflexivity))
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
          destruct (Z.eqb_spec u v) as [-> | _];
            [change (prot_fn_of (c0.(kc_max_var)) ip' v) with (prot_fn_of N idt.(id_prot) v) in Hpu_u; congruence |
             exact (Hp2 Hpu0 Hnu0 u Hu Hpu_u)].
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
      iApply ("HQ" $! rp idt'
                with "[%] [Hst Hk Hctrl_r Horig Hprot' Hqry Hscr Hkst Hmv Hku Hlvl Htsz Hprop Hevcnt Hpvals Hpvlel Hpvtr Hpvr Hpvph Hpve Hptr Hpct Hlvals Hlvlel Hlvtr Hlvr Hlvph Hlve Hltr Hlct Hheur' Hdb' Hwatch Hocc Hext2] Hv Hrepr Hrp").
      + exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj Hnu0 (conj Hlvl0 (conj Hel_c' (conj (fun _ => eq_refl)
                 (conj eq_refl (conj eq_refl
                 (conj (ltac:(rewrite Hne2 Hne1; lia)) (conj (eq_trans Hec2 Hec1)
                 (conj (ltac:(rewrite Hnel2 Hnel1; lia)) (eq_trans Helc2 Helc1)))))))))))))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact'.
    - (* Step `0 <= cid < NC`: *)
      intros rem_c'. unfold Inv_sub.
      iDestruct 1 as (cid lits_c (Hc_eq & Hc_b & Hll_c & Hibl_c & Hsub_lt & Hsub_ge))
        "(Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hctrl_r & Horig & Hprot' & Hqry & Hscr & Hkst & Hcore & Hheur' & Hdb_c & Hwatch & Hocc & Hext2 & Hv & Hrepr & HQ)".
      assert (Hcid_lt : 0 <= cid < NC) by lia.
      assert (Hcid_ib : int_bound cid)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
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
      + (* `garb == 0`: inner loop `idx_k = 0 .. len - 1` *)
        iIntros (Hg0) "Hgarb". apply bool_decide_eq_true in Hg0.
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
             (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
              this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
              this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
              this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level))) **
             incOrigR this 1 idt.(id_orig) **
             incProtR this 1 ip' **
             incQueryR this 1 idt.(id_query) **
             incScratchR this 1 idt.(id_scratch) **
             kp |-> structR kernel_cls 1$m **
             coreR kp 1 c0 **
             heurR kp 1 h' **
             dbR kp 1 (db_replace_lits db0 lits_k) **
             watchR kp 1 idt.(id_kd).(kd_watch) **
             occR kp 1 idt.(id_kd).(kd_occ) **
             extR kp 1 e2 **
             v_p    |-> primR Tint qv$m (Vint v) **
             repr_p |-> primR Tint qr$m (Vint repr_lit) **
             PostQ_se)%I).
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ik (Z.to_nat len)
                  with "[Hik Hlen Hoff Hgarb Hcid Hncl Hi1 Hi0 Hnr Hnv Hone Ho1 Hz0 Hst Hk Hctrl_r Horig Hprot' Hqry Hscr Hkst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2 Hv Hrepr HQ]").
        * (* Base `ik = len`: *)
          unfold Inv_ik.
          iDestruct 1 as (ik lits_k (Hik_eq & _ & Hll_k & Hibl_k & Hsl_k & Hout_k))
            "(Hik & Hlen & Hoff & Hgarb & Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hctrl_r & Horig & Hprot' & Hqry & Hscr & Hkst & Hcore & Hheur' & Hdb_k & Hwatch & Hocc & Hext2 & Hv & Hrepr & HQ)".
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
        * (* Step `0 <= ik < len`: *)
          intros rem_k'. unfold Inv_ik.
          iDestruct 1 as (ik lits_k (Hik_eq & Hik_b & Hll_k & Hibl_k & Hsl_k & Hout_k))
            "(Hik & Hlen & Hoff & Hgarb & Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hctrl_r & Horig & Hprot' & Hqry & Hscr & Hkst & Hcore & Hheur' & Hdb_k & Hwatch & Hocc & Hext2 & Hv & Hrepr & HQ)".
          assert (Hik_lt : 0 <= ik < len) by lia.
          assert (Hik_ib  : int_bound ik)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hik1_ib : int_bound (ik + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          iStep (wp_cmp_locals inc_tu _ Blt "idx_k"%pstring "len"%pstring ik_p len_p 1 1 ik len true)
            with "Hik Hlen";
            [reflexivity | reflexivity | exact Hik_ib | exact Hlen_ib | solve_cmp |].
          iIntros (ft_k Hft_k) "[Hik Hlen]". iExists true. iSplitR; [done|].
          set (pos_idx := off + ik).
          set (lit := z_nth db0.(l_db_lits) pos_idx 0).
          assert (Hlk_db0 : db0.(l_db_lits) !! Z.to_nat pos_idx = Some lit)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdb0); unfold pos_idx; lia).
          assert (Hlk_c : lits_c !! Z.to_nat pos_idx = Some lit).
          { assert (Hsl_lu : (z_slice lits_c off len) !! Z.to_nat ik = (clause_of_db db0 cid) !! Z.to_nat ik)
              by (rewrite Hsl_cid_eq; reflexivity).
            unfold clause_of_db, z_slice in Hsl_lu; fold off len in Hsl_lu.
            rewrite !lookup_take_lt in Hsl_lu; [|lia..].
            rewrite !lookup_drop in Hsl_lu.
            replace (Z.to_nat off + Z.to_nat ik)%nat with (Z.to_nat pos_idx) in Hsl_lu by lia.
            rewrite Hlk_db0 in Hsl_lu; exact Hsl_lu. }
          assert (Hlk_k : lits_k !! Z.to_nat pos_idx = Some lit)
            by (rewrite (Hout_k pos_idx ltac:(unfold pos_idx; lia) (or_intror ltac:(unfold pos_idx; lia))); exact Hlk_c).
          assert (Hib_lit : int_bound lit)
            by (eapply Forall_lookup_Z; [exact Hibl_c | exact Hlk_c]).
          assert (Hpos_ib : int_bound pos_idx) by (unfold pos_idx, int_bound, MAX_ARENA_CAP in *; lia).
          iStep (wp_decl_int_op_vars inc_tu _ "pos_idx"%pstring "off"%pstring "idx_k"%pstring Badd)
            with "Hoff Hik";
            [discriminate | discriminate | reflexivity | reflexivity |
             exact Hoff_ib | exact Hik_ib | exact Hpos_ib | reflexivity |].
          iIntros (pos_p) "Hoff Hik Hpos".
          iEval (unfold dbR) in "Hdb_k"; simpl.
          iDestruct "Hdb_k" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
          iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplits Hllits Hpos";
            [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k |].
          iIntros (lit_p) "Hk Hst Hkst Hplits Hllits Hpos Hlit".
          set (lits_next := <[Z.to_nat pos_idx := InprocessingModel.subst_lit v repr_lit lit]> lits_k).
          match goal with |- _ (wp_block _ ?rho_sl (_ :: ?ss_sl) ?K_sl) =>
            set (ρ_s := rho_sl); set (ss_s := ss_sl); set (K_s := K_sl)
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
            (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level))) **
            incOrigR this 1 idt.(id_orig) **
            incProtR this 1 ip' **
            incQueryR this 1 idt.(id_query) **
            incScratchR this 1 idt.(id_scratch) **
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
            watchR kp 1 idt.(id_kd).(kd_watch) **
            occR kp 1 idt.(id_kd).(kd_occ) **
            extR kp 1 e2 **
            v_p    |-> primR Tint qv$m (Vint v) **
            repr_p |-> primR Tint qr$m (Vint repr_lit) **
            PostQ_se
            |-- wp_block inc_tu ρ_s ss_s K_s).
          { unfold ρ_s, ss_s, K_s.
            iIntros "(Hllits & Hlit & Hpos & Hik & Hlen & Hoff & Hgarb & Hcid & Hncl & Hi1 & Hi0 & Hnr & Hnv & Hone & Ho1 & Hz0 & Hst & Hk & Hctrl_r & Horig & Hprot' & Hqry & Hscr & Hkst & Hcore & Hheur' & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem) & Hwatch & Hocc & Hext2 & Hv & Hrepr & HQ)".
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
                [apply Hout_k; lia | unfold pos_idx; lia]. }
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
                       with "[$Hlit $Hnv Hpos Hik Hlen Hoff Hgarb Hcid Hncl Hi1 Hi0 Hnr Hone Ho1 Hz0 Hst Hk Hctrl_r Horig Hprot' Hqry Hscr Hkst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2 Hv Hrepr HQ]");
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
        * (* Establish `Inv_ik`: *)
          unfold Inv_ik, dbR; simpl. iExists 0, lits_c; iFrame. iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Hll_c (conj Hibl_c
                   (conj (ltac:(rewrite !z_slice_0; reflexivity)) (fun _ _ _ => eq_refl)))))).
      + (* `garb != 0`: skip clause *)
        iIntros (Hgnz) "Hgarb". apply bool_decide_eq_false in Hgnz.
        iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
        iApply Kloop_elim_normal. iNext.
        unfold Inv_sub, dbR; simpl. iExists (cid + 1), lits_c; iFrame. iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj Hll_c (conj Hibl_c (conj _ _))))).
        * intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne_jc]; [unfold garb in Hgnz; congruence | exact (Hsub_lt j ltac:(lia) Hgj)].
        * intros j Hj Hgj; exact (Hsub_ge j ltac:(lia) Hgj).
    - (* Establish `Inv_sub`: *)
      unfold Inv_sub, dbR; simpl. iExists 0, db0.(l_db_lits); iFrame. iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj (dbwf_len_lits _ _ _ Hdb0)
               (conj (dbwf_ib_lits _ _ _ Hdb0) (conj (fun j Hj => ltac:(lia)) (fun _ _ _ => eq_refl)))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 5.2.4 `IncrementalKernel::simplify_root()`                          *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_simplify_root (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_occ)  = idt.(id_kd).(kd_occ) /\
          idt'.(id_kd).(kd_ext)  = idt.(id_kd).(kd_ext) /\
          (idt.(id_kd).(kd_core).(kc_unsat) = false ->
           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
           idt'.(id_ctrl).(ic_assump_level)  = 0) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = true ->
           idt'.(id_ctrl).(ic_perm_unsat) = true) /\
          (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
           idt'.(id_ctrl).(ic_perm_unsat)    = false /\
           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
           idt'.(id_ctrl).(ic_assump_level)  = 0 /\
           SimplifiedInv idt'.(id_kd) /\
           (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v =
                          elim_of_core idt.(id_kd).(kd_core) v) /\
           (forall cid : Z, 0 <= cid < idt'.(id_kd).(kd_db).(kdb_num_clauses) ->
              z_nth idt'.(id_kd).(kd_db).(l_cl_garb) cid 1 = 0 ->
              z_nth idt.(id_kd).(kd_db).(l_cl_garb)  cid 1 = 0 /\
              z_nth idt'.(id_kd).(kd_db).(l_cl_red)  cid 1 =
                z_nth idt.(id_kd).(kd_db).(l_cl_red) cid 1)) |] -*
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
    (* 1. `bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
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
      + simpl; refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj (fun Hbad => ltac:(congruence)) (conj (fun _ => eq_refl) (fun Hbad => ltac:(congruence)))))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u.
    - iIntros (Hku_f) "Hku0".
      assert (Hpu_f : idt.(id_ctrl).(ic_perm_unsat) = false).
      { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu_b; [|reflexivity].
        pose proof (iai_perm_sync _ _ _ _ Hact0 Hpu_b); congruence. }
      (* 2. `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); } assump_level = 0;` *)
      assert (Hclvl_ib : int_bound idt.(id_kd).(kd_core).(kc_level))
        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
      iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
      iAssert (coreR kp 1 idt.(id_kd).(kd_core)) with "[Hm Hku Hl Hcore_r]" as "Hcore".
      { unfold coreR; iFrame. }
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
        this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
        this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
        incOrigR this 1 idt.(id_orig) **
        incProtR this 1 idt.(id_prot) **
        incQueryR this 1 idt.(id_query) **
        incScratchR this 1 idt.(id_scratch) **
        kp |-> structR kernel_cls 1$m **
        coreR kp 1 c1 **
        heurR kp 1 idt.(id_kd).(kd_heur) **
        dbR kp 1 idt.(id_kd).(kd_db) **
        watchR kp 1 idt.(id_kd).(kd_watch) **
        occR kp 1 idt.(id_kd).(kd_occ) **
        extR kp 1 idt.(id_kd).(kd_ext) **
        PostQ_sr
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
      iIntros "(#Hmod1 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore1 & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
      (* `assump_level = 0;` *)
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
      (* 3. `int c0 = k->propagate(); if (c0 >= 0) { k->unsat = true; perm_unsat = true; return; }` *)
      iStep wp_decl_k_propagate with "Hmod1 Hk Hst Hraw1";
        [reflexivity | exact Hkinv1 | exact Hku1 |].
      iIntros (c0_p c0_v kd2 (Hinv2 & Hmv2 & Hnu2 & Hlvl2 & _ & _ & Hel2 & Hh2 & Ho2 & He2 & Hperm2 & _ & Heq_irr2 & _ & Hc0_cases))
        "Hk Hst Hraw2 Hc0".
      rewrite Hmv1 in Hmv2; rewrite Hlvl1 in Hlvl2.
      destruct Hperm2 as (Hnc2 & _ & _ & _ & _ & _ & Hred2 & Hgarb2 & _); fold NC in Hnc2.
      pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db _ _ Hinv2)) as Hnc2_b.
      pose proof (dbwf_ccap_bnd _ _ _ (kinv_db _ _ Hinv2)) as Hcc2_b.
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
        unfold PostQ_sr.
        iApply ("HQ" $! rp (idt_set_both_unsat idt1 idt.(id_scratch) kd2)
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hc_r2 Hk_r2] Hrp").
        * simpl; refine (conj Hmv2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj Hh2 (conj Ho2 (conj He2 (conj (fun _ => conj Hlvl2 eq_refl)
                   (conj (fun _ => eq_refl) (fun Hbad => ltac:(discriminate)))))))))))).
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u2.
      + iIntros (Hc0_lt) "Hc0". apply bool_decide_eq_false in Hc0_lt.
        destruct Hc0_cases as [[_ Hprop2] | [Hbad _]]; [|lia].
        (* 4. `int one = 1; bool changed = true; int mv = k->max_var; int max_rounds = mv + 1; int round = 0;` *)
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
        (* Outer fixpoint loop: `while (changed)` *)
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
                kd_r.(kd_db).(l_cl_red)        = idt.(id_kd).(kd_db).(l_cl_red) /\
                (forall j : Z, 0 <= j < NC ->
                   z_nth kd_r.(kd_db).(l_cl_garb) j 1 = 0 ->
                   z_nth idt.(id_kd).(kd_db).(l_cl_garb) j 1 = 0) /\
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
             this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
             this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
             incOrigR this 1 idt.(id_orig) **
             incProtR this 1 idt.(id_prot) **
             incQueryR this 1 idt.(id_query) **
             incScratchR this 1 idt.(id_scratch) **
             kernel_rawR kp 1 kd_r **
             PostQ_sr)%I).
        iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_rnd (Z.to_nat (N + 1))
                  with "[Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hraw2 HQ]").
        * (* Base `rem_r = 0`: `k->rebuild_watches();` *)
          unfold I_rnd, PostQ_sr.
          iDestruct 1 as (kd_r ch_b round (Hinv_r & Heq_r & Hmv_r & Hnu_r & Hlvl_r & _ & Hel_r & Hh_r & Ho_r & He_r & Hnc_r & Hred_r & Hgarb_r & _ & _ & Hsimp_r & Hr0 & _))
            "(#Hm_r & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hraw_r & HQ)".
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
          destruct Hperm_f as (Hnc_f & Hcc_f & _ & Hlc_f & _ & _ & Hr_f & Hg_f & _).
          set (kd_fin := {| kd_core := kd_r.(kd_core); kd_heur := kd_r.(kd_heur);
                            kd_db := db_f; kd_watch := w_f;
                            kd_occ := kd_r.(kd_occ); kd_ext := kd_r.(kd_ext) |}).
          assert (HF_fin : F_irred_of kd_fin = F_irred_of kd_r)
            by (unfold F_irred_of; simpl; rewrite Hirr_f; reflexivity).
          assert (Hinv_fin : KernelInv (F_kernel_active idt1) kd_fin).
          { pose proof (kinv_core _ _ Hinv_r) as Hcwf_r.
            rewrite -Hnc_f in Hcwf_r, Hwwf_f.
            constructor; simpl;
              [exact Hcwf_r | exact (kinv_heur _ _ Hinv_r) | exact Hdb_f |
               exact Hwwf_f | rewrite Hcc_f Hlc_f; exact (kinv_occ _ _ Hinv_r) | exact (kinv_ext _ _ Hinv_r) |].
            constructor; simpl.
            - exact (ksi_unsat _ _ (kinv_sem _ _ Hinv_r)).
            - intros _; destruct (ksi_active _ _ (kinv_sem _ _ Hinv_r) Hnu_r) as [Hpre_r [Hent_r _]].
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
          -- simpl; refine (conj Hmv_r (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj Hh_r (conj Ho_r (conj He_r
                     (conj (fun _ => conj Hlvl_r eq_refl) (conj (fun Hbad => ltac:(congruence)) _)))))))))).
             intros _; refine (conj eq_refl (conj Hlvl_r (conj eq_refl (conj _ (conj Hel_r _))))).
             ++ destruct Hsi_r as (Hs1 & Hs2 & Hs3).
                refine (conj Hs1 (conj Hs2 _)).
                intros j Hj Hgj; simpl in Hj, Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj;
                  rewrite (Hcl_f j Hj); exact (Hs3 j Hj Hgj).
             ++ intros j Hj Hgj; rewrite Hnc_f Hnc_r in Hj; rewrite Hg_f in Hgj; rewrite Hr_f Hred_r;
                  exact (conj (Hgarb_r j Hj Hgj) eq_refl).
          -- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_fin.
        * (* Step `rem_r = S rem_r'`: *)
          intros rem_r'. unfold I_rnd.
          iDestruct 1 as (kd_r ch_b round (Hinv_r & Heq_r & Hmv_r & Hnu_r & Hlvl_r & Hprop_r & Hel_r & Hh_r & Ho_r & He_r & Hnc_r & Hred_r & Hgarb_r & Hrnd_b & Hch_tsz & Hsimp_r & _ & Hrem_r))
            "(#Hm_r & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hraw_r & HQ)".
          iStep (wp_op_local_bool_only inc_tu _ "changed"%pstring ch_p 1 ch_b) with "Hch"; [reflexivity|].
          iIntros (ft_r Hft_r) "Hch".
          destruct ch_b.
          -- (* `changed == true`: *)
             iExists true. iSplitR; [done|].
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
                     kd_c.(kd_db).(l_cl_red)        = idt.(id_kd).(kd_db).(l_cl_red) /\
                     (forall j : Z, 0 <= j < NC ->
                        z_nth kd_c.(kd_db).(l_cl_garb) j 1 = 0 ->
                        z_nth idt.(id_kd).(kd_db).(l_cl_garb) j 1 = 0) /\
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
                  this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
                  this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                  this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
                  this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                  incOrigR this 1 idt.(id_orig) **
                  incProtR this 1 idt.(id_prot) **
                  incQueryR this 1 idt.(id_query) **
                  incScratchR this 1 idt.(id_scratch) **
                  kernel_rawR kp 1 kd_c **
                  PostQ_sr)%I).
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_cid (Z.to_nat NC)
                       with "[Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hraw_r HQ]").
             ++ (* Base `cid = NC`: *)
                unfold I_cid.
                iDestruct 1 as (kd_c cid ch_c (Hc_eq & _ & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hel_c & Hh_c & Ho_c & He_c & Hnc_c & Hred_c & Hgarb_c & Htsz_ge & Hch_true & Hch_false))
                  "(#Hm_c & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hraw_c & HQ)".
                replace cid with NC in * by lia.
                iStep (wp_cmp_locals inc_tu _ Blt "cid"%pstring "ncl"%pstring cid_p ncl_p 1 1 NC NC false)
                  with "Hcid Hncl";
                  [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
                iIntros (ft_c Hft_c) "[Hcid Hncl]". iSplitR; [done|].
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ ch_c (ch_p |-> primR Tbool 1$m (Vbool ch_c)))
                  with "Hch";
                  [intros ?; apply wp_op_local_bool_only; reflexivity |].
                iSplit.
                ** (* `changed == true`: `k->rebuild_watches(); int c1 = k->propagate(); if (c1 >= 0) ...` *)
                   iIntros (Hch_t) "Hch"; subst ch_c.
                   pose proof (Hch_true eq_refl) as Htsz_inc.
                   iEval (unfold kernel_rawR, coreR) in "Hraw_c".
                   iDestruct "Hraw_c" as "(Hkst & (Hm & Hcore_c) & Hheur & Hdb & Hwatch & Hocc & Hext)".
                   iStep wp_stmt_k_rebuild_watches with "Hm_c Hk Hst Hkst Hm Hdb Hwatch";
                     [reflexivity | rewrite Hmv_c; exact HN_b | exact (kinv_db _ _ Hinv_c) |
                      exact (WatchWF_to_raw _ _ _ (kinv_watch _ _ Hinv_c)) |].
                   iIntros (db_rw w_rw (Hdb_rw & Hperm_rw & Hirr_rw & Hcl_rw & Hwwf_rw))
                     "Hk Hst Hkst Hm Hdb_rw Hw_rw".
                   destruct Hperm_rw as (Hnc_rw & Hcc_rw & _ & Hlc_rw & _ & _ & Hr_rw & Hg_rw & _).
                   set (kd_rw := {| kd_core := kd_c.(kd_core); kd_heur := kd_c.(kd_heur);
                                    kd_db := db_rw; kd_watch := w_rw;
                                    kd_occ := kd_c.(kd_occ); kd_ext := kd_c.(kd_ext) |}).
                   assert (HF_rw : F_irred_of kd_rw = F_irred_of kd_c)
                     by (unfold F_irred_of; simpl; rewrite Hirr_rw; reflexivity).
                   assert (Hinv_rw : KernelInv (F_kernel_active idt1) kd_rw).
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
                   destruct Hperm_p as (Hnc_p & _ & _ & _ & _ & _ & Hred_p & Hgarb_p & _).
                   simpl in Hmv_p, Hlvl_p, Htsz_p, Hel_p, Hh_p, Ho_p, He_p, Hnc_p, Hred_p, Hgarb_p.
                   rewrite Hmv_c in Hmv_p; rewrite Hlvl_c in Hlvl_p;
                     rewrite Hh_c in Hh_p; rewrite Ho_c in Ho_p; rewrite He_c in He_p;
                     rewrite Hnc_rw Hnc_c in Hnc_p; rewrite Hr_rw Hred_c in Hred_p.
                   assert (Hib_c1 : int_bound c1_v)
                     by (destruct Hc1_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                   iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (c1_v >= 0))
                             (c1_p |-> primR Tint 1$m (Vint c1_v)))
                     with "Hc1";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_c1 | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- (* `c1 >= 0`: UNSAT *)
                       iIntros (Hc1_ge) "Hc1". apply bool_decide_eq_true in Hc1_ge.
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
                       unfold PostQ_sr.
                       iApply ("HQ" $! rp (idt_set_both_unsat idt1 idt.(id_scratch) kd_p)
                                 with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hc_rp Hk_rp] Hrp").
                       +++ simpl; refine (conj Hmv_p (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                    (conj Hh_p (conj Ho_p (conj He_p (conj (fun _ => conj Hlvl_p eq_refl)
                                    (conj (fun _ => eq_refl) (fun Hbad => ltac:(discriminate)))))))))))).
                       +++ unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_up.
                   --- (* `c1 < 0`: continue outer loop *)
                       iIntros (Hc1_lt) "Hc1". apply bool_decide_eq_false in Hc1_lt.
                       destruct Hc1_cases as [[_ Hprop_p] | [Hbad _]]; [|lia].
                       pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv_p)) as Htsz_pb; rewrite Hmv_p in Htsz_pb.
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
                                (conj Hh_p (conj Ho_p (conj He_p (conj Hnc_p (conj Hred_p (conj _ _))))))))))))).
                       +++ intros V; rewrite HF_rw in Heq_p; exact (iff_trans (Heq_c V) (Heq_p V)).
                       +++ intros j Hj Hgj; rewrite Hgarb_p Hg_rw in Hgj; exact (Hgarb_c j Hj Hgj).
                       +++ split; [lia | split; [intros _; lia | split; [intros Hbad; discriminate |
                             split; [intros ->; lia | lia]]]].
                ** (* `changed == false`: fixed point reached! *)
                   iIntros (Hch_f) "Hch"; subst ch_c.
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
                            (conj Hel_c (conj Hh_c (conj Ho_c (conj He_c (conj Hnc_c (conj Hred_c (conj Hgarb_c _))))))))))))).
                   split; [lia | split; [intros Hbad; discriminate |
                     split; [intros _; exact Hsimp_c | split; [intros _; reflexivity | lia]]]].
             ++ (* Step `0 <= cid < NC` of `I_cid`: *)
                intros rem_c'. unfold I_cid.
                iDestruct 1 as (kd_c cid ch_c (Hc_eq & Hc_b & Hinv_c & Heq_c & Hmv_c & Hnu_c & Hlvl_c & Hel_c & Hh_c & Ho_c & He_c & Hnc_c & Hred_c & Hgarb_c & Htsz_ge & Hch_true & Hch_false))
                  "(#Hm_c & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hraw_c & HQ)".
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
                pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf_c) as Hnc_b_c.
                pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_c) as Hcc_b_c.
                pose proof (dbwf_len_garb _ _ _ Hdbwf_c) as Hlg_b_c.
                set (garb := z_nth db_c.(l_cl_garb) cid 1).
                assert (Hlk_garb : db_c.(l_cl_garb) !! Z.to_nat cid = Some garb)
                  by (apply lookup_lt_z_nth; lia).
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
                ** (* `garb == 0`: *)
                   iIntros (Hg_cond) "Hgarb". apply bool_decide_eq_true in Hg_cond.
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
                        this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
                        this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                        this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
                        this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                        incOrigR this 1 idt.(id_orig) **
                        incProtR this 1 idt.(id_prot) **
                        incQueryR this 1 idt.(id_query) **
                        incScratchR this 1 idt.(id_scratch) **
                        kp |-> structR kernel_cls 1$m **
                        coreR kp 1 c_c ** heurR kp 1 kd_c.(kd_heur) **
                        dbR kp 1 (db_replace_lits db_c lits_k) **
                        watchR kp 1 kd_c.(kd_watch) ** occR kp 1 kd_c.(kd_occ) ** extR kp 1 kd_c.(kd_ext) **
                        PostQ_sr)%I).
                   iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_k (Z.to_nat len)
                             with "[Hik Hwk Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
                   --- (* Base `ik = len`: *)
                       unfold I_k.
                       iDestruct 1 as (ik wk drop_b lits_fin (Hk_eq & _ & Hwk_b & Hllits_f & Hiblits_f & Hout_f & Hfor_f & Hnd_f & Hdrop_wit))
                         "(#Hm_k & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore & Hheur & Hdb_f & Hwatch & Hocc & Hext & HQ)".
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
                         kd_next.(kd_db).(l_cl_red)        = idt.(id_kd).(kd_db).(l_cl_red) ->
                         (forall j : Z, 0 <= j < NC ->
                            z_nth kd_next.(kd_db).(l_cl_garb) j 1 = 0 ->
                            z_nth idt.(id_kd).(kd_db).(l_cl_garb) j 1 = 0) ->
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
                         this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
                         this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                         this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
                         this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                         incOrigR this 1 idt.(id_orig) **
                         incProtR this 1 idt.(id_prot) **
                         incQueryR this 1 idt.(id_query) **
                         incScratchR this 1 idt.(id_scratch) **
                         kernel_rawR kp 1 kd_next ** PostQ_sr
                         |-- wp_block inc_tu ρ_fc0 [] K_fc0).
                       { unfold ρ_fc0, K_fc0.
                         intros kd_n ch_n wk_f Hinv_n Heq_n Hmv_n Hnu_n Hlvl_n Hel_n Hh_n Ho_n He_n Hnc_n Hred_n Hgarb_n Htsz_n Hcht_n Hchf_n.
                         iIntros "(#Hm_n & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hraw_n & HQ)".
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
                                  (conj Hh_n (conj Ho_n (conj He_n (conj Hnc_n (conj Hred_n
                                  (conj Hgarb_n (conj Htsz_n (conj Hcht_n Hchf_n)))))))))))))))). }
                       iEval (unfold dbR) in "Hdb_f"; simpl.
                       iDestruct "Hdb_f" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                       iStep (wp_block_if_elif_r_inc _ _ _ _ [] _ drop_b
                                 (drop_p |-> primR Tbool 1$m (Vbool drop_b)))
                         with "Hdrop";
                         [intros ?; apply wp_op_local_bool_only; reflexivity |].
                       iSplit.
                       +++ (* `drop_clause == true`: `k->cl_garb[cid] = one;` *)
                           iIntros (Hdrop_t) "Hdrop".
                           destruct (inc_drop_compacted_clause_preserves_inv (F_kernel_active idt1) kd_c cid lits_fin
                                       Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hllits_f Hiblits_f Hout_len (Hdrop_wit Hdrop_t))
                             as [Hinv_dr [Heq_dr Hact_dr]].
                           iStep wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone";
                             [reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |].
                           iIntros "Hk Hst Hkst Hpgarb Hlgarb Hcid Hone".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iApply (Hfinish_cid _ ch_c wk Hinv_dr (fun V => iff_trans (Heq_c V) (Heq_dr V))
                                     Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Hred_c).
                           *** intros j Hj Hg_j'; rewrite -Hnc_c in Hj; destruct (Hact_dr j Hj Hg_j') as [_ [Hg_j _]]; exact (Hgarb_c j ltac:(lia) Hg_j).
                           *** exact Htsz_ge.
                           *** exact Hch_true.
                           *** intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev].
                               split; [exact Hc_eq_r|].
                               intros j Hj Hg_j'; destruct (Hact_dr j ltac:(unfold db_c in *; lia) Hg_j') as [Hne_jc [Hg_j Hcl_eq]].
                               rewrite Hcl_eq; exact (Hall_prev j ltac:(lia) Hg_j).
                           *** unfold kernel_rawR, dbR; simpl; iFrame "∗ #".
                       +++ (* `drop_clause == false`: *)
                           iIntros (Hdrop_f) "Hdrop".
                           destruct (Hnd_f Hdrop_f) as [Hnd_wk Hcov_wk].
                           destruct (ksi_active _ _ (kinv_sem _ _ Hinv_c) Hnu_c) as [_ [Hdb_ent_c _]].
                           assert (Hent_wk : SatModel.entails (F_irred_of kd_c) (z_slice lits_fin off wk)).
                           { intros V HV.
                             unfold F_irred_of, SatModel.sat_cnf in HV.
                             pose proof (proj1 (Forall_app _ _ _) HV) as [HV_u _].
                             pose proof (Hdb_ent_c cid Hcid_c Hg_cond V HV) as Hsat_orig.
                             unfold SatModel.sat_clause in Hsat_orig |- *; rewrite !List.Exists_exists in Hsat_orig |- *.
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
                                     with "[$Hwk Hik Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]");
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hwk_ib | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           *** (* `write_k == 0`: `k->unsat = true; perm_unsat = true; return;` *)
                               iIntros (Hwk_0) "Hwk". apply bool_decide_eq_true in Hwk_0; subst wk.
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
                               unfold PostQ_sr.
                               iApply ("HQ" $! rp (idt_set_both_unsat idt1 idt.(id_scratch) kd_c)
                                         with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hc_rc Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext] Hrp").
                               ---- simpl; refine (conj Hmv_c (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                             (conj Hh_c (conj Ho_c (conj He_c (conj (fun _ => conj Hlvl_c eq_refl)
                                             (conj (fun _ => eq_refl) (fun Hbad => ltac:(discriminate)))))))))))).
                               ---- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR, dbR; simpl; iFrame; iPureIntro; exact Hact_uc.
                           *** (* `write_k >= 1`: check `write_k == 1` vs `write_k >= 2` *)
                               iIntros (Hwk_nz) "Hwk". apply bool_decide_eq_false in Hwk_nz.
                               iApply (wp_if_seq_r_inc _ _ _ _ [] _ (bool_decide (wk = 1))
                                         (wk_p |-> primR Tint 1$m (Vint wk))
                                         with "[$Hwk Hik Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]");
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hwk_ib | exact int_bound_1 | solve_cmp] |].
                               iSplit.
                               ---- (* `write_k == 1`: assign unit `u = k->db_lits[off]`, mark `cl_garb[cid] = 1` *)
                                    iIntros (Hwk_1) "Hwk". apply bool_decide_eq_true in Hwk_1; subst wk.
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
                                              Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Hred_c);
                                      [intros j Hj Hg_j'; rewrite -Hnc_c in Hj; destruct (Hact_u j Hj Hg_j') as [_ [Hg_j _]]; exact (Hgarb_c j ltac:(lia) Hg_j) |
                                       simpl; unfold c_c in *; lia | intros _; simpl; unfold c_c in *; lia | intros Hbad; discriminate |
                                       unfold kernel_rawR, dbR; simpl; iFrame "∗ #"].
                               ---- (* `2 <= write_k <= len`: `k->cl_len[cid] = write_k;` *)
                                    iIntros (Hwk_ne1) "Hwk". apply bool_decide_eq_false in Hwk_ne1.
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
                                              Hmv_c Hnu_c Hlvl_c Hel_c Hh_c Ho_c He_c Hnc_c Hred_c Hgarb_c Htsz_ge Hch_true).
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
                                              rewrite (Hcl_oth_sh j ltac:(unfold db_c in *; lia) Hne_jc Hg_j); exact (Hall_prev j ltac:(lia) Hg_j).
                                    ++++ unfold kernel_rawR, dbR; simpl; iFrame "∗ #".
                   --- (* Step `0 <= ik < len` of `I_k`: *)
                       intros rem_k'. unfold I_k.
                       iDestruct 1 as (ik wk drop_b lits_k (Hk_eq & Hk_b & Hwk_b & Hllits_k & Hiblits_k & Hout_k & Hfor_k & Hnd_k & Hdrop_wit))
                         "(#Hm_k & Hik & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore & Hheur & Hdb_k & Hwatch & Hocc & Hext & HQ)".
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
                       +++ (* `lv > 0`: *)
                           iIntros (Hlv_gt) "Hlv". apply bool_decide_eq_true in Hlv_gt.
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
                       +++ (* `lv <= 0`: `else if (lv == 0)` *)
                           iIntros (Hlv_le) "Hlv". apply bool_decide_eq_false in Hlv_le.
                           iApply (wp_if_then_r_inc _ _ _ _ _ (bool_decide (lv = 0))
                                     (lv_p |-> primR Tint 1$m (Vint lv))
                                     with "[$Hlv Hik Hwk Hdrop Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hsrc Hlit HQ]");
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_lv | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           *** (* `lv == 0`: scan `m = 0 .. write_k - 1` for `-lit` or `lit` *)
                               iIntros (Hlv_0) "Hlv". apply bool_decide_eq_true in Hlv_0.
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
                                  this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
                                  this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
                                  this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
                                  this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint 0) **
                                  incOrigR this 1 idt.(id_orig) **
                                  incProtR this 1 idt.(id_prot) **
                                  incQueryR this 1 idt.(id_query) **
                                  incScratchR this 1 idt.(id_scratch) **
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
                                       (drop_m = false ->
                                        drop_b = false /\
                                        forall j : Z, 0 <= j < m_idx -> z_nth lits_k (off + j) 0 <> -lit) /\
                                       (dup_b = true <->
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
                                         with "[Hm_loc Hnlit Hdup Hdrop Hlv Hlit Hsrc Hik Hwk Hlen Hoff Hgarb Hcid Hncl Hrnd Hmr Hmv_l Hch Hone Hc0 Hclvl Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
                               ---- (* Base `m_idx = wk`: *)
                                    unfold I_m, OutF_m.
                                    iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & _ & Hdrm_t & Hdrm_f & Hdup_iff))
                                      "(#Hm_m & Hm_loc & Hnlit & Hdup & Hdrop & Hlit & Hwk & Hoff & Hst & Hk & Hkst & Hplits & Hllits & Hlv & Hsrc & Hik & Hlen & Hgarb & Hcid & Hncl & Hrnd & Hmr & Hmv_l & Hch & Hone & Hc0 & Hclvl & Hku0 & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch & Hocc & Hext & HQ)".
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
                                    ++++ (* `!dup`: write `lit` to `db_lits[off + wk]` *)
                                         iIntros (Hndup) "Hdup".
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
                                    ++++ (* `dup == true`: *)
                                         iIntros (Hndup) "Hdup".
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
                               ---- (* Step `0 <= m_idx < wk` of `I_m`: *)
                                    intros rem_m'. unfold I_m.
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
                                                                   [exact Hb0 | intros j Hj; destruct (Z.eq_dec j m_idx) as [-> | Hne_jm];
                                                                                  [exact Hne_pnl | exact (Hn0 j ltac:(lia))]]))).
                                         iFrame "∗ #".
                               ---- (* Establish `I_m`: *)
                                    unfold I_m, OutF_m; iExists 0, false, drop_b; iFrame "∗ #"; iPureIntro.
                                    split; [lia | split; [lia | split; [exact Hdrop_wit | split]]].
                                    ++++ intros Hdr0; split; [exact Hdr0 | intros j Hj; lia].
                                    ++++ split; [intros Hb; discriminate | intros [j [Hj _]]; lia].
                           *** (* `lv < 0`: falsified at level 0 -> skip literal *)
                               iIntros (Hlv_nz) "Hlv". apply bool_decide_eq_false in Hlv_nz.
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
                   --- (* Establish `I_k`: *)
                       unfold I_k, dbR; simpl. iExists 0, 0, false, orig_lits; iFrame "∗ #"; iPureIntro.
                       refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllits_c (conj (dbwf_ib_lits _ _ _ Hdbwf_c)
                                (conj (fun _ _ _ => eq_refl) (conj (ltac:(rewrite z_slice_0; constructor))
                                (conj _ (fun Hb => ltac:(discriminate)))))))))).
                       intros _; rewrite !z_slice_0; split; [constructor | intros x []].
                ** (* `garb != 0`: *)
                   iIntros (Hgnz) "Hgarb". apply bool_decide_eq_false in Hgnz.
                   iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd) with "Hcid";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |];
                     iIntros "Hcid".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
                   iApply Kloop_elim_normal. iNext.
                   unfold I_cid, kernel_rawR, dbR; iExists kd_c, (cid + 1), ch_c; iFrame "∗ #"; iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_c (conj Heq_c (conj Hmv_c (conj Hnu_c
                            (conj Hlvl_c (conj Hel_c (conj Hh_c (conj Ho_c (conj He_c
                            (conj Hnc_c (conj Hred_c (conj Hgarb_c (conj Htsz_ge (conj Hch_true _)))))))))))))))).
                   intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev]; split; [exact Hc_eq_r|].
                   intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne_jc]; [unfold garb, db_c in *; congruence | exact (Hall_prev j ltac:(lia) Hgj)].
             ++ (* Establish `I_cid`: *)
                unfold I_cid; iExists kd_r, 0, false; iFrame "∗ #"; iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_r (conj Heq_r (conj Hmv_r (conj Hnu_r
                         (conj Hlvl_r (conj Hel_r (conj Hh_r (conj Ho_r (conj He_r
                         (conj Hnc_r (conj Hred_r (conj Hgarb_r (conj ltac:(lia)
                         (conj (fun Hb => ltac:(discriminate)) (fun _ => conj eq_refl (fun j Hj => ltac:(lia))))))))))))))))))).
          -- (* `changed == false` in `S rem_r'` (early fixed point): *)
             iExists false. iSplitR; [done|].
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
             destruct Hperm_f as (Hnc_f & Hcc_f & _ & Hlc_f & _ & _ & Hr_f & Hg_f & _).
             set (kd_fin := {| kd_core := kd_r.(kd_core); kd_heur := kd_r.(kd_heur);
                               kd_db := db_f; kd_watch := w_f;
                               kd_occ := kd_r.(kd_occ); kd_ext := kd_r.(kd_ext) |}).
             assert (HF_fin : F_irred_of kd_fin = F_irred_of kd_r)
               by (unfold F_irred_of; simpl; rewrite Hirr_f; reflexivity).
             assert (Hinv_fin : KernelInv (F_kernel_active idt1) kd_fin).
             { pose proof (kinv_core _ _ Hinv_r) as Hcwf_r; rewrite -Hnc_f in Hcwf_r, Hwwf_f.
               constructor; simpl;
                 [exact Hcwf_r | exact (kinv_heur _ _ Hinv_r) | exact Hdb_f |
                  exact Hwwf_f | rewrite Hcc_f Hlc_f; exact (kinv_occ _ _ Hinv_r) | exact (kinv_ext _ _ Hinv_r) |].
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
             unfold PostQ_sr.
             iApply ("HQ" $! rp (idt_update_kd_sc idt1 idt.(id_scratch) kd_fin)
                       with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hcore_r Hheur Hdb_f Hw_f Hocc Hext] Hrp").
             ++ simpl; refine (conj Hmv_r (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                        (conj Hh_r (conj Ho_r (conj He_r
                        (conj (fun _ => conj Hlvl_r eq_refl) (conj (fun Hbad => ltac:(congruence)) _)))))))))).
                intros _; refine (conj eq_refl (conj Hlvl_r (conj eq_refl (conj _ (conj Hel_r _))))).
                ** destruct Hsi_r as (Hs1 & Hs2 & Hs3).
                   refine (conj Hs1 (conj Hs2 _)).
                   intros j Hj Hgj; simpl in Hj, Hgj; rewrite Hnc_f in Hj; rewrite Hg_f in Hgj;
                     rewrite (Hcl_f j Hj); exact (Hs3 j Hj Hgj).
                ** intros j Hj Hgj; rewrite Hnc_f Hnc_r in Hj; rewrite Hg_f in Hgj; rewrite Hr_f Hred_r;
                     exact (conj (Hgarb_r j Hj Hgj) eq_refl).
             ++ unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_fin.
        * (* Establish `I_rnd` at `round = 0`, `kd2`: *)
          unfold I_rnd; iExists kd2, true, 0; iFrame "∗ #"; iPureIntro.
          pose proof (cwf_tsz_bnd _ _ (kinv_core _ _ Hinv2)) as Htsz2_b.
          refine (conj Hinv2 (conj Heq_irr2 (conj Hmv2 (conj Hnu2 (conj Hlvl2 (conj Hprop2
                   (conj (fun v => eq_trans (Hel2 v) (Hel1 v))
                   (conj Hh2 (conj Ho2 (conj He2 (conj Hnc2 (conj Hred2 (conj _ _))))))))))))).
          -- intros j Hj Hgj; rewrite Hgarb2 in Hgj; exact Hgj.
          -- split; [lia | split; [intros _; lia | split; [intros Hbad; discriminate |
               split; [intros Hb; exfalso; lia | lia]]]].
  Qed.

End IncSharedPassMethods.

(* ========================================================================== *)
(** ** 5.3 Pure Mathematical Helpers for `restore_and_sync()`                 *)
(* ========================================================================== *)

Definition tainted_fn_list (N : Z) (lt : list Z) (v : Z) : bool :=
  (1 <=? v) && (v <=? N) && negb (Z.eqb (z_nth lt v 0) 0).

Definition prot_fn_list (N : Z) (lp : list Z) (v : Z) : bool :=
  (1 <=? v) && (v <=? N) && negb (Z.eqb (z_nth lp v 0) 0).

Definition count_nz_upto (xs : list Z) (hi : nat) : nat :=
  length (filter (fun vn => negb (Z.eqb (z_nth xs (Z.of_nat vn) 0) 0)) (seq 1 hi)).

Lemma count_nz_upto_0 (xs : list Z) :
  count_nz_upto xs 0 = 0%nat.
Proof. reflexivity. Qed.

Lemma count_nz_upto_S (xs : list Z) (k : nat) :
  count_nz_upto xs (S k) =
  (count_nz_upto xs k +
   if negb (Z.eqb (z_nth xs (Z.of_nat (S k)) 0) 0) then 1 else 0)%nat.
Proof.
  unfold count_nz_upto.
  rewrite seq_S_end filter_app length_app /=.
  replace (1 + k)%nat with (S k) by lia.
  destruct (negb (z_nth xs (Z.of_nat (S k)) 0 =? 0)); simpl; lia.
Qed.

Lemma count_nz_upto_le (xs : list Z) (hi : nat) :
  (count_nz_upto xs hi <= hi)%nat.
Proof.
  induction hi as [|k IH]; [rewrite count_nz_upto_0; lia|].
  rewrite count_nz_upto_S.
  destruct (negb (z_nth xs (Z.of_nat (S k)) 0 =? 0)); lia.
Qed.

Lemma count_nz_upto_zero_iff (N : Z) (xs : list Z) :
  0 <= N ->
  count_nz_upto xs (Z.to_nat N) = 0%nat ->
  forall v : Z, prot_fn_list N xs v = false.
Proof.
  intros HN Hcnt0 v.
  unfold prot_fn_list.
  destruct ((1 <=? v) && (v <=? N)) eqn:Hb; [|reflexivity]; simpl.
  apply andb_true_iff in Hb as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
  destruct (negb (z_nth xs v 0 =? 0)) eqn:Hnz; [|reflexivity].
  exfalso.
  assert (Hin : In (Z.to_nat v)
    (filter (fun vn => negb (z_nth xs (Z.of_nat vn) 0 =? 0)) (seq 1 (Z.to_nat N)))).
  { apply filter_In; split; [apply in_seq; lia | replace (Z.of_nat (Z.to_nat v)) with v by lia; exact Hnz]. }
  unfold count_nz_upto in Hcnt0.
  destruct (filter (fun vn => negb (z_nth xs (Z.of_nat vn) 0 =? 0)) (seq 1 (Z.to_nat N)));
    [inversion Hin | discriminate].
Qed.

Lemma count_nz_upto_set_1 (N : Z) (xs : list Z) (v : Z) :
  0 <= N ->
  Z.of_nat (length xs) = N + 1 ->
  1 <= v <= N ->
  z_nth xs v 0 = 0 ->
  count_nz_upto (<[Z.to_nat v := 1]> xs) (Z.to_nat N) =
  S (count_nz_upto xs (Z.to_nat N)).
Proof.
  intros HN Hlen Hv Hz0.
  unfold count_nz_upto.
  apply (filter_point_true_length
           (fun vn => negb (z_nth xs (Z.of_nat vn) 0 =? 0))
           (fun vn => negb (z_nth (<[Z.to_nat v := 1]> xs) (Z.of_nat vn) 0 =? 0))
           (Z.to_nat v) (seq 1 (Z.to_nat N))).
  - apply seq_NoDup.
  - apply in_seq; lia.
  - replace (Z.of_nat (Z.to_nat v)) with v by lia; rewrite Hz0 /=; reflexivity.
  - replace (Z.of_nat (Z.to_nat v)) with v by lia; rewrite z_nth_insert_eq; [reflexivity | lia].
  - intros x Hx Hne; apply in_seq in Hx.
    rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Lemma count_nz_upto_mono (xs ys : list Z) (hi : nat) :
  (forall vn : nat, (1 <= vn <= hi)%nat ->
     z_nth xs (Z.of_nat vn) 0 <> 0 -> z_nth ys (Z.of_nat vn) 0 <> 0) ->
  (count_nz_upto xs hi <= count_nz_upto ys hi)%nat.
Proof.
  induction hi as [|k IH]; intros Hmono; [rewrite !count_nz_upto_0; lia|].
  rewrite !count_nz_upto_S.
  pose proof (IH (fun vn Hvn => Hmono vn ltac:(lia))) as Hprev.
  destruct (Z.eqb_spec (z_nth xs (Z.of_nat (S k)) 0) 0) as [_ | Hnz]; simpl; [lia|].
  pose proof (Hmono (S k) ltac:(lia) Hnz) as Hnzy.
  destruct (Z.eqb_spec (z_nth ys (Z.of_nat (S k)) 0) 0); simpl; lia.
Qed.

Definition ext_entries_prefix (e : ExtData) (cnt : nat) : list (SatModel.lit * SatModel.clause) :=
  map (ext_entry_at e) (map Z.of_nat (seq 0 cnt)).

Lemma ext_entries_prefix_0 (e : ExtData) :
  ext_entries_prefix e 0 = [].
Proof. reflexivity. Qed.

Lemma ext_entries_prefix_snoc (e : ExtData) (cnt : nat) :
  ext_entries_prefix e (cnt + 1)%nat =
  ext_entries_prefix e cnt ++ [ext_entry_at e (Z.of_nat cnt)].
Proof.
  unfold ext_entries_prefix.
  rewrite seq_app !map_app /=; reflexivity.
Qed.

Lemma ext_entries_prefix_full (e : ExtData) :
  ext_entries_prefix e (Z.to_nat e.(ke_num_ext)) = ext_entries_chron e.
Proof. reflexivity. Qed.

Lemma rev_filter_comm {A : Type} (f : A -> bool) (xs : list A) :
  List.rev (filter f xs) = filter f (List.rev xs).
Proof.
  induction xs as [|a xs IH]; simpl; [reflexivity|].
  destruct (f a) eqn:Hfa; simpl; rewrite filter_app /= Hfa -IH;
    [reflexivity | rewrite app_nil_r; reflexivity].
Qed.

Lemma sat_cnf_rev_iff (V : SatModel.valuation) (cs : SatModel.cnf) :
  SatModel.sat_cnf V (List.rev cs) <-> SatModel.sat_cnf V cs.
Proof.
  unfold SatModel.sat_cnf; rewrite !List.Forall_forall.
  split; intros H c Hc.
  - apply H, in_rev; rewrite List.rev_involutive; exact Hc.
  - apply H; apply in_rev in Hc; exact Hc.
Qed.

Fixpoint sum_rest_cl (tainted : Z -> bool) (e : ExtData) (start cnt : nat) : Z :=
  match cnt with
  | 0%nat => 0
  | S k => (if tainted (SatModel.lit_var (z_nth e.(l_ewits) (Z.of_nat start) 1)) then 1 else 0)
           + sum_rest_cl tainted e (S start) k
  end.

Fixpoint sum_rest_lits (tainted : Z -> bool) (e : ExtData) (start cnt : nat) : Z :=
  match cnt with
  | 0%nat => 0
  | S k => (if tainted (SatModel.lit_var (z_nth e.(l_ewits) (Z.of_nat start) 1))
            then z_nth e.(l_eszs) (Z.of_nat start) 0 else 0)
           + sum_rest_lits tainted e (S start) k
  end.

Lemma sum_rest_cl_snoc (tainted : Z -> bool) (e : ExtData) (start cnt : nat) :
  sum_rest_cl tainted e start (cnt + 1)%nat =
  sum_rest_cl tainted e start cnt +
  (if tainted (SatModel.lit_var (z_nth e.(l_ewits) (Z.of_nat (start + cnt)%nat) 1)) then 1 else 0).
Proof.
  revert start; induction cnt as [|k IH]; intros start; simpl.
  - replace (start + 0)%nat with start by lia; lia.
  - rewrite IH; replace (S start + k)%nat with (start + S k)%nat by lia; lia.
Qed.

Lemma sum_rest_lits_snoc (tainted : Z -> bool) (e : ExtData) (start cnt : nat) :
  sum_rest_lits tainted e start (cnt + 1)%nat =
  sum_rest_lits tainted e start cnt +
  (if tainted (SatModel.lit_var (z_nth e.(l_ewits) (Z.of_nat (start + cnt)%nat) 1))
   then z_nth e.(l_eszs) (Z.of_nat (start + cnt)%nat) 0 else 0).
Proof.
  revert start; induction cnt as [|k IH]; intros start; simpl.
  - replace (start + 0)%nat with start by lia; lia.
  - rewrite IH; replace (S start + k)%nat with (start + S k)%nat by lia; lia.
Qed.

Lemma sum_rest_cl_bounds (tainted : Z -> bool) (e : ExtData) (start cnt : nat) :
  0 <= sum_rest_cl tainted e start cnt <= Z.of_nat cnt.
Proof.
  revert start; induction cnt as [|k IH]; intros start; simpl; [lia|].
  pose proof (IH (S start)).
  destruct (tainted (SatModel.lit_var (z_nth e.(l_ewits) (Z.of_nat start) 1))); lia.
Qed.

Lemma sum_rest_lits_bounds (tainted : Z -> bool) (e : ExtData) (start cnt : nat) :
  (forall i : Z, Z.of_nat start <= i < Z.of_nat (start + cnt)%nat -> 0 <= z_nth e.(l_eszs) i 0) ->
  0 <= sum_rest_lits tainted e start cnt <= sum_slice_lens e.(l_eszs) start cnt.
Proof.
  revert start; induction cnt as [|k IH]; intros start Hnn; simpl; [lia|].
  pose proof (Hnn (Z.of_nat start) ltac:(lia)) as H0.
  pose proof (IH (S start) (fun i Hi => Hnn i ltac:(lia))) as Hrest.
  destruct (tainted (SatModel.lit_var (z_nth e.(l_ewits) (Z.of_nat start) 1))); lia.
Qed.

Lemma fresh_reload_arenas_wf
    (N nc0 : Z) (c0 c_pop : CoreData) (db0 : DbData) (w0 : WatchData) (e0 : ExtData)
    (wh_zero velim_fr vlvl_fr vreas_fr : list Z) (elim_cnt : Z) :
  0 <= N <= MAX_KERNEL_VARS ->
  c0.(kc_max_var) = N ->
  c0.(kc_unsat)   = false ->
  CoreWF nc0 c0 ->
  PartialPopInv nc0 0 c0 c_pop ->
  c_pop.(kc_trail_sz) = 0 ->
  DbWF N (elim_of_core c0) db0 ->
  WatchRawWF N w0 ->
  ExtWF N e0 ->
  Z.of_nat (length wh_zero) = 2 * N + 2 ->
  List.Forall int_bound wh_zero ->
  (forall s : Z, 0 <= s < 2 * N -> z_nth wh_zero s (-1) = -1) ->
  Z.of_nat (length velim_fr) = N + 1 ->
  List.Forall (fun x => x = 0 \/ x = 1) velim_fr ->
  Z.of_nat (length vlvl_fr) = N + 1 ->
  List.Forall (fun d => 0 <= d /\ d <= N) vlvl_fr ->
  Z.of_nat (length vreas_fr) = N + 1 ->
  z_nth vreas_fr 0 (-1) = -1 ->
  (forall v : Z, 1 <= v <= N -> z_nth vreas_fr v (-1) = -1) ->
  elim_cnt = Z.of_nat (count_nz_upto velim_fr (Z.to_nat N)) ->
  let c_fr :=
    {| kc_max_var         := N;
       kc_unsat           := false;
       kc_level           := 0;
       kc_trail_sz        := 0;
       kc_propagated      := 0;
       kc_eliminated_vars := elim_cnt;
       p_vals    := c0.(p_vals);    l_vals    := c_pop.(l_vals);
       p_vlevel  := c0.(p_vlevel);  l_vlevel  := vlvl_fr;
       p_vtrail  := c0.(p_vtrail);  l_vtrail  := c0.(l_vtrail);
       p_vreason := c0.(p_vreason); l_vreason := vreas_fr;
       p_vphase  := c0.(p_vphase);  l_vphase  := c0.(l_vphase);
       p_velim   := c0.(p_velim);   l_velim   := velim_fr;
       p_trail   := c0.(p_trail);   l_trail   := c0.(l_trail);
       p_control := c0.(p_control); l_control := c0.(l_control) |} in
  let db_fr :=
    {| kdb_num_clauses := 0;
       kdb_clause_cap  := db0.(kdb_clause_cap);
       kdb_num_lits    := 0;
       kdb_lits_cap    := db0.(kdb_lits_cap);
       p_cl_off  := db0.(p_cl_off);  l_cl_off  := db0.(l_cl_off);
       p_cl_len  := db0.(p_cl_len);  l_cl_len  := db0.(l_cl_len);
       p_cl_red  := db0.(p_cl_red);  l_cl_red  := db0.(l_cl_red);
       p_cl_garb := db0.(p_cl_garb); l_cl_garb := db0.(l_cl_garb);
       p_cl_glue := db0.(p_cl_glue); l_cl_glue := db0.(l_cl_glue);
       p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := db0.(l_cl_pos);
       p_remap   := db0.(p_remap);   l_remap   := db0.(l_remap);
       p_db_lits := db0.(p_db_lits); l_db_lits := db0.(l_db_lits) |} in
  let w_fr :=
    {| kw_num_watches := 0;
       kw_watch_cap   := w0.(kw_watch_cap);
       p_whead := w0.(p_whead); l_whead := wh_zero;
       p_wblit := w0.(p_wblit); l_wblit := w0.(l_wblit);
       p_wcid  := w0.(p_wcid);  l_wcid  := w0.(l_wcid);
       p_wnext := w0.(p_wnext); l_wnext := w0.(l_wnext) |} in
  let e_fr :=
    {| ke_num_ext      := 0;
       ke_ext_cap      := e0.(ke_ext_cap);
       ke_num_ext_lits := 0;
       ke_ext_lits_cap := e0.(ke_ext_lits_cap);
       p_mvals := e0.(p_mvals); l_mvals := e0.(l_mvals);
       p_ewits := e0.(p_ewits); l_ewits := e0.(l_ewits);
       p_eoffs := e0.(p_eoffs); l_eoffs := e0.(l_eoffs);
       p_eszs  := e0.(p_eszs);  l_eszs  := e0.(l_eszs);
       p_elits := e0.(p_elits); l_elits := e0.(l_elits) |} in
  CoreWF 0 c_fr /\
  DbWF N (elim_of_core c_fr) db_fr /\
  WatchWF N 0 w_fr /\
  ExtWF N e_fr /\
  level0_trail_lits c_fr = [] /\
  active_irred_clauses db_fr = [] /\
  stk_of_ext e_fr = [].
Proof.
  intros HN Hmv Hnu0 Hcwf0 Hppi Htsz0 Hdb0 Hwraw0 Hewf0
         Hlwh Hibwh Hwh_m1 Hlve Hibve Hlvl Hiblvl Hlvr Hvr0 Hvr_all Hecnt
         c_fr db_fr w_fr e_fr.
  subst N; set (N := c0.(kc_max_var)) in *.
  pose proof (count_nz_upto_le velim_fr (Z.to_nat N)) as Hec_le.
  pose proof (ppi_vars _ _ _ _ Hppi) as Hmv_p.
  assert (Ha_zero : forall l : Z, CdclModel.valid_lit_n N l -> assign_of_core c_fr l = 0).
  { intros l Hvl.
    pose proof (ppi_vals _ _ _ _ Hppi l Hvl) as Hpv.
    rewrite Htsz0 in Hpv.
    assert (Hal_eq : assign_of_core c_fr l = assign_of_core c_pop l)
      by (unfold assign_of_core, c_fr; simpl; rewrite Hmv_p; reflexivity).
    rewrite Hal_eq Hpv.
    destruct (Z.eqb_spec (assign_of_core c0 l) 0) as [_ | Hal_nz]; [reflexivity|].
    destruct (Z.eq_dec (assign_of_core c0 (SatModel.lit_var l)) 0) as [Hva0 | Hvanz].
    - destruct (cwf_vals_sym _ _ Hcwf0 l Hvl) as [_ Hsy];
        unfold SatModel.lit_var in Hva0; destruct Hvl;
        destruct (Z_lt_ge_dec 0 l); [replace (Z.abs l) with l in Hva0 by lia; lia |
                                     replace (Z.abs l) with (-l) in Hva0 by lia; lia].
    - destruct (cwf_assigned_on_trail _ _ Hcwf0 _ (CdclModel.valid_lit_n_var _ _ Hvl) Hvanz)
        as [_ [Hvt_b _]].
      replace (vtrail_of_core c0 (SatModel.lit_var l) <? 0) with false by lia; reflexivity. }
  assert (Hcwf_fr : CoreWF 0 c_fr).
  { pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_bnd; fold N in HN_bnd.
    constructor; simpl; try lia;
      try exact (ppi_len_v _ _ _ _ Hppi);
      try exact Hlvl;
      try exact (cwf_len_vtrail _ _ Hcwf0);
      try exact Hlvr;
      try exact (cwf_len_vphase _ _ Hcwf0);
      try exact Hlve;
      try exact (cwf_len_trail _ _ Hcwf0);
      try exact (cwf_len_control _ _ Hcwf0);
      try exact (ppi_ib_v _ _ _ _ Hppi);
      try exact (cwf_ib_vtrail _ _ Hcwf0);
      try exact Hvr0;
      try exact (cwf_ib_vphase _ _ Hcwf0);
      try exact Hibve;
      try exact (cwf_ib_trail _ _ Hcwf0);
      try exact (cwf_ib_control _ _ Hcwf0).
    - apply List.Forall_forall; intros lv Hlv;
        destruct (proj1 (List.Forall_forall _ _) Hiblvl lv Hlv) as [Hlv0 Hlv1]; unfold N in *; lia.
    - apply List.Forall_forall; intros r Hr.
      apply In_iff_lookup in Hr as [i Hi].
      assert (Hi_lt : (i < length vreas_fr)%nat) by (apply lookup_lt_Some with (x := r); exact Hi).
      pose proof (z_nth_lookup vreas_fr (Z.of_nat i) (-1) r ltac:(lia) ltac:(rewrite Nat2Z.id; exact Hi)) as Hzr.
      left; destruct (Nat.eq_dec i 0) as [-> | Hne_i0];
        [change (Z.of_nat 0) with 0 in Hzr; congruence | rewrite (Hvr_all (Z.of_nat i) ltac:(unfold N in *; lia)) in Hzr; congruence].
    - intros l Hvl; rewrite (Ha_zero l Hvl) (Ha_zero (-l) (CdclModel.valid_lit_n_neg _ _ Hvl)); lia.
    - rewrite Hecnt; f_equal; unfold count_nz_upto; f_equal.
      apply filter_ext_in; intros vn Hvn; apply in_seq in Hvn.
      unfold elim_of_core; simpl.
      replace (1 <=? Z.of_nat vn) with true by (symmetry; apply Z.leb_le; lia);
      replace (Z.of_nat vn <=? N) with true by (symmetry; apply Z.leb_le; unfold N in *; lia);
      reflexivity.
    - intros u Hu Hanz; unfold c_fr in Hu; simpl in Hu; exfalso; apply Hanz; exact (Ha_zero u (conj ltac:(lia) ltac:(unfold SatModel.lit_var, N in *; lia))).
    - intros u Hu _; unfold c_fr in Hu; simpl in Hu; unfold vreason_of_core, c_fr; simpl; exact (Hvr_all u ltac:(unfold N in *; lia)). }
  assert (Hdb_fr : DbWF N (elim_of_core c_fr) db_fr).
  { pose proof (dbwf_ccap_bnd _ _ _ Hdb0); pose proof (dbwf_lcap_bnd _ _ _ Hdb0);
    pose proof (dbwf_cnt_bnd _ _ _ Hdb0);  pose proof (dbwf_lcnt_bnd _ _ _ Hdb0).
    constructor; simpl; try lia;
      try exact (dbwf_len_off _ _ _ Hdb0);
      try exact (dbwf_len_len _ _ _ Hdb0);
      try exact (dbwf_len_red _ _ _ Hdb0);
      try exact (dbwf_len_garb _ _ _ Hdb0);
      try exact (dbwf_len_glue _ _ _ Hdb0);
      try exact (dbwf_len_pos _ _ _ Hdb0);
      try exact (dbwf_len_rem _ _ _ Hdb0);
      try exact (dbwf_len_lits _ _ _ Hdb0);
      try exact (dbwf_ib_off _ _ _ Hdb0);
      try exact (dbwf_ib_len _ _ _ Hdb0);
      try exact (dbwf_ib_red _ _ _ Hdb0);
      try exact (dbwf_ib_garb _ _ _ Hdb0);
      try exact (dbwf_ib_glue _ _ _ Hdb0);
      try exact (dbwf_ib_pos _ _ _ Hdb0);
      try exact (dbwf_ib_rem _ _ _ Hdb0);
      try exact (dbwf_ib_lits _ _ _ Hdb0);
      try (intros; exfalso; lia). }
  pose proof (watch_reset_wf N 0 w0 wh_zero Hwraw0 Hlwh Hibwh Hwh_m1) as Hw_fr.
  assert (He_fr : ExtWF N e_fr).
  { pose proof (ewf_cnt_bnd _ _ Hewf0); pose proof (ewf_ecap_bnd _ _ Hewf0);
    pose proof (ewf_lcnt_bnd _ _ Hewf0); pose proof (ewf_lcap_bnd _ _ Hewf0).
    constructor; simpl; try lia;
      try exact (ewf_len_mvals _ _ Hewf0);
      try exact (ewf_len_ewits _ _ Hewf0);
      try exact (ewf_len_eoffs _ _ Hewf0);
      try exact (ewf_len_eszs _ _ Hewf0);
      try exact (ewf_len_elits _ _ Hewf0);
      try exact (ewf_ib_mvals _ _ Hewf0);
      try exact (ewf_ib_ewits _ _ Hewf0);
      try exact (ewf_ib_eoffs _ _ Hewf0);
      try exact (ewf_ib_eszs _ _ Hewf0);
      try exact (ewf_ib_elits _ _ Hewf0);
      try (intros; exfalso; lia). }
  exact (conj Hcwf_fr (conj Hdb_fr (conj Hw_fr (conj He_fr (conj eq_refl (conj eq_refl eq_refl)))))).
Qed.

Lemma sum_slice_lens_step (lens : list Z) (idx hi : Z) :
  0 <= idx < hi ->
  sum_slice_lens lens (Z.to_nat idx) (Z.to_nat (hi - idx)) =
  z_nth lens idx 0 + sum_slice_lens lens (Z.to_nat (idx + 1)) (Z.to_nat (hi - (idx + 1))).
Proof.
  intros Hb.
  replace (Z.to_nat (hi - idx)) with (S (Z.to_nat (hi - (idx + 1)))) by lia.
  cbn [sum_slice_lens].
  replace (Z.of_nat (Z.to_nat idx)) with idx by lia.
  replace (S (Z.to_nat idx)) with (Z.to_nat (idx + 1)) by lia.
  reflexivity.
Qed.

Lemma sum_rest_cl_step (tainted : Z -> bool) (e : ExtData) (idx hi : Z) :
  0 <= idx < hi ->
  sum_rest_cl tainted e (Z.to_nat idx) (Z.to_nat (hi - idx)) =
  (if tainted (SatModel.lit_var (z_nth e.(l_ewits) idx 1)) then 1 else 0) +
  sum_rest_cl tainted e (Z.to_nat (idx + 1)) (Z.to_nat (hi - (idx + 1))).
Proof.
  intros Hb.
  replace (Z.to_nat (hi - idx)) with (S (Z.to_nat (hi - (idx + 1)))) by lia.
  cbn [sum_rest_cl].
  replace (Z.of_nat (Z.to_nat idx)) with idx by lia.
  replace (S (Z.to_nat idx)) with (Z.to_nat (idx + 1)) by lia.
  reflexivity.
Qed.

Lemma sum_rest_lits_step (tainted : Z -> bool) (e : ExtData) (idx hi : Z) :
  0 <= idx < hi ->
  sum_rest_lits tainted e (Z.to_nat idx) (Z.to_nat (hi - idx)) =
  (if tainted (SatModel.lit_var (z_nth e.(l_ewits) idx 1)) then z_nth e.(l_eszs) idx 0 else 0) +
  sum_rest_lits tainted e (Z.to_nat (idx + 1)) (Z.to_nat (hi - (idx + 1))).
Proof.
  intros Hb.
  replace (Z.to_nat (hi - idx)) with (S (Z.to_nat (hi - (idx + 1)))) by lia.
  cbn [sum_rest_lits].
  replace (Z.of_nat (Z.to_nat idx)) with idx by lia.
  replace (S (Z.to_nat idx)) with (Z.to_nat (idx + 1)) by lia.
  reflexivity.
Qed.

Lemma restored_clauses_chron_sat_iff
    (tainted : SatModel.var -> bool) (e : ExtData) (V : SatModel.valuation) :
  SatModel.sat_cnf V
    (map snd (filter (fun wc => tainted (SatModel.lit_var (fst wc))) (ext_entries_chron e))) <->
  SatModel.sat_cnf V
    (IncrementalModel.restored_clauses tainted (stk_of_ext e)).
Proof.
  unfold IncrementalModel.restored_clauses, stk_of_ext.
  rewrite -rev_filter_comm List.map_rev.
  symmetry; apply sat_cnf_rev_iff.
Qed.

Lemma stk_keep_from_chron_kept
    (tainted : SatModel.var -> bool) (e0 e_new : ExtData) :
  0 <= e0.(ke_num_ext) ->
  0 <= e_new.(ke_num_ext) ->
  Z.to_nat e_new.(ke_num_ext) =
    length (filter (fun wc => negb (tainted (SatModel.lit_var (fst wc)))) (ext_entries_chron e0)) ->
  (forall k : Z, 0 <= k < e_new.(ke_num_ext) ->
     (filter (fun wc => negb (tainted (SatModel.lit_var (fst wc)))) (ext_entries_chron e0)) !! Z.to_nat k =
     Some (ext_entry_at e_new k)) ->
  stk_of_ext e_new = IncrementalModel.stk_keep tainted (stk_of_ext e0).
Proof.
  intros He0 He_new Hlen Hlk.
  assert (Hchron_eq :
    ext_entries_chron e_new =
    filter (fun wc => negb (tainted (SatModel.lit_var (fst wc)))) (ext_entries_chron e0)).
  { apply list_eq; intros i.
    destruct (lt_dec i (Z.to_nat e_new.(ke_num_ext))) as [Hlt | Hge].
    - replace i with (Z.to_nat (Z.of_nat i)) by lia.
      rewrite (ext_entries_chron_nth e_new (Z.of_nat i) ltac:(lia)).
      symmetry; exact (Hlk (Z.of_nat i) ltac:(lia)).
    - assert (Hl1 : length (ext_entries_chron e_new) = Z.to_nat e_new.(ke_num_ext))
        by (unfold ext_entries_chron; rewrite !length_map length_seq; reflexivity).
      rewrite !lookup_ge_None_2; [reflexivity | lia..]. }
  unfold stk_of_ext, IncrementalModel.stk_keep.
  rewrite Hchron_eq rev_filter_comm; reflexivity.
Qed.

Lemma TaintClosed_from_chron (tainted : SatModel.var -> bool) (e : ExtData) :
  (forall ei : Z, 0 <= ei < e.(ke_num_ext) ->
     tainted (SatModel.lit_var (fst (ext_entry_at e ei))) = true ->
     List.Forall (fun l => tainted (SatModel.lit_var l) = true) (snd (ext_entry_at e ei))) ->
  IncrementalModel.TaintClosed tainted (stk_of_ext e).
Proof.
  intros Hchron.
  unfold IncrementalModel.TaintClosed, stk_of_ext, ext_entries_chron.
  apply List.Forall_forall; intros wc Hwc Htw.
  apply in_rev in Hwc.
  apply in_map_iff in Hwc as [ei [<- Hei]].
  apply in_map_iff in Hei as [i [<- Hi]]; apply in_seq in Hi.
  exact (Hchron (Z.of_nat i) ltac:(lia) Htw).
Qed.

Lemma ingest_step_entails_preserved
    (N : Z) (c0 c' : CoreData) (db0 db' : DbData) (cl_in : SatModel.clause) :
  DbWF N (elim_of_core c') db' ->
  (forall cid : Z, 0 <= cid < db0.(kdb_num_clauses) ->
     z_nth db0.(l_cl_garb) cid 1 = 0 ->
     SatModel.entails (level0_unit_clauses c0 ++ active_irred_clauses db0)
                      (clause_of_db db0 cid)) ->
  (forall j : Z, 0 <= j < db'.(kdb_num_clauses) ->
     z_nth db'.(l_cl_garb) j 1 = 0 ->
     (j < db0.(kdb_num_clauses) /\ z_nth db0.(l_cl_garb) j 1 = 0 /\
      z_nth db'.(l_cl_red) j 1 = z_nth db0.(l_cl_red) j 1 /\
      clause_of_db db' j = clause_of_db db0 j) \/
     (j = db0.(kdb_num_clauses) /\ z_nth db'.(l_cl_red) j 1 = 0)) ->
  InprocessingModel.equiv_cnf
    ((level0_unit_clauses c0 ++ active_irred_clauses db0) ++ [cl_in])
    (level0_unit_clauses c' ++ active_irred_clauses db') ->
  forall cid : Z, 0 <= cid < db'.(kdb_num_clauses) ->
    z_nth db'.(l_cl_garb) cid 1 = 0 ->
    SatModel.entails (level0_unit_clauses c' ++ active_irred_clauses db')
                     (clause_of_db db' cid).
Proof.
  intros Hdb' Hent0 Hsurv Hequiv cid Hcid Hg0 V HV'.
  pose proof (proj2 (Hequiv V) HV') as HV_in.
  unfold SatModel.sat_cnf in HV_in; apply Forall_app in HV_in as [HV0 _].
  destruct (Hsurv cid Hcid Hg0) as [(Hlt & Hg0_old & _ & Hcl_eq) | [_ Hr0]].
  - rewrite Hcl_eq; exact (Hent0 cid (conj (proj1 Hcid) Hlt) Hg0_old V HV0).
  - assert (Hin_irr : In (clause_of_db db' cid) (active_irred_clauses db')).
    { unfold active_irred_clauses, active_irred_cids.
      apply in_map_iff; exists cid; split; [reflexivity|].
      apply filter_In; split.
      - apply in_map_iff; exists (Z.to_nat cid); split; [lia | apply in_seq; lia].
      - unfold clause_irred_b, clause_active_b; rewrite Hg0 Hr0; simpl.
        replace (0 <=? cid) with true by lia.
        replace (cid <? kdb_num_clauses db') with true by lia; reflexivity. }
    unfold SatModel.sat_cnf in HV'; apply Forall_app in HV' as [_ HV_act].
    rewrite List.Forall_forall in HV_act; exact (HV_act _ Hin_irr).
Qed.

(* ========================================================================== *)
(** ** 5.4 Total-Correctness Proof of `IncrementalKernel::restore_and_sync()` *)
(* ========================================================================== *)

Section IncRestoreAndSyncMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Theorem wp_inc_restore_and_sync (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    IncPrepared idt ->
    (idt.(id_query).(iq_has_constraint) = true ->
     idt.(id_query).(iq_unsat_constraint) = false) ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_kd).(kd_core).(kc_level)   = 0 /\
          idt'.(id_ctrl).(ic_assump_level)    = 0 /\
          idt'.(id_ctrl).(ic_kp)              = idt.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap)         = idt.(id_ctrl).(ic_var_cap) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_orig).(io_num_orig_clauses) = idt.(id_orig).(io_num_orig_clauses) /\
          idt'.(id_orig).(io_add_buf_len)      = idt.(id_orig).(io_add_buf_len) /\
          idt'.(id_orig).(io_add_buf_taut)     = idt.(id_orig).(io_add_buf_taut) /\
          idt'.(id_orig).(l_orig_off)          = idt.(id_orig).(l_orig_off) /\
          idt'.(id_orig).(l_orig_len)          = idt.(id_orig).(l_orig_len) /\
          idt'.(id_orig).(l_orig_lits)         = idt.(id_orig).(l_orig_lits) /\
          idt'.(id_orig).(l_add_buf)           = idt.(id_orig).(l_add_buf) /\
          idt'.(id_prot).(l_uvar)              = idt.(id_prot).(l_uvar) /\
          idt'.(id_prot).(l_frozen)            = idt.(id_prot).(l_frozen) /\
          idt'.(id_query)                      = idt.(id_query) /\
          idt'.(id_scratch)                    = idt.(id_scratch) /\
          ((idt'.(id_ctrl).(ic_perm_unsat) = true /\
            idt'.(id_kd).(kd_core).(kc_unsat) = true /\
            IncIdleInv F_Added C_pending CB_pending idt') \/
           (idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_kd).(kd_core).(kc_unsat) = false /\
            IncActiveInv F_Added C_pending CB_pending idt')) |] -*
       inc_rawR this 1 idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_restore_and_sync [this] Q.
  Proof.
    intros Hprep Hcon_nonempty.
    set (N   := idt.(id_kd).(kd_core).(kc_max_var)).
    set (kp  := idt.(id_ctrl).(ic_kp)).
    set (io0 := idt.(id_orig)).
    set (ip0 := idt.(id_prot)).
    set (iq0 := idt.(id_query)).
    set (sc0 := idt.(id_scratch)).
    set (c0  := idt.(id_kd).(kd_core)).
    set (h0  := idt.(id_kd).(kd_heur)).
    set (db0 := idt.(id_kd).(kd_db)).
    set (w0  := idt.(id_kd).(kd_watch)).
    set (o0  := idt.(id_kd).(kd_occ)).
    set (e0  := idt.(id_kd).(kd_ext)).
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_rs := Qp) end.
    unfold m_inc_restore_and_sync.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & ([Hraw0 %Hidle] & HQ))".
    pose proof (iii_kernel  _ _ _ _ Hidle) as Hkinv0.
    pose proof (iii_ctrl    _ _ _ _ Hidle) as Hctrl0; fold N in Hctrl0.
    pose proof (iii_orig    _ _ _ _ Hidle) as Horig0; fold N io0 ip0 in Horig0.
    pose proof (iii_prot    _ _ _ _ Hidle) as Hprot0; fold N ip0 in Hprot0.
    pose proof (iii_query   _ _ _ _ Hidle) as Hqry0;  fold N ip0 iq0 in Hqry0.
    pose proof (iii_scratch _ _ _ _ Hidle) as Hscr0;  fold N sc0 in Hscr0.
    pose proof (kinv_core   _ _ Hkinv0)    as Hcwf0;  fold c0 db0 in Hcwf0.
    pose proof (kinv_heur   _ _ Hkinv0)    as Hhwf0;  fold N h0 in Hhwf0.
    pose proof (kinv_db     _ _ Hkinv0)    as Hdb0;   fold N c0 db0 in Hdb0.
    pose proof (kinv_watch  _ _ Hkinv0)    as Hwwf0;  fold N db0 w0 in Hwwf0.
    pose proof (kinv_occ    _ _ Hkinv0)    as Howf0;  fold N db0 o0 in Howf0.
    pose proof (kinv_ext    _ _ Hkinv0)    as Hewf0;  fold N e0 in Hewf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0)    as HN_b;   change (c0.(kc_max_var)) with N in HN_b.
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw0" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hl & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext))".
    fold N kp io0 ip0 iq0 sc0 c0 h0 db0 w0 o0 e0.
    destruct (c0.(kc_unsat)) eqn:Hku0_init.
    { (* Fast early-exit path when `c0.(kc_unsat) = true`: *)
      pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl0_bnd; change (c0.(kc_max_var)) with N in Hlvl0_bnd.
      assert (Hclvl_ib : int_bound c0.(kc_level)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|];
        iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
      iAssert (coreR kp 1 c0) with "[Hm Hku Hl Hcore_r]" as "Hcore0".
      { unfold coreR; iEval (rewrite Hku0_init); iFrame. }
      lazymatch goal with
      | |- _ (wp_block inc_tu ?ρ0 (_ :: ?ss0) ?K0) =>
        set (ρ_bt_u := ρ0); set (ss_bt_u := ss0); set (K_bt_u := K0)
      end.
      iAssert (Forall c1 : CoreData,
                 [| CoreWF db0.(kdb_num_clauses) c1 /\
                    c1.(kc_max_var) = N /\
                    c1.(kc_unsat)   = true /\
                    c1.(kc_level)   = 0 /\
                    (forall v : Z, elim_of_core c1 v = elim_of_core c0 v) |] -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                 this |-> structR inc_cls 1$m -*
                 kp   |-> structR kernel_cls 1$m -*
                 coreR kp 1 c1 -*
                 clvl_p |-> primR Tint 1$m (Vint c0.(kc_level)) -*
                 wp_block inc_tu ρ_bt_u ss_bt_u K_bt_u)
        with "[- Hk Hst Hkst Hcore0 Hclvl]" as "Hafter_bt_u"; last first.
      { iStep (wp_block_if_then_r inc_tu ρ_bt_u _ _ ss_bt_u K_bt_u (bool_decide (c0.(kc_level) > 0))
                  (clvl_p |-> primR Tint 1$m (Vint c0.(kc_level))))
          with "Hclvl";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        - iIntros (_) "Hclvl".
          iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore0"; [reflexivity | exact Hcwf0 |].
          iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & _ & Hel1 & _)) "Hk Hst Hkst Hcore1".
          rewrite Hku0_init in Hku1.
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply ("Hafter_bt_u" $! c1 (conj Hcwf1 (conj Hmv1 (conj Hku1 (conj Hlvl1 Hel1))))
                    with "Hk Hst Hkst Hcore1 Hclvl").
        - iIntros (Hle0) "Hclvl"; apply bool_decide_eq_false in Hle0.
          assert (Hlvl0_u : c0.(kc_level) = 0) by lia.
          iApply ("Hafter_bt_u" $! c0 (conj Hcwf0 (conj eq_refl (conj Hku0_init (conj Hlvl0_u (fun _ => eq_refl)))))
                    with "Hk Hst Hkst Hcore0 Hclvl"). }
      unfold ρ_bt_u, ss_bt_u, K_bt_u; clear ρ_bt_u ss_bt_u K_bt_u.
      iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & Hel1)) "Hk Hst Hkst Hcore1 Hclvl".
      iEval (unfold coreR) in "Hcore1".
      iDestruct "Hcore1" as "(Hm & Hku & Hl & Hcore_r)".
      iEval (rewrite Hku1) in "Hku".
      iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring) with "Hal Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
      assert (Hdb1 : DbWF N (elim_of_core c1) db0).
      { pose proof (dbwf_active _ _ _ Hdb0) as Hact_db0; destruct Hdb0; constructor; try assumption.
        intros j Hj Hgj; destruct (Hact_db0 j Hj Hgj) as [Ha1 [Ha2 [Ha3 Ha4]]].
        refine (conj Ha1 (conj Ha2 (conj Ha3 _))).
        eapply List.Forall_impl; [|exact Ha4]; intros x [Hx1 Hx2]; rewrite (Hel1 _); exact (conj Hx1 Hx2). }
      set (kd_u1 := {| kd_core := c1; kd_heur := h0; kd_db := db0; kd_watch := w0; kd_occ := o0; kd_ext := e0 |}).
      assert (Hkinv_u1 : KernelInv [[]] kd_u1).
      { constructor; simpl; rewrite ?Hmv1;
          [exact Hcwf1 | exact Hhwf0 | exact Hdb1 | exact Hwwf0 | exact Howf0 | exact Hewf0 |
           constructor; simpl; [intros _; exact unsat_singleton_nil | rewrite Hku1; discriminate]]. }
      set (ic_u1 := {| ic_kp := kp; ic_var_cap := idt.(id_ctrl).(ic_var_cap);
                       ic_perm_unsat := true; ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
                       ic_assump_level := 0 |}).
      set (idt_u1 := {| id_ctrl := ic_u1; id_orig := io0; id_prot := ip0;
                        id_query := iq0; id_scratch := sc0; id_kd := kd_u1 |}).
      assert (Huns_add_u1 : SatModel.unsatisfiable F_Added).
      { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu_b.
        - exact (proj1 (iii_added_sem _ _ _ _ Hidle) Hpu_b).
        - unfold F_kernel_idle in Hkinv0; rewrite Hpu_b in Hkinv0.
          pose proof (ksi_unsat _ _ (kinv_sem _ _ Hkinv0) Hku0_init) as Huns_sync.
          pose proof (F_finalized_split io0 (iowf_sync_bnd _ _ _ Horig0)) as HF_sp.
          pose proof (proj2 (iii_added_sem _ _ _ _ Hidle) Hpu_b) as Heq_add.
          intros [V HV]; apply Huns_sync; exists V.
          pose proof (proj1 (Heq_add V) HV) as HV_fin.
          rewrite HF_sp in HV_fin; unfold SatModel.sat_cnf in HV_fin; apply Forall_app in HV_fin; exact (proj1 HV_fin). }
      assert (Hidle_u1 : IncIdleInv F_Added C_pending CB_pending idt_u1).
      { constructor; simpl; rewrite ?Hmv1;
          try exact Hkinv_u1;
          try (intros _; exact Hku1);
          try (rewrite Hku1; discriminate);
          try (destruct Hctrl0; constructor; simpl; try assumption; lia);
          try exact Horig0; try exact Hprot0; try exact Hqry0; try exact Hscr0;
          try exact (iii_abuf_sem _ _ _ _ Hidle);
          try exact (iii_cbld_sem _ _ _ _ Hidle).
        split; [intros _; exact Huns_add_u1 | intros Hbad; discriminate]. }
      assert (Hpost_u1 :
        idt_u1.(id_kd).(kd_core).(kc_max_var) = N /\
        idt_u1.(id_kd).(kd_core).(kc_level) = 0 /\
        idt_u1.(id_ctrl).(ic_assump_level) = 0 /\
        idt_u1.(id_ctrl).(ic_kp) = kp /\
        idt_u1.(id_ctrl).(ic_var_cap) = idt.(id_ctrl).(ic_var_cap) /\
        idt_u1.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
        idt_u1.(id_orig).(io_num_orig_clauses) = io0.(io_num_orig_clauses) /\
        idt_u1.(id_orig).(io_add_buf_len) = io0.(io_add_buf_len) /\
        idt_u1.(id_orig).(io_add_buf_taut) = io0.(io_add_buf_taut) /\
        idt_u1.(id_orig).(l_orig_off) = io0.(l_orig_off) /\
        idt_u1.(id_orig).(l_orig_len) = io0.(l_orig_len) /\
        idt_u1.(id_orig).(l_orig_lits) = io0.(l_orig_lits) /\
        idt_u1.(id_orig).(l_add_buf) = io0.(l_add_buf) /\
        idt_u1.(id_prot).(l_uvar) = ip0.(l_uvar) /\
        idt_u1.(id_prot).(l_frozen) = ip0.(l_frozen) /\
        idt_u1.(id_query) = iq0 /\
        idt_u1.(id_scratch) = sc0 /\
        ((idt_u1.(id_ctrl).(ic_perm_unsat) = true /\
          idt_u1.(id_kd).(kd_core).(kc_unsat) = true /\
          IncIdleInv F_Added C_pending CB_pending idt_u1) \/
         (idt_u1.(id_ctrl).(ic_perm_unsat) = false /\
          idt_u1.(id_kd).(kd_core).(kc_unsat) = false /\
          IncActiveInv F_Added C_pending CB_pending idt_u1))).
      { simpl; exact (conj Hmv1 (conj Hlvl1 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (or_introl (conj eq_refl (conj Hku1 Hidle_u1)))))))))))))))))))). }
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_ctrl).(ic_perm_unsat)
                (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
                 this |-> structR inc_cls 1$m))
        with "Hpu Hst";
        [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
      iSplit.
      - iIntros (Hpu_t) "[Hpu Hst]".
        iEval (rewrite Hpu_t) in "Hpu".
        iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hku"; [reflexivity|]; iIntros "Hk Hst Hkst Hku".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
        iApply Kmeth_void_ret_direct; iIntros (rp) "Hrp".
        unfold PostQ_rs; iApply ("HQ" $! rp idt_u1 with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hcore_r Hheur Hdb Hwatch Hocc Hext] Hrp");
          [exact Hpost_u1 | unfold inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; rewrite Hku1; iFrame].
      - iIntros (_) "[Hpu Hst]".
        iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|]; iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ true (ku0_p |-> primR Tbool 1$m (Vbool true)))
          with "Hku0";
          [intros ?; apply wp_op_local_bool_only; reflexivity |].
        iSplit; [|iIntros (Hbad); discriminate].
        iIntros (_) "Hku0".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
        iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
        iApply Kmeth_void_ret_direct; iIntros (rp) "Hrp".
        unfold PostQ_rs; iApply ("HQ" $! rp idt_u1 with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hcore_r Hheur Hdb Hwatch Hocc Hext] Hrp");
          [exact Hpost_u1 | unfold inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; rewrite Hku1; iFrame]. }
    pose proof (iii_lvl0 _ _ _ _ Hidle Hku0_init) as [Hlvl0 Hal0].
    iEval (rewrite -(f_equal Vbool Hku0_init)) in "Hku".
    (* 1. `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); } assump_level = 0;` *)
    iEval (rewrite Hlvl0) in "Hl".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|];
      iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ false
              (clvl_p |-> primR Tint 1$m (Vint 0)))
      with "Hclvl";
      [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | solve_cmp] |].
    iSplit; [iIntros (Hbad); discriminate | iIntros (_) "Hclvl"].
    iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring) with "Hal Hst";
      [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
    iEval (rewrite -(f_equal Vint Hlvl0)) in "Hl".
    (* 2. `if (perm_unsat) { k->unsat = true; return; }` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_ctrl).(ic_perm_unsat)
              (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
               this |-> structR inc_cls 1$m))
      with "Hpu Hst";
      [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
    iSplit.
    - iIntros (Hpu_t) "[Hpu Hst]".
      pose proof (iii_perm_sync _ _ _ _ Hidle Hpu_t) as Hku_t.
      iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hku"; [reflexivity|]; iIntros "Hk Hst Hkst Hku".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_int_elim clvl_p 0); [exact Logic.I | iFrame "Hclvl"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      iEval (rewrite -(f_equal Vbool Hku_t)) in "Hku".
      iEval (rewrite -(f_equal Vint Hal0)) in "Hal".
      unfold PostQ_rs.
      iApply ("HQ" $! rp idt
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hcore_r Hheur Hdb Hwatch Hocc Hext] Hrp").
      + exact (conj eq_refl (conj Hlvl0 (conj Hal0 (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (or_introl (conj Hpu_t (conj Hku_t Hidle)))))))))))))))))))).
      + unfold inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame.
    - iIntros (Hpu_f) "[Hpu Hst]".
      (* 3. `bool ku0 = k->unsat; if (ku0) { perm_unsat = true; return; }` *)
      iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|];
        iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ c0.(kc_unsat)
                (ku0_p |-> primR Tbool 1$m (Vbool c0.(kc_unsat))))
        with "Hku0";
        [intros ?; apply wp_op_local_bool_only; reflexivity |].
      iSplit.
      + iIntros (Hku_t) "_"; exfalso; congruence.
      + iIntros (Hnu0) "Hku0".
        iEval (rewrite Hpu_f) in "Hpu".
        iEval (rewrite Hnu0) in "Hku0".
        unfold F_kernel_idle in Hkinv0; rewrite Hpu_f in Hkinv0.
        pose proof (proj2 (iii_added_sem _ _ _ _ Hidle) Hpu_f) as Heq_added.
        pose proof (F_finalized_split io0 (iowf_sync_bnd _ _ _ Horig0)) as HF_split.
        (* 4. `int zero = 0; int one = 1; int neg_one = -1; int mv = k->max_var; int v = 1;` *)
        assert (HN_ib  : int_bound N)       by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (zero_p) "Hzero".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (one_p)  "Hone".
        iApply (wp_decl_int_neg_const inc_tu); [exact int_bound_1 | exact int_bound_m1 |]; iIntros (m1_p) "Hm1".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|]; iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]; iIntros (v_p) "Hv".
        iAssert (coreR kp 1 c0) with "[Hm Hku Hl Hcore_r]" as "Hcore".
        { unfold coreR; iFrame. }
        (* Unpack `incProtR` & `incQueryR` & `incOrigR` arrays for protection + taint loops: *)
        pose proof (ipwf_len_uvar    _ _ Hprot0) as Hlu0.
        pose proof (ipwf_len_frozen  _ _ Hprot0) as Hlf0.
        pose proof (ipwf_len_prot    _ _ Hprot0) as Hlp0.
        pose proof (ipwf_len_tainted _ _ Hprot0) as Hlt0.
        pose proof (ipwf_len_ext_ent _ _ Hprot0) as Hlee0.
        pose proof (ipwf_ecap_bnd    _ _ Hprot0) as Heec_b.
        iEval (unfold incProtR) in "Hprot".
        iDestruct "Hprot" as "(Hnp & Hief & Heecap & Hpu_p & Hpf_p & Hpp_p & Hpt_p & Hpee_p & Hau_a & Haf_a & Hap_a & Hat_a & Haee_a)".
        (* 5. Loop 1 (`v = 1 .. mv`): initialize `prot_buf` and `tainted_buf` from `frozen_buf` *)
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_fz := r); set (ss_fz := s); set (K_fz := k)
        end.
        set (Cont_fz_ty :=
          (Forall (lp1 lt1 : list Z),
             [| Z.of_nat (length lp1) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lp1 /\
                Z.of_nat (length lt1) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lt1 /\
                (forall u : Z, 1 <= u <= N ->
                   (frozen_fn_of N ip0 u = true -> z_nth lp1 u 0 = 1) /\
                   (frozen_fn_of N ip0 u = false -> z_nth lp1 u 0 = 0)) /\
                (forall u : Z, 1 <= u <= N -> z_nth lp1 u 0 = 1 -> z_nth lt1 u 0 = 1) |] -*
             v_p    |-> primR Tint 1$m (Vint (N + 1)) -*
             mv_p   |-> primR Tint 1$m (Vint N) -*
             one_p  |-> primR Tint 1$m (Vint 1) -*
             zero_p |-> primR Tint 1$m (Vint 0) -*
             this   |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "frozen_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_frozen)) -*
             this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             int_arrR 1 ip0.(p_frozen) ip0.(l_frozen) -*
             int_arrR 1 ip0.(p_prot) lp1 -*
             int_arrR 1 ip0.(p_tainted) lt1 -*
             wp_block inc_tu rho_fz ss_fz K_fz)%I).
        iAssert Cont_fz_ty with "[- Hv Hmv_l Hone Hzero Hst Hpf_p Hpp_p Hpt_p Haf_a Hap_a Hat_a]" as "Hcont_fz"; last first.
        { set (Inv_fz := fun (rem_v : nat) =>
            (Exists (v : Z) (lp_v lt_v : list Z),
               [| v = N + 1 - Z.of_nat rem_v /\
                  1 <= v <= N + 1 /\
                  Z.of_nat (length lp_v) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lp_v /\
                  Z.of_nat (length lt_v) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lt_v /\
                  (forall u : Z, 1 <= u < v ->
                     (frozen_fn_of N ip0 u = true -> z_nth lp_v u 0 = 1 /\ z_nth lt_v u 0 = 1) /\
                     (frozen_fn_of N ip0 u = false -> z_nth lp_v u 0 = 0)) |] **
               v_p    |-> primR Tint 1$m (Vint v) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               one_p  |-> primR Tint 1$m (Vint 1) **
               zero_p |-> primR Tint 1$m (Vint 0) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "frozen_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_frozen)) **
               this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
               int_arrR 1 ip0.(p_frozen) ip0.(l_frozen) **
               int_arrR 1 ip0.(p_prot) lp_v **
               int_arrR 1 ip0.(p_tainted) lt_v **
               Cont_fz_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_fz (Z.to_nat N)
                    with "[Hv Hmv_l Hone Hzero Hst Hpf_p Hpp_p Hpt_p Haf_a Hap_a Hat_a Hcont_fz]").
          - unfold Inv_fz.
            iDestruct 1 as (v lp1 lt1 (Hv_eq & _ & Hlp1 & Hibp1 & Hlt1 & Hibt1 & Hfz1))
              "(Hv & Hmv_l & Hone & Hzero & Hst & Hpf_p & Hpp_p & Hpt_p & Haf_a & Hap_a & Hat_a & Hcont)".
            replace v with (N + 1) in * by lia.
            iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
              with "Hv Hmv_l";
              [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
            iIntros (ft_fz Hft_fz) "[Hv Hmv_l]". iSplitR; [done|].
            iApply ("Hcont" $! lp1 lt1 with "[%] Hv Hmv_l Hone Hzero Hst Hpf_p Hpp_p Hpt_p Haf_a Hap_a Hat_a").
            refine (conj Hlp1 (conj Hibp1 (conj Hlt1 (conj Hibt1 (conj _ _))))).
            + intros u Hu; destruct (Hfz1 u ltac:(lia)) as [Ht Hf]; split; [intros H; exact (proj1 (Ht H)) | exact Hf].
            + intros u Hu Hp1.
              destruct (Hfz1 u ltac:(lia)) as [Ht Hf].
              destruct (frozen_fn_of N ip0 u) eqn:Hfzu; [exact (proj2 (Ht eq_refl)) | rewrite (Hf eq_refl) in Hp1; discriminate].
          - intros rem_v'. unfold Inv_fz.
            iDestruct 1 as (v lp_v lt_v (Hv_eq & Hv_bnd & Hlp_v & Hibp_v & Hlt_v & Hibt_v & Hfz_v))
              "(Hv & Hmv_l & Hone & Hzero & Hst & Hpf_p & Hpp_p & Hpt_p & Haf_a & Hap_a & Hat_a & Hcont)".
            assert (Hv_le : 1 <= v <= N) by lia.
            assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
              with "Hv Hmv_l";
              [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
            iIntros (ft_fz Hft_fz) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
            set (fc := z_nth ip0.(l_frozen) v 0).
            assert (Hlk_fc : ip0.(l_frozen) !! Z.to_nat v = Some fc) by (apply lookup_lt_z_nth; lia).
            assert (Hfc_rng : 0 <= fc <= 1000000000)
              by (unfold fc; eapply Forall_z_nth; [exact (ipwf_ib_frozen _ _ Hprot0) | lia]).
            assert (Hfc_ib : int_bound fc) by (unfold int_bound; lia).
            assert (Hlk_pv : lp_v !! Z.to_nat v = Some (z_nth lp_v v 0)) by (apply lookup_lt_z_nth; lia).
            assert (Hlk_tv : lt_v !! Z.to_nat v = Some (z_nth lt_v v 0)) by (apply lookup_lt_z_nth; lia).
            iStep (wp_decl_int_arr_inc inc_tu _ "fc"%pstring inc_cls "frozen_buf"%pstring "v"%pstring false)
              with "Hpf_p Haf_a Hv Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_fc |].
            iIntros (fc_p) "Hpf_p Haf_a Hv Hst Hfc".
            iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (fc > 0))
                      (fc_p |-> primR Tint 1$m (Vint fc)))
              with "Hfc";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hfc_ib | exact int_bound_0 | solve_cmp] |].
            iSplit; iIntros (Hfc_gt) "Hfc".
            + apply bool_decide_eq_true_1 in Hfc_gt.
              iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "prot_buf"%pstring "v"%pstring "one"%pstring)
                with "Hpp_p Hap_a Hst Hv Hone";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_pv |].
              iIntros "Hpp_p Hap_a Hst Hv Hone".
              iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "v"%pstring "one"%pstring)
                with "Hpt_p Hat_a Hst Hv Hone";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_tv |].
              iIntros "Hpt_p Hat_a Hst Hv Hone".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
              iIntros "Hv". iApply wp_block_nil.
              iApply (Kdel_int_elim fc_p fc); [exact Logic.I | iFrame "Hfc"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_fz. iExists (v + 1), (<[Z.to_nat v := 1]> lp_v), (<[Z.to_nat v := 1]> lt_v).
              iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj _ (conj _ _)))))).
              * rewrite length_insert; exact Hlp_v.
              * apply Forall_insert_Z; [exact Hibp_v | right; reflexivity].
              * rewrite length_insert; exact Hlt_v.
              * apply Forall_insert_Z; [exact Hibt_v | right; reflexivity].
              * intros u Hu; destruct (Z.eq_dec u v) as [-> | Hne].
                -- rewrite !z_nth_insert_eq; [|lia..].
                   assert (Hfzv : frozen_fn_of N ip0 v = true)
                     by (unfold frozen_fn_of; replace ((1 <=? v) && (v <=? N)) with true by lia;
                         simpl; fold fc; apply Z.ltb_lt; lia).
                   split; [intros _; exact (conj eq_refl eq_refl) | rewrite Hfzv; discriminate].
                -- rewrite !z_nth_insert_ne; [exact (Hfz_v u ltac:(lia)) | lia..].
            + apply bool_decide_eq_false_1 in Hfc_gt.
              iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "prot_buf"%pstring "v"%pstring "zero"%pstring)
                with "Hpp_p Hap_a Hst Hv Hzero";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_pv |].
              iIntros "Hpp_p Hap_a Hst Hv Hzero".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
              iIntros "Hv". iApply wp_block_nil.
              iApply (Kdel_int_elim fc_p fc); [exact Logic.I | iFrame "Hfc"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_fz. iExists (v + 1), (<[Z.to_nat v := 0]> lp_v), lt_v.
              iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj Hlt_v (conj Hibt_v _)))))).
              * rewrite length_insert; exact Hlp_v.
              * apply Forall_insert_Z; [exact Hibp_v | left; reflexivity].
              * intros u Hu; destruct (Z.eq_dec u v) as [-> | Hne].
                -- rewrite z_nth_insert_eq; [|lia].
                   assert (Hfzv : frozen_fn_of N ip0 v = false)
                     by (unfold frozen_fn_of; replace ((1 <=? v) && (v <=? N)) with true by lia;
                         simpl; fold fc; apply Z.ltb_ge; lia).
                   split; [rewrite Hfzv; discriminate | intros _; reflexivity].
                -- rewrite z_nth_insert_ne; [exact (Hfz_v u ltac:(lia)) | lia..].
          - unfold Inv_fz. iExists 1, ip0.(l_prot), ip0.(l_tainted). iFrame. iPureIntro.
            exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlp0
                     (conj (ipwf_ib_prot _ _ Hprot0) (conj Hlt0
                     (conj (ipwf_ib_tainted _ _ Hprot0) (fun u Hu => ltac:(lia)))))))). }
        iIntros (lp1 lt1 (Hlp1 & Hibp1 & Hlt1 & Hibt1 & Hfz1 & Hpt_imp1))
          "Hv Hmv_l Hone Hzero Hst Hpf_p Hpp_p Hpt_p Haf_a Hap_a Hat_a".
        unfold rho_fz, ss_fz, K_fz; clear Cont_fz_ty rho_fz ss_fz K_fz.
        (* 6. Loop 2 (`ai = 0 .. num_assumptions - 1`): mark assumptions in `prot_buf` & `tainted_buf` *)
        pose proof (iqwf_na_bnd     _ _ _ Hqry0) as Hna_b.
        pose proof (iqwf_acap_bnd   _ _ _ Hqry0) as Hacap_b.
        pose proof (iqwf_len_assump _ _ _ Hqry0) as Hlass0.
        pose proof (iqwf_assumps    _ _ _ Hqry0) as Hass_v.
        assert (Hna_ib : int_bound iq0.(iq_num_assumptions)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iEval (unfold incQueryR) in "Hqry".
        iDestruct "Hqry" as "(Hna_f & Hacap_f & Hhc_f & Huc_f & Hfc_f & Hcbld_f & Hcbt_f & Hcsz_f & Hpa_p & Hpfl_p & Hpcb_p & Hpc_p & Haa_a & Hafl_a & Hacb_a & Hac_a)".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ai_p) "Hai".
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_ai := r); set (ss_ai := s); set (K_ai := k)
        end.
        set (Cont_ai_ty :=
          (Forall (lp2 lt2 : list Z),
             [| Z.of_nat (length lp2) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lp2 /\
                Z.of_nat (length lt2) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lt2 /\
                (forall u : Z, 1 <= u <= N -> z_nth lp1 u 0 = 1 -> z_nth lp2 u 0 = 1) /\
                (forall u : Z, 1 <= u <= N -> z_nth lp2 u 0 = 1 -> z_nth lt2 u 0 = 1) /\
                (forall idx : Z, 0 <= idx < iq0.(iq_num_assumptions) ->
                   z_nth lp2 (SatModel.lit_var (z_nth iq0.(l_assump) idx 0)) 0 = 1) |] -*
             ai_p  |-> primR Tint 1$m (Vint iq0.(iq_num_assumptions)) -*
             one_p |-> primR Tint 1$m (Vint 1) -*
             this  |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp    |-> structR kernel_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint iq0.(iq_num_assumptions)) -*
             this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr iq0.(p_assump)) -*
             this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             int_arrR 1 iq0.(p_assump) iq0.(l_assump) -*
             int_arrR 1 ip0.(p_prot) lp2 -*
             int_arrR 1 ip0.(p_tainted) lt2 -*
             wp_block inc_tu rho_ai ss_ai K_ai)%I).
        iAssert Cont_ai_ty with "[- Hai Hone Hst Hk Hkst Hna_f Hpa_p Hpp_p Hpt_p Haa_a Hap_a Hat_a]" as "Hcont_ai"; last first.
        { set (Inv_ai := fun (rem_a : nat) =>
            (Exists (ai : Z) (lp_a lt_a : list Z),
               [| ai = iq0.(iq_num_assumptions) - Z.of_nat rem_a /\
                  0 <= ai <= iq0.(iq_num_assumptions) /\
                  Z.of_nat (length lp_a) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lp_a /\
                  Z.of_nat (length lt_a) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lt_a /\
                  (forall u : Z, 1 <= u <= N -> z_nth lp1 u 0 = 1 -> z_nth lp_a u 0 = 1) /\
                  (forall u : Z, 1 <= u <= N -> z_nth lp_a u 0 = 1 -> z_nth lt_a u 0 = 1) /\
                  (forall idx : Z, 0 <= idx < ai ->
                     z_nth lp_a (SatModel.lit_var (z_nth iq0.(l_assump) idx 0)) 0 = 1) |] **
               denoteModule inc_tu **
               ai_p  |-> primR Tint 1$m (Vint ai) **
               one_p |-> primR Tint 1$m (Vint 1) **
               this  |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               kp    |-> structR kernel_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint iq0.(iq_num_assumptions)) **
               this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr iq0.(p_assump)) **
               this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
               int_arrR 1 iq0.(p_assump) iq0.(l_assump) **
               int_arrR 1 ip0.(p_prot) lp_a **
               int_arrR 1 ip0.(p_tainted) lt_a **
               Cont_ai_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ai (Z.to_nat iq0.(iq_num_assumptions))
                    with "[Hai Hone Hst Hk Hkst Hna_f Hpa_p Hpp_p Hpt_p Haa_a Hap_a Hat_a Hcont_ai]").
          - unfold Inv_ai.
            iDestruct 1 as (ai lp2 lt2 (Hai_eq & _ & Hlp2 & Hibp2 & Hlt2 & Hibt2 & Hm12 & Hpt2 & Ha2))
              "(_ & Hai & Hone & Hst & Hk & Hkst & Hna_f & Hpa_p & Hpp_p & Hpt_p & Haa_a & Hap_a & Hat_a & Hcont)".
            replace ai with iq0.(iq_num_assumptions) in * by lia.
            iStep (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                      ai_p this 1 1 1 iq0.(iq_num_assumptions) iq0.(iq_num_assumptions) false)
              with "Hai Hna_f Hst";
              [reflexivity | reflexivity | exact Hna_ib | exact Hna_ib | solve_cmp |].
            iIntros (ft_a Hft_a) "(Hai & Hna_f & Hst)". iSplitR; [done|].
            iApply ("Hcont" $! lp2 lt2 with "[%] Hai Hone Hst Hk Hkst Hna_f Hpa_p Hpp_p Hpt_p Haa_a Hap_a Hat_a");
              exact (conj Hlp2 (conj Hibp2 (conj Hlt2 (conj Hibt2 (conj Hm12 (conj Hpt2 Ha2)))))).
          - intros rem_a'. unfold Inv_ai.
            iDestruct 1 as (ai lp_a lt_a (Hai_eq & Hai_bnd & Hlp_a & Hibp_a & Hlt_a & Hibt_a & Hm1a & Hpta & Haa))
              "(#Hmod' & Hai & Hone & Hst & Hk & Hkst & Hna_f & Hpa_p & Hpp_p & Hpt_p & Haa_a & Hap_a & Hat_a & Hcont)".
            assert (Hai_lt : 0 <= ai < iq0.(iq_num_assumptions)) by lia.
            assert (Hai_ib : int_bound ai) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hai1_ib : int_bound (ai + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            iStep (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                      ai_p this 1 1 1 ai iq0.(iq_num_assumptions) true)
              with "Hai Hna_f Hst";
              [reflexivity | reflexivity | exact Hai_ib | exact Hna_ib | solve_cmp |].
            iIntros (ft_a Hft_a) "(Hai & Hna_f & Hst)". iExists true. iSplitR; [done|].
            set (alit := z_nth iq0.(l_assump) ai 0).
            assert (Hlk_al : iq0.(l_assump) !! Z.to_nat ai = Some alit) by (apply lookup_lt_z_nth; lia).
            assert (Hal_v : CdclModel.valid_lit_n N alit).
            { unfold assump_list_of in Hass_v; rewrite List.Forall_forall in Hass_v.
              eapply proj1; apply Hass_v, In_iff_lookup; exists (Z.to_nat ai).
              rewrite lookup_take_lt; [exact Hlk_al | lia]. }
            pose proof (CdclModel.valid_lit_n_var _ _ Hal_v) as Hav_b.
            set (av := Z.abs alit); change (SatModel.lit_var alit) with av in Hav_b.
            assert (Hal_abs : -2147483647 <= alit <= 2147483647)
              by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
            assert (Hlk_pa : lp_a !! Z.to_nat av = Some (z_nth lp_a av 0)) by (apply lookup_lt_z_nth; lia).
            assert (Hlk_ta : lt_a !! Z.to_nat av = Some (z_nth lt_a av 0)) by (apply lookup_lt_z_nth; lia).
            iStep (wp_decl_int_arr_inc inc_tu _ "alit"%pstring inc_cls "assump_buf"%pstring "ai"%pstring false)
              with "Hpa_p Haa_a Hai Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_al |].
            iIntros (alit_p) "Hpa_p Haa_a Hai Hst Halit".
            iApply (wp_decl_k_abs_lit _ "av"%pstring "alit"%pstring _ _ this kp alit_p 1 1 1 1 alit
                      with "[$Hmod' $Hk $Hst $Hkst $Halit Hai Hone Hna_f Hpa_p Hpp_p Hpt_p Haa_a Hap_a Hat_a Hcont]");
              [discriminate | reflexivity | reflexivity | exact Hal_abs |].
            iIntros (av_p) "Hk Hst Hkst Halit Hav".
            iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "prot_buf"%pstring "av"%pstring "one"%pstring)
              with "Hpp_p Hap_a Hst Hav Hone";
              [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_pa |].
            iIntros "Hpp_p Hap_a Hst Hav Hone".
            iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "av"%pstring "one"%pstring)
              with "Hpt_p Hat_a Hst Hav Hone";
              [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ta |].
            iIntros "Hpt_p Hat_a Hst Hav Hone".
            iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
            iIntros "Hai". iApply wp_block_nil.
            iApply (Kdel_int_elim av_p av); [exact Logic.I | iFrame "Hav"].
            iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
            iApply Kloop_elim_normal. iNext.
            unfold Inv_ai. iExists (ai + 1), (<[Z.to_nat av := 1]> lp_a), (<[Z.to_nat av := 1]> lt_a).
            iFrame "Hmod'"; iFrame. iPureIntro.
            refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
            + rewrite length_insert; exact Hlp_a.
            + apply Forall_insert_Z; [exact Hibp_a | right; reflexivity].
            + rewrite length_insert; exact Hlt_a.
            + apply Forall_insert_Z; [exact Hibt_a | right; reflexivity].
            + intros u Hu H1; destruct (Z.eq_dec u av) as [-> | Hne];
                [rewrite z_nth_insert_eq; [reflexivity | lia] |
                 rewrite z_nth_insert_ne; [exact (Hm1a u Hu H1) | lia..]].
            + intros u Hu H1; destruct (Z.eq_dec u av) as [-> | Hne];
                [rewrite z_nth_insert_eq; [reflexivity | lia] |
                 rewrite z_nth_insert_ne in H1; [|lia..]; rewrite z_nth_insert_ne; [exact (Hpta u Hu H1) | lia..]].
            + intros idx Hidx; destruct (Z.eq_dec idx ai) as [-> | Hnei].
              * fold alit; change (SatModel.lit_var alit) with av; rewrite z_nth_insert_eq; [reflexivity | lia].
              * assert (Hprev : z_nth lp_a (SatModel.lit_var (z_nth iq0.(l_assump) idx 0)) 0 = 1) by exact (Haa idx ltac:(lia)).
                assert (Hv_idx : 1 <= SatModel.lit_var (z_nth iq0.(l_assump) idx 0) <= N).
                { apply CdclModel.valid_lit_n_var.
                  unfold assump_list_of in Hass_v; rewrite List.Forall_forall in Hass_v.
                  eapply proj1; apply Hass_v, In_iff_lookup; exists (Z.to_nat idx).
                  rewrite lookup_take_lt; [apply lookup_lt_z_nth; lia | lia]. }
                destruct (Z.eq_dec (SatModel.lit_var (z_nth iq0.(l_assump) idx 0)) av) as [Heq_v | Hne_v];
                  [rewrite Heq_v z_nth_insert_eq; [reflexivity | lia] |
                   rewrite z_nth_insert_ne; [exact Hprev | lia..]].
          - unfold Inv_ai. iExists 0, lp1, lt1. iFrame "Hmod"; iFrame. iPureIntro.
            exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlp1 (conj Hibp1 (conj Hlt1 (conj Hibt1
                     (conj (fun _ _ H => H) (conj Hpt_imp1 (fun idx Hidx => ltac:(lia)))))))))). }
        iIntros (lp2 lt2 (Hlp2 & Hibp2 & Hlt2 & Hibt2 & Hm12 & Hpt2 & Ha2))
          "Hai Hone Hst Hk Hkst Hna_f Hpa_p Hpp_p Hpt_p Haa_a Hap_a Hat_a".
        unfold rho_ai, ss_ai, K_ai; clear Cont_ai_ty rho_ai ss_ai K_ai.
        (* 7. Conditional Constraint Loop (`if (has_constraint)`, `ci = 0 .. constrain_sz - 1`) *)
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_ac := r); set (ss_ac := s); set (K_ac := k)
        end.
        set (Cont_ac_ty :=
          (Forall (lp_c lt_c : list Z),
             [| Z.of_nat (length lp_c) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lp_c /\
                Z.of_nat (length lt_c) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lt_c /\
                (forall u : Z, 1 <= u <= N -> frozen_fn_of N ip0 u = true -> prot_fn_list N lp_c u = true) /\
                (forall u : Z, 1 <= u <= N -> z_nth lp_c u 0 = 1 -> z_nth lt_c u 0 = 1) /\
                List.Forall (fun a => prot_fn_list N lp_c (SatModel.lit_var a) = true) (assump_list_of iq0) /\
                (match opt_constraint_of iq0 with
                 | None   => True
                 | Some c => c <> [] /\ List.Forall (fun l => prot_fn_list N lp_c (SatModel.lit_var l) = true) c
                 end) |] -*
             one_p |-> primR Tint 1$m (Vint 1) -*
             this  |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp    |-> structR kernel_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool iq0.(iq_has_constraint)) -*
             this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring))   |-> primR Tint 1$m (Vint iq0.(iq_csz)) -*
             this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr iq0.(p_cbuf)) -*
             this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             int_arrR 1 iq0.(p_cbuf) iq0.(l_cbuf) -*
             int_arrR 1 ip0.(p_prot) lp_c -*
             int_arrR 1 ip0.(p_tainted) lt_c -*
             wp_block inc_tu rho_ac ss_ac K_ac)%I).
        iAssert Cont_ac_ty with "[- Hone Hst Hk Hkst Hhc_f Hcsz_f Hpc_p Hpp_p Hpt_p Hac_a Hap_a Hat_a]" as "Hcont_ac"; last first.
        { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ iq0.(iq_has_constraint)
                    (this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool iq0.(iq_has_constraint)) **
                     this |-> structR inc_cls 1$m))
            with "Hhc_f Hst";
            [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "has_constraint"%pstring false); reflexivity |].
          iSplit.
          - iIntros (Hhc_t) "[Hhc_f Hst]".
            pose proof (Hcon_nonempty Hhc_t) as Huc_f_eq; fold iq0 in Huc_f_eq.
            destruct (iqwf_constrain _ _ _ Hqry0 Hhc_t) as [[Hbad _] | [_ [Hcsz_b Hcbuf_v]]]; [congruence|].
            pose proof (iqwf_len_cbuf _ _ _ Hqry0) as Hlcbuf0.
            assert (Hcsz_ib : int_bound iq0.(iq_csz)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ci_p) "Hci".
            match goal with |- context [wp_block inc_tu ?rc (_ :: ?sc) ?kc] =>
              set (rho_ci := rc); set (ss_ci := sc); set (K_ci := kc)
            end.
            set (Inv_ci := fun (rem_c : nat) =>
              (Exists (ci : Z) (lp_ci lt_ci : list Z),
                 [| ci = iq0.(iq_csz) - Z.of_nat rem_c /\
                    0 <= ci <= iq0.(iq_csz) /\
                    Z.of_nat (length lp_ci) = N + 1 /\
                    List.Forall (fun x => x = 0 \/ x = 1) lp_ci /\
                    Z.of_nat (length lt_ci) = N + 1 /\
                    List.Forall (fun x => x = 0 \/ x = 1) lt_ci /\
                    (forall u : Z, 1 <= u <= N -> z_nth lp2 u 0 = 1 -> z_nth lp_ci u 0 = 1) /\
                    (forall u : Z, 1 <= u <= N -> z_nth lp_ci u 0 = 1 -> z_nth lt_ci u 0 = 1) /\
                    (forall idx : Z, 0 <= idx < ci ->
                       z_nth lp_ci (SatModel.lit_var (z_nth iq0.(l_cbuf) idx 0)) 0 = 1) |] **
                 denoteModule inc_tu **
                 ci_p  |-> primR Tint 1$m (Vint ci) **
                 one_p |-> primR Tint 1$m (Vint 1) **
                 this  |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                 kp    |-> structR kernel_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool iq0.(iq_has_constraint)) **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring))   |-> primR Tint 1$m (Vint iq0.(iq_csz)) **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr iq0.(p_cbuf)) **
                 this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                 int_arrR 1 iq0.(p_cbuf) iq0.(l_cbuf) **
                 int_arrR 1 ip0.(p_prot) lp_ci **
                 int_arrR 1 ip0.(p_tainted) lt_ci **
                 Cont_ac_ty)%I).
            iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ci (Z.to_nat iq0.(iq_csz))
                      with "[Hci Hone Hst Hk Hkst Hhc_f Hcsz_f Hpc_p Hpp_p Hpt_p Hac_a Hap_a Hat_a Hcont_ac]").
            + unfold Inv_ci.
              iDestruct 1 as (ci lp_c lt_c (Hci_eq & _ & Hlpc & Hibpc & Hltc & Hibtc & Hm2c & Hptc & Hcb_p))
                "(_ & Hci & Hone & Hst & Hk & Hkst & Hhc_f & Hcsz_f & Hpc_p & Hpp_p & Hpt_p & Hac_a & Hap_a & Hat_a & Hcont)".
              replace ci with iq0.(iq_csz) in * by lia.
              iStep (wp_cmp_local_field inc_tu _ Blt "ci"%pstring inc_cls "constrain_sz"%pstring
                        ci_p this 1 1 1 iq0.(iq_csz) iq0.(iq_csz) false)
                with "Hci Hcsz_f Hst";
                [reflexivity | reflexivity | exact Hcsz_ib | exact Hcsz_ib | solve_cmp |].
              iIntros (ft_c Hft_c) "(Hci & Hcsz_f & Hst)". iSplitR; [done|].
              iApply wp_block_nil.
              iApply (Kdel_int_elim ci_p iq0.(iq_csz)); [exact Logic.I | iFrame "Hci"].
              iApply Kseq_elim_normal.
              iApply ("Hcont" $! lp_c lt_c with "[%] Hone Hst Hk Hkst Hhc_f Hcsz_f Hpc_p Hpp_p Hpt_p Hac_a Hap_a Hat_a").
              refine (conj Hlpc (conj Hibpc (conj Hltc (conj Hibtc (conj _ (conj Hptc (conj _ _))))))).
              * intros u Hu Hfz.
                pose proof (Hm2c u Hu (Hm12 u Hu (proj1 (Hfz1 u Hu) Hfz))) as Hp1.
                unfold prot_fn_list; replace ((1 <=? u) && (u <=? N)) with true by lia; rewrite Hp1; reflexivity.
              * unfold assump_list_of; apply List.Forall_forall; intros a Ha.
                apply In_iff_lookup in Ha as [i Hi]; rewrite lookup_take_Some in Hi; destruct Hi as [Hi Hlt_i].
                assert (Ha_eq : z_nth iq0.(l_assump) (Z.of_nat i) 0 = a) by (apply z_nth_lookup; [lia | rewrite Nat2Z.id; exact Hi]).
                assert (Hva : 1 <= SatModel.lit_var a <= N).
                { apply CdclModel.valid_lit_n_var.
                  unfold assump_list_of in Hass_v; rewrite List.Forall_forall in Hass_v.
                  eapply proj1; apply Hass_v, In_iff_lookup; exists i; rewrite lookup_take_lt; [exact Hi | lia]. }
                pose proof (Hm2c (SatModel.lit_var a) Hva (eq_ind _ (fun x => z_nth lp2 (SatModel.lit_var x) 0 = 1) (Ha2 (Z.of_nat i) ltac:(lia)) a Ha_eq)) as Hpc1.
                unfold prot_fn_list; replace ((1 <=? SatModel.lit_var a) && (SatModel.lit_var a <=? N)) with true by lia; rewrite Hpc1; reflexivity.
              * unfold opt_constraint_of; rewrite Hhc_t Huc_f_eq.
                split.
                -- intros Hnil.
                   assert (Hl0 : length (take (Z.to_nat iq0.(iq_csz)) iq0.(l_cbuf)) = 0%nat) by (rewrite Hnil; reflexivity).
                   rewrite length_take in Hl0; lia.
                -- apply List.Forall_forall; intros l Hl.
                   apply In_iff_lookup in Hl as [i Hi]; rewrite lookup_take_Some in Hi; destruct Hi as [Hi Hlt_i].
                   assert (Hl_eq : z_nth iq0.(l_cbuf) (Z.of_nat i) 0 = l) by (apply z_nth_lookup; [lia | rewrite Nat2Z.id; exact Hi]).
                   assert (Hvl : 1 <= SatModel.lit_var l <= N).
                   { apply CdclModel.valid_lit_n_var; rewrite List.Forall_forall in Hcbuf_v.
                     eapply proj1; apply Hcbuf_v, In_iff_lookup; exists i; rewrite lookup_take_lt; [exact Hi | lia]. }
                   pose proof (Hcb_p (Z.of_nat i) ltac:(lia)) as Hci1; rewrite Hl_eq in Hci1.
                   unfold prot_fn_list; replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true by lia; rewrite Hci1; reflexivity.
            + intros rem_c'. unfold Inv_ci.
              iDestruct 1 as (ci lp_ci lt_ci (Hci_eq & Hci_bnd & Hlpci & Hibpci & Hltci & Hibtci & Hm2ci & Hptci & Hcbci))
                "(#Hmod' & Hci & Hone & Hst & Hk & Hkst & Hhc_f & Hcsz_f & Hpc_p & Hpp_p & Hpt_p & Hac_a & Hap_a & Hat_a & Hcont)".
              assert (Hci_lt : 0 <= ci < iq0.(iq_csz)) by lia.
              assert (Hci_ib : int_bound ci) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              assert (Hci1_ib : int_bound (ci + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              iStep (wp_cmp_local_field inc_tu _ Blt "ci"%pstring inc_cls "constrain_sz"%pstring
                        ci_p this 1 1 1 ci iq0.(iq_csz) true)
                with "Hci Hcsz_f Hst";
                [reflexivity | reflexivity | exact Hci_ib | exact Hcsz_ib | solve_cmp |].
              iIntros (ft_c Hft_c) "(Hci & Hcsz_f & Hst)". iExists true. iSplitR; [done|].
              set (clit := z_nth iq0.(l_cbuf) ci 0).
              assert (Hlk_cl : iq0.(l_cbuf) !! Z.to_nat ci = Some clit) by (apply lookup_lt_z_nth; lia).
              assert (Hcl_v : CdclModel.valid_lit_n N clit).
              { rewrite List.Forall_forall in Hcbuf_v.
                eapply proj1; apply Hcbuf_v, In_iff_lookup; exists (Z.to_nat ci).
                rewrite lookup_take_lt; [exact Hlk_cl | lia]. }
              pose proof (CdclModel.valid_lit_n_var _ _ Hcl_v) as Hcv_b.
              set (cv := Z.abs clit); change (SatModel.lit_var clit) with cv in Hcv_b.
              assert (Hcl_abs : -2147483647 <= clit <= 2147483647)
                by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
              assert (Hlk_pc : lp_ci !! Z.to_nat cv = Some (z_nth lp_ci cv 0)) by (apply lookup_lt_z_nth; lia).
              assert (Hlk_tc : lt_ci !! Z.to_nat cv = Some (z_nth lt_ci cv 0)) by (apply lookup_lt_z_nth; lia).
              iStep (wp_decl_int_arr_inc inc_tu _ "clit"%pstring inc_cls "constrain_buf"%pstring "ci"%pstring false)
                with "Hpc_p Hac_a Hci Hst";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_cl |].
              iIntros (clit_p) "Hpc_p Hac_a Hci Hst Hclit".
              iApply (wp_decl_k_abs_lit _ "cv"%pstring "clit"%pstring _ _ this kp clit_p 1 1 1 1 clit
                        with "[$Hmod' $Hk $Hst $Hkst $Hclit Hci Hone Hhc_f Hcsz_f Hpc_p Hpp_p Hpt_p Hac_a Hap_a Hat_a Hcont]");
                [discriminate | reflexivity | reflexivity | exact Hcl_abs |].
              iIntros (cv_p) "Hk Hst Hkst Hclit Hcv".
              iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "prot_buf"%pstring "cv"%pstring "one"%pstring)
                with "Hpp_p Hap_a Hst Hcv Hone";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_pc |].
              iIntros "Hpp_p Hap_a Hst Hcv Hone".
              iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "cv"%pstring "one"%pstring)
                with "Hpt_p Hat_a Hst Hcv Hone";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_tc |].
              iIntros "Hpt_p Hat_a Hst Hcv Hone".
              iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd _ _ ci_p ci 1 (ci + 1)) with "Hci";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hci_ib | exact int_bound_1 | exact Hci1_ib | reflexivity |].
              iIntros "Hci". iApply wp_block_nil.
              iApply (Kdel_int_elim cv_p cv); [exact Logic.I | iFrame "Hcv"].
              iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_ci. iExists (ci + 1), (<[Z.to_nat cv := 1]> lp_ci), (<[Z.to_nat cv := 1]> lt_ci).
              iFrame "Hmod'"; iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
              * rewrite length_insert; exact Hlpci.
              * apply Forall_insert_Z; [exact Hibpci | right; reflexivity].
              * rewrite length_insert; exact Hltci.
              * apply Forall_insert_Z; [exact Hibtci | right; reflexivity].
              * intros u Hu H1; destruct (Z.eq_dec u cv) as [-> | Hne];
                  [rewrite z_nth_insert_eq; [reflexivity | lia] |
                   rewrite z_nth_insert_ne; [exact (Hm2ci u Hu H1) | lia..]].
              * intros u Hu H1; destruct (Z.eq_dec u cv) as [-> | Hne];
                  [rewrite z_nth_insert_eq; [reflexivity | lia] |
                   rewrite z_nth_insert_ne in H1; [|lia..]; rewrite z_nth_insert_ne; [exact (Hptci u Hu H1) | lia..]].
              * intros idx Hidx; destruct (Z.eq_dec idx ci) as [-> | Hnei].
                -- fold clit; change (SatModel.lit_var clit) with cv; rewrite z_nth_insert_eq; [reflexivity | lia].
                -- assert (Hprev : z_nth lp_ci (SatModel.lit_var (z_nth iq0.(l_cbuf) idx 0)) 0 = 1) by exact (Hcbci idx ltac:(lia)).
                   assert (Hv_idx : 1 <= SatModel.lit_var (z_nth iq0.(l_cbuf) idx 0) <= N).
                   { apply CdclModel.valid_lit_n_var; rewrite List.Forall_forall in Hcbuf_v.
                     eapply proj1; apply Hcbuf_v, In_iff_lookup; exists (Z.to_nat idx).
                     rewrite lookup_take_lt; [apply lookup_lt_z_nth; lia | lia]. }
                   destruct (Z.eq_dec (SatModel.lit_var (z_nth iq0.(l_cbuf) idx 0)) cv) as [Heq_v | Hne_v];
                     [rewrite Heq_v z_nth_insert_eq; [reflexivity | lia] |
                      rewrite z_nth_insert_ne; [exact Hprev | lia..]].
            + unfold Inv_ci. iExists 0, lp2, lt2. iFrame "Hmod"; iFrame. iPureIntro.
              exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlp2 (conj Hibp2 (conj Hlt2 (conj Hibt2
                       (conj (fun _ _ H => H) (conj Hpt2 (fun idx Hidx => ltac:(lia)))))))))).
          - iIntros (Hhc_f_eq) "[Hhc_f Hst]".
            iApply ("Hcont_ac" $! lp2 lt2 with "[%] Hone Hst Hk Hkst Hhc_f Hcsz_f Hpc_p Hpp_p Hpt_p Hac_a Hap_a Hat_a").
            refine (conj Hlp2 (conj Hibp2 (conj Hlt2 (conj Hibt2 (conj _ (conj Hpt2 (conj _ _))))))).
            + intros u Hu Hfz.
              pose proof (Hm12 u Hu (proj1 (Hfz1 u Hu) Hfz)) as Hp1.
              unfold prot_fn_list; replace ((1 <=? u) && (u <=? N)) with true by lia; rewrite Hp1; reflexivity.
            + unfold assump_list_of; apply List.Forall_forall; intros a Ha.
              apply In_iff_lookup in Ha as [i Hi]; rewrite lookup_take_Some in Hi; destruct Hi as [Hi Hlt_i].
              assert (Ha_eq : z_nth iq0.(l_assump) (Z.of_nat i) 0 = a) by (apply z_nth_lookup; [lia | rewrite Nat2Z.id; exact Hi]).
              assert (Hva : 1 <= SatModel.lit_var a <= N).
              { apply CdclModel.valid_lit_n_var.
                unfold assump_list_of in Hass_v; rewrite List.Forall_forall in Hass_v.
                eapply proj1; apply Hass_v, In_iff_lookup; exists i; rewrite lookup_take_lt; [exact Hi | lia]. }
              pose proof (Ha2 (Z.of_nat i) ltac:(lia)) as Hp1; rewrite Ha_eq in Hp1.
              unfold prot_fn_list; replace ((1 <=? SatModel.lit_var a) && (SatModel.lit_var a <=? N)) with true by lia; rewrite Hp1; reflexivity.
            + unfold opt_constraint_of; rewrite Hhc_f_eq; exact Logic.I. }
        iIntros (lp_c lt_c (Hlpc & Hibpc & Hltc & Hibtc & Hfz_cov & Hpt_cov & Hass_cov & Hcon_cov))
          "Hone Hst Hk Hkst Hhc_f Hcsz_f Hpc_p Hpp_p Hpt_p Hac_a Hap_a Hat_a".
        unfold rho_ac, ss_ac, K_ac; clear Cont_ac_ty rho_ac ss_ac K_ac.
        (* Re-pack `incQueryR this 1 iq0` *)
        iAssert (incQueryR this 1 iq0)
          with "[Hna_f Hacap_f Hhc_f Huc_f Hfc_f Hcbld_f Hcbt_f Hcsz_f Hpa_p Hpfl_p Hpcb_p Hpc_p Haa_a Hafl_a Hacb_a Hac_a]"
          as "Hqry".
        { unfold incQueryR; iFrame. }
        (* 8. Count `num_protected` (`pcnt`, `v = 1 .. mv`) *)
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (pcnt_p) "Hpcnt".
        iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring _ _ v_p (N + 1) 1) with "Hv";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
        set (pcnt_tot := Z.of_nat (count_nz_upto lp_c (Z.to_nat N))).
        assert (Hpcnt_tot_b : 0 <= pcnt_tot <= N).
        { unfold pcnt_tot; pose proof (count_nz_upto_le lp_c (Z.to_nat N)); lia. }
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_pc := r); set (ss_pc := s); set (K_pc := k)
        end.
        set (Cont_pc_ty :=
          (v_p    |-> primR Tint 1$m (Vint (N + 1)) -*
           mv_p   |-> primR Tint 1$m (Vint N) -*
           pcnt_p |-> primR Tint 1$m (Vint pcnt_tot) -*
           this   |-> structR inc_cls 1$m -*
           this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) -*
           int_arrR 1 ip0.(p_prot) lp_c -*
           wp_block inc_tu rho_pc ss_pc K_pc)%I).
        iAssert Cont_pc_ty with "[- Hv Hmv_l Hpcnt Hst Hpp_p Hap_a]" as "Hcont_pc"; last first.
        { set (Inv_pc := fun (rem_p : nat) =>
            (Exists (v pcnt : Z),
               [| v = N + 1 - Z.of_nat rem_p /\
                  1 <= v <= N + 1 /\
                  pcnt = Z.of_nat (count_nz_upto lp_c (Z.to_nat (v - 1))) |] **
               v_p    |-> primR Tint 1$m (Vint v) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               pcnt_p |-> primR Tint 1$m (Vint pcnt) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
               int_arrR 1 ip0.(p_prot) lp_c **
               Cont_pc_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_pc (Z.to_nat N)
                    with "[Hv Hmv_l Hpcnt Hst Hpp_p Hap_a Hcont_pc]").
          - unfold Inv_pc.
            iDestruct 1 as (v pcnt (Hv_eq & _ & Hpc_eq)) "(Hv & Hmv_l & Hpcnt & Hst & Hpp_p & Hap_a & Hcont)".
            replace v with (N + 1) in * by lia.
            replace (N + 1 - 1) with N in Hpc_eq by lia; subst pcnt.
            iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
              with "Hv Hmv_l";
              [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
            iIntros (ft_p Hft_p) "[Hv Hmv_l]". iSplitR; [done|].
            iApply ("Hcont" with "Hv Hmv_l Hpcnt Hst Hpp_p Hap_a").
          - intros rem_p'. unfold Inv_pc.
            iDestruct 1 as (v pcnt (Hv_eq & Hv_bnd & Hpc_eq)) "(Hv & Hmv_l & Hpcnt & Hst & Hpp_p & Hap_a & Hcont)".
            assert (Hv_le : 1 <= v <= N) by lia.
            assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            pose proof (count_nz_upto_le lp_c (Z.to_nat (v - 1))) as Hpc_le.
            assert (Hpc_ib : int_bound pcnt) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (Hpc1_ib : int_bound (pcnt + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
              with "Hv Hmv_l";
              [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
            iIntros (ft_p Hft_p) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
            set (pv := z_nth lp_c v 0).
            assert (Hlk_pv : lp_c !! Z.to_nat v = Some pv) by (apply lookup_lt_z_nth; lia).
            assert (Hpv_01 : pv = 0 \/ pv = 1) by (unfold pv; eapply Forall_z_nth; [exact Hibpc | lia]).
            assert (Hpv_ib : int_bound pv) by (unfold int_bound; destruct Hpv_01; lia).
            iStep (wp_decl_int_arr_inc inc_tu _ "p"%pstring inc_cls "prot_buf"%pstring "v"%pstring false)
              with "Hpp_p Hap_a Hv Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_pv |].
            iIntros (p_p) "Hpp_p Hap_a Hv Hst Hp".
            iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (pv > 0))
                      (p_p |-> primR Tint 1$m (Vint pv)))
              with "Hp";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hpv_ib | exact int_bound_0 | solve_cmp] |].
            iSplit; iIntros (Hpv_gt) "Hp".
            + apply bool_decide_eq_true_1 in Hpv_gt.
              assert (Hpv1 : pv = 1) by lia.
              iStep (wp_stmt_op_local_const inc_tu _ "pcnt"%pstring Badd _ _ pcnt_p pcnt 1 (pcnt + 1)) with "Hpcnt";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hpc_ib | exact int_bound_1 | exact Hpc1_ib | reflexivity |].
              iIntros "Hpcnt". iApply wp_block_nil. iApply Kseq_elim_normal.
              iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
              iIntros "Hv". iApply wp_block_nil.
              iApply (Kdel_int_elim p_p pv); [exact Logic.I | iFrame "Hp"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_pc. iExists (v + 1), (pcnt + 1). iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) _)).
              replace (Z.to_nat (v + 1 - 1)) with (S (Z.to_nat (v - 1))) by lia.
              rewrite count_nz_upto_S.
              replace (Z.of_nat (S (Z.to_nat (v - 1)))) with v by lia.
              fold pv; rewrite Hpv1 /=; lia.
            + apply bool_decide_eq_false_1 in Hpv_gt.
              assert (Hpv0 : pv = 0) by lia.
              iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
              iIntros "Hv". iApply wp_block_nil.
              iApply (Kdel_int_elim p_p pv); [exact Logic.I | iFrame "Hp"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_pc. iExists (v + 1), pcnt. iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) _)).
              replace (Z.to_nat (v + 1 - 1)) with (S (Z.to_nat (v - 1))) by lia.
              rewrite count_nz_upto_S.
              replace (Z.of_nat (S (Z.to_nat (v - 1)))) with v by lia.
              fold pv; rewrite Hpv0 /=; lia.
          - unfold Inv_pc. iExists 1, 0. iFrame. iPureIntro.
            exact (conj ltac:(lia) (conj ltac:(lia) eq_refl)). }
        iIntros "Hv Hmv_l Hpcnt Hst Hpp_p Hap_a".
        unfold rho_pc, ss_pc, K_pc; clear Cont_pc_ty rho_pc ss_pc K_pc.
        iStep (wp_stmt_set_field_var inc_tu _ inc_cls "num_protected"%pstring "pcnt"%pstring)
          with "Hnp Hst Hpcnt";
          [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Hnp Hst Hpcnt".
        (* 9. Mark variables of delta original clauses (`oc = synced_orig_clauses .. num_orig_clauses - 1`) *)
        pose proof (iowf_cl_bnd   _ _ _ Horig0) as Hocl_b.
        pose proof (iowf_ccap_bnd _ _ _ Horig0) as Hoccap_b.
        pose proof (iowf_lits_bnd _ _ _ Horig0) as Holits_b.
        pose proof (iowf_lcap_bnd _ _ _ Horig0) as Holcap_b.
        pose proof (iowf_sync_bnd _ _ _ Horig0) as Hosync_b.
        pose proof (iowf_len_off  _ _ _ Horig0) as Hlooff0.
        pose proof (iowf_len_len  _ _ _ Horig0) as Hlolen0.
        pose proof (iowf_len_lits _ _ _ Horig0) as Hlolits0.
        assert (Hnoc_ib : int_bound io0.(io_num_orig_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hsoc_ib : int_bound io0.(io_synced_orig_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iEval (unfold incOrigR) in "Horig".
        iDestruct "Horig" as "(Hnoc_f & Hocc_f & Hnol_f & Holc_f & Habl_f & Habt_f & Hsoc_f & Hpoo_p & Hpol_p & Hpols_p & Hpab_p & Haoo_a & Haol_a & Haols_a & Haab_a)".
        iStep (wp_decl_int_field inc_tu _ "oc"%pstring inc_cls "synced_orig_clauses"%pstring)
          with "Hsoc_f Hst"; [reflexivity|]; iIntros (oc_p) "Hsoc_f Hst Hoc".
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_oc := r); set (ss_oc := s); set (K_oc := k)
        end.
        set (Cont_oc_ty :=
          (Forall lt3 : list Z,
             [| Z.of_nat (length lt3) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lt3 /\
                (forall u : Z, 1 <= u <= N -> z_nth lt_c u 0 = 1 -> z_nth lt3 u 0 = 1) /\
                List.Forall (List.Forall (fun l =>
                  uvar_fn_of N ip0 (SatModel.lit_var l) = true /\
                  tainted_fn_list N lt3 (SatModel.lit_var l) = true)) (F_delta_of io0) |] -*
             oc_p  |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) -*
             one_p |-> primR Tint 1$m (Vint 1) -*
             this  |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp    |-> structR kernel_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) -*
             this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_off)) -*
             this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) -*
             this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             int_arrR 1 io0.(p_orig_off)  io0.(l_orig_off) -*
             int_arrR 1 io0.(p_orig_len)  io0.(l_orig_len) -*
             int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) -*
             int_arrR 1 ip0.(p_tainted) lt3 -*
             wp_block inc_tu rho_oc ss_oc K_oc)%I).
        iAssert Cont_oc_ty with "[- Hoc Hone Hst Hk Hkst Hnoc_f Hpoo_p Hpol_p Hpols_p Hpt_p Haoo_a Haol_a Haols_a Hat_a]" as "Hcont_oc"; last first.
        { set (Inv_oc := fun (rem_oc : nat) =>
            (Exists (oc : Z) (lt_o : list Z),
               [| oc = io0.(io_num_orig_clauses) - Z.of_nat rem_oc /\
                  io0.(io_synced_orig_clauses) <= oc <= io0.(io_num_orig_clauses) /\
                  Z.of_nat (length lt_o) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lt_o /\
                  (forall u : Z, 1 <= u <= N -> z_nth lt_c u 0 = 1 -> z_nth lt_o u 0 = 1) /\
                  (forall cid : Z, io0.(io_synced_orig_clauses) <= cid < oc ->
                     List.Forall (fun l => z_nth lt_o (SatModel.lit_var l) 0 = 1) (orig_clause_at io0 cid)) |] **
               denoteModule inc_tu **
               oc_p  |-> primR Tint 1$m (Vint oc) **
               one_p |-> primR Tint 1$m (Vint 1) **
               this  |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               kp    |-> structR kernel_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) **
               this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_off)) **
               this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) **
               this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
               int_arrR 1 io0.(p_orig_off)  io0.(l_orig_off) **
               int_arrR 1 io0.(p_orig_len)  io0.(l_orig_len) **
               int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
               int_arrR 1 ip0.(p_tainted) lt_o **
               Cont_oc_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_oc
                    (Z.to_nat (io0.(io_num_orig_clauses) - io0.(io_synced_orig_clauses)))
                    with "[Hoc Hone Hst Hk Hkst Hnoc_f Hpoo_p Hpol_p Hpols_p Hpt_p Haoo_a Haol_a Haols_a Hat_a Hcont_oc]").
          - unfold Inv_oc.
            iDestruct 1 as (oc lt3 (Hoc_eq & _ & Hlt3 & Hibt3 & Hmc3 & Hdt3))
              "(_ & Hoc & Hone & Hst & Hk & Hkst & Hnoc_f & Hpoo_p & Hpol_p & Hpols_p & Hpt_p & Haoo_a & Haol_a & Haols_a & Hat_a & Hcont)".
            replace oc with io0.(io_num_orig_clauses) in * by lia.
            iStep (wp_cmp_local_field inc_tu _ Blt "oc"%pstring inc_cls "num_orig_clauses"%pstring
                      oc_p this 1 1 1 io0.(io_num_orig_clauses) io0.(io_num_orig_clauses) false)
              with "Hoc Hnoc_f Hst";
              [reflexivity | reflexivity | exact Hnoc_ib | exact Hnoc_ib | solve_cmp |].
            iIntros (ft_o Hft_o) "(Hoc & Hnoc_f & Hst)". iSplitR; [done|].
            iApply ("Hcont" $! lt3 with "[%] Hoc Hone Hst Hk Hkst Hnoc_f Hpoo_p Hpol_p Hpols_p Hpt_p Haoo_a Haol_a Haols_a Hat_a").
            refine (conj Hlt3 (conj Hibt3 (conj Hmc3 _))).
            unfold F_delta_of; apply List.Forall_forall; intros cl Hcl.
            apply in_map_iff in Hcl as [cid [<- Hcid]]; apply in_map_iff in Hcid as [i [<- Hi]]; apply in_seq in Hi.
            destruct (iowf_clauses _ _ _ Horig0 (Z.of_nat i) ltac:(lia)) as [_ [_ [_ Hcl_v]]].
            pose proof (Hdt3 (Z.of_nat i) ltac:(lia)) as Hcl_t.
            rewrite List.Forall_forall in Hcl_v; rewrite List.Forall_forall in Hcl_t;
              apply List.Forall_forall; intros l Hl.
            destruct (Hcl_v l Hl) as [Hvl Hul]; pose proof (CdclModel.valid_lit_n_var _ _ Hvl).
            split; [exact Hul|].
            unfold tainted_fn_list; replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true by lia.
            rewrite (Hcl_t l Hl); reflexivity.
          - intros rem_oc'. unfold Inv_oc.
            iDestruct 1 as (oc lt_o (Hoc_eq & Hoc_bnd & Hlto & Hibto & Hmco & Hdto))
              "(#Hmod' & Hoc & Hone & Hst & Hk & Hkst & Hnoc_f & Hpoo_p & Hpol_p & Hpols_p & Hpt_p & Haoo_a & Haol_a & Haols_a & Hat_a & Hcont)".
            assert (Hoc_lt : io0.(io_synced_orig_clauses) <= oc < io0.(io_num_orig_clauses)) by lia.
            assert (Hoc_ib : int_bound oc) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hoc1_ib : int_bound (oc + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            iStep (wp_cmp_local_field inc_tu _ Blt "oc"%pstring inc_cls "num_orig_clauses"%pstring
                      oc_p this 1 1 1 oc io0.(io_num_orig_clauses) true)
              with "Hoc Hnoc_f Hst";
              [reflexivity | reflexivity | exact Hoc_ib | exact Hnoc_ib | solve_cmp |].
            iIntros (ft_o Hft_o) "(Hoc & Hnoc_f & Hst)". iExists true. iSplitR; [done|].
            destruct (iowf_clauses _ _ _ Horig0 oc ltac:(lia)) as [Hooff_ge [Holen_b [Hoend_le Hocl_v]]].
            set (o_off := z_nth io0.(l_orig_off) oc 0) in *.
            set (o_len := z_nth io0.(l_orig_len) oc 0) in *.
            assert (Hlk_ooff : io0.(l_orig_off) !! Z.to_nat oc = Some o_off) by (apply lookup_lt_z_nth; lia).
            assert (Hlk_olen : io0.(l_orig_len) !! Z.to_nat oc = Some o_len) by (apply lookup_lt_z_nth; lia).
            assert (Hooff_ib : int_bound o_off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Holen_ib : int_bound o_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_decl_int_arr_inc inc_tu _ "o_off"%pstring inc_cls "orig_off"%pstring "oc"%pstring false)
              with "Hpoo_p Haoo_a Hoc Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_ooff |].
            iIntros (ooff_p) "Hpoo_p Haoo_a Hoc Hst Hooff".
            iStep (wp_decl_int_arr_inc inc_tu _ "o_len"%pstring inc_cls "orig_len"%pstring "oc"%pstring false)
              with "Hpol_p Haol_a Hoc Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_olen |].
            iIntros (olen_p) "Hpol_p Haol_a Hoc Hst Holen".
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (j_p) "Hj".
            set (Inv_oj := fun (rem_j : nat) =>
              (Exists (j : Z) (lt_j : list Z),
                 [| j = o_len - Z.of_nat rem_j /\
                    0 <= j <= o_len /\
                    Z.of_nat (length lt_j) = N + 1 /\
                    List.Forall (fun x => x = 0 \/ x = 1) lt_j /\
                    (forall u : Z, 1 <= u <= N -> z_nth lt_o u 0 = 1 -> z_nth lt_j u 0 = 1) /\
                    (forall idx : Z, 0 <= idx < j ->
                       z_nth lt_j (SatModel.lit_var (z_nth io0.(l_orig_lits) (o_off + idx) 0)) 0 = 1) |] **
                 denoteModule inc_tu **
                 j_p    |-> primR Tint 1$m (Vint j) **
                 ooff_p |-> primR Tint 1$m (Vint o_off) **
                 olen_p |-> primR Tint 1$m (Vint o_len) **
                 oc_p   |-> primR Tint 1$m (Vint oc) **
                 one_p  |-> primR Tint 1$m (Vint 1) **
                 this   |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                 kp     |-> structR kernel_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_off)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                 int_arrR 1 io0.(p_orig_off)  io0.(l_orig_off) **
                 int_arrR 1 io0.(p_orig_len)  io0.(l_orig_len) **
                 int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                 int_arrR 1 ip0.(p_tainted) lt_j **
                 Cont_oc_ty)%I).
            iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_oj (Z.to_nat o_len)
                      with "[Hj Hooff Holen Hoc Hone Hst Hk Hkst Hnoc_f Hpoo_p Hpol_p Hpols_p Hpt_p Haoo_a Haol_a Haols_a Hat_a Hcont]").
            + unfold Inv_oj.
              iDestruct 1 as (j lt_o' (Hj_eq & _ & Hlto' & Hibto' & Hm_oo' & Hoj_t))
                "(#Hmod'' & Hj & Hooff & Holen & Hoc & Hone & Hst & Hk & Hkst & Hnoc_f & Hpoo_p & Hpol_p & Hpols_p & Hpt_p & Haoo_a & Haol_a & Haols_a & Hat_a & Hcont)".
              replace j with o_len in * by lia.
              iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "o_len"%pstring j_p olen_p 1 1 o_len o_len false)
                with "Hj Holen";
                [reflexivity | reflexivity | exact Holen_ib | exact Holen_ib | solve_cmp |].
              iIntros (ft_j Hft_j) "[Hj Holen]". iSplitR; [done|].
              iStep (wp_stmt_op_local_const inc_tu _ "oc"%pstring Badd _ _ oc_p oc 1 (oc + 1)) with "Hoc";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hoc_ib | exact int_bound_1 | exact Hoc1_ib | reflexivity |].
              iIntros "Hoc". iApply wp_block_nil.
              iApply (Kdel_int_elim j_p o_len); [exact Logic.I | iFrame "Hj"].
              iApply (Kdel_int_elim olen_p o_len); [exact Logic.I | iFrame "Holen"].
              iApply (Kdel_int_elim ooff_p o_off); [exact Logic.I | iFrame "Hooff"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_oc. iExists (oc + 1), lt_o'. iFrame "Hmod''"; iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) (conj Hlto' (conj Hibto' (conj (fun u Hu H1 => Hm_oo' u Hu (Hmco u Hu H1)) _))))).
              intros cid Hcid; destruct (Z.eq_dec cid oc) as [-> | Hnec].
              * unfold orig_clause_at; fold o_off o_len.
                apply List.Forall_forall; intros l Hl.
                apply In_iff_lookup in Hl as [k Hk_lk]; unfold z_slice in Hk_lk.
                rewrite lookup_take_Some in Hk_lk; destruct Hk_lk as [Hk_lk Hk_lt]; rewrite lookup_drop in Hk_lk.
                replace (Z.to_nat o_off + k)%nat with (Z.to_nat (o_off + Z.of_nat k)) in Hk_lk by lia.
                assert (Hl_eq : z_nth io0.(l_orig_lits) (o_off + Z.of_nat k) 0 = l) by (apply z_nth_lookup; [lia | exact Hk_lk]).
                rewrite -Hl_eq; exact (Hoj_t (Z.of_nat k) ltac:(lia)).
              * pose proof (Hdto cid ltac:(lia)) as Hprev.
                destruct (iowf_clauses _ _ _ Horig0 cid ltac:(lia)) as [_ [_ [_ Hcid_v]]].
                rewrite List.Forall_forall in Hprev; rewrite List.Forall_forall in Hcid_v;
                  apply List.Forall_forall; intros l Hl.
                exact (Hm_oo' _ (CdclModel.valid_lit_n_var _ _ (proj1 (Hcid_v l Hl))) (Hprev l Hl)).
            + intros rem_j'. unfold Inv_oj.
              iDestruct 1 as (j lt_j (Hj_eq & Hj_bnd & Hltj & Hibtj & Hm_oj & Hoj))
                "(#Hmod'' & Hj & Hooff & Holen & Hoc & Hone & Hst & Hk & Hkst & Hnoc_f & Hpoo_p & Hpol_p & Hpols_p & Hpt_p & Haoo_a & Haol_a & Haols_a & Hat_a & Hcont)".
              assert (Hj_lt : 0 <= j < o_len) by lia.
              assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "o_len"%pstring j_p olen_p 1 1 j o_len true)
                with "Hj Holen";
                [reflexivity | reflexivity | exact Hj_ib | exact Holen_ib | solve_cmp |].
              iIntros (ft_j Hft_j) "[Hj Holen]". iExists true. iSplitR; [done|].
              set (pos := o_off + j).
              assert (Hpos_ib : int_bound pos) by (unfold pos, int_bound, MAX_ARENA_CAP in *; lia).
              set (olit := z_nth io0.(l_orig_lits) pos 0).
              assert (Hlk_olit : io0.(l_orig_lits) !! Z.to_nat pos = Some olit) by (apply lookup_lt_z_nth; unfold pos; lia).
              assert (Holit_v : CdclModel.valid_lit_n N olit).
              { rewrite List.Forall_forall in Hocl_v; eapply proj1; apply Hocl_v, In_iff_lookup; exists (Z.to_nat j).
                unfold orig_clause_at, z_slice; fold o_off o_len.
                rewrite lookup_take_lt; [|lia]; rewrite lookup_drop.
                replace (Z.to_nat o_off + Z.to_nat j)%nat with (Z.to_nat pos) by (unfold pos; lia); exact Hlk_olit. }
              pose proof (CdclModel.valid_lit_n_var _ _ Holit_v) as Hov_b.
              set (ov := Z.abs olit); change (SatModel.lit_var olit) with ov in Hov_b.
              assert (Holit_abs : -2147483647 <= olit <= 2147483647)
                by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
              assert (Hlk_to : lt_j !! Z.to_nat ov = Some (z_nth lt_j ov 0)) by (apply lookup_lt_z_nth; lia).
              iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "o_off"%pstring "j"%pstring Badd _ _
                        ooff_p j_p 1 1 o_off j pos) with "Hooff Hj";
                [discriminate | discriminate | reflexivity | reflexivity | exact Hooff_ib | exact Hj_ib | exact Hpos_ib | reflexivity |].
              iIntros (pos_p) "Hooff Hj Hpos".
              iStep (wp_decl_int_arr_inc inc_tu _ "olit"%pstring inc_cls "orig_lits"%pstring "p"%pstring false)
                with "Hpols_p Haols_a Hpos Hst";
                [discriminate | reflexivity | reflexivity | unfold pos; lia | exact Hlk_olit |].
              iIntros (olit_p) "Hpols_p Haols_a Hpos Hst Holit".
              iApply (wp_decl_k_abs_lit _ "ov"%pstring "olit"%pstring _ _ this kp olit_p 1 1 1 1 olit
                        with "[$Hmod'' $Hk $Hst $Hkst $Holit Hpos Hj Hooff Holen Hoc Hone Hnoc_f Hpoo_p Hpol_p Hpols_p Hpt_p Haoo_a Haol_a Haols_a Hat_a Hcont]");
                [discriminate | reflexivity | reflexivity | exact Holit_abs |].
              iIntros (ov_p) "Hk Hst Hkst Holit Hov".
              iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "ov"%pstring "one"%pstring)
                with "Hpt_p Hat_a Hst Hov Hone";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_to |].
              iIntros "Hpt_p Hat_a Hst Hov Hone".
              iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
              iIntros "Hj". iApply wp_block_nil.
              iApply (Kdel_int_elim ov_p ov); [exact Logic.I | iFrame "Hov"].
              iApply (Kdel_int_elim olit_p olit); [exact Logic.I | iFrame "Holit"].
              iApply (Kdel_int_elim pos_p pos); [exact Logic.I | iFrame "Hpos"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_oj. iExists (j + 1), (<[Z.to_nat ov := 1]> lt_j). iFrame "Hmod''"; iFrame. iPureIntro.
              refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj _ _))))).
              * rewrite length_insert; exact Hltj.
              * apply Forall_insert_Z; [exact Hibtj | right; reflexivity].
              * intros u Hu H1; destruct (Z.eq_dec u ov) as [-> | Hne];
                  [rewrite z_nth_insert_eq; [reflexivity | lia] |
                   rewrite z_nth_insert_ne; [exact (Hm_oj u Hu H1) | lia..]].
              * intros idx Hidx; destruct (Z.eq_dec idx j) as [-> | Hnei].
                -- fold pos olit; change (SatModel.lit_var olit) with ov; rewrite z_nth_insert_eq; [reflexivity | lia].
                -- assert (Hprev : z_nth lt_j (SatModel.lit_var (z_nth io0.(l_orig_lits) (o_off + idx) 0)) 0 = 1) by exact (Hoj idx ltac:(lia)).
                   assert (Hv_idx : 1 <= SatModel.lit_var (z_nth io0.(l_orig_lits) (o_off + idx) 0) <= N).
                   { apply CdclModel.valid_lit_n_var; rewrite List.Forall_forall in Hocl_v; eapply proj1; apply Hocl_v, In_iff_lookup; exists (Z.to_nat idx).
                     unfold orig_clause_at, z_slice; fold o_off o_len; rewrite lookup_take_lt; [|lia]; rewrite lookup_drop.
                     replace (Z.to_nat o_off + Z.to_nat idx)%nat with (Z.to_nat (o_off + idx)) by lia; apply lookup_lt_z_nth; lia. }
                   destruct (Z.eq_dec (SatModel.lit_var (z_nth io0.(l_orig_lits) (o_off + idx) 0)) ov) as [Heq_v | Hne_v];
                     [rewrite Heq_v z_nth_insert_eq; [reflexivity | lia] |
                      rewrite z_nth_insert_ne; [exact Hprev | lia..]].
            + unfold Inv_oj. iExists 0, lt_o. iFrame "Hmod'"; iFrame. iPureIntro.
              exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlto (conj Hibto (conj (fun _ _ H => H) (fun idx Hidx => ltac:(lia))))))).
          - unfold Inv_oc. iExists io0.(io_synced_orig_clauses), lt_c. iFrame "Hmod"; iFrame. iPureIntro.
            exact (conj ltac:(lia) (conj ltac:(lia) (conj Hltc (conj Hibtc (conj (fun _ _ H => H) (fun cid Hcid => ltac:(lia))))))). }
        iIntros (lt3 (Hlt3 & Hibt3 & Hmc3 & Hdelta_v))
          "Hoc Hone Hst Hk Hkst Hnoc_f Hpoo_p Hpol_p Hpols_p Hpt_p Haoo_a Haol_a Haols_a Hat_a".
        unfold rho_oc, ss_oc, K_oc; clear Cont_oc_ty rho_oc ss_oc K_oc.
        (* 10. Taint-Closure Fixpoint (`while (changed)`) *)
        pose proof (ewf_cnt_bnd   _ _ Hewf0) as Hne_b.
        pose proof (ewf_ecap_bnd  _ _ Hewf0) as Hecap_b.
        pose proof (ewf_lcnt_bnd  _ _ Hewf0) as Hnel_b.
        pose proof (ewf_lcap_bnd  _ _ Hewf0) as Helcap_b.
        pose proof (ewf_len_ewits _ _ Hewf0) as Hlew0.
        pose proof (ewf_len_eoffs _ _ Hewf0) as Hleo0.
        pose proof (ewf_len_eszs  _ _ Hewf0) as Hles0.
        pose proof (ewf_len_elits _ _ Hewf0) as Hlel0.
        pose proof (iprep_ext_ent _ Hprep)   as Hne_le_eec; fold e0 ip0 in Hne_le_eec.
        set (next_num := e0.(ke_num_ext)) in *.
        assert (Hnnum_ib : int_bound next_num) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Heec_ib  : int_bound ip0.(ip_ext_ent_cap)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iEval (unfold extR) in "Hext".
        iDestruct "Hext" as "(Hne_f & Hec_f & Hnel_f & Helc_f & Hpmv_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hamv_a & Haew_a & Haeo_a & Haes_a & Hael_a)".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hne_f"; [reflexivity|];
          iIntros (next_num_p) "Hk Hst Hkst Hne_f Hnnum".
        iApply (wp_decl_bool_const inc_tu); iIntros (net_p) "Hnet".
        iStep (wp_decl_int_op_var_const inc_tu _ "guard"%pstring "mv"%pstring Badd _ _
                  mv_p 1 N 1 (N + 1)) with "Hmv_l";
          [discriminate | reflexivity | exact HN_ib | exact int_bound_1 | exact HN1_ib | reflexivity |];
          iIntros (guard_p) "Hmv_l Hguard".
        iApply (wp_decl_bool_const inc_tu); iIntros (ch_p) "Hch".
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_tc := r); set (ss_tc := s); set (K_tc := k)
        end.
        set (Cont_tc_ty :=
          (Forall (lt_tc : list Z) (net_tc : bool) (guard_tc : Z),
             [| Z.of_nat (length lt_tc) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lt_tc /\
                int_bound guard_tc /\
                (forall u : Z, 1 <= u <= N -> z_nth lt3 u 0 = 1 -> z_nth lt_tc u 0 = 1) /\
                IncrementalModel.TaintClosed (tainted_fn_list N lt_tc) (stk_of_ext e0) /\
                (net_tc = false ->
                 forall ei : Z, 0 <= ei < next_num ->
                   tainted_fn_list N lt_tc (SatModel.lit_var (fst (ext_entry_at e0 ei))) = true ->
                   z_nth ip0.(l_ext_ent) ei 0 <> 0 /\
                   List.Forall (fun l => uvar_fn_of N ip0 (SatModel.lit_var l) = true)
                               (snd (ext_entry_at e0 ei))) |] -*
             next_num_p |-> primR Tint 1$m (Vint next_num) -*
             net_p      |-> primR Tbool 1$m (Vbool net_tc) -*
             guard_p    |-> primR Tint 1$m (Vint guard_tc) -*
             ch_p       |-> primR Tbool 1$m (Vbool false) -*
             one_p      |-> primR Tint 1$m (Vint 1) -*
             this       |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp         |-> structR kernel_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))      |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) -*
             this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) -*
             kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) -*
             kp ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) -*
             kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) -*
             kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) -*
             int_arrR 1 ip0.(p_uvar)    ip0.(l_uvar) -*
             int_arrR 1 ip0.(p_tainted) lt_tc -*
             int_arrR 1 ip0.(p_ext_ent) ip0.(l_ext_ent) -*
             int_arrR 1 e0.(p_ewits)    e0.(l_ewits) -*
             int_arrR 1 e0.(p_eoffs)    e0.(l_eoffs) -*
             int_arrR 1 e0.(p_eszs)     e0.(l_eszs) -*
             int_arrR 1 e0.(p_elits)    e0.(l_elits) -*
             wp_block inc_tu rho_tc ss_tc K_tc)%I).
        iAssert Cont_tc_ty
          with "[- Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a]"
          as "Hcont_tc"; last first.
        { set (Inv_tc := fun (rem_tc : nat) =>
            (Exists (lt_cur : list Z) (net_b ch_b : bool) (guard : Z),
               [| Z.of_nat (length lt_cur) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lt_cur /\
                  0 <= guard <= N + 1 /\
                  (forall u : Z, 1 <= u <= N -> z_nth lt3 u 0 = 1 -> z_nth lt_cur u 0 = 1) /\
                  ((if ch_b then Z.to_nat guard else 0%nat) <= rem_tc)%nat /\
                  (ch_b = true ->
                   1 <= guard /\
                   Z.of_nat (Z.to_nat N - count_nz_upto lt_cur (Z.to_nat N)) + 1 <= guard) /\
                  (ch_b = false ->
                   IncrementalModel.TaintClosed (tainted_fn_list N lt_cur) (stk_of_ext e0) /\
                   (net_b = false ->
                    forall ei : Z, 0 <= ei < next_num ->
                      tainted_fn_list N lt_cur (SatModel.lit_var (fst (ext_entry_at e0 ei))) = true ->
                      z_nth ip0.(l_ext_ent) ei 0 <> 0 /\
                      List.Forall (fun l => uvar_fn_of N ip0 (SatModel.lit_var l) = true)
                                  (snd (ext_entry_at e0 ei)))) |] **
               denoteModule inc_tu **
               next_num_p |-> primR Tint 1$m (Vint next_num) **
               net_p      |-> primR Tbool 1$m (Vbool net_b) **
               guard_p    |-> primR Tint 1$m (Vint guard) **
               ch_p       |-> primR Tbool 1$m (Vbool ch_b) **
               one_p      |-> primR Tint 1$m (Vint 1) **
               this       |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               kp         |-> structR kernel_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))      |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
               this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
               this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
               kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
               kp ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
               kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
               kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
               int_arrR 1 ip0.(p_uvar)    ip0.(l_uvar) **
               int_arrR 1 ip0.(p_tainted) lt_cur **
               int_arrR 1 ip0.(p_ext_ent) ip0.(l_ext_ent) **
               int_arrR 1 e0.(p_ewits)    e0.(l_ewits) **
               int_arrR 1 e0.(p_eoffs)    e0.(l_eoffs) **
               int_arrR 1 e0.(p_eszs)     e0.(l_eszs) **
               int_arrR 1 e0.(p_elits)    e0.(l_elits) **
               Cont_tc_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_tc (Z.to_nat (N + 1))
                    with "[Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a Hcont_tc]").
          - unfold Inv_tc.
            iDestruct 1 as (lt_cur net_b ch_b guard (Hltc_l & Hibtc_l & Hg_b & Hm3c & Hrem0 & Hch_t & Hch_f))
              "(_ & Hnnum & Hnet & Hguard & Hch & Hone & Hst & Hk & Hkst & Heecap & Hpu_p & Hpt_p & Hpee_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hau_a & Hat_a & Haee_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcont)".
            destruct ch_b; [destruct (Hch_t eq_refl); lia|].
            destruct (Hch_f eq_refl) as [Htc_done Hnet_done].
            assert (Hg_ib : int_bound guard) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_op_local_bool_only inc_tu _ "changed"%pstring ch_p 1 false) with "Hch"; [reflexivity|].
            iIntros (ft_c Hft_c) "Hch". iSplitR; [done|].
            iApply ("Hcont" $! lt_cur net_b guard
                      with "[%] Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a");
              exact (conj Hltc_l (conj Hibtc_l (conj Hg_ib (conj Hm3c (conj Htc_done Hnet_done))))).
          - intros rem_tc'. unfold Inv_tc.
            iDestruct 1 as (lt_start net_s ch_b guard (Hlts_l & Hibts_l & Hg_b & Hm3s & Hrem_s & Hch_t & Hch_f))
              "(#Hmod' & Hnnum & Hnet & Hguard & Hch & Hone & Hst & Hk & Hkst & Heecap & Hpu_p & Hpt_p & Hpee_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hau_a & Hat_a & Haee_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcont)".
            assert (Hg_ib : int_bound guard) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_op_local_bool_only inc_tu _ "changed"%pstring ch_p 1 ch_b) with "Hch"; [reflexivity|].
            iIntros (ft_c Hft_c) "Hch". iExists ch_b. iSplitR; [done|].
            destruct ch_b; last first.
            { destruct (Hch_f eq_refl) as [Htc_done Hnet_done].
              iApply ("Hcont" $! lt_start net_s guard
                        with "[%] Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a");
                exact (conj Hlts_l (conj Hibts_l (conj Hg_ib (conj Hm3s (conj Htc_done Hnet_done))))). }
            destruct (Hch_t eq_refl) as [Hg_ge1 Hg_pigeon].
            assert (Hg1_ib : int_bound (guard - 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ false
                      (guard_p |-> primR Tint 1$m (Vint guard)))
              with "Hguard";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hg_ib | exact int_bound_0 | solve_cmp] |].
            iSplit; [iIntros (Hbad); discriminate | iIntros (_) "Hguard"].
            iStep (wp_stmt_op_local_const inc_tu _ "guard"%pstring Bsub _ _ guard_p guard 1 (guard - 1)) with "Hguard";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hg_ib | exact int_bound_1 | exact Hg1_ib | reflexivity |].
            iIntros "Hguard".
            iStep (wp_stmt_set_local_bool inc_tu _ "changed"%pstring _ _ ch_p true false) with "Hch";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hch".
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ei_p) "Hei".
            set (Inv_ei := fun (rem_ei : nat) =>
              (Exists (ei : Z) (lt_ei : list Z) (net_ei ch_ei : bool),
                 [| ei = next_num - Z.of_nat rem_ei /\
                    0 <= ei <= next_num /\
                    Z.of_nat (length lt_ei) = N + 1 /\
                    List.Forall (fun x => x = 0 \/ x = 1) lt_ei /\
                    (forall u : Z, 1 <= u <= N -> z_nth lt_start u 0 = 1 -> z_nth lt_ei u 0 = 1) /\
                    (ch_ei = false -> lt_ei = lt_start) /\
                    (ch_ei = true ->
                     exists v_new : Z, 1 <= v_new <= N /\
                       z_nth lt_start v_new 0 = 0 /\ z_nth lt_ei v_new 0 = 1) /\
                    (ch_ei = false ->
                     forall idx : Z, 0 <= idx < ei ->
                       tainted_fn_list N lt_start (SatModel.lit_var (fst (ext_entry_at e0 idx))) = true ->
                       List.Forall (fun l => tainted_fn_list N lt_start (SatModel.lit_var l) = true)
                                   (snd (ext_entry_at e0 idx)) /\
                       (net_ei = false ->
                        z_nth ip0.(l_ext_ent) idx 0 <> 0 /\
                        List.Forall (fun l => uvar_fn_of N ip0 (SatModel.lit_var l) = true)
                                    (snd (ext_entry_at e0 idx)))) |] **
                 denoteModule inc_tu **
                 ei_p       |-> primR Tint 1$m (Vint ei) **
                 next_num_p |-> primR Tint 1$m (Vint next_num) **
                 net_p      |-> primR Tbool 1$m (Vbool net_ei) **
                 guard_p    |-> primR Tint 1$m (Vint (guard - 1)) **
                 ch_p       |-> primR Tbool 1$m (Vbool ch_ei) **
                 one_p      |-> primR Tint 1$m (Vint 1) **
                 this       |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                 kp         |-> structR kernel_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))      |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                 this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                 this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                 int_arrR 1 ip0.(p_uvar)    ip0.(l_uvar) **
                 int_arrR 1 ip0.(p_tainted) lt_ei **
                 int_arrR 1 ip0.(p_ext_ent) ip0.(l_ext_ent) **
                 int_arrR 1 e0.(p_ewits)    e0.(l_ewits) **
                 int_arrR 1 e0.(p_eoffs)    e0.(l_eoffs) **
                 int_arrR 1 e0.(p_eszs)     e0.(l_eszs) **
                 int_arrR 1 e0.(p_elits)    e0.(l_elits) **
                 Cont_tc_ty)%I).
            iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ei (Z.to_nat next_num)
                      with "[Hei Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a Hcont]").
            + unfold Inv_ei.
              iDestruct 1 as (ei lt_end net_end ch_end (Hei_eq & _ & Hlte_l & Hibte_l & Hm_se & Hche_f_eq & Hche_t_ex & Hche_done))
                "(#Hmod'' & Hei & Hnnum & Hnet & Hguard & Hch & Hone & Hst & Hk & Hkst & Heecap & Hpu_p & Hpt_p & Hpee_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hau_a & Hat_a & Haee_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcont)".
              replace ei with next_num in * by lia.
              iStep (wp_cmp_locals inc_tu _ Blt "ei"%pstring "next_num"%pstring ei_p next_num_p 1 1 next_num next_num false)
                with "Hei Hnnum";
                [reflexivity | reflexivity | exact Hnnum_ib | exact Hnnum_ib | solve_cmp |].
              iIntros (ft_e Hft_e) "[Hei Hnnum]". iSplitR; [done|].
              iApply wp_block_nil.
              iApply (Kdel_int_elim ei_p next_num); [exact Logic.I | iFrame "Hei"].
              iApply Kseq_elim_normal. iApply wp_block_nil.
              iApply Kloop_elim_normal. iNext.
              unfold Inv_tc. iExists lt_end, net_end, ch_end, (guard - 1).
              iFrame "Hmod''"; iFrame. iPureIntro.
              refine (conj Hlte_l (conj Hibte_l (conj ltac:(lia) (conj (fun u Hu H1 => Hm_se u Hu (Hm3s u Hu H1)) (conj _ (conj _ _)))))).
              * destruct ch_end; lia.
              * intros Hcht.
                destruct (Hche_t_ex Hcht) as [v_new [Hvn_b [Hvn0 Hvn1]]].
                pose proof (count_nz_upto_set_1 N lt_start v_new ltac:(lia) Hlts_l Hvn_b Hvn0) as Hcnt_s1.
                assert (Hcnt_le : (count_nz_upto (<[Z.to_nat v_new := 1%Z]> lt_start) (Z.to_nat N) <=
                                   count_nz_upto lt_end (Z.to_nat N))%nat).
                { apply count_nz_upto_mono; intros vn Hvn Hnz.
                  destruct (Z.eq_dec (Z.of_nat vn) v_new) as [Heqv | Hnev].
                  - rewrite Heqv Hvn1; discriminate.
                  - rewrite z_nth_insert_ne in Hnz; [|lia..].
                    pose proof (Forall_z_nth _ _ (Z.of_nat vn) 0 Hibts_l ltac:(lia)) as H01; cbn in H01.
                    assert (Hs1 : z_nth lt_start (Z.of_nat vn) 0 = 1) by lia.
                    rewrite (Hm_se (Z.of_nat vn) ltac:(lia) Hs1); discriminate. }
                pose proof (count_nz_upto_le lt_end (Z.to_nat N)); lia.
              * intros Hchf.
                pose proof (Hche_f_eq Hchf) as Hlt_eq; subst lt_end.
                pose proof (Hche_done Hchf) as Hscan.
                split.
                -- apply TaintClosed_from_chron; intros idx Hidx Htw.
                   exact (proj1 (Hscan idx Hidx Htw)).
                -- intros Hnet0 idx Hidx Htw.
                   exact (proj2 (Hscan idx Hidx Htw) Hnet0).
            + intros rem_ei'. unfold Inv_ei.
              iDestruct 1 as (ei lt_ei net_ei ch_ei (Hei_eq & Hei_bnd & Hltei_l & Hibtei_l & Hm_sei & Hchei_f & Hchei_t & Hscan_ei))
                "(#Hmod'' & Hei & Hnnum & Hnet & Hguard & Hch & Hone & Hst & Hk & Hkst & Heecap & Hpu_p & Hpt_p & Hpee_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hau_a & Hat_a & Haee_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcont)".
              assert (Hei_lt : 0 <= ei < next_num) by lia.
              assert (Hei_ib : int_bound ei) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              assert (Hei1_ib : int_bound (ei + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              iStep (wp_cmp_locals inc_tu _ Blt "ei"%pstring "next_num"%pstring ei_p next_num_p 1 1 ei next_num true)
                with "Hei Hnnum";
                [reflexivity | reflexivity | exact Hei_ib | exact Hnnum_ib | solve_cmp |].
              iIntros (ft_e Hft_e) "[Hei Hnnum]". iExists true. iSplitR; [done|].
              destruct (ewf_entries _ _ Hewf0 ei Hei_lt) as [Hwit_v [Heoff_ge [Hesz_b [Heend_le Helits_v]]]].
              set (wit := z_nth e0.(l_ewits) ei 1) in *.
              set (eoff := z_nth e0.(l_eoffs) ei 0) in *.
              set (esz := z_nth e0.(l_eszs) ei 0) in *.
              assert (Hlk_wit : e0.(l_ewits) !! Z.to_nat ei = Some wit) by (apply lookup_lt_z_nth; lia).
              assert (Hlk_eoff : e0.(l_eoffs) !! Z.to_nat ei = Some eoff) by (apply lookup_lt_z_nth; lia).
              assert (Hlk_esz : e0.(l_eszs) !! Z.to_nat ei = Some esz) by (apply lookup_lt_z_nth; lia).
              pose proof (CdclModel.valid_lit_n_var _ _ Hwit_v) as Hwv_b.
              set (wv := Z.abs wit); change (SatModel.lit_var wit) with wv in Hwv_b.
              assert (Hwit_abs : -2147483647 <= wit <= 2147483647)
                by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
              set (tw := z_nth lt_ei wv 0).
              assert (Hlk_tw : lt_ei !! Z.to_nat wv = Some tw) by (apply lookup_lt_z_nth; lia).
              assert (Htw_01 : tw = 0 \/ tw = 1) by (unfold tw; eapply Forall_z_nth; [exact Hibtei_l | lia]).
              assert (Htw_ib : int_bound tw) by (unfold int_bound; destruct Htw_01; lia).
              iStep (wp_decl_k_arr_var _ "wit"%pstring "ext_wits"%pstring "ei"%pstring)
                with "Hk Hst Hkst Hpew_p Haew_a Hei";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_wit |].
              iIntros (wit_p) "Hk Hst Hkst Hpew_p Haew_a Hei Hwit".
              iApply (wp_decl_k_abs_lit _ "wv"%pstring "wit"%pstring _ _ this kp wit_p 1 1 1 1 wit
                        with "[$Hmod'' $Hk $Hst $Hkst $Hwit Hei Hnnum Hnet Hguard Hch Hone Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a Hcont]");
                [discriminate | reflexivity | reflexivity | exact Hwit_abs |].
              iIntros (wv_p) "Hk Hst Hkst Hwit Hwv".
              iStep (wp_decl_int_arr_inc inc_tu _ "tw"%pstring inc_cls "tainted_buf"%pstring "wv"%pstring false)
                with "Hpt_p Hat_a Hwv Hst";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_tw |].
              iIntros (tw_p) "Hpt_p Hat_a Hwv Hst Htw".
              iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (tw <> 0))
                        (tw_p |-> primR Tint 1$m (Vint tw)))
                with "Htw";
                [intros ?; apply wp_cmp_local_const; [reflexivity | exact Htw_ib | exact int_bound_0 | solve_cmp] |].
              iSplit; iIntros (Htw_nz) "Htw".
              * apply bool_decide_eq_true_1 in Htw_nz.
                assert (Hei_lt_eec : ei < ip0.(ip_ext_ent_cap)) by lia.
                iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ true
                          (ei_p |-> primR Tint 1$m (Vint ei) **
                           this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                           this |-> structR inc_cls 1$m))
                  with "Hei Heecap Hst";
                  [intros ?; apply wp_cmp_local_field; [reflexivity | reflexivity | exact Hei_ib | exact Heec_ib | solve_cmp] |].
                iSplit; [|iIntros (Hbad); discriminate].
                iIntros (_) "(Hei & Heecap & Hst)".
                set (ef := z_nth ip0.(l_ext_ent) ei 0).
                assert (Hlk_ef : ip0.(l_ext_ent) !! Z.to_nat ei = Some ef) by (apply lookup_lt_z_nth; lia).
                assert (Hef_01 : ef = 0 \/ ef = 1) by (unfold ef; eapply Forall_z_nth; [exact (ipwf_ib_ext_ent _ _ Hprot0) | lia]).
                assert (Hef_ib : int_bound ef) by (unfold int_bound; destruct Hef_01; lia).
                iStep (wp_decl_int_arr_inc inc_tu _ "ef"%pstring inc_cls "ext_entailed_buf"%pstring "ei"%pstring false)
                  with "Hpee_p Haee_a Hei Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_ef |].
                iIntros (ef_p) "Hpee_p Haee_a Hei Hst Hef".
                set (net_ef := if Z.eqb ef 0 then true else net_ei).
                match goal with |- context [wp_block inc_tu ?r_ef (_ :: ?s_ef) ?k_ef] =>
                  set (rho_ef := r_ef); set (ss_ef := s_ef); set (K_ef := k_ef)
                end.
                iAssert (ef_p |-> primR Tint 1$m (Vint ef) -*
                         net_p |-> primR Tbool 1$m (Vbool net_ef) -*
                         wp_block inc_tu rho_ef ss_ef K_ef)%I
                  with "[- Hef Hnet]" as "Hjoin_ef"; last first.
                { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (Z.eqb ef 0)
                            (ef_p |-> primR Tint 1$m (Vint ef)))
                    with "Hef";
                    [intros ?; apply wp_cmp_local_const;
                       [reflexivity | exact Hef_ib | exact int_bound_0 | simpl; destruct (Z.eqb_spec ef 0); solve_cmp] |].
                  iSplit; iIntros (Hef_z) "Hef".
                  - subst net_ef; rewrite Hef_z.
                    iStep (wp_stmt_set_local_bool inc_tu _ "non_ent_tainted"%pstring _ _ net_p net_ei true) with "Hnet";
                      [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hnet".
                    iApply wp_block_nil. iApply Kseq_elim_normal.
                    iApply ("Hjoin_ef" with "Hef Hnet").
                  - subst net_ef; rewrite Hef_z.
                    iApply ("Hjoin_ef" with "Hef Hnet"). }
                iIntros "Hef Hnet".
                unfold rho_ef, ss_ef, K_ef; clear rho_ef ss_ef K_ef.
                iApply wp_block_nil.
                iApply (Kdel_int_elim ef_p ef); [exact Logic.I | iFrame "Hef"].
                iApply Kseq_elim_normal.
                assert (Heoff_ib : int_bound eoff) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hesz_ib  : int_bound esz)  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_decl_k_arr_var _ "eoff"%pstring "ext_offsets"%pstring "ei"%pstring)
                  with "Hk Hst Hkst Hpeo_p Haeo_a Hei";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_eoff |].
                iIntros (eoff_p) "Hk Hst Hkst Hpeo_p Haeo_a Hei Heoff".
                iStep (wp_decl_k_arr_var _ "esz"%pstring "ext_sizes"%pstring "ei"%pstring)
                  with "Hk Hst Hkst Hpes_p Haes_a Hei";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_esz |].
                iIntros (esz_p) "Hk Hst Hkst Hpes_p Haes_a Hei Hesz".
                iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (j_p) "Hj".
                set (Inv_ej := fun (rem_j : nat) =>
                  (Exists (j : Z) (lt_j : list Z) (net_j ch_j : bool),
                     [| j = esz - Z.of_nat rem_j /\
                        0 <= j <= esz /\
                        Z.of_nat (length lt_j) = N + 1 /\
                        List.Forall (fun x => x = 0 \/ x = 1) lt_j /\
                        (forall u : Z, 1 <= u <= N -> z_nth lt_start u 0 = 1 -> z_nth lt_j u 0 = 1) /\
                        (ch_j = false -> ch_ei = false /\ lt_j = lt_start) /\
                        (ch_j = true ->
                         exists v_new : Z, 1 <= v_new <= N /\
                           z_nth lt_start v_new 0 = 0 /\ z_nth lt_j v_new 0 = 1) /\
                        (ch_j = false ->
                         forall k : Z, 0 <= k < j ->
                           z_nth lt_start (SatModel.lit_var (z_nth e0.(l_elits) (eoff + k) 0)) 0 = 1) /\
                        (net_j = false ->
                         net_ef = false /\
                         forall k : Z, 0 <= k < j ->
                           uvar_fn_of N ip0 (SatModel.lit_var (z_nth e0.(l_elits) (eoff + k) 0)) = true) |] **
                     denoteModule inc_tu **
                     j_p        |-> primR Tint 1$m (Vint j) **
                     eoff_p     |-> primR Tint 1$m (Vint eoff) **
                     esz_p      |-> primR Tint 1$m (Vint esz) **
                     tw_p       |-> primR Tint 1$m (Vint tw) **
                     wv_p       |-> primR Tint 1$m (Vint wv) **
                     wit_p      |-> primR Tint 1$m (Vint wit) **
                     ei_p       |-> primR Tint 1$m (Vint ei) **
                     next_num_p |-> primR Tint 1$m (Vint next_num) **
                     net_p      |-> primR Tbool 1$m (Vbool net_j) **
                     guard_p    |-> primR Tint 1$m (Vint (guard - 1)) **
                     ch_p       |-> primR Tbool 1$m (Vbool ch_j) **
                     one_p      |-> primR Tint 1$m (Vint 1) **
                     this       |-> structR inc_cls 1$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                     kp         |-> structR kernel_cls 1$m **
                     this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))      |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                     this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
                     this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                     this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
                     kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
                     kp ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
                     kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
                     kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                     int_arrR 1 ip0.(p_uvar)    ip0.(l_uvar) **
                     int_arrR 1 ip0.(p_tainted) lt_j **
                     int_arrR 1 ip0.(p_ext_ent) ip0.(l_ext_ent) **
                     int_arrR 1 e0.(p_ewits)    e0.(l_ewits) **
                     int_arrR 1 e0.(p_eoffs)    e0.(l_eoffs) **
                     int_arrR 1 e0.(p_eszs)     e0.(l_eszs) **
                     int_arrR 1 e0.(p_elits)    e0.(l_elits) **
                     Cont_tc_ty)%I).
                iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ej (Z.to_nat esz)
                          with "[Hj Heoff Hesz Htw Hwv Hwit Hei Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a Hcont]").
                -- unfold Inv_ej.
                   iDestruct 1 as (j lt_ej net_ej ch_ej (Hj_eq & _ & Hltej_l & Hibtej_l & Hm_sej & Hchej_f & Hchej_t & Hej_t & Hej_u))
                     "(#Hmod3 & Hj & Heoff & Hesz & Htw & Hwv & Hwit & Hei & Hnnum & Hnet & Hguard & Hch & Hone & Hst & Hk & Hkst & Heecap & Hpu_p & Hpt_p & Hpee_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hau_a & Hat_a & Haee_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcont)".
                   replace j with esz in * by lia.
                   iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "esz"%pstring j_p esz_p 1 1 esz esz false)
                     with "Hj Hesz";
                     [reflexivity | reflexivity | exact Hesz_ib | exact Hesz_ib | solve_cmp |].
                   iIntros (ft_j Hft_j) "[Hj Hesz]". iSplitR; [done|].
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim j_p esz); [exact Logic.I | iFrame "Hj"].
                   iApply (Kdel_int_elim esz_p esz); [exact Logic.I | iFrame "Hesz"].
                   iApply (Kdel_int_elim eoff_p eoff); [exact Logic.I | iFrame "Heoff"].
                   iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const inc_tu _ "ei"%pstring Badd _ _ ei_p ei 1 (ei + 1)) with "Hei";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hei_ib | exact int_bound_1 | exact Hei1_ib | reflexivity |].
                   iIntros "Hei". iApply wp_block_nil.
                   iApply (Kdel_int_elim tw_p tw); [exact Logic.I | iFrame "Htw"].
                   iApply (Kdel_int_elim wv_p wv); [exact Logic.I | iFrame "Hwv"].
                   iApply (Kdel_int_elim wit_p wit); [exact Logic.I | iFrame "Hwit"].
                   iApply Kloop_elim_normal. iNext.
                   unfold Inv_ei. iExists (ei + 1), lt_ej, net_ej, ch_ej.
                   iFrame "Hmod3"; iFrame. iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Hltej_l (conj Hibtej_l (conj Hm_sej
                            (conj (fun H => proj2 (Hchej_f H)) (conj Hchej_t _))))))).
                   intros Hchf idx Hidx Htw_s.
                   destruct (Hchej_f Hchf) as [Hchei0 Hlt_eq].
                   destruct (Z.eq_dec idx ei) as [-> | Hne_idx].
                   ++ split.
                      ** unfold ext_entry_at; cbn [snd]; fold eoff esz.
                         apply List.Forall_forall; intros l Hl.
                         pose proof (List.Forall_forall (CdclModel.valid_lit_n N) (z_slice e0.(l_elits) eoff esz)) as [Hfv _].
                         pose proof (CdclModel.valid_lit_n_var _ _ (Hfv Helits_v l Hl)) as Hvl_b.
                         apply In_iff_lookup in Hl as [kn Hkn]; unfold z_slice in Hkn.
                         rewrite lookup_take_Some in Hkn; destruct Hkn as [Hkn Hkn_lt]; rewrite lookup_drop in Hkn.
                         replace (Z.to_nat eoff + kn)%nat with (Z.to_nat (eoff + Z.of_nat kn)) in Hkn by lia.
                         assert (Hl_eq : z_nth e0.(l_elits) (eoff + Z.of_nat kn) 0 = l) by (apply z_nth_lookup; [lia | exact Hkn]).
                         pose proof (Hej_t Hchf (Z.of_nat kn) ltac:(lia)) as Ht1; rewrite Hl_eq in Ht1.
                         unfold tainted_fn_list; replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true by lia; rewrite Ht1; reflexivity.
                      ** intros Hnet0; destruct (Hej_u Hnet0) as [Hnef0 Hu_all].
                         unfold net_ef in Hnef0.
                         assert (Hef_nz : ef <> 0) by (destruct (Z.eqb_spec ef 0); [discriminate | assumption]).
                         split; [exact Hef_nz|].
                         unfold ext_entry_at; cbn [snd]; fold eoff esz.
                         apply List.Forall_forall; intros l Hl.
                         apply In_iff_lookup in Hl as [kn Hkn]; unfold z_slice in Hkn.
                         rewrite lookup_take_Some in Hkn; destruct Hkn as [Hkn Hkn_lt]; rewrite lookup_drop in Hkn.
                         replace (Z.to_nat eoff + kn)%nat with (Z.to_nat (eoff + Z.of_nat kn)) in Hkn by lia.
                         assert (Hl_eq : z_nth e0.(l_elits) (eoff + Z.of_nat kn) 0 = l) by (apply z_nth_lookup; [lia | exact Hkn]).
                         rewrite -Hl_eq; exact (Hu_all (Z.of_nat kn) ltac:(lia)).
                   ++ destruct (Hscan_ei Hchei0 idx ltac:(lia) Htw_s) as [Ht_prev Hu_prev].
                      split; [exact Ht_prev|].
                      intros Hnet0; destruct (Hej_u Hnet0) as [Hnef0 _].
                      unfold net_ef in Hnef0.
                      assert (Hnetei0 : net_ei = false) by (destruct (Z.eqb ef 0); [discriminate | exact Hnef0]).
                      exact (Hu_prev Hnetei0).
                -- intros rem_j'. unfold Inv_ej.
                   iDestruct 1 as (j lt_j net_j ch_j (Hj_eq & Hj_bnd & Hltj_l & Hibtj_l & Hm_sj & Hchj_f & Hchj_t & Hj_t & Hj_u))
                     "(#Hmod3 & Hj & Heoff & Hesz & Htw & Hwv & Hwit & Hei & Hnnum & Hnet & Hguard & Hch & Hone & Hst & Hk & Hkst & Heecap & Hpu_p & Hpt_p & Hpee_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hau_a & Hat_a & Haee_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcont)".
                   assert (Hj_lt : 0 <= j < esz) by lia.
                   assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "esz"%pstring j_p esz_p 1 1 j esz true)
                     with "Hj Hesz";
                     [reflexivity | reflexivity | exact Hj_ib | exact Hesz_ib | solve_cmp |].
                   iIntros (ft_j Hft_j) "[Hj Hesz]". iExists true. iSplitR; [done|].
                   set (pos := eoff + j).
                   assert (Hpos_ib : int_bound pos) by (unfold pos, int_bound, MAX_ARENA_CAP in *; lia).
                   set (elit := z_nth e0.(l_elits) pos 0).
                   assert (Hlk_elit : e0.(l_elits) !! Z.to_nat pos = Some elit) by (apply lookup_lt_z_nth; unfold pos; lia).
                   assert (Helit_v : CdclModel.valid_lit_n N elit).
                   { rewrite List.Forall_forall in Helits_v; apply Helits_v, In_iff_lookup; exists (Z.to_nat j).
                     unfold z_slice; rewrite lookup_take_lt; [|lia]; rewrite lookup_drop.
                     replace (Z.to_nat eoff + Z.to_nat j)%nat with (Z.to_nat pos) by (unfold pos; lia); exact Hlk_elit. }
                   pose proof (CdclModel.valid_lit_n_var _ _ Helit_v) as Hev_b.
                   set (ev := Z.abs elit); change (SatModel.lit_var elit) with ev in Hev_b.
                   assert (Helit_abs : -2147483647 <= elit <= 2147483647)
                     by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
                   set (tev := z_nth lt_j ev 0).
                   assert (Hlk_tev : lt_j !! Z.to_nat ev = Some tev) by (apply lookup_lt_z_nth; lia).
                   assert (Htev_01 : tev = 0 \/ tev = 1) by (unfold tev; eapply Forall_z_nth; [exact Hibtj_l | lia]).
                   assert (Htev_ib : int_bound tev) by (unfold int_bound; destruct Htev_01; lia).
                   set (uflag := z_nth ip0.(l_uvar) ev 0).
                   assert (Hlk_uf : ip0.(l_uvar) !! Z.to_nat ev = Some uflag) by (apply lookup_lt_z_nth; lia).
                   assert (Huf_01 : uflag = 0 \/ uflag = 1) by (unfold uflag; eapply Forall_z_nth; [exact (ipwf_ib_uvar _ _ Hprot0) | lia]).
                   assert (Huf_ib : int_bound uflag) by (unfold int_bound; destruct Huf_01; lia).
                   iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "eoff"%pstring "j"%pstring Badd _ _
                             eoff_p j_p 1 1 eoff j pos) with "Heoff Hj";
                     [discriminate | discriminate | reflexivity | reflexivity | exact Heoff_ib | exact Hj_ib | exact Hpos_ib | reflexivity |].
                   iIntros (pos_p) "Heoff Hj Hpos".
                   iStep (wp_decl_k_arr_var _ "elit"%pstring "ext_lits"%pstring "p"%pstring)
                     with "Hk Hst Hkst Hpel_p Hael_a Hpos";
                     [discriminate | reflexivity | reflexivity | unfold pos; lia | exact Hlk_elit |].
                   iIntros (elit_p) "Hk Hst Hkst Hpel_p Hael_a Hpos Helit".
                   iApply (wp_decl_k_abs_lit _ "ev"%pstring "elit"%pstring _ _ this kp elit_p 1 1 1 1 elit
                             with "[$Hmod3 $Hk $Hst $Hkst $Helit Hpos Hj Heoff Hesz Htw Hwv Hwit Hei Hnnum Hnet Hguard Hch Hone Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a Hcont]");
                     [discriminate | reflexivity | reflexivity | exact Helit_abs |].
                   iIntros (ev_p) "Hk Hst Hkst Helit Hev".
                   iStep (wp_decl_int_arr_inc inc_tu _ "tev"%pstring inc_cls "tainted_buf"%pstring "ev"%pstring false)
                     with "Hpt_p Hat_a Hev Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_tev |].
                   iIntros (tev_p) "Hpt_p Hat_a Hev Hst Htev".
                   iStep (wp_decl_int_arr_inc inc_tu _ "uflag"%pstring inc_cls "user_var_buf"%pstring "ev"%pstring false)
                     with "Hpu_p Hau_a Hev Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_uf |].
                   iIntros (uf_p) "Hpu_p Hau_a Hev Hst Huf".
                   (* `if (uflag == 0) { non_ent_tainted = true; }` *)
                   set (net_j1 := if Z.eqb uflag 0 then true else net_j).
                   match goal with |- context [wp_block inc_tu ?r_uf (_ :: ?s_uf) ?k_uf] =>
                     set (rho_uf := r_uf); set (ss_uf := s_uf); set (K_uf := k_uf)
                   end.
                   iAssert (uf_p |-> primR Tint 1$m (Vint uflag) -*
                            net_p |-> primR Tbool 1$m (Vbool net_j1) -*
                            wp_block inc_tu rho_uf ss_uf K_uf)%I
                     with "[- Huf Hnet]" as "Hjoin_uf"; last first.
                   { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (Z.eqb uflag 0)
                               (uf_p |-> primR Tint 1$m (Vint uflag)))
                       with "Huf";
                       [intros ?; apply wp_cmp_local_const;
                          [reflexivity | exact Huf_ib | exact int_bound_0 | simpl; destruct (Z.eqb_spec uflag 0); solve_cmp] |].
                     iSplit; iIntros (Huf_z) "Huf".
                     - subst net_j1; rewrite Huf_z.
                       iStep (wp_stmt_set_local_bool inc_tu _ "non_ent_tainted"%pstring _ _ net_p net_j true) with "Hnet";
                         [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hnet".
                       iApply wp_block_nil. iApply Kseq_elim_normal.
                       iApply ("Hjoin_uf" with "Huf Hnet").
                     - subst net_j1; rewrite Huf_z.
                       iApply ("Hjoin_uf" with "Huf Hnet"). }
                   iIntros "Huf Hnet".
                   unfold rho_uf, ss_uf, K_uf; clear rho_uf ss_uf K_uf.
                   (* `if (tev == 0) { tainted_buf[ev] = one; changed = true; }` *)
                   set (lt_j1 := if Z.eqb tev 0 then <[Z.to_nat ev := 1]> lt_j else lt_j).
                   set (ch_j1 := if Z.eqb tev 0 then true else ch_j).
                   match goal with |- context [wp_block inc_tu ?r_tv (_ :: ?s_tv) ?k_tv] =>
                     set (rho_tv := r_tv); set (ss_tv := s_tv); set (K_tv := k_tv)
                   end.
                   iAssert (tev_p |-> primR Tint 1$m (Vint tev) -*
                            ev_p  |-> primR Tint 1$m (Vint ev) -*
                            one_p |-> primR Tint 1$m (Vint 1) -*
                            ch_p  |-> primR Tbool 1$m (Vbool ch_j1) -*
                            this  |-> structR inc_cls 1$m -*
                            this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
                            int_arrR 1 ip0.(p_tainted) lt_j1 -*
                            wp_block inc_tu rho_tv ss_tv K_tv)%I
                     with "[- Htev Hev Hone Hch Hst Hpt_p Hat_a]" as "Hjoin_tv"; last first.
                   { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (Z.eqb tev 0)
                               (tev_p |-> primR Tint 1$m (Vint tev)))
                       with "Htev";
                       [intros ?; apply wp_cmp_local_const;
                          [reflexivity | exact Htev_ib | exact int_bound_0 | simpl; destruct (Z.eqb_spec tev 0); solve_cmp] |].
                     iSplit; iIntros (Htv_z) "Htev".
                     - subst lt_j1 ch_j1; rewrite Htv_z.
                       iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "ev"%pstring "one"%pstring)
                         with "Hpt_p Hat_a Hst Hev Hone";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_tev |].
                       iIntros "Hpt_p Hat_a Hst Hev Hone".
                       iStep (wp_stmt_set_local_bool inc_tu _ "changed"%pstring _ _ ch_p ch_j true) with "Hch";
                         [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hch".
                       iApply wp_block_nil. iApply Kseq_elim_normal.
                       iApply ("Hjoin_tv" with "Htev Hev Hone Hch Hst Hpt_p Hat_a").
                     - subst lt_j1 ch_j1; rewrite Htv_z.
                       iApply ("Hjoin_tv" with "Htev Hev Hone Hch Hst Hpt_p Hat_a"). }
                   iIntros "Htev Hev Hone Hch Hst Hpt_p Hat_a".
                   unfold rho_tv, ss_tv, K_tv; clear rho_tv ss_tv K_tv.
                   iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                   iIntros "Hj". iApply wp_block_nil.
                   iApply (Kdel_int_elim uf_p uflag); [exact Logic.I | iFrame "Huf"].
                   iApply (Kdel_int_elim tev_p tev); [exact Logic.I | iFrame "Htev"].
                   iApply (Kdel_int_elim ev_p ev); [exact Logic.I | iFrame "Hev"].
                   iApply (Kdel_int_elim elit_p elit); [exact Logic.I | iFrame "Helit"].
                   iApply (Kdel_int_elim pos_p pos); [exact Logic.I | iFrame "Hpos"].
                   iApply Kloop_elim_normal. iNext.
                   unfold Inv_ej. iExists (j + 1), lt_j1, net_j1, ch_j1.
                   iFrame "Hmod3"; iFrame. iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
                   ++ unfold lt_j1; destruct (Z.eqb tev 0); [rewrite length_insert |]; exact Hltj_l.
                   ++ unfold lt_j1; destruct (Z.eqb tev 0); [apply Forall_insert_Z; [exact Hibtj_l | right; reflexivity] | exact Hibtj_l].
                   ++ intros u Hu H1; unfold lt_j1; destruct (Z.eqb tev 0); [|exact (Hm_sj u Hu H1)].
                      destruct (Z.eq_dec u ev) as [-> | Hne];
                        [rewrite z_nth_insert_eq; [reflexivity | lia] |
                         rewrite z_nth_insert_ne; [exact (Hm_sj u Hu H1) | lia..]].
                   ++ unfold ch_j1, lt_j1; destruct (Z.eqb tev 0); [discriminate | exact Hchj_f].
                   ++ unfold ch_j1, lt_j1; destruct (Z.eqb_spec tev 0) as [Htev0 | _].
                      ** intros _; exists ev; refine (conj Hev_b (conj _ _)).
                         --- pose proof (Forall_z_nth _ _ ev 0 Hibts_l ltac:(lia)) as H01s.
                             destruct H01s as [Hs0 | Hs1]; [exact Hs0|].
                             pose proof (Hm_sj ev Hev_b Hs1) as Hj1; unfold tev in Htev0; congruence.
                         --- rewrite z_nth_insert_eq; [reflexivity | lia].
                      ** exact Hchj_t.
                   ++ unfold ch_j1; destruct (Z.eqb_spec tev 0) as [_ | Htev_nz]; [discriminate|].
                      intros Hchf0 k Hk_b.
                      destruct (Hchj_f Hchf0) as [_ Hlt_eq].
                      destruct (Z.eq_dec k j) as [-> | Hnek].
                      ** fold pos elit; change (SatModel.lit_var elit) with ev.
                         assert (Htev1 : tev = 1) by lia.
                         unfold tev in Htev1; rewrite Hlt_eq in Htev1; exact Htev1.
                      ** exact (Hj_t Hchf0 k ltac:(lia)).
                   ++ unfold net_j1; destruct (Z.eqb_spec uflag 0) as [_ | Huf_nz]; [discriminate|].
                      intros Hnet0; destruct (Hj_u Hnet0) as [Hnef0 Hu_prev].
                      split; [exact Hnef0|].
                      intros k Hk_b; destruct (Z.eq_dec k j) as [-> | Hnek].
                      ** fold pos elit; change (SatModel.lit_var elit) with ev.
                         assert (Huf1 : uflag = 1) by lia.
                         unfold uvar_fn_of; replace ((1 <=? ev) && (ev <=? N)) with true by lia.
                         fold uflag; rewrite Huf1; reflexivity.
                      ** exact (Hu_prev k ltac:(lia)).
                -- unfold Inv_ej. iExists 0, lt_ei, net_ef, ch_ei.
                   iFrame "Hmod''"; iFrame. iPureIntro.
                   exact (conj ltac:(lia) (conj ltac:(lia) (conj Hltei_l (conj Hibtei_l (conj Hm_sei
                            (conj (fun H => conj H (Hchei_f H)) (conj Hchei_t
                            (conj (fun _ k Hk => ltac:(lia)) (fun H => conj H (fun k Hk => ltac:(lia))))))))))).
              * apply bool_decide_eq_false_1 in Htw_nz.
                assert (Htw0 : tw = 0) by lia.
                iStep (wp_stmt_op_local_const inc_tu _ "ei"%pstring Badd _ _ ei_p ei 1 (ei + 1)) with "Hei";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hei_ib | exact int_bound_1 | exact Hei1_ib | reflexivity |].
                iIntros "Hei". iApply wp_block_nil.
                iApply (Kdel_int_elim tw_p tw); [exact Logic.I | iFrame "Htw"].
                iApply (Kdel_int_elim wv_p wv); [exact Logic.I | iFrame "Hwv"].
                iApply (Kdel_int_elim wit_p wit); [exact Logic.I | iFrame "Hwit"].
                iApply Kloop_elim_normal. iNext.
                unfold Inv_ei. iExists (ei + 1), lt_ei, net_ei, ch_ei.
                iFrame "Hmod''"; iFrame. iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hltei_l (conj Hibtei_l (conj Hm_sei
                         (conj Hchei_f (conj Hchei_t _))))))).
                intros Hchf idx Hidx Htw_s.
                destruct (Z.eq_dec idx ei) as [-> | Hne_idx].
                -- exfalso; pose proof (Hchei_f Hchf) as Hlt_eq.
                   unfold ext_entry_at in Htw_s; cbn [fst] in Htw_s; fold wit in Htw_s; change (SatModel.lit_var wit) with wv in Htw_s.
                   unfold tainted_fn_list in Htw_s; replace ((1 <=? wv) && (wv <=? N)) with true in Htw_s by lia; simpl in Htw_s.
                   unfold tw in Htw0; rewrite Hlt_eq in Htw0; rewrite Htw0 in Htw_s; discriminate.
                -- exact (Hscan_ei Hchf idx ltac:(lia) Htw_s).
            + unfold Inv_ei. iExists 0, lt_start, net_s, false.
              iFrame "Hmod'"; iFrame. iPureIntro.
              exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlts_l (conj Hibts_l
                       (conj (fun _ _ H => H) (conj (fun _ => eq_refl)
                       (conj (fun H => False_ind _ (Bool.diff_false_true H))
                             (fun _ idx Hidx => ltac:(lia))))))))).
          - unfold Inv_tc. iExists lt3, false, true, (N + 1).
            iFrame "Hmod"; iFrame. iPureIntro.
            pose proof (count_nz_upto_le lt3 (Z.to_nat N)).
            exact (conj Hlt3 (conj Hibt3 (conj ltac:(lia) (conj (fun _ _ H => H)
                     (conj ltac:(lia) (conj (fun _ => conj ltac:(lia) ltac:(lia))
                           (fun H => False_ind _ (Bool.diff_true_false H)))))))). }
        iIntros (lt_tc net_tc guard_tc (Hlt_tc & Hibt_tc & Hguard_ib & Hm3_tc & Htc_closed & Hnet_ent))
          "Hnnum Hnet Hguard Hch Hone Hst Hk Hkst Heecap Hpu_p Hpt_p Hpee_p Hpew_p Hpeo_p Hpes_p Hpel_p Hau_a Hat_a Haee_a Haew_a Haeo_a Haes_a Hael_a".
        unfold rho_tc, ss_tc, K_tc; clear Cont_tc_ty rho_tc ss_tc K_tc.
        set (tainted_fn := tainted_fn_list N lt_tc).
        set (prot_fn := prot_fn_list N lp_c).
        assert (Hprot_imp_tainted : forall u : Z, 1 <= u <= N -> prot_fn u = true -> tainted_fn u = true).
        { intros u Hu Hp.
          unfold prot_fn, prot_fn_list in Hp; replace ((1 <=? u) && (u <=? N)) with true in Hp by lia; simpl in Hp.
          pose proof (Forall_z_nth _ _ u 0 Hibpc ltac:(lia)) as H01p; cbn in H01p.
          assert (Hp1 : z_nth lp_c u 0 = 1) by (destruct (Z.eqb_spec (z_nth lp_c u 0) 0); [discriminate | lia]).
          pose proof (Hm3_tc u Hu (Hmc3 u Hu (Hpt_cov u Hu Hp1))) as Ht1.
          unfold tainted_fn, tainted_fn_list; replace ((1 <=? u) && (u <=? N)) with true by lia; rewrite Ht1; reflexivity. }
        (* 11. Capacity loops (`ei0 = 0 .. next_num - 1`, `dc = synced_orig_clauses .. num_orig_clauses - 1`) *)
        pose proof (iprep_ext_lits _ Hprep) as Hext_lits_b; fold e0 in Hext_lits_b.
        assert (Hesz_nn : forall i : Z, 0 <= i < next_num -> 0 <= z_nth e0.(l_eszs) i 0).
        { intros i Hi; destruct (ewf_entries _ _ Hewf0 i Hi) as [_ [_ [[Hsz0 _] _]]]; exact Hsz0. }
        set (nrc_tot := sum_rest_cl tainted_fn e0 0 (Z.to_nat next_num)).
        set (nrl_tot := sum_rest_lits tainted_fn e0 0 (Z.to_nat next_num)).
        assert (Hnrc_tot_b : 0 <= nrc_tot <= MAX_ARENA_CAP).
        { unfold nrc_tot; pose proof (sum_rest_cl_bounds tainted_fn e0 0 (Z.to_nat next_num)); lia. }
        assert (Hnrl_tot_b : 0 <= nrl_tot <= MAX_ARENA_CAP).
        { unfold nrl_tot; pose proof (sum_rest_lits_bounds tainted_fn e0 0 (Z.to_nat next_num) (fun i Hi => Hesz_nn i ltac:(lia))).
          unfold sum_ext_sizes in Hext_lits_b; fold next_num in Hext_lits_b; lia. }
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (nrc_p) "Hnrc".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (nrl_p) "Hnrl".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ei0_p) "Hei0".
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_c1 := r); set (ss_c1 := s); set (K_c1 := k)
        end.
        set (Cont_c1_ty :=
          (nrc_p      |-> primR Tint 1$m (Vint nrc_tot) -*
           nrl_p      |-> primR Tint 1$m (Vint nrl_tot) -*
           ei0_p      |-> primR Tint 1$m (Vint next_num) -*
           next_num_p |-> primR Tint 1$m (Vint next_num) -*
           this       |-> structR inc_cls 1$m -*
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
           kp         |-> structR kernel_cls 1$m -*
           this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
           kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) -*
           kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) -*
           int_arrR 1 ip0.(p_tainted) lt_tc -*
           int_arrR 1 e0.(p_ewits)    e0.(l_ewits) -*
           int_arrR 1 e0.(p_eszs)     e0.(l_eszs) -*
           wp_block inc_tu rho_c1 ss_c1 K_c1)%I).
        iAssert Cont_c1_ty
          with "[- Hnrc Hnrl Hei0 Hnnum Hst Hk Hkst Hpt_p Hpew_p Hpes_p Hat_a Haew_a Haes_a]"
          as "Hcont_c1"; last first.
        { set (Inv_c1 := fun (rem_e : nat) =>
            (Exists (ei0 nrc nrl : Z),
               [| ei0 = next_num - Z.of_nat rem_e /\
                  0 <= ei0 <= next_num /\
                  nrc = sum_rest_cl tainted_fn e0 0 (Z.to_nat ei0) /\
                  nrl = sum_rest_lits tainted_fn e0 0 (Z.to_nat ei0) |] **
               denoteModule inc_tu **
               nrc_p      |-> primR Tint 1$m (Vint nrc) **
               nrl_p      |-> primR Tint 1$m (Vint nrl) **
               ei0_p      |-> primR Tint 1$m (Vint ei0) **
               next_num_p |-> primR Tint 1$m (Vint next_num) **
               this       |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
               kp         |-> structR kernel_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
               kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
               kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
               int_arrR 1 ip0.(p_tainted) lt_tc **
               int_arrR 1 e0.(p_ewits)    e0.(l_ewits) **
               int_arrR 1 e0.(p_eszs)     e0.(l_eszs) **
               Cont_c1_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_c1 (Z.to_nat next_num)
                    with "[Hnrc Hnrl Hei0 Hnnum Hst Hk Hkst Hpt_p Hpew_p Hpes_p Hat_a Haew_a Haes_a Hcont_c1]").
          - unfold Inv_c1.
            iDestruct 1 as (ei0 nrc nrl (Hei_eq & _ & Hnrc_eq & Hnrl_eq))
              "(_ & Hnrc & Hnrl & Hei0 & Hnnum & Hst & Hk & Hkst & Hpt_p & Hpew_p & Hpes_p & Hat_a & Haew_a & Haes_a & Hcont)".
            replace ei0 with next_num in * by lia; subst nrc nrl.
            iStep (wp_cmp_locals inc_tu _ Blt "ei0"%pstring "next_num"%pstring ei0_p next_num_p 1 1 next_num next_num false)
              with "Hei0 Hnnum";
              [reflexivity | reflexivity | exact Hnnum_ib | exact Hnnum_ib | solve_cmp |].
            iIntros (ft_e Hft_e) "[Hei0 Hnnum]". iSplitR; [done|].
            iApply ("Hcont" with "Hnrc Hnrl Hei0 Hnnum Hst Hk Hkst Hpt_p Hpew_p Hpes_p Hat_a Haew_a Haes_a").
          - intros rem_e'. unfold Inv_c1.
            iDestruct 1 as (ei0 nrc nrl (Hei_eq & Hei_bnd & Hnrc_eq & Hnrl_eq))
              "(#Hmod' & Hnrc & Hnrl & Hei0 & Hnnum & Hst & Hk & Hkst & Hpt_p & Hpew_p & Hpes_p & Hat_a & Haew_a & Haes_a & Hcont)".
            assert (Hei_lt : 0 <= ei0 < next_num) by lia.
            assert (Hei_ib : int_bound ei0) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hei1_ib : int_bound (ei0 + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            pose proof (sum_rest_cl_bounds tainted_fn e0 0 (Z.to_nat ei0)) as Hnrc_b.
            assert (Hnrc_ib : int_bound nrc) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hnrc1_ib : int_bound (nrc + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hsl_le : sum_slice_lens e0.(l_eszs) 0 (Z.to_nat (ei0 + 1)) <= sum_ext_sizes e0).
            { unfold sum_ext_sizes; fold next_num; replace (Z.to_nat next_num) with (Z.to_nat (ei0 + 1) + Z.to_nat (next_num - (ei0 + 1)))%nat by lia.
              rewrite sum_slice_lens_app; replace (0 + Z.to_nat (ei0 + 1))%nat with (Z.to_nat (ei0 + 1)) by lia.
              pose proof (sum_slice_lens_nonneg e0.(l_eszs) (Z.to_nat (ei0 + 1)) (Z.to_nat (next_num - (ei0 + 1))) (fun i Hi => Hesz_nn i ltac:(lia))); lia. }
            pose proof (sum_rest_lits_bounds tainted_fn e0 0 (Z.to_nat ei0) (fun i Hi => Hesz_nn i ltac:(lia))) as Hnrl_b.
            destruct (ewf_entries _ _ Hewf0 ei0 Hei_lt) as [Hwit_v [_ [Hesz_b _]]].
            set (wit := z_nth e0.(l_ewits) ei0 1) in *.
            set (esz := z_nth e0.(l_eszs) ei0 0) in *.
            assert (Hsl_snoc : sum_slice_lens e0.(l_eszs) 0 (Z.to_nat (ei0 + 1)) = sum_slice_lens e0.(l_eszs) 0 (Z.to_nat ei0) + esz).
            { replace (Z.to_nat (ei0 + 1)) with (Z.to_nat ei0 + 1)%nat by lia.
              rewrite sum_slice_lens_snoc; replace (Z.of_nat (0 + Z.to_nat ei0)) with ei0 by lia; reflexivity. }
            assert (Hnrl_ib : int_bound nrl) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hnrl1_ib : int_bound (nrl + esz)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hesz_ib : int_bound esz) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            iStep (wp_cmp_locals inc_tu _ Blt "ei0"%pstring "next_num"%pstring ei0_p next_num_p 1 1 ei0 next_num true)
              with "Hei0 Hnnum";
              [reflexivity | reflexivity | exact Hei_ib | exact Hnnum_ib | solve_cmp |].
            iIntros (ft_e Hft_e) "[Hei0 Hnnum]". iExists true. iSplitR; [done|].
            assert (Hlk_wit : e0.(l_ewits) !! Z.to_nat ei0 = Some wit) by (apply lookup_lt_z_nth; lia).
            assert (Hlk_esz : e0.(l_eszs) !! Z.to_nat ei0 = Some esz) by (apply lookup_lt_z_nth; lia).
            pose proof (CdclModel.valid_lit_n_var _ _ Hwit_v) as Hwv_b.
            set (wv := Z.abs wit); change (SatModel.lit_var wit) with wv in Hwv_b.
            assert (Hwit_abs : -2147483647 <= wit <= 2147483647)
              by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
            set (tw := z_nth lt_tc wv 0).
            assert (Hlk_tw : lt_tc !! Z.to_nat wv = Some tw) by (apply lookup_lt_z_nth; lia).
            assert (Htw_01 : tw = 0 \/ tw = 1) by (unfold tw; eapply Forall_z_nth; [exact Hibt_tc | lia]).
            assert (Htw_ib : int_bound tw) by (unfold int_bound; destruct Htw_01; lia).
            iStep (wp_decl_k_arr_var _ "wit"%pstring "ext_wits"%pstring "ei0"%pstring)
              with "Hk Hst Hkst Hpew_p Haew_a Hei0";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_wit |].
            iIntros (wit_p) "Hk Hst Hkst Hpew_p Haew_a Hei0 Hwit".
            iApply (wp_decl_k_abs_lit _ "wv"%pstring "wit"%pstring _ _ this kp wit_p 1 1 1 1 wit
                      with "[$Hmod' $Hk $Hst $Hkst $Hwit Hnrc Hnrl Hei0 Hnnum Hpt_p Hpew_p Hpes_p Hat_a Haew_a Haes_a Hcont]");
              [discriminate | reflexivity | reflexivity | exact Hwit_abs |].
            iIntros (wv_p) "Hk Hst Hkst Hwit Hwv".
            iStep (wp_decl_int_arr_inc inc_tu _ "tw"%pstring inc_cls "tainted_buf"%pstring "wv"%pstring false)
              with "Hpt_p Hat_a Hwv Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_tw |].
            iIntros (tw_p) "Hpt_p Hat_a Hwv Hst Htw".
            iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (tw <> 0))
                      (tw_p |-> primR Tint 1$m (Vint tw)))
              with "Htw";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Htw_ib | exact int_bound_0 | solve_cmp] |].
            iSplit; iIntros (Htw_nz) "Htw".
            + apply bool_decide_eq_true_1 in Htw_nz; assert (Htw1 : tw = 1) by lia.
              iStep (wp_stmt_op_local_const inc_tu _ "need_rest_cl"%pstring Badd _ _ nrc_p nrc 1 (nrc + 1)) with "Hnrc";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hnrc_ib | exact int_bound_1 | exact Hnrc1_ib | reflexivity |].
              iIntros "Hnrc".
              iStep (wp_decl_k_arr_var _ "esz"%pstring "ext_sizes"%pstring "ei0"%pstring)
                with "Hk Hst Hkst Hpes_p Haes_a Hei0";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_esz |].
              iIntros (esz_p) "Hk Hst Hkst Hpes_p Haes_a Hei0 Hesz".
              iStep (wp_stmt_op_local_var inc_tu _ "need_rest_lits"%pstring "esz"%pstring Badd _ _
                        nrl_p esz_p 1 nrl esz (nrl + esz)) with "Hnrl Hesz";
                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | exact Hnrl_ib | exact Hesz_ib | exact Hnrl1_ib | reflexivity |].
              iIntros "Hnrl Hesz". iApply wp_block_nil.
              iApply (Kdel_int_elim esz_p esz); [exact Logic.I | iFrame "Hesz"].
              iApply Kseq_elim_normal.
              iStep (wp_stmt_op_local_const inc_tu _ "ei0"%pstring Badd _ _ ei0_p ei0 1 (ei0 + 1)) with "Hei0";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hei_ib | exact int_bound_1 | exact Hei1_ib | reflexivity |].
              iIntros "Hei0". iApply wp_block_nil.
              iApply (Kdel_int_elim tw_p tw); [exact Logic.I | iFrame "Htw"].
              iApply (Kdel_int_elim wv_p wv); [exact Logic.I | iFrame "Hwv"].
              iApply (Kdel_int_elim wit_p wit); [exact Logic.I | iFrame "Hwit"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_c1. iExists (ei0 + 1), (nrc + 1), (nrl + esz). iFrame "Hmod'"; iFrame. iPureIntro.
              assert (Htf_t : tainted_fn wv = true)
                by (unfold tainted_fn, tainted_fn_list; replace ((1 <=? wv) && (wv <=? N)) with true by lia; fold tw; rewrite Htw1; reflexivity).
              replace (Z.to_nat (ei0 + 1)) with (Z.to_nat ei0 + 1)%nat by lia.
              rewrite sum_rest_cl_snoc sum_rest_lits_snoc.
              replace (Z.of_nat (0 + Z.to_nat ei0)) with ei0 by lia.
              fold wit esz; change (SatModel.lit_var wit) with wv; rewrite Htf_t; lia.
            + apply bool_decide_eq_false_1 in Htw_nz; assert (Htw0 : tw = 0) by lia.
              iStep (wp_stmt_op_local_const inc_tu _ "ei0"%pstring Badd _ _ ei0_p ei0 1 (ei0 + 1)) with "Hei0";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact Hei_ib | exact int_bound_1 | exact Hei1_ib | reflexivity |].
              iIntros "Hei0". iApply wp_block_nil.
              iApply (Kdel_int_elim tw_p tw); [exact Logic.I | iFrame "Htw"].
              iApply (Kdel_int_elim wv_p wv); [exact Logic.I | iFrame "Hwv"].
              iApply (Kdel_int_elim wit_p wit); [exact Logic.I | iFrame "Hwit"].
              iApply Kloop_elim_normal. iNext.
              unfold Inv_c1. iExists (ei0 + 1), nrc, nrl. iFrame "Hmod'"; iFrame. iPureIntro.
              assert (Htf_f : tainted_fn wv = false)
                by (unfold tainted_fn, tainted_fn_list; replace ((1 <=? wv) && (wv <=? N)) with true by lia; fold tw; rewrite Htw0; reflexivity).
              replace (Z.to_nat (ei0 + 1)) with (Z.to_nat ei0 + 1)%nat by lia.
              rewrite sum_rest_cl_snoc sum_rest_lits_snoc.
              replace (Z.of_nat (0 + Z.to_nat ei0)) with ei0 by lia.
              fold wit esz; change (SatModel.lit_var wit) with wv; rewrite Htf_f; lia.
          - unfold Inv_c1. iExists 0, 0, 0. iFrame "Hmod"; iFrame. iPureIntro.
            exact (conj ltac:(lia) (conj ltac:(lia) (conj eq_refl eq_refl))). }
        iIntros "Hnrc Hnrl Hei0 Hnnum Hst Hk Hkst Hpt_p Hpew_p Hpes_p Hat_a Haew_a Haes_a".
        unfold rho_c1, ss_c1, K_c1; clear Cont_c1_ty rho_c1 ss_c1 K_c1.
        (* `delta_cl` and `delta_lits` loop *)
        set (dcl := io0.(io_num_orig_clauses) - io0.(io_synced_orig_clauses)).
        assert (Hdcl_b : 0 <= dcl <= MAX_ARENA_CAP) by (unfold dcl; lia).
        assert (Hdcl_ib : int_bound dcl) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        pose proof (sum_delta_le_sum_orig N (uvar_fn_of N ip0) io0 Horig0) as [Hdl_ge0 Hdl_le_orig].
        pose proof (iprep_orig_lits _ Hprep) as Horig_lits_le; fold io0 db0 in Horig_lits_le.
        pose proof (dbwf_lcap_bnd _ _ _ Hdb0) as Hdblcap_b.
        set (dlits_tot := sum_delta_orig_lens io0) in *.
        assert (Hdlits_tot_b : 0 <= dlits_tot <= MAX_ARENA_CAP) by lia.
        iStep (wp_decl_int_op_fields inc_tu _ "delta_cl"%pstring inc_cls
                  "num_orig_clauses"%pstring "synced_orig_clauses"%pstring Bsub _ _
                  this 1 1 1 io0.(io_num_orig_clauses) io0.(io_synced_orig_clauses) dcl)
          with "Hnoc_f Hst Hsoc_f";
          [reflexivity | exact Hnoc_ib | exact Hsoc_ib | exact Hdcl_ib | reflexivity |];
          iIntros (dcl_p) "Hnoc_f Hst Hsoc_f Hdcl".
        iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (dlits_p) "Hdlits".
        iStep (wp_decl_int_field inc_tu _ "dc"%pstring inc_cls "synced_orig_clauses"%pstring)
          with "Hsoc_f Hst"; [reflexivity|]; iIntros (dc_p) "Hsoc_f Hst Hdc".
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_dc := r); set (ss_dc := s); set (K_dc := k)
        end.
        set (Cont_dc_ty :=
          (dlits_p |-> primR Tint 1$m (Vint dlits_tot) -*
           dc_p    |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) -*
           this    |-> structR inc_cls 1$m -*
           this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) -*
           this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) -*
           int_arrR 1 io0.(p_orig_len) io0.(l_orig_len) -*
           wp_block inc_tu rho_dc ss_dc K_dc)%I).
        iAssert Cont_dc_ty with "[- Hdlits Hdc Hst Hnoc_f Hpol_p Haol_a]" as "Hcont_dc"; last first.
        { set (Inv_dc := fun (rem_dc : nat) =>
            (Exists (dc dlits : Z),
               [| dc = io0.(io_num_orig_clauses) - Z.of_nat rem_dc /\
                  io0.(io_synced_orig_clauses) <= dc <= io0.(io_num_orig_clauses) /\
                  dlits = sum_slice_lens io0.(l_orig_len)
                            (Z.to_nat io0.(io_synced_orig_clauses))
                            (Z.to_nat (dc - io0.(io_synced_orig_clauses))) |] **
               dlits_p |-> primR Tint 1$m (Vint dlits) **
               dc_p    |-> primR Tint 1$m (Vint dc) **
               this    |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) **
               this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) **
               int_arrR 1 io0.(p_orig_len) io0.(l_orig_len) **
               Cont_dc_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_dc (Z.to_nat dcl)
                    with "[Hdlits Hdc Hst Hnoc_f Hpol_p Haol_a Hcont_dc]").
          - unfold Inv_dc.
            iDestruct 1 as (dc dlits (Hdc_eq & _ & Hdl_eq)) "(Hdlits & Hdc & Hst & Hnoc_f & Hpol_p & Haol_a & Hcont)".
            replace dc with io0.(io_num_orig_clauses) in * by (unfold dcl in *; lia).
            change (sum_slice_lens io0.(l_orig_len) (Z.to_nat io0.(io_synced_orig_clauses))
                      (Z.to_nat (io0.(io_num_orig_clauses) - io0.(io_synced_orig_clauses)))) with dlits_tot in Hdl_eq; subst dlits.
            iStep (wp_cmp_local_field inc_tu _ Blt "dc"%pstring inc_cls "num_orig_clauses"%pstring
                      dc_p this 1 1 1 io0.(io_num_orig_clauses) io0.(io_num_orig_clauses) false)
              with "Hdc Hnoc_f Hst";
              [reflexivity | reflexivity | exact Hnoc_ib | exact Hnoc_ib | solve_cmp |].
            iIntros (ft_d Hft_d) "(Hdc & Hnoc_f & Hst)". iSplitR; [done|].
            iApply ("Hcont" with "Hdlits Hdc Hst Hnoc_f Hpol_p Haol_a").
          - intros rem_dc'. unfold Inv_dc.
            iDestruct 1 as (dc dlits (Hdc_eq & Hdc_bnd & Hdl_eq)) "(Hdlits & Hdc & Hst & Hnoc_f & Hpol_p & Haol_a & Hcont)".
            assert (Hdc_lt : io0.(io_synced_orig_clauses) <= dc < io0.(io_num_orig_clauses)) by (unfold dcl in *; lia).
            assert (Hdc_ib : int_bound dc) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hdc1_ib : int_bound (dc + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            destruct (iowf_clauses _ _ _ Horig0 dc ltac:(lia)) as [_ [Hdlen_b _]].
            set (dlen := z_nth io0.(l_orig_len) dc 0) in *.
            assert (Hlk_dlen : io0.(l_orig_len) !! Z.to_nat dc = Some dlen) by (apply lookup_lt_z_nth; lia).
            assert (Hdlen_ib : int_bound dlen) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (Hdl_ge : 0 <= dlits).
            { rewrite Hdl_eq; apply sum_slice_lens_nonneg; intros i Hi.
              destruct (iowf_clauses _ _ _ Horig0 i ltac:(lia)) as [_ [[Hge1 _] _]]; lia. }
            assert (Hdl1_le : dlits + dlen <= dlits_tot).
            { unfold dlits_tot, sum_delta_orig_lens.
              replace (Z.to_nat (io0.(io_num_orig_clauses) - io0.(io_synced_orig_clauses))) with
                ((Z.to_nat (dc - io0.(io_synced_orig_clauses)) + 1)%nat +
                 Z.to_nat (io0.(io_num_orig_clauses) - (dc + 1)))%nat by lia.
              rewrite sum_slice_lens_app sum_slice_lens_snoc -Hdl_eq.
              replace (Z.of_nat (Z.to_nat io0.(io_synced_orig_clauses) + Z.to_nat (dc - io0.(io_synced_orig_clauses)))) with dc by lia.
              fold dlen.
              assert (Hrem_nn : 0 <= sum_slice_lens io0.(l_orig_len)
                        (Z.to_nat io0.(io_synced_orig_clauses) + (Z.to_nat (dc - io0.(io_synced_orig_clauses)) + 1))
                        (Z.to_nat (io0.(io_num_orig_clauses) - (dc + 1)))).
              { apply sum_slice_lens_nonneg; intros i Hi.
                destruct (iowf_clauses _ _ _ Horig0 i ltac:(lia)) as [_ [[Hge1 _] _]]; lia. }
              lia. }
            assert (Hdl_ib : int_bound dlits) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            assert (Hdl1_ib : int_bound (dlits + dlen)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            iStep (wp_cmp_local_field inc_tu _ Blt "dc"%pstring inc_cls "num_orig_clauses"%pstring
                      dc_p this 1 1 1 dc io0.(io_num_orig_clauses) true)
              with "Hdc Hnoc_f Hst";
              [reflexivity | reflexivity | exact Hdc_ib | exact Hnoc_ib | solve_cmp |].
            iIntros (ft_d Hft_d) "(Hdc & Hnoc_f & Hst)". iExists true. iSplitR; [done|].
            iStep (wp_decl_int_arr_inc inc_tu _ "dlen"%pstring inc_cls "orig_len"%pstring "dc"%pstring false)
              with "Hpol_p Haol_a Hdc Hst";
              [discriminate | reflexivity | reflexivity | lia | exact Hlk_dlen |].
            iIntros (dlen_p) "Hpol_p Haol_a Hdc Hst Hdlen".
            iStep (wp_stmt_op_local_var inc_tu _ "delta_lits"%pstring "dlen"%pstring Badd _ _
                      dlits_p dlen_p 1 dlits dlen (dlits + dlen)) with "Hdlits Hdlen";
              [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | exact Hdl_ib | exact Hdlen_ib | exact Hdl1_ib | reflexivity |].
            iIntros "Hdlits Hdlen".
            iStep (wp_stmt_op_local_const inc_tu _ "dc"%pstring Badd _ _ dc_p dc 1 (dc + 1)) with "Hdc";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hdc_ib | exact int_bound_1 | exact Hdc1_ib | reflexivity |].
            iIntros "Hdc". iApply wp_block_nil.
            iApply (Kdel_int_elim dlen_p dlen); [exact Logic.I | iFrame "Hdlen"].
            iApply Kloop_elim_normal. iNext.
            unfold Inv_dc. iExists (dc + 1), (dlits + dlen). iFrame. iPureIntro.
            refine (conj ltac:(unfold dcl in *; lia) (conj ltac:(lia) _)).
            replace (Z.to_nat (dc + 1 - io0.(io_synced_orig_clauses))) with
              (Z.to_nat (dc - io0.(io_synced_orig_clauses)) + 1)%nat by lia.
            rewrite sum_slice_lens_snoc -Hdl_eq.
            replace (Z.of_nat (Z.to_nat io0.(io_synced_orig_clauses) + Z.to_nat (dc - io0.(io_synced_orig_clauses)))) with dc by lia; reflexivity.
          - unfold Inv_dc. iExists io0.(io_synced_orig_clauses), 0. iFrame. iPureIntro.
            replace (io0.(io_synced_orig_clauses) - io0.(io_synced_orig_clauses)) with 0 by lia.
            exact (conj ltac:(unfold dcl in *; lia) (conj ltac:(lia) eq_refl)). }
        iIntros "Hdlits Hdc Hst Hnoc_f Hpol_p Haol_a".
        unfold rho_dc, ss_dc, K_dc; clear Cont_dc_ty rho_dc ss_dc K_dc.
        (* 12. Evaluate `can_inplace` and arena capacities (`cadical_inc_cpp.v:34003-34117`) *)
        iStep (wp_decl_bool_field _ "can_inplace"%pstring "irred_entailed_flag"%pstring)
          with "Hief Hst"; [reflexivity|]; iIntros (cip_p) "Hief Hst Hcip".
        set (cip1 := ip0.(ip_irred_entailed) && negb net_tc).
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_ci1 := r); set (ss_ci1 := s); set (K_ci1 := k)
        end.
        iAssert (net_p |-> primR Tbool 1$m (Vbool net_tc) -*
                 cip_p |-> primR Tbool 1$m (Vbool cip1) -*
                 wp_block inc_tu rho_ci1 ss_ci1 K_ci1)%I
          with "[- Hnet Hcip]" as "Hjoin_ci1"; last first.
        { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ net_tc
                    (net_p |-> primR Tbool 1$m (Vbool net_tc)))
            with "Hnet"; [intros ?; apply wp_op_local_bool_only; reflexivity |].
          iSplit; iIntros (Hnet_v) "Hnet".
          - subst cip1; rewrite Hnet_v andb_false_r.
            iStep (wp_stmt_set_local_bool inc_tu _ "can_inplace"%pstring _ _ cip_p ip0.(ip_irred_entailed) false) with "Hcip";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcip".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("Hjoin_ci1" with "Hnet Hcip").
          - subst cip1; rewrite Hnet_v andb_true_r. iApply ("Hjoin_ci1" with "Hnet Hcip"). }
        iIntros "Hnet Hcip".
        unfold rho_ci1, ss_ci1, K_ci1; clear rho_ci1 ss_ci1 K_ci1.
        set (tnc := nrc_tot + dcl).
        set (tnl := nrl_tot + dlits_tot).
        assert (Hnrc_ib : int_bound nrc_tot) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hnrl_ib : int_bound nrl_tot) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hdl_tot_ib : int_bound dlits_tot) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Htnc_ib : int_bound tnc) by (unfold tnc, int_bound, MAX_ARENA_CAP in *; lia).
        assert (Htnl_ib : int_bound tnl) by (unfold tnl, int_bound, MAX_ARENA_CAP in *; lia).
        iStep (wp_decl_int_op_vars inc_tu _ "tot_need_cl"%pstring "need_rest_cl"%pstring "delta_cl"%pstring Badd _ _
                  nrc_p dcl_p 1 1 nrc_tot dcl tnc) with "Hnrc Hdcl";
          [discriminate | discriminate | reflexivity | reflexivity | exact Hnrc_ib | exact Hdcl_ib | exact Htnc_ib | reflexivity |];
          iIntros (tnc_p) "Hnrc Hdcl Htnc".
        iStep (wp_decl_int_op_vars inc_tu _ "tot_need_lits"%pstring "need_rest_lits"%pstring "delta_lits"%pstring Badd _ _
                  nrl_p dlits_p 1 1 nrl_tot dlits_tot tnl) with "Hnrl Hdlits";
          [discriminate | discriminate | reflexivity | reflexivity | exact Hnrl_ib | exact Hdl_tot_ib | exact Htnl_ib | reflexivity |];
          iIntros (tnl_p) "Hnrl Hdlits Htnl".
        pose proof (dbwf_cnt_bnd  _ _ _ Hdb0) as Hdb_nc_b.
        pose proof (dbwf_ccap_bnd _ _ _ Hdb0) as Hdb_cc_b.
        pose proof (dbwf_lcnt_bnd _ _ _ Hdb0) as Hdb_nl_b.
        pose proof (wwf_cnt_bnd   _ _ _ Hwwf0) as Hw_nw_b.
        pose proof (wwf_cap_bnd   _ _ _ Hwwf0) as Hw_wc_b.
        set (ccap := db0.(kdb_clause_cap)) in *.
        set (ncl  := db0.(kdb_num_clauses)) in *.
        set (rem_cl := ccap - ncl).
        set (lcap := db0.(kdb_lits_cap)) in *.
        set (nlits := db0.(kdb_num_lits)) in *.
        set (rem_lits := lcap - nlits).
        set (wcap := w0.(kw_watch_cap)) in *.
        set (nw   := w0.(kw_num_watches)) in *.
        set (rem_w := wcap - nw).
        assert (Hccap_ib : int_bound ccap)     by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hncl_ib  : int_bound ncl)      by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hremc_ib : int_bound rem_cl)   by (unfold rem_cl, int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hlcap_ib : int_bound lcap)     by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hnlits_ib: int_bound nlits)    by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hreml_ib : int_bound rem_lits) by (unfold rem_lits, int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hwcap_ib : int_bound wcap)     by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hnw_ib   : int_bound nw)       by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hremw_ib : int_bound rem_w)    by (unfold rem_w, int_bound, MAX_ARENA_CAP in *; lia).
        iEval (unfold dbR) in "Hdb".
        iDestruct "Hdb" as "(Hkncl & Hkccap & Hknl & Hklcap & Hdb_r)".
        iEval (unfold watchR) in "Hwatch".
        iDestruct "Hwatch" as "(Hknw & Hkwcap & Hw_r)".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hkccap"; [reflexivity|]; iIntros (ccap_p) "Hk Hst Hkst Hkccap Hccap".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hkncl";  [reflexivity|]; iIntros (ncl_p)  "Hk Hst Hkst Hkncl Hncl".
        iStep (wp_decl_int_op_vars inc_tu _ "rem_cl"%pstring "ccap"%pstring "ncl"%pstring Bsub _ _
                  ccap_p ncl_p 1 1 ccap ncl rem_cl) with "Hccap Hncl";
          [discriminate | discriminate | reflexivity | reflexivity | exact Hccap_ib | exact Hncl_ib | exact Hremc_ib | reflexivity |];
          iIntros (remc_p) "Hccap Hncl Hremc".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hklcap"; [reflexivity|]; iIntros (lcap_p)  "Hk Hst Hkst Hklcap Hlcap".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hknl";   [reflexivity|]; iIntros (nlits_p) "Hk Hst Hkst Hknl Hnlits".
        iStep (wp_decl_int_op_vars inc_tu _ "rem_lits"%pstring "lcap"%pstring "nlits"%pstring Bsub _ _
                  lcap_p nlits_p 1 1 lcap nlits rem_lits) with "Hlcap Hnlits";
          [discriminate | discriminate | reflexivity | reflexivity | exact Hlcap_ib | exact Hnlits_ib | exact Hreml_ib | reflexivity |];
          iIntros (reml_p) "Hlcap Hnlits Hreml".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hkwcap"; [reflexivity|]; iIntros (wcap_p) "Hk Hst Hkst Hkwcap Hwcap".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hknw";   [reflexivity|]; iIntros (nw_p)   "Hk Hst Hkst Hknw Hnw".
        iStep (wp_decl_int_op_vars inc_tu _ "rem_w"%pstring "wcap"%pstring "nw"%pstring Bsub _ _
                  wcap_p nw_p 1 1 wcap nw rem_w) with "Hwcap Hnw";
          [discriminate | discriminate | reflexivity | reflexivity | exact Hwcap_ib | exact Hnw_ib | exact Hremw_ib | reflexivity |];
          iIntros (remw_p) "Hwcap Hnw Hremw".
        iAssert (dbR kp 1 db0) with "[Hkncl Hkccap Hknl Hklcap Hdb_r]" as "Hdb".
        { unfold dbR; iFrame. }
        iAssert (watchR kp 1 w0) with "[Hknw Hkwcap Hw_r]" as "Hwatch".
        { unfold watchR; iFrame. }
        (* Watch, clause, and lits capacity checks on `can_inplace`: *)
        assert (Hc500_ib : int_bound 500000000) by (unfold int_bound; lia).
        set (cip2 := if bool_decide (tnc > 500000000) then false
                     else if bool_decide (2 * tnc > rem_w) then false else cip1).
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_ci2 := r); set (ss_ci2 := s); set (K_ci2 := k)
        end.
        iAssert (tnc_p  |-> primR Tint 1$m (Vint tnc) -*
                 remw_p |-> primR Tint 1$m (Vint rem_w) -*
                 cip_p  |-> primR Tbool 1$m (Vbool cip2) -*
                 wp_block inc_tu rho_ci2 ss_ci2 K_ci2)%I
          with "[- Htnc Hremw Hcip]" as "Hjoin_ci2"; last first.
        { iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (tnc > 500000000))
                    (tnc_p |-> primR Tint 1$m (Vint tnc)))
            with "Htnc";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Htnc_ib | exact Hc500_ib | solve_cmp] |].
          iSplit; iIntros (Htnc_gt) "Htnc".
          - subst cip2; rewrite Htnc_gt.
            iStep (wp_stmt_set_local_bool inc_tu _ "can_inplace"%pstring _ _ cip_p cip1 false) with "Hcip";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcip".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("Hjoin_ci2" with "Htnc Hremw Hcip").
          - subst cip2; rewrite Htnc_gt.
            apply bool_decide_eq_false_1 in Htnc_gt.
            assert (Htnw_ib : int_bound (2 * tnc)) by (unfold tnc, int_bound in *; lia).
            iStep (wp_decl_int_op_const_var_inc _ "tot_need_w"%pstring "tot_need_cl"%pstring Bmul _ _
                      tnc_p 1 2 tnc (2 * tnc)) with "Htnc";
              [discriminate | reflexivity | exact int_bound_2 | exact Htnc_ib | exact Htnw_ib | reflexivity |];
              iIntros (tnw_p) "Htnc Htnw".
            iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (2 * tnc > rem_w))
                      (tnw_p |-> primR Tint 1$m (Vint (2 * tnc)) ** remw_p |-> primR Tint 1$m (Vint rem_w)))
              with "Htnw Hremw";
              [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Htnw_ib | exact Hremw_ib | solve_cmp] |].
            iSplit; iIntros (Htnw_gt) "[Htnw Hremw]".
            + rewrite Htnw_gt.
              iStep (wp_stmt_set_local_bool inc_tu _ "can_inplace"%pstring _ _ cip_p cip1 false) with "Hcip";
                [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcip".
              iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
              iApply (Kdel_int_elim tnw_p (2 * tnc)); [exact Logic.I | iFrame "Htnw"].
              iApply Kseq_elim_normal. iApply ("Hjoin_ci2" with "Htnc Hremw Hcip").
            + rewrite Htnw_gt.
              iApply wp_block_nil.
              iApply (Kdel_int_elim tnw_p (2 * tnc)); [exact Logic.I | iFrame "Htnw"].
              iApply Kseq_elim_normal. iApply ("Hjoin_ci2" with "Htnc Hremw Hcip"). }
        iIntros "Htnc Hremw Hcip".
        unfold rho_ci2, ss_ci2, K_ci2; clear rho_ci2 ss_ci2 K_ci2.
        set (cip3 := if bool_decide (tnc > rem_cl) then false else cip2).
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_ci3 := r); set (ss_ci3 := s); set (K_ci3 := k)
        end.
        iAssert (tnc_p  |-> primR Tint 1$m (Vint tnc) -*
                 remc_p |-> primR Tint 1$m (Vint rem_cl) -*
                 cip_p  |-> primR Tbool 1$m (Vbool cip3) -*
                 wp_block inc_tu rho_ci3 ss_ci3 K_ci3)%I
          with "[- Htnc Hremc Hcip]" as "Hjoin_ci3"; last first.
        { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (tnc > rem_cl))
                    (tnc_p |-> primR Tint 1$m (Vint tnc) ** remc_p |-> primR Tint 1$m (Vint rem_cl)))
            with "Htnc Hremc";
            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Htnc_ib | exact Hremc_ib | solve_cmp] |].
          iSplit; iIntros (Hgt_c) "[Htnc Hremc]".
          - subst cip3; rewrite Hgt_c.
            iStep (wp_stmt_set_local_bool inc_tu _ "can_inplace"%pstring _ _ cip_p cip2 false) with "Hcip";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcip".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("Hjoin_ci3" with "Htnc Hremc Hcip").
          - subst cip3; rewrite Hgt_c. iApply ("Hjoin_ci3" with "Htnc Hremc Hcip"). }
        iIntros "Htnc Hremc Hcip".
        unfold rho_ci3, ss_ci3, K_ci3; clear rho_ci3 ss_ci3 K_ci3.
        set (cip_final := if bool_decide (tnl > rem_lits) then false else cip3).
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_ci4 := r); set (ss_ci4 := s); set (K_ci4 := k)
        end.
        iAssert (tnl_p  |-> primR Tint 1$m (Vint tnl) -*
                 reml_p |-> primR Tint 1$m (Vint rem_lits) -*
                 cip_p  |-> primR Tbool 1$m (Vbool cip_final) -*
                 wp_block inc_tu rho_ci4 ss_ci4 K_ci4)%I
          with "[- Htnl Hreml Hcip]" as "Hjoin_ci4"; last first.
        { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (tnl > rem_lits))
                    (tnl_p |-> primR Tint 1$m (Vint tnl) ** reml_p |-> primR Tint 1$m (Vint rem_lits)))
            with "Htnl Hreml";
            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Htnl_ib | exact Hreml_ib | solve_cmp] |].
          iSplit; iIntros (Hgt_l) "[Htnl Hreml]".
          - subst cip_final; rewrite Hgt_l.
            iStep (wp_stmt_set_local_bool inc_tu _ "can_inplace"%pstring _ _ cip_p cip3 false) with "Hcip";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcip".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("Hjoin_ci4" with "Htnl Hreml Hcip").
          - subst cip_final; rewrite Hgt_l. iApply ("Hjoin_ci4" with "Htnl Hreml Hcip"). }
        iIntros "Htnl Hreml Hcip".
        unfold rho_ci4, ss_ci4, K_ci4; clear rho_ci4 ss_ci4 K_ci4.
        assert (Hcip_true : cip_final = true ->
          ip0.(ip_irred_entailed) = true /\
          net_tc = false /\
          tnc <= 500000000 /\
          2 * tnc <= rem_w /\
          tnc <= rem_cl /\
          tnl <= rem_lits).
        { unfold cip_final, cip3, cip2, cip1.
          destruct (bool_decide_reflect (tnl > rem_lits)); [discriminate|].
          destruct (bool_decide_reflect (tnc > rem_cl)); [discriminate|].
          destruct (bool_decide_reflect (tnc > 500000000)); [discriminate|].
          destruct (bool_decide_reflect (2 * tnc > rem_w)); [discriminate|].
          intros H1; apply andb_true_iff in H1 as [Hie Hn]; destruct net_tc; [discriminate|].
          exact (conj Hie (conj eq_refl (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) ltac:(lia)))))). }
        (* 13. Branch `if (can_inplace)` (`34118-34619`) converging on `Hcont_sync`! *)
        pose proof (hwf_len_learnt _ _ Hhwf0) as Hllb0.
        pose proof (hwf_ib_learnt  _ _ Hhwf0) as Hiblb0.
        iEval (unfold heurR) in "Hheur".
        iDestruct "Hheur" as "(Hh1 & Hh2 & Hh3 & Hh4 & Hh5 & Hh6 & Hh7 & Hh8 & Hh9 & Hh10 & Hh11 & Hplb_p & Hha1 & Hha2 & Hha3 & Halb_a)".
        match goal with |- context [wp_block inc_tu ?r (_ :: ?s) ?k] =>
          set (rho_sy := r); set (ss_sy := s); set (K_sy := k)
        end.
        set (Cont_sy_ty :=
          (Forall (pu_s : bool) (v_after : Z) (le_s lb_s : list Z)
                  (c_s : CoreData) (db_s : DbData) (w_s : WatchData) (e_s : ExtData),
             [| CoreWF db_s.(kdb_num_clauses) c_s /\
                c_s.(kc_max_var) = N /\
                c_s.(kc_level) = 0 /\
                DbWF N (elim_of_core c_s) db_s /\
                db_s.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
                db_s.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
                WatchWF N db_s.(kdb_num_clauses) w_s /\
                ExtWF N e_s /\
                Z.of_nat (length le_s) = ip0.(ip_ext_ent_cap) /\
                List.Forall (fun x => x = 0 \/ x = 1) le_s /\
                Z.of_nat (length lb_s) = N + 2 /\
                List.Forall int_bound lb_s /\
                (pu_s = true <-> c_s.(kc_unsat) = true) /\
                (pu_s = true -> SatModel.unsatisfiable (F_finalized_of io0)) /\
                (pu_s = false ->
                   (forall v : Z, 1 <= v <= N -> prot_fn v = true -> elim_of_core c_s v = false) /\
                   AdvancedInprocModel.UserStrongPreInprocInv
                     (uvar_fn_of N ip0)
                     (F_finalized_of io0)
                     (level0_unit_clauses c_s ++ active_irred_clauses db_s)
                     (stk_of_ext e_s) /\
                   IncrementalModel.WitnessesAvoid prot_fn (stk_of_ext e_s) /\
                   (forall cid : Z, 0 <= cid < db_s.(kdb_num_clauses) ->
                      z_nth db_s.(l_cl_garb) cid 1 = 0 ->
                      SatModel.entails (level0_unit_clauses c_s ++ active_irred_clauses db_s)
                                       (clause_of_db db_s cid)) /\
                   entails_cnf (F_finalized_of io0)
                               (level0_unit_clauses c_s ++ active_irred_clauses db_s) /\
                   (forall ei : Z, 0 <= ei < e_s.(ke_num_ext) ->
                      ei < ip0.(ip_ext_ent_cap) ->
                      z_nth le_s ei 0 <> 0 ->
                      SatModel.entails (F_finalized_of io0) (snd (ext_entry_at e_s ei)))) |] -*
             cip_p      |-> primR Tbool 1$m (Vbool cip_final) -*
             v_p        |-> primR Tint 1$m (Vint v_after) -*
             mv_p       |-> primR Tint 1$m (Vint N) -*
             m1_p       |-> primR Tint 1$m (Vint (-1)) -*
             one_p      |-> primR Tint 1$m (Vint 1) -*
             zero_p     |-> primR Tint 1$m (Vint 0) -*
             next_num_p |-> primR Tint 1$m (Vint next_num) -*
             this       |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring))                   |-> primR k_ptr_ty 1$m (Vptr kp) -*
             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))          |-> primR Tbool 1$m (Vbool pu_s) -*
             this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring))    |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) -*
             this ,, _field (Field inc_cls (field_name.Id "synced_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) -*
             this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_off)) -*
             this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) -*
             this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))           |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) -*
             this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool true) -*
             this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))         |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) -*
             this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) -*
             this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) -*
             int_arrR 1 io0.(p_orig_off)  io0.(l_orig_off) -*
             int_arrR 1 io0.(p_orig_len)  io0.(l_orig_len) -*
             int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) -*
             int_arrR 1 ip0.(p_uvar)      ip0.(l_uvar) -*
             int_arrR 1 ip0.(p_prot)      lp_c -*
             int_arrR 1 ip0.(p_tainted)   lt_tc -*
             int_arrR 1 ip0.(p_ext_ent)   le_s -*
             kp |-> structR kernel_cls 1$m -*
             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) -*
             int_arrR 1 h0.(p_learnt) lb_s -*
             coreR kp 1 c_s -*
             dbR kp 1 db_s -*
             watchR kp 1 w_s -*
             extR kp 1 e_s -*
             wp_block inc_tu rho_sy ss_sy K_sy)%I).
        iAssert Cont_sy_ty
          with "[- Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hpel_p Hamv_a Haew_a Haeo_a Haes_a Hael_a]"
          as "Hcont_sync"; last first.
        { iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ cip_final
                    (cip_p |-> primR Tbool 1$m (Vbool cip_final)))
            with "Hcip"; [intros ?; apply wp_op_local_bool_only; reflexivity |].
          iSplit.
          - (* ============================================================== *)
            (* THEN BRANCH (`can_inplace == true`): SAT'19 In-Place Restore!  *)
            (* ============================================================== *)
            iIntros (Hcip_t) "Hcip".
            destruct (Hcip_true Hcip_t) as (Hief_t & Hnet_f & Htnc_500 & Hcap_w & Hcap_c & Hcap_l).
            iEval (rewrite Hief_t) in "Hief".
            destruct (iii_restore_sem _ _ _ _ Hidle Hpu_f Hnu0 Hief_t) as [Hent_sync0 Hext_ent0].
            fold io0 e0 ip0 in Hent_sync0, Hext_ent0.
            destruct (ksi_active _ _ (kinv_sem _ _ Hkinv0) Hnu0) as [Hpre0 [Hdb_ent0 _]].
            fold io0 e0 in Hpre0; fold db0 in Hdb_ent0.
            pose proof (uspi_from_entails_and_pre_inproc (uvar_fn_of N ip0)
                          (F_synced_of io0) (F_irred_of idt.(id_kd)) (stk_of_ext e0)
                          Hent_sync0 Hpre0) as Huspi0.
            pose proof (Hnet_ent Hnet_f) as Htainted_ext_ok.
            (* 13a. Reactivate tainted eliminated variables (`v = 1 .. mv`) *)
            iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring _ _ v_p (N + 1) 1) with "Hv";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
            match goal with |- context [wp_block inc_tu ?r_rv (_ :: ?s_rv) ?k_rv] =>
              set (rho_rv := r_rv); set (ss_rv := s_rv); set (K_rv := k_rv)
            end.
            set (Cont_rv_ty :=
              (Forall c_rv : CoreData,
                 [| CoreWF db0.(kdb_num_clauses) c_rv /\
                    c_rv.(kc_max_var) = N /\
                    c_rv.(kc_unsat) = false /\
                    c_rv.(kc_level) = 0 /\
                    DbWF N (elim_of_core c_rv) db0 /\
                    level0_trail_lits c_rv = level0_trail_lits c0 /\
                    (forall u : Z, 1 <= u <= N -> tainted_fn u = true -> elim_of_core c_rv u = false) |] -*
                 v_p    |-> primR Tint 1$m (Vint (N + 1)) -*
                 mv_p   |-> primR Tint 1$m (Vint N) -*
                 zero_p |-> primR Tint 1$m (Vint 0) -*
                 this   |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring))           |-> primR k_ptr_ty 1$m (Vptr kp) -*
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
                 int_arrR 1 ip0.(p_tainted) lt_tc -*
                 kp     |-> structR kernel_cls 1$m -*
                 coreR kp 1 c_rv -*
                 wp_block inc_tu rho_rv ss_rv K_rv)%I).
            iAssert Cont_rv_ty with "[- Hv Hmv_l Hzero Hst Hk Hpt_p Hat_a Hkst Hcore]" as "Hcont_rv"; last first.
            { set (Inv_rv := fun (rem_rv : nat) =>
                (Exists (v : Z) (c_v : CoreData),
                   [| v = N + 1 - Z.of_nat rem_rv /\
                      1 <= v <= N + 1 /\
                      CoreWF db0.(kdb_num_clauses) c_v /\
                      c_v.(kc_max_var) = N /\
                      c_v.(kc_unsat) = false /\
                      c_v.(kc_level) = 0 /\
                      DbWF N (elim_of_core c_v) db0 /\
                      level0_trail_lits c_v = level0_trail_lits c0 /\
                      (forall u : Z, 1 <= u < v -> tainted_fn u = true -> elim_of_core c_v u = false) |] **
                   v_p    |-> primR Tint 1$m (Vint v) **
                   mv_p   |-> primR Tint 1$m (Vint N) **
                   zero_p |-> primR Tint 1$m (Vint 0) **
                   this   |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring))           |-> primR k_ptr_ty 1$m (Vptr kp) **
                   this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                   int_arrR 1 ip0.(p_tainted) lt_tc **
                   kp     |-> structR kernel_cls 1$m **
                   coreR kp 1 c_v **
                   Cont_rv_ty)%I).
              iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_rv (Z.to_nat N)
                        with "[Hv Hmv_l Hzero Hst Hk Hpt_p Hat_a Hkst Hcore Hcont_rv]").
              - unfold Inv_rv.
                iDestruct 1 as (v c_rv (Hv_eq & _ & Hcwf_rv & Hmv_rv & Hnu_rv & Hlv_rv & Hdb_rv & Htr_rv & Hnel_rv))
                  "(Hv & Hmv_l & Hzero & Hst & Hk & Hpt_p & Hat_a & Hkst & Hcore & Hcont)".
                replace v with (N + 1) in * by lia.
                iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
                  with "Hv Hmv_l";
                  [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                iIntros (ft_r Hft_r) "[Hv Hmv_l]". iSplitR; [done|].
                iApply ("Hcont" $! c_rv with "[%] Hv Hmv_l Hzero Hst Hk Hpt_p Hat_a Hkst Hcore");
                  exact (conj Hcwf_rv (conj Hmv_rv (conj Hnu_rv (conj Hlv_rv (conj Hdb_rv
                           (conj Htr_rv (fun u Hu => Hnel_rv u ltac:(lia)))))))).
              - intros rem_rv'. unfold Inv_rv.
                iDestruct 1 as (v c_v (Hv_eq & Hv_bnd & Hcwf_v & Hmv_v & Hnu_v & Hlv_v & Hdb_v & Htr_v & Hnel_v))
                  "(Hv & Hmv_l & Hzero & Hst & Hk & Hpt_p & Hat_a & Hkst & Hcore & Hcont)".
                assert (Hv_le : 1 <= v <= N) by lia.
                assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
                  with "Hv Hmv_l";
                  [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                iIntros (ft_r Hft_r) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
                set (tv := z_nth lt_tc v 0).
                assert (Hlk_tv : lt_tc !! Z.to_nat v = Some tv) by (apply lookup_lt_z_nth; lia).
                assert (Htv_01 : tv = 0 \/ tv = 1) by (unfold tv; eapply Forall_z_nth; [exact Hibt_tc | lia]).
                assert (Htv_ib : int_bound tv) by (unfold int_bound; destruct Htv_01; lia).
                iStep (wp_decl_int_arr_inc inc_tu _ "tv"%pstring inc_cls "tainted_buf"%pstring "v"%pstring false)
                  with "Hpt_p Hat_a Hv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_tv |].
                iIntros (tv_p) "Hpt_p Hat_a Hv Hst Htv".
                iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (tv <> 0))
                          (tv_p |-> primR Tint 1$m (Vint tv)))
                  with "Htv";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Htv_ib | exact int_bound_0 | solve_cmp] |].
                iSplit; iIntros (Htv_nz) "Htv".
                + apply bool_decide_eq_true_1 in Htv_nz.
                  pose proof (cwf_len_velim _ _ Hcwf_v) as Hlve_v.
                  pose proof (cwf_elim_bnd _ _ Hcwf_v) as Hevc_b.
                  set (el := z_nth c_v.(l_velim) v 0).
                  assert (Hlk_el : c_v.(l_velim) !! Z.to_nat v = Some el) by (apply lookup_lt_z_nth; lia).
                  assert (Hel_01 : el = 0 \/ el = 1) by (unfold el; eapply Forall_z_nth; [exact (cwf_ib_velim _ _ Hcwf_v) | lia]).
                  assert (Hel_ib : int_bound el) by (unfold int_bound; destruct Hel_01; lia).
                  iEval (unfold coreR) in "Hcore".
                  iDestruct "Hcore" as "(Hcm & Hcu & Hcl & Hcts & Hcp & Hcev & Hcpv & Hcpl & Hcpt & Hcpr & Hcpp & Hcpe & Hcptr & Hcpc & Hcav & Hcal & Hcat & Hcar & Hcap & Hcae & Hcatr & Hcac)".
                  iStep (wp_decl_k_arr_var _ "el"%pstring "var_elim_buf"%pstring "v"%pstring)
                    with "Hk Hst Hkst Hcpe Hcae Hv";
                    [discriminate | reflexivity | reflexivity | lia | exact Hlk_el |].
                  iIntros (el_p) "Hk Hst Hkst Hcpe Hcae Hv Hel".
                  iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el <> 0))
                            (el_p |-> primR Tint 1$m (Vint el)))
                    with "Hel";
                    [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hel_ib | exact int_bound_0 | solve_cmp] |].
                  iSplit; iIntros (Hel_nz) "Hel".
                  * apply bool_decide_eq_true_1 in Hel_nz; assert (Hel1 : el = 1) by lia.
                    assert (Helim_t : elim_of_core c_v v = true)
                      by (unfold elim_of_core; rewrite Hmv_v; replace ((1 <=? v) && (v <=? N)) with true by lia; fold el; rewrite Hel1; reflexivity).
                    destruct (core_reactivate_var_wf _ _ v Hcwf_v ltac:(lia) Helim_t) as [Hcwf_rv1 [Hev_ge1 Htr_rv1]].
                    assert (Hevc_ib : int_bound c_v.(kc_eliminated_vars)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                    assert (Hevc1_ib : int_bound (c_v.(kc_eliminated_vars) - 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                    iStep (wp_stmt_set_k_arr_vars_inc _ "var_elim_buf"%pstring "v"%pstring "zero"%pstring)
                      with "Hk Hst Hkst Hcpe Hcae Hv Hzero";
                      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_el |].
                    iIntros "Hk Hst Hkst Hcpe Hcae Hv Hzero".
                    iStep wp_decl_k_field_int with "Hk Hst Hkst Hcev"; [reflexivity|];
                      iIntros (evc_p) "Hk Hst Hkst Hcev Hevc".
                    iStep (wp_stmt_set_k_field_var_const _ "eliminated_vars"%pstring "ev_cnt"%pstring Bsub _ _
                              this kp evc_p 1 1 1 1 c_v.(kc_eliminated_vars) c_v.(kc_eliminated_vars) 1 (c_v.(kc_eliminated_vars) - 1))
                      with "Hk Hst Hkst Hcev Hevc";
                      [reflexivity | reflexivity | exact Hevc_ib | exact int_bound_1 | exact Hevc1_ib | reflexivity |].
                    iIntros "Hk Hst Hkst Hcev Hevc".
                    iApply wp_block_nil.
                    iApply (Kdel_int_elim evc_p c_v.(kc_eliminated_vars)); [exact Logic.I | iFrame "Hevc"].
                    iApply Kseq_elim_normal. iApply wp_block_nil.
                    iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel"].
                    iApply Kseq_elim_normal.
                    iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                      [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
                    iIntros "Hv". iApply wp_block_nil.
                    iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
                    iApply Kloop_elim_normal. iNext.
                    unfold Inv_rv. iExists (v + 1), (core_reactivate_var c_v v).
                    iFrame "Hv Hmv_l Hzero Hst Hk Hpt_p Hat_a Hkst Hcont".
                    iSplitR; [iPureIntro | unfold coreR; simpl; iFrame].
                    refine (conj ltac:(lia) (conj ltac:(lia) (conj Hcwf_rv1 (conj Hmv_v (conj Hnu_v (conj Hlv_v (conj _ (conj _ _)))))))).
                    -- apply (DbWF_mono_elim_false N (elim_of_core c_v)); [|exact Hdb_v].
                       intros w; rewrite (elim_of_core_reactivate c_v v w ltac:(lia) Hlve_v).
                       destruct (Z.eqb w v); [left; reflexivity | right; reflexivity].
                    -- rewrite Htr_rv1; exact Htr_v.
                    -- intros u Hu Htu; rewrite (elim_of_core_reactivate c_v v u ltac:(lia) Hlve_v).
                       destruct (Z.eqb_spec u v); [reflexivity | exact (Hnel_v u ltac:(lia) Htu)].
                  * apply bool_decide_eq_false_1 in Hel_nz; assert (Hel0 : el = 0) by lia.
                    iApply wp_block_nil.
                    iApply (Kdel_int_elim el_p el); [exact Logic.I | iFrame "Hel"].
                    iApply Kseq_elim_normal.
                    iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                      [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
                    iIntros "Hv". iApply wp_block_nil.
                    iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
                    iApply Kloop_elim_normal. iNext.
                    unfold Inv_rv. iExists (v + 1), c_v.
                    iFrame "Hv Hmv_l Hzero Hst Hk Hpt_p Hat_a Hkst Hcont".
                    iSplitR; [iPureIntro | unfold coreR; iFrame].
                    refine (conj ltac:(lia) (conj ltac:(lia) (conj Hcwf_v (conj Hmv_v (conj Hnu_v (conj Hlv_v (conj Hdb_v (conj Htr_v _)))))))).
                    intros u Hu Htu; destruct (Z.eq_dec u v) as [-> | Hneu].
                    -- unfold elim_of_core; rewrite Hmv_v; replace ((1 <=? v) && (v <=? N)) with true by lia; fold el; rewrite Hel0; reflexivity.
                    -- exact (Hnel_v u ltac:(lia) Htu).
                + apply bool_decide_eq_false_1 in Htv_nz; assert (Htv0 : tv = 0) by lia.
                  iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                    [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
                  iIntros "Hv". iApply wp_block_nil.
                  iApply (Kdel_int_elim tv_p tv); [exact Logic.I | iFrame "Htv"].
                  iApply Kloop_elim_normal. iNext.
                  unfold Inv_rv. iExists (v + 1), c_v. iFrame. iPureIntro.
                  refine (conj ltac:(lia) (conj ltac:(lia) (conj Hcwf_v (conj Hmv_v (conj Hnu_v (conj Hlv_v (conj Hdb_v (conj Htr_v _)))))))).
                  intros u Hu Htu; destruct (Z.eq_dec u v) as [-> | Hneu].
                  * unfold tainted_fn, tainted_fn_list in Htu; replace ((1 <=? v) && (v <=? N)) with true in Htu by lia; fold tv in Htu; rewrite Htv0 in Htu; discriminate.
                  * exact (Hnel_v u ltac:(lia) Htu).
              - unfold Inv_rv. iExists 1, c0. iFrame. iPureIntro.
                exact (conj ltac:(lia) (conj ltac:(lia) (conj Hcwf0 (conj eq_refl (conj Hnu0
                         (conj Hlvl0 (conj Hdb0 (conj eq_refl (fun u Hu => ltac:(lia)))))))))). }
            iIntros (c_rv (Hcwf_rv & Hmv_rv & Hnu_rv & Hlv_rv & Hdb_rv & Htr_rv & Hnel_rv))
              "Hv Hmv_l Hzero Hst Hk Hpt_p Hat_a Hkst Hcore".
            unfold rho_rv, ss_rv, K_rv; clear Cont_rv_ty rho_rv ss_rv K_rv.
            assert (Hu0_rv : level0_unit_clauses c_rv = level0_unit_clauses c0)
              by (unfold level0_unit_clauses; rewrite Htr_rv; reflexivity).
            (* 13b. Restore tainted witness entries & compact untainted (`read_e = 0 .. next_num - 1`) *)
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (we_p) "Hwe".
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (re_p) "Hre".
            set (chron_kept := fun re : nat =>
              filter (fun wc => negb (tainted_fn (SatModel.lit_var (fst wc)))) (ext_entries_prefix e0 re)).
            set (chron_rest := fun re : nat =>
              map snd (filter (fun wc => tainted_fn (SatModel.lit_var (fst wc))) (ext_entries_prefix e0 re))).
            match goal with |- context [wp_block inc_tu ?r_re (_ :: ?s_re) ?k_re] =>
              set (rho_re := r_re); set (ss_re := s_re); set (K_re := k_re)
            end.
            set (Cont_re_ty :=
              (Forall (pu_re : bool) (write_e : Z) (ew_s eo_s es_s le_s lb_re : list Z)
                      (c_re : CoreData) (db_re : DbData) (w_re : WatchData),
                 [| 0 <= write_e <= next_num /\
                    Z.to_nat write_e = length (chron_kept (Z.to_nat next_num)) /\
                    Z.of_nat (length ew_s) = e0.(ke_ext_cap) /\ List.Forall int_bound ew_s /\
                    Z.of_nat (length eo_s) = e0.(ke_ext_cap) /\ List.Forall int_bound eo_s /\
                    Z.of_nat (length es_s) = e0.(ke_ext_cap) /\ List.Forall int_bound es_s /\
                    Z.of_nat (length le_s) = ip0.(ip_ext_ent_cap) /\
                    List.Forall (fun x => x = 0 \/ x = 1) le_s /\
                    Z.of_nat (length lb_re) = N + 2 /\ List.Forall int_bound lb_re /\
                    (forall k : Z, 0 <= k < write_e ->
                       let wit_k := z_nth ew_s k 1 in
                       let ofs_k := z_nth eo_s k 0 in
                       let sz_k  := z_nth es_s k 0 in
                       let cl_k  := z_slice e0.(l_elits) ofs_k sz_k in
                       (chron_kept (Z.to_nat next_num)) !! Z.to_nat k = Some (wit_k, cl_k) /\
                       CdclModel.valid_lit_n N wit_k /\
                       0 <= ofs_k /\ 0 <= sz_k <= N + 2 /\ ofs_k + sz_k <= e0.(ke_num_ext_lits) /\
                       List.Forall (CdclModel.valid_lit_n N) cl_k /\
                       (z_nth le_s k 0 <> 0 -> SatModel.entails (F_synced_of io0) cl_k)) /\
                    CoreWF db_re.(kdb_num_clauses) c_re /\
                    c_re.(kc_max_var) = N /\
                    c_re.(kc_level) = 0 /\
                    (forall u : Z, elim_of_core c_re u = elim_of_core c_rv u) /\
                    DbWF N (elim_of_core c_re) db_re /\
                    db_re.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
                    db_re.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
                    WatchWF N db_re.(kdb_num_clauses) w_re /\
                    w_re.(kw_watch_cap) = w0.(kw_watch_cap) /\
                    db_re.(kdb_num_clauses) + dcl <= db0.(kdb_clause_cap) /\
                    db_re.(kdb_num_lits) + dlits_tot <= db0.(kdb_lits_cap) /\
                    w_re.(kw_num_watches) + 2 * dcl <= w0.(kw_watch_cap) /\
                    (pu_re = true <-> c_re.(kc_unsat) = true) /\
                    (pu_re = false ->
                     forall cid : Z, 0 <= cid < db_re.(kdb_num_clauses) ->
                       z_nth db_re.(l_cl_garb) cid 1 = 0 ->
                       SatModel.entails (level0_unit_clauses c_re ++ active_irred_clauses db_re)
                                        (clause_of_db db_re cid)) /\
                    ((pu_re = true /\
                      SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat next_num))) \/
                     (pu_re = false /\
                      InprocessingModel.equiv_cnf
                        (F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat next_num))
                        (level0_unit_clauses c_re ++ active_irred_clauses db_re))) |] -*
                 we_p       |-> primR Tint 1$m (Vint write_e) -*
                 re_p       |-> primR Tint 1$m (Vint next_num) -*
                 next_num_p |-> primR Tint 1$m (Vint next_num) -*
                 this       |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring))                |-> primR k_ptr_ty 1$m (Vptr kp) -*
                 this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))       |-> primR Tbool 1$m (Vbool pu_re) -*
                 this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) -*
                 this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))      |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) -*
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
                 this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) -*
                 int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) -*
                 int_arrR 1 ip0.(p_tainted)   lt_tc -*
                 int_arrR 1 ip0.(p_ext_ent)   le_s -*
                 kp |-> structR kernel_cls 1$m -*
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) -*
                 int_arrR 1 h0.(p_learnt) lb_re -*
                 int_arrR 1 e0.(p_ewits)  ew_s -*
                 int_arrR 1 e0.(p_eoffs)  eo_s -*
                 int_arrR 1 e0.(p_eszs)   es_s -*
                 int_arrR 1 e0.(p_elits)  e0.(l_elits) -*
                 coreR kp 1 c_re -*
                 dbR kp 1 db_re -*
                 watchR kp 1 w_re -*
                 wp_block inc_tu rho_re ss_re K_re)%I).
            iAssert Cont_re_ty
              with "[- Hwe Hre Hnnum Hst Hk Hpu Hpols_p Heecap Hpt_p Hpee_p Haols_a Hat_a Haee_a Hkst Hplb_p Hpew_p Hpeo_p Hpes_p Hpel_p Halb_a Haew_a Haeo_a Haes_a Hael_a Hcore Hdb Hwatch]"
              as "Hcont_re"; last first.
            { set (Inv_re := fun (rem_re : nat) =>
                (Exists (pu_cur : bool) (we re : Z) (ew_c eo_c es_c le_c lb_c : list Z)
                        (c_cur : CoreData) (db_cur : DbData) (w_cur : WatchData),
                   [| re = next_num - Z.of_nat rem_re /\
                      0 <= we <= re /\ re <= next_num /\
                      Z.to_nat we = length (chron_kept (Z.to_nat re)) /\
                      Z.of_nat (length ew_c) = e0.(ke_ext_cap) /\ List.Forall int_bound ew_c /\
                      Z.of_nat (length eo_c) = e0.(ke_ext_cap) /\ List.Forall int_bound eo_c /\
                      Z.of_nat (length es_c) = e0.(ke_ext_cap) /\ List.Forall int_bound es_c /\
                      (forall idx : Z, re <= idx < next_num ->
                         ew_c !! Z.to_nat idx = e0.(l_ewits) !! Z.to_nat idx /\
                         eo_c !! Z.to_nat idx = e0.(l_eoffs) !! Z.to_nat idx /\
                         es_c !! Z.to_nat idx = e0.(l_eszs)  !! Z.to_nat idx) /\
                      Z.of_nat (length le_c) = ip0.(ip_ext_ent_cap) /\
                      List.Forall (fun x => x = 0 \/ x = 1) le_c /\
                      (forall idx : Z, re <= idx < next_num ->
                         le_c !! Z.to_nat idx = ip0.(l_ext_ent) !! Z.to_nat idx) /\
                      Z.of_nat (length lb_c) = N + 2 /\ List.Forall int_bound lb_c /\
                      (forall k : Z, 0 <= k < we ->
                         let wit_k := z_nth ew_c k 1 in
                         let ofs_k := z_nth eo_c k 0 in
                         let sz_k  := z_nth es_c k 0 in
                         let cl_k  := z_slice e0.(l_elits) ofs_k sz_k in
                         (chron_kept (Z.to_nat re)) !! Z.to_nat k = Some (wit_k, cl_k) /\
                         CdclModel.valid_lit_n N wit_k /\
                         0 <= ofs_k /\ 0 <= sz_k <= N + 2 /\ ofs_k + sz_k <= e0.(ke_num_ext_lits) /\
                         List.Forall (CdclModel.valid_lit_n N) cl_k /\
                         (z_nth le_c k 0 <> 0 -> SatModel.entails (F_synced_of io0) cl_k)) /\
                      CoreWF db_cur.(kdb_num_clauses) c_cur /\
                      c_cur.(kc_max_var) = N /\
                      c_cur.(kc_level) = 0 /\
                      (forall u : Z, elim_of_core c_cur u = elim_of_core c_rv u) /\
                      DbWF N (elim_of_core c_cur) db_cur /\
                      db_cur.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
                      db_cur.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
                      WatchWF N db_cur.(kdb_num_clauses) w_cur /\
                      w_cur.(kw_watch_cap) = w0.(kw_watch_cap) /\
                      db_cur.(kdb_num_clauses) + sum_rest_cl tainted_fn e0 (Z.to_nat re) (Z.to_nat (next_num - re)) + dcl <= db0.(kdb_clause_cap) /\
                      db_cur.(kdb_num_lits) + sum_rest_lits tainted_fn e0 (Z.to_nat re) (Z.to_nat (next_num - re)) + dlits_tot <= db0.(kdb_lits_cap) /\
                      w_cur.(kw_num_watches) + 2 * (sum_rest_cl tainted_fn e0 (Z.to_nat re) (Z.to_nat (next_num - re)) + dcl) <= w0.(kw_watch_cap) /\
                      (pu_cur = true <-> c_cur.(kc_unsat) = true) /\
                      (pu_cur = false ->
                       forall cid : Z, 0 <= cid < db_cur.(kdb_num_clauses) ->
                         z_nth db_cur.(l_cl_garb) cid 1 = 0 ->
                         SatModel.entails (level0_unit_clauses c_cur ++ active_irred_clauses db_cur)
                                          (clause_of_db db_cur cid)) /\
                      ((pu_cur = true /\
                        SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat re))) \/
                       (pu_cur = false /\
                        InprocessingModel.equiv_cnf
                          (F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat re))
                          (level0_unit_clauses c_cur ++ active_irred_clauses db_cur))) |] **
                   denoteModule inc_tu **
                   we_p       |-> primR Tint 1$m (Vint we) **
                   re_p       |-> primR Tint 1$m (Vint re) **
                   next_num_p |-> primR Tint 1$m (Vint next_num) **
                   this       |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring))                |-> primR k_ptr_ty 1$m (Vptr kp) **
                   this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))       |-> primR Tbool 1$m (Vbool pu_cur) **
                   this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                   this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))      |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                   this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))      |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                   this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
                   int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                   int_arrR 1 ip0.(p_tainted)   lt_tc **
                   int_arrR 1 ip0.(p_ext_ent)   le_c **
                   kp |-> structR kernel_cls 1$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_ewits)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eoffs)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_eszs)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                   int_arrR 1 h0.(p_learnt) lb_c **
                   int_arrR 1 e0.(p_ewits)  ew_c **
                   int_arrR 1 e0.(p_eoffs)  eo_c **
                   int_arrR 1 e0.(p_eszs)   es_c **
                   int_arrR 1 e0.(p_elits)  e0.(l_elits) **
                   coreR kp 1 c_cur **
                   dbR kp 1 db_cur **
                   watchR kp 1 w_cur **
                   Cont_re_ty)%I).
              iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_re (Z.to_nat next_num)
                        with "[Hwe Hre Hnnum Hst Hk Hpu Hpols_p Heecap Hpt_p Hpee_p Haols_a Hat_a Haee_a Hkst Hplb_p Hpew_p Hpeo_p Hpes_p Hpel_p Halb_a Haew_a Haeo_a Haes_a Hael_a Hcore Hdb Hwatch Hcont_re]").
              - unfold Inv_re.
                iDestruct 1 as (pu_re we re ew_s eo_s es_s le_s lb_re c_re db_re w_re
                  (Hre_eq & Hwe_le & _ & Hwe_len & Hlew & Hibew & Hleo & Hibeo & Hles & Hibes & _ & Hlee & Hible & _ & Hllb & Hiblb & Hkept_k & Hcwf_c & Hmv_c & Hlv_c & Hel_c & Hdb_c & Hdcc & Hdlc & Hwwf_c & Hwwc & Hremc_c & Hreml_c & Hremw_c & Hpu_iff & Hdb_ent_c & Hsem_c))
                  "(_ & Hwe & Hre & Hnnum & Hst & Hk & Hpu & Hpols_p & Heecap & Hpt_p & Hpee_p & Haols_a & Hat_a & Haee_a & Hkst & Hplb_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Halb_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcore & Hdb & Hwatch & Hcont)".
                replace re with next_num in * by lia.
                replace (next_num - next_num) with 0 in Hremc_c, Hreml_c, Hremw_c by lia.
                change (Z.to_nat 0) with 0%nat in Hremc_c, Hreml_c, Hremw_c.
                cbn [sum_rest_cl sum_rest_lits] in Hremc_c, Hreml_c, Hremw_c.
                iStep (wp_cmp_locals inc_tu _ Blt "read_e"%pstring "next_num"%pstring re_p next_num_p 1 1 next_num next_num false)
                  with "Hre Hnnum";
                  [reflexivity | reflexivity | exact Hnnum_ib | exact Hnnum_ib | solve_cmp |].
                iIntros (ft_r Hft_r) "[Hre Hnnum]". iSplitR; [done|].
                iApply ("Hcont" $! pu_re we ew_s eo_s es_s le_s lb_re c_re db_re w_re
                          with "[%] Hwe Hre Hnnum Hst Hk Hpu Hpols_p Heecap Hpt_p Hpee_p Haols_a Hat_a Haee_a Hkst Hplb_p Hpew_p Hpeo_p Hpes_p Hpel_p Halb_a Haew_a Haeo_a Haes_a Hael_a Hcore Hdb Hwatch");
                  exact (conj ltac:(lia) (conj Hwe_len (conj Hlew (conj Hibew (conj Hleo (conj Hibeo
                           (conj Hles (conj Hibes (conj Hlee (conj Hible (conj Hllb (conj Hiblb
                           (conj Hkept_k (conj Hcwf_c (conj Hmv_c (conj Hlv_c (conj Hel_c
                           (conj Hdb_c (conj Hdcc (conj Hdlc (conj Hwwf_c (conj Hwwc
                           (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                           (conj Hpu_iff (conj Hdb_ent_c Hsem_c))))))))))))))))))))))))))).
              - intros rem_re'. unfold Inv_re.
                iDestruct 1 as (pu_cur we re ew_c eo_c es_c le_c lb_c c_cur db_cur w_cur
                  (Hre_eq & Hwe_le & Hre_le & Hwe_len & Hlew & Hibew & Hleo & Hibeo & Hles & Hibes & Htail_e & Hlee & Hible & Htail_le & Hllb & Hiblb & Hkept_k & Hcwf_c & Hmv_c & Hlv_c & Hel_c & Hdb_c & Hdcc & Hdlc & Hwwf_c & Hwwc & Hremc_c & Hreml_c & Hremw_c & Hpu_iff & Hdb_ent_c & Hsem_c))
                  "(#Hmod' & Hwe & Hre & Hnnum & Hst & Hk & Hpu & Hpols_p & Heecap & Hpt_p & Hpee_p & Haols_a & Hat_a & Haee_a & Hkst & Hplb_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Halb_a & Haew_a & Haeo_a & Haes_a & Hael_a & Hcore & Hdb & Hwatch & Hcont)".
                assert (Hre_lt : 0 <= re < next_num) by lia.
                assert (Hre_ib : int_bound re) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hre1_ib : int_bound (re + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hwe_ib : int_bound we) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hwe1_ib : int_bound (we + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                iStep (wp_cmp_locals inc_tu _ Blt "read_e"%pstring "next_num"%pstring re_p next_num_p 1 1 re next_num true)
                  with "Hre Hnnum";
                  [reflexivity | reflexivity | exact Hre_ib | exact Hnnum_ib | solve_cmp |].
                iIntros (ft_r Hft_r) "[Hre Hnnum]". iExists true. iSplitR; [done|].
                destruct (Htail_e re ltac:(lia)) as [Hlk_ew_eq [Hlk_eo_eq Hlk_es_eq]].
                destruct (ewf_entries _ _ Hewf0 re ltac:(unfold next_num in *; lia)) as [Hwit_v [Heoff_ge [Hesz_b [Heend_le Helits_v]]]].
                set (wit := z_nth e0.(l_ewits) re 1) in *.
                set (eoff := z_nth e0.(l_eoffs) re 0) in *.
                set (esz := z_nth e0.(l_eszs) re 0) in *.
                assert (Hlk_wit  : ew_c !! Z.to_nat re = Some wit)  by (rewrite Hlk_ew_eq; apply lookup_lt_z_nth; lia).
                assert (Hlk_eoff : eo_c !! Z.to_nat re = Some eoff) by (rewrite Hlk_eo_eq; apply lookup_lt_z_nth; lia).
                assert (Hlk_esz  : es_c !! Z.to_nat re = Some esz)  by (rewrite Hlk_es_eq; apply lookup_lt_z_nth; lia).
                pose proof (CdclModel.valid_lit_n_var _ _ Hwit_v) as Hwv_b.
                set (wv := Z.abs wit); change (SatModel.lit_var wit) with wv in Hwv_b.
                assert (Hwit_abs : -2147483647 <= wit <= 2147483647)
                  by (unfold CdclModel.valid_lit_n, SatModel.lit_var, MAX_KERNEL_VARS in *; lia).
                assert (Hwit_ib : int_bound wit) by (unfold int_bound; lia).
                assert (Heoff_ib : int_bound eoff) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                assert (Hesz_ib  : int_bound esz)  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                set (tw := z_nth lt_tc wv 0).
                assert (Hlk_tw : lt_tc !! Z.to_nat wv = Some tw) by (apply lookup_lt_z_nth; lia).
                assert (Htw_01 : tw = 0 \/ tw = 1) by (unfold tw; eapply Forall_z_nth; [exact Hibt_tc | lia]).
                assert (Htw_ib : int_bound tw) by (unfold int_bound; destruct Htw_01; lia).
                iStep (wp_decl_k_arr_var _ "wit"%pstring "ext_wits"%pstring "read_e"%pstring)
                  with "Hk Hst Hkst Hpew_p Haew_a Hre";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_wit |].
                iIntros (wit_p) "Hk Hst Hkst Hpew_p Haew_a Hre Hwit".
                iStep (wp_decl_k_arr_var _ "eoff"%pstring "ext_offsets"%pstring "read_e"%pstring)
                  with "Hk Hst Hkst Hpeo_p Haeo_a Hre";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_eoff |].
                iIntros (eoff_p) "Hk Hst Hkst Hpeo_p Haeo_a Hre Heoff".
                iStep (wp_decl_k_arr_var _ "esz"%pstring "ext_sizes"%pstring "read_e"%pstring)
                  with "Hk Hst Hkst Hpes_p Haes_a Hre";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_esz |].
                iIntros (esz_p) "Hk Hst Hkst Hpes_p Haes_a Hre Hesz".
                iApply (wp_decl_k_abs_lit _ "wv"%pstring "wit"%pstring _ _ this kp wit_p 1 1 1 1 wit
                          with "[$Hmod' $Hk $Hst $Hkst $Hwit Heoff Hesz Hwe Hre Hnnum Hpu Hpols_p Heecap Hpt_p Hpee_p Haols_a Hat_a Haee_a Hplb_p Hpew_p Hpeo_p Hpes_p Hpel_p Halb_a Haew_a Haeo_a Haes_a Hael_a Hcore Hdb Hwatch Hcont]");
                  [discriminate | reflexivity | reflexivity | exact Hwit_abs |].
                iIntros (wv_p) "Hk Hst Hkst Hwit Hwv".
                iStep (wp_decl_int_arr_inc inc_tu _ "tw"%pstring inc_cls "tainted_buf"%pstring "wv"%pstring false)
                  with "Hpt_p Hat_a Hwv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_tw |].
                iIntros (tw_p) "Hpt_p Hat_a Hwv Hst Htw".
                rewrite (sum_rest_cl_step tainted_fn e0 re next_num Hre_lt) in Hremc_c, Hremw_c.
                rewrite (sum_rest_lits_step tainted_fn e0 re next_num Hre_lt) in Hreml_c.
                fold wit esz in Hremc_c, Hremw_c, Hreml_c; change (SatModel.lit_var wit) with wv in Hremc_c, Hremw_c, Hreml_c.
                iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (tw <> 0))
                          (tw_p |-> primR Tint 1$m (Vint tw)))
                  with "Htw";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Htw_ib | exact int_bound_0 | solve_cmp] |].
                iSplit; iIntros (Htw_nz) "Htw".
                + (* Tainted entry: call `this->ingest_clause_slice(1, eoff, esz)` *)
                  apply bool_decide_eq_true_1 in Htw_nz; assert (Htw1 : tw = 1) by lia.
                  assert (Htf_t : tainted_fn wv = true)
                    by (unfold tainted_fn, tainted_fn_list; replace ((1 <=? wv) && (wv <=? N)) with true by lia; fold tw; rewrite Htw1; reflexivity).
                  rewrite Htf_t in Hremc_c, Hremw_c, Hreml_c.
                  pose proof (sum_rest_cl_bounds tainted_fn e0 (Z.to_nat (re + 1)) (Z.to_nat (next_num - (re + 1)))) as Hrc_rem_b.
                  pose proof (sum_rest_lits_bounds tainted_fn e0 (Z.to_nat (re + 1)) (Z.to_nat (next_num - (re + 1))) (fun i Hi => Hesz_nn i ltac:(lia))) as Hrl_rem_b.
                  set (cl_re := z_slice e0.(l_elits) eoff esz).
                  assert (Hcl_re_v : List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c_cur (SatModel.lit_var l) = false) cl_re).
                  { assert (Hin_stk : In (wit, cl_re) (stk_of_ext e0)).
                    { unfold stk_of_ext; apply (proj1 (in_rev _ _)).
                      pose proof (ext_entries_chron_nth e0 re Hre_lt) as Hlk_ch.
                      apply In_iff_lookup; exists (Z.to_nat re); exact Hlk_ch. }
                    unfold IncrementalModel.TaintClosed in Htc_closed.
                    rewrite List.Forall_forall in Htc_closed; pose proof (Htc_closed (wit, cl_re) Hin_stk Htf_t) as Htc_cl; cbn [snd] in Htc_cl.
                    rewrite List.Forall_forall in Helits_v; rewrite List.Forall_forall in Htc_cl;
                      apply List.Forall_forall; intros l Hl.
                    pose proof (Helits_v l Hl) as Hvl; split; [exact Hvl|].
                    rewrite (Hel_c _); exact (Hnel_rv _ (CdclModel.valid_lit_n_var _ _ Hvl) (Htc_cl l Hl)). }
                  set (Qpost_ing :=
                    (Exists (pu' : bool) (lb' : list Z) (c' : CoreData) (db' : DbData) (w' : WatchData),
                       [| CoreWF db'.(kdb_num_clauses) c' /\
                          c'.(kc_max_var) = N /\ c'.(kc_level) = 0 /\
                          (forall v : Z, elim_of_core c' v = elim_of_core c_cur v) /\
                          DbWF N (elim_of_core c') db' /\
                          WatchWF N db'.(kdb_num_clauses) w' /\
                          Z.of_nat (length lb') = N + 2 /\ List.Forall int_bound lb' /\
                          db'.(kdb_clause_cap) = db_cur.(kdb_clause_cap) /\
                          db'.(kdb_lits_cap)   = db_cur.(kdb_lits_cap) /\
                          w'.(kw_watch_cap)    = w_cur.(kw_watch_cap) /\
                          db'.(kdb_num_clauses) <= db_cur.(kdb_num_clauses) + 1 /\
                          db'.(kdb_num_lits)    <= db_cur.(kdb_num_lits) + esz /\
                          w'.(kw_num_watches)   <= w_cur.(kw_num_watches) + 2 /\
                          (forall j : Z, 0 <= j < db'.(kdb_num_clauses) ->
                             z_nth db'.(l_cl_garb) j 1 = 0 ->
                             (j < db_cur.(kdb_num_clauses) /\ z_nth db_cur.(l_cl_garb) j 1 = 0 /\
                              z_nth db'.(l_cl_red) j 1 = z_nth db_cur.(l_cl_red) j 1 /\
                              clause_of_db db' j = clause_of_db db_cur j) \/
                             (j = db_cur.(kdb_num_clauses) /\ z_nth db'.(l_cl_red) j 1 = 0)) /\
                          (pu_cur = true -> pu' = true /\ c' = c_cur) /\
                          (pu_cur = false -> c_cur.(kc_unsat) = false ->
                             (pu' = true <-> c'.(kc_unsat) = true) /\
                             let F0 := level0_unit_clauses c_cur ++ active_irred_clauses db_cur in
                             let F' := level0_unit_clauses c' ++ active_irred_clauses db' in
                             (pu' = true /\ SatModel.unsatisfiable (F0 ++ [cl_re])) \/
                             (pu' = false /\ InprocessingModel.equiv_cnf (F0 ++ [cl_re]) F')) |] **
                       this |-> structR inc_cls 1$m **
                       this ,, _field (Field inc_cls (field_name.Id "k"%pstring))          |-> primR k_ptr_ty 1$m (Vptr kp) **
                       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') **
                       this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                       int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                       kp |-> structR kernel_cls 1$m **
                       kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                       int_arrR 1 e0.(p_elits) e0.(l_elits) **
                       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                       int_arrR 1 h0.(p_learnt) lb' **
                       coreR kp 1 c' ** dbR kp 1 db' ** watchR kp 1 w')%I).
                  iApply (wp_stmt_inc_mcall3_const_vars_void _
                            fn_inc_ingest_clause_slice m_inc_ingest_clause_slice
                            1 "eoff"%pstring "esz"%pstring _ _
                            this eoff_p esz_p 1 1 1 eoff esz
                            (this ,, _field (Field inc_cls (field_name.Id "k"%pstring))          |-> primR k_ptr_ty 1$m (Vptr kp) **
                             this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu_cur) **
                             this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                             int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                             kp |-> structR kernel_cls 1$m **
                             kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                             int_arrR 1 e0.(p_elits) e0.(l_elits) **
                             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                             int_arrR 1 h0.(p_learnt) lb_c **
                             coreR kp 1 c_cur ** dbR kp 1 db_cur ** watchR kp 1 w_cur)
                            Qpost_ing
                            with "[$Hmod' $Hst $Heoff $Hesz $Hk $Hpu $Hpols_p $Haols_a $Hkst $Hpel_p $Hael_a $Hplb_p $Halb_a $Hcore $Hdb $Hwatch Hwit Hwv Htw Hwe Hre Hnnum Heecap Hpt_p Hpee_p Hat_a Haee_a Hpew_p Hpeo_p Hpes_p Haew_a Haeo_a Haes_a Hcont]");
                    [reflexivity | exact int_bound_1 | reflexivity | reflexivity |
                     exact m_inc_ingest_clause_slice_in_tu | reflexivity | eexists; reflexivity | |].
                  * intros pa1 pa2 pa3 Qm.
                    iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Heoff & Hesz & Hk & Hpu & Hpols_p & Haols_a & Hkst & Hpel_p & Hael_a & Hplb_p & Halb_a & Hcore & Hdb & Hwatch) & HQm)".
                    iApply (wp_inc_ingest_clause_slice this kp pa1 pa2 pa3 1 1 1 1 1 1 1 1 1 1 1
                              pu_cur N 1 eoff esz io0.(p_orig_lits) e0.(p_elits) h0.(p_learnt)
                              io0.(l_orig_lits) e0.(l_elits) lb_c c_cur db_cur w_cur Qm
                              HN_b Hmv_c Hcwf_c Hlv_c Hdb_c Hwwf_c Hllb Hiblb
                              (or_intror eq_refl) Heoff_ge Hesz_b ltac:(simpl; lia) ltac:(simpl; lia)
                              Hcl_re_v ltac:(discriminate) ltac:(lia) ltac:(lia) ltac:(lia)
                              with "[$Hst $Hk $Hpu $Hpols_p $Haols_a $Hkst $Hpel_p $Hael_a $Hplb_p $Halb_a $Hcore $Hdb $Hwatch $Hpa1 $Hpa2 $Hpa3 Heoff Hesz HQm]").
                    iIntros (rp pu' lb' c' db' w' Hp_ing)
                      "Hst Hk Hpu Hpols_p Haols_a Hkst Hpel_p Hael_a Hplb_p Halb_a Hcore Hdb Hwatch Hpa1 Hpa2 Hpa3 Hrp".
                    destruct Hp_ing as (Hc1 & Hc2 & Hc3 & _ & Hc5 & Hc6 & Hc7 & Hc8 & Hc9 & Hc10 & Hc11 & Hc12 & Hc13 & Hc14 & Hc15 & Hc16 & Hc17 & _ & Hc19).
                    iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$Heoff $Hesz Hst Hk Hpu Hpols_p Haols_a Hkst Hpel_p Hael_a Hplb_p Halb_a Hcore Hdb Hwatch] Hrp").
                    unfold Qpost_ing; iExists pu', lb', c', db', w'; iFrame; iPureIntro.
                    exact (conj Hc1 (conj Hc2 (conj Hc3 (conj Hc5 (conj Hc6 (conj Hc7 (conj Hc8
                             (conj Hc9 (conj Hc10 (conj Hc11 (conj Hc12 (conj Hc13 (conj Hc14
                             (conj Hc15 (conj Hc16 (conj Hc17 Hc19)))))))))))))))).
                  * unfold Qpost_ing.
                    iIntros "Heoff Hesz (%pu' & %lb' & %c' & %db' & %w' & (%Hcwf' & %Hmv' & %Hlv' & %Hel' & %Hdb' & %Hwwf' & %Hllb' & %Hiblb' & %Hdcc' & %Hdlc' & %Hwwc' & %Hdnc' & %Hdnl' & %Hwnw' & %Hsurv' & %Hput_t & %Hpuf_f) & Hst & Hk & Hpu & Hpols_p & Haols_a & Hkst & Hpel_p & Hael_a & Hplb_p & Halb_a & Hcore & Hdb & Hwatch)".
                    iApply wp_block_nil. iApply Kseq_elim_normal.
                    iStep (wp_stmt_op_local_const inc_tu _ "read_e"%pstring Badd _ _ re_p re 1 (re + 1)) with "Hre";
                      [exact cadical_inc_tu_cpp17 | reflexivity | exact Hre_ib | exact int_bound_1 | exact Hre1_ib | reflexivity |].
                    iIntros "Hre". iApply wp_block_nil.
                    iApply (Kdel_int_elim tw_p tw); [exact Logic.I | iFrame "Htw"].
                    iApply (Kdel_int_elim wv_p wv); [exact Logic.I | iFrame "Hwv"].
                    iApply (Kdel_int_elim esz_p esz); [exact Logic.I | iFrame "Hesz"].
                    iApply (Kdel_int_elim eoff_p eoff); [exact Logic.I | iFrame "Heoff"].
                    iApply (Kdel_int_elim wit_p wit); [exact Logic.I | iFrame "Hwit"].
                    iApply Kloop_elim_normal. iNext.
                    assert (Hck_eq : chron_kept (Z.to_nat (re + 1)) = chron_kept (Z.to_nat re)).
                    { unfold chron_kept; replace (Z.to_nat (re + 1)) with (Z.to_nat re + 1)%nat by lia.
                      rewrite ext_entries_prefix_snoc filter_app /=; replace (Z.of_nat (Z.to_nat re)) with re by lia.
                      unfold ext_entry_at; cbn [fst]; fold wit; change (SatModel.lit_var wit) with wv; rewrite Htf_t /= app_nil_r; reflexivity. }
                    assert (Hcr_eq : chron_rest (Z.to_nat (re + 1)) = chron_rest (Z.to_nat re) ++ [cl_re]).
                    { unfold chron_rest; replace (Z.to_nat (re + 1)) with (Z.to_nat re + 1)%nat by lia.
                      rewrite ext_entries_prefix_snoc filter_app map_app /=; replace (Z.of_nat (Z.to_nat re)) with re by lia.
                      unfold ext_entry_at; cbn [fst snd]; fold wit eoff esz cl_re; change (SatModel.lit_var wit) with wv; rewrite Htf_t /=; reflexivity. }
                    unfold Inv_re. iExists pu', we, (re + 1), ew_c, eo_c, es_c, le_c, lb', c', db', w'.
                    iFrame "Hmod'"; iFrame. iPureIntro.
                    rewrite Hck_eq Hcr_eq.
                    refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hwe_len
                             (conj Hlew (conj Hibew (conj Hleo (conj Hibeo (conj Hles (conj Hibes
                             (conj (fun idx Hidx => Htail_e idx ltac:(lia)) (conj Hlee (conj Hible
                             (conj (fun idx Hidx => Htail_le idx ltac:(lia)) (conj Hllb' (conj Hiblb'
                             (conj Hkept_k (conj Hcwf' (conj Hmv' (conj Hlv'
                             (conj (fun u => eq_trans (Hel' u) (Hel_c u))
                             (conj Hdb' (conj (eq_trans Hdcc' Hdcc) (conj (eq_trans Hdlc' Hdlc)
                             (conj Hwwf' (conj (eq_trans Hwwc' Hwwc)
                             (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) _))))))))))))))))))))))))))))).
                    destruct pu_cur.
                    -- destruct (Hput_t eq_refl) as [-> ->].
                       destruct Hsem_c as [[_ Huns0] | [Hbad _]]; [|discriminate].
                       refine (conj Hpu_iff (conj (fun H => False_ind _ (Bool.diff_true_false H)) (or_introl (conj eq_refl _)))).
                       intros [V HV]; apply Huns0; exists V.
                       rewrite app_assoc in HV; unfold SatModel.sat_cnf in HV; apply Forall_app in HV; exact (proj1 HV).
                    -- assert (Hcu_f : c_cur.(kc_unsat) = false)
                         by (destruct (c_cur.(kc_unsat)) eqn:Hcu; [pose proof (proj2 Hpu_iff eq_refl); discriminate | reflexivity]).
                       destruct Hsem_c as [[Hbad _] | [_ Heq0]]; [discriminate|].
                       destruct (Hpuf_f eq_refl Hcu_f) as [Hpu'_iff [[-> Huns'] | [-> Heq']]].
                       ++ refine (conj Hpu'_iff (conj (fun H => False_ind _ (Bool.diff_true_false H)) (or_introl (conj eq_refl _)))).
                          intros [V HV]; apply Huns'; exists V.
                          rewrite app_assoc in HV; unfold SatModel.sat_cnf in HV |- *.
                          apply Forall_app in HV as [HV0 HV_cl]; apply Forall_app; split; [exact (proj1 (Heq0 V) HV0) | exact HV_cl].
                       ++ refine (conj Hpu'_iff (conj (fun _ => ingest_step_entails_preserved N c_cur c' db_cur db' cl_re Hdb' (Hdb_ent_c eq_refl) Hsurv' Heq')
                                        (or_intror (conj eq_refl _)))).
                          intros V; rewrite app_assoc; split; intros HV.
                          ** apply (proj1 (Heq' V)); unfold SatModel.sat_cnf in HV |- *; apply Forall_app in HV as [HV0 HVc]; apply Forall_app; split; [exact (proj1 (Heq0 V) HV0) | exact HVc].
                          ** pose proof (proj2 (Heq' V) HV) as HV1; unfold SatModel.sat_cnf in HV1 |- *; apply Forall_app in HV1 as [HV0 HVc]; apply Forall_app; split; [exact (proj2 (Heq0 V) HV0) | exact HVc].
                + (* Untainted entry: compact `ext_wits`, `ext_offsets`, `ext_sizes`, `ext_entailed_buf` to `write_e` *)
                  apply bool_decide_eq_false_1 in Htw_nz; assert (Htw0 : tw = 0) by lia.
                  assert (Htf_f : tainted_fn wv = false)
                    by (unfold tainted_fn, tainted_fn_list; replace ((1 <=? wv) && (wv <=? N)) with true by lia; fold tw; rewrite Htw0; reflexivity).
                  rewrite Htf_f in Hremc_c, Hremw_c, Hreml_c.
                  assert (Hwe_lt_ec : we < e0.(ke_ext_cap)) by lia.
                  assert (Hwe_lt_eec : we < ip0.(ip_ext_ent_cap)) by lia.
                  assert (Hre_lt_eec : re < ip0.(ip_ext_ent_cap)) by lia.
                  assert (Hlk_ew_w : ew_c !! Z.to_nat we = Some (z_nth ew_c we 1)) by (apply lookup_lt_z_nth; lia).
                  assert (Hlk_eo_w : eo_c !! Z.to_nat we = Some (z_nth eo_c we 0)) by (apply lookup_lt_z_nth; lia).
                  assert (Hlk_es_w : es_c !! Z.to_nat we = Some (z_nth es_c we 0)) by (apply lookup_lt_z_nth; lia).
                  pose proof (Htail_le re ltac:(lia)) as Hlk_le_eq.
                  set (ef_r := z_nth ip0.(l_ext_ent) re 0).
                  assert (Hlk_le_r : le_c !! Z.to_nat re = Some ef_r) by (rewrite Hlk_le_eq; apply lookup_lt_z_nth; lia).
                  assert (Hefr_01 : ef_r = 0 \/ ef_r = 1) by (unfold ef_r; eapply Forall_z_nth; [exact (ipwf_ib_ext_ent _ _ Hprot0) | lia]).
                  assert (Hlk_le_w : le_c !! Z.to_nat we = Some (z_nth le_c we 0)) by (apply lookup_lt_z_nth; lia).
                  iStep (wp_stmt_set_k_arr_vars_inc _ "ext_wits"%pstring "write_e"%pstring "wit"%pstring)
                    with "Hk Hst Hkst Hpew_p Haew_a Hwe Hwit";
                    [reflexivity | reflexivity | reflexivity | lia | exact Hlk_ew_w |];
                    iIntros "Hk Hst Hkst Hpew_p Haew_a Hwe Hwit".
                  iStep (wp_stmt_set_k_arr_vars_inc _ "ext_offsets"%pstring "write_e"%pstring "eoff"%pstring)
                    with "Hk Hst Hkst Hpeo_p Haeo_a Hwe Heoff";
                    [reflexivity | reflexivity | reflexivity | lia | exact Hlk_eo_w |];
                    iIntros "Hk Hst Hkst Hpeo_p Haeo_a Hwe Heoff".
                  iStep (wp_stmt_set_k_arr_vars_inc _ "ext_sizes"%pstring "write_e"%pstring "esz"%pstring)
                    with "Hk Hst Hkst Hpes_p Haes_a Hwe Hesz";
                    [reflexivity | reflexivity | reflexivity | lia | exact Hlk_es_w |];
                    iIntros "Hk Hst Hkst Hpes_p Haes_a Hwe Hesz".
                  iStep (wp_block_if_then_r inc_tu _ _ _ _ _ true
                            (we_p |-> primR Tint 1$m (Vint we) **
                             this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                             this |-> structR inc_cls 1$m))
                    with "Hwe Heecap Hst";
                    [intros ?; apply wp_cmp_local_field; [reflexivity | reflexivity | exact Hwe_ib | exact Heec_ib | solve_cmp] |].
                  iSplit; [|iIntros (Hbad); discriminate].
                  iIntros (_) "(Hwe & Heecap & Hst)".
                  iStep (wp_block_if_then_r inc_tu _ _ _ _ _ true
                            (re_p |-> primR Tint 1$m (Vint re) **
                             this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring)) |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                             this |-> structR inc_cls 1$m))
                    with "Hre Heecap Hst";
                    [intros ?; apply wp_cmp_local_field; [reflexivity | reflexivity | exact Hre_ib | exact Heec_ib | solve_cmp] |].
                  iSplit; [|iIntros (Hbad); discriminate].
                  iIntros (_) "(Hre & Heecap & Hst)".
                  iStep (wp_decl_int_arr_inc inc_tu _ "ef"%pstring inc_cls "ext_entailed_buf"%pstring "read_e"%pstring false)
                    with "Hpee_p Haee_a Hre Hst";
                    [discriminate | reflexivity | reflexivity | lia | exact Hlk_le_r |].
                  iIntros (ef_p) "Hpee_p Haee_a Hre Hst Hef".
                  iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "ext_entailed_buf"%pstring "write_e"%pstring "ef"%pstring)
                    with "Hpee_p Haee_a Hst Hwe Hef";
                    [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_le_w |].
                  iIntros "Hpee_p Haee_a Hst Hwe Hef".
                  iApply wp_block_nil.
                  iApply (Kdel_int_elim ef_p ef_r); [exact Logic.I | iFrame "Hef"].
                  iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                  iStep (wp_stmt_op_local_const inc_tu _ "write_e"%pstring Badd _ _ we_p we 1 (we + 1)) with "Hwe";
                    [exact cadical_inc_tu_cpp17 | reflexivity | exact Hwe_ib | exact int_bound_1 | exact Hwe1_ib | reflexivity |].
                  iIntros "Hwe".
                  iApply wp_block_nil. iApply Kseq_elim_normal.
                  iStep (wp_stmt_op_local_const inc_tu _ "read_e"%pstring Badd _ _ re_p re 1 (re + 1)) with "Hre";
                    [exact cadical_inc_tu_cpp17 | reflexivity | exact Hre_ib | exact int_bound_1 | exact Hre1_ib | reflexivity |].
                  iIntros "Hre". iApply wp_block_nil.
                  iApply (Kdel_int_elim tw_p tw); [exact Logic.I | iFrame "Htw"].
                  iApply (Kdel_int_elim wv_p wv); [exact Logic.I | iFrame "Hwv"].
                  iApply (Kdel_int_elim esz_p esz); [exact Logic.I | iFrame "Hesz"].
                  iApply (Kdel_int_elim eoff_p eoff); [exact Logic.I | iFrame "Heoff"].
                  iApply (Kdel_int_elim wit_p wit); [exact Logic.I | iFrame "Hwit"].
                  iApply Kloop_elim_normal. iNext.
                  assert (Hck_eq : chron_kept (Z.to_nat (re + 1)) = chron_kept (Z.to_nat re) ++ [(wit, z_slice e0.(l_elits) eoff esz)]).
                  { unfold chron_kept; replace (Z.to_nat (re + 1)) with (Z.to_nat re + 1)%nat by lia.
                    rewrite ext_entries_prefix_snoc filter_app /=; replace (Z.of_nat (Z.to_nat re)) with re by lia.
                    unfold ext_entry_at; cbn [fst]; fold wit eoff esz; change (SatModel.lit_var wit) with wv; rewrite Htf_f /=; reflexivity. }
                  assert (Hcr_eq : chron_rest (Z.to_nat (re + 1)) = chron_rest (Z.to_nat re)).
                  { unfold chron_rest; replace (Z.to_nat (re + 1)) with (Z.to_nat re + 1)%nat by lia.
                    rewrite ext_entries_prefix_snoc filter_app map_app /=; replace (Z.of_nat (Z.to_nat re)) with re by lia.
                    unfold ext_entry_at; cbn [fst]; fold wit; change (SatModel.lit_var wit) with wv; rewrite Htf_f /= app_nil_r; reflexivity. }
                  unfold Inv_re.
                  iExists pu_cur, (we + 1), (re + 1),
                    (<[Z.to_nat we := wit]> ew_c), (<[Z.to_nat we := eoff]> eo_c),
                    (<[Z.to_nat we := esz]> es_c), (<[Z.to_nat we := ef_r]> le_c),
                    lb_c, c_cur, db_cur, w_cur.
                  iFrame "Hmod'"; iFrame. iPureIntro.
                  rewrite Hck_eq Hcr_eq length_app /=.
                  refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                           (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
                           (conj _ (conj _ (conj _ (conj _ (conj Hllb (conj Hiblb
                           (conj _ (conj Hcwf_c (conj Hmv_c (conj Hlv_c (conj Hel_c
                           (conj Hdb_c (conj Hdcc (conj Hdlc (conj Hwwf_c (conj Hwwc
                           (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                           (conj Hpu_iff (conj Hdb_ent_c Hsem_c))))))))))))))))))))))))))))))).
                  * rewrite length_insert; exact Hlew.
                  * apply Forall_insert_Z; [exact Hibew | exact Hwit_ib].
                  * rewrite length_insert; exact Hleo.
                  * apply Forall_insert_Z; [exact Hibeo | exact Heoff_ib].
                  * rewrite length_insert; exact Hles.
                  * apply Forall_insert_Z; [exact Hibes | exact Hesz_ib].
                  * intros idx Hidx; rewrite !list_lookup_insert_ne; [exact (Htail_e idx ltac:(lia)) | lia..].
                  * rewrite length_insert; exact Hlee.
                  * apply Forall_insert_Z; [exact Hible | exact Hefr_01].
                  * intros idx Hidx; rewrite list_lookup_insert_ne; [exact (Htail_le idx ltac:(lia)) | lia].
                  * intros k Hk_b; destruct (Z.eq_dec k we) as [-> | Hnek].
                    -- rewrite !z_nth_insert_eq; [|lia..].
                       rewrite lookup_app_r; [|rewrite -Hwe_len; lia]; rewrite -Hwe_len Nat.sub_diag /=;
                       refine (conj eq_refl (conj Hwit_v (conj Heoff_ge (conj Hesz_b (conj Heend_le (conj Helits_v _)))))).
                       intros Hef_nz; exact (Hext_ent0 re Hre_lt Hre_lt_eec Hef_nz).
                    -- rewrite !z_nth_insert_ne; [|lia..].
                       rewrite lookup_app_l; [exact (Hkept_k k ltac:(lia)) | rewrite -Hwe_len; lia].
              - unfold Inv_re.
                iExists false, 0, 0, e0.(l_ewits), e0.(l_eoffs), e0.(l_eszs), ip0.(l_ext_ent), h0.(l_learnt), c_rv, db0, w0.
                iFrame "Hmod"; iFrame. iPureIntro.
                replace (next_num - 0) with next_num by lia.
                unfold chron_kept, chron_rest; rewrite ext_entries_prefix_0 /= app_nil_r Hu0_rv.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj eq_refl
                         (conj Hlew0 (conj (ewf_ib_ewits _ _ Hewf0)
                         (conj Hleo0 (conj (ewf_ib_eoffs _ _ Hewf0)
                         (conj Hles0 (conj (ewf_ib_eszs _ _ Hewf0)
                         (conj (fun _ _ => conj eq_refl (conj eq_refl eq_refl))
                         (conj Hlee0 (conj (ipwf_ib_ext_ent _ _ Hprot0)
                         (conj (fun _ _ => eq_refl) (conj Hllb0 (conj Hiblb0
                         (conj (fun k Hk => ltac:(lia)) (conj Hcwf_rv (conj Hmv_rv (conj Hlv_rv
                         (conj (fun _ => eq_refl) (conj Hdb_rv (conj eq_refl (conj eq_refl
                         (conj Hwwf0 (conj eq_refl (conj _ (conj _ (conj _
                         (conj _ (conj _ (or_intror (conj eq_refl (fun V => iff_refl _)))))))))))))))))))))))))))))))))).
                + change (Z.to_nat 0) with 0%nat; fold nrc_tot ncl ccap; unfold tnc, rem_cl in *; lia.
                + change (Z.to_nat 0) with 0%nat; fold nrl_tot nlits lcap; unfold tnl, rem_lits in *; lia.
                + change (Z.to_nat 0) with 0%nat; fold nrc_tot nw wcap; unfold tnc, rem_w in *; lia.
                + rewrite Hnu_rv; split; discriminate.
                + intros _ cid Hcid Hg0; exact (Hdb_ent0 cid Hcid Hg0). }
            iIntros (pu_re write_e ew_s eo_s es_s le_s lb_re c_re db_re w_re
              (Hwe_b & Hwe_len & Hlew & Hibew & Hleo & Hibeo & Hles & Hibes & Hlee & Hible & Hllb_re & Hiblb_re & Hkept_k & Hcwf_re & Hmv_re & Hlv_re & Hel_re & Hdb_re & Hdcc_re & Hdlc_re & Hwwf_re & Hwwc_re & Hremc_re & Hreml_re & Hremw_re & Hpure_iff & Hdb_ent_re & Hsem_re))
              "Hwe Hre Hnnum Hst Hk Hpu Hpols_p Heecap Hpt_p Hpee_p Haols_a Hat_a Haee_a Hkst Hplb_p Hpew_p Hpeo_p Hpes_p Hpel_p Halb_a Haew_a Haeo_a Haes_a Hael_a Hcore Hdb Hwatch".
            unfold rho_re, ss_re, K_re; clear Cont_re_ty rho_re ss_re K_re.
            (* `k->num_ext = write_e; if (write_e == 0) { k->num_ext_lits = 0; }` *)
            assert (Hwe_ib : int_bound write_e) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
            iStep (wp_stmt_set_k_field_int_var _ "num_ext"%pstring "write_e"%pstring)
              with "Hk Hst Hkst Hne_f Hwe";
              [reflexivity | reflexivity |]; iIntros "Hk Hst Hkst Hne_f Hwe".
            set (nel_new := if Z.eqb write_e 0 then 0 else e0.(ke_num_ext_lits)).
            match goal with |- context [wp_block inc_tu ?r_we0 (_ :: ?s_we0) ?k_we0] =>
              set (rho_we0 := r_we0); set (ss_we0 := s_we0); set (K_we0 := k_we0)
            end.
            iAssert (we_p  |-> primR Tint 1$m (Vint write_e) -*
                     this  |-> structR inc_cls 1$m -*
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                     kp    |-> structR kernel_cls 1$m -*
                     kp ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"%pstring)) |-> primR Tint 1$m (Vint nel_new) -*
                     wp_block inc_tu rho_we0 ss_we0 K_we0)%I
              with "[- Hwe Hst Hk Hkst Hnel_f]" as "Hjoin_we0"; last first.
            { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (Z.eqb write_e 0)
                        (we_p |-> primR Tint 1$m (Vint write_e)))
                with "Hwe";
                [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hwe_ib | exact int_bound_0 | simpl; destruct (Z.eqb_spec write_e 0); solve_cmp] |].
              iSplit; iIntros (Hwe0) "Hwe".
              - subst nel_new; rewrite Hwe0.
                iStep (wp_stmt_set_k_field_int_const _ "num_ext_lits"%pstring)
                  with "Hk Hst Hkst Hnel_f";
                  [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hnel_f".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply ("Hjoin_we0" with "Hwe Hst Hk Hkst Hnel_f").
              - subst nel_new; rewrite Hwe0.
                iApply ("Hjoin_we0" with "Hwe Hst Hk Hkst Hnel_f"). }
            iIntros "Hwe Hst Hk Hkst Hnel_f".
            unfold rho_we0, ss_we0, K_we0; clear rho_we0 ss_we0 K_we0.
            set (e_new :=
              {| ke_num_ext      := write_e;
                 ke_ext_cap      := e0.(ke_ext_cap);
                 ke_num_ext_lits := nel_new;
                 ke_ext_lits_cap := e0.(ke_ext_lits_cap);
                 p_mvals := e0.(p_mvals); l_mvals := e0.(l_mvals);
                 p_ewits := e0.(p_ewits); l_ewits := ew_s;
                 p_eoffs := e0.(p_eoffs); l_eoffs := eo_s;
                 p_eszs  := e0.(p_eszs);  l_eszs  := es_s;
                 p_elits := e0.(p_elits); l_elits := e0.(l_elits) |}).
            assert (Hewf_new : ExtWF N e_new).
            { constructor; simpl;
                try lia;
                try exact (ewf_len_mvals _ _ Hewf0);
                try exact Hlew; try exact Hleo; try exact Hles;
                try exact (ewf_len_elits _ _ Hewf0);
                try exact (ewf_ib_mvals _ _ Hewf0);
                try exact Hibew; try exact Hibeo; try exact Hibes;
                try exact (ewf_ib_elits _ _ Hewf0).
              - unfold nel_new; destruct (Z.eqb write_e 0); lia.
              - intros i Hi.
                destruct (Hkept_k i Hi) as (_ & Hv_i & Ho_i & Hs_i & Hend_i & Hvl_i & _).
                unfold nel_new; destruct (Z.eqb_spec write_e 0); [lia|].
                exact (conj Hv_i (conj Ho_i (conj Hs_i (conj Hend_i Hvl_i)))). }
            assert (Hstk_new : stk_of_ext e_new = IncrementalModel.stk_keep tainted_fn (stk_of_ext e0)).
            { apply stk_keep_from_chron_kept; [lia | simpl; lia | |].
              - simpl; unfold chron_kept in Hwe_len; rewrite ext_entries_prefix_full in Hwe_len; exact Hwe_len.
              - intros k Hk_b; destruct (Hkept_k k Hk_b) as [Hlk_k _].
                unfold chron_kept in Hlk_k; rewrite ext_entries_prefix_full in Hlk_k; exact Hlk_k. }
            assert (Haw_new : IncrementalModel.WitnessesAvoid prot_fn (stk_of_ext e_new)).
            { rewrite Hstk_new; unfold IncrementalModel.WitnessesAvoid, IncrementalModel.stk_keep.
              apply List.Forall_forall; intros [w c_w] Hwc; apply filter_In in Hwc as [Hin_s Hnt]; cbn [fst] in *.
              destruct (prot_fn (SatModel.lit_var w)) eqn:Hpw; [|reflexivity].
              exfalso.
              assert (Hvw : 1 <= SatModel.lit_var w <= N).
              { unfold stk_of_ext, ext_entries_chron in Hin_s; apply in_rev in Hin_s.
                apply in_map_iff in Hin_s as [ei [Heq_e Hei]]; apply in_map_iff in Hei as [in_i [<- Hi_s]]; apply in_seq in Hi_s.
                destruct (ewf_entries _ _ Hewf0 (Z.of_nat in_i) ltac:(lia)) as [Hvw0 _].
                unfold ext_entry_at in Heq_e; inversion Heq_e; subst w; exact (CdclModel.valid_lit_n_var _ _ Hvw0). }
              rewrite (Hprot_imp_tainted _ Hvw Hpw) in Hnt; discriminate. }
            (* 13c. Ingest delta original clauses (`nc = synced_orig_clauses .. num_orig_clauses - 1`) *)
            iStep (wp_decl_int_field inc_tu _ "nc"%pstring inc_cls "synced_orig_clauses"%pstring)
              with "Hsoc_f Hst"; [reflexivity|]; iIntros (nc_p) "Hsoc_f Hst Hnc".
            set (F_delta_pre := fun nc : Z =>
              map (orig_clause_at io0)
                (map Z.of_nat (seq (Z.to_nat io0.(io_synced_orig_clauses))
                                   (Z.to_nat (nc - io0.(io_synced_orig_clauses)))))).
            set (Inv_nc := fun (rem_nc : nat) =>
              (Exists (pu_nc : bool) (nc : Z) (lb_nc : list Z)
                      (c_nc : CoreData) (db_nc : DbData) (w_nc : WatchData),
                 [| nc = io0.(io_num_orig_clauses) - Z.of_nat rem_nc /\
                    io0.(io_synced_orig_clauses) <= nc <= io0.(io_num_orig_clauses) /\
                    Z.of_nat (length lb_nc) = N + 2 /\ List.Forall int_bound lb_nc /\
                    CoreWF db_nc.(kdb_num_clauses) c_nc /\
                    c_nc.(kc_max_var) = N /\ c_nc.(kc_level) = 0 /\
                    (forall u : Z, elim_of_core c_nc u = elim_of_core c_rv u) /\
                    DbWF N (elim_of_core c_nc) db_nc /\
                    db_nc.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
                    db_nc.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
                    WatchWF N db_nc.(kdb_num_clauses) w_nc /\
                    db_nc.(kdb_num_clauses) + (io0.(io_num_orig_clauses) - nc) <= db0.(kdb_clause_cap) /\
                    db_nc.(kdb_num_lits) + sum_slice_lens io0.(l_orig_len) (Z.to_nat nc) (Z.to_nat (io0.(io_num_orig_clauses) - nc)) <= db0.(kdb_lits_cap) /\
                    w_nc.(kw_num_watches) + 2 * (io0.(io_num_orig_clauses) - nc) <= w0.(kw_watch_cap) /\
                    w_nc.(kw_watch_cap) = w0.(kw_watch_cap) /\
                    (pu_nc = true <-> c_nc.(kc_unsat) = true) /\
                    (pu_nc = false ->
                     forall cid : Z, 0 <= cid < db_nc.(kdb_num_clauses) ->
                       z_nth db_nc.(l_cl_garb) cid 1 = 0 ->
                       SatModel.entails (level0_unit_clauses c_nc ++ active_irred_clauses db_nc)
                                        (clause_of_db db_nc cid)) /\
                    ((pu_nc = true /\
                      SatModel.unsatisfiable ((F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat next_num)) ++ F_delta_pre nc)) \/
                     (pu_nc = false /\
                      InprocessingModel.equiv_cnf
                        ((F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat next_num)) ++ F_delta_pre nc)
                        (level0_unit_clauses c_nc ++ active_irred_clauses db_nc))) |] **
                 denoteModule inc_tu **
                 nc_p       |-> primR Tint 1$m (Vint nc) **
                 we_p       |-> primR Tint 1$m (Vint write_e) **
                 re_p       |-> primR Tint 1$m (Vint next_num) **
                 cip_p      |-> primR Tbool 1$m (Vbool cip_final) **
                 v_p        |-> primR Tint 1$m (Vint (N + 1)) **
                 mv_p       |-> primR Tint 1$m (Vint N) **
                 m1_p       |-> primR Tint 1$m (Vint (-1)) **
                 one_p      |-> primR Tint 1$m (Vint 1) **
                 zero_p     |-> primR Tint 1$m (Vint 0) **
                 next_num_p |-> primR Tint 1$m (Vint next_num) **
                 this       |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring))                   |-> primR k_ptr_ty 1$m (Vptr kp) **
                 this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))          |-> primR Tbool 1$m (Vbool pu_nc) **
                 this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring))    |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) **
                 this ,, _field (Field inc_cls (field_name.Id "synced_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_synced_orig_clauses)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_off)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))           |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                 this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool true) **
                 this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))         |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                 this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
                 this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                 this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
                 int_arrR 1 io0.(p_orig_off)  io0.(l_orig_off) **
                 int_arrR 1 io0.(p_orig_len)  io0.(l_orig_len) **
                 int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                 int_arrR 1 ip0.(p_uvar)      ip0.(l_uvar) **
                 int_arrR 1 ip0.(p_prot)      lp_c **
                 int_arrR 1 ip0.(p_tainted)   lt_tc **
                 int_arrR 1 ip0.(p_ext_ent)   le_s **
                 kp |-> structR kernel_cls 1$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                 int_arrR 1 h0.(p_learnt) lb_nc **
                 coreR kp 1 c_nc ** dbR kp 1 db_nc ** watchR kp 1 w_nc **
                 extR kp 1 e_new **
                 Cont_sy_ty)%I).
            iAssert (extR kp 1 e_new)
              with "[Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hpel_p Hamv_a Haew_a Haeo_a Haes_a Hael_a]"
              as "Hext_new".
            { unfold extR; simpl; iFrame. }
            iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_nc (Z.to_nat dcl)
                      with "[Hnc Hwe Hre Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hext_new Hcont_sync]").
            + (* Base `nc = num_orig_clauses`: `synced_orig_clauses = num_orig_clauses` & apply `incremental_restore_and_add_uspi`! *)
              unfold Inv_nc.
              iDestruct 1 as (pu_s nc lb_s c_s db_s w_s
                (Hnc_eq & _ & Hllb_s & Hiblb_s & Hcwf_s & Hmv_s & Hlv_s & Hel_s & Hdb_s & Hdcc_s & Hdlc_s & Hwwf_s & _ & _ & _ & _ & Hpus_iff & Hdb_ent_s & Hsem_s))
                "(_ & Hnc & Hwe & Hre & Hcip & Hv & Hmv_l & Hm1 & Hone & Hzero & Hnnum & Hst & Hk & Hpu & Hnoc_f & Hsoc_f & Hpoo_p & Hpol_p & Hpols_p & Hief & Heecap & Hpu_p & Hpp_p & Hpt_p & Hpee_p & Haoo_a & Haol_a & Haols_a & Hau_a & Hap_a & Hat_a & Haee_a & Hkst & Hplb_p & Halb_a & Hcore & Hdb & Hwatch & Hext_new & Hcont)".
              replace nc with io0.(io_num_orig_clauses) in * by (unfold dcl in *; lia).
              change (F_delta_pre io0.(io_num_orig_clauses)) with (F_delta_of io0) in Hsem_s.
              iStep (wp_cmp_local_field inc_tu _ Blt "nc"%pstring inc_cls "num_orig_clauses"%pstring
                        nc_p this 1 1 1 io0.(io_num_orig_clauses) io0.(io_num_orig_clauses) false)
                with "Hnc Hnoc_f Hst";
                [reflexivity | reflexivity | exact Hnoc_ib | exact Hnoc_ib | solve_cmp |].
              iIntros (ft_n Hft_n) "(Hnc & Hnoc_f & Hst)". iSplitR; [done|].
              iStep wp_stmt_set_field_other_field with "Hsoc_f Hnoc_f Hst";
                [reflexivity|]; iIntros "Hsoc_f Hnoc_f Hst".
              iApply wp_block_nil.
              iApply (Kdel_int_elim nc_p io0.(io_num_orig_clauses)); [exact Logic.I | iFrame "Hnc"].
              iApply (Kdel_int_elim re_p next_num); [exact Logic.I | iFrame "Hre"].
              iApply (Kdel_int_elim we_p write_e); [exact Logic.I | iFrame "Hwe"].
              iApply Kseq_elim_normal.
              assert (Hrest_ent_all :
                forall c : SatModel.clause,
                  In c (IncrementalModel.restored_clauses tainted_fn (stk_of_ext e0)) ->
                  List.Forall (fun l => uvar_fn_of N ip0 (SatModel.lit_var l) = true) c /\
                  SatModel.entails (F_synced_of io0) c).
              { intros c Hc; unfold IncrementalModel.restored_clauses, stk_of_ext in Hc.
                apply in_map_iff in Hc as [wc [<- Hfilt]]; apply filter_In in Hfilt as [Hin_r Htw].
                apply in_rev in Hin_r; unfold ext_entries_chron in Hin_r.
                apply in_map_iff in Hin_r as [ei [<- Hei]]; apply in_map_iff in Hei as [in_i [<- Hi_s]]; apply in_seq in Hi_s.
                assert (Hei_b : 0 <= Z.of_nat in_i < next_num) by (unfold next_num in *; lia).
                destruct (Htainted_ext_ok (Z.of_nat in_i) Hei_b Htw) as [Hef_nz Hu_c].
                split; [exact Hu_c | exact (Hext_ent0 (Z.of_nat in_i) Hei_b ltac:(lia) Hef_nz)]. }
              assert (Hdelta_v_tc :
                List.Forall (List.Forall (fun l =>
                  uvar_fn_of N ip0 (SatModel.lit_var l) = true /\
                  tainted_fn (SatModel.lit_var l) = true)) (F_delta_of io0)).
              { eapply List.Forall_impl; [|exact Hdelta_v]; intros cl Hcl.
                eapply List.Forall_impl; [|exact Hcl]; intros l [Hul Htl3].
                split; [exact Hul|].
                unfold tainted_fn_list in Htl3; destruct ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) eqn:Hvb; [|discriminate]; simpl in Htl3.
                apply andb_true_iff in Hvb as [Hv1 Hv2]; apply Z.leb_le in Hv1; apply Z.leb_le in Hv2.
                pose proof (Forall_z_nth _ _ (SatModel.lit_var l) 0 Hibt3 ltac:(lia)) as H01; cbn in H01.
                assert (Ht1 : z_nth lt3 (SatModel.lit_var l) 0 = 1) by (destruct (Z.eqb_spec (z_nth lt3 (SatModel.lit_var l) 0) 0); [discriminate | lia]).
                unfold tainted_fn, tainted_fn_list; replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true by lia.
                rewrite (Hm3_tc _ (conj Hv1 Hv2) Ht1); reflexivity. }
              pose proof (IncrementalModel.incremental_restore_and_add_uspi
                            (uvar_fn_of N ip0) tainted_fn
                            (F_synced_of io0) (F_delta_of io0) (F_irred_of idt.(id_kd))
                            (stk_of_ext e0) Huspi0 Htc_closed Hrest_ent_all Hdelta_v_tc)
                as Huspi_comb.
              rewrite -HF_split -Hstk_new in Huspi_comb.
              assert (Heq_rest_chron : forall V : SatModel.valuation,
                SatModel.sat_cnf V (F_irred_of idt.(id_kd) ++ IncrementalModel.restored_clauses tainted_fn (stk_of_ext e0) ++ F_delta_of io0) <->
                SatModel.sat_cnf V ((F_irred_of idt.(id_kd) ++ chron_rest (Z.to_nat next_num)) ++ F_delta_of io0)).
              { intros V; unfold chron_rest; rewrite ext_entries_prefix_full -app_assoc.
                unfold SatModel.sat_cnf; rewrite !Forall_app.
                pose proof (restored_clauses_chron_sat_iff tainted_fn e0 V) as Hrc_iff.
                unfold SatModel.sat_cnf in Hrc_iff; tauto. }
              iApply ("Hcont" $! pu_s (N + 1) le_s lb_s c_s db_s w_s e_new
                        with "[%] Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hext_new").
              refine (conj Hcwf_s (conj Hmv_s (conj Hlv_s (conj Hdb_s (conj Hdcc_s (conj Hdlc_s
                       (conj Hwwf_s (conj Hewf_new (conj Hlee (conj Hible (conj Hllb_s (conj Hiblb_s
                       (conj Hpus_iff (conj _ _)))))))))))))).
              * intros Hput; destruct Hsem_s as [[_ Huns_comb] | [Hbad _]]; [|congruence].
                intros [V HV_fin].
                destruct (AdvancedInprocModel.uspi_forward _ _ _ _ Huspi_comb V HV_fin) as [V' [_ HV']].
                apply Huns_comb; exists V'; exact (proj1 (Heq_rest_chron V') HV').
              * intros Hpuf; destruct Hsem_s as [[Hbad _] | [_ Heq_s]]; [congruence|].
                assert (Heq_tot : InprocessingModel.equiv_cnf
                  (F_irred_of idt.(id_kd) ++ IncrementalModel.restored_clauses tainted_fn (stk_of_ext e0) ++ F_delta_of io0)
                  (level0_unit_clauses c_s ++ active_irred_clauses db_s))
                  by (intros V; exact (iff_trans (Heq_rest_chron V) (Heq_s V))).
                pose proof (AdvancedInprocModel.uspi_equiv_cnf _ _ _ _ _ Huspi_comb Heq_tot) as Huspi_s.
                refine (conj _ (conj Huspi_s (conj Haw_new (conj (Hdb_ent_s Hpuf) (conj _ _))))).
                -- intros v Hv Hpv; rewrite (Hel_s v); exact (Hnel_rv v Hv (Hprot_imp_tainted v Hv Hpv)).
                -- intros V HV_fin.
                   rewrite HF_split in HV_fin; unfold SatModel.sat_cnf in HV_fin; apply Forall_app in HV_fin as [HV_sy HV_dl].
                   apply (proj1 (Heq_tot V)); unfold SatModel.sat_cnf; apply Forall_app; split; [exact (Hent_sync0 V HV_sy)|].
                   apply Forall_app; split; [|exact HV_dl].
                   apply List.Forall_forall; intros c Hc; exact (proj2 (Hrest_ent_all c Hc) V HV_sy).
                -- intros ei Hei _ Hz_nz; destruct (Hkept_k ei Hei) as (_ & _ & _ & _ & _ & _ & Hent_ei).
                   intros V HV_fin; rewrite HF_split in HV_fin; unfold SatModel.sat_cnf in HV_fin; apply Forall_app in HV_fin as [HV_sy _].
                   exact (Hent_ei Hz_nz V HV_sy).
            + (* Step `synced_orig_clauses <= nc < num_orig_clauses` *)
              intros rem_nc'. unfold Inv_nc.
              iDestruct 1 as (pu_nc nc lb_nc c_nc db_nc w_nc
                (Hnc_eq & Hnc_bnd & Hllb_nc & Hiblb_nc & Hcwf_nc & Hmv_nc & Hlv_nc & Hel_nc & Hdb_nc & Hdcc_nc & Hdlc_nc & Hwwf_nc & Hremc_nc & Hreml_nc & Hremw_nc & Hwwc_nc & Hpunc_iff & Hdb_ent_nc & Hsem_nc))
                "(#Hmod' & Hnc & Hwe & Hre & Hcip & Hv & Hmv_l & Hm1 & Hone & Hzero & Hnnum & Hst & Hk & Hpu & Hnoc_f & Hsoc_f & Hpoo_p & Hpol_p & Hpols_p & Hief & Heecap & Hpu_p & Hpp_p & Hpt_p & Hpee_p & Haoo_a & Haol_a & Haols_a & Hau_a & Hap_a & Hat_a & Haee_a & Hkst & Hplb_p & Halb_a & Hcore & Hdb & Hwatch & Hext_new & Hcont)".
              assert (Hnc_lt : io0.(io_synced_orig_clauses) <= nc < io0.(io_num_orig_clauses)) by (unfold dcl in *; lia).
              assert (Hnc_ib : int_bound nc) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              assert (Hnc1_ib : int_bound (nc + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              iStep (wp_cmp_local_field inc_tu _ Blt "nc"%pstring inc_cls "num_orig_clauses"%pstring
                        nc_p this 1 1 1 nc io0.(io_num_orig_clauses) true)
                with "Hnc Hnoc_f Hst";
                [reflexivity | reflexivity | exact Hnc_ib | exact Hnoc_ib | solve_cmp |].
              iIntros (ft_n Hft_n) "(Hnc & Hnoc_f & Hst)". iExists true. iSplitR; [done|].
              destruct (iowf_clauses _ _ _ Horig0 nc ltac:(lia)) as [Hooff_ge [Holen_b [Hoend_le Hocl_v]]].
              set (o_off := z_nth io0.(l_orig_off) nc 0) in *.
              set (o_len := z_nth io0.(l_orig_len) nc 0) in *.
              assert (Hlk_ooff : io0.(l_orig_off) !! Z.to_nat nc = Some o_off) by (apply lookup_lt_z_nth; lia).
              assert (Hlk_olen : io0.(l_orig_len) !! Z.to_nat nc = Some o_len) by (apply lookup_lt_z_nth; lia).
              assert (Hooff_ib : int_bound o_off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              assert (Holen_ib : int_bound o_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              rewrite (sum_slice_lens_step io0.(l_orig_len) nc io0.(io_num_orig_clauses) ltac:(lia)) in Hreml_nc; fold o_len in Hreml_nc.
              assert (Hrem_sl_nn : 0 <= sum_slice_lens io0.(l_orig_len) (Z.to_nat (nc + 1)) (Z.to_nat (io0.(io_num_orig_clauses) - (nc + 1)))).
              { apply sum_slice_lens_nonneg; intros i Hi; destruct (iowf_clauses _ _ _ Horig0 i ltac:(lia)) as [_ [[Hge1 _] _]]; lia. }
              assert (Hocl_nel : List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c_nc (SatModel.lit_var l) = false) (orig_clause_at io0 nc)).
              { assert (Hin_dl : In (orig_clause_at io0 nc) (F_delta_of io0)).
                { unfold F_delta_of; apply in_map_iff; exists nc; split; [reflexivity|].
                  apply in_map_iff; exists (Z.to_nat nc); split; [lia | apply in_seq; lia]. }
                rewrite List.Forall_forall in Hdelta_v; pose proof (Hdelta_v _ Hin_dl) as Hcl_t.
                rewrite List.Forall_forall in Hocl_v; rewrite List.Forall_forall in Hcl_t;
                  apply List.Forall_forall; intros l Hl.
                destruct (Hocl_v l Hl) as [Hvl _]; destruct (Hcl_t l Hl) as [_ Htl3].
                pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hvb.
                unfold tainted_fn_list in Htl3; replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true in Htl3 by lia; simpl in Htl3.
                pose proof (Forall_z_nth _ _ (SatModel.lit_var l) 0 Hibt3 ltac:(lia)) as H01; cbn in H01.
                assert (Ht1 : z_nth lt3 (SatModel.lit_var l) 0 = 1) by (destruct (Z.eqb_spec (z_nth lt3 (SatModel.lit_var l) 0) 0); [discriminate | lia]).
                assert (Htf_l : tainted_fn (SatModel.lit_var l) = true)
                  by (unfold tainted_fn, tainted_fn_list; replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true by lia; rewrite (Hm3_tc _ Hvb Ht1); reflexivity).
                split; [exact Hvl | rewrite (Hel_nc _); exact (Hnel_rv _ Hvb Htf_l)]. }
              iStep (wp_decl_int_arr_inc inc_tu _ "o_off"%pstring inc_cls "orig_off"%pstring "nc"%pstring false)
                with "Hpoo_p Haoo_a Hnc Hst";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_ooff |].
              iIntros (ooff_p) "Hpoo_p Haoo_a Hnc Hst Hooff".
              iStep (wp_decl_int_arr_inc inc_tu _ "o_len"%pstring inc_cls "orig_len"%pstring "nc"%pstring false)
                with "Hpol_p Haol_a Hnc Hst";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_olen |].
              iIntros (olen_p) "Hpol_p Haol_a Hnc Hst Holen".
              iEval (unfold extR) in "Hext_new".
              iDestruct "Hext_new" as "(Hne_f & Hec_f & Hnel_f & Helc_f & Hpmv_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hamv_a & Haew_a & Haeo_a & Haes_a & Hael_a)".
              set (Qpost_nc :=
                (Exists (pu' : bool) (lb' : list Z) (c' : CoreData) (db' : DbData) (w' : WatchData),
                   [| CoreWF db'.(kdb_num_clauses) c' /\
                      c'.(kc_max_var) = N /\ c'.(kc_level) = 0 /\
                      (forall v : Z, elim_of_core c' v = elim_of_core c_nc v) /\
                      DbWF N (elim_of_core c') db' /\
                      WatchWF N db'.(kdb_num_clauses) w' /\
                      Z.of_nat (length lb') = N + 2 /\ List.Forall int_bound lb' /\
                      db'.(kdb_clause_cap) = db_nc.(kdb_clause_cap) /\
                      db'.(kdb_lits_cap)   = db_nc.(kdb_lits_cap) /\
                      w'.(kw_watch_cap)    = w_nc.(kw_watch_cap) /\
                      db'.(kdb_num_clauses) <= db_nc.(kdb_num_clauses) + 1 /\
                      db'.(kdb_num_lits)    <= db_nc.(kdb_num_lits) + o_len /\
                      w'.(kw_num_watches)   <= w_nc.(kw_num_watches) + 2 /\
                      (forall j : Z, 0 <= j < db'.(kdb_num_clauses) ->
                         z_nth db'.(l_cl_garb) j 1 = 0 ->
                         (j < db_nc.(kdb_num_clauses) /\ z_nth db_nc.(l_cl_garb) j 1 = 0 /\
                          z_nth db'.(l_cl_red) j 1 = z_nth db_nc.(l_cl_red) j 1 /\
                          clause_of_db db' j = clause_of_db db_nc j) \/
                         (j = db_nc.(kdb_num_clauses) /\ z_nth db'.(l_cl_red) j 1 = 0)) /\
                      (pu_nc = true -> pu' = true /\ c' = c_nc) /\
                      (pu_nc = false -> c_nc.(kc_unsat) = false ->
                         (pu' = true <-> c'.(kc_unsat) = true) /\
                         let F0 := level0_unit_clauses c_nc ++ active_irred_clauses db_nc in
                         let F' := level0_unit_clauses c' ++ active_irred_clauses db' in
                         (pu' = true /\ SatModel.unsatisfiable (F0 ++ [orig_clause_at io0 nc])) \/
                         (pu' = false /\ InprocessingModel.equiv_cnf (F0 ++ [orig_clause_at io0 nc]) F')) |] **
                   this |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring))          |-> primR k_ptr_ty 1$m (Vptr kp) **
                   this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') **
                   this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                   int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                   kp |-> structR kernel_cls 1$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                   int_arrR 1 e0.(p_elits) e0.(l_elits) **
                   kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                   int_arrR 1 h0.(p_learnt) lb' **
                   coreR kp 1 c' ** dbR kp 1 db' ** watchR kp 1 w')%I).
              iApply (wp_stmt_inc_mcall3_const_vars_void _
                        fn_inc_ingest_clause_slice m_inc_ingest_clause_slice
                        0 "o_off"%pstring "o_len"%pstring _ _
                        this ooff_p olen_p 1 1 1 o_off o_len
                        (this ,, _field (Field inc_cls (field_name.Id "k"%pstring))          |-> primR k_ptr_ty 1$m (Vptr kp) **
                         this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu_nc) **
                         this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                         int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                         kp |-> structR kernel_cls 1$m **
                         kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                         int_arrR 1 e0.(p_elits) e0.(l_elits) **
                         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                         int_arrR 1 h0.(p_learnt) lb_nc **
                         coreR kp 1 c_nc ** dbR kp 1 db_nc ** watchR kp 1 w_nc)
                        Qpost_nc
                        with "[$Hmod' $Hst $Hooff $Holen $Hk $Hpu $Hpols_p $Haols_a $Hkst $Hpel_p $Hael_a $Hplb_p $Halb_a $Hcore $Hdb $Hwatch Hnc Hwe Hre Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hnoc_f Hsoc_f Hpoo_p Hpol_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Hau_a Hap_a Hat_a Haee_a Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hamv_a Haew_a Haeo_a Haes_a Hcont]");
                [reflexivity | exact int_bound_0 | reflexivity | reflexivity |
                 exact m_inc_ingest_clause_slice_in_tu | reflexivity | eexists; reflexivity | |].
              * intros pa1 pa2 pa3 Qm.
                iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Hooff & Holen & Hk & Hpu & Hpols_p & Haols_a & Hkst & Hpel_p & Hael_a & Hplb_p & Halb_a & Hcore & Hdb & Hwatch) & HQm)".
                iApply (wp_inc_ingest_clause_slice this kp pa1 pa2 pa3 1 1 1 1 1 1 1 1 1 1 1
                          pu_nc N 0 o_off o_len io0.(p_orig_lits) e0.(p_elits) h0.(p_learnt)
                          io0.(l_orig_lits) e0.(l_elits) lb_nc c_nc db_nc w_nc Qm
                          HN_b Hmv_nc Hcwf_nc Hlv_nc Hdb_nc Hwwf_nc Hllb_nc Hiblb_nc
                          (or_introl eq_refl) Hooff_ge ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)
                          Hocl_nel (fun _ => iowf_orig_nodup _ _ _ Horig0 nc ltac:(lia))
                          ltac:(lia) ltac:(lia) ltac:(lia)
                          with "[$Hst $Hk $Hpu $Hpols_p $Haols_a $Hkst $Hpel_p $Hael_a $Hplb_p $Halb_a $Hcore $Hdb $Hwatch $Hpa1 $Hpa2 $Hpa3 Hooff Holen HQm]").
                iIntros (rp pu' lb' c' db' w' Hp_ing)
                  "Hst Hk Hpu Hpols_p Haols_a Hkst Hpel_p Hael_a Hplb_p Halb_a Hcore Hdb Hwatch Hpa1 Hpa2 Hpa2' Hrp".
                destruct Hp_ing as (Hc1 & Hc2 & Hc3 & _ & Hc5 & Hc6 & Hc7 & Hc8 & Hc9 & Hc10 & Hc11 & Hc12 & Hc13 & Hc14 & Hc15 & Hc16 & Hc17 & _ & Hc19).
                iApply ("HQm" with "Hpa1 Hpa2 Hpa2' [$Hooff $Holen Hst Hk Hpu Hpols_p Haols_a Hkst Hpel_p Hael_a Hplb_p Halb_a Hcore Hdb Hwatch] Hrp").
                unfold Qpost_nc; iExists pu', lb', c', db', w'; iFrame; iPureIntro.
                exact (conj Hc1 (conj Hc2 (conj Hc3 (conj Hc5 (conj Hc6 (conj Hc7 (conj Hc8
                         (conj Hc9 (conj Hc10 (conj Hc11 (conj Hc12 (conj Hc13 (conj Hc14
                         (conj Hc15 (conj Hc16 (conj Hc17 Hc19)))))))))))))))).
              * unfold Qpost_nc.
                iIntros "Hooff Holen (%pu' & %lb' & %c' & %db' & %w' & (%Hcwf' & %Hmv' & %Hlv' & %Hel' & %Hdb' & %Hwwf' & %Hllb' & %Hiblb' & %Hdcc' & %Hdlc' & %Hwwc' & %Hdnc' & %Hdnl' & %Hwnw' & %Hsurv' & %Hput_t & %Hpuf_f) & Hst & Hk & Hpu & Hpols_p & Haols_a & Hkst & Hpel_p & Hael_a & Hplb_p & Halb_a & Hcore & Hdb & Hwatch)".
                iStep (wp_stmt_op_local_const inc_tu _ "nc"%pstring Badd _ _ nc_p nc 1 (nc + 1)) with "Hnc";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hnc_ib | exact int_bound_1 | exact Hnc1_ib | reflexivity |].
                iIntros "Hnc". iApply wp_block_nil.
                iApply (Kdel_int_elim olen_p o_len); [exact Logic.I | iFrame "Holen"].
                iApply (Kdel_int_elim ooff_p o_off); [exact Logic.I | iFrame "Hooff"].
                iApply Kloop_elim_normal. iNext.
                assert (Hfd_eq : F_delta_pre (nc + 1) = F_delta_pre nc ++ [orig_clause_at io0 nc]).
                { unfold F_delta_pre; replace (Z.to_nat (nc + 1 - io0.(io_synced_orig_clauses))) with
                    (Z.to_nat (nc - io0.(io_synced_orig_clauses)) + 1)%nat by lia.
                  rewrite seq_app !map_app /=; replace (Z.of_nat (Z.to_nat io0.(io_synced_orig_clauses) + Z.to_nat (nc - io0.(io_synced_orig_clauses)))) with nc by lia; reflexivity. }
                unfold Inv_nc. iExists pu', (nc + 1), lb', c', db', w'.
                iAssert (extR kp 1 e_new)
                  with "[Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hpel_p Hamv_a Haew_a Haeo_a Haes_a Hael_a]"
                  as "Hext_new"; [unfold extR; simpl; iFrame|].
                iFrame "Hmod' Hnc Hwe Hre Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hext_new Hcont".
                iPureIntro.
                rewrite Hfd_eq.
                refine (conj ltac:(unfold dcl in *; lia) (conj ltac:(lia) (conj Hllb' (conj Hiblb'
                         (conj Hcwf' (conj Hmv' (conj Hlv' (conj (fun u => eq_trans (Hel' u) (Hel_nc u))
                         (conj Hdb' (conj (eq_trans Hdcc' Hdcc_nc) (conj (eq_trans Hdlc' Hdlc_nc)
                         (conj Hwwf' (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                         (conj (eq_trans Hwwc' Hwwc_nc) _)))))))))))))))).
                destruct pu_nc.
                -- destruct (Hput_t eq_refl) as [-> ->].
                   destruct Hsem_nc as [[_ Huns0] | [Hbad _]]; [|discriminate].
                   refine (conj Hpunc_iff (conj (fun H => False_ind _ (Bool.diff_true_false H)) (or_introl (conj eq_refl _)))).
                   intros [V HV]; apply Huns0; exists V.
                   rewrite app_assoc in HV; unfold SatModel.sat_cnf in HV; apply Forall_app in HV; exact (proj1 HV).
                -- assert (Hcu_f : c_nc.(kc_unsat) = false)
                     by (destruct (c_nc.(kc_unsat)) eqn:Hcu; [pose proof (proj2 Hpunc_iff eq_refl); discriminate | reflexivity]).
                   destruct Hsem_nc as [[Hbad _] | [_ Heq0]]; [discriminate|].
                   destruct (Hpuf_f eq_refl Hcu_f) as [Hpu'_iff [[-> Huns'] | [-> Heq']]].
                   ++ refine (conj Hpu'_iff (conj (fun H => False_ind _ (Bool.diff_true_false H)) (or_introl (conj eq_refl _)))).
                      intros [V HV]; apply Huns'; exists V.
                      rewrite app_assoc in HV; unfold SatModel.sat_cnf in HV |- *; apply Forall_app in HV as [HV0 HVc]; apply Forall_app; split; [exact (proj1 (Heq0 V) HV0) | exact HVc].
                   ++ refine (conj Hpu'_iff (conj (fun _ => ingest_step_entails_preserved N c_nc c' db_nc db' (orig_clause_at io0 nc) Hdb' (Hdb_ent_nc eq_refl) Hsurv' Heq')
                                    (or_intror (conj eq_refl _)))).
                      intros V; rewrite app_assoc; split; intros HV.
                      ** apply (proj1 (Heq' V)); unfold SatModel.sat_cnf in HV |- *; apply Forall_app in HV as [HV0 HVc]; apply Forall_app; split; [exact (proj1 (Heq0 V) HV0) | exact HVc].
                      ** pose proof (proj2 (Heq' V) HV) as HV1; unfold SatModel.sat_cnf in HV1 |- *; apply Forall_app in HV1 as [HV0 HVc]; apply Forall_app; split; [exact (proj2 (Heq0 V) HV0) | exact HVc].
            + unfold Inv_nc. iExists pu_re, io0.(io_synced_orig_clauses), lb_re, c_re, db_re, w_re.
              iFrame "Hmod"; iFrame. iPureIntro.
              unfold F_delta_pre; replace (io0.(io_synced_orig_clauses) - io0.(io_synced_orig_clauses)) with 0 by lia; simpl; rewrite app_nil_r.
              exact (conj ltac:(unfold dcl in *; lia) (conj ltac:(lia) (conj Hllb_re (conj Hiblb_re
                       (conj Hcwf_re (conj Hmv_re (conj Hlv_re (conj Hel_re (conj Hdb_re
                       (conj Hdcc_re (conj Hdlc_re (conj Hwwf_re (conj Hremc_re (conj Hreml_re
                       (conj Hremw_re (conj Hwwc_re (conj Hpure_iff (conj Hdb_ent_re Hsem_re)))))))))))))))))).
          - (* ============================================================== *)
            (* ELSE BRANCH (`can_inplace == false`): Clean Arena Reload!      *)
            (* ============================================================== *)
            iIntros (Hcip_f) "Hcip".
            (* 13d. Pop trail to 0 (`while (cur_tsz > 0)`) *)
            pose proof (cwf_tsz_bnd _ _ Hcwf0) as Htsz0_b; change (c0.(kc_max_var)) with N in Htsz0_b.
            iEval (unfold coreR) in "Hcore".
            iDestruct "Hcore" as "(Hcm & Hcu & Hcl & Hcts & Hcp & Hcev & Hcpv & Hcpl & Hcpt & Hcpr & Hcpp & Hcpe & Hcptr & Hcpc & Hcav & Hcal & Hcat & Hcar & Hcap & Hcae & Hcatr & Hcac)".
            iStep wp_decl_k_field_int with "Hk Hst Hkst Hcts"; [reflexivity|];
              iIntros (tsz_p) "Hk Hst Hkst Hcts Htsz".
            match goal with |- context [wp_block inc_tu ?r_pp (_ :: ?s_pp) ?k_pp] =>
              set (rho_pp := r_pp); set (ss_pp := s_pp); set (K_pp := k_pp)
            end.
            set (Cont_pp_ty :=
              (Forall c_pop : CoreData,
                 [| PartialPopInv db0.(kdb_num_clauses) 0 c0 c_pop /\
                    c_pop.(kc_trail_sz) = 0 |] -*
                 tsz_p |-> primR Tint 1$m (Vint 0) -*
                 this  |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                 kp    |-> structR kernel_cls 1$m -*
                 kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring))   |-> primR Tint 1$m (Vint 0) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vals)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vreason)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr c0.(p_trail)) -*
                 int_arrR 1 c0.(p_vals)    c_pop.(l_vals) -*
                 int_arrR 1 c0.(p_vreason) c_pop.(l_vreason) -*
                 int_arrR 1 c0.(p_trail)   c0.(l_trail) -*
                 wp_block inc_tu rho_pp ss_pp K_pp)%I).
            iAssert Cont_pp_ty
              with "[- Htsz Hst Hk Hkst Hcts Hcpv Hcpr Hcptr Hcav Hcar Hcatr]"
              as "Hcont_pp"; last first.
            { set (Inv_pp := fun (rem_pp : nat) =>
                (Exists (c_p : CoreData),
                   [| PartialPopInv db0.(kdb_num_clauses) 0 c0 c_p /\
                      c_p.(kc_trail_sz) = Z.of_nat rem_pp |] **
                   denoteModule inc_tu **
                   tsz_p |-> primR Tint 1$m (Vint (Z.of_nat rem_pp)) **
                   this  |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                   kp    |-> structR kernel_cls 1$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring))   |-> primR Tint 1$m (Vint (Z.of_nat rem_pp)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vals)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vreason)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr c0.(p_trail)) **
                   int_arrR 1 c0.(p_vals)    c_p.(l_vals) **
                   int_arrR 1 c0.(p_vreason) c_p.(l_vreason) **
                   int_arrR 1 c0.(p_trail)   c0.(l_trail) **
                   Cont_pp_ty)%I).
              iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_pp (Z.to_nat c0.(kc_trail_sz))
                        with "[Htsz Hst Hk Hkst Hcts Hcpv Hcpr Hcptr Hcav Hcar Hcatr Hcont_pp]").
              - unfold Inv_pp.
                iDestruct 1 as (c_pop [Hppi Htsz_eq])
                  "(_ & Htsz & Hst & Hk & Hkst & Hcts & Hcpv & Hcpr & Hcptr & Hcav & Hcar & Hcatr & Hcont)".
                iStep (wp_cmp_local_const inc_tu _ Bgt "cur_tsz"%pstring tsz_p 1 0 0 false)
                  with "Htsz"; [reflexivity | exact int_bound_0 | exact int_bound_0 | solve_cmp |].
                iIntros (ft_p Hft_p) "Htsz". iSplitR; [done|].
                iApply ("Hcont" $! c_pop with "[%] Htsz Hst Hk Hkst Hcts Hcpv Hcpr Hcptr Hcav Hcar Hcatr");
                  exact (conj Hppi Htsz_eq).
              - intros rem_pp'. unfold Inv_pp.
                iDestruct 1 as (c_p [Hppi Htsz_eq])
                  "(#Hmod' & Htsz & Hst & Hk & Hkst & Hcts & Hcpv & Hcpr & Hcptr & Hcav & Hcar & Hcatr & Hcont)".
                pose proof (ppi_tsz _ _ _ _ Hppi) as Htsz_b.
                assert (Hgt0 : 0 < c_p.(kc_trail_sz)) by lia.
                pose proof (partial_pop_step db0.(kdb_num_clauses) 0 c0 c_p Hcwf0 ltac:(lia) Hppi Hgt0) as Hppi';
                  cbv zeta in Hppi'.
                set (cur_sz := Z.of_nat (S rem_pp')).
                set (last_idx := Z.of_nat rem_pp').
                assert (Hcsz_ib : int_bound cur_sz) by (unfold cur_sz, int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hlidx_ib : int_bound last_idx) by (unfold last_idx, int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_cmp_local_const inc_tu _ Bgt "cur_tsz"%pstring tsz_p 1 cur_sz 0 true)
                  with "Htsz"; [reflexivity | exact Hcsz_ib | exact int_bound_0 | unfold cur_sz; solve_cmp |].
                iIntros (ft_p Hft_p) "Htsz". iExists true. iSplitR; [done|].
                destruct (cwf_trail_entries _ _ Hcwf0 last_idx ltac:(unfold last_idx; lia)) as [tlit [Hlk_tl [Hvtl _]]].
                destruct (ppi_arrs _ _ _ _ Hppi) as (_ & _ & _ & _ & Htr_p & _).
                assert (Htlit_eq : z_nth c_p.(l_trail) (c_p.(kc_trail_sz) - 1) 0 = tlit).
                { rewrite Htr_p; replace (c_p.(kc_trail_sz) - 1) with last_idx by (unfold last_idx; lia).
                  apply z_nth_lookup; [unfold last_idx; lia | exact Hlk_tl]. }
                iStep (wp_decl_int_op_var_const inc_tu _ "last_idx"%pstring "cur_tsz"%pstring Bsub _ _
                          tsz_p 1 cur_sz 1 last_idx) with "Htsz";
                  [discriminate | reflexivity | exact Hcsz_ib | exact int_bound_1 | exact Hlidx_ib | unfold cur_sz, last_idx; lia |].
                iIntros (lidx_p) "Htsz Hlidx".
                iStep (wp_decl_k_arr_var _ "tlit"%pstring "trail_buf"%pstring "last_idx"%pstring)
                  with "Hk Hst Hkst Hcptr Hcatr Hlidx";
                  [discriminate | reflexivity | reflexivity | unfold last_idx; lia | exact Hlk_tl |].
                iIntros (tlit_p) "Hk Hst Hkst Hcptr Hcatr Hlidx Htlit".
                iApply (wp_stmt_k_unassign_lit_var _ "tlit"%pstring _ _
                          this kp tlit_p c0.(p_vals) c0.(p_vreason) 1 1 1 1 1 1 N tlit c_p.(l_vals) c_p.(l_vreason)
                          with "[$Hmod' $Hk $Hst $Hkst $Hcpv $Hcpr $Hcav $Hcar $Htlit Htsz Hlidx Hcts Hcptr Hcatr Hcont]");
                  [reflexivity | reflexivity | exact HN_b | exact (ppi_len_v _ _ _ _ Hppi) | exact (ppi_len_r _ _ _ _ Hppi) | exact Hvtl |].
                iIntros "Hk Hst Hkst Hcpv Hcpr Hcav Hcar Htlit".
                iStep (wp_stmt_set_k_field_int_var _ "trail_sz"%pstring "last_idx"%pstring)
                  with "Hk Hst Hkst Hcts Hlidx";
                  [reflexivity | reflexivity |]; iIntros "Hk Hst Hkst Hcts Hlidx".
                iStep (wp_stmt_set_local_var inc_tu _ "cur_tsz"%pstring "last_idx"%pstring _ _ tsz_p lidx_p 1 cur_sz last_idx)
                  with "Htsz Hlidx";
                  [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |]; iIntros "Htsz Hlidx".
                iApply wp_block_nil.
                iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
                iApply (Kdel_int_elim lidx_p last_idx); [exact Logic.I | iFrame "Hlidx"].
                iApply Kloop_elim_normal. iNext.
                rewrite Htlit_eq in Hppi'.
                unfold Inv_pp. iExists (core_unassign_step c_p (c_p.(kc_trail_sz) - 1) tlit).
                simpl; iFrame "Hmod'"; iFrame. iPureIntro.
                exact (conj Hppi' ltac:(lia)).
              - unfold Inv_pp. iExists c0.
                replace (Z.of_nat (Z.to_nat c0.(kc_trail_sz))) with c0.(kc_trail_sz) by lia.
                iFrame "Hmod"; iFrame. iPureIntro.
                exact (conj (partial_pop_init _ 0 c0 Hcwf0 ltac:(lia)) ltac:(lia)). }
            iIntros (c_pop [Hppi_pop Htsz_pop0])
              "Htsz Hst Hk Hkst Hcts Hcpv Hcpr Hcptr Hcav Hcar Hcatr".
            unfold rho_pp, ss_pp, K_pp; clear Cont_pp_ty rho_pp ss_pp K_pp.
            (* 13e. Reset scalar counters (`34412-34451`) *)
            iEval (unfold dbR) in "Hdb".
            iDestruct "Hdb" as "(Hkncl & Hkccap & Hknl & Hklcap & Hdb_r)".
            iEval (unfold watchR) in "Hwatch".
            iDestruct "Hwatch" as "(Hknw & Hkwcap & Hpwh_p & Hw_r)".
            iDestruct "Hw_r" as "(Hpwb_p & Hpwc_p & Hpwn_p & Hawh_a & Hawb_a & Hawc_a & Hawn_a)".
            iStep (wp_stmt_set_k_field_int_const _ "propagated"%pstring)      with "Hk Hst Hkst Hcp";    [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hcp".
            iStep (wp_stmt_set_k_field_int_const _ "level"%pstring)           with "Hk Hst Hkst Hcl";    [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hcl".
            iStep (wp_stmt_set_k_field_int_const _ "num_clauses"%pstring)     with "Hk Hst Hkst Hkncl";  [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hkncl".
            iStep (wp_stmt_set_k_field_int_const _ "num_lits"%pstring)        with "Hk Hst Hkst Hknl";   [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hknl".
            iStep (wp_stmt_set_k_field_int_const _ "num_watches"%pstring)     with "Hk Hst Hkst Hknw";   [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hknw".
            iStep (wp_stmt_set_k_field_int_const _ "num_ext"%pstring)         with "Hk Hst Hkst Hne_f";  [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hne_f".
            iStep (wp_stmt_set_k_field_int_const _ "num_ext_lits"%pstring)    with "Hk Hst Hkst Hnel_f"; [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hnel_f".
            iStep (wp_stmt_set_k_field_int_const _ "eliminated_vars"%pstring) with "Hk Hst Hkst Hcev";   [reflexivity | exact int_bound_0 |]; iIntros "Hk Hst Hkst Hcev".
            (* 13f. Reset `watch_head[0 .. 2*mv + 1] = -1` *)
            assert (H2N_ib  : int_bound (2 * N))     by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (H2N2_ib : int_bound (2 * N + 2)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            pose proof (wwf_len_head _ _ _ Hwwf0) as Hlwh0.
            pose proof (wwf_ib_head  _ _ _ Hwwf0) as Hibwh0.
            iStep (wp_decl_int_op_const_var_inc _ "two_mv"%pstring "mv"%pstring Bmul _ _
                      mv_p 1 2 N (2 * N)) with "Hmv_l";
              [discriminate | reflexivity | exact int_bound_2 | exact HN_ib | exact H2N_ib | reflexivity |];
              iIntros (tmv_p) "Hmv_l Htmv".
            iStep (wp_decl_int_op_var_const inc_tu _ "lim_s"%pstring "two_mv"%pstring Badd _ _
                      tmv_p 1 (2 * N) 2 (2 * N + 2)) with "Htmv";
              [discriminate | reflexivity | exact H2N_ib | exact int_bound_2 | exact H2N2_ib | reflexivity |];
              iIntros (lims_p) "Htmv Hlims".
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (s_p) "Hs".
            match goal with |- context [wp_block inc_tu ?r_wh (_ :: ?s_wh) ?k_wh] =>
              set (rho_wh := r_wh); set (ss_wh := s_wh); set (K_wh := k_wh)
            end.
            set (Cont_wh_ty :=
              (Forall wh_zero : list Z,
                 [| Z.of_nat (length wh_zero) = 2 * N + 2 /\
                    List.Forall int_bound wh_zero /\
                    (forall s : Z, 0 <= s < 2 * N -> z_nth wh_zero s (-1) = -1) |] -*
                 s_p    |-> primR Tint 1$m (Vint (2 * N + 2)) -*
                 lims_p |-> primR Tint 1$m (Vint (2 * N + 2)) -*
                 m1_p   |-> primR Tint 1$m (Vint (-1)) -*
                 this   |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                 kp     |-> structR kernel_cls 1$m -*
                 kp ,, _field (Field kernel_cls (field_name.Id "watch_head"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr w0.(p_whead)) -*
                 int_arrR 1 w0.(p_whead) wh_zero -*
                 wp_block inc_tu rho_wh ss_wh K_wh)%I).
            iAssert Cont_wh_ty with "[- Hs Hlims Hm1 Hst Hk Hkst Hpwh_p Hawh_a]" as "Hcont_wh"; last first.
            { set (Inv_wh := fun (rem_s : nat) =>
                (Exists (s : Z) (wh_c : list Z),
                   [| s = 2 * N + 2 - Z.of_nat rem_s /\
                      0 <= s <= 2 * N + 2 /\
                      Z.of_nat (length wh_c) = 2 * N + 2 /\
                      List.Forall int_bound wh_c /\
                      (forall idx : Z, 0 <= idx < s -> z_nth wh_c idx (-1) = -1) |] **
                   s_p    |-> primR Tint 1$m (Vint s) **
                   lims_p |-> primR Tint 1$m (Vint (2 * N + 2)) **
                   m1_p   |-> primR Tint 1$m (Vint (-1)) **
                   this   |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
                   kp     |-> structR kernel_cls 1$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "watch_head"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr w0.(p_whead)) **
                   int_arrR 1 w0.(p_whead) wh_c **
                   Cont_wh_ty)%I).
              iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_wh (Z.to_nat (2 * N + 2))
                        with "[Hs Hlims Hm1 Hst Hk Hkst Hpwh_p Hawh_a Hcont_wh]").
              - unfold Inv_wh.
                iDestruct 1 as (s wh_zero (Hs_eq & _ & Hlwh_z & Hibwh_z & Hwh_m1))
                  "(Hs & Hlims & Hm1 & Hst & Hk & Hkst & Hpwh_p & Hawh_a & Hcont)".
                replace s with (2 * N + 2) in * by lia.
                iStep (wp_cmp_locals inc_tu _ Blt "s"%pstring "lim_s"%pstring s_p lims_p 1 1 (2 * N + 2) (2 * N + 2) false)
                  with "Hs Hlims";
                  [reflexivity | reflexivity | exact H2N2_ib | exact H2N2_ib | solve_cmp |].
                iIntros (ft_s Hft_s) "[Hs Hlims]". iSplitR; [done|].
                iApply ("Hcont" $! wh_zero with "[%] Hs Hlims Hm1 Hst Hk Hkst Hpwh_p Hawh_a");
                  exact (conj Hlwh_z (conj Hibwh_z (fun idx Hidx => Hwh_m1 idx ltac:(lia)))).
              - intros rem_s'. unfold Inv_wh.
                iDestruct 1 as (s wh_c (Hs_eq & Hs_bnd & Hlwh_c & Hibwh_c & Hwh_c))
                  "(Hs & Hlims & Hm1 & Hst & Hk & Hkst & Hpwh_p & Hawh_a & Hcont)".
                assert (Hs_lt : 0 <= s < 2 * N + 2) by lia.
                assert (Hs_ib : int_bound s) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hs1_ib : int_bound (s + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hlk_whs : wh_c !! Z.to_nat s = Some (z_nth wh_c s (-1))) by (apply lookup_lt_z_nth; lia).
                iStep (wp_cmp_locals inc_tu _ Blt "s"%pstring "lim_s"%pstring s_p lims_p 1 1 s (2 * N + 2) true)
                  with "Hs Hlims";
                  [reflexivity | reflexivity | exact Hs_ib | exact H2N2_ib | solve_cmp |].
                iIntros (ft_s Hft_s) "[Hs Hlims]". iExists true. iSplitR; [done|].
                iStep (wp_stmt_set_k_arr_vars_inc _ "watch_head"%pstring "s"%pstring "neg_one"%pstring)
                  with "Hk Hst Hkst Hpwh_p Hawh_a Hs Hm1";
                  [reflexivity | reflexivity | reflexivity | lia | exact Hlk_whs |];
                  iIntros "Hk Hst Hkst Hpwh_p Hawh_a Hs Hm1".
                iStep (wp_stmt_op_local_const inc_tu _ "s"%pstring Badd _ _ s_p s 1 (s + 1)) with "Hs";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hs_ib | exact int_bound_1 | exact Hs1_ib | reflexivity |].
                iIntros "Hs". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                unfold Inv_wh. iExists (s + 1), (<[Z.to_nat s := -1]> wh_c). iFrame. iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ _)))).
                + rewrite length_insert; exact Hlwh_c.
                + apply Forall_insert_Z; [exact Hibwh_c | exact int_bound_m1].
                + intros idx Hidx; destruct (Z.eq_dec idx s) as [-> | Hne];
                    [rewrite z_nth_insert_eq; [reflexivity | lia] |
                     rewrite z_nth_insert_ne; [exact (Hwh_c idx ltac:(lia)) | lia..]].
              - unfold Inv_wh. iExists 0, w0.(l_whead). iFrame. iPureIntro.
                exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlwh0 (conj Hibwh0 (fun idx Hidx => ltac:(lia)))))). }
            iIntros (wh_zero [Hlwh_z [Hibwh_z Hwh_m1]])
              "Hs Hlims Hm1 Hst Hk Hkst Hpwh_p Hawh_a".
            unfold rho_wh, ss_wh, K_wh; clear Cont_wh_ty rho_wh ss_wh K_wh.
            (* 13g. Reset `var_elim_buf`, `var_level`, `var_reason` (`v = 1 .. mv`) *)
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (ecnt_p) "Hecnt".
            iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring _ _ v_p (N + 1) 1) with "Hv";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
            pose proof (cwf_len_velim _ _ Hcwf0)   as Hlve0;     change (c0.(kc_max_var)) with N in Hlve0.
            pose proof (cwf_ib_velim _ _ Hcwf0)    as Hibve0.
            pose proof (cwf_len_vlevel _ _ Hcwf0)  as Hlvl_len0; change (c0.(kc_max_var)) with N in Hlvl_len0.
            assert (Hiblvl0 : List.Forall (fun d => 0 <= d /\ d <= N) c0.(l_vlevel))
              by exact (cwf_ib_vlevel _ _ Hcwf0).
            pose proof (ppi_len_r _ _ _ _ Hppi_pop) as Hlvr_pop; change (c0.(kc_max_var)) with N in Hlvr_pop.
            pose proof (ppi_r0 _ _ _ _ Hppi_pop)    as Hvr0_pop.
            match goal with |- context [wp_block inc_tu ?r_ve (_ :: ?s_ve) ?k_ve] =>
              set (rho_ve := r_ve); set (ss_ve := s_ve); set (K_ve := k_ve)
            end.
            set (Cont_ve_ty :=
              (Forall (elim_cnt : Z) (velim_fr vlvl_fr vreas_fr : list Z),
                 [| 0 <= elim_cnt <= N /\
                    Z.of_nat (length velim_fr) = N + 1 /\
                    List.Forall (fun x => x = 0 \/ x = 1) velim_fr /\
                    Z.of_nat (length vlvl_fr) = N + 1 /\
                    List.Forall (fun d => 0 <= d /\ d <= N) vlvl_fr /\
                    Z.of_nat (length vreas_fr) = N + 1 /\
                    z_nth vreas_fr 0 (-1) = -1 /\
                    (forall u : Z, 1 <= u <= N -> z_nth vreas_fr u (-1) = -1) /\
                    elim_cnt = Z.of_nat (count_nz_upto velim_fr (Z.to_nat N)) /\
                    (forall u : Z, 1 <= u <= N ->
                       (uvar_fn_of N ip0 u = true \/ prot_fn u = true) ->
                       z_nth velim_fr u 0 = 0) |] -*
                 v_p    |-> primR Tint 1$m (Vint (N + 1)) -*
                 mv_p   |-> primR Tint 1$m (Vint N) -*
                 ecnt_p |-> primR Tint 1$m (Vint elim_cnt) -*
                 m1_p   |-> primR Tint 1$m (Vint (-1)) -*
                 one_p  |-> primR Tint 1$m (Vint 1) -*
                 zero_p |-> primR Tint 1$m (Vint 0) -*
                 this   |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring))            |-> primR k_ptr_ty 1$m (Vptr kp) -*
                 this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) -*
                 this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) -*
                 int_arrR 1 ip0.(p_uvar) ip0.(l_uvar) -*
                 int_arrR 1 ip0.(p_prot) lp_c -*
                 kp     |-> structR kernel_cls 1$m -*
                 kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vlevel)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vreason)) -*
                 kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c0.(p_velim)) -*
                 int_arrR 1 c0.(p_vlevel)  vlvl_fr -*
                 int_arrR 1 c0.(p_vreason) vreas_fr -*
                 int_arrR 1 c0.(p_velim)   velim_fr -*
                 wp_block inc_tu rho_ve ss_ve K_ve)%I).
            iAssert Cont_ve_ty
              with "[- Hv Hmv_l Hecnt Hm1 Hone Hzero Hst Hk Hpu_p Hpp_p Hau_a Hap_a Hkst Hcpl Hcpr Hcpe Hcal Hcar Hcae]"
              as "Hcont_ve"; last first.
            { set (Inv_ve := fun (rem_ve : nat) =>
                (Exists (v ecnt : Z) (ve_c vl_c vr_c : list Z),
                   [| v = N + 1 - Z.of_nat rem_ve /\
                      1 <= v <= N + 1 /\
                      Z.of_nat (length ve_c) = N + 1 /\
                      List.Forall (fun x => x = 0 \/ x = 1) ve_c /\
                      Z.of_nat (length vl_c) = N + 1 /\
                      List.Forall (fun d => 0 <= d /\ d <= N) vl_c /\
                      Z.of_nat (length vr_c) = N + 1 /\
                      z_nth vr_c 0 (-1) = -1 /\
                      (forall u : Z, 1 <= u < v -> z_nth vr_c u (-1) = -1) /\
                      ecnt = Z.of_nat (count_nz_upto ve_c (Z.to_nat (v - 1))) /\
                      (forall u : Z, 1 <= u < v ->
                         (uvar_fn_of N ip0 u = true \/ prot_fn u = true) ->
                         z_nth ve_c u 0 = 0) |] **
                   v_p    |-> primR Tint 1$m (Vint v) **
                   mv_p   |-> primR Tint 1$m (Vint N) **
                   ecnt_p |-> primR Tint 1$m (Vint ecnt) **
                   m1_p   |-> primR Tint 1$m (Vint (-1)) **
                   one_p  |-> primR Tint 1$m (Vint 1) **
                   zero_p |-> primR Tint 1$m (Vint 0) **
                   this   |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring))            |-> primR k_ptr_ty 1$m (Vptr kp) **
                   this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
                   this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
                   int_arrR 1 ip0.(p_uvar) ip0.(l_uvar) **
                   int_arrR 1 ip0.(p_prot) lp_c **
                   kp     |-> structR kernel_cls 1$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vlevel)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr c0.(p_vreason)) **
                   kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c0.(p_velim)) **
                   int_arrR 1 c0.(p_vlevel)  vl_c **
                   int_arrR 1 c0.(p_vreason) vr_c **
                   int_arrR 1 c0.(p_velim)   ve_c **
                   Cont_ve_ty)%I).
              iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ve (Z.to_nat N)
                        with "[Hv Hmv_l Hecnt Hm1 Hone Hzero Hst Hk Hpu_p Hpp_p Hau_a Hap_a Hkst Hcpl Hcpr Hcpe Hcal Hcar Hcae Hcont_ve]").
              - unfold Inv_ve.
                iDestruct 1 as (v ecnt ve_c vl_c vr_c (Hv_eq & _ & Hlve & Hibve & Hlvl & Hiblvl & Hlvr & Hvr0 & Hvr_u & Hec_eq & Hve_u))
                  "(Hv & Hmv_l & Hecnt & Hm1 & Hone & Hzero & Hst & Hk & Hpu_p & Hpp_p & Hau_a & Hap_a & Hkst & Hcpl & Hcpr & Hcpe & Hcal & Hcar & Hcae & Hcont)".
                replace v with (N + 1) in * by lia.
                replace (N + 1 - 1) with N in Hec_eq by lia.
                pose proof (count_nz_upto_le ve_c (Z.to_nat N)).
                iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
                  with "Hv Hmv_l";
                  [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                iIntros (ft_v Hft_v) "[Hv Hmv_l]". iSplitR; [done|].
                iApply ("Hcont" $! ecnt ve_c vl_c vr_c
                          with "[%] Hv Hmv_l Hecnt Hm1 Hone Hzero Hst Hk Hpu_p Hpp_p Hau_a Hap_a Hkst Hcpl Hcpr Hcpe Hcal Hcar Hcae");
                  exact (conj ltac:(lia) (conj Hlve (conj Hibve (conj Hlvl (conj Hiblvl
                           (conj Hlvr (conj Hvr0 (conj (fun u Hu => Hvr_u u ltac:(lia))
                           (conj Hec_eq (fun u Hu => Hve_u u ltac:(lia))))))))))).
              - intros rem_ve'. unfold Inv_ve.
                iDestruct 1 as (v ecnt ve_c vl_c vr_c (Hv_eq & Hv_bnd & Hlve & Hibve & Hlvl & Hiblvl & Hlvr & Hvr0 & Hvr_u & Hec_eq & Hve_u))
                  "(Hv & Hmv_l & Hecnt & Hm1 & Hone & Hzero & Hst & Hk & Hpu_p & Hpp_p & Hau_a & Hap_a & Hkst & Hcpl & Hcpr & Hcpe & Hcal & Hcar & Hcae & Hcont)".
                assert (Hv_le : 1 <= v <= N) by lia.
                assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                pose proof (count_nz_upto_le ve_c (Z.to_nat (v - 1))) as Hec_le.
                assert (Hec_ib : int_bound ecnt) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hec1_ib : int_bound (ecnt + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
                  with "Hv Hmv_l";
                  [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                iIntros (ft_v Hft_v) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
                set (uv := z_nth ip0.(l_uvar) v 0).
                set (pv := z_nth lp_c v 0).
                assert (Hlk_uv : ip0.(l_uvar) !! Z.to_nat v = Some uv) by (apply lookup_lt_z_nth; lia).
                assert (Hlk_pv : lp_c !! Z.to_nat v = Some pv) by (apply lookup_lt_z_nth; lia).
                assert (Huv_01 : uv = 0 \/ uv = 1) by (unfold uv; eapply Forall_z_nth; [exact (ipwf_ib_uvar _ _ Hprot0) | lia]).
                assert (Hpv_01 : pv = 0 \/ pv = 1) by (unfold pv; eapply Forall_z_nth; [exact Hibpc | lia]).
                assert (Huv_ib : int_bound uv) by (unfold int_bound; destruct Huv_01; lia).
                assert (Hpv_ib : int_bound pv) by (unfold int_bound; destruct Hpv_01; lia).
                assert (Hlk_vev : ve_c !! Z.to_nat v = Some (z_nth ve_c v 0)) by (apply lookup_lt_z_nth; lia).
                assert (Hlk_vlv : vl_c !! Z.to_nat v = Some (z_nth vl_c v 0)) by (apply lookup_lt_z_nth; lia).
                assert (Hlk_vrv : vr_c !! Z.to_nat v = Some (z_nth vr_c v (-1))) by (apply lookup_lt_z_nth; lia).
                iStep (wp_decl_int_arr_inc inc_tu _ "uv"%pstring inc_cls "user_var_buf"%pstring "v"%pstring false)
                  with "Hpu_p Hau_a Hv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_uv |].
                iIntros (uv_p) "Hpu_p Hau_a Hv Hst Huv".
                iStep (wp_decl_int_arr_inc inc_tu _ "pv"%pstring inc_cls "prot_buf"%pstring "v"%pstring false)
                  with "Hpp_p Hap_a Hv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_pv |].
                iIntros (pv_p) "Hpp_p Hap_a Hv Hst Hpv".
                set (el_bit := if (bool_decide (uv <> 0) || bool_decide (pv <> 0))%bool then 0 else 1).
                set (ecnt_next := ecnt + el_bit).
                match goal with |- context [wp_block inc_tu ?r_eb (_ :: ?s_eb) ?k_eb] =>
                  set (rho_eb := r_eb); set (ss_eb := s_eb); set (K_eb := k_eb)
                end.
                iAssert (uv_p   |-> primR Tint 1$m (Vint uv) -*
                         pv_p   |-> primR Tint 1$m (Vint pv) -*
                         v_p    |-> primR Tint 1$m (Vint v) -*
                         ecnt_p |-> primR Tint 1$m (Vint ecnt_next) -*
                         one_p  |-> primR Tint 1$m (Vint 1) -*
                         zero_p |-> primR Tint 1$m (Vint 0) -*
                         this   |-> structR inc_cls 1$m -*
                         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
                         kp     |-> structR kernel_cls 1$m -*
                         kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c0.(p_velim)) -*
                         int_arrR 1 c0.(p_velim) (<[Z.to_nat v := el_bit]> ve_c) -*
                         wp_block inc_tu rho_eb ss_eb K_eb)%I
                  with "[- Huv Hpv Hv Hecnt Hone Hzero Hst Hk Hkst Hcpe Hcae]" as "Hjoin_eb"; last first.
                { iStep (wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (uv <> 0))
                            (uv_p |-> primR Tint 1$m (Vint uv)))
                    with "Huv";
                    [intros ?; apply wp_cmp_local_const; [reflexivity | exact Huv_ib | exact int_bound_0 | solve_cmp] |].
                  iSplit; iIntros (Huv_b) "Huv".
                  - subst el_bit ecnt_next; rewrite Huv_b /=; replace (ecnt + 0) with ecnt by lia.
                    iStep (wp_stmt_set_k_arr_vars_inc _ "var_elim_buf"%pstring "v"%pstring "zero"%pstring)
                      with "Hk Hst Hkst Hcpe Hcae Hv Hzero";
                      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vev |];
                      iIntros "Hk Hst Hkst Hcpe Hcae Hv Hzero".
                    iApply wp_block_nil. iApply Kseq_elim_normal.
                    iApply ("Hjoin_eb" with "Huv Hpv Hv Hecnt Hone Hzero Hst Hk Hkst Hcpe Hcae").
                  - subst el_bit ecnt_next; rewrite Huv_b /=.
                    iStep (wp_if_seq_r_inc _ _ _ _ _ _ (bool_decide (pv <> 0))
                              (pv_p |-> primR Tint 1$m (Vint pv)))
                      with "Hpv";
                      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hpv_ib | exact int_bound_0 | solve_cmp] |].
                    iSplit; iIntros (Hpv_b) "Hpv".
                    + rewrite Hpv_b; replace (ecnt + 0) with ecnt by lia.
                      iStep (wp_stmt_set_k_arr_vars_inc _ "var_elim_buf"%pstring "v"%pstring "zero"%pstring)
                        with "Hk Hst Hkst Hcpe Hcae Hv Hzero";
                        [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vev |];
                        iIntros "Hk Hst Hkst Hcpe Hcae Hv Hzero".
                      iApply wp_block_nil. iApply Kseq_elim_normal.
                      iApply ("Hjoin_eb" with "Huv Hpv Hv Hecnt Hone Hzero Hst Hk Hkst Hcpe Hcae").
                    + rewrite Hpv_b.
                      iStep (wp_stmt_set_k_arr_vars_inc _ "var_elim_buf"%pstring "v"%pstring "one"%pstring)
                        with "Hk Hst Hkst Hcpe Hcae Hv Hone";
                        [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vev |];
                        iIntros "Hk Hst Hkst Hcpe Hcae Hv Hone".
                      iStep (wp_stmt_op_local_const inc_tu _ "elim_cnt"%pstring Badd _ _ ecnt_p ecnt 1 (ecnt + 1)) with "Hecnt";
                        [exact cadical_inc_tu_cpp17 | reflexivity | exact Hec_ib | exact int_bound_1 | exact Hec1_ib | reflexivity |].
                      iIntros "Hecnt". iApply wp_block_nil. iApply Kseq_elim_normal.
                      iApply ("Hjoin_eb" with "Huv Hpv Hv Hecnt Hone Hzero Hst Hk Hkst Hcpe Hcae"). }
                iIntros "Huv Hpv Hv Hecnt Hone Hzero Hst Hk Hkst Hcpe Hcae".
                unfold rho_eb, ss_eb, K_eb; clear rho_eb ss_eb K_eb.
                iStep (wp_stmt_set_k_arr_vars_inc _ "var_level"%pstring "v"%pstring "zero"%pstring)
                  with "Hk Hst Hkst Hcpl Hcal Hv Hzero";
                  [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vlv |];
                  iIntros "Hk Hst Hkst Hcpl Hcal Hv Hzero".
                iStep (wp_stmt_set_k_arr_vars_inc _ "var_reason"%pstring "v"%pstring "neg_one"%pstring)
                  with "Hk Hst Hkst Hcpr Hcar Hv Hm1";
                  [reflexivity | reflexivity | reflexivity | lia | exact Hlk_vrv |];
                  iIntros "Hk Hst Hkst Hcpr Hcar Hv Hm1".
                iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
                iIntros "Hv". iApply wp_block_nil.
                iApply (Kdel_int_elim pv_p pv); [exact Logic.I | iFrame "Hpv"].
                iApply (Kdel_int_elim uv_p uv); [exact Logic.I | iFrame "Huv"].
                iApply Kloop_elim_normal. iNext.
                unfold Inv_ve.
                iExists (v + 1), ecnt_next,
                  (<[Z.to_nat v := el_bit]> ve_c),
                  (<[Z.to_nat v := 0]> vl_c),
                  (<[Z.to_nat v := -1]> vr_c).
                iFrame. iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
                + rewrite length_insert; exact Hlve.
                + apply Forall_insert_Z; [exact Hibve | unfold el_bit; destruct (bool_decide (uv <> 0) || bool_decide (pv <> 0)); [left; reflexivity | right; reflexivity]].
                + rewrite length_insert; exact Hlvl.
                + apply Forall_insert_Z; [exact Hiblvl | cbn; lia].
                + rewrite length_insert; exact Hlvr.
                + rewrite z_nth_insert_ne; [exact Hvr0 | lia..].
                + intros u Hu; destruct (Z.eq_dec u v) as [-> | Hne];
                    [rewrite z_nth_insert_eq; [reflexivity | lia] |
                     rewrite z_nth_insert_ne; [exact (Hvr_u u ltac:(lia)) | lia..]].
                + replace (Z.to_nat (v + 1 - 1)) with (S (Z.to_nat (v - 1))) by lia.
                  rewrite count_nz_upto_S.
                  replace (Z.of_nat (S (Z.to_nat (v - 1)))) with v by lia.
                  rewrite z_nth_insert_eq; [|lia].
                  assert (Hcnt_pre : count_nz_upto (<[Z.to_nat v := el_bit]> ve_c) (Z.to_nat (v - 1)) =
                                     count_nz_upto ve_c (Z.to_nat (v - 1))).
                  { unfold count_nz_upto; f_equal; apply filter_ext_in; intros vn Hvn; apply in_seq in Hvn.
                    rewrite z_nth_insert_ne; [reflexivity | lia..]. }
                  rewrite Hcnt_pre; unfold ecnt_next, el_bit.
                  destruct (bool_decide (uv <> 0) || bool_decide (pv <> 0)); simpl; lia.
                + intros u Hu Hup; destruct (Z.eq_dec u v) as [-> | Hne];
                    [|rewrite z_nth_insert_ne; [exact (Hve_u u ltac:(lia) Hup) | lia..]].
                  rewrite z_nth_insert_eq; [|lia]; unfold el_bit.
                  destruct Hup as [Hu_t | Hp_t].
                  * unfold uvar_fn_of in Hu_t; replace ((1 <=? v) && (v <=? N)) with true in Hu_t by lia; simpl in Hu_t; fold uv in Hu_t.
                    assert (Huv_nz : uv <> 0) by (destruct (Z.eqb_spec uv 0); [discriminate | assumption]).
                    rewrite (bool_decide_eq_true_2 _ Huv_nz) /=; reflexivity.
                  * unfold prot_fn, prot_fn_list in Hp_t; replace ((1 <=? v) && (v <=? N)) with true in Hp_t by lia; simpl in Hp_t; fold pv in Hp_t.
                    assert (Hpv_nz : pv <> 0) by (destruct (Z.eqb_spec pv 0); [discriminate | assumption]).
                    rewrite (bool_decide_eq_true_2 _ Hpv_nz) orb_true_r; reflexivity.
              - unfold Inv_ve. iExists 1, 0, c0.(l_velim), c0.(l_vlevel), c_pop.(l_vreason). iFrame. iPureIntro.
                exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlve0 (conj Hibve0 (conj Hlvl_len0
                         (conj Hiblvl0 (conj Hlvr_pop (conj Hvr0_pop (conj (fun u Hu => ltac:(lia))
                         (conj eq_refl (fun u Hu => ltac:(lia)))))))))))). }
            iIntros (elim_cnt velim_fr vlvl_fr vreas_fr
              (Hecnt_b & Hlve_fr & Hibve_fr & Hlvl_fr & Hiblvl_fr & Hlvr_fr & Hvr0_fr & Hvr_all_fr & Hecnt_eq & Hve_u_fr))
              "Hv Hmv_l Hecnt Hm1 Hone Hzero Hst Hk Hpu_p Hpp_p Hau_a Hap_a Hkst Hcpl Hcpr Hcpe Hcal Hcar Hcae".
            unfold rho_ve, ss_ve, K_ve; clear Cont_ve_ty rho_ve ss_ve K_ve.
            iStep (wp_stmt_set_k_field_int_var _ "eliminated_vars"%pstring "elim_cnt"%pstring)
              with "Hk Hst Hkst Hcev Hecnt";
              [reflexivity | reflexivity |]; iIntros "Hk Hst Hkst Hcev Hecnt".
            destruct (fresh_reload_arenas_wf N db0.(kdb_num_clauses) c0 c_pop db0 w0 e0
                        wh_zero velim_fr vlvl_fr vreas_fr elim_cnt
                        HN_b eq_refl Hnu0 Hcwf0 Hppi_pop Htsz_pop0 Hdb0
                        (WatchWF_to_raw _ _ _ Hwwf0) Hewf0
                        Hlwh_z Hibwh_z Hwh_m1 Hlve_fr Hibve_fr Hlvl_fr Hiblvl_fr
                        Hlvr_fr Hvr0_fr Hvr_all_fr Hecnt_eq)
              as (Hcwf_fr & Hdb_fr & Hw_fr & He_fr & Htr_fr & Hirr_fr & Hstk_fr).
            match type of Hcwf_fr with CoreWF 0 ?cf => set (c_fr := cf) in * end.
            match type of Hdb_fr  with DbWF _ _ ?df => set (db_fr := df) in * end.
            match type of Hw_fr   with WatchWF _ 0 ?wf => set (w_fr := wf) in * end.
            match type of He_fr   with ExtWF _ ?ef => set (e_fr := ef) in * end.
            assert (Hel_fr_false : forall u : Z, 1 <= u <= N ->
              (uvar_fn_of N ip0 u = true \/ prot_fn u = true) -> elim_of_core c_fr u = false).
            { intros u Hu Hup; unfold elim_of_core; simpl.
              replace ((1 <=? u) && (u <=? N)) with true by lia.
              rewrite (Hve_u_fr u Hu Hup); reflexivity. }
            iEval (rewrite Hnu0) in "Hcu".
            iAssert (coreR kp 1 c_fr)
              with "[Hcm Hcu Hcl Hcts Hcp Hcev Hcpv Hcpl Hcpt Hcpr Hcpp Hcpe Hcptr Hcpc Hcav Hcal Hcat Hcar Hcap Hcae Hcatr Hcac]"
              as "Hcore_fr".
            { unfold coreR; simpl; iFrame. }
            iAssert (dbR kp 1 db_fr)
              with "[Hkncl Hkccap Hknl Hklcap Hdb_r]" as "Hdb_fr".
            { unfold dbR; simpl; iFrame. }
            iAssert (watchR kp 1 w_fr)
              with "[Hknw Hkwcap Hpwh_p Hpwb_p Hpwc_p Hpwn_p Hawh_a Hawb_a Hawc_a Hawn_a]" as "Hwatch_fr".
            { unfold watchR; simpl; iFrame. }
            iAssert (extR kp 1 e_fr)
              with "[Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hpel_p Hamv_a Haew_a Haeo_a Haes_a Hael_a]"
              as "Hext_fr".
            { unfold extR; simpl; iFrame. }
            (* 13h. Reload all original clauses (`rc = 0 .. num_orig_clauses - 1`) *)
            pose proof (iprep_orig_cl   _ Hprep) as Horig_cl_le;   change (idt.(id_orig)) with io0 in Horig_cl_le;   change (idt.(id_kd).(kd_db))    with db0 in Horig_cl_le.
            pose proof (iprep_orig_lits _ Hprep) as Horig_lits_le_rc; change (idt.(id_orig)) with io0 in Horig_lits_le_rc; change (idt.(id_kd).(kd_db)) with db0 in Horig_lits_le_rc.
            pose proof (iprep_orig_w    _ Hprep) as Horig_w_le;    change (idt.(id_orig)) with io0 in Horig_w_le;    change (idt.(id_kd).(kd_watch)) with w0  in Horig_w_le.
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]; iIntros (rc_p) "Hrc".
            set (Inv_rc := fun (rem_rc : nat) =>
              (Exists (pu_rc : bool) (rc : Z) (lb_rc : list Z)
                      (c_rc : CoreData) (db_rc : DbData) (w_rc : WatchData),
                 [| rc = io0.(io_num_orig_clauses) - Z.of_nat rem_rc /\
                    0 <= rc <= io0.(io_num_orig_clauses) /\
                    Z.of_nat (length lb_rc) = N + 2 /\ List.Forall int_bound lb_rc /\
                    CoreWF db_rc.(kdb_num_clauses) c_rc /\
                    c_rc.(kc_max_var) = N /\ c_rc.(kc_level) = 0 /\
                    (forall u : Z, elim_of_core c_rc u = elim_of_core c_fr u) /\
                    DbWF N (elim_of_core c_rc) db_rc /\
                    db_rc.(kdb_clause_cap) = db0.(kdb_clause_cap) /\
                    db_rc.(kdb_lits_cap)   = db0.(kdb_lits_cap) /\
                    WatchWF N db_rc.(kdb_num_clauses) w_rc /\
                    w_rc.(kw_watch_cap) = w0.(kw_watch_cap) /\
                    db_rc.(kdb_num_clauses) + (io0.(io_num_orig_clauses) - rc) <= db0.(kdb_clause_cap) /\
                    db_rc.(kdb_num_lits) + sum_slice_lens io0.(l_orig_len) (Z.to_nat rc) (Z.to_nat (io0.(io_num_orig_clauses) - rc)) <= db0.(kdb_lits_cap) /\
                    w_rc.(kw_num_watches) + 2 * (io0.(io_num_orig_clauses) - rc) <= w0.(kw_watch_cap) /\
                    (pu_rc = true <-> c_rc.(kc_unsat) = true) /\
                    (pu_rc = false ->
                     forall cid : Z, 0 <= cid < db_rc.(kdb_num_clauses) ->
                       z_nth db_rc.(l_cl_garb) cid 1 = 0 ->
                       SatModel.entails (level0_unit_clauses c_rc ++ active_irred_clauses db_rc)
                                        (clause_of_db db_rc cid)) /\
                    ((pu_rc = true /\ SatModel.unsatisfiable (F_orig_up_to io0 rc)) \/
                     (pu_rc = false /\
                      InprocessingModel.equiv_cnf
                        (F_orig_up_to io0 rc)
                        (level0_unit_clauses c_rc ++ active_irred_clauses db_rc))) |] **
                 denoteModule inc_tu **
                 rc_p       |-> primR Tint 1$m (Vint rc) **
                 ecnt_p     |-> primR Tint 1$m (Vint elim_cnt) **
                 s_p        |-> primR Tint 1$m (Vint (2 * N + 2)) **
                 lims_p     |-> primR Tint 1$m (Vint (2 * N + 2)) **
                 tmv_p      |-> primR Tint 1$m (Vint (2 * N)) **
                 tsz_p      |-> primR Tint 1$m (Vint 0) **
                 cip_p      |-> primR Tbool 1$m (Vbool cip_final) **
                 v_p        |-> primR Tint 1$m (Vint (N + 1)) **
                 mv_p       |-> primR Tint 1$m (Vint N) **
                 m1_p       |-> primR Tint 1$m (Vint (-1)) **
                 one_p      |-> primR Tint 1$m (Vint 1) **
                 zero_p     |-> primR Tint 1$m (Vint 0) **
                 next_num_p |-> primR Tint 1$m (Vint next_num) **
                 this       |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring))                   |-> primR k_ptr_ty 1$m (Vptr kp) **
                 this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))          |-> primR Tbool 1$m (Vbool pu_rc) **
                 this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring))    |-> primR Tint 1$m (Vint io0.(io_num_orig_clauses)) **
                 this ,, _field (Field inc_cls (field_name.Id "synced_orig_clauses"%pstring)) |-> primR Tint 1$m (Vint io0.(io_synced_orig_clauses)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_off)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_len)) **
                 this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))           |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                 this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag"%pstring)) |-> primR Tbool 1$m (Vbool ip0.(ip_irred_entailed)) **
                 this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"%pstring))         |-> primR Tint 1$m (Vint ip0.(ip_ext_ent_cap)) **
                 this ,, _field (Field inc_cls (field_name.Id "user_var_buf"%pstring))        |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_uvar)) **
                 this ,, _field (Field inc_cls (field_name.Id "prot_buf"%pstring))            |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_prot)) **
                 this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring))         |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
                 this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_ext_ent)) **
                 int_arrR 1 io0.(p_orig_off)  io0.(l_orig_off) **
                 int_arrR 1 io0.(p_orig_len)  io0.(l_orig_len) **
                 int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                 int_arrR 1 ip0.(p_uvar)      ip0.(l_uvar) **
                 int_arrR 1 ip0.(p_prot)      lp_c **
                 int_arrR 1 ip0.(p_tainted)   lt_tc **
                 int_arrR 1 ip0.(p_ext_ent)   ip0.(l_ext_ent) **
                 kp |-> structR kernel_cls 1$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                 int_arrR 1 h0.(p_learnt) lb_rc **
                 coreR kp 1 c_rc ** dbR kp 1 db_rc ** watchR kp 1 w_rc **
                 extR kp 1 e_fr **
                 Cont_sy_ty)%I).
            iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_rc (Z.to_nat io0.(io_num_orig_clauses))
                      with "[Hrc Hecnt Hs Hlims Htmv Htsz Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore_fr Hdb_fr Hwatch_fr Hext_fr Hcont_sync]").
            + (* Base `rc = num_orig_clauses`: `synced_orig_clauses = num_orig_clauses; irred_entailed_flag = true;` *)
              unfold Inv_rc.
              iDestruct 1 as (pu_s rc lb_s c_s db_s w_s
                (Hrc_eq & _ & Hllb_s & Hiblb_s & Hcwf_s & Hmv_s & Hlv_s & Hel_s & Hdb_s & Hdcc_s & Hdlc_s & Hwwf_s & _ & _ & _ & _ & Hpus_iff & Hdb_ent_s & Hsem_s))
                "(_ & Hrc & Hecnt & Hs & Hlims & Htmv & Htsz & Hcip & Hv & Hmv_l & Hm1 & Hone & Hzero & Hnnum & Hst & Hk & Hpu & Hnoc_f & Hsoc_f & Hpoo_p & Hpol_p & Hpols_p & Hief & Heecap & Hpu_p & Hpp_p & Hpt_p & Hpee_p & Haoo_a & Haol_a & Haols_a & Hau_a & Hap_a & Hat_a & Haee_a & Hkst & Hplb_p & Halb_a & Hcore & Hdb & Hwatch & Hext_fr & Hcont)".
              replace rc with io0.(io_num_orig_clauses) in * by lia.
              change (F_orig_up_to io0 io0.(io_num_orig_clauses)) with (F_finalized_of io0) in Hsem_s.
              iStep (wp_cmp_local_field inc_tu _ Blt "rc"%pstring inc_cls "num_orig_clauses"%pstring
                        rc_p this 1 1 1 io0.(io_num_orig_clauses) io0.(io_num_orig_clauses) false)
                with "Hrc Hnoc_f Hst";
                [reflexivity | reflexivity | exact Hnoc_ib | exact Hnoc_ib | solve_cmp |].
              iIntros (ft_r Hft_r) "(Hrc & Hnoc_f & Hst)". iSplitR; [done|].
              iStep wp_stmt_set_field_other_field with "Hsoc_f Hnoc_f Hst";
                [reflexivity|]; iIntros "Hsoc_f Hnoc_f Hst".
              iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "irred_entailed_flag"%pstring)
                with "Hief Hst";
                [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hief Hst".
              iApply wp_block_nil.
              iApply (Kdel_int_elim rc_p io0.(io_num_orig_clauses)); [exact Logic.I | iFrame "Hrc"].
              iApply (Kdel_int_elim ecnt_p elim_cnt); [exact Logic.I | iFrame "Hecnt"].
              iApply (Kdel_int_elim s_p (2 * N + 2)); [exact Logic.I | iFrame "Hs"].
              iApply (Kdel_int_elim lims_p (2 * N + 2)); [exact Logic.I | iFrame "Hlims"].
              iApply (Kdel_int_elim tmv_p (2 * N)); [exact Logic.I | iFrame "Htmv"].
              iApply (Kdel_int_elim tsz_p 0); [exact Logic.I | iFrame "Htsz"].
              iApply Kseq_elim_normal.
              iApply ("Hcont" $! pu_s (N + 1) ip0.(l_ext_ent) lb_s c_s db_s w_s e_fr
                        with "[%] Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hext_fr").
              refine (conj Hcwf_s (conj Hmv_s (conj Hlv_s (conj Hdb_s (conj Hdcc_s (conj Hdlc_s
                       (conj Hwwf_s (conj He_fr (conj Hlee0 (conj (ipwf_ib_ext_ent _ _ Hprot0)
                       (conj Hllb_s (conj Hiblb_s (conj Hpus_iff (conj _ _)))))))))))))).
              * intros Hput; destruct Hsem_s as [[_ Huns] | [Hbad _]]; [exact Huns | congruence].
              * intros Hpuf; destruct Hsem_s as [[Hbad _] | [_ Heq_s]]; [congruence|].
                rewrite Hstk_fr.
                pose proof (AdvancedInprocModel.uspi_equiv_cnf
                              (uvar_fn_of N ip0) (F_finalized_of io0) (F_finalized_of io0)
                              (level0_unit_clauses c_s ++ active_irred_clauses db_s) []
                              (AdvancedInprocModel.uspi_init _ _) Heq_s) as Huspi_s.
                refine (conj _ (conj Huspi_s (conj (List.Forall_nil _) (conj (Hdb_ent_s Hpuf)
                         (conj (fun V HV => proj1 (Heq_s V) HV) (fun ei Hei => ltac:(simpl in Hei; lia))))))).
                intros v Hv Hpv; rewrite (Hel_s v); exact (Hel_fr_false v Hv (or_intror Hpv)).
            + (* Step `0 <= rc < num_orig_clauses` *)
              intros rem_rc'. unfold Inv_rc.
              iDestruct 1 as (pu_rc rc lb_rc c_rc db_rc w_rc
                (Hrc_eq & Hrc_bnd & Hllb_rc & Hiblb_rc & Hcwf_rc & Hmv_rc & Hlv_rc & Hel_rc & Hdb_rc & Hdcc_rc & Hdlc_rc & Hwwf_rc & Hwwc_rc & Hremc_rc & Hreml_rc & Hremw_rc & Hpurc_iff & Hdb_ent_rc & Hsem_rc))
                "(#Hmod' & Hrc & Hecnt & Hs & Hlims & Htmv & Htsz & Hcip & Hv & Hmv_l & Hm1 & Hone & Hzero & Hnnum & Hst & Hk & Hpu & Hnoc_f & Hsoc_f & Hpoo_p & Hpol_p & Hpols_p & Hief & Heecap & Hpu_p & Hpp_p & Hpt_p & Hpee_p & Haoo_a & Haol_a & Haols_a & Hau_a & Hap_a & Hat_a & Haee_a & Hkst & Hplb_p & Halb_a & Hcore & Hdb & Hwatch & Hext_fr & Hcont)".
              assert (Hrc_lt : 0 <= rc < io0.(io_num_orig_clauses)) by lia.
              assert (Hrc_ib : int_bound rc) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              assert (Hrc1_ib : int_bound (rc + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              iStep (wp_cmp_local_field inc_tu _ Blt "rc"%pstring inc_cls "num_orig_clauses"%pstring
                        rc_p this 1 1 1 rc io0.(io_num_orig_clauses) true)
                with "Hrc Hnoc_f Hst";
                [reflexivity | reflexivity | exact Hrc_ib | exact Hnoc_ib | solve_cmp |].
              iIntros (ft_r Hft_r) "(Hrc & Hnoc_f & Hst)". iExists true. iSplitR; [done|].
              destruct (iowf_clauses _ _ _ Horig0 rc Hrc_lt) as [Hooff_ge [Holen_b [Hoend_le Hocl_v]]].
              set (o_off := z_nth io0.(l_orig_off) rc 0) in *.
              set (o_len := z_nth io0.(l_orig_len) rc 0) in *.
              assert (Hlk_ooff : io0.(l_orig_off) !! Z.to_nat rc = Some o_off) by (apply lookup_lt_z_nth; lia).
              assert (Hlk_olen : io0.(l_orig_len) !! Z.to_nat rc = Some o_len) by (apply lookup_lt_z_nth; lia).
              assert (Hooff_ib : int_bound o_off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
              assert (Holen_ib : int_bound o_len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              rewrite (sum_slice_lens_step io0.(l_orig_len) rc io0.(io_num_orig_clauses) Hrc_lt) in Hreml_rc; fold o_len in Hreml_rc.
              assert (Hrem_sl_nn : 0 <= sum_slice_lens io0.(l_orig_len) (Z.to_nat (rc + 1)) (Z.to_nat (io0.(io_num_orig_clauses) - (rc + 1)))).
              { apply sum_slice_lens_nonneg; intros i Hi; destruct (iowf_clauses _ _ _ Horig0 i ltac:(lia)) as [_ [[Hge1 _] _]]; lia. }
              assert (Hocl_nel : List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c_rc (SatModel.lit_var l) = false) (orig_clause_at io0 rc)).
              { eapply List.Forall_impl; [|exact Hocl_v]; intros l [Hvl Hul].
                split; [exact Hvl | rewrite (Hel_rc _); exact (Hel_fr_false _ (CdclModel.valid_lit_n_var _ _ Hvl) (or_introl Hul))]. }
              iStep (wp_decl_int_arr_inc inc_tu _ "o_off"%pstring inc_cls "orig_off"%pstring "rc"%pstring false)
                with "Hpoo_p Haoo_a Hrc Hst";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_ooff |].
              iIntros (ooff_p) "Hpoo_p Haoo_a Hrc Hst Hooff".
              iStep (wp_decl_int_arr_inc inc_tu _ "o_len"%pstring inc_cls "orig_len"%pstring "rc"%pstring false)
                with "Hpol_p Haol_a Hrc Hst";
                [discriminate | reflexivity | reflexivity | lia | exact Hlk_olen |].
              iIntros (olen_p) "Hpol_p Haol_a Hrc Hst Holen".
              iEval (unfold extR) in "Hext_fr".
              iDestruct "Hext_fr" as "(Hne_f & Hec_f & Hnel_f & Helc_f & Hpmv_p & Hpew_p & Hpeo_p & Hpes_p & Hpel_p & Hamv_a & Haew_a & Haeo_a & Haes_a & Hael_a)".
              set (Qpost_rc :=
                (Exists (pu' : bool) (lb' : list Z) (c' : CoreData) (db' : DbData) (w' : WatchData),
                   [| CoreWF db'.(kdb_num_clauses) c' /\
                      c'.(kc_max_var) = N /\ c'.(kc_level) = 0 /\
                      (forall v : Z, elim_of_core c' v = elim_of_core c_rc v) /\
                      DbWF N (elim_of_core c') db' /\
                      WatchWF N db'.(kdb_num_clauses) w' /\
                      Z.of_nat (length lb') = N + 2 /\ List.Forall int_bound lb' /\
                      db'.(kdb_clause_cap) = db_rc.(kdb_clause_cap) /\
                      db'.(kdb_lits_cap)   = db_rc.(kdb_lits_cap) /\
                      w'.(kw_watch_cap)    = w_rc.(kw_watch_cap) /\
                      db'.(kdb_num_clauses) <= db_rc.(kdb_num_clauses) + 1 /\
                      db'.(kdb_num_lits)    <= db_rc.(kdb_num_lits) + o_len /\
                      w'.(kw_num_watches)   <= w_rc.(kw_num_watches) + 2 /\
                      (forall j : Z, 0 <= j < db'.(kdb_num_clauses) ->
                         z_nth db'.(l_cl_garb) j 1 = 0 ->
                         (j < db_rc.(kdb_num_clauses) /\ z_nth db_rc.(l_cl_garb) j 1 = 0 /\
                          z_nth db'.(l_cl_red) j 1 = z_nth db_rc.(l_cl_red) j 1 /\
                          clause_of_db db' j = clause_of_db db_rc j) \/
                         (j = db_rc.(kdb_num_clauses) /\ z_nth db'.(l_cl_red) j 1 = 0)) /\
                      (pu_rc = true -> pu' = true /\ c' = c_rc) /\
                      (pu_rc = false -> c_rc.(kc_unsat) = false ->
                         (pu' = true <-> c'.(kc_unsat) = true) /\
                         let F0 := level0_unit_clauses c_rc ++ active_irred_clauses db_rc in
                         let F' := level0_unit_clauses c' ++ active_irred_clauses db' in
                         (pu' = true /\ SatModel.unsatisfiable (F0 ++ [orig_clause_at io0 rc])) \/
                         (pu' = false /\ InprocessingModel.equiv_cnf (F0 ++ [orig_clause_at io0 rc]) F')) |] **
                   this |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring))          |-> primR k_ptr_ty 1$m (Vptr kp) **
                   this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu') **
                   this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                   int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                   kp |-> structR kernel_cls 1$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                   int_arrR 1 e0.(p_elits) e0.(l_elits) **
                   kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                   int_arrR 1 h0.(p_learnt) lb' **
                   coreR kp 1 c' ** dbR kp 1 db' ** watchR kp 1 w')%I).
              iApply (wp_stmt_inc_mcall3_const_vars_void _
                        fn_inc_ingest_clause_slice m_inc_ingest_clause_slice
                        0 "o_off"%pstring "o_len"%pstring _ _
                        this ooff_p olen_p 1 1 1 o_off o_len
                        (this ,, _field (Field inc_cls (field_name.Id "k"%pstring))          |-> primR k_ptr_ty 1$m (Vptr kp) **
                         this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool pu_rc) **
                         this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))  |-> primR (Tptr Tint) 1$m (Vptr io0.(p_orig_lits)) **
                         int_arrR 1 io0.(p_orig_lits) io0.(l_orig_lits) **
                         kp |-> structR kernel_cls 1$m **
                         kp ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr e0.(p_elits)) **
                         int_arrR 1 e0.(p_elits) e0.(l_elits) **
                         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                         int_arrR 1 h0.(p_learnt) lb_rc **
                         coreR kp 1 c_rc ** dbR kp 1 db_rc ** watchR kp 1 w_rc)
                        Qpost_rc
                        with "[$Hmod' $Hst $Hooff $Holen $Hk $Hpu $Hpols_p $Haols_a $Hkst $Hpel_p $Hael_a $Hplb_p $Halb_a $Hcore $Hdb $Hwatch Hrc Hecnt Hs Hlims Htmv Htsz Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hnoc_f Hsoc_f Hpoo_p Hpol_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Hau_a Hap_a Hat_a Haee_a Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hamv_a Haew_a Haeo_a Haes_a Hcont]");
                [reflexivity | exact int_bound_0 | reflexivity | reflexivity |
                 exact m_inc_ingest_clause_slice_in_tu | reflexivity | eexists; reflexivity | |].
              * intros pa1 pa2 pa3 Qm.
                iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Hooff & Holen & Hk & Hpu & Hpols_p & Haols_a & Hkst & Hpel_p & Hael_a & Hplb_p & Halb_a & Hcore & Hdb & Hwatch) & HQm)".
                iApply (wp_inc_ingest_clause_slice this kp pa1 pa2 pa3 1 1 1 1 1 1 1 1 1 1 1
                          pu_rc N 0 o_off o_len io0.(p_orig_lits) e0.(p_elits) h0.(p_learnt)
                          io0.(l_orig_lits) e0.(l_elits) lb_rc c_rc db_rc w_rc Qm
                          HN_b Hmv_rc Hcwf_rc Hlv_rc Hdb_rc Hwwf_rc Hllb_rc Hiblb_rc
                          (or_introl eq_refl) Hooff_ge ltac:(lia) ltac:(simpl; lia) ltac:(simpl; lia)
                          Hocl_nel (fun _ => iowf_orig_nodup _ _ _ Horig0 rc ltac:(lia))
                          ltac:(lia) ltac:(lia) ltac:(lia)
                          with "[$Hst $Hk $Hpu $Hpols_p $Haols_a $Hkst $Hpel_p $Hael_a $Hplb_p $Halb_a $Hcore $Hdb $Hwatch $Hpa1 $Hpa2 $Hpa3 Hooff Holen HQm]").
                iIntros (rp pu' lb' c' db' w' Hp_ing)
                  "Hst Hk Hpu Hpols_p Haols_a Hkst Hpel_p Hael_a Hplb_p Halb_a Hcore Hdb Hwatch Hpa1 Hpa2 Hpa2' Hrp".
                destruct Hp_ing as (Hc1 & Hc2 & Hc3 & _ & Hc5 & Hc6 & Hc7 & Hc8 & Hc9 & Hc10 & Hc11 & Hc12 & Hc13 & Hc14 & Hc15 & Hc16 & Hc17 & _ & Hc19).
                iApply ("HQm" with "Hpa1 Hpa2 Hpa2' [$Hooff $Holen Hst Hk Hpu Hpols_p Haols_a Hkst Hpel_p Hael_a Hplb_p Halb_a Hcore Hdb Hwatch] Hrp").
                unfold Qpost_rc; iExists pu', lb', c', db', w'; iFrame; iPureIntro.
                exact (conj Hc1 (conj Hc2 (conj Hc3 (conj Hc5 (conj Hc6 (conj Hc7 (conj Hc8
                         (conj Hc9 (conj Hc10 (conj Hc11 (conj Hc12 (conj Hc13 (conj Hc14
                         (conj Hc15 (conj Hc16 (conj Hc17 Hc19)))))))))))))))).
              * unfold Qpost_rc.
                iIntros "Hooff Holen (%pu' & %lb' & %c' & %db' & %w' & (%Hcwf' & %Hmv' & %Hlv' & %Hel' & %Hdb' & %Hwwf' & %Hllb' & %Hiblb' & %Hdcc' & %Hdlc' & %Hwwc' & %Hdnc' & %Hdnl' & %Hwnw' & %Hsurv' & %Hput_t & %Hpuf_f) & Hst & Hk & Hpu & Hpols_p & Haols_a & Hkst & Hpel_p & Hael_a & Hplb_p & Halb_a & Hcore & Hdb & Hwatch)".
                iStep (wp_stmt_op_local_const inc_tu _ "rc"%pstring Badd _ _ rc_p rc 1 (rc + 1)) with "Hrc";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hrc_ib | exact int_bound_1 | exact Hrc1_ib | reflexivity |].
                iIntros "Hrc". iApply wp_block_nil.
                iApply (Kdel_int_elim olen_p o_len); [exact Logic.I | iFrame "Holen"].
                iApply (Kdel_int_elim ooff_p o_off); [exact Logic.I | iFrame "Hooff"].
                iApply Kloop_elim_normal. iNext.
                pose proof (F_orig_up_to_snoc io0 io0 rc ltac:(lia) (fun _ _ => eq_refl)) as Hfo_snoc.
                unfold Inv_rc. iExists pu', (rc + 1), lb', c', db', w'.
                iAssert (extR kp 1 e_fr)
                  with "[Hne_f Hec_f Hnel_f Helc_f Hpmv_p Hpew_p Hpeo_p Hpes_p Hpel_p Hamv_a Haew_a Haeo_a Haes_a Hael_a]"
                  as "Hext_fr"; [unfold extR; simpl; iFrame|].
                iFrame "Hmod' Hrc Hecnt Hs Hlims Htmv Htsz Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hext_fr Hcont".
                iPureIntro.
                rewrite Hfo_snoc.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hllb' (conj Hiblb'
                         (conj Hcwf' (conj Hmv' (conj Hlv' (conj (fun u => eq_trans (Hel' u) (Hel_rc u))
                         (conj Hdb' (conj (eq_trans Hdcc' Hdcc_rc) (conj (eq_trans Hdlc' Hdlc_rc)
                         (conj Hwwf' (conj (eq_trans Hwwc' Hwwc_rc)
                         (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) _)))))))))))))))).
                destruct pu_rc.
                -- destruct (Hput_t eq_refl) as [-> ->].
                   destruct Hsem_rc as [[_ Huns0] | [Hbad _]]; [|discriminate].
                   refine (conj Hpurc_iff (conj (fun H => False_ind _ (Bool.diff_true_false H)) (or_introl (conj eq_refl _)))).
                   intros [V HV]; apply Huns0; exists V.
                   unfold SatModel.sat_cnf in HV; apply Forall_app in HV; exact (proj1 HV).
                -- assert (Hcu_f : c_rc.(kc_unsat) = false)
                     by (destruct (c_rc.(kc_unsat)) eqn:Hcu; [pose proof (proj2 Hpurc_iff eq_refl); discriminate | reflexivity]).
                   destruct Hsem_rc as [[Hbad _] | [_ Heq0]]; [discriminate|].
                   destruct (Hpuf_f eq_refl Hcu_f) as [Hpu'_iff [[-> Huns'] | [-> Heq']]].
                   ++ refine (conj Hpu'_iff (conj (fun H => False_ind _ (Bool.diff_true_false H)) (or_introl (conj eq_refl _)))).
                      intros [V HV]; apply Huns'; exists V.
                      unfold SatModel.sat_cnf in HV |- *; apply Forall_app in HV as [HV0 HVc]; apply Forall_app; split; [exact (proj1 (Heq0 V) HV0) | exact HVc].
                   ++ refine (conj Hpu'_iff (conj (fun _ => ingest_step_entails_preserved N c_rc c' db_rc db' (orig_clause_at io0 rc) Hdb' (Hdb_ent_rc eq_refl) Hsurv' Heq')
                                    (or_intror (conj eq_refl _)))).
                      intros V; split; intros HV.
                      ** apply (proj1 (Heq' V)); unfold SatModel.sat_cnf in HV |- *; apply Forall_app in HV as [HV0 HVc]; apply Forall_app; split; [exact (proj1 (Heq0 V) HV0) | exact HVc].
                      ** pose proof (proj2 (Heq' V) HV) as HV1; unfold SatModel.sat_cnf in HV1 |- *; apply Forall_app in HV1 as [HV0 HVc]; apply Forall_app; split; [exact (proj2 (Heq0 V) HV0) | exact HVc].
            + unfold Inv_rc. iExists false, 0, h0.(l_learnt), c_fr, db_fr, w_fr.
              iFrame "Hmod"; iFrame. iPureIntro.
              replace (io0.(io_num_orig_clauses) - 0) with io0.(io_num_orig_clauses) by lia.
              change (sum_slice_lens io0.(l_orig_len) 0 (Z.to_nat io0.(io_num_orig_clauses))) with (sum_orig_lens io0).
              unfold level0_unit_clauses; rewrite Htr_fr Hirr_fr /=.
              refine (conj ltac:(lia) (conj ltac:(lia) (conj Hllb0 (conj Hiblb0
                       (conj Hcwf_fr (conj eq_refl (conj eq_refl (conj (fun _ => eq_refl)
                       (conj Hdb_fr (conj eq_refl (conj eq_refl (conj Hw_fr (conj eq_refl
                       (conj Horig_cl_le (conj Horig_lits_le_rc (conj Horig_w_le
                       (conj (conj (fun H => False_ind _ (Bool.diff_false_true H)) (fun H => False_ind _ (Bool.diff_false_true H)))
                       (conj (fun _ cid Hcid => ltac:(simpl in Hcid; lia))
                             (or_intror (conj eq_refl (fun V => iff_refl _))))))))))))))))))))). }
        (* 14. Post-Sync Tail (`Hcont_sync`, lines `34620-34658`): clear `tainted_buf`, check `ku_end`, `rebuild_watches()`! *)
        iIntros (pu_s v_after le_s lb_s c_s db_s w_s e_s
          (Hcwf_s & Hmv_s & Hlv_s & Hdb_s & Hdcc_s & Hdlc_s & Hwwf_s & Hewf_s & Hlee_s & Hible_s & Hllb_s & Hiblb_s & Hpus_iff & Hpus_uns & Hpus_act))
          "Hcip Hv Hmv_l Hm1 Hone Hzero Hnnum Hst Hk Hpu Hnoc_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hief Heecap Hpu_p Hpp_p Hpt_p Hpee_p Haoo_a Haol_a Haols_a Hau_a Hap_a Hat_a Haee_a Hkst Hplb_p Halb_a Hcore Hdb Hwatch Hext".
        unfold rho_sy, ss_sy, K_sy; clear Cont_sy_ty rho_sy ss_sy K_sy.
        (* Re-pack `heurR kp 1 h_s` and `incOrigR this 1 io_s` *)
        set (h_s :=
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
             p_learnt := h0.(p_learnt); l_learnt := lb_s |}).
        assert (Hhwf_s : HeurWF N h_s).
        { destruct Hhwf0; constructor; simpl; assumption. }
        iAssert (heurR kp 1 h_s)
          with "[Hh1 Hh2 Hh3 Hh4 Hh5 Hh6 Hh7 Hh8 Hh9 Hh10 Hh11 Hplb_p Hha1 Hha2 Hha3 Halb_a]" as "Hheur".
        { unfold heurR; simpl; iFrame. }
        set (io_s :=
          {| io_num_orig_clauses    := io0.(io_num_orig_clauses);
             io_orig_clause_cap     := io0.(io_orig_clause_cap);
             io_num_orig_lits       := io0.(io_num_orig_lits);
             io_orig_lits_cap       := io0.(io_orig_lits_cap);
             io_add_buf_len         := io0.(io_add_buf_len);
             io_add_buf_taut        := io0.(io_add_buf_taut);
             io_synced_orig_clauses := io0.(io_num_orig_clauses);
             p_orig_off  := io0.(p_orig_off);  l_orig_off  := io0.(l_orig_off);
             p_orig_len  := io0.(p_orig_len);  l_orig_len  := io0.(l_orig_len);
             p_orig_lits := io0.(p_orig_lits); l_orig_lits := io0.(l_orig_lits);
             p_add_buf   := io0.(p_add_buf);   l_add_buf   := io0.(l_add_buf) |}).
        assert (Horig_s : IncOrigWF N (uvar_fn_of N ip0) io_s).
        { destruct Horig0; constructor; simpl; try assumption; lia. }
        iAssert (incOrigR this 1 io_s)
          with "[Hnoc_f Hocc_f Hnol_f Holc_f Habl_f Habt_f Hsoc_f Hpoo_p Hpol_p Hpols_p Hpab_p Haoo_a Haol_a Haols_a Haab_a]"
          as "Horig".
        { unfold incOrigR; simpl; iFrame. }
        (* Clear `tainted_buf` (`v = 1 .. mv`) *)
        iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring _ _ v_p v_after 1) with "Hv";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |]; iIntros "Hv".
        match goal with |- context [wp_block inc_tu ?r_cl (_ :: ?s_cl) ?k_cl] =>
          set (rho_cl := r_cl); set (ss_cl := s_cl); set (K_cl := k_cl)
        end.
        set (Cont_cl_ty :=
          (Forall lt_end : list Z,
             [| Z.of_nat (length lt_end) = N + 1 /\
                List.Forall (fun x => x = 0 \/ x = 1) lt_end |] -*
             v_p    |-> primR Tint 1$m (Vint (N + 1)) -*
             mv_p   |-> primR Tint 1$m (Vint N) -*
             zero_p |-> primR Tint 1$m (Vint 0) -*
             this   |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) -*
             int_arrR 1 ip0.(p_tainted) lt_end -*
             wp_block inc_tu rho_cl ss_cl K_cl)%I).
        iAssert Cont_cl_ty with "[- Hv Hmv_l Hzero Hst Hpt_p Hat_a]" as "Hcont_cl"; last first.
        { set (Inv_cl := fun (rem_cl0 : nat) =>
            (Exists (v : Z) (lt_c0 : list Z),
               [| v = N + 1 - Z.of_nat rem_cl0 /\
                  1 <= v <= N + 1 /\
                  Z.of_nat (length lt_c0) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) lt_c0 |] **
               v_p    |-> primR Tint 1$m (Vint v) **
               mv_p   |-> primR Tint 1$m (Vint N) **
               zero_p |-> primR Tint 1$m (Vint 0) **
               this   |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr ip0.(p_tainted)) **
               int_arrR 1 ip0.(p_tainted) lt_c0 **
               Cont_cl_ty)%I).
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_cl (Z.to_nat N)
                    with "[Hv Hmv_l Hzero Hst Hpt_p Hat_a Hcont_cl]").
          - unfold Inv_cl.
            iDestruct 1 as (v lt_end (Hv_eq & _ & Hlte & Hibte)) "(Hv & Hmv_l & Hzero & Hst & Hpt_p & Hat_a & Hcont)".
            replace v with (N + 1) in * by lia.
            iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false)
              with "Hv Hmv_l";
              [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
            iIntros (ft_c Hft_c) "[Hv Hmv_l]". iSplitR; [done|].
            iApply ("Hcont" $! lt_end with "[%] Hv Hmv_l Hzero Hst Hpt_p Hat_a"); exact (conj Hlte Hibte).
          - intros rem_cl0'. unfold Inv_cl.
            iDestruct 1 as (v lt_c0 (Hv_eq & Hv_bnd & Hlt0_l & Hibt0_l)) "(Hv & Hmv_l & Hzero & Hst & Hpt_p & Hat_a & Hcont)".
            assert (Hv_le : 1 <= v <= N) by lia.
            assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            assert (Hlk_tv : lt_c0 !! Z.to_nat v = Some (z_nth lt_c0 v 0)) by (apply lookup_lt_z_nth; lia).
            iStep (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true)
              with "Hv Hmv_l";
              [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
            iIntros (ft_c Hft_c) "[Hv Hmv_l]". iExists true. iSplitR; [done|].
            iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "v"%pstring "zero"%pstring)
              with "Hpt_p Hat_a Hst Hv Hzero";
              [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_tv |].
            iIntros "Hpt_p Hat_a Hst Hv Hzero".
            iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
            iIntros "Hv". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
            unfold Inv_cl. iExists (v + 1), (<[Z.to_nat v := 0]> lt_c0). iFrame. iPureIntro.
            refine (conj ltac:(lia) (conj ltac:(lia) (conj _ _))).
            + rewrite length_insert; exact Hlt0_l.
            + apply Forall_insert_Z; [exact Hibt0_l | left; reflexivity].
          - unfold Inv_cl. iExists 1, lt_tc. iFrame. iPureIntro.
            exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlt_tc Hibt_tc))). }
        iIntros (lt_end [Hlt_end Hibt_end]) "Hv Hmv_l Hzero Hst Hpt_p Hat_a".
        unfold rho_cl, ss_cl, K_cl; clear Cont_cl_ty rho_cl ss_cl K_cl.
        set (ip_s :=
          {| ip_num_protected  := pcnt_tot;
             ip_irred_entailed := true;
             ip_ext_ent_cap    := ip0.(ip_ext_ent_cap);
             p_uvar    := ip0.(p_uvar);    l_uvar    := ip0.(l_uvar);
             p_frozen  := ip0.(p_frozen);  l_frozen  := ip0.(l_frozen);
             p_prot    := ip0.(p_prot);    l_prot    := lp_c;
             p_tainted := ip0.(p_tainted); l_tainted := lt_end;
             p_ext_ent := ip0.(p_ext_ent); l_ext_ent := le_s |}).
        assert (Hprot_s : IncProtWF N ip_s).
        { constructor; simpl;
            try exact Hpcnt_tot_b;
            try exact Heec_b;
            try exact Hlu0; try exact Hlf0; try exact Hlpc; try exact Hlt_end; try exact Hlee_s;
            try exact (ipwf_ib_uvar _ _ Hprot0);
            try exact (ipwf_ib_frozen _ _ Hprot0);
            try exact Hibpc; try exact Hibt_end; try exact Hible_s. }
        iAssert (incProtR this 1 ip_s)
          with "[Hnp Hief Heecap Hpu_p Hpf_p Hpp_p Hpt_p Hpee_p Hau_a Haf_a Hap_a Hat_a Haee_a]"
          as "Hprot".
        { unfold incProtR; simpl; iFrame. }
        (* `bool ku_end = k->unsat; if (!ku_end) { k->rebuild_watches(); } else { perm_unsat = true; }` *)
        iEval (unfold coreR) in "Hcore".
        iDestruct "Hcore" as "(Hcm & Hcu & Hcore_r)".
        iEval (rewrite Hmv_s) in "Hcm".
        iStep wp_decl_k_field_bool with "Hk Hst Hkst Hcu"; [reflexivity|];
          iIntros (kue_p) "Hk Hst Hkst Hcu Hkue".
        iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (negb c_s.(kc_unsat))
                  (kue_p |-> primR Tbool 1$m (Vbool c_s.(kc_unsat))))
          with "Hkue";
          [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
        iSplit.
        * (* `!ku_end` (`c_s.(kc_unsat) = false`, `pu_s = false`): call `k->rebuild_watches()` -> `IncActiveInv`! *)
          iIntros (Hnkue) "Hkue".
          assert (Hcu_f : c_s.(kc_unsat) = false) by (destruct (c_s.(kc_unsat)); [discriminate | reflexivity]).
          assert (Hpus_f : pu_s = false) by (destruct pu_s; [pose proof (proj1 Hpus_iff eq_refl); congruence | reflexivity]).
          subst pu_s.
          destruct (Hpus_act eq_refl) as (Hprot_nel & Huspi_s & Haw_s & Hdb_ent_s & Hent_fin_s & Hext_fin_s).
          iApply (wp_stmt_k_rebuild_watches _ _ _ this kp 1 1 1 1 N (elim_of_core c_s) db_s w_s
                    with "[$Hmod $Hk $Hst $Hkst $Hcm $Hdb $Hwatch Hkue Hcip Hremw Hnw Hwcap Hreml Hnlits Hlcap Hremc Hncl Hccap Htnl Htnc Hdc Hdlits Hdcl Hei0 Hnrl Hnrc Hch Hguard Hnet Hnnum Hoc Hpcnt Hai Hv Hmv_l Hm1 Hone Hzero Hku0 Hclvl Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hcu Hcore_r Hheur Hocc Hext HQ]");
            [reflexivity | exact HN_b | exact Hdb_s | exact (WatchWF_to_raw _ _ _ Hwwf_s) |].
          iIntros (db_end w_end (Hdb_end & Hperm_end & Hirr_end & Hcl_end & Hwwf_end))
            "Hk Hst Hkst Hcm Hdb Hwatch".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_bool_elim kue_p _);       [exact Logic.I | iFrame "Hkue"].
          iApply (Kdel_int_elim remw_p rem_w);   [exact Logic.I | iFrame "Hremw"].
          iApply (Kdel_int_elim nw_p nw);        [exact Logic.I | iFrame "Hnw"].
          iApply (Kdel_int_elim wcap_p wcap);    [exact Logic.I | iFrame "Hwcap"].
          iApply (Kdel_int_elim reml_p rem_lits);[exact Logic.I | iFrame "Hreml"].
          iApply (Kdel_int_elim nlits_p nlits);  [exact Logic.I | iFrame "Hnlits"].
          iApply (Kdel_int_elim lcap_p lcap);    [exact Logic.I | iFrame "Hlcap"].
          iApply (Kdel_int_elim remc_p rem_cl);  [exact Logic.I | iFrame "Hremc"].
          iApply (Kdel_int_elim ncl_p ncl);      [exact Logic.I | iFrame "Hncl"].
          iApply (Kdel_int_elim ccap_p ccap);    [exact Logic.I | iFrame "Hccap"].
          iApply (Kdel_int_elim tnl_p tnl);      [exact Logic.I | iFrame "Htnl"].
          iApply (Kdel_int_elim tnc_p tnc);      [exact Logic.I | iFrame "Htnc"].
          iApply (Kdel_bool_elim cip_p _);       [exact Logic.I | iFrame "Hcip"].
          iApply (Kdel_int_elim dc_p _);         [exact Logic.I | iFrame "Hdc"].
          iApply (Kdel_int_elim dlits_p _);      [exact Logic.I | iFrame "Hdlits"].
          iApply (Kdel_int_elim dcl_p dcl);      [exact Logic.I | iFrame "Hdcl"].
          iApply (Kdel_int_elim ei0_p next_num); [exact Logic.I | iFrame "Hei0"].
          iApply (Kdel_int_elim nrl_p nrl_tot);  [exact Logic.I | iFrame "Hnrl"].
          iApply (Kdel_int_elim nrc_p nrc_tot);  [exact Logic.I | iFrame "Hnrc"].
          iApply (Kdel_bool_elim ch_p _);        [exact Logic.I | iFrame "Hch"].
          iApply (Kdel_int_elim guard_p _);      [exact Logic.I | iFrame "Hguard"].
          iApply (Kdel_bool_elim net_p _);       [exact Logic.I | iFrame "Hnet"].
          iApply (Kdel_int_elim next_num_p _);   [exact Logic.I | iFrame "Hnnum"].
          iApply (Kdel_int_elim oc_p _);         [exact Logic.I | iFrame "Hoc"].
          iApply (Kdel_int_elim pcnt_p _);       [exact Logic.I | iFrame "Hpcnt"].
          iApply (Kdel_int_elim ai_p _);         [exact Logic.I | iFrame "Hai"].
          iApply (Kdel_int_elim v_p _);          [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_int_elim mv_p N);         [exact Logic.I | iFrame "Hmv_l"].
          iApply (Kdel_int_elim m1_p (-1));      [exact Logic.I | iFrame "Hm1"].
          iApply (Kdel_int_elim one_p 1);        [exact Logic.I | iFrame "Hone"].
          iApply (Kdel_int_elim zero_p 0);       [exact Logic.I | iFrame "Hzero"].
          iApply (Kdel_bool_elim ku0_p _);       [exact Logic.I | iFrame "Hku0"].
          iApply (Kdel_int_elim clvl_p 0);       [exact Logic.I | iFrame "Hclvl"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          destruct Hperm_end as (Hnc_end & Hcc_end & _ & Hlc_end & _ & _ & _ & Hg_end & _).
          set (kd_end :=
            {| kd_core  := c_s;
               kd_heur  := h_s;
               kd_db    := db_end;
               kd_watch := w_end;
               kd_occ   := o0;
               kd_ext   := e_s |}).
          set (ic_end :=
            {| ic_kp              := kp;
               ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
               ic_perm_unsat      := false;
               ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
               ic_assump_level    := 0 |}).
          set (idt_end :=
            {| id_ctrl    := ic_end;
               id_orig    := io_s;
               id_prot    := ip_s;
               id_query   := iq0;
               id_scratch := sc0;
               id_kd      := kd_end |}).
          assert (Hfo_eq : F_finalized_of io_s = F_finalized_of io0) by reflexivity.
          assert (Hfirr_eq : F_irred_of kd_end = level0_unit_clauses c_s ++ active_irred_clauses db_s)
            by (unfold F_irred_of; cbn [kd_core kd_db]; rewrite Hirr_end; reflexivity).
          assert (Hkinv_end : KernelInv (F_finalized_of io0) kd_end).
          { constructor; cbn [kd_core kd_heur kd_db kd_watch kd_occ kd_ext].
            - rewrite Hnc_end; exact Hcwf_s.
            - rewrite Hmv_s; exact Hhwf_s.
            - rewrite Hmv_s; exact Hdb_end.
            - rewrite Hmv_s Hnc_end; exact Hwwf_end.
            - rewrite Hmv_s Hcc_end Hlc_end Hdcc_s Hdlc_s; exact Howf0.
            - rewrite Hmv_s; exact Hewf_s.
            - constructor; cbn [kd_core kd_db kd_ext].
              + rewrite Hcu_f; discriminate.
              + intros _; rewrite Hfirr_eq; refine (conj (AdvancedInprocModel.uspi_implies_pre_inproc _ _ _ _ Huspi_s) (conj _ _)).
                * intros cid Hcid Hg0; rewrite Hnc_end in Hcid.
                  rewrite (Hcl_end cid Hcid); rewrite Hg_end in Hg0; exact (Hdb_ent_s cid Hcid Hg0).
                * unfold ReasonInv, kd_end; cbv zeta; simpl; intros idx Hidx Hd_gt0.
                  destruct (cwf_trail_entries _ _ Hcwf_s idx Hidx) as [li [Hlk_li [_ [_ [_ [_ Hlvl_le]]]]]].
                  rewrite (z_nth_lookup _ idx 0 li (proj1 Hidx) Hlk_li) in Hd_gt0.
                  rewrite Hlv_s in Hlvl_le; lia. }
          assert (Hact_end : IncActiveInv F_Added C_pending CB_pending idt_end).
          { refine (Build_IncActiveInv F_Added C_pending CB_pending idt_end
              Hkinv_end
              (fun Hbad : false = true => False_ind _ (Bool.diff_false_true Hbad))
              eq_refl
              ltac:(unfold idt_end, kd_end, ic_end; simpl; lia)
              ltac:(unfold idt_end, kd_end, ic_end; simpl; rewrite Hmv_s; destruct Hctrl0; constructor; simpl; [assumption | lia])
              ltac:(unfold idt_end, kd_end; simpl; rewrite Hmv_s; exact Horig_s)
              ltac:(unfold idt_end, kd_end; simpl; rewrite Hmv_s; exact Hprot_s)
              ltac:(unfold idt_end, kd_end; simpl; rewrite Hmv_s; exact Hqry0)
              ltac:(unfold idt_end, kd_end; simpl; rewrite Hmv_s; exact Hscr0)
              (conj (fun Hbad : false = true => False_ind _ (Bool.diff_false_true Hbad)) (fun _ => Heq_added))
              (iii_abuf_sem _ _ _ _ Hidle)
              (iii_cbld_sem _ _ _ _ Hidle)
              _
              ltac:(unfold idt_end, ic_end; simpl; intros d Hd; lia)
              ltac:(unfold idt_end, kd_end, ic_end; cbv zeta; simpl; intros Hbad; lia)
              ltac:(unfold idt_end, kd_end, ic_end; cbv zeta; simpl; rewrite Hmv_s; intros _ _ _; unfold F_irred_of; simpl; rewrite Hirr_end; exact (conj Huspi_s Haw_s))
              ltac:(unfold idt_end, kd_end, ic_end; simpl; intros _ _ _; unfold F_irred_of; simpl; rewrite Hirr_end; exact (conj Hent_fin_s Hext_fin_s))).
            unfold idt_end, kd_end, ic_end; cbv zeta; simpl; rewrite Hmv_s.
            unfold prot_fn_of; simpl.
            change (fun v => (1 <=? v) && (v <=? N) && negb (z_nth lp_c v 0 =? 0)) with prot_fn.
            refine (conj Hfz_cov (conj (fun _ _ => Hprot_nel) (conj Hass_cov (conj Hcon_cov _)))).
            intros Hpc0; unfold pcnt_tot in Hpc0.
            exact (count_nz_upto_zero_iff N lp_c (proj1 HN_b) ltac:(lia)). }
          iEval (rewrite -Hmv_s) in "Hcm".
          iAssert (coreR kp 1 c_s) with "[Hcm Hcu Hcore_r]" as "Hcore";
            [unfold coreR; iSplitL "Hcm"; [iExact "Hcm"|]; iSplitL "Hcu"; [iExact "Hcu"|]; iExact "Hcore_r"|].
          unfold PostQ_rs.
          iApply ("HQ" $! rp idt_end
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp").
          -- simpl; exact (conj Hmv_s (conj Hlv_s (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (or_intror (conj eq_refl (conj Hcu_f Hact_end)))))))))))))))))))).
          -- unfold inc_rawR.
             iSplitL "Hst"; [iExact "Hst"|].
             iSplitL "Hk Hvc Hpu Hac Hal";
               [unfold incCtrlR;
                iSplitL "Hk";  [iExact "Hk"|];
                iSplitL "Hvc"; [iExact "Hvc"|];
                iSplitL "Hpu"; [iExact "Hpu"|];
                iSplitL "Hac"; [iExact "Hac"|];
                iExact "Hal"|].
             iSplitL "Horig"; [iExact "Horig"|].
             iSplitL "Hprot"; [iExact "Hprot"|].
             iSplitL "Hqry";  [iExact "Hqry"|].
             iSplitL "Hscr";  [iExact "Hscr"|].
             unfold kernel_rawR.
             iSplitL "Hkst";   [iExact "Hkst"|].
             iSplitL "Hcore";  [iExact "Hcore"|].
             iSplitL "Hheur";  [iExact "Hheur"|].
             iSplitL "Hdb";    [iExact "Hdb"|].
             iSplitL "Hwatch"; [iExact "Hwatch"|].
             iSplitL "Hocc";   [iExact "Hocc"|].
             iExact "Hext".
        * (* `ku_end == true` (`c_s.(kc_unsat) = true`, `pu_s = true`): `perm_unsat = true` -> `IncIdleInv`! *)
          iIntros (Hnkue) "Hkue".
          assert (Hcu_t : c_s.(kc_unsat) = true) by (destruct (c_s.(kc_unsat)); [reflexivity | discriminate]).
          assert (Hpus_t : pu_s = true) by exact (proj2 Hpus_iff Hcu_t).
          pose proof (Hpus_uns Hpus_t) as Huns_fin.
          assert (Huns_added : SatModel.unsatisfiable F_Added).
          { intros [V HV]; apply Huns_fin; exists V; exact (proj1 (Heq_added V) HV). }
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring)
            with "Hpu Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_bool_elim kue_p _);       [exact Logic.I | iFrame "Hkue"].
          iApply (Kdel_int_elim remw_p rem_w);   [exact Logic.I | iFrame "Hremw"].
          iApply (Kdel_int_elim nw_p nw);        [exact Logic.I | iFrame "Hnw"].
          iApply (Kdel_int_elim wcap_p wcap);    [exact Logic.I | iFrame "Hwcap"].
          iApply (Kdel_int_elim reml_p rem_lits);[exact Logic.I | iFrame "Hreml"].
          iApply (Kdel_int_elim nlits_p nlits);  [exact Logic.I | iFrame "Hnlits"].
          iApply (Kdel_int_elim lcap_p lcap);    [exact Logic.I | iFrame "Hlcap"].
          iApply (Kdel_int_elim remc_p rem_cl);  [exact Logic.I | iFrame "Hremc"].
          iApply (Kdel_int_elim ncl_p ncl);      [exact Logic.I | iFrame "Hncl"].
          iApply (Kdel_int_elim ccap_p ccap);    [exact Logic.I | iFrame "Hccap"].
          iApply (Kdel_int_elim tnl_p tnl);      [exact Logic.I | iFrame "Htnl"].
          iApply (Kdel_int_elim tnc_p tnc);      [exact Logic.I | iFrame "Htnc"].
          iApply (Kdel_bool_elim cip_p _);       [exact Logic.I | iFrame "Hcip"].
          iApply (Kdel_int_elim dc_p _);         [exact Logic.I | iFrame "Hdc"].
          iApply (Kdel_int_elim dlits_p _);      [exact Logic.I | iFrame "Hdlits"].
          iApply (Kdel_int_elim dcl_p dcl);      [exact Logic.I | iFrame "Hdcl"].
          iApply (Kdel_int_elim ei0_p next_num); [exact Logic.I | iFrame "Hei0"].
          iApply (Kdel_int_elim nrl_p nrl_tot);  [exact Logic.I | iFrame "Hnrl"].
          iApply (Kdel_int_elim nrc_p nrc_tot);  [exact Logic.I | iFrame "Hnrc"].
          iApply (Kdel_bool_elim ch_p _);        [exact Logic.I | iFrame "Hch"].
          iApply (Kdel_int_elim guard_p _);      [exact Logic.I | iFrame "Hguard"].
          iApply (Kdel_bool_elim net_p _);       [exact Logic.I | iFrame "Hnet"].
          iApply (Kdel_int_elim next_num_p _);   [exact Logic.I | iFrame "Hnnum"].
          iApply (Kdel_int_elim oc_p _);         [exact Logic.I | iFrame "Hoc"].
          iApply (Kdel_int_elim pcnt_p _);       [exact Logic.I | iFrame "Hpcnt"].
          iApply (Kdel_int_elim ai_p _);         [exact Logic.I | iFrame "Hai"].
          iApply (Kdel_int_elim v_p _);          [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_int_elim mv_p N);         [exact Logic.I | iFrame "Hmv_l"].
          iApply (Kdel_int_elim m1_p (-1));      [exact Logic.I | iFrame "Hm1"].
          iApply (Kdel_int_elim one_p 1);        [exact Logic.I | iFrame "Hone"].
          iApply (Kdel_int_elim zero_p 0);       [exact Logic.I | iFrame "Hzero"].
          iApply (Kdel_bool_elim ku0_p _);       [exact Logic.I | iFrame "Hku0"].
          iApply (Kdel_int_elim clvl_p 0);       [exact Logic.I | iFrame "Hclvl"].
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          set (kd_pu :=
            {| kd_core  := c_s;
               kd_heur  := h_s;
               kd_db    := db_s;
               kd_watch := w_s;
               kd_occ   := o0;
               kd_ext   := e_s |}).
          set (ic_pu :=
            {| ic_kp              := kp;
               ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
               ic_perm_unsat      := true;
               ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
               ic_assump_level    := 0 |}).
          set (idt_pu2 :=
            {| id_ctrl    := ic_pu;
               id_orig    := io_s;
               id_prot    := ip_s;
               id_query   := iq0;
               id_scratch := sc0;
               id_kd      := kd_pu |}).
          assert (Hkinv_pu : KernelInv [[]] kd_pu).
          { constructor; cbn [kd_core kd_heur kd_db kd_watch kd_occ kd_ext].
            - exact Hcwf_s.
            - rewrite Hmv_s; exact Hhwf_s.
            - rewrite Hmv_s; exact Hdb_s.
            - rewrite Hmv_s; exact Hwwf_s.
            - rewrite Hmv_s Hdcc_s Hdlc_s; exact Howf0.
            - rewrite Hmv_s; exact Hewf_s.
            - constructor; cbn [kd_core]; [intros _; exact unsat_singleton_nil | rewrite Hcu_t; discriminate]. }
          assert (Hidle_pu2 : IncIdleInv F_Added C_pending CB_pending idt_pu2).
          { exact (Build_IncIdleInv F_Added C_pending CB_pending idt_pu2
              Hkinv_pu
              (fun _ => Hcu_t)
              ltac:(unfold idt_pu2, kd_pu; simpl; intros Hbad; congruence)
              ltac:(unfold idt_pu2, kd_pu, ic_pu; simpl; rewrite Hmv_s; destruct Hctrl0; constructor; simpl; [assumption | lia])
              ltac:(unfold idt_pu2, kd_pu; simpl; rewrite Hmv_s; exact Horig_s)
              ltac:(unfold idt_pu2, kd_pu; simpl; rewrite Hmv_s; exact Hprot_s)
              ltac:(unfold idt_pu2, kd_pu; simpl; rewrite Hmv_s; exact Hqry0)
              ltac:(unfold idt_pu2, kd_pu; simpl; rewrite Hmv_s; exact Hscr0)
              (conj (fun _ => Huns_added) (fun Hbad : true = false => False_ind _ (Bool.diff_true_false Hbad)))
              (iii_abuf_sem _ _ _ _ Hidle)
              (iii_cbld_sem _ _ _ _ Hidle)
              (fun Hbad : true = false => False_ind _ (Bool.diff_true_false Hbad))). }
          iEval (rewrite -Hmv_s) in "Hcm".
          iAssert (coreR kp 1 c_s) with "[Hcm Hcu Hcore_r]" as "Hcore";
            [unfold coreR; iSplitL "Hcm"; [iExact "Hcm"|]; iSplitL "Hcu"; [iExact "Hcu"|]; iExact "Hcore_r"|].
          unfold PostQ_rs.
          iApply ("HQ" $! rp idt_pu2
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp").
          -- simpl; exact (conj Hmv_s (conj Hlv_s (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                      (conj eq_refl (or_introl (conj eq_refl (conj Hcu_t Hidle_pu2)))))))))))))))))))).
          -- unfold inc_rawR.
             iSplitL "Hst"; [iExact "Hst"|].
             iSplitL "Hk Hvc Hpu Hac Hal";
               [unfold incCtrlR;
                iSplitL "Hk";  [iExact "Hk"|];
                iSplitL "Hvc"; [iExact "Hvc"|];
                iSplitL "Hpu"; [iExact "Hpu"|];
                iSplitL "Hac"; [iExact "Hac"|];
                iExact "Hal"|].
             iSplitL "Horig"; [iExact "Horig"|].
             iSplitL "Hprot"; [iExact "Hprot"|].
             iSplitL "Hqry";  [iExact "Hqry"|].
             iSplitL "Hscr";  [iExact "Hscr"|].
             unfold kernel_rawR.
             iSplitL "Hkst";   [iExact "Hkst"|].
             iSplitL "Hcore";  [iExact "Hcore"|].
             iSplitL "Hheur";  [iExact "Hheur"|].
             iSplitL "Hdb";    [iExact "Hdb"|].
             iSplitL "Hwatch"; [iExact "Hwatch"|].
             iSplitL "Hocc";   [iExact "Hocc"|].
             iExact "Hext".
  Qed.

End IncRestoreAndSyncMethod.



