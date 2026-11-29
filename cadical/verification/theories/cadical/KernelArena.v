(*
 * Layer 3 Foundation: Concrete Flat-Arena Heap Representation, Global Invariants,
 *                     AST Extractions, and Layer-1 Bridge (`KernelArena.v`)
 *
 * Owns ALL 25 scalar fields and ALL 34 flat `int *` heap arrays of
 * `CaDiCaL::CdclKernel` (partitioned into 6 separation-logic sub-bundles for
 * O(1) framing), connects them to Layer 0 (`SatModel`, `CdclModel`,
 * `InprocessingModel`, `TerminationModel`) and Layer 1 (`InprocCdclSolverRep`),
 * and extracts all 37 `CdclKernel` method ASTs directly from
 * `cadical_core_cpp.source` via machine-checked `vm_compute` identities.
 *)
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
From CaDiCaLVerif.cadical Require Import BrickTac.

Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Pure List Subslice & Flat Arena Mathematical Helpers                *)
(* ========================================================================== *)

Definition z_nth (xs : list Z) (i : Z) (def : Z) : Z :=
  default def (xs !! Z.to_nat i).

Definition z_slice (xs : list Z) (off len : Z) : list Z :=
  take (Z.to_nat len) (drop (Z.to_nat off) xs).

Lemma z_slice_length (xs : list Z) (off len : Z) :
  0 <= off -> 0 <= len ->
  off + len <= Z.of_nat (length xs) ->
  length (z_slice xs off len) = Z.to_nat len.
Proof.
  intros Hoff Hlen Hle.
  unfold z_slice.
  rewrite length_take length_drop. lia.
Qed.

Lemma z_slice_0 (xs : list Z) (off : Z) :
  z_slice xs off 0 = [].
Proof. unfold z_slice. simpl. reflexivity. Qed.

Lemma z_slice_snoc (xs : list Z) (off len z : Z) :
  0 <= off -> 0 <= len ->
  xs !! Z.to_nat (off + len) = Some z ->
  z_slice xs off (len + 1) = z_slice xs off len ++ [z].
Proof.
  intros Hoff Hlen Hlook.
  unfold z_slice.
  replace (Z.to_nat (len + 1)) with (S (Z.to_nat len)) by lia.
  assert (Hdrop : drop (Z.to_nat off) xs !! Z.to_nat len = Some z).
  { rewrite lookup_drop.
    replace (Z.to_nat off + Z.to_nat len)%nat with (Z.to_nat (off + len)) by lia.
    exact Hlook. }
  exact (take_S_r (drop (Z.to_nat off) xs) (Z.to_nat len) z Hdrop).
Qed.

Lemma In_iff_lookup {A : Type} (xs : list A) (x : A) :
  In x xs <-> exists i : nat, xs !! i = Some x.
Proof.
  induction xs as [|a xs IH]; simpl.
  - split; [contradiction | intros [[|i] H]; discriminate].
  - split.
    + intros [-> | Hin]; [exists 0%nat; reflexivity|].
      apply IH in Hin as [i Hi]. exists (S i). exact Hi.
    + intros [[|i] Hi]; [inversion Hi; left; reflexivity|].
      right. apply IH. exists i. exact Hi.
Qed.

Lemma z_slice_in_lookup (xs : list Z) (off len x : Z) :
  0 <= off -> 0 <= len ->
  In x (z_slice xs off len) ->
  exists k : Z, 0 <= k < len /\ xs !! Z.to_nat (off + k) = Some x.
Proof.
  intros Hoff Hlen Hin.
  apply In_iff_lookup in Hin as [i Hi].
  unfold z_slice in Hi.
  apply lookup_take_Some in Hi as [Hi_drop Hi_lt].
  rewrite lookup_drop in Hi_drop.
  exists (Z.of_nat i). split; [lia|].
  replace (Z.to_nat (off + Z.of_nat i)) with (Z.to_nat off + i)%nat by lia.
  exact Hi_drop.
Qed.

Lemma lookup_in_z_slice (xs : list Z) (off len k x : Z) :
  0 <= off -> 0 <= k < len ->
  xs !! Z.to_nat (off + k) = Some x ->
  In x (z_slice xs off len).
Proof.
  intros Hoff Hk Hlook.
  apply In_iff_lookup.
  exists (Z.to_nat k).
  unfold z_slice.
  rewrite lookup_take_lt; [|lia].
  rewrite lookup_drop.
  replace (Z.to_nat off + Z.to_nat k)%nat with (Z.to_nat (off + k)) by lia.
  exact Hlook.
Qed.

Lemma z_slice_insert_outside (xs : list Z) (off len idx v : Z) :
  0 <= off -> 0 <= len -> 0 <= idx ->
  (idx < off \/ off + len <= idx) ->
  z_slice (<[Z.to_nat idx := v]> xs) off len = z_slice xs off len.
Proof.
  intros Hoff Hlen Hidx Hout.
  apply list_eq; intros i.
  unfold z_slice.
  destruct (lt_dec i (Z.to_nat len)) as [Hlt | Hge].
  - rewrite !lookup_take_lt; [|lia..].
    rewrite !lookup_drop.
    rewrite list_lookup_insert_ne; [reflexivity | lia].
  - rewrite !lookup_take_ge; [reflexivity | lia..].
Qed.

(* ========================================================================== *)
(** ** 2. Six-Bundle Concrete Flat-Arena State (`KernelData`)                 *)
(* ========================================================================== *)

Record CoreData : Type := mkCoreData {
  kc_max_var         : Z;
  kc_unsat           : bool;
  kc_level           : Z;
  kc_trail_sz        : Z;
  kc_propagated      : Z;
  kc_eliminated_vars : Z;

  p_vals    : ptr;  l_vals    : list Z;
  p_vlevel  : ptr;  l_vlevel  : list Z;
  p_vtrail  : ptr;  l_vtrail  : list Z;
  p_vreason : ptr;  l_vreason : list Z;
  p_vphase  : ptr;  l_vphase  : list Z;
  p_velim   : ptr;  l_velim   : list Z;
  p_trail   : ptr;  l_trail   : list Z;
  p_control : ptr;  l_control : list Z;
}.

Record HeurData : Type := mkHeurData {
  kh_conflicts     : Z;
  kh_restart_idx   : Z;
  kh_next_restart  : Z;
  kh_next_reduce   : Z;
  kh_next_inprobe  : Z;
  kh_restarts_rem  : Z;
  kh_bump_tick     : Z;
  kh_stamp_counter : Z;

  p_vseen  : ptr;  l_vseen  : list Z;
  p_vact   : ptr;  l_vact   : list Z;
  p_lstamp : ptr;  l_lstamp : list Z;
  p_learnt : ptr;  l_learnt : list Z;
}.

Record DbData : Type := mkDbData {
  kdb_num_clauses : Z;
  kdb_clause_cap  : Z;
  kdb_num_lits    : Z;
  kdb_lits_cap    : Z;

  p_cl_off  : ptr;  l_cl_off  : list Z;
  p_cl_len  : ptr;  l_cl_len  : list Z;
  p_cl_red  : ptr;  l_cl_red  : list Z;
  p_cl_garb : ptr;  l_cl_garb : list Z;
  p_cl_glue : ptr;  l_cl_glue : list Z;
  p_cl_pos  : ptr;  l_cl_pos  : list Z;
  p_remap   : ptr;  l_remap   : list Z;
  p_db_lits : ptr;  l_db_lits : list Z;
}.

Record WatchData : Type := mkWatchData {
  kw_num_watches : Z;
  kw_watch_cap   : Z;

  p_whead : ptr;  l_whead : list Z;
  p_wblit : ptr;  l_wblit : list Z;
  p_wcid  : ptr;  l_wcid  : list Z;
  p_wnext : ptr;  l_wnext : list Z;
}.

Record OccData : Type := mkOccData {
  ko_num_occ : Z;

  p_ohead : ptr;  l_ohead : list Z;
  p_ocid  : ptr;  l_ocid  : list Z;
  p_onext : ptr;  l_onext : list Z;
  p_pbuf  : ptr;  l_pbuf  : list Z;
  p_nbuf  : ptr;  l_nbuf  : list Z;
}.

Record ExtData : Type := mkExtData {
  ke_num_ext      : Z;
  ke_ext_cap      : Z;
  ke_num_ext_lits : Z;
  ke_ext_lits_cap : Z;

  p_mvals : ptr;  l_mvals : list Z;
  p_ewits : ptr;  l_ewits : list Z;
  p_eoffs : ptr;  l_eoffs : list Z;
  p_eszs  : ptr;  l_eszs  : list Z;
  p_elits : ptr;  l_elits : list Z;
}.

Record KernelData : Type := mkKernelData {
  kd_core  : CoreData;
  kd_heur  : HeurData;
  kd_db    : DbData;
  kd_watch : WatchData;
  kd_occ   : OccData;
  kd_ext   : ExtData;
}.

(* ========================================================================== *)
(** ** 3. Pure Decoders & Global Solver Invariants (`KernelInv`)              *)
(* ========================================================================== *)

Definition assign_of_core (c : CoreData) : SatModel.partial_assign :=
  fun l =>
    if Z.eqb l 0 then 0
    else if (Z.abs l <=? c.(kc_max_var))
         then z_nth c.(l_vals) (CdclModel.model_lit_index l) 0
         else 0.

Definition elim_of_core (c : CoreData) : SatModel.var -> bool :=
  fun v =>
    if (1 <=? v) && (v <=? c.(kc_max_var))
    then negb (Z.eqb (z_nth c.(l_velim) v 0) 0)
    else false.

Definition vlevel_of_core (c : CoreData) (v : Z) : Z :=
  if (1 <=? v) && (v <=? c.(kc_max_var))
  then z_nth c.(l_vlevel) v 0
  else 0.

Definition vtrail_of_core (c : CoreData) (v : Z) : Z :=
  z_nth c.(l_vtrail) v 0.

Definition vreason_of_core (c : CoreData) (v : Z) : Z :=
  z_nth c.(l_vreason) v (-1).

Definition control_of_core (c : CoreData) (d : Z) : Z :=
  z_nth c.(l_control) d 0.

Definition trail_list (c : CoreData) : list Z :=
  take (Z.to_nat c.(kc_trail_sz)) c.(l_trail).

(** Per-decision-level trail count function `cnt : nat -> nat` feeding
    `TerminationModel.cdcl_rank` and `TerminationModel.solver_fuel`! *)
Definition level_counts_of (c : CoreData) (d : nat) : nat :=
  length (filter (fun lit => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var lit))) d)
                 (trail_list c)).

Definition kernel_cdcl_rank (kd : KernelData) : nat :=
  TerminationModel.cdcl_rank
    (Z.to_nat kd.(kd_core).(kc_max_var))
    (level_counts_of kd.(kd_core)).

Definition kernel_solver_fuel (kd : KernelData) : nat :=
  TerminationModel.solver_fuel
    (Z.to_nat kd.(kd_core).(kc_max_var))
    (Z.to_nat kd.(kd_heur).(kh_restarts_rem))
    (level_counts_of kd.(kd_core)).

(** Clauses in `DbData`: *)
Definition clause_active_b (db : DbData) (cid : Z) : bool :=
  (0 <=? cid) && (cid <? db.(kdb_num_clauses)) &&
  Z.eqb (z_nth db.(l_cl_garb) cid 1) 0.

Definition clause_irred_b (db : DbData) (cid : Z) : bool :=
  clause_active_b db cid && Z.eqb (z_nth db.(l_cl_red) cid 1) 0.

Definition clause_of_db (db : DbData) (cid : Z) : SatModel.clause :=
  z_slice db.(l_db_lits) (z_nth db.(l_cl_off) cid 0) (z_nth db.(l_cl_len) cid 0).

Definition active_irred_cids (db : DbData) : list Z :=
  filter (clause_irred_b db)
         (map Z.of_nat (seq 0 (Z.to_nat db.(kdb_num_clauses)))).

Definition active_irred_clauses (db : DbData) : SatModel.cnf :=
  map (clause_of_db db) (active_irred_cids db).

Definition level0_trail_lits (c : CoreData) : list Z :=
  filter (fun lit => Z.eqb (vlevel_of_core c (SatModel.lit_var lit)) 0)
         (trail_list c).

Definition level0_unit_clauses (c : CoreData) : SatModel.cnf :=
  map (fun u => [u]) (level0_trail_lits c).

(** Current irredundant formula represented by the C++ kernel: *)
Definition F_irred_of (kd : KernelData) : SatModel.cnf :=
  level0_unit_clauses kd.(kd_core) ++ active_irred_clauses kd.(kd_db).

(** Negated decision literals `[-D_1; ...; -D_d]` up to level `d`: *)
Definition neg_decisions_up_to (c : CoreData) (d : Z) : SatModel.clause :=
  map (fun dl => - z_nth c.(l_trail) (control_of_core c (Z.of_nat dl)) 0)
      (seq 1 (Z.to_nat d)).

(** Witness stack entries encoded in `ExtData` (from oldest `0` to newest `num_ext - 1`): *)
Definition ext_entry_at (e : ExtData) (i : Z) : SatModel.lit * SatModel.clause :=
  (z_nth e.(l_ewits) i 1,
   z_slice e.(l_elits) (z_nth e.(l_eoffs) i 0) (z_nth e.(l_eszs) i 0)).

Definition ext_entries_chron (e : ExtData) : list (SatModel.lit * SatModel.clause) :=
  map (ext_entry_at e) (map Z.of_nat (seq 0 (Z.to_nat e.(ke_num_ext)))).

(** `stk_of_ext e` is in LIFO order (newest first), matching `InprocessingModel.extend_stack`! *)
Definition stk_of_ext (e : ExtData) : list (SatModel.lit * SatModel.clause) :=
  rev (ext_entries_chron e).

Definition model_of_ext (N : Z) (e : ExtData) : SatModel.valuation :=
  fun v =>
    if (1 <=? v) && (v <=? N)
    then (0 <=? z_nth e.(l_mvals) v 1)
    else true.

(** Occurrence-list chain decoder matching `while (oid >= 0)` with `g = num_occ`: *)
Fixpoint occ_chain (ocid onext : list Z) (fuel : nat) (oid : Z) : list Z :=
  match fuel with
  | 0%nat => []
  | S f' =>
      if oid <? 0 then []
      else match ocid !! Z.to_nat oid, onext !! Z.to_nat oid with
           | Some c, Some nxt => c :: occ_chain ocid onext f' nxt
           | _, _ => []
           end
  end.

(* ========================================================================== *)
(** ** 4. Well-Formedness & Soundness Predicates per Sub-Bundle               *)
(* ========================================================================== *)

Definition MAX_KERNEL_VARS : Z := 10000000.
Definition MAX_ARENA_CAP   : Z := 500000000.

Record CoreWF (num_clauses : Z) (c : CoreData) : Prop := {
  cwf_vars_bnd  : 0 <= c.(kc_max_var) <= MAX_KERNEL_VARS;
  cwf_lvl_bnd   : 0 <= c.(kc_level) <= c.(kc_max_var);
  cwf_tsz_bnd   : 0 <= c.(kc_trail_sz) <= c.(kc_max_var);
  cwf_prop_bnd  : 0 <= c.(kc_propagated) <= c.(kc_trail_sz);
  cwf_elim_bnd  : 0 <= c.(kc_eliminated_vars) <= c.(kc_max_var);
  cwf_sum_bnd   : c.(kc_trail_sz) + c.(kc_eliminated_vars) <= c.(kc_max_var);

  cwf_len_vals    : Z.of_nat (length c.(l_vals))    = 2 * c.(kc_max_var) + 2;
  cwf_len_vlevel  : Z.of_nat (length c.(l_vlevel))  = c.(kc_max_var) + 1;
  cwf_len_vtrail  : Z.of_nat (length c.(l_vtrail))  = c.(kc_max_var) + 1;
  cwf_len_vreason : Z.of_nat (length c.(l_vreason)) = c.(kc_max_var) + 1;
  cwf_len_vphase  : Z.of_nat (length c.(l_vphase))  = c.(kc_max_var) + 1;
  cwf_len_velim   : Z.of_nat (length c.(l_velim))   = c.(kc_max_var) + 1;
  cwf_len_trail   : Z.of_nat (length c.(l_trail))   = c.(kc_max_var) + 1;
  cwf_len_control : Z.of_nat (length c.(l_control)) = c.(kc_max_var) + 2;

  cwf_ib_vals    : List.Forall int_bound c.(l_vals);
  cwf_ib_vlevel  : List.Forall (fun lv => 0 <= lv <= c.(kc_max_var)) c.(l_vlevel);
  cwf_ib_vtrail  : List.Forall int_bound c.(l_vtrail);
  cwf_ib_vreason : List.Forall (fun r => r = -1 \/ (0 <= r /\ r < num_clauses)) c.(l_vreason);
  cwf_vreason_0  : z_nth c.(l_vreason) 0 (-1) = -1;
  cwf_ib_vphase  : List.Forall (fun ph => ph = -1 \/ ph = 1) c.(l_vphase);
  cwf_ib_velim   : List.Forall (fun el => el = 0 \/ el = 1) c.(l_velim);
  cwf_ib_trail   : List.Forall int_bound c.(l_trail);
  cwf_ib_control : List.Forall (fun ct => 0 <= ct <= c.(kc_max_var)) c.(l_control);

  cwf_vals_sym :
    forall l, CdclModel.valid_lit_n c.(kc_max_var) l ->
      (assign_of_core c l = -1 \/ assign_of_core c l = 0 \/ assign_of_core c l = 1) /\
      assign_of_core c (-l) = - assign_of_core c l;

  cwf_elim_count :
    c.(kc_eliminated_vars) =
      Z.of_nat (length (filter (fun v => elim_of_core c (Z.of_nat v))
                               (seq 1 (Z.to_nat c.(kc_max_var)))));

  cwf_trail_entries :
    forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
      exists lit : Z,
        c.(l_trail) !! Z.to_nat idx = Some lit /\
        CdclModel.valid_lit_n c.(kc_max_var) lit /\
        elim_of_core c (SatModel.lit_var lit) = false /\
        assign_of_core c lit = 1 /\
        vtrail_of_core c (SatModel.lit_var lit) = idx /\
        0 <= vlevel_of_core c (SatModel.lit_var lit) <= c.(kc_level);

  cwf_assigned_on_trail :
    forall v : Z, 1 <= v <= c.(kc_max_var) ->
      assign_of_core c v <> 0 ->
      elim_of_core c v = false /\
      0 <= vtrail_of_core c v < c.(kc_trail_sz) /\
      c.(l_trail) !! Z.to_nat (vtrail_of_core c v) =
        Some (if Z.eqb (assign_of_core c v) 1 then v else -v);

  cwf_unassigned_reason :
    forall v : Z, 1 <= v <= c.(kc_max_var) ->
      (assign_of_core c v = 0 \/ vlevel_of_core c v = 0) ->
      vreason_of_core c v = -1;

  cwf_control_levels :
    forall d : Z, 1 <= d <= c.(kc_level) ->
      0 <= control_of_core c d < c.(kc_trail_sz) /\
      vlevel_of_core c (SatModel.lit_var (z_nth c.(l_trail) (control_of_core c d) 0)) = d /\
      (forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
         (idx < control_of_core c d <->
          vlevel_of_core c (SatModel.lit_var (z_nth c.(l_trail) idx 0)) < d));
}.

Record HeurWF (N : Z) (h : HeurData) : Prop := {
  hwf_confl_bnd : 0 <= h.(kh_conflicts) <= 1000000000;
  hwf_ridx_bnd  : 1 <= h.(kh_restart_idx) <= 100000000;
  hwf_nres_bnd  : 0 <= h.(kh_next_restart) <= 1100000000;
  hwf_nred_bnd  : 0 <= h.(kh_next_reduce) <= 1100000000;
  hwf_ninp_bnd  : 0 <= h.(kh_next_inprobe) <= 1100000000;
  hwf_rrem_bnd  : 0 <= h.(kh_restarts_rem) <= 1000000000;
  hwf_bump_bnd  : 0 <= h.(kh_bump_tick) <= 1000000001;
  hwf_stmp_bnd  : 0 <= h.(kh_stamp_counter) <= 1000000001;

  hwf_len_vseen  : Z.of_nat (length h.(l_vseen))  = N + 1;
  hwf_len_vact   : Z.of_nat (length h.(l_vact))   = N + 1;
  hwf_len_lstamp : Z.of_nat (length h.(l_lstamp)) = N + 1;
  hwf_len_learnt : Z.of_nat (length h.(l_learnt)) = N + 2;

  hwf_vseen_zero : List.Forall (eq 0) h.(l_vseen);
  hwf_ib_vact    : List.Forall (fun a => 0 <= a <= 1000000001) h.(l_vact);
  hwf_ib_lstamp  : List.Forall int_bound h.(l_lstamp);
  hwf_ib_learnt  : List.Forall int_bound h.(l_learnt);
}.

Record DbWF (N : Z) (elim_fn : SatModel.var -> bool) (db : DbData) : Prop := {
  dbwf_cnt_bnd  : 0 <= db.(kdb_num_clauses) <= db.(kdb_clause_cap);
  dbwf_ccap_bnd : db.(kdb_clause_cap) <= MAX_ARENA_CAP;
  dbwf_lcnt_bnd : 0 <= db.(kdb_num_lits) <= db.(kdb_lits_cap);
  dbwf_lcap_bnd : db.(kdb_lits_cap) <= MAX_ARENA_CAP;

  dbwf_len_off  : Z.of_nat (length db.(l_cl_off))  = db.(kdb_clause_cap);
  dbwf_len_len  : Z.of_nat (length db.(l_cl_len))  = db.(kdb_clause_cap);
  dbwf_len_red  : Z.of_nat (length db.(l_cl_red))  = db.(kdb_clause_cap);
  dbwf_len_garb : Z.of_nat (length db.(l_cl_garb)) = db.(kdb_clause_cap);
  dbwf_len_glue : Z.of_nat (length db.(l_cl_glue)) = db.(kdb_clause_cap);
  dbwf_len_pos  : Z.of_nat (length db.(l_cl_pos))  = db.(kdb_clause_cap);
  dbwf_len_rem  : Z.of_nat (length db.(l_remap))   = db.(kdb_clause_cap);
  dbwf_len_lits : Z.of_nat (length db.(l_db_lits)) = db.(kdb_lits_cap);

  dbwf_ib_off  : List.Forall int_bound db.(l_cl_off);
  dbwf_ib_len  : List.Forall int_bound db.(l_cl_len);
  dbwf_ib_red  : List.Forall int_bound db.(l_cl_red);
  dbwf_ib_garb : List.Forall int_bound db.(l_cl_garb);
  dbwf_ib_glue : List.Forall int_bound db.(l_cl_glue);
  dbwf_ib_pos  : List.Forall int_bound db.(l_cl_pos);
  dbwf_ib_rem  : List.Forall int_bound db.(l_remap);
  dbwf_ib_lits : List.Forall int_bound db.(l_db_lits);

  dbwf_active :
    forall cid : Z, 0 <= cid < db.(kdb_num_clauses) ->
      z_nth db.(l_cl_garb) cid 1 = 0 ->
      let off := z_nth db.(l_cl_off) cid 0 in
      let len := z_nth db.(l_cl_len) cid 0 in
      0 <= off /\
      2 <= len <= N + 1 /\
      off + len <= db.(kdb_num_lits) /\
      List.Forall (fun l => CdclModel.valid_lit_n N l /\
                            elim_fn (SatModel.lit_var l) = false)
                  (clause_of_db db cid);

  dbwf_disjoint :
    forall c1 c2 : Z,
      0 <= c1 -> c1 < c2 -> c2 < db.(kdb_num_clauses) ->
      z_nth db.(l_cl_garb) c1 1 = 0 ->
      z_nth db.(l_cl_garb) c2 1 = 0 ->
      z_nth db.(l_cl_off) c1 0 + z_nth db.(l_cl_len) c1 0 <=
      z_nth db.(l_cl_off) c2 0;
}.

Record WatchWF (N num_clauses : Z) (w : WatchData) : Prop := {
  wwf_cnt_bnd : 0 <= w.(kw_num_watches) <= w.(kw_watch_cap);
  wwf_cap_bnd : w.(kw_watch_cap) <= 2 * MAX_ARENA_CAP + 4;

  wwf_len_head : Z.of_nat (length w.(l_whead)) = 2 * N + 2;
  wwf_len_blit : Z.of_nat (length w.(l_wblit)) = w.(kw_watch_cap);
  wwf_len_cid  : Z.of_nat (length w.(l_wcid))  = w.(kw_watch_cap);
  wwf_len_next : Z.of_nat (length w.(l_wnext)) = w.(kw_watch_cap);

  wwf_ib_head : List.Forall int_bound w.(l_whead);
  wwf_ib_blit : List.Forall int_bound w.(l_wblit);
  wwf_ib_cid  : List.Forall int_bound w.(l_wcid);
  wwf_ib_next : List.Forall int_bound w.(l_wnext);

  wwf_head_rng :
    forall s : Z, 0 <= s < 2 * N ->
      -1 <= z_nth w.(l_whead) s (-1) < w.(kw_num_watches);
  wwf_node_rng :
    forall wid : Z, 0 <= wid < w.(kw_num_watches) ->
      CdclModel.valid_lit_n N (z_nth w.(l_wblit) wid 1) /\
      0 <= z_nth w.(l_wcid) wid 0 < num_clauses /\
      -1 <= z_nth w.(l_wnext) wid (-1) < w.(kw_num_watches);
}.

Record OccWF (N clause_cap lits_cap : Z) (o : OccData) : Prop := {
  owf_cnt_bnd : 0 <= o.(ko_num_occ) <= lits_cap;

  owf_len_head : Z.of_nat (length o.(l_ohead)) = 2 * N + 2;
  owf_len_cid  : Z.of_nat (length o.(l_ocid))  = lits_cap;
  owf_len_next : Z.of_nat (length o.(l_onext)) = lits_cap;
  owf_len_pbuf : Z.of_nat (length o.(l_pbuf))  = clause_cap;
  owf_len_nbuf : Z.of_nat (length o.(l_nbuf))  = clause_cap;

  owf_ib_head : List.Forall int_bound o.(l_ohead);
  owf_ib_cid  : List.Forall int_bound o.(l_ocid);
  owf_ib_next : List.Forall int_bound o.(l_onext);
  owf_ib_pbuf : List.Forall int_bound o.(l_pbuf);
  owf_ib_nbuf : List.Forall int_bound o.(l_nbuf);
}.

(** Strengthened occurrence-list invariant established by `build_irred_occ()`: *)
Record OccActiveWF (N num_clauses : Z) (o : OccData) : Prop := {
  oawf_head_rng :
    forall s : Z, 0 <= s < 2 * N ->
      -1 <= z_nth o.(l_ohead) s (-1) < o.(ko_num_occ);
  oawf_node_rng :
    forall oid : Z, 0 <= oid < o.(ko_num_occ) ->
      0 <= z_nth o.(l_ocid) oid 0 < num_clauses /\
      -1 <= z_nth o.(l_onext) oid (-1) < oid;
}.

Record ExtWF (N : Z) (e : ExtData) : Prop := {
  ewf_cnt_bnd  : 0 <= e.(ke_num_ext) <= e.(ke_ext_cap);
  ewf_ecap_bnd : e.(ke_ext_cap) <= MAX_ARENA_CAP;
  ewf_lcnt_bnd : 0 <= e.(ke_num_ext_lits) <= e.(ke_ext_lits_cap);
  ewf_lcap_bnd : e.(ke_ext_lits_cap) <= MAX_ARENA_CAP;

  ewf_len_mvals : Z.of_nat (length e.(l_mvals)) = N + 1;
  ewf_len_ewits : Z.of_nat (length e.(l_ewits)) = e.(ke_ext_cap);
  ewf_len_eoffs : Z.of_nat (length e.(l_eoffs)) = e.(ke_ext_cap);
  ewf_len_eszs  : Z.of_nat (length e.(l_eszs))  = e.(ke_ext_cap);
  ewf_len_elits : Z.of_nat (length e.(l_elits)) = e.(ke_ext_lits_cap);

  ewf_ib_mvals :
    (exists z0, e.(l_mvals) !! 0%nat = Some z0 /\ int_bound z0) /\
    (forall v : Z, 1 <= v <= N ->
       z_nth e.(l_mvals) v 1 = 1 \/ z_nth e.(l_mvals) v 1 = -1);
  ewf_ib_ewits : List.Forall int_bound e.(l_ewits);
  ewf_ib_eoffs : List.Forall int_bound e.(l_eoffs);
  ewf_ib_eszs  : List.Forall int_bound e.(l_eszs);
  ewf_ib_elits : List.Forall int_bound e.(l_elits);

  ewf_entries :
    forall i : Z, 0 <= i < e.(ke_num_ext) ->
      let wit := z_nth e.(l_ewits) i 1 in
      let ofs := z_nth e.(l_eoffs) i 0 in
      let sz  := z_nth e.(l_eszs)  i 0 in
      CdclModel.valid_lit_n N wit /\
      0 <= ofs /\
      0 <= sz <= N + 2 /\
      ofs + sz <= e.(ke_num_ext_lits) /\
      List.Forall (CdclModel.valid_lit_n N) (z_slice e.(l_elits) ofs sz);
}.

(** Trail reason & entailment invariant: *)
Definition ReasonInv (kd : KernelData) : Prop :=
  let c  := kd.(kd_core) in
  let db := kd.(kd_db) in
  forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
    let lit := z_nth c.(l_trail) idx 0 in
    let v   := SatModel.lit_var lit in
    let d   := vlevel_of_core c v in
    0 < d ->
    let rcid := vreason_of_core c v in
    if 0 <=? rcid then
      0 <= rcid < db.(kdb_num_clauses) /\
      z_nth db.(l_cl_garb) rcid 1 = 0 /\
      In lit (clause_of_db db rcid) /\
      (forall q : Z, In q (clause_of_db db rcid) -> q <> lit ->
         assign_of_core c q = -1 /\
         vtrail_of_core c (SatModel.lit_var q) < idx)
    else
      idx = control_of_core c d \/
      SatModel.entails (F_irred_of kd) (lit :: neg_decisions_up_to c d).

(** Semantic global solver invariant on `KernelData`: *)
Record KernelSemInv (F_orig : SatModel.cnf) (kd : KernelData) : Prop := {
  ksi_unsat :
    kd.(kd_core).(kc_unsat) = true ->
    SatModel.unsatisfiable F_orig;
  ksi_active :
    kd.(kd_core).(kc_unsat) = false ->
    InprocessingModel.PreInprocInv F_orig (F_irred_of kd) (stk_of_ext kd.(kd_ext)) /\
    (forall cid : Z, 0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
       z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
       SatModel.entails (F_irred_of kd) (clause_of_db kd.(kd_db) cid)) /\
    ReasonInv kd;
}.

(** Master concrete solver invariant `KernelInv F_orig kd`: *)
Record KernelInv (F_orig : SatModel.cnf) (kd : KernelData) : Prop := {
  kinv_core  : CoreWF kd.(kd_db).(kdb_num_clauses) kd.(kd_core);
  kinv_heur  : HeurWF kd.(kd_core).(kc_max_var) kd.(kd_heur);
  kinv_db    : DbWF kd.(kd_core).(kc_max_var) (elim_of_core kd.(kd_core)) kd.(kd_db);
  kinv_watch : WatchWF kd.(kd_core).(kc_max_var) kd.(kd_db).(kdb_num_clauses) kd.(kd_watch);
  kinv_occ   : OccWF kd.(kd_core).(kc_max_var) kd.(kd_db).(kdb_clause_cap)
                     kd.(kd_db).(kdb_lits_cap) kd.(kd_occ);
  kinv_ext   : ExtWF kd.(kd_core).(kc_max_var) kd.(kd_ext);
  kinv_sem   : KernelSemInv F_orig kd;
}.

(* ========================================================================== *)
(** ** 5. Key Pure Lemmas on `CoreWF`, Trail Counting, & Terminal Soundness   *)
(* ========================================================================== *)

Lemma cwf_all_assigned_total (num_clauses : Z) (c : CoreData) :
  CoreWF num_clauses c ->
  c.(kc_trail_sz) + c.(kc_eliminated_vars) = c.(kc_max_var) ->
  forall v : Z, 1 <= v <= c.(kc_max_var) ->
    elim_of_core c v = false -> assign_of_core c v <> 0.
Proof.
  intros Hwf Hsum.
  set (N := Z.to_nat c.(kc_max_var)).
  (* Partition `seq 1 N` into eliminated, assigned-on-trail, and unassigned-active *)
  assert (Hnodup_seq : NoDup (seq 1 N)) by apply seq_NoDup.
  (* Map each `0 <= idx < kc_trail_sz` to `Z.to_nat (lit_var trail[idx])` in `seq 1 N` *)
  set (t_vars := map (fun i => Z.to_nat (SatModel.lit_var (z_nth c.(l_trail) (Z.of_nat i) 0)))
                     (seq 0 (Z.to_nat c.(kc_trail_sz)))).
  set (e_vars := filter (fun vn => elim_of_core c (Z.of_nat vn)) (seq 1 N)).
  assert (Hnodup_t : NoDup t_vars).
  { unfold t_vars.
    clear -Hwf.
    assert (Hinj : forall i j,
      (i < Z.to_nat c.(kc_trail_sz))%nat ->
      (j < Z.to_nat c.(kc_trail_sz))%nat ->
      Z.to_nat (SatModel.lit_var (z_nth c.(l_trail) (Z.of_nat i) 0)) =
      Z.to_nat (SatModel.lit_var (z_nth c.(l_trail) (Z.of_nat j) 0)) ->
      i = j).
    { intros i j Hi Hj Heq.
      destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
        as [li [Hli [Hvli [_ [_ [Hti _]]]]]].
      destruct (cwf_trail_entries _ _ Hwf (Z.of_nat j) ltac:(lia))
        as [lj [Hlj [Hvlj [_ [_ [Htj _]]]]]].
      unfold z_nth in Heq.
      replace (Z.to_nat (Z.of_nat i)) with i in * by lia.
      replace (Z.to_nat (Z.of_nat j)) with j in * by lia.
      rewrite Hli Hlj /= in Heq.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvi.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvlj) as Hvj.
      assert (Hveq : SatModel.lit_var li = SatModel.lit_var lj) by lia.
      rewrite Hveq Htj in Hti. lia. }
    assert (Hgen : forall k ofs,
      (ofs + k <= Z.to_nat c.(kc_trail_sz))%nat ->
      NoDup (map (fun i => Z.to_nat (SatModel.lit_var (z_nth c.(l_trail) (Z.of_nat i) 0)))
                 (seq ofs k))).
    { induction k as [|k IH]; intros ofs Hle; simpl; [constructor|].
      constructor.
      - intros Hin. apply in_map_iff in Hin as [j [Heq Hj]].
        apply in_seq in Hj.
        pose proof (Hinj j ofs ltac:(lia) ltac:(lia) Heq). lia.
      - apply IH; lia. }
    apply Hgen; lia. }
  assert (Hnodup_e : NoDup e_vars).
  { unfold e_vars. clear -Hnodup_seq.
    induction Hnodup_seq as [|a xs Hna Hnd IH]; simpl; [constructor|].
    destruct (elim_of_core c (Z.of_nat a)); [|exact IH].
    constructor; [intros Hin; apply filter_In in Hin as [Hin _]; exact (Hna Hin) | exact IH]. }
  assert (Hdisj : forall x, In x t_vars -> In x e_vars -> False).
  { intros x Hxt Hxe.
    apply in_map_iff in Hxt as [i [<- Hi]].
    apply in_seq in Hi.
    apply filter_In in Hxe as [_ Hxe].
    destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
      as [li [Hli [Hvli [Heli _]]]].
    unfold z_nth in Hxe.
    replace (Z.to_nat (Z.of_nat i)) with i in * by lia.
    rewrite Hli /= in Hxe.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvi.
    replace (Z.of_nat (Z.to_nat (SatModel.lit_var li))) with (SatModel.lit_var li) in Hxe by lia.
    congruence. }
  intros v Hv Helim Hvaz.
  set (vn := Z.to_nat v).
  assert (Hvn_not_t : ~ In vn t_vars).
  { intros Hin. apply in_map_iff in Hin as [i [Heq Hi]].
    apply in_seq in Hi.
    destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
      as [li [Hli [Hvli [_ [Hali _]]]]].
    unfold z_nth in Heq.
    replace (Z.to_nat (Z.of_nat i)) with i in * by lia.
    rewrite Hli /= in Heq.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvi.
    assert (Hveq : SatModel.lit_var li = v) by lia.
    destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsym].
    unfold SatModel.lit_var in Hveq.
    destruct (Z_lt_ge_dec 0 li); [replace li with v in Hali by lia; congruence |
      replace (-li) with v in Hsym by lia; rewrite Hali in Hsym; lia]. }
  assert (Hvn_not_e : ~ In vn e_vars).
  { intros Hin. apply filter_In in Hin as [_ He].
    replace (Z.of_nat vn) with v in He by lia. congruence. }
  assert (Hnodup_all : NoDup (vn :: t_vars ++ e_vars)).
  { constructor.
    - intros Hin. apply in_app_or in Hin as [Ht | He]; auto.
    - clear -Hnodup_t Hnodup_e Hdisj.
      induction t_vars as [|a ts IH]; simpl; [exact Hnodup_e|].
      inversion Hnodup_t as [| ? ? Hna Hnd]; subst.
      constructor.
      + intros Hin. apply in_app_or in Hin as [Ht | He];
          [exact (Hna Ht) | exact (Hdisj a (or_introl eq_refl) He)].
      + apply IH; [exact Hnd | intros x Hx; exact (Hdisj x (or_intror Hx))]. }
  assert (Hincl : incl (vn :: t_vars ++ e_vars) (seq 1 N)).
  { intros x [<- | Hx].
    - apply in_seq. unfold vn, N. lia.
    - apply in_app_or in Hx as [Ht | He].
      + apply in_map_iff in Ht as [i [<- Hi]].
        apply in_seq in Hi.
        destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
          as [li [Hli [Hvli _]]].
        unfold z_nth; rewrite !Nat2Z.id in Hli |- *; rewrite Hli /=.
        pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
        apply in_seq. unfold N. lia.
      + apply filter_In in He as [Hs _]. exact Hs. }
  pose proof (NoDup_incl_length Hnodup_all Hincl) as Hlen.
  simpl in Hlen. rewrite length_app in Hlen.
  unfold t_vars in Hlen; rewrite length_map length_seq in Hlen.
  pose proof (cwf_elim_count _ _ Hwf) as Hec.
  fold N e_vars in Hec.
  rewrite length_seq in Hlen.
  pose proof (cwf_tsz_bnd _ _ Hwf).
  pose proof (cwf_elim_bnd _ _ Hwf).
  pose proof (cwf_vars_bnd _ _ Hwf).
  unfold N in Hlen. lia.
Qed.

(* ========================================================================== *)
(** ** 6. BRiCk Separation-Logic Sub-Bundles (`coreR` .. `extR`)              *)
(* ========================================================================== *)

Section KernelHeap.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Definition kernel_cls : globname := "CaDiCaL::CdclKernel"%cpp_name.

  Definition int_arrR (q : Qp) (p : ptr) (xs : list Z) : mpred :=
    p |-> arrayR Tint (fun z => primR Tint q$m (Vint z)) xs.

  Definition coreR (this : ptr) (q : Qp) (c : CoreData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "max_var"))         |-> primR Tint q$m (Vint c.(kc_max_var)) **
    this ,, _field (Field kernel_cls (field_name.Id "unsat"))           |-> primR Tbool q$m (Vbool c.(kc_unsat)) **
    this ,, _field (Field kernel_cls (field_name.Id "level"))           |-> primR Tint q$m (Vint c.(kc_level)) **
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

  Definition heurR (this : ptr) (q : Qp) (h : HeurData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "conflicts"))     |-> primR Tint q$m (Vint h.(kh_conflicts)) **
    this ,, _field (Field kernel_cls (field_name.Id "restart_idx"))   |-> primR Tint q$m (Vint h.(kh_restart_idx)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_restart"))  |-> primR Tint q$m (Vint h.(kh_next_restart)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_reduce"))   |-> primR Tint q$m (Vint h.(kh_next_reduce)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_inprobe"))  |-> primR Tint q$m (Vint h.(kh_next_inprobe)) **
    this ,, _field (Field kernel_cls (field_name.Id "restarts_rem"))  |-> primR Tint q$m (Vint h.(kh_restarts_rem)) **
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

  Definition dbR (this : ptr) (q : Qp) (db : DbData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint q$m (Vint db.(kdb_num_clauses)) **
    this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint q$m (Vint db.(kdb_clause_cap)) **
    this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint q$m (Vint db.(kdb_num_lits)) **
    this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint q$m (Vint db.(kdb_lits_cap)) **
    this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) q$m (Vptr db.(p_cl_off)) **
    this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) q$m (Vptr db.(p_cl_len)) **
    this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) q$m (Vptr db.(p_cl_red)) **
    this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) q$m (Vptr db.(p_cl_garb)) **
    this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) q$m (Vptr db.(p_cl_glue)) **
    this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) q$m (Vptr db.(p_cl_pos)) **
    this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) q$m (Vptr db.(p_remap)) **
    this ,, _field (Field kernel_cls (field_name.Id "db_lits"))     |-> primR (Tptr Tint) q$m (Vptr db.(p_db_lits)) **
    int_arrR q db.(p_cl_off)  db.(l_cl_off) **
    int_arrR q db.(p_cl_len)  db.(l_cl_len) **
    int_arrR q db.(p_cl_red)  db.(l_cl_red) **
    int_arrR q db.(p_cl_garb) db.(l_cl_garb) **
    int_arrR q db.(p_cl_glue) db.(l_cl_glue) **
    int_arrR q db.(p_cl_pos)  db.(l_cl_pos) **
    int_arrR q db.(p_remap)   db.(l_remap) **
    int_arrR q db.(p_db_lits) db.(l_db_lits).

  Definition watchR (this : ptr) (q : Qp) (w : WatchData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "num_watches")) |-> primR Tint q$m (Vint w.(kw_num_watches)) **
    this ,, _field (Field kernel_cls (field_name.Id "watch_cap"))   |-> primR Tint q$m (Vint w.(kw_watch_cap)) **
    this ,, _field (Field kernel_cls (field_name.Id "watch_head"))  |-> primR (Tptr Tint) q$m (Vptr w.(p_whead)) **
    this ,, _field (Field kernel_cls (field_name.Id "watch_blit"))  |-> primR (Tptr Tint) q$m (Vptr w.(p_wblit)) **
    this ,, _field (Field kernel_cls (field_name.Id "watch_cid"))   |-> primR (Tptr Tint) q$m (Vptr w.(p_wcid)) **
    this ,, _field (Field kernel_cls (field_name.Id "watch_next"))  |-> primR (Tptr Tint) q$m (Vptr w.(p_wnext)) **
    int_arrR q w.(p_whead) w.(l_whead) **
    int_arrR q w.(p_wblit) w.(l_wblit) **
    int_arrR q w.(p_wcid)  w.(l_wcid) **
    int_arrR q w.(p_wnext) w.(l_wnext).

  Definition occR (this : ptr) (q : Qp) (o : OccData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint q$m (Vint o.(ko_num_occ)) **
    this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) q$m (Vptr o.(p_ohead)) **
    this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) q$m (Vptr o.(p_ocid)) **
    this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) q$m (Vptr o.(p_onext)) **
    this ,, _field (Field kernel_cls (field_name.Id "pos_buf"))  |-> primR (Tptr Tint) q$m (Vptr o.(p_pbuf)) **
    this ,, _field (Field kernel_cls (field_name.Id "neg_buf"))  |-> primR (Tptr Tint) q$m (Vptr o.(p_nbuf)) **
    int_arrR q o.(p_ohead) o.(l_ohead) **
    int_arrR q o.(p_ocid)  o.(l_ocid) **
    int_arrR q o.(p_onext) o.(l_onext) **
    int_arrR q o.(p_pbuf)  o.(l_pbuf) **
    int_arrR q o.(p_nbuf)  o.(l_nbuf).

  Definition extR (this : ptr) (q : Qp) (e : ExtData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint q$m (Vint e.(ke_num_ext)) **
    this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint q$m (Vint e.(ke_ext_cap)) **
    this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint q$m (Vint e.(ke_num_ext_lits)) **
    this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint q$m (Vint e.(ke_ext_lits_cap)) **
    this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) q$m (Vptr e.(p_mvals)) **
    this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) q$m (Vptr e.(p_ewits)) **
    this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) q$m (Vptr e.(p_eoffs)) **
    this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) q$m (Vptr e.(p_eszs)) **
    this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) q$m (Vptr e.(p_elits)) **
    int_arrR q e.(p_mvals) e.(l_mvals) **
    int_arrR q e.(p_ewits) e.(l_ewits) **
    int_arrR q e.(p_eoffs) e.(l_eoffs) **
    int_arrR q e.(p_eszs)  e.(l_eszs) **
    int_arrR q e.(p_elits) e.(l_elits).

  Definition kernel_rawR (this : ptr) (q : Qp) (kd : KernelData) : mpred :=
    this |-> structR kernel_cls q$m **
    coreR  this q kd.(kd_core) **
    heurR  this q kd.(kd_heur) **
    dbR    this q kd.(kd_db) **
    watchR this q kd.(kd_watch) **
    occR   this q kd.(kd_occ) **
    extR   this q kd.(kd_ext).

  Definition kernel_stateR (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (kd : KernelData) : mpred :=
    kernel_rawR this q kd ** [| KernelInv F_orig kd |].

  #[global] Instance int_arrR_timeless q p xs : Timeless (int_arrR q p xs).
  Proof. unfold int_arrR; apply _. Qed.

  #[global] Instance coreR_timeless this q c : Timeless (coreR this q c).
  Proof. unfold coreR; apply _. Qed.

  #[global] Instance heurR_timeless this q h : Timeless (heurR this q h).
  Proof. unfold heurR; apply _. Qed.

  #[global] Instance dbR_timeless this q db : Timeless (dbR this q db).
  Proof. unfold dbR; apply _. Qed.

  #[global] Instance watchR_timeless this q w : Timeless (watchR this q w).
  Proof. unfold watchR; apply _. Qed.

  #[global] Instance occR_timeless this q o : Timeless (occR this q o).
  Proof. unfold occR; apply _. Qed.

  #[global] Instance extR_timeless this q e : Timeless (extR this q e).
  Proof. unfold extR; apply _. Qed.

  #[global] Instance kernel_rawR_timeless this q kd : Timeless (kernel_rawR this q kd).
  Proof. unfold kernel_rawR; apply _. Qed.

  #[global] Instance kernel_stateR_timeless this q F_orig kd :
    Timeless (kernel_stateR this q F_orig kd).
  Proof. unfold kernel_stateR; apply _. Qed.

  (* ======================================================================== *)
  (** ** 7. Layer-1 `InprocCdclSolverRep` Instance & Terminal Bridges         *)
  (* ======================================================================== *)

  (** Tie abstract Layer-1 `(S, stk, elim_set, M_ext)` to concrete `kd : KernelData`: *)
  Definition KernelMatchesAbstract
      (F_orig : SatModel.cnf)
      (S : CdclModel.SolverState)
      (stk : list (SatModel.lit * SatModel.clause))
      (elim_set : SatModel.var -> bool)
      (M_ext : SatModel.valuation)
      (kd : KernelData) : Prop :=
    let c := kd.(kd_core) in
    let N := c.(kc_max_var) in
    InprocessingModel.ExtendedSolverInv F_orig S stk elim_set /\
    S.(CdclModel.st_num_vars) = N /\
    S.(CdclModel.st_unsat) = c.(kc_unsat) /\
    S.(CdclModel.st_level) = c.(kc_level) /\
    (forall l, CdclModel.valid_lit_n N l ->
       S.(CdclModel.st_assign) l = assign_of_core c l) /\
    stk = stk_of_ext kd.(kd_ext) /\
    (forall v, 1 <= v <= N -> elim_set v = elim_of_core c v) /\
    (forall v, 1 <= v <= N -> M_ext v = model_of_ext N kd.(kd_ext) v).

  Definition cadical_inproc_kernelR (q : Qp)
      (F_orig : SatModel.cnf)
      (S : CdclModel.SolverState)
      (stk : list (SatModel.lit * SatModel.clause))
      (elim_set : SatModel.var -> bool)
      (M_ext : SatModel.valuation) : Rep :=
    Exists kd : KernelData,
      as_Rep (fun this => kernel_stateR this q F_orig kd) **
      [| KernelMatchesAbstract F_orig S stk elim_set M_ext kd |].

  Lemma cadical_inproc_kernelR_inv (p : ptr) q F_orig S stk elim_set M_ext :
    p |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext |--
    [| InprocessingModel.ExtendedSolverInv F_orig S stk elim_set |].
  Proof.
    unfold cadical_inproc_kernelR.
    rewrite _at_exists. iDestruct 1 as (kd) "H".
    iEval (rewrite _at_sep _at_as_Rep _at_only_provable) in "H".
    iDestruct "H" as "[_ %Hm]".
    iPureIntro. exact (proj1 Hm).
  Qed.

  Lemma cadical_inproc_kernelR_timeless (p : ptr) q F_orig S stk elim_set M_ext :
    Timeless (p |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext).
  Proof.
    unfold cadical_inproc_kernelR.
    rewrite _at_exists; apply bi.exist_timeless => kd.
    rewrite _at_sep _at_as_Rep _at_only_provable. apply _.
  Qed.

  #[global] Instance cadical_inproc_solver_rep : InprocCdclSolverRep := {|
    inproc_solver_ty        := kernel_cls;
    inproc_solverR          := cadical_inproc_kernelR;
    inproc_solverR_inv      := cadical_inproc_kernelR_inv;
    inproc_solverR_timeless := cadical_inproc_kernelR_timeless;
  |}.

  Lemma cadical_inproc_kernelR_to_stateR (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S : CdclModel.SolverState)
      (stk : list (SatModel.lit * SatModel.clause))
      (elim_set : SatModel.var -> bool)
      (M_ext : SatModel.valuation) :
    this |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext |--
    Exists kd : KernelData,
      kernel_stateR this q F_orig kd **
      [| KernelMatchesAbstract F_orig S stk elim_set M_ext kd |].
  Proof.
    unfold cadical_inproc_kernelR.
    rewrite _at_exists. iDestruct 1 as (kd) "H".
    iEval (rewrite _at_sep _at_as_Rep _at_only_provable) in "H".
    iExists kd. iExact "H".
  Qed.

  (** Helper padding an active clause [cl] that has a non-falsified literal [w]
      (`assign_of_core c w >= 0`) into `w :: w :: cl` so `watched_level_inv`
      holds vacuously (`assign_of_core c w <> -1`) while preserving logical
      equivalence and literal validity! *)
  Fixpoint find_nonfalse_lit (c : CoreData) (cl : SatModel.clause) : SatModel.lit :=
    match cl with
    | [] => 1
    | l :: rest =>
        if 0 <=? assign_of_core c l then l else find_nonfalse_lit c rest
    end.

  Lemma find_nonfalse_lit_spec (c : CoreData) (cl : SatModel.clause) :
    (exists w, In w cl /\ 0 <= assign_of_core c w) ->
    let w0 := find_nonfalse_lit c cl in
    In w0 cl /\ 0 <= assign_of_core c w0.
  Proof.
    induction cl as [|l rest IH]; intros [w [Hin Hge]]; simpl in *.
    - contradiction.
    - destruct (Z.leb_spec 0 (assign_of_core c l)) as [Hl | Hlt].
      + split; [left; reflexivity | exact Hl].
      + destruct Hin as [-> | Hrest]; [lia|].
        destruct (IH (ex_intro _ w (conj Hrest Hge))) as [Hin0 Hge0].
        split; [right; exact Hin0 | exact Hge0].
  Qed.

  Definition pad_nonfalse_clause (c : CoreData) (cl : SatModel.clause) : SatModel.clause :=
    let w := find_nonfalse_lit c cl in
    w :: w :: cl.

  (** Terminal / clean-state bridge 1: UNSAT (`kc_unsat = true` -> `ret = 20`): *)
  Definition unsat_abstract_state (kd : KernelData) : CdclModel.SolverState := {|
    CdclModel.st_num_vars := kd.(kd_core).(kc_max_var);
    CdclModel.st_unsat    := true;
    CdclModel.st_level    := kd.(kd_core).(kc_level);
    CdclModel.st_assign   := assign_of_core kd.(kd_core);
    CdclModel.st_lvl_of   := vlevel_of_core kd.(kd_core);
    CdclModel.st_units    := [];
    CdclModel.st_orig     := [];
    CdclModel.st_learned  := [];
  |}.

  Lemma kernel_inv_unsat_extended (F_orig : SatModel.cnf) (kd : KernelData) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = true ->
    KernelMatchesAbstract F_orig
      (unsat_abstract_state kd)
      (stk_of_ext kd.(kd_ext))
      (elim_of_core kd.(kd_core))
      (model_of_ext kd.(kd_core).(kc_max_var) kd.(kd_ext))
      kd /\
    inproc_solve_post_state F_orig 20
      (unsat_abstract_state kd)
      (stk_of_ext kd.(kd_ext))
      (elim_of_core kd.(kd_core))
      (model_of_ext kd.(kd_core).(kc_max_var) kd.(kd_ext)) /\
    SatModel.unsatisfiable F_orig.
  Proof.
    intros Hinv Huns.
    pose proof (ksi_unsat F_orig kd (kinv_sem F_orig kd Hinv) Huns) as Huns_orig.
    assert (Hesi : InprocessingModel.ExtendedSolverInv F_orig
                     (unsat_abstract_state kd)
                     (stk_of_ext kd.(kd_ext))
                     (elim_of_core kd.(kd_core))).
    { exists [[]].
      split.
      - constructor.
        + intros Hsat; exfalso; exact (Huns_orig Hsat).
        + intros V HV; inversion HV as [| ? ? Hnil _]; inversion Hnil.
      - split.
        + constructor; simpl.
          * intros _ [V HV]. inversion HV as [| ? ? Hnil _]; inversion Hnil.
          * intros Hbad; discriminate.
        + intros Hbad; simpl in Hbad; discriminate. }
    split.
    - unfold KernelMatchesAbstract; simpl.
      refine (conj Hesi (conj eq_refl (conj (eq_sym Huns) (conj eq_refl _)))).
      repeat split; intros; reflexivity.
    - split; [right; exact (conj eq_refl eq_refl) | exact Huns_orig].
  Qed.

  Lemma stateR_unsat_to_inproc_kernelR (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (kd : KernelData) :
    kd.(kd_core).(kc_unsat) = true ->
    kernel_stateR this q F_orig kd |--
    Exists S' stk' elim' M_ext',
      this |-> cadical_inproc_kernelR q F_orig S' stk' elim' M_ext' **
      [| inproc_solve_post_state F_orig 20 S' stk' elim' M_ext' /\
         SatModel.unsatisfiable F_orig |].
  Proof.
    intros Huns.
    iIntros "[Hraw %Hinv]".
    destruct (kernel_inv_unsat_extended F_orig kd Hinv Huns)
      as [Hmatch [Hpost Huns_orig]].
    iExists (unsat_abstract_state kd),
            (stk_of_ext kd.(kd_ext)),
            (elim_of_core kd.(kd_core)),
            (model_of_ext kd.(kd_core).(kc_max_var) kd.(kd_ext)).
    iSplitL "Hraw".
    - unfold cadical_inproc_kernelR, kernel_stateR.
      rewrite _at_exists. iExists kd.
      rewrite _at_sep _at_as_Rep _at_only_provable.
      iFrame "Hraw". iPureIntro. exact (conj Hinv Hmatch).
    - iPureIntro. exact (conj Hpost Huns_orig).
  Qed.

  (** Clean / non-falsified active abstract state (`kc_unsat = false` and every
      active irredundant clause has at least one literal with `assign >= 0`): *)
  Definition active_abstract_state (kd : KernelData) : CdclModel.SolverState := {|
    CdclModel.st_num_vars := kd.(kd_core).(kc_max_var);
    CdclModel.st_unsat    := false;
    CdclModel.st_level    := kd.(kd_core).(kc_level);
    CdclModel.st_assign   := assign_of_core kd.(kd_core);
    CdclModel.st_lvl_of   := vlevel_of_core kd.(kd_core);
    CdclModel.st_units    := level0_trail_lits kd.(kd_core);
    CdclModel.st_orig     := map (pad_nonfalse_clause kd.(kd_core))
                                 (active_irred_clauses kd.(kd_db));
    CdclModel.st_learned  := [];
  |}.

  Lemma kernel_inv_nonfalse_extended (F_orig : SatModel.cnf) (kd : KernelData) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    (forall cid : Z, clause_irred_b kd.(kd_db) cid = true ->
       exists w : Z, In w (clause_of_db kd.(kd_db) cid) /\
                     0 <= assign_of_core kd.(kd_core) w) ->
    KernelMatchesAbstract F_orig
      (active_abstract_state kd)
      (stk_of_ext kd.(kd_ext))
      (elim_of_core kd.(kd_core))
      (model_of_ext kd.(kd_core).(kc_max_var) kd.(kd_ext))
      kd.
  Proof.
    intros Hinv Hnu Hnf.
    set (c := kd.(kd_core)).
    set (db := kd.(kd_db)).
    set (N := c.(kc_max_var)).
    pose proof (kinv_core F_orig kd Hinv) as Hcwf.
    pose proof (kinv_db F_orig kd Hinv) as Hdbwf.
    destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu)
      as [Hpre [Hdb_ent _]].
    assert (Hesi : InprocessingModel.ExtendedSolverInv F_orig
                     (active_abstract_state kd)
                     (stk_of_ext kd.(kd_ext))
                     (elim_of_core c)).
    { exists (F_irred_of kd).
      split; [exact Hpre|].
      split.
      - constructor; simpl.
        + intros Hbad; discriminate.
        + intros _.
          pose proof (cwf_vars_bnd _ _ Hcwf) as Hnb.
          pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlb.
          split; [lia|].
          split; [lia|].
          split; [exact (cwf_vals_sym _ _ Hcwf)|].
          split.
          * (* `st_units = level0_trail_lits c` *)
            apply Forall_forall. intros u Hu.
            unfold level0_trail_lits in Hu.
            apply filter_In in Hu as [Hu_tr Hu_lvl].
            apply Z.eqb_eq in Hu_lvl.
            unfold trail_list in Hu_tr.
            apply In_iff_lookup in Hu_tr as [i Hi].
            apply lookup_take_Some in Hi as [Hi_tr Hi_lt].
            destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat i) ltac:(lia))
              as [li [Hli [Hvli [_ [Hali _]]]]].
            rewrite !Nat2Z.id in Hli.
            rewrite Hi_tr in Hli; inversion Hli; subst li.
            refine (conj Hvli (conj Hali (conj Hu_lvl _))).
            intros V HV.
            unfold F_irred_of, SatModel.sat_cnf in HV.
            rewrite Forall_app in HV. destruct HV as [HV_u _].
            rewrite Forall_forall in HV_u.
            apply HV_u, (in_map (fun x => [x])).
            unfold level0_trail_lits. apply filter_In.
            split.
            -- unfold trail_list. apply In_iff_lookup.
               exists i. rewrite lookup_take_lt; [exact Hi_tr | exact Hi_lt].
            -- apply Z.eqb_eq. exact Hu_lvl.
          * split.
            -- (* `st_orig = map (pad_nonfalse_clause c) (active_irred_clauses db)` *)
               rewrite Forall_map. apply Forall_forall.
               intros cl Hcl.
               unfold active_irred_clauses in Hcl.
               apply in_map_iff in Hcl as [cid [<- Hcid_in]].
               unfold active_irred_cids in Hcid_in.
               apply filter_In in Hcid_in as [_ Hirr].
               pose proof (Hnf cid Hirr) as Hex_w.
               pose proof (find_nonfalse_lit_spec c (clause_of_db db cid) Hex_w)
                 as [Hw0_in Hw0_ge].
               unfold clause_irred_b, clause_active_b in Hirr.
               apply andb_true_iff in Hirr as [Hact_b _].
               apply andb_true_iff in Hact_b as [Hbnd_b Hgarb_b].
               apply andb_true_iff in Hbnd_b as [Hge0_b Hlt_b].
               apply Z.leb_le in Hge0_b. apply Z.ltb_lt in Hlt_b.
               apply Z.eqb_eq in Hgarb_b.
               destruct (dbwf_active _ _ _ Hdbwf cid (conj Hge0_b Hlt_b) Hgarb_b)
                 as [_ [_ [_ Hcl_valid]]].
               set (w0 := find_nonfalse_lit c (clause_of_db db cid)) in *.
               assert (Hw0_v : CdclModel.valid_lit_n N w0).
               { rewrite Forall_forall in Hcl_valid. exact (proj1 (Hcl_valid w0 Hw0_in)). }
               unfold pad_nonfalse_clause; fold w0.
               split.
               ++ constructor; [exact Hw0_v | constructor; [exact Hw0_v|]].
                  rewrite Forall_forall in Hcl_valid.
                  apply Forall_forall.
                  intros x Hx; exact (proj1 (Hcl_valid x Hx)).
               ++ split.
                  ** change (0 <= assign_of_core (kd_core kd) w0) in Hw0_ge.
                     split; intros Hbad;
                       change (assign_of_core (kd_core kd) w0 = -1) in Hbad; lia.
                  ** apply (CdclModel.clause_incl_entails (F_irred_of kd) (clause_of_db db cid)).
                     { intros x Hx; simpl; right; right; exact Hx. }
                     exact (Hdb_ent cid (conj Hge0_b Hlt_b) Hgarb_b).
            -- split; [constructor|].
               (* Coverage of `F_irred_of kd` by `st_units` and `st_orig`: *)
               intros V HV_u HV_orig.
               unfold F_irred_of, SatModel.sat_cnf.
               rewrite Forall_app. split.
               ++ unfold level0_unit_clauses. rewrite Forall_map. apply Forall_forall.
                  intros u Hu. constructor 1. exact (HV_u u Hu).
               ++ unfold SatModel.sat_cnf in HV_orig.
                  rewrite Forall_map Forall_forall in HV_orig.
                  apply Forall_forall. intros cl Hcl.
                  pose proof (HV_orig cl Hcl) as Hsat_pad.
                  unfold active_irred_clauses in Hcl.
                  apply in_map_iff in Hcl as [cid [<- Hcid_in]].
                  unfold active_irred_cids in Hcid_in.
                  apply filter_In in Hcid_in as [_ Hirr].
                  pose proof (find_nonfalse_lit_spec c (clause_of_db db cid) (Hnf cid Hirr))
                    as [Hw0_in _].
                  unfold pad_nonfalse_clause, SatModel.sat_clause in *.
                  apply Exists_exists in Hsat_pad as [x [Hx_in Hx_ev]].
                  apply Exists_exists. exists x. split; [|exact Hx_ev].
                  simpl in Hx_in. destruct Hx_in as [<- | [<- | Hx_cl]]; assumption.
      - (* Active-variable discipline on `st_orig`: *)
        intros _. simpl. rewrite Forall_map. apply Forall_forall.
        intros cl Hcl.
        unfold active_irred_clauses in Hcl.
        apply in_map_iff in Hcl as [cid [<- Hcid_in]].
        unfold active_irred_cids in Hcid_in.
        apply filter_In in Hcid_in as [_ Hirr].
        pose proof (find_nonfalse_lit_spec c (clause_of_db db cid) (Hnf cid Hirr))
          as [Hw0_in _].
        unfold clause_irred_b, clause_active_b in Hirr.
        apply andb_true_iff in Hirr as [Hact_b _].
        apply andb_true_iff in Hact_b as [Hbnd_b Hgarb_b].
        apply andb_true_iff in Hbnd_b as [Hge0_b Hlt_b].
        apply Z.leb_le in Hge0_b. apply Z.ltb_lt in Hlt_b.
        apply Z.eqb_eq in Hgarb_b.
        destruct (dbwf_active _ _ _ Hdbwf cid (conj Hge0_b Hlt_b) Hgarb_b)
          as [_ [_ [_ Hcl_valid]]].
        rewrite Forall_forall in Hcl_valid.
        set (w0 := find_nonfalse_lit c (clause_of_db db cid)) in *.
        unfold pad_nonfalse_clause; fold w0.
        constructor; [exact (proj2 (Hcl_valid w0 Hw0_in))|].
        constructor; [exact (proj2 (Hcl_valid w0 Hw0_in))|].
        apply Forall_forall. intros x Hx. exact (proj2 (Hcl_valid x Hx)). }
    unfold KernelMatchesAbstract; simpl.
    refine (conj Hesi (conj eq_refl (conj (eq_sym Hnu) (conj eq_refl _)))).
    repeat split; intros; reflexivity.
  Qed.

  (** Clean root-state bridge (used at exit of `preprocess()` and `inprocess()`,
      when either `kc_unsat = true` or all active clauses are non-falsified): *)
  Lemma stateR_clean_to_inproc_kernelR (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (kd : KernelData) :
    (kd.(kd_core).(kc_unsat) = false ->
     forall cid : Z, clause_irred_b kd.(kd_db) cid = true ->
       exists w : Z, In w (clause_of_db kd.(kd_db) cid) /\
                     0 <= assign_of_core kd.(kd_core) w) ->
    kernel_stateR this q F_orig kd |--
    Exists S' stk' elim' M_ext',
      this |-> cadical_inproc_kernelR q F_orig S' stk' elim' M_ext'.
  Proof.
    intros Hclean.
    destruct (kd.(kd_core).(kc_unsat)) eqn:Huns.
    - iIntros "Hst".
      iDestruct (stateR_unsat_to_inproc_kernelR this q F_orig kd Huns with "Hst")
        as (S' stk' elim' M_ext') "[Hrep _]".
      iExists S', stk', elim', M_ext'. iExact "Hrep".
    - iIntros "[Hraw %Hinv]".
      pose proof (kernel_inv_nonfalse_extended F_orig kd Hinv Huns (Hclean eq_refl)) as Hm.
      iExists (active_abstract_state kd),
              (stk_of_ext kd.(kd_ext)),
              (elim_of_core kd.(kd_core)),
              (model_of_ext kd.(kd_core).(kc_max_var) kd.(kd_ext)).
      unfold cadical_inproc_kernelR, kernel_stateR.
      rewrite _at_exists. iExists kd.
      rewrite _at_sep _at_as_Rep _at_only_provable.
      iFrame "Hraw". iPureIntro. exact (conj Hinv Hm).
  Qed.

  (** Terminal SAT bridge (`ret = 10`, after `all_assigned() = true`,
      `find_falsified_clause() = -1`, and `extend_model()`): *)
  Lemma stateR_sat_to_inproc_kernelR (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (kd : KernelData) :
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
    kernel_stateR this q F_orig kd |--
    Exists S' stk' elim' M_ext',
      this |-> cadical_inproc_kernelR q F_orig S' stk' elim' M_ext' **
      [| inproc_solve_post_state F_orig 10 S' stk' elim' M_ext' /\
         SatModel.satisfiable F_orig /\
         SatModel.sat_cnf M_ext' F_orig |].
  Proof.
    intros Hnu Hsum Hnf Hext.
    iIntros "[Hraw %Hinv]".
    pose proof (kernel_inv_nonfalse_extended F_orig kd Hinv Hnu Hnf) as Hm.
    pose proof (proj1 Hm) as Hesi.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf.
    assert (Hatot : InprocessingModel.active_total_assignment
                      (active_abstract_state kd) (elim_of_core kd.(kd_core))).
    { intros v Hv Helim. simpl in *.
      exact (cwf_all_assigned_total _ _ Hcwf Hsum v Hv Helim). }
    destruct (InprocessingModel.inproc_cdcl_sat_extend_sound
                F_orig (active_abstract_state kd)
                (stk_of_ext kd.(kd_ext))
                (elim_of_core kd.(kd_core))
                Hesi eq_refl Hatot)
      as [Hsat_rec Hsat_orig].
    set (N := kd.(kd_core).(kc_max_var)).
    (* Prove `sat_cnf (model_of_ext N kd.(kd_ext)) F_orig`! *)
    (* Wait: what if `F_orig` had a literal `l`? Wait: all variables of `F_orig`
       are in `1..N`? Wait: what if we define `M_ext'` to equal `reconstructed_model`
       everywhere (which agrees with `model_of_ext N kd.(kd_ext)` on `1..N`, matching
       `KernelMatchesAbstract`!)!! *)
    set (M_ext' := InprocessingModel.reconstructed_model
                     (stk_of_ext kd.(kd_ext))
                     (assign_of_core kd.(kd_core))).
    assert (Hm' : KernelMatchesAbstract F_orig
                    (active_abstract_state kd)
                    (stk_of_ext kd.(kd_ext))
                    (elim_of_core kd.(kd_core))
                    M_ext' kd).
    { unfold KernelMatchesAbstract in Hm |- *.
      destruct Hm as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
      refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 _))))))).
      intros v Hv. symmetry. exact (Hext v Hv). }
    assert (Hpost : inproc_solve_post_state F_orig 10
                      (active_abstract_state kd)
                      (stk_of_ext kd.(kd_ext))
                      (elim_of_core kd.(kd_core))
                      M_ext').
    { left. refine (conj eq_refl (conj eq_refl (conj Hatot (conj _ Hsat_rec)))).
      intros v Hv; reflexivity. }
    iExists (active_abstract_state kd),
            (stk_of_ext kd.(kd_ext)),
            (elim_of_core kd.(kd_core)),
            M_ext'.
    iSplitL "Hraw".
    - unfold cadical_inproc_kernelR, kernel_stateR.
      rewrite _at_exists. iExists kd.
      rewrite _at_sep _at_as_Rep _at_only_provable.
      iFrame "Hraw". iPureIntro. exact (conj Hinv Hm').
    - iPureIntro. exact (conj Hpost (conj Hsat_orig Hsat_rec)).
  Qed.

  (** Physical C++ heap witness theorem (`int *model_vals_buf` on `ret = 10`): *)
  Theorem cadical_kernel_heap_model_sound
      (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState)
      (stk' : list (SatModel.lit * SatModel.clause))
      (elim' : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) :
    this |-> cadical_inproc_kernelR q F_orig S' stk' elim' M_ext' **
    [| inproc_solve_post_state F_orig 10 S' stk' elim' M_ext' |] |--
    Exists (kd : KernelData),
      this |-> structR kernel_cls q$m **
      coreR  this q kd.(kd_core) **
      heurR  this q kd.(kd_heur) **
      dbR    this q kd.(kd_db) **
      watchR this q kd.(kd_watch) **
      occR   this q kd.(kd_occ) **
      this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint q$m (Vint kd.(kd_ext).(ke_num_ext)) **
      this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint q$m (Vint kd.(kd_ext).(ke_ext_cap)) **
      this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint q$m (Vint kd.(kd_ext).(ke_num_ext_lits)) **
      this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint q$m (Vint kd.(kd_ext).(ke_ext_lits_cap)) **
      this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_mvals)) **
      this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_ewits)) **
      this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_eoffs)) **
      this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_eszs)) **
      this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_elits)) **
      kd.(kd_ext).(p_mvals) |-> arrayR Tint (fun z => primR Tint q$m (Vint z)) kd.(kd_ext).(l_mvals) **
      int_arrR q kd.(kd_ext).(p_ewits) kd.(kd_ext).(l_ewits) **
      int_arrR q kd.(kd_ext).(p_eoffs) kd.(kd_ext).(l_eoffs) **
      int_arrR q kd.(kd_ext).(p_eszs)  kd.(kd_ext).(l_eszs) **
      int_arrR q kd.(kd_ext).(p_elits) kd.(kd_ext).(l_elits) **
      [| kd.(kd_core).(kc_max_var) = S'.(CdclModel.st_num_vars) /\
         kd.(kd_core).(kc_unsat) = false /\
         SatModel.satisfiable F_orig /\
         SatModel.sat_cnf M_ext' F_orig /\
         SatModel.sat_cnf
           (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
           F_orig /\
         forall v : Z, 1 <= v <= S'.(CdclModel.st_num_vars) ->
           exists z : Z,
             kd.(kd_ext).(l_mvals) !! Z.to_nat v = Some z /\
             (z = 1 \/ z = -1) /\
             (z = 1 <-> M_ext' v = true) /\
             M_ext' v = InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign) v /\
             SatModel.eval_lit M_ext' (if 0 <=? z then v else -v) = true |].
  Proof.
    iIntros "[Hrep %Hpost]".
    iDestruct (variant_inproc_solve_sat_model_sound this q F_orig S' stk' elim' M_ext' 10 eq_refl
                 with "[$Hrep]") as "[Hrep %Hsound]"; [done|].
    destruct Hsound as [Hsat [HM Hrec]].
    destruct Hpost as [[_ [Hnu [_ [HM_eq _]]]] | [Hbad _]]; [|lia].
    iDestruct (cadical_inproc_kernelR_to_stateR with "Hrep")
      as (kd) "[[Hraw %Hinv] %Hm]".
    destruct Hm as (_ & Hn_eq & Huns_eq & _ & _ & _ & _ & Hmvals_eq).
    pose proof (kinv_ext F_orig kd Hinv) as Hewf.
    unfold kernel_rawR, extR, int_arrR.
    iDestruct "Hraw" as "(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hne & Hec & Hnel & Hecl & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmarr & Hewarr & Heoarr & Hesarr & Helarr)".
    iExists kd. iFrame.
    iPureIntro.
    split; [symmetry; exact Hn_eq|].
    split; [congruence|].
    refine (conj Hsat (conj HM (conj Hrec _))).
    intros v Hv.
    assert (Hv' : 1 <= v <= kd.(kd_core).(kc_max_var)) by lia.
    pose proof (ewf_len_mvals _ _ Hewf) as Hlen_m.
    destruct (ewf_ib_mvals _ _ Hewf) as [_ Hv_pm].
    pose proof (Hv_pm v Hv') as Hz_or.
    assert (Hlt_m : (Z.to_nat v < length kd.(kd_ext).(l_mvals))%nat) by lia.
    destruct (lookup_lt_is_Some_2 kd.(kd_ext).(l_mvals) (Z.to_nat v) Hlt_m) as [z Hz_look].
    unfold z_nth in Hz_or. rewrite Hz_look /= in Hz_or.
    pose proof (Hmvals_eq v Hv') as HM_m.
    unfold model_of_ext, z_nth in HM_m.
    replace ((1 <=? v) && (v <=? kd.(kd_core).(kc_max_var))) with true in HM_m by lia.
    rewrite Hz_look /= in HM_m.
    exists z.
    split; [exact Hz_look|].
    split; [exact Hz_or|].
    split.
    - rewrite HM_m. destruct Hz_or as [-> | ->]; simpl; split; congruence || lia.
    - split; [exact (HM_eq v Hv)|].
      destruct Hz_or as [-> | ->]; simpl in HM_m |- *.
      + unfold SatModel.eval_lit, SatModel.lit_var.
        destruct (Z.ltb_spec 0 v); [|lia].
        replace (Z.abs v) with v by lia.
        exact HM_m.
      + unfold SatModel.eval_lit, SatModel.lit_var.
        destruct (Z.ltb_spec 0 (-v)); [lia|].
        replace (Z.abs (-v)) with v by lia.
        rewrite HM_m. reflexivity.
  Qed.

End KernelHeap.

(* ========================================================================== *)
(** ** 8. Machine-Checked AST Extractions for ALL 31 `CdclKernel` Methods     *)
(* ========================================================================== *)

Lemma cadical_tu_cpp17 :
  language_version cadical_core_cpp.source = lang_version.Cpp17.
Proof. vm_compute. reflexivity. Qed.

Definition dummy_method : Method :=
  Build_Method Tvoid ("CaDiCaL::CdclKernel"%cpp_name) QM []
    CC_C Ar_Definite exception_spec.MayThrow None.

Definition extract_method (nm : obj_name) : Method :=
  match cadical_core_cpp.source.(symbols) !! nm with
  | Some (Omethod m) => m
  | _ => dummy_method
  end.

Definition fn_abs_lit               : obj_name := "CaDiCaL::CdclKernel::abs_lit(int)"%cpp_name.
Definition fn_lit_index             : obj_name := "CaDiCaL::CdclKernel::lit_index(int)"%cpp_name.
Definition fn_val                   : obj_name := "CaDiCaL::CdclKernel::val(int)"%cpp_name.
Definition fn_all_assigned          : obj_name := "CaDiCaL::CdclKernel::all_assigned()"%cpp_name.
Definition fn_model_lit             : obj_name := "CaDiCaL::CdclKernel::model_lit(int) const"%cpp_name.
Definition fn_find_falsified_clause : obj_name := "CaDiCaL::CdclKernel::find_falsified_clause()"%cpp_name.
Definition fn_bump_var              : obj_name := "CaDiCaL::CdclKernel::bump_var(int)"%cpp_name.
Definition fn_assign_lit            : obj_name := "CaDiCaL::CdclKernel::assign_lit(int, int)"%cpp_name.
Definition fn_unassign_lit          : obj_name := "CaDiCaL::CdclKernel::unassign_lit(int)"%cpp_name.
Definition fn_backtrack             : obj_name := "CaDiCaL::CdclKernel::backtrack(int)"%cpp_name.
Definition fn_add_watch             : obj_name := "CaDiCaL::CdclKernel::add_watch(int, int, int)"%cpp_name.
Definition fn_rebuild_watches       : obj_name := "CaDiCaL::CdclKernel::rebuild_watches()"%cpp_name.
Definition fn_append_learnt_buf     : obj_name := "CaDiCaL::CdclKernel::append_learnt_buf(int, int, int)"%cpp_name.
Definition fn_compact_clauses       : obj_name := "CaDiCaL::CdclKernel::compact_clauses(bool)"%cpp_name.
Definition fn_drop_redundant        : obj_name := "CaDiCaL::CdclKernel::drop_redundant_clauses()"%cpp_name.
Definition fn_push_ext_from_learnt  : obj_name := "CaDiCaL::CdclKernel::push_ext_from_learnt(int, int)"%cpp_name.
Definition fn_push_ext_clause_cid   : obj_name := "CaDiCaL::CdclKernel::push_ext_clause_cid(int, int)"%cpp_name.
Definition fn_extend_model          : obj_name := "CaDiCaL::CdclKernel::extend_model()"%cpp_name.
Definition fn_build_irred_occ       : obj_name := "CaDiCaL::CdclKernel::build_irred_occ()"%cpp_name.
Definition fn_simplify_root_clauses : obj_name := "CaDiCaL::CdclKernel::simplify_root_clauses()"%cpp_name.
Definition fn_substitute_equiv_var  : obj_name := "CaDiCaL::CdclKernel::substitute_equiv_var(int, int)"%cpp_name.
Definition fn_decompose_round       : obj_name := "CaDiCaL::CdclKernel::decompose_round()"%cpp_name.
Definition fn_subsume_round         : obj_name := "CaDiCaL::CdclKernel::subsume_round()"%cpp_name.
Definition fn_probe_round           : obj_name := "CaDiCaL::CdclKernel::probe_round()"%cpp_name.
Definition fn_vivify_round          : obj_name := "CaDiCaL::CdclKernel::vivify_round()"%cpp_name.
Definition fn_bce_round             : obj_name := "CaDiCaL::CdclKernel::bce_round()"%cpp_name.
Definition fn_bve_round             : obj_name := "CaDiCaL::CdclKernel::bve_round()"%cpp_name.
Definition fn_preprocess            : obj_name := "CaDiCaL::CdclKernel::preprocess()"%cpp_name.
Definition fn_inprocess             : obj_name := "CaDiCaL::CdclKernel::inprocess()"%cpp_name.
Definition fn_propagate             : obj_name := "CaDiCaL::CdclKernel::propagate()"%cpp_name.
Definition fn_lit_redundant         : obj_name := "CaDiCaL::CdclKernel::lit_redundant(int)"%cpp_name.
Definition fn_analyze               : obj_name := "CaDiCaL::CdclKernel::analyze(int)"%cpp_name.
Definition fn_decide                : obj_name := "CaDiCaL::CdclKernel::decide()"%cpp_name.
Definition fn_compute_luby          : obj_name := "CaDiCaL::CdclKernel::compute_luby(int)"%cpp_name.
Definition fn_restart               : obj_name := "CaDiCaL::CdclKernel::restart()"%cpp_name.
Definition fn_reduce_learned        : obj_name := "CaDiCaL::CdclKernel::reduce_learned()"%cpp_name.
Definition fn_solve                 : obj_name := "CaDiCaL::CdclKernel::solve()"%cpp_name.

Definition m_abs_lit               : Method := Eval vm_compute in extract_method fn_abs_lit.
Definition m_lit_index             : Method := Eval vm_compute in extract_method fn_lit_index.
Definition m_val                   : Method := Eval vm_compute in extract_method fn_val.
Definition m_all_assigned          : Method := Eval vm_compute in extract_method fn_all_assigned.
Definition m_model_lit             : Method := Eval vm_compute in extract_method fn_model_lit.
Definition m_find_falsified_clause : Method := Eval vm_compute in extract_method fn_find_falsified_clause.
Definition m_bump_var              : Method := Eval vm_compute in extract_method fn_bump_var.
Definition m_assign_lit            : Method := Eval vm_compute in extract_method fn_assign_lit.
Definition m_unassign_lit          : Method := Eval vm_compute in extract_method fn_unassign_lit.
Definition m_backtrack             : Method := Eval vm_compute in extract_method fn_backtrack.
Definition m_add_watch             : Method := Eval vm_compute in extract_method fn_add_watch.
Definition m_rebuild_watches       : Method := Eval vm_compute in extract_method fn_rebuild_watches.
Definition m_append_learnt_buf     : Method := Eval vm_compute in extract_method fn_append_learnt_buf.
Definition m_compact_clauses       : Method := Eval vm_compute in extract_method fn_compact_clauses.
Definition m_drop_redundant        : Method := Eval vm_compute in extract_method fn_drop_redundant.
Definition m_push_ext_from_learnt  : Method := Eval vm_compute in extract_method fn_push_ext_from_learnt.
Definition m_push_ext_clause_cid   : Method := Eval vm_compute in extract_method fn_push_ext_clause_cid.
Definition m_extend_model          : Method := Eval vm_compute in extract_method fn_extend_model.
Definition m_build_irred_occ       : Method := Eval vm_compute in extract_method fn_build_irred_occ.
Definition m_simplify_root_clauses : Method := Eval vm_compute in extract_method fn_simplify_root_clauses.
Definition m_substitute_equiv_var  : Method := Eval vm_compute in extract_method fn_substitute_equiv_var.
Definition m_decompose_round       : Method := Eval vm_compute in extract_method fn_decompose_round.
Definition m_subsume_round         : Method := Eval vm_compute in extract_method fn_subsume_round.
Definition m_probe_round           : Method := Eval vm_compute in extract_method fn_probe_round.
Definition m_vivify_round          : Method := Eval vm_compute in extract_method fn_vivify_round.
Definition m_bce_round             : Method := Eval vm_compute in extract_method fn_bce_round.
Definition m_bve_round             : Method := Eval vm_compute in extract_method fn_bve_round.
Definition m_preprocess            : Method := Eval vm_compute in extract_method fn_preprocess.
Definition m_inprocess             : Method := Eval vm_compute in extract_method fn_inprocess.
Definition m_propagate             : Method := Eval vm_compute in extract_method fn_propagate.
Definition m_lit_redundant         : Method := Eval vm_compute in extract_method fn_lit_redundant.
Definition m_analyze               : Method := Eval vm_compute in extract_method fn_analyze.
Definition m_decide                : Method := Eval vm_compute in extract_method fn_decide.
Definition m_compute_luby          : Method := Eval vm_compute in extract_method fn_compute_luby.
Definition m_restart               : Method := Eval vm_compute in extract_method fn_restart.
Definition m_reduce_learned        : Method := Eval vm_compute in extract_method fn_reduce_learned.
Definition m_solve                 : Method := Eval vm_compute in extract_method fn_solve.

Lemma m_abs_lit_in_tu               : cadical_core_cpp.source.(symbols) !! fn_abs_lit               = Some (Omethod m_abs_lit).               Proof. vm_compute; reflexivity. Qed.
Lemma m_lit_index_in_tu             : cadical_core_cpp.source.(symbols) !! fn_lit_index             = Some (Omethod m_lit_index).             Proof. vm_compute; reflexivity. Qed.
Lemma m_val_in_tu                   : cadical_core_cpp.source.(symbols) !! fn_val                   = Some (Omethod m_val).                   Proof. vm_compute; reflexivity. Qed.
Lemma m_all_assigned_in_tu          : cadical_core_cpp.source.(symbols) !! fn_all_assigned          = Some (Omethod m_all_assigned).          Proof. vm_compute; reflexivity. Qed.
Lemma m_model_lit_in_tu             : cadical_core_cpp.source.(symbols) !! fn_model_lit             = Some (Omethod m_model_lit).             Proof. vm_compute; reflexivity. Qed.
Lemma m_find_falsified_clause_in_tu : cadical_core_cpp.source.(symbols) !! fn_find_falsified_clause = Some (Omethod m_find_falsified_clause). Proof. vm_compute; reflexivity. Qed.
Lemma m_bump_var_in_tu              : cadical_core_cpp.source.(symbols) !! fn_bump_var              = Some (Omethod m_bump_var).              Proof. vm_compute; reflexivity. Qed.
Lemma m_assign_lit_in_tu            : cadical_core_cpp.source.(symbols) !! fn_assign_lit            = Some (Omethod m_assign_lit).            Proof. vm_compute; reflexivity. Qed.
Lemma m_unassign_lit_in_tu          : cadical_core_cpp.source.(symbols) !! fn_unassign_lit          = Some (Omethod m_unassign_lit).          Proof. vm_compute; reflexivity. Qed.
Lemma m_backtrack_in_tu             : cadical_core_cpp.source.(symbols) !! fn_backtrack             = Some (Omethod m_backtrack).             Proof. vm_compute; reflexivity. Qed.
Lemma m_add_watch_in_tu             : cadical_core_cpp.source.(symbols) !! fn_add_watch             = Some (Omethod m_add_watch).             Proof. vm_compute; reflexivity. Qed.
Lemma m_rebuild_watches_in_tu       : cadical_core_cpp.source.(symbols) !! fn_rebuild_watches       = Some (Omethod m_rebuild_watches).       Proof. vm_compute; reflexivity. Qed.
Lemma m_append_learnt_buf_in_tu     : cadical_core_cpp.source.(symbols) !! fn_append_learnt_buf     = Some (Omethod m_append_learnt_buf).     Proof. vm_compute; reflexivity. Qed.
Lemma m_compact_clauses_in_tu       : cadical_core_cpp.source.(symbols) !! fn_compact_clauses       = Some (Omethod m_compact_clauses).       Proof. vm_compute; reflexivity. Qed.
Lemma m_drop_redundant_in_tu        : cadical_core_cpp.source.(symbols) !! fn_drop_redundant        = Some (Omethod m_drop_redundant).        Proof. vm_compute; reflexivity. Qed.
Lemma m_push_ext_from_learnt_in_tu  : cadical_core_cpp.source.(symbols) !! fn_push_ext_from_learnt  = Some (Omethod m_push_ext_from_learnt).  Proof. vm_compute; reflexivity. Qed.
Lemma m_push_ext_clause_cid_in_tu   : cadical_core_cpp.source.(symbols) !! fn_push_ext_clause_cid   = Some (Omethod m_push_ext_clause_cid).   Proof. vm_compute; reflexivity. Qed.
Lemma m_extend_model_in_tu          : cadical_core_cpp.source.(symbols) !! fn_extend_model          = Some (Omethod m_extend_model).          Proof. vm_compute; reflexivity. Qed.
Lemma m_build_irred_occ_in_tu       : cadical_core_cpp.source.(symbols) !! fn_build_irred_occ       = Some (Omethod m_build_irred_occ).       Proof. vm_compute; reflexivity. Qed.
Lemma m_simplify_root_clauses_in_tu : cadical_core_cpp.source.(symbols) !! fn_simplify_root_clauses = Some (Omethod m_simplify_root_clauses). Proof. vm_compute; reflexivity. Qed.
Lemma m_substitute_equiv_var_in_tu  : cadical_core_cpp.source.(symbols) !! fn_substitute_equiv_var  = Some (Omethod m_substitute_equiv_var).  Proof. vm_compute; reflexivity. Qed.
Lemma m_decompose_round_in_tu       : cadical_core_cpp.source.(symbols) !! fn_decompose_round       = Some (Omethod m_decompose_round).       Proof. vm_compute; reflexivity. Qed.
Lemma m_subsume_round_in_tu         : cadical_core_cpp.source.(symbols) !! fn_subsume_round         = Some (Omethod m_subsume_round).         Proof. vm_compute; reflexivity. Qed.
Lemma m_probe_round_in_tu           : cadical_core_cpp.source.(symbols) !! fn_probe_round           = Some (Omethod m_probe_round).           Proof. vm_compute; reflexivity. Qed.
Lemma m_vivify_round_in_tu          : cadical_core_cpp.source.(symbols) !! fn_vivify_round          = Some (Omethod m_vivify_round).          Proof. vm_compute; reflexivity. Qed.
Lemma m_bce_round_in_tu             : cadical_core_cpp.source.(symbols) !! fn_bce_round             = Some (Omethod m_bce_round).             Proof. vm_compute; reflexivity. Qed.
Lemma m_bve_round_in_tu             : cadical_core_cpp.source.(symbols) !! fn_bve_round             = Some (Omethod m_bve_round).             Proof. vm_compute; reflexivity. Qed.
Lemma m_preprocess_in_tu            : cadical_core_cpp.source.(symbols) !! fn_preprocess            = Some (Omethod m_preprocess).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inprocess_in_tu             : cadical_core_cpp.source.(symbols) !! fn_inprocess             = Some (Omethod m_inprocess).             Proof. vm_compute; reflexivity. Qed.
Lemma m_propagate_in_tu             : cadical_core_cpp.source.(symbols) !! fn_propagate             = Some (Omethod m_propagate).             Proof. vm_compute; reflexivity. Qed.
Lemma m_lit_redundant_in_tu         : cadical_core_cpp.source.(symbols) !! fn_lit_redundant         = Some (Omethod m_lit_redundant).         Proof. vm_compute; reflexivity. Qed.
Lemma m_analyze_in_tu               : cadical_core_cpp.source.(symbols) !! fn_analyze               = Some (Omethod m_analyze).               Proof. vm_compute; reflexivity. Qed.
Lemma m_decide_in_tu                : cadical_core_cpp.source.(symbols) !! fn_decide                = Some (Omethod m_decide).                Proof. vm_compute; reflexivity. Qed.
Lemma m_compute_luby_in_tu          : cadical_core_cpp.source.(symbols) !! fn_compute_luby          = Some (Omethod m_compute_luby).          Proof. vm_compute; reflexivity. Qed.
Lemma m_restart_in_tu               : cadical_core_cpp.source.(symbols) !! fn_restart               = Some (Omethod m_restart).               Proof. vm_compute; reflexivity. Qed.
Lemma m_reduce_learned_in_tu        : cadical_core_cpp.source.(symbols) !! fn_reduce_learned        = Some (Omethod m_reduce_learned).        Proof. vm_compute; reflexivity. Qed.
Lemma m_solve_in_tu                 : cadical_core_cpp.source.(symbols) !! fn_solve                 = Some (Omethod m_solve).                 Proof. vm_compute; reflexivity. Qed.
