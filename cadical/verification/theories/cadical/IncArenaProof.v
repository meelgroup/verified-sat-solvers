(*
 * Layer 3 Incremental Foundation: Concrete Incremental Arena, Layer-1 Bridge,
 *                                 and Streaming Incremental API Proofs
 *                                 (`IncArenaProof.v`)
 *
 * Defines the concrete separation-logic sub-bundles (`incCtrlR`, `incOrigR`,
 * `incProtR`, `incQueryR`, `incScratchR`), master inter-call (`IncIdleInv`) and
 * intra-solve (`IncActiveInv`) invariants, instantiates Layer 1's
 * `IncrementalCdclSolverRep` (`IncrementalIface.v`), proves terminal SAT/UNSAT
 * soundness bridges, and proves total-correctness BRiCk `wp_method`
 * specifications (ZERO `Admitted`, ZERO `Abort`, ZERO `iLöb`) for all 13
 * incremental API methods of `CaDiCaL::IncrementalKernel`:
 *   1. `ensure_var(int)`
 *   2. `freeze_lit(int)`
 *   3. `melt_lit(int)`
 *   4. `is_frozen(int)`
 *   5. `add_lit(int)`
 *   6. `clear_failed_flags()`
 *   7. `assume_lit(int)`
 *   8. `reset_assumptions()`
 *   9. `constrain_lit(int)`
 *  10. `failed_constraint()`
 *  11. `reset_constraint()`
 *  12. `val_lit(int)`
 *  13. `failed_lit(int)`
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
  CdclCoreProof InprocBaseProof InprocProof IncBrickTac.

Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Concrete Incremental Data Sub-Records (`IncData`)                   *)
(* ========================================================================== *)

Record IncCtrlData : Type := mkIncCtrlData {
  ic_kp              : ptr;
  ic_var_cap         : Z;
  ic_perm_unsat      : bool;
  ic_assump_conflict : bool;
  ic_assump_level    : Z;
}.

Record IncOrigData : Type := mkIncOrigData {
  io_num_orig_clauses    : Z;
  io_orig_clause_cap     : Z;
  io_num_orig_lits       : Z;
  io_orig_lits_cap       : Z;
  io_add_buf_len         : Z;
  io_add_buf_taut        : bool;
  io_synced_orig_clauses : Z;

  p_orig_off  : ptr;  l_orig_off  : list Z;
  p_orig_len  : ptr;  l_orig_len  : list Z;
  p_orig_lits : ptr;  l_orig_lits : list Z;
  p_add_buf   : ptr;  l_add_buf   : list Z;
}.

Record IncProtData : Type := mkIncProtData {
  ip_num_protected  : Z;
  ip_irred_entailed : bool;
  ip_ext_ent_cap    : Z;

  p_uvar    : ptr;  l_uvar    : list Z;
  p_frozen  : ptr;  l_frozen  : list Z;
  p_prot    : ptr;  l_prot    : list Z;
  p_tainted : ptr;  l_tainted : list Z;
  p_ext_ent : ptr;  l_ext_ent : list Z;
}.

Record IncQueryData : Type := mkIncQueryData {
  iq_num_assumptions  : Z;
  iq_assump_cap       : Z;
  iq_has_constraint   : bool;
  iq_unsat_constraint : bool;
  iq_failed_con       : bool;
  iq_cbld_len         : Z;
  iq_cbld_taut        : bool;
  iq_csz              : Z;

  p_assump : ptr;  l_assump : list Z;
  p_failed : ptr;  l_failed : list Z;
  p_cbld   : ptr;  l_cbld   : list Z;
  p_cbuf   : ptr;  l_cbuf   : list Z;
}.

Record IncScratchData : Type := mkIncScratchData {
  is_rephase_count : Z;
  is_walk_rng      : Z;
  is_next_rephase  : Z;

  p_lmark : ptr;  l_lmark : list Z;
  p_work  : ptr;  l_work  : list Z;
  p_dom   : ptr;  l_dom   : list Z;
  p_bphs  : ptr;  l_bphs  : list Z;
  p_gt    : ptr;  l_gt    : list Z;
  p_g1    : ptr;  l_g1    : list Z;
  p_g2    : ptr;  l_g2    : list Z;
  p_g3    : ptr;  l_g3    : list Z;
}.

Record IncData : Type := mkIncData {
  id_ctrl    : IncCtrlData;
  id_orig    : IncOrigData;
  id_prot    : IncProtData;
  id_query   : IncQueryData;
  id_scratch : IncScratchData;
  id_kd      : KernelData;
}.

(* ========================================================================== *)
(** ** 2. Pure Incremental Decoders & Mathematical Helpers                    *)
(* ========================================================================== *)

Definition orig_clause_at (io : IncOrigData) (cid : Z) : SatModel.clause :=
  z_slice io.(l_orig_lits) (z_nth io.(l_orig_off) cid 0) (z_nth io.(l_orig_len) cid 0).

Definition F_orig_up_to (io : IncOrigData) (cnt : Z) : SatModel.cnf :=
  map (orig_clause_at io) (map Z.of_nat (seq 0 (Z.to_nat cnt))).

Definition F_synced_of (io : IncOrigData) : SatModel.cnf :=
  F_orig_up_to io io.(io_synced_orig_clauses).

Definition F_finalized_of (io : IncOrigData) : SatModel.cnf :=
  F_orig_up_to io io.(io_num_orig_clauses).

Definition F_delta_of (io : IncOrigData) : SatModel.cnf :=
  map (orig_clause_at io)
      (map Z.of_nat
         (seq (Z.to_nat io.(io_synced_orig_clauses))
              (Z.to_nat (io.(io_num_orig_clauses) - io.(io_synced_orig_clauses))))).

Definition F_kernel_idle (idt : IncData) : SatModel.cnf :=
  if idt.(id_ctrl).(ic_perm_unsat) then [[]]
  else F_synced_of idt.(id_orig).

Definition F_kernel_active (idt : IncData) : SatModel.cnf :=
  if idt.(id_ctrl).(ic_perm_unsat) then [[]]
  else F_finalized_of idt.(id_orig).

Definition entails_cnf (F1 F2 : SatModel.cnf) : Prop :=
  forall V : SatModel.valuation, SatModel.sat_cnf V F1 -> SatModel.sat_cnf V F2.

Lemma unsat_singleton_nil : SatModel.unsatisfiable [[]].
Proof.
  intros [V HV]. inversion HV as [| ? ? Hnil _]; subst. inversion Hnil.
Qed.

Lemma F_finalized_split (io : IncOrigData) :
  0 <= io.(io_synced_orig_clauses) <= io.(io_num_orig_clauses) ->
  F_finalized_of io = F_synced_of io ++ F_delta_of io.
Proof.
  intros Hb.
  unfold F_finalized_of, F_synced_of, F_delta_of, F_orig_up_to.
  replace (Z.to_nat io.(io_num_orig_clauses)) with
    (Z.to_nat io.(io_synced_orig_clauses) +
     Z.to_nat (io.(io_num_orig_clauses) - io.(io_synced_orig_clauses)))%nat by lia.
  rewrite seq_app !map_app. reflexivity.
Qed.

Lemma F_orig_up_to_ext (io io' : IncOrigData) (cnt : Z) :
  0 <= cnt ->
  (forall cid : Z, 0 <= cid < cnt -> orig_clause_at io' cid = orig_clause_at io cid) ->
  F_orig_up_to io' cnt = F_orig_up_to io cnt.
Proof.
  intros Hcnt Hag. unfold F_orig_up_to.
  apply map_ext_in. intros cid Hcid.
  apply in_map_iff in Hcid as [i [<- Hi]].
  apply in_seq in Hi. apply Hag; lia.
Qed.

Lemma F_orig_up_to_snoc (io io' : IncOrigData) (cnt : Z) :
  0 <= cnt ->
  (forall cid : Z, 0 <= cid < cnt -> orig_clause_at io' cid = orig_clause_at io cid) ->
  F_orig_up_to io' (cnt + 1) = F_orig_up_to io cnt ++ [orig_clause_at io' cnt].
Proof.
  intros Hcnt Hag.
  unfold F_orig_up_to.
  replace (Z.to_nat (cnt + 1)) with (Z.to_nat cnt + 1)%nat by lia.
  rewrite seq_app !map_app /=.
  replace (Z.of_nat (Z.to_nat cnt)) with cnt by lia.
  f_equal.
  apply map_ext_in. intros cid Hcid.
  apply in_map_iff in Hcid as [i [<- Hi]].
  apply in_seq in Hi.
  apply Hag. lia.
Qed.

Lemma z_slice_agree_prefix (xs ys : list Z) (bound off len : Z) :
  0 <= off -> 0 <= len -> off + len <= bound ->
  take (Z.to_nat bound) xs = take (Z.to_nat bound) ys ->
  z_slice xs off len = z_slice ys off len.
Proof.
  intros Hoff Hlen Hb Htk.
  unfold z_slice.
  apply list_eq; intros i.
  destruct (lt_dec i (Z.to_nat len)) as [Hlt | Hge].
  - rewrite !lookup_take_lt; [|lia..].
    rewrite !lookup_drop.
    assert (Hib : (Z.to_nat off + i < Z.to_nat bound)%nat) by lia.
    pose proof (f_equal (fun l => l !! (Z.to_nat off + i)%nat) Htk) as Hlk.
    rewrite !lookup_take_lt in Hlk; [exact Hlk | lia..].
  - rewrite !lookup_take_ge; [reflexivity | lia..].
Qed.

Lemma z_slice_insert_extend (xs : list Z) (off j x : Z) :
  0 <= off -> 0 <= j ->
  off + j < Z.of_nat (length xs) ->
  z_slice (<[Z.to_nat (off + j) := x]> xs) off (j + 1) =
  z_slice xs off j ++ [x].
Proof.
  intros Hoff Hj Hlt.
  unfold z_slice.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
  rewrite (take_S_lookup_Z (drop (Z.to_nat off) (<[Z.to_nat (off + j) := x]> xs)) (Z.to_nat j) x).
  - f_equal. apply list_eq; intros i.
    destruct (lt_dec i (Z.to_nat j)) as [Hilt | Hige].
    + rewrite !lookup_take_lt; [|lia..].
      rewrite !lookup_drop list_lookup_insert_ne; [reflexivity | lia].
    + rewrite !lookup_take_ge; [reflexivity | lia..].
  - rewrite lookup_drop.
    replace (Z.to_nat off + Z.to_nat j)%nat with (Z.to_nat (off + j)) by lia.
    apply list_lookup_insert_eq; lia.
Qed.

Definition add_buf_clause (io : IncOrigData) : SatModel.clause :=
  take (Z.to_nat io.(io_add_buf_len)) io.(l_add_buf).

Definition uvar_fn_of (N : Z) (ip : IncProtData) (v : Z) : bool :=
  (1 <=? v) && (v <=? N) && negb (Z.eqb (z_nth ip.(l_uvar) v 0) 0).

Definition frozen_fn_of (N : Z) (ip : IncProtData) (v : Z) : bool :=
  (1 <=? v) && (v <=? N) && (0 <? z_nth ip.(l_frozen) v 0).

Definition prot_fn_of (N : Z) (ip : IncProtData) (v : Z) : bool :=
  (1 <=? v) && (v <=? N) && negb (Z.eqb (z_nth ip.(l_prot) v 0) 0).

Definition tainted_fn_of (N : Z) (ip : IncProtData) (v : Z) : bool :=
  (1 <=? v) && (v <=? N) && negb (Z.eqb (z_nth ip.(l_tainted) v 0) 0).

Definition assump_list_of (iq : IncQueryData) : list SatModel.lit :=
  take (Z.to_nat iq.(iq_num_assumptions)) iq.(l_assump).

Definition opt_constraint_of (iq : IncQueryData) : option SatModel.clause :=
  if iq.(iq_has_constraint) then
    if iq.(iq_unsat_constraint) then Some []
    else Some (take (Z.to_nat iq.(iq_csz)) iq.(l_cbuf))
  else None.

Definition cbld_clause_of (iq : IncQueryData) : list SatModel.lit :=
  take (Z.to_nat iq.(iq_cbld_len)) iq.(l_cbld).

Definition failed_fn_of (N : Z) (iq : IncQueryData) (lit : SatModel.lit) : bool :=
  if Z.eqb lit 0 then false
  else if Z.abs lit <=? N
       then negb (Z.eqb (z_nth iq.(l_failed) (CdclModel.model_lit_index lit) 0) 0)
       else false.

#[local] Lemma NoDup_app {A : Type} (l1 l2 : list A) :
  NoDup (l1 ++ l2) <-> NoDup l1 /\ (forall x, In x l1 -> ~ In x l2) /\ NoDup l2.
Proof.
  induction l1 as [|a l1 IH]; simpl; split.
  - intros H; split; [constructor | split; [intros _ [] | exact H]].
  - intros (_ & _ & H); exact H.
  - intros H; inversion H as [| ? ? Hna Hnd]; subst.
    apply IH in Hnd as (H1 & Hdisj & H2).
    split; [constructor; [intros Ha; apply Hna, in_or_app; left; exact Ha | exact H1] | split; [|exact H2]].
    intros x [-> | Hx] Hx2; [apply Hna, in_or_app; right; exact Hx2 | exact (Hdisj x Hx Hx2)].
  - intros (H1 & Hdisj & H2); inversion H1 as [| ? ? Hna H1']; subst.
    constructor.
    + intros Hin; apply in_app_or in Hin as [Hin | Hin]; [exact (Hna Hin) | exact (Hdisj a (or_introl eq_refl) Hin)].
    + apply IH; refine (conj H1' (conj (fun x Hx => Hdisj x (or_intror Hx)) H2)).
Qed.

Lemma Forall_lookup_Z {A : Type} (P : A -> Prop) (xs : list A) (i : nat) (x : A) :
  List.Forall P xs -> xs !! i = Some x -> P x.
Proof.
  intros Hall Hlk. rewrite Forall_forall in Hall.
  apply Hall, In_iff_lookup. exists i. exact Hlk.
Qed.

Lemma nodup_valid_vars_len_le (N : Z) (cl : list Z) :
  0 <= N ->
  NoDup (map SatModel.lit_var cl) ->
  List.Forall (CdclModel.valid_lit_n N) cl ->
  Z.of_nat (length cl) <= N.
Proof.
  intros HN Hnd Hval.
  assert (Hincl : incl (map (fun l => Z.to_nat (SatModel.lit_var l)) cl)
                       (seq 1 (Z.to_nat N))).
  { intros vn Hvn. apply in_map_iff in Hvn as [l [<- Hl]].
    rewrite Forall_forall in Hval.
    pose proof (CdclModel.valid_lit_n_var _ _ (Hval l Hl)).
    apply in_seq. lia. }
  assert (Hnd_nat : NoDup (map (fun l => Z.to_nat (SatModel.lit_var l)) cl)).
  { clear -Hnd Hval.
    induction cl as [|a rest IH]; simpl in *; [constructor|].
    inversion Hnd as [| ? ? Hna Hndr]; subst.
    inversion Hval as [| ? ? Hva Hvr]; subst.
    constructor.
    - intros Hin. apply in_map_iff in Hin as [b [Heq Hb]].
      pose proof (CdclModel.valid_lit_n_var _ _ Hva).
      rewrite Forall_forall in Hvr.
      pose proof (CdclModel.valid_lit_n_var _ _ (Hvr b Hb)).
      apply Hna, in_map_iff. exists b. split; [lia | exact Hb].
    - exact (IH Hndr Hvr). }
  pose proof (NoDup_incl_length Hnd_nat Hincl) as Hle.
  rewrite length_map length_seq in Hle.
  change (Datatypes.length cl) with (length cl) in Hle. lia.
Qed.

Lemma sat_clause_equiv_snoc_dup (c : SatModel.clause) (l : SatModel.lit) (V : SatModel.valuation) :
  In l c ->
  (SatModel.sat_clause V (c ++ [l]) <-> SatModel.sat_clause V c).
Proof.
  intros Hin. unfold SatModel.sat_clause. rewrite !Exists_exists.
  split; intros [x [Hx Hev]]; exists x; split; try exact Hev.
  - apply in_app_or in Hx as [Hc | [<- | []]]; assumption.
  - apply in_or_app; left; exact Hx.
Qed.

Lemma sat_clause_snoc_iff (c : SatModel.clause) (l : SatModel.lit) (V : SatModel.valuation) :
  SatModel.sat_clause V (c ++ [l]) <->
  (SatModel.sat_clause V c \/ SatModel.eval_lit V l = true).
Proof.
  unfold SatModel.sat_clause. rewrite !Exists_exists.
  split.
  - intros [x [Hx Hev]].
    apply in_app_or in Hx as [Hc | [<- | []]].
    + left; exists x; exact (conj Hc Hev).
    + right; exact Hev.
  - intros [[x [Hx Hev]] | Hev].
    + exists x; split; [apply in_or_app; left; exact Hx | exact Hev].
    + exists l; split; [apply in_or_app; right; left; reflexivity | exact Hev].
Qed.

Lemma taut_clause_always_sat (c : SatModel.clause) (l : SatModel.lit) (V : SatModel.valuation) :
  l <> 0 ->
  In (-l) c ->
  SatModel.sat_clause V (c ++ [l]).
Proof.
  intros Hnz Hin. unfold SatModel.sat_clause. apply Exists_exists.
  destruct (SatModel.eval_lit V l) eqn:Hev.
  - exists l. split; [apply in_or_app; right; left; reflexivity | exact Hev].
  - exists (-l). split; [apply in_or_app; left; exact Hin|].
    pose proof (SatModel.eval_lit_neg V l Hnz) as Hneg.
    unfold SatModel.lit_neg in Hneg. rewrite Hev in Hneg; simpl in Hneg. exact Hneg.
Qed.

(* ========================================================================== *)
(** ** 3. Incremental Sub-Bundle Well-Formedness & Global Invariants          *)
(* ========================================================================== *)

Record IncCtrlWF (N : Z) (ic : IncCtrlData) : Prop := {
  icwf_cap_bnd : int_bound ic.(ic_var_cap);
  icwf_al_bnd  : 0 <= ic.(ic_assump_level) <= N;
}.

Record IncOrigWF (N : Z) (uvar_fn : SatModel.var -> bool) (io : IncOrigData) : Prop := {
  iowf_cl_bnd   : 0 <= io.(io_num_orig_clauses) <= io.(io_orig_clause_cap);
  iowf_ccap_bnd : io.(io_orig_clause_cap) <= MAX_ARENA_CAP;
  iowf_lits_bnd : 0 <= io.(io_num_orig_lits) <= io.(io_orig_lits_cap);
  iowf_lcap_bnd : io.(io_orig_lits_cap) <= MAX_ARENA_CAP;
  iowf_sync_bnd : 0 <= io.(io_synced_orig_clauses) <= io.(io_num_orig_clauses);
  iowf_abuf_bnd : 0 <= io.(io_add_buf_len) <= N;

  iowf_len_off  : Z.of_nat (length io.(l_orig_off))  = io.(io_orig_clause_cap);
  iowf_len_len  : Z.of_nat (length io.(l_orig_len))  = io.(io_orig_clause_cap);
  iowf_len_lits : Z.of_nat (length io.(l_orig_lits)) = io.(io_orig_lits_cap);
  iowf_len_abuf : Z.of_nat (length io.(l_add_buf))   = N + 2;

  iowf_ib_off  : List.Forall int_bound io.(l_orig_off);
  iowf_ib_len  : List.Forall int_bound io.(l_orig_len);
  iowf_ib_lits : List.Forall int_bound io.(l_orig_lits);
  iowf_ib_abuf : List.Forall int_bound io.(l_add_buf);

  iowf_clauses :
    forall cid : Z, 0 <= cid < io.(io_num_orig_clauses) ->
      let off := z_nth io.(l_orig_off) cid 0 in
      let len := z_nth io.(l_orig_len) cid 0 in
      0 <= off /\
      1 <= len <= N /\
      off + len <= io.(io_num_orig_lits) /\
      List.Forall (fun l => CdclModel.valid_lit_n N l /\
                            uvar_fn (SatModel.lit_var l) = true)
                  (orig_clause_at io cid);

  iowf_orig_nodup :
    forall cid : Z, 0 <= cid < io.(io_num_orig_clauses) ->
      NoDup (map SatModel.lit_var (orig_clause_at io cid));

  iowf_abuf_nodup :
    NoDup (map SatModel.lit_var (add_buf_clause io));
  iowf_abuf_valid :
    List.Forall (fun l => CdclModel.valid_lit_n N l /\
                          uvar_fn (SatModel.lit_var l) = true)
                (add_buf_clause io);
}.

Record IncProtWF (N : Z) (ip : IncProtData) : Prop := {
  ipwf_np_bnd   : 0 <= ip.(ip_num_protected) <= N;
  ipwf_ecap_bnd : 0 <= ip.(ip_ext_ent_cap) <= MAX_ARENA_CAP;

  ipwf_len_uvar    : Z.of_nat (length ip.(l_uvar))    = N + 1;
  ipwf_len_frozen  : Z.of_nat (length ip.(l_frozen))  = N + 1;
  ipwf_len_prot    : Z.of_nat (length ip.(l_prot))    = N + 1;
  ipwf_len_tainted : Z.of_nat (length ip.(l_tainted)) = N + 1;
  ipwf_len_ext_ent : Z.of_nat (length ip.(l_ext_ent)) = ip.(ip_ext_ent_cap);

  ipwf_ib_uvar    : List.Forall (fun x => x = 0 \/ x = 1) ip.(l_uvar);
  ipwf_ib_frozen  : List.Forall (fun x => 0 <= x <= 1000000000) ip.(l_frozen);
  ipwf_ib_prot    : List.Forall (fun x => x = 0 \/ x = 1) ip.(l_prot);
  ipwf_ib_tainted : List.Forall (fun x => x = 0 \/ x = 1) ip.(l_tainted);
  ipwf_ib_ext_ent : List.Forall (fun x => x = 0 \/ x = 1) ip.(l_ext_ent);
}.

Record IncQueryWF (N : Z) (uvar_fn : SatModel.var -> bool) (iq : IncQueryData) : Prop := {
  iqwf_na_bnd   : 0 <= iq.(iq_num_assumptions) <= iq.(iq_assump_cap);
  iqwf_acap_bnd : iq.(iq_assump_cap) <= MAX_ARENA_CAP;
  iqwf_cbld_bnd : 0 <= iq.(iq_cbld_len) <= N;
  iqwf_csz_bnd  : 0 <= iq.(iq_csz) <= N;

  iqwf_len_assump : Z.of_nat (length iq.(l_assump)) = iq.(iq_assump_cap);
  iqwf_len_failed : Z.of_nat (length iq.(l_failed)) = 2 * N + 2;
  iqwf_len_cbld   : Z.of_nat (length iq.(l_cbld))   = N + 2;
  iqwf_len_cbuf   : Z.of_nat (length iq.(l_cbuf))   = N + 2;

  iqwf_ib_assump : List.Forall int_bound iq.(l_assump);
  iqwf_ib_failed : List.Forall (fun x => x = 0 \/ x = 1) iq.(l_failed);
  iqwf_ib_cbld   : List.Forall int_bound iq.(l_cbld);
  iqwf_ib_cbuf   : List.Forall int_bound iq.(l_cbuf);

  iqwf_assumps :
    List.Forall (fun a => CdclModel.valid_lit_n N a /\
                          uvar_fn (SatModel.lit_var a) = true)
                (assump_list_of iq);

  iqwf_cbld_nodup :
    NoDup (map SatModel.lit_var (cbld_clause_of iq));
  iqwf_cbld_valid :
    List.Forall (fun l => CdclModel.valid_lit_n N l /\
                          uvar_fn (SatModel.lit_var l) = true)
                (cbld_clause_of iq);

  iqwf_constrain :
    iq.(iq_has_constraint) = true ->
    (iq.(iq_unsat_constraint) = true /\ iq.(iq_csz) = 0) \/
    (iq.(iq_unsat_constraint) = false /\
     1 <= iq.(iq_csz) <= N /\
     List.Forall (fun l => CdclModel.valid_lit_n N l /\
                           uvar_fn (SatModel.lit_var l) = true)
                 (take (Z.to_nat iq.(iq_csz)) iq.(l_cbuf)));
}.

Record IncScratchWF (N : Z) (sc : IncScratchData) : Prop := {
  iswf_reph_bnd  : 0 <= sc.(is_rephase_count) <= 100000000;
  iswf_rng_bnd   : int_bound sc.(is_walk_rng);
  iswf_nreph_bnd : 0 <= sc.(is_next_rephase) <= 1100000000;

  iswf_len_lmark : Z.of_nat (length sc.(l_lmark)) = 2 * N + 2;
  iswf_len_work  : Z.of_nat (length sc.(l_work))  = 2 * N + 2;
  iswf_len_dom   : Z.of_nat (length sc.(l_dom))   = N + 1;
  iswf_len_bphs  : Z.of_nat (length sc.(l_bphs))  = N + 1;
  iswf_len_gt    : Z.of_nat (length sc.(l_gt))    = N + 1;
  iswf_len_g1    : Z.of_nat (length sc.(l_g1))    = N + 1;
  iswf_len_g2    : Z.of_nat (length sc.(l_g2))    = N + 1;
  iswf_len_g3    : Z.of_nat (length sc.(l_g3))    = N + 1;

  iswf_lmark_zero : List.Forall (eq 0) sc.(l_lmark);
  iswf_ib_work    : List.Forall int_bound sc.(l_work);
  iswf_dom_zero   : List.Forall (eq 0) sc.(l_dom);
  iswf_ib_bphs    : List.Forall (fun x => x = -1 \/ x = 1) sc.(l_bphs);
  iswf_ib_gt      : List.Forall int_bound sc.(l_gt);
  iswf_ib_g1      : List.Forall int_bound sc.(l_g1);
  iswf_ib_g2      : List.Forall int_bound sc.(l_g2);
  iswf_ib_g3      : List.Forall int_bound sc.(l_g3);
}.

Lemma IncOrigWF_uvar_mono (N : Z) (u1 u2 : SatModel.var -> bool) (io : IncOrigData) :
  (forall v, u1 v = true -> u2 v = true) ->
  IncOrigWF N u1 io ->
  IncOrigWF N u2 io.
Proof.
  intros Hmono Hwf. destruct Hwf. constructor; try assumption.
  - intros cid Hcid.
    destruct (iowf_clauses0 cid Hcid) as [H1 [H2 [H3 H4]]].
    refine (conj H1 (conj H2 (conj H3 _))).
    eapply Forall_impl; [|exact H4].
    intros l [Hvl Hul]; exact (conj Hvl (Hmono _ Hul)).
  - eapply Forall_impl; [|exact iowf_abuf_valid0].
    intros l [Hvl Hul]; exact (conj Hvl (Hmono _ Hul)).
Qed.

Lemma IncQueryWF_uvar_mono (N : Z) (u1 u2 : SatModel.var -> bool) (iq : IncQueryData) :
  (forall v, u1 v = true -> u2 v = true) ->
  IncQueryWF N u1 iq ->
  IncQueryWF N u2 iq.
Proof.
  intros Hmono Hwf. destruct Hwf. constructor; try assumption.
  - eapply Forall_impl; [|exact iqwf_assumps0].
    intros l [Hvl Hul]; exact (conj Hvl (Hmono _ Hul)).
  - eapply Forall_impl; [|exact iqwf_cbld_valid0].
    intros l [Hvl Hul]; exact (conj Hvl (Hmono _ Hul)).
  - intros Hhc.
    destruct (iqwf_constrain0 Hhc) as [Hl | [Hu [Hsz Hfl]]]; [left; exact Hl | right].
    refine (conj Hu (conj Hsz _)).
    eapply Forall_impl; [|exact Hfl].
    intros l [Hvl Hul]; exact (conj Hvl (Hmono _ Hul)).
Qed.

(** Master Inter-Call Incremental Invariant (`IncIdleInv`): *)
Record IncIdleInv
    (F_Added : SatModel.cnf)
    (C_pending : SatModel.clause)
    (CB_pending : SatModel.clause)
    (idt : IncData) : Prop := {
  iii_kernel    : KernelInv (F_kernel_idle idt) idt.(id_kd);
  iii_perm_sync : idt.(id_ctrl).(ic_perm_unsat) = true ->
                  idt.(id_kd).(kd_core).(kc_unsat) = true;
  iii_lvl0      : idt.(id_kd).(kd_core).(kc_unsat) = false ->
                  idt.(id_kd).(kd_core).(kc_level) = 0 /\
                  idt.(id_ctrl).(ic_assump_level) = 0;

  iii_ctrl    : IncCtrlWF idt.(id_kd).(kd_core).(kc_max_var) idt.(id_ctrl);
  iii_orig    : IncOrigWF idt.(id_kd).(kd_core).(kc_max_var)
                          (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot))
                          idt.(id_orig);
  iii_prot    : IncProtWF idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot);
  iii_query   : IncQueryWF idt.(id_kd).(kd_core).(kc_max_var)
                           (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot))
                           idt.(id_query);
  iii_scratch : IncScratchWF idt.(id_kd).(kd_core).(kc_max_var) idt.(id_scratch);

  iii_added_sem :
    (idt.(id_ctrl).(ic_perm_unsat) = true -> SatModel.unsatisfiable F_Added) /\
    (idt.(id_ctrl).(ic_perm_unsat) = false ->
     InprocessingModel.equiv_cnf F_Added (F_finalized_of idt.(id_orig)));

  iii_abuf_sem :
    (idt.(id_orig).(io_add_buf_taut) = true ->
     forall V, SatModel.sat_clause V C_pending) /\
    (idt.(id_orig).(io_add_buf_taut) = false ->
     forall V, SatModel.sat_clause V C_pending <->
               SatModel.sat_clause V (add_buf_clause idt.(id_orig)));

  iii_cbld_sem :
    (idt.(id_query).(iq_cbld_taut) = true ->
     forall V, SatModel.sat_clause V CB_pending) /\
    (idt.(id_query).(iq_cbld_taut) = false ->
     (CB_pending = [] <-> idt.(id_query).(iq_cbld_len) = 0) /\
     forall V, SatModel.sat_clause V CB_pending <->
               SatModel.sat_clause V (cbld_clause_of idt.(id_query)));

  iii_restore_sem :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_prot).(ip_irred_entailed) = true ->
    entails_cnf (F_synced_of idt.(id_orig)) (F_irred_of idt.(id_kd)) /\
    (forall ei : Z,
       0 <= ei < idt.(id_kd).(kd_ext).(ke_num_ext) ->
       ei < idt.(id_prot).(ip_ext_ent_cap) ->
       z_nth idt.(id_prot).(l_ext_ent) ei 0 <> 0 ->
       SatModel.entails (F_synced_of idt.(id_orig))
                        (snd (ext_entry_at idt.(id_kd).(kd_ext) ei)));
}.

(** Master Intra-`solve()` Active Invariant (`IncActiveInv`), established by
    `restore_and_sync()` and preserved across all 14 preprocessing/inprocessing
    passes, local search, and assumption/constraint CDCL search: *)
Record IncActiveInv
    (F_Added : SatModel.cnf)
    (C_pending CB_pending : SatModel.clause)
    (idt : IncData) : Prop := {
  iai_kernel    : KernelInv (F_kernel_active idt) idt.(id_kd);
  iai_perm_sync : idt.(id_ctrl).(ic_perm_unsat) = true ->
                  idt.(id_kd).(kd_core).(kc_unsat) = true;
  iai_synced    : idt.(id_orig).(io_synced_orig_clauses) = idt.(id_orig).(io_num_orig_clauses);
  iai_al_bnd    : 0 <= idt.(id_ctrl).(ic_assump_level) <= idt.(id_kd).(kd_core).(kc_level);

  iai_ctrl    : IncCtrlWF idt.(id_kd).(kd_core).(kc_max_var) idt.(id_ctrl);
  iai_orig    : IncOrigWF idt.(id_kd).(kd_core).(kc_max_var)
                          (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot))
                          idt.(id_orig);
  iai_prot    : IncProtWF idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot);
  iai_query   : IncQueryWF idt.(id_kd).(kd_core).(kc_max_var)
                           (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot))
                           idt.(id_query);
  iai_scratch : IncScratchWF idt.(id_kd).(kd_core).(kc_max_var) idt.(id_scratch);

  iai_added_sem :
    (idt.(id_ctrl).(ic_perm_unsat) = true -> SatModel.unsatisfiable F_Added) /\
    (idt.(id_ctrl).(ic_perm_unsat) = false ->
     InprocessingModel.equiv_cnf F_Added (F_finalized_of idt.(id_orig)));

  iai_abuf_sem :
    (idt.(id_orig).(io_add_buf_taut) = true ->
     forall V, SatModel.sat_clause V C_pending) /\
    (idt.(id_orig).(io_add_buf_taut) = false ->
     forall V, SatModel.sat_clause V C_pending <->
               SatModel.sat_clause V (add_buf_clause idt.(id_orig)));

  iai_cbld_sem :
    (idt.(id_query).(iq_cbld_taut) = true ->
     forall V, SatModel.sat_clause V CB_pending) /\
    (idt.(id_query).(iq_cbld_taut) = false ->
     (CB_pending = [] <-> idt.(id_query).(iq_cbld_len) = 0) /\
     forall V, SatModel.sat_clause V CB_pending <->
               SatModel.sat_clause V (cbld_clause_of idt.(id_query)));

  iai_prot_cover :
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    let prot := prot_fn_of N idt.(id_prot) in
    (forall v, 1 <= v <= N -> frozen_fn_of N idt.(id_prot) v = true -> prot v = true) /\
    (idt.(id_ctrl).(ic_perm_unsat) = false ->
     idt.(id_kd).(kd_core).(kc_unsat) = false ->
     forall v, 1 <= v <= N -> prot v = true ->
       elim_of_core idt.(id_kd).(kd_core) v = false) /\
    List.Forall (fun a => prot (SatModel.lit_var a) = true) (assump_list_of idt.(id_query)) /\
    (match opt_constraint_of idt.(id_query) with
     | None   => True
     | Some c => c <> [] /\ List.Forall (fun l => prot (SatModel.lit_var l) = true) c
     end) /\
    (idt.(id_prot).(ip_num_protected) = 0 -> forall v, prot v = false);

  iai_assump_levels :
    forall d : Z, 1 <= d <= idt.(id_ctrl).(ic_assump_level) ->
      In (z_nth idt.(id_kd).(kd_core).(l_trail)
            (control_of_core idt.(id_kd).(kd_core) d) 0)
         (assump_list_of idt.(id_query));

  iai_above_assump :
    let c := idt.(id_kd).(kd_core) in
    let al := idt.(id_ctrl).(ic_assump_level) in
    c.(kc_level) > al ->
    (forall a, In a (assump_list_of idt.(id_query)) ->
       assign_of_core c a = 1 /\ vlevel_of_core c (SatModel.lit_var a) <= al) /\
    (idt.(id_query).(iq_has_constraint) = true ->
       exists cl,
         In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
         assign_of_core c cl = 1 /\
         vlevel_of_core c (SatModel.lit_var cl) <= al + 1);

  iai_uspi_protected :
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    0 < idt.(id_prot).(ip_num_protected) ->
    AdvancedInprocModel.UserStrongPreInprocInv
      (uvar_fn_of N idt.(id_prot))
      (F_finalized_of idt.(id_orig))
      (F_irred_of idt.(id_kd))
      (stk_of_ext idt.(id_kd).(kd_ext)) /\
    IncrementalModel.WitnessesAvoid
      (prot_fn_of N idt.(id_prot))
      (stk_of_ext idt.(id_kd).(kd_ext));

  iai_restore_sem :
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_prot).(ip_irred_entailed) = true ->
    entails_cnf (F_finalized_of idt.(id_orig)) (F_irred_of idt.(id_kd)) /\
    (forall ei : Z,
       0 <= ei < idt.(id_kd).(kd_ext).(ke_num_ext) ->
       ei < idt.(id_prot).(ip_ext_ent_cap) ->
       z_nth idt.(id_prot).(l_ext_ent) ei 0 <> 0 ->
       SatModel.entails (F_finalized_of idt.(id_orig))
                        (snd (ext_entry_at idt.(id_kd).(kd_ext) ei)));
}.

(** Transition from `IncActiveInv` back to `IncIdleInv` at level 0: *)
Lemma active_to_idle_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause) (idt : IncData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_kd).(kd_core).(kc_level) = 0 ->
  idt.(id_ctrl).(ic_assump_level) = 0 ->
  IncIdleInv F_Added C_pending CB_pending idt.
Proof.
  intros Hact Hlvl0 Hal0.
  assert (Hfs : F_synced_of idt.(id_orig) = F_finalized_of idt.(id_orig)).
  { unfold F_synced_of, F_finalized_of.
    rewrite (iai_synced _ _ _ _ Hact). reflexivity. }
  assert (Hfk : F_kernel_idle idt = F_kernel_active idt).
  { unfold F_kernel_idle, F_kernel_active. rewrite Hfs. reflexivity. }
  constructor.
  - rewrite Hfk. exact (iai_kernel _ _ _ _ Hact).
  - exact (iai_perm_sync _ _ _ _ Hact).
  - intros _. exact (conj Hlvl0 Hal0).
  - exact (iai_ctrl _ _ _ _ Hact).
  - exact (iai_orig _ _ _ _ Hact).
  - exact (iai_prot _ _ _ _ Hact).
  - exact (iai_query _ _ _ _ Hact).
  - exact (iai_scratch _ _ _ _ Hact).
  - exact (iai_added_sem _ _ _ _ Hact).
  - exact (iai_abuf_sem _ _ _ _ Hact).
  - exact (iai_cbld_sem _ _ _ _ Hact).
  - rewrite Hfs. exact (iai_restore_sem _ _ _ _ Hact).
Qed.

Lemma active_unsat_to_idle_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause) (idt : IncData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_kd).(kd_core).(kc_unsat) = true ->
  IncIdleInv F_Added C_pending CB_pending idt.
Proof.
  intros Hact Hku.
  assert (Hfs : F_synced_of idt.(id_orig) = F_finalized_of idt.(id_orig)).
  { unfold F_synced_of, F_finalized_of.
    rewrite (iai_synced _ _ _ _ Hact). reflexivity. }
  assert (Hfk : F_kernel_idle idt = F_kernel_active idt).
  { unfold F_kernel_idle, F_kernel_active. rewrite Hfs. reflexivity. }
  constructor.
  - rewrite Hfk. exact (iai_kernel _ _ _ _ Hact).
  - exact (iai_perm_sync _ _ _ _ Hact).
  - intros Hbad; congruence.
  - exact (iai_ctrl _ _ _ _ Hact).
  - exact (iai_orig _ _ _ _ Hact).
  - exact (iai_prot _ _ _ _ Hact).
  - exact (iai_query _ _ _ _ Hact).
  - exact (iai_scratch _ _ _ _ Hact).
  - exact (iai_added_sem _ _ _ _ Hact).
  - exact (iai_abuf_sem _ _ _ _ Hact).
  - exact (iai_cbld_sem _ _ _ _ Hact).
  - rewrite Hfs. exact (iai_restore_sem _ _ _ _ Hact).
Qed.

Definition query_clear_constraint (iq : IncQueryData) (failed_con : bool) : IncQueryData :=
  {| iq_num_assumptions  := iq.(iq_num_assumptions);
     iq_assump_cap       := iq.(iq_assump_cap);
     iq_has_constraint   := false;
     iq_unsat_constraint := false;
     iq_failed_con       := failed_con;
     iq_cbld_len         := iq.(iq_cbld_len);
     iq_cbld_taut        := iq.(iq_cbld_taut);
     iq_csz              := 0;
     p_assump := iq.(p_assump);  l_assump := iq.(l_assump);
     p_failed := iq.(p_failed);  l_failed := iq.(l_failed);
     p_cbld   := iq.(p_cbld);    l_cbld   := iq.(l_cbld);
     p_cbuf   := iq.(p_cbuf);    l_cbuf   := iq.(l_cbuf) |}.

Lemma query_clear_constraint_wf (N : Z) (uvar_fn : SatModel.var -> bool)
    (iq : IncQueryData) (fc : bool) :
  0 <= N ->
  IncQueryWF N uvar_fn iq ->
  IncQueryWF N uvar_fn (query_clear_constraint iq fc).
Proof.
  intros HN Hwf. destruct Hwf.
  constructor; simpl; try assumption; try lia.
Qed.

(** Terminal SAT Soundness Bridge from `IncActiveInv`: *)
Theorem active_sat_post_sound
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (V_cur M_ext' : SatModel.valuation) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  idt.(id_kd).(kd_core).(kc_unsat) = false ->
  let N := idt.(id_kd).(kd_core).(kc_max_var) in
  let A_cur := assump_list_of idt.(id_query) in
  let C_opt := opt_constraint_of idt.(id_query) in
  SatModel.sat_cnf V_cur (F_irred_of idt.(id_kd)) ->
  (forall a, In a A_cur -> SatModel.eval_lit V_cur a = true) ->
  (match C_opt with None => True | Some c => SatModel.sat_clause V_cur c end) ->
  (forall v, 1 <= v <= N ->
     M_ext' v = InprocessingModel.extend_stack (stk_of_ext idt.(id_kd).(kd_ext)) V_cur v) ->
  inc_solve_post_state F_Added A_cur C_opt 10 M_ext'
    (failed_fn_of N idt.(id_query)) idt.(id_query).(iq_failed_con).
Proof.
  intros Hact Hpu Hku N A_cur C_opt HV_cur HV_A HV_C HM_ag.
  left. split; [reflexivity|].
  pose proof (iai_orig _ _ _ _ Hact) as Horig.
  pose proof (iai_prot _ _ _ _ Hact) as Hprot.
  pose proof (iai_query _ _ _ _ Hact) as Hqry.
  pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu) as Heq_added.
  destruct (iai_prot_cover _ _ _ _ Hact) as [_ [_ [HA_prot [HC_prot Hnp0]]]].
  set (V_ext := InprocessingModel.extend_stack (stk_of_ext idt.(id_kd).(kd_ext)) V_cur).
  assert (Hag_fin : forall c, In c (F_finalized_of idt.(id_orig)) ->
    forall l, In l c -> V_ext (SatModel.lit_var l) = M_ext' (SatModel.lit_var l)).
  { intros c Hc l Hl.
    unfold F_finalized_of, F_orig_up_to in Hc.
    apply in_map_iff in Hc as [cid [<- Hcid]].
    apply in_map_iff in Hcid as [i [<- Hi]].
    apply in_seq in Hi.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iai_kernel _ _ _ _ Hact))).
    destruct (iowf_clauses _ _ _ Horig (Z.of_nat i) ltac:(lia)) as [_ [_ [_ Hcl]]].
    rewrite Forall_forall in Hcl.
    destruct (Hcl l Hl) as [Hvl _].
    pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hvb.
    symmetry. exact (HM_ag (SatModel.lit_var l) Hvb). }
  pose proof (ipwf_np_bnd _ _ Hprot) as Hnp_bnd.
  destruct (Z.eq_dec idt.(id_prot).(ip_num_protected) 0) as [Hnp_eq0 | Hnp_gt0].
  - pose proof (Hnp0 Hnp_eq0) as Hprot_false.
    assert (HA_nil : A_cur = []).
    { unfold A_cur in *.
      destruct (assump_list_of idt.(id_query)) as [|a rest]; [reflexivity|].
      inversion HA_prot as [| ? ? Ha_p _]; subst.
      rewrite Hprot_false in Ha_p. discriminate. }
    assert (HC_none : C_opt = None).
    { unfold C_opt in *.
      destruct (opt_constraint_of idt.(id_query)) as [[|l ls]|]; [| |reflexivity].
      - destruct HC_prot as [Hne _]; exfalso; exact (Hne eq_refl).
      - destruct HC_prot as [_ Hfl]. inversion Hfl as [| ? ? Hl_p _]; subst.
        rewrite Hprot_false in Hl_p. discriminate. }
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    unfold F_kernel_active in Hkinv; rewrite Hpu in Hkinv.
    destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hku) as [Hpre _].
    pose proof (InprocessingModel.pi_extend_sound _ _ _ Hpre V_cur HV_cur) as HV_ext_fin.
    assert (HM_fin : SatModel.sat_cnf M_ext' (F_finalized_of idt.(id_orig))).
    { unfold SatModel.sat_cnf in HV_ext_fin |- *.
      rewrite Forall_forall in HV_ext_fin. apply Forall_forall.
      intros c Hc.
      exact (proj1 (AdvancedInprocModel.sat_clause_agree V_ext M_ext' c (Hag_fin c Hc))
                   (HV_ext_fin c Hc)). }
    pose proof (proj2 (Heq_added M_ext') HM_fin) as HM_added.
    rewrite HA_nil HC_none.
    refine (conj _ (conj HM_added (conj (fun _ H => False_ind _ H) I))).
    exists M_ext'. unfold IncrementalModel.full_query_cnf; simpl.
    rewrite app_nil_r. exact HM_added.
  - assert (Hpos : 0 < idt.(id_prot).(ip_num_protected)) by lia.
    destruct (iai_uspi_protected _ _ _ _ Hact Hpu Hku Hpos) as [Huspi Haw].
    assert (HC_prot' : match C_opt with None => True | Some c => List.Forall (fun l => prot_fn_of N idt.(id_prot) (SatModel.lit_var l) = true) c end).
    { unfold C_opt. destruct (opt_constraint_of idt.(id_query)) as [c|]; [exact (proj2 HC_prot) | exact Logic.I]. }
    destruct (IncrementalModel.incremental_sat_sound
                (uvar_fn_of N idt.(id_prot))
                (prot_fn_of N idt.(id_prot))
                (F_finalized_of idt.(id_orig))
                (F_irred_of idt.(id_kd))
                A_cur C_opt
                (stk_of_ext idt.(id_kd).(kd_ext))
                V_cur
                Huspi Haw HA_prot HC_prot' HV_cur HV_A HV_C)
      as [HV_ext_fin [HV_ext_A [HV_ext_C _]]].
    fold V_ext in HV_ext_fin, HV_ext_A, HV_ext_C.
    assert (HM_fin : SatModel.sat_cnf M_ext' (F_finalized_of idt.(id_orig))).
    { unfold SatModel.sat_cnf in HV_ext_fin |- *.
      rewrite Forall_forall in HV_ext_fin. apply Forall_forall.
      intros c Hc.
      exact (proj1 (AdvancedInprocModel.sat_clause_agree V_ext M_ext' c (Hag_fin c Hc))
                   (HV_ext_fin c Hc)). }
    pose proof (proj2 (Heq_added M_ext') HM_fin) as HM_added.
    assert (HM_A : forall a, In a A_cur -> SatModel.eval_lit M_ext' a = true).
    { intros a Ha.
      pose proof (iqwf_assumps _ _ _ Hqry) as Hfa.
      rewrite Forall_forall in Hfa.
      destruct (Hfa a Ha) as [Hva _].
      pose proof (CdclModel.valid_lit_n_var _ _ Hva) as Hvb.
      unfold SatModel.eval_lit.
      rewrite (HM_ag (SatModel.lit_var a) Hvb).
      exact (HV_ext_A a Ha). }
    assert (HM_C : match C_opt with None => True | Some c => SatModel.sat_clause M_ext' c end).
    { unfold C_opt in *.
      destruct (opt_constraint_of idt.(id_query)) as [c|] eqn:Hco; [|exact Logic.I].
      unfold opt_constraint_of in Hco.
      destruct (iq_has_constraint (id_query idt)) eqn:Hhc; [|discriminate].
      destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Huc _] | [Huc [_ Hfc]]].
      - rewrite Huc in Hco; inversion Hco; subst c; inversion HV_ext_C.
      - rewrite Huc in Hco; inversion Hco; subst c.
        assert (Hag_c : forall l, In l (take (Z.to_nat (iq_csz (id_query idt))) (l_cbuf (id_query idt))) ->
          V_ext (SatModel.lit_var l) = M_ext' (SatModel.lit_var l)).
        { intros l Hl. rewrite Forall_forall in Hfc.
          destruct (Hfc l Hl) as [Hvl _].
          symmetry. exact (HM_ag _ (CdclModel.valid_lit_n_var _ _ Hvl)). }
        exact (proj1 (AdvancedInprocModel.sat_clause_agree V_ext M_ext' _ Hag_c) HV_ext_C). }
    refine (conj _ (conj HM_added (conj HM_A HM_C))).
    exists M_ext'. unfold IncrementalModel.full_query_cnf, SatModel.sat_cnf.
    rewrite !Forall_app.
    split; [exact HM_added|].
    split; [exact (proj2 (IncrementalModel.sat_assump_unit_cnf_iff M_ext' A_cur) HM_A) |
            exact (proj2 (IncrementalModel.sat_opt_constraint_cnf_iff M_ext' C_opt) HM_C)].
Qed.

Lemma permanent_unsat_post_sound
    (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
    (C_opt : option SatModel.clause) (M_ext' : SatModel.valuation)
    (failed_fn' : SatModel.lit -> bool) :
  SatModel.unsatisfiable F_Added ->
  (forall l, failed_fn' l = false) ->
  inc_solve_post_state F_Added A_cur C_opt 20 M_ext' failed_fn' false.
Proof.
  intros Huns Hf0.
  right. split; [reflexivity|].
  split; [intros l Hl; rewrite Hf0 in Hl; discriminate|].
  exists [].
  split; [intros x Hx; inversion Hx|].
  split; [intros l Hl; inversion Hl|].
  left. split; [reflexivity|].
  simpl; rewrite app_nil_r. exact Huns.
Qed.

Lemma empty_constraint_unsat_post_sound
    (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
    (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool) :
  (forall l, failed_fn' l = false) ->
  inc_solve_post_state F_Added A_cur (Some []) 20 M_ext' failed_fn' true.
Proof.
  intros Hf0.
  right. split; [reflexivity|].
  split; [intros l Hl; rewrite Hf0 in Hl; discriminate|].
  exists [].
  split; [intros x Hx; inversion Hx|].
  split; [intros l Hl; inversion Hl|].
  right. exists []. split; [reflexivity | split; [reflexivity|]].
  intros [V HV]. inversion HV as [| ? ? Hnil _]; inversion Hnil.
Qed.

Theorem active_assump_core_post_sound
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (C_core : list SatModel.lit)
    (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  idt.(id_kd).(kd_core).(kc_unsat) = false ->
  let A_cur := assump_list_of idt.(id_query) in
  let C_opt := opt_constraint_of idt.(id_query) in
  (forall l, failed_fn' l = true -> In l A_cur) ->
  incl C_core A_cur ->
  (forall l, In l C_core -> failed_fn' l = true) ->
  SatModel.unsatisfiable (F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core) ->
  inc_solve_post_state F_Added A_cur C_opt 20 M_ext' failed_fn' false.
Proof.
  intros Hact Hpu Hku A_cur C_opt Hf_sub Hincl Hf_sup Huns_irred.
  right. split; [reflexivity|].
  split; [exact Hf_sub|].
  exists C_core. split; [exact Hincl|].
  split; [exact Hf_sup|].
  left. split; [reflexivity|].
  pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu) as Heq_added.
  pose proof (iai_prot _ _ _ _ Hact) as Hprot.
  pose proof (iai_query _ _ _ _ Hact) as Hqry.
  destruct (iai_prot_cover _ _ _ _ Hact) as [_ [_ [HA_prot [_ Hnp0]]]].
  pose proof (ipwf_np_bnd _ _ Hprot) as Hnp_bnd.
  destruct (Z.eq_dec idt.(id_prot).(ip_num_protected) 0) as [Hnp_eq0 | Hnp_gt0].
  - pose proof (Hnp0 Hnp_eq0) as Hprot_false.
    assert (HC_nil : C_core = []).
    { destruct C_core as [|a cs]; [reflexivity|].
      pose proof (Hincl a (or_introl eq_refl)) as Ha_in.
      rewrite Forall_forall in HA_prot.
      pose proof (HA_prot a Ha_in) as Ha_p.
      rewrite Hprot_false in Ha_p; discriminate. }
    subst C_core; simpl in *; rewrite app_nil_r in Huns_irred; rewrite app_nil_r.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    unfold F_kernel_active in Hkinv; rewrite Hpu in Hkinv.
    destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hku) as [Hpre _].
    intros [V HV].
    pose proof (proj1 (Heq_added V) HV) as HV_fin.
    exact (Huns_irred (InprocessingModel.pi_unsat_sound _ _ _ Hpre (ex_intro _ V HV_fin))).
  - assert (Hpos : 0 < idt.(id_prot).(ip_num_protected)) by lia.
    destruct (iai_uspi_protected _ _ _ _ Hact Hpu Hku Hpos) as [Huspi _].
    assert (HC_uvar : List.Forall
      (fun a => uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot) (SatModel.lit_var a) = true)
      C_core).
    { rewrite Forall_forall. intros a Ha.
      pose proof (iqwf_assumps _ _ _ Hqry) as Hfa.
      rewrite Forall_forall in Hfa.
      exact (proj2 (Hfa a (Hincl a Ha))). }
    pose proof (IncrementalModel.incremental_unsat_core_transfer
                  _ _ _ _ C_core Huspi HC_uvar Huns_irred) as Huns_fin.
    intros [V HV].
    unfold SatModel.sat_cnf in HV; rewrite Forall_app in HV.
    destruct HV as [HV_add HV_core].
    apply Huns_fin. exists V.
    unfold SatModel.sat_cnf; rewrite Forall_app.
    exact (conj (proj1 (Heq_added V) HV_add) HV_core).
Qed.

Theorem active_constraint_core_post_sound
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (C_core : list SatModel.lit) (C_t : SatModel.clause)
    (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  idt.(id_kd).(kd_core).(kc_unsat) = false ->
  let A_cur := assump_list_of idt.(id_query) in
  opt_constraint_of idt.(id_query) = Some C_t ->
  (forall l, failed_fn' l = true -> In l A_cur) ->
  incl C_core A_cur ->
  (forall l, In l C_core -> failed_fn' l = true) ->
  SatModel.unsatisfiable (C_t :: F_irred_of idt.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core) ->
  inc_solve_post_state F_Added A_cur (Some C_t) 20 M_ext' failed_fn' true.
Proof.
  intros Hact Hpu Hku A_cur HC_opt Hf_sub Hincl Hf_sup Huns_irred.
  right. split; [reflexivity|].
  split; [exact Hf_sub|].
  exists C_core. split; [exact Hincl|].
  split; [exact Hf_sup|].
  right. exists C_t. split; [reflexivity | split; [reflexivity|]].
  pose proof (proj2 (iai_added_sem _ _ _ _ Hact) Hpu) as Heq_added.
  pose proof (iai_prot _ _ _ _ Hact) as Hprot.
  pose proof (iai_query _ _ _ _ Hact) as Hqry.
  destruct (iai_prot_cover _ _ _ _ Hact) as [_ [_ [_ [HC_prot Hnp0]]]].
  rewrite HC_opt in HC_prot.
  destruct HC_prot as [HC_ne HC_pr].
  destruct C_t as [|l0 ls]; [exfalso; exact (HC_ne eq_refl)|].
  assert (Hpos : 0 < idt.(id_prot).(ip_num_protected)).
  { pose proof (ipwf_np_bnd _ _ Hprot).
    destruct (Z.eq_dec idt.(id_prot).(ip_num_protected) 0) as [Heq0 | Hne0]; [|lia].
    exfalso. inversion HC_pr as [| ? ? Hl0 _]; subst.
    rewrite (Hnp0 Heq0) in Hl0; discriminate. }
  destruct (iai_uspi_protected _ _ _ _ Hact Hpu Hku Hpos) as [Huspi _].
  assert (HC_uvar : List.Forall
    (fun a => uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot) (SatModel.lit_var a) = true)
    C_core).
  { rewrite Forall_forall. intros a Ha.
    pose proof (iqwf_assumps _ _ _ Hqry) as Hfa.
    rewrite Forall_forall in Hfa.
    exact (proj2 (Hfa a (Hincl a Ha))). }
  assert (Ht_uvar : List.Forall
    (fun l => uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot) (SatModel.lit_var l) = true)
    (l0 :: ls)).
  { unfold opt_constraint_of in HC_opt.
    destruct (iq_has_constraint (id_query idt)) eqn:Hhc; [|discriminate].
    destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Huc _] | [Huc [_ Hfc]]].
    - rewrite Huc in HC_opt; discriminate.
    - rewrite Huc in HC_opt; inversion HC_opt as [Heqt].
      eapply Forall_impl; [|exact Hfc].
      intros l [_ Hul]; exact Hul. }
  pose proof (IncrementalModel.incremental_unsat_constraint_transfer
                _ _ _ _ C_core (l0 :: ls) Huspi HC_uvar Ht_uvar Huns_irred) as Huns_fin.
  intros [V HV].
  inversion HV as [| ? ? HV_ct HV_rest]; subst.
  unfold SatModel.sat_cnf in HV_rest; rewrite Forall_app in HV_rest.
  destruct HV_rest as [HV_add HV_core].
  apply Huns_fin. exists V. constructor; [exact HV_ct|].
  unfold SatModel.sat_cnf; rewrite Forall_app.
  exact (conj (proj1 (Heq_added V) HV_add) HV_core).
Qed.

(* ========================================================================== *)
(** ** 4. BRiCk Separation-Logic Sub-Bundles & `IncrementalCdclSolverRep`     *)
(* ========================================================================== *)

Ltac solve_cmp :=
  simpl; f_equal;
  first [ reflexivity
        | apply bool_decide_eq_true_2; unfold SatModel.lit_var in *; lia
        | apply bool_decide_eq_false_2; unfold SatModel.lit_var in *; lia
        | apply bool_decide_ext; unfold SatModel.lit_var in *; lia ].

Section IncHeap.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Definition incCtrlR (this : ptr) (q : Qp) (ic : IncCtrlData) : mpred :=
    this ,, _field (Field inc_cls (field_name.Id "k"))               |-> primR k_ptr_ty q$m (Vptr ic.(ic_kp)) **
    this ,, _field (Field inc_cls (field_name.Id "var_cap"))         |-> primR Tint q$m (Vint ic.(ic_var_cap)) **
    this ,, _field (Field inc_cls (field_name.Id "perm_unsat"))      |-> primR Tbool q$m (Vbool ic.(ic_perm_unsat)) **
    this ,, _field (Field inc_cls (field_name.Id "assump_conflict")) |-> primR Tbool q$m (Vbool ic.(ic_assump_conflict)) **
    this ,, _field (Field inc_cls (field_name.Id "assump_level"))    |-> primR Tint q$m (Vint ic.(ic_assump_level)).

  Definition incOrigR (this : ptr) (q : Qp) (io : IncOrigData) : mpred :=
    this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"))    |-> primR Tint q$m (Vint io.(io_num_orig_clauses)) **
    this ,, _field (Field inc_cls (field_name.Id "orig_clause_cap"))     |-> primR Tint q$m (Vint io.(io_orig_clause_cap)) **
    this ,, _field (Field inc_cls (field_name.Id "num_orig_lits"))       |-> primR Tint q$m (Vint io.(io_num_orig_lits)) **
    this ,, _field (Field inc_cls (field_name.Id "orig_lits_cap"))       |-> primR Tint q$m (Vint io.(io_orig_lits_cap)) **
    this ,, _field (Field inc_cls (field_name.Id "add_buf_len"))         |-> primR Tint q$m (Vint io.(io_add_buf_len)) **
    this ,, _field (Field inc_cls (field_name.Id "add_buf_taut"))        |-> primR Tbool q$m (Vbool io.(io_add_buf_taut)) **
    this ,, _field (Field inc_cls (field_name.Id "synced_orig_clauses")) |-> primR Tint q$m (Vint io.(io_synced_orig_clauses)) **
    this ,, _field (Field inc_cls (field_name.Id "orig_off"))            |-> primR (Tptr Tint) q$m (Vptr io.(p_orig_off)) **
    this ,, _field (Field inc_cls (field_name.Id "orig_len"))            |-> primR (Tptr Tint) q$m (Vptr io.(p_orig_len)) **
    this ,, _field (Field inc_cls (field_name.Id "orig_lits"))           |-> primR (Tptr Tint) q$m (Vptr io.(p_orig_lits)) **
    this ,, _field (Field inc_cls (field_name.Id "add_buf"))             |-> primR (Tptr Tint) q$m (Vptr io.(p_add_buf)) **
    int_arrR q io.(p_orig_off)  io.(l_orig_off) **
    int_arrR q io.(p_orig_len)  io.(l_orig_len) **
    int_arrR q io.(p_orig_lits) io.(l_orig_lits) **
    int_arrR q io.(p_add_buf)   io.(l_add_buf).

  Definition incProtR (this : ptr) (q : Qp) (ip : IncProtData) : mpred :=
    this ,, _field (Field inc_cls (field_name.Id "num_protected"))       |-> primR Tint q$m (Vint ip.(ip_num_protected)) **
    this ,, _field (Field inc_cls (field_name.Id "irred_entailed_flag")) |-> primR Tbool q$m (Vbool ip.(ip_irred_entailed)) **
    this ,, _field (Field inc_cls (field_name.Id "ext_ent_cap"))         |-> primR Tint q$m (Vint ip.(ip_ext_ent_cap)) **
    this ,, _field (Field inc_cls (field_name.Id "user_var_buf"))        |-> primR (Tptr Tint) q$m (Vptr ip.(p_uvar)) **
    this ,, _field (Field inc_cls (field_name.Id "frozen_buf"))          |-> primR (Tptr Tint) q$m (Vptr ip.(p_frozen)) **
    this ,, _field (Field inc_cls (field_name.Id "prot_buf"))            |-> primR (Tptr Tint) q$m (Vptr ip.(p_prot)) **
    this ,, _field (Field inc_cls (field_name.Id "tainted_buf"))         |-> primR (Tptr Tint) q$m (Vptr ip.(p_tainted)) **
    this ,, _field (Field inc_cls (field_name.Id "ext_entailed_buf"))    |-> primR (Tptr Tint) q$m (Vptr ip.(p_ext_ent)) **
    int_arrR q ip.(p_uvar)    ip.(l_uvar) **
    int_arrR q ip.(p_frozen)  ip.(l_frozen) **
    int_arrR q ip.(p_prot)    ip.(l_prot) **
    int_arrR q ip.(p_tainted) ip.(l_tainted) **
    int_arrR q ip.(p_ext_ent) ip.(l_ext_ent).

  Definition incQueryR (this : ptr) (q : Qp) (iq : IncQueryData) : mpred :=
    this ,, _field (Field inc_cls (field_name.Id "num_assumptions"))      |-> primR Tint q$m (Vint iq.(iq_num_assumptions)) **
    this ,, _field (Field inc_cls (field_name.Id "assump_cap"))           |-> primR Tint q$m (Vint iq.(iq_assump_cap)) **
    this ,, _field (Field inc_cls (field_name.Id "has_constraint"))       |-> primR Tbool q$m (Vbool iq.(iq_has_constraint)) **
    this ,, _field (Field inc_cls (field_name.Id "unsat_constraint"))     |-> primR Tbool q$m (Vbool iq.(iq_unsat_constraint)) **
    this ,, _field (Field inc_cls (field_name.Id "failed_con_flag"))      |-> primR Tbool q$m (Vbool iq.(iq_failed_con)) **
    this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"))  |-> primR Tint q$m (Vint iq.(iq_cbld_len)) **
    this ,, _field (Field inc_cls (field_name.Id "constrain_build_taut")) |-> primR Tbool q$m (Vbool iq.(iq_cbld_taut)) **
    this ,, _field (Field inc_cls (field_name.Id "constrain_sz"))         |-> primR Tint q$m (Vint iq.(iq_csz)) **
    this ,, _field (Field inc_cls (field_name.Id "assump_buf"))           |-> primR (Tptr Tint) q$m (Vptr iq.(p_assump)) **
    this ,, _field (Field inc_cls (field_name.Id "failed_buf"))           |-> primR (Tptr Tint) q$m (Vptr iq.(p_failed)) **
    this ,, _field (Field inc_cls (field_name.Id "constrain_build_buf"))  |-> primR (Tptr Tint) q$m (Vptr iq.(p_cbld)) **
    this ,, _field (Field inc_cls (field_name.Id "constrain_buf"))        |-> primR (Tptr Tint) q$m (Vptr iq.(p_cbuf)) **
    int_arrR q iq.(p_assump) iq.(l_assump) **
    int_arrR q iq.(p_failed) iq.(l_failed) **
    int_arrR q iq.(p_cbld)   iq.(l_cbld) **
    int_arrR q iq.(p_cbuf)   iq.(l_cbuf).

  Definition incScratchR (this : ptr) (q : Qp) (sc : IncScratchData) : mpred :=
    this ,, _field (Field inc_cls (field_name.Id "rephase_count"))  |-> primR Tint q$m (Vint sc.(is_rephase_count)) **
    this ,, _field (Field inc_cls (field_name.Id "walk_rng"))       |-> primR Tint q$m (Vint sc.(is_walk_rng)) **
    this ,, _field (Field inc_cls (field_name.Id "next_rephase"))   |-> primR Tint q$m (Vint sc.(is_next_rephase)) **
    this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"))   |-> primR (Tptr Tint) q$m (Vptr sc.(p_lmark)) **
    this ,, _field (Field inc_cls (field_name.Id "work_buf"))       |-> primR (Tptr Tint) q$m (Vptr sc.(p_work)) **
    this ,, _field (Field inc_cls (field_name.Id "dom_buf"))        |-> primR (Tptr Tint) q$m (Vptr sc.(p_dom)) **
    this ,, _field (Field inc_cls (field_name.Id "best_phase_buf")) |-> primR (Tptr Tint) q$m (Vptr sc.(p_bphs)) **
    this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"))  |-> primR (Tptr Tint) q$m (Vptr sc.(p_gt)) **
    this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"))   |-> primR (Tptr Tint) q$m (Vptr sc.(p_g1)) **
    this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"))   |-> primR (Tptr Tint) q$m (Vptr sc.(p_g2)) **
    this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"))   |-> primR (Tptr Tint) q$m (Vptr sc.(p_g3)) **
    int_arrR q sc.(p_lmark) sc.(l_lmark) **
    int_arrR q sc.(p_work)  sc.(l_work) **
    int_arrR q sc.(p_dom)   sc.(l_dom) **
    int_arrR q sc.(p_bphs)  sc.(l_bphs) **
    int_arrR q sc.(p_gt)    sc.(l_gt) **
    int_arrR q sc.(p_g1)    sc.(l_g1) **
    int_arrR q sc.(p_g2)    sc.(l_g2) **
    int_arrR q sc.(p_g3)    sc.(l_g3).

  Definition inc_rawR (this : ptr) (q : Qp) (idt : IncData) : mpred :=
    this |-> structR inc_cls q$m **
    incCtrlR    this q idt.(id_ctrl) **
    incOrigR    this q idt.(id_orig) **
    incProtR    this q idt.(id_prot) **
    incQueryR   this q idt.(id_query) **
    incScratchR this q idt.(id_scratch) **
    kernel_rawR idt.(id_ctrl).(ic_kp) q idt.(id_kd).

  Definition inc_idleR (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) : mpred :=
    inc_rawR this q idt ** [| IncIdleInv F_Added C_pending CB_pending idt |].

  Definition inc_activeR (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) : mpred :=
    inc_rawR this q idt ** [| IncActiveInv F_Added C_pending CB_pending idt |].

  #[global] Instance incCtrlR_timeless this q ic : Timeless (incCtrlR this q ic).
  Proof. unfold incCtrlR; apply _. Qed.
  #[global] Instance incOrigR_timeless this q io : Timeless (incOrigR this q io).
  Proof. unfold incOrigR; apply _. Qed.
  #[global] Instance incProtR_timeless this q ip : Timeless (incProtR this q ip).
  Proof. unfold incProtR; apply _. Qed.
  #[global] Instance incQueryR_timeless this q iq : Timeless (incQueryR this q iq).
  Proof. unfold incQueryR; apply _. Qed.
  #[global] Instance incScratchR_timeless this q sc : Timeless (incScratchR this q sc).
  Proof. unfold incScratchR; apply _. Qed.
  #[global] Instance inc_rawR_timeless this q idt : Timeless (inc_rawR this q idt).
  Proof. unfold inc_rawR; apply _. Qed.
  #[global] Instance inc_idleR_timeless this q F Cp CBp idt :
    Timeless (inc_idleR this q F Cp CBp idt).
  Proof. unfold inc_idleR; apply _. Qed.
  #[global] Instance inc_activeR_timeless this q F Cp CBp idt :
    Timeless (inc_activeR this q F Cp CBp idt).
  Proof. unfold inc_activeR; apply _. Qed.

  Definition IncMatchesAbstract
      (F_Added : SatModel.cnf)
      (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation)
      (failed_fn : SatModel.lit -> bool)
      (failed_con : bool)
      (C_pending CB_pending : SatModel.clause)
      (idt : IncData) : Prop :=
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    IncIdleInv F_Added C_pending CB_pending idt /\
    A_cur = assump_list_of idt.(id_query) /\
    C_opt = opt_constraint_of idt.(id_query) /\
    (forall v, frozen_fn v = frozen_fn_of N idt.(id_prot) v) /\
    (forall v, M_ext v = model_of_ext N idt.(id_kd).(kd_ext) v) /\
    (forall l, failed_fn l = failed_fn_of N idt.(id_query) l) /\
    failed_con = idt.(id_query).(iq_failed_con).

  Definition cadical_inc_kernelR (q : Qp)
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
           C_pending CB_pending idt |].

  Lemma cadical_inc_kernelR_timeless (p : ptr) q F_Added A_cur C_opt
      frozen_fn M_ext failed_fn failed_con :
    Timeless (p |-> cadical_inc_kernelR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con).
  Proof.
    unfold cadical_inc_kernelR.
    rewrite _at_exists; apply bi.exist_timeless => idt.
    rewrite _at_exists; apply bi.exist_timeless => Cp.
    rewrite _at_exists; apply bi.exist_timeless => CBp.
    rewrite _at_sep _at_as_Rep _at_only_provable. apply _.
  Qed.

  #[global] Instance cadical_inc_solver_rep : IncrementalCdclSolverRep := {|
    inc_solver_ty        := inc_cls;
    inc_solverR          := cadical_inc_kernelR;
    inc_solverR_timeless := cadical_inc_kernelR_timeless;
  |}.

(* ========================================================================== *)
(** ** 5. Ergonomic Statement Steppers for `IncrementalKernel`                *)
(* ========================================================================== *)

  Lemma local_Rbind_ne (ρ : region) (x y : ident) (addr p : ptr) :
    x <> y ->
    _local ρ y = p ->
    _local (Rbind x addr ρ) y = p.
  Proof.
    intros Hne Hloc.
    unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hloc].
  Qed.

  Lemma wp_decl_int_var (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (zy : Z) :
    x <> y ->
    _local ρ y = py ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint zy) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block inc_tu ρ (Sdecl [Dvar x Tint (Some (Ecast Cl2r (Evar y Tint)))] :: ss) K.
  Proof.
    intros Hne Hly. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r inc_tu ρ x _ ss K zy (py |-> primR Tint qy$m (Vint zy))
              with "[$Hy Hnext]"); [reflexivity| |].
    - intros addr Kop. apply wp_op_local_int_only. exact (local_Rbind_ne ρ x y addr py Hne Hly).
    - iIntros (addr) "Hy Ha". iApply ("Hnext" with "Hy Ha").
  Qed.

  Lemma wp_decl_int_neg_var (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (zy : Z) :
    x <> y ->
    _local ρ y = py ->
    int_bound zy -> int_bound (-zy) ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint (-zy)) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tint (Some (Eunop Uminus (Ecast Cl2r (Evar y Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne Hly Hz Hnz. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r inc_tu ρ x _ ss K (-zy) (py |-> primR Tint qy$m (Vint zy))
              with "[$Hy Hnext]"); [reflexivity| |].
    - intros addr Kop.
      apply (wp_op_neg_int_ft inc_tu (Rbind x addr ρ) _ zy); [reflexivity | exact Hz | exact Hnz |].
      intros Ke; apply wp_op_local_int_only; exact (local_Rbind_ne ρ x y addr py Hne Hly).
    - iIntros (addr) "Hy Ha". iApply ("Hnext" with "Hy Ha").
  Qed.

  Lemma wp_decl_bool_field (ρ : region)
      (x : ident) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qf qs : Qp) (b : bool) :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
    this |-> structR inc_cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) -*
       this |-> structR inc_cls qs$m -*
       addr |-> primR Tbool 1$m (Vbool b) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id fnm) false Tbool)))] :: ss) K.
  Proof.
    intros Hth. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_decl_bool_r inc_tu ρ x _ ss K b
              (this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
               this |-> structR inc_cls qs$m)
              with "[$Hf $Hst Hnext]");
      [reflexivity | intros ? ?; apply (wp_op_field_bool_only inc_tu _ inc_cls fnm false); exact Hth |].
    iIntros (addr) "[Hf Hst] Ha". iApply ("Hnext" with "Hf Hst Ha").
  Qed.

  Lemma wp_cmp_not_field_bool (ρ : region)
      (fnm : PrimString.string) (this : ptr) (qf qs : Qp) (b : bool) K :
    _this ρ = this ->
    (this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
     this |-> structR inc_cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop inc_tu ft |] -*
       (this ,, _field (Field inc_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
        this |-> structR inc_cls qs$m) -* K (Vbool (negb b)) ft)
    |-- wp_operand inc_tu ρ
          (Eunop Unot
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id fnm) false Tbool))
            Tbool) K.
  Proof.
    intros Hth.
    apply (wp_op_not_bool_ft inc_tu ρ _ b); [reflexivity|].
    intros Ke; apply (wp_op_field_bool_only inc_tu ρ inc_cls fnm false); exact Hth.
  Qed.

  Lemma wp_cmp_not_local_bool (ρ : region)
      (x : ident) (px : ptr) (q : Qp) (b : bool) K :
    _local ρ x = px ->
    px |-> primR Tbool q$m (Vbool b) **
    (Forall ft : FreeTemps.t, [| ft_nop inc_tu ft |] -*
       px |-> primR Tbool q$m (Vbool b) -* K (Vbool (negb b)) ft)
    |-- wp_operand inc_tu ρ (Eunop Unot (Ecast Cl2r (Evar x Tbool)) Tbool) K.
  Proof.
    intros Hlx.
    apply (wp_op_not_bool_ft inc_tu ρ _ b); [reflexivity|].
    intros Ke; apply wp_op_local_bool_only; exact Hlx.
  Qed.

  Lemma wp_decl_k_field_int (ρ : region)
      (x : ident) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qf : Qp) (z : Z) :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
    (Forall addr : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) -*
       addr |-> primR Tint 1$m (Vint z) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tint)))] :: ss) K.
  Proof.
    intros Hth. iIntros "(Hk & Hst & Hkst & Hf & Hnext)".
    iApply (wp_block_decl_int_r inc_tu ρ x _ ss K z
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) ** emp)
              with "[$Hk $Hst $Hkst $Hf Hnext]");
      [reflexivity | intros addr Kop; apply (wp_op_k_field_int_ft inc_tu _ fnm this kp qfk qs qks qf z emp); exact Hth |].
    iIntros (addr) "(Hk & Hst & Hkst & Hf & _) Ha".
    iApply ("Hnext" with "Hk Hst Hkst Hf Ha").
  Qed.

  Lemma wp_decl_k_field_bool (ρ : region)
      (x : ident) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qf : Qp) (b : bool) :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
    (Forall addr : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) -*
       addr |-> primR Tbool 1$m (Vbool b) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tbool)))] :: ss) K.
  Proof.
    intros Hth. iIntros "(Hk & Hst & Hkst & Hf & Hnext)".
    iApply (wp_block_decl_bool_r inc_tu ρ x _ ss K b
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) ** emp)
              with "[$Hk $Hst $Hkst $Hf Hnext]");
      [reflexivity | intros addr Kop; apply (wp_op_k_field_bool_ft inc_tu _ fnm this kp qfk qs qks qf b emp); exact Hth |].
    iIntros (addr) "(Hk & Hst & Hkst & Hf & _) Ha".
    iApply ("Hnext" with "Hk Hst Hkst Hf Ha").
  Qed.

  Lemma wp_decl_k_arr_var (ρ : region)
      (x : ident) (arr_nm : PrimString.string) (idx_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this kp arr_p idx_p : ptr) (qfk qs qks qf qa qi : Qp)
      (xs : list Z) (idx z : Z) :
    x <> idx_nm ->
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR qa arr_p xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    (Forall addr : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
       int_arrR qa arr_p xs -*
       idx_p |-> primR Tint qi$m (Vint idx) -*
       addr |-> primR Tint 1$m (Vint z) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ecast Cl2r
              (Esubscript
                (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
                (Ecast Cl2r (Evar idx_nm Tint)) Tint)))] :: ss) K.
  Proof.
    intros Hne Hth Hli Hge Hlook.
    iIntros "(Hk & Hst & Hkst & Hfp & Harr & Hidx & Hnext)".
    iApply (wp_block_decl_int_r inc_tu ρ x _ ss K z
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               int_arrR qa arr_p xs **
               idx_p |-> primR Tint qi$m (Vint idx) ** emp)
              with "[$Hk $Hst $Hkst $Hfp $Harr $Hidx Hnext]"); [reflexivity| |].
    - intros addr Kop. unfold int_arrR.
      apply (wp_op_k_arr_local_int_ft inc_tu (Rbind x addr ρ) arr_nm idx_nm
               this kp arr_p idx_p qfk qs qks qf qa qi xs idx z emp);
        [exact Hth | exact (local_Rbind_ne ρ x idx_nm addr idx_p Hne Hli) | exact Hge | exact Hlook].
    - iIntros (addr) "(Hk & Hst & Hkst & Hfp & Harr & Hidx & _) Ha".
      iApply ("Hnext" with "Hk Hst Hkst Hfp Harr Hidx Ha").
  Qed.

  Lemma wp_decl_int_arr_inc (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident)
      (is_const : bool) (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p : ptr) (qf qa qi qs : Qp) (xs : list Z) (idx z : Z) :
    x <> idx_nm ->
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR qa arr_p xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this |-> structR cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
       int_arrR qa arr_p xs -*
       idx_p |-> primR Tint qi$m (Vint idx) -*
       this |-> structR cls qs$m -*
       addr |-> primR Tint 1$m (Vint z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true
                (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
                (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)))] :: ss) K.
  Proof.
    unfold int_arrR. exact (wp_decl_int_arr tu ρ x cls arr_nm idx_nm is_const ss K this arr_p idx_p qf qa qi qs xs idx z).
  Qed.

  Lemma wp_stmt_set_arr_vars_inc (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm rhs_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p rhs_p : ptr) (qf qs qi qr : Qp)
      (xs : list Z) (idx old_z new_z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ idx_nm = idx_p -> _local ρ rhs_nm = rhs_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some old_z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR 1 arr_p xs **
    this |-> structR cls qs$m **
    idx_p |-> primR Tint qi$m (Vint idx) **
    rhs_p |-> primR Tint qr$m (Vint new_z) **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR 1 arr_p (<[Z.to_nat idx := new_z]> xs) -*
     this |-> structR cls qs$m -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     rhs_p |-> primR Tint qr$m (Vint new_z) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Ecast Cl2r (Evar rhs_nm Tint)) Tint) :: ss) K.
  Proof.
    unfold int_arrR. exact (wp_stmt_set_arr_vars tu ρ cls arr_nm idx_nm rhs_nm ss K this arr_p idx_p rhs_p qf qs qi qr xs idx old_z new_z).
  Qed.

  Lemma wp_stmt_set_k_field_bool_const (ρ : region)
      (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks : Qp) (old_b new_b : bool) :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool new_b) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Emember true k_expr (field_name.Id fnm) false Tbool)
                          (Ebool new_b) Tbool) :: ss) K.
  Proof.
    intros Hth. iIntros "(Hk & Hst & Hkst & Hf & Hnext)".
    iApply (wp_block_assign_k_field_bool_r inc_tu ρ fnm _ ss K this kp qfk qs qks old_b new_b emp
              with "[$Hk $Hst $Hkst $Hf Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | intros ?; apply wp_op_bool_ft |].
    iSplitR; [done|].
    iIntros "Hk Hst Hkst Hf _". iApply ("Hnext" with "Hk Hst Hkst Hf").
  Qed.

  Lemma wp_decl_k_abs_lit (ρ : region)
      (v_nm lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p : ptr) (qfk qs qks ql : Qp) (lit : Z) :
    v_nm <> lit_nm ->
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    -2147483647 <= lit <= 2147483647 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall v_p : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       v_p |-> primR Tint 1$m (Vint (Z.abs lit)) -*
       wp_block inc_tu (Rbind v_nm v_p ρ) ss (Kdel_int v_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar v_nm Tint
            (Some (Emember_call true
              (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              k_expr [Ecast Cl2r (Evar lit_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Hll Hlit.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hlit & Hnext)".
    iApply (wp_block_decl_int_m inc_tu ρ v_nm _ ss K (Z.abs lit)
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hlit Hnext]"); [reflexivity| |].
    - intros addr Kop.
      iIntros "[(#Hmod & Hk & Hst & Hkst & Hlit) HKop]".
      iApply (wp_op_k_core_mcall1_ft (Rbind v_nm addr ρ) fn_abs_lit m_abs_lit
                (AKInt lit) (RKInt (Z.abs lit)) (Ecast Cl2r (Evar lit_nm Tint))
                this kp qfk qs qks
                (lit_p |-> primR Tint ql$m (Vint lit))
                (kp |-> structR kernel_cls qks$m ** lit_p |-> primR Tint ql$m (Vint lit))
                with "[$Hmod $Hk $Hst $Hkst $Hlit HKop]");
        [exact Hth | exact m_abs_lit_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
         intros K1; apply wp_op_local_int_only; exact (local_Rbind_ne ρ v_nm lit_nm addr lit_p Hne Hll) | |].
      + intros p1 Qm. iIntros "(Hkst & Hp1 & Hlit & HQm)".
        iApply (wp_m_abs_lit kp p1 1 lit Qm Hlit with "[$Hp1 Hkst Hlit HQm]").
        iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hkst $Hlit] Hrp").
      + iIntros (ft Hft) "Hk Hst [Hkst Hlit]".
        iApply ("HKop" with "[%] [$Hk $Hst $Hkst $Hlit]"); exact Hft.
    - iIntros (addr) "(Hk & Hst & Hkst & Hlit) Ha".
      iApply ("Hnext" with "Hk Hst Hkst Hlit Ha").
  Qed.

  Lemma wp_decl_k_lit_index (ρ : region)
      (s_nm lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p : ptr) (qfk qs qks ql : Qp) (lit : Z) :
    s_nm <> lit_nm ->
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    -1073741823 <= lit <= 1073741823 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall s_p : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       s_p |-> primR Tint 1$m (Vint (CdclModel.model_lit_index lit)) -*
       wp_block inc_tu (Rbind s_nm s_p ρ) ss (Kdel_int s_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar s_nm Tint
            (Some (Emember_call true
              (inl (fn_lit_index, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              k_expr [Ecast Cl2r (Evar lit_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Hll Hlit.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hlit & Hnext)".
    iApply (wp_block_decl_int_m inc_tu ρ s_nm _ ss K (CdclModel.model_lit_index lit)
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hlit Hnext]"); [reflexivity| |].
    - intros addr Kop.
      iIntros "[(#Hmod & Hk & Hst & Hkst & Hlit) HKop]".
      iApply (wp_op_k_core_mcall1_ft (Rbind s_nm addr ρ) fn_lit_index m_lit_index
                (AKInt lit) (RKInt (CdclModel.model_lit_index lit)) (Ecast Cl2r (Evar lit_nm Tint))
                this kp qfk qs qks
                (lit_p |-> primR Tint ql$m (Vint lit))
                (kp |-> structR kernel_cls qks$m ** lit_p |-> primR Tint ql$m (Vint lit))
                with "[$Hmod $Hk $Hst $Hkst $Hlit HKop]");
        [exact Hth | exact m_lit_index_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
         intros K1; apply wp_op_local_int_only; exact (local_Rbind_ne ρ s_nm lit_nm addr lit_p Hne Hll) | |].
      + intros p1 Qm. iIntros "(Hkst & Hp1 & Hlit & HQm)".
        iApply (wp_m_lit_index kp p1 1 lit Qm Hlit with "[$Hp1 Hkst Hlit HQm]").
        iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hkst $Hlit] Hrp").
      + iIntros (ft Hft) "Hk Hst [Hkst Hlit]".
        iApply ("HKop" with "[%] [$Hk $Hst $Hkst $Hlit]"); exact Hft.
    - iIntros (addr) "(Hk & Hst & Hkst & Hlit) Ha".
      iApply ("Hnext" with "Hk Hst Hkst Hlit Ha").
  Qed.

  Lemma wp_stmt_k_backtrack_0 (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks : Qp) (num_clauses : Z) (c0 : CoreData) :
    _this ρ = this ->
    CoreWF num_clauses c0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 c0 **
    (Forall c' : CoreData,
       [| CoreWF num_clauses c' /\
          c'.(kc_max_var) = c0.(kc_max_var) /\
          c'.(kc_unsat) = c0.(kc_unsat) /\
          c'.(kc_level) = 0 /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          level0_trail_lits c' = level0_trail_lits c0 |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp 1 c' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            k_expr [Eint 0 Tint]) :: ss) K.
  Proof.
    intros Hth Hcwf.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlb.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hnext)".
    set (Qpost :=
      (Exists c' : CoreData,
         [| CoreWF num_clauses c' /\
            c'.(kc_max_var) = c0.(kc_max_var) /\
            c'.(kc_unsat) = c0.(kc_unsat) /\
            c'.(kc_level) = 0 /\
            c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
            (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
            level0_trail_lits c' = level0_trail_lits c0 |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         coreR kp 1 c')%I).
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 c0)
              Qpost
              with "[$Hmod $Hk $Hst $Hkst $Hcore Hnext]"); [reflexivity | reflexivity | |].
    - intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore) HKe]".
      iApply (wp_op_k_core_mcall1_ft ρ fn_backtrack m_backtrack
                (AKInt 0) RKVoid (Eint 0 Tint)
                this kp qfk qs qks
                (coreR kp 1 c0)
                (Exists c' : CoreData,
                   [| CoreWF num_clauses c' /\
                      c'.(kc_max_var) = c0.(kc_max_var) /\
                      c'.(kc_unsat) = c0.(kc_unsat) /\
                      c'.(kc_level) = 0 /\
                      c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                      (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
                      level0_trail_lits c' = level0_trail_lits c0 |] **
                   kp |-> structR kernel_cls qks$m ** coreR kp 1 c')
                with "[$Hmod $Hk $Hst $Hkst $Hcore HKe]");
        [exact Hth | exact m_backtrack_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
         intros K1; apply wp_op_int_ft; exact int_bound_0 | |].
      + intros p1 Qm. iIntros "(Hkst & Hp1 & Hcore & HQm)".
        iApply (wp_m_backtrack kp p1 qks 1 num_clauses 0 c0 Qm Hcwf ltac:(lia)
                  with "[$Hkst $Hcore $Hp1 HQm]").
        iIntros (rp c') "%Hc' Hkst Hcore Hp1 Hrp".
        destruct Hc' as [Hw' [Hm' [Hu' [Hl' [He' [Hef' [_ [Hl0' _]]]]]]]].
        iApply ("HQm" with "Hp1 [$Hkst $Hcore] Hrp").
        iPureIntro.
        exact (conj Hw' (conj Hm' (conj Hu' (conj Hl' (conj He' (conj Hef' Hl0')))))).
      + iIntros (ft Hft) "Hk Hst (%c' & %Hc' & Hkst & Hcore)".
        iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore]"); [exact Hft | iPureIntro; exact Hc'].
    - unfold Qpost. iIntros "(%c' & %Hc' & Hk & Hst & Hkst & Hcore)".
      iApply ("Hnext" $! c' with "[%] Hk Hst Hkst Hcore"); exact Hc'.
  Qed.

  Lemma wp_stmt_inc_mcall0_void (ρ : region)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (P Qpost : mpred) :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR inc_cls qs$m ** P **
       (Forall rp : ptr, Qpost -* rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m ** P **
    (Qpost -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            (Ethis (Tptr (Tnamed inc_cls))) []) :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & HP & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m ** P) Qpost
              with "[$Hmod $Hst $HP Hnext]");
      [reflexivity | reflexivity | | iExact "Hnext"].
    intros Ke. iIntros "[(#Hmod & Hst & HP) HKe]".
    iApply (wp_op_mcall0_ft inc_tu ρ inc_cls fn m RKVoid this qs P Qpost Ke
              with "[$Hmod $Hst $HP HKe]");
      [exact cadical_inc_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | exact Hmwp | iExact "HKe"].
  Qed.

  Lemma wp_stmt_inc_mcall1_var_void (ρ : region)
      (fn : obj_name) (m : Method) (arg_nm : ident) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z : Z) (P Qpost : mpred) :
    _this ρ = this ->
    _local ρ arg_nm = arg_p ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR inc_cls qs$m **
       p1 |-> primR Tint 1$m (Vint arg_z) **
       (arg_p |-> primR Tint qa$m (Vint arg_z) ** P) **
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint arg_z) -*
          (arg_p |-> primR Tint qa$m (Vint arg_z) ** Qpost) -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this; p1] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) **
    P **
    (arg_p |-> primR Tint qa$m (Vint arg_z) -* Qpost -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            (Ethis (Tptr (Tnamed inc_cls))) [Ecast Cl2r (Evar arg_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hla Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & Harg & HP & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m **
               (arg_p |-> primR Tint qa$m (Vint arg_z) ** P))
              (arg_p |-> primR Tint qa$m (Vint arg_z) ** Qpost)
              with "[$Hmod $Hst $Harg $HP Hnext]");
      [reflexivity | reflexivity | | iIntros "[Harg HQ]"; iApply ("Hnext" with "Harg HQ")].
    intros Ke. iIntros "[(#Hmod & Hst & Harg & HP) HKe]".
    iApply (wp_op_mcall1_ft inc_tu ρ inc_cls fn m (AKInt arg_z) RKVoid
              (Ecast Cl2r (Evar arg_nm Tint)) this qs
              (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              (arg_p |-> primR Tint qa$m (Vint arg_z) ** Qpost) Ke
              with "[$Hmod $Hst $Harg $HP HKe]");
      [exact cadical_inc_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ arg_nm arg_p qa arg_z P); exact Hla |
       exact Hmwp | iExact "HKe"].
  Qed.

(* ========================================================================== *)
(** ** 6. Total-Correctness Proofs of All 13 Incremental API Methods          *)
(* ========================================================================== *)

  (** 6.1 `IncrementalKernel::ensure_var(int v)`: *)
  Definition prot_ensure_var (N v : Z) (ip : IncProtData) : IncProtData :=
    if (1 <=? v) && (v <=? N) then
      {| ip_num_protected  := ip.(ip_num_protected);
         ip_irred_entailed := ip.(ip_irred_entailed);
         ip_ext_ent_cap    := ip.(ip_ext_ent_cap);
         p_uvar    := ip.(p_uvar);    l_uvar    := <[Z.to_nat v := 1]> ip.(l_uvar);
         p_frozen  := ip.(p_frozen);  l_frozen  := ip.(l_frozen);
         p_prot    := ip.(p_prot);    l_prot    := ip.(l_prot);
         p_tainted := ip.(p_tainted); l_tainted := <[Z.to_nat v := 1]> ip.(l_tainted);
         p_ext_ent := ip.(p_ext_ent); l_ext_ent := ip.(l_ext_ent) |}
    else ip.

  Lemma prot_ensure_var_props (N v : Z) (ip : IncProtData) :
    0 <= N ->
    IncProtWF N ip ->
    let ip' := prot_ensure_var N v ip in
    IncProtWF N ip' /\
    (forall u, uvar_fn_of N ip u = true -> uvar_fn_of N ip' u = true) /\
    (1 <= v <= N -> uvar_fn_of N ip' v = true /\ tainted_fn_of N ip' v = true) /\
    (forall u, frozen_fn_of N ip' u = frozen_fn_of N ip u) /\
    (forall u, prot_fn_of N ip' u = prot_fn_of N ip u) /\
    ip'.(ip_irred_entailed) = ip.(ip_irred_entailed) /\
    ip'.(ip_ext_ent_cap) = ip.(ip_ext_ent_cap) /\
    ip'.(l_ext_ent) = ip.(l_ext_ent).
  Proof.
    intros HN Hwf ip'.
    unfold ip', prot_ensure_var.
    destruct ((1 <=? v) && (v <=? N)) eqn:Hvb;
      [|split; [exact Hwf | repeat split; intros; try assumption; try reflexivity; lia]].
    assert (Hv : 1 <= v <= N) by lia.
    pose proof (ipwf_len_uvar _ _ Hwf) as Hlu.
    pose proof (ipwf_len_tainted _ _ Hwf) as Hlt.
    destruct Hwf.
    split.
    - constructor; simpl; try assumption;
        rewrite ?length_insert; try assumption;
        apply Forall_insert_Z; try assumption; right; reflexivity.
    - split.
      + intros u Hu. unfold uvar_fn_of in *; simpl.
        destruct ((1 <=? u) && (u <=? N)) eqn:Hub; [|discriminate].
        destruct (Z.eq_dec u v) as [-> | Hne].
        * rewrite z_nth_insert_eq; [reflexivity | lia].
        * rewrite z_nth_insert_ne; [exact Hu | lia..].
      + split.
        * intros _. unfold uvar_fn_of, tainted_fn_of; simpl.
          replace ((1 <=? v) && (v <=? N)) with true by lia.
          rewrite !z_nth_insert_eq; [split; reflexivity | lia..].
        * repeat split; reflexivity.
  Qed.

  Theorem wp_inc_ensure_var_raw (this kp v_p : ptr) (qs qfk qks qm qv : Qp)
      (N v : Z) (ip : IncProtData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    int_bound v ->
    IncProtWF N ip ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
    incProtR this 1 ip **
    v_p |-> primR Tint qv$m (Vint v) **
    (Forall rp : ptr,
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) -*
       incProtR this 1 (prot_ensure_var N v ip) -*
       v_p |-> primR Tint qv$m (Vint v) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_ensure_var [this; v_p] Q.
  Proof.
    intros HN Hv Hpwf.
    assert (HN_ib : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    pose proof (ipwf_len_uvar _ _ Hpwf) as Hlu.
    pose proof (ipwf_len_tainted _ _ Hpwf) as Hlt.
    unfold m_inc_ensure_var.
    apply wp_method_block1 with (ak1 := AKInt v); [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hkst & Hmv & Hprot & Hv & HQ)".
    iEval (unfold incProtR) in "Hprot".
    iDestruct "Hprot" as "(Hnp & Hief & Hecap & Hpu & Hpf & Hpp & Hpt & Hpe & Hau & Haf & Hap & Hat & Hae)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
    iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
    iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (1 <= v))
              (v_p |-> primR Tint qv$m (Vint v))) with "Hv";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hv | exact int_bound_1 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hb1) "Hv". apply bool_decide_eq_true in Hb1.
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (v <= N))
                (v_p |-> primR Tint qv$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv | exact HN_ib |
            solve_cmp] |].
      iSplit.
      + iIntros (Hb2) "[Hv Hmv_l]". apply bool_decide_eq_true in Hb2.
        destruct (lookup_lt_is_Some_2 ip.(l_uvar) (Z.to_nat v) ltac:(lia)) as [old_u Hlook_u].
        destruct (lookup_lt_is_Some_2 ip.(l_tainted) (Z.to_nat v) ltac:(lia)) as [old_t Hlook_t].
        iApply wp_decl_int_const; [exact int_bound_1|]; iIntros (one_p) "Hone".
        iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpu Hau Hst Hv Hone";
          [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_u |]; iIntros "Hpu Hau Hst Hv Hone".
        iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpt Hat Hst Hv Hone";
          [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_t |]; iIntros "Hpt Hat Hst Hv Hone".
        iApply wp_block_nil.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hone"].
        iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply (Kmeth_void_normal Q
                  (this |-> structR inc_cls qs$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                   kp |-> structR kernel_cls qks$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
                   incProtR this 1 (prot_ensure_var N v ip) ** v_p |-> primR Tint qv$m (Vint v))
                  with "[Hst Hk Hkst Hmv Hnp Hief Hecap Hpu Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hv HQ]").
        { iSplitR "HQ".
          - unfold prot_ensure_var, incProtR. replace ((1 <=? v) && (v <=? N)) with true by lia. simpl; iFrame.
          - iIntros (rp) "(Hst & Hk & Hkst & Hmv & Hprot & Hv) Hrp".
            iApply ("HQ" with "Hst Hk Hkst Hmv Hprot Hv Hrp"). }
      + iIntros (Hb2) "[Hv Hmv_l]". apply bool_decide_eq_false in Hb2.
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        assert (Hip_eq : prot_ensure_var N v ip = ip)
          by (unfold prot_ensure_var; replace ((1 <=? v) && (v <=? N)) with false by lia; reflexivity).
        iApply (Kmeth_void_normal Q
                  (this |-> structR inc_cls qs$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                   kp |-> structR kernel_cls qks$m **
                   kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
                   incProtR this 1 ip ** v_p |-> primR Tint qv$m (Vint v))
                  with "[Hst Hk Hkst Hmv Hnp Hief Hecap Hpu Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hv HQ]").
        { iSplitR "HQ".
          - unfold incProtR; iFrame.
          - iIntros (rp) "(Hst & Hk & Hkst & Hmv & Hprot & Hv) Hrp".
            iEval (rewrite Hip_eq) in "HQ". iApply ("HQ" with "Hst Hk Hkst Hmv Hprot Hv Hrp"). }
    - iIntros (Hb1) "Hv". apply bool_decide_eq_false in Hb1.
      iApply wp_block_nil.
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
      assert (Hip_eq : prot_ensure_var N v ip = ip)
        by (unfold prot_ensure_var; replace ((1 <=? v) && (v <=? N)) with false by lia; reflexivity).
      iApply (Kmeth_void_normal Q
                (this |-> structR inc_cls qs$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
                 incProtR this 1 ip ** v_p |-> primR Tint qv$m (Vint v))
                with "[Hst Hk Hkst Hmv Hnp Hief Hecap Hpu Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hv HQ]").
      { iSplitR "HQ".
        - unfold incProtR; iFrame.
        - iIntros (rp) "(Hst & Hk & Hkst & Hmv & Hprot & Hv) Hrp".
          iEval (rewrite Hip_eq) in "HQ". iApply ("HQ" with "Hst Hk Hkst Hmv Hprot Hv Hrp"). }
  Qed.

  Theorem wp_inc_ensure_var (this v_p : ptr) (qv : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (v : Z) (Q : ptr -> epred) :
    int_bound v ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    v_p |-> primR Tint qv$m (Vint v) **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          idt'.(id_prot)    = prot_ensure_var idt.(id_kd).(kd_core).(kc_max_var) v idt.(id_prot) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       v_p |-> primR Tint qv$m (Vint v) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_ensure_var [this; v_p] Q.
  Proof.
    intros Hv.
    iIntros "([Hraw %Hinv] & Hv & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hmv & Hcore_rest) & Hkd_rest))".
    iApply (wp_inc_ensure_var_raw this idt.(id_ctrl).(ic_kp) v_p 1 1 1 1 qv
              idt.(id_kd).(kd_core).(kc_max_var) v idt.(id_prot) Q HN Hv Hpwf
              with "[$Hst $Hk $Hkst $Hmv $Hprot $Hv Hvc Hpu Hac Hal Horig Hqry Hscr Hcore_rest Hkd_rest HQ]").
    iIntros (rp) "Hst Hk Hkst Hmv Hprot Hv Hrp".
    set (ip' := prot_ensure_var idt.(id_kd).(kd_core).(kc_max_var) v idt.(id_prot)).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip';
                    id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
    destruct (prot_ensure_var_props idt.(id_kd).(kd_core).(kc_max_var) v idt.(id_prot) (proj1 HN) Hpwf)
      as [Hpwf' [Hmono [_ [_ [_ [Hief' [Hec' Hle']]]]]]].
    assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
    { destruct Hinv. constructor; simpl in *; try assumption.
      - exact (IncOrigWF_uvar_mono _ _ _ _ Hmono iii_orig0).
      - exact (IncQueryWF_uvar_mono _ _ _ _ Hmono iii_query0).
      - rewrite Hief' Hec' Hle'. exact iii_restore_sem0. }
    iApply ("HQ" $! rp idt' with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hscr $Hkst $Hmv $Hcore_rest $Hkd_rest] Hv Hrp");
      [repeat split | iPureIntro; exact Hinv'].
  Qed.

  (** 6.2 `IncrementalKernel::freeze_lit(int lit)`: *)
  Definition prot_freeze_lit (N lit : Z) (ip : IncProtData) : IncProtData :=
    if Z.eqb lit 0 then ip
    else
      let v := Z.abs lit in
      let ip1 := prot_ensure_var N v ip in
      if v <=? N then
        let fc := z_nth ip1.(l_frozen) v 0 in
        let fc' := if fc <? 1000000000 then fc + 1 else fc in
        {| ip_num_protected  := ip1.(ip_num_protected);
           ip_irred_entailed := ip1.(ip_irred_entailed);
           ip_ext_ent_cap    := ip1.(ip_ext_ent_cap);
           p_uvar    := ip1.(p_uvar);    l_uvar    := ip1.(l_uvar);
           p_frozen  := ip1.(p_frozen);  l_frozen  := <[Z.to_nat v := fc']> ip1.(l_frozen);
           p_prot    := ip1.(p_prot);    l_prot    := ip1.(l_prot);
           p_tainted := ip1.(p_tainted); l_tainted := ip1.(l_tainted);
           p_ext_ent := ip1.(p_ext_ent); l_ext_ent := ip1.(l_ext_ent) |}
      else ip1.

  Lemma prot_freeze_lit_props (N lit : Z) (ip : IncProtData) :
    0 <= N ->
    IncProtWF N ip ->
    let ip' := prot_freeze_lit N lit ip in
    IncProtWF N ip' /\
    (forall u, uvar_fn_of N ip u = true -> uvar_fn_of N ip' u = true) /\
    (CdclModel.valid_lit_n N lit -> frozen_fn_of N ip' (SatModel.lit_var lit) = true) /\
    (forall u, u <> SatModel.lit_var lit -> frozen_fn_of N ip' u = frozen_fn_of N ip u) /\
    ip'.(ip_irred_entailed) = ip.(ip_irred_entailed) /\
    ip'.(ip_ext_ent_cap) = ip.(ip_ext_ent_cap) /\
    ip'.(l_ext_ent) = ip.(l_ext_ent).
  Proof.
    intros HN Hpwf ip'.
    unfold ip', prot_freeze_lit.
    destruct (Z.eqb_spec lit 0) as [-> | Hnz].
    { split; [exact Hpwf | repeat split; intros; try assumption; try reflexivity].
      destruct H as [Hbad _]; lia. }
    set (v := Z.abs lit).
    assert (Hv_pos : 1 <= v) by lia.
    destruct (prot_ensure_var_props N v ip HN Hpwf)
      as [Hpwf1 [Hmono1 [_ [Hfr1 [_ [Hief1 [Hec1 Hle1]]]]]]].
    set (ip1 := prot_ensure_var N v ip) in *.
    destruct (Z.leb_spec v N) as [HleN | HgtN].
    - pose proof (ipwf_len_frozen _ _ Hpwf1) as Hlf.
      pose proof (ipwf_ib_frozen _ _ Hpwf1) as Hibf.
      destruct (lookup_lt_is_Some_2 ip1.(l_frozen) (Z.to_nat v) ltac:(lia)) as [fc Hlook].
      assert (Hfc_eq : z_nth ip1.(l_frozen) v 0 = fc) by (apply z_nth_lookup; [lia | exact Hlook]).
      pose proof (Forall_lookup_Z _ _ _ _ Hibf Hlook) as Hfc_bnd. cbv beta in *.
      rewrite Hfc_eq.
      set (fc' := if fc <? 1000000000 then fc + 1 else fc).
      assert (Hfc'_bnd : 1 <= fc' <= 1000000000) by (unfold fc'; destruct (Z.ltb_spec fc 1000000000); lia).
      split.
      + destruct Hpwf1. constructor; simpl; try assumption.
        * rewrite length_insert. exact Hlf.
        * apply Forall_insert_Z; [exact Hibf | lia].
      + split; [exact Hmono1|].
        split.
        * intros _. unfold frozen_fn_of; simpl. unfold SatModel.lit_var; fold v.
          replace ((1 <=? v) && (v <=? N)) with true by lia.
          rewrite z_nth_insert_eq; [lia | lia].
        * split; [|repeat split; assumption].
          intros u Hne. unfold SatModel.lit_var in Hne; fold v in Hne.
          rewrite <- (Hfr1 u). unfold frozen_fn_of; simpl.
          destruct ((1 <=? u) && (u <=? N)) eqn:Hub; [|reflexivity].
          rewrite z_nth_insert_ne; [reflexivity | lia..].
    - split; [exact Hpwf1 | repeat split; try assumption].
      + intros [_ Hb]; unfold v in HgtN; lia.
      + intros u _. exact (Hfr1 u).
  Qed.

  Theorem wp_inc_freeze_lit (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          idt'.(id_prot)    = prot_freeze_lit N lit idt.(id_prot) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_freeze_lit [this; lit_p] Q.
  Proof.
    intros Hlit.
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold m_inc_freeze_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hz) "Hlit". apply bool_decide_eq_true in Hz; subst lit.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kmeth_void_ret Q
                (inc_idleR this 1 F_Added C_pending CB_pending idt ** lit_p |-> primR Tint ql$m (Vint 0))
                with "[$Hraw $Hlit HQ]"). iSplitR "HQ"; [iPureIntro; exact Hinv|].
      iIntros (rp) "[Hidle Hlit] Hrp".
      iApply ("HQ" $! rp idt with "[%] Hidle Hlit Hrp"); repeat split.
    - iIntros (Hnz) "Hlit". apply bool_decide_eq_false in Hnz.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, int_bound; lia).
      unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iApply (wp_stmt_inc_mcall1_var_void _ fn_inc_ensure_var m_inc_ensure_var "v"%pstring _ _
                this v_p 1 1 v
                (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                 incProtR this 1 idt.(id_prot))
                (this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                 incProtR this 1 (prot_ensure_var N v idt.(id_prot)))
                with "[$Hmod $Hst $Hv $Hk $Hkst $Hmv $Hprot Hctrl_r Horig Hqry Hscr Hcore_r Hkd_r Hlit HQ]");
        [reflexivity | reflexivity | exact m_inc_ensure_var_in_tu | reflexivity | eexists; reflexivity | |].
      { intros p1 Qm. iIntros "(Hst & Hp1 & (Hv & Hk & Hkst & Hmv & Hprot) & HQm)".
        iApply (wp_inc_ensure_var_raw this idt.(id_ctrl).(ic_kp) p1 1 1 1 1 1 N v idt.(id_prot) Qm HN Hv_ib Hpwf
                  with "[$Hst $Hk $Hkst $Hmv $Hprot $Hp1 Hv HQm]").
        iIntros (rp) "Hst Hk Hkst Hmv Hprot Hp1 Hrp".
        iApply ("HQm" with "Hp1 [$Hv $Hst $Hk $Hkst $Hmv $Hprot] Hrp"). }
      iIntros "Hv (Hst & Hk & Hkst & Hmv & Hprot)".      destruct (prot_ensure_var_props N v idt.(id_prot) ltac:(lia) Hpwf) as [Hpwf1 _].

      set (ip1 := prot_ensure_var N v idt.(id_prot)) in *.
      destruct (prot_freeze_lit_props N lit idt.(id_prot) ltac:(lia) Hpwf)
        as [Hpwf' [Hmono [_ [_ [Hief' [Hec' Hle']]]]]].
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      unfold incProtR.
      iDestruct "Hprot" as "(Hnp & Hief & Hecap & Hpu_p & Hpf & Hpp & Hpt & Hpe & Hau & Haf & Hap & Hat & Hae)".
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (v <= N))
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit.
      + iIntros (HleN) "[Hv Hmv_l]". apply bool_decide_eq_true in HleN.
        pose proof (ipwf_len_frozen _ _ Hpwf1) as Hlf.
        pose proof (ipwf_ib_frozen _ _ Hpwf1) as Hibf.
        destruct (lookup_lt_is_Some_2 ip1.(l_frozen) (Z.to_nat v) ltac:(lia)) as [fc Hlook_f].
        assert (Hfc_eq : z_nth ip1.(l_frozen) v 0 = fc) by (apply z_nth_lookup; [lia | exact Hlook_f]).
        pose proof (Forall_lookup_Z _ _ _ _ Hibf Hlook_f) as Hfc_bnd. cbv beta in *.
        iStep (wp_decl_int_arr_inc inc_tu _ _ inc_cls "frozen_buf"%pstring _ false) with "Hpf Haf Hv Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_f |].
        iIntros (fc_p) "Hpf Haf Hv Hst Hfc".
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (fc < 1000000000))
                  (fc_p |-> primR Tint 1$m (Vint fc))) with "Hfc";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | unfold int_bound; lia | unfold int_bound; lia |
              solve_cmp] |].
        iSplit.
        * iIntros (Hlt1e9) "Hfc". apply bool_decide_eq_true in Hlt1e9.
          assert (Hfc1_ib : int_bound (fc + 1)) by (unfold int_bound; lia).
          iStep (wp_decl_int_op_var_const inc_tu _ _ _ Badd) with "Hfc";
            [discriminate | reflexivity | unfold int_bound; lia | exact int_bound_1 | exact Hfc1_ib | reflexivity |].
          iIntros (fc1_p) "Hfc Hfc1".
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpf Haf Hst Hv Hfc1";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_f |].
          iIntros "Hpf Haf Hst Hv Hfc1".
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc1"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          set (ip' := prot_freeze_lit N lit idt.(id_prot)).
          assert (Hip'_eq : ip' =
            {| ip_num_protected := ip1.(ip_num_protected);
               ip_irred_entailed := ip1.(ip_irred_entailed);
               ip_ext_ent_cap := ip1.(ip_ext_ent_cap);
               p_uvar := ip1.(p_uvar); l_uvar := ip1.(l_uvar);
               p_frozen := ip1.(p_frozen); l_frozen := <[Z.to_nat v := fc + 1]> ip1.(l_frozen);
               p_prot := ip1.(p_prot); l_prot := ip1.(l_prot);
               p_tainted := ip1.(p_tainted); l_tainted := ip1.(l_tainted);
               p_ext_ent := ip1.(p_ext_ent); l_ext_ent := ip1.(l_ext_ent) |}).
          { unfold ip', prot_freeze_lit. destruct (Z.eqb_spec lit 0); [lia|].
            fold v ip1. replace (v <=? N) with true by lia.
            rewrite Hfc_eq. replace (fc <? 1000000000) with true by lia. reflexivity. }
          set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip';
                          id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
          assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
          { destruct Hinv. constructor; simpl in *; try assumption.
            - exact (IncOrigWF_uvar_mono _ _ _ _ Hmono iii_orig0).
            - exact (IncQueryWF_uvar_mono _ _ _ _ Hmono iii_query0).
            - rewrite Hief' Hec' Hle'. exact iii_restore_sem0. }
          iApply (Kmeth_void_normal Q
                    (inc_idleR this 1 F_Added C_pending CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                    with "[Hst Hk Hctrl_r Horig Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
          { iFrame "Hlit". iSplitR "HQ".
            - unfold inc_idleR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; rewrite Hip'_eq /=.
              iFrame. iPureIntro; exact Hinv'.
            - iIntros (rp) "[Hidle Hlit] Hrp".
              iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); repeat split. }
        * iIntros (Hge1e9) "Hfc". apply bool_decide_eq_false in Hge1e9.
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          set (ip' := prot_freeze_lit N lit idt.(id_prot)).
          assert (Hip'_eq : ip' = ip1).
          { unfold ip', prot_freeze_lit. destruct (Z.eqb_spec lit 0); [lia|].
            fold v ip1. replace (v <=? N) with true by lia.
            rewrite Hfc_eq. replace (fc <? 1000000000) with false by lia.
            rewrite list_insert_id; [destruct ip1; reflexivity | exact Hlook_f]. }
          set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip';
                          id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
          assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
          { destruct Hinv. constructor; simpl in *; try assumption.
            - exact (IncOrigWF_uvar_mono _ _ _ _ Hmono iii_orig0).
            - exact (IncQueryWF_uvar_mono _ _ _ _ Hmono iii_query0).
            - rewrite Hief' Hec' Hle'. exact iii_restore_sem0. }
          iApply (Kmeth_void_normal Q
                    (inc_idleR this 1 F_Added C_pending CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                    with "[Hst Hk Hctrl_r Horig Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
          { iFrame "Hlit". iSplitR "HQ".
            - unfold inc_idleR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; rewrite Hip'_eq /=.
              iFrame. iPureIntro; exact Hinv'.
            - iIntros (rp) "[Hidle Hlit] Hrp".
              iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); repeat split. }
      + iIntros (HgtN) "[Hv Hmv_l]". apply bool_decide_eq_false in HgtN.
        iApply wp_block_nil.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
        set (ip' := prot_freeze_lit N lit idt.(id_prot)).
        assert (Hip'_eq : ip' = ip1).
        { unfold ip', prot_freeze_lit. destruct (Z.eqb_spec lit 0); [lia|].
          fold v ip1. replace (v <=? N) with false by lia. reflexivity. }
        set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip';
                        id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
        assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
        { destruct Hinv. constructor; simpl in *; try assumption.
          - exact (IncOrigWF_uvar_mono _ _ _ _ Hmono iii_orig0).
          - exact (IncQueryWF_uvar_mono _ _ _ _ Hmono iii_query0).
          - rewrite Hief' Hec' Hle'. exact iii_restore_sem0. }
        iApply (Kmeth_void_normal Q
                  (inc_idleR this 1 F_Added C_pending CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                  with "[Hst Hk Hctrl_r Horig Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
        { iFrame "Hlit". iSplitR "HQ".
          - unfold inc_idleR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; rewrite Hip'_eq /=.
            iFrame. iPureIntro; exact Hinv'.
          - iIntros (rp) "[Hidle Hlit] Hrp".
            iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); repeat split. }
  Qed.

  (** 6.3 `IncrementalKernel::melt_lit(int lit)`: *)
  Definition prot_melt_lit (N lit : Z) (ip : IncProtData) : IncProtData :=
    let v := Z.abs lit in
    if (negb (Z.eqb lit 0)) && (1 <=? v) && (v <=? N) then
      let fc := z_nth ip.(l_frozen) v 0 in
      if 0 <? fc then
        {| ip_num_protected  := ip.(ip_num_protected);
           ip_irred_entailed := ip.(ip_irred_entailed);
           ip_ext_ent_cap    := ip.(ip_ext_ent_cap);
           p_uvar    := ip.(p_uvar);    l_uvar    := ip.(l_uvar);
           p_frozen  := ip.(p_frozen);  l_frozen  := <[Z.to_nat v := fc - 1]> ip.(l_frozen);
           p_prot    := ip.(p_prot);    l_prot    := ip.(l_prot);
           p_tainted := ip.(p_tainted); l_tainted := ip.(l_tainted);
           p_ext_ent := ip.(p_ext_ent); l_ext_ent := ip.(l_ext_ent) |}
      else ip
    else ip.

  Lemma prot_melt_lit_wf (N lit : Z) (ip : IncProtData) :
    0 <= N ->
    IncProtWF N ip ->
    IncProtWF N (prot_melt_lit N lit ip).
  Proof.
    intros HN Hpwf. unfold prot_melt_lit.
    destruct (negb (Z.eqb lit 0) && (1 <=? Z.abs lit) && (Z.abs lit <=? N)) eqn:Hb; [|exact Hpwf].
    set (v := Z.abs lit) in *.
    pose proof (ipwf_len_frozen _ _ Hpwf) as Hlf.
    pose proof (ipwf_ib_frozen _ _ Hpwf) as Hibf.
    destruct (lookup_lt_is_Some_2 ip.(l_frozen) (Z.to_nat v) ltac:(lia)) as [fc Hlook].
    assert (Hfc : z_nth ip.(l_frozen) v 0 = fc) by (apply z_nth_lookup; [lia | exact Hlook]).
    pose proof (Forall_lookup_Z _ _ _ _ Hibf Hlook). cbv beta in *.
    rewrite Hfc. destruct (Z.ltb_spec 0 fc); [|exact Hpwf].
    destruct Hpwf; constructor; simpl; try assumption.
    - rewrite length_insert; exact Hlf.
    - apply Forall_insert_Z; [exact Hibf | lia].
  Qed.

  Theorem wp_inc_melt_lit (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          idt'.(id_prot)    = prot_melt_lit N lit idt.(id_prot) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_melt_lit [this; lit_p] Q.
  Proof.
    intros Hlit.
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold m_inc_melt_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hz) "Hlit". apply bool_decide_eq_true in Hz; subst lit.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kmeth_void_ret Q
                (inc_idleR this 1 F_Added C_pending CB_pending idt ** lit_p |-> primR Tint ql$m (Vint 0))
                with "[$Hraw $Hlit HQ]"). iSplitR "HQ"; [iPureIntro; exact Hinv|].
      iIntros (rp) "[Hidle Hlit] Hrp".
      iApply ("HQ" $! rp idt with "[%] Hidle Hlit Hrp"); repeat split.
    - iIntros (Hnz) "Hlit". apply bool_decide_eq_false in Hnz.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, int_bound; lia).
      unfold inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & (Hnp & Hief & Hecap & Hpu_p & Hpf & Hpp & Hpt & Hpe & Hau & Haf & Hap & Hat & Hae) & Hqry & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                (v_p |-> primR Tint 1$m (Vint v))) with "Hv";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hv_ib | exact int_bound_1 | solve_cmp] |].
      iSplit; [|iIntros "%Hbad"; discriminate].
      iIntros (_) "Hv".
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (v <= N))
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit.
      + iIntros (HleN) "[Hv Hmv_l]". apply bool_decide_eq_true in HleN.
        pose proof (ipwf_len_frozen _ _ Hpwf) as Hlf.
        pose proof (ipwf_ib_frozen _ _ Hpwf) as Hibf.
        destruct (lookup_lt_is_Some_2 idt.(id_prot).(l_frozen) (Z.to_nat v) ltac:(lia)) as [fc Hlook_f].
        assert (Hfc_eq : z_nth idt.(id_prot).(l_frozen) v 0 = fc) by (apply z_nth_lookup; [lia | exact Hlook_f]).
        pose proof (Forall_lookup_Z _ _ _ _ Hibf Hlook_f) as Hfc_bnd. cbv beta in *.
        iStep (wp_decl_int_arr_inc inc_tu _ _ inc_cls "frozen_buf"%pstring _ false) with "Hpf Haf Hv Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_f |].
        iIntros (fc_p) "Hpf Haf Hv Hst Hfc".
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (0 < fc))
                  (fc_p |-> primR Tint 1$m (Vint fc))) with "Hfc";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | unfold int_bound; lia | exact int_bound_0 |
              solve_cmp] |].
        iSplit.
        * iIntros (Hgt0) "Hfc". apply bool_decide_eq_true in Hgt0.
          assert (Hfc1_ib : int_bound (fc - 1)) by (unfold int_bound; lia).
          iStep (wp_decl_int_op_var_const inc_tu _ _ _ Bsub) with "Hfc";
            [discriminate | reflexivity | unfold int_bound; lia | exact int_bound_1 | exact Hfc1_ib | reflexivity |].
          iIntros (fc1_p) "Hfc Hfc1".
          iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpf Haf Hst Hv Hfc1";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_f |].
          iIntros "Hpf Haf Hst Hv Hfc1".
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc1"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          set (ip' := prot_melt_lit N lit idt.(id_prot)).
          assert (Hip'_eq : ip' =
            {| ip_num_protected := idt.(id_prot).(ip_num_protected);
               ip_irred_entailed := idt.(id_prot).(ip_irred_entailed);
               ip_ext_ent_cap := idt.(id_prot).(ip_ext_ent_cap);
               p_uvar := idt.(id_prot).(p_uvar); l_uvar := idt.(id_prot).(l_uvar);
               p_frozen := idt.(id_prot).(p_frozen); l_frozen := <[Z.to_nat v := fc - 1]> idt.(id_prot).(l_frozen);
               p_prot := idt.(id_prot).(p_prot); l_prot := idt.(id_prot).(l_prot);
               p_tainted := idt.(id_prot).(p_tainted); l_tainted := idt.(id_prot).(l_tainted);
               p_ext_ent := idt.(id_prot).(p_ext_ent); l_ext_ent := idt.(id_prot).(l_ext_ent) |}).
          { unfold ip', prot_melt_lit; fold v.
            replace (negb (lit =? 0) && (1 <=? v) && (v <=? N)) with true
              by (destruct (Z.eqb_spec lit 0); [lia | simpl; lia]).
            rewrite Hfc_eq. replace (0 <? fc) with true by lia. reflexivity. }
          set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip';
                          id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
          assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
          { pose proof (prot_melt_lit_wf N lit idt.(id_prot) ltac:(lia) Hpwf) as Hpwf'.
            destruct Hinv; constructor; simpl in *; try assumption;
              rewrite Hip'_eq /=; assumption. }
          iApply (Kmeth_void_normal Q
                    (inc_idleR this 1 F_Added C_pending CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                    with "[Hst Hk Hctrl_r Horig Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
          { iFrame "Hlit". iSplitR "HQ".
            - unfold inc_idleR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; rewrite Hip'_eq /=.
              iFrame. iPureIntro; exact Hinv'.
            - iIntros (rp) "[Hidle Hlit] Hrp".
              iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); repeat split. }
        * iIntros (Hle0) "Hfc". apply bool_decide_eq_false in Hle0.
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc"].
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          assert (Hip'_eq : prot_melt_lit N lit idt.(id_prot) = idt.(id_prot)).
          { unfold prot_melt_lit; fold v.
            replace (negb (lit =? 0) && (1 <=? v) && (v <=? N)) with true
              by (destruct (Z.eqb_spec lit 0); [lia | simpl; lia]).
            rewrite Hfc_eq. replace (0 <? fc) with false by lia. reflexivity. }
          iApply (Kmeth_void_normal Q
                    (inc_idleR this 1 F_Added C_pending CB_pending idt ** lit_p |-> primR Tint ql$m (Vint lit))
                    with "[Hst Hk Hctrl_r Horig Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
          { iFrame "Hlit". iSplitR "HQ".
            - unfold inc_idleR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; iFrame.
              iPureIntro; exact Hinv.
            - iIntros (rp) "[Hidle Hlit] Hrp".
              iApply ("HQ" $! rp idt with "[%] Hidle Hlit Hrp"); rewrite Hip'_eq; repeat split. }
      + iIntros (HgtN) "[Hv Hmv_l]". apply bool_decide_eq_false in HgtN.
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
        assert (Hip'_eq : prot_melt_lit N lit idt.(id_prot) = idt.(id_prot)).
        { unfold prot_melt_lit; fold v. replace (v <=? N) with false by lia.
          rewrite andb_false_r. reflexivity. }
        iApply (Kmeth_void_normal Q
                  (inc_idleR this 1 F_Added C_pending CB_pending idt ** lit_p |-> primR Tint ql$m (Vint lit))
                  with "[Hst Hk Hctrl_r Horig Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
        { iFrame "Hlit". iSplitR "HQ".
          - unfold inc_idleR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; iFrame.
            iPureIntro; exact Hinv.
          - iIntros (rp) "[Hidle Hlit] Hrp".
            iApply ("HQ" $! rp idt with "[%] Hidle Hlit Hrp"); rewrite Hip'_eq; repeat split. }
  Qed.

  (** 6.4 `IncrementalKernel::is_frozen(int lit)`: *)
  Theorem wp_inc_is_frozen (this lit_p : ptr) (q ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this q F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       let N := idt.(id_kd).(kd_core).(kc_max_var) in
       let res := negb (Z.eqb lit 0) && frozen_fn_of N idt.(id_prot) (SatModel.lit_var lit) in
       inc_idleR this q F_Added C_pending CB_pending idt -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool res) -* Q rp)
    |-- wp_method inc_tu m_inc_is_frozen [this; lit_p] Q.
  Proof.
    intros Hlit.
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold m_inc_is_frozen.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hz) "Hlit". apply bool_decide_eq_true in Hz; subst lit.
      iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
      iIntros (rp) "_ Hrp". iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
      iApply ("HQ" with "[$Hraw] Hlit Hrp"); iPureIntro; exact Hinv.
    - iIntros (Hnz) "Hlit". apply bool_decide_eq_false in Hnz.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, int_bound; lia).
      unfold inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & (Hnp & Hief & Hecap & Hpu_p & Hpf & Hpp & Hpt & Hpe & Hau & Haf & Hap & Hat & Hae) & Hqry & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ true
                (v_p |-> primR Tint 1$m (Vint v))) with "Hv";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hv_ib | exact int_bound_1 | solve_cmp] |].
      iSplit; [|iIntros "%Hbad"; discriminate].
      iIntros (_) "Hv".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (v <= N))
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit.
      + iIntros (HleN) "[Hv Hmv_l]". apply bool_decide_eq_true in HleN.
        pose proof (ipwf_len_frozen _ _ Hpwf) as Hlf.
        pose proof (ipwf_ib_frozen _ _ Hpwf) as Hibf.
        destruct (lookup_lt_is_Some_2 idt.(id_prot).(l_frozen) (Z.to_nat v) ltac:(lia)) as [fc Hlook_f].
        assert (Hfc_eq : z_nth idt.(id_prot).(l_frozen) v 0 = fc) by (apply z_nth_lookup; [lia | exact Hlook_f]).
        pose proof (Forall_lookup_Z _ _ _ _ Hibf Hlook_f) as Hfc_bnd. cbv beta in *.
        iStep (wp_decl_int_arr_inc inc_tu _ _ inc_cls "frozen_buf"%pstring _ false) with "Hpf Haf Hv Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_f |].
        iIntros (fc_p) "Hpf Haf Hv Hst Hfc".
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (0 < fc))
                  (fc_p |-> primR Tint 1$m (Vint fc))) with "Hfc";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | unfold int_bound; lia | exact int_bound_0 |
              solve_cmp] |].
        iSplit.
        * iIntros (Hgt0) "Hfc". apply bool_decide_eq_true in Hgt0.
          iApply (wp_block_return_bool_r inc_tu _ _ _ _ true emp);
            [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
          iIntros (rp) "_ Hrp".
          iApply Kseq_elim_ret_val.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc"].
          iApply Kseq_elim_ret_val. iApply Kseq_elim_ret_val.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          iApply Kmeth_val_ret.
          assert (Hres : negb (lit =? 0) && frozen_fn_of N idt.(id_prot) (SatModel.lit_var lit) = true).
          { unfold frozen_fn_of, SatModel.lit_var; fold v.
            destruct (Z.eqb_spec lit 0); [lia|].
            replace ((1 <=? v) && (v <=? N)) with true by lia.
            rewrite Hfc_eq; simpl; lia. }
          rewrite Hres.
          iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hnp $Hief $Hecap $Hpu_p $Hpf $Hpp $Hpt $Hpe $Hau $Haf $Hap $Hat $Hae $Hqry $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hlit Hrp").
          iPureIntro; exact Hinv.
        * iIntros (Hle0) "Hfc". apply bool_decide_eq_false in Hle0.
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hfc"].
          iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
            [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
          iIntros (rp) "_ Hrp".
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          iApply Kmeth_val_ret.
          assert (Hres : negb (lit =? 0) && frozen_fn_of N idt.(id_prot) (SatModel.lit_var lit) = false).
          { unfold frozen_fn_of, SatModel.lit_var; fold v.
            destruct (Z.eqb_spec lit 0); [lia|].
            replace ((1 <=? v) && (v <=? N)) with true by lia.
            rewrite Hfc_eq; simpl; lia. }
          rewrite Hres.
          iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hnp $Hief $Hecap $Hpu_p $Hpf $Hpp $Hpt $Hpe $Hau $Haf $Hap $Hat $Hae $Hqry $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hlit Hrp").
          iPureIntro; exact Hinv.
      + iIntros (HgtN) "[Hv Hmv_l]". apply bool_decide_eq_false in HgtN.
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
          [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
        iIntros (rp) "_ Hrp".
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
        iApply Kmeth_val_ret.
        assert (Hres : negb (lit =? 0) && frozen_fn_of N idt.(id_prot) (SatModel.lit_var lit) = false).
        { unfold frozen_fn_of, SatModel.lit_var; fold v.
          replace (v <=? N) with false by lia. rewrite !andb_false_r. reflexivity. }
        rewrite Hres.
        iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hnp $Hief $Hecap $Hpu_p $Hpf $Hpp $Hpt $Hpe $Hau $Haf $Hap $Hat $Hae $Hqry $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hlit Hrp").
        iPureIntro; exact Hinv.
  Qed.

  (** 6.5 `IncrementalKernel::clear_failed_flags()`: *)
  Lemma replicate_zero_failed_ib (n : nat) :
    List.Forall (fun x : Z => x = 0 \/ x = 1) (replicate n 0).
  Proof.
    induction n as [|n IH]; simpl; constructor; [left; reflexivity | exact IH].
  Qed.

  Lemma length_replicate_0 (n : nat) :
    length (replicate n 0) = n.
  Proof.
    induction n as [|n IH]; simpl; [reflexivity | f_equal; exact IH].
  Qed.

  Lemma replicate_S_0_end (n : nat) :
    replicate (S n) 0 = replicate n 0 ++ [0].
  Proof.
    induction n as [|n IH]; simpl; [reflexivity | f_equal; exact IH].
  Qed.

  Lemma z_nth_replicate_0 (n : nat) (i : Z) :
    z_nth (replicate n 0) i 0 = 0.
  Proof.
    unfold z_nth.
    destruct (replicate n 0 !! Z.to_nat i) as [x|] eqn:Hlk; [|reflexivity].
    apply lookup_replicate in Hlk as [-> _]. reflexivity.
  Qed.

  Theorem wp_inc_clear_failed_flags_raw (this kp failed_p : ptr)
      (qs qfk qks qm qpf : Qp) (N : Z) (l_f : list Z) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    Z.of_nat (length l_f) = 2 * N + 2 ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
    this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
    int_arrR 1 failed_p l_f **
    (Forall rp : ptr,
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) -*
       this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) -*
       int_arrR 1 failed_p (replicate (Z.to_nat (2 * N + 2)) 0) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_clear_failed_flags [this] Q.
  Proof.
    intros HN Hlen.
    assert (HN_ib : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (H2N_ib : int_bound (2 * N)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hlim_ib : int_bound (2 * N + 2)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    unfold m_inc_clear_failed_flags.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hkst & Hmv & Hpf & Haf & HQ)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
    iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
    iStep (wp_block_decl_int_r inc_tu _ _ _ _ _ (2 * N) (mv_p |-> primR Tint 1$m (Vint N))) with "Hmv_l"; [reflexivity| |].
    { intros addr Kop.
      apply (wp_op_bin_int inc_tu _ Bmul _ _ 2 N (2 * N) _);
        [reflexivity | reflexivity | exact int_bound_2 | exact HN_ib | exact H2N_ib | reflexivity |
         intros K1; apply wp_op_int_ft; exact int_bound_2 |
         intros K2; apply wp_op_local_int_only; apply local_Rbind_ne; [discriminate | reflexivity]]. }
    iIntros (two_mv_p) "Hmv_l H2mv".
    iStep (wp_decl_int_op_var_const inc_tu _ _ _ Badd) with "H2mv";
      [discriminate | reflexivity | exact H2N_ib | exact int_bound_2 | exact Hlim_ib | reflexivity |].
    iIntros (lim_p) "H2mv Hlim".
    iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (zero_p) "Hzero".
    iApply wp_decl_int_const; [exact int_bound_0|]; iIntros (s_p) "Hs".
    set (lim := 2 * N + 2) in *.
    set (I := fun (fuel : nat) =>
      (Exists (s : Z) (cur_f : list Z),
         [| 0 <= s <= lim /\
            fuel = Z.to_nat (lim - s) /\
            Z.of_nat (length cur_f) = lim /\
            take (Z.to_nat s) cur_f = replicate (Z.to_nat s) 0 |] **
         s_p       |-> primR Tint 1$m (Vint s) **
         lim_p     |-> primR Tint 1$m (Vint lim) **
         zero_p    |-> primR Tint 1$m (Vint 0) **
         mv_p      |-> primR Tint 1$m (Vint N) **
         two_mv_p  |-> primR Tint 1$m (Vint (2 * N)) **
         this |-> structR inc_cls qs$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         kp |-> structR kernel_cls qks$m **
         kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
         this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
         int_arrR 1 failed_p cur_f **
         (Forall rp : ptr,
            this |-> structR inc_cls qs$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
            kp |-> structR kernel_cls qks$m -*
            kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) -*
            this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) -*
            int_arrR 1 failed_p (replicate (Z.to_nat lim) 0) -*
            rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ [] _ I (Z.to_nat lim)
              with "[Hs Hlim Hzero Hmv_l H2mv Hst Hk Hkst Hmv Hpf Haf HQ]").
    - iIntros "(%s & %cur_f & [%Hs_bnd [%Hfuel [%Hclen %Htk]]] & Hs & Hlim & Hzero & Hmv_l & H2mv & Hst & Hk & Hkst & Hmv & Hpf & Haf & HQ)".
      assert (Hs_eq : s = lim) by lia; subst s.
      iApply (wp_cmp_locals inc_tu _ Blt _ _ s_p lim_p 1 1 lim lim false
                with "[$Hs $Hlim Hzero Hmv_l H2mv Hst Hk Hkst Hmv Hpf Haf HQ]");
        [reflexivity | reflexivity | exact Hlim_ib | exact Hlim_ib |
         solve_cmp |].
      iIntros (ft Hft) "[Hs Hlim]".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      iApply wp_block_nil.
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hs"].
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hzero"].
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hlim"].
      iApply Kdel_int_elim; [exact Logic.I | iFrame "H2mv"].
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
      rewrite take_ge in Htk; [|lia]. rewrite Htk.
      iApply (Kmeth_void_normal Q
                (this |-> structR inc_cls qs$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qm$m (Vint N) **
                 this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qpf$m (Vptr failed_p) **
                 int_arrR 1 failed_p (replicate (Z.to_nat lim) 0))
                with "[$Hst $Hk $Hkst $Hmv $Hpf $Haf HQ]").
      iIntros (rp) "(Hst & Hk & Hkst & Hmv & Hpf & Haf) Hrp".
      iApply ("HQ" with "Hst Hk Hkst Hmv Hpf Haf Hrp").
    - intros fuel.
      iIntros "(%s & %cur_f & [%Hs_bnd [%Hfuel [%Hclen %Htk]]] & Hs & Hlim & Hzero & Hmv_l & H2mv & Hst & Hk & Hkst & Hmv & Hpf & Haf & HQ)".
      assert (Hs_lt : s < lim) by lia.
      assert (Hs_ib : int_bound s) by (unfold int_bound, lim, MAX_KERNEL_VARS in *; lia).
      assert (Hs1_ib : int_bound (s + 1)) by (unfold int_bound, lim, MAX_KERNEL_VARS in *; lia).
      iApply (wp_cmp_locals inc_tu _ Blt _ _ s_p lim_p 1 1 s lim true
                with "[$Hs $Hlim Hzero Hmv_l H2mv Hst Hk Hkst Hmv Hpf Haf HQ]");
        [reflexivity | reflexivity | exact Hs_ib | exact Hlim_ib |
         solve_cmp |].
      iIntros (ft Hft) "[Hs Hlim]".
      iExists true. iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      destruct (lookup_lt_is_Some_2 cur_f (Z.to_nat s) ltac:(lia)) as [old_z Hlook].
      iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpf Haf Hst Hs Hzero";
        [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook |].
      iIntros "Hpf Haf Hst Hs Hzero".
      iStep (wp_stmt_op_local_const inc_tu _ _ Badd) with "Hs";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact Hs_ib | exact int_bound_1 | exact Hs1_ib | reflexivity |].
      iIntros "Hs".
      iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
      iExists (s + 1), (<[Z.to_nat s := 0]> cur_f).
      iFrame. iPureIntro.
      rewrite length_insert.
      split; [lia|]. split; [lia|]. split; [exact Hclen|].
      replace (Z.to_nat (s + 1)) with (S (Z.to_nat s)) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat s := 0]> cur_f) (Z.to_nat s) 0).
      + rewrite take_insert_ge_Z; [|lia].
        rewrite Htk replicate_S_0_end. reflexivity.
      + apply list_lookup_insert_eq; lia.
    - unfold I. iExists 0, l_f. iFrame. iPureIntro. repeat split; lia.
  Qed.

  Theorem wp_inc_clear_failed_flags (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query) = assump_list_of idt.(id_query) /\
          opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
          idt'.(id_query).(iq_failed_con) = idt.(id_query).(iq_failed_con) /\
          (forall l, failed_fn_of N idt'.(id_query) l = false) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_clear_failed_flags [this] Q.
  Proof.
    iIntros "([Hraw %Hinv] & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    pose proof (iqwf_len_failed _ _ _ Hqwf) as Hlf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR.
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Haa & Haf & Hacb & Hacbuf) & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
    iApply (wp_inc_clear_failed_flags_raw this idt.(id_ctrl).(ic_kp) idt.(id_query).(p_failed)
              1 1 1 1 1 N idt.(id_query).(l_failed) Q HN Hlf
              with "[$Hst $Hk $Hkst $Hmv $Hpf $Haf Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpcb Hpc Haa Hacb Hacbuf Hscr Hcore_r Hkd_r HQ]").
    iIntros (rp) "Hst Hk Hkst Hmv Hpf Haf Hrp".
    set (iq' :=
      {| iq_num_assumptions  := idt.(id_query).(iq_num_assumptions);
         iq_assump_cap       := idt.(id_query).(iq_assump_cap);
         iq_has_constraint   := idt.(id_query).(iq_has_constraint);
         iq_unsat_constraint := idt.(id_query).(iq_unsat_constraint);
         iq_failed_con       := idt.(id_query).(iq_failed_con);
         iq_cbld_len         := idt.(id_query).(iq_cbld_len);
         iq_cbld_taut        := idt.(id_query).(iq_cbld_taut);
         iq_csz              := idt.(id_query).(iq_csz);
         p_assump := idt.(id_query).(p_assump); l_assump := idt.(id_query).(l_assump);
         p_failed := idt.(id_query).(p_failed); l_failed := replicate (Z.to_nat (2 * N + 2)) 0;
         p_cbld   := idt.(id_query).(p_cbld);   l_cbld   := idt.(id_query).(l_cbld);
         p_cbuf   := idt.(id_query).(p_cbuf);   l_cbuf   := idt.(id_query).(l_cbuf) |}).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                    id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
    assert (Hqwf' : IncQueryWF N (uvar_fn_of N idt.(id_prot)) iq').
    { destruct Hqwf; constructor; simpl; try assumption.
      - rewrite length_replicate_0; unfold N in *; lia.
      - apply replicate_zero_failed_ib. }
    assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
    { destruct Hinv; constructor; simpl in *; assumption. }
    assert (Hf0 : forall l, failed_fn_of N iq' l = false).
    { intros l. unfold failed_fn_of; simpl.
      destruct (Z.eqb l 0); [reflexivity|].
      destruct (Z.abs l <=? N); [|reflexivity].
      rewrite z_nth_replicate_0. reflexivity. }
    iApply ("HQ" $! rp idt' with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc $Haa $Haf $Hacb $Hacbuf $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hrp").
    - repeat split; exact Hf0.
    - iPureIntro; exact Hinv'.
  Qed.

  (** 6.6 `IncrementalKernel::assume_lit(int lit)`: *)
  Theorem wp_inc_assume_lit (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    (lit = 0 \/
     (CdclModel.valid_lit_n N lit /\
      idt.(id_query).(iq_num_assumptions) < idt.(id_query).(iq_assump_cap))) ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query) =
            (if Z.eqb lit 0 then assump_list_of idt.(id_query)
             else assump_list_of idt.(id_query) ++ [lit]) /\
          opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
          idt'.(id_query).(iq_failed_con) = idt.(id_query).(iq_failed_con) /\
          (forall l, failed_fn_of N idt'.(id_query) l = failed_fn_of N idt.(id_query) l) /\
          (forall u, frozen_fn_of N idt'.(id_prot) u = frozen_fn_of N idt.(id_prot) u) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_assume_lit [this; lit_p] Q.
  Proof.
    intros N Hpre.
    unfold m_inc_assume_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    fold N in HN, Hpwf, Hqwf.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hlit_bnd : -2147483647 <= lit <= 2147483647).
    { destruct Hpre as [-> | [[_ Hb] _]]; unfold MAX_KERNEL_VARS in *; lia. }
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hz) "Hlit". apply bool_decide_eq_true in Hz; subst lit.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kmeth_void_ret Q
                (inc_idleR this 1 F_Added C_pending CB_pending idt ** lit_p |-> primR Tint ql$m (Vint 0))
                with "[$Hraw $Hlit HQ]"). iSplitR "HQ"; [iPureIntro; exact Hinv|].
      iIntros (rp) "[Hidle Hlit] Hrp".
      iApply ("HQ" $! rp idt with "[%] Hidle Hlit Hrp").
      repeat split; reflexivity.
    - iIntros (Hnz) "Hlit". apply bool_decide_eq_false in Hnz.
      destruct Hpre as [Hbad | [Hvlit Hna_lt]]; [congruence|].
      pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvb.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, SatModel.lit_var, int_bound, MAX_KERNEL_VARS in *; lia).
      unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Haa & Haf & Hacb & Hacbuf) & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit_bnd |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iApply (wp_stmt_inc_mcall1_var_void _ fn_inc_ensure_var m_inc_ensure_var "v"%pstring _ _
                this v_p 1 1 v
                (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                 incProtR this 1 idt.(id_prot))
                (this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                 incProtR this 1 (prot_ensure_var N v idt.(id_prot)))
                with "[$Hmod $Hst $Hv $Hk $Hkst $Hmv $Hprot Hctrl_r Horig Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hcore_r Hkd_r Hlit HQ]");
        [reflexivity | reflexivity | exact m_inc_ensure_var_in_tu | reflexivity | eexists; reflexivity | |].
      { intros p1 Qm. iIntros "(Hst & Hp1 & (Hv & Hk & Hkst & Hmv & Hprot) & HQm)".
        iApply (wp_inc_ensure_var_raw this idt.(id_ctrl).(ic_kp) p1 1 1 1 1 1 N v idt.(id_prot) Qm HN Hv_ib Hpwf
                  with "[$Hst $Hk $Hkst $Hmv $Hprot $Hp1 Hv HQm]").
        iIntros (rp) "Hst Hk Hkst Hmv Hprot Hp1 Hrp".
        iApply ("HQm" with "Hp1 [$Hv $Hst $Hk $Hkst $Hmv $Hprot] Hrp"). }
      iIntros "Hv (Hst & Hk & Hkst & Hmv & Hprot)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit; [|iIntros "%Hbad"; discriminate].
      iIntros (_) "[Hv Hmv_l]".
      pose proof (iqwf_na_bnd _ _ _ Hqwf) as Hna_bnd.
      pose proof (iqwf_acap_bnd _ _ _ Hqwf) as Hacap_bnd.
      pose proof (iqwf_len_assump _ _ _ Hqwf) as Hla.
      set (na := idt.(id_query).(iq_num_assumptions)) in *.
      set (acap := idt.(id_query).(iq_assump_cap)) in *.
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                (this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint na) **
                 this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "assump_cap"%pstring)) |-> primR Tint 1$m (Vint acap))) with "Hna Hst Hacap";
        [intros Kc; apply wp_cmp_fields;
           [reflexivity | unfold na, acap, int_bound, MAX_ARENA_CAP in *; lia |
            unfold na, acap, int_bound, MAX_ARENA_CAP in *; lia |
            solve_cmp] |].
      iSplit; [|iIntros "%Hbad"; discriminate].
      iIntros (_) "(Hna & Hst & Hacap)".
      destruct (lookup_lt_is_Some_2 idt.(id_query).(l_assump) (Z.to_nat na) ltac:(lia)) as [old_a Hlook_a].
      iStep (wp_decl_int_field inc_tu _ _ inc_cls "num_assumptions"%pstring) with "Hna Hst"; [reflexivity|].
      iIntros (idx_p) "Hna Hst Hidx".
      iStep (wp_stmt_set_arr_vars_inc inc_tu) with "Hpa Haa Hst Hidx Hlit";
        [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_a |].
      iIntros "Hpa Haa Hst Hidx Hlit".
      assert (Hna1_ib : int_bound (na + 1)) by (unfold na, acap, int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_stmt_set_field_var_const inc_tu _ inc_cls "num_assumptions"%pstring _ Badd) with "Hna Hst Hidx";
        [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |
         unfold na, acap, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         exact Hna1_ib | reflexivity |].
      iIntros "Hna Hst Hidx".
      iApply wp_block_nil.
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hidx"].
      iApply Kseq_elim_normal. iApply wp_block_nil.
      iApply Kseq_elim_normal. iApply wp_block_nil.
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
      set (ip' := prot_ensure_var N v idt.(id_prot)).
      set (iq' :=
        {| iq_num_assumptions  := na + 1;
           iq_assump_cap       := acap;
           iq_has_constraint   := idt.(id_query).(iq_has_constraint);
           iq_unsat_constraint := idt.(id_query).(iq_unsat_constraint);
           iq_failed_con       := idt.(id_query).(iq_failed_con);
           iq_cbld_len         := idt.(id_query).(iq_cbld_len);
           iq_cbld_taut        := idt.(id_query).(iq_cbld_taut);
           iq_csz              := idt.(id_query).(iq_csz);
           p_assump := idt.(id_query).(p_assump); l_assump := <[Z.to_nat na := lit]> idt.(id_query).(l_assump);
           p_failed := idt.(id_query).(p_failed); l_failed := idt.(id_query).(l_failed);
           p_cbld   := idt.(id_query).(p_cbld);   l_cbld   := idt.(id_query).(l_cbld);
           p_cbuf   := idt.(id_query).(p_cbuf);   l_cbuf   := idt.(id_query).(l_cbuf) |}).
      set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip';
                      id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
      destruct (prot_ensure_var_props N v idt.(id_prot) ltac:(lia) Hpwf)
        as [Hpwf' [Hmono [Huv_v [Hfr_eq [_ [Hief' [Hec' Hle']]]]]]].
      assert (Halist' : assump_list_of iq' = assump_list_of idt.(id_query) ++ [lit]).
      { unfold assump_list_of, iq'; simpl. fold na.
        replace (Z.to_nat (na + 1)) with (S (Z.to_nat na)) by lia.
        rewrite (take_S_lookup_Z (<[Z.to_nat na := lit]> idt.(id_query).(l_assump)) (Z.to_nat na) lit);
          [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
      assert (Hqwf' : IncQueryWF N (uvar_fn_of N ip') iq').
      { pose proof (IncQueryWF_uvar_mono N _ _ _ Hmono Hqwf) as Hqwf1.
        destruct Hqwf1. constructor; simpl; try assumption; try lia.
        - rewrite length_insert. exact iqwf_len_assump0.
        - apply Forall_insert_Z; [exact iqwf_ib_assump0 | exact Hlit_ib].
        - rewrite Halist'. apply Forall_app; split; [exact iqwf_assumps0|].
          constructor; [exact (conj Hvlit (proj1 (Huv_v Hvb))) | constructor]. }
      assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
      { destruct Hinv. constructor; simpl in *; try assumption.
        - exact (IncOrigWF_uvar_mono _ _ _ _ Hmono iii_orig0).
        - rewrite Hief' Hec' Hle'. exact iii_restore_sem0. }
      iApply (Kmeth_void_normal Q
                (inc_idleR this 1 F_Added C_pending CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                with "[Hst Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
      { iFrame "Hlit". iSplitR "HQ".
        - unfold inc_idleR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR; simpl; iFrame.
          iPureIntro; exact Hinv'.
        - iIntros (rp) "[Hidle Hlit] Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp").
          destruct (Z.eqb_spec lit 0); [lia|].
          repeat split; try assumption; try reflexivity. }
  Qed.

  (** 6.7 `IncrementalKernel::reset_assumptions()`: *)
  Theorem wp_inc_reset_assumptions (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query) = [] /\
          opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
          idt'.(id_query).(iq_failed_con) = idt.(id_query).(iq_failed_con) /\
          (forall l, failed_fn_of N idt'.(id_query) l = false) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_reset_assumptions [this] Q.
  Proof.
    unfold m_inc_reset_assumptions.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    pose proof (iqwf_len_failed _ _ _ Hqwf) as Hlf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR.
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Haa & Haf & Hacb & Hacbuf) & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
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
               int_arrR 1 idt.(id_query).(p_failed) (replicate (Z.to_nat (2 * N + 2)) 0))
              with "[$Hmod $Hst $Hk $Hkst $Hmv $Hpf $Haf Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpcb Hpc Haa Hacb Hacbuf Hscr Hcore_r Hkd_r HQ]");
      [reflexivity | exact m_inc_clear_failed_flags_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & (Hk & Hkst & Hmv & Hpf & Haf) & HQm)".
      iApply (wp_inc_clear_failed_flags_raw this idt.(id_ctrl).(ic_kp) idt.(id_query).(p_failed)
                1 1 1 1 1 N idt.(id_query).(l_failed) Qm HN Hlf
                with "[$Hst $Hk $Hkst $Hmv $Hpf $Haf HQm]").
      iIntros (rp) "Hst Hk Hkst Hmv Hpf Haf Hrp".
      iApply ("HQm" with "[$Hst $Hk $Hkst $Hmv $Hpf $Haf] Hrp"). }
    iIntros "(Hst & Hk & Hkst & Hmv & Hpf & Haf)".
    iStep (wp_stmt_set_field_const inc_tu _ inc_cls "num_assumptions"%pstring) with "Hna Hst";
      [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hna Hst".
    iApply wp_block_nil.
    set (iq' :=
      {| iq_num_assumptions  := 0;
         iq_assump_cap       := idt.(id_query).(iq_assump_cap);
         iq_has_constraint   := idt.(id_query).(iq_has_constraint);
         iq_unsat_constraint := idt.(id_query).(iq_unsat_constraint);
         iq_failed_con       := idt.(id_query).(iq_failed_con);
         iq_cbld_len         := idt.(id_query).(iq_cbld_len);
         iq_cbld_taut        := idt.(id_query).(iq_cbld_taut);
         iq_csz              := idt.(id_query).(iq_csz);
         p_assump := idt.(id_query).(p_assump); l_assump := idt.(id_query).(l_assump);
         p_failed := idt.(id_query).(p_failed); l_failed := replicate (Z.to_nat (2 * N + 2)) 0;
         p_cbld   := idt.(id_query).(p_cbld);   l_cbld   := idt.(id_query).(l_cbld);
         p_cbuf   := idt.(id_query).(p_cbuf);   l_cbuf   := idt.(id_query).(l_cbuf) |}).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                    id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
    assert (Hqwf' : IncQueryWF N (uvar_fn_of N idt.(id_prot)) iq').
    { pose proof (iqwf_na_bnd _ _ _ Hqwf).
      destruct Hqwf; constructor; simpl; try assumption; try lia.
      - rewrite length_replicate_0; unfold N in *; lia.
      - apply replicate_zero_failed_ib.
      - unfold assump_list_of; simpl; constructor. }
    assert (Hinv' : IncIdleInv F_Added C_pending CB_pending idt').
    { destruct Hinv; constructor; simpl in *; assumption. }
    assert (Hf0 : forall l, failed_fn_of N iq' l = false).
    { intros l. unfold failed_fn_of; simpl.
      destruct (Z.eqb l 0); [reflexivity|].
      destruct (Z.abs l <=? N); [|reflexivity].
      rewrite z_nth_replicate_0. reflexivity. }
    iApply (Kmeth_void_normal Q (inc_idleR this 1 F_Added C_pending CB_pending idt')
              with "[Hst Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r HQ]").
    iSplitR "HQ".
    - unfold inc_idleR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR; simpl; iFrame.
      iPureIntro; exact Hinv'.
    - iIntros (rp) "Hidle Hrp".
      iApply ("HQ" $! rp idt' with "[%] Hidle Hrp"); repeat split; exact Hf0.
  Qed.

  (** 6.8 `IncrementalKernel::failed_constraint()` & `reset_constraint()`: *)
  Theorem wp_inc_failed_constraint (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_idleR this q F_Added C_pending CB_pending idt **
    (Forall rp : ptr,
       inc_idleR this q F_Added C_pending CB_pending idt -*
       rp |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_failed_con)) -* Q rp)
    |-- wp_method inc_tu m_inc_failed_constraint [this] Q.
  Proof.
    unfold m_inc_failed_constraint.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & HQ)".
    unfold inc_rawR, incQueryR.
    iDestruct "Hraw" as "(Hst & Hctrl & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hq_rest) & Hscr & Hkd)".
    iStep (wp_block_return_bool_r inc_tu _ _ _ _ idt.(id_query).(iq_failed_con)
              (this ,, _field (Field inc_cls (field_name.Id "failed_con_flag"%pstring)) |-> primR Tbool q$m (Vbool idt.(id_query).(iq_failed_con)) **
               this |-> structR inc_cls q$m)) with "Hfc Hst";
      [reflexivity | reflexivity | intros Ke; apply (wp_op_field_bool_only inc_tu _ inc_cls "failed_con_flag"%pstring false); reflexivity |].
    iIntros (rp) "[Hfc Hst] Hrp".
    iApply Kmeth_val_ret.
    iApply ("HQ" with "[$Hst $Hctrl $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hq_rest $Hscr $Hkd] Hrp").
    iPureIntro; exact Hinv.
  Qed.

  Theorem wp_inc_reset_constraint (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
          idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query) = assump_list_of idt.(id_query) /\
          opt_constraint_of idt'.(id_query) = None /\
          idt'.(id_query).(iq_failed_con) = false /\
          (forall l, failed_fn_of N idt'.(id_query) l = failed_fn_of N idt.(id_query) l) |] -*
       inc_idleR this 1 F_Added C_pending [] idt' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_reset_constraint [this] Q.
  Proof.
    unfold m_inc_reset_constraint.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    unfold inc_rawR, incQueryR.
    iDestruct "Hraw" as "(Hst & Hctrl & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hq_arrs) & Hscr & Hkd)".
    iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "has_constraint"%pstring) with "Hhc Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hhc Hst".
    iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "unsat_constraint"%pstring) with "Huc Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Huc Hst".
    iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "failed_con_flag"%pstring) with "Hfc Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hfc Hst".
    iStep (wp_stmt_set_field_const inc_tu _ inc_cls "constrain_sz"%pstring) with "Hcsz Hst"; [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcsz Hst".
    iStep (wp_stmt_set_field_const inc_tu _ inc_cls "constrain_build_len"%pstring) with "Hcbl Hst"; [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcbl Hst".
    iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "constrain_build_taut"%pstring) with "Hcbt Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcbt Hst".
    iApply wp_block_nil.
    set (iq' :=
      {| iq_num_assumptions  := idt.(id_query).(iq_num_assumptions);
         iq_assump_cap       := idt.(id_query).(iq_assump_cap);
         iq_has_constraint   := false;
         iq_unsat_constraint := false;
         iq_failed_con       := false;
         iq_cbld_len         := 0;
         iq_cbld_taut        := false;
         iq_csz              := 0;
         p_assump := idt.(id_query).(p_assump); l_assump := idt.(id_query).(l_assump);
         p_failed := idt.(id_query).(p_failed); l_failed := idt.(id_query).(l_failed);
         p_cbld   := idt.(id_query).(p_cbld);   l_cbld   := idt.(id_query).(l_cbld);
         p_cbuf   := idt.(id_query).(p_cbuf);   l_cbuf   := idt.(id_query).(l_cbuf) |}).
    set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                    id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
    assert (Hqwf' : IncQueryWF idt.(id_kd).(kd_core).(kc_max_var)
                      (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot)) iq').
    { destruct Hqwf; constructor; simpl; try assumption; try lia.
      - unfold cbld_clause_of; simpl; constructor.
      - unfold cbld_clause_of; simpl; constructor. }
    assert (Hinv' : IncIdleInv F_Added C_pending [] idt').
    { destruct Hinv; constructor; simpl in *; try assumption.
      split; [intros Hbad; discriminate|].
      intros _. split; [split; reflexivity | intros V; unfold cbld_clause_of; simpl; reflexivity]. }
    iApply (Kmeth_void_normal Q (inc_idleR this 1 F_Added C_pending [] idt')
              with "[Hst Hctrl Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hq_arrs Hscr Hkd HQ]").
    iSplitR "HQ".
    - unfold inc_idleR, inc_rawR, incQueryR; simpl; iFrame.
      iPureIntro; exact Hinv'.
    - iIntros (rp) "Hidle Hrp".
      iApply ("HQ" $! rp idt' with "[%] Hidle Hrp"); repeat split.
  Qed.

  (** 6.9 `IncrementalKernel::val_lit(int lit)` & `failed_lit(int lit)`: *)
  Theorem wp_inc_val_lit (this lit_p : ptr) (q ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this q F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       let N := idt.(id_kd).(kd_core).(kc_max_var) in
       let v := Z.abs lit in
       let res :=
         if Z.eqb lit 0 then 0
         else if N <? v then v
         else if model_of_ext N idt.(id_kd).(kd_ext) v then v else -v in
       inc_idleR this q F_Added C_pending CB_pending idt -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tint 1$m (Vint res) -* Q rp)
    |-- wp_method inc_tu m_inc_val_lit [this; lit_p] Q.
  Proof.
    intros Hlit.
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold m_inc_val_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (kinv_ext _ _ (iii_kernel _ _ _ _ Hinv)) as Hewf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hz) "Hlit". apply bool_decide_eq_true in Hz; subst lit.
      iApply (wp_block_return_int_r inc_tu _ _ _ _ 0 emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; exact int_bound_0 | iSplitR; [done|]].
      iIntros (rp) "_ Hrp". iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
      iApply ("HQ" with "[$Hraw] Hlit Hrp"); iPureIntro; exact Hinv.
    - iIntros (Hnz) "Hlit". apply bool_decide_eq_false in Hnz.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, int_bound; lia).
      unfold inc_rawR, incCtrlR, kernel_rawR, coreR, extR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hmv & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & (Hne & Hec & Hnel & Helc & Hpmv & Hpew & Hpeo & Hpes & Hpel & Hamv & Hext_r)))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (N < v))
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit.
      + iIntros (HgtN) "[Hv Hmv_l]". apply bool_decide_eq_true in HgtN.
        iStep (wp_block_return_int_r inc_tu _ _ _ _ v
                  (v_p |-> primR Tint 1$m (Vint v))) with "Hv";
          [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
        iIntros (rp) "Hv Hrp".
        iApply Kseq_elim_ret_val.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
        iApply Kmeth_val_ret.
        destruct (Z.eqb_spec lit 0); [lia|]. replace (N <? v) with true by lia.
        iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hscr $Hkst $Hmv $Hcore_r $Hheur $Hdb $Hwatch $Hocc $Hne $Hec $Hnel $Helc $Hpmv $Hpew $Hpeo $Hpes $Hpel $Hamv $Hext_r] Hlit Hrp").
        iPureIntro; exact Hinv.
      + iIntros (HleN) "[Hv Hmv_l]". apply bool_decide_eq_false in HleN.
        assert (Hv_rng : 1 <= v <= N) by lia.
        pose proof (ewf_len_mvals _ _ Hewf) as Hlmv.
        pose proof (proj2 (ewf_ib_mvals _ _ Hewf) v Hv_rng) as Hmvals_pm.
        destruct (lookup_lt_is_Some_2 idt.(id_kd).(kd_ext).(l_mvals) (Z.to_nat v) ltac:(lia)) as [mv_z Hlook_mv].
        assert (Hmvz_eq : z_nth idt.(id_kd).(kd_ext).(l_mvals) v 1 = mv_z)
          by (apply z_nth_lookup; [lia | exact Hlook_mv]).
        rewrite Hmvz_eq in Hmvals_pm.
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpmv Hamv Hv";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_mv |].
        iIntros (mvz_p) "Hk Hst Hkst Hpmv Hamv Hv Hmvz".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (0 <= mv_z))
                  (mvz_p |-> primR Tint 1$m (Vint mv_z))) with "Hmvz";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | unfold int_bound; lia | exact int_bound_0 |
              solve_cmp] |].
        iSplit.
        * iIntros (Hge0) "Hmvz". apply bool_decide_eq_true in Hge0.
          iStep (wp_block_return_int_r inc_tu _ _ _ _ v
                    (v_p |-> primR Tint 1$m (Vint v))) with "Hv";
            [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
          iIntros (rp) "Hv Hrp".
          iApply Kseq_elim_ret_val.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmvz"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          iApply Kmeth_val_ret.
          destruct (Z.eqb_spec lit 0); [lia|]. replace (N <? v) with false by lia.
          assert (Hme : model_of_ext N idt.(id_kd).(kd_ext) v = true).
          { unfold model_of_ext. replace ((1 <=? v) && (v <=? N)) with true by lia. rewrite Hmvz_eq; lia. }
          rewrite Hme.
          iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hscr $Hkst $Hmv $Hcore_r $Hheur $Hdb $Hwatch $Hocc $Hne $Hec $Hnel $Helc $Hpmv $Hpew $Hpeo $Hpes $Hpel $Hamv $Hext_r] Hlit Hrp").
          iPureIntro; exact Hinv.
        * iIntros (Hlt0) "Hmvz". apply bool_decide_eq_false in Hlt0.
          assert (Hnv_ib : int_bound (-v)) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
          iStep wp_decl_int_neg_var with "Hv";
            [discriminate | reflexivity | exact Hv_ib | exact Hnv_ib |].
          iIntros (nv_p) "Hv Hnv".
          iStep (wp_block_return_int_r inc_tu _ _ _ _ (-v)
                    (nv_p |-> primR Tint 1$m (Vint (-v)))) with "Hnv";
            [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
          iIntros (rp) "Hnv Hrp".
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hnv"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmvz"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          iApply Kmeth_val_ret.
          destruct (Z.eqb_spec lit 0); [lia|]. replace (N <? v) with false by lia.
          assert (Hme : model_of_ext N idt.(id_kd).(kd_ext) v = false).
          { unfold model_of_ext. replace ((1 <=? v) && (v <=? N)) with true by lia. rewrite Hmvz_eq; lia. }
          rewrite Hme.
          iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hscr $Hkst $Hmv $Hcore_r $Hheur $Hdb $Hwatch $Hocc $Hne $Hec $Hnel $Helc $Hpmv $Hpew $Hpeo $Hpes $Hpel $Hamv $Hext_r] Hlit Hrp").
          iPureIntro; exact Hinv.
  Qed.

  Theorem wp_inc_failed_lit (this lit_p : ptr) (q ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this q F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       let N := idt.(id_kd).(kd_core).(kc_max_var) in
       inc_idleR this q F_Added C_pending CB_pending idt -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool (failed_fn_of N idt.(id_query) lit)) -* Q rp)
    |-- wp_method inc_tu m_inc_failed_lit [this; lit_p] Q.
  Proof.
    intros Hlit.
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold m_inc_failed_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 |
          solve_cmp] |].
    iSplit.
    - iIntros (Hz) "Hlit". apply bool_decide_eq_true in Hz; subst lit.
      iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
      iIntros (rp) "_ Hrp". iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
      iApply ("HQ" with "[$Hraw] Hlit Hrp"); iPureIntro; exact Hinv.
    - iIntros (Hnz) "Hlit". apply bool_decide_eq_false in Hnz.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, int_bound; lia).
      unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Haa & Haf & Hacb & Hacbuf) & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (N < v))
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit.
      + iIntros (HgtN) "[Hv Hmv_l]". apply bool_decide_eq_true in HgtN.
        iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
          [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
        iIntros (rp) "_ Hrp".
        iApply Kseq_elim_ret_val.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
        iApply Kmeth_val_ret.
        unfold failed_fn_of; destruct (Z.eqb_spec lit 0); [lia|].
        fold v; replace (v <=? N) with false by lia.
        iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc $Haa $Haf $Hacb $Hacbuf $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hlit Hrp").
        iPureIntro; exact Hinv.
      + iIntros (HleN) "[Hv Hmv_l]". apply bool_decide_eq_false in HleN.
        assert (Hvlit : CdclModel.valid_lit_n N lit) by (split; [exact Hnz | unfold v in HleN; lia]).
        pose proof (CdclModel.model_lit_index_bounds N lit Hvlit) as Hs_bnd.
        pose proof (iqwf_len_failed _ _ _ Hqwf) as Hlf.
        pose proof (iqwf_ib_failed _ _ _ Hqwf) as Hibf.
        fold N in Hlf.
        set (s := CdclModel.model_lit_index lit).
        destruct (lookup_lt_is_Some_2 idt.(id_query).(l_failed) (Z.to_nat s) ltac:(unfold s; lia)) as [fz Hlook_f].
        assert (Hfz_eq : z_nth idt.(id_query).(l_failed) s 0 = fz) by (apply z_nth_lookup; [unfold s; lia | exact Hlook_f]).
        pose proof (Forall_lookup_Z _ _ _ _ Hibf Hlook_f) as Hfz_01. cbv beta in *.
        iStep wp_decl_k_lit_index with "Hmod Hk Hst Hkst Hlit";
          [discriminate | reflexivity | reflexivity | unfold v, N, MAX_KERNEL_VARS in *; lia |].
        iIntros (s_p) "Hk Hst Hkst Hlit Hs".
        iStep (wp_decl_int_arr_inc inc_tu _ _ inc_cls "failed_buf"%pstring _ false) with "Hpf Haf Hs Hst";
          [discriminate | reflexivity | reflexivity | unfold s; lia | exact Hlook_f |].
        iIntros (f_p) "Hpf Haf Hs Hst Hf".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (fz <> 0))
                  (f_p |-> primR Tint 1$m (Vint fz))) with "Hf";
          [intros Kc; apply wp_cmp_local_const;
             [reflexivity | unfold int_bound; lia | exact int_bound_0 |
              solve_cmp] |].
        iSplit.
        * iIntros (Hfnz) "Hf". apply bool_decide_eq_true in Hfnz.
          iApply (wp_block_return_bool_r inc_tu _ _ _ _ true emp);
            [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
          iIntros (rp) "_ Hrp".
          iApply Kseq_elim_ret_val.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hf"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hs"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          iApply Kmeth_val_ret.
          unfold failed_fn_of; destruct (Z.eqb_spec lit 0); [lia|].
          fold v s; replace (v <=? N) with true by lia; rewrite Hfz_eq.
          destruct Hfz_01 as [-> | ->]; [congruence | simpl].
          iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc $Haa $Haf $Hacb $Hacbuf $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hlit Hrp").
          iPureIntro; exact Hinv.
        * iIntros (Hfz0) "Hf". apply bool_decide_eq_false in Hfz0.
          iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
            [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
          iIntros (rp) "_ Hrp".
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hf"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hs"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
          iApply Kmeth_val_ret.
          unfold failed_fn_of; destruct (Z.eqb_spec lit 0); [lia|].
          fold v s; replace (v <=? N) with true by lia; rewrite Hfz_eq.
          destruct Hfz_01 as [-> | ->]; [simpl | exfalso; apply Hfz0; discriminate].
          iApply ("HQ" with "[$Hst $Hk $Hctrl_r $Horig $Hprot $Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc $Haa $Haf $Hacb $Hacbuf $Hscr $Hkst $Hmv $Hcore_r $Hkd_r] Hlit Hrp").
          iPureIntro; exact Hinv.
  Qed.

  (** 6.10 Composable loop & mixed field/array statement helpers + streaming
      clause-buffer append combinator (shared by `add_lit(lit != 0)` and
      `constrain_lit(lit != 0)`): *)

  Definition Kloop_brk (Next Post : mpred) : Kpred :=
    KP (fun rt =>
      match rt with
      | Normal   => |> Next
      | Continue => |> Next
      | Break    => Post
      | _        => False%I
      end).

  Lemma Kloop_brk_normal (Next Post : mpred) :
    (|> Next) |-- Kloop_brk Next Post Normal.
  Proof. simpl; done. Qed.

  Lemma Kloop_brk_continue (Next Post : mpred) :
    (|> Next) |-- Kloop_brk Next Post Continue.
  Proof. simpl; done. Qed.

  Lemma Kloop_brk_break (Next Post : mpred) :
    Post |-- Kloop_brk Next Post Break.
  Proof. simpl; done. Qed.

  Lemma wp_block_break (ρ : region) (ss : list Stmt) (K : Kpred) :
    K Break |-- wp_block inc_tu ρ (Sbreak :: ss) K.
  Proof.
    iEval (rewrite wp_block_unfold).
    iIntros "HK !> !> !>".
    iApply wp_break. iNext. cbn [Kseq Kseq_inner].
    setoid_rewrite monPred_at_fupd. iModIntro. iExact "HK".
  Qed.

  Lemma wp_block_continue (ρ : region) (ss : list Stmt) (K : Kpred) :
    K Continue |-- wp_block inc_tu ρ (Scontinue :: ss) K.
  Proof.
    iEval (rewrite wp_block_unfold).
    iIntros "HK !> !> !>".
    iApply wp_continue. iNext. cbn [Kseq Kseq_inner].
    setoid_rewrite monPred_at_fupd. iModIntro. iExact "HK".
  Qed.

  (** Frame-friendly finite-fuel `while` combinator (`0` `iLöb`!): only the
      loop-modified resources need to appear in [Inv], while all surrounding
      resources and the post-loop continuation `(Post -* wp_block inc_tu ρ ss K)`
      remain framed automatically! *)
  Lemma wp_block_while_brk (ρ : region)
      (test : Expr) (body_ss ss : list Stmt) (K : Kpred)
      (Inv : nat -> mpred) (Post : mpred) (fuel : nat) :
    (Inv 0%nat |--
       wp_operand inc_tu ρ test (fun v ft =>
         [| v = Vbool false /\ ft_nop inc_tu ft |] ** Post)) ->
    (forall n : nat,
       Inv (S n) |--
       wp_operand inc_tu ρ test (fun v ft =>
         Exists b : bool,
           [| v = Vbool b /\ ft_nop inc_tu ft |] **
           if b
           then wp_block inc_tu ρ body_ss (Kloop_brk (Inv n) Post)
           else Post)) ->
    Inv fuel ** (Post -* wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (Swhile None test (Sseq body_ss) :: ss) K.
  Proof.
    intros H0 Hstep.
    set (R := (Post -* wp_block inc_tu ρ ss K)%I).
    set (I := fun n : nat => (Inv n ** R)%I).
    change (I fuel |-- wp_block inc_tu ρ (Swhile None test (Sseq body_ss) :: ss) K).
    apply (wp_block_while_fuel inc_tu ρ test body_ss ss K I fuel).
    - unfold I. iIntros "[Hinv0 HR]".
      iDestruct (H0 with "Hinv0") as "Hop".
      iApply (wp_operand_frame with "[HR] Hop"); [reflexivity|].
      iIntros (v ft) "[%Hv Hpost]".
      iSplitR; [iPureIntro; exact Hv | iApply ("HR" with "Hpost")].
    - intros n. unfold I. iIntros "[Hinvs HR]".
      iDestruct (Hstep n with "Hinvs") as "Hop".
      iApply (wp_operand_frame with "[HR] Hop"); [reflexivity|].
      iIntros (v ft) "(%b & %Hv & Hbr)".
      iExists b. iSplitR; [iPureIntro; exact Hv|].
      destruct b.
      + iApply (wp_block_frame with "[HR] Hbr").
        iIntros (rt) "Hk".
        destruct rt; simpl; try iDestruct "Hk" as "[]".
        * iNext. iFrame "HR Hk".
        * iApply ("HR" with "Hk").
        * iNext. iFrame "HR Hk".
      + iApply ("HR" with "Hbr").
  Qed.

  Lemma wp_stmt_set_arr_var_field (ρ : region)
      (arr_nm : PrimString.string) (idx_nm : ident) (rhs_fnm : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p : ptr) (qf qs qi qr : Qp)
      (xs : list Z) (idx old_z new_z : Z) :
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some old_z ->
    this ,, _field (Field inc_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR 1 arr_p xs **
    this |-> structR inc_cls qs$m **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this ,, _field (Field inc_cls (field_name.Id rhs_fnm)) |-> primR Tint qr$m (Vint new_z) **
    (this ,, _field (Field inc_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR 1 arr_p (<[Z.to_nat idx := new_z]> xs) -*
     this |-> structR inc_cls qs$m -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     this ,, _field (Field inc_cls (field_name.Id rhs_fnm)) |-> primR Tint qr$m (Vint new_z) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                           (field_name.Id rhs_fnm) false Tint)) Tint) :: ss) K.
  Proof.
    intros Hth Hli Hge Hlook. unfold int_arrR.
    iIntros "(Hfp & Harr & Hst & Hidx & Hrhs & Hnext)".
    iApply (wp_block_assign_arr_int_r inc_tu ρ inc_cls arr_nm _ _ ss K this arr_p qf qs xs idx old_z new_z
              (idx_p |-> primR Tint qi$m (Vint idx) **
               this ,, _field (Field inc_cls (field_name.Id rhs_fnm)) |-> primR Tint qr$m (Vint new_z))
              with "[$Hfp $Harr $Hst $Hidx $Hrhs Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity | exact Hge | exact Hlook | |
       intros Ki; apply (wp_op_local_int_ft inc_tu ρ idx_nm idx_p qi idx _); exact Hli |
       iIntros "Hfp Harr Hst [Hidx Hrhs]"; iApply ("Hnext" with "Hfp Harr Hst Hidx Hrhs")].
    intros Kr. iIntros "[(Hfp & Harr & Hst & [Hidx Hrhs]) HKr]".
    iApply (wp_op_field_int _ _ inc_cls rhs_fnm false with "[$Hrhs $Hst Hfp Harr Hidx HKr]"); [exact Hth|].
    iIntros "Hrhs Hst".
    iApply ("HKr" with "[%] [$Hfp $Harr $Hst $Hidx $Hrhs]"); exact (ft_nop_id inc_tu).
  Qed.

  Lemma wp_stmt_set_field_var_field (ρ : region)
      (dst_fnm : PrimString.string) (y : ident) (rhs_fnm : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred)
      (this py : ptr) (qs qy qr : Qp) (old_z zy zr res : Z) :
    _this ρ = this ->
    _local ρ y = py ->
    int_bound zy -> int_bound zr -> int_bound res ->
    match op with Badd => res = zy + zr | Bsub => res = zy - zr | Bmul => res = zy * zr | Bdiv => zr <> 0 /\ res = Z.quot zy zr | _ => False end ->
    this ,, _field (Field inc_cls (field_name.Id dst_fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR inc_cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    this ,, _field (Field inc_cls (field_name.Id rhs_fnm)) |-> primR Tint qr$m (Vint zr) **
    (this ,, _field (Field inc_cls (field_name.Id dst_fnm)) |-> primR Tint 1$m (Vint res) -*
     this |-> structR inc_cls qs$m -*
     py |-> primR Tint qy$m (Vint zy) -*
     this ,, _field (Field inc_cls (field_name.Id rhs_fnm)) |-> primR Tint qr$m (Vint zr) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id dst_fnm) false Tint)
            (Ebinop op
              (Ecast Cl2r (Evar y Tint))
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id rhs_fnm) false Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hly Hzy Hzr Hres Hop.
    iIntros "(Hdst & Hst & Hy & Hrf & Hnext)".
    iApply (wp_block_assign_field_int_r inc_tu ρ inc_cls dst_fnm _ ss K this qs old_z res
              (py |-> primR Tint qy$m (Vint zy) **
               this ,, _field (Field inc_cls (field_name.Id rhs_fnm)) |-> primR Tint qr$m (Vint zr))
              with "[$Hdst $Hst $Hy $Hrf Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | |
       iIntros "Hdst Hst [Hy Hrf]"; iApply ("Hnext" with "Hdst Hst Hy Hrf")].
    intros Kr. apply (wp_op_bin_int inc_tu ρ op _ _ zy zr res _);
      [reflexivity | reflexivity | exact Hzy | exact Hzr | exact Hres | exact Hop | |].
    - intros K1. iIntros "[(Hdst & Hst & [Hy Hrf]) HK1]".
      iApply (wp_op_local_int with "[$Hy Hdst Hst Hrf HK1]"); [exact Hly|].
      iIntros "Hy". iApply ("HK1" with "[%] [$Hdst $Hst $Hy $Hrf]"); exact (ft_nop_id inc_tu).
    - intros K2. iIntros "[(Hdst & Hst & [Hy Hrf]) HK2]".
      iApply (wp_op_field_int _ _ inc_cls rhs_fnm false with "[$Hrf $Hst Hdst Hy HK2]"); [exact Hth|].
      iIntros "Hrf Hst". iApply ("HK2" with "[%] [$Hdst $Hst $Hy $Hrf]"); exact (ft_nop_id inc_tu).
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

  Definition kd_set_unsat (kd : KernelData) : KernelData :=
    {| kd_core  := core_set_unsat kd.(kd_core);
       kd_heur  := kd.(kd_heur);
       kd_db    := kd.(kd_db);
       kd_watch := kd.(kd_watch);
       kd_occ   := kd.(kd_occ);
       kd_ext   := kd.(kd_ext) |}.

  Lemma KernelInv_set_unsat_singleton_nil (F0 : SatModel.cnf) (kd : KernelData) :
    KernelInv F0 kd ->
    KernelInv [[]] (kd_set_unsat kd).
  Proof.
    intros [Hcwf Hhwf Hdbwf Hwwf Howf Hewf _].
    constructor; simpl.
    - destruct Hcwf; constructor; simpl; assumption.
    - exact Hhwf.
    - exact Hdbwf.
    - exact Hwwf.
    - exact Howf.
    - exact Hewf.
    - constructor; simpl.
      + intros _; exact unsat_singleton_nil.
      + intros Hbad; discriminate.
  Qed.

  Lemma wp_stream_buf_append_lit (ρ : region)
      (taut_fnm len_fnm buf_fnm : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (this buf_p lit_p mv_p : ptr) (qs qpb ql qm : Qp)
      (N lit len0 : Z) (taut0 : bool) (l_buf : list Z)
      (uvar_fn : SatModel.var -> bool) (C0 : SatModel.clause) :
    _this ρ = this ->
    _local ρ "lit"%pstring = lit_p ->
    _local ρ "mv"%pstring = mv_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    CdclModel.valid_lit_n N lit ->
    uvar_fn (SatModel.lit_var lit) = true ->
    0 <= len0 <= N ->
    Z.of_nat (length l_buf) = N + 2 ->
    List.Forall int_bound l_buf ->
    NoDup (map SatModel.lit_var (take (Z.to_nat len0) l_buf)) ->
    List.Forall (fun l => CdclModel.valid_lit_n N l /\ uvar_fn (SatModel.lit_var l) = true)
                (take (Z.to_nat len0) l_buf) ->
    ((taut0 = true -> forall V, SatModel.sat_clause V C0) /\
     (taut0 = false -> forall V, SatModel.sat_clause V C0 <->
                                 SatModel.sat_clause V (take (Z.to_nat len0) l_buf))) ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool taut0) **
    this ,, _field (Field inc_cls (field_name.Id len_fnm))  |-> primR Tint 1$m (Vint len0) **
    this ,, _field (Field inc_cls (field_name.Id buf_fnm))  |-> primR (Tptr Tint) qpb$m (Vptr buf_p) **
    int_arrR 1 buf_p l_buf **
    lit_p |-> primR Tint ql$m (Vint lit) **
    mv_p  |-> primR Tint qm$m (Vint N) **
    (Forall (taut' : bool) (len' : Z) (l_buf' : list Z),
       [| 0 <= len' <= N /\
          Z.of_nat (length l_buf') = N + 2 /\
          List.Forall int_bound l_buf' /\
          NoDup (map SatModel.lit_var (take (Z.to_nat len') l_buf')) /\
          List.Forall (fun l => CdclModel.valid_lit_n N l /\ uvar_fn (SatModel.lit_var l) = true)
                      (take (Z.to_nat len') l_buf') /\
          (taut' = true -> forall V, SatModel.sat_clause V (C0 ++ [lit])) /\
          (taut' = false ->
           1 <= len' /\
           forall V, SatModel.sat_clause V (C0 ++ [lit]) <->
                     SatModel.sat_clause V (take (Z.to_nat len') l_buf')) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool taut') -*
       this ,, _field (Field inc_cls (field_name.Id len_fnm))  |-> primR Tint 1$m (Vint len') -*
       this ,, _field (Field inc_cls (field_name.Id buf_fnm))  |-> primR (Tptr Tint) qpb$m (Vptr buf_p) -*
       int_arrR 1 buf_p l_buf' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       mv_p  |-> primR Tint qm$m (Vint N) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sif None None
             (Eunop Unot (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                            (field_name.Id taut_fnm) false Tbool)) Tbool)
             (Sseq
               [Sdecl [Dvar "dup"%pstring Tbool (Some (Ebool false))];
                Sdecl [Dvar "neg_lit"%pstring Tint (Some (Eunop Uminus (Ecast Cl2r (Evar "lit"%pstring Tint)) Tint))];
                Sdecl [Dvar "i"%pstring Tint (Some (Eint 0 Tint))];
                Swhile None
                  (Ebinop Blt (Ecast Cl2r (Evar "i"%pstring Tint))
                     (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                    (field_name.Id len_fnm) false Tint)) Tbool)
                  (Sseq
                    [Sdecl [Dvar "prev"%pstring Tint
                       (Some (Ecast Cl2r (Esubscript
                         (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                        (field_name.Id buf_fnm) false (Tptr Tint)))
                         (Ecast Cl2r (Evar "i"%pstring Tint)) Tint)))];
                     Sif None None
                       (Ebinop Beq (Ecast Cl2r (Evar "prev"%pstring Tint)) (Ecast Cl2r (Evar "neg_lit"%pstring Tint)) Tbool)
                       (Sseq [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                        (field_name.Id taut_fnm) false Tbool) (Ebool true) Tbool)])
                       (Sseq []);
                     Sif None None
                       (Ebinop Beq (Ecast Cl2r (Evar "prev"%pstring Tint)) (Ecast Cl2r (Evar "lit"%pstring Tint)) Tbool)
                       (Sseq [Sexpr (Eassign (Evar "dup"%pstring Tbool) (Ebool true) Tbool)])
                       (Sseq []);
                     Sexpr (Eassign (Evar "i"%pstring Tint)
                              (Ebinop Badd (Ecast Cl2r (Evar "i"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]);
                Sif None None
                  (Eunop Unot (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id taut_fnm) false Tbool)) Tbool)
                  (Sseq
                    [Sif None None
                       (Eunop Unot (Ecast Cl2r (Evar "dup"%pstring Tbool)) Tbool)
                       (Sseq
                         [Sif None None
                            (Ebinop Ble
                               (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                              (field_name.Id len_fnm) false Tint))
                               (Ecast Cl2r (Evar "mv"%pstring Tint)) Tbool)
                            (Sseq
                              [Sdecl [Dvar "idx"%pstring Tint
                                 (Some (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                                      (field_name.Id len_fnm) false Tint)))];
                               Sexpr (Eassign
                                 (Esubscript
                                   (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                                  (field_name.Id buf_fnm) false (Tptr Tint)))
                                   (Ecast Cl2r (Evar "idx"%pstring Tint)) Tint)
                                 (Ecast Cl2r (Evar "lit"%pstring Tint)) Tint);
                               Sexpr (Eassign
                                 (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                    (field_name.Id len_fnm) false Tint)
                                 (Ebinop Badd (Ecast Cl2r (Evar "idx"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])
                            (Sseq [])])
                       (Sseq [])])
                  (Sseq [])])
             (Sseq []) :: ss) K.
  Proof.
    intros Hth Hll Hlmv HN Hvlit Huvar Hlen0_bnd Hblen Hbib Hbnd Hbval [Hsem_t Hsem_f].
    assert (HN_ib : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hlen0_ib : int_bound len0) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hlit_nz : lit <> 0) by (destruct Hvlit; assumption).
    assert (Hlit_ib : int_bound lit) by (destruct Hvlit; unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hnlit_ib : int_bound (-lit)) by (destruct Hvlit; unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iIntros "(Hst & Htaut & Hlen & Hbufp & Hbuf & Hlit & Hmv & Hnext)".
    iStep (wp_block_if_then_r inc_tu ρ _ _ ss K (negb taut0)
              (this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool taut0) **
               this |-> structR inc_cls qs$m)) with "Htaut Hst";
      [intros Kc; apply (wp_cmp_not_field_bool ρ taut_fnm this 1 qs taut0); exact Hth |].
    iSplit.
    - iIntros (Hnt0) "[Htaut Hst]".
      destruct taut0; simpl in Hnt0; [discriminate|].
      pose proof (Hsem_f eq_refl) as Hc0_iff.
      iApply (wp_decl_bool_const inc_tu _ "dup"%pstring _ _ false); iIntros (dup_p) "Hdup".
      iStep wp_decl_int_neg_var with "Hlit";
        [discriminate | apply local_Rbind_ne; [discriminate | exact Hll] | exact Hlit_ib | exact Hnlit_ib |].
      iIntros (nlit_p) "Hlit Hnlit".
      iApply (wp_decl_int_const inc_tu _ "i"%pstring _ _ 0); [exact int_bound_0|]; iIntros (i_p) "Hi".
      set (ρ_l := Rbind "i"%pstring i_p (Rbind "neg_lit"%pstring nlit_p (Rbind "dup"%pstring dup_p ρ))).
      assert (Hll_l : _local ρ_l "lit"%pstring = lit_p).
      { unfold ρ_l. do 3 (apply local_Rbind_ne; [discriminate|]). exact Hll. }
      assert (Hlmv_l : _local ρ_l "mv"%pstring = mv_p).
      { unfold ρ_l. do 3 (apply local_Rbind_ne; [discriminate|]). exact Hlmv. }
      set (Inv := fun (fuel : nat) =>
        (Exists (i : Z) (ct cd : bool),
           [| 0 <= i <= len0 /\
              fuel = Z.to_nat (len0 - i) /\
              (ct = true <-> In (-lit) (take (Z.to_nat i) l_buf)) /\
              (cd = true <-> In lit (take (Z.to_nat i) l_buf)) |] **
           i_p    |-> primR Tint 1$m (Vint i) **
           dup_p  |-> primR Tbool 1$m (Vbool cd) **
           nlit_p |-> primR Tint 1$m (Vint (-lit)) **
           this |-> structR inc_cls qs$m **
           this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool ct) **
           this ,, _field (Field inc_cls (field_name.Id len_fnm))  |-> primR Tint 1$m (Vint len0) **
           this ,, _field (Field inc_cls (field_name.Id buf_fnm))  |-> primR (Tptr Tint) qpb$m (Vptr buf_p) **
           int_arrR 1 buf_p l_buf **
           lit_p |-> primR Tint ql$m (Vint lit))%I).
      set (Post :=
        (Exists (ct cd : bool),
           [| (ct = true <-> In (-lit) (take (Z.to_nat len0) l_buf)) /\
              (cd = true <-> In lit (take (Z.to_nat len0) l_buf)) |] **
           i_p    |-> primR Tint 1$m (Vint len0) **
           dup_p  |-> primR Tbool 1$m (Vbool cd) **
           nlit_p |-> primR Tint 1$m (Vint (-lit)) **
           this |-> structR inc_cls qs$m **
           this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool ct) **
           this ,, _field (Field inc_cls (field_name.Id len_fnm))  |-> primR Tint 1$m (Vint len0) **
           this ,, _field (Field inc_cls (field_name.Id buf_fnm))  |-> primR (Tptr Tint) qpb$m (Vptr buf_p) **
           int_arrR 1 buf_p l_buf **
           lit_p |-> primR Tint ql$m (Vint lit))%I).
      iApply (wp_block_while_brk ρ_l _ _ _ _ Inv Post (Z.to_nat len0)).
      + (* `fuel = 0`: `i = len0` *)
        iIntros "(%i & %ct & %cd & [%Hi_bnd [%Hfuel [%Hct %Hcd]]] & Hi & Hdup & Hnlit & Hst & Htaut & Hlen & Hbufp & Hbuf & Hlit)".
        assert (i = len0) by lia; subst i.
        iApply (wp_cmp_local_field inc_tu ρ_l Blt "i"%pstring inc_cls len_fnm i_p this 1 1 qs len0 len0 false
                  with "[$Hi $Hlen $Hst Hdup Hnlit Htaut Hbufp Hbuf Hlit]");
          [reflexivity | exact Hth | exact Hlen0_ib | exact Hlen0_ib |
           solve_cmp |].
        iIntros (ft Hft) "(Hi & Hlen & Hst)".
        iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
        iExists ct, cd. iFrame. iPureIntro; exact (conj Hct Hcd).
      + (* `fuel = S n`: `0 <= i < len0` *)
        intros n.
        iIntros "(%i & %ct & %cd & [%Hi_bnd [%Hfuel [%Hct %Hcd]]] & Hi & Hdup & Hnlit & Hst & Htaut & Hlen & Hbufp & Hbuf & Hlit)".
        assert (Hi_lt : i < len0) by lia.
        assert (Hi_ib : int_bound i) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hi1_ib : int_bound (i + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        iApply (wp_cmp_local_field inc_tu ρ_l Blt "i"%pstring inc_cls len_fnm i_p this 1 1 qs i len0 true
                  with "[$Hi $Hlen $Hst Hdup Hnlit Htaut Hbufp Hbuf Hlit]");
          [reflexivity | exact Hth | exact Hi_ib | exact Hlen0_ib |
           solve_cmp |].
        iIntros (ft Hft) "(Hi & Hlen & Hst)".
        iExists true. iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
        destruct (lookup_lt_is_Some_2 l_buf (Z.to_nat i) ltac:(lia)) as [prev Hlook_p].
        pose proof (Forall_lookup_Z _ _ _ _ Hbib Hlook_p) as Hprev_ib. cbv beta in *.
        iStep (wp_decl_int_arr_inc inc_tu ρ_l "prev"%pstring inc_cls buf_fnm "i"%pstring false) with "Hbufp Hbuf Hi Hst";
          [discriminate | exact Hth | reflexivity | lia | exact Hlook_p |].
        iIntros (prev_p) "Hbufp Hbuf Hi Hst Hprev".
        set (ct1 := if bool_decide (prev = -lit) then true else ct).
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev = -lit))
                  (prev_p |-> primR Tint 1$m (Vint prev) ** nlit_p |-> primR Tint 1$m (Vint (-lit)))) with "Hprev Hnlit";
          [intros Kc; apply wp_cmp_locals;
             [reflexivity | reflexivity | exact Hprev_ib | exact Hnlit_ib | reflexivity] |].
        assert (Hjoin1 :
          prev_p |-> primR Tint 1$m (Vint prev) **
          nlit_p |-> primR Tint 1$m (Vint (-lit)) **
          i_p    |-> primR Tint 1$m (Vint i) **
          dup_p  |-> primR Tbool 1$m (Vbool cd) **
          this |-> structR inc_cls qs$m **
          this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool ct1) **
          this ,, _field (Field inc_cls (field_name.Id len_fnm))  |-> primR Tint 1$m (Vint len0) **
          this ,, _field (Field inc_cls (field_name.Id buf_fnm))  |-> primR (Tptr Tint) qpb$m (Vptr buf_p) **
          int_arrR 1 buf_p l_buf **
          lit_p |-> primR Tint ql$m (Vint lit)
          |-- wp_block inc_tu (Rbind "prev"%pstring prev_p ρ_l)
                [Sif None None (Ebinop Beq (Ecast Cl2r (Evar "prev"%pstring Tint)) (Ecast Cl2r (Evar "lit"%pstring Tint)) Tbool)
                   (Sseq [Sexpr (Eassign (Evar "dup"%pstring Tbool) (Ebool true) Tbool)]) (Sseq []);
                 Sexpr (Eassign (Evar "i"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "i"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                (Kdel_int prev_p (Kloop_brk (Inv n) Post))).
        { iIntros "(Hprev & Hnlit & Hi & Hdup & Hst & Htaut & Hlen & Hbufp & Hbuf & Hlit)".
          set (cd1 := if bool_decide (prev = lit) then true else cd).
          assert (Htk_step : take (Z.to_nat (i + 1)) l_buf = take (Z.to_nat i) l_buf ++ [prev]).
          { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
            exact (take_S_lookup_Z l_buf (Z.to_nat i) prev Hlook_p). }
          assert (Hct1 : ct1 = true <-> In (-lit) (take (Z.to_nat (i + 1)) l_buf)).
          { rewrite Htk_step in_app_iff /=. unfold ct1.
            case_bool_decide as Heq.
            - subst prev. split; [intros _; right; left; reflexivity | intros _; reflexivity].
            - rewrite Hct. split; [intros H; left; exact H | intros [H | [H | []]]; [exact H | congruence]]. }
          assert (Hcd1 : cd1 = true <-> In lit (take (Z.to_nat (i + 1)) l_buf)).
          { rewrite Htk_step in_app_iff /=. unfold cd1.
            case_bool_decide as Heq.
            - subst prev. split; [intros _; right; left; reflexivity | intros _; reflexivity].
            - rewrite Hcd. split; [intros H; left; exact H | intros [H | [H | []]]; [exact H | congruence]]. }
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev = lit))
                    (prev_p |-> primR Tint 1$m (Vint prev) ** lit_p |-> primR Tint ql$m (Vint lit))) with "Hprev Hlit";
            [intros Kc; apply wp_cmp_locals;
               [reflexivity | apply local_Rbind_ne; [discriminate | exact Hll_l] |
                exact Hprev_ib | exact Hlit_ib | reflexivity] |].
          iSplit.
          - iIntros (Hb_eq) "[Hprev Hlit]".
            iStep (wp_stmt_set_local_bool inc_tu _ "dup"%pstring) with "Hdup";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hdup".
            iApply wp_block_nil. iApply Kseq_elim_normal.
            iStep (wp_stmt_op_local_const inc_tu _ "i"%pstring Badd) with "Hi";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hi_ib | exact int_bound_1 | exact Hi1_ib | reflexivity |]; iIntros "Hi".
            iApply wp_block_nil.
            iApply Kdel_int_elim; [exact Logic.I | iFrame "Hprev"].
            iApply Kloop_brk_normal. iNext.
            iExists (i + 1), ct1, true. iFrame.
            iPureIntro; unfold cd1 in Hcd1; rewrite Hb_eq in Hcd1; repeat split; try lia; tauto.
          - iIntros (Hb_ne) "[Hprev Hlit]".
            iStep (wp_stmt_op_local_const inc_tu _ "i"%pstring Badd) with "Hi";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact Hi_ib | exact int_bound_1 | exact Hi1_ib | reflexivity |]; iIntros "Hi".
            iApply wp_block_nil.
            iApply Kdel_int_elim; [exact Logic.I | iFrame "Hprev"].
            iApply Kloop_brk_normal. iNext.
            iExists (i + 1), ct1, cd. iFrame.
            iPureIntro; unfold cd1 in Hcd1; rewrite Hb_ne in Hcd1; repeat split; try lia; tauto. }
        iSplit.
        * iIntros (Hb_t) "[Hprev Hnlit]".
          unfold ct1 in Hjoin1; rewrite Hb_t in Hjoin1.
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls taut_fnm) with "Htaut Hst";
            [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Htaut Hst".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply Hjoin1. iFrame.
        * iIntros (Hb_nt) "[Hprev Hnlit]".
          unfold ct1 in Hjoin1; rewrite Hb_nt in Hjoin1.
          iApply Hjoin1. iFrame.
      + (* Initialize `Inv (Z.to_nat len0)` and handle `Post` after the loop: *)
        iSplitL "Hi Hdup Hnlit Hst Htaut Hlen Hbufp Hbuf Hlit".
        { iExists 0, false, false. iFrame. iPureIntro.
          split; [lia|]. split; [lia|].
          simpl. split; split; intros H; inversion H. }
        iIntros "(%ct & %cd & [%Hct %Hcd] & Hi & Hdup & Hnlit & Hst & Htaut & Hlen & Hbufp & Hbuf & Hlit)".
        set (cl0 := take (Z.to_nat len0) l_buf) in *.
        iStep (wp_block_if_then_r inc_tu ρ_l _ _ [] _ (negb ct)
                  (this ,, _field (Field inc_cls (field_name.Id taut_fnm)) |-> primR Tbool 1$m (Vbool ct) **
                   this |-> structR inc_cls qs$m)) with "Htaut Hst";
          [intros Kc; apply (wp_cmp_not_field_bool ρ_l taut_fnm this 1 qs ct); exact Hth |].
        iSplit.
        * (* `!ct = true` -> `ct = false`, so `~ In (-lit) cl0` *)
          iIntros (Hnct) "[Htaut Hst]".
          destruct ct; simpl in Hnct; [discriminate|].
          assert (Hnot_neg : ~ In (-lit) cl0) by (intros H; apply Hct in H; discriminate).
          iStep (wp_block_if_then_r inc_tu ρ_l _ _ [] _ (negb cd)
                    (dup_p |-> primR Tbool 1$m (Vbool cd))) with "Hdup";
            [intros Kc; apply (wp_cmp_not_local_bool ρ_l "dup"%pstring dup_p 1 cd); reflexivity |].
          iSplit.
          -- (* `!cd = true` -> `cd = false`, so `~ In lit cl0`: append `lit`! *)
             iIntros (Hncd) "Hdup".
             destruct cd; simpl in Hncd; [discriminate|].
             assert (Hnot_dup : ~ In lit cl0) by (intros H; apply Hcd in H; discriminate).
             assert (Hnot_var : ~ In (SatModel.lit_var lit) (map SatModel.lit_var cl0)).
             { intros Hvin. apply in_map_iff in Hvin as [x [Hv_eq Hxin]].
               rewrite Forall_forall in Hbval.
               destruct (Hbval x Hxin) as [[Hxnz _] _].
               unfold SatModel.lit_var in Hv_eq.
               assert (x = lit \/ x = -lit) by lia.
               destruct H; [exact (Hnot_dup (eq_ind _ (fun y => In y cl0) Hxin _ H)) |
                            exact (Hnot_neg (eq_ind _ (fun y => In y cl0) Hxin _ H))]. }
             assert (Hnd1 : NoDup (map SatModel.lit_var (cl0 ++ [lit]))).
             { rewrite map_app /=.
               apply NoDup_app; split; [exact Hbnd|].
               split; [intros v Hv [<- | []]; exact (Hnot_var Hv) | constructor; [intros [] | constructor]]. }
             assert (Hval1 : List.Forall (CdclModel.valid_lit_n N) (cl0 ++ [lit])).
             { apply Forall_app; split.
               - eapply Forall_impl; [|exact Hbval]; intros x [Hx _]; exact Hx.
               - constructor; [exact Hvlit | constructor]. }
             pose proof (nodup_valid_vars_len_le N (cl0 ++ [lit]) ltac:(lia) Hnd1 Hval1) as Hlen1_le.
             assert (Hcl0_len : length cl0 = Z.to_nat len0)
               by (unfold cl0; rewrite length_take; lia).
             rewrite length_app Hcl0_len /= in Hlen1_le.
             assert (Hlen1_bnd : 1 <= len0 + 1 <= N) by lia.
             assert (Hlen1_ib : int_bound (len0 + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             iStep (wp_block_if_then_r inc_tu ρ_l _ _ [] _ true
                       (this ,, _field (Field inc_cls (field_name.Id len_fnm)) |-> primR Tint 1$m (Vint len0) **
                        this |-> structR inc_cls qs$m **
                        mv_p |-> primR Tint qm$m (Vint N))) with "Hlen Hst Hmv";
               [intros Kc; apply (wp_cmp_field_local inc_tu ρ_l Ble inc_cls len_fnm "mv"%pstring this mv_p 1 qm qs len0 N true);
                  [exact Hth | exact Hlmv_l | exact Hlen0_ib | exact HN_ib |
                   solve_cmp] |].
             iSplit; [|iIntros "%Hbad"; discriminate].
             iIntros (_) "(Hlen & Hst & Hmv)".
             destruct (lookup_lt_is_Some_2 l_buf (Z.to_nat len0) ltac:(lia)) as [old_b Hlook_b].
             iStep (wp_decl_int_field inc_tu ρ_l "idx"%pstring inc_cls len_fnm) with "Hlen Hst"; [exact Hth|].
             iIntros (idx_p) "Hlen Hst Hidx".
             iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls buf_fnm "idx"%pstring "lit"%pstring) with "Hbufp Hbuf Hst Hidx Hlit";
               [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity |
                apply local_Rbind_ne; [discriminate | exact Hll_l] | lia | exact Hlook_b |].
             iIntros "Hbufp Hbuf Hst Hidx Hlit".
             iStep (wp_stmt_set_field_var_const inc_tu _ inc_cls len_fnm "idx"%pstring Badd) with "Hlen Hst Hidx";
               [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity |
                exact Hlen0_ib | exact int_bound_1 | exact Hlen1_ib | reflexivity |].
             iIntros "Hlen Hst Hidx".
             iApply wp_block_nil.
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hidx"].
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hi"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hnlit"].
             iApply Kdel_bool_elim; [exact Logic.I | iFrame "Hdup"].
             iApply Kseq_elim_normal.
             set (l_buf' := <[Z.to_nat len0 := lit]> l_buf).
             assert (Htk' : take (Z.to_nat (len0 + 1)) l_buf' = cl0 ++ [lit]).
             { unfold l_buf', cl0.
               replace (Z.to_nat (len0 + 1)) with (S (Z.to_nat len0)) by lia.
               rewrite (take_S_lookup_Z (<[Z.to_nat len0 := lit]> l_buf) (Z.to_nat len0) lit);
                 [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
             iApply ("Hnext" $! false (len0 + 1) l_buf' with "[%] Hst Htaut Hlen Hbufp Hbuf Hlit Hmv").
             rewrite length_insert Htk'.
             split; [lia|]. split; [exact Hblen|].
             split; [exact (Forall_insert_Z _ _ _ _ Hbib Hlit_ib)|].
             split; [exact Hnd1|].
             split.
             ++ apply Forall_app; split; [exact Hbval | constructor; [exact (conj Hvlit Huvar) | constructor]].
             ++ split; [intros H; discriminate|].
                intros _. split; [lia|]. intros V.
                rewrite !sat_clause_snoc_iff (Hc0_iff V). reflexivity.
          -- (* `!cd = false` -> `cd = true`, so `In lit cl0` (duplicate literal): *)
             iIntros (Hcd_true) "Hdup".
             destruct cd; simpl in Hcd_true; [|discriminate].
             pose proof (proj1 Hcd eq_refl) as Hin_lit.
             assert (Hlen_pos : 1 <= len0).
             { destruct (Z.eq_dec len0 0) as [Hz0 | Hnz0]; [|lia].
               unfold cl0 in Hin_lit; rewrite Hz0 /= in Hin_lit; contradiction. }
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hi"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hnlit"].
             iApply Kdel_bool_elim; [exact Logic.I | iFrame "Hdup"].
             iApply Kseq_elim_normal.
             iApply ("Hnext" $! false len0 l_buf with "[%] Hst Htaut Hlen Hbufp Hbuf Hlit Hmv").
             split; [exact Hlen0_bnd|]. split; [exact Hblen|]. split; [exact Hbib|].
             split; [exact Hbnd|]. split; [exact Hbval|]. split; [intros H; discriminate|].
             intros _. split; [exact Hlen_pos|]. intros V.
             rewrite sat_clause_snoc_iff (Hc0_iff V) -sat_clause_snoc_iff.
             exact (sat_clause_equiv_snoc_dup cl0 lit V Hin_lit).
        * (* `!ct = false` -> `ct = true`, so `In (-lit) cl0` (tautological clause!): *)
          iIntros (Hct_true) "[Htaut Hst]".
          destruct ct; simpl in Hct_true; [|discriminate].
          pose proof (proj1 Hct eq_refl) as Hin_neg.
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hi"].
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hnlit"].
          iApply Kdel_bool_elim; [exact Logic.I | iFrame "Hdup"].
          iApply Kseq_elim_normal.
          iApply ("Hnext" $! true len0 l_buf with "[%] Hst Htaut Hlen Hbufp Hbuf Hlit Hmv").
          split; [exact Hlen0_bnd|]. split; [exact Hblen|]. split; [exact Hbib|].
          split; [exact Hbnd|]. split; [exact Hbval|]. split; [|intros H; discriminate].
          intros _ V. rewrite sat_clause_snoc_iff.
          destruct (SatModel.eval_lit V lit) eqn:Hev; [right; reflexivity | left].
          apply (Hc0_iff V). unfold SatModel.sat_clause; apply Exists_exists.
          exists (-lit). split; [exact Hin_neg|].
          pose proof (SatModel.eval_lit_neg V lit Hlit_nz) as Hneg.
          unfold SatModel.lit_neg in Hneg; rewrite Hev /= in Hneg; exact Hneg.
    - (* `taut0 = true` (`!taut0 = false`): already tautological! *)
      iIntros (Hnt0) "[Htaut Hst]".
      destruct taut0; simpl in Hnt0; [|discriminate].
      pose proof (Hsem_t eq_refl) as Hc0_taut.
      iApply ("Hnext" $! true len0 l_buf with "[%] Hst Htaut Hlen Hbufp Hbuf Hlit Hmv").
      split; [exact Hlen0_bnd|]. split; [exact Hblen|]. split; [exact Hbib|].
      split; [exact Hbnd|]. split; [exact Hbval|]. split; [|intros H; discriminate].
      intros _ V. rewrite sat_clause_snoc_iff; left; exact (Hc0_taut V).
  Qed.

  (** 6.11 `IncrementalKernel::add_lit(int lit)`: *)
  Theorem wp_inc_add_lit (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    ((lit <> 0 /\ CdclModel.valid_lit_n N lit) \/
     (lit = 0 /\
      idt.(id_orig).(io_num_orig_clauses) < idt.(id_orig).(io_orig_clause_cap) /\
      idt.(id_orig).(io_num_orig_lits) + idt.(id_orig).(io_add_buf_len) <=
        idt.(id_orig).(io_orig_lits_cap))) ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (idt' : IncData),
       let F_Added' := if Z.eqb lit 0 then F_Added ++ [C_pending] else F_Added in
       let C_pending' := if Z.eqb lit 0 then [] else C_pending ++ [lit] in
       [| idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_ext) = idt.(id_kd).(kd_ext) /\
          (forall u, frozen_fn_of N idt'.(id_prot) u = frozen_fn_of N idt.(id_prot) u) |] -*
       inc_idleR this 1 F_Added' C_pending' CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_add_lit [this; lit_p] Q.
  Proof.
    intros N Hpre.
    unfold m_inc_add_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_orig _ _ _ _ Hinv) as Howf.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    fold N in HN, Howf, Hpwf, Hqwf.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hlit_bnd : -2147483647 <= lit <= 2147483647).
    { destruct Hpre as [[_ [_ Hb]] | [-> _]]; unfold MAX_KERNEL_VARS in *; lia. }
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (lit <> 0))
              (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
      [intros Kc; apply wp_cmp_local_const;
         [reflexivity | exact Hlit_ib | exact int_bound_0 | reflexivity] |].
    iSplit.
    - (* `lit != 0`: append `lit` to `add_buf` *)
      iIntros (Hnz_b) "Hlit". apply bool_decide_eq_true in Hnz_b.
      destruct Hpre as [[_ Hvlit] | [Hbad _]]; [|congruence].
      pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvb.
      set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
      assert (Hv_ib : int_bound v) by (unfold v, SatModel.lit_var, int_bound, MAX_KERNEL_VARS in *; lia).
      unfold inc_rawR, incCtrlR, incOrigR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & (Hnoc & Hocc_c & Hnol & Holc & Habl & Habt & Hsoc & Hpoff & Hplen & Hplits & Hpab & Haoff & Halen & Halits & Haab) & Hprot & Hqry & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | reflexivity | reflexivity | exact Hlit_bnd |].
      iIntros (v_p) "Hk Hst Hkst Hlit Hv".
      iApply (wp_stmt_inc_mcall1_var_void _ fn_inc_ensure_var m_inc_ensure_var "v"%pstring _ _
                this v_p 1 1 v
                (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                 incProtR this 1 idt.(id_prot))
                (this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                 incProtR this 1 (prot_ensure_var N v idt.(id_prot)))
                with "[$Hmod $Hst $Hv $Hk $Hkst $Hmv $Hprot Hctrl_r Hnoc Hocc_c Hnol Holc Habl Habt Hsoc Hpoff Hplen Hplits Hpab Haoff Halen Halits Haab Hqry Hscr Hcore_r Hkd_r Hlit HQ]");
        [reflexivity | reflexivity | exact m_inc_ensure_var_in_tu | reflexivity | eexists; reflexivity | |].
      { intros p1 Qm. iIntros "(Hst & Hp1 & (Hv & Hk & Hkst & Hmv & Hprot) & HQm)".
        iApply (wp_inc_ensure_var_raw this idt.(id_ctrl).(ic_kp) p1 1 1 1 1 1 N v idt.(id_prot) Qm HN Hv_ib Hpwf
                  with "[$Hst $Hk $Hkst $Hmv $Hprot $Hp1 Hv HQm]").
        iIntros (rp) "Hst Hk Hkst Hmv Hprot Hp1 Hrp".
        iApply ("HQm" with "Hp1 [$Hv $Hst $Hk $Hkst $Hmv $Hprot] Hrp"). }
      iIntros "Hv (Hst & Hk & Hkst & Hmv & Hprot)".      destruct (prot_ensure_var_props N v idt.(id_prot) ltac:(lia) Hpwf)
        as [Hpwf1 [Hmono [Huv_v [Hfr_eq [_ [Hief1 [Hec1 Hle1]]]]]]].

      set (ip1 := prot_ensure_var N v idt.(id_prot)) in *.
      pose proof (IncOrigWF_uvar_mono N _ _ _ Hmono Howf) as Howf1.
      pose proof (IncQueryWF_uvar_mono N _ _ _ Hmono Hqwf) as Hqwf1.
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
        [intros Kc; apply wp_cmp_locals;
           [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
            solve_cmp] |].
      iSplit; [|iIntros "%Hbad"; discriminate].
      iIntros (_) "[Hv Hmv_l]".
      iApply (wp_stream_buf_append_lit _ "add_buf_taut"%pstring "add_buf_len"%pstring "add_buf"%pstring [] _
                this idt.(id_orig).(p_add_buf) lit_p mv_p 1 1 ql 1
                N lit idt.(id_orig).(io_add_buf_len) idt.(id_orig).(io_add_buf_taut)
                idt.(id_orig).(l_add_buf) (uvar_fn_of N ip1) C_pending
                with "[$Hst $Habt $Habl $Hpab $Haab $Hlit $Hmv_l Hk Hctrl_r Hnoc Hocc_c Hnol Holc Hsoc Hpoff Hplen Hplits Haoff Halen Halits Hprot Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hv HQ]");
        [reflexivity | reflexivity | reflexivity | exact HN | exact Hvlit | exact (proj1 (Huv_v Hvb)) |
         exact (iowf_abuf_bnd _ _ _ Howf1) | exact (iowf_len_abuf _ _ _ Howf1) |
         exact (iowf_ib_abuf _ _ _ Howf1) | exact (iowf_abuf_nodup _ _ _ Howf1) |
         exact (iowf_abuf_valid _ _ _ Howf1) | exact (iii_abuf_sem _ _ _ _ Hinv) |].
      iIntros (taut' len' l_buf') "[%Hlen' [%Hblen' [%Hbib' [%Hbnd' [%Hbval' [%Hsem_t' %Hsem_f']]]]]] Hst Habt Habl Hpab Haab Hlit Hmv_l".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
      iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
      iApply Kseq_elim_normal. iApply wp_block_nil.
      set (io' :=
        {| io_num_orig_clauses    := idt.(id_orig).(io_num_orig_clauses);
           io_orig_clause_cap     := idt.(id_orig).(io_orig_clause_cap);
           io_num_orig_lits       := idt.(id_orig).(io_num_orig_lits);
           io_orig_lits_cap       := idt.(id_orig).(io_orig_lits_cap);
           io_add_buf_len         := len';
           io_add_buf_taut        := taut';
           io_synced_orig_clauses := idt.(id_orig).(io_synced_orig_clauses);
           p_orig_off  := idt.(id_orig).(p_orig_off);  l_orig_off  := idt.(id_orig).(l_orig_off);
           p_orig_len  := idt.(id_orig).(p_orig_len);  l_orig_len  := idt.(id_orig).(l_orig_len);
           p_orig_lits := idt.(id_orig).(p_orig_lits); l_orig_lits := idt.(id_orig).(l_orig_lits);
           p_add_buf   := idt.(id_orig).(p_add_buf);   l_add_buf   := l_buf' |}).
      set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := io'; id_prot := ip1;
                      id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
      assert (Howf' : IncOrigWF N (uvar_fn_of N ip1) io').
      { destruct Howf1. constructor; simpl; assumption. }
      assert (Hinv' : IncIdleInv F_Added (C_pending ++ [lit]) CB_pending idt').
      { destruct Hinv. constructor; simpl in *; try assumption.
        - split; [exact Hsem_t' | intros Hf; exact (proj2 (Hsem_f' Hf))].
        - rewrite Hief1 Hec1 Hle1. exact iii_restore_sem0. }
      destruct (Z.eqb_spec lit 0); [lia|].
      iApply (Kmeth_void_normal Q
                (inc_idleR this 1 F_Added (C_pending ++ [lit]) CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                with "[Hst Hk Hctrl_r Hnoc Hocc_c Hnol Holc Habl Habt Hsoc Hpoff Hplen Hplits Hpab Haoff Halen Halits Haab Hprot Hqry Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
      { iFrame "Hlit". iSplitR "HQ".
        - unfold inc_idleR, inc_rawR, incCtrlR, incOrigR, kernel_rawR, coreR; simpl; iFrame.
          iPureIntro; exact Hinv'.
        - iIntros (rp) "[Hidle Hlit] Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp").
          repeat split; exact Hfr_eq. }
    - (* `lit == 0`: finalize `C_pending` into `F_Added ++ [C_pending]` *)
      iIntros (Hz_b) "Hlit". apply bool_decide_eq_false in Hz_b.
      assert (lit = 0) by lia; subst lit.
      destruct Hpre as [[Hbad _] | [_ [Hcap_c Hcap_l]]]; [congruence|].
      unfold inc_rawR, incCtrlR, incOrigR, kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & (Hnoc & Hocc_c & Hnol & Holc & Habl & Habt & Hsoc & Hpoff & Hplen & Hplits & Hpab & Haoff & Halen & Halits & Haab) & Hprot & Hqry & Hscr & (Hkst & (Hmv & Hku & Hlvl & Hcore_r) & Hkd_r))".
      pose proof (iii_abuf_sem _ _ _ _ Hinv) as [Hab_t Hab_f].
      pose proof (iii_added_sem _ _ _ _ Hinv) as [Hadd_u Hadd_eq].
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (negb idt.(id_orig).(io_add_buf_taut))
                (this ,, _field (Field inc_cls (field_name.Id "add_buf_taut"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_orig).(io_add_buf_taut)) **
                 this |-> structR inc_cls 1$m)) with "Habt Hst";
        [intros Kc; apply (wp_cmp_not_field_bool _ "add_buf_taut"%pstring this 1 1 idt.(id_orig).(io_add_buf_taut)); reflexivity |].
      iSplit.
      + (* `!add_buf_taut = true` -> `io_add_buf_taut = false` *)
        iIntros (Hntaut) "[Habt Hst]".
        destruct (idt.(id_orig).(io_add_buf_taut)) eqn:Htaut_eq; simpl in Hntaut; [discriminate|].
        pose proof (Hab_f eq_refl) as Hcp_iff.
        pose proof (iowf_abuf_bnd _ _ _ Howf) as Habl_bnd.
        set (len := idt.(id_orig).(io_add_buf_len)) in *.
        assert (Hlen_ib : int_bound len) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
        iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (len = 0))
                  (this ,, _field (Field inc_cls (field_name.Id "add_buf_len"%pstring)) |-> primR Tint 1$m (Vint len) **
                   this |-> structR inc_cls 1$m)) with "Habl Hst";
          [intros Kc; apply (wp_cmp_field_const inc_tu _ Beq inc_cls "add_buf_len"%pstring this 1 1 len 0);
             [reflexivity | exact Hlen_ib | exact int_bound_0 | reflexivity] |].
        iSplit.
        * (* `add_buf_len == 0`: empty clause added -> permanent UNSAT! *)
          iIntros (Hlen0_b) "[Habl Hst]". apply bool_decide_eq_true in Hlen0_b.
          pose proof (kinv_core _ _ (iii_kernel _ _ _ _ Hinv)) as Hcwf_e.
          pose proof (cwf_lvl_bnd _ _ Hcwf_e) as Hlvl_e_bnd.
          assert (Hlvl_e_ib : int_bound idt.(id_kd).(kd_core).(kc_level))
            by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
          iStep wp_decl_k_field_int with "Hk Hst Hkst Hlvl"; [reflexivity|].
          iIntros (clvl_p) "Hk Hst Hkst Hlvl Hclvl".
          iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
            with "[Hmv Hku Hlvl Hcore_r]" as "Hcore_e"; [unfold coreR; iFrame|].
          pose proof (icwf_al_bnd _ _ (iii_ctrl _ _ _ _ Hinv)) as Hal_e_bnd; fold N in Hal_e_bnd.
          lazymatch goal with
          | |- _ (wp_block inc_tu ?ρ0 (_ :: ?ss0) ?K0) =>
            set (ρ_bt_e := ρ0); set (ss_bt_e := ss0); set (K_bt_e := K0)
          end.
          iAssert (Forall (c1 : CoreData) (al1 : Z),
                     [| CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c1 /\
                        c1.(kc_max_var) = N /\
                        0 <= al1 <= N /\
                        (forall v : Z, elim_of_core c1 v = elim_of_core idt.(id_kd).(kd_core) v) |] -*
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) -*
                     this |-> structR inc_cls 1$m -*
                     this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al1) -*
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                     coreR idt.(id_ctrl).(ic_kp) 1 c1 -*
                     clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) -*
                     wp_block inc_tu ρ_bt_e ss_bt_e K_bt_e)
            with "[- Hk Hst Hal Hkst Hcore_e Hclvl]" as "Hafter_bt_e"; last first.
          { iStep (wp_block_if_then_r inc_tu ρ_bt_e _ _ ss_bt_e K_bt_e (bool_decide (idt.(id_kd).(kd_core).(kc_level) > 0))
                    (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)))) with "Hclvl";
              [intros Kc; apply wp_cmp_local_const;
                 [reflexivity | exact Hlvl_e_ib | exact int_bound_0 | solve_cmp] |].
            iSplit.
            - iIntros (_) "Hclvl".
              iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore_e"; [reflexivity | exact Hcwf_e |].
              iIntros (c1 (Hcwf1 & Hmv1 & _ & _ & _ & Hel1 & _)) "Hk Hst Hkst Hcore1".
              iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring) with "Hal Hst";
                [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              assert (Hal0_bnd : 0 <= 0 <= N) by lia.
              iApply ("Hafter_bt_e" $! c1 0 (conj Hcwf1 (conj Hmv1 (conj Hal0_bnd Hel1)))
                        with "Hk Hst Hal Hkst Hcore1 Hclvl").
            - iIntros (_) "Hclvl".
              iApply ("Hafter_bt_e" $! idt.(id_kd).(kd_core) idt.(id_ctrl).(ic_assump_level)
                        (conj Hcwf_e (conj eq_refl (conj Hal_e_bnd (fun _ => eq_refl))))
                        with "Hk Hst Hal Hkst Hcore_e Hclvl"). }
          unfold ρ_bt_e, ss_bt_e, K_bt_e; clear ρ_bt_e ss_bt_e K_bt_e.
          iIntros (c1 al1 (Hcwf1 & Hmv1 & Hal1_bnd & Hel1)) "Hk Hst Hal Hkst Hcore1 Hclvl".
          iEval (unfold coreR) in "Hcore1".
          iDestruct "Hcore1" as "(Hmv & Hku & Hlvl & Hcore_r)".
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
          iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hku";
            [reflexivity|]; iIntros "Hk Hst Hkst Hku".
          iApply wp_block_nil.
          iApply Kdel_int_elim; [exact Logic.I | iFrame "Hclvl"].
          iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_set_field_const inc_tu _ inc_cls "add_buf_len"%pstring) with "Habl Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Habl Hst".
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "add_buf_taut"%pstring) with "Habt Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Habt Hst".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          set (ic' := {| ic_kp := idt.(id_ctrl).(ic_kp); ic_var_cap := idt.(id_ctrl).(ic_var_cap);
                         ic_perm_unsat := true; ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
                         ic_assump_level := al1 |}).
          set (io' :=
            {| io_num_orig_clauses    := idt.(id_orig).(io_num_orig_clauses);
               io_orig_clause_cap     := idt.(id_orig).(io_orig_clause_cap);
               io_num_orig_lits       := idt.(id_orig).(io_num_orig_lits);
               io_orig_lits_cap       := idt.(id_orig).(io_orig_lits_cap);
               io_add_buf_len         := 0;
               io_add_buf_taut        := false;
               io_synced_orig_clauses := idt.(id_orig).(io_synced_orig_clauses);
               p_orig_off  := idt.(id_orig).(p_orig_off);  l_orig_off  := idt.(id_orig).(l_orig_off);
               p_orig_len  := idt.(id_orig).(p_orig_len);  l_orig_len  := idt.(id_orig).(l_orig_len);
               p_orig_lits := idt.(id_orig).(p_orig_lits); l_orig_lits := idt.(id_orig).(l_orig_lits);
               p_add_buf   := idt.(id_orig).(p_add_buf);   l_add_buf   := idt.(id_orig).(l_add_buf) |}).
          set (kd_u :=
            {| kd_core  := core_set_unsat c1;
               kd_heur  := idt.(id_kd).(kd_heur);
               kd_db    := idt.(id_kd).(kd_db);
               kd_watch := idt.(id_kd).(kd_watch);
               kd_occ   := idt.(id_kd).(kd_occ);
               kd_ext   := idt.(id_kd).(kd_ext) |}).
          set (idt' := {| id_ctrl := ic'; id_orig := io'; id_prot := idt.(id_prot);
                          id_query := idt.(id_query); id_scratch := idt.(id_scratch);
                          id_kd := kd_u |}).
          assert (Howf' : IncOrigWF N (uvar_fn_of N idt.(id_prot)) io').
          { destruct Howf. constructor; simpl; try assumption; try lia;
              unfold add_buf_clause; simpl; constructor. }
          assert (Huns_new : SatModel.unsatisfiable (F_Added ++ [C_pending])).
          { intros [V HV]. unfold SatModel.sat_cnf in HV; rewrite Forall_app in HV.
            destruct HV as [_ HVc]. inversion HVc as [| ? ? Hsat_cp _]; subst.
            apply Hcp_iff in Hsat_cp. unfold add_buf_clause in Hsat_cp; fold len in Hsat_cp.
            rewrite Hlen0_b /= in Hsat_cp. inversion Hsat_cp. }
          assert (Hkinv_u : KernelInv [[]] kd_u).
          { pose proof (iii_kernel _ _ _ _ Hinv) as Hkinv0.
            pose proof (kinv_db _ _ Hkinv0) as Hdb0.
            assert (Hdb1 : DbWF c1.(kc_max_var) (elim_of_core (core_set_unsat c1)) idt.(id_kd).(kd_db)).
            { rewrite Hmv1; fold N in Hdb0; pose proof (dbwf_active _ _ _ Hdb0) as Hact_db0.
              destruct Hdb0; constructor; try assumption.
              intros j Hj Hgj; destruct (Hact_db0 j Hj Hgj) as [Ha1 [Ha2 [Ha3 Ha4]]].
              refine (conj Ha1 (conj Ha2 (conj Ha3 _))).
              eapply List.Forall_impl; [|exact Ha4]; intros x [Hx1 Hx2]; split; [exact Hx1|].
              change (elim_of_core (core_set_unsat c1) (SatModel.lit_var x)) with (elim_of_core c1 (SatModel.lit_var x)).
              rewrite (Hel1 _); exact Hx2. }
            constructor; simpl;
              [destruct Hcwf1; constructor; simpl; assumption |
               rewrite Hmv1; exact (kinv_heur _ _ Hkinv0) |
               exact Hdb1 |
               rewrite Hmv1; exact (kinv_watch _ _ Hkinv0) |
               rewrite Hmv1; exact (kinv_occ _ _ Hkinv0) |
               rewrite Hmv1; exact (kinv_ext _ _ Hkinv0) |
               constructor; simpl; [intros _; exact unsat_singleton_nil | intros Hbad; discriminate]]. }
          assert (Hinv' : IncIdleInv (F_Added ++ [C_pending]) [] CB_pending idt').
          { constructor; simpl; rewrite ?Hmv1.
            - exact Hkinv_u.
            - intros _; reflexivity.
            - intros Hbad; discriminate.
            - destruct (iii_ctrl _ _ _ _ Hinv); constructor; simpl; try assumption; exact Hal1_bnd.
            - exact Howf'.
            - exact Hpwf.
            - exact Hqwf.
            - exact (iii_scratch _ _ _ _ Hinv).
            - split; [intros _; exact Huns_new | intros Hbad; discriminate].
            - split; [intros Hbad; discriminate | intros _ V; unfold add_buf_clause; simpl; reflexivity].
            - exact (iii_cbld_sem _ _ _ _ Hinv).
            - intros Hbad; discriminate. }
          iApply (Kmeth_void_normal Q
                    (inc_idleR this 1 (F_Added ++ [C_pending]) [] CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint 0))
                    with "[Hst Hk Hvc Hpu Hac Hal Hnoc Hocc_c Hnol Holc Habl Habt Hsoc Hpoff Hplen Hplits Hpab Haoff Halen Halits Haab Hprot Hqry Hscr Hkst Hmv Hku Hlvl Hcore_r Hkd_r Hlit HQ]").
          { iFrame "Hlit". iSplitR "HQ".
            - unfold inc_idleR, inc_rawR, incCtrlR, incOrigR, kernel_rawR, coreR; simpl; iFrame.
              iPureIntro; exact Hinv'.
            - iIntros (rp) "[Hidle Hlit] Hrp".
              iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); simpl; repeat split; try exact Hmv1; reflexivity. }
        * (* `1 <= add_buf_len <= N`: append non-empty clause to `orig_lits` *)
          iIntros (Hlen_nz_b) "[Habl Hst]". apply bool_decide_eq_false in Hlen_nz_b.
          assert (Hlen_pos : 1 <= len <= N) by lia.
          pose proof (iowf_cl_bnd _ _ _ Howf) as Hcl_bnd.
          pose proof (iowf_ccap_bnd _ _ _ Howf) as Hccap_bnd.
          pose proof (iowf_lits_bnd _ _ _ Howf) as Hlits_bnd.
          pose proof (iowf_lcap_bnd _ _ _ Howf) as Hlcap_bnd.
          pose proof (iowf_len_off _ _ _ Howf) as Hloff.
          pose proof (iowf_len_len _ _ _ Howf) as Hllen.
          pose proof (iowf_len_lits _ _ _ Howf) as Hllits.
          pose proof (iowf_len_abuf _ _ _ Howf) as Hlabuf.
          pose proof (iowf_ib_abuf _ _ _ Howf) as Hib_abuf.
          pose proof (iowf_abuf_valid _ _ _ Howf) as Hab_val.
          set (cid := idt.(id_orig).(io_num_orig_clauses)) in *.
          set (ccap := idt.(id_orig).(io_orig_clause_cap)) in *.
          set (off := idt.(id_orig).(io_num_orig_lits)) in *.
          set (lcap := idt.(id_orig).(io_orig_lits_cap)) in *.
          assert (Hremc_ib : int_bound (ccap - cid)) by (unfold int_bound, ccap, cid, MAX_ARENA_CAP in *; lia).
          assert (Hreml_ib : int_bound (lcap - off)) by (unfold int_bound, lcap, off, MAX_ARENA_CAP in *; lia).
          iStep (wp_decl_int_op_fields inc_tu _ "rem_c"%pstring inc_cls "orig_clause_cap"%pstring "num_orig_clauses"%pstring Bsub)
            with "Hocc_c Hst Hnoc";
            [reflexivity | unfold int_bound, ccap, cid, MAX_ARENA_CAP in *; lia |
             unfold int_bound, ccap, cid, MAX_ARENA_CAP in *; lia |
             exact Hremc_ib | reflexivity |].
          iIntros (remc_p) "Hocc_c Hst Hnoc Hremc".
          iStep (wp_decl_int_op_fields inc_tu _ "rem_l"%pstring inc_cls "orig_lits_cap"%pstring "num_orig_lits"%pstring Bsub)
            with "Holc Hst Hnol";
            [reflexivity | unfold int_bound, lcap, off, MAX_ARENA_CAP in *; lia |
             unfold int_bound, lcap, off, MAX_ARENA_CAP in *; lia |
             exact Hreml_ib | reflexivity |].
          iIntros (reml_p) "Holc Hst Hnol Hreml".
          iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                    (remc_p |-> primR Tint 1$m (Vint (ccap - cid)))) with "Hremc";
            [intros Kc; apply wp_cmp_local_const;
               [reflexivity | unfold int_bound, ccap, cid, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                solve_cmp] |].
          iSplit; [|iIntros "%Hbad"; discriminate].
          iIntros (_) "Hremc".
          iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                    (this ,, _field (Field inc_cls (field_name.Id "add_buf_len"%pstring)) |-> primR Tint 1$m (Vint len) **
                     this |-> structR inc_cls 1$m **
                     reml_p |-> primR Tint 1$m (Vint (lcap - off)))) with "Habl Hst Hreml";
            [intros Kc; apply (wp_cmp_field_local inc_tu _ Ble inc_cls "add_buf_len"%pstring "rem_l"%pstring this reml_p 1 1 1 len (lcap - off) true);
               [reflexivity | reflexivity | exact Hlen_ib |
                unfold int_bound, lcap, off, MAX_ARENA_CAP in *; lia |
                solve_cmp] |].
          iSplit; [|iIntros "%Hbad"; discriminate].
          iIntros (_) "(Habl & Hst & Hreml)".
          destruct (lookup_lt_is_Some_2 idt.(id_orig).(l_orig_off) (Z.to_nat cid) ltac:(lia)) as [old_off Hlk_off].
          destruct (lookup_lt_is_Some_2 idt.(id_orig).(l_orig_len) (Z.to_nat cid) ltac:(lia)) as [old_len Hlk_len].
          iStep (wp_decl_int_field inc_tu _ "cid"%pstring inc_cls "num_orig_clauses"%pstring) with "Hnoc Hst"; [reflexivity|].
          iIntros (cid_p) "Hnoc Hst Hcid".
          iStep (wp_decl_int_field inc_tu _ "off"%pstring inc_cls "num_orig_lits"%pstring) with "Hnol Hst"; [reflexivity|].
          iIntros (off_p) "Hnol Hst Hoff".
          iApply (wp_decl_int_const inc_tu _ "one"%pstring _ _ 1); [exact int_bound_1|]; iIntros (one_p) "Hone".
          iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "orig_off"%pstring "cid"%pstring "off"%pstring) with "Hpoff Haoff Hst Hcid Hoff";
            [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_off |].
          iIntros "Hpoff Haoff Hst Hcid Hoff".
          iStep (wp_stmt_set_arr_var_field _ "orig_len"%pstring "cid"%pstring "add_buf_len"%pstring) with "Hplen Halen Hst Hcid Habl";
            [reflexivity | reflexivity | lia | exact Hlk_len |].
          iIntros "Hplen Halen Hst Hcid Habl".
          iApply (wp_decl_int_const inc_tu _ "j"%pstring _ _ 0); [exact int_bound_0|]; iIntros (j_p) "Hj".
          unfold incProtR.
          iDestruct "Hprot" as "(Hnp & Hief & Hecap & Hpu_p & Hpf & Hpp & Hpt & Hpe & Hau & Haf & Hap & Hat & Hae)".
          set (ρ_cp := Rbind "j"%pstring j_p (Rbind "one"%pstring one_p (Rbind "off"%pstring off_p (Rbind "cid"%pstring cid_p
                         (Rbind "rem_l"%pstring reml_p (Rbind "rem_c"%pstring remc_p
                           (Rbind "lit"%pstring lit_p (Remp (Some this) None Tvoid)))))))).
          set (Inv_cp := fun (fuel : nat) =>
            (Exists (j : Z) (cur_olits cur_tnt : list Z),
               [| 0 <= j <= len /\
                  fuel = Z.to_nat (len - j) /\
                  Z.of_nat (length cur_olits) = lcap /\
                  List.Forall int_bound cur_olits /\
                  take (Z.to_nat off) cur_olits = take (Z.to_nat off) idt.(id_orig).(l_orig_lits) /\
                  z_slice cur_olits off j = take (Z.to_nat j) idt.(id_orig).(l_add_buf) /\
                  Z.of_nat (length cur_tnt) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) cur_tnt |] **
               denoteModule inc_tu **
               j_p   |-> primR Tint 1$m (Vint j) **
               off_p |-> primR Tint 1$m (Vint off) **
               one_p |-> primR Tint 1$m (Vint 1) **
               this |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "add_buf_len"%pstring)) |-> primR Tint 1$m (Vint len) **
               this ,, _field (Field inc_cls (field_name.Id "add_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr idt.(id_orig).(p_add_buf)) **
               this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr idt.(id_orig).(p_orig_lits)) **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_prot).(p_tainted)) **
               int_arrR 1 idt.(id_orig).(p_add_buf)   idt.(id_orig).(l_add_buf) **
               int_arrR 1 idt.(id_orig).(p_orig_lits) cur_olits **
               int_arrR 1 idt.(id_prot).(p_tainted)   cur_tnt)%I).
          set (Post_cp :=
            (Exists (cur_olits cur_tnt : list Z),
               [| Z.of_nat (length cur_olits) = lcap /\
                  List.Forall int_bound cur_olits /\
                  take (Z.to_nat off) cur_olits = take (Z.to_nat off) idt.(id_orig).(l_orig_lits) /\
                  z_slice cur_olits off len = add_buf_clause idt.(id_orig) /\
                  Z.of_nat (length cur_tnt) = N + 1 /\
                  List.Forall (fun x => x = 0 \/ x = 1) cur_tnt |] **
               j_p   |-> primR Tint 1$m (Vint len) **
               off_p |-> primR Tint 1$m (Vint off) **
               one_p |-> primR Tint 1$m (Vint 1) **
               this |-> structR inc_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
               this ,, _field (Field inc_cls (field_name.Id "add_buf_len"%pstring)) |-> primR Tint 1$m (Vint len) **
               this ,, _field (Field inc_cls (field_name.Id "add_buf"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr idt.(id_orig).(p_add_buf)) **
               this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr idt.(id_orig).(p_orig_lits)) **
               this ,, _field (Field inc_cls (field_name.Id "tainted_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_prot).(p_tainted)) **
               int_arrR 1 idt.(id_orig).(p_add_buf)   idt.(id_orig).(l_add_buf) **
               int_arrR 1 idt.(id_orig).(p_orig_lits) cur_olits **
               int_arrR 1 idt.(id_prot).(p_tainted)   cur_tnt)%I).
          iApply (wp_block_while_brk ρ_cp _ _ _ _ Inv_cp Post_cp (Z.to_nat len)).
          -- (* `fuel = 0`: `j = len` *)
             iIntros "(%j & %cur_olits & %cur_tnt & [%Hj_bnd [%Hfuel %Hprops]] & #Hmod_l & Hj & Hoff & Hone & Hst & Hk & Hkst & Habl & Hpab & Hplits & Hpt & Haab & Halits & Hat)".
             assert (j = len) by lia; subst j.
             iApply (wp_cmp_local_field inc_tu ρ_cp Blt "j"%pstring inc_cls "add_buf_len"%pstring j_p this 1 1 1 len len false
                       with "[$Hj $Habl $Hst Hoff Hone Hk Hkst Hpab Hplits Hpt Haab Halits Hat]");
               [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib |
                solve_cmp |].
             iIntros (ft Hft) "(Hj & Habl & Hst)".
             iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
             iExists cur_olits, cur_tnt. iFrame. iPureIntro; exact Hprops.
          -- (* `fuel = S n`: `0 <= j < len` *)
             intros n.
             iIntros "(%j & %cur_olits & %cur_tnt & [%Hj_bnd [%Hfuel [%Hcll [%Hcib [%Hctk [%Hcsl [%Hctl %Hctb]]]]]]] & #Hmod_l & Hj & Hoff & Hone & Hst & Hk & Hkst & Habl & Hpab & Hplits & Hpt & Haab & Halits & Hat)".
             assert (Hj_lt : j < len) by lia.
             assert (Hj_ib : int_bound j) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
             assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
             iApply (wp_cmp_local_field inc_tu ρ_cp Blt "j"%pstring inc_cls "add_buf_len"%pstring j_p this 1 1 1 j len true
                       with "[$Hj $Habl $Hst Hoff Hone Hk Hkst Hpab Hplits Hpt Haab Halits Hat]");
               [reflexivity | reflexivity | exact Hj_ib | exact Hlen_ib |
                solve_cmp |].
             iIntros (ft Hft) "(Hj & Habl & Hst)".
             iExists true. iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
             destruct (lookup_lt_is_Some_2 idt.(id_orig).(l_add_buf) (Z.to_nat j) ltac:(lia)) as [clit Hlk_cl].
             assert (Hin_cl : In clit (add_buf_clause idt.(id_orig))).
             { unfold add_buf_clause. apply In_iff_lookup.
               exists (Z.to_nat j). rewrite lookup_take_lt; [exact Hlk_cl | lia]. }
             rewrite Forall_forall in Hab_val.
             destruct (Hab_val clit Hin_cl) as [Hv_cl _].
             pose proof (CdclModel.valid_lit_n_var _ _ Hv_cl) as Hcv_bnd.
             set (cv := Z.abs clit).
             assert (Hcl_ib : int_bound clit) by (destruct Hv_cl; unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
             assert (Hcl_2b : -2147483647 <= clit <= 2147483647) by (destruct Hv_cl; unfold N, MAX_KERNEL_VARS in *; lia).
             assert (Hdst_ib : int_bound (off + j)) by (unfold int_bound, off, lcap, MAX_ARENA_CAP in *; lia).
             destruct (lookup_lt_is_Some_2 cur_olits (Z.to_nat (off + j)) ltac:(lia)) as [old_ol Hlk_ol].
             destruct (lookup_lt_is_Some_2 cur_tnt (Z.to_nat cv) ltac:(unfold cv, SatModel.lit_var in *; lia)) as [old_t Hlk_t].
             iStep (wp_decl_int_arr_inc inc_tu ρ_cp "clit"%pstring inc_cls "add_buf"%pstring "j"%pstring false) with "Hpab Haab Hj Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_cl |].
             iIntros (clit_p) "Hpab Haab Hj Hst Hclit".
             iStep (wp_decl_int_op_vars inc_tu _ "dst"%pstring "off"%pstring "j"%pstring Badd) with "Hoff Hj";
               [discriminate | discriminate | reflexivity | reflexivity |
                unfold int_bound, off, lcap, MAX_ARENA_CAP in *; lia | exact Hj_ib | exact Hdst_ib | reflexivity |].
             iIntros (dst_p) "Hoff Hj Hdst".
             iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "orig_lits"%pstring "dst"%pstring "clit"%pstring) with "Hplits Halits Hst Hdst Hclit";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ol |].
             iIntros "Hplits Halits Hst Hdst Hclit".
             iStep wp_decl_k_abs_lit with "Hmod_l Hk Hst Hkst Hclit";
               [discriminate | reflexivity | reflexivity | exact Hcl_2b |].
             iIntros (cv_p) "Hk Hst Hkst Hclit Hcv".
             iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "tainted_buf"%pstring "cv"%pstring "one"%pstring) with "Hpt Hat Hst Hcv Hone";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity |
                unfold cv, SatModel.lit_var in *; lia | exact Hlk_t |].
             iIntros "Hpt Hat Hst Hcv Hone".
             iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
             iIntros "Hj".
             iApply wp_block_nil.
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hcv"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hdst"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hclit"].
             iApply Kloop_brk_normal. iNext.
             iExists (j + 1), (<[Z.to_nat (off + j) := clit]> cur_olits), (<[Z.to_nat cv := 1]> cur_tnt).
             iFrame "∗ #". iPureIntro.
             rewrite !length_insert.
             split; [lia|]. split; [lia|]. split; [exact Hcll|].
             split; [exact (Forall_insert_Z _ _ _ _ Hcib Hcl_ib)|].
             split; [rewrite take_insert_ge_Z; [exact Hctk | lia]|].
             split.
             ++ rewrite z_slice_insert_extend; [|lia..].
                rewrite Hcsl.
                replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
                symmetry; exact (take_S_lookup_Z _ _ _ Hlk_cl).
             ++ split; [exact Hctl | apply Forall_insert_Z; [exact Hctb | right; reflexivity]].
          -- (* Initialize `Inv_cp` and finalize after `Post_cp` *)
             iSplitL "Hj Hoff Hone Hst Hk Hkst Habl Hpab Hplits Hpt Haab Halits Hat".
             { iExists 0, idt.(id_orig).(l_orig_lits), idt.(id_prot).(l_tainted).
               iFrame "∗ #". iPureIntro.
               split; [lia|]. split; [lia|]. split; [exact Hllits|].
               split; [exact (iowf_ib_lits _ _ _ Howf)|].
               split; [reflexivity|]. split; [exact (z_slice_0 _ _)|].
               exact (conj (ipwf_len_tainted _ _ Hpwf) (ipwf_ib_tainted _ _ Hpwf)). }
             iIntros "(%cur_olits & %cur_tnt & [%Hcll [%Hcib [%Hctk [%Hcsl [%Hctl %Hctb]]]]] & Hj & Hoff & Hone & Hst & Hk & Hkst & Habl & Hpab & Hplits & Hpt & Haab & Halits & Hat)".
             assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, cid, ccap, MAX_ARENA_CAP in *; lia).
             assert (Hnlen_ib : int_bound (off + len)) by (unfold int_bound, off, lcap, MAX_ARENA_CAP in *; lia).
             iStep (wp_stmt_set_field_var_const inc_tu _ inc_cls "num_orig_clauses"%pstring "cid"%pstring Badd) with "Hnoc Hst Hcid";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |
                unfold int_bound, cid, ccap, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                exact Hcid1_ib | reflexivity |].
             iIntros "Hnoc Hst Hcid".
             iStep (wp_stmt_set_field_var_field _ "num_orig_lits"%pstring "off"%pstring "add_buf_len"%pstring Badd) with "Hnol Hst Hoff Habl";
               [reflexivity | reflexivity |
                unfold int_bound, off, lcap, MAX_ARENA_CAP in *; lia | exact Hlen_ib |
                exact Hnlen_ib | reflexivity |].
             iIntros "Hnol Hst Hoff Habl".
             iApply wp_block_nil.
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hj"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hone"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hoff"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hcid"].
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hreml"].
             iApply Kdel_int_elim; [exact Logic.I | iFrame "Hremc"].
             iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
             iStep (wp_stmt_set_field_const inc_tu _ inc_cls "add_buf_len"%pstring) with "Habl Hst";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Habl Hst".
             iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "add_buf_taut"%pstring) with "Habt Hst";
               [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Habt Hst".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             set (io' :=
               {| io_num_orig_clauses    := cid + 1;
                  io_orig_clause_cap     := ccap;
                  io_num_orig_lits       := off + len;
                  io_orig_lits_cap       := lcap;
                  io_add_buf_len         := 0;
                  io_add_buf_taut        := false;
                  io_synced_orig_clauses := idt.(id_orig).(io_synced_orig_clauses);
                  p_orig_off  := idt.(id_orig).(p_orig_off);  l_orig_off  := <[Z.to_nat cid := off]> idt.(id_orig).(l_orig_off);
                  p_orig_len  := idt.(id_orig).(p_orig_len);  l_orig_len  := <[Z.to_nat cid := len]> idt.(id_orig).(l_orig_len);
                  p_orig_lits := idt.(id_orig).(p_orig_lits); l_orig_lits := cur_olits;
                  p_add_buf   := idt.(id_orig).(p_add_buf);   l_add_buf   := idt.(id_orig).(l_add_buf) |}).
             set (ip' :=
               {| ip_num_protected  := idt.(id_prot).(ip_num_protected);
                  ip_irred_entailed := idt.(id_prot).(ip_irred_entailed);
                  ip_ext_ent_cap    := idt.(id_prot).(ip_ext_ent_cap);
                  p_uvar    := idt.(id_prot).(p_uvar);    l_uvar    := idt.(id_prot).(l_uvar);
                  p_frozen  := idt.(id_prot).(p_frozen);  l_frozen  := idt.(id_prot).(l_frozen);
                  p_prot    := idt.(id_prot).(p_prot);    l_prot    := idt.(id_prot).(l_prot);
                  p_tainted := idt.(id_prot).(p_tainted); l_tainted := cur_tnt;
                  p_ext_ent := idt.(id_prot).(p_ext_ent); l_ext_ent := idt.(id_prot).(l_ext_ent) |}).
             set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := io'; id_prot := ip';
                             id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
             assert (Hag_old : forall c0 : Z, 0 <= c0 < cid -> orig_clause_at io' c0 = orig_clause_at idt.(id_orig) c0).
             { intros c0 Hc0.
               destruct (iowf_clauses _ _ _ Howf c0 Hc0) as [Hc_off [Hc_len [Hc_end _]]].
               unfold orig_clause_at, io'; simpl.
               rewrite !z_nth_insert_ne; [|lia..].
               exact (z_slice_agree_prefix cur_olits idt.(id_orig).(l_orig_lits) off
                        (z_nth idt.(id_orig).(l_orig_off) c0 0) (z_nth idt.(id_orig).(l_orig_len) c0 0)
                        Hc_off ltac:(lia) Hc_end Hctk). }
             assert (Hcl_new : orig_clause_at io' cid = add_buf_clause idt.(id_orig)).
             { unfold orig_clause_at, io'; simpl.
               rewrite !z_nth_insert_eq; [exact Hcsl | lia..]. }
             assert (Hfsync_eq : F_synced_of io' = F_synced_of idt.(id_orig)).
             { pose proof (iowf_sync_bnd _ _ _ Howf) as Hsb.
               unfold F_synced_of; simpl.
               apply F_orig_up_to_ext; [lia | intros c0 Hc0; apply Hag_old; lia]. }
             assert (Hffin_eq : F_finalized_of io' = F_finalized_of idt.(id_orig) ++ [add_buf_clause idt.(id_orig)]).
             { unfold F_finalized_of; simpl.
               rewrite (F_orig_up_to_snoc idt.(id_orig) io' cid ltac:(lia) Hag_old) Hcl_new. reflexivity. }
             assert (Howf' : IncOrigWF N (uvar_fn_of N ip') io').
             { pose proof (iowf_sync_bnd _ _ _ Howf).
               constructor; simpl; try lia;
                 rewrite ?length_insert; try assumption.
               - apply Forall_insert_Z; [exact (iowf_ib_off _ _ _ Howf) | unfold int_bound, off, lcap, MAX_ARENA_CAP in *; lia].
               - apply Forall_insert_Z; [exact (iowf_ib_len _ _ _ Howf) | exact Hlen_ib].
               - intros c0 Hc0.
                 destruct (Z.eq_dec c0 cid) as [-> | Hne].
                 + rewrite !z_nth_insert_eq; [|lia..].
                   split; [lia|]. split; [exact Hlen_pos|]. split; [lia|].
                   change (orig_clause_at io' cid) with (z_slice cur_olits (z_nth (<[Z.to_nat cid := off]> (l_orig_off (id_orig idt))) cid 0) (z_nth (<[Z.to_nat cid := len]> (l_orig_len (id_orig idt))) cid 0)).
                   rewrite !z_nth_insert_eq; [|lia..].
                   rewrite Hcsl. exact (iowf_abuf_valid _ _ _ Howf).
                 + assert (Hc0_lt : 0 <= c0 < cid) by lia.
                   destruct (iowf_clauses _ _ _ Howf c0 Hc0_lt) as [H1 [H2 [H3 H4]]].
                   rewrite !z_nth_insert_ne; [|lia..].
                   split; [exact H1|]. split; [exact H2|]. split; [lia|].
                   rewrite (Hag_old c0 Hc0_lt). exact H4.
               - intros c0 Hc0.
                 destruct (Z.eq_dec c0 cid) as [-> | Hne].
                 + rewrite Hcl_new. exact (iowf_abuf_nodup _ _ _ Howf).
                 + assert (Hlt : 0 <= c0 < cid) by lia.
                   rewrite (Hag_old c0 Hlt). exact (iowf_orig_nodup _ _ _ Howf c0 Hlt).
               - unfold add_buf_clause; simpl; constructor.
               - unfold add_buf_clause; simpl; constructor. }
             assert (Hpwf' : IncProtWF N ip') by (destruct Hpwf; constructor; simpl; assumption).
             assert (Hinv' : IncIdleInv (F_Added ++ [C_pending]) [] CB_pending idt').
             { destruct Hinv; constructor; simpl in *; try assumption.
               - unfold F_kernel_idle in *; simpl. rewrite Hfsync_eq; exact iii_kernel0.
               - split.
                 + intros Hpu [V HV]. unfold SatModel.sat_cnf in HV; rewrite Forall_app in HV.
                   exact (Hadd_u Hpu (ex_intro _ V (proj1 HV))).
                 + intros Hnpu V. rewrite Hffin_eq.
                   unfold SatModel.sat_cnf; rewrite !Forall_app.
                   pose proof (Hadd_eq Hnpu V) as Heqv.
                   unfold SatModel.sat_cnf in Heqv.
                   split; intros [H1 H2]; inversion H2 as [| ? ? Hc _]; subst;
                     (split; [tauto | constructor; [apply Hcp_iff in Hc; exact Hc | constructor]]).
               - split; [intros Hbad; discriminate | intros _ V; unfold add_buf_clause; simpl; reflexivity].
               - rewrite Hfsync_eq. exact iii_restore_sem0. }
             iApply (Kmeth_void_normal Q
                       (inc_idleR this 1 (F_Added ++ [C_pending]) [] CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint 0))
                       with "[Hst Hk Hvc Hpu Hac Hal Hnoc Hocc_c Hnol Holc Habl Habt Hsoc Hpoff Hplen Hplits Hpab Haoff Halen Halits Haab Hnp Hief Hecap Hpu_p Hpf Hpp Hpt Hpe Hau Haf Hap Hat Hae Hqry Hscr Hkst Hmv Hku Hlvl Hcore_r Hkd_r Hlit HQ]").
             { iFrame "Hlit". iSplitR "HQ".
               - unfold inc_idleR, inc_rawR, incCtrlR, incOrigR, incProtR, kernel_rawR, coreR; simpl; iFrame.
                 iPureIntro; exact Hinv'.
               - iIntros (rp) "[Hidle Hlit] Hrp".
                 iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); repeat split. }
      + (* `!add_buf_taut = false` -> `io_add_buf_taut = true`: tautology dropped! *)
        iIntros (Htaut_b) "[Habt Hst]".
        destruct (idt.(id_orig).(io_add_buf_taut)) eqn:Htaut_eq; simpl in Htaut_b; [|discriminate].
        pose proof (Hab_t eq_refl) as Hcp_taut.
        iStep (wp_stmt_set_field_const inc_tu _ inc_cls "add_buf_len"%pstring) with "Habl Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Habl Hst".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "add_buf_taut"%pstring) with "Habt Hst";
          [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Habt Hst".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        set (io' :=
          {| io_num_orig_clauses    := idt.(id_orig).(io_num_orig_clauses);
             io_orig_clause_cap     := idt.(id_orig).(io_orig_clause_cap);
             io_num_orig_lits       := idt.(id_orig).(io_num_orig_lits);
             io_orig_lits_cap       := idt.(id_orig).(io_orig_lits_cap);
             io_add_buf_len         := 0;
             io_add_buf_taut        := false;
             io_synced_orig_clauses := idt.(id_orig).(io_synced_orig_clauses);
             p_orig_off  := idt.(id_orig).(p_orig_off);  l_orig_off  := idt.(id_orig).(l_orig_off);
             p_orig_len  := idt.(id_orig).(p_orig_len);  l_orig_len  := idt.(id_orig).(l_orig_len);
             p_orig_lits := idt.(id_orig).(p_orig_lits); l_orig_lits := idt.(id_orig).(l_orig_lits);
             p_add_buf   := idt.(id_orig).(p_add_buf);   l_add_buf   := idt.(id_orig).(l_add_buf) |}).
        set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := io'; id_prot := idt.(id_prot);
                        id_query := idt.(id_query); id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
        assert (Howf' : IncOrigWF N (uvar_fn_of N idt.(id_prot)) io').
        { destruct Howf; constructor; simpl; try assumption; try lia;
            unfold add_buf_clause; simpl; constructor. }
        assert (Hinv' : IncIdleInv (F_Added ++ [C_pending]) [] CB_pending idt').
        { destruct Hinv; constructor; simpl in *; try assumption.
          - split.
            + intros Hpu [V HV]. unfold SatModel.sat_cnf in HV; rewrite Forall_app in HV.
              exact (Hadd_u Hpu (ex_intro _ V (proj1 HV))).
            + intros Hnpu V. pose proof (Hadd_eq Hnpu V) as Heqv.
              unfold SatModel.sat_cnf in *; rewrite Forall_app.
              split; [intros [H1 _]; tauto | intros H1; split; [tauto | constructor; [exact (Hcp_taut V) | constructor]]].
          - split; [intros Hbad; discriminate | intros _ V; unfold add_buf_clause; simpl; reflexivity]. }
        iApply (Kmeth_void_normal Q
                  (inc_idleR this 1 (F_Added ++ [C_pending]) [] CB_pending idt' ** lit_p |-> primR Tint ql$m (Vint 0))
                  with "[Hst Hk Hvc Hpu Hac Hal Hnoc Hocc_c Hnol Holc Habl Habt Hsoc Hpoff Hplen Hplits Hpab Haoff Halen Halits Haab Hprot Hqry Hscr Hkst Hmv Hku Hlvl Hcore_r Hkd_r Hlit HQ]").
        { iFrame "Hlit". iSplitR "HQ".
          - unfold inc_idleR, inc_rawR, incCtrlR, incOrigR, kernel_rawR, coreR; simpl; iFrame.
            iPureIntro; exact Hinv'.
          - iIntros (rp) "[Hidle Hlit] Hrp".
            iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp"); repeat split. }
  Qed.

  (** 6.12 `IncrementalKernel::constrain_lit(int lit)`: *)
  Theorem wp_inc_constrain_lit (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    (lit = 0 \/ CdclModel.valid_lit_n N lit) ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (idt' : IncData),
       let CB_pending' := if Z.eqb lit 0 then [] else CB_pending ++ [lit] in
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd)      = idt.(id_kd) /\
          assump_list_of idt'.(id_query) = assump_list_of idt.(id_query) /\
          (forall u, frozen_fn_of N idt'.(id_prot) u = frozen_fn_of N idt.(id_prot) u) /\
          (forall l, failed_fn_of N idt'.(id_query) l = failed_fn_of N idt.(id_query) l) /\
          (lit <> 0 -> opt_constraint_of idt'.(id_query) = None) /\
          (lit = 0 ->
           match opt_constraint_of idt'.(id_query) with
           | None   => forall V, SatModel.sat_clause V CB_pending
           | Some c => (c = [] <-> CB_pending = []) /\
                       forall V, SatModel.sat_clause V c <-> SatModel.sat_clause V CB_pending
           end) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending' idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_constrain_lit [this; lit_p] Q.
  Proof.
    intros N Hpre.
    unfold m_inc_constrain_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hinv] & Hlit & HQ)".
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv))) as HN.
    pose proof (iii_orig _ _ _ _ Hinv) as Howf.
    pose proof (iii_prot _ _ _ _ Hinv) as Hpwf.
    pose proof (iii_query _ _ _ _ Hinv) as Hqwf.
    fold N in HN, Howf, Hpwf, Hqwf.
    assert (HN_ib : int_bound N) by (unfold N, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hlit_bnd : -2147483647 <= lit <= 2147483647).
    { destruct Hpre as [-> | [_ Hb]]; unfold MAX_KERNEL_VARS in *; lia. }
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR.
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Haa & Haf & Hacb & Hacbuf) & Hscr & (Hkst & (Hmv & Hcore_r) & Hkd_r))".
    set (iq1 := if idt.(id_query).(iq_has_constraint)
                then query_clear_constraint idt.(id_query) false
                else idt.(id_query)).
    assert (Hqwf_iq1 : IncQueryWF N (uvar_fn_of N idt.(id_prot)) iq1).
    { unfold iq1. destruct (idt.(id_query).(iq_has_constraint)); [|exact Hqwf].
      exact (query_clear_constraint_wf N _ _ false ltac:(lia) Hqwf). }
    assert (Hiq1_no_con : iq1.(iq_has_constraint) = false /\ iq1.(iq_unsat_constraint) = false /\ iq1.(iq_csz) = 0 \/
                          (idt.(id_query).(iq_has_constraint) = false /\ iq1 = idt.(id_query))).
    { unfold iq1. destruct (idt.(id_query).(iq_has_constraint)) eqn:Hhc;
        [left; repeat split | right; exact (conj eq_refl eq_refl)]. }
    assert (Hiq1_hc : iq1.(iq_has_constraint) = false).
    { unfold iq1. destruct (idt.(id_query).(iq_has_constraint)) eqn:Hhc; [reflexivity | exact Hhc]. }
    assert (Hiq1_opt : opt_constraint_of iq1 = None).
    { unfold opt_constraint_of. rewrite Hiq1_hc. reflexivity. }
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_query).(iq_has_constraint)
              (this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_query).(iq_has_constraint)) **
               this |-> structR inc_cls 1$m)) with "Hhc Hst";
      [intros Kc; apply (wp_op_field_bool_only inc_tu _ inc_cls "has_constraint"%pstring false); reflexivity |].
    set (ss_after_clr :=
      [Sif None None
         (Ebinop Bneq (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0 Tint) Tbool)
         (Sseq
           [Sdecl [Dvar "v"%pstring Tint (Some (Emember_call true
              (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              k_expr [Ecast Cl2r (Evar "lit"%pstring Tint)]))];
            Sexpr (Emember_call true
              (inl (fn_inc_ensure_var, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
              (Ethis (Tptr (Tnamed inc_cls))) [Ecast Cl2r (Evar "v"%pstring Tint)]);
            Sdecl [Dvar "mv"%pstring Tint (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "max_var"%pstring) false Tint)))];
            Sif None None
              (Ebinop Ble (Ecast Cl2r (Evar "v"%pstring Tint)) (Ecast Cl2r (Evar "mv"%pstring Tint)) Tbool)
              (Sseq
                [Sif None None
                   (Eunop Unot (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                  (field_name.Id "constrain_build_taut"%pstring) false Tbool)) Tbool)
                   (Sseq
                     [Sdecl [Dvar "dup"%pstring Tbool (Some (Ebool false))];
                      Sdecl [Dvar "neg_lit"%pstring Tint (Some (Eunop Uminus (Ecast Cl2r (Evar "lit"%pstring Tint)) Tint))];
                      Sdecl [Dvar "i"%pstring Tint (Some (Eint 0 Tint))];
                      Swhile None
                        (Ebinop Blt (Ecast Cl2r (Evar "i"%pstring Tint))
                           (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                          (field_name.Id "constrain_build_len"%pstring) false Tint)) Tbool)
                        (Sseq
                          [Sdecl [Dvar "prev"%pstring Tint (Some (Ecast Cl2r (Esubscript
                             (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                            (field_name.Id "constrain_build_buf"%pstring) false (Tptr Tint)))
                             (Ecast Cl2r (Evar "i"%pstring Tint)) Tint)))];
                           Sif None None
                             (Ebinop Beq (Ecast Cl2r (Evar "prev"%pstring Tint)) (Ecast Cl2r (Evar "neg_lit"%pstring Tint)) Tbool)
                             (Sseq [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                              (field_name.Id "constrain_build_taut"%pstring) false Tbool) (Ebool true) Tbool)])
                             (Sseq []);
                           Sif None None
                             (Ebinop Beq (Ecast Cl2r (Evar "prev"%pstring Tint)) (Ecast Cl2r (Evar "lit"%pstring Tint)) Tbool)
                             (Sseq [Sexpr (Eassign (Evar "dup"%pstring Tbool) (Ebool true) Tbool)])
                             (Sseq []);
                           Sexpr (Eassign (Evar "i"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "i"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]);
                      Sif None None
                        (Eunop Unot (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                       (field_name.Id "constrain_build_taut"%pstring) false Tbool)) Tbool)
                        (Sseq
                          [Sif None None
                             (Eunop Unot (Ecast Cl2r (Evar "dup"%pstring Tbool)) Tbool)
                             (Sseq
                               [Sif None None
                                  (Ebinop Ble
                                     (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                                    (field_name.Id "constrain_build_len"%pstring) false Tint))
                                     (Ecast Cl2r (Evar "mv"%pstring Tint)) Tbool)
                                  (Sseq
                                    [Sdecl [Dvar "idx"%pstring Tint (Some (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                                                 (field_name.Id "constrain_build_len"%pstring) false Tint)))];
                                     Sexpr (Eassign
                                       (Esubscript
                                         (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                                        (field_name.Id "constrain_build_buf"%pstring) false (Tptr Tint)))
                                         (Ecast Cl2r (Evar "idx"%pstring Tint)) Tint)
                                       (Ecast Cl2r (Evar "lit"%pstring Tint)) Tint);
                                     Sexpr (Eassign
                                       (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_len"%pstring) false Tint)
                                       (Ebinop Badd (Ecast Cl2r (Evar "idx"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])
                                  (Sseq [])])
                             (Sseq [])])
                        (Sseq [])])
                   (Sseq [])])
              (Sseq [])])
         (Sseq
           [Sif None None
              (Eunop Unot (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "constrain_build_taut"%pstring) false Tbool)) Tbool)
              (Sseq
                [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "has_constraint"%pstring) false Tbool) (Ebool true) Tbool);
                 Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_sz"%pstring) false Tint)
                          (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_len"%pstring) false Tint)) Tint);
                 Sif None None
                   (Ebinop Beq (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_len"%pstring) false Tint)) (Eint 0 Tint) Tbool)
                   (Sseq [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "unsat_constraint"%pstring) false Tbool) (Ebool true) Tbool)])
                   (Sseq
                     [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "unsat_constraint"%pstring) false Tbool) (Ebool false) Tbool);
                      Sdecl [Dvar "j"%pstring Tint (Some (Eint 0 Tint))];
                      Swhile None
                        (Ebinop Blt (Ecast Cl2r (Evar "j"%pstring Tint))
                           (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_len"%pstring) false Tint)) Tbool)
                        (Sseq
                          [Sdecl [Dvar "cl"%pstring Tint (Some (Ecast Cl2r (Esubscript
                             (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_buf"%pstring) false (Tptr Tint)))
                             (Ecast Cl2r (Evar "j"%pstring Tint)) Tint)))];
                           Sexpr (Eassign
                             (Esubscript
                               (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_buf"%pstring) false (Tptr Tint)))
                               (Ecast Cl2r (Evar "j"%pstring Tint)) Tint)
                             (Ecast Cl2r (Evar "cl"%pstring Tint)) Tint);
                           Sexpr (Eassign (Evar "j"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "j"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])])])
              (Sseq []);
            Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_len"%pstring) false Tint) (Eint 0 Tint) Tint);
            Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls))) (field_name.Id "constrain_build_taut"%pstring) false Tbool) (Ebool false) Tbool)])]).
    assert (Hjoin_con :
      denoteModule inc_tu **
      this |-> structR inc_cls 1$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
      (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level))) **
      incOrigR this 1 idt.(id_orig) **
      incProtR this 1 idt.(id_prot) **
      incQueryR this 1 iq1 **
      incScratchR this 1 idt.(id_scratch) **
      idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
      (idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_kd).(kd_core).(kc_unsat)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_trail_sz)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_propagated)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_eliminated_vars)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_vals)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_vlevel)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_vtrail)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_vreason)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_vphase)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_velim)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_trail)) **
       idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_core).(p_control)) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_vals) idt.(id_kd).(kd_core).(l_vals) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_vlevel) idt.(id_kd).(kd_core).(l_vlevel) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_vtrail) idt.(id_kd).(kd_core).(l_vtrail) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_vreason) idt.(id_kd).(kd_core).(l_vreason) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_vphase) idt.(id_kd).(kd_core).(l_vphase) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_velim) idt.(id_kd).(kd_core).(l_velim) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_trail) idt.(id_kd).(kd_core).(l_trail) **
       int_arrR 1 idt.(id_kd).(kd_core).(p_control) idt.(id_kd).(kd_core).(l_control)) **
      (heurR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_heur) **
       dbR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_db) **
       watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
       occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
       extR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_ext)) **
      lit_p |-> primR Tint ql$m (Vint lit) **
      (Forall (rp : ptr) (idt' : IncData),
         let CB_pending' := if Z.eqb lit 0 then [] else CB_pending ++ [lit] in
         [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
            idt'.(id_orig)    = idt.(id_orig) /\
            idt'.(id_scratch) = idt.(id_scratch) /\
            idt'.(id_kd)      = idt.(id_kd) /\
            assump_list_of idt'.(id_query) = assump_list_of idt.(id_query) /\
            (forall u, frozen_fn_of N idt'.(id_prot) u = frozen_fn_of N idt.(id_prot) u) /\
            (forall l, failed_fn_of N idt'.(id_query) l = failed_fn_of N idt.(id_query) l) /\
            (lit <> 0 -> opt_constraint_of idt'.(id_query) = None) /\
            (lit = 0 ->
             match opt_constraint_of idt'.(id_query) with
             | None   => forall V, SatModel.sat_clause V CB_pending
             | Some c => (c = [] <-> CB_pending = []) /\
                         forall V, SatModel.sat_clause V c <-> SatModel.sat_clause V CB_pending
             end) |] -*
         inc_idleR this 1 F_Added C_pending CB_pending' idt' -*
         lit_p |-> primR Tint ql$m (Vint lit) -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_block inc_tu (Rbind "lit"%pstring lit_p (Remp (Some this) None Tvoid)) ss_after_clr (Kmeth Q)).
    { iIntros "(#Hmod & Hst & Hk & Hctrl_r & Horig & Hprot & Hqry & Hscr & Hkst & Hmv & Hcore_r & Hkd_r & Hlit & HQ)".
      unfold incQueryR.
      iDestruct "Hqry" as "(Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Haa & Haf & Hacb & Hacbuf)".
      assert (Hiq1_alist : assump_list_of iq1 = assump_list_of idt.(id_query))
        by (unfold iq1; destruct (idt.(id_query).(iq_has_constraint)); reflexivity).
      assert (Hiq1_ff : forall l, failed_fn_of N iq1 l = failed_fn_of N idt.(id_query) l)
        by (intros l; unfold iq1; destruct (idt.(id_query).(iq_has_constraint)); reflexivity).
      assert (Hiq1_cbld : cbld_clause_of iq1 = cbld_clause_of idt.(id_query))
        by (unfold iq1; destruct (idt.(id_query).(iq_has_constraint)); reflexivity).
      assert (Hiq1_cbt : iq1.(iq_cbld_taut) = idt.(id_query).(iq_cbld_taut))
        by (unfold iq1; destruct (idt.(id_query).(iq_has_constraint)); reflexivity).
      assert (Hiq1_cbl : iq1.(iq_cbld_len) = idt.(id_query).(iq_cbld_len))
        by (unfold iq1; destruct (idt.(id_query).(iq_has_constraint)); reflexivity).
      unfold ss_after_clr.
      iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (lit <> 0))
                (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
        [intros Kc; apply wp_cmp_local_const;
           [reflexivity | exact Hlit_ib | exact int_bound_0 | reflexivity] |].
      iSplit.
      - (* `lit != 0`: append `lit` to `constrain_build_buf` *)
        iIntros (Hnz_b) "Hlit". apply bool_decide_eq_true in Hnz_b.
        destruct Hpre as [Hbad | Hvlit]; [congruence|].
        pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvb.
        set (v := Z.abs lit).
      assert (Hv_pos : 1 <= v) by (unfold v; lia).
        assert (Hv_ib : int_bound v) by (unfold v, SatModel.lit_var, int_bound, MAX_KERNEL_VARS in *; lia).
        iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
          [discriminate | reflexivity | reflexivity | exact Hlit_bnd |].
        iIntros (v_p) "Hk Hst Hkst Hlit Hv".
        iApply (wp_stmt_inc_mcall1_var_void _ fn_inc_ensure_var m_inc_ensure_var "v"%pstring _ _
                  this v_p 1 1 v
                  (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                   idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                   incProtR this 1 idt.(id_prot))
                  (this |-> structR inc_cls 1$m **
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                   idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint 1$m (Vint N) **
                   incProtR this 1 (prot_ensure_var N v idt.(id_prot)))
                  with "[$Hmod $Hst $Hv $Hk $Hkst $Hmv $Hprot Hctrl_r Horig Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hcore_r Hkd_r Hlit HQ]");
          [reflexivity | reflexivity | exact m_inc_ensure_var_in_tu | reflexivity | eexists; reflexivity | |].
        { intros p1 Qm. iIntros "(Hst & Hp1 & (Hv & Hk & Hkst & Hmv & Hprot) & HQm)".
          iApply (wp_inc_ensure_var_raw this idt.(id_ctrl).(ic_kp) p1 1 1 1 1 1 N v idt.(id_prot) Qm HN Hv_ib Hpwf
                    with "[$Hst $Hk $Hkst $Hmv $Hprot $Hp1 Hv HQm]").
          iIntros (rp) "Hst Hk Hkst Hmv Hprot Hp1 Hrp".
          iApply ("HQm" with "Hp1 [$Hv $Hst $Hk $Hkst $Hmv $Hprot] Hrp"). }
        iIntros "Hv (Hst & Hk & Hkst & Hmv & Hprot)".        destruct (prot_ensure_var_props N v idt.(id_prot) ltac:(lia) Hpwf)
          as [Hpwf1 [Hmono [Huv_v [Hfr_eq [_ [Hief1 [Hec1 Hle1]]]]]]].

        set (ip1 := prot_ensure_var N v idt.(id_prot)) in *.
        pose proof (IncOrigWF_uvar_mono N _ _ _ Hmono Howf) as Howf1.
        pose proof (IncQueryWF_uvar_mono N _ _ _ Hmono Hqwf_iq1) as Hqwf1.
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hmv"; [reflexivity|].
        iIntros (mv_p) "Hk Hst Hkst Hmv Hmv_l".
        iStep (wp_block_if_then_r inc_tu _ _ _ [] _ true
                  (v_p |-> primR Tint 1$m (Vint v) ** mv_p |-> primR Tint 1$m (Vint N))) with "Hv Hmv_l";
          [intros Kc; apply wp_cmp_locals;
             [reflexivity | reflexivity | exact Hv_ib | exact HN_ib |
              solve_cmp] |].
        iSplit; [|iIntros "%Hbad"; discriminate].
        iIntros (_) "[Hv Hmv_l]".
        destruct (iii_cbld_sem _ _ _ _ Hinv) as [Hcb_t Hcb_f].
        assert (Hcb1_sem :
          (iq1.(iq_cbld_taut) = true -> forall V, SatModel.sat_clause V CB_pending) /\
          (iq1.(iq_cbld_taut) = false -> forall V, SatModel.sat_clause V CB_pending <->
                                                   SatModel.sat_clause V (take (Z.to_nat iq1.(iq_cbld_len)) iq1.(l_cbld)))).
        { rewrite Hiq1_cbt. change (take (Z.to_nat iq1.(iq_cbld_len)) iq1.(l_cbld)) with (cbld_clause_of iq1).
          rewrite Hiq1_cbld. split; [exact Hcb_t | intros Hf; exact (proj2 (Hcb_f Hf))]. }
        iApply (wp_stream_buf_append_lit _ "constrain_build_taut"%pstring "constrain_build_len"%pstring "constrain_build_buf"%pstring [] _
                  this iq1.(p_cbld) lit_p mv_p 1 1 ql 1
                  N lit iq1.(iq_cbld_len) iq1.(iq_cbld_taut)
                  iq1.(l_cbld) (uvar_fn_of N ip1) CB_pending
                  with "[$Hst $Hcbt $Hcbl $Hpcb $Hacb $Hlit $Hmv_l Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcsz Hpa Hpf Hpc Haa Haf Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r Hv HQ]");
          [reflexivity | reflexivity | reflexivity | exact HN | exact Hvlit | exact (proj1 (Huv_v Hvb)) |
           exact (iqwf_cbld_bnd _ _ _ Hqwf1) | exact (iqwf_len_cbld _ _ _ Hqwf1) |
           exact (iqwf_ib_cbld _ _ _ Hqwf1) | exact (iqwf_cbld_nodup _ _ _ Hqwf1) |
           exact (iqwf_cbld_valid _ _ _ Hqwf1) | exact Hcb1_sem |].
        iIntros (taut' len' l_cbld') "[%Hlen' [%Hblen' [%Hbib' [%Hbnd' [%Hbval' [%Hsem_t' %Hsem_f']]]]]] Hst Hcbt Hcbl Hpcb Hacb Hlit Hmv_l".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hmv_l"].
        iApply Kdel_int_elim; [exact Logic.I | iFrame "Hv"].
        iApply Kseq_elim_normal. iApply wp_block_nil.
        set (iq' :=
          {| iq_num_assumptions  := iq1.(iq_num_assumptions);
             iq_assump_cap       := iq1.(iq_assump_cap);
             iq_has_constraint   := iq1.(iq_has_constraint);
             iq_unsat_constraint := iq1.(iq_unsat_constraint);
             iq_failed_con       := iq1.(iq_failed_con);
             iq_cbld_len         := len';
             iq_cbld_taut        := taut';
             iq_csz              := iq1.(iq_csz);
             p_assump := iq1.(p_assump); l_assump := iq1.(l_assump);
             p_failed := iq1.(p_failed); l_failed := iq1.(l_failed);
             p_cbld   := iq1.(p_cbld);   l_cbld   := l_cbld';
             p_cbuf   := iq1.(p_cbuf);   l_cbuf   := iq1.(l_cbuf) |}).
        set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := ip1;
                        id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
        assert (Hqwf' : IncQueryWF N (uvar_fn_of N ip1) iq').
        { destruct Hqwf1. constructor; simpl; assumption. }
        assert (Hinv' : IncIdleInv F_Added C_pending (CB_pending ++ [lit]) idt').
        { destruct Hinv. constructor; simpl in *; try assumption.
          - split; [exact Hsem_t'|].
            intros Hf. destruct (Hsem_f' Hf) as [Hpos Hiff].
            split; [split; [intros H; apply app_eq_nil in H as [_ H]; discriminate | lia] | exact Hiff].
          - rewrite Hief1 Hec1 Hle1. exact iii_restore_sem0. }
        destruct (Z.eqb_spec lit 0); [lia|].
        iApply (Kmeth_void_normal Q
                  (inc_idleR this 1 F_Added C_pending (CB_pending ++ [lit]) idt' ** lit_p |-> primR Tint ql$m (Vint lit))
                  with "[Hst Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
        { iFrame "Hlit". iSplitR "HQ".
          - unfold inc_idleR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR; simpl; iFrame.
            iPureIntro; exact Hinv'.
          - iIntros (rp) "[Hidle Hlit] Hrp".
            iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp").
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [exact Hiq1_alist|]. split; [exact Hfr_eq|]. split; [exact Hiq1_ff|].
            split; [intros _; exact Hiq1_opt | intros H; congruence]. }
      - (* `lit == 0`: finalize `CB_pending` into `opt_constraint_of` *)
        iIntros (Hz_b) "Hlit". apply bool_decide_eq_false in Hz_b.
        assert (lit = 0) by lia; subst lit.
        destruct (iii_cbld_sem _ _ _ _ Hinv) as [Hcb_t Hcb_f].
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (negb iq1.(iq_cbld_taut))
                  (this ,, _field (Field inc_cls (field_name.Id "constrain_build_taut"%pstring)) |-> primR Tbool 1$m (Vbool iq1.(iq_cbld_taut)) **
                   this |-> structR inc_cls 1$m)) with "Hcbt Hst";
          [intros Kc; apply (wp_cmp_not_field_bool _ "constrain_build_taut"%pstring this 1 1 iq1.(iq_cbld_taut)); reflexivity |].
        iSplit.
        + (* `!constrain_build_taut = true` -> `iq_cbld_taut = false` *)
          iIntros (Hncbt) "[Hcbt Hst]".
          destruct (iq1.(iq_cbld_taut)) eqn:Hcbt_eq; simpl in Hncbt; [discriminate|].
          assert (Hcbt0 : idt.(id_query).(iq_cbld_taut) = false) by congruence.
          destruct (Hcb_f Hcbt0) as [Hcb_nil Hcb_iff].
          rewrite <- Hiq1_cbl, <- Hiq1_cbld in *.
          pose proof (iqwf_cbld_bnd _ _ _ Hqwf_iq1) as Hcbl_bnd.
          set (len := iq1.(iq_cbld_len)) in *.
          assert (Hlen_ib : int_bound len) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "has_constraint"%pstring) with "Hhc Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hhc Hst".
          iStep (wp_stmt_set_field_same inc_tu _ inc_cls "constrain_sz"%pstring "constrain_build_len"%pstring) with "Hcsz Hst Hcbl";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcsz Hst Hcbl".
          iStep (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (len = 0))
                    (this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"%pstring)) |-> primR Tint 1$m (Vint len) **
                     this |-> structR inc_cls 1$m)) with "Hcbl Hst";
            [intros Kc; apply (wp_cmp_field_const inc_tu _ Beq inc_cls "constrain_build_len"%pstring this 1 1 len 0);
               [reflexivity | exact Hlen_ib | exact int_bound_0 | reflexivity] |].
          iSplit.
          * (* `constrain_build_len == 0`: empty constraint `Some []`! *)
            iIntros (Hlen0_b) "[Hcbl Hst]". apply bool_decide_eq_true in Hlen0_b.
            iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "unsat_constraint"%pstring) with "Huc Hst";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Huc Hst".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
            iStep (wp_stmt_set_field_const inc_tu _ inc_cls "constrain_build_len"%pstring) with "Hcbl Hst";
              [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcbl Hst".
            iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "constrain_build_taut"%pstring) with "Hcbt Hst";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcbt Hst".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
            set (iq' :=
              {| iq_num_assumptions  := iq1.(iq_num_assumptions);
                 iq_assump_cap       := iq1.(iq_assump_cap);
                 iq_has_constraint   := true;
                 iq_unsat_constraint := true;
                 iq_failed_con       := iq1.(iq_failed_con);
                 iq_cbld_len         := 0;
                 iq_cbld_taut        := false;
                 iq_csz              := 0;
                 p_assump := iq1.(p_assump); l_assump := iq1.(l_assump);
                 p_failed := iq1.(p_failed); l_failed := iq1.(l_failed);
                 p_cbld   := iq1.(p_cbld);   l_cbld   := iq1.(l_cbld);
                 p_cbuf   := iq1.(p_cbuf);   l_cbuf   := iq1.(l_cbuf) |}).
            set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                            id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
            assert (Hqwf' : IncQueryWF N (uvar_fn_of N idt.(id_prot)) iq').
            { destruct Hqwf_iq1. constructor; simpl; try assumption; try lia.
              - unfold cbld_clause_of; simpl; constructor.
              - unfold cbld_clause_of; simpl; constructor. }
            assert (Hinv' : IncIdleInv F_Added C_pending [] idt').
            { destruct Hinv. constructor; simpl in *; try assumption.
              split; [intros Hbad; discriminate|].
              intros _; split; [split; reflexivity | intros V; unfold cbld_clause_of; simpl; reflexivity]. }
            assert (Hcb_is_nil : CB_pending = []) by (apply Hcb_nil; exact Hlen0_b).
            iEval (rewrite Hlen0_b) in "Hcsz".
            iApply (Kmeth_void_normal Q
                      (inc_idleR this 1 F_Added C_pending [] idt' ** lit_p |-> primR Tint ql$m (Vint 0))
                      with "[Hst Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
            { iFrame "Hlit". iSplitR "HQ".
              - unfold inc_idleR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR; simpl; iFrame.
                iPureIntro; exact Hinv'.
              - iIntros (rp) "[Hidle Hlit] Hrp".
                iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp").
                split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
                split; [exact Hiq1_alist|]. split; [intros ?; reflexivity|]. split; [exact Hiq1_ff|].
                split; [intros H; congruence|].
                intros _. simpl. rewrite Hcb_is_nil.
                split; [split; reflexivity | intros V; reflexivity]. }
          * (* `1 <= constrain_build_len <= N`: copy `constrain_build_buf` -> `constrain_buf` *)
            iIntros (Hlen_nz_b) "[Hcbl Hst]". apply bool_decide_eq_false in Hlen_nz_b.
            assert (Hlen_pos : 1 <= len <= N) by lia.
            pose proof (iqwf_len_cbld _ _ _ Hqwf_iq1) as Hlcbld.
            pose proof (iqwf_len_cbuf _ _ _ Hqwf_iq1) as Hlcbuf.
            pose proof (iqwf_ib_cbld _ _ _ Hqwf_iq1) as Hibcbld.
            pose proof (iqwf_ib_cbuf _ _ _ Hqwf_iq1) as Hibcbuf.
            iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "unsat_constraint"%pstring) with "Huc Hst";
              [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Huc Hst".
            iApply (wp_decl_int_const inc_tu _ "j"%pstring _ _ 0); [exact int_bound_0|]; iIntros (j_p) "Hj".
            set (ρ_cb := Rbind "j"%pstring j_p (Rbind "lit"%pstring lit_p (Remp (Some this) None Tvoid))).
            set (Inv_cb := fun (fuel : nat) =>
              (Exists (j : Z) (cur_cbuf : list Z),
                 [| 0 <= j <= len /\
                    fuel = Z.to_nat (len - j) /\
                    Z.of_nat (length cur_cbuf) = N + 2 /\
                    List.Forall int_bound cur_cbuf /\
                    take (Z.to_nat j) cur_cbuf = take (Z.to_nat j) iq1.(l_cbld) |] **
                 j_p |-> primR Tint 1$m (Vint j) **
                 this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"%pstring)) |-> primR Tint 1$m (Vint len) **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_build_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr iq1.(p_cbld)) **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr iq1.(p_cbuf)) **
                 int_arrR 1 iq1.(p_cbld) iq1.(l_cbld) **
                 int_arrR 1 iq1.(p_cbuf) cur_cbuf)%I).
            set (Post_cb :=
              (Exists (cur_cbuf : list Z),
                 [| Z.of_nat (length cur_cbuf) = N + 2 /\
                    List.Forall int_bound cur_cbuf /\
                    take (Z.to_nat len) cur_cbuf = cbld_clause_of iq1 |] **
                 j_p |-> primR Tint 1$m (Vint len) **
                 this |-> structR inc_cls 1$m **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"%pstring)) |-> primR Tint 1$m (Vint len) **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_build_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr iq1.(p_cbld)) **
                 this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring))       |-> primR (Tptr Tint) 1$m (Vptr iq1.(p_cbuf)) **
                 int_arrR 1 iq1.(p_cbld) iq1.(l_cbld) **
                 int_arrR 1 iq1.(p_cbuf) cur_cbuf)%I).
            iApply (wp_block_while_brk ρ_cb _ _ _ _ Inv_cb Post_cb (Z.to_nat len)).
            -- (* `fuel = 0`: `j = len` *)
               iIntros "(%j & %cur_cbuf & [%Hj_bnd [%Hfuel %Hprops]] & Hj & Hst & Hcbl & Hpcb & Hpc & Hacb & Hacbuf)".
               assert (j = len) by lia; subst j.
               iApply (wp_cmp_local_field inc_tu ρ_cb Blt "j"%pstring inc_cls "constrain_build_len"%pstring j_p this 1 1 1 len len false
                         with "[$Hj $Hcbl $Hst Hpcb Hpc Hacb Hacbuf]");
                 [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib |
                  solve_cmp |].
               iIntros (ft Hft) "(Hj & Hcbl & Hst)".
               iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
               iExists cur_cbuf. iFrame. iPureIntro; exact Hprops.
            -- (* `fuel = S n`: `0 <= j < len` *)
               intros n.
               iIntros "(%j & %cur_cbuf & [%Hj_bnd [%Hfuel [%Hclen [%Hcib %Hctk]]]] & Hj & Hst & Hcbl & Hpcb & Hpc & Hacb & Hacbuf)".
               assert (Hj_lt : j < len) by lia.
               assert (Hj_ib : int_bound j) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
               assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
               iApply (wp_cmp_local_field inc_tu ρ_cb Blt "j"%pstring inc_cls "constrain_build_len"%pstring j_p this 1 1 1 j len true
                         with "[$Hj $Hcbl $Hst Hpcb Hpc Hacb Hacbuf]");
                 [reflexivity | reflexivity | exact Hj_ib | exact Hlen_ib |
                  solve_cmp |].
               iIntros (ft Hft) "(Hj & Hcbl & Hst)".
               iExists true. iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
               destruct (lookup_lt_is_Some_2 iq1.(l_cbld) (Z.to_nat j) ltac:(lia)) as [cl Hlk_cl].
               destruct (lookup_lt_is_Some_2 cur_cbuf (Z.to_nat j) ltac:(lia)) as [old_cb Hlk_cb].
               pose proof (Forall_lookup_Z _ _ _ _ Hibcbld Hlk_cl) as Hcl_ib. cbv beta in *.
               iStep (wp_decl_int_arr_inc inc_tu ρ_cb "cl"%pstring inc_cls "constrain_build_buf"%pstring "j"%pstring false) with "Hpcb Hacb Hj Hst";
                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_cl |].
               iIntros (cl_p) "Hpcb Hacb Hj Hst Hcl".
               iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "constrain_buf"%pstring "j"%pstring "cl"%pstring) with "Hpc Hacbuf Hst Hj Hcl";
                 [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_cb |].
               iIntros "Hpc Hacbuf Hst Hj Hcl".
               iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd) with "Hj";
                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
               iIntros "Hj".
               iApply wp_block_nil.
               iApply Kdel_int_elim; [exact Logic.I | iFrame "Hcl"].
               iApply Kloop_brk_normal. iNext.
               iExists (j + 1), (<[Z.to_nat j := cl]> cur_cbuf).
               iFrame. iPureIntro.
               rewrite length_insert.
               split; [lia|]. split; [lia|]. split; [exact Hclen|].
               split; [exact (Forall_insert_Z _ _ _ _ Hcib Hcl_ib)|].
               replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
               rewrite (take_S_lookup_Z (<[Z.to_nat j := cl]> cur_cbuf) (Z.to_nat j) cl);
                 [|apply list_lookup_insert_eq; lia].
               rewrite take_insert_ge_Z; [|lia].
               rewrite Hctk. symmetry; exact (take_S_lookup_Z _ _ _ Hlk_cl).
            -- (* Initialize `Inv_cb` and finalize after `Post_cb` *)
               iSplitL "Hj Hst Hcbl Hpcb Hpc Hacb Hacbuf".
               { iExists 0, iq1.(l_cbuf). iFrame. iPureIntro.
                 split; [lia|]. split; [lia|]. exact (conj Hlcbuf (conj Hibcbuf eq_refl)). }
               iIntros "(%cur_cbuf & [%Hclen [%Hcib %Hctk]] & Hj & Hst & Hcbl & Hpcb & Hpc & Hacb & Hacbuf)".
               iApply wp_block_nil.
               iApply Kdel_int_elim; [exact Logic.I | iFrame "Hj"].
               iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
               iStep (wp_stmt_set_field_const inc_tu _ inc_cls "constrain_build_len"%pstring) with "Hcbl Hst";
                 [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcbl Hst".
               iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "constrain_build_taut"%pstring) with "Hcbt Hst";
                 [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcbt Hst".
               iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
               set (iq' :=
                 {| iq_num_assumptions  := iq1.(iq_num_assumptions);
                    iq_assump_cap       := iq1.(iq_assump_cap);
                    iq_has_constraint   := true;
                    iq_unsat_constraint := false;
                    iq_failed_con       := iq1.(iq_failed_con);
                    iq_cbld_len         := 0;
                    iq_cbld_taut        := false;
                    iq_csz              := len;
                    p_assump := iq1.(p_assump); l_assump := iq1.(l_assump);
                    p_failed := iq1.(p_failed); l_failed := iq1.(l_failed);
                    p_cbld   := iq1.(p_cbld);   l_cbld   := iq1.(l_cbld);
                    p_cbuf   := iq1.(p_cbuf);   l_cbuf   := cur_cbuf |}).
               set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                               id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
               assert (Hqwf' : IncQueryWF N (uvar_fn_of N idt.(id_prot)) iq').
               { pose proof (iqwf_cbld_valid _ _ _ Hqwf_iq1) as Hcb_val.
                 destruct Hqwf_iq1. constructor; simpl; try assumption; try lia.
                 - unfold cbld_clause_of; simpl; constructor.
                 - unfold cbld_clause_of; simpl; constructor.
                 - intros _; right. split; [reflexivity|]. split; [exact Hlen_pos|].
                   rewrite Hctk. exact Hcb_val. }
               assert (Hinv' : IncIdleInv F_Added C_pending [] idt').
               { destruct Hinv. constructor; simpl in *; try assumption.
                 split; [intros Hbad; discriminate|].
                 intros _; split; [split; reflexivity | intros V; unfold cbld_clause_of; simpl; reflexivity]. }
               assert (Hcb_nonnil : CB_pending <> []) by (intros H; apply Hcb_nil in H; lia).
               assert (Hctk_nonnil : take (Z.to_nat len) cur_cbuf <> []).
               { intros H. apply (f_equal (@length Z)) in H.
                 rewrite length_take in H. simpl in H; lia. }
               iApply (Kmeth_void_normal Q
                         (inc_idleR this 1 F_Added C_pending [] idt' ** lit_p |-> primR Tint ql$m (Vint 0))
                         with "[Hst Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
               { iFrame "Hlit". iSplitR "HQ".
                 - unfold inc_idleR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR; simpl; iFrame.
                   iPureIntro; exact Hinv'.
                 - iIntros (rp) "[Hidle Hlit] Hrp".
                   iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp").
                   split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
                   split; [exact Hiq1_alist|]. split; [intros ?; reflexivity|]. split; [exact Hiq1_ff|].
                   split; [intros H; congruence|].
                   intros _. simpl. rewrite Hctk.
                   split; [split; intros H; [rewrite <- Hctk in H; contradiction | contradiction]|].
                   intros V; symmetry; exact (Hcb_iff V). }
        + (* `!constrain_build_taut = false` -> `iq_cbld_taut = true`: tautological constraint -> `None`! *)
          iIntros (Hcbt_b) "[Hcbt Hst]".
          destruct (iq1.(iq_cbld_taut)) eqn:Hcbt_eq; simpl in Hcbt_b; [|discriminate].
          assert (Hcbt1 : idt.(id_query).(iq_cbld_taut) = true) by congruence.
          pose proof (Hcb_t Hcbt1) as Hcb_taut.
          iStep (wp_stmt_set_field_const inc_tu _ inc_cls "constrain_build_len"%pstring) with "Hcbl Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcbl Hst".
          iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "constrain_build_taut"%pstring) with "Hcbt Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hcbt Hst".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          set (iq' :=
            {| iq_num_assumptions  := iq1.(iq_num_assumptions);
               iq_assump_cap       := iq1.(iq_assump_cap);
               iq_has_constraint   := iq1.(iq_has_constraint);
               iq_unsat_constraint := iq1.(iq_unsat_constraint);
               iq_failed_con       := iq1.(iq_failed_con);
               iq_cbld_len         := 0;
               iq_cbld_taut        := false;
               iq_csz              := iq1.(iq_csz);
               p_assump := iq1.(p_assump); l_assump := iq1.(l_assump);
               p_failed := iq1.(p_failed); l_failed := iq1.(l_failed);
               p_cbld   := iq1.(p_cbld);   l_cbld   := iq1.(l_cbld);
               p_cbuf   := iq1.(p_cbuf);   l_cbuf   := iq1.(l_cbuf) |}).
          set (idt' := {| id_ctrl := idt.(id_ctrl); id_orig := idt.(id_orig); id_prot := idt.(id_prot);
                          id_query := iq'; id_scratch := idt.(id_scratch); id_kd := idt.(id_kd) |}).
          assert (Hqwf' : IncQueryWF N (uvar_fn_of N idt.(id_prot)) iq').
          { destruct Hqwf_iq1. constructor; simpl; try assumption; try lia;
              unfold cbld_clause_of; simpl; constructor. }
          assert (Hinv' : IncIdleInv F_Added C_pending [] idt').
          { destruct Hinv. constructor; simpl in *; try assumption.
            split; [intros Hbad; discriminate|].
            intros _; split; [split; reflexivity | intros V; unfold cbld_clause_of; simpl; reflexivity]. }
          assert (Hiq'_opt : opt_constraint_of iq' = None) by (unfold opt_constraint_of, iq'; simpl; rewrite Hiq1_hc; reflexivity).
          iApply (Kmeth_void_normal Q
                    (inc_idleR this 1 F_Added C_pending [] idt' ** lit_p |-> primR Tint ql$m (Vint 0))
                    with "[Hst Hk Hctrl_r Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc Haa Haf Hacb Hacbuf Hscr Hkst Hmv Hcore_r Hkd_r Hlit HQ]").
          { iFrame "Hlit". iSplitR "HQ".
            - unfold inc_idleR, inc_rawR, incCtrlR, incQueryR, kernel_rawR, coreR; simpl; iFrame.
              iPureIntro; exact Hinv'.
            - iIntros (rp) "[Hidle Hlit] Hrp".
              iApply ("HQ" $! rp idt' with "[%] Hidle Hlit Hrp").
              split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
              split; [exact Hiq1_alist|]. split; [intros ?; reflexivity|]. split; [exact Hiq1_ff|].
              split; [intros H; congruence|].
              intros _; simpl. rewrite Hiq'_opt. exact Hcb_taut. } }
    iSplit.
    - iIntros (Hhc_t) "[Hhc Hst]".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "has_constraint"%pstring) with "Hhc Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hhc Hst".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "unsat_constraint"%pstring) with "Huc Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Huc Hst".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "failed_con_flag"%pstring) with "Hfc Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hfc Hst".
      iStep (wp_stmt_set_field_const inc_tu _ inc_cls "constrain_sz"%pstring) with "Hcsz Hst"; [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcsz Hst".
      iApply wp_block_nil. iApply Kseq_elim_normal.
      unfold iq1 in Hjoin_con; rewrite Hhc_t in Hjoin_con.
      iApply Hjoin_con. unfold incQueryR, query_clear_constraint; simpl. iFrame "∗ #".
    - iIntros (Hhc_f) "[Hhc Hst]".
      unfold iq1 in Hjoin_con; rewrite Hhc_f in Hjoin_con.
      iApply Hjoin_con. unfold incQueryR; iFrame "∗ #".
  Qed.

(* ========================================================================== *)
(** ** 7. Layer-1 `inc_solverR` (`cadical_inc_kernelR`) API Specifications    *)
(* ========================================================================== *)

  Lemma cadical_inc_kernelR_to_idleR (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) :
    this |-> cadical_inc_kernelR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con |--
    Exists (idt : IncData) (C_pending CB_pending : SatModel.clause),
      inc_idleR this q F_Added C_pending CB_pending idt **
      [| IncMatchesAbstract F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con
           C_pending CB_pending idt |].
  Proof.
    unfold cadical_inc_kernelR, inc_idleR.
    rewrite _at_exists; iDestruct 1 as (idt) "H".
    rewrite _at_exists; iDestruct "H" as (Cp) "H".
    rewrite _at_exists; iDestruct "H" as (CBp) "H".
    iEval (rewrite _at_sep _at_as_Rep _at_only_provable) in "H".
    iDestruct "H" as "[Hraw %Hm]".
    iExists idt, Cp, CBp. iFrame "Hraw".
    iPureIntro; exact (conj (proj1 Hm) Hm).
  Qed.

  Lemma idleR_to_cadical_inc_kernelR (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) :
    IncMatchesAbstract F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con
      C_pending CB_pending idt ->
    inc_idleR this q F_Added C_pending CB_pending idt |--
    this |-> cadical_inc_kernelR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con.
  Proof.
    intros Hm. unfold inc_idleR, cadical_inc_kernelR.
    iIntros "[Hraw _]".
    rewrite _at_exists; iExists idt.
    rewrite _at_exists; iExists C_pending.
    rewrite _at_exists; iExists CB_pending.
    rewrite _at_sep _at_as_Rep _at_only_provable.
    iFrame "Hraw". iPureIntro; exact Hm.
  Qed.

  Theorem wp_inc_failed_constraint_rep (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (Q : ptr -> epred) :
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    (Forall rp : ptr,
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
       rp |-> primR Tbool 1$m (Vbool failed_con) -* Q rp)
    |-- wp_method inc_tu m_inc_failed_constraint [this] Q.
  Proof.
    iIntros "[Hrep HQ]".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & _ & _ & _ & _ & _ & Hfc_eq).
    iApply (wp_inc_failed_constraint this q F_Added Cp CBp idt Q with "[$Hidle HQ]").
    iIntros (rp) "Hidle Hrp". rewrite <- Hfc_eq.
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm with "Hidle") as "Hrep".
    iApply ("HQ" with "Hrep Hrp").
  Qed.

  Theorem wp_inc_failed_lit_rep (this lit_p : ptr) (q ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool (failed_fn lit)) -* Q rp)
    |-- wp_method inc_tu m_inc_failed_lit [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & _ & _ & _ & _ & Hff_eq & _).
    iApply (wp_inc_failed_lit this lit_p q ql F_Added Cp CBp idt lit Q Hlit with "[$Hidle $Hlit HQ]").
    iIntros (rp) "Hidle Hlit Hrp". rewrite <- (Hff_eq lit).
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm with "Hidle") as "Hrep".
    iApply ("HQ" with "Hrep Hlit Hrp").
  Qed.

  Theorem wp_inc_is_frozen_rep (this lit_p : ptr) (q ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       let res := negb (Z.eqb lit 0) && frozen_fn (SatModel.lit_var lit) in
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool res) -* Q rp)
    |-- wp_method inc_tu m_inc_is_frozen [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & _ & _ & Hfr_eq & _).
    iApply (wp_inc_is_frozen this lit_p q ql F_Added Cp CBp idt lit Q Hlit with "[$Hidle $Hlit HQ]").
    iIntros (rp) "Hidle Hlit Hrp". rewrite <- (Hfr_eq (SatModel.lit_var lit)).
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm with "Hidle") as "Hrep".
    iApply ("HQ" with "Hrep Hlit Hrp").
  Qed.

  Theorem wp_inc_reset_assumptions_rep (this : ptr)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (Q : ptr -> epred) :
    this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    (Forall rp : ptr,
       this |-> inc_solverR 1 F_Added [] C_opt frozen_fn M_ext (fun _ => false) failed_con -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_reset_assumptions [this] Q.
  Proof.
    iIntros "[Hrep HQ]".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & _ & Hco_eq & Hfr_eq & Hm_eq & _ & Hfc_eq).
    iApply (wp_inc_reset_assumptions this F_Added Cp CBp idt Q with "[$Hidle HQ]").
    iIntros (rp idt') "(%Hc & %Ho & %Hp & %Hs & %Hkd & %Ha' & %Hco' & %Hfc' & %Hf0) [Hraw' %Hinv'] Hrp".
    assert (Hm' : IncMatchesAbstract F_Added [] C_opt frozen_fn M_ext (fun _ => false) failed_con Cp CBp idt').
    { unfold IncMatchesAbstract. rewrite Hkd Hp.
      refine (conj Hinv' (conj (eq_sym Ha') (conj (eq_trans Hco_eq (eq_sym Hco'))
               (conj Hfr_eq (conj Hm_eq (conj (fun l => eq_sym (Hf0 l)) (eq_trans Hfc_eq (eq_sym Hfc')))))))). }
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "[$Hraw']") as "Hrep";
      [iPureIntro; exact Hinv'|].
    iApply ("HQ" with "Hrep Hrp").
  Qed.

  Theorem wp_inc_reset_constraint_rep (this : ptr)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (Q : ptr -> epred) :
    this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    (Forall rp : ptr,
       this |-> inc_solverR 1 F_Added A_cur None frozen_fn M_ext failed_fn false -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_reset_constraint [this] Q.
  Proof.
    iIntros "[Hrep HQ]".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & Ha_eq & _ & Hfr_eq & Hm_eq & Hff_eq & _).
    iApply (wp_inc_reset_constraint this F_Added Cp CBp idt Q with "[$Hidle HQ]").
    iIntros (rp idt') "(%Hc & %Ho & %Hp & %Hs & %Hkd & %Ha' & %Hco' & %Hfc' & %Hff') [Hraw' %Hinv'] Hrp".
    assert (Hm' : IncMatchesAbstract F_Added A_cur None frozen_fn M_ext failed_fn false Cp [] idt').
    { unfold IncMatchesAbstract. rewrite Hkd Hp.
      refine (conj Hinv' (conj (eq_trans Ha_eq (eq_sym Ha')) (conj (eq_sym Hco')
               (conj Hfr_eq (conj Hm_eq (conj (fun l => eq_trans (Hff_eq l) (eq_sym (Hff' l))) (eq_sym Hfc'))))))). }
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "[$Hraw']") as "Hrep";
      [iPureIntro; exact Hinv'|].
    iApply ("HQ" with "Hrep Hrp").
  Qed.

  Theorem wp_inc_val_lit_rep (this lit_p : ptr) (q ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       let v := SatModel.lit_var lit in
       let res := if Z.eqb lit 0 then 0 else if M_ext v then v else -v in
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tint 1$m (Vint res) -* Q rp)
    |-- wp_method inc_tu m_inc_val_lit [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & _ & _ & _ & Hm_eq & _).
    iApply (wp_inc_val_lit this lit_p q ql F_Added Cp CBp idt lit Q Hlit with "[$Hidle $Hlit HQ]").
    iIntros (rp) "Hidle Hlit Hrp".
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    set (v := Z.abs lit).
    assert (Hres_eq :
      (if Z.eqb lit 0 then 0
       else if N <? v then v
       else if model_of_ext N idt.(id_kd).(kd_ext) v then v else -v) =
      (if Z.eqb lit 0 then 0 else if M_ext (SatModel.lit_var lit) then SatModel.lit_var lit else - SatModel.lit_var lit)).
    { destruct (Z.eqb_spec lit 0); [reflexivity|].
      unfold SatModel.lit_var; fold v.
      rewrite (Hm_eq v).
      destruct (Z.ltb_spec N v) as [Hgt | Hle]; [|reflexivity].
      unfold model_of_ext.
      replace (v <=? N) with false by lia. rewrite andb_false_r. reflexivity. }
    rewrite Hres_eq.
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm with "Hidle") as "Hrep".
    iApply ("HQ" with "Hrep Hlit Hrp").
  Qed.

End IncHeap.
