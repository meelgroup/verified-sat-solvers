(*
 * Layer 3: Concrete CaDiCaL Queue Instance & Complete Variant Instantiation
 *
 * 1. Instantiates Layer 1 [QueueRep] for [CaDiCaL::Queue] and machine-checks
 *    [CaDiCaL::Queue::Queue()]'s AST against [cadical_core_cpp.source].
 * 2. Bundles all five concrete Layer 3 instances into [cadical_core_variant : CaDiCaLCoreVariant].
 * 3. Automatically inherits EVERY Layer 1 [VariantSoundness] theorem for CaDiCaL
 *    with zero extra proof effort — demonstrating how any CaDiCaL variant reuses
 *    Layers 0 and 1 unchanged.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
From CaDiCaLVerif.spec Require Import SatModel FlagsModel ClauseModel QueueModel.
From CaDiCaLVerif.iface Require Import CoreIfaces VariantSoundness.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import VarWatchProof FlagsProof ClauseProof.

Open Scope Z_scope.

Section CaDiCaLQueue.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Definition queue_cls : globname := "CaDiCaL::Queue"%cpp_name.

  (** Concrete BRiCk representation predicate for [CaDiCaL::Queue]. *)
  Definition cadical_queueR (q : Qp) (qs : QueueModel.QueueState) : Rep :=
    _field (Field queue_cls (field_name.Id "first"))      |-> primR Tint q$m (Vint qs.(QueueModel.q_first)) **
    _field (Field queue_cls (field_name.Id "last"))       |-> primR Tint q$m (Vint qs.(QueueModel.q_last)) **
    _field (Field queue_cls (field_name.Id "unassigned")) |-> primR Tint q$m (Vint qs.(QueueModel.q_unassigned)) **
    _field (Field queue_cls (field_name.Id "bumped"))     |-> primR Tlonglong q$m (Vint qs.(QueueModel.q_bumped)) **
    structR queue_cls q$m.

  Lemma cadical_queueR_timeless (p : ptr) q qs :
    Timeless (p |-> cadical_queueR q qs).
  Proof. unfold cadical_queueR. rewrite !_at_sep !_at_offsetR. apply _. Qed.

  #[global] Instance cadical_queue_rep : QueueRep := {|
    queue_ty        := queue_cls;
    queueR          := cadical_queueR;
    queueR_timeless := cadical_queueR_timeless;
  |}.

  (** Exact [cpp2v] AST of [CaDiCaL::Queue::Queue()]. *)
  Definition queue_ctor_name : obj_name := "CaDiCaL::Queue::Queue()"%cpp_name.

  Definition queue_ctor_ast : Ctor :=
    Build_Ctor queue_cls [] CC_C Ar_Definite exception_spec.MayThrow
      (Some (UserDefined (
        [ Build_Initializer (InitField (field_name.Id "first"))      (Eint 0%Z Tint)
        ; Build_Initializer (InitField (field_name.Id "last"))       (Eint 0%Z Tint)
        ; Build_Initializer (InitField (field_name.Id "unassigned")) (Eint 0%Z Tint)
        ; Build_Initializer (InitField (field_name.Id "bumped"))
            (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint))
        ], Sseq []))).

  (** Machine-checked AST identity against [cadical_core_cpp.source]. *)
  Lemma queue_ctor_in_tu :
    cadical_core_cpp.source.(symbols) !! queue_ctor_name = Some (Oconstructor queue_ctor_ast).
  Proof. vm_compute. reflexivity. Qed.

  (** Complete Layer 3 instance bundling all five core CaDiCaL data structures. *)
  #[global] Instance cadical_core_variant : CaDiCaLCoreVariant := {|
    var_flags  := cadical_flags_rep;
    var_var    := cadical_var_rep;
    var_watch  := cadical_watch_rep;
    var_clause := cadical_clause_rep;
    var_queue  := cadical_queue_rep;
  |}.

  (** Automatic zero-effort instantiation of ALL Layer 1 generic soundness
      theorems for concrete CaDiCaL. Any CaDiCaL variant that supplies its own
      Layer 3 instances inherits these identical corollaries for free. *)

  Corollary cadical_binary_watch_size q pw w c :
    watch_matches_clause (V:=cadical_core_variant) q pw w c |--
    [| Z.eqb w.(ws_size) 2 = true <-> length c.(ClauseModel.cl_lits) = 2%nat |].
  Proof. apply variant_binary_watch_size. Qed.

  Corollary cadical_reason_never_collected q (pc : ptr) c :
    pc |-> clauseR (ClauseRep:=cadical_clause_rep) q c **
    [| c.(ClauseModel.cl_reason) = true |] |--
    [| ClauseModel.clause_collect c = false |].
  Proof. apply (variant_reason_never_collected (V:=cadical_core_variant)). Qed.

  Corollary cadical_active_flag_exclusive q (pf : ptr) f :
    pf |-> flagsR (FlagsRep:=cadical_flags_rep) q f **
    [| f.(FlagsModel.fl_status) = FlagsModel.StActive |] |--
    [| f.(FlagsModel.fl_status) <> FlagsModel.StFixed /\
       f.(FlagsModel.fl_status) <> FlagsModel.StUnused /\
       f.(FlagsModel.fl_status) <> FlagsModel.StEliminated |].
  Proof. apply (variant_active_flag_exclusive (V:=cadical_core_variant)). Qed.

  Corollary cadical_unsat_soundness F :
    SatModel.entails F [] -> SatModel.unsatisfiable F.
  Proof. apply variant_unsat_soundness. Qed.

End CaDiCaLQueue.
