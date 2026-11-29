(*
 * Layer 1: Variant-Modular BRiCk Representation Interfaces
 *
 * Decouples higher-level CDCL verification from any specific CaDiCaL variant's
 * concrete C++ struct layout, bit packing, or field ordering.
 *
 * To verify a variant of CaDiCaL, provide concrete instances of these
 * typeclasses in Layer 3; all generic proofs in Layer 1 (and any client proofs
 * built on top of them) hold automatically without modification.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.logic.
From CaDiCaLVerif.spec Require Import SatModel FlagsModel ClauseModel QueueModel.

Open Scope Z_scope.

(** Abstract representation interface for a solver's variable flags struct. *)
Class FlagsRep `{Σ : cpp_logic} {σ : genv} := {
  flags_ty : globname;
  flagsR   : Qp -> FlagsModel.FlagsState -> Rep;

  flagsR_wf (p : ptr) q f :
    p |-> flagsR q f |-- [| FlagsModel.flags_wf f |];
  flagsR_timeless (p : ptr) q f :
    Timeless (p |-> flagsR q f);
}.

(** Abstract representation interface for a solver's [Var] struct. *)
Record VarState : Set := mkVarState {
  vs_level  : Z;
  vs_trail  : Z;
  vs_reason : ptr;
}.

Class VarRep `{Σ : cpp_logic} {σ : genv} := {
  var_ty : globname;
  varR   : Qp -> VarState -> Rep;

  varR_timeless (p : ptr) q v :
    Timeless (p |-> varR q v);
}.

(** Abstract representation interface for a solver's [Watch] struct. *)
Record WatchState : Set := mkWatchState {
  ws_clause : ptr;
  ws_blit   : Z;
  ws_size   : Z;
}.

Class WatchRep `{Σ : cpp_logic} {σ : genv} := {
  watch_ty : globname;
  watchR   : Qp -> WatchState -> Rep;

  watchR_wf (p : ptr) q w :
    p |-> watchR q w |-- [| 2 <= w.(ws_size) |];
  watchR_timeless (p : ptr) q w :
    Timeless (p |-> watchR q w);
}.

(** Abstract representation interface for a solver's [Clause] struct. *)
Class ClauseRep `{Σ : cpp_logic} {σ : genv} := {
  clause_ty : globname;
  clauseR   : Qp -> ClauseModel.ClauseState -> Rep;

  clauseR_wf (p : ptr) q c :
    p |-> clauseR q c |-- [| ClauseModel.clause_wf c |];
  clauseR_timeless (p : ptr) q c :
    Timeless (p |-> clauseR q c);
}.

(** Abstract representation interface for a solver's [Queue] struct. *)
Class QueueRep `{Σ : cpp_logic} {σ : genv} := {
  queue_ty : globname;
  queueR   : Qp -> QueueModel.QueueState -> Rep;

  queueR_timeless (p : ptr) q qs :
    Timeless (p |-> queueR q qs);
}.

(** Bundle representing a complete verified CaDiCaL core variant. *)
Class CaDiCaLCoreVariant `{Σ : cpp_logic} {σ : genv} := {
  var_flags  :: FlagsRep;
  var_var    :: VarRep;
  var_watch  :: WatchRep;
  var_clause :: ClauseRep;
  var_queue  :: QueueRep;
}.
