(*
 * Layer 1: Variant-Independent Core Soundness & Invariant Theorems
 *
 * Proved ONCE against [CaDiCaLCoreVariant]. Any CaDiCaL variant that supplies
 * concrete Layer 3 instances automatically inherits these theorems.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
From CaDiCaLVerif.spec Require Import SatModel FlagsModel ClauseModel QueueModel.
From CaDiCaLVerif.iface Require Import CoreIfaces.

Open Scope Z_scope.

Section VariantInvariants.
  Context `{Σ : cpp_logic} {σ : genv} {V : CaDiCaLCoreVariant}.

  (** Separation-logic assertion that a watch entry faithfully mirrors its clause. *)
  Definition watch_matches_clause (q : Qp) (pw : ptr) (w : WatchState) (c : ClauseModel.ClauseState) : mpred :=
    pw |-> watchR q w **
    w.(ws_clause) |-> clauseR q c **
    [| w.(ws_size) = c.(ClauseModel.cl_size) /\
       In w.(ws_blit) c.(ClauseModel.cl_lits) |].

  (** Any binary watch entry in ANY variant corresponds to a 2-literal clause. *)
  Lemma variant_binary_watch_size q pw w c :
    watch_matches_clause q pw w c |--
    [| Z.eqb w.(ws_size) 2 = true <-> length c.(ClauseModel.cl_lits) = 2%nat |].
  Proof.
    unfold watch_matches_clause.
    iIntros "(_ & Hc & [%Hsz _])".
    iDestruct (clauseR_wf with "Hc") as %[_ [_ [Hlen _]]].
    iPureIntro. rewrite Z.eqb_eq. lia.
  Qed.

  (** GC safety invariant: any clause protected as a trail reason is never
      marked collectible, for EVERY CaDiCaL variant. *)
  Lemma variant_reason_never_collected q (pc : ptr) c :
    pc |-> clauseR q c ** [| c.(ClauseModel.cl_reason) = true |] |--
    [| ClauseModel.clause_collect c = false |].
  Proof.
    iIntros "[_ %Hr]". iPureIntro.
    apply ClauseModel.clause_collect_reason_protected; exact Hr.
  Qed.

  (** Active variables in ANY variant are neither fixed, unused, nor eliminated. *)
  Lemma variant_active_flag_exclusive q (pf : ptr) f :
    pf |-> flagsR q f ** [| f.(FlagsModel.fl_status) = FlagsModel.StActive |] |--
    [| f.(FlagsModel.fl_status) <> FlagsModel.StFixed /\
       f.(FlagsModel.fl_status) <> FlagsModel.StUnused /\
       f.(FlagsModel.fl_status) <> FlagsModel.StEliminated |].
  Proof.
    iIntros "[_ %Ha]". iPureIntro.
    apply FlagsModel.status_active_not_fixed; exact Ha.
  Qed.

  (** Variant-agnostic clause DB semantic soundness: if all live irredundant and
      redundant clauses are entailed by the original formula F, deriving an
      empty clause proves F unsatisfiable. *)
  Lemma variant_unsat_soundness F :
    SatModel.entails F [] -> SatModel.unsatisfiable F.
  Proof. apply SatModel.empty_clause_entailed_unsat. Qed.

End VariantInvariants.
