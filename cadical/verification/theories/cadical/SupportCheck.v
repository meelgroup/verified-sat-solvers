(*
 * Layer 3: Machine-Checked BRiCk Support Verification for Refactored CaDiCaL,
 *          Core CDCL Kernel, Preprocessing, Inprocessing & Witness Extension
 *
 * Uses BRiCk's [supported.report.run] to prove with [vm_compute; reflexivity]
 * that the listed core CaDiCaL and [CdclKernel] structs, constructors, destructors,
 * CDCL methods, preprocessing passes, interleaved inprocessing passes, and
 * witness reconstruction methods are strictly "supported" in BRiCk.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.syntax.supported.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.

Definition core_entities : list PrimString.string :=
  [ "CaDiCaL::Var"
  ; "CaDiCaL::Flags"
  ; "CaDiCaL::Flags::Flags()"
  ; "CaDiCaL::Flags::get_bit(unsigned int) const"
  ; "CaDiCaL::Flags::set_bit(unsigned int, bool)"
  ; "CaDiCaL::Flags::get_field(unsigned int, unsigned int) const"
  ; "CaDiCaL::Flags::set_field(unsigned int, unsigned int, unsigned int)"
  ; "CaDiCaL::Flags::active() const"
  ; "CaDiCaL::Flags::fixed() const"
  ; "CaDiCaL::Flags::copy(CaDiCaL::Flags&) const"
  ; "CaDiCaL::Clause"
  ; "CaDiCaL::Clause::init_flags(bool)"
  ; "CaDiCaL::Clause::used() const"
  ; "CaDiCaL::Clause::set_used(unsigned int)"
  ; "CaDiCaL::Clause::garbage() const"
  ; "CaDiCaL::Clause::reason() const"
  ; "CaDiCaL::Clause::redundant() const"
  ; "CaDiCaL::Clause::collect() const"
  ; "CaDiCaL::Clause::bytes(int)"
  ; "CaDiCaL::Arena"
  ; "CaDiCaL::Arena::contains(const CaDiCaL::Clause*) const"
  ; "CaDiCaL::Arena::copy(const CaDiCaL::Clause*)"
  ; "CaDiCaL::Link"
  ; "CaDiCaL::Queue"
  ; "CaDiCaL::Queue::Queue()"
  ; "CaDiCaL::Queue::enqueue(CaDiCaL::Vec<CaDiCaL::Link>&, int)"
  ; "CaDiCaL::Queue::dequeue(CaDiCaL::Vec<CaDiCaL::Link>&, int)"
  ; "CaDiCaL::Queue::bury(CaDiCaL::Vec<CaDiCaL::Link>&, int)"
  ; "CaDiCaL::Queue::insert_after(CaDiCaL::Vec<CaDiCaL::Link>&, int, int)"
  ; "CaDiCaL::Watch"
  ; "CaDiCaL::Watch::binary() const"
  ; "CaDiCaL::Vec<CaDiCaL::Link>"
  ; "CaDiCaL::Vec<CaDiCaL::Link>::operator[](unsigned long)"
  ; "CaDiCaL::Vec<CaDiCaL::Watch>"
  ; "CaDiCaL::Vec<int>"
  ; "CaDiCaL::sign(int)"
  ; "CaDiCaL::bign(int)"
  ; "CaDiCaL::is_power_of_two(unsigned long)"
  ; "CaDiCaL::contained(long long, long long, long long)"
  ; "CaDiCaL::aligned(unsigned long, unsigned long)"
  ; "CaDiCaL::align(unsigned long, unsigned long)"
  ; "CaDiCaL::kernel_abs(int)"
  ; "CaDiCaL::kernel_lit_index(int)"
  ; "CaDiCaL::kernel_result_code(bool)"
  ; "CaDiCaL::CdclKernel"
  ; "CaDiCaL::CdclKernel::CdclKernel(int)"
  ; "CaDiCaL::CdclKernel::~CdclKernel()"
  ; "CaDiCaL::CdclKernel::abs_lit(int)"
  ; "CaDiCaL::CdclKernel::lit_index(int)"
  ; "CaDiCaL::CdclKernel::val(int)"
  ; "CaDiCaL::CdclKernel::all_assigned()"
  ; "CaDiCaL::CdclKernel::model_lit(int) const"
  ; "CaDiCaL::CdclKernel::find_falsified_clause()"
  ; "CaDiCaL::CdclKernel::bump_var(int)"
  ; "CaDiCaL::CdclKernel::assign_lit(int, int)"
  ; "CaDiCaL::CdclKernel::unassign_lit(int)"
  ; "CaDiCaL::CdclKernel::backtrack(int)"
  ; "CaDiCaL::CdclKernel::add_watch(int, int, int)"
  ; "CaDiCaL::CdclKernel::rebuild_watches()"
  ; "CaDiCaL::CdclKernel::append_learnt_buf(int, int, int)"
  ; "CaDiCaL::CdclKernel::compact_clauses(bool)"
  ; "CaDiCaL::CdclKernel::drop_redundant_clauses()"
  ; "CaDiCaL::CdclKernel::push_ext_from_learnt(int, int)"
  ; "CaDiCaL::CdclKernel::push_ext_clause_cid(int, int)"
  ; "CaDiCaL::CdclKernel::extend_model()"
  ; "CaDiCaL::CdclKernel::build_irred_occ()"
  ; "CaDiCaL::CdclKernel::simplify_root_clauses()"
  ; "CaDiCaL::CdclKernel::substitute_equiv_var(int, int)"
  ; "CaDiCaL::CdclKernel::decompose_round()"
  ; "CaDiCaL::CdclKernel::subsume_round()"
  ; "CaDiCaL::CdclKernel::probe_round()"
  ; "CaDiCaL::CdclKernel::vivify_round()"
  ; "CaDiCaL::CdclKernel::bce_round()"
  ; "CaDiCaL::CdclKernel::bve_round()"
  ; "CaDiCaL::CdclKernel::preprocess()"
  ; "CaDiCaL::CdclKernel::inprocess()"
  ; "CaDiCaL::CdclKernel::propagate()"
  ; "CaDiCaL::CdclKernel::lit_redundant(int)"
  ; "CaDiCaL::CdclKernel::analyze(int)"
  ; "CaDiCaL::CdclKernel::decide()"
  ; "CaDiCaL::CdclKernel::compute_luby(int)"
  ; "CaDiCaL::CdclKernel::restart()"
  ; "CaDiCaL::CdclKernel::reduce_learned()"
  ; "CaDiCaL::CdclKernel::solve()"
  ]%pstring.

(** Machine-checked theorem: the listed core CaDiCaL, CDCL, preprocessing,
    inprocessing, and witness-extension entities listed above are reported
    as strictly ["supported"] by BRiCk's checker. *)
Theorem all_cadical_core_entities_supported :
  List.forallb
    (fun e =>
       match PrimString.compare (supported.report.status e) "supported"%pstring with
       | Eq => true
       | _ => false
       end)
    (supported.report.run cadical_core_cpp.source core_entities) = true.
Proof. vm_compute. reflexivity. Qed.
