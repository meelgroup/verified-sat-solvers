#ifndef _incremental_kernel_hpp_INCLUDED
#define _incremental_kernel_hpp_INCLUDED

#include "cdcl_kernel.hpp"

namespace CaDiCaL {

/*------------------------------------------------------------------------*/
// Full Incremental & Complete-Inprocessing BRiCk-Verified CaDiCaL Solver.
//
// Extends `CdclKernel` (preserving zero recompilation of all 31 core CDCL &
// base-inprocessing proofs via BRiCk `sub_module`) with:
//   - Pillar A (Full Incremental IPASIR / CaDiCaL Solver):
//     1. Multi-call streaming clause addition (`add_lit`) & dynamic variable
//        introduction (`ensure_var`)
//     2. Fazekas-Biere-Scholl (SAT'19) witness-stack clause restoration &
//        eliminated variable reactivation (`restore_and_sync`)
//     3. Solving under assumptions (`assume_lit`, `reset_assumptions`) and
//        implication-graph UNSAT core extraction (`analyze_final_*`, `failed_lit`)
//     4. One-shot temporary constraints (`constrain_lit`, `failed_constraint`,
//        `reset_constraint`)
//     5. Variable protection (`freeze_lit`, `melt_lit`, `is_frozen`)
//     6. Model querying & non-witness literal flipping (`val_lit`,
//        `flippable_lit`, `flip_lit`)
//   - Pillar B (All 14 Remaining CaDiCaL Preprocessing, Inprocessing & SLS Steps):
//     1. Binary deduplication & hyper-unary resolution (`deduplicate_binaries_round`)
//     2. Binary implication graph transitive reduction (`transred_round`)
//     3. Hyper-ternary resolution (`htr_round`)
//     4. Dominator hyper-binary resolution probing (`hbr_probe_round`)
//     5. Backbone literal discovery (`backbone_round`)
//     6. Variable instantiation strengthening (`instantiate_round`)
//     7. Block-level UIP conflict clause shrinking (`shrink_learnt_len`)
//     8. 2-input AND gate extraction & congruence closure (`congruence_round`)
//     9. Cone-of-influence miter SAT sweeping (`sweep_round`)
//    10. Globally blocked clause elimination / conditioning (`condition_round`)
//    11. Covered literal addition & covered clause elimination (`cover_round`)
//    12. Bounded variable addition / clause factoring (`factor_round`)
//    13. Fast low-degree variable elimination (`elimfast_round`)
//    14. Lucky phases, warmup, ProbSAT local search, & rephasing
//        (`lucky_phases`, `warmup_round`, `walk_round`, `rephase_round`)
/*------------------------------------------------------------------------*/

struct IncrementalKernel {
  CdclKernel *k;
  int var_cap;
  bool perm_unsat;
  bool assump_conflict;
  int assump_level;

  // Cumulative Original Clause Archive (`F_Added`) & Streaming `add_lit`:
  int num_orig_clauses;
  int orig_clause_cap;
  int num_orig_lits;
  int orig_lits_cap;
  int add_buf_len;
  bool add_buf_taut;
  int synced_orig_clauses;

  int *orig_off;
  int *orig_len;
  int *orig_lits;
  int *add_buf;

  // Per-Variable Incremental Protection, Taint & Witness Tracking:
  int num_protected;
  bool irred_entailed_flag;
  int ext_ent_cap;

  int *user_var_buf;     // length var_cap + 1: 1 = user var, 0 = BVA ext var
  int *frozen_buf;       // length var_cap + 1: freeze reference count (>= 0)
  int *prot_buf;         // length var_cap + 1: 1 = protected during solve()
  int *tainted_buf;      // length var_cap + 1: 1 = tainted for restoration
  int *ext_entailed_buf; // length ext_ent_cap: 1 = entailed by F_Added

  // Assumptions & Failed-Core State:
  int num_assumptions;
  int assump_cap;
  int *assump_buf;       // length assump_cap
  int *failed_buf;       // length 2 * var_cap + 2

  // Temporary Constraint State:
  bool has_constraint;
  bool unsat_constraint;
  bool failed_con_flag;
  int constrain_build_len;
  bool constrain_build_taut;
  int constrain_sz;
  int *constrain_build_buf; // length var_cap + 2
  int *constrain_buf;       // length var_cap + 2

  // Rephasing, Local Search & Advanced Pass Scratch Buffers:
  int rephase_count;
  int walk_rng;
  int next_rephase;

  int *lit_mark_buf;     // length 2 * var_cap + 2
  int *work_buf;         // length 2 * var_cap + 2
  int *dom_buf;          // length var_cap + 1
  int *best_phase_buf;   // length var_cap + 1
  int *gate_type_buf;    // length var_cap + 1
  int *gate_in1_buf;     // length var_cap + 1
  int *gate_in2_buf;     // length var_cap + 1
  int *gate_in3_buf;     // length var_cap + 1

  explicit IncrementalKernel (int init_var_cap);
  ~IncrementalKernel ();

  IncrementalKernel (const IncrementalKernel &) = delete;
  IncrementalKernel &operator= (const IncrementalKernel &) = delete;

  // Host-side dynamic buffer capacity management (outside verified solve):
  void host_ensure_var_cap (int min_vars);
  void host_grow_orig_caps (int min_clauses, int min_lits);
  void host_grow_assump_cap (int min_assumps);
  void host_prepare_arenas ();

  // Verified dynamic variable activation & incremental API:
  void ensure_var (int v);
  void freeze_lit (int lit);
  void melt_lit (int lit);
  bool is_frozen (int lit);
  void add_lit (int lit);
  void clear_failed_flags ();
  void assume_lit (int lit);
  void reset_assumptions ();
  void constrain_lit (int lit);
  bool failed_constraint ();
  void reset_constraint ();
  int val_lit (int lit);
  bool failed_lit (int lit);

  // Verified root-unit, witness-push, restoration & framing-exact pass helpers:
  void assign_root_unit (int lit);
  void ingest_clause_slice (int src_kind, int off, int len);
  void push_tagged_ext_cid (int wit, int cid, int ent_flag);
  void restore_and_sync ();
  void simplify_root ();
  void build_occ (bool include_red);
  void drop_redundant ();
  void subst_equiv (int v, int repr_lit);

  // Verified Failed-Assumption & Constraint Implication-Graph Core Extraction:
  void trace_marked_trail_to_failed ();
  void analyze_final_lit (int conflict_lit);
  void analyze_final_clause (int confl_cid);
  void analyze_final_constraint ();

  // Verified 14 Remaining Preprocessing, Inprocessing & Local Search Passes:
  void deduplicate_binaries_round ();
  void transred_round ();
  void htr_round ();
  void hbr_probe_round ();
  void backbone_round ();
  void instantiate_round ();
  int shrink_learnt_len (int len);

  void congruence_round ();
  void sweep_round ();
  void condition_round ();
  void cover_round ();
  void factor_round ();
  void elimfast_round ();

  bool check_candidate_phases_sat ();
  bool check_phases_orig_sat ();
  void commit_phases_as_model ();
  int lucky_phases ();
  void warmup_round ();
  int walk_round ();
  void rephase_round ();

  bool flippable_lit (int lit);
  bool flip_lit (int lit);

  void preprocess_full ();
  void inprocess_full ();

  // Verified Incremental CDCL Search + Block-UIP Shrink + Solve Loop:
  void restart_search ();
  void reduce_search ();
  void analyze_with_shrink (int confl_cid);
  int check_assumptions_and_constraint ();
  int decide_search ();
  int solve ();
};

} // namespace CaDiCaL

#endif
