#ifndef _cdcl_kernel_hpp_INCLUDED
#define _cdcl_kernel_hpp_INCLUDED

#include <cstddef>
#include <cstdint>

namespace CaDiCaL {

/*------------------------------------------------------------------------*/
// Standalone, Flat-Arena, Fully BRiCk-Verified CaDiCaL Solver Kernel.
//
// Uses uniform 32-bit `int` flat buffers (Kissat/Satch/IsaSAT arena layout)
// with zero STL containers, zero overloaded subscript operators, zero
// dynamic allocation inside `solve()`, and explicit finite loop bounds:
//   - Core CDCL:
//     1. 2-watched-literal propagation (`propagate`) with blocking literals
//        and cached replacement search positions (`cl_pos`)
//     2. 1-UIP conflict analysis (`analyze`) + recursive/self-subsuming
//        clause minimization + LBD (`glue`) computation
//     3. Non-chronological backtracking (`backtrack`) with phase saving
//     4. Activity/VMTF variable branching (`decide`)
//     5. Luby restarts (`restart`)
//     6. Reason- & tier-preserving learned clause reduction + in-place
//        arena compaction (`reduce_learned`, `compact_clauses`)
//   - Preprocessing & Interleaved Inprocessing (`level == 0`):
//     7. Root unit propagation, deduplication & tautology deletion
//        (`simplify_root_clauses`)
//     8. Binary implication equivalent-literal substitution
//        (`decompose_round`)
//     9. Forward subsumption & self-subsuming resolution (`subsume_round`)
//    10. Failed-literal probing (`probe_round`)
//    11. Clause vivification (`vivify_round`)
//    12. Blocked clause & pure literal elimination (`bce_round`)
//    13. Davis-Putnam bounded variable elimination (`bve_round`)
//   - Witness Stack Model Reconstruction (`extend_model`) restoring total
//     satisfying assignments across all equisatisfiable transformations.
/*------------------------------------------------------------------------*/

static inline int kernel_abs (int lit) {
  if (lit < 0) {
    return -lit;
  }
  return lit;
}

static inline int kernel_lit_index (int lit) {
  if (lit > 0) {
    return 2 * lit - 2;
  }
  return -2 * lit - 1;
}

static inline int kernel_result_code (bool is_unsat) {
  if (is_unsat) {
    return 20;
  }
  return 10;
}

struct CdclKernel {
  int max_var;
  bool unsat;
  int level;
  int trail_sz;
  int propagated;
  int eliminated_vars;

  // Flat clause & literal arena capacities and active counts:
  int num_clauses;
  int clause_cap;
  int num_lits;
  int lits_cap;
  int num_watches;
  int watch_cap;
  int num_occ;

  // Witness stack capacities and active counts:
  int num_ext;
  int ext_cap;
  int num_ext_lits;
  int ext_lits_cap;

  // Search & scheduling state (bounded in [0, 10^9], zero int32 overflow):
  int conflicts;
  int restart_idx;
  int next_restart;
  int next_reduce;
  int next_inprobe;
  int restarts_rem;
  int bump_tick;
  int stamp_counter;

  // Per-literal & per-variable flat `int` buffers:
  int *vals_buf;       // length 2 * max_var + 2: literal truth values {-1, 0, 1}
  int *var_level;      // length max_var + 1: decision level of assigned variable
  int *var_trail;      // length max_var + 1: trail index of assigned variable
  int *var_reason;     // length max_var + 1: implying clause id (-1 if none)
  int *var_phase;      // length max_var + 1: saved polarity {-1, 1}
  int *var_seen;       // length max_var + 1: conflict/pass mark {0, 1}
  int *var_elim_buf;   // length max_var + 1: 1 iff eliminated/substituted
  int *var_activity;   // length max_var + 1: VMTF/activity bump timestamp
  int *lvl_stamp_buf;  // length max_var + 1: LBD stamp buffer
  int *model_vals_buf; // length max_var + 1: reconstructed model {-1, 1}
  int *trail_buf;      // length max_var + 1: assigned true literals stack
  int *control_buf;    // length max_var + 2: trail start per decision level
  int *learnt_buf;     // length max_var + 2: temporary clause buffer

  // Flat clause metadata & literal arena:
  int *cl_off;   // length clause_cap: start offset in `db_lits`
  int *cl_len;   // length clause_cap: clause size (>= 2 when active)
  int *cl_red;   // length clause_cap: 0 = irredundant, 1 = redundant/learned
  int *cl_garb;  // length clause_cap: 0 = active, 1 = garbage
  int *cl_glue;  // length clause_cap: LBD score
  int *cl_pos;   // length clause_cap: cached 2-WL replacement search offset
  int *remap_buf;// length clause_cap: compaction ID remap buffer
  int *db_lits;  // length lits_cap: flat literal storage

  // Flat 2-watched-literal linked lists:
  int *watch_head; // length 2 * max_var + 2: head watch node (-1 if empty)
  int *watch_blit; // length watch_cap: cached blocking literal
  int *watch_cid;  // length watch_cap: watched clause ID
  int *watch_next; // length watch_cap: next watch node (-1 if end)

  // Flat literal-occurrence lists & BVE scratch buffers:
  int *occ_head;   // length 2 * max_var + 2: head occurrence node (-1 if empty)
  int *occ_cid;    // length lits_cap: clause ID of occurrence
  int *occ_next;   // length lits_cap: next occurrence node (< oid, -1 if end)
  int *pos_buf;    // length clause_cap: positive clause IDs for BVE
  int *neg_buf;    // length clause_cap: negative clause IDs for BVE

  // Flat witness reconstruction stack (`extend_model`):
  int *ext_wits;    // length ext_cap: witness literal per entry
  int *ext_offsets; // length ext_cap: start offset in `ext_lits`
  int *ext_sizes;   // length ext_cap: clause length in `ext_lits`
  int *ext_lits;    // length ext_lits_cap: flat witness clause literals

  explicit CdclKernel (int num_vars);
  ~CdclKernel ();

  CdclKernel (const CdclKernel &) = delete;
  CdclKernel &operator= (const CdclKernel &) = delete;

  // Pre-solve ingestion & arena sizing (host setup before `solve()`):
  void grow_clause_cap (int min_cap);
  void grow_lits_cap (int min_cap);
  void grow_ext_cap (int min_entries, int min_lits);
  void add_unit (int lit);
  void add_original_clause (const int *lits, int size);
  void prepare_for_solve ();

  // Verified core query & literal index helpers:
  int abs_lit (int lit);
  int lit_index (int lit);
  int val (int lit);
  bool all_assigned ();
  int model_lit (int idx) const;
  int find_falsified_clause ();

  // Verified trail & activity primitives:
  void bump_var (int v);
  void assign_lit (int lit, int reason_cid);
  void unassign_lit (int lit);
  void backtrack (int new_level);

  // Verified watch, arena compaction & witness reconstruction primitives:
  void add_watch (int lit, int blit, int cid);
  void rebuild_watches ();
  int append_learnt_buf (int len, int red, int glue);
  void compact_clauses (bool drop_all_learnt);
  void drop_redundant_clauses ();
  void push_ext_from_learnt (int wit, int len);
  void extend_model ();

  // Verified preprocessing & interleaved inprocessing passes (`level == 0`):
  void build_irred_occ ();
  void push_ext_clause_cid (int wit, int cid);
  void simplify_root_clauses ();
  void substitute_equiv_var (int v, int repr_lit);
  void decompose_round ();
  void subsume_round ();
  void probe_round ();
  void vivify_round ();
  void bce_round ();
  void bve_round ();
  void preprocess ();
  void inprocess ();

  // Verified core CDCL procedures:
  int propagate ();
  bool lit_redundant (int lit);
  void analyze (int confl_cid);
  int decide ();
  int compute_luby (int idx);
  void restart ();
  void reduce_learned ();

  // Verified end-to-end solver returning 10 (SAT) or 20 (UNSAT):
  int solve ();
};

} // namespace CaDiCaL

#endif
