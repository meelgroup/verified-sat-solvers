#include "incremental_kernel.hpp"

namespace CaDiCaL {

/*------------------------------------------------------------------------*/
// Host-Side Constructor, Destructor & Dynamic Buffer Capacity Management
/*------------------------------------------------------------------------*/

IncrementalKernel::IncrementalKernel (int init_var_cap)
    : k (nullptr), var_cap (init_var_cap > 64 ? init_var_cap : 64),
      perm_unsat (false), assump_conflict (false), assump_level (0),
      num_orig_clauses (0), orig_clause_cap (512), num_orig_lits (0),
      orig_lits_cap (2048), add_buf_len (0), add_buf_taut (false),
      synced_orig_clauses (0), orig_off (nullptr), orig_len (nullptr),
      orig_lits (nullptr), add_buf (nullptr), num_protected (0),
      irred_entailed_flag (true), ext_ent_cap (512), user_var_buf (nullptr),
      frozen_buf (nullptr), prot_buf (nullptr), tainted_buf (nullptr),
      ext_entailed_buf (nullptr), num_assumptions (0), assump_cap (256),
      assump_buf (nullptr), failed_buf (nullptr), has_constraint (false),
      unsat_constraint (false), failed_con_flag (false),
      constrain_build_len (0), constrain_build_taut (false), constrain_sz (0),
      constrain_build_buf (nullptr), constrain_buf (nullptr),
      rephase_count (0), walk_rng (1), next_rephase (1500),
      lit_mark_buf (nullptr), work_buf (nullptr), dom_buf (nullptr),
      best_phase_buf (nullptr), gate_type_buf (nullptr),
      gate_in1_buf (nullptr), gate_in2_buf (nullptr), gate_in3_buf (nullptr) {
  k = new CdclKernel (var_cap);
  int kv = 1;
  while (kv <= var_cap) {
    k->var_elim_buf[kv] = 1;
    kv = kv + 1;
  }
  k->eliminated_vars = var_cap;
  k->grow_ext_cap (ext_ent_cap, 2048);

  orig_off = new int[orig_clause_cap];
  orig_len = new int[orig_clause_cap];
  int i = 0;
  while (i < orig_clause_cap) {
    orig_off[i] = 0;
    orig_len[i] = 0;
    i = i + 1;
  }

  orig_lits = new int[orig_lits_cap];
  int j = 0;
  while (j < orig_lits_cap) {
    orig_lits[j] = 0;
    j = j + 1;
  }

  int v_slots = var_cap + 1;
  int v2_slots = var_cap + 2;
  int lit_slots = 2 * var_cap + 2;

  add_buf = new int[v2_slots];
  constrain_build_buf = new int[v2_slots];
  constrain_buf = new int[v2_slots];
  int b = 0;
  while (b < v2_slots) {
    add_buf[b] = 0;
    constrain_build_buf[b] = 0;
    constrain_buf[b] = 0;
    b = b + 1;
  }

  user_var_buf = new int[v_slots];
  frozen_buf = new int[v_slots];
  prot_buf = new int[v_slots];
  tainted_buf = new int[v_slots];
  dom_buf = new int[v_slots];
  best_phase_buf = new int[v_slots];
  gate_type_buf = new int[v_slots];
  gate_in1_buf = new int[v_slots];
  gate_in2_buf = new int[v_slots];
  gate_in3_buf = new int[v_slots];
  int v = 0;
  while (v < v_slots) {
    user_var_buf[v] = 0;
    frozen_buf[v] = 0;
    prot_buf[v] = 0;
    tainted_buf[v] = 0;
    dom_buf[v] = 0;
    best_phase_buf[v] = -1;
    gate_type_buf[v] = 0;
    gate_in1_buf[v] = 0;
    gate_in2_buf[v] = 0;
    gate_in3_buf[v] = 0;
    v = v + 1;
  }

  ext_entailed_buf = new int[ext_ent_cap];
  int e = 0;
  while (e < ext_ent_cap) {
    ext_entailed_buf[e] = 1;
    e = e + 1;
  }

  assump_buf = new int[assump_cap];
  int a = 0;
  while (a < assump_cap) {
    assump_buf[a] = 0;
    a = a + 1;
  }

  failed_buf = new int[lit_slots];
  lit_mark_buf = new int[lit_slots];
  work_buf = new int[lit_slots];
  int s = 0;
  while (s < lit_slots) {
    failed_buf[s] = 0;
    lit_mark_buf[s] = 0;
    work_buf[s] = 0;
    s = s + 1;
  }
}

IncrementalKernel::~IncrementalKernel () {
  delete k;
  delete[] orig_off;
  delete[] orig_len;
  delete[] orig_lits;
  delete[] add_buf;
  delete[] user_var_buf;
  delete[] frozen_buf;
  delete[] prot_buf;
  delete[] tainted_buf;
  delete[] ext_entailed_buf;
  delete[] assump_buf;
  delete[] failed_buf;
  delete[] constrain_build_buf;
  delete[] constrain_buf;
  delete[] lit_mark_buf;
  delete[] work_buf;
  delete[] dom_buf;
  delete[] best_phase_buf;
  delete[] gate_type_buf;
  delete[] gate_in1_buf;
  delete[] gate_in2_buf;
  delete[] gate_in3_buf;
}

void IncrementalKernel::host_ensure_var_cap (int min_vars) {
  if (min_vars <= var_cap) {
    return;
  }
  int new_cap = var_cap;
  while (new_cap < min_vars) {
    if (new_cap < 4000000) {
      new_cap = 2 * new_cap;
    } else {
      new_cap = min_vars;
    }
  }
  if (new_cap > 10000000) {
    new_cap = 10000000;
  }
  if (new_cap <= var_cap) {
    return;
  }

  int cur_n = k->max_var;
  int new_lit_slots = 2 * new_cap + 2;
  int new_v_slots = new_cap + 1;
  int new_v2_slots = new_cap + 2;

  int *k_vals = new int[new_lit_slots];
  int *k_whead = new int[new_lit_slots];
  int *k_ohead = new int[new_lit_slots];
  int *n_failed = new int[new_lit_slots];
  int *n_lmark = new int[new_lit_slots];
  int *n_work = new int[new_lit_slots];
  int old_lit_slots = 2 * cur_n;
  int s = 0;
  while (s < new_lit_slots) {
    if (s < old_lit_slots) {
      k_vals[s] = k->vals_buf[s];
      k_whead[s] = k->watch_head[s];
      k_ohead[s] = k->occ_head[s];
      n_failed[s] = failed_buf[s];
    } else {
      k_vals[s] = 0;
      k_whead[s] = -1;
      k_ohead[s] = -1;
      n_failed[s] = 0;
    }
    n_lmark[s] = 0;
    n_work[s] = 0;
    s = s + 1;
  }
  delete[] k->vals_buf;
  delete[] k->watch_head;
  delete[] k->occ_head;
  delete[] failed_buf;
  delete[] lit_mark_buf;
  delete[] work_buf;
  k->vals_buf = k_vals;
  k->watch_head = k_whead;
  k->occ_head = k_ohead;
  failed_buf = n_failed;
  lit_mark_buf = n_lmark;
  work_buf = n_work;

  int *k_vlvl = new int[new_v_slots];
  int *k_vtrl = new int[new_v_slots];
  int *k_vrsn = new int[new_v_slots];
  int *k_vphs = new int[new_v_slots];
  int *k_vsn = new int[new_v_slots];
  int *k_velm = new int[new_v_slots];
  int *k_vact = new int[new_v_slots];
  int *k_lstp = new int[new_v_slots];
  int *k_mvls = new int[new_v_slots];
  int *k_trl = new int[new_v_slots];
  int *n_uvar = new int[new_v_slots];
  int *n_frz = new int[new_v_slots];
  int *n_prot = new int[new_v_slots];
  int *n_tnt = new int[new_v_slots];
  int *n_dom = new int[new_v_slots];
  int *n_bphs = new int[new_v_slots];
  int *n_gt = new int[new_v_slots];
  int *n_g1 = new int[new_v_slots];
  int *n_g2 = new int[new_v_slots];
  int *n_g3 = new int[new_v_slots];
  int v = 0;
  while (v < new_v_slots) {
    if (v <= cur_n) {
      k_vlvl[v] = k->var_level[v];
      k_vtrl[v] = k->var_trail[v];
      k_vrsn[v] = k->var_reason[v];
      k_vphs[v] = k->var_phase[v];
      k_vsn[v] = k->var_seen[v];
      k_velm[v] = k->var_elim_buf[v];
      k_vact[v] = k->var_activity[v];
      k_lstp[v] = k->lvl_stamp_buf[v];
      k_mvls[v] = k->model_vals_buf[v];
      k_trl[v] = k->trail_buf[v];
      n_uvar[v] = user_var_buf[v];
      n_frz[v] = frozen_buf[v];
      n_prot[v] = prot_buf[v];
      n_tnt[v] = tainted_buf[v];
      n_bphs[v] = best_phase_buf[v];
    } else {
      k_vlvl[v] = 0;
      k_vtrl[v] = 0;
      k_vrsn[v] = -1;
      k_vphs[v] = -1;
      k_vsn[v] = 0;
      k_velm[v] = 1;
      k_vact[v] = 1;
      k_lstp[v] = 0;
      k_mvls[v] = 1;
      k_trl[v] = 0;
      n_uvar[v] = 0;
      n_frz[v] = 0;
      n_prot[v] = 0;
      n_tnt[v] = 0;
      n_bphs[v] = -1;
    }
    n_dom[v] = 0;
    n_gt[v] = 0;
    n_g1[v] = 0;
    n_g2[v] = 0;
    n_g3[v] = 0;
    v = v + 1;
  }
  delete[] k->var_level;
  delete[] k->var_trail;
  delete[] k->var_reason;
  delete[] k->var_phase;
  delete[] k->var_seen;
  delete[] k->var_elim_buf;
  delete[] k->var_activity;
  delete[] k->lvl_stamp_buf;
  delete[] k->model_vals_buf;
  delete[] k->trail_buf;
  delete[] user_var_buf;
  delete[] frozen_buf;
  delete[] prot_buf;
  delete[] tainted_buf;
  delete[] dom_buf;
  delete[] best_phase_buf;
  delete[] gate_type_buf;
  delete[] gate_in1_buf;
  delete[] gate_in2_buf;
  delete[] gate_in3_buf;
  k->var_level = k_vlvl;
  k->var_trail = k_vtrl;
  k->var_reason = k_vrsn;
  k->var_phase = k_vphs;
  k->var_seen = k_vsn;
  k->var_elim_buf = k_velm;
  k->var_activity = k_vact;
  k->lvl_stamp_buf = k_lstp;
  k->model_vals_buf = k_mvls;
  k->trail_buf = k_trl;
  user_var_buf = n_uvar;
  frozen_buf = n_frz;
  prot_buf = n_prot;
  tainted_buf = n_tnt;
  dom_buf = n_dom;
  best_phase_buf = n_bphs;
  gate_type_buf = n_gt;
  gate_in1_buf = n_g1;
  gate_in2_buf = n_g2;
  gate_in3_buf = n_g3;

  int *k_ctrl = new int[new_v2_slots];
  int *k_lrnt = new int[new_v2_slots];
  int *n_add = new int[new_v2_slots];
  int *n_cbld = new int[new_v2_slots];
  int *n_cbuf = new int[new_v2_slots];
  int old_v2 = var_cap + 2;
  int b = 0;
  while (b < new_v2_slots) {
    if (b < old_v2) {
      k_ctrl[b] = k->control_buf[b];
      k_lrnt[b] = k->learnt_buf[b];
      n_add[b] = add_buf[b];
      n_cbld[b] = constrain_build_buf[b];
      n_cbuf[b] = constrain_buf[b];
    } else {
      k_ctrl[b] = 0;
      k_lrnt[b] = 0;
      n_add[b] = 0;
      n_cbld[b] = 0;
      n_cbuf[b] = 0;
    }
    b = b + 1;
  }
  delete[] k->control_buf;
  delete[] k->learnt_buf;
  delete[] add_buf;
  delete[] constrain_build_buf;
  delete[] constrain_buf;
  k->control_buf = k_ctrl;
  k->learnt_buf = k_lrnt;
  add_buf = n_add;
  constrain_build_buf = n_cbld;
  constrain_buf = n_cbuf;

  k->eliminated_vars = k->eliminated_vars + (new_cap - cur_n);
  k->max_var = new_cap;
  var_cap = new_cap;
}

void IncrementalKernel::host_grow_orig_caps (int min_clauses, int min_lits) {
  if (min_clauses > orig_clause_cap) {
    int nc = orig_clause_cap;
    while (nc < min_clauses) {
      if (nc < 50000000) {
        nc = 2 * nc;
      } else {
        nc = min_clauses;
      }
    }
    int *no = new int[nc];
    int *nl = new int[nc];
    int i = 0;
    while (i < nc) {
      if (i < num_orig_clauses) {
        no[i] = orig_off[i];
        nl[i] = orig_len[i];
      } else {
        no[i] = 0;
        nl[i] = 0;
      }
      i = i + 1;
    }
    delete[] orig_off;
    delete[] orig_len;
    orig_off = no;
    orig_len = nl;
    orig_clause_cap = nc;
  }
  if (min_lits > orig_lits_cap) {
    int nlcap = orig_lits_cap;
    while (nlcap < min_lits) {
      if (nlcap < 200000000) {
        nlcap = 2 * nlcap;
      } else {
        nlcap = min_lits;
      }
    }
    int *nlits = new int[nlcap];
    int j = 0;
    while (j < nlcap) {
      if (j < num_orig_lits) {
        nlits[j] = orig_lits[j];
      } else {
        nlits[j] = 0;
      }
      j = j + 1;
    }
    delete[] orig_lits;
    orig_lits = nlits;
    orig_lits_cap = nlcap;
  }
}

void IncrementalKernel::host_grow_assump_cap (int min_assumps) {
  if (min_assumps <= assump_cap) {
    return;
  }
  int na = assump_cap;
  while (na < min_assumps) {
    na = 2 * na;
  }
  int *nb = new int[na];
  int i = 0;
  while (i < na) {
    if (i < num_assumptions) {
      nb[i] = assump_buf[i];
    } else {
      nb[i] = 0;
    }
    i = i + 1;
  }
  delete[] assump_buf;
  assump_buf = nb;
  assump_cap = na;
}

void IncrementalKernel::host_prepare_arenas () {
  int max_uv = 0;
  int uv = 1;
  while (uv <= k->max_var) {
    if (user_var_buf[uv] != 0) {
      max_uv = uv;
    }
    uv = uv + 1;
  }
  int want_vars = max_uv + 64;
  host_ensure_var_cap (want_vars);
  int n = max_uv + 64;
  int total_cl = k->num_clauses + num_orig_clauses + 4 * n + 8192;
  int reason_cap = 0;
  if (n <= 4096) {
    int n2 = n + 2;
    reason_cap = n2 * n2;
  } else {
    reason_cap = 4096 * n;
  }
  int total_lits = k->num_lits + 2 * num_orig_lits + reason_cap + 65536;
  int want_ext = k->num_ext + 2 * num_orig_clauses + 4 * n + 2048;
  int want_elits = k->num_ext_lits + 2 * num_orig_lits + 4 * n + 8192;
  k->grow_clause_cap (total_cl);
  k->grow_lits_cap (total_lits);
  k->grow_ext_cap (want_ext, want_elits);
  if (k->ext_cap > ext_ent_cap) {
    int ncap = k->ext_cap;
    int *ne = new int[ncap];
    int i = 0;
    while (i < ncap) {
      if (i < k->num_ext) {
        ne[i] = ext_entailed_buf[i];
      } else {
        ne[i] = 1;
      }
      i = i + 1;
    }
    delete[] ext_entailed_buf;
    ext_entailed_buf = ne;
    ext_ent_cap = ncap;
  }
  if (k->restarts_rem < 10000000) {
    k->restarts_rem = 100000000;
  }
}

/*------------------------------------------------------------------------*/
// Group A: Verified Dynamic Variable Activation, Incremental API & Restore
/*------------------------------------------------------------------------*/

void IncrementalKernel::ensure_var (int v) {
  int mv = k->max_var;
  if (v >= 1) {
    if (v <= mv) {
      int one = 1;
      user_var_buf[v] = one;
      tainted_buf[v] = one;
    }
  }
}

void IncrementalKernel::freeze_lit (int lit) {
  if (lit == 0) {
    return;
  }
  int v = k->abs_lit (lit);
  ensure_var (v);
  int mv = k->max_var;
  if (v <= mv) {
    int fc = frozen_buf[v];
    if (fc < 1000000000) {
      int fc1 = fc + 1;
      frozen_buf[v] = fc1;
    }
  }
}

void IncrementalKernel::melt_lit (int lit) {
  if (lit == 0) {
    return;
  }
  int v = k->abs_lit (lit);
  int mv = k->max_var;
  if (v >= 1) {
    if (v <= mv) {
      int fc = frozen_buf[v];
      if (fc > 0) {
        int fc1 = fc - 1;
        frozen_buf[v] = fc1;
      }
    }
  }
}

bool IncrementalKernel::is_frozen (int lit) {
  if (lit == 0) {
    return false;
  }
  int v = k->abs_lit (lit);
  int mv = k->max_var;
  if (v >= 1) {
    if (v <= mv) {
      int fc = frozen_buf[v];
      if (fc > 0) {
        return true;
      }
    }
  }
  return false;
}

void IncrementalKernel::add_lit (int lit) {
  if (lit != 0) {
    int v = k->abs_lit (lit);
    ensure_var (v);
    int mv = k->max_var;
    if (v <= mv) {
      if (!add_buf_taut) {
        bool dup = false;
        int neg_lit = -lit;
        int i = 0;
        while (i < add_buf_len) {
          int prev = add_buf[i];
          if (prev == neg_lit) {
            add_buf_taut = true;
          }
          if (prev == lit) {
            dup = true;
          }
          i = i + 1;
        }
        if (!add_buf_taut) {
          if (!dup) {
            if (add_buf_len <= mv) {
              int idx = add_buf_len;
              add_buf[idx] = lit;
              add_buf_len = idx + 1;
            }
          }
        }
      }
    }
  } else {
    if (!add_buf_taut) {
      if (add_buf_len == 0) {
        int cur_lvl = k->level;
        if (cur_lvl > 0) {
          k->backtrack (0);
          assump_level = 0;
        }
        perm_unsat = true;
        k->unsat = true;
      } else {
        int rem_c = orig_clause_cap - num_orig_clauses;
        int rem_l = orig_lits_cap - num_orig_lits;
        if (rem_c >= 1) {
          if (add_buf_len <= rem_l) {
            int cid = num_orig_clauses;
            int off = num_orig_lits;
            int one = 1;
            orig_off[cid] = off;
            orig_len[cid] = add_buf_len;
            int j = 0;
            while (j < add_buf_len) {
              int clit = add_buf[j];
              int dst = off + j;
              orig_lits[dst] = clit;
              int cv = k->abs_lit (clit);
              tainted_buf[cv] = one;
              j = j + 1;
            }
            num_orig_clauses = cid + 1;
            num_orig_lits = off + add_buf_len;
          }
        }
      }
    }
    add_buf_len = 0;
    add_buf_taut = false;
  }
}

void IncrementalKernel::clear_failed_flags () {
  int mv = k->max_var;
  int two_mv = 2 * mv;
  int lim = two_mv + 2;
  int zero = 0;
  int s = 0;
  while (s < lim) {
    failed_buf[s] = zero;
    s = s + 1;
  }
}

void IncrementalKernel::assume_lit (int lit) {
  if (lit == 0) {
    return;
  }
  int v = k->abs_lit (lit);
  ensure_var (v);
  int mv = k->max_var;
  if (v <= mv) {
    if (num_assumptions < assump_cap) {
      int idx = num_assumptions;
      assump_buf[idx] = lit;
      num_assumptions = idx + 1;
    }
  }
}

void IncrementalKernel::reset_assumptions () {
  clear_failed_flags ();
  num_assumptions = 0;
}

void IncrementalKernel::constrain_lit (int lit) {
  if (has_constraint) {
    has_constraint = false;
    unsat_constraint = false;
    failed_con_flag = false;
    constrain_sz = 0;
  }
  if (lit != 0) {
    int v = k->abs_lit (lit);
    ensure_var (v);
    int mv = k->max_var;
    if (v <= mv) {
      if (!constrain_build_taut) {
        bool dup = false;
        int neg_lit = -lit;
        int i = 0;
        while (i < constrain_build_len) {
          int prev = constrain_build_buf[i];
          if (prev == neg_lit) {
            constrain_build_taut = true;
          }
          if (prev == lit) {
            dup = true;
          }
          i = i + 1;
        }
        if (!constrain_build_taut) {
          if (!dup) {
            if (constrain_build_len <= mv) {
              int idx = constrain_build_len;
              constrain_build_buf[idx] = lit;
              constrain_build_len = idx + 1;
            }
          }
        }
      }
    }
  } else {
    if (!constrain_build_taut) {
      has_constraint = true;
      constrain_sz = constrain_build_len;
      if (constrain_build_len == 0) {
        unsat_constraint = true;
      } else {
        unsat_constraint = false;
        int j = 0;
        while (j < constrain_build_len) {
          int cl = constrain_build_buf[j];
          constrain_buf[j] = cl;
          j = j + 1;
        }
      }
    }
    constrain_build_len = 0;
    constrain_build_taut = false;
  }
}

bool IncrementalKernel::failed_constraint () {
  return failed_con_flag;
}

void IncrementalKernel::reset_constraint () {
  has_constraint = false;
  unsat_constraint = false;
  failed_con_flag = false;
  constrain_sz = 0;
  constrain_build_len = 0;
  constrain_build_taut = false;
}

int IncrementalKernel::val_lit (int lit) {
  if (lit == 0) {
    return 0;
  }
  int v = k->abs_lit (lit);
  int mv = k->max_var;
  if (v > mv) {
    return v;
  }
  int mv_z = k->model_vals_buf[v];
  if (mv_z >= 0) {
    return v;
  }
  int neg_v = -v;
  return neg_v;
}

bool IncrementalKernel::failed_lit (int lit) {
  if (lit == 0) {
    return false;
  }
  int v = k->abs_lit (lit);
  int mv = k->max_var;
  if (v > mv) {
    return false;
  }
  int s = k->lit_index (lit);
  int f = failed_buf[s];
  if (f != 0) {
    return true;
  }
  return false;
}

void IncrementalKernel::assign_root_unit (int lit) {
  if (perm_unsat) {
    return;
  }
  bool ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  int cur = k->val (lit);
  if (cur < 0) {
    perm_unsat = true;
    k->unsat = true;
  } else if (cur == 0) {
    k->assign_lit (lit, -1);
  }
}

void IncrementalKernel::ingest_clause_slice (int src_kind, int off, int len) {
  if (perm_unsat) {
    return;
  }
  bool ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  int rlen = 0;
  int i = 0;
  while (i < len) {
    int pos = off + i;
    int lit = 0;
    if (src_kind == 0) {
      lit = orig_lits[pos];
    } else {
      lit = k->ext_lits[pos];
    }
    int cur = k->val (lit);
    if (cur > 0) {
      return;
    }
    if (cur == 0) {
      bool dup = false;
      int neg_lit = -lit;
      int j = 0;
      // Finalized original clauses already have distinct variables.
      if (src_kind == 0) {
        j = rlen;
      }
      while (j < rlen) {
        int prev = k->learnt_buf[j];
        if (prev == neg_lit) {
          return;
        }
        if (prev == lit) {
          dup = true;
        }
        j = j + 1;
      }
      if (!dup) {
        k->learnt_buf[rlen] = lit;
        rlen = rlen + 1;
      }
    }
    i = i + 1;
  }
  if (rlen == 0) {
    perm_unsat = true;
    k->unsat = true;
    return;
  }
  if (rlen == 1) {
    int zidx = 0;
    int u = k->learnt_buf[zidx];
    assign_root_unit (u);
    return;
  }
  int ccap = k->clause_cap;
  int ncl = k->num_clauses;
  int rem_c = ccap - ncl;
  int lcap = k->lits_cap;
  int nlits = k->num_lits;
  int rem_l = lcap - nlits;
  int wcap = k->watch_cap;
  int nw = k->num_watches;
  int rem_w = wcap - nw;
  if (rem_c >= 1) {
    if (rlen <= rem_l) {
      if (rem_w >= 2) {
        k->append_learnt_buf (rlen, 0, rlen);
      }
    }
  }
}

void IncrementalKernel::push_tagged_ext_cid (int wit, int cid, int ent_flag) {
  int idx = k->num_ext;
  if (idx < ext_ent_cap) {
    ext_entailed_buf[idx] = ent_flag;
  }
  if (ent_flag == 0) {
    irred_entailed_flag = false;
  }
  k->push_ext_clause_cid (wit, cid);
}

void IncrementalKernel::restore_and_sync () {
  int cur_lvl = k->level;
  if (cur_lvl > 0) {
    k->backtrack (0);
  }
  assump_level = 0;
  if (perm_unsat) {
    k->unsat = true;
    return;
  }
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }

  int zero = 0;
  int one = 1;
  int neg_one = -1;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    int fc = frozen_buf[v];
    if (fc > 0) {
      prot_buf[v] = one;
      tainted_buf[v] = one;
    } else {
      prot_buf[v] = zero;
    }
    v = v + 1;
  }

  int ai = 0;
  while (ai < num_assumptions) {
    int alit = assump_buf[ai];
    int av = k->abs_lit (alit);
    prot_buf[av] = one;
    tainted_buf[av] = one;
    ai = ai + 1;
  }

  if (has_constraint) {
    int ci = 0;
    while (ci < constrain_sz) {
      int clit = constrain_buf[ci];
      int cv = k->abs_lit (clit);
      prot_buf[cv] = one;
      tainted_buf[cv] = one;
      ci = ci + 1;
    }
  }

  int pcnt = 0;
  v = 1;
  while (v <= mv) {
    int p = prot_buf[v];
    if (p > 0) {
      pcnt = pcnt + 1;
    }
    v = v + 1;
  }
  num_protected = pcnt;

  int oc = synced_orig_clauses;
  while (oc < num_orig_clauses) {
    int o_off = orig_off[oc];
    int o_len = orig_len[oc];
    int j = 0;
    while (j < o_len) {
      int p = o_off + j;
      int olit = orig_lits[p];
      int ov = k->abs_lit (olit);
      tainted_buf[ov] = one;
      j = j + 1;
    }
    oc = oc + 1;
  }

  // Propagate taint closure across witness stack `k->ext` (SAT'19):
  int next_num = k->num_ext;
  bool non_ent_tainted = false;
  int guard = mv + 1;
  bool changed = true;
  while (changed) {
    if (guard <= 0) {
      changed = false;
    } else {
      guard = guard - 1;
      changed = false;
      int ei = 0;
      while (ei < next_num) {
        int wit = k->ext_wits[ei];
        int wv = k->abs_lit (wit);
        int tw = tainted_buf[wv];
        if (tw != 0) {
          if (ei < ext_ent_cap) {
            int ef = ext_entailed_buf[ei];
            if (ef == 0) {
              non_ent_tainted = true;
            }
          } else {
            non_ent_tainted = true;
          }
          int eoff = k->ext_offsets[ei];
          int esz = k->ext_sizes[ei];
          int j = 0;
          while (j < esz) {
            int p = eoff + j;
            int elit = k->ext_lits[p];
            int ev = k->abs_lit (elit);
            int tev = tainted_buf[ev];
            int uflag = user_var_buf[ev];
            if (uflag == 0) {
              non_ent_tainted = true;
            }
            if (tev == 0) {
              tainted_buf[ev] = one;
              changed = true;
            }
            j = j + 1;
          }
        }
        ei = ei + 1;
      }
    }
  }

  // Compute needed clause/lit slots for in-place restoration + new orig clauses:
  int need_rest_cl = 0;
  int need_rest_lits = 0;
  int ei0 = 0;
  while (ei0 < next_num) {
    int wit = k->ext_wits[ei0];
    int wv = k->abs_lit (wit);
    int tw = tainted_buf[wv];
    if (tw != 0) {
      need_rest_cl = need_rest_cl + 1;
      int esz = k->ext_sizes[ei0];
      need_rest_lits = need_rest_lits + esz;
    }
    ei0 = ei0 + 1;
  }

  int delta_cl = num_orig_clauses - synced_orig_clauses;
  int delta_lits = 0;
  int dc = synced_orig_clauses;
  while (dc < num_orig_clauses) {
    int dlen = orig_len[dc];
    delta_lits = delta_lits + dlen;
    dc = dc + 1;
  }

  bool can_inplace = irred_entailed_flag;
  if (non_ent_tainted) {
    can_inplace = false;
  }
  int tot_need_cl = need_rest_cl + delta_cl;
  int tot_need_lits = need_rest_lits + delta_lits;
  int ccap = k->clause_cap;
  int ncl = k->num_clauses;
  int rem_cl = ccap - ncl;
  int lcap = k->lits_cap;
  int nlits = k->num_lits;
  int rem_lits = lcap - nlits;
  int wcap = k->watch_cap;
  int nw = k->num_watches;
  int rem_w = wcap - nw;
  if (tot_need_cl > 500000000) {
    can_inplace = false;
  } else {
    int tot_need_w = 2 * tot_need_cl;
    if (tot_need_w > rem_w) {
      can_inplace = false;
    }
  }
  if (tot_need_cl > rem_cl) {
    can_inplace = false;
  }
  if (tot_need_lits > rem_lits) {
    can_inplace = false;
  }

  if (can_inplace) {
    // Reactivate all tainted eliminated variables:
    v = 1;
    while (v <= mv) {
      int tv = tainted_buf[v];
      if (tv != 0) {
        int el = k->var_elim_buf[v];
        if (el != 0) {
          k->var_elim_buf[v] = zero;
          int ev_cnt = k->eliminated_vars;
          k->eliminated_vars = ev_cnt - 1;
        }
      }
      v = v + 1;
    }

    // Restore tainted witness clauses & compact untainted witness stack:
    int write_e = 0;
    int read_e = 0;
    while (read_e < next_num) {
      int wit = k->ext_wits[read_e];
      int eoff = k->ext_offsets[read_e];
      int esz = k->ext_sizes[read_e];
      int wv = k->abs_lit (wit);
      int tw = tainted_buf[wv];
      if (tw != 0) {
        ingest_clause_slice (1, eoff, esz);
      } else {
        k->ext_wits[write_e] = wit;
        k->ext_offsets[write_e] = eoff;
        k->ext_sizes[write_e] = esz;
        if (write_e < ext_ent_cap) {
          if (read_e < ext_ent_cap) {
            int ef = ext_entailed_buf[read_e];
            ext_entailed_buf[write_e] = ef;
          }
        }
        write_e = write_e + 1;
      }
      read_e = read_e + 1;
    }
    k->num_ext = write_e;
    if (write_e == 0) {
      k->num_ext_lits = 0;
    }

    // Ingest newly added original clauses `synced_orig_clauses .. num_orig_clauses - 1`:
    int nc = synced_orig_clauses;
    while (nc < num_orig_clauses) {
      int o_off = orig_off[nc];
      int o_len = orig_len[nc];
      ingest_clause_slice (0, o_off, o_len);
      nc = nc + 1;
    }
    synced_orig_clauses = num_orig_clauses;
  } else {
    // Clean reload from cumulative `orig_lits` (preserving phases & activities!):
    int cur_tsz = k->trail_sz;
    while (cur_tsz > 0) {
      int last_idx = cur_tsz - 1;
      int tlit = k->trail_buf[last_idx];
      k->unassign_lit (tlit);
      k->trail_sz = last_idx;
      cur_tsz = last_idx;
    }
    k->propagated = 0;
    k->level = 0;
    k->num_clauses = 0;
    k->num_lits = 0;
    k->num_watches = 0;
    k->num_ext = 0;
    k->num_ext_lits = 0;
    k->eliminated_vars = 0;

    int two_mv = 2 * mv;
    int lim_s = two_mv + 2;
    int s = 0;
    while (s < lim_s) {
      k->watch_head[s] = neg_one;
      s = s + 1;
    }

    int elim_cnt = 0;
    v = 1;
    while (v <= mv) {
      int uv = user_var_buf[v];
      int pv = prot_buf[v];
      if (uv != 0) {
        k->var_elim_buf[v] = zero;
      } else if (pv != 0) {
        k->var_elim_buf[v] = zero;
      } else {
        k->var_elim_buf[v] = one;
        elim_cnt = elim_cnt + 1;
      }
      k->var_level[v] = zero;
      k->var_reason[v] = neg_one;
      v = v + 1;
    }
    k->eliminated_vars = elim_cnt;

    int rc = 0;
    while (rc < num_orig_clauses) {
      int o_off = orig_off[rc];
      int o_len = orig_len[rc];
      ingest_clause_slice (0, o_off, o_len);
      rc = rc + 1;
    }
    synced_orig_clauses = num_orig_clauses;
    irred_entailed_flag = true;
  }

  v = 1;
  while (v <= mv) {
    tainted_buf[v] = zero;
    v = v + 1;
  }

  bool ku_end = k->unsat;
  if (!ku_end) {
    k->rebuild_watches ();
  } else {
    perm_unsat = true;
  }
}

/*------------------------------------------------------------------------*/
// Framing-Exact Root Simplification, Occurrence Lists, Drop & Subst Helpers
/*------------------------------------------------------------------------*/

void IncrementalKernel::simplify_root () {
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  int cur_lvl = k->level;
  if (cur_lvl > 0) {
    k->backtrack (0);
  }
  assump_level = 0;
  int c0 = k->propagate ();
  if (c0 >= 0) {
    k->unsat = true;
    perm_unsat = true;
    return;
  }

  int one = 1;
  bool changed = true;
  int mv = k->max_var;
  int max_rounds = mv + 1;
  int round = 0;
  while (changed) {
    if (round >= max_rounds) {
      changed = false;
    } else {
      round = round + 1;
      changed = false;
      int ncl = k->num_clauses;
      int cid = 0;
      while (cid < ncl) {
        int garb = k->cl_garb[cid];
        if (garb == 0) {
          int off = k->cl_off[cid];
          int len = k->cl_len[cid];
          bool drop_clause = false;
          int write_k = 0;
          int idx_k = 0;
          while (idx_k < len) {
            int src = off + idx_k;
            int lit = k->db_lits[src];
            int lv = k->val (lit);
            if (lv > 0) {
              drop_clause = true;
            } else if (lv == 0) {
              bool dup = false;
              int neg_lit = -lit;
              int m = 0;
              while (m < write_k) {
                int prev_pos = off + m;
                int prev = k->db_lits[prev_pos];
                if (prev == neg_lit) {
                  drop_clause = true;
                }
                if (prev == lit) {
                  dup = true;
                }
                m = m + 1;
              }
              if (!dup) {
                int dst = off + write_k;
                k->db_lits[dst] = lit;
                write_k = write_k + 1;
              }
            }
            idx_k = idx_k + 1;
          }
          if (drop_clause) {
            k->cl_garb[cid] = one;
          } else if (write_k == 0) {
            k->unsat = true;
            perm_unsat = true;
            return;
          } else if (write_k == 1) {
            int u = k->db_lits[off];
            k->cl_garb[cid] = one;
            int uval = k->val (u);
            if (uval < 0) {
              k->unsat = true;
              perm_unsat = true;
              return;
            }
            if (uval == 0) {
              k->assign_lit (u, -1);
              changed = true;
            }
          } else {
            k->cl_len[cid] = write_k;
          }
        }
        cid = cid + 1;
      }
      if (changed) {
        k->rebuild_watches ();
        int c1 = k->propagate ();
        if (c1 >= 0) {
          k->unsat = true;
          perm_unsat = true;
          return;
        }
      }
    }
  }
  k->rebuild_watches ();
}

void IncrementalKernel::build_occ (bool include_red) {
  int mv = k->max_var;
  int slots = 2 * mv;
  int neg_one = -1;
  int s = 0;
  while (s < slots) {
    k->occ_head[s] = neg_one;
    s = s + 1;
  }
  k->num_occ = 0;
  int ncl = k->num_clauses;
  int lcap = k->lits_cap;
  int cid = 0;
  while (cid < ncl) {
    int garb = k->cl_garb[cid];
    if (garb == 0) {
      int red = k->cl_red[cid];
      bool take = include_red;
      if (red == 0) {
        take = true;
      }
      if (take) {
        int off = k->cl_off[cid];
        int len = k->cl_len[cid];
        int idx_k = 0;
        while (idx_k < len) {
          int cur_occ = k->num_occ;
          if (cur_occ < lcap) {
            int pos_idx = off + idx_k;
            int lit = k->db_lits[pos_idx];
            int ls = k->lit_index (lit);
            int prev_head = k->occ_head[ls];
            k->occ_cid[cur_occ] = cid;
            k->occ_next[cur_occ] = prev_head;
            k->occ_head[ls] = cur_occ;
            k->num_occ = cur_occ + 1;
          }
          idx_k = idx_k + 1;
        }
      }
    }
    cid = cid + 1;
  }
}

void IncrementalKernel::drop_redundant () {
  int one = 1;
  int ncl = k->num_clauses;
  int cid = 0;
  while (cid < ncl) {
    int red = k->cl_red[cid];
    if (red != 0) {
      k->cl_garb[cid] = one;
    }
    cid = cid + 1;
  }
}

void IncrementalKernel::subst_equiv (int v, int repr_lit) {
  int zero_idx = 0;
  int one_idx = 1;
  int one = 1;
  int neg_v = -v;
  int neg_repr = -repr_lit;

  int idx0 = k->num_ext;
  int idx1 = idx0 + 1;
  if (idx0 < ext_ent_cap) {
    ext_entailed_buf[idx0] = one;
  }
  if (idx1 < ext_ent_cap) {
    ext_entailed_buf[idx1] = one;
  }

  k->learnt_buf[zero_idx] = v;
  k->learnt_buf[one_idx] = neg_repr;
  k->push_ext_from_learnt (v, 2);

  k->learnt_buf[zero_idx] = neg_v;
  k->learnt_buf[one_idx] = repr_lit;
  k->push_ext_from_learnt (neg_v, 2);

  int ncl = k->num_clauses;
  int cid = 0;
  while (cid < ncl) {
    int garb = k->cl_garb[cid];
    if (garb == 0) {
      int off = k->cl_off[cid];
      int len = k->cl_len[cid];
      int idx_k = 0;
      while (idx_k < len) {
        int pos_idx = off + idx_k;
        int lit = k->db_lits[pos_idx];
        if (lit == v) {
          k->db_lits[pos_idx] = repr_lit;
        } else if (lit == neg_v) {
          k->db_lits[pos_idx] = neg_repr;
        }
        idx_k = idx_k + 1;
      }
    }
    cid = cid + 1;
  }
  k->var_elim_buf[v] = one;
  int ev_cnt = k->eliminated_vars;
  k->eliminated_vars = ev_cnt + 1;
}

/*------------------------------------------------------------------------*/
// Implication-Graph Backward Core Extraction (`analyze_final_*`)
/*------------------------------------------------------------------------*/

void IncrementalKernel::trace_marked_trail_to_failed () {
  int zero = 0;
  int one = 1;
  int idx = k->trail_sz;
  while (idx > 0) {
    idx = idx - 1;
    int tlit = k->trail_buf[idx];
    int tv = k->abs_lit (tlit);
    int sn = k->var_seen[tv];
    if (sn != 0) {
      k->var_seen[tv] = zero;
      int tlvl = k->var_level[tv];
      if (tlvl > 0) {
        int rcid = k->var_reason[tv];
        if (rcid >= 0) {
          int roff = k->cl_off[rcid];
          int rlen = k->cl_len[rcid];
          int j = 0;
          while (j < rlen) {
            int p = roff + j;
            int qlit = k->db_lits[p];
            int qv = k->abs_lit (qlit);
            if (qv != tv) {
              int qlvl = k->var_level[qv];
              if (qlvl > 0) {
                k->var_seen[qv] = one;
              }
            }
            j = j + 1;
          }
        } else {
          int cpos = k->control_buf[tlvl];
          if (idx == cpos) {
            int fslot = k->lit_index (tlit);
            failed_buf[fslot] = one;
          } else {
            int dl = 1;
            while (dl <= tlvl) {
              int dpos = k->control_buf[dl];
              int dlit = k->trail_buf[dpos];
              int fslot = k->lit_index (dlit);
              failed_buf[fslot] = one;
              dl = dl + 1;
            }
          }
        }
      }
    }
  }
}

void IncrementalKernel::analyze_final_lit (int conflict_lit) {
  clear_failed_flags ();
  int one = 1;
  int fslot_a = k->lit_index (conflict_lit);
  failed_buf[fslot_a] = one;
  int cv = k->abs_lit (conflict_lit);
  int clvl = k->var_level[cv];
  if (clvl > 0) {
    k->var_seen[cv] = one;
    trace_marked_trail_to_failed ();
  }
  assump_conflict = true;
}

void IncrementalKernel::analyze_final_clause (int confl_cid) {
  clear_failed_flags ();
  int one = 1;
  int coff = k->cl_off[confl_cid];
  int clen = k->cl_len[confl_cid];
  int j = 0;
  while (j < clen) {
    int p = coff + j;
    int qlit = k->db_lits[p];
    int qv = k->abs_lit (qlit);
    int qlvl = k->var_level[qv];
    if (qlvl > 0) {
      k->var_seen[qv] = one;
    }
    j = j + 1;
  }
  trace_marked_trail_to_failed ();
  assump_conflict = true;
}

void IncrementalKernel::analyze_final_constraint () {
  clear_failed_flags ();
  int one = 1;
  int j = 0;
  while (j < constrain_sz) {
    int clit = constrain_buf[j];
    int cv = k->abs_lit (clit);
    int clvl = k->var_level[cv];
    if (clvl > 0) {
      k->var_seen[cv] = one;
    }
    j = j + 1;
  }
  trace_marked_trail_to_failed ();
  failed_con_flag = true;
  assump_conflict = true;
}

/*------------------------------------------------------------------------*/
// Group B: Equivalence-Preserving Passes & Block-UIP Shrinking (1..7)
/*------------------------------------------------------------------------*/

// Pass 1: Binary Deduplication & Hyper-Unary Resolution (`deduplicate.cpp`)
void IncrementalKernel::deduplicate_binaries_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  build_occ (true);
  int n_occ = k->num_occ;
  int l_cap = k->lits_cap;
  if (n_occ >= l_cap) {
    k->rebuild_watches ();
    return;
  }

  int zero = 0;
  int one = 1;
  int mv = k->max_var;
  int wlim = 2 * mv;
  int v = 1;
  while (v <= mv) {
    bool ku_v = k->unsat;
    if (!ku_v) {
      int el = k->var_elim_buf[v];
      int vv = k->val (v);
      if (el == 0) {
        if (vv == 0) {
          int pass = 0;
          while (pass < 2) {
            int lit = v;
            if (pass == 1) {
              lit = -v;
            }
            int cur_v = k->val (lit);
            if (cur_v == 0) {
              int ls = k->lit_index (lit);
              int oid = k->occ_head[ls];
              int g = n_occ;
              int mk_cnt = 0;
              int unit_found = 0;
              while (oid >= 0) {
                if (g <= 0) {
                  oid = -1;
                } else {
                  g = g - 1;
                  int cid = k->occ_cid[oid];
                  oid = k->occ_next[oid];
                  int garb = k->cl_garb[cid];
                  int len = k->cl_len[cid];
                  if (garb == 0) {
                    if (len == 2) {
                      int off = k->cl_off[cid];
                      int l0 = k->db_lits[off];
                      int off1 = off + 1;
                      int l1 = k->db_lits[off1];
                      int other = l1;
                      if (l1 == lit) {
                        other = l0;
                      }
                      int neg_other = -other;
                      int os = k->lit_index (other);
                      int nos = k->lit_index (neg_other);
                      int prev_m = lit_mark_buf[os];
                      int opp_m = lit_mark_buf[nos];
                      if (prev_m > 0) {
                        int prev_cid = prev_m - 1;
                        int cur_red = k->cl_red[cid];
                        if (cur_red == 0) {
                          k->cl_red[prev_cid] = zero;
                        }
                        k->cl_garb[cid] = one;
                      } else if (opp_m > 0) {
                        unit_found = lit;
                        oid = -1;
                      } else {
                        if (mk_cnt < wlim) {
                          int cid1 = cid + 1;
                          lit_mark_buf[os] = cid1;
                          work_buf[mk_cnt] = os;
                          mk_cnt = mk_cnt + 1;
                        }
                      }
                    }
                  }
                }
              }
              int mi = 0;
              while (mi < mk_cnt) {
                int ms = work_buf[mi];
                lit_mark_buf[ms] = zero;
                mi = mi + 1;
              }
              if (unit_found != 0) {
                assign_root_unit (unit_found);
                simplify_root ();
                bool ku_u = k->unsat;
                if (ku_u) {
                  perm_unsat = true;
                  return;
                }
                build_occ (true);
                n_occ = k->num_occ;
                int lcap2 = k->lits_cap;
                if (n_occ >= lcap2) {
                  k->rebuild_watches ();
                  return;
                }
              }
            }
            pass = pass + 1;
          }
        }
      }
    }
    v = v + 1;
  }
  k->rebuild_watches ();
}

// Pass 2: Binary Implication Graph Transitive Reduction (`transred.cpp`)
void IncrementalKernel::transred_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  build_occ (true);
  int n_occ = k->num_occ;
  int lcap0 = k->lits_cap;
  if (n_occ >= lcap0) {
    k->rebuild_watches ();
    return;
  }

  int zero = 0;
  int one = 1;
  int mv = k->max_var;
  int qlim = 2 * mv;
  int budget = 4000;
  int nc = k->num_clauses;
  int cid = 0;
  while (cid < nc) {
    bool ku_c = k->unsat;
    if (budget <= 0) {
      cid = nc;
    } else if (ku_c) {
      cid = nc;
    } else {
      int garb = k->cl_garb[cid];
      int len = k->cl_len[cid];
      if (garb == 0) {
        if (len == 2) {
          int off = k->cl_off[cid];
          int l0 = k->db_lits[off];
          int off1 = off + 1;
          int l1 = k->db_lits[off1];
          int v0 = k->val (l0);
          int v1 = k->val (l1);
          if (v0 == 0) {
            if (v1 == 0) {
              int src = -l0;
              int dst = l1;
              int c_red = k->cl_red[cid];
              int src_s = k->lit_index (src);
              int zidx = 0;
              lit_mark_buf[src_s] = one;
              work_buf[zidx] = src;
              int q_head = 0;
              int q_tail = 1;
              bool transitive = false;
              bool failed_src = false;

              while (q_head < q_tail) {
                if (transitive) {
                  q_head = q_tail;
                } else if (failed_src) {
                  q_head = q_tail;
                } else if (budget <= 0) {
                  q_head = q_tail;
                } else {
                  int u = work_buf[q_head];
                  q_head = q_head + 1;
                  budget = budget - 1;
                  int neg_u = -u;
                  int nu_s = k->lit_index (neg_u);
                  int oid = k->occ_head[nu_s];
                  int g = n_occ;
                  while (oid >= 0) {
                    if (g <= 0) {
                      oid = -1;
                    } else if (transitive) {
                      oid = -1;
                    } else if (failed_src) {
                      oid = -1;
                    } else {
                      g = g - 1;
                      int d = k->occ_cid[oid];
                      oid = k->occ_next[oid];
                      if (d != cid) {
                        int dg = k->cl_garb[d];
                        int dlen = k->cl_len[d];
                        int dred = k->cl_red[d];
                        bool allow_d = true;
                        if (dg != 0) {
                          allow_d = false;
                        }
                        if (dlen != 2) {
                          allow_d = false;
                        }
                        if (c_red == 0) {
                          if (dred != 0) {
                            allow_d = false;
                          }
                        }
                        if (allow_d) {
                          int doff = k->cl_off[d];
                          int dl0 = k->db_lits[doff];
                          int doff1 = doff + 1;
                          int dl1 = k->db_lits[doff1];
                          int other = dl1;
                          if (dl1 == neg_u) {
                            other = dl0;
                          }
                          if (other == dst) {
                            transitive = true;
                          } else {
                            int neg_other = -other;
                            int os = k->lit_index (other);
                            int nos = k->lit_index (neg_other);
                            int mo = lit_mark_buf[os];
                            int mno = lit_mark_buf[nos];
                            if (mno != 0) {
                              failed_src = true;
                            } else if (mo == 0) {
                              if (q_tail < qlim) {
                                lit_mark_buf[os] = one;
                                work_buf[q_tail] = other;
                                q_tail = q_tail + 1;
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }

              int qi = 0;
              while (qi < q_tail) {
                int ql = work_buf[qi];
                int qs = k->lit_index (ql);
                lit_mark_buf[qs] = zero;
                qi = qi + 1;
              }

              if (transitive) {
                k->cl_garb[cid] = one;
              } else if (failed_src) {
                int unit_l = -src;
                assign_root_unit (unit_l);
                simplify_root ();
                bool ku_f = k->unsat;
                if (ku_f) {
                  perm_unsat = true;
                  return;
                }
                build_occ (true);
                n_occ = k->num_occ;
                int lcap2 = k->lits_cap;
                if (n_occ >= lcap2) {
                  k->rebuild_watches ();
                  return;
                }
              }
            }
          }
        }
      }
      cid = cid + 1;
    }
  }
  k->rebuild_watches ();
}

// Pass 3: Hyper-Ternary Resolution (`ternary.cpp`)
void IncrementalKernel::htr_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  int ccap0 = k->clause_cap;
  if (ccap0 < 8) {
    k->rebuild_watches ();
    return;
  }
  build_occ (true);
  int n_occ = k->num_occ;
  int l_cap = k->lits_cap;
  if (n_occ >= l_cap) {
    k->rebuild_watches ();
    return;
  }

  int one = 1;
  int htr_budget = 256;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    if (htr_budget <= 0) {
      v = mv + 1;
    } else {
      int el = k->var_elim_buf[v];
      int vv = k->val (v);
      if (el == 0) {
        if (vv == 0) {
          int neg_v = -v;
          int ps = k->lit_index (v);
          int ns = k->lit_index (neg_v);
          int p_oid = k->occ_head[ps];
          int pg = n_occ;
          int p_cnt = 0;
          while (p_oid >= 0) {
            if (pg <= 0) {
              p_oid = -1;
            } else {
              pg = pg - 1;
              int c = k->occ_cid[p_oid];
              p_oid = k->occ_next[p_oid];
              int cg = k->cl_garb[c];
              int clen = k->cl_len[c];
              if (cg == 0) {
                if (clen == 3) {
                  if (p_cnt < 8) {
                    k->pos_buf[p_cnt] = c;
                    p_cnt = p_cnt + 1;
                  }
                }
              }
            }
          }

          int n_oid = k->occ_head[ns];
          int ng = n_occ;
          int n_cnt = 0;
          while (n_oid >= 0) {
            if (ng <= 0) {
              n_oid = -1;
            } else {
              ng = ng - 1;
              int d = k->occ_cid[n_oid];
              n_oid = k->occ_next[n_oid];
              int dg = k->cl_garb[d];
              int dlen = k->cl_len[d];
              if (dg == 0) {
                if (dlen == 3) {
                  if (n_cnt < 8) {
                    k->neg_buf[n_cnt] = d;
                    n_cnt = n_cnt + 1;
                  }
                }
              }
            }
          }

          int pi = 0;
          while (pi < p_cnt) {
            int c = k->pos_buf[pi];
            int cg = k->cl_garb[c];
            if (cg == 0) {
              int coff = k->cl_off[c];
              int ni = 0;
              while (ni < n_cnt) {
                if (htr_budget <= 0) {
                  ni = n_cnt;
                } else {
                  int d = k->neg_buf[ni];
                  int dg = k->cl_garb[d];
                  int cg_now = k->cl_garb[c];
                  if (cg_now == 0) {
                    if (dg == 0) {
                      htr_budget = htr_budget - 1;
                      int doff = k->cl_off[d];
                      int rlen = 0;
                      bool taut = false;
                      int kc = 0;
                      while (kc < 3) {
                        int pc = coff + kc;
                        int lc = k->db_lits[pc];
                        if (lc != v) {
                          k->learnt_buf[rlen] = lc;
                          rlen = rlen + 1;
                        }
                        kc = kc + 1;
                      }
                      int kd = 0;
                      while (kd < 3) {
                        int pd = doff + kd;
                        int ld = k->db_lits[pd];
                        if (ld != neg_v) {
                          bool dup = false;
                          int neg_ld = -ld;
                          int m = 0;
                          while (m < rlen) {
                            int prev = k->learnt_buf[m];
                            if (prev == neg_ld) {
                              taut = true;
                            }
                            if (prev == ld) {
                              dup = true;
                            }
                            m = m + 1;
                          }
                          if (!taut) {
                            if (!dup) {
                              k->learnt_buf[rlen] = ld;
                              rlen = rlen + 1;
                            }
                          }
                        }
                        kd = kd + 1;
                      }

                      if (!taut) {
                        int ccap = k->clause_cap;
                        int ncl = k->num_clauses;
                        int rem_c = ccap - ncl;
                        int lcap = k->lits_cap;
                        int nlits = k->num_lits;
                        int rem_l = lcap - nlits;
                        int wcap = k->watch_cap;
                        int nw = k->num_watches;
                        int rem_w = wcap - nw;
                        if (rlen == 2) {
                          if (rem_c >= 1) {
                            if (rem_l >= 2) {
                              if (rem_w >= 2) {
                                int cred = k->cl_red[c];
                                int dred = k->cl_red[d];
                                int r_red = 0;
                                if (cred != 0) {
                                  r_red = 1;
                                }
                                if (dred != 0) {
                                  r_red = 1;
                                }
                                k->append_learnt_buf (2, r_red, 2);
                                if (r_red == 0) {
                                  k->cl_garb[c] = one;
                                  k->cl_garb[d] = one;
                                }
                              }
                            }
                          }
                        } else if (rlen == 3) {
                          if (rem_c >= 1) {
                            if (rem_l >= 3) {
                              if (rem_w >= 2) {
                                k->append_learnt_buf (3, 1, 3);
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                  ni = ni + 1;
                }
              }
            }
            pi = pi + 1;
          }
        }
      }
      v = v + 1;
    }
  }
  k->rebuild_watches ();
}

// Pass 4: Dominator Probing & Hyper-Binary Resolution (`probe.cpp`)
void IncrementalKernel::hbr_probe_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }

  int zero = 0;
  int mv = k->max_var;
  int budget = 128;
  int v = 1;
  while (v <= mv) {
    bool ku_v = k->unsat;
    if (budget <= 0) {
      v = mv + 1;
    } else if (ku_v) {
      v = mv + 1;
    } else {
      int el = k->var_elim_buf[v];
      int vv = k->val (v);
      if (el == 0) {
        if (vv == 0) {
          budget = budget - 1;
          int pass = 0;
          while (pass < 2) {
            int cur_vv = k->val (v);
            bool ku_p = k->unsat;
            if (cur_vv == 0) {
              if (!ku_p) {
                int plit = v;
                if (pass == 1) {
                  plit = -v;
                }
                int base_tsz = k->trail_sz;
                int idx1 = 1;
                k->level = 1;
                k->control_buf[idx1] = base_tsz;
                k->assign_lit (plit, -1);
                int confl = k->propagate ();
                if (confl >= 0) {
                  k->backtrack (0);
                  int unit_lit = -plit;
                  assign_root_unit (unit_lit);
                  simplify_root ();
                  bool ku_f = k->unsat;
                  if (ku_f) {
                    perm_unsat = true;
                    return;
                  }
                } else {
                  // Compute immediate/root dominators on level-1 trail & emit HBRs:
                  int pv = k->abs_lit (plit);
                  dom_buf[pv] = plit;
                  int hbr_cnt = 0;
                  int hbr_lim = mv;
                  if (hbr_lim > 16) {
                    hbr_lim = 16;
                  }
                  int ti = base_tsz + 1;
                  int end_tsz = k->trail_sz;
                  while (ti < end_tsz) {
                    int ulit = k->trail_buf[ti];
                    int uv = k->abs_lit (ulit);
                    int rcid = k->var_reason[uv];
                    int dom_u = plit;
                    if (rcid >= 0) {
                      int roff = k->cl_off[rcid];
                      int rlen = k->cl_len[rcid];
                      if (rlen == 2) {
                        int rl0 = k->db_lits[roff];
                        int roff1 = roff + 1;
                        int rl1 = k->db_lits[roff1];
                        int other = rl0;
                        if (rl0 == ulit) {
                          other = rl1;
                        }
                        int ov = k->abs_lit (other);
                        int olvl = k->var_level[ov];
                        if (olvl == 1) {
                          dom_u = dom_buf[ov];
                        }
                      } else {
                        int common_dom = 0;
                        bool same_dom = true;
                        int j = 0;
                        while (j < rlen) {
                          int p = roff + j;
                          int qlit = k->db_lits[p];
                          if (qlit != ulit) {
                            int qv = k->abs_lit (qlit);
                            int qlvl = k->var_level[qv];
                            if (qlvl == 1) {
                              int dq = dom_buf[qv];
                              if (common_dom == 0) {
                                common_dom = dq;
                              } else if (common_dom != dq) {
                                same_dom = false;
                              }
                            }
                          }
                          j = j + 1;
                        }
                        if (same_dom) {
                          if (common_dom != 0) {
                            dom_u = common_dom;
                            if (hbr_cnt < hbr_lim) {
                              int idx0 = 2 * hbr_cnt;
                              int idx_odd = idx0 + 1;
                              int neg_dom = -common_dom;
                              work_buf[idx0] = neg_dom;
                              work_buf[idx_odd] = ulit;
                              hbr_cnt = hbr_cnt + 1;
                            }
                          }
                        }
                      }
                    }
                    dom_buf[uv] = dom_u;
                    ti = ti + 1;
                  }

                  int cl_i = base_tsz;
                  while (cl_i < end_tsz) {
                    int cl_lit = k->trail_buf[cl_i];
                    int cl_v = k->abs_lit (cl_lit);
                    dom_buf[cl_v] = zero;
                    cl_i = cl_i + 1;
                  }

                  k->backtrack (0);

                  // Emit discovered hyper-binary resolvents `[-dom, ulit]` at level 0:
                  int hi = 0;
                  while (hi < hbr_cnt) {
                    int idx0 = 2 * hi;
                    int idx_odd = idx0 + 1;
                    int hl0 = work_buf[idx0];
                    int hl1 = work_buf[idx_odd];
                    int hv0 = k->abs_lit (hl0);
                    int hv1 = k->abs_lit (hl1);
                    if (hv0 != hv1) {
                      int val0 = k->val (hl0);
                      int val1 = k->val (hl1);
                      if (val0 == 0) {
                        if (val1 == 0) {
                          int ccap = k->clause_cap;
                          int ncl = k->num_clauses;
                          int rem_c = ccap - ncl;
                          int lcap = k->lits_cap;
                          int nlits = k->num_lits;
                          int rem_l = lcap - nlits;
                          int wcap = k->watch_cap;
                          int nw = k->num_watches;
                          int rem_w = wcap - nw;
                          if (rem_c >= 1) {
                            if (rem_l >= 2) {
                              if (rem_w >= 2) {
                                int z0 = 0;
                                int z1 = 1;
                                k->learnt_buf[z0] = hl0;
                                k->learnt_buf[z1] = hl1;
                                k->append_learnt_buf (2, 1, 2);
                              }
                            }
                          }
                        }
                      }
                    }
                    hi = hi + 1;
                  }
                }
              }
            }
            pass = pass + 1;
          }
        }
      }
      v = v + 1;
    }
  }
}

// Pass 5: Backbone Computation (`backbone.cpp`)
void IncrementalKernel::backbone_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }

  int zero = 0;
  int one = 1;
  int mv = k->max_var;
  int budget = 128;
  int v = 1;
  while (v <= mv) {
    int neg_v = -v;
    int s0 = k->lit_index (v);
    int s1 = k->lit_index (neg_v);
    lit_mark_buf[s0] = one;
    lit_mark_buf[s1] = one;
    v = v + 1;
  }

  v = 1;
  while (v <= mv) {
    bool ku_v = k->unsat;
    if (budget <= 0) {
      v = mv + 1;
    } else if (ku_v) {
      v = mv + 1;
    } else {
      int el = k->var_elim_buf[v];
      int vv = k->val (v);
      if (el == 0) {
        if (vv == 0) {
          int ph = k->var_phase[v];
          int cand = -v;
          if (ph >= 0) {
            cand = v;
          }
          int cs = k->lit_index (cand);
          int cm = lit_mark_buf[cs];
          if (cm != 0) {
            budget = budget - 1;
            int neg_cand = -cand;
            int base_tsz = k->trail_sz;
            int idx1 = 1;
            k->level = 1;
            k->control_buf[idx1] = base_tsz;
            k->assign_lit (neg_cand, -1);
            int confl = k->propagate ();
            if (confl >= 0) {
              k->backtrack (0);
              assign_root_unit (cand);
              simplify_root ();
              bool ku_f = k->unsat;
              if (ku_f) {
                int clr = 1;
                while (clr <= mv) {
                  int neg_clr = -clr;
                  int c0 = k->lit_index (clr);
                  int c1 = k->lit_index (neg_clr);
                  lit_mark_buf[c0] = zero;
                  lit_mark_buf[c1] = zero;
                  clr = clr + 1;
                }
                perm_unsat = true;
                return;
              }
            } else {
              bool all_asgn = k->all_assigned ();
              if (all_asgn) {
                int bad = k->find_falsified_clause ();
                if (bad < 0) {
                  int ti = base_tsz;
                  int end_tsz = k->trail_sz;
                  while (ti < end_tsz) {
                    int tlit = k->trail_buf[ti];
                    int neg_tlit = -tlit;
                    int opp_s = k->lit_index (neg_tlit);
                    lit_mark_buf[opp_s] = zero;
                    ti = ti + 1;
                  }
                }
              }
              k->backtrack (0);
            }
          }
        }
      }
      v = v + 1;
    }
  }

  v = 1;
  while (v <= mv) {
    int neg_v = -v;
    int s0 = k->lit_index (v);
    int s1 = k->lit_index (neg_v);
    lit_mark_buf[s0] = zero;
    lit_mark_buf[s1] = zero;
    v = v + 1;
  }
}

// Pass 6: Variable Instantiation Strengthening (`instantiate.cpp`)
void IncrementalKernel::instantiate_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }

  int two = 2;
  int budget = 128;
  int nc = k->num_clauses;
  int cid = 0;
  while (cid < nc) {
    bool ku_c = k->unsat;
    if (budget <= 0) {
      cid = nc;
    } else if (ku_c) {
      cid = nc;
    } else {
      int garb = k->cl_garb[cid];
      int len = k->cl_len[cid];
      if (garb == 0) {
        if (len >= 3) {
          if (len <= 8) {
            int off = k->cl_off[cid];
            bool strengthened = false;
            int idx = 0;
            while (idx < len) {
              if (strengthened) {
                idx = len;
              } else if (budget <= 0) {
                idx = len;
              } else {
                int pos_i = off + idx;
                int cand_lit = k->db_lits[pos_i];
                int cv = k->val (cand_lit);
                if (cv == 0) {
                  budget = budget - 1;
                  int base_tsz = k->trail_sz;
                  int idx1 = 1;
                  k->level = 1;
                  k->control_buf[idx1] = base_tsz;
                  k->assign_lit (cand_lit, -1);

                  bool pre_confl = false;
                  int j = 0;
                  while (j < len) {
                    if (j != idx) {
                      int pos_j = off + j;
                      int other = k->db_lits[pos_j];
                      int ov = k->val (other);
                      if (ov > 0) {
                        pre_confl = true;
                      } else if (ov == 0) {
                        int neg_other = -other;
                        k->assign_lit (neg_other, -1);
                      }
                    }
                    j = j + 1;
                  }

                  bool inst_unsat = pre_confl;
                  if (!inst_unsat) {
                    int confl = k->propagate ();
                    if (confl >= 0) {
                      inst_unsat = true;
                    }
                  }
                  k->backtrack (0);

                  if (inst_unsat) {
                    bool skipped = false;
                    int w = 0;
                    int r = 0;
                    while (r < len) {
                      int src_p = off + r;
                      int keep_l = k->db_lits[src_p];
                      bool do_skip = false;
                      if (!skipped) {
                        if (keep_l == cand_lit) {
                          do_skip = true;
                        }
                      }
                      if (do_skip) {
                        skipped = true;
                      } else {
                        int dst_p = off + w;
                        k->db_lits[dst_p] = keep_l;
                        w = w + 1;
                      }
                      r = r + 1;
                    }
                    k->cl_len[cid] = w;
                    k->cl_pos[cid] = two;
                    k->rebuild_watches ();
                    strengthened = true;
                  }
                }
                idx = idx + 1;
              }
            }
          }
        }
      }
      cid = cid + 1;
    }
  }
}

// Pass 7: Block-Level UIP Conflict Clause Shrinking (`shrink.cpp`)
int IncrementalKernel::shrink_learnt_len (int len) {
  if (len <= 2) {
    return len;
  }
  int zero = 0;
  int one = 1;
  int two = 2;
  int cur_len = len;
  int mv = k->max_var;
  int wlim = 2 * mv;

  int scan_i = 1;
  while (scan_i < cur_len) {
    int seed_lit = k->learnt_buf[scan_i];
    int seed_v = k->abs_lit (seed_lit);
    int blevel = k->var_level[seed_v];
    int block_cnt = 0;
    int max_tpos = -1;
    if (blevel > 0) {
      int j = 1;
      while (j < cur_len) {
        int jlit = k->learnt_buf[j];
        int jv = k->abs_lit (jlit);
        int jlvl = k->var_level[jv];
        if (jlvl == blevel) {
          block_cnt = block_cnt + 1;
          int jt = k->var_trail[jv];
          if (jt > max_tpos) {
            max_tpos = jt;
          }
        }
        j = j + 1;
      }
    }

    if (block_cnt >= 2) {
      int open = 0;
      int m_cnt = 0;
      int j = 1;
      while (j < cur_len) {
        int jlit = k->learnt_buf[j];
        int jv = k->abs_lit (jlit);
        int jlvl = k->var_level[jv];
        if (jlvl == blevel) {
          dom_buf[jv] = two;
          open = open + 1;
        } else {
          dom_buf[jv] = one;
        }
        work_buf[m_cnt] = jv;
        m_cnt = m_cnt + 1;
        j = j + 1;
      }

      bool failed = false;
      int uip_true = 0;
      int tidx = max_tpos + 1;
      int min_tpos = k->control_buf[blevel];
      while (tidx > min_tpos) {
        if (failed) {
          tidx = min_tpos;
        } else if (uip_true != 0) {
          tidx = min_tpos;
        } else {
          tidx = tidx - 1;
          int tlit = k->trail_buf[tidx];
          int tv = k->abs_lit (tlit);
          int dm = dom_buf[tv];
          if (dm == 2) {
            if (open == 1) {
              uip_true = tlit;
            } else {
              int rcid = k->var_reason[tv];
              if (rcid < 0) {
                failed = true;
              } else {
                open = open - 1;
                dom_buf[tv] = zero;
                int roff = k->cl_off[rcid];
                int rlen = k->cl_len[rcid];
                int rk = 0;
                while (rk < rlen) {
                  int rp = roff + rk;
                  int qlit = k->db_lits[rp];
                  int qv = k->abs_lit (qlit);
                  if (qv != tv) {
                    int qlvl = k->var_level[qv];
                    if (qlvl > 0) {
                      if (qlvl == blevel) {
                        int qm = dom_buf[qv];
                        if (qm != 2) {
                          if (m_cnt < wlim) {
                            dom_buf[qv] = two;
                            open = open + 1;
                            work_buf[m_cnt] = qv;
                            m_cnt = m_cnt + 1;
                          } else {
                            failed = true;
                          }
                        }
                      } else {
                        int qm = dom_buf[qv];
                        if (qm == 0) {
                          failed = true;
                        }
                      }
                    }
                  }
                  rk = rk + 1;
                }
              }
            }
          }
        }
      }

      int ci = 0;
      while (ci < m_cnt) {
        int cv = work_buf[ci];
        dom_buf[cv] = zero;
        ci = ci + 1;
      }

      if (!failed) {
        if (uip_true != 0) {
          int neg_uip = -uip_true;
          int w = 1;
          bool placed = false;
          int r = 1;
          while (r < cur_len) {
            int rlit = k->learnt_buf[r];
            int rv = k->abs_lit (rlit);
            int rlvl = k->var_level[rv];
            if (rlvl == blevel) {
              if (!placed) {
                k->learnt_buf[w] = neg_uip;
                w = w + 1;
                placed = true;
              }
            } else {
              k->learnt_buf[w] = rlit;
              w = w + 1;
            }
            r = r + 1;
          }
          cur_len = w;
        }
      }
    }
    scan_i = scan_i + 1;
  }
  return cur_len;
}

/*------------------------------------------------------------------------*/
// Group C: Gate Congruence, Sweeping, GBCE, CCE, BVA, & Fast BVE (8..13)
/*------------------------------------------------------------------------*/

// Pass 8: 2-Input AND Gate Extraction & Congruence Closure (`gates.cpp`, `congruence.cpp`)
void IncrementalKernel::congruence_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  build_occ (false);
  int n_occ = k->num_occ;
  int lcap0 = k->lits_cap;
  if (n_occ >= lcap0) {
    k->rebuild_watches ();
    return;
  }

  int zero = 0;
  int one = 1;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    gate_type_buf[v] = zero;
    gate_in1_buf[v] = zero;
    gate_in2_buf[v] = zero;
    gate_in3_buf[v] = zero;
    v = v + 1;
  }

  // Extract 2-input AND gates (`v <-> a /\ b`: `[v, -a, -b]`, `[-v, a]`, `[-v, b]`):
  v = 1;
  while (v <= mv) {
    int el = k->var_elim_buf[v];
    int vv = k->val (v);
    if (el == 0) {
      if (vv == 0) {
        int neg_v = -v;
        int ps = k->lit_index (v);
        int ns = k->lit_index (neg_v);
        int p_oid = k->occ_head[ps];
        int pg = n_occ;
        while (p_oid >= 0) {
          int cur_gt = gate_type_buf[v];
          if (pg <= 0) {
            p_oid = -1;
          } else if (cur_gt != 0) {
            p_oid = -1;
          } else {
            pg = pg - 1;
            int c = k->occ_cid[p_oid];
            p_oid = k->occ_next[p_oid];
            int cg = k->cl_garb[c];
            int clen = k->cl_len[c];
            if (cg == 0) {
              if (clen == 3) {
                int coff = k->cl_off[c];
                int x0 = k->db_lits[coff];
                int coff1 = coff + 1;
                int x1 = k->db_lits[coff1];
                int coff2 = coff + 2;
                int x2 = k->db_lits[coff2];
                int na = 0;
                int nb = 0;
                if (x0 == v) {
                  na = x1;
                  nb = x2;
                } else if (x1 == v) {
                  na = x0;
                  nb = x2;
                } else if (x2 == v) {
                  na = x0;
                  nb = x1;
                }
                int a = -na;
                int b = -nb;
                if (a != 0) {
                  if (b != 0) {
                    if (a != b) {
                      bool found_a = false;
                      bool found_b = false;
                      int n_oid = k->occ_head[ns];
                      int ng = n_occ;
                      while (n_oid >= 0) {
                        if (ng <= 0) {
                          n_oid = -1;
                        } else {
                          ng = ng - 1;
                          int d = k->occ_cid[n_oid];
                          n_oid = k->occ_next[n_oid];
                          int dg = k->cl_garb[d];
                          int dlen = k->cl_len[d];
                          if (dg == 0) {
                            if (dlen == 2) {
                              int doff = k->cl_off[d];
                              int dl0 = k->db_lits[doff];
                              int doff1 = doff + 1;
                              int dl1 = k->db_lits[doff1];
                              int other = dl1;
                              if (dl1 == neg_v) {
                                other = dl0;
                              }
                              if (other == a) {
                                found_a = true;
                              }
                              if (other == b) {
                                found_b = true;
                              }
                            }
                          }
                        }
                      }
                      if (found_a) {
                        if (found_b) {
                          int in1 = a;
                          int in2 = b;
                          if (in2 < in1) {
                            in1 = b;
                            in2 = a;
                          }
                          gate_type_buf[v] = one;
                          gate_in1_buf[v] = in1;
                          gate_in2_buf[v] = in2;
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    v = v + 1;
  }

  // Congruence closure: substitute non-protected congruent gate outputs!
  int u = 1;
  while (u <= mv) {
    int gt_u = gate_type_buf[u];
    int el_u = k->var_elim_buf[u];
    int vu = k->val (u);
    int pu = prot_buf[u];
    if (gt_u == 1) {
      if (el_u == 0) {
        if (vu == 0) {
          if (pu == 0) {
            int in1_u = gate_in1_buf[u];
            int in2_u = gate_in2_buf[u];
            int vin1 = k->abs_lit (in1_u);
            int vin2 = k->abs_lit (in2_u);
            int el_in1 = k->var_elim_buf[vin1];
            int el_in2 = k->var_elim_buf[vin2];
            if (el_in1 == 0) {
              if (el_in2 == 0) {
                int w = 1;
                while (w < u) {
                  int gt_w = gate_type_buf[w];
                  int el_w = k->var_elim_buf[w];
                  int vw = k->val (w);
                  if (gt_w == 1) {
                    if (el_w == 0) {
                      if (vw == 0) {
                        int in1_w = gate_in1_buf[w];
                        int in2_w = gate_in2_buf[w];
                        if (in1_u == in1_w) {
                          if (in2_u == in2_w) {
                            int ecap = k->ext_cap;
                            int next_e = k->num_ext;
                            int rem_e = ecap - next_e;
                            int rem_ee = ext_ent_cap - next_e;
                            int elcap = k->ext_lits_cap;
                            int nelits = k->num_ext_lits;
                            int rem_el = elcap - nelits;
                            if (rem_e >= 2) {
                              if (rem_ee >= 2) {
                                if (rem_el >= 4) {
                                  subst_equiv (u, w);
                                  w = u;
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                  w = w + 1;
                }
              }
            }
          }
        }
      }
    }
    u = u + 1;
  }

  simplify_root ();
  bool ku_end = k->unsat;
  if (ku_end) {
    perm_unsat = true;
    return;
  }
  k->rebuild_watches ();
}

// Pass 9: Cone-of-Influence Miter SAT Sweeping (`sweep.cpp`)
void IncrementalKernel::sweep_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }

  int idx1 = 1;
  int idx2 = 2;
  int mv = k->max_var;
  int budget = 64;
  int u = 1;
  while (u <= mv) {
    bool ku_u = k->unsat;
    if (budget <= 0) {
      u = mv + 1;
    } else if (ku_u) {
      u = mv + 1;
    } else {
      int el_u = k->var_elim_buf[u];
      int val_u = k->val (u);
      int prot_u = prot_buf[u];
      if (el_u == 0) {
        if (val_u == 0) {
          if (prot_u == 0) {
            int w = 1;
            while (w < u) {
              int cur_el_u = k->var_elim_buf[u];
              int cur_val_u = k->val (u);
              if (budget <= 0) {
                w = u;
              } else if (cur_el_u != 0) {
                w = u;
              } else if (cur_val_u != 0) {
                w = u;
              } else {
                int el_w = k->var_elim_buf[w];
                int val_w = k->val (w);
                if (el_w == 0) {
                  if (val_w == 0) {
                    int ph_u = k->var_phase[u];
                    int ph_w = k->var_phase[w];
                    int targ = w;
                    if (ph_u != ph_w) {
                      targ = -w;
                    }
                    int neg_targ = -targ;
                    int neg_u = -u;
                    budget = budget - 1;

                    // Miter 1: test `u /\ -targ |- bot` (`F |= [-u, targ]`):
                    bool imp1 = false;
                    int t0 = k->trail_sz;
                    k->level = 1;
                    k->control_buf[idx1] = t0;
                    k->assign_lit (u, -1);
                    int c1 = k->propagate ();
                    if (c1 >= 0) {
                      k->backtrack (0);
                      assign_root_unit (neg_u);
                      simplify_root ();
                      bool ku_m1 = k->unsat;
                      if (ku_m1) {
                        perm_unsat = true;
                        return;
                      }
                    } else {
                      int vt = k->val (targ);
                      if (vt > 0) {
                        imp1 = true;
                        k->backtrack (0);
                      } else if (vt < 0) {
                        k->backtrack (0);
                      } else {
                        int t1 = k->trail_sz;
                        k->level = 2;
                        k->control_buf[idx2] = t1;
                        k->assign_lit (neg_targ, -1);
                        int c2 = k->propagate ();
                        if (c2 >= 0) {
                          imp1 = true;
                        }
                        k->backtrack (0);
                      }
                    }

                    // Miter 2: if `imp1`, test `-u /\ targ |- bot` (`F |= [u, -targ]`):
                    if (imp1) {
                      int vu_a = k->val (u);
                      int vt_a = k->val (targ);
                      if (vu_a == 0) {
                        if (vt_a == 0) {
                          bool imp2 = false;
                          int s0 = k->trail_sz;
                          k->level = 1;
                          k->control_buf[idx1] = s0;
                          k->assign_lit (neg_u, -1);
                          int d1 = k->propagate ();
                          if (d1 >= 0) {
                            k->backtrack (0);
                            assign_root_unit (u);
                            simplify_root ();
                            bool ku_m2 = k->unsat;
                            if (ku_m2) {
                              perm_unsat = true;
                              return;
                            }
                          } else {
                            int vnt = k->val (neg_targ);
                            if (vnt > 0) {
                              imp2 = true;
                              k->backtrack (0);
                            } else if (vnt < 0) {
                              k->backtrack (0);
                            } else {
                              int s1 = k->trail_sz;
                              k->level = 2;
                              k->control_buf[idx2] = s1;
                              k->assign_lit (targ, -1);
                              int d2 = k->propagate ();
                              if (d2 >= 0) {
                                imp2 = true;
                              }
                              k->backtrack (0);
                            }
                          }

                          if (imp2) {
                            int vu_b = k->val (u);
                            int vt_b = k->val (targ);
                            int el_u_b = k->var_elim_buf[u];
                            int el_w_b = k->var_elim_buf[w];
                            if (vu_b == 0) {
                              if (vt_b == 0) {
                                if (el_u_b == 0) {
                                  if (el_w_b == 0) {
                                    int ecap = k->ext_cap;
                                    int next_e = k->num_ext;
                                    int rem_e = ecap - next_e;
                                    int rem_ee = ext_ent_cap - next_e;
                                    int elcap = k->ext_lits_cap;
                                    int nelits = k->num_ext_lits;
                                    int rem_el = elcap - nelits;
                                    if (rem_e >= 2) {
                                      if (rem_ee >= 2) {
                                        if (rem_el >= 4) {
                                          subst_equiv (u, targ);
                                          simplify_root ();
                                          bool ku_s = k->unsat;
                                          if (ku_s) {
                                            perm_unsat = true;
                                            return;
                                          }
                                        }
                                      }
                                    }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
                w = w + 1;
              }
            }
          }
        }
      }
      u = u + 1;
    }
  }
}

// Pass 10: Globally Blocked Clause Elimination / Conditioning (`condition.cpp`)
void IncrementalKernel::condition_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  drop_redundant ();
  build_occ (false);
  int n_occ = k->num_occ;
  int lcap0 = k->lits_cap;
  if (n_occ >= lcap0) {
    k->rebuild_watches ();
    return;
  }

  int zero = 0;
  int one = 1;
  int neg_one = -1;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    int el = k->var_elim_buf[v];
    int vv = k->val (v);
    int pv = prot_buf[v];
    if (el == 0) {
      if (vv == 0) {
        if (pv == 0) {
          int ph = k->var_phase[v];
          if (ph >= 0) {
            dom_buf[v] = one;
          } else {
            dom_buf[v] = neg_one;
          }
        } else {
          dom_buf[v] = zero;
        }
      } else {
        dom_buf[v] = zero;
      }
    } else {
      dom_buf[v] = zero;
    }
    v = v + 1;
  }

  int budget = 512;
  int nc = k->num_clauses;
  int cid = 0;
  while (cid < nc) {
    if (budget <= 0) {
      cid = nc;
    } else {
      int garb = k->cl_garb[cid];
      int red = k->cl_red[cid];
      int len = k->cl_len[cid];
      if (garb == 0) {
        if (red == 0) {
          int off = k->cl_off[cid];
          int k_idx = 0;
          bool done_c = false;
          while (k_idx < len) {
            if (done_c) {
              k_idx = len;
            } else if (budget <= 0) {
              k_idx = len;
            } else {
              int kp = off + k_idx;
              int w1 = k->db_lits[kp];
              int v1 = k->abs_lit (w1);
              int p1 = prot_buf[v1];
              if (p1 == 0) {
                budget = budget - 1;
                int neg_w1 = -w1;
                int nw1_s = k->lit_index (neg_w1);
                int oid = k->occ_head[nw1_s];
                int g = n_occ;
                bool ok = true;
                int need_w2 = 0;
                while (oid >= 0) {
                  if (g <= 0) {
                    ok = false;
                    oid = -1;
                  } else if (!ok) {
                    oid = -1;
                  } else {
                    g = g - 1;
                    int d = k->occ_cid[oid];
                    oid = k->occ_next[oid];
                    if (d != cid) {
                      int dg = k->cl_garb[d];
                      if (dg == 0) {
                        int doff = k->cl_off[d];
                        int dlen = k->cl_len[d];
                        bool taut_d = false;
                        int cand_w2 = 0;
                        int i2 = 0;
                        while (i2 < dlen) {
                          int dp = doff + i2;
                          int dl = k->db_lits[dp];
                          int dv = k->abs_lit (dl);
                          if (dv != v1) {
                            int neg_dl = -dl;
                            int i1 = 0;
                            bool in_c = false;
                            while (i1 < len) {
                              int cp = off + i1;
                              int cl = k->db_lits[cp];
                              int cv = k->abs_lit (cl);
                              if (cl == neg_dl) {
                                taut_d = true;
                              }
                              if (cv == dv) {
                                in_c = true;
                              }
                              i1 = i1 + 1;
                            }
                            if (!in_c) {
                              int pdv = prot_buf[dv];
                              if (pdv == 0) {
                                if (need_w2 == 0) {
                                  cand_w2 = dl;
                                } else if (dl == need_w2) {
                                  cand_w2 = dl;
                                }
                              }
                            }
                          }
                          i2 = i2 + 1;
                        }
                        if (!taut_d) {
                          if (cand_w2 != 0) {
                            if (need_w2 == 0) {
                              need_w2 = cand_w2;
                            } else if (need_w2 != cand_w2) {
                              ok = false;
                            }
                          } else {
                            ok = false;
                          }
                        }
                      }
                    }
                  }
                }

                if (ok) {
                  if (need_w2 != 0) {
                    int v2 = k->abs_lit (need_w2);
                    int neg_w2 = -need_w2;
                    int nw2_s = k->lit_index (neg_w2);
                    int oid2 = k->occ_head[nw2_s];
                    int g2 = n_occ;
                    while (oid2 >= 0) {
                      if (g2 <= 0) {
                        ok = false;
                        oid2 = -1;
                      } else if (!ok) {
                        oid2 = -1;
                      } else {
                        g2 = g2 - 1;
                        int d2 = k->occ_cid[oid2];
                        oid2 = k->occ_next[oid2];
                        if (d2 != cid) {
                          int dg2 = k->cl_garb[d2];
                          if (dg2 == 0) {
                            int doff2 = k->cl_off[d2];
                            int dlen2 = k->cl_len[d2];
                            bool sat_d2 = false;
                            int j2 = 0;
                            while (j2 < dlen2) {
                              int dp2 = doff2 + j2;
                              int dl2 = k->db_lits[dp2];
                              int dv2 = k->abs_lit (dl2);
                              if (dl2 == w1) {
                                sat_d2 = true;
                              }
                              if (dv2 != v1) {
                                if (dv2 != v2) {
                                  int neg_dl2 = -dl2;
                                  int j1 = 0;
                                  while (j1 < len) {
                                    int cp = off + j1;
                                    int cl = k->db_lits[cp];
                                    if (cl == neg_dl2) {
                                      sat_d2 = true;
                                    }
                                    j1 = j1 + 1;
                                  }
                                }
                              }
                              j2 = j2 + 1;
                            }
                            if (!sat_d2) {
                              ok = false;
                            }
                          }
                        }
                      }
                    }
                  }
                }

                if (ok) {
                  int need_entries = 1;
                  if (need_w2 != 0) {
                    need_entries = 2;
                  }
                  int need_lits = need_entries * len;
                  int ecap = k->ext_cap;
                  int next_e = k->num_ext;
                  int rem_e = ecap - next_e;
                  int rem_ee = ext_ent_cap - next_e;
                  int elcap = k->ext_lits_cap;
                  int nelits = k->num_ext_lits;
                  int rem_el = elcap - nelits;
                  if (need_entries <= rem_e) {
                    if (need_entries <= rem_ee) {
                      if (need_lits <= rem_el) {
                        if (need_w2 == 0) {
                          push_tagged_ext_cid (w1, cid, 1);
                        } else {
                          push_tagged_ext_cid (w1, cid, 1);
                          push_tagged_ext_cid (need_w2, cid, 1);
                        }
                        k->cl_garb[cid] = one;
                        done_c = true;
                      }
                    }
                  }
                }
              }
              k_idx = k_idx + 1;
            }
          }
        }
      }
      cid = cid + 1;
    }
  }

  v = 1;
  while (v <= mv) {
    dom_buf[v] = zero;
    v = v + 1;
  }
  k->rebuild_watches ();
}

// Pass 11: Covered Clause Elimination: CLA + CCE (`cover.cpp`)
void IncrementalKernel::cover_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  drop_redundant ();
  build_occ (false);
  int n_occ = k->num_occ;
  int lcap0 = k->lits_cap;
  if (n_occ >= lcap0) {
    k->rebuild_watches ();
    return;
  }

  int one = 1;
  int mv = k->max_var;
  int budget = 256;
  int orig_nc = k->num_clauses;
  int cid = 0;
  while (cid < orig_nc) {
    if (budget <= 0) {
      cid = orig_nc;
    } else {
      int garb = k->cl_garb[cid];
      int red = k->cl_red[cid];
      int len = k->cl_len[cid];
      if (garb == 0) {
        if (red == 0) {
          if (len <= mv) {
            int off = k->cl_off[cid];
            int idx = 0;
            bool eliminated = false;
            while (idx < len) {
              if (eliminated) {
                idx = len;
              } else if (budget <= 0) {
                idx = len;
              } else {
                int wp = off + idx;
                int w = k->db_lits[wp];
                int wv = k->abs_lit (w);
                int pw = prot_buf[wv];
                if (pw == 0) {
                  budget = budget - 1;
                  int neg_w = -w;
                  int nw_s = k->lit_index (neg_w);
                  int oid = k->occ_head[nw_s];
                  int g = n_occ;
                  bool first_cand = true;
                  int inter_cnt = 0;
                  bool abort_cla = false;

                  while (oid >= 0) {
                    if (g <= 0) {
                      abort_cla = true;
                      oid = -1;
                    } else if (abort_cla) {
                      oid = -1;
                    } else {
                      g = g - 1;
                      int d = k->occ_cid[oid];
                      oid = k->occ_next[oid];
                      if (d != cid) {
                        int dg = k->cl_garb[d];
                        if (dg == 0) {
                          int doff = k->cl_off[d];
                          int dlen = k->cl_len[d];
                          bool taut_d = false;
                          int i2 = 0;
                          while (i2 < dlen) {
                            int dp = doff + i2;
                            int dl = k->db_lits[dp];
                            int dv = k->abs_lit (dl);
                            if (dv != wv) {
                              int neg_dl = -dl;
                              int i1 = 0;
                              while (i1 < len) {
                                int cp = off + i1;
                                int cl = k->db_lits[cp];
                                if (cl == neg_dl) {
                                  taut_d = true;
                                }
                                i1 = i1 + 1;
                              }
                            }
                            i2 = i2 + 1;
                          }

                          if (!taut_d) {
                            if (first_cand) {
                              first_cand = false;
                              int j2 = 0;
                              while (j2 < dlen) {
                                int dp = doff + j2;
                                int dl = k->db_lits[dp];
                                int dv = k->abs_lit (dl);
                                if (dv != wv) {
                                  bool in_c = false;
                                  int i1 = 0;
                                  while (i1 < len) {
                                    int cp = off + i1;
                                    int cl = k->db_lits[cp];
                                    int cv = k->abs_lit (cl);
                                    if (cv == dv) {
                                      in_c = true;
                                    }
                                    i1 = i1 + 1;
                                  }
                                  if (!in_c) {
                                    work_buf[inter_cnt] = dl;
                                    inter_cnt = inter_cnt + 1;
                                  }
                                }
                                j2 = j2 + 1;
                              }
                              if (inter_cnt == 0) {
                                abort_cla = true;
                              }
                            } else {
                              int new_ic = 0;
                              int m = 0;
                              while (m < inter_cnt) {
                                int cand_z = work_buf[m];
                                bool in_d = false;
                                int j2 = 0;
                                while (j2 < dlen) {
                                  int dp = doff + j2;
                                  int dl = k->db_lits[dp];
                                  if (dl == cand_z) {
                                    in_d = true;
                                  }
                                  j2 = j2 + 1;
                                }
                                if (in_d) {
                                  work_buf[new_ic] = cand_z;
                                  new_ic = new_ic + 1;
                                }
                                m = m + 1;
                              }
                              inter_cnt = new_ic;
                              if (inter_cnt == 0) {
                                abort_cla = true;
                              }
                            }
                          }
                        }
                      }
                    }
                  }

                  if (!abort_cla) {
                    int ecap = k->ext_cap;
                    int next_e = k->num_ext;
                    int rem_e = ecap - next_e;
                    int rem_ee = ext_ent_cap - next_e;
                    int elcap = k->ext_lits_cap;
                    int nelits = k->num_ext_lits;
                    int rem_el = elcap - nelits;
                    if (first_cand) {
                      if (rem_e >= 1) {
                        if (rem_ee >= 1) {
                          if (len <= rem_el) {
                            push_tagged_ext_cid (w, cid, 1);
                            k->cl_garb[cid] = one;
                            eliminated = true;
                          }
                        }
                      }
                    } else if (inter_cnt > 0) {
                      int zidx = 0;
                      int z = work_buf[zidx];
                      int zv = k->abs_lit (z);
                      int pz = prot_buf[zv];
                      if (pz == 0) {
                        int neg_z = -z;
                        int nz_s = k->lit_index (neg_z);
                        int zoid = k->occ_head[nz_s];
                        int zg = n_occ;
                        bool z_blocked = true;
                        while (zoid >= 0) {
                          if (zg <= 0) {
                            z_blocked = false;
                            zoid = -1;
                          } else if (!z_blocked) {
                            zoid = -1;
                          } else {
                            zg = zg - 1;
                            int dz = k->occ_cid[zoid];
                            zoid = k->occ_next[zoid];
                            if (dz != cid) {
                              int dzg = k->cl_garb[dz];
                              if (dzg == 0) {
                                int dzoff = k->cl_off[dz];
                                int dzlen = k->cl_len[dz];
                                bool taut_dz = false;
                                int q = 0;
                                while (q < dzlen) {
                                  int dzp = dzoff + q;
                                  int dzl = k->db_lits[dzp];
                                  int dzv = k->abs_lit (dzl);
                                  if (dzv != zv) {
                                    int neg_dzl = -dzl;
                                    int i1 = 0;
                                    while (i1 < len) {
                                      int cp = off + i1;
                                      int cl = k->db_lits[cp];
                                      if (cl == neg_dzl) {
                                        taut_dz = true;
                                      }
                                      i1 = i1 + 1;
                                    }
                                  }
                                  q = q + 1;
                                }
                                if (!taut_dz) {
                                  z_blocked = false;
                                }
                              }
                            }
                          }
                        }

                        if (z_blocked) {
                          int len1 = len + 1;
                          int tot_el = len + len1;
                          if (rem_e >= 2) {
                            if (rem_ee >= 2) {
                              if (tot_el <= rem_el) {
                                push_tagged_ext_cid (w, cid, 1);
                                k->learnt_buf[zidx] = z;
                                int cp_i = 0;
                                while (cp_i < len) {
                                  int sp = off + cp_i;
                                  int sl = k->db_lits[sp];
                                  int dp = cp_i + 1;
                                  k->learnt_buf[dp] = sl;
                                  cp_i = cp_i + 1;
                                }
                                int idx_e = k->num_ext;
                                ext_entailed_buf[idx_e] = one;
                                k->push_ext_from_learnt (z, len1);
                                k->cl_garb[cid] = one;
                                eliminated = true;
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
                idx = idx + 1;
              }
            }
          }
        }
      }
      cid = cid + 1;
    }
  }
  k->rebuild_watches ();
}

// Pass 12: Bounded Variable Addition / Clause Factoring (`factor.cpp`)
void IncrementalKernel::factor_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  drop_redundant ();
  build_occ (false);
  int n_occ = k->num_occ;
  int lcap0 = k->lits_cap;
  if (n_occ >= lcap0) {
    k->rebuild_watches ();
    return;
  }

  int mv = k->max_var;
  int ccap = k->clause_cap;
  int ncl = k->num_clauses;
  int rem_c = ccap - ncl;
  int nlits = k->num_lits;
  int rem_l = lcap0 - nlits;
  int wcap = k->watch_cap;
  int nw = k->num_watches;
  int rem_w = wcap - nw;
  if (ccap < 8) {
    k->rebuild_watches ();
    return;
  }
  if (rem_c < 8) {
    k->rebuild_watches ();
    return;
  }
  if (rem_l < 12) {
    k->rebuild_watches ();
    return;
  }
  if (rem_w < 12) {
    k->rebuild_watches ();
    return;
  }
  if (mv < 16) {
    k->rebuild_watches ();
    return;
  }

  int ext_z = 0;
  int ne0 = k->num_ext;
  int cand_z = mv;
  while (cand_z >= 1) {
    if (ext_z > 0) {
      cand_z = 0;
    } else {
      int uflag = user_var_buf[cand_z];
      int pflag = prot_buf[cand_z];
      int elz = k->var_elim_buf[cand_z];
      int vz = k->val (cand_z);
      if (uflag == 0) {
        if (pflag == 0) {
          if (elz != 0) {
            if (vz == 0) {
              bool in_ext = false;
              int ei = 0;
              while (ei < ne0) {
                int wit = k->ext_wits[ei];
                int wv = k->abs_lit (wit);
                if (wv == cand_z) {
                  in_ext = true;
                }
                int eoff = k->ext_offsets[ei];
                int esz = k->ext_sizes[ei];
                int j = 0;
                while (j < esz) {
                  int p = eoff + j;
                  int elit = k->ext_lits[p];
                  int ev = k->abs_lit (elit);
                  if (ev == cand_z) {
                    in_ext = true;
                  }
                  j = j + 1;
                }
                ei = ei + 1;
              }
              if (!in_ext) {
                ext_z = cand_z;
              }
            }
          }
        }
      }
      cand_z = cand_z - 1;
    }
  }
  if (ext_z <= 0) {
    k->rebuild_watches ();
    return;
  }

  int one = 1;
  int v1 = 1;
  bool factored = false;
  while (v1 <= mv) {
    if (factored) {
      v1 = mv + 1;
    } else {
      int el1 = k->var_elim_buf[v1];
      int vv1 = k->val (v1);
      if (el1 == 0) {
        if (vv1 == 0) {
          int f1 = v1;
          int s1 = k->lit_index (f1);
          int q_cnt = 0;
          int oid1 = k->occ_head[s1];
          int g1 = n_occ;
          while (oid1 >= 0) {
            if (g1 <= 0) {
              oid1 = -1;
            } else {
              g1 = g1 - 1;
              int c = k->occ_cid[oid1];
              oid1 = k->occ_next[oid1];
              int cg = k->cl_garb[c];
              int clen = k->cl_len[c];
              if (cg == 0) {
                if (clen == 2) {
                  int coff = k->cl_off[c];
                  int l0 = k->db_lits[coff];
                  int coff1 = coff + 1;
                  int l1 = k->db_lits[coff1];
                  int other = l1;
                  if (l1 == f1) {
                    other = l0;
                  }
                  bool dup_q = false;
                  int qi = 0;
                  while (qi < q_cnt) {
                    int pq = work_buf[qi];
                    if (pq == other) {
                      dup_q = true;
                    }
                    qi = qi + 1;
                  }
                  if (!dup_q) {
                    if (q_cnt < 8) {
                      work_buf[q_cnt] = other;
                      k->pos_buf[q_cnt] = c;
                      q_cnt = q_cnt + 1;
                    }
                  }
                }
              }
            }
          }

          if (q_cnt >= 3) {
            int v2 = v1 + 1;
            while (v2 <= mv) {
              if (factored) {
                v2 = mv + 1;
              } else {
                int el2 = k->var_elim_buf[v2];
                int vv2 = k->val (v2);
                if (el2 == 0) {
                  if (vv2 == 0) {
                    int f2 = v2;
                    int s2 = k->lit_index (f2);
                    int match_cnt = 0;
                    int qi = 0;
                    while (qi < q_cnt) {
                      if (match_cnt < 3) {
                        int cand_q = work_buf[qi];
                        int c1_id = k->pos_buf[qi];
                        int qv = k->abs_lit (cand_q);
                        if (qv != v2) {
                          int oid2 = k->occ_head[s2];
                          int g2 = n_occ;
                          int found_c2 = -1;
                          while (oid2 >= 0) {
                            if (g2 <= 0) {
                              oid2 = -1;
                            } else if (found_c2 >= 0) {
                              oid2 = -1;
                            } else {
                              g2 = g2 - 1;
                              int d = k->occ_cid[oid2];
                              oid2 = k->occ_next[oid2];
                              if (d != c1_id) {
                                int dg = k->cl_garb[d];
                                int dlen = k->cl_len[d];
                                if (dg == 0) {
                                  if (dlen == 2) {
                                    int doff = k->cl_off[d];
                                    int dl0 = k->db_lits[doff];
                                    int doff1 = doff + 1;
                                    int dl1 = k->db_lits[doff1];
                                    int dother = dl1;
                                    if (dl1 == f2) {
                                      dother = dl0;
                                    }
                                    if (dother == cand_q) {
                                      found_c2 = d;
                                    }
                                  }
                                }
                              }
                            }
                          }
                          if (found_c2 >= 0) {
                            int m_base = 8 + match_cnt;
                            work_buf[m_base] = cand_q;
                            int c1_slot = 2 * match_cnt;
                            int c2_slot = c1_slot + 1;
                            k->neg_buf[c1_slot] = c1_id;
                            k->neg_buf[c2_slot] = found_c2;
                            match_cnt = match_cnt + 1;
                          }
                        }
                      }
                      qi = qi + 1;
                    }

                    if (match_cnt == 3) {
                      int z = ext_z;
                      int zero = 0;
                      k->var_elim_buf[z] = zero;
                      int ev_cnt = k->eliminated_vars;
                      k->eliminated_vars = ev_cnt - 1;
                      irred_entailed_flag = false;
                      int neg_z = -z;

                      int gi = 0;
                      while (gi < 6) {
                        int gcid = k->neg_buf[gi];
                        k->cl_garb[gcid] = one;
                        gi = gi + 1;
                      }

                      int z0 = 0;
                      int z1 = 1;
                      k->learnt_buf[z0] = f1;
                      k->learnt_buf[z1] = z;
                      k->append_learnt_buf (2, 0, 2);

                      k->learnt_buf[z0] = f2;
                      k->learnt_buf[z1] = z;
                      k->append_learnt_buf (2, 0, 2);

                      int mi = 0;
                      while (mi < 3) {
                        int q_slot = 8 + mi;
                        int q_lit = work_buf[q_slot];
                        k->learnt_buf[z0] = neg_z;
                        k->learnt_buf[z1] = q_lit;
                        k->append_learnt_buf (2, 0, 2);
                        mi = mi + 1;
                      }
                      factored = true;
                    }
                  }
                }
                v2 = v2 + 1;
              }
            }
          }
        }
      }
      v1 = v1 + 1;
    }
  }
  k->rebuild_watches ();
}

// Pass 13: Fast Low-Degree Preprocessing Elimination (`elimfast.cpp`)
void IncrementalKernel::elimfast_round () {
  simplify_root ();
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    return;
  }
  int ccap0 = k->clause_cap;
  if (ccap0 < 8) {
    k->rebuild_watches ();
    return;
  }
  drop_redundant ();
  build_occ (false);
  int n_occ = k->num_occ;
  int lcap0 = k->lits_cap;
  if (n_occ >= lcap0) {
    k->rebuild_watches ();
    return;
  }

  int one = 1;
  int budget = 128;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    bool ku_v = k->unsat;
    if (budget <= 0) {
      v = mv + 1;
    } else if (ku_v) {
      v = mv + 1;
    } else {
      int el = k->var_elim_buf[v];
      int vv = k->val (v);
      int pv = prot_buf[v];
      if (el == 0) {
        if (vv == 0) {
          if (pv == 0) {
            int neg_v = -v;
            int ps = k->lit_index (v);
            int ns = k->lit_index (neg_v);
            int pos_cnt = 0;
            int neg_cnt = 0;
            int ext_lit_sum = 0;
            bool ok_deg = true;

            int oid = k->occ_head[ps];
            int g = n_occ;
            while (oid >= 0) {
              if (g <= 0) {
                ok_deg = false;
                oid = -1;
              } else {
                g = g - 1;
                int c = k->occ_cid[oid];
                oid = k->occ_next[oid];
                int cg = k->cl_garb[c];
                if (cg == 0) {
                  int clen = k->cl_len[c];
                  if (pos_cnt < 4) {
                    if (clen <= 12) {
                      k->pos_buf[pos_cnt] = c;
                      pos_cnt = pos_cnt + 1;
                      ext_lit_sum = ext_lit_sum + clen;
                    } else {
                      ok_deg = false;
                      oid = -1;
                    }
                  } else {
                    ok_deg = false;
                    oid = -1;
                  }
                }
              }
            }

            if (ok_deg) {
              oid = k->occ_head[ns];
              g = n_occ;
              while (oid >= 0) {
                if (g <= 0) {
                  ok_deg = false;
                  oid = -1;
                } else {
                  g = g - 1;
                  int d = k->occ_cid[oid];
                  oid = k->occ_next[oid];
                  int dg = k->cl_garb[d];
                  if (dg == 0) {
                    int dlen = k->cl_len[d];
                    if (neg_cnt < 4) {
                      if (dlen <= 12) {
                        k->neg_buf[neg_cnt] = d;
                        neg_cnt = neg_cnt + 1;
                        ext_lit_sum = ext_lit_sum + dlen;
                      } else {
                        ok_deg = false;
                        oid = -1;
                      }
                    } else {
                      ok_deg = false;
                      oid = -1;
                    }
                  }
                }
              }
            }

            if (ok_deg) {
              int max_res = pos_cnt + neg_cnt;
              int res_cnt = 0;
              int res_lits = 0;
              int pi = 0;
              while (pi < pos_cnt) {
                int c = k->pos_buf[pi];
                int coff = k->cl_off[c];
                int clen = k->cl_len[c];
                int ni = 0;
                while (ni < neg_cnt) {
                  int d = k->neg_buf[ni];
                  int doff = k->cl_off[d];
                  int dlen = k->cl_len[d];
                  bool taut = false;
                  int rlen = 0;
                  int kc = 0;
                  while (kc < clen) {
                    int pc = coff + kc;
                    int lc = k->db_lits[pc];
                    if (lc != v) {
                      k->learnt_buf[rlen] = lc;
                      rlen = rlen + 1;
                    }
                    kc = kc + 1;
                  }
                  int kd = 0;
                  while (kd < dlen) {
                    int pd = doff + kd;
                    int ld = k->db_lits[pd];
                    if (ld != neg_v) {
                      bool dup = false;
                      int neg_ld = -ld;
                      int m = 0;
                      while (m < rlen) {
                        int prev = k->learnt_buf[m];
                        if (prev == neg_ld) {
                          taut = true;
                        }
                        if (prev == ld) {
                          dup = true;
                        }
                        m = m + 1;
                      }
                      if (!taut) {
                        if (!dup) {
                          k->learnt_buf[rlen] = ld;
                          rlen = rlen + 1;
                        }
                      }
                    }
                    kd = kd + 1;
                  }
                  if (!taut) {
                    res_cnt = res_cnt + 1;
                    res_lits = res_lits + rlen;
                  }
                  ni = ni + 1;
                }
                pi = pi + 1;
              }

              if (res_cnt <= max_res) {
                int ccap = k->clause_cap;
                int ncl = k->num_clauses;
                int rem_c = ccap - ncl;
                int lcap = k->lits_cap;
                int nlits = k->num_lits;
                int rem_l = lcap - nlits;
                int ecap = k->ext_cap;
                int next_e = k->num_ext;
                int rem_e = ecap - next_e;
                int rem_ee = ext_ent_cap - next_e;
                int elcap = k->ext_lits_cap;
                int nelits = k->num_ext_lits;
                int rem_el = elcap - nelits;
                int wcap = k->watch_cap;
                int nw = k->num_watches;
                int rem_w = wcap - nw;
                int need_w = 2 * res_cnt;
                if (res_cnt <= rem_c) {
                  if (res_lits <= rem_l) {
                    if (max_res <= rem_e) {
                      if (max_res <= rem_ee) {
                        if (ext_lit_sum <= rem_el) {
                          if (need_w <= rem_w) {
                            budget = budget - 1;
                            int ni2 = neg_cnt;
                            while (ni2 > 0) {
                              ni2 = ni2 - 1;
                              int d = k->neg_buf[ni2];
                              push_tagged_ext_cid (neg_v, d, 1);
                            }
                            int pi2 = pos_cnt;
                            while (pi2 > 0) {
                              pi2 = pi2 - 1;
                              int c = k->pos_buf[pi2];
                              push_tagged_ext_cid (v, c, 1);
                            }

                            pi = 0;
                            while (pi < pos_cnt) {
                              int c = k->pos_buf[pi];
                              int coff = k->cl_off[c];
                              int clen = k->cl_len[c];
                              int ni = 0;
                              while (ni < neg_cnt) {
                                int d = k->neg_buf[ni];
                                int doff = k->cl_off[d];
                                int dlen = k->cl_len[d];
                                bool taut = false;
                                int rlen = 0;
                                int kc = 0;
                                while (kc < clen) {
                                  int pc = coff + kc;
                                  int lc = k->db_lits[pc];
                                  if (lc != v) {
                                    k->learnt_buf[rlen] = lc;
                                    rlen = rlen + 1;
                                  }
                                  kc = kc + 1;
                                }
                                int kd = 0;
                                while (kd < dlen) {
                                  int pd = doff + kd;
                                  int ld = k->db_lits[pd];
                                  if (ld != neg_v) {
                                    bool dup = false;
                                    int neg_ld = -ld;
                                    int m = 0;
                                    while (m < rlen) {
                                      int prev = k->learnt_buf[m];
                                      if (prev == neg_ld) {
                                        taut = true;
                                      }
                                      if (prev == ld) {
                                        dup = true;
                                      }
                                      m = m + 1;
                                    }
                                    if (!taut) {
                                      if (!dup) {
                                        k->learnt_buf[rlen] = ld;
                                        rlen = rlen + 1;
                                      }
                                    }
                                  }
                                  kd = kd + 1;
                                }
                                if (!taut) {
                                  if (rlen == 0) {
                                    k->unsat = true;
                                    perm_unsat = true;
                                    return;
                                  } else if (rlen == 1) {
                                    int zidx = 0;
                                    int u = k->learnt_buf[zidx];
                                    assign_root_unit (u);
                                    bool ku_r = k->unsat;
                                    if (ku_r) {
                                      perm_unsat = true;
                                      return;
                                    }
                                  } else {
                                    k->append_learnt_buf (rlen, 0, rlen);
                                  }
                                }
                                ni = ni + 1;
                              }
                              pi = pi + 1;
                            }

                            pi = 0;
                            while (pi < pos_cnt) {
                              int c = k->pos_buf[pi];
                              k->cl_garb[c] = one;
                              pi = pi + 1;
                            }
                            int ni3 = 0;
                            while (ni3 < neg_cnt) {
                              int d = k->neg_buf[ni3];
                              k->cl_garb[d] = one;
                              ni3 = ni3 + 1;
                            }
                            k->var_elim_buf[v] = one;
                            int ev_cnt = k->eliminated_vars;
                            k->eliminated_vars = ev_cnt + 1;
                            simplify_root ();
                            bool ku_e = k->unsat;
                            if (ku_e) {
                              perm_unsat = true;
                              return;
                            }
                            int ccap2 = k->clause_cap;
                            if (ccap2 < 8) {
                              k->rebuild_watches ();
                              return;
                            }
                            build_occ (false);
                            n_occ = k->num_occ;
                            int lcap2 = k->lits_cap;
                            if (n_occ >= lcap2) {
                              k->rebuild_watches ();
                              return;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
      v = v + 1;
    }
  }
  k->rebuild_watches ();
}

/*------------------------------------------------------------------------*/
// Group D: Lucky Phases, Warmup, ProbSAT Walk, Rephasing & Flip (14)
/*------------------------------------------------------------------------*/

bool IncrementalKernel::check_candidate_phases_sat () {
  int tsz = k->trail_sz;
  int ti = 0;
  while (ti < tsz) {
    int tlit = k->trail_buf[ti];
    int tv = k->abs_lit (tlit);
    int ph = best_phase_buf[tv];
    if (tlit > 0) {
      if (ph < 0) {
        return false;
      }
    } else {
      if (ph >= 0) {
        return false;
      }
    }
    ti = ti + 1;
  }

  int ai = 0;
  while (ai < num_assumptions) {
    int alit = assump_buf[ai];
    int av = k->abs_lit (alit);
    int ph = best_phase_buf[av];
    if (alit > 0) {
      if (ph < 0) {
        return false;
      }
    } else {
      if (ph >= 0) {
        return false;
      }
    }
    ai = ai + 1;
  }

  if (has_constraint) {
    bool c_sat = false;
    int ci = 0;
    while (ci < constrain_sz) {
      int clit = constrain_buf[ci];
      int cv = k->abs_lit (clit);
      int ph = best_phase_buf[cv];
      if (clit > 0) {
        if (ph >= 0) {
          c_sat = true;
        }
      } else {
        if (ph < 0) {
          c_sat = true;
        }
      }
      ci = ci + 1;
    }
    if (!c_sat) {
      return false;
    }
  }

  int nc = k->num_clauses;
  int cid = 0;
  while (cid < nc) {
    int garb = k->cl_garb[cid];
    int red = k->cl_red[cid];
    if (garb == 0) {
      if (red == 0) {
        int off = k->cl_off[cid];
        int len = k->cl_len[cid];
        bool sat = false;
        int j = 0;
        while (j < len) {
          int p = off + j;
          int lit = k->db_lits[p];
          int lv = k->abs_lit (lit);
          int ph = best_phase_buf[lv];
          if (lit > 0) {
            if (ph >= 0) {
              sat = true;
            }
          } else {
            if (ph < 0) {
              sat = true;
            }
          }
          if (sat) {
            break;
          }
          j = j + 1;
        }
        if (!sat) {
          return false;
        }
      }
    }
    cid = cid + 1;
  }
  return true;
}

bool IncrementalKernel::check_phases_orig_sat () {
  int oc = 0;
  while (oc < num_orig_clauses) {
    int off = orig_off[oc];
    int len = orig_len[oc];
    bool sat = false;
    int j = 0;
    while (j < len) {
      int p = off + j;
      int lit = orig_lits[p];
      int lv = k->abs_lit (lit);
      int ph = best_phase_buf[lv];
      if (lit > 0) {
        if (ph >= 0) {
          sat = true;
        }
      } else {
        if (ph < 0) {
          sat = true;
        }
      }
      if (sat) {
        break;
      }
      j = j + 1;
    }
    if (!sat) {
      return false;
    }
    oc = oc + 1;
  }
  return true;
}

void IncrementalKernel::commit_phases_as_model () {
  int mv = k->max_var;
  int base_tsz = k->trail_sz;
  int idx1 = 1;
  bool pushed_lvl = false;
  int v = 1;
  while (v <= mv) {
    int el = k->var_elim_buf[v];
    int vv = k->val (v);
    if (el == 0) {
      if (vv == 0) {
        if (!pushed_lvl) {
          k->level = 1;
          k->control_buf[idx1] = base_tsz;
          pushed_lvl = true;
        }
        int ph = best_phase_buf[v];
        int lit = -v;
        if (ph >= 0) {
          lit = v;
        }
        k->assign_lit (lit, -1);
      }
    }
    v = v + 1;
  }
  k->extend_model ();
  if (pushed_lvl) {
    k->backtrack (0);
  }
}

// Lucky Phases (`lucky.cpp`)
int IncrementalKernel::lucky_phases () {
  bool ku0 = k->unsat;
  if (ku0) {
    return 0;
  }
  int cur_lvl = k->level;
  if (cur_lvl > 0) {
    k->backtrack (0);
  }
  int one = 1;
  int neg_one = -1;
  int mv = k->max_var;

  // Test 1: all-negative phase (respecting root units & assumptions):
  int v = 1;
  while (v <= mv) {
    int vv = k->val (v);
    if (vv > 0) {
      best_phase_buf[v] = one;
    } else {
      best_phase_buf[v] = neg_one;
    }
    v = v + 1;
  }
  int ai = 0;
  while (ai < num_assumptions) {
    int alit = assump_buf[ai];
    int av = k->abs_lit (alit);
    if (alit > 0) {
      best_phase_buf[av] = one;
    } else {
      best_phase_buf[av] = neg_one;
    }
    ai = ai + 1;
  }
  bool ok_neg = check_candidate_phases_sat ();
  if (ok_neg) {
    commit_phases_as_model ();
    return 10;
  }

  // Test 2: all-positive phase (respecting root units & assumptions):
  v = 1;
  while (v <= mv) {
    int vv = k->val (v);
    if (vv < 0) {
      best_phase_buf[v] = neg_one;
    } else {
      best_phase_buf[v] = one;
    }
    v = v + 1;
  }
  ai = 0;
  while (ai < num_assumptions) {
    int alit = assump_buf[ai];
    int av = k->abs_lit (alit);
    if (alit > 0) {
      best_phase_buf[av] = one;
    } else {
      best_phase_buf[av] = neg_one;
    }
    ai = ai + 1;
  }
  bool ok_pos = check_candidate_phases_sat ();
  if (ok_pos) {
    commit_phases_as_model ();
    return 10;
  }
  return 0;
}

// Warmup (`warmup.cpp`): propagate saved phases across clauses into `best_phase_buf` & `var_phase`
void IncrementalKernel::warmup_round () {
  bool ku0 = k->unsat;
  if (ku0) {
    return;
  }
  int one = 1;
  int neg_one = -1;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    int vv = k->val (v);
    if (vv > 0) {
      best_phase_buf[v] = one;
    } else if (vv < 0) {
      best_phase_buf[v] = neg_one;
    } else {
      int ph = k->var_phase[v];
      if (ph >= 0) {
        best_phase_buf[v] = one;
      } else {
        best_phase_buf[v] = neg_one;
      }
    }
    v = v + 1;
  }

  int nc = k->num_clauses;
  int cid = 0;
  while (cid < nc) {
    int garb = k->cl_garb[cid];
    if (garb == 0) {
      int off = k->cl_off[cid];
      int len = k->cl_len[cid];
      bool sat = false;
      int first_lit = k->db_lits[off];
      int j = 0;
      while (j < len) {
        int p = off + j;
        int lit = k->db_lits[p];
        int lv = k->abs_lit (lit);
        int ph = best_phase_buf[lv];
        if (lit > 0) {
          if (ph >= 0) {
            sat = true;
          }
        } else {
          if (ph < 0) {
            sat = true;
          }
        }
        if (sat) {
          break;
        }
        j = j + 1;
      }
      if (!sat) {
        int fv = k->abs_lit (first_lit);
        int fval = k->val (fv);
        if (fval == 0) {
          if (first_lit > 0) {
            best_phase_buf[fv] = one;
            k->var_phase[fv] = one;
          } else {
            best_phase_buf[fv] = neg_one;
            k->var_phase[fv] = neg_one;
          }
        }
      }
    }
    cid = cid + 1;
  }
}

// ProbSAT / WalkSAT Local Search (`walk.cpp`)
int IncrementalKernel::walk_round () {
  bool ku0 = k->unsat;
  if (ku0) {
    return 0;
  }
  int cur_lvl = k->level;
  if (cur_lvl > 0) {
    k->backtrack (0);
  }
  int one = 1;
  int neg_one = -1;
  int mv = k->max_var;
  int v = 1;
  while (v <= mv) {
    int vv = k->val (v);
    if (vv > 0) {
      best_phase_buf[v] = one;
    } else if (vv < 0) {
      best_phase_buf[v] = neg_one;
    } else {
      int ph = k->var_phase[v];
      if (ph >= 0) {
        best_phase_buf[v] = one;
      } else {
        best_phase_buf[v] = neg_one;
      }
    }
    v = v + 1;
  }
  int ai = 0;
  while (ai < num_assumptions) {
    int alit = assump_buf[ai];
    int av = k->abs_lit (alit);
    int aval = k->val (av);
    if (aval == 0) {
      if (alit > 0) {
        best_phase_buf[av] = one;
      } else {
        best_phase_buf[av] = neg_one;
      }
    }
    ai = ai + 1;
  }

  int steps = 64;
  int step = 0;
  while (step < steps) {
    bool sat_all = check_candidate_phases_sat ();
    if (sat_all) {
      commit_phases_as_model ();
      return 10;
    }
    int r = walk_rng;
    if (r < 0) {
      r = 0;
    }
    if (r > 1000000) {
      r = 0;
    }
    r = r + 7919;
    if (r >= 1000003) {
      r = r - 1000003;
    }
    walk_rng = r;

    int nc = k->num_clauses;
    int target_cid = -1;
    int cid = 0;
    while (cid < nc) {
      if (target_cid >= 0) {
        cid = nc;
      } else {
        int garb = k->cl_garb[cid];
        int red = k->cl_red[cid];
        if (garb == 0) {
          if (red == 0) {
            int off = k->cl_off[cid];
            int len = k->cl_len[cid];
            bool sat = false;
            int j = 0;
            while (j < len) {
              int p = off + j;
              int lit = k->db_lits[p];
              int lv = k->abs_lit (lit);
              int ph = best_phase_buf[lv];
              if (lit > 0) {
                if (ph >= 0) {
                  sat = true;
                }
              } else {
                if (ph < 0) {
                  sat = true;
                }
              }
              if (sat) {
                break;
              }
              j = j + 1;
            }
            if (!sat) {
              target_cid = cid;
            }
          }
        }
        cid = cid + 1;
      }
    }

    if (target_cid >= 0) {
      int off = k->cl_off[target_cid];
      int len = k->cl_len[target_cid];
      int q = r / len;
      int q_mul = q * len;
      int pick_idx = r - q_mul;
      int p = off + pick_idx;
      int pick_lit = k->db_lits[p];
      int pv = k->abs_lit (pick_lit);
      int pval = k->val (pv);
      int pprot = prot_buf[pv];
      if (pval == 0) {
        if (pprot == 0) {
          int old_ph = best_phase_buf[pv];
          int new_ph = -old_ph;
          if (new_ph >= 0) {
            best_phase_buf[pv] = one;
            k->var_phase[pv] = one;
          } else {
            best_phase_buf[pv] = neg_one;
            k->var_phase[pv] = neg_one;
          }
        }
      }
    } else {
      step = steps;
    }
    step = step + 1;
  }
  return 0;
}

// Rephasing (`rephase.cpp`)
void IncrementalKernel::rephase_round () {
  int cur_lvl = k->level;
  if (cur_lvl > 0) {
    k->backtrack (0);
  }
  assump_level = 0;
  if (rephase_count < 100000000) {
    rephase_count = rephase_count + 1;
  }
  int q = rephase_count / 5;
  int q_mul = q * 5;
  int mode = rephase_count - q_mul;
  int one = 1;
  int neg_one = -1;
  int mv = k->max_var;
  if (mode == 0) {
    int v = 1;
    while (v <= mv) {
      k->var_phase[v] = one;
      v = v + 1;
    }
  } else if (mode == 1) {
    int v = 1;
    while (v <= mv) {
      k->var_phase[v] = neg_one;
      v = v + 1;
    }
  } else if (mode == 2) {
    int v = 1;
    while (v <= mv) {
      int ph = k->var_phase[v];
      if (ph >= 0) {
        k->var_phase[v] = neg_one;
      } else {
        k->var_phase[v] = one;
      }
      v = v + 1;
    }
  } else if (mode == 3) {
    int v = 1;
    while (v <= mv) {
      int bp = best_phase_buf[v];
      if (bp >= 0) {
        k->var_phase[v] = one;
      } else {
        k->var_phase[v] = neg_one;
      }
      v = v + 1;
    }
  } else {
    warmup_round ();
  }

  int cf = k->conflicts;
  if (cf < 1000000000) {
    next_rephase = cf + 2000;
  }
}

// Non-Witness Model Literal Flipping (`flip.cpp`)
bool IncrementalKernel::flippable_lit (int lit) {
  if (lit == 0) {
    return false;
  }
  if (perm_unsat) {
    return false;
  }
  bool ku0 = k->unsat;
  if (ku0) {
    return false;
  }
  int v = k->abs_lit (lit);
  int mv = k->max_var;
  if (v > mv) {
    return false;
  }
  int el_v = k->var_elim_buf[v];
  if (el_v != 0) {
    return false;
  }
  int val_v = k->val (v);
  if (val_v != 0) {
    return false;
  }

  int ne = k->num_ext;
  int ei = 0;
  while (ei < ne) {
    int wit = k->ext_wits[ei];
    int wv = k->abs_lit (wit);
    if (wv == v) {
      return false;
    }
    int eoff = k->ext_offsets[ei];
    int esz = k->ext_sizes[ei];
    int j = 0;
    while (j < esz) {
      int p = eoff + j;
      int el = k->ext_lits[p];
      int ev = k->abs_lit (el);
      if (ev == v) {
        return false;
      }
      j = j + 1;
    }
    ei = ei + 1;
  }

  int one = 1;
  int neg_one = -1;
  int u = 1;
  while (u <= mv) {
    int mz = k->model_vals_buf[u];
    if (mz >= 0) {
      best_phase_buf[u] = one;
    } else {
      best_phase_buf[u] = neg_one;
    }
    u = u + 1;
  }
  int cur_z = best_phase_buf[v];
  if (cur_z >= 0) {
    best_phase_buf[v] = neg_one;
  } else {
    best_phase_buf[v] = one;
  }
  bool ok_cur = check_candidate_phases_sat ();
  if (!ok_cur) {
    return false;
  }
  bool ok_orig = check_phases_orig_sat ();
  return ok_orig;
}

bool IncrementalKernel::flip_lit (int lit) {
  bool ok = flippable_lit (lit);
  if (ok) {
    int one = 1;
    int neg_one = -1;
    int v = k->abs_lit (lit);
    int cur_z = k->model_vals_buf[v];
    if (cur_z >= 0) {
      k->model_vals_buf[v] = neg_one;
    } else {
      k->model_vals_buf[v] = one;
    }
  }
  return ok;
}

/*------------------------------------------------------------------------*/
// Complete Preprocessing & Interleaved Inprocessing Pipelines
/*------------------------------------------------------------------------*/

void IncrementalKernel::preprocess_full () {
  bool ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  simplify_root ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  deduplicate_binaries_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  transred_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  congruence_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  htr_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  hbr_probe_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  backbone_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  sweep_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  instantiate_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  cover_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  condition_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  elimfast_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  factor_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  if (num_protected == 0) {
    irred_entailed_flag = false;
    k->preprocess ();
    ku = k->unsat;
    if (ku) {
      perm_unsat = true;
      return;
    }
  }
}

void IncrementalKernel::inprocess_full () {
  bool ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  int cur_lvl = k->level;
  if (cur_lvl > 0) {
    k->backtrack (0);
  }
  assump_level = 0;
  k->compact_clauses (false);
  deduplicate_binaries_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  transred_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  congruence_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  hbr_probe_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  backbone_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  instantiate_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  elimfast_round ();
  ku = k->unsat;
  if (ku) {
    perm_unsat = true;
    return;
  }
  if (num_protected == 0) {
    irred_entailed_flag = false;
    k->inprocess ();
    ku = k->unsat;
    if (ku) {
      perm_unsat = true;
      return;
    }
  } else {
    int cf = k->conflicts;
    if (cf < 1000000000) {
      k->next_inprobe = cf + 6000;
    }
  }
}

/*------------------------------------------------------------------------*/
// Incremental 1-UIP + Block-UIP Shrink + Assumption/Constraint CDCL Search
/*------------------------------------------------------------------------*/

void IncrementalKernel::restart_search () {
  k->backtrack (0);
  assump_level = 0;
  int ridx = k->restart_idx;
  int lu = k->compute_luby (ridx);
  if (ridx < 100000000) {
    k->restart_idx = ridx + 1;
  }
  int delta = 64 * lu;
  int cf = k->conflicts;
  if (cf < 1000000000) {
    k->next_restart = cf + delta;
  }
}

void IncrementalKernel::reduce_search () {
  k->compact_clauses (false);
  int cf = k->conflicts;
  if (cf < 1000000000) {
    k->next_reduce = cf + 2500;
  }
}

void IncrementalKernel::analyze_with_shrink (int confl_cid) {
  int coff0 = k->cl_off[confl_cid];
  int clen0 = k->cl_len[confl_cid];
  int max_lvl = 0;
  int k0 = 0;
  while (k0 < clen0) {
    int p0 = coff0 + k0;
    int l0 = k->db_lits[p0];
    int v0 = k->abs_lit (l0);
    int lv0 = k->var_level[v0];
    if (lv0 > max_lvl) {
      max_lvl = lv0;
    }
    k0 = k0 + 1;
  }

  if (max_lvl == 0) {
    k->backtrack (0);
    assump_level = 0;
    k->unsat = true;
    perm_unsat = true;
    return;
  }

  int cur_lvl0 = k->level;
  if (max_lvl <= assump_level) {
    if (max_lvl < cur_lvl0) {
      k->backtrack (max_lvl);
    }
    assump_level = max_lvl;
    analyze_final_clause (confl_cid);
    return;
  }

  if (max_lvl < cur_lvl0) {
    k->backtrack (max_lvl);
  }

  int one = 1;
  int zero = 0;
  int learnt_len = 1;
  int at_level = 0;
  int cur_cid = confl_cid;
  int skip_v = 0;
  int t_idx = k->trail_sz;
  int uip_lit = 0;
  bool done_uip = false;

  while (!done_uip) {
    int cur_lvl = k->level;
    if (cur_cid >= 0) {
      int off = k->cl_off[cur_cid];
      int len = k->cl_len[cur_cid];
      int j = 0;
      while (j < len) {
        int jp = off + j;
        int qlit = k->db_lits[jp];
        int qv = k->abs_lit (qlit);
        if (qv != skip_v) {
          int seen = k->var_seen[qv];
          if (seen == 0) {
            int qlvl = k->var_level[qv];
            if (qlvl > 0) {
              k->var_seen[qv] = one;
              k->bump_var (qv);
              if (qlvl >= cur_lvl) {
                at_level = at_level + 1;
              } else {
                k->learnt_buf[learnt_len] = qlit;
                learnt_len = learnt_len + 1;
              }
            }
          }
        }
        j = j + 1;
      }
    } else {
      int dl = 1;
      while (dl <= cur_lvl) {
        int d_pos = k->control_buf[dl];
        int d_true = k->trail_buf[d_pos];
        int qlit = -d_true;
        int qv = k->abs_lit (qlit);
        if (qv != skip_v) {
          int seen = k->var_seen[qv];
          if (seen == 0) {
            k->var_seen[qv] = one;
            k->bump_var (qv);
            if (dl >= cur_lvl) {
              at_level = at_level + 1;
            } else {
              k->learnt_buf[learnt_len] = qlit;
              learnt_len = learnt_len + 1;
            }
          }
        }
        dl = dl + 1;
      }
    }

    bool found_trail = false;
    int pivot_lit = 0;
    int pivot_v = 0;
    while (!found_trail) {
      if (t_idx <= 0) {
        found_trail = true;
      } else {
        t_idx = t_idx - 1;
        int cand_lit = k->trail_buf[t_idx];
        int cand_v = k->abs_lit (cand_lit);
        int cseen = k->var_seen[cand_v];
        if (cseen != 0) {
          int clvl = k->var_level[cand_v];
          if (clvl == cur_lvl) {
            pivot_lit = cand_lit;
            pivot_v = cand_v;
            found_trail = true;
          }
        }
      }
    }

    at_level = at_level - 1;
    k->bump_var (pivot_v);
    if (at_level <= 0) {
      uip_lit = -pivot_lit;
      int zidx = 0;
      k->learnt_buf[zidx] = uip_lit;
      k->var_seen[pivot_v] = zero;
      done_uip = true;
    } else {
      int rcid = k->var_reason[pivot_v];
      k->var_seen[pivot_v] = zero;
      skip_v = pivot_v;
      cur_cid = rcid;
    }
  }

  // Recursive minimization (`CdclKernel::lit_redundant`):
  int write_j = 1;
  int read_j = 1;
  while (read_j < learnt_len) {
    int lit = k->learnt_buf[read_j];
    bool red = k->lit_redundant (lit);
    if (!red) {
      k->learnt_buf[write_j] = lit;
      write_j = write_j + 1;
    } else {
      int rv = k->abs_lit (lit);
      k->var_seen[rv] = zero;
    }
    read_j = read_j + 1;
  }
  learnt_len = write_j;

  int clr_j = 1;
  while (clr_j < learnt_len) {
    int clit = k->learnt_buf[clr_j];
    int cv = k->abs_lit (clit);
    k->var_seen[cv] = zero;
    clr_j = clr_j + 1;
  }

  // Block-level UIP shrinking (`shrink.cpp`):
  learnt_len = shrink_learnt_len (learnt_len);

  int bt_lvl = 0;
  if (learnt_len >= 2) {
    int idx1 = 1;
    int best_idx = 1;
    int first_lit = k->learnt_buf[idx1];
    int first_v = k->abs_lit (first_lit);
    bt_lvl = k->var_level[first_v];
    int j = 2;
    while (j < learnt_len) {
      int jlit = k->learnt_buf[j];
      int jv = k->abs_lit (jlit);
      int jlvl = k->var_level[jv];
      if (jlvl > bt_lvl) {
        bt_lvl = jlvl;
        best_idx = j;
      }
      j = j + 1;
    }
    if (best_idx != 1) {
      int tmp = k->learnt_buf[idx1];
      int best_lit = k->learnt_buf[best_idx];
      k->learnt_buf[idx1] = best_lit;
      k->learnt_buf[best_idx] = tmp;
    }
  }

  int mv = k->max_var;
  int st_cnt = k->stamp_counter;
  if (st_cnt >= 1000000000) {
    int sv = 0;
    while (sv <= mv) {
      k->lvl_stamp_buf[sv] = zero;
      sv = sv + 1;
    }
    st_cnt = 1;
    k->stamp_counter = 1;
  }
  int cur_stamp = st_cnt + 1;
  k->stamp_counter = cur_stamp;
  int glue = 1;
  int gj = 1;
  while (gj < learnt_len) {
    int glit = k->learnt_buf[gj];
    int gv = k->abs_lit (glit);
    int glvl = k->var_level[gv];
    int prev_st = k->lvl_stamp_buf[glvl];
    if (prev_st != cur_stamp) {
      k->lvl_stamp_buf[glvl] = cur_stamp;
      glue = glue + 1;
    }
    gj = gj + 1;
  }

  k->backtrack (bt_lvl);
  if (bt_lvl < assump_level) {
    assump_level = bt_lvl;
  }
  if (learnt_len == 1) {
    k->assign_lit (uip_lit, -1);
  } else {
    int ccap = k->clause_cap;
    int ncl = k->num_clauses;
    int rem_c = ccap - ncl;
    int lcap = k->lits_cap;
    int nlits = k->num_lits;
    int rem_l = lcap - nlits;
    int wcap = k->watch_cap;
    int nw = k->num_watches;
    int rem_w = wcap - nw;
    bool need_compact = false;
    if (rem_c < 1) {
      need_compact = true;
    }
    if (learnt_len > rem_l) {
      need_compact = true;
    }
    if (rem_w < 2) {
      need_compact = true;
    }
    if (need_compact) {
      k->compact_clauses (true);
    }
    int ccap2 = k->clause_cap;
    int ncl2 = k->num_clauses;
    int fit_c = ccap2 - ncl2;
    int lcap2 = k->lits_cap;
    int nlits2 = k->num_lits;
    int fit_l = lcap2 - nlits2;
    int wcap2 = k->watch_cap;
    int nw2 = k->num_watches;
    int fit_w = wcap2 - nw2;
    bool can_append = true;
    if (fit_c < 1) {
      can_append = false;
    }
    if (learnt_len > fit_l) {
      can_append = false;
    }
    if (fit_w < 2) {
      can_append = false;
    }
    if (can_append) {
      int new_cid = k->append_learnt_buf (learnt_len, 1, glue);
      k->assign_lit (uip_lit, new_cid);
    } else {
      k->assign_lit (uip_lit, -1);
    }
  }
}

int IncrementalKernel::check_assumptions_and_constraint () {
  int ai = 0;
  while (ai < num_assumptions) {
    int alit = assump_buf[ai];
    int av = k->val (alit);
    if (av < 0) {
      analyze_final_lit (alit);
      return 20;
    }
    if (av == 0) {
      int cur_lvl = k->level;
      int next_lvl = cur_lvl + 1;
      int tsz = k->trail_sz;
      k->level = next_lvl;
      k->control_buf[next_lvl] = tsz;
      k->assign_lit (alit, -1);
      int next_al = assump_level + 1;
      if (next_lvl == next_al) {
        assump_level = next_lvl;
      }
      return 1;
    }
    ai = ai + 1;
  }

  if (has_constraint) {
    bool c_sat = false;
    int unassigned_c = 0;
    int ci = 0;
    while (ci < constrain_sz) {
      int clit = constrain_buf[ci];
      int cv = k->val (clit);
      if (cv > 0) {
        c_sat = true;
      } else if (cv == 0) {
        if (unassigned_c == 0) {
          unassigned_c = clit;
        }
      }
      ci = ci + 1;
    }
    if (c_sat) {
      return 0;
    }
    if (unassigned_c != 0) {
      int cur_lvl = k->level;
      int next_lvl = cur_lvl + 1;
      int tsz = k->trail_sz;
      k->level = next_lvl;
      k->control_buf[next_lvl] = tsz;
      k->assign_lit (unassigned_c, -1);
      return 1;
    }
    analyze_final_constraint ();
    return 20;
  }

  return 0;
}

int IncrementalKernel::decide_search () {
  int mv = k->max_var;
  int best_v = 0;
  int best_act = -1;
  int v = 1;
  while (v <= mv) {
    int el = k->var_elim_buf[v];
    if (el == 0) {
      int vv = k->val (v);
      if (vv == 0) {
        int act = k->var_activity[v];
        if (act > best_act) {
          best_act = act;
          best_v = v;
        }
      }
    }
    v = v + 1;
  }
  if (best_v == 0) {
    return 0;
  }
  int cur_lvl = k->level;
  int next_lvl = cur_lvl + 1;
  int tsz = k->trail_sz;
  k->level = next_lvl;
  k->control_buf[next_lvl] = tsz;
  int ph = k->var_phase[best_v];
  int dlit = -best_v;
  if (ph >= 0) {
    dlit = best_v;
  }
  k->assign_lit (dlit, -1);
  return dlit;
}

int IncrementalKernel::solve () {
  assump_conflict = false;
  failed_con_flag = false;
  clear_failed_flags ();

  if (perm_unsat) {
    has_constraint = false;
    unsat_constraint = false;
    constrain_sz = 0;
    return 20;
  }

  if (has_constraint) {
    if (unsat_constraint) {
      failed_con_flag = true;
      has_constraint = false;
      unsat_constraint = false;
      constrain_sz = 0;
      return 20;
    }
  }

  restore_and_sync ();
  if (perm_unsat) {
    has_constraint = false;
    unsat_constraint = false;
    constrain_sz = 0;
    return 20;
  }
  bool ku0 = k->unsat;
  if (ku0) {
    perm_unsat = true;
    has_constraint = false;
    unsat_constraint = false;
    constrain_sz = 0;
    return 20;
  }

  preprocess_full ();
  bool ku1 = k->unsat;
  if (ku1) {
    perm_unsat = true;
    has_constraint = false;
    unsat_constraint = false;
    constrain_sz = 0;
    return 20;
  }

  int lres = lucky_phases ();
  if (lres == 10) {
    has_constraint = false;
    unsat_constraint = false;
    constrain_sz = 0;
    return 10;
  }

  warmup_round ();
  int wres = walk_round ();
  if (wres == 10) {
    has_constraint = false;
    unsat_constraint = false;
    constrain_sz = 0;
    return 10;
  }

  assump_level = 0;

  bool ku_loop = k->unsat;
  while (!ku_loop) {
    int confl = k->propagate ();
    if (confl >= 0) {
      int cf = k->conflicts;
      if (cf < 1000000000) {
        k->conflicts = cf + 1;
      }
      int cur_lvl = k->level;
      if (cur_lvl == 0) {
        k->unsat = true;
        perm_unsat = true;
        has_constraint = false;
        unsat_constraint = false;
        constrain_sz = 0;
        return 20;
      }
      analyze_with_shrink (confl);
      if (assump_conflict) {
        k->backtrack (0);
        assump_level = 0;
        has_constraint = false;
        unsat_constraint = false;
        constrain_sz = 0;
        return 20;
      }
      bool ku_a = k->unsat;
      if (ku_a) {
        perm_unsat = true;
        has_constraint = false;
        unsat_constraint = false;
        constrain_sz = 0;
        return 20;
      }
    } else {
      int ac = check_assumptions_and_constraint ();
      if (ac == 20) {
        k->backtrack (0);
        assump_level = 0;
        has_constraint = false;
        unsat_constraint = false;
        constrain_sz = 0;
        return 20;
      }
      if (ac == 0) {
        bool done_vars = k->all_assigned ();
        if (done_vars) {
          int bad = k->find_falsified_clause ();
          if (bad >= 0) {
            int cur_lvl = k->level;
            if (cur_lvl == 0) {
              k->unsat = true;
              perm_unsat = true;
              has_constraint = false;
              unsat_constraint = false;
              constrain_sz = 0;
              return 20;
            }
            analyze_with_shrink (bad);
            if (assump_conflict) {
              k->backtrack (0);
              assump_level = 0;
              has_constraint = false;
              unsat_constraint = false;
              constrain_sz = 0;
              return 20;
            }
            bool ku_b = k->unsat;
            if (ku_b) {
              perm_unsat = true;
              has_constraint = false;
              unsat_constraint = false;
              constrain_sz = 0;
              return 20;
            }
          } else {
            k->extend_model ();
            int cur_lvl = k->level;
            if (cur_lvl > 0) {
              k->backtrack (0);
            }
            assump_level = 0;
            has_constraint = false;
            unsat_constraint = false;
            constrain_sz = 0;
            return 10;
          }
        } else {
          bool did_epoch = false;
          int rrem = k->restarts_rem;
          int cf = k->conflicts;
          int ninp = k->next_inprobe;
          int nres = k->next_restart;
          int cur_lvl = k->level;
          if (rrem > 0) {
            if (cf >= ninp) {
              k->restarts_rem = rrem - 1;
              inprocess_full ();
              bool ku_inp = k->unsat;
              if (ku_inp) {
                perm_unsat = true;
                has_constraint = false;
                unsat_constraint = false;
                constrain_sz = 0;
                return 20;
              }
              did_epoch = true;
            } else if (cf >= next_rephase) {
              k->restarts_rem = rrem - 1;
              rephase_round ();
              did_epoch = true;
            } else if (cur_lvl > assump_level) {
              if (cf >= nres) {
                k->restarts_rem = rrem - 1;
                restart_search ();
                did_epoch = true;
              }
            }
          }
          if (!did_epoch) {
            int cf2 = k->conflicts;
            int nred = k->next_reduce;
            if (cf2 >= nred) {
              reduce_search ();
            }
            int d = decide_search ();
            if (d == 0) {
              int bad2 = k->find_falsified_clause ();
              if (bad2 >= 0) {
                int cur_lvl2 = k->level;
                if (cur_lvl2 == 0) {
                  k->unsat = true;
                  perm_unsat = true;
                  has_constraint = false;
                  unsat_constraint = false;
                  constrain_sz = 0;
                  return 20;
                }
                analyze_with_shrink (bad2);
                if (assump_conflict) {
                  k->backtrack (0);
                  assump_level = 0;
                  has_constraint = false;
                  unsat_constraint = false;
                  constrain_sz = 0;
                  return 20;
                }
                bool ku_b2 = k->unsat;
                if (ku_b2) {
                  perm_unsat = true;
                  has_constraint = false;
                  unsat_constraint = false;
                  constrain_sz = 0;
                  return 20;
                }
              } else {
                k->extend_model ();
                int cur_lvl2 = k->level;
                if (cur_lvl2 > 0) {
                  k->backtrack (0);
                }
                assump_level = 0;
                has_constraint = false;
                unsat_constraint = false;
                constrain_sz = 0;
                return 10;
              }
            }
          }
        }
      }
    }
    ku_loop = k->unsat;
  }

  perm_unsat = true;
  has_constraint = false;
  unsat_constraint = false;
  constrain_sz = 0;
  return 20;
}

} // namespace CaDiCaL
