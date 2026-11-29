#include "cdcl_kernel.hpp"

namespace CaDiCaL {

/*------------------------------------------------------------------------*/
// Host-side constructor, destructor, and pre-solve formula ingestion.
// Once `prepare_for_solve()` completes, `solve()` and all its callees run
// 100% inside pre-allocated flat `int` buffers with zero heap allocations.
/*------------------------------------------------------------------------*/

CdclKernel::CdclKernel (int num_vars)
    : max_var (num_vars > 0 ? num_vars : 0), unsat (false), level (0),
      trail_sz (0), propagated (0), eliminated_vars (0), num_clauses (0),
      clause_cap (256), num_lits (0), lits_cap (1024), num_watches (0),
      watch_cap (512), num_occ (0), num_ext (0), ext_cap (256),
      num_ext_lits (0), ext_lits_cap (1024), conflicts (0), restart_idx (1),
      next_restart (100), next_reduce (2000), next_inprobe (4000),
      restarts_rem (100000000), bump_tick (0), stamp_counter (1),
      vals_buf (nullptr), var_level (nullptr), var_trail (nullptr),
      var_reason (nullptr), var_phase (nullptr), var_seen (nullptr),
      var_elim_buf (nullptr), var_activity (nullptr), lvl_stamp_buf (nullptr),
      model_vals_buf (nullptr), trail_buf (nullptr), control_buf (nullptr),
      learnt_buf (nullptr), cl_off (nullptr), cl_len (nullptr),
      cl_red (nullptr), cl_garb (nullptr), cl_glue (nullptr), cl_pos (nullptr),
      remap_buf (nullptr), db_lits (nullptr), watch_head (nullptr),
      watch_blit (nullptr), watch_cid (nullptr), watch_next (nullptr),
      occ_head (nullptr), occ_cid (nullptr), occ_next (nullptr),
      pos_buf (nullptr), neg_buf (nullptr), ext_wits (nullptr),
      ext_offsets (nullptr), ext_sizes (nullptr), ext_lits (nullptr) {
  int n = max_var;
  int lit_slots = 2 * n + 2;

  vals_buf = new int[lit_slots];
  watch_head = new int[lit_slots];
  occ_head = new int[lit_slots];
  int s = 0;
  while (s < lit_slots) {
    vals_buf[s] = 0;
    watch_head[s] = -1;
    occ_head[s] = -1;
    s = s + 1;
  }

  var_level = new int[n + 1];
  var_trail = new int[n + 1];
  var_reason = new int[n + 1];
  var_phase = new int[n + 1];
  var_seen = new int[n + 1];
  var_elim_buf = new int[n + 1];
  var_activity = new int[n + 1];
  lvl_stamp_buf = new int[n + 1];
  model_vals_buf = new int[n + 1];
  trail_buf = new int[n + 1];
  control_buf = new int[n + 2];
  learnt_buf = new int[n + 2];

  int i = 0;
  while (i <= n) {
    var_level[i] = 0;
    var_trail[i] = 0;
    var_reason[i] = -1;
    var_phase[i] = -1;
    var_seen[i] = 0;
    var_elim_buf[i] = 0;
    bump_tick = bump_tick + 1;
    var_activity[i] = bump_tick;
    lvl_stamp_buf[i] = 0;
    model_vals_buf[i] = 1;
    trail_buf[i] = 0;
    control_buf[i] = 0;
    learnt_buf[i] = 0;
    i = i + 1;
  }
  control_buf[n + 1] = 0;
  learnt_buf[n + 1] = 0;

  cl_off = new int[clause_cap];
  cl_len = new int[clause_cap];
  cl_red = new int[clause_cap];
  cl_garb = new int[clause_cap];
  cl_glue = new int[clause_cap];
  cl_pos = new int[clause_cap];
  remap_buf = new int[clause_cap];
  pos_buf = new int[clause_cap];
  neg_buf = new int[clause_cap];
  int c = 0;
  while (c < clause_cap) {
    cl_off[c] = 0;
    cl_len[c] = 0;
    cl_red[c] = 0;
    cl_garb[c] = 1;
    cl_glue[c] = 0;
    cl_pos[c] = 2;
    remap_buf[c] = -1;
    pos_buf[c] = 0;
    neg_buf[c] = 0;
    c = c + 1;
  }

  db_lits = new int[lits_cap];
  occ_cid = new int[lits_cap];
  occ_next = new int[lits_cap];
  int k = 0;
  while (k < lits_cap) {
    db_lits[k] = 0;
    occ_cid[k] = 0;
    occ_next[k] = -1;
    k = k + 1;
  }

  watch_blit = new int[watch_cap];
  watch_cid = new int[watch_cap];
  watch_next = new int[watch_cap];
  int w = 0;
  while (w < watch_cap) {
    watch_blit[w] = 1;
    watch_cid[w] = 0;
    watch_next[w] = -1;
    w = w + 1;
  }

  ext_wits = new int[ext_cap];
  ext_offsets = new int[ext_cap];
  ext_sizes = new int[ext_cap];
  int e = 0;
  while (e < ext_cap) {
    ext_wits[e] = 1;
    ext_offsets[e] = 0;
    ext_sizes[e] = 0;
    e = e + 1;
  }

  ext_lits = new int[ext_lits_cap];
  int el = 0;
  while (el < ext_lits_cap) {
    ext_lits[el] = 1;
    el = el + 1;
  }
}

CdclKernel::~CdclKernel () {
  delete[] vals_buf;
  delete[] var_level;
  delete[] var_trail;
  delete[] var_reason;
  delete[] var_phase;
  delete[] var_seen;
  delete[] var_elim_buf;
  delete[] var_activity;
  delete[] lvl_stamp_buf;
  delete[] model_vals_buf;
  delete[] trail_buf;
  delete[] control_buf;
  delete[] learnt_buf;
  delete[] cl_off;
  delete[] cl_len;
  delete[] cl_red;
  delete[] cl_garb;
  delete[] cl_glue;
  delete[] cl_pos;
  delete[] remap_buf;
  delete[] db_lits;
  delete[] watch_head;
  delete[] watch_blit;
  delete[] watch_cid;
  delete[] watch_next;
  delete[] occ_head;
  delete[] occ_cid;
  delete[] occ_next;
  delete[] pos_buf;
  delete[] neg_buf;
  delete[] ext_wits;
  delete[] ext_offsets;
  delete[] ext_sizes;
  delete[] ext_lits;
}

void CdclKernel::grow_clause_cap (int min_cap) {
  if (min_cap <= clause_cap) {
    return;
  }
  int new_cap = clause_cap;
  while (new_cap < min_cap) {
    if (new_cap < 50000000) {
      new_cap = 2 * new_cap;
    } else {
      new_cap = min_cap;
    }
  }
  int *n_off = new int[new_cap];
  int *n_len = new int[new_cap];
  int *n_red = new int[new_cap];
  int *n_garb = new int[new_cap];
  int *n_glue = new int[new_cap];
  int *n_pos = new int[new_cap];
  int *n_remap = new int[new_cap];
  int *n_pbuf = new int[new_cap];
  int *n_nbuf = new int[new_cap];
  int i = 0;
  while (i < num_clauses) {
    n_off[i] = cl_off[i];
    n_len[i] = cl_len[i];
    n_red[i] = cl_red[i];
    n_garb[i] = cl_garb[i];
    n_glue[i] = cl_glue[i];
    n_pos[i] = cl_pos[i];
    n_remap[i] = -1;
    n_pbuf[i] = 0;
    n_nbuf[i] = 0;
    i = i + 1;
  }
  while (i < new_cap) {
    n_off[i] = 0;
    n_len[i] = 0;
    n_red[i] = 0;
    n_garb[i] = 1;
    n_glue[i] = 0;
    n_pos[i] = 2;
    n_remap[i] = -1;
    n_pbuf[i] = 0;
    n_nbuf[i] = 0;
    i = i + 1;
  }
  delete[] cl_off;
  delete[] cl_len;
  delete[] cl_red;
  delete[] cl_garb;
  delete[] cl_glue;
  delete[] cl_pos;
  delete[] remap_buf;
  delete[] pos_buf;
  delete[] neg_buf;
  cl_off = n_off;
  cl_len = n_len;
  cl_red = n_red;
  cl_garb = n_garb;
  cl_glue = n_glue;
  cl_pos = n_pos;
  remap_buf = n_remap;
  pos_buf = n_pbuf;
  neg_buf = n_nbuf;
  clause_cap = new_cap;

  int new_wcap = 2 * new_cap + 4;
  int *n_wblit = new int[new_wcap];
  int *n_wcid = new int[new_wcap];
  int *n_wnext = new int[new_wcap];
  int w = 0;
  while (w < num_watches) {
    n_wblit[w] = watch_blit[w];
    n_wcid[w] = watch_cid[w];
    n_wnext[w] = watch_next[w];
    w = w + 1;
  }
  while (w < new_wcap) {
    n_wblit[w] = 1;
    n_wcid[w] = 0;
    n_wnext[w] = -1;
    w = w + 1;
  }
  delete[] watch_blit;
  delete[] watch_cid;
  delete[] watch_next;
  watch_blit = n_wblit;
  watch_cid = n_wcid;
  watch_next = n_wnext;
  watch_cap = new_wcap;
}

void CdclKernel::grow_lits_cap (int min_cap) {
  if (min_cap <= lits_cap) {
    return;
  }
  int new_cap = lits_cap;
  while (new_cap < min_cap) {
    if (new_cap < 200000000) {
      new_cap = 2 * new_cap;
    } else {
      new_cap = min_cap;
    }
  }
  int *n_lits = new int[new_cap];
  int *n_ocid = new int[new_cap];
  int *n_onext = new int[new_cap];
  int i = 0;
  while (i < num_lits) {
    n_lits[i] = db_lits[i];
    n_ocid[i] = 0;
    n_onext[i] = -1;
    i = i + 1;
  }
  while (i < new_cap) {
    n_lits[i] = 0;
    n_ocid[i] = 0;
    n_onext[i] = -1;
    i = i + 1;
  }
  delete[] db_lits;
  delete[] occ_cid;
  delete[] occ_next;
  db_lits = n_lits;
  occ_cid = n_ocid;
  occ_next = n_onext;
  lits_cap = new_cap;
}

void CdclKernel::grow_ext_cap (int min_entries, int min_lits) {
  if (min_entries > ext_cap) {
    int new_ecap = ext_cap;
    while (new_ecap < min_entries) {
      new_ecap = 2 * new_ecap;
    }
    int *n_wits = new int[new_ecap];
    int *n_offs = new int[new_ecap];
    int *n_szs = new int[new_ecap];
    int i = 0;
    while (i < num_ext) {
      n_wits[i] = ext_wits[i];
      n_offs[i] = ext_offsets[i];
      n_szs[i] = ext_sizes[i];
      i = i + 1;
    }
    while (i < new_ecap) {
      n_wits[i] = 1;
      n_offs[i] = 0;
      n_szs[i] = 0;
      i = i + 1;
    }
    delete[] ext_wits;
    delete[] ext_offsets;
    delete[] ext_sizes;
    ext_wits = n_wits;
    ext_offsets = n_offs;
    ext_sizes = n_szs;
    ext_cap = new_ecap;
  }
  if (min_lits > ext_lits_cap) {
    int new_lcap = ext_lits_cap;
    while (new_lcap < min_lits) {
      new_lcap = 2 * new_lcap;
    }
    int *n_elits = new int[new_lcap];
    int j = 0;
    while (j < num_ext_lits) {
      n_elits[j] = ext_lits[j];
      j = j + 1;
    }
    while (j < new_lcap) {
      n_elits[j] = 1;
      j = j + 1;
    }
    delete[] ext_lits;
    ext_lits = n_elits;
    ext_lits_cap = new_lcap;
  }
}

void CdclKernel::add_unit (int lit) {
  if (unsat) {
    return;
  }
  if (lit == 0) {
    unsat = true;
    return;
  }
  int v = abs_lit (lit);
  if (v > max_var) {
    return;
  }
  int cur = val (lit);
  if (cur < 0) {
    unsat = true;
    return;
  }
  if (cur == 0) {
    assign_lit (lit, -1);
  }
}

void CdclKernel::add_original_clause (const int *lits, int size) {
  if (unsat) {
    return;
  }
  int clean_len = 0;
  int i = 0;
  while (i < size) {
    int lit = lits[i];
    if (lit != 0) {
      int av = abs_lit (lit);
      if (av <= max_var) {
        int cur = val (lit);
        if (cur > 0) {
          return;
        }
        if (cur == 0) {
          bool dup = false;
          int j = 0;
          while (j < clean_len) {
            int prev = learnt_buf[j];
            if (prev == -lit) {
              return;
            }
            if (prev == lit) {
              dup = true;
            }
            j = j + 1;
          }
          if (!dup) {
            learnt_buf[clean_len] = lit;
            clean_len = clean_len + 1;
          }
        }
      }
    }
    i = i + 1;
  }
  if (clean_len == 0) {
    unsat = true;
    return;
  }
  if (clean_len == 1) {
    int u = learnt_buf[0];
    add_unit (u);
    return;
  }
  grow_clause_cap (num_clauses + 4);
  grow_lits_cap (num_lits + clean_len + 4);
  append_learnt_buf (clean_len, 0, clean_len);
}

void CdclKernel::prepare_for_solve () {
  int n = max_var;
  int reason_cap = (n <= 4096) ? ((n + 2) * (n + 2)) : (4096 * n);
  int want_clauses = 2 * num_clauses + 4 * n + 8192;
  int want_lits = 4 * num_lits + reason_cap + 65536;
  int want_ext = 2 * num_clauses + 4 * n + 1024;
  int want_ext_lits = 2 * num_lits + 4 * n + 4096;
  grow_clause_cap (want_clauses);
  grow_lits_cap (want_lits);
  grow_ext_cap (want_ext, want_ext_lits);
  rebuild_watches ();
}

/*------------------------------------------------------------------------*/
// Verified Core Query & Literal Index Helpers
/*------------------------------------------------------------------------*/

int CdclKernel::abs_lit (int lit) {
  if (lit < 0) {
    return -lit;
  }
  return lit;
}

int CdclKernel::lit_index (int lit) {
  if (lit > 0) {
    return 2 * lit - 2;
  }
  return -2 * lit - 1;
}

int CdclKernel::val (int lit) {
  int idx = lit_index (lit);
  int res = vals_buf[idx];
  return res;
}

bool CdclKernel::all_assigned () {
  int assigned_plus_elim = trail_sz + eliminated_vars;
  return assigned_plus_elim == max_var;
}

int CdclKernel::model_lit (int idx) const {
  int mv = model_vals_buf[idx];
  if (mv >= 0) {
    return idx;
  }
  return -idx;
}

int CdclKernel::find_falsified_clause () {
  int cid = 0;
  while (cid < num_clauses) {
    int garb = cl_garb[cid];
    if (garb == 0) {
      int off = cl_off[cid];
      int len = cl_len[cid];
      bool sat_or_open = false;
      int k = 0;
      while (k < len) {
        int pos_idx = off + k;
        int lit = db_lits[pos_idx];
        int v = val (lit);
        if (v >= 0) {
          sat_or_open = true;
        }
        k = k + 1;
      }
      if (!sat_or_open) {
        return cid;
      }
    }
    cid = cid + 1;
  }
  return -1;
}

/*------------------------------------------------------------------------*/
// Verified Trail & Activity Primitives
/*------------------------------------------------------------------------*/

void CdclKernel::bump_var (int v) {
  if (bump_tick >= 1000000000) {
    int i = 1;
    while (i <= max_var) {
      int old_act = var_activity[i];
      int half = old_act / 2;
      var_activity[i] = half;
      i = i + 1;
    }
    bump_tick = 500000000;
  }
  bump_tick = bump_tick + 1;
  var_activity[v] = bump_tick;
}

void CdclKernel::assign_lit (int lit, int reason_cid) {
  int v = abs_lit (lit);
  int pos_s = lit_index (lit);
  int neg_s = lit_index (-lit);
  int one = 1;
  int neg_one = -1;
  vals_buf[pos_s] = one;
  vals_buf[neg_s] = neg_one;
  int cur_lvl = level;
  int cur_tsz = trail_sz;
  var_level[v] = cur_lvl;
  var_trail[v] = cur_tsz;
  int stored_reason = -1;
  if (cur_lvl > 0) {
    stored_reason = reason_cid;
  }
  var_reason[v] = stored_reason;
  int ph = -1;
  if (lit > 0) {
    ph = 1;
  }
  var_phase[v] = ph;
  trail_buf[cur_tsz] = lit;
  trail_sz = cur_tsz + 1;
}

void CdclKernel::unassign_lit (int lit) {
  int v = abs_lit (lit);
  int pos_s = lit_index (lit);
  int neg_s = lit_index (-lit);
  int zero = 0;
  int neg_one = -1;
  vals_buf[pos_s] = zero;
  vals_buf[neg_s] = zero;
  var_reason[v] = neg_one;
}

void CdclKernel::backtrack (int new_level) {
  if (new_level >= level) {
    return;
  }
  int ctrl_idx = new_level + 1;
  int target_sz = control_buf[ctrl_idx];
  while (trail_sz > target_sz) {
    int next_sz = trail_sz - 1;
    trail_sz = next_sz;
    int lit = trail_buf[next_sz];
    unassign_lit (lit);
  }
  if (propagated > trail_sz) {
    propagated = trail_sz;
  }
  level = new_level;
}

/*------------------------------------------------------------------------*/
// Verified Watch, Arena Compaction & Witness Reconstruction Primitives
/*------------------------------------------------------------------------*/

void CdclKernel::add_watch (int lit, int blit, int cid) {
  if (num_watches >= watch_cap) {
    return;
  }
  int wid = num_watches;
  num_watches = wid + 1;
  int s = lit_index (lit);
  int old_head = watch_head[s];
  watch_blit[wid] = blit;
  watch_cid[wid] = cid;
  watch_next[wid] = old_head;
  watch_head[s] = wid;
}

void CdclKernel::rebuild_watches () {
  int slots = 2 * max_var;
  int neg_one = -1;
  int s = 0;
  while (s < slots) {
    watch_head[s] = neg_one;
    s = s + 1;
  }
  num_watches = 0;
  int two = 2;
  int cid = 0;
  while (cid < num_clauses) {
    int garb = cl_garb[cid];
    if (garb == 0) {
      int len = cl_len[cid];
      if (len >= 2) {
        cl_pos[cid] = two;
        int off = cl_off[cid];
        int off1 = off + 1;
        int l0 = db_lits[off];
        int l1 = db_lits[off1];
        add_watch (l0, l1, cid);
        add_watch (l1, l0, cid);
      }
    }
    cid = cid + 1;
  }
}

int CdclKernel::append_learnt_buf (int len, int red, int glue) {
  int cid = num_clauses;
  int off = num_lits;
  int zero = 0;
  int two = 2;
  cl_off[cid] = off;
  cl_len[cid] = len;
  cl_red[cid] = red;
  cl_garb[cid] = zero;
  cl_glue[cid] = glue;
  cl_pos[cid] = two;
  int k = 0;
  while (k < len) {
    int lit = learnt_buf[k];
    int dst = off + k;
    db_lits[dst] = lit;
    k = k + 1;
  }
  num_clauses = cid + 1;
  num_lits = off + len;
  if (len >= 2) {
    int l0 = learnt_buf[0];
    int l1 = learnt_buf[1];
    add_watch (l0, l1, cid);
    add_watch (l1, l0, cid);
  }
  return cid;
}

void CdclKernel::compact_clauses (bool drop_all_learnt) {
  int neg_one = -1;
  int neg_two = -2;
  int one = 1;
  int i = 0;
  while (i < num_clauses) {
    remap_buf[i] = neg_one;
    i = i + 1;
  }
  int v = 1;
  while (v <= max_var) {
    int vval = val (v);
    if (vval != 0) {
      int rcid = var_reason[v];
      if (rcid >= 0) {
        if (rcid < num_clauses) {
          remap_buf[rcid] = neg_two;
        }
      }
    }
    v = v + 1;
  }
  int kept_red = 0;
  int cid = num_clauses;
  while (cid > 0) {
    cid = cid - 1;
    int garb = cl_garb[cid];
    if (garb == 0) {
      int red = cl_red[cid];
      if (red != 0) {
        int rmark = remap_buf[cid];
        if (rmark != -2) {
          if (drop_all_learnt) {
            cl_garb[cid] = one;
          } else {
            int glue = cl_glue[cid];
            int len = cl_len[cid];
            if (glue > 2) {
              if (len > 3) {
                kept_red = kept_red + 1;
                if (kept_red > 2500) {
                  cl_garb[cid] = one;
                }
              }
            }
          }
        }
      }
    }
  }

  int new_cid = 0;
  int new_lits = 0;
  int two = 2;
  cid = 0;
  while (cid < num_clauses) {
    int garb = cl_garb[cid];
    int len = cl_len[cid];
    if (garb == 0) {
      if (len >= 2) {
        int old_off = cl_off[cid];
        int red = cl_red[cid];
        int glue = cl_glue[cid];
        int k = 0;
        while (k < len) {
          int src = old_off + k;
          int dst = new_lits + k;
          int lit = db_lits[src];
          db_lits[dst] = lit;
          k = k + 1;
        }
        cl_off[new_cid] = new_lits;
        cl_len[new_cid] = len;
        cl_red[new_cid] = red;
        cl_garb[new_cid] = 0;
        cl_glue[new_cid] = glue;
        cl_pos[new_cid] = two;
        remap_buf[cid] = new_cid;
        new_cid = new_cid + 1;
        new_lits = new_lits + len;
      } else {
        remap_buf[cid] = neg_one;
      }
    } else {
      remap_buf[cid] = neg_one;
    }
    cid = cid + 1;
  }
  num_clauses = new_cid;
  num_lits = new_lits;

  v = 1;
  while (v <= max_var) {
    int rcid = var_reason[v];
    if (rcid >= 0) {
      int mapped = remap_buf[rcid];
      var_reason[v] = mapped;
    }
    v = v + 1;
  }
  rebuild_watches ();
}

void CdclKernel::drop_redundant_clauses () {
  int one = 1;
  int cid = 0;
  while (cid < num_clauses) {
    int red = cl_red[cid];
    if (red != 0) {
      cl_garb[cid] = one;
    }
    cid = cid + 1;
  }
}

void CdclKernel::push_ext_from_learnt (int wit, int len) {
  if (num_ext >= ext_cap) {
    return;
  }
  int end_lits = num_ext_lits + len;
  if (end_lits > ext_lits_cap) {
    return;
  }
  int eid = num_ext;
  int ofs = num_ext_lits;
  ext_wits[eid] = wit;
  ext_offsets[eid] = ofs;
  ext_sizes[eid] = len;
  int k = 0;
  while (k < len) {
    int lit = learnt_buf[k];
    int dst = ofs + k;
    ext_lits[dst] = lit;
    k = k + 1;
  }
  num_ext = eid + 1;
  num_ext_lits = end_lits;
}

void CdclKernel::push_ext_clause_cid (int wit, int cid) {
  if (num_ext >= ext_cap) {
    return;
  }
  int off = cl_off[cid];
  int len = cl_len[cid];
  int end_lits = num_ext_lits + len;
  if (end_lits > ext_lits_cap) {
    return;
  }
  int eid = num_ext;
  int dst_ofs = num_ext_lits;
  ext_wits[eid] = wit;
  ext_offsets[eid] = dst_ofs;
  ext_sizes[eid] = len;
  int k = 0;
  while (k < len) {
    int src = off + k;
    int dst = dst_ofs + k;
    int lit = db_lits[src];
    ext_lits[dst] = lit;
    k = k + 1;
  }
  num_ext = eid + 1;
  num_ext_lits = end_lits;
}

void CdclKernel::extend_model () {
  int zero_idx = 0;
  int one = 1;
  int neg_one = -1;
  model_vals_buf[zero_idx] = one;
  int v = 1;
  while (v <= max_var) {
    int s = lit_index (v);
    int a = vals_buf[s];
    if (a >= 0) {
      model_vals_buf[v] = one;
    } else {
      model_vals_buf[v] = neg_one;
    }
    v = v + 1;
  }

  int i = num_ext;
  while (i > 0) {
    i = i - 1;
    int wit = ext_wits[i];
    int ofs = ext_offsets[i];
    int len = ext_sizes[i];
    bool sat = false;
    int k = 0;
    while (k < len) {
      int pos_idx = ofs + k;
      int lit = ext_lits[pos_idx];
      int lv = abs_lit (lit);
      int mv = model_vals_buf[lv];
      if (lit < 0) {
        mv = -mv;
      }
      if (mv > 0) {
        sat = true;
      }
      k = k + 1;
    }
    if (!sat) {
      int wv = abs_lit (wit);
      if (wit > 0) {
        model_vals_buf[wv] = one;
      } else {
        model_vals_buf[wv] = neg_one;
      }
    }
  }
}

/*------------------------------------------------------------------------*/
// Verified Preprocessing & Interleaved Inprocessing Passes (`level == 0`)
/*------------------------------------------------------------------------*/

void CdclKernel::build_irred_occ () {
  int slots = 2 * max_var;
  int neg_one = -1;
  int s = 0;
  while (s < slots) {
    occ_head[s] = neg_one;
    s = s + 1;
  }
  num_occ = 0;
  int cid = 0;
  while (cid < num_clauses) {
    int garb = cl_garb[cid];
    if (garb == 0) {
      int red = cl_red[cid];
      if (red == 0) {
        int off = cl_off[cid];
        int len = cl_len[cid];
        int k = 0;
        while (k < len) {
          if (num_occ < lits_cap) {
            int pos_idx = off + k;
            int lit = db_lits[pos_idx];
            int ls = lit_index (lit);
            int oid = num_occ;
            int prev_head = occ_head[ls];
            occ_cid[oid] = cid;
            occ_next[oid] = prev_head;
            occ_head[ls] = oid;
            num_occ = oid + 1;
          }
          k = k + 1;
        }
      }
    }
    cid = cid + 1;
  }
}

void CdclKernel::simplify_root_clauses () {
  if (unsat) {
    return;
  }
  if (level > 0) {
    backtrack (0);
  }
  int c0 = propagate ();
  if (c0 >= 0) {
    unsat = true;
    return;
  }

  int one = 1;
  bool changed = true;
  int max_rounds = max_var + 1;
  int round = 0;
  while (changed) {
    if (round >= max_rounds) {
      changed = false;
    } else {
      round = round + 1;
      changed = false;
      int cid = 0;
      while (cid < num_clauses) {
        int garb = cl_garb[cid];
        if (garb == 0) {
          int off = cl_off[cid];
          int len = cl_len[cid];
          bool drop_clause = false;
          int write_k = 0;
          int k = 0;
          while (k < len) {
            int src = off + k;
            int lit = db_lits[src];
            int lv = val (lit);
            if (lv > 0) {
              drop_clause = true;
            } else if (lv == 0) {
              bool dup = false;
              int m = 0;
              while (m < write_k) {
                int prev_pos = off + m;
                int prev = db_lits[prev_pos];
                if (prev == -lit) {
                  drop_clause = true;
                }
                if (prev == lit) {
                  dup = true;
                }
                m = m + 1;
              }
              if (!dup) {
                int dst = off + write_k;
                db_lits[dst] = lit;
                write_k = write_k + 1;
              }
            }
            k = k + 1;
          }
          if (drop_clause) {
            cl_garb[cid] = one;
          } else if (write_k == 0) {
            unsat = true;
            return;
          } else if (write_k == 1) {
            int u = db_lits[off];
            cl_garb[cid] = one;
            int uval = val (u);
            if (uval < 0) {
              unsat = true;
              return;
            }
            if (uval == 0) {
              assign_lit (u, -1);
              changed = true;
            }
          } else {
            cl_len[cid] = write_k;
          }
        }
        cid = cid + 1;
      }
      if (changed) {
        rebuild_watches ();
        int c1 = propagate ();
        if (c1 >= 0) {
          unsat = true;
          return;
        }
      }
    }
  }
  rebuild_watches ();
}

void CdclKernel::substitute_equiv_var (int v, int repr_lit) {
  int zero_idx = 0;
  int one_idx = 1;
  int one = 1;
  learnt_buf[zero_idx] = v;
  learnt_buf[one_idx] = -repr_lit;
  push_ext_from_learnt (v, 2);

  learnt_buf[zero_idx] = -v;
  learnt_buf[one_idx] = repr_lit;
  push_ext_from_learnt (-v, 2);

  int cid = 0;
  while (cid < num_clauses) {
    int garb = cl_garb[cid];
    if (garb == 0) {
      int off = cl_off[cid];
      int len = cl_len[cid];
      int k = 0;
      while (k < len) {
        int pos_idx = off + k;
        int lit = db_lits[pos_idx];
        if (lit == v) {
          db_lits[pos_idx] = repr_lit;
        } else if (lit == -v) {
          int neg_repr = -repr_lit;
          db_lits[pos_idx] = neg_repr;
        }
        k = k + 1;
      }
    }
    cid = cid + 1;
  }
  var_elim_buf[v] = one;
  eliminated_vars = eliminated_vars + 1;
}

void CdclKernel::decompose_round () {
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  int need_ext = num_ext + 4;
  int need_elits = num_ext_lits + 8;
  if (need_ext > ext_cap) {
    return;
  }
  if (need_elits > ext_lits_cap) {
    return;
  }

  build_irred_occ ();
  int v = 1;
  while (v <= max_var) {
    int el = var_elim_buf[v];
    int vv = val (v);
    if (el == 0) {
      if (vv == 0) {
        int can_ext = num_ext + 2;
        int can_elits = num_ext_lits + 4;
        if (can_ext <= ext_cap) {
          if (can_elits <= ext_lits_cap) {
            int found_repr = 0;
            int neg_v_slot = lit_index (-v);
            int oid1 = occ_head[neg_v_slot];
            int g1 = num_occ;
            while (oid1 >= 0) {
              if (g1 <= 0) {
                oid1 = -1;
              } else {
                g1 = g1 - 1;
                int c1 = occ_cid[oid1];
                oid1 = occ_next[oid1];
                int garb1 = cl_garb[c1];
                int len1 = cl_len[c1];
                if (garb1 == 0) {
                  if (len1 == 2) {
                    int off1 = cl_off[c1];
                    int off1_1 = off1 + 1;
                    int a0 = db_lits[off1];
                    int a1 = db_lits[off1_1];
                    int cand = 0;
                    if (a0 == -v) {
                      cand = a1;
                    } else if (a1 == -v) {
                      cand = a0;
                    }
                    if (cand != 0) {
                      int cv = abs_lit (cand);
                      if (cv != v) {
                        int cel = var_elim_buf[cv];
                        int cvv = val (cv);
                        if (cel == 0) {
                          if (cvv == 0) {
                            int pos_v_slot = lit_index (v);
                            int oid2 = occ_head[pos_v_slot];
                            int g2 = num_occ;
                            while (oid2 >= 0) {
                              if (g2 <= 0) {
                                oid2 = -1;
                              } else {
                                g2 = g2 - 1;
                                int c2 = occ_cid[oid2];
                                oid2 = occ_next[oid2];
                                int garb2 = cl_garb[c2];
                                int len2 = cl_len[c2];
                                if (garb2 == 0) {
                                  if (len2 == 2) {
                                    int off2 = cl_off[c2];
                                    int off2_1 = off2 + 1;
                                    int b0 = db_lits[off2];
                                    int b1 = db_lits[off2_1];
                                    if (b0 == v) {
                                      if (b1 == -cand) {
                                        found_repr = cand;
                                      }
                                    } else if (b1 == v) {
                                      if (b0 == -cand) {
                                        found_repr = cand;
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
                if (found_repr != 0) {
                  oid1 = -1;
                }
              }
            }
            if (found_repr != 0) {
              substitute_equiv_var (v, found_repr);
              simplify_root_clauses ();
              if (unsat) {
                return;
              }
              build_irred_occ ();
            }
          }
        }
      }
    }
    v = v + 1;
  }
}

void CdclKernel::subsume_round () {
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  build_irred_occ ();
  int one = 1;
  int zero = 0;
  int budget = 20000;
  int c1 = 0;
  while (c1 < num_clauses) {
    if (budget <= 0) {
      c1 = num_clauses;
    } else {
      int garb1 = cl_garb[c1];
      int len1 = cl_len[c1];
      if (garb1 == 0) {
        if (len1 >= 2) {
          if (len1 <= 8) {
            int off1 = cl_off[c1];
            int pivot = db_lits[off1];
            int p_slot = lit_index (pivot);
            int oid = occ_head[p_slot];
            int g = num_occ;
            while (oid >= 0) {
              if (g <= 0) {
                oid = -1;
              } else if (budget <= 0) {
                oid = -1;
              } else {
                g = g - 1;
                budget = budget - 1;
                int c2 = occ_cid[oid];
                oid = occ_next[oid];
                if (c2 != c1) {
                  int garb2 = cl_garb[c2];
                  int len2 = cl_len[c2];
                  if (garb2 == 0) {
                    if (len2 >= len1) {
                      int off2 = cl_off[c2];
                      bool all_in = true;
                      int k1 = 0;
                      while (k1 < len1) {
                        int idx1 = off1 + k1;
                        int lit1 = db_lits[idx1];
                        bool found = false;
                        int k2 = 0;
                        while (k2 < len2) {
                          int idx2 = off2 + k2;
                          int lit2 = db_lits[idx2];
                          if (lit2 == lit1) {
                            found = true;
                          }
                          k2 = k2 + 1;
                        }
                        if (!found) {
                          all_in = false;
                        }
                        k1 = k1 + 1;
                      }
                      if (all_in) {
                        int red2 = cl_red[c2];
                        if (red2 == 0) {
                          cl_red[c1] = zero;
                        }
                        cl_garb[c2] = one;
                      }
                    }
                  }
                }
              }
            }

            int np_slot = lit_index (-pivot);
            int noid = occ_head[np_slot];
            int ng = num_occ;
            while (noid >= 0) {
              if (ng <= 0) {
                noid = -1;
              } else if (budget <= 0) {
                noid = -1;
              } else {
                ng = ng - 1;
                budget = budget - 1;
                int c2 = occ_cid[noid];
                noid = occ_next[noid];
                if (c2 != c1) {
                  int garb2 = cl_garb[c2];
                  int len2 = cl_len[c2];
                  if (garb2 == 0) {
                    if (len2 >= len1) {
                      int off2 = cl_off[c2];
                      bool rest_in = true;
                      int k1 = 1;
                      while (k1 < len1) {
                        int idx1 = off1 + k1;
                        int lit1 = db_lits[idx1];
                        bool found = false;
                        int k2 = 0;
                        while (k2 < len2) {
                          int idx2 = off2 + k2;
                          int lit2 = db_lits[idx2];
                          if (lit2 == lit1) {
                            found = true;
                          }
                          k2 = k2 + 1;
                        }
                        if (!found) {
                          rest_in = false;
                        }
                        k1 = k1 + 1;
                      }
                      if (rest_in) {
                        bool removed_np = false;
                        int write_k = 0;
                        int k2 = 0;
                        while (k2 < len2) {
                          int idx2 = off2 + k2;
                          int lit2 = db_lits[idx2];
                          if (lit2 != -pivot) {
                            int dst = off2 + write_k;
                            db_lits[dst] = lit2;
                            write_k = write_k + 1;
                          } else {
                            removed_np = true;
                          }
                          k2 = k2 + 1;
                        }
                        if (removed_np) {
                          if (write_k == 1) {
                            int u = db_lits[off2];
                            cl_garb[c2] = one;
                            int uv = val (u);
                            if (uv < 0) {
                              unsat = true;
                              return;
                            }
                            if (uv == 0) {
                              assign_lit (u, -1);
                            }
                            simplify_root_clauses ();
                            if (unsat) {
                              return;
                            }
                            build_irred_occ ();
                            noid = -1;
                          } else if (write_k >= 2) {
                            cl_len[c2] = write_k;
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
      c1 = c1 + 1;
    }
  }
  rebuild_watches ();
}

void CdclKernel::probe_round () {
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  int probe_budget = 256;
  int v = 1;
  while (v <= max_var) {
    if (probe_budget <= 0) {
      v = max_var + 1;
    } else {
      int el = var_elim_buf[v];
      int vv = val (v);
      if (el == 0) {
        if (vv == 0) {
          probe_budget = probe_budget - 1;
          level = 1;
          int idx1 = 1;
          control_buf[idx1] = trail_sz;
          assign_lit (v, -1);
          int cf_pos = propagate ();
          backtrack (0);
          if (cf_pos >= 0) {
            int neg_v = -v;
            assign_lit (neg_v, -1);
            simplify_root_clauses ();
            if (unsat) {
              return;
            }
          } else {
            int vv2 = val (v);
            if (vv2 == 0) {
              level = 1;
              control_buf[idx1] = trail_sz;
              int neg_v = -v;
              assign_lit (neg_v, -1);
              int cf_neg = propagate ();
              backtrack (0);
              if (cf_neg >= 0) {
                assign_lit (v, -1);
                simplify_root_clauses ();
                if (unsat) {
                  return;
                }
              }
            }
          }
        }
      }
      v = v + 1;
    }
  }
}

void CdclKernel::vivify_round () {
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  int one = 1;
  int viv_budget = 512;
  int cid = 0;
  while (cid < num_clauses) {
    if (viv_budget <= 0) {
      cid = num_clauses;
    } else {
      int garb = cl_garb[cid];
      int red = cl_red[cid];
      int len = cl_len[cid];
      if (garb == 0) {
        if (red == 0) {
          if (len >= 2) {
            if (len <= 12) {
              viv_budget = viv_budget - 1;
              int off = cl_off[cid];
              int cpy = 0;
              while (cpy < len) {
                int src = off + cpy;
                int lit = db_lits[src];
                learnt_buf[cpy] = lit;
                cpy = cpy + 1;
              }
              int shorten_to = -1;
              int k = 0;
              int last_dec = len - 1;
              while (k < last_dec) {
                int lk = learnt_buf[k];
                int vk = val (lk);
                if (vk > 0) {
                  shorten_to = k + 1;
                  k = last_dec;
                } else if (vk == 0) {
                  if (level < max_var) {
                    int next_lvl = level + 1;
                    level = next_lvl;
                    control_buf[next_lvl] = trail_sz;
                    int neg_lk = -lk;
                    assign_lit (neg_lk, -1);
                    int cf = propagate ();
                    if (cf >= 0) {
                      shorten_to = k + 1;
                      k = last_dec;
                    } else {
                      k = k + 1;
                    }
                  } else {
                    k = last_dec;
                  }
                } else {
                  k = k + 1;
                }
              }
              backtrack (0);
              if (shorten_to == 1) {
                int u = learnt_buf[0];
                cl_garb[cid] = one;
                int uv = val (u);
                if (uv < 0) {
                  unsat = true;
                  return;
                }
                if (uv == 0) {
                  assign_lit (u, -1);
                }
                simplify_root_clauses ();
                if (unsat) {
                  return;
                }
              } else if (shorten_to >= 2) {
                if (shorten_to < len) {
                  int w = 0;
                  while (w < shorten_to) {
                    int lit = learnt_buf[w];
                    int dst = off + w;
                    db_lits[dst] = lit;
                    w = w + 1;
                  }
                  cl_len[cid] = shorten_to;
                  rebuild_watches ();
                }
              }
            }
          }
        }
      }
      cid = cid + 1;
    }
  }
}

void CdclKernel::bce_round () {
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  drop_redundant_clauses ();
  build_irred_occ ();
  if (num_occ >= lits_cap) {
    rebuild_watches ();
    return;
  }

  int zero_idx = 0;
  int one = 1;
  int v = 1;
  while (v <= max_var) {
    int el = var_elim_buf[v];
    int vv = val (v);
    if (el == 0) {
      if (vv == 0) {
        int next_ext = num_ext + 1;
        int next_elits = num_ext_lits + 1;
        if (next_ext <= ext_cap) {
          if (next_elits <= ext_lits_cap) {
            int pos_s = lit_index (v);
            int neg_s = lit_index (-v);
            int h_pos = occ_head[pos_s];
            int h_neg = occ_head[neg_s];
            if (h_neg < 0) {
              learnt_buf[zero_idx] = v;
              push_ext_from_learnt (v, 1);
              int oid = h_pos;
              int g = num_occ;
              while (oid >= 0) {
                if (g <= 0) {
                  oid = -1;
                } else {
                  g = g - 1;
                  int c = occ_cid[oid];
                  oid = occ_next[oid];
                  cl_garb[c] = one;
                }
              }
              var_elim_buf[v] = one;
              eliminated_vars = eliminated_vars + 1;
            } else if (h_pos < 0) {
              int neg_v = -v;
              learnt_buf[zero_idx] = neg_v;
              push_ext_from_learnt (neg_v, 1);
              int oid = h_neg;
              int g = num_occ;
              while (oid >= 0) {
                if (g <= 0) {
                  oid = -1;
                } else {
                  g = g - 1;
                  int c = occ_cid[oid];
                  oid = occ_next[oid];
                  cl_garb[c] = one;
                }
              }
              var_elim_buf[v] = one;
              eliminated_vars = eliminated_vars + 1;
            }
          }
        }
      }
    }
    v = v + 1;
  }

  build_irred_occ ();
  if (num_occ >= lits_cap) {
    rebuild_watches ();
    return;
  }

  int bce_budget = 4000;
  int cid = 0;
  while (cid < num_clauses) {
    if (bce_budget <= 0) {
      cid = num_clauses;
    } else {
      int garb = cl_garb[cid];
      int red = cl_red[cid];
      int len = cl_len[cid];
      if (garb == 0) {
        if (red == 0) {
          int next_ext = num_ext + 1;
          int next_elits = num_ext_lits + len;
          if (next_ext <= ext_cap) {
            if (next_elits <= ext_lits_cap) {
              int off = cl_off[cid];
              int k = 0;
              bool eliminated_c = false;
              while (k < len) {
                if (eliminated_c) {
                  k = len;
                } else if (bce_budget <= 0) {
                  k = len;
                } else {
                  int k_pos = off + k;
                  int pivot = db_lits[k_pos];
                  int np_s = lit_index (-pivot);
                  int oid = occ_head[np_s];
                  int g = num_occ;
                  bool all_taut = true;
                  while (oid >= 0) {
                    if (g <= 0) {
                      all_taut = false;
                      oid = -1;
                    } else if (bce_budget <= 0) {
                      all_taut = false;
                      oid = -1;
                    } else {
                      g = g - 1;
                      bce_budget = bce_budget - 1;
                      int d = occ_cid[oid];
                      oid = occ_next[oid];
                      int d_garb = cl_garb[d];
                      if (d != cid) {
                        if (d_garb == 0) {
                          int d_off = cl_off[d];
                          int d_len = cl_len[d];
                          bool pair_taut = false;
                          int vp = abs_lit (pivot);
                          int i1 = 0;
                          while (i1 < len) {
                            int p1 = off + i1;
                            int l1 = db_lits[p1];
                            int v1 = abs_lit (l1);
                            if (v1 != vp) {
                              int i2 = 0;
                              while (i2 < d_len) {
                                int p2 = d_off + i2;
                                int l2 = db_lits[p2];
                                if (l2 == -l1) {
                                  pair_taut = true;
                                }
                                i2 = i2 + 1;
                              }
                            }
                            i1 = i1 + 1;
                          }
                          if (!pair_taut) {
                            all_taut = false;
                            oid = -1;
                          }
                        }
                      }
                    }
                  }
                  if (all_taut) {
                    push_ext_clause_cid (pivot, cid);
                    cl_garb[cid] = one;
                    eliminated_c = true;
                  }
                  k = k + 1;
                }
              }
            }
          }
        }
      }
      cid = cid + 1;
    }
  }
  rebuild_watches ();
}

void CdclKernel::bve_round () {
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  drop_redundant_clauses ();
  build_irred_occ ();
  if (num_occ >= lits_cap) {
    rebuild_watches ();
    return;
  }

  int one = 1;
  int bve_budget = 256;
  int v = 1;
  while (v <= max_var) {
    if (bve_budget <= 0) {
      v = max_var + 1;
    } else {
      int el = var_elim_buf[v];
      int vv = val (v);
      if (el == 0) {
        if (vv == 0) {
          int pos_s = lit_index (v);
          int neg_s = lit_index (-v);
          int pos_cnt = 0;
          int neg_cnt = 0;
          int ext_lit_sum = 0;
          bool ok_collect = true;

          int oid = occ_head[pos_s];
          int g = num_occ;
          while (oid >= 0) {
            if (g <= 0) {
              ok_collect = false;
              oid = -1;
            } else {
              g = g - 1;
              int c = occ_cid[oid];
              oid = occ_next[oid];
              int cg = cl_garb[c];
              if (cg == 0) {
                if (pos_cnt < 8) {
                  pos_buf[pos_cnt] = c;
                  pos_cnt = pos_cnt + 1;
                  int clen = cl_len[c];
                  ext_lit_sum = ext_lit_sum + clen;
                } else {
                  ok_collect = false;
                  oid = -1;
                }
              }
            }
          }

          if (ok_collect) {
            oid = occ_head[neg_s];
            g = num_occ;
            while (oid >= 0) {
              if (g <= 0) {
                ok_collect = false;
                oid = -1;
              } else {
                g = g - 1;
                int d = occ_cid[oid];
                oid = occ_next[oid];
                int dg = cl_garb[d];
                if (dg == 0) {
                  if (neg_cnt < 8) {
                    neg_buf[neg_cnt] = d;
                    neg_cnt = neg_cnt + 1;
                    int dlen = cl_len[d];
                    ext_lit_sum = ext_lit_sum + dlen;
                  } else {
                    ok_collect = false;
                    oid = -1;
                  }
                }
              }
            }
          }

          if (ok_collect) {
            int max_res = pos_cnt + neg_cnt;
            int res_cnt = 0;
            int res_lits = 0;
            int pi = 0;
            while (pi < pos_cnt) {
              int c = pos_buf[pi];
              int coff = cl_off[c];
              int clen = cl_len[c];
              int ni = 0;
              while (ni < neg_cnt) {
                int d = neg_buf[ni];
                int doff = cl_off[d];
                int dlen = cl_len[d];
                bool taut = false;
                int rlen = 0;
                int kc = 0;
                while (kc < clen) {
                  int pc = coff + kc;
                  int lc = db_lits[pc];
                  if (lc != v) {
                    learnt_buf[rlen] = lc;
                    rlen = rlen + 1;
                  }
                  kc = kc + 1;
                }
                int kd = 0;
                while (kd < dlen) {
                  int pd = doff + kd;
                  int ld = db_lits[pd];
                  if (ld != -v) {
                    bool dup = false;
                    int m = 0;
                    while (m < rlen) {
                      int prev = learnt_buf[m];
                      if (prev == -ld) {
                        taut = true;
                      }
                      if (prev == ld) {
                        dup = true;
                      }
                      m = m + 1;
                    }
                    if (!taut) {
                      if (!dup) {
                        learnt_buf[rlen] = ld;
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
              int need_cl = num_clauses + res_cnt;
              int need_lits = num_lits + res_lits;
              int need_ext = num_ext + max_res;
              int need_elits = num_ext_lits + ext_lit_sum;
              if (need_cl <= clause_cap) {
                if (need_lits <= lits_cap) {
                  if (need_ext <= ext_cap) {
                    if (need_elits <= ext_lits_cap) {
                      bve_budget = bve_budget - 1;
                      int neg_v = -v;
                      int ni2 = neg_cnt;
                      while (ni2 > 0) {
                        ni2 = ni2 - 1;
                        int d = neg_buf[ni2];
                        push_ext_clause_cid (neg_v, d);
                      }
                      int pi2 = pos_cnt;
                      while (pi2 > 0) {
                        pi2 = pi2 - 1;
                        int c = pos_buf[pi2];
                        push_ext_clause_cid (v, c);
                      }

                      pi = 0;
                      while (pi < pos_cnt) {
                        int c = pos_buf[pi];
                        int coff = cl_off[c];
                        int clen = cl_len[c];
                        int ni = 0;
                        while (ni < neg_cnt) {
                          int d = neg_buf[ni];
                          int doff = cl_off[d];
                          int dlen = cl_len[d];
                          bool taut = false;
                          int rlen = 0;
                          int kc = 0;
                          while (kc < clen) {
                            int pc = coff + kc;
                            int lc = db_lits[pc];
                            if (lc != v) {
                              learnt_buf[rlen] = lc;
                              rlen = rlen + 1;
                            }
                            kc = kc + 1;
                          }
                          int kd = 0;
                          while (kd < dlen) {
                            int pd = doff + kd;
                            int ld = db_lits[pd];
                            if (ld != -v) {
                              bool dup = false;
                              int m = 0;
                              while (m < rlen) {
                                int prev = learnt_buf[m];
                                if (prev == -ld) {
                                  taut = true;
                                }
                                if (prev == ld) {
                                  dup = true;
                                }
                                m = m + 1;
                              }
                              if (!taut) {
                                if (!dup) {
                                  learnt_buf[rlen] = ld;
                                  rlen = rlen + 1;
                                }
                              }
                            }
                            kd = kd + 1;
                          }
                          if (!taut) {
                            if (rlen == 0) {
                              unsat = true;
                              return;
                            } else if (rlen == 1) {
                              int u = learnt_buf[0];
                              int uv = val (u);
                              if (uv < 0) {
                                unsat = true;
                                return;
                              }
                              if (uv == 0) {
                                assign_lit (u, -1);
                              }
                            } else {
                              append_learnt_buf (rlen, 0, rlen);
                            }
                          }
                          ni = ni + 1;
                        }
                        pi = pi + 1;
                      }

                      pi = 0;
                      while (pi < pos_cnt) {
                        int c = pos_buf[pi];
                        cl_garb[c] = one;
                        pi = pi + 1;
                      }
                      int ni3 = 0;
                      while (ni3 < neg_cnt) {
                        int d = neg_buf[ni3];
                        cl_garb[d] = one;
                        ni3 = ni3 + 1;
                      }

                      var_elim_buf[v] = one;
                      eliminated_vars = eliminated_vars + 1;
                      simplify_root_clauses ();
                      if (unsat) {
                        return;
                      }
                      build_irred_occ ();
                      if (num_occ >= lits_cap) {
                        rebuild_watches ();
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
      v = v + 1;
    }
  }
  rebuild_watches ();
}

void CdclKernel::preprocess () {
  if (unsat) {
    return;
  }
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  decompose_round ();
  if (unsat) {
    return;
  }
  subsume_round ();
  if (unsat) {
    return;
  }
  probe_round ();
  if (unsat) {
    return;
  }
  vivify_round ();
  if (unsat) {
    return;
  }
  bce_round ();
  if (unsat) {
    return;
  }
  bve_round ();
  if (unsat) {
    return;
  }
  simplify_root_clauses ();
}

void CdclKernel::inprocess () {
  if (unsat) {
    return;
  }
  backtrack (0);
  compact_clauses (false);
  simplify_root_clauses ();
  if (unsat) {
    return;
  }
  decompose_round ();
  if (unsat) {
    return;
  }
  subsume_round ();
  if (unsat) {
    return;
  }
  probe_round ();
  if (unsat) {
    return;
  }
  vivify_round ();
  if (unsat) {
    return;
  }
  bce_round ();
  if (unsat) {
    return;
  }
  bve_round ();
  if (unsat) {
    return;
  }
  simplify_root_clauses ();
  if (next_inprobe < 1000000000) {
    next_inprobe = conflicts + 6000;
  }
}

/*------------------------------------------------------------------------*/
// Verified Core CDCL Procedures
/*------------------------------------------------------------------------*/

int CdclKernel::propagate () {
  int neg_one = -1;
  while (propagated < trail_sz) {
    int p_idx = propagated;
    propagated = p_idx + 1;
    int true_lit = trail_buf[p_idx];
    int false_lit = -true_lit;
    int false_s = lit_index (false_lit);

    int wid = watch_head[false_s];
    watch_head[false_s] = neg_one;
    int guard = num_watches;

    while (wid >= 0) {
      if (guard <= 0) {
        wid = -1;
      } else {
        guard = guard - 1;
        int next_wid = watch_next[wid];
        int blit = watch_blit[wid];
        int cid = watch_cid[wid];
        int garb = cl_garb[cid];
        if (garb != 0) {
          wid = next_wid;
        } else {
          int bval = val (blit);
          if (bval > 0) {
            int cur_h = watch_head[false_s];
            watch_next[wid] = cur_h;
            watch_head[false_s] = wid;
            wid = next_wid;
          } else {
            int off = cl_off[cid];
            int len = cl_len[cid];
            int off1 = off + 1;
            int l0 = db_lits[off];
            int l1 = db_lits[off1];
            if (l0 == false_lit) {
              db_lits[off] = l1;
              db_lits[off1] = l0;
              l0 = l1;
              l1 = false_lit;
            }
            if (l1 != false_lit) {
              int cur_h = watch_head[false_s];
              watch_next[wid] = cur_h;
              watch_head[false_s] = wid;
              wid = next_wid;
            } else {
              int v0 = val (l0);
              if (v0 > 0) {
                watch_blit[wid] = l0;
                int cur_h = watch_head[false_s];
                watch_next[wid] = cur_h;
                watch_head[false_s] = wid;
                wid = next_wid;
              } else {
                int start_pos = cl_pos[cid];
                if (start_pos < 2) {
                  start_pos = 2;
                }
                if (start_pos > len) {
                  start_pos = 2;
                }
                int found_k = -1;
                int k = start_pos;
                while (k < len) {
                  int kp = off + k;
                  int lk = db_lits[kp];
                  int vk = val (lk);
                  if (vk >= 0) {
                    found_k = k;
                    k = len;
                  } else {
                    k = k + 1;
                  }
                }
                if (found_k < 0) {
                  k = 2;
                  while (k < start_pos) {
                    int kp = off + k;
                    int lk = db_lits[kp];
                    int vk = val (lk);
                    if (vk >= 0) {
                      found_k = k;
                      k = start_pos;
                    } else {
                      k = k + 1;
                    }
                  }
                }

                if (found_k >= 2) {
                  int fp = off + found_k;
                  int new_wlit = db_lits[fp];
                  db_lits[off1] = new_wlit;
                  db_lits[fp] = false_lit;
                  cl_pos[cid] = found_k;
                  int new_s = lit_index (new_wlit);
                  int new_h = watch_head[new_s];
                  watch_blit[wid] = l0;
                  watch_next[wid] = new_h;
                  watch_head[new_s] = wid;
                  wid = next_wid;
                } else {
                  int cur_h = watch_head[false_s];
                  watch_blit[wid] = l0;
                  watch_next[wid] = cur_h;
                  watch_head[false_s] = wid;
                  if (v0 < 0) {
                    int rem = next_wid;
                    int g2 = num_watches;
                    while (rem >= 0) {
                      if (g2 <= 0) {
                        rem = -1;
                      } else {
                        g2 = g2 - 1;
                        int nrem = watch_next[rem];
                        int h2 = watch_head[false_s];
                        watch_next[rem] = h2;
                        watch_head[false_s] = rem;
                        rem = nrem;
                      }
                    }
                    return cid;
                  } else {
                    assign_lit (l0, cid);
                    wid = next_wid;
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  return -1;
}

bool CdclKernel::lit_redundant (int lit) {
  int v = abs_lit (lit);
  int rcid = var_reason[v];
  if (rcid < 0) {
    return false;
  }
  int neg_lit = -lit;
  int off = cl_off[rcid];
  int len = cl_len[rcid];
  int k = 0;
  while (k < len) {
    int kp = off + k;
    int qlit = db_lits[kp];
    if (qlit != neg_lit) {
      int qv = abs_lit (qlit);
      int qlvl = var_level[qv];
      if (qlvl > 0) {
        int qseen = var_seen[qv];
        if (qseen == 0) {
          return false;
        }
      }
    }
    k = k + 1;
  }
  return true;
}

void CdclKernel::analyze (int confl_cid) {
  int coff0 = cl_off[confl_cid];
  int clen0 = cl_len[confl_cid];
  int max_lvl = 0;
  int k0 = 0;
  while (k0 < clen0) {
    int p0 = coff0 + k0;
    int l0 = db_lits[p0];
    int v0 = abs_lit (l0);
    int lv0 = var_level[v0];
    if (lv0 > max_lvl) {
      max_lvl = lv0;
    }
    k0 = k0 + 1;
  }
  if (max_lvl == 0) {
    backtrack (0);
    unsat = true;
    return;
  }
  if (max_lvl < level) {
    backtrack (max_lvl);
  }

  int one = 1;
  int zero = 0;
  int learnt_len = 1;
  int at_level = 0;
  int cur_cid = confl_cid;
  int skip_v = 0;
  int t_idx = trail_sz;
  int uip_lit = 0;
  bool done_uip = false;

  while (!done_uip) {
    if (cur_cid >= 0) {
      int off = cl_off[cur_cid];
      int len = cl_len[cur_cid];
      int k = 0;
      while (k < len) {
        int kp = off + k;
        int qlit = db_lits[kp];
        int qv = abs_lit (qlit);
        if (qv != skip_v) {
          int seen = var_seen[qv];
          if (seen == 0) {
            int qlvl = var_level[qv];
            if (qlvl > 0) {
              var_seen[qv] = one;
              bump_var (qv);
              if (qlvl >= level) {
                at_level = at_level + 1;
              } else {
                learnt_buf[learnt_len] = qlit;
                learnt_len = learnt_len + 1;
              }
            }
          }
        }
        k = k + 1;
      }
    } else {
      int dl = 1;
      while (dl <= level) {
        int d_pos = control_buf[dl];
        int d_true = trail_buf[d_pos];
        int qlit = -d_true;
        int qv = abs_lit (qlit);
        if (qv != skip_v) {
          int seen = var_seen[qv];
          if (seen == 0) {
            var_seen[qv] = one;
            bump_var (qv);
            if (dl >= level) {
              at_level = at_level + 1;
            } else {
              learnt_buf[learnt_len] = qlit;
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
        int cand_lit = trail_buf[t_idx];
        int cand_v = abs_lit (cand_lit);
        int cseen = var_seen[cand_v];
        if (cseen != 0) {
          int clvl = var_level[cand_v];
          if (clvl == level) {
            pivot_lit = cand_lit;
            pivot_v = cand_v;
            found_trail = true;
          }
        }
      }
    }

    at_level = at_level - 1;
    bump_var (pivot_v);
    if (at_level <= 0) {
      uip_lit = -pivot_lit;
      int zidx = 0;
      learnt_buf[zidx] = uip_lit;
      var_seen[pivot_v] = zero;
      done_uip = true;
    } else {
      int rcid = var_reason[pivot_v];
      var_seen[pivot_v] = zero;
      skip_v = pivot_v;
      cur_cid = rcid;
    }
  }

  int write_j = 1;
  int read_j = 1;
  while (read_j < learnt_len) {
    int lit = learnt_buf[read_j];
    bool red = lit_redundant (lit);
    if (!red) {
      learnt_buf[write_j] = lit;
      write_j = write_j + 1;
    } else {
      int rv = abs_lit (lit);
      var_seen[rv] = zero;
    }
    read_j = read_j + 1;
  }

  learnt_len = write_j;
  int clr_j = 1;
  while (clr_j < learnt_len) {
    int clit = learnt_buf[clr_j];
    int cv = abs_lit (clit);
    var_seen[cv] = zero;
    clr_j = clr_j + 1;
  }

  int bt_lvl = 0;
  if (learnt_len >= 2) {
    int best_idx = 1;
    int first_lit = learnt_buf[1];
    int first_v = abs_lit (first_lit);
    bt_lvl = var_level[first_v];
    int j = 2;
    while (j < learnt_len) {
      int jlit = learnt_buf[j];
      int jv = abs_lit (jlit);
      int jlvl = var_level[jv];
      if (jlvl > bt_lvl) {
        bt_lvl = jlvl;
        best_idx = j;
      }
      j = j + 1;
    }
    if (best_idx != 1) {
      int idx1 = 1;
      int tmp = learnt_buf[idx1];
      int best_lit = learnt_buf[best_idx];
      learnt_buf[idx1] = best_lit;
      learnt_buf[best_idx] = tmp;
    }
  }

  if (stamp_counter >= 1000000000) {
    int sv = 0;
    while (sv <= max_var) {
      lvl_stamp_buf[sv] = zero;
      sv = sv + 1;
    }
    stamp_counter = 1;
  }
  stamp_counter = stamp_counter + 1;
  int cur_stamp = stamp_counter;
  int glue = 1;
  int gj = 1;
  while (gj < learnt_len) {
    int glit = learnt_buf[gj];
    int gv = abs_lit (glit);
    int glvl = var_level[gv];
    int prev_st = lvl_stamp_buf[glvl];
    if (prev_st != cur_stamp) {
      lvl_stamp_buf[glvl] = cur_stamp;
      glue = glue + 1;
    }
    gj = gj + 1;
  }

  backtrack (bt_lvl);
  if (learnt_len == 1) {
    assign_lit (uip_lit, -1);
  } else {
    int need_c = num_clauses + 1;
    int need_l = num_lits + learnt_len;
    int need_w = num_watches + 2;
    bool need_compact = false;
    if (need_c > clause_cap) {
      need_compact = true;
    }
    if (need_l > lits_cap) {
      need_compact = true;
    }
    if (need_w > watch_cap) {
      need_compact = true;
    }
    if (need_compact) {
      compact_clauses (true);
    }
    int fit_c = num_clauses + 1;
    int fit_l = num_lits + learnt_len;
    int fit_w = num_watches + 2;
    bool can_append = true;
    if (fit_c > clause_cap) {
      can_append = false;
    }
    if (fit_l > lits_cap) {
      can_append = false;
    }
    if (fit_w > watch_cap) {
      can_append = false;
    }
    if (can_append) {
      int new_cid = append_learnt_buf (learnt_len, 1, glue);
      assign_lit (uip_lit, new_cid);
    } else {
      assign_lit (uip_lit, -1);
    }
  }
}

int CdclKernel::decide () {
  int best_v = 0;
  int best_act = -1;
  int v = 1;
  while (v <= max_var) {
    int el = var_elim_buf[v];
    if (el == 0) {
      int vv = val (v);
      if (vv == 0) {
        int act = var_activity[v];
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
  int next_lvl = level + 1;
  level = next_lvl;
  control_buf[next_lvl] = trail_sz;
  int ph = var_phase[best_v];
  int dlit = -best_v;
  if (ph >= 0) {
    dlit = best_v;
  }
  assign_lit (dlit, -1);
  return dlit;
}

int CdclKernel::compute_luby (int idx) {
  int size = 1;
  int mult = 1;
  int guard1 = 28;
  int target = idx;
  if (target < 1) {
    target = 1;
  }
  if (target > 100000000) {
    target = 100000000;
  }
  while (size < target) {
    if (guard1 <= 0) {
      target = size;
    } else {
      guard1 = guard1 - 1;
      size = 2 * size + 1;
      mult = 2 * mult;
    }
  }
  int cur = idx;
  if (cur < 1) {
    cur = 1;
  }
  int guard2 = 28;
  while (size > cur) {
    if (guard2 <= 0) {
      cur = size;
    } else {
      guard2 = guard2 - 1;
      int half = (size - 1) / 2;
      if (half <= 0) {
        cur = size;
      } else {
        size = half;
        mult = mult / 2;
        if (cur > size) {
          cur = cur - size;
        }
      }
    }
  }
  if (mult < 1) {
    mult = 1;
  }
  if (mult > 65536) {
    mult = 65536;
  }
  return mult;
}

void CdclKernel::restart () {
  backtrack (0);
  int lu = compute_luby (restart_idx);
  if (restart_idx < 100000000) {
    restart_idx = restart_idx + 1;
  }
  int delta = 64 * lu;
  if (conflicts < 1000000000) {
    next_restart = conflicts + delta;
  }
}

void CdclKernel::reduce_learned () {
  compact_clauses (false);
  if (conflicts < 1000000000) {
    next_reduce = conflicts + 2500;
  }
}

/*------------------------------------------------------------------------*/
// Verified Top-Level Solver Loop (`solve`)
/*------------------------------------------------------------------------*/

int CdclKernel::solve () {
  if (unsat) {
    return 20;
  }
  preprocess ();
  if (unsat) {
    return 20;
  }
  while (!unsat) {
    int confl = propagate ();
    if (confl >= 0) {
      if (conflicts < 1000000000) {
        conflicts = conflicts + 1;
      }
      if (level == 0) {
        unsat = true;
        return 20;
      }
      analyze (confl);
      if (unsat) {
        return 20;
      }
    } else {
      bool done_vars = all_assigned ();
      if (done_vars) {
        int bad = find_falsified_clause ();
        if (bad >= 0) {
          if (level == 0) {
            unsat = true;
            return 20;
          }
          analyze (bad);
          if (unsat) {
            return 20;
          }
        } else {
          extend_model ();
          return 10;
        }
      } else {
        bool did_epoch = false;
        if (restarts_rem > 0) {
          if (conflicts >= next_inprobe) {
            restarts_rem = restarts_rem - 1;
            inprocess ();
            if (unsat) {
              return 20;
            }
            did_epoch = true;
          } else if (level > 0) {
            if (conflicts >= next_restart) {
              restarts_rem = restarts_rem - 1;
              restart ();
              did_epoch = true;
            }
          }
        }
        if (!did_epoch) {
          if (conflicts >= next_reduce) {
            reduce_learned ();
          }
          int d = decide ();
          if (d == 0) {
            int bad2 = find_falsified_clause ();
            if (bad2 >= 0) {
              if (level == 0) {
                unsat = true;
                return 20;
              }
              analyze (bad2);
              if (unsat) {
                return 20;
              }
            } else {
              extend_model ();
              return 10;
            }
          }
        }
      }
    }
  }
  return 20;
}

} // namespace CaDiCaL
