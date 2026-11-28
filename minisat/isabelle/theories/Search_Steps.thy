(* Pure (C-free) account of the search loop and the top-level solve of the
   MiniSAT C port (c/minisat_search.c, INVARIANTS.md 3.5.1, 3.6): the
   search-loop invariant SL, its preservation by every branch of the loop
   (propagation steps, the conflict step search_conflict, the decision step
   search_decide, the restart step search_stop, database maintenance), and
   the exit facts that ms_solver_search / ms_solver_solve report.

   Database maintenance (ms_solver_simplify, ms_solver_reduce_db) is a
   hypothesis here: a step relation R with maint_ok F0 R.

   This theory imports no AutoCorres theory. *)
theory Search_Steps
  imports BCP_Steps Analyze_Steps
begin

section \<open>Scalar updates: counters, settings, conflict and model vectors\<close>

text \<open>Steps that write only statistics counters, float settings (decays,
  learnt-size adjustment, progress estimate), the conflict vector and the
  model vector: \<open>++conflicts\<close>, \<open>++decisions\<close>, \<open>++starts\<close>,
  \<open>ms_solver_var_decay\<close>, \<open>ms_solver_clause_decay\<close>, the
  \<open>learntsize_adjust\<close> block of \<open>search_conflict\<close>, \<open>progress_estimate\<close>
  in \<open>search_stop\<close>, and the initialisation in \<open>ms_solver_solve\<close>. The
  three counters read by W10 are unchanged.\<close>
definition srch_scal :: "cst \<Rightarrow> cst \<Rightarrow> bool" where
  "srch_scal cs cs' \<longleftrightarrow>
     (\<exists>c s cf m. cs' = cs\<lparr>ctr := c, cfg := s, confl := cf, model := m\<rparr>) \<and>
     dec_vars (ctr cs') = dec_vars (ctr cs) \<and> clauses_literals (ctr cs') = clauses_literals (ctr cs) \<and>
     learnts_literals (ctr cs') = learnts_literals (ctr cs)"

lemma srch_scal_refl: "srch_scal cs cs"
  unfolding srch_scal_def by (intro conjI exI[of _ "ctr cs"] exI[of _ "cfg cs"] exI[of _ "confl cs"]
    exI[of _ "model cs"]) simp_all

lemma srch_scal_trans: "srch_scal a b \<Longrightarrow> srch_scal b c \<Longrightarrow> srch_scal a c"
  unfolding srch_scal_def by (elim conjE exE) force

lemma srch_scalD:
  assumes "srch_scal cs cs'"
  shows "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
    "pol cs' = pol cs" "dec cs' = dec cs" "seen cs' = seen cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
    "act cs' = act cs" "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs" "tcap cs' = tcap cs"
    "dirties cs' = dirties cs" "wl cs' = wl cs" "ar cs' = ar cs" "cls cs' = cls cs" "lrn cs' = lrn cs"
    "hp cs' = hp cs" "hix cs' = hix cs" "stk cs' = stk cs" "tocl cs' = tocl cs" "asm cs' = asm cs"
    "addtmp cs' = addtmp cs" "hooks cs' = hooks cs"
    "dec_vars (ctr cs') = dec_vars (ctr cs)" "clauses_literals (ctr cs') = clauses_literals (ctr cs)"
    "learnts_literals (ctr cs') = learnts_literals (ctr cs)"
  using assms unfolding srch_scal_def by auto

lemma srch_scal_derived:
  assumes "srch_scal cs cs'"
  shows "dl cs' = dl cs" "clits cs' = clits cs" "db_refs cs' = db_refs cs" "lv cs' = lv cs"
    "tlast cs' = tlast cs" "\<alpha> cs' = \<alpha> cs" "level_at cs' = level_at cs"
  using srch_scalD[OF assms]
  by (simp_all add: dl_def clits_def cl_def db_refs_def lv_def tlast_def \<alpha>_def rootlen_def
      level_at_def fun_eq_iff)

lemma srch_scal_W8: "srch_scal cs cs' \<Longrightarrow> W8 cs' = W8 cs"
  using srch_scalD[of cs cs'] by (simp add: W8_def)

theorem srch_scal_wf: "srch_scal cs cs' \<Longrightarrow> solver_wf cs \<Longrightarrow> solver_wf cs'"
  by (rule wf_frame) (simp_all add: srch_scalD srch_scal_W8 solver_wfD(9))

lemma srch_scal_m7: "srch_scal cs cs' \<Longrightarrow> solver_wf_m7 cs' = solver_wf_m7 cs"
  using srch_scalD[of cs cs'] srch_scal_derived[of cs cs'] srch_scal_W8[of cs cs']
    W0_cong[of cs' cs] W1_cong[of cs' cs] W2_cong[of cs' cs] W3_cong[of cs' cs] W4_cong[of cs' cs]
    bcp_W5_cong[of cs' cs] bcp_W6_cong[of cs' cs] bcp_W9_cong[of cs' cs] bcp_W11_cong[of cs' cs]
    W10_cong[of cs' cs]
  by (simp add: solver_wf_m7_def)

lemma srch_scal_wl_inv: "srch_scal cs cs' \<Longrightarrow> wl_inv Q cs' = wl_inv Q cs"
  using srch_scalD[of cs cs'] by (intro wl_inv_cong) simp_all

lemma srch_scal_AINV: "srch_scal cs cs' \<Longrightarrow> AINV F0 cs' = AINV F0 cs"
  using srch_scalD[of cs cs'] srch_scal_derived[of cs cs'] by (simp add: AINV_def)

lemma srch_scal_ASM: "srch_scal cs cs' \<Longrightarrow> ASM cs' = ASM cs"
  using srch_scalD[of cs cs'] srch_scal_derived[of cs cs'] by (simp add: ASM_def)

lemma srch_scal_DC: "srch_scal cs cs' \<Longrightarrow> DC cs' = DC cs"
  using srch_scalD[of cs cs'] by (intro DC_cong) simp_all

lemma srch_scal_CM: "srch_scal cs cs' \<Longrightarrow> CM cs' cr qc = CM cs cr qc"
  using srch_scalD[of cs cs'] srch_scal_derived[of cs cs'] srch_scal_m7[of cs cs']
    srch_scal_wl_inv[of cs cs'] by (simp add: CM_def false_lit_def)

section \<open>The search-loop invariant\<close>

text \<open>The facts kept by the loop besides \<open>solver_wf\<close> (INVARIANTS 2.3,
  ``search-loop state''): \<open>ok\<close>, the abstract invariant, assumption
  tracking, the configuration condition DC (needed for SAT totality), the
  assumption vector fixed to \<open>A\<close>, and an empty conflict vector
  (\<open>ms_solver_solve\<close> clears it; only the assumption-failure exit writes
  it). The C-level conjuncts \<open>0 < learntsize_adjust_cnt\<close> and the
  \<open>conflict_count\<close> bound concern only absence of overflow and are not
  part of this pure invariant.\<close>
definition PF :: "formula \<Rightarrow> lit list \<Rightarrow> cst \<Rightarrow> bool" where
  "PF F0 A cs \<longleftrightarrow> ok cs \<and> AINV F0 cs \<and> ASM cs \<and> DC cs \<and> asm cs = A \<and> confl cs = []"

definition SL :: "formula \<Rightarrow> lit list \<Rightarrow> cst \<Rightarrow> bool" where
  "SL F0 A cs \<longleftrightarrow> solver_wf cs \<and> PF F0 A cs"

lemma PFD:
  assumes "PF F0 A cs"
  shows "ok cs" "AINV F0 cs" "ASM cs" "DC cs" "asm cs = A" "confl cs = []" "solver_inv F0 (\<alpha> cs)"
  using assms by (simp_all add: PF_def AINV_def ainv_def)

lemma SLD:
  assumes "SL F0 A cs"
  shows "solver_wf cs" "PF F0 A cs" "ok cs" "AINV F0 cs" "ASM cs" "DC cs" "asm cs = A" "confl cs = []"
    "solver_inv F0 (\<alpha> cs)" "wl_inv (qh cs) cs"
  using assms PFD[of F0 A cs] solver_wfD(8)[of cs] by (simp_all add: SL_def W7_def)

lemma srch_scal_PF: "srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow> PF F0 A cs' = PF F0 A cs"
  using srch_scalD[of cs cs'] srch_scal_AINV[of cs cs'] srch_scal_ASM[of cs cs'] srch_scal_DC[of cs cs']
  by (simp add: PF_def)

theorem srch_scal_SL: "srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow> SL F0 A cs \<Longrightarrow> SL F0 A cs'"
  using srch_scal_PF srch_scal_wf by (simp add: SL_def)

text \<open>Fields not touched by the steps of the lower layers.\<close>
lemma srch_untouched [simp]:
  "confl (enq cs l r) = confl cs" "model (enq cs l r) = model cs"
  "asm (set_lits cs r L') = asm cs" "confl (set_lits cs r L') = confl cs"
  "asm (attach_eff cs r) = asm cs" "confl (attach_eff cs r) = confl cs" "model (attach_eff cs r) = model cs"
  "asm (clause_bump cs A ci) = asm cs" "confl (clause_bump cs A ci) = confl cs"
  "model (clause_bump cs A ci) = model cs"
  "asm (cancel cs lev H IX) = asm cs" "confl (cancel cs lev H IX) = confl cs"
  "model (cancel cs lev H IX) = model cs" "ok (cancel cs lev H IX) = ok cs"
  "asm (new_level cs) = asm cs" "confl (new_level cs) = confl cs" "model (new_level cs) = model cs"
  "asm (pick cs H IX rd seed) = asm cs" "confl (pick cs H IX rd seed) = confl cs"
  "model (pick cs H IX rd seed) = model cs"
  "ok (new_level cs) = ok cs" "ok (pick cs H IX rd seed) = ok cs"
  by (simp_all add: enq_def set_lits_def attach_eff_def Let_def clause_bump_def cancel_def
      new_level_def pick_def)

lemma srch_clits_upd [simp]:
  "clits (cs\<lparr>asm := a, confl := c, model := m\<rparr>) = clits cs" "clits (cs\<lparr>model := m\<rparr>) = clits cs"
  "clits (cs\<lparr>ok := b\<rparr>) = clits cs" "clits (cs\<lparr>confl := c\<rparr>) = clits cs"
  by (simp_all add: clits_def cl_def fun_eq_iff)

lemma srch_clits_wl_dirties [simp]: "clits (cs\<lparr>wl := W, dirties := D\<rparr>) = clits cs"
  by (simp add: clits_def cl_def fun_eq_iff)

section \<open>Propagation keeps PF (c/minisat_bcp.c, steps of BCP_Steps)\<close>

lemma PF_wl_upd: "PF F0 A (cs\<lparr>wl := W\<rparr>) = PF F0 A cs"
  by (simp add: PF_def AINV_def ASM_def DC_def aux_unfolds)

lemma PF_wl_dirties_upd: "PF F0 A (cs\<lparr>wl := W, dirties := D\<rparr>) = PF F0 A cs"
  by (simp add: PF_def AINV_def ASM_def DC_def \<alpha>_def rootlen_def dl_def lv_def)

lemma PF_qh_upd: "PF F0 A (cs\<lparr>qh := n\<rparr>) = PF F0 A cs"
  by (simp add: PF_def AINV_def ASM_def DC_def aux_unfolds)

lemma PF_clean_all: "solver_wf cs \<Longrightarrow> PF F0 A (clean_all_eff cs) = PF F0 A cs"
  using clean_all_wf(5)[of cs] PF_wl_dirties_upd by metis

lemma PF_keep: "PF F0 A (keep_eff cs p K w' P) = PF F0 A cs"
  by (simp add: keep_eff_def PF_wl_upd)

text \<open>Enqueue with a reason: assumption tracking needs only W0 and W1
  (\<open>enq_ASM\<close> of Assign_Steps assumes all of \<open>solver_wf\<close>).\<close>
lemma srch_enq_ASM:
  assumes W0: "W0 cs" and W1: "W1 cs" and pre: "enq_pre cs l" and asm: "ASM cs" and ao: "asm_ok cs l r"
  shows "ASM (enq cs l r)"
proof -
  let ?v = "lit_var l" and ?M = "trail cs" and ?c = "enq cs l r"
  have v_lt: "?v < nv cs" using pre by (simp add: enq_pre_def valid_lit_def)
  have len: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs" using W0 by (simp_all add: W0_def)
  have notin: "?v \<notin> lit_var ` set ?M"
    using W1_unassigned_not_in_trail[OF W1] pre by (simp add: enq_pre_def)
  have ne: "lit_var x \<noteq> ?v" "?v \<noteq> lit_var x" if "x \<in> set ?M" for x
    using notin that by (metis image_eqI)+
  have lv_old: "lv ?c (lit_var x) = lv cs (lit_var x)" if "x \<in> set ?M" for x
    using ne[OF that] by (simp add: lv_def)
  have lv_new: "lv ?c ?v = dl cs" using v_lt len by (simp add: lv_def)
  show ?thesis
    unfolding ASM_def
  proof (rule conjI; intro allI impI)
    fix i assume i: "i < length (trail ?c)"
      and h: "rsn ?c ! lit_var (trail ?c ! i) = cref_undef \<and> 0 < lv ?c (lit_var (trail ?c ! i)) \<and>
              lv ?c (lit_var (trail ?c ! i)) \<le> length (asm ?c)"
    show "trail ?c ! i = asm ?c ! (lv ?c (lit_var (trail ?c ! i)) - 1)"
    proof (cases "i < length ?M")
      case True
      then have m: "?M ! i \<in> set ?M" by simp
      then show ?thesis using asm True h ne[OF m] lv_old[OF m] by (simp add: ASM_def nth_append)
    next
      case False
      then have "i = length ?M" using i by simp
      then show ?thesis using h ao lv_new v_lt len by (simp add: asm_ok_def)
    qed
  next
    fix k assume k: "k < min (dl ?c) (length (asm ?c))"
    then have "asm cs ! k \<in> set ?M" "lv cs (lit_var (asm cs ! k)) \<le> k + 1"
      using asm by (simp_all add: ASM_def)
    then show "asm ?c ! k \<in> set (trail ?c) \<and> lv ?c (lit_var (asm ?c ! k)) \<le> k + 1"
      using lv_old by simp
  qed
qed

lemma srch_enq_pre:
  assumes "W0 cs" "W1 cs" "valid_lit (nv cs) l" "l \<notin> set (trail cs)" "lit_neg l \<notin> set (trail cs)"
  shows "enq_pre cs l"
  using assigned_lit_cases[OF assms(1-3)] assms(3-5) by (simp add: enq_pre_def true_lit_def false_lit_def)

text \<open>The unit step of propagation (\<open>step_unit\<close>).\<close>
theorem PF_enq_reason:
  assumes pf: "PF F0 A cs" and wf: "W0 cs" "W1 cs" "W2 cs" "W5 cs"
    and vl: "valid_lit (nv cs) l" and un: "l \<notin> set (trail cs)" "lit_neg l \<notin> set (trail cs)"
    and rdb: "r \<in> db_refs cs" and r0: "clits cs r ! 0 = l"
    and rf: "\<forall>l'\<in>set (tl (clits cs r)). lit_neg l' \<in> set (trail cs)"
  shows "PF F0 A (enq cs l r)"
proof -
  note P = PFD[OF pf]
  have inv: "solver_inv F0 (\<alpha> (enq cs l r))" by (rule bcp_enq_alpha[OF P(7) wf(2,3,4) vl un rdb r0 rf])
  have "r \<noteq> cref_undef" by (rule W5_db_ref_ne_undef[OF wf(4) rdb])
  then have ao: "asm_ok cs l r" by (simp add: asm_ok_def)
  have "ASM (enq cs l r)" by (rule srch_enq_ASM[OF wf(1,2) srch_enq_pre[OF wf(1,2) vl un] P(3) ao])
  then show ?thesis using inv P by (simp add: PF_def AINV_def ainv_def enq_DC)
qed

text \<open>Literal permutation inside a database clause (\<open>step_swap\<close>,
  \<open>step_move\<close>).\<close>
theorem PF_set_lits:
  assumes pf: "PF F0 A cs" and W5: "W5 cs" and rdb: "r \<in> db_refs cs"
    and pm: "mset L' = mset (clits cs r)"
  shows "PF F0 A (set_lits cs r L')"
proof -
  note P = PFD[OF pf]
  have aw: "arena_wf (ar cs)" using W5 by (simp add: W5_def)
  have arr: "r \<in> arefs (ar cs)" using W5_alive[OF W5 rdb] by (simp add: alive_def)
  note SP = set_lits_props[OF aw arr, where L'=L']
  have inv: "solver_inv F0 (\<alpha> (set_lits cs r L'))" by (rule perm_alpha[OF W5 rdb pm P(7)])
  have asm': "ASM (set_lits cs r L') = ASM cs" by (simp add: ASM_def aux_unfolds)
  have st: "set (clits (set_lits cs r L') r') = set (clits cs r')" if "r' \<in> set (cls cs)" for r'
  proof -
    have "r' \<in> arefs (ar cs)" using W5_alive[OF W5, of r'] that by (simp add: db_refs_def alive_def)
    then show ?thesis using SP(3) mset_lits(2)[OF pm] by simp
  qed
  have "DC (set_lits cs r L') = DC cs" unfolding DC_def using st by simp
  then show ?thesis using inv P asm' by (simp add: PF_def AINV_def ainv_def)
qed

theorem PF_swap:
  assumes "PF F0 A cs" "W5 cs" "r \<in> db_refs cs"
  shows "PF F0 A (set_lits cs r (swap01 (clits cs r)))"
  using PF_set_lits[OF assms swap01_props(1)] W5_clause[OF assms(2,3)] by simp

theorem PF_move:
  assumes pf: "PF F0 A cs" and W5: "W5 cs" and rdb: "r \<in> db_refs cs" and k: "k < length (clits cs r)"
  shows "PF F0 A (move_eff cs p K P r k)"
proof -
  have "1 < length (clits cs r)" using W5_clause[OF W5 rdb] by simp
  then have "mset ((clits cs r)[1 := clits cs r ! k, k := clits cs r ! 1]) = mset (clits cs r)"
    using mset_swap[of k "clits cs r" 1] k by simp
  then have "PF F0 A (set_lits cs r ((clits cs r)[1 := clits cs r ! k, k := clits cs r ! 1]))"
    by (rule PF_set_lits[OF pf W5 rdb])
  then show ?thesis by (simp add: move_eff_def Let_def PF_wl_upd)
qed

text \<open>Entry and exits of \<open>ms_solver_propagate\<close>: the loop runs on
  \<open>clean_all_eff\<close> of a loop-head state; every step above keeps \<open>PF\<close>.\<close>
theorem srch_prop_entry:
  assumes "SL F0 A cs"
  shows "PO (clean_all_eff cs)" "PF F0 A (clean_all_eff cs)"
  using PO_entry[OF SLD(1,3)[OF assms]] SLD(2)[OF assms] PF_clean_all[OF SLD(1)[OF assms]] by simp_all

theorem srch_prop_exit:
  assumes "PO cs" "qh cs = length (trail cs)" "PF F0 A cs"
  shows "SL F0 A cs" "wl_inv (length (trail cs)) cs"
  using PO_exit[OF assms(1,2)] assms(3) by (simp_all add: SL_def)

section \<open>Exit facts reported by the search\<close>

text \<open>\<open>TRUE\<close> (INVARIANTS 3.6.3/3.6.5): the state is not cancelled, every
  decision variable is assigned and every assumption level is open.\<close>
definition srch_sat :: "formula \<Rightarrow> lit list \<Rightarrow> cst \<Rightarrow> bool" where
  "srch_sat F0 A cs \<longleftrightarrow>
     SL F0 A cs \<and> qh cs = length (trail cs) \<and> (\<forall>v<nv cs. dec cs ! v = 1 \<longrightarrow> assigned cs v) \<and>
     length A \<le> dl cs"

text \<open>\<open>FALSE\<close>: either the conflict vector is still empty and the formula
  is unsatisfiable (level-0 conflict, or \<open>simplify\<close> found the database
  inconsistent), or it holds a final conflict over the assumptions. After a
  level-0 conflict the state is in conflict mode: W7 may fail until
  \<open>ms_solver_solve\<close> sets \<open>ok := false\<close>; hence only \<open>solver_wf_m7\<close> in the
  first case.\<close>
definition srch_false :: "formula \<Rightarrow> lit list \<Rightarrow> cst \<Rightarrow> bool" where
  "srch_false F0 A cs \<longleftrightarrow>
     solver_wf_m7 cs \<and> AINV F0 cs \<and> DC cs \<and> asm cs = A \<and> \<not> sat_under F0 A \<and>
     (confl cs = [] \<longrightarrow> \<not> satisfiable F0) \<and>
     (confl cs \<noteq> [] \<longrightarrow> solver_wf cs \<and> ok cs \<and> qh cs = length (trail cs) \<and> F0 \<Turnstile>c confl cs \<and>
                        (\<forall>l\<in>set (confl cs). lit_neg l \<in> set A))"

text \<open>\<open>UNDEF\<close> (from \<open>search_stop\<close> only): back at level 0, loop invariant
  intact, propagation complete.\<close>
definition srch_undef :: "formula \<Rightarrow> lit list \<Rightarrow> cst \<Rightarrow> bool" where
  "srch_undef F0 A cs \<longleftrightarrow> SL F0 A cs \<and> tlim cs = [] \<and> qh cs = length (trail cs)"

theorem srch_sat_model:
  assumes "srch_sat F0 A cs" "\<forall>v<nv cs. ass cs ! v \<noteq> 2 \<longrightarrow> \<sigma> v = (ass cs ! v = 0)"
  shows "models \<sigma> F0 \<and> (\<forall>a\<in>set A. lit_true \<sigma> a)"
proof -
  have sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and d: "\<forall>v<nv cs. dec cs ! v = 1 \<longrightarrow> assigned cs v" and al: "length A \<le> dl cs"
    using assms(1) by (simp_all add: srch_sat_def)
  note S = SLD[OF sl]
  show ?thesis using sat_sound_ASM[OF S(1,4,3,6) q d assms(2) S(5)] al S(7) by simp
qed

section \<open>The conflict step \<open>search_conflict\<close> (INVARIANTS 3.6.2)\<close>

lemma wf_except_W7_m7: "wf_except_W7 cs = solver_wf_m7 cs"
  by (simp add: wf_except_W7_def solver_wf_m7_def)

lemma CMD:
  assumes "CM cs cr qc"
  shows "solver_wf_m7 cs" "wf_except_W7 cs" "ok cs" "cr \<in> db_refs cs" "\<forall>l\<in>set (clits cs cr). false_lit cs l"
    "tlast cs \<le> qc" "wl_inv qc cs" "qh cs = length (trail cs)"
  using assms by (simp_all add: CM_def wf_except_W7_m7)

text \<open>Conflict at decision level 0 (line 116): \<open>FALSE\<close>, state unchanged.\<close>
theorem srch_conflict_root:
  assumes cm: "CM cs cr qc" and pf: "PF F0 A cs" and d0: "dl cs = 0"
  shows "srch_false F0 A cs"
proof -
  note C = CMD[OF cm] and P = PFD[OF pf]
  have t: "tlim cs = []" using d0 by (simp add: dl_def)
  have u: "\<not> satisfiable F0" by (rule unsat_level0_conflict[OF P(2) C(3,4) t C(5)])
  then show ?thesis using C(1) P unsat_not_sat_under by (simp add: srch_false_def)
qed

text \<open>Analysis runs on states \<open>ca\<close> in the frame of the conflict-mode
  state \<open>cs\<close> (Analyze_Steps); its result is \<open>learn_ok cs K bj\<close>.\<close>
lemma srch_ana_transfer:
  assumes cm: "CM cs cr qc" and pf: "PF F0 A cs" and fr: "ana_frame cs ca" and w9: "W9 ca"
  shows "wf_except_W7 ca" "tlast ca \<le> qc" "wl_inv qc ca" "PF F0 A ca" "solver_inv F0 (\<alpha> ca)" "W2 ca"
proof -
  note C = CMD[OF cm] and P = PFD[OF pf] and T = analyze_post_frame[OF fr w9]
  show w: "wf_except_W7 ca" by (rule T(1)[OF C(2)])
  show "tlast ca \<le> qc" using T(3) C(6) by simp
  show "wl_inv qc ca" using T(2) C(7) by simp
  show pfa: "PF F0 A ca" using P T(6,7,8) ana_frame_DC[OF fr] fr by (simp add: PF_def ana_frame_def)
  show "solver_inv F0 (\<alpha> ca)" by (rule PFD(7)[OF pfa])
  show "W2 ca" using w by (simp add: wf_except_W7_def)
qed

lemma srch_cancel_PF:
  assumes "W2 cs" "PF F0 A cs"
  shows "PF F0 A (cancel cs lev H IX)"
proof -
  note P = PFD[OF assms(2)]
  have "ok (cancel cs lev H IX) = ok cs" "asm (cancel cs lev H IX) = asm cs"
    "confl (cancel cs lev H IX) = confl cs" by (simp_all add: cancel_def)
  then show ?thesis
    using P cancel_AINV[OF assms(1) P(2)] cancel_ASM_W2[OF assms(1) P(3)] cancel_DC
    by (simp add: PF_def)
qed

text \<open>Unit learnt clause (\<open>|K| = 1\<close>, \<open>bj = 0\<close>).\<close>
theorem srch_conflict_unit:
  assumes cm: "CM cs cr qc" and pf: "PF F0 A cs" and fr: "ana_frame cs ca" and w9: "W9 ca"
    and lo: "learn_ok cs K bj" and one: "length K = 1" and hp: "cancel_heap ca bj H IX"
  shows "SL F0 A (enq (cancel ca bj H IX) (hd K) cref_undef)"
    "dl (enq (cancel ca bj H IX) (hd K) cref_undef) = 0"
proof -
  note T = srch_ana_transfer[OF cm pf fr w9]
  have lo': "learn_ok ca K bj" by (rule learn_ok_frame[OF lo fr w9])
  note U = learn_unit_step[OF lo' one T(2,3) hp PFD(2)[OF T(4)] PFD(3)[OF T(4)]]
  have pc: "PF F0 A (cancel ca bj H IX)" by (rule srch_cancel_PF[OF T(6,4)])
  then show "SL F0 A (enq (cancel ca bj H IX) (hd K) cref_undef)"
    using U(1,2,3) PFD[OF pc] by (simp add: SL_def PF_def enq_DC)
  show "dl (enq (cancel ca bj H IX) (hd K) cref_undef) = 0" by (rule U(4))
qed

text \<open>Learnt clause of length \<open>\<ge> 2\<close>: \<open>ms_arena_alloc\<close>, push to
  \<open>learnts\<close>, attach, \<open>clause_bump\<close>, enqueue with the new reason. The
  allocation is specified by its effect on the logical arena (INVARIANTS
  3.0.6: the new slot is appended, all old slots are kept).\<close>
definition alloc_ok :: "arena_abs \<Rightarrow> arena_abs \<Rightarrow> 32 word \<Rightarrow> lit list \<Rightarrow> bool" where
  "alloc_ok A A' r K \<longleftrightarrow>
     arena_wf A' \<and> a_xfield A' = a_xfield A \<and> r \<notin> arefs A \<and> arefs A' = insert r (arefs A) \<and>
     (\<forall>r'\<in>arefs A. aclause A' r' = aclause A r' \<and> alive A' r' = alive A r') \<and>
     alive A' r \<and> c_lits (aclause A' r) = K \<and> c_learnt (aclause A' r) \<and> c_mark (aclause A' r) = 0 \<and>
     (\<forall>s\<in>set (a_slots A'). s \<in> set (a_slots A) \<or> s = a_slots A' ! aidx A' r)"

definition srch_push :: "cst \<Rightarrow> arena_abs \<Rightarrow> 32 word \<Rightarrow> cst" where
  "srch_push cs A' r = cs\<lparr>ar := A', lrn := lrn cs @ [r]\<rparr>"

lemma srch_push_sel [simp]:
  "ar (srch_push cs A' r) = A'" "lrn (srch_push cs A' r) = lrn cs @ [r]"
  "cls (srch_push cs A' r) = cls cs" "trail (srch_push cs A' r) = trail cs"
  "tlim (srch_push cs A' r) = tlim cs" "lvl (srch_push cs A' r) = lvl cs" "rsn (srch_push cs A' r) = rsn cs"
  "ass (srch_push cs A' r) = ass cs" "nv (srch_push cs A' r) = nv cs" "qh (srch_push cs A' r) = qh cs"
  "ok (srch_push cs A' r) = ok cs" "dec (srch_push cs A' r) = dec cs" "wl (srch_push cs A' r) = wl cs"
  "dirties (srch_push cs A' r) = dirties cs" "asm (srch_push cs A' r) = asm cs"
  "confl (srch_push cs A' r) = confl cs" "seen (srch_push cs A' r) = seen cs"
  "dl (srch_push cs A' r) = dl cs" "lv (srch_push cs A' r) = lv cs"
  "db_refs (srch_push cs A' r) = insert r (db_refs cs)"
  by (auto simp: srch_push_def dl_def lv_def db_refs_def fun_eq_iff)

lemma W5_db_arefs: "W5 cs \<Longrightarrow> r \<in> db_refs cs \<Longrightarrow> r \<in> arefs (ar cs)"
  using W5_alive by (simp add: alive_def)

lemma srch_alloc_facts:
  assumes W5: "W5 cs" and al: "alloc_ok (ar cs) A' r K"
  shows "r \<notin> db_refs cs"
    "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> cl (srch_push cs A' r) r' = cl cs r'"
    "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> clits (srch_push cs A' r) r' = clits cs r'"
    "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> alive A' r' = alive (ar cs) r'"
    "clits (srch_push cs A' r) r = K" "c_learnt (cl (srch_push cs A' r) r)"
    "c_mark (cl (srch_push cs A' r) r) = 0"
  using al W5_db_arefs[OF W5] by (auto simp: alloc_ok_def cl_def clits_def)

lemma srch_push_alpha:
  assumes W5: "W5 cs" and al: "alloc_ok (ar cs) A' r K"
  shows "\<alpha> (srch_push cs A' r) = (\<alpha> cs)\<lparr>learnt := learnt (\<alpha> cs) @ [K]\<rparr>"
proof -
  note F = srch_alloc_facts[OF W5 al]
  have "map (clits (srch_push cs A' r)) (cls cs) = map (clits cs) (cls cs)"
    "map (clits (srch_push cs A' r)) (lrn cs) = map (clits cs) (lrn cs)"
    using F(3) W5_db_arefs[OF W5] by (auto simp: db_refs_def)
  then show ?thesis using F(5) by (simp add: \<alpha>_def rootlen_def)
qed

lemma srch_push_drop:
  assumes "r \<notin> db_refs cs"
  shows "drop_refs {r} (srch_push cs A' r) = cs\<lparr>ar := A'\<rparr>"
proof -
  have "filter (\<lambda>r'. r' \<notin> {r}) (cls cs) = cls cs" "filter (\<lambda>r'. r' \<notin> {r}) (lrn cs) = lrn cs"
    using assms by (auto simp: db_refs_def intro: filter_True)
  then show ?thesis by (simp add: drop_refs_def srch_push_def)
qed

theorem srch_push_attach_pre:
  assumes wf: "solver_wf cs" and al: "alloc_ok (ar cs) A' r K"
    and K: "2 \<le> length K" "distinct (map lit_var K)" "\<forall>l\<in>set K. valid_lit (nv cs) l"
  shows "attach_pre (srch_push cs A' r) r"
proof -
  note W = solver_wfD[OF wf]
  note F = srch_alloc_facts[OF W(6) al]
  let ?c = "srch_push cs A' r" and ?d = "cs\<lparr>ar := A'\<rparr>"
  have aw: "arena_wf (ar cs)" and nx: "\<not> a_xfield (ar cs)"
    and nrl: "\<forall>s\<in>set (a_slots (ar cs)). \<not> s_reloced s" and dis: "distinct (cls cs @ lrn cs)"
    and alv: "{r. alive (ar cs) r} = db_refs cs"
    and lc: "\<forall>r\<in>set (cls cs). \<not> c_learnt (cl cs r)" and ll: "\<forall>r\<in>set (lrn cs). c_learnt (cl cs r)"
    and cc: "\<forall>r\<in>db_refs cs. 2 \<le> length (clits cs r) \<and> distinct (map lit_var (clits cs r)) \<and>
                 (\<forall>l\<in>set (clits cs r). valid_lit (nv cs) l) \<and> c_mark (cl cs r) = 0"
    and fm: "\<forall>s\<in>set (a_slots (ar cs)). s_freed s \<longleftrightarrow> c_mark (s_cl s) = 1"
    using W(6) by (simp_all add: W5_def)
  have aw': "arena_wf A'" and nx': "\<not> a_xfield A'" and ar': "arefs A' = insert r (arefs (ar cs))"
    and ral: "alive A' r" and sl: "\<forall>s\<in>set (a_slots A'). s \<in> set (a_slots (ar cs)) \<or> s = a_slots A' ! aidx A' r"
    using al nx by (simp_all add: alloc_ok_def)
  have dba: "db_refs cs \<subseteq> arefs (ar cs)" using W5_db_arefs[OF W(6)] by blast
  have new: "\<not> s_freed (a_slots A' ! aidx A' r)" "\<not> s_reloced (a_slots A' ! aidx A' r)"
    "c_mark (s_cl (a_slots A' ! aidx A' r)) = 0"
    using ral F(7) by (simp_all add: alive_def cl_def aclause_def)
  have W5c: "W5 ?c" unfolding W5_def
  proof (intro conjI)
    show "arena_wf (ar ?c)" "\<not> a_xfield (ar ?c)" using aw' nx' by simp_all
    show "\<forall>s\<in>set (a_slots (ar ?c)). \<not> s_reloced s" using sl nrl new by auto
    show "distinct (cls ?c @ lrn ?c)" using dis F(1) by (auto simp: db_refs_def)
    show "{r'. alive (ar ?c) r'} = db_refs ?c"
    proof (rule set_eqI)
      fix r' show "r' \<in> {r'. alive (ar ?c) r'} \<longleftrightarrow> r' \<in> db_refs ?c"
      proof (cases "r' = r")
        case True then show ?thesis using ral by simp
      next
        case False
        have "alive A' r' \<longleftrightarrow> alive (ar cs) r'"
        proof (cases "r' \<in> arefs (ar cs)")
          case True then show ?thesis using F(4) by simp
        next
          case nA: False
          then have "\<not> alive (ar cs) r'" by (simp add: alive_def)
          moreover have "\<not> alive A' r'" using nA False ar' by (simp add: alive_def)
          ultimately show ?thesis by simp
        qed
        then show ?thesis using alv False by (simp add: set_eq_iff)
      qed
    qed
    show "\<forall>r'\<in>set (cls ?c). \<not> c_learnt (cl ?c r')"
      using lc F(2) dba by (auto simp: db_refs_def)
    show "\<forall>r'\<in>set (lrn ?c). c_learnt (cl ?c r')"
      using ll F(2,6) dba by (auto simp: db_refs_def)
    show "\<forall>r'\<in>db_refs ?c. 2 \<le> length (clits ?c r') \<and> distinct (map lit_var (clits ?c r')) \<and>
                 (\<forall>l\<in>set (clits ?c r'). valid_lit (nv ?c) l) \<and> c_mark (cl ?c r') = 0"
      using cc F(2,3,5,7) dba K by auto
    show "\<forall>s\<in>set (a_slots (ar ?c)). s_freed s \<longleftrightarrow> c_mark (s_cl s) = 1"
      using sl fm new by auto
  qed
  have W4c: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    let ?\<rho> = "rsn cs ! lit_var (trail cs ! i)"
    have w: "W4_at cs i" using W(5) i by (simp add: W4_alt)
    show "W4_at ?c i" unfolding W4_at_def
    proof (rule conjI; intro impI)
      assume "rsn ?c ! lit_var (trail ?c ! i) \<noteq> cref_undef"
      then have a: "alive (ar cs) ?\<rho>" "?\<rho> \<in> db_refs cs" "clits cs ?\<rho> ! 0 = trail cs ! i"
        "\<forall>l'\<in>set (tl (clits cs ?\<rho>)). lit_neg l' \<in> set (take i (trail cs))"
        using w by (simp_all add: W4_at_def)
      have ra: "?\<rho> \<in> arefs (ar cs)" using a(1) by (simp add: alive_def)
      show "alive (ar ?c) (rsn ?c ! lit_var (trail ?c ! i)) \<and> rsn ?c ! lit_var (trail ?c ! i) \<in> db_refs ?c \<and>
            clits ?c (rsn ?c ! lit_var (trail ?c ! i)) ! 0 = trail ?c ! i \<and>
            (\<forall>l'\<in>set (tl (clits ?c (rsn ?c ! lit_var (trail ?c ! i)))). lit_neg l' \<in> set (take i (trail ?c)))"
        using a F(3,4)[OF ra] by simp
    next
      assume "rsn ?c ! lit_var (trail ?c ! i) = cref_undef \<and> 0 < lv ?c (lit_var (trail ?c ! i))"
      then show "i = nat (tlim ?c ! (lv ?c (lit_var (trail ?c ! i)) - 1))"
        using w by (simp add: W4_at_def)
    qed
  qed
  have drop: "drop_refs {r} ?c = ?d" by (rule srch_push_drop[OF F(1)])
  have c0: "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> clits ?d r' = clits cs r' \<and> alive (ar ?d) r' = alive (ar cs) r'"
    using F(3,4) by (simp add: clits_def cl_def)
  have dbc0: "db_refs ?d = db_refs cs" by (simp add: db_refs_def)
  have P6: "\<forall>x<2 * nv cs. \<forall>w\<in>set (fst (wl cs ! x)).
        wref w \<in> arefs (ar cs) \<and> valid_lit (nv cs) (wblk w) \<and>
        (alive (ar cs) (wref w) \<longrightarrow>
           int x \<in> {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} \<and>
           wblk w \<in> set (clits cs (wref w))) \<and>
        (\<not> alive (ar cs) (wref w) \<longrightarrow> snd (wl cs ! x))"
    and Q6: "\<forall>r\<in>db_refs cs. \<forall>k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    and R6: "\<forall>x<2 * nv cs. snd (wl cs ! x) \<longrightarrow> int x \<in> set (dirties cs)"
    using W(7) by (simp_all add: W6_def)
  have W6c: "W6 (drop_refs {r} ?c)"
    unfolding drop W6_def
  proof (intro conjI)
    show "\<forall>x<2 * nv ?d. \<forall>w\<in>set (fst (wl ?d ! x)).
        wref w \<in> arefs (ar ?d) \<and> valid_lit (nv ?d) (wblk w) \<and>
        (alive (ar ?d) (wref w) \<longrightarrow>
           int x \<in> {lit_neg (clits ?d (wref w) ! 0), lit_neg (clits ?d (wref w) ! 1)} \<and>
           wblk w \<in> set (clits ?d (wref w))) \<and>
        (\<not> alive (ar ?d) (wref w) \<longrightarrow> snd (wl ?d ! x))"
    proof (intro allI impI ballI)
    fix x w assume x: "x < 2 * nv ?d" and w: "w \<in> set (fst (wl ?d ! x))"
    have p: "wref w \<in> arefs (ar cs) \<and> valid_lit (nv cs) (wblk w) \<and>
        (alive (ar cs) (wref w) \<longrightarrow>
           int x \<in> {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} \<and>
           wblk w \<in> set (clits cs (wref w))) \<and>
        (\<not> alive (ar cs) (wref w) \<longrightarrow> snd (wl cs ! x))" using P6 x w by simp
    then have e: "clits ?d (wref w) = clits cs (wref w)" "alive (ar ?d) (wref w) = alive (ar cs) (wref w)"
      using c0 by blast+
    show "wref w \<in> arefs (ar ?d) \<and> valid_lit (nv ?d) (wblk w) \<and>
        (alive (ar ?d) (wref w) \<longrightarrow>
           int x \<in> {lit_neg (clits ?d (wref w) ! 0), lit_neg (clits ?d (wref w) ! 1)} \<and>
           wblk w \<in> set (clits ?d (wref w))) \<and>
        (\<not> alive (ar ?d) (wref w) \<longrightarrow> snd (wl ?d ! x))"
      using p e ar' by simp
    qed
    show "\<forall>r'\<in>db_refs ?d. \<forall>k<2. count_list (map wref (fst (wl ?d ! nat (lit_neg (clits ?d r' ! k))))) r' = 1"
    proof (intro ballI allI impI)
    fix r' k assume r': "r' \<in> db_refs ?d" and k: "k < (2::nat)"
    then have "clits ?d r' = clits cs r'" using c0 dba dbc0 by blast
    then show "count_list (map wref (fst (wl ?d ! nat (lit_neg (clits ?d r' ! k))))) r' = 1"
      using Q6 r' k dbc0 by simp
    qed
    show "\<forall>x<2 * nv ?d. snd (wl ?d ! x) \<longrightarrow> int x \<in> set (dirties ?d)"
    proof (intro allI impI)
    fix x assume "x < 2 * nv ?d" "snd (wl ?d ! x)"
    then show "int x \<in> set (dirties ?d)" using R6 by simp
    qed
  qed
  have nw: "\<forall>x<2 * nv ?c. \<forall>w\<in>set (fst (wl ?c ! x)). wref w \<noteq> r"
    using P6 al by (auto simp: alloc_ok_def)
  have W10c: "W10 (drop_refs {r} ?c)"
  proof -
    have "(\<Sum>r'\<in>set (cls cs). length (clits ?d r')) = (\<Sum>r'\<in>set (cls cs). length (clits cs r'))"
      "(\<Sum>r'\<in>set (lrn cs). length (clits ?d r')) = (\<Sum>r'\<in>set (lrn cs). length (clits cs r'))"
      using c0 dba by (auto simp: db_refs_def intro!: sum.cong)
    then show ?thesis using W(11) unfolding drop by (simp add: W10_def)
  qed
  have "W0 ?c" using W(1) W0_cong[of ?c cs] by (simp add: srch_push_def)
  moreover have "W1 ?c" using W(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using W(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using W(4) W3_cong[of ?c cs] by simp
  moreover have "W8 ?c" using W(9) by (simp add: W8_def srch_push_def)
  moreover have "W9 ?c" using W(10) by (simp add: W9_def)
  moreover have "W11 ?c" using W(12) by (simp add: W11_def srch_push_def)
  ultimately show ?thesis using W4c W5c W6c nw W10c by (simp add: attach_pre_def)
qed

text \<open>The long learnt-clause step. W7 holds for the new clause once its
  asserting literal \<open>hd K\<close> is enqueued: \<open>hd K\<close> is a true literal at level
  \<open>bj = lv (K ! 1)\<close> (finding F5: \<open>attach\<close> runs before the enqueue).\<close>
theorem srch_conflict_long:
  assumes cm: "CM cs cr qc" and pf: "PF F0 A cs" and fr: "ana_frame cs ca" and w9: "W9 ca"
    and lo: "learn_ok cs K bj" and two: "2 \<le> length K" and hp: "cancel_heap ca bj H IX"
    and al: "alloc_ok (ar (cancel ca bj H IX)) A' r K"
    and ae: "act_equiv (ar (attach_eff (srch_push (cancel ca bj H IX) A' r) r)) A''"
  shows "SL F0 A (enq (clause_bump (attach_eff (srch_push (cancel ca bj H IX) A' r) r) A'' ci) (hd K) r)"
    "dl (enq (clause_bump (attach_eff (srch_push (cancel ca bj H IX) A' r) r) A'' ci) (hd K) r) = bj"
proof -
  note T = srch_ana_transfer[OF cm pf fr w9]
  have lo': "learn_ok ca K bj" by (rule learn_ok_frame[OF lo fr w9])
  note LL = learn_long_step[OF lo' two T(2,3) hp T(5)]
  let ?c1 = "cancel ca bj H IX"
  let ?c2 = "srch_push ?c1 A' r"
  let ?c3 = "attach_eff ?c2 r"
  let ?c4 = "clause_bump ?c3 A'' ci"
  let ?c5 = "enq ?c4 (hd K) r"
  have wf1: "solver_wf ?c1" by (rule LL(1))
  note W1 = solver_wfD[OF wf1]
  have la: "2 \<le> length K" "F0 \<Turnstile>c K" "enq_pre ?c1 (hd K)"
    "\<forall>l\<in>set (tl K). lit_neg l \<in> set (trail ?c1) \<and> lv ?c1 (lit_var l) \<le> dl ?c1"
    "lv ?c1 (lit_var (K ! 1)) = dl ?c1" "distinct (map lit_var K)" "\<forall>l\<in>set K. valid_lit (nv ?c1) l"
    using LL(2) unfolding learn_attach_ok_def by blast+
  have pf1: "PF F0 A ?c1" by (rule srch_cancel_PF[OF T(6,4)])
  note P1 = PFD[OF pf1]
  have dl1: "dl ?c1 = bj" using learn_cancel(1)[OF lo'] .
  note F = srch_alloc_facts[OF W1(6) al]
  have ap: "attach_pre ?c2 r" by (rule srch_push_attach_pre[OF wf1 al la(1,6,7)])
  have m3: "solver_wf_m7 ?c3" by (rule attach_wf[OF ap])
  have fr34: "ana_frame ?c3 ?c4" by (rule clause_bump_frame[OF solver_wf_m7D(8)[OF m3] ae])
  have w94: "W9 ?c4" using solver_wf_m7D(9)[OF m3] by (simp add: W9_def clause_bump_def)
  have m4: "solver_wf_m7 ?c4"
    using ana_frame_wf_except_W7[OF _ fr34 w94] m3 by (simp add: wf_except_W7_m7)
  note D34 = ana_frame_derived[OF fr34] and R34 = ana_frameD[OF fr34]
  have cl4: "clits ?c4 = clits ?c2" using D34(1) by simp
  have Kne: "K \<noteq> []" using two by auto
  have K0: "K \<noteq> []" "hd K = K ! 0" "hd K \<in> set K"
    using Kne hd_conv_nth[OF Kne] hd_in_set[OF Kne] by simp_all
  have rK: "clits ?c4 r = K" using cl4 F(5) by simp
  have nv4: "nv ?c4 = nv ?c1" "trail ?c4 = trail ?c1" "ass ?c4 = ass ?c1" "lvl ?c4 = lvl ?c1"
    "db_refs ?c4 = insert r (db_refs ?c1)" "qh ?c4 = qh ?c1" "ok ?c4 = ok ?c1" "rsn ?c4 = rsn ?c1"
    "tlim ?c4 = tlim ?c1" "asm ?c4 = asm ?c1" "confl ?c4 = confl ?c1" "dec ?c4 = dec ?c1"
    "cls ?c4 = cls ?c1"
    using R34 by (simp_all add: db_refs_def)
  have vl: "valid_lit (nv ?c4) (hd K)" using la(7) K0(3) nv4(1) by simp
  have un1: "hd K \<notin> set (trail ?c1)" "lit_neg (hd K) \<notin> set (trail ?c1)"
    using assigned_lit_cases[OF W1(1,2), of "hd K"] la(3) by (auto simp: enq_pre_def true_lit_def false_lit_def)
  have un: "hd K \<notin> set (trail ?c4)" "lit_neg (hd K) \<notin> set (trail ?c4)" using un1 nv4(2) by simp_all
  have rdb: "r \<in> db_refs ?c4" using nv4(5) by simp
  have r0: "clits ?c4 r ! 0 = hd K" using rK K0 by simp
  have rf: "\<forall>l'\<in>set (tl (clits ?c4 r)). lit_neg l' \<in> set (trail ?c4)" using rK la(4) nv4(2) by simp
  have m5: "solver_wf_m7 ?c5" by (rule bcp_enq_wf[OF m4 vl un rdb r0 rf])
  \<comment> \<open>W7 of the final state\<close>
  have vnot: "lit_var (hd K) \<notin> lit_var ` set (trail ?c1)"
    using unassigned_var[OF W1(2) valid_lit_ok[OF vl[unfolded nv4(1)]] un1] .
  have lenl: "lit_var (hd K) < length (lvl ?c1)" using vl W1(1) nv4(1) by (simp add: valid_lit_def W0_def)
  have lv5: "lv ?c5 u = (if u = lit_var (hd K) then dl ?c1 else lv ?c1 u)" for u
    using lenl nv4(4,9) by (simp add: enq_def lv_def dl_def)
  have q1: "qh ?c1 \<le> length (trail ?c1)" using W1(4) by (simp add: W3_def)
  have wq1: "wl_inv (qh ?c1) ?c1" using W1(8) P1(1) by (simp add: W7_def)
  have cl5: "\<And>r'. r' \<in> arefs (ar ?c1) \<Longrightarrow> clits ?c5 r' = clits ?c1 r'" using cl4 F(3) by simp
  have dba: "db_refs ?c1 \<subseteq> arefs (ar ?c1)" using W5_db_arefs[OF W1(6)] by blast
  have wl5: "wl_inv (qh ?c5) ?c5"
    unfolding wl_inv_def
  proof (intro ballI allI impI)
    fix r' k assume r': "r' \<in> db_refs ?c5" and k: "k < (2::nat)"
      and f: "lit_neg (clits ?c5 r' ! k) \<in> set (take (qh ?c5) (trail ?c5))"
    have tk: "take (qh ?c5) (trail ?c5) = take (qh ?c1) (trail ?c1)" using q1 nv4(2,6) by simp
    show "\<exists>K'\<in>set (clits ?c5 r'). K' \<in> set (trail ?c5) \<and> lv ?c5 (lit_var K') \<le> lv ?c5 (lit_var (clits ?c5 r' ! k))"
    proof (cases "r' = r")
      case True
      have "hd K \<in> set (clits ?c5 r')" using True rK K0(3) by simp
      moreover have "hd K \<in> set (trail ?c5)" by simp
      moreover have "lv ?c5 (lit_var (hd K)) \<le> lv ?c5 (lit_var (clits ?c5 r' ! k))"
      proof (cases "k = 0")
        case True then show ?thesis using \<open>r' = r\<close> rK K0 by simp
      next
        case False
        then have k1: "k = 1" using k by simp
        have "map lit_var K ! 1 \<noteq> map lit_var K ! 0"
          using la(6) two by (subst nth_eq_iff_index_eq) auto
        then have "lit_var (K ! 1) \<noteq> lit_var (hd K)" using K0(2) nth_map[of 0 K lit_var] two by (simp add: Kne)
        then show ?thesis using \<open>r' = r\<close> rK k1 lv5 la(5) by simp
      qed
      ultimately show ?thesis by blast
    next
      case False
      then have r1: "r' \<in> db_refs ?c1" using r' nv4(5) by simp
      have e: "clits ?c5 r' = clits ?c1 r'" using cl5 dba r1 by blast
      have f1: "lit_neg (clits ?c1 r' ! k) \<in> set (take (qh ?c1) (trail ?c1))" using f by (simp only: tk e)
      obtain K' where K': "K' \<in> set (clits ?c1 r')" "K' \<in> set (trail ?c1)"
        "lv ?c1 (lit_var K') \<le> lv ?c1 (lit_var (clits ?c1 r' ! k))"
        using wq1 r1 k f1 unfolding wl_inv_def by blast
      have n1: "lit_var K' \<noteq> lit_var (hd K)" using K'(2) vnot by (metis image_eqI)
      have "lit_var (lit_neg (clits ?c1 r' ! k)) \<in> lit_var ` set (trail ?c1)"
        using f1 by (meson in_set_takeD image_eqI)
      then have n2: "lit_var (clits ?c1 r' ! k) \<noteq> lit_var (hd K)" using vnot by auto
      show ?thesis using K' n1 n2 lv5 e nv4(2) by (intro bexI[of _ K']) simp_all
    qed
  qed
  have wf5: "solver_wf ?c5" using m5 wl5 by (simp add: solver_wf_m7_iff W7_def)
  \<comment> \<open>abstract invariant\<close>
  have al2: "\<alpha> ?c2 = (\<alpha> ?c1)\<lparr>learnt := learnt (\<alpha> ?c1) @ [K]\<rparr>" by (rule srch_push_alpha[OF W1(6) al])
  have "\<alpha> ?c4 = \<alpha> ?c2" using D34(14) by simp
  then have inv4: "solver_inv F0 (\<alpha> ?c4)" using inv_learn[OF P1(7) la(2)] al2 by simp
  have m4D: "W1 ?c4" "W2 ?c4" "W5 ?c4" using solver_wf_m7D[OF m4] by simp_all
  have inv5: "solver_inv F0 (\<alpha> ?c5)" by (rule bcp_enq_alpha[OF inv4 m4D vl un rdb r0 rf])
  \<comment> \<open>assumption tracking\<close>
  have asm4: "ASM ?c4 = ASM ?c1" using nv4 by (simp add: ASM_def aux_unfolds)
  have pre4: "enq_pre ?c4 (hd K)" using la(3) nv4 by (simp add: enq_pre_def assigned_def)
  have "r \<noteq> cref_undef" by (rule W5_db_ref_ne_undef[OF m4D(3) rdb])
  then have ao: "asm_ok ?c4 (hd K) r" by (simp add: asm_ok_def)
  have asm5: "ASM ?c5"
    by (rule srch_enq_ASM[OF solver_wf_m7D(1,2)[OF m4] pre4 _ ao]) (use asm4 P1(3) in simp)
  \<comment> \<open>configuration condition\<close>
  have "DC ?c2 = DC ?c1"
  proof -
    have "\<forall>r'\<in>set (cls ?c1). clits ?c2 r' = clits ?c1 r'" using F(3) dba by (auto simp: db_refs_def)
    then show ?thesis by (simp add: DC_def)
  qed
  moreover have "DC ?c3 = DC ?c2" by (rule DC_cong) simp_all
  moreover have "DC ?c4 = DC ?c3" by (rule clause_bump_DC[OF ae])
  ultimately have dc5: "DC ?c5" using P1(4) enq_DC by simp
  show "SL F0 A ?c5"
    using wf5 inv5 asm5 dc5 P1 nv4 by (simp add: SL_def PF_def AINV_def ainv_def)
  show "dl ?c5 = bj" using dl1 nv4(9) by (simp add: dl_def)
qed

text \<open>The tail of \<open>search_conflict\<close> (decays, learnt-size adjustment,
  progress report) and the conflict counters are scalar updates.\<close>
corollary srch_conflict_tail:
  "SL F0 A cs \<Longrightarrow> srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow> SL F0 A cs'"
  using srch_scal_SL by blast

section \<open>Database maintenance (hypothesis)\<close>

text \<open>\<open>ms_solver_simplify\<close> (at level 0) and \<open>ms_solver_reduce_db\<close> are
  modelled by a step relation \<open>R\<close> that keeps the invariants and the
  search-loop facts. \<open>simplify\<close> may set \<open>ok := false\<close> (inconsistent root
  database); then \<open>AINV\<close> gives unsatisfiability. The relation is proved for
  the two functions elsewhere (Maintain_Steps).\<close>
definition maint_ok :: "formula \<Rightarrow> (cst \<Rightarrow> cst \<Rightarrow> bool) \<Rightarrow> bool" where
  "maint_ok F0 R \<longleftrightarrow>
     (\<forall>cs cs'. R cs cs' \<longrightarrow> solver_wf cs \<longrightarrow> ok cs \<longrightarrow> AINV F0 cs \<longrightarrow> ASM cs \<longrightarrow> DC cs \<longrightarrow>
        qh cs = length (trail cs) \<longrightarrow>
        solver_wf cs' \<and> AINV F0 cs' \<and> ASM cs' \<and> DC cs' \<and> asm cs' = asm cs \<and> confl cs' = confl cs \<and>
        (ok cs' \<longrightarrow> qh cs' = length (trail cs')))"

theorem srch_maint:
  assumes mo: "maint_ok F0 R" and st: "R cs cs'" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
  shows "ok cs' \<Longrightarrow> SL F0 A cs' \<and> qh cs' = length (trail cs')"
    "\<not> ok cs' \<Longrightarrow> srch_false F0 A cs'"
proof -
  note S = SLD[OF sl]
  have M: "solver_wf cs'" "AINV F0 cs'" "ASM cs'" "DC cs'" "asm cs' = A" "confl cs' = []"
    "ok cs' \<longrightarrow> qh cs' = length (trail cs')"
    using mo st S(1,3,4,5,6) q S(7,8) unfolding maint_ok_def by metis+
  show "ok cs' \<Longrightarrow> SL F0 A cs' \<and> qh cs' = length (trail cs')" using M by (simp add: SL_def PF_def)
  assume "\<not> ok cs'"
  then have "\<not> satisfiable F0" "\<not> sat_under F0 A" using unsat_not_ok[OF M(2)] by blast+
  then show "srch_false F0 A cs'" using M by (simp add: srch_false_def solver_wf_m7_iff)
qed

section \<open>The decision step \<open>search_decide\<close> (INVARIANTS 3.6.3)\<close>

text \<open>All lemmas of this section start from a state after maintenance with
  \<open>SL\<close> and complete propagation (\<open>qh = |M|\<close>, so W7 is the full
  two-watched-literal invariant). \<open>dl < INT_MAX - 1\<close> is the success
  condition of \<open>ms_solver_new_decision_level\<close> (finding E2).\<close>

text \<open>Assumption already true (line 170): open a dummy level.\<close>
theorem srch_assume_true:
  assumes sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
    and lt: "dl cs < length A" and tr: "A ! dl cs \<in> set (trail cs)"
  shows "SL F0 A (new_level cs)" "qh (new_level cs) = length (trail (new_level cs))"
    "dl (new_level cs) = Suc (dl cs)"
proof -
  note S = SLD[OF sl]
  have wf: "solver_wf (new_level cs)" by (rule new_level_wf[OF S(1) q d])
  have asm: "ASM (new_level cs)" by (rule new_level_ASM[OF S(1,5)]) (use tr S(7) in simp)
  show "SL F0 A (new_level cs)"
    using wf asm S new_level_AINV new_level_DC by (simp add: SL_def PF_def new_level_def)
  show "qh (new_level cs) = length (trail (new_level cs))" using q by (simp add: new_level_def)
  show "dl (new_level cs) = Suc (dl cs)" by (simp add: new_level_def dl_def)
qed

text \<open>Assumption false (lines 172-174): \<open>analyze_final (\<not>a)\<close> stores
  \<open>Cf\<close> in the conflict vector; at level 0 it is \<open>[\<not>a]\<close> (line 207),
  otherwise the loop exit of Analyze_Steps (\<open>fin_inv\<close> at \<open>rootlen\<close>).\<close>
theorem srch_assume_false:
  assumes sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and lt: "dl cs < length A" and fl: "lit_neg (A ! dl cs) \<in> set (trail cs)"
    and fin: "(tlim cs = [] \<and> Cf = [lit_neg (A ! dl cs)]) \<or>
              (\<exists>sn. fin_inv cs (lit_neg (A ! dl cs)) sn (rootlen cs) Cf)"
  shows "srch_false F0 A (cs\<lparr>confl := Cf\<rparr>)"
proof -
  note S = SLD[OF sl] and W = solver_wfD[OF S(1)]
  let ?a = "A ! dl cs"
  have aA: "?a \<in> set A" using lt by simp
  have "Cf \<noteq> [] \<and> hd Cf = lit_neg ?a \<and> G cs \<Turnstile>c Cf \<and> (\<forall>l\<in>set (tl Cf). lit_neg l \<in> set A)"
    using fin
  proof
    assume h: "tlim cs = [] \<and> Cf = [lit_neg ?a]"
    then show ?thesis using L_FINAL_root[OF W(2,3) _ fl] by simp
  next
    assume "\<exists>sn. fin_inv cs (lit_neg ?a) sn (rootlen cs) Cf"
    then obtain sn where fi: "fin_inv cs (lit_neg ?a) sn (rootlen cs) Cf" by blast
    then have fv: "final_inv cs (lit_neg ?a) (seen_set sn) (rootlen cs) Cf" by (simp add: fin_inv_def)
    have "G cs \<Turnstile>c Cf" by (rule fin_exit(1)[OF W(2,3) fi])
    moreover have "\<forall>l\<in>set (tl Cf). lit_neg l \<in> set A"
      using L_FINAL_asm[OF fv W(2,3) S(5)] lt S(7) by simp
    ultimately show ?thesis using fv by (simp add: final_inv_def)
  qed
  then have ne: "Cf \<noteq> []" and hd: "hd Cf = lit_neg ?a" and G: "G cs \<Turnstile>c Cf"
    and tl: "\<forall>l\<in>set (tl Cf). lit_neg l \<in> set A" by blast+
  have FC: "F0 \<Turnstile>c Cf" by (rule L_G[OF S(9) G])
  have Cf: "Cf = lit_neg ?a # tl Cf" using ne hd by (cases Cf) auto
  have neg: "\<forall>l\<in>set Cf. lit_neg l \<in> set A" using tl aA by (subst Cf) auto
  have us: "\<not> sat_under F0 A" by (rule final_conflict_unsat_under[OF FC neg])
  have wf: "solver_wf (cs\<lparr>confl := Cf\<rparr>)" by (rule analyze_final_wf[OF S(1)])
  have "AINV F0 (cs\<lparr>confl := Cf\<rparr>)" using S(4) analyze_final_alpha by (simp add: AINV_def)
  moreover have "DC (cs\<lparr>confl := Cf\<rparr>)" using S(6) by (simp add: DC_def clits_def cl_def)
  ultimately show ?thesis
    using wf us ne FC neg S q by (simp add: srch_false_def solver_wf_m7_iff)
qed

text \<open>Assumption unassigned (line 175): it becomes the decision.\<close>
theorem srch_assume_decide:
  assumes sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
    and lt: "dl cs < length A" and pre: "enq_pre cs (A ! dl cs)"
  shows "SL F0 A (enq (new_level cs) (A ! dl cs) cref_undef)"
proof -
  note S = SLD[OF sl]
  have wf: "solver_wf (enq (new_level cs) (A ! dl cs) cref_undef)" by (rule decide_wf[OF S(1) q d pre])
  have ai: "AINV F0 (enq (new_level cs) (A ! dl cs) cref_undef)" by (rule decide_AINV[OF S(1) q d pre S(4)])
  have asm: "ASM (enq (new_level cs) (A ! dl cs) cref_undef)" by (rule decide_ASM[OF S(1,5) pre]) (use S(7) in simp)
  show ?thesis using wf ai asm S new_level_DC enq_DC by (simp add: SL_def PF_def)
qed

text \<open>All assumption levels open, \<open>pick_branch_lit\<close> found nothing (heap
  emptied): \<open>TRUE\<close>.\<close>
theorem srch_pick_none:
  assumes sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and al: "length A \<le> dl cs"
    and ph: "pick_heap cs None [] IX"
  shows "srch_sat F0 A (pick cs [] IX rd seed)"
proof -
  note S = SLD[OF sl]
  let ?p = "pick cs [] IX rd seed"
  have wf: "solver_wf ?p" by (rule pick_none_wf[OF S(1) ph])
  have aa: "\<forall>v<nv ?p. dec ?p ! v = 1 \<longrightarrow> assigned ?p v"
    using pick_none_all_assigned[OF S(1) ph] by (simp add: pick_def assigned_def)
  have f: "trail ?p = trail cs" "qh ?p = qh cs" "tlim ?p = tlim cs" by (simp_all add: pick_def)
  show ?thesis using wf aa S q al f pick_AINV pick_ASM pick_DC
    by (simp add: srch_sat_def SL_def PF_def dl_def)
qed

text \<open>\<open>pick_branch_lit\<close> returned \<open>l\<close>: new level, decision \<open>l\<close>.\<close>
theorem srch_pick_some:
  assumes sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
    and al: "length A \<le> dl cs" and ph: "pick_heap cs (Some (lit_var l)) H IX" and pre: "enq_pre cs l"
  shows "SL F0 A (enq (new_level (pick cs H IX rd seed)) l cref_undef)"
proof -
  note S = SLD[OF sl]
  let ?c = "enq (new_level (pick cs H IX rd seed)) l cref_undef"
  have wf: "solver_wf ?c" by (rule decide_pick_wf[OF S(1) ph pre q d])
  have ai: "AINV F0 ?c" by (rule decide_pick_AINV[OF S(1) q d pre S(4)])
  have asm: "ASM ?c" by (rule decide_pick_ASM[OF S(1,5) pre]) (use al S(7) in simp)
  show ?thesis using wf ai asm S pick_DC new_level_DC enq_DC by (simp add: SL_def PF_def)
qed

section \<open>The restart step \<open>search_stop\<close> (INVARIANTS 3.6.4)\<close>

lemma srch_cancel0:
  assumes wf: "solver_wf cs" and hp: "cancel_heap cs 0 H IX"
  shows "solver_wf (cancel cs 0 H IX)" "tlim (cancel cs 0 H IX) = []"
    "dl cs = 0 \<longrightarrow> qh cs = length (trail cs) \<Longrightarrow> qh (cancel cs 0 H IX) = length (trail (cancel cs 0 H IX))"
proof -
  note W = solver_wfD[OF wf]
  show "solver_wf (cancel cs 0 H IX)" by (rule cancel_wf[OF wf hp])
  show "tlim (cancel cs 0 H IX) = []" by (cases "dl cs = 0") (simp_all add: cancel_def dl_def)
  assume q: "dl cs = 0 \<longrightarrow> qh cs = length (trail cs)"
  show "qh (cancel cs 0 H IX) = length (trail (cancel cs 0 H IX))"
  proof (cases "dl cs = 0")
    case True then show ?thesis using q by (simp add: cancel_def)
  next
    case False
    then have "nat (tlim cs ! 0) \<le> length (trail cs)" using W2_tlim_le[OF W(3)] by simp
    then show ?thesis using False by (simp add: cancel_def min_absorb2)
  qed
qed

theorem srch_stop:
  assumes sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and hp: "cancel_heap cs 0 H IX"
  shows "srch_undef F0 A (cancel cs 0 H IX)"
proof -
  note S = SLD[OF sl] and C = srch_cancel0[OF S(1) hp]
  have W2: "W2 cs" using solver_wfD(3)[OF S(1)] .
  show ?thesis
    using C q S cancel_AINV[OF W2 S(4)] cancel_ASM[OF S(1,5)] cancel_DC
    by (simp add: srch_undef_def SL_def PF_def)
qed

section \<open>\<open>ms_solver_solve\<close> (INVARIANTS 3.6.6, 3.6.7)\<close>

text \<open>The state between API calls.\<close>
definition API :: "formula \<Rightarrow> cst \<Rightarrow> bool" where
  "API F0 cs \<longleftrightarrow>
     solver_wf cs \<and> tlim cs = [] \<and> (ok cs \<longrightarrow> qh cs = length (trail cs)) \<and> AINV F0 cs \<and> DC cs"

text \<open>At level 0 assumption tracking holds for any assumption vector.\<close>
lemma ASM_level0:
  assumes "W2 cs" "tlim cs = []"
  shows "ASM cs"
proof -
  have "lv cs (lit_var (trail cs ! i)) = 0" if "i < length (trail cs)" for i
    using lv_trail[OF assms(1) that] assms(2) by (simp add: level_at_def dl_def)
  then show ?thesis using assms(2) by (simp add: ASM_def dl_def)
qed

text \<open>Initial state of a solver whose clauses were all added through
  \<open>ms_solver_add_clause\<close>: the conditions of \<open>API\<close>, with \<open>F0\<close> the input
  clauses (\<open>AINV F0\<close>: \<open>orig\<close> plus the root units is equivalent to
  \<open>F0\<close>, or \<open>ok = false\<close> and \<open>F0\<close> unsatisfiable).\<close>

text \<open>The freshly initialised solver (empty database, empty trail) is an
  API state for the empty formula; \<open>ms_solver_add_clause\<close> then extends
  \<open>F0\<close> clause by clause, keeping \<open>API\<close> (stored clauses go to \<open>cls\<close>,
  units to the root trail, \<open>inv_add_clause\<close>/\<open>inv_add_unit\<close>).\<close>
theorem API_init:
  assumes "solver_wf cs" "ok cs" "cls cs = []" "lrn cs = []" "trail cs = []" "tlim cs = []" "qh cs = 0"
  shows "API [] cs"
proof -
  have "\<alpha> cs = \<lparr>orig = [], learnt = [], root = [], trl = []\<rparr>" using assms(3-6) by (simp add: \<alpha>_def)
  then have "AINV [] cs" using inv_init assms(2) by (simp add: AINV_def ainv_def)
  then show ?thesis using assms by (simp add: API_def DC_def)
qed

text \<open>Entry of \<open>ms_solver_solve_limited\<close> / \<open>ms_solver_solve\<close>:
  \<open>assumptions := A\<close>, \<open>conflict := []\<close>, \<open>model := []\<close>, then the
  float/counter initialisation (a scalar update).\<close>
definition solve_init :: "cst \<Rightarrow> lit list \<Rightarrow> cst" where
  "solve_init cs A = cs\<lparr>asm := A, confl := [], model := []\<rparr>"

theorem solve_start:
  assumes api: "API F0 cs" and okc: "ok cs"
  shows "srch_undef F0 A (solve_init cs A)"
proof -
  let ?c = "solve_init cs A"
  have wf0: "solver_wf cs" and t: "tlim cs = []" and q: "qh cs = length (trail cs)"
    and ai: "AINV F0 cs" and dc: "DC cs" using api okc by (simp_all add: API_def)
  have wf: "solver_wf ?c"
    by (rule wf_frame[OF wf0]) (use solver_wfD(9)[OF wf0] in \<open>simp_all add: solve_init_def W8_def\<close>)
  have "ASM ?c" by (rule ASM_level0) (use solver_wfD(3)[OF wf] t in \<open>simp_all add: solve_init_def\<close>)
  moreover have "AINV F0 ?c" using ai AINV_cong[OF alpha_cong, of ?c cs] by (simp add: solve_init_def)
  moreover have "DC ?c" using dc by (simp add: DC_def solve_init_def clits_def cl_def)
  ultimately show ?thesis using wf okc t q by (simp add: srch_undef_def SL_def PF_def solve_init_def)
qed

text \<open>The search is entered from \<open>srch_undef\<close> states only (the first call
  and every restart); its entry is a loop-head state.\<close>
lemma srch_undef_SL: "srch_undef F0 A cs \<Longrightarrow> SL F0 A cs"
  by (simp add: srch_undef_def)

datatype sres = SR_True | SR_False | SR_Undef

text \<open>What \<open>ms_solver_solve\<close> reports for each normal result
  (INVARIANTS 3.6.6). Failure (\<open>False\<close>) is a separate C-level outcome and
  never reaches this predicate.\<close>
definition solve_post :: "formula \<Rightarrow> lit list \<Rightarrow> sres \<Rightarrow> cst \<Rightarrow> bool" where
  "solve_post F0 A res cs \<longleftrightarrow>
     API F0 cs \<and> asm cs = A \<and>
     (res = SR_True \<longrightarrow>
        ok cs \<and> length (model cs) = nv cs \<and> (\<forall>v<nv cs. model cs ! v \<in> {0, 1, 2}) \<and>
        (\<forall>v<nv cs. dec cs ! v = 1 \<longrightarrow> model cs ! v \<noteq> 2) \<and>
        (\<forall>\<sigma>. (\<forall>v<nv cs. model cs ! v \<noteq> 2 \<longrightarrow> \<sigma> v = (model cs ! v = 0)) \<longrightarrow>
             models \<sigma> F0 \<and> (\<forall>a\<in>set A. lit_true \<sigma> a))) \<and>
     (res = SR_False \<longrightarrow>
        (confl cs = [] \<and> \<not> ok cs \<and> \<not> satisfiable F0) \<or>
        (confl cs \<noteq> [] \<and> ok cs \<and> \<not> sat_under F0 A \<and> F0 \<Turnstile>c confl cs \<and>
         (\<forall>l\<in>set (confl cs). lit_neg l \<in> set A)))"

text \<open>\<open>ok = false\<close> on entry (line 233): \<open>FALSE\<close> at once.\<close>
theorem solve_not_ok:
  assumes "API F0 cs" "\<not> ok cs"
  shows "solve_post F0 A SR_False (solve_init cs A)"
proof -
  have wf0: "solver_wf cs" and ai: "AINV F0 cs" and dc: "DC cs" and t: "tlim cs = []"
    using assms(1) by (simp_all add: API_def)
  have wf: "solver_wf (solve_init cs A)"
    by (rule wf_frame[OF wf0]) (use solver_wfD(9)[OF wf0] in \<open>simp_all add: solve_init_def W8_def\<close>)
  have "AINV F0 (solve_init cs A)" using ai AINV_cong[OF alpha_cong, of "solve_init cs A" cs] by (simp add: solve_init_def)
  moreover have "DC (solve_init cs A)" using dc by (simp add: DC_def solve_init_def clits_def cl_def)
  moreover have "\<not> satisfiable F0" using unsat_not_ok[OF ai assms(2)] by blast
  ultimately show ?thesis using wf assms(2) t by (simp add: solve_post_def API_def solve_init_def)
qed

text \<open>\<open>TRUE\<close> (lines 256-257, 259): copy \<open>assigns\<close> to \<open>model\<close>, then
  \<open>cancel_until(0)\<close>.\<close>
theorem solve_finish_sat:
  assumes ss: "srch_sat F0 A cs" and hp: "cancel_heap (cs\<lparr>model := ass cs\<rparr>) 0 H IX"
  shows "solve_post F0 A SR_True (cancel (cs\<lparr>model := ass cs\<rparr>) 0 H IX)"
proof -
  let ?m = "cs\<lparr>model := ass cs\<rparr>" and ?c = "cancel (cs\<lparr>model := ass cs\<rparr>) 0 H IX"
  have sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and aa: "\<forall>v<nv cs. dec cs ! v = 1 \<longrightarrow> assigned cs v" using ss by (simp_all add: srch_sat_def)
  note S = SLD[OF sl] and W = solver_wfD[OF S(1)]
  have wfm: "solver_wf ?m"
    by (rule wf_frame[OF S(1)]) (use W(9) in \<open>simp_all add: W8_def\<close>)
  note C = srch_cancel0[OF wfm hp] 
  have am: "AINV F0 ?m" using S(4) AINV_cong[OF alpha_cong, of ?m cs] by simp
  have dm: "DC ?m" using S(6) by (simp add: DC_def clits_def cl_def)
  have W2m: "W2 ?m" using solver_wfD(3)[OF wfm] .
  have f: "model ?c = ass cs" "nv ?c = nv cs" "dec ?c = dec cs" "ok ?c = ok cs" "asm ?c = asm cs"
    by (simp_all add: cancel_def)
  have len: "length (ass cs) = nv cs" "\<forall>v<nv cs. ass cs ! v \<in> {0, 1, 2}" using W(1) by (simp_all add: W0_def)
  have mod: "\<forall>\<sigma>. (\<forall>v<nv cs. ass cs ! v \<noteq> 2 \<longrightarrow> \<sigma> v = (ass cs ! v = 0)) \<longrightarrow>
             models \<sigma> F0 \<and> (\<forall>a\<in>set A. lit_true \<sigma> a)"
    using srch_sat_model[OF ss] by blast
  show ?thesis
    using C(1,2,3) cancel_AINV[OF W2m am] cancel_DC[of ?m 0 H IX] dm f len mod aa S(3,7) q
    by (simp add: solve_post_def API_def assigned_def)
qed

lemma wf_set_not_ok:
  assumes "solver_wf_m7 cs"
  shows "solver_wf (cs\<lparr>ok := False\<rparr>)"
proof -
  have "solver_wf_m7 (cs\<lparr>ok := False\<rparr>)"
    using assms W0_cong[of "cs\<lparr>ok := False\<rparr>" cs] W1_cong[of "cs\<lparr>ok := False\<rparr>" cs]
      W2_cong[of "cs\<lparr>ok := False\<rparr>" cs] W3_cong[of "cs\<lparr>ok := False\<rparr>" cs] W4_cong[of "cs\<lparr>ok := False\<rparr>" cs]
      bcp_W5_cong[of "cs\<lparr>ok := False\<rparr>" cs] bcp_W6_cong[of "cs\<lparr>ok := False\<rparr>" cs]
      W8_cong[of "cs\<lparr>ok := False\<rparr>" cs] bcp_W9_cong[of "cs\<lparr>ok := False\<rparr>" cs]
      bcp_W10_cong[of "cs\<lparr>ok := False\<rparr>" cs] bcp_W11_cong[of "cs\<lparr>ok := False\<rparr>" cs]
    by (simp add: solver_wf_m7_def)
  then show ?thesis by (simp add: solver_wf_m7_iff W7_def)
qed

text \<open>\<open>FALSE\<close> (lines 258-259): an empty conflict vector means the formula
  itself is unsatisfiable, so \<open>ok := false\<close> (this also restores W7 after a
  level-0 conflict); then \<open>cancel_until(0)\<close>.\<close>
definition false_fix :: "cst \<Rightarrow> cst" where
  "false_fix cs = (if confl cs = [] then cs\<lparr>ok := False\<rparr> else cs)"

theorem solve_finish_false:
  assumes sf: "srch_false F0 A cs" and hp: "cancel_heap (false_fix cs) 0 H IX"
  shows "solve_post F0 A SR_False (cancel (false_fix cs) 0 H IX)"
proof (cases "confl cs = []")
  case True
  let ?f = "cs\<lparr>ok := False\<rparr>"
  have m7: "solver_wf_m7 cs" and u: "\<not> satisfiable F0" and dc: "DC cs" and a: "asm cs = A"
    using sf True by (simp_all add: srch_false_def)
  have wf: "solver_wf ?f" by (rule wf_set_not_ok[OF m7])
  have ff: "false_fix cs = ?f" using True by (simp add: false_fix_def)
  note C = srch_cancel0[OF wf hp[unfolded ff]]
  have af: "AINV F0 ?f" using u by (simp add: AINV_def ainv_def)
  have df: "DC ?f" using dc by (simp add: DC_def clits_def cl_def)
  show ?thesis
    unfolding ff using C(1,2) cancel_AINV[OF solver_wfD(3)[OF wf] af] cancel_DC[of ?f 0 H IX] df True u a
    by (simp add: solve_post_def API_def)
next
  case False
  have F: "solver_wf cs" "ok cs" "qh cs = length (trail cs)" "F0 \<Turnstile>c confl cs"
    "\<forall>l\<in>set (confl cs). lit_neg l \<in> set A" "AINV F0 cs" "DC cs" "asm cs = A" "\<not> sat_under F0 A"
    using sf False by (simp_all add: srch_false_def)
  have ff: "false_fix cs = cs" using False by (simp add: false_fix_def)
  note C = srch_cancel0[OF F(1) hp[unfolded ff]]
  show ?thesis
    unfolding ff using C(1,2,3) cancel_AINV[OF solver_wfD(3)[OF F(1)] F(6)] cancel_DC[of cs 0 H IX] F False
    by (simp add: solve_post_def API_def)
qed

text \<open>\<open>UNDEF\<close> (budget or interrupt after a restart): no semantic claim;
  \<open>cancel_until(0)\<close> is the identity at level 0.\<close>
theorem solve_finish_undef:
  assumes "srch_undef F0 A cs"
  shows "cancel cs 0 H IX = cs" "solve_post F0 A SR_Undef cs"
proof -
  have sl: "SL F0 A cs" and t: "tlim cs = []" and q: "qh cs = length (trail cs)"
    using assms by (simp_all add: srch_undef_def)
  note S = SLD[OF sl]
  show "cancel cs 0 H IX = cs" using t by (simp add: cancel_noop dl_def)
  show "solve_post F0 A SR_Undef cs" using S t q by (simp add: solve_post_def API_def)
qed

end
