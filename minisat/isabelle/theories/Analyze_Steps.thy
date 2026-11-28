(* Pure (C-free) loop-level accounts of conflict analysis
   (c/minisat_analyze.c, INVARIANTS.md 3.4.1-3.4.7, 4.4 item 2):
   clause_bump / clause_decay, ms_solver_analyze (resolution loop, clause
   minimisation in ccmin modes 1 and 2, backjump level, clearing of the seen
   marks), ms_solver_lit_redundant and ms_solver_analyze_final, and the
   package of exit facts used by the conflict step of the search loop.

   Analysis reads the logical solver state (trail, levels, reasons, clause
   literals) and writes only the seen marks, the scratch vectors, activities
   (variables and clauses), the order heap (same key set), the increments and
   two statistics counters. The loop invariants are therefore stated over the
   logical entry state cs together with the current seen vector sn and the
   loop variables; ana_frame relates the entry state to the state in which a
   loop iteration actually runs.

   The seen vector is read as a set: seen_set sn = {v. sn ! v <> 0}, which is
   how the C code tests it (if (seen[v])).

   This theory imports no AutoCorres theory. *)
theory Analyze_Steps
  imports Implication_Graph Solver_State Assign_Steps
begin

section \<open>Seen marks as a set\<close>

definition seen_set :: "int list \<Rightarrow> var set" where
  "seen_set sn = {v. v < length sn \<and> sn ! v \<noteq> 0}"

lemma seen_set_upd1: "v < length sn \<Longrightarrow> seen_set (sn[v := 1]) = insert v (seen_set sn)"
  by (auto simp: seen_set_def nth_list_update)

lemma seen_set_upd0: "seen_set (sn[v := 0]) = seen_set sn - {v}"
  unfolding seen_set_def by (rule set_eqI) (case_tac "x = v"; simp)

lemma seen_set_replicate0 [simp]: "seen_set (replicate n 0) = {}"
  by (simp add: seen_set_def)

lemma seen_set_empty_iff: "seen_set sn = {} \<longleftrightarrow> sn = replicate (length sn) 0"
  by (auto simp: seen_set_def list_eq_iff_nth_eq)

lemma seen_set_lt: "v \<in> seen_set sn \<Longrightarrow> v < length sn"
  by (simp add: seen_set_def)

lemma seen_set_iff: "v < length sn \<Longrightarrow> v \<in> seen_set sn \<longleftrightarrow> sn ! v \<noteq> 0"
  by (simp add: seen_set_def)

section \<open>Clause activities: arenas equal up to \<open>c_act\<close>\<close>

text \<open>\<open>ms_solver_clause_bump\<close> writes \<open>extra.activity\<close> of clauses (float
  bits, opaque) and nothing else in the arena. \<open>act_upd\<close> is one such write
  (to slot \<open>j\<close>); \<open>act_equiv A A'\<close> holds when \<open>A'\<close> differs from \<open>A\<close> only
  in clause activities.\<close>
definition act_upd :: "arena_abs \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> arena_abs" where
  "act_upd A j x =
     A\<lparr>a_slots := (a_slots A)[j := (a_slots A ! j)\<lparr>s_cl := (s_cl (a_slots A ! j))\<lparr>c_act := x\<rparr>\<rparr>]\<rparr>"

text \<open>Forgetting activities.\<close>
definition akey :: "aslot \<Rightarrow> aslot" where
  "akey s = s\<lparr>s_cl := (s_cl s)\<lparr>c_act := 0\<rparr>\<rparr>"

definition astrip :: "arena_abs \<Rightarrow> arena_abs" where
  "astrip A = A\<lparr>a_slots := map akey (a_slots A)\<rparr>"

lemma akey_sel [simp]:
  "s_ref (akey s) = s_ref s" "s_aw (akey s) = s_aw s" "s_freed (akey s) = s_freed s"
  "s_reloced (akey s) = s_reloced s" "c_lits (s_cl (akey s)) = c_lits (s_cl s)"
  "c_learnt (s_cl (akey s)) = c_learnt (s_cl s)" "c_xtra (s_cl (akey s)) = c_xtra (s_cl s)"
  "c_mark (s_cl (akey s)) = c_mark (s_cl s)" "c_absw (s_cl (akey s)) = c_absw (s_cl s)"
  "csize (s_cl (akey s)) = csize (s_cl s)"
  by (simp_all add: akey_def csize_def)

text \<open>The slot condition quantifies over all indices (not only those below
  the length) so that \<open>aclause\<close> agrees everywhere.\<close>
definition act_equiv :: "arena_abs \<Rightarrow> arena_abs \<Rightarrow> bool" where
  "act_equiv A A' \<longleftrightarrow>
     length (a_slots A') = length (a_slots A) \<and> a_words A' = a_words A \<and>
     a_wasted A' = a_wasted A \<and> a_xfield A' = a_xfield A \<and> arena_abs.more A' = arena_abs.more A \<and>
     (\<forall>k. akey (a_slots A' ! k) = akey (a_slots A ! k))"

lemma act_equiv_refl [simp]: "act_equiv A A"
  by (simp add: act_equiv_def)

lemma act_equiv_trans: "act_equiv A B \<Longrightarrow> act_equiv B C \<Longrightarrow> act_equiv A C"
  unfolding act_equiv_def by simp

lemma act_upd_equiv: "act_equiv A (act_upd A j x)"
  by (cases "j < length (a_slots A)")
     (auto simp: act_equiv_def act_upd_def nth_list_update list_update_beyond akey_def)

lemma act_equiv_nth: "act_equiv A A' \<Longrightarrow> akey (a_slots A' ! k) = akey (a_slots A ! k)"
  unfolding act_equiv_def by blast

lemma act_equivD:
  assumes "act_equiv A A'"
  shows "length (a_slots A') = length (a_slots A)" "a_words A' = a_words A"
    "a_wasted A' = a_wasted A" "a_xfield A' = a_xfield A"
    "s_ref (a_slots A' ! k) = s_ref (a_slots A ! k)" "s_aw (a_slots A' ! k) = s_aw (a_slots A ! k)"
    "s_freed (a_slots A' ! k) = s_freed (a_slots A ! k)"
    "s_reloced (a_slots A' ! k) = s_reloced (a_slots A ! k)"
    "c_lits (s_cl (a_slots A' ! k)) = c_lits (s_cl (a_slots A ! k))"
    "c_learnt (s_cl (a_slots A' ! k)) = c_learnt (s_cl (a_slots A ! k))"
    "c_xtra (s_cl (a_slots A' ! k)) = c_xtra (s_cl (a_slots A ! k))"
    "c_mark (s_cl (a_slots A' ! k)) = c_mark (s_cl (a_slots A ! k))"
    "c_absw (s_cl (a_slots A' ! k)) = c_absw (s_cl (a_slots A ! k))"
proof -
  show "length (a_slots A') = length (a_slots A)" "a_words A' = a_words A"
    "a_wasted A' = a_wasted A" "a_xfield A' = a_xfield A" using assms by (simp_all add: act_equiv_def)
  have e: "akey (a_slots A' ! k) = akey (a_slots A ! k)" by (rule act_equiv_nth[OF assms])
  have "s_ref (akey (a_slots A' ! k)) = s_ref (akey (a_slots A ! k)) \<and>
        s_aw (akey (a_slots A' ! k)) = s_aw (akey (a_slots A ! k)) \<and>
        s_freed (akey (a_slots A' ! k)) = s_freed (akey (a_slots A ! k)) \<and>
        s_reloced (akey (a_slots A' ! k)) = s_reloced (akey (a_slots A ! k)) \<and>
        c_lits (s_cl (akey (a_slots A' ! k))) = c_lits (s_cl (akey (a_slots A ! k))) \<and>
        c_learnt (s_cl (akey (a_slots A' ! k))) = c_learnt (s_cl (akey (a_slots A ! k))) \<and>
        c_xtra (s_cl (akey (a_slots A' ! k))) = c_xtra (s_cl (akey (a_slots A ! k))) \<and>
        c_mark (s_cl (akey (a_slots A' ! k))) = c_mark (s_cl (akey (a_slots A ! k))) \<and>
        c_absw (s_cl (akey (a_slots A' ! k))) = c_absw (s_cl (akey (a_slots A ! k)))"
    by (simp only: e)
  then show "s_ref (a_slots A' ! k) = s_ref (a_slots A ! k)" "s_aw (a_slots A' ! k) = s_aw (a_slots A ! k)"
    "s_freed (a_slots A' ! k) = s_freed (a_slots A ! k)"
    "s_reloced (a_slots A' ! k) = s_reloced (a_slots A ! k)"
    "c_lits (s_cl (a_slots A' ! k)) = c_lits (s_cl (a_slots A ! k))"
    "c_learnt (s_cl (a_slots A' ! k)) = c_learnt (s_cl (a_slots A ! k))"
    "c_xtra (s_cl (a_slots A' ! k)) = c_xtra (s_cl (a_slots A ! k))"
    "c_mark (s_cl (a_slots A' ! k)) = c_mark (s_cl (a_slots A ! k))"
    "c_absw (s_cl (a_slots A' ! k)) = c_absw (s_cl (a_slots A ! k))"
    by simp_all
qed

lemma act_equiv_astrip:
  assumes "act_equiv A A'"
  shows "astrip A' = astrip A"
proof -
  have "map akey (a_slots A') = map akey (a_slots A)"
    using act_equivD(1)[OF assms] act_equiv_nth[OF assms] by (simp add: list_eq_iff_nth_eq)
  moreover have "arena_abs.more A' = arena_abs.more A" using assms by (simp add: act_equiv_def)
  ultimately show ?thesis using act_equivD(1-4)[OF assms]
    by (cases A, cases A') (simp add: astrip_def)
qed

lemma arena_wf_astrip: "arena_wf (astrip A) = arena_wf A"
  by (simp add: arena_wf_def astrip_def take_map filter_map comp_def)

lemma arefs_conv: "arefs A = (\<lambda>k. s_ref (a_slots A ! k)) ` {..<length (a_slots A)}"
  by (force simp: arefs_def in_set_conv_nth)

lemma act_equiv_arena:
  assumes "act_equiv A A'"
  shows "arena_wf A' = arena_wf A" "arefs A' = arefs A" "aidx A' = aidx A" "alive A' = alive A"
    "a_xfield A' = a_xfield A"
proof -
  show "arena_wf A' = arena_wf A"
    using arg_cong[OF act_equiv_astrip[OF assms], of arena_wf] by (simp add: arena_wf_astrip)
  show a: "arefs A' = arefs A" by (simp add: arefs_conv act_equivD[OF assms])
  show i: "aidx A' = aidx A" by (simp add: aidx_def act_equivD[OF assms] fun_eq_iff)
  show "alive A' = alive A" by (simp add: alive_def fun_eq_iff a i act_equivD[OF assms])
  show "a_xfield A' = a_xfield A" by (rule act_equivD(4)[OF assms])
qed

lemma act_equiv_aclause:
  assumes "act_equiv A A'"
  shows "c_lits (aclause A' r) = c_lits (aclause A r)" "c_learnt (aclause A' r) = c_learnt (aclause A r)"
    "c_xtra (aclause A' r) = c_xtra (aclause A r)" "c_mark (aclause A' r) = c_mark (aclause A r)"
  by (simp_all add: aclause_def act_equiv_arena(3)[OF assms] act_equivD[OF assms])

lemma act_equiv_slots_key:
  assumes "act_equiv A A'"
  shows "akey ` set (a_slots A') = akey ` set (a_slots A)"
  using arg_cong[OF act_equiv_astrip[OF assms], of "\<lambda>B. set (a_slots B)"]
  by (simp add: astrip_def)

lemma akey_ball:
  assumes "akey ` X = akey ` Y" "\<And>s. P (akey s) = P s"
  shows "(\<forall>s\<in>X. P s) = (\<forall>s\<in>Y. P s)"
proof -
  have "\<And>Z. (\<forall>s\<in>Z. P s) = (\<forall>t\<in>akey ` Z. P t)" using assms(2) by auto
  then show ?thesis using assms(1) by metis
qed

section \<open>The analysis frame\<close>

text \<open>Fields that conflict analysis (and \<open>clause_bump\<close>, \<open>var_bump\<close>
  called from it) does not change, and the constraints on those it does
  change: clause activities (\<open>act_equiv\<close>), variable activities (same
  length), the order heap (same key set), \<open>var_inc\<close>, \<open>cla_inc\<close>, and the
  statistics \<open>max_literals\<close>, \<open>tot_literals\<close>. \<open>seen\<close>, \<open>stk\<close> and \<open>tocl\<close>
  are unconstrained; the loop invariants below describe \<open>seen\<close>.\<close>
definition ana_frame :: "cst \<Rightarrow> cst \<Rightarrow> bool" where
  "ana_frame cs cs' \<longleftrightarrow>
     ok cs' = ok cs \<and> failed cs' = failed cs \<and> nv cs' = nv cs \<and> ass cs' = ass cs \<and>
     pol cs' = pol cs \<and> dec cs' = dec cs \<and> lvl cs' = lvl cs \<and> rsn cs' = rsn cs \<and>
     trail cs' = trail cs \<and> tlim cs' = tlim cs \<and> qh cs' = qh cs \<and> tcap cs' = tcap cs \<and>
     dirties cs' = dirties cs \<and> wl cs' = wl cs \<and> act_equiv (ar cs) (ar cs') \<and>
     cls cs' = cls cs \<and> lrn cs' = lrn cs \<and> asm cs' = asm cs \<and> confl cs' = confl cs \<and>
     model cs' = model cs \<and> addtmp cs' = addtmp cs \<and> hooks cs' = hooks cs \<and>
     length (act cs') = length (act cs) \<and>
     heap_keys_ok (hp cs') (hix cs') \<and> length (hix cs') = length (hix cs) \<and> set (hp cs') = set (hp cs) \<and>
     (ctr cs')\<lparr>max_literals := 0, tot_literals := 0\<rparr> = (ctr cs)\<lparr>max_literals := 0, tot_literals := 0\<rparr> \<and>
     (cfg cs')\<lparr>var_inc := 0, cla_inc := 0\<rparr> = (cfg cs)\<lparr>var_inc := 0, cla_inc := 0\<rparr>"

lemma ana_frame_refl: "W8 cs \<Longrightarrow> ana_frame cs cs"
  by (simp add: ana_frame_def W8_def)

lemma ana_frame_trans: "ana_frame a b \<Longrightarrow> ana_frame b c \<Longrightarrow> ana_frame a c"
  unfolding ana_frame_def by (auto intro: act_equiv_trans)

lemma ana_frameD:
  assumes "ana_frame cs cs'"
  shows "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
    "pol cs' = pol cs" "dec cs' = dec cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
    "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs" "tcap cs' = tcap cs"
    "dirties cs' = dirties cs" "wl cs' = wl cs" "act_equiv (ar cs) (ar cs')"
    "cls cs' = cls cs" "lrn cs' = lrn cs" "asm cs' = asm cs" "hooks cs' = hooks cs"
    "length (act cs') = length (act cs)" "heap_keys_ok (hp cs') (hix cs')"
    "length (hix cs') = length (hix cs)" "set (hp cs') = set (hp cs)"
    "dec_vars (ctr cs') = dec_vars (ctr cs)" "clauses_literals (ctr cs') = clauses_literals (ctr cs)"
    "learnts_literals (ctr cs') = learnts_literals (ctr cs)"
    "ccmin_mode (cfg cs') = ccmin_mode (cfg cs)" "phase_saving (cfg cs') = phase_saving (cfg cs)"
proof -
  have c: "(ctr cs')\<lparr>max_literals := 0, tot_literals := 0\<rparr> = (ctr cs)\<lparr>max_literals := 0, tot_literals := 0\<rparr>"
    and g: "(cfg cs')\<lparr>var_inc := 0, cla_inc := 0\<rparr> = (cfg cs)\<lparr>var_inc := 0, cla_inc := 0\<rparr>"
    using assms by (simp_all add: ana_frame_def)
  show "dec_vars (ctr cs') = dec_vars (ctr cs)" using arg_cong[OF c, of dec_vars] by simp
  show "clauses_literals (ctr cs') = clauses_literals (ctr cs)"
    using arg_cong[OF c, of clauses_literals] by simp
  show "learnts_literals (ctr cs') = learnts_literals (ctr cs)"
    using arg_cong[OF c, of learnts_literals] by simp
  show "ccmin_mode (cfg cs') = ccmin_mode (cfg cs)" using arg_cong[OF g, of ccmin_mode] by simp
  show "phase_saving (cfg cs') = phase_saving (cfg cs)" using arg_cong[OF g, of phase_saving] by simp
qed (use assms in \<open>simp_all add: ana_frame_def\<close>)

lemma ana_frame_derived:
  assumes "ana_frame cs cs'"
  shows "clits cs' = clits cs" "\<And>r. c_learnt (cl cs' r) = c_learnt (cl cs r)"
    "\<And>r. c_xtra (cl cs' r) = c_xtra (cl cs r)"
    "\<And>r. c_mark (cl cs' r) = c_mark (cl cs r)"
    "db_refs cs' = db_refs cs" "dl cs' = dl cs" "lv cs' = lv cs" "level_at cs' = level_at cs"
    "tpos cs' = tpos cs" "tlast cs' = tlast cs" "rootlen cs' = rootlen cs"
    "true_lit cs' = true_lit cs" "false_lit cs' = false_lit cs"
    "\<alpha> cs' = \<alpha> cs" "G cs' = G cs" "wl_inv Q cs' = wl_inv Q cs" "closed cs' = closed cs"
proof -
  note e = ana_frameD[OF assms] and a = act_equiv_aclause[OF ana_frameD(15)[OF assms]]
  show c: "clits cs' = clits cs" using e a by (simp add: clits_def cl_def fun_eq_iff)
  show "\<And>r. c_learnt (cl cs' r) = c_learnt (cl cs r)" "\<And>r. c_xtra (cl cs' r) = c_xtra (cl cs r)"
    "\<And>r. c_mark (cl cs' r) = c_mark (cl cs r)" using a by (simp_all add: cl_def)
  show "db_refs cs' = db_refs cs" "dl cs' = dl cs" "lv cs' = lv cs" "level_at cs' = level_at cs"
    "tpos cs' = tpos cs" "tlast cs' = tlast cs" "rootlen cs' = rootlen cs"
    "true_lit cs' = true_lit cs" "false_lit cs' = false_lit cs"
    using e by (simp_all add: db_refs_def dl_def lv_def level_at_def tpos_def tlast_def
      rootlen_def true_lit_def false_lit_def fun_eq_iff)
  show "\<alpha> cs' = \<alpha> cs" using e c by (simp add: \<alpha>_def rootlen_def)
  then show "G cs' = G cs" by (simp add: G_def)
  show "wl_inv Q cs' = wl_inv Q cs" "closed cs' = closed cs"
    using e c by (simp_all add: wl_inv_def closed_def db_refs_def lv_def fun_eq_iff)
qed

lemma ana_frame_ASM: "ana_frame cs cs' \<Longrightarrow> ASM cs' = ASM cs"
  using ana_frameD ana_frame_derived by (simp add: ASM_def) 

lemma ana_frame_AINV: "ana_frame cs cs' \<Longrightarrow> AINV F0 cs' = AINV F0 cs"
  using ana_frameD ana_frame_derived by (simp add: AINV_def)

lemma ana_frame_DC: "ana_frame cs cs' \<Longrightarrow> DC cs' = DC cs"
  using ana_frameD ana_frame_derived by (simp add: DC_def)

theorem ana_frame_wf_except_W7:
  assumes wf: "wf_except_W7 cs" and fr: "ana_frame cs cs'" and w9: "W9 cs'"
  shows "wf_except_W7 cs'"
proof -
  note e = ana_frameD[OF fr] and d = ana_frame_derived[OF fr]
  note A = act_equiv_arena[OF e(15)]
  have W: "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5 cs" "W6 cs" "W8 cs" "W10 cs" "W11 cs"
    using wf by (simp_all add: wf_except_W7_def)
  have sl: "length (seen cs') = nv cs" using w9 e(3) by (simp add: W9_def)
  have "W0 cs'" using W(1) sl e d by (simp add: W0_def)
  moreover have "W1 cs'" using W(2) e by (simp add: W1_def)
  moreover have "W2 cs'" using W(3) e d by (simp add: W2_def)
  moreover have "W3 cs'" using W(4) e d by (simp add: W3_def)
  moreover have "W4 cs'" using W(5) e d A by (simp add: W4_def)
  moreover have "W5 cs'"
  proof -
    have k: "akey ` set (a_slots (ar cs')) = akey ` set (a_slots (ar cs))"
      by (rule act_equiv_slots_key[OF e(15)])
    have r: "(\<forall>s\<in>set (a_slots (ar cs')). \<not> s_reloced s) = (\<forall>s\<in>set (a_slots (ar cs)). \<not> s_reloced s)"
      by (rule akey_ball[OF k]) simp
    have f: "(\<forall>s\<in>set (a_slots (ar cs')). s_freed s = (c_mark (s_cl s) = 1)) =
             (\<forall>s\<in>set (a_slots (ar cs)). s_freed s = (c_mark (s_cl s) = 1))"
      by (rule akey_ball[OF k]) simp
    show ?thesis using W(6) e d A r f by (simp add: W5_def)
  qed
  moreover have "W6 cs'" using W(7) e d A by (simp add: W6_def)
  moreover have "W8 cs'" using W(8) e W(1) by (simp add: W8_def W0_def)
  moreover have "W9 cs'" by (rule w9)
  moreover have "W10 cs'" using W(9) e d by (simp add: W10_def)
  moreover have "W11 cs'" using W(10) e by (simp add: W11_def)
  ultimately show ?thesis by (simp add: wf_except_W7_def)
qed

theorem ana_frame_wf:
  "solver_wf cs \<Longrightarrow> ana_frame cs cs' \<Longrightarrow> W9 cs' \<Longrightarrow> solver_wf cs'"
  using ana_frame_wf_except_W7[of cs cs'] ana_frameD(1,11)[of cs cs'] ana_frame_derived(16)[of cs cs']
  by (simp add: solver_wf_except_W7 W7_def)

section \<open>3.4.3 \<open>ms_solver_clause_bump\<close> and 3.4.4 \<open>ms_solver_clause_decay\<close>\<close>

text \<open>The checks of line 26 succeed for every learnt database clause.\<close>
lemma clause_bump_checks:
  assumes "W5 cs" "r \<in> set (lrn cs)"
  shows "r \<in> arefs (ar cs)" "alive (ar cs) r" "c_learnt (cl cs r)" "c_xtra (cl cs r)"
proof -
  have db: "r \<in> db_refs cs" using assms(2) by (simp add: db_refs_def)
  show a: "alive (ar cs) r" using W5_alive[OF assms(1) db] .
  then show r: "r \<in> arefs (ar cs)" by (simp add: alive_def)
  show l: "c_learnt (cl cs r)" using assms by (simp add: W5_def)
  have wf: "arena_wf (ar cs)" using assms(1) by (simp add: W5_def)
  have "a_slots (ar cs) ! aidx (ar cs) r \<in> set (a_slots (ar cs))"
    using aidx_props(1)[OF wf r] by simp
  then show "c_xtra (cl cs r)" using wf l by (auto simp: arena_wf_def cl_def aclause_def)
qed

text \<open>Effect: the arena changes only in clause activities (one \<open>act_upd\<close>
  for the bumped clause, one per learnt clause on rescaling; they compose
  by \<open>act_equiv_trans\<close>) and \<open>cla_inc\<close> may be rescaled.\<close>
definition clause_bump :: "cst \<Rightarrow> arena_abs \<Rightarrow> 64 word \<Rightarrow> cst" where
  "clause_bump cs A ci = cs\<lparr>ar := A, cfg := (cfg cs)\<lparr>cla_inc := ci\<rparr>\<rparr>"

lemma clause_bump_frame: "W8 cs \<Longrightarrow> act_equiv (ar cs) A \<Longrightarrow> ana_frame cs (clause_bump cs A ci)"
  by (simp add: ana_frame_def clause_bump_def W8_def)

theorem clause_bump_wf:
  "solver_wf cs \<Longrightarrow> act_equiv (ar cs) A \<Longrightarrow> solver_wf (clause_bump cs A ci)"
  using ana_frame_wf[OF _ clause_bump_frame] solver_wfD(9,10)
  by (simp add: W9_def clause_bump_def)

theorem clause_bump_alpha: "act_equiv (ar cs) A \<Longrightarrow> \<alpha> (clause_bump cs A ci) = \<alpha> cs"
  using act_equiv_aclause by (simp add: clause_bump_def \<alpha>_def clits_def cl_def rootlen_def)

theorem clause_bump_AINV: "act_equiv (ar cs) A \<Longrightarrow> AINV F0 (clause_bump cs A ci) = AINV F0 cs"
  using clause_bump_alpha by (simp add: AINV_def clause_bump_def)

lemma clause_bump_G: "act_equiv (ar cs) A \<Longrightarrow> G (clause_bump cs A ci) = G cs"
  using clause_bump_alpha by (simp add: G_def)

lemma clause_bump_ASM: "act_equiv (ar cs) A \<Longrightarrow> ASM (clause_bump cs A ci) = ASM cs"
  using act_equiv_aclause by (simp add: clause_bump_def ASM_def aux_unfolds)

lemma clause_bump_wl_inv: "act_equiv (ar cs) A \<Longrightarrow> wl_inv Q (clause_bump cs A ci) = wl_inv Q cs"
  using act_equiv_aclause by (simp add: clause_bump_def aux_unfolds)

lemma clause_bump_DC: "act_equiv (ar cs) A \<Longrightarrow> DC (clause_bump cs A ci) = DC cs"
  using act_equiv_aclause by (simp add: clause_bump_def DC_def clits_def cl_def)

definition clause_decay :: "cst \<Rightarrow> 64 word \<Rightarrow> cst" where
  "clause_decay cs ci = cs\<lparr>cfg := (cfg cs)\<lparr>cla_inc := ci\<rparr>\<rparr>"

lemma clause_decay_bump: "clause_decay cs ci = clause_bump cs (ar cs) ci"
  by (simp add: clause_decay_def clause_bump_def)

theorem clause_decay_wf: "solver_wf cs \<Longrightarrow> solver_wf (clause_decay cs ci)"
  by (simp add: clause_decay_bump clause_bump_wf)

theorem clause_decay_alpha: "\<alpha> (clause_decay cs ci) = \<alpha> cs"
  by (simp add: clause_decay_bump clause_bump_alpha)

theorem clause_decay_AINV: "AINV F0 (clause_decay cs ci) = AINV F0 cs"
  by (simp add: clause_decay_bump clause_bump_AINV)

lemma clause_decay_ASM: "ASM (clause_decay cs ci) = ASM cs"
  by (simp add: clause_decay_bump clause_bump_ASM)

lemma clause_decay_DC: "DC (clause_decay cs ci) = DC cs"
  by (simp add: clause_decay_bump clause_bump_DC)

text \<open>\<open>ms_solver_var_bump\<close> (Assign_Steps \<open>bump\<close>) inside analysis stays in
  the frame.\<close>
lemma bump_frame:
  "ana_frame cs0 cs \<Longrightarrow> bump_ok cs A H IX \<Longrightarrow> ana_frame cs0 (bump cs A vi H IX)"
  unfolding ana_frame_def bump_ok_def bump_def by simp

lemma clause_bump_frame_trans:
  "ana_frame cs0 cs \<Longrightarrow> act_equiv (ar cs) A \<Longrightarrow> ana_frame cs0 (clause_bump cs A ci)"
  unfolding ana_frame_def clause_bump_def by (auto intro: act_equiv_trans)

section \<open>Generic list facts\<close>

lemma fold_take_Suc:
  "k < length xs \<Longrightarrow> fold f (take (Suc k) xs) s = f (xs ! k) (fold f (take k xs) s)"
  by (simp add: take_Suc_conv_app_nth)

lemma in_set_tl: "x \<in> set (tl xs) \<Longrightarrow> x \<in> set xs"
  by (cases xs) auto

lemma lv_pos_iff: "0 < lv cs v \<longleftrightarrow> 0 < lvl cs ! v"
  by (simp add: lv_def)

lemma level_at_root:
  assumes "W2 cs" "i < rootlen cs"
  shows "level_at cs i = 0"
proof (cases "tlim cs = []")
  case True then show ?thesis by (simp add: level_at_def dl_def)
next
  case False
  then have "0 < dl cs" by (simp add: dl_def)
  with below_boundary_iff[OF assms(1) this, of i] assms(2) False show ?thesis
    by (simp add: rootlen_def)
qed

lemma lv_root_var:
  assumes "W1 cs" "W2 cs" "v \<in> lit_var ` set (trail cs)" "tpos cs v < rootlen cs"
  shows "lv cs v = 0"
  using lv_trail[OF assms(2) tpos_props(1)[OF assms(1,3)]] tpos_props(2)[OF assms(1,3)]
    level_at_root[OF assms(2,4)] by simp

text \<open>Literals of a database clause are valid, so \<open>analysis_var\<close> succeeds.\<close>
lemma db_lits_valid:
  "W5 cs \<Longrightarrow> r \<in> db_refs cs \<Longrightarrow> l \<in> set (clits cs r) \<Longrightarrow> lit_var l < nv cs"
  using W5_clause(3) by (fastforce simp: valid_lit_def)

lemma trail_var_lt: "W1 cs \<Longrightarrow> l \<in> set (trail cs) \<Longrightarrow> lit_var l < nv cs"
  using W1_valid by (fastforce simp: valid_lit_def)

section \<open>3.4.7 \<open>ms_solver_analyze_final\<close>\<close>

text \<open>Inner loop (223-228): mark the variables of the reason literals
  \<open>c[1..]\<close> of positive level. \<open>mark_reason cs (take k (tl c)) sn\<close> is the
  seen vector after \<open>k\<close> iterations (\<open>fold_take_Suc\<close>).\<close>
definition mark_step :: "cst \<Rightarrow> lit \<Rightarrow> int list \<Rightarrow> int list" where
  "mark_step cs l sn = (if 0 < lvl cs ! lit_var l then sn[lit_var l := 1] else sn)"

definition mark_reason :: "cst \<Rightarrow> lit list \<Rightarrow> int list \<Rightarrow> int list" where
  "mark_reason cs c sn = fold (mark_step cs) c sn"

lemma length_mark_reason [simp]: "length (mark_reason cs c sn) = length sn"
  unfolding mark_reason_def by (induction c arbitrary: sn) (simp_all add: mark_step_def)

lemma seen_set_mark_reason:
  "\<forall>l\<in>set c. lit_var l < length sn \<Longrightarrow>
   seen_set (mark_reason cs c sn) = seen_set sn \<union> lit_var ` {l \<in> set c. 0 < lv cs (lit_var l)}"
  unfolding mark_reason_def
proof (induction c arbitrary: sn)
  case (Cons l c)
  have "length (mark_step cs l sn) = length sn" by (simp add: mark_step_def)
  with Cons show ?case
    by (auto simp: mark_step_def seen_set_upd1 lv_pos_iff)
qed simp

text \<open>One iteration of the outer loop (lines 213-231) at index \<open>i\<close>
  (trail position \<open>i - 1\<close>), on the seen vector and the conflict vector.\<close>
definition fin_step :: "cst \<Rightarrow> nat \<Rightarrow> int list \<times> lit list \<Rightarrow> int list \<times> lit list" where
  "fin_step cs i st =
     (let sn = fst st; Cf = snd st; p = trail cs ! (i - 1); x = lit_var p in
      if sn ! x \<noteq> 0 then
        (if rsn cs ! x = cref_undef then (sn[x := 0], Cf @ [lit_neg p])
         else ((mark_reason cs (tl (clits cs (rsn cs ! x))) sn)[x := 0], Cf))
      else (sn, Cf))"

text \<open>Loop invariant: L-FINAL's \<open>final_inv\<close> read through the seen vector,
  plus: the loop runs above the root, and every marked variable other than
  that of \<open>a\<close> has positive level (only those are marked, line 226).\<close>
definition fin_inv :: "cst \<Rightarrow> lit \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> lit list \<Rightarrow> bool" where
  "fin_inv cs a sn i Cf \<longleftrightarrow>
     length sn = nv cs \<and> final_inv cs a (seen_set sn) i Cf \<and> rootlen cs \<le> i \<and>
     (\<forall>v\<in>seen_set sn. v = lit_var a \<or> 0 < lv cs v)"

text \<open>Entry (lines 205-210, \<open>trail_lim.size > 0\<close>).\<close>
theorem fin_init:
  assumes "W0 cs" "W1 cs" "W2 cs" "W9 cs" "a \<in> set (trail cs)"
  shows "fin_inv cs a ((seen cs)[lit_var a := 1]) (length (trail cs)) [a]"
proof -
  have v: "lit_var a < nv cs" by (rule trail_var_lt[OF assms(2,5)])
  have sn: "seen cs = replicate (nv cs) 0" using assms(4) by (simp add: W9_def)
  have "seen_set ((seen cs)[lit_var a := 1]) = {lit_var a}"
    using v by (simp add: sn seen_set_upd1)
  then show ?thesis
    using L_FINAL_init[OF assms(2,5)] rootlen_le[OF assms(3)] v sn by (simp add: fin_inv_def)
qed

text \<open>The failure test of line 218 (reason-less seen literal at level
  \<open>\<le> 0\<close>) never fires above the root.\<close>
lemma fin_level_pos:
  assumes "W2 cs" "rootlen cs < i" "i \<le> length (trail cs)"
  shows "0 < lvl cs ! lit_var (trail cs ! (i - 1))"
  using lv_pos_above_root[OF assms(1), of "i - 1"] assms by (simp add: lv_pos_iff)

theorem fin_step_inv:
  assumes wf: "W1 cs" "W2 cs" "W4 cs" "W5 cs"
    and inv: "fin_inv cs a sn i Cf" and i: "rootlen cs < i"
  shows "fin_inv cs a (fst (fin_step cs i (sn, Cf))) (i - 1) (snd (fin_step cs i (sn, Cf)))"
proof -
  let ?p = "trail cs ! (i - 1)" and ?x = "lit_var (trail cs ! (i - 1))"
  have len: "length sn = nv cs" and fi: "final_inv cs a (seen_set sn) i Cf"
    and lvS: "\<forall>v\<in>seen_set sn. v = lit_var a \<or> 0 < lv cs v"
    using inv by (simp_all add: fin_inv_def)
  have iM: "i \<le> length (trail cs)" using fi by (simp add: final_inv_def)
  have i0: "0 < i" using i by simp
  have pM: "?p \<in> set (trail cs)" using iM i0 by simp
  have xl: "?x < length sn" using trail_var_lt[OF wf(1) pM] len by simp
  have ri: "rootlen cs \<le> i - 1" using i by simp
  show ?thesis
  proof (cases "sn ! ?x \<noteq> 0")
    case False
    then have "?x \<notin> seen_set sn" by (simp add: seen_set_def)
    then show ?thesis using L_FINAL_skip[OF fi wf(1) i0] False len lvS ri
      by (simp add: fin_step_def fin_inv_def)
  next
    case True
    then have xS: "?x \<in> seen_set sn" using xl by (simp add: seen_set_def)
    show ?thesis
    proof (cases "rsn cs ! ?x = cref_undef")
      case u: True
      have lp: "0 < lv cs ?x" using lv_pos_above_root[OF wf(2) ri] iM i0 by simp
      show ?thesis using L_FINAL_decision[OF fi wf(1) i0 xS u lp] True u len lvS ri
        by (simp add: fin_step_def fin_inv_def seen_set_upd0 Let_def)
    next
      case r: False
      let ?c = "clits cs (rsn cs ! ?x)"
      have db: "rsn cs ! ?x \<in> db_refs cs" using W4_reason(1)[OF wf(1,3,4) pM r] .
      have vl: "\<forall>l\<in>set (tl ?c). lit_var l < length sn"
        using db_lits_valid[OF wf(4) db] len by (auto dest: in_set_tl)
      have ss: "seen_set ((mark_reason cs (tl ?c) sn)[?x := 0]) =
                (seen_set sn \<union> lit_var ` {l \<in> set (tl ?c). 0 < lv cs (lit_var l)}) - {?x}"
        using seen_set_mark_reason[OF vl] by (simp add: seen_set_upd0)
      have st: "fin_step cs i (sn, Cf) = ((mark_reason cs (tl ?c) sn)[?x := 0], Cf)"
        using True r by (simp add: fin_step_def Let_def)
      have lv': "\<forall>v\<in>seen_set ((mark_reason cs (tl ?c) sn)[?x := 0]). v = lit_var a \<or> 0 < lv cs v"
      proof
        fix v assume "v \<in> seen_set ((mark_reason cs (tl ?c) sn)[?x := 0])"
        then have "v \<in> seen_set sn \<or> (\<exists>l\<in>set (tl ?c). 0 < lv cs (lit_var l) \<and> v = lit_var l)"
          unfolding ss by blast
        then show "v = lit_var a \<or> 0 < lv cs v"
        proof
          assume "v \<in> seen_set sn" then show ?thesis using lvS by simp
        qed auto
      qed
      show ?thesis unfolding st fin_inv_def using L_FINAL_reason[OF fi wf i0 xS r] ss lv' len ri
        by simp
    qed
  qed
qed

text \<open>Exit at \<open>i = first = trail_lim[0]\<close> and the final reset of line 233.\<close>
theorem fin_exit:
  assumes wf: "W1 cs" "W2 cs" and inv: "fin_inv cs a sn (rootlen cs) Cf"
  shows "G cs \<Turnstile>c Cf" "sn[lit_var a := 0] = replicate (nv cs) 0"
proof -
  have fi: "final_inv cs a (seen_set sn) (rootlen cs) Cf" and len: "length sn = nv cs"
    and lvS: "\<forall>v\<in>seen_set sn. v = lit_var a \<or> 0 < lv cs v"
    using inv by (simp_all add: fin_inv_def)
  show "G cs \<Turnstile>c Cf" by (rule L_FINAL_exit[OF fi wf order_refl])
  have "seen_set sn \<subseteq> {lit_var a}"
  proof
    fix v assume v: "v \<in> seen_set sn"
    then have "v \<in> lit_var ` set (trail cs)" "tpos cs v < rootlen cs"
      using fi by (auto simp: final_inv_def)
    then have "lv cs v = 0" by (rule lv_root_var[OF wf])
    then show "v \<in> {lit_var a}" using lvS v by auto
  qed
  then have "seen_set (sn[lit_var a := 0]) = {}" by (auto simp: seen_set_upd0)
  then show "sn[lit_var a := 0] = replicate (nv cs) 0" using len by (simp add: seen_set_empty_iff)
qed

text \<open>UNSAT under assumptions (the caller passes \<open>lit_neg p\<close> for a false
  assumption \<open>p\<close>, \<open>minisat_search.c:174\<close>; there \<open>dl < |asm|\<close>).\<close>
theorem analyze_final_unsat:
  assumes "solver_wf cs" "AINV F0 cs" "ok cs"
    and "fin_inv cs (lit_neg p) sn (rootlen cs) Cf"
    and "p \<in> set (asm cs)" "ASM cs" "dl cs \<le> length (asm cs)"
  shows "\<not> sat_under F0 (asm cs)"
proof -
  have "final_inv cs (lit_neg p) (seen_set sn) (rootlen cs) Cf" using assms(4) by (simp add: fin_inv_def)
  then show ?thesis by (rule unsat_final_frontier[OF assms(1-3) _ order_refl assms(5-7)])
qed

theorem analyze_final_unsat_root:
  assumes "solver_wf cs" "AINV F0 cs" "ok cs" "tlim cs = []"
    and "lit_neg p \<in> set (trail cs)" "p \<in> set (asm cs)"
  shows "\<not> sat_under F0 (asm cs)"
proof -
  note W = solver_wfD[OF assms(1)]
  show ?thesis
    by (rule unsat_final_concrete[OF assms(2,3) L_FINAL_root[OF W(2,3) assms(4,5)]])
       (use assms(6) in simp)
qed

text \<open>The whole call only writes \<open>conflict\<close> (and restores \<open>seen\<close>).\<close>
theorem analyze_final_wf:
  assumes "solver_wf cs" shows "solver_wf (cs\<lparr>confl := Cf\<rparr>)"
  by (rule wf_frame[OF assms]) (use solver_wfD(9)[OF assms] in \<open>simp_all add: W8_def\<close>)

lemma analyze_final_alpha: "\<alpha> (cs\<lparr>confl := Cf\<rparr>) = \<alpha> cs"
  by (rule alpha_cong) simp_all

section \<open>3.4.6 \<open>ms_solver_analyze\<close>: notions\<close>

text \<open>\<open>MS_LIT_UNDEF.x\<close> (\<open>minisat_types.h:14\<close>).\<close>
definition lit_undef :: int where
  "lit_undef = -2"

lemma trail_lit_ne_undef: "W1 cs \<Longrightarrow> l \<in> set (trail cs) \<Longrightarrow> l \<noteq> lit_undef"
  using W1_lit_ok by (fastforce simp: lit_undef_def lit_ok_def)

text \<open>Marked variables of the current decision level (counted by
  \<open>path_count\<close>) and the negations of their trail literals.\<close>
definition cur :: "cst \<Rightarrow> int list \<Rightarrow> var set" where
  "cur cs sn = {v \<in> seen_set sn. lv cs v = dl cs}"

definition cur_lits :: "cst \<Rightarrow> var set \<Rightarrow> lit set" where
  "cur_lits cs V = (\<lambda>v. lit_neg (trail cs ! tpos cs v)) ` V"

text \<open>Entailment of a clause given as a set of literals.\<close>
definition ents :: "formula \<Rightarrow> lit set \<Rightarrow> bool" where
  "ents F X \<longleftrightarrow> (\<forall>\<sigma>. models \<sigma> F \<longrightarrow> (\<exists>l\<in>X. lit_true \<sigma> l))"

lemma ents_iff: "F \<Turnstile>c C \<longleftrightarrow> ents F (set C)"
  by (simp add: entails_def ents_def clause_true_def)

lemma ents_mono: "ents F X \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> ents F Y"
  by (auto simp: ents_def)

lemma finite_cur [simp]: "finite (cur cs sn)"
  by (rule finite_subset[of _ "{..<length sn}"]) (auto simp: cur_def seen_set_def)

lemma cur_lits_mono: "V \<subseteq> W \<Longrightarrow> cur_lits cs V \<subseteq> cur_lits cs W"
  by (auto simp: cur_lits_def)

lemma cur_lits_insert: "cur_lits cs (insert v V) = insert (lit_neg (trail cs ! tpos cs v)) (cur_lits cs V)"
  by (simp add: cur_lits_def)

lemma false_in_cur_lits:
  assumes "W1 cs" "false_lit cs l" "lit_var l \<in> V"
  shows "l \<in> cur_lits cs V"
proof -
  have "trail cs ! tpos cs (lit_var (lit_neg l)) = lit_neg l"
    using tpos_lit(1)[OF assms(1), of "lit_neg l"] assms(2) by (simp add: false_lit_def)
  then have "lit_neg (trail cs ! tpos cs (lit_var l)) = l" by simp
  with assms(3) show ?thesis unfolding cur_lits_def by force
qed

text \<open>Two false literals with the same variable are equal.\<close>
lemma false_same_var:
  "W1 cs \<Longrightarrow> false_lit cs l \<Longrightarrow> false_lit cs l' \<Longrightarrow> lit_var l = lit_var l' \<Longrightarrow> l = l'"
  using W1_same_var[of cs "lit_neg l" "lit_neg l'"] by (simp add: false_lit_def) (metis lit_neg_neg)

lemma false_var_assigned: "false_lit cs l \<Longrightarrow> lit_var l \<in> lit_var ` set (trail cs)"
  by (metis false_lit_def image_eqI lit_var_neg)

lemma false_tpos: "W1 cs \<Longrightarrow> false_lit cs l \<Longrightarrow> tpos cs (lit_var l) < length (trail cs)"
  using tpos_props(1) false_var_assigned by blast

lemma ana_lv_le_dl: "W1 cs \<Longrightarrow> W2 cs \<Longrightarrow> v \<in> lit_var ` set (trail cs) \<Longrightarrow> lv cs v \<le> dl cs"
  using lv_trail[OF _ tpos_props(1)] tpos_props(2) level_at_le_dl by metis

text \<open>The boundary of the current decision level.\<close>
definition bnd :: "cst \<Rightarrow> nat" where
  "bnd cs = nat (tlim cs ! (dl cs - 1))"

lemma lv_below_bnd:
  assumes "W1 cs" "W2 cs" "0 < dl cs" "v \<in> lit_var ` set (trail cs)"
  shows "tpos cs v < bnd cs \<longleftrightarrow> lv cs v < dl cs"
proof -
  have "lv cs v = level_at cs (tpos cs v)"
    using lv_trail[OF assms(2) tpos_props(1)[OF assms(1,4)]] tpos_props(2)[OF assms(1,4)] by simp
  moreover have "tpos cs v < bnd cs \<longleftrightarrow> level_at cs (tpos cs v) \<le> dl cs - 1"
    using below_boundary_iff[OF assms(2), of "dl cs - 1" "tpos cs v"] assms(3) by (simp add: bnd_def)
  ultimately show ?thesis using assms(3) by linarith
qed

lemma decision_at_bnd:
  assumes "W1 cs" "W4 cs" "v \<in> lit_var ` set (trail cs)" "rsn cs ! v = cref_undef"
    "lv cs v = dl cs" "0 < dl cs"
  shows "tpos cs v = bnd cs"
proof -
  let ?i = "tpos cs v"
  have i: "?i < length (trail cs)" "lit_var (trail cs ! ?i) = v" using tpos_props[OF assms(1,3)] by auto
  then show ?thesis using assms(2,4-6) unfolding W4_def bnd_def by metis
qed

lemma lvl_lv: "W1 cs \<Longrightarrow> W2 cs \<Longrightarrow> v \<in> lit_var ` set (trail cs) \<Longrightarrow> lvl cs ! v = int (lv cs v)"
  using tpos_props[of cs v] by (metis W2_def lv_def nat_int)

text \<open>Resolution with a reason clause, dropping root-false literals: the
  semantic step behind INVARIANTS 3.4.6 (L-RES and L-RES-root).\<close>
lemma ents_resolve_reason:
  assumes wf: "W1 cs" "W2 cs" "W4 cs" "W5 cs"
    and p: "p \<in> set (trail cs)" "rsn cs ! lit_var p \<noteq> cref_undef"
    and h: "ents (G cs) (insert (lit_neg p) X)" and XY: "X \<subseteq> Y"
    and cov: "\<forall>l\<in>set (tl (clits cs (rsn cs ! lit_var p))). lv cs (lit_var l) = 0 \<or> l \<in> Y"
  shows "ents (G cs) Y"
  unfolding ents_def
proof (intro allI impI)
  fix \<sigma> assume m: "models \<sigma> (G cs)"
  note R = W4_reason[OF wf(1,3,4) p]
  show "\<exists>l\<in>Y. lit_true \<sigma> l"
  proof (cases "lit_true \<sigma> (lit_neg p)")
    case False
    then show ?thesis using h m XY unfolding ents_def by blast
  next
    case True
    have "clause_true \<sigma> (p # tl (clits cs (rsn cs ! lit_var p)))"
      using G_models_db[OF m R(1)] by (subst (asm) R(3))
    then obtain l where l: "l \<in> set (tl (clits cs (rsn cs ! lit_var p)))" "lit_true \<sigma> l"
      using True by (auto simp: clause_true_def)
    have f: "lit_neg l \<in> set (trail cs)" using R(5) l(1) by (auto dest: in_set_takeD)
    show ?thesis
    proof (cases "lv cs (lit_var l) = 0")
      case True
      then have "lit_neg l \<in> set (take (rootlen cs) (trail cs))"
        using lv0_root_lit[OF wf(1,2) f] by simp
      then show ?thesis using G_models_root[OF m] l(2) by fastforce
    next
      case False then show ?thesis using cov l by fastforce
    qed
  qed
qed

lemma ents_conflict:
  assumes wf: "W1 cs" "W2 cs" and cr: "cr \<in> db_refs cs" "\<forall>l\<in>set (clits cs cr). false_lit cs l"
    and cov: "\<forall>l\<in>set (clits cs cr). lv cs (lit_var l) = 0 \<or> l \<in> Y"
  shows "ents (G cs) Y"
  unfolding ents_def
proof (intro allI impI)
  fix \<sigma> assume m: "models \<sigma> (G cs)"
  obtain l where l: "l \<in> set (clits cs cr)" "lit_true \<sigma> l"
    using G_models_db[OF m cr(1)] by (auto simp: clause_true_def)
  show "\<exists>l\<in>Y. lit_true \<sigma> l"
  proof (cases "lv cs (lit_var l) = 0")
    case True
    then have "lit_neg l \<in> set (take (rootlen cs) (trail cs))"
      using lv0_root_lit[OF wf, of "lit_neg l"] cr(2) l(1) by (simp add: false_lit_def)
    then show ?thesis using G_models_root[OF m] l(2) by fastforce
  next
    case False then show ?thesis using cov l by fastforce
  qed
qed

section \<open>3.4.6 \<open>ms_solver_analyze\<close>: the resolution loop (lines 95-128)\<close>

text \<open>Precondition (AC plus conflict mode, INVARIANTS 3.4.6): \<open>cr\<close> is a
  database clause, all its literals are false, one has the current level.\<close>
definition ana_pre :: "cst \<Rightarrow> 32 word \<Rightarrow> bool" where
  "ana_pre cs cr \<longleftrightarrow>
     wf_except_W7 cs \<and> 0 < dl cs \<and> cr \<in> db_refs cs \<and> (\<forall>l\<in>set (clits cs cr). false_lit cs l) \<and>
     (\<exists>l\<in>set (clits cs cr). lv cs (lit_var l) = dl cs)"

lemma ana_preD:
  assumes "ana_pre cs cr"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5 cs" "W6 cs" "W8 cs" "W9 cs" "0 < dl cs"
    "cr \<in> db_refs cs" "\<forall>l\<in>set (clits cs cr). false_lit cs l"
    "\<exists>l\<in>set (clits cs cr). lv cs (lit_var l) = dl cs"
  using assms by (simp_all add: ana_pre_def wf_except_W7_def)

text \<open>Conflict mode supplies the current-level literal: the conflict was
  found on the watch list of \<open>M!qc\<close> with \<open>tlast \<le> qc\<close>.\<close>
lemma ana_level_at_top:
  assumes "W2 cs" "tlast cs \<le> i"
  shows "level_at cs i = dl cs"
proof -
  have "{k. k < dl cs \<and> nat (tlim cs ! k) \<le> i} = {..<dl cs}"
  proof (intro set_eqI iffI)
    fix k assume k: "k \<in> {..<dl cs}"
    then have "tlim cs \<noteq> []" by (auto simp: dl_def)
    then have "tlast cs = nat (tlim cs ! (dl cs - 1))" by (simp add: tlast_def last_conv_nth dl_def)
    moreover have "nat (tlim cs ! k) \<le> nat (tlim cs ! (dl cs - 1))"
      using W2_sorted_le[OF assms(1), of k "dl cs - 1"] k by simp
    ultimately show "k \<in> {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}" using k assms(2) by simp
  qed auto
  then show ?thesis by (simp add: level_at_def)
qed

lemma ana_pre_CM:
  assumes "wf_except_W7 cs" "0 < dl cs" "cr \<in> db_refs cs" "\<forall>l\<in>set (clits cs cr). false_lit cs l"
    "tlast cs \<le> qc" "qc < length (trail cs)" "lit_neg (trail cs ! qc) \<in> set (clits cs cr)"
  shows "ana_pre cs cr"
proof -
  have W2: "W2 cs" using assms(1) by (simp add: wf_except_W7_def)
  have "lv cs (lit_var (lit_neg (trail cs ! qc))) = dl cs"
    using lv_trail[OF W2 assms(6)] ana_level_at_top[OF W2 assms(5)] by simp
  then show ?thesis using assms by (auto simp: ana_pre_def intro!: bexI[of _ "lit_neg (trail cs ! qc)"])
qed

text \<open>Bookkeeping shared by all points of the loop: \<open>Lt\<close> is the learned
  vector without its first slot (\<open>learned = 0 # Lt\<close>).\<close>
definition ana_book :: "cst \<Rightarrow> 32 word \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lit list \<Rightarrow> bool" where
  "ana_book cs cr sn pc idx Lt \<longleftrightarrow>
     ana_pre cs cr \<and> length sn = nv cs \<and>
     (\<forall>l\<in>set Lt. false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> lv cs (lit_var l) < dl cs) \<and>
     distinct (map lit_var Lt) \<and>
     seen_set sn = lit_var ` set Lt \<union> cur cs sn \<and>
     (\<forall>v\<in>cur cs sn. v \<in> lit_var ` set (trail cs) \<and> tpos cs v < idx) \<and>
     idx \<le> length (trail cs) \<and> pc = card (cur cs sn)"

text \<open>Invariant AI at the head of the do-while body (line 100), state
  \<open>(sn, path_count, index, p, cf, Lt)\<close>.\<close>
definition ana_inv :: "cst \<Rightarrow> 32 word \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> lit list \<Rightarrow> bool" where
  "ana_inv cs cr sn pc idx p cf Lt \<longleftrightarrow>
     ana_book cs cr sn pc idx Lt \<and>
     (p = lit_undef \<longrightarrow> cf = cr \<and> Lt = [] \<and> seen_set sn = {} \<and> idx = length (trail cs)) \<and>
     (p \<noteq> lit_undef \<longrightarrow>
        idx < length (trail cs) \<and> p = trail cs ! idx \<and> lv cs (lit_var p) = dl cs \<and>
        sn ! lit_var p = 0 \<and> cf = rsn cs ! lit_var p \<and> cf \<noteq> cref_undef \<and> 0 < pc \<and>
        ents (G cs) (insert (lit_neg p) (set Lt \<union> cur_lits cs (cur cs sn))))"

text \<open>Entry (lines 95-98).\<close>
theorem ana_init:
  assumes "ana_pre cs cr"
  shows "ana_inv cs cr (seen cs) 0 (length (trail cs)) lit_undef cr []"
proof -
  note W = ana_preD[OF assms]
  have sn: "seen cs = replicate (nv cs) 0" using W(9) by (simp add: W9_def)
  then have "cur cs (seen cs) = {}" by (simp add: cur_def)
  then show ?thesis using assms sn by (simp add: ana_inv_def ana_book_def)
qed

lemma ana_invD:
  assumes "ana_inv cs cr sn pc idx p cf Lt"
  shows "ana_book cs cr sn pc idx Lt" "ana_pre cs cr"
  using assms by (simp_all add: ana_inv_def ana_book_def)

lemma ana_invD_undef:
  assumes "ana_inv cs cr sn pc idx p cf Lt" "p = lit_undef"
  shows "cf = cr" "Lt = []" "seen_set sn = {}" "idx = length (trail cs)"
  using assms unfolding ana_inv_def by blast+

lemma ana_invD_some:
  assumes "ana_inv cs cr sn pc idx p cf Lt" "p \<noteq> lit_undef"
  shows "idx < length (trail cs)" "p = trail cs ! idx" "lv cs (lit_var p) = dl cs"
    "sn ! lit_var p = 0" "cf = rsn cs ! lit_var p" "cf \<noteq> cref_undef" "0 < pc"
    "ents (G cs) (insert (lit_neg p) (set Lt \<union> cur_lits cs (cur cs sn)))"
  using assms unfolding ana_inv_def by blast+

lemma ana_bookD:
  assumes "ana_book cs cr sn pc idx Lt"
  shows "ana_pre cs cr" "length sn = nv cs"
    "\<forall>l\<in>set Lt. false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> lv cs (lit_var l) < dl cs"
    "distinct (map lit_var Lt)" "seen_set sn = lit_var ` set Lt \<union> cur cs sn"
    "\<forall>v\<in>cur cs sn. v \<in> lit_var ` set (trail cs) \<and> tpos cs v < idx"
    "idx \<le> length (trail cs)" "pc = card (cur cs sn)"
  using assms unfolding ana_book_def by blast+

text \<open>The conflict clause of every iteration is a database clause (the
  test of line 102 never fails).\<close>
lemma ana_confl_db:
  assumes "ana_inv cs cr sn pc idx p cf Lt"
  shows "cf \<in> db_refs cs" "cf \<noteq> cref_undef"
proof -
  note W = ana_preD[OF ana_invD(2)[OF assms]]
  show "cf \<in> db_refs cs"
  proof (cases "p = lit_undef")
    case True then show ?thesis using ana_invD_undef(1)[OF assms True] W(11) by simp
  next
    case False
    note h = ana_invD_some[OF assms False]
    have "p \<in> set (trail cs)" using h(1,2) by simp
    then show ?thesis using W4_reason(1)[OF W(2,5,6), of p] h(5,6) by simp
  qed
  then show "cf \<noteq> cref_undef" using W5_db_ref_ne_undef[OF W(6)] by blast
qed

definition ana_j0 :: "int \<Rightarrow> nat" where
  "ana_j0 p = (if p = lit_undef then 0 else 1)"

lemma nth_in_tl: "1 \<le> k \<Longrightarrow> k < length c \<Longrightarrow> c ! k \<in> set (tl c)"
  by (cases c) (auto simp: nth_Cons split: nat.splits)

text \<open>The literals scanned by the clause loop (\<open>k \<ge> j0\<close>) are false, valid,
  and assigned before position \<open>index\<close>.\<close>
lemma ana_clause_lit:
  assumes inv: "ana_inv cs cr sn pc idx p cf Lt"
    and k: "ana_j0 p \<le> k" "k < length (clits cs cf)"
  shows "false_lit cs (clits cs cf ! k)" "tpos cs (lit_var (clits cs cf ! k)) < idx"
    "lit_var (clits cs cf ! k) < nv cs"
proof -
  note W = ana_preD[OF ana_invD(2)[OF inv]]
  let ?l = "clits cs cf ! k"
  have mem: "?l \<in> set (clits cs cf)" using k(2) by simp
  show "lit_var ?l < nv cs" using db_lits_valid[OF W(6) ana_confl_db(1)[OF inv] mem] .
  have "false_lit cs ?l \<and> tpos cs (lit_var ?l) < idx"
  proof (cases "p = lit_undef")
    case True
    note h = ana_invD_undef[OF inv True]
    show ?thesis using W(12) mem false_tpos[OF W(2)] h(1,4) by auto
  next
    case False
    note h = ana_invD_some[OF inv False]
    have pM: "p \<in> set (trail cs)" using h(1,2) by simp
    have tp: "tpos cs (lit_var p) = idx" using tpos_unique[OF W(2) h(1)] h(2) by simp
    have "1 \<le> k" using k(1) False by (simp add: ana_j0_def)
    then have "?l \<in> set (tl (clits cs cf))" using k(2) by (rule nth_in_tl)
    then have "lit_neg ?l \<in> set (take idx (trail cs))"
      using W4_reason(5)[OF W(2,5,6) pM] h(5,6) tp by simp
    then show ?thesis
      using tpos_take[OF W(2)] by (fastforce simp: false_lit_def dest: in_set_takeD)
  qed
  then show "false_lit cs ?l" "tpos cs (lit_var ?l) < idx" by auto
qed

text \<open>Clause loop (lines 103-113), counter \<open>j\<close> from \<open>j0\<close>; \<open>sn0\<close>,
  \<open>Lt0\<close> are the values at the head of the body.\<close>
definition ana_cov :: "cst \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> lit list \<Rightarrow> bool" where
  "ana_cov cs p cf j sn Lt \<longleftrightarrow>
     (\<forall>k\<in>{ana_j0 p..<j}. lv cs (lit_var (clits cs cf ! k)) = 0 \<or>
                         clits cs cf ! k \<in> set Lt \<union> cur_lits cs (cur cs sn))"

definition ana_cl :: "cst \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> lit list \<Rightarrow> int list \<Rightarrow>
                      nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> lit list \<Rightarrow> bool" where
  "ana_cl cs cr p cf idx Lt0 sn0 j sn pc Lt \<longleftrightarrow>
     (\<exists>pc0. ana_inv cs cr sn0 pc0 idx p cf Lt0) \<and> ana_book cs cr sn pc idx Lt \<and>
     set Lt0 \<subseteq> set Lt \<and> cur cs sn0 \<subseteq> cur cs sn \<and>
     ana_j0 p \<le> j \<and> j \<le> length (clits cs cf) \<and> ana_cov cs p cf j sn Lt"

lemma ana_cov_Suc:
  assumes "ana_cov cs p cf j sn Lt" "set Lt \<subseteq> set Lt'" "cur cs sn \<subseteq> cur cs sn'" "ana_j0 p \<le> j"
    and "lv cs (lit_var (clits cs cf ! j)) = 0 \<or> clits cs cf ! j \<in> set Lt' \<union> cur_lits cs (cur cs sn')"
  shows "ana_cov cs p cf (Suc j) sn' Lt'"
proof -
  have sub: "cur_lits cs (cur cs sn) \<subseteq> cur_lits cs (cur cs sn')" by (rule cur_lits_mono[OF assms(3)])
  show ?thesis unfolding ana_cov_def
  proof
    fix k assume k: "k \<in> {ana_j0 p..<Suc j}"
    show "lv cs (lit_var (clits cs cf ! k)) = 0 \<or> clits cs cf ! k \<in> set Lt' \<union> cur_lits cs (cur cs sn')"
    proof (cases "k = j")
      case True then show ?thesis using assms(5) by simp
    next
      case False
      then have "k \<in> {ana_j0 p..<j}" using k by auto
      then have "lv cs (lit_var (clits cs cf ! k)) = 0 \<or> clits cs cf ! k \<in> set Lt \<union> cur_lits cs (cur cs sn)"
        using assms(1) unfolding ana_cov_def by blast
      then show ?thesis using assms(2) sub by blast
    qed
  qed
qed

lemma ana_clD:
  assumes "ana_cl cs cr p cf idx Lt0 sn0 j sn pc Lt"
  shows "\<exists>pc0. ana_inv cs cr sn0 pc0 idx p cf Lt0" "ana_book cs cr sn pc idx Lt"
    "set Lt0 \<subseteq> set Lt" "cur cs sn0 \<subseteq> cur cs sn" "ana_j0 p \<le> j" "j \<le> length (clits cs cf)"
    "ana_cov cs p cf j sn Lt"
  using assms unfolding ana_cl_def by blast+

theorem ana_cl_start:
  assumes "ana_inv cs cr sn pc idx p cf Lt"
  shows "ana_cl cs cr p cf idx Lt sn (ana_j0 p) sn pc Lt"
proof -
  note W = ana_preD[OF ana_invD(2)[OF assms]]
  have "ana_j0 p \<le> length (clits cs cf)"
    using W5_clause(1)[OF W(6) ana_confl_db(1)[OF assms]] by (simp add: ana_j0_def)
  then show ?thesis using assms ana_invD(1)[OF assms] unfolding ana_cl_def ana_cov_def by auto
qed

text \<open>Case 1 of the loop body: the literal is already marked or at level 0.\<close>
theorem ana_cl_skip:
  assumes cl: "ana_cl cs cr p cf idx Lt0 sn0 j sn pc Lt" and j: "j < length (clits cs cf)"
    and c: "\<not> (sn ! lit_var (clits cs cf ! j) = 0 \<and> 0 < lvl cs ! lit_var (clits cs cf ! j))"
  shows "ana_cl cs cr p cf idx Lt0 sn0 (Suc j) sn pc Lt"
proof -
  let ?q = "clits cs cf ! j" and ?v = "lit_var (clits cs cf ! j)"
  note C = ana_clD[OF cl]
  obtain pc0 where inv: "ana_inv cs cr sn0 pc0 idx p cf Lt0" using C(1) by blast
  note B = ana_bookD[OF C(2)]
  note W = ana_preD[OF B(1)]
  note L = ana_clause_lit[OF inv C(5) j]
  have "lv cs ?v = 0 \<or> ?q \<in> set Lt \<union> cur_lits cs (cur cs sn)"
  proof (cases "sn ! ?v = 0")
    case True
    then have "\<not> 0 < lvl cs ! ?v" using c by simp
    then show ?thesis by (simp add: lv_def)
  next
    case False
    then have "?v \<in> seen_set sn" using L(3) B(2) by (simp add: seen_set_def)
    then have "?v \<in> lit_var ` set Lt \<or> ?v \<in> cur cs sn" using B(5) by blast
    then show ?thesis
    proof
      assume "?v \<in> lit_var ` set Lt"
      then obtain l where l: "l \<in> set Lt" "lit_var l = ?v" by auto
      then have "l = ?q" using false_same_var[OF W(2)] B(3) L(1) by metis
      then show ?thesis using l(1) by blast
    next
      assume "?v \<in> cur cs sn"
      then show ?thesis using false_in_cur_lits[OF W(2) L(1)] by blast
    qed
  qed
  then have "ana_cov cs p cf (Suc j) sn Lt" by (rule ana_cov_Suc[OF C(7) order_refl order_refl C(5)])
  then show ?thesis using C j unfolding ana_cl_def by auto
qed

text \<open>Case 2: unmarked, level \<open>> 0\<close>, at the current level: mark it and
  increment \<open>path_count\<close> (line 109).\<close>
theorem ana_cl_cur:
  assumes cl: "ana_cl cs cr p cf idx Lt0 sn0 j sn pc Lt" and j: "j < length (clits cs cf)"
    and c: "sn ! lit_var (clits cs cf ! j) = 0" "0 < lvl cs ! lit_var (clits cs cf ! j)"
      "int (dl cs) \<le> lvl cs ! lit_var (clits cs cf ! j)"
  shows "ana_cl cs cr p cf idx Lt0 sn0 (Suc j) (sn[lit_var (clits cs cf ! j) := 1]) (Suc pc) Lt"
proof -
  let ?q = "clits cs cf ! j" and ?v = "lit_var (clits cs cf ! j)"
  let ?sn = "sn[lit_var (clits cs cf ! j) := 1]"
  note C = ana_clD[OF cl]
  obtain pc0 where inv: "ana_inv cs cr sn0 pc0 idx p cf Lt0" using C(1) by blast
  note B = ana_bookD[OF C(2)]
  note W = ana_preD[OF B(1)]
  note L = ana_clause_lit[OF inv C(5) j]
  have va: "?v \<in> lit_var ` set (trail cs)" using false_var_assigned[OF L(1)] .
  have lvv: "lv cs ?v = dl cs"
    using ana_lv_le_dl[OF W(2,3) va] c(3) lvl_lv[OF W(2,3) va] by simp
  have vn: "?v \<notin> seen_set sn" using c(1) by (simp add: seen_set_def)
  have ss': "seen_set ?sn = insert ?v (seen_set sn)" using seen_set_upd1 L(3) B(2) by simp
  have cur': "cur cs ?sn = insert ?v (cur cs sn)" using ss' lvv by (auto simp: cur_def)
  have nc: "?v \<notin> cur cs sn" using vn by (simp add: cur_def)
  have book: "ana_book cs cr ?sn (Suc pc) idx Lt"
    unfolding ana_book_def using B cur' ss' nc va L(2) by auto
  have "?q \<in> cur_lits cs (cur cs ?sn)"
    using false_in_cur_lits[OF W(2) L(1)] cur' by simp
  then have "ana_cov cs p cf (Suc j) ?sn Lt"
    by (intro ana_cov_Suc[OF C(7) order_refl _ C(5)]) (auto simp: cur')
  then show ?thesis using C j book cur' unfolding ana_cl_def by auto
qed

text \<open>Case 3: unmarked, level \<open>> 0\<close>, below the current level: mark it and
  push it on \<open>learned\<close> (line 110).\<close>
theorem ana_cl_lt:
  assumes cl: "ana_cl cs cr p cf idx Lt0 sn0 j sn pc Lt" and j: "j < length (clits cs cf)"
    and c: "sn ! lit_var (clits cs cf ! j) = 0" "0 < lvl cs ! lit_var (clits cs cf ! j)"
      "lvl cs ! lit_var (clits cs cf ! j) < int (dl cs)"
  shows "ana_cl cs cr p cf idx Lt0 sn0 (Suc j) (sn[lit_var (clits cs cf ! j) := 1]) pc
           (Lt @ [clits cs cf ! j])"
proof -
  let ?q = "clits cs cf ! j" and ?v = "lit_var (clits cs cf ! j)"
  let ?sn = "sn[lit_var (clits cs cf ! j) := 1]"
  note C = ana_clD[OF cl]
  obtain pc0 where inv: "ana_inv cs cr sn0 pc0 idx p cf Lt0" using C(1) by blast
  note B = ana_bookD[OF C(2)]
  note W = ana_preD[OF B(1)]
  note L = ana_clause_lit[OF inv C(5) j]
  have va: "?v \<in> lit_var ` set (trail cs)" using false_var_assigned[OF L(1)] .
  have lvv: "lv cs ?v < dl cs" "0 < lv cs ?v" using c(2,3) lvl_lv[OF W(2,3) va] by simp_all
  have vn: "?v \<notin> seen_set sn" using c(1) by (simp add: seen_set_def)
  have ss': "seen_set ?sn = insert ?v (seen_set sn)" using seen_set_upd1 L(3) B(2) by simp
  have cur': "cur cs ?sn = cur cs sn" using ss' lvv by (auto simp: cur_def)
  have nL: "?v \<notin> lit_var ` set Lt" using vn B(5) by blast
  have book: "ana_book cs cr ?sn pc idx (Lt @ [?q])"
    unfolding ana_book_def using B cur' ss' nL L(1) lvv by auto
  have "ana_cov cs p cf (Suc j) ?sn (Lt @ [?q])"
    by (rule ana_cov_Suc[OF C(7) _ _ C(5)]) (auto simp: cur')
  then show ?thesis using C j book cur' unfolding ana_cl_def by auto
qed

text \<open>Invariant after the clause loop (before the index scan, line 114):
  the resolvent is entailed and \<open>path_count > 0\<close>.\<close>
definition ana_mid :: "cst \<Rightarrow> 32 word \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lit list \<Rightarrow> bool" where
  "ana_mid cs cr sn pc idx Lt \<longleftrightarrow>
     ana_book cs cr sn pc idx Lt \<and> 0 < pc \<and> ents (G cs) (set Lt \<union> cur_lits cs (cur cs sn))"

theorem ana_cl_end:
  assumes cl: "ana_cl cs cr p cf idx Lt0 sn0 (length (clits cs cf)) sn pc Lt"
  shows "ana_mid cs cr sn pc idx Lt"
proof -
  note C = ana_clD[OF cl]
  obtain pc0 where inv: "ana_inv cs cr sn0 pc0 idx p cf Lt0" using C(1) by blast
  note B = ana_bookD[OF C(2)]
  note W = ana_preD[OF B(1)]
  let ?Y = "set Lt \<union> cur_lits cs (cur cs sn)"
  have cov: "\<And>k. ana_j0 p \<le> k \<Longrightarrow> k < length (clits cs cf) \<Longrightarrow>
               lv cs (lit_var (clits cs cf ! k)) = 0 \<or> clits cs cf ! k \<in> ?Y"
    using C(7) unfolding ana_cov_def by auto
  have "ents (G cs) ?Y \<and> cur cs sn \<noteq> {}"
  proof (cases "p = lit_undef")
    case True
    note h = ana_invD_undef[OF inv True]
    have j0: "ana_j0 p = 0" using True by (simp add: ana_j0_def)
    have cov': "\<forall>l\<in>set (clits cs cr). lv cs (lit_var l) = 0 \<or> l \<in> ?Y"
    proof
      fix l assume "l \<in> set (clits cs cr)"
      then obtain k where "k < length (clits cs cf)" "clits cs cf ! k = l"
        using h(1) by (auto simp: in_set_conv_nth)
      then show "lv cs (lit_var l) = 0 \<or> l \<in> ?Y" using cov[of k] j0 by simp
    qed
    have e: "ents (G cs) ?Y" by (rule ents_conflict[OF W(2,3,11,12) cov'])
    obtain l where l: "l \<in> set (clits cs cr)" "lv cs (lit_var l) = dl cs" using W(13) by blast
    then have "l \<notin> set Lt" using B(3) by fastforce
    then have "l \<in> cur_lits cs (cur cs sn)" using cov' l W(10) by fastforce
    then show ?thesis using e by (auto simp: cur_lits_def)
  next
    case False
    note h = ana_invD_some[OF inv False]
    have j0: "ana_j0 p = 1" using False by (simp add: ana_j0_def)
    have pM: "p \<in> set (trail cs)" using h(1,2) by simp
    have cov': "\<forall>l\<in>set (tl (clits cs (rsn cs ! lit_var p))). lv cs (lit_var l) = 0 \<or> l \<in> ?Y"
    proof
      fix l assume "l \<in> set (tl (clits cs (rsn cs ! lit_var p)))"
      then obtain k where "k < length (tl (clits cs cf))" "tl (clits cs cf) ! k = l"
        using h(5) by (auto simp: in_set_conv_nth)
      then have "Suc k < length (clits cs cf)" "clits cs cf ! Suc k = l"
        by (simp_all add: nth_tl)
      then show "lv cs (lit_var l) = 0 \<or> l \<in> ?Y" using cov[of "Suc k"] j0 by simp
    qed
    have XY: "set Lt0 \<union> cur_lits cs (cur cs sn0) \<subseteq> ?Y" using C(3) cur_lits_mono[OF C(4)] by blast
    have e: "ents (G cs) ?Y"
      by (rule ents_resolve_reason[OF W(2,3,5,6) pM _ h(8) XY cov']) (use h(5,6) in simp)
    have "cur cs sn0 \<noteq> {}" using h(7) ana_bookD(8)[OF ana_invD(1)[OF inv]] by auto
    then show ?thesis using e C(4) by auto
  qed
  then show ?thesis using C(2) B(8) by (simp add: ana_mid_def card_gt_0_iff)
qed

text \<open>Index scan (lines 116-122): with \<open>\<forall>i'\<in>[i, index). seen = 0\<close>
  as loop invariant, the scan cannot run out (the test of line 123 never
  fails).\<close>
theorem ana_scan_bound:
  assumes mid: "ana_mid cs cr sn pc idx Lt"
    and z: "\<forall>i'. i \<le> i' \<and> i' < idx \<longrightarrow> sn ! lit_var (trail cs ! i') = 0"
  shows "0 < i"
proof -
  have b: "ana_book cs cr sn pc idx Lt" and pc: "0 < pc" using mid by (simp_all add: ana_mid_def)
  note W = ana_preD[OF conjunct1[OF b[unfolded ana_book_def]]]
  have "cur cs sn \<noteq> {}" using b pc by (auto simp: ana_book_def)
  then obtain w where w: "w \<in> cur cs sn" by blast
  then have wa: "w \<in> lit_var ` set (trail cs)" "tpos cs w < idx" using b by (auto simp: ana_book_def)
  have "sn ! w \<noteq> 0" using w by (simp add: cur_def seen_set_def)
  then have "sn ! lit_var (trail cs ! tpos cs w) \<noteq> 0" using tpos_props(2)[OF W(2) wa(1)] by simp
  then have "\<not> i \<le> tpos cs w" using z wa(2) by blast
  then show ?thesis by simp
qed

text \<open>Exit facts at line 128 (\<open>learned = Lc\<close> with \<open>Lc ! 0 = lit_neg p\<close>):
  shared by the minimisation and backjump parts.\<close>
definition lc_ok :: "cst \<Rightarrow> lit list \<Rightarrow> bool" where
  "lc_ok cs Lc \<longleftrightarrow>
     wf_except_W7 cs \<and> 0 < dl cs \<and> Lc \<noteq> [] \<and> G cs \<Turnstile>c Lc \<and>
     lit_neg (hd Lc) \<in> set (trail cs) \<and> lv cs (lit_var (hd Lc)) = dl cs \<and>
     (\<forall>l\<in>set (tl Lc). false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> lv cs (lit_var l) < dl cs) \<and>
     distinct (map lit_var Lc)"

definition ana_exit :: "cst \<Rightarrow> int list \<Rightarrow> lit list \<Rightarrow> bool" where
  "ana_exit cs sn Lc \<longleftrightarrow> lc_ok cs Lc \<and> length sn = nv cs \<and> seen_set sn = lit_var ` set (tl Lc)"

text \<open>Lines 123-126 after a successful scan stopping at position \<open>k\<close>:
  the found variable is a current-level one, and either the loop continues
  with AI, or (\<open>path_count = 0\<close>) the first UIP is found.\<close>
theorem ana_found:
  assumes mid: "ana_mid cs cr sn pc idx Lt"
    and k: "k < idx" "sn ! lit_var (trail cs ! k) \<noteq> 0"
    and z: "\<forall>i'. k < i' \<and> i' < idx \<longrightarrow> sn ! lit_var (trail cs ! i') = 0"
  shows "lit_var (trail cs ! k) \<in> cur cs sn"
    "0 < pc - 1 \<Longrightarrow> ana_inv cs cr (sn[lit_var (trail cs ! k) := 0]) (pc - 1) k (trail cs ! k)
                      (rsn cs ! lit_var (trail cs ! k)) Lt"
    "pc - 1 = 0 \<Longrightarrow> ana_exit cs (sn[lit_var (trail cs ! k) := 0]) (lit_neg (trail cs ! k) # Lt)"
proof -
  let ?p = "trail cs ! k" and ?x = "lit_var (trail cs ! k)" and ?sn = "sn[lit_var (trail cs ! k) := 0]"
  have b: "ana_book cs cr sn pc idx Lt" and pc: "0 < pc"
    and e: "ents (G cs) (set Lt \<union> cur_lits cs (cur cs sn))" using mid by (simp_all add: ana_mid_def)
  note W = ana_preD[OF conjunct1[OF b[unfolded ana_book_def]]]
  have len: "length sn = nv cs" and ss: "seen_set sn = lit_var ` set Lt \<union> cur cs sn"
    and Lt: "\<forall>l\<in>set Lt. false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> lv cs (lit_var l) < dl cs"
    and dLt: "distinct (map lit_var Lt)"
    and cpos: "\<forall>v\<in>cur cs sn. v \<in> lit_var ` set (trail cs) \<and> tpos cs v < idx"
    and iM: "idx \<le> length (trail cs)" and pcc: "pc = card (cur cs sn)"
    using b by (simp_all add: ana_book_def)
  have kM: "k < length (trail cs)" using k(1) iM by simp
  have pM: "?p \<in> set (trail cs)" using kM by simp
  have xa: "?x \<in> lit_var ` set (trail cs)" using pM by simp
  have tpx: "tpos cs ?x = k" using tpos_unique[OF W(2) kM] .
  have xS: "?x \<in> seen_set sn" using k(2) trail_var_lt[OF W(2) pM] len by (simp add: seen_set_def)
  have ne: "cur cs sn \<noteq> {}" using pc pcc by auto
  have nz: "sn ! w \<noteq> 0" if "w \<in> cur cs sn" for w using that by (simp add: cur_def seen_set_def)
  have notin: "\<not> (k < tpos cs w)" if "w \<in> cur cs sn" for w
  proof
    assume "k < tpos cs w"
    moreover have "sn ! lit_var (trail cs ! tpos cs w) \<noteq> 0"
      using nz[OF that] tpos_props(2)[OF W(2)] cpos that by simp
    ultimately show False using z cpos that by blast
  qed
  have lvc: "lv cs w = dl cs" if "w \<in> cur cs sn" for w using that by (simp add: cur_def)
  show xc: "?x \<in> cur cs sn"
  proof (rule ccontr)
    assume "?x \<notin> cur cs sn"
    then have "?x \<in> lit_var ` set Lt" using xS ss by blast
    then have "lv cs ?x < dl cs" using Lt by auto
    then have "k < bnd cs" using lv_below_bnd[OF W(2,3,10) xa] tpx by simp
    moreover obtain w where w: "w \<in> cur cs sn" using ne by blast
    moreover have "\<not> tpos cs w < bnd cs" using lv_below_bnd[OF W(2,3,10)] cpos w lvc by simp
    ultimately show False using notin by force
  qed
  have xLt: "?x \<notin> lit_var ` set Lt" using xc Lt by (auto simp: cur_def)
  have ss': "seen_set ?sn = seen_set sn - {?x}" by (rule seen_set_upd0)
  have cur': "cur cs ?sn = cur cs sn - {?x}" using ss' by (auto simp: cur_def)
  have below: "tpos cs w < k" if "w \<in> cur cs ?sn" for w
  proof -
    have w: "w \<in> cur cs sn" "w \<noteq> ?x" using that cur' by auto
    have "tpos cs w \<noteq> k" using w(2) tpos_props(2)[OF W(2)] cpos w(1) by force
    then show ?thesis using notin[OF w(1)] by simp
  qed
  have pcc': "pc - 1 = card (cur cs ?sn)" using cur' xc pcc by simp
  have book': "ana_book cs cr ?sn (pc - 1) k Lt"
    using b ss' cur' xLt below kM pcc' cpos len by (auto simp: ana_book_def)
  have clx: "cur_lits cs (cur cs sn) = insert (lit_neg ?p) (cur_lits cs (cur cs ?sn))"
  proof -
    have "cur cs sn = insert ?x (cur cs ?sn)" using cur' xc by blast
    then show ?thesis by (simp add: cur_lits_insert tpx)
  qed
  have e': "ents (G cs) (insert (lit_neg ?p) (set Lt \<union> cur_lits cs (cur cs ?sn)))"
    using e clx by (simp add: insert_commute)
  have lvx: "lv cs ?x = dl cs" using lvc[OF xc] .
  show "ana_inv cs cr ?sn (pc - 1) k ?p (rsn cs ! ?x) Lt" if p1: "0 < pc - 1"
  proof -
    have "rsn cs ! ?x \<noteq> cref_undef"
    proof
      assume u: "rsn cs ! ?x = cref_undef"
      have "k = bnd cs" using decision_at_bnd[OF W(2,5) xa u lvx W(10)] tpx by simp
      obtain w where w: "w \<in> cur cs ?sn" using p1 pcc' by (metis card.empty less_irrefl ex_in_conv)
      then have "w \<in> cur cs sn" using cur' by simp
      then have "\<not> tpos cs w < bnd cs" using lv_below_bnd[OF W(2,3,10)] cpos lvc by simp
      then show False using below[OF w] \<open>k = bnd cs\<close> by simp
    qed
    then show ?thesis
      using book' trail_lit_ne_undef[OF W(2) pM] kM lvx p1 e' trail_var_lt[OF W(2) pM] len
      by (simp add: ana_inv_def)
  qed
  show "ana_exit cs ?sn (lit_neg ?p # Lt)" if p0: "pc - 1 = 0"
  proof -
    have c0: "cur cs ?sn = {}" using p0 pcc' by simp
    have "G cs \<Turnstile>c lit_neg ?p # Lt" using e' c0 by (simp add: ents_iff cur_lits_def)
    moreover have "wf_except_W7 cs" using ana_bookD(1)[OF b] by (simp add: ana_pre_def)
    ultimately show ?thesis using pM lvx Lt dLt xLt W(10) ss' ss c0 cur' len
      by (auto simp: ana_exit_def lc_ok_def)
  qed
qed

section \<open>Clearing seen marks\<close>

text \<open>Resetting the marks of the variables of a literal list (the clear
  loop of \<open>analyze\<close>, lines 192-197, and the failure reset of
  \<open>lit_redundant\<close>, lines 76-80). The seen vector after \<open>k\<close> iterations
  is \<open>clear_marks (take k ls) sn\<close> (\<open>fold_take_Suc\<close>).\<close>
definition clear_marks :: "lit list \<Rightarrow> int list \<Rightarrow> int list" where
  "clear_marks ls sn = fold (\<lambda>l s. s[lit_var l := 0]) ls sn"

lemma length_clear_marks [simp]: "length (clear_marks ls sn) = length sn"
  unfolding clear_marks_def by (induction ls arbitrary: sn) auto

lemma nth_clear_marks:
  "v < length sn \<Longrightarrow> clear_marks ls sn ! v = (if v \<in> lit_var ` set ls then 0 else sn ! v)"
  unfolding clear_marks_def by (rule nth_fold_upd_const)

theorem clear_marks_all:
  assumes "seen_set sn \<subseteq> lit_var ` set ls" "length sn = n"
  shows "clear_marks ls sn = replicate n 0"
proof (rule nth_equalityI)
  show "length (clear_marks ls sn) = length (replicate n 0)" using assms(2) by simp
  fix v assume "v < length (clear_marks ls sn)"
  then have v: "v < length sn" by simp
  show "clear_marks ls sn ! v = replicate n 0 ! v"
    using nth_clear_marks[OF v] assms v by (auto simp: seen_set_def)
qed

section \<open>3.4.5 \<open>ms_solver_lit_redundant\<close>\<close>

text \<open>Stack loop state \<open>(sn, st, tc)\<close> relative to the entry values
  \<open>sn0\<close>, \<open>tc0\<close> (\<open>top = |tc0|\<close>). \<open>X\<close> is the set of popped variables whose
  reason is still being scanned (empty at the head of the outer loop).
  New marks are exactly the variables of the new \<open>toclear\<close> entries; every
  new or initial variable not on the stack is closed.\<close>
definition red_inv :: "cst \<Rightarrow> lit \<Rightarrow> int list \<Rightarrow> lit list \<Rightarrow> var set \<Rightarrow> int list \<Rightarrow> lit list \<Rightarrow>
                       lit list \<Rightarrow> bool" where
  "red_inv cs q sn0 tc0 X sn st tc \<longleftrightarrow>
     wf_except_W7 cs \<and> length sn0 = nv cs \<and> length sn = nv cs \<and>
     seen_set sn0 \<subseteq> seen_set sn \<and>
     (\<forall>v. v \<notin> seen_set sn - seen_set sn0 \<longrightarrow> sn ! v = sn0 ! v) \<and>
     take (length tc0) tc = tc0 \<and> length tc0 \<le> length tc \<and>
     lit_var ` set (drop (length tc0) tc) = seen_set sn - seen_set sn0 \<and>
     (\<forall>l\<in>set (drop (length tc0) tc). lit_var l < nv cs) \<and>
     seen_set sn - seen_set sn0 \<subseteq> lit_var ` set (trail cs) \<and>
     (\<forall>l\<in>set st. false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> rsn cs ! lit_var l \<noteq> cref_undef \<and>
                  lit_var l \<in> (seen_set sn - seen_set sn0) \<union> {lit_var q}) \<and>
     (\<forall>v\<in>((seen_set sn - seen_set sn0) \<union> {lit_var q}) - X.
        v \<notin> lit_var ` set st \<longrightarrow> closed cs (seen_set sn) v)"

text \<open>Inner loop (lines 65-86) over the reason \<open>c\<close> of the popped variable
  \<open>v\<close>, counter \<open>j\<close> from 1.\<close>
definition red_inner :: "cst \<Rightarrow> lit \<Rightarrow> int list \<Rightarrow> lit list \<Rightarrow> var \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow>
                         lit list \<Rightarrow> lit list \<Rightarrow> bool" where
  "red_inner cs q sn0 tc0 v j sn st tc \<longleftrightarrow>
     red_inv cs q sn0 tc0 {v} sn st tc \<and>
     v \<in> (seen_set sn - seen_set sn0) \<union> {lit_var q} \<and> v \<in> lit_var ` set (trail cs) \<and>
     rsn cs ! v \<noteq> cref_undef \<and> 1 \<le> j \<and> j \<le> length (clits cs (rsn cs ! v)) \<and>
     (\<forall>k\<in>{1..<j}. lv cs (lit_var (clits cs (rsn cs ! v) ! k)) = 0 \<or>
                  lit_var (clits cs (rsn cs ! v) ! k) \<in> seen_set sn)"

lemma red_invD:
  assumes "red_inv cs q sn0 tc0 X sn st tc"
  shows "wf_except_W7 cs" "length sn0 = nv cs" "length sn = nv cs" "seen_set sn0 \<subseteq> seen_set sn"
    "\<forall>v. v \<notin> seen_set sn - seen_set sn0 \<longrightarrow> sn ! v = sn0 ! v"
    "take (length tc0) tc = tc0" "length tc0 \<le> length tc"
    "lit_var ` set (drop (length tc0) tc) = seen_set sn - seen_set sn0"
    "\<forall>l\<in>set (drop (length tc0) tc). lit_var l < nv cs"
    "seen_set sn - seen_set sn0 \<subseteq> lit_var ` set (trail cs)"
    "\<forall>l\<in>set st. false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> rsn cs ! lit_var l \<noteq> cref_undef \<and>
                  lit_var l \<in> (seen_set sn - seen_set sn0) \<union> {lit_var q}"
    "\<forall>v\<in>((seen_set sn - seen_set sn0) \<union> {lit_var q}) - X.
        v \<notin> lit_var ` set st \<longrightarrow> closed cs (seen_set sn) v"
  using assms unfolding red_inv_def by blast+

lemma wf7D:
  assumes "wf_except_W7 cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5 cs" "W6 cs" "W8 cs" "W9 cs" "W10 cs" "W11 cs"
  using assms by (simp_all add: wf_except_W7_def)

lemma closed_mono: "closed cs S v \<Longrightarrow> S \<subseteq> S' \<Longrightarrow> closed cs S' v"
  by (auto simp: closed_def)

text \<open>The reason of an assigned variable, read through a false literal.\<close>
lemma reason_of_false:
  assumes "W1 cs" "W4 cs" "W5 cs" "false_lit cs e" "rsn cs ! lit_var e \<noteq> cref_undef"
  shows "rsn cs ! lit_var e \<in> db_refs cs"
    "\<forall>l\<in>set (tl (clits cs (rsn cs ! lit_var e))). false_lit cs l"
proof -
  have m: "lit_neg e \<in> set (trail cs)" using assms(4) by (simp add: false_lit_def)
  note R = W4_reason[OF assms(1-3) m]
  show "rsn cs ! lit_var e \<in> db_refs cs" using R(1) assms(5) by simp
  show "\<forall>l\<in>set (tl (clits cs (rsn cs ! lit_var e))). false_lit cs l"
    using R(5) assms(5) by (auto simp: false_lit_def dest: in_set_takeD)
qed

text \<open>Entry (lines 51-56).\<close>
theorem red_init:
  assumes "wf_except_W7 cs" "length sn = nv cs" "false_lit cs q" "0 < lv cs (lit_var q)"
    "rsn cs ! lit_var q \<noteq> cref_undef"
  shows "red_inv cs q sn tc {} sn [q] tc"
  using assms by (simp add: red_inv_def)

text \<open>Pop (lines 58-64): the popped literal has a reason in the database.\<close>
theorem red_pop:
  assumes inv: "red_inv cs q sn0 tc0 {} sn (st @ [e]) tc"
  shows "red_inner cs q sn0 tc0 (lit_var e) 1 sn st tc"
    "rsn cs ! lit_var e \<noteq> cref_undef" "rsn cs ! lit_var e \<in> db_refs cs"
proof -
  note I = red_invD[OF inv]
  note W = wf7D[OF I(1)]
  have e: "false_lit cs e" "0 < lv cs (lit_var e)" "rsn cs ! lit_var e \<noteq> cref_undef"
    "lit_var e \<in> (seen_set sn - seen_set sn0) \<union> {lit_var q}" using I(11) by auto
  show "rsn cs ! lit_var e \<noteq> cref_undef" by (rule e(3))
  show db: "rsn cs ! lit_var e \<in> db_refs cs" using reason_of_false(1)[OF W(2,5,6) e(1,3)] .
  have stl: "\<forall>l\<in>set st. false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> rsn cs ! lit_var l \<noteq> cref_undef \<and>
                  lit_var l \<in> (seen_set sn - seen_set sn0) \<union> {lit_var q}" using I(11) by simp
  have cl: "\<forall>v\<in>((seen_set sn - seen_set sn0) \<union> {lit_var q}) - {lit_var e}.
        v \<notin> lit_var ` set st \<longrightarrow> closed cs (seen_set sn) v"
  proof (intro ballI impI)
    fix v assume "v \<in> ((seen_set sn - seen_set sn0) \<union> {lit_var q}) - {lit_var e}" "v \<notin> lit_var ` set st"
    then have "v \<in> ((seen_set sn - seen_set sn0) \<union> {lit_var q}) - {}" "v \<notin> lit_var ` set (st @ [e])"
      by auto
    then show "closed cs (seen_set sn) v" using I(12) by blast
  qed
  have "red_inv cs q sn0 tc0 {lit_var e} sn st tc"
    unfolding red_inv_def by (intro conjI I(1) I(2) I(3) I(4) I(5) I(6) I(7) I(8) I(9) I(10) stl cl)
  moreover have "1 \<le> length (clits cs (rsn cs ! lit_var e))"
    using W5_clause(1)[OF W(6) db] by simp
  ultimately show "red_inner cs q sn0 tc0 (lit_var e) 1 sn st tc"
    using e false_var_assigned[OF e(1)] by (simp add: red_inner_def)
qed

lemma red_innerD:
  assumes "red_inner cs q sn0 tc0 v j sn st tc"
  shows "red_inv cs q sn0 tc0 {v} sn st tc" "v \<in> (seen_set sn - seen_set sn0) \<union> {lit_var q}"
    "v \<in> lit_var ` set (trail cs)" "rsn cs ! v \<noteq> cref_undef" "1 \<le> j"
    "j \<le> length (clits cs (rsn cs ! v))"
    "\<forall>k\<in>{1..<j}. lv cs (lit_var (clits cs (rsn cs ! v) ! k)) = 0 \<or>
                  lit_var (clits cs (rsn cs ! v) ! k) \<in> seen_set sn"
  using assms unfolding red_inner_def by auto

text \<open>Reason literals of the popped variable (\<open>j \<ge> 1\<close>) are false and valid.\<close>
lemma red_lit:
  assumes inn: "red_inner cs q sn0 tc0 v j sn st tc" and j: "j < length (clits cs (rsn cs ! v))"
  shows "false_lit cs (clits cs (rsn cs ! v) ! j)" "lit_var (clits cs (rsn cs ! v) ! j) < nv cs"
    "rsn cs ! v \<in> db_refs cs"
proof -
  note N = red_innerD[OF inn]
  note W = wf7D[OF red_invD(1)[OF N(1)]]
  let ?t = "trail cs ! tpos cs v"
  have t: "?t \<in> set (trail cs)" "lit_var ?t = v" using tpos_props[OF W(2) N(3)] by auto
  have r: "rsn cs ! lit_var ?t \<noteq> cref_undef" using N(4) t(2) by simp
  note R = W4_reason[OF W(2,5,6) t(1) r]
  show db: "rsn cs ! v \<in> db_refs cs" using R(1) t(2) by simp
  have m: "clits cs (rsn cs ! v) ! j \<in> set (tl (clits cs (rsn cs ! v)))"
    by (rule nth_in_tl[OF N(5) j])
  show "false_lit cs (clits cs (rsn cs ! v) ! j)"
    using R(5) m t(2) by (auto simp: false_lit_def dest: in_set_takeD)
  show "lit_var (clits cs (rsn cs ! v) ! j) < nv cs"
    using db_lits_valid[OF W(6) db] j by simp
qed

text \<open>Skip (line 69 test false): marked, or level 0.\<close>
theorem red_skip:
  assumes inn: "red_inner cs q sn0 tc0 v j sn st tc" and j: "j < length (clits cs (rsn cs ! v))"
    and c: "\<not> (sn ! lit_var (clits cs (rsn cs ! v) ! j) = 0 \<and> 0 < lvl cs ! lit_var (clits cs (rsn cs ! v) ! j))"
  shows "red_inner cs q sn0 tc0 v (Suc j) sn st tc"
proof -
  note N = red_innerD[OF inn]
  note L = red_lit[OF inn j]
  let ?w = "lit_var (clits cs (rsn cs ! v) ! j)"
  have len: "length sn = nv cs" using red_invD(3)[OF N(1)] .
  have "lv cs ?w = 0 \<or> ?w \<in> seen_set sn"
    using c L(2) len by (auto simp: lv_def seen_set_def)
  then show ?thesis using inn j unfolding red_inner_def by (auto simp: less_Suc_eq)
qed

text \<open>Push (lines 71-74): unmarked, level \<open>> 0\<close>, with a reason (and an
  abstract-level match, which plays no role in correctness).\<close>
theorem red_push:
  assumes inn: "red_inner cs q sn0 tc0 v j sn st tc" and j: "j < length (clits cs (rsn cs ! v))"
    and c: "sn ! lit_var (clits cs (rsn cs ! v) ! j) = 0" "0 < lvl cs ! lit_var (clits cs (rsn cs ! v) ! j)"
      "rsn cs ! lit_var (clits cs (rsn cs ! v) ! j) \<noteq> cref_undef"
  shows "red_inner cs q sn0 tc0 v (Suc j) (sn[lit_var (clits cs (rsn cs ! v) ! j) := 1])
           (st @ [clits cs (rsn cs ! v) ! j]) (tc @ [clits cs (rsn cs ! v) ! j])"
proof -
  note N = red_innerD[OF inn]
  note I = red_invD[OF N(1)]
  note L = red_lit[OF inn j]
  let ?l = "clits cs (rsn cs ! v) ! j"
  let ?w = "lit_var (clits cs (rsn cs ! v) ! j)" and ?sn = "sn[lit_var (clits cs (rsn cs ! v) ! j) := 1]"
  have wn: "?w \<notin> seen_set sn" using c(1) by (simp add: seen_set_def)
  have ss: "seen_set ?sn = insert ?w (seen_set sn)" using seen_set_upd1 L(2) I(3) by simp
  have w0: "?w \<notin> seen_set sn0" using wn I(4) by blast
  have new: "seen_set ?sn - seen_set sn0 = insert ?w (seen_set sn - seen_set sn0)" using ss w0 by blast
  have dr: "drop (length tc0) (tc @ [?l]) = drop (length tc0) tc @ [?l]" using I(7) by simp
  have tk: "take (length tc0) (tc @ [?l]) = tc0" using I(6,7) by simp
  have unch: "\<forall>u. u \<notin> seen_set ?sn - seen_set sn0 \<longrightarrow> ?sn ! u = sn0 ! u"
    using I(5) new by (auto simp: nth_list_update)
  have lvw: "0 < lv cs ?w" using c(2) by (simp add: lv_def)
  have cl: "\<forall>u\<in>((seen_set ?sn - seen_set sn0) \<union> {lit_var q}) - {v}.
              u \<notin> lit_var ` set (st @ [?l]) \<longrightarrow> closed cs (seen_set ?sn) u"
  proof (intro ballI impI)
    fix u assume u: "u \<in> ((seen_set ?sn - seen_set sn0) \<union> {lit_var q}) - {v}"
      "u \<notin> lit_var ` set (st @ [?l])"
    then have "u \<in> ((seen_set sn - seen_set sn0) \<union> {lit_var q}) - {v}" "u \<notin> lit_var ` set st"
      using new by auto
    then have "closed cs (seen_set sn) u" using I(12) by blast
    then show "closed cs (seen_set ?sn) u" using ss by (auto intro: closed_mono)
  qed
  have "red_inv cs q sn0 tc0 {v} ?sn (st @ [?l]) (tc @ [?l])"
    unfolding red_inv_def using I ss new dr tk unch L(1,2) lvw c(3) cl false_var_assigned[OF L(1)]
    by auto
  moreover have "\<forall>k\<in>{1..<Suc j}. lv cs (lit_var (clits cs (rsn cs ! v) ! k)) = 0 \<or>
                  lit_var (clits cs (rsn cs ! v) ! k) \<in> seen_set ?sn"
  proof
    fix k assume k: "k \<in> {1..<Suc j}"
    show "lv cs (lit_var (clits cs (rsn cs ! v) ! k)) = 0 \<or> lit_var (clits cs (rsn cs ! v) ! k) \<in> seen_set ?sn"
    proof (cases "k = j")
      case True then show ?thesis using ss by simp
    next
      case False
      then have "k \<in> {1..<j}" using k by auto
      then have "lv cs (lit_var (clits cs (rsn cs ! v) ! k)) = 0 \<or>
                 lit_var (clits cs (rsn cs ! v) ! k) \<in> seen_set sn" using N(7) by blast
      then show ?thesis using ss by blast
    qed
  qed
  ultimately show ?thesis using N new j unfolding red_inner_def by auto
qed

text \<open>End of the inner loop: the popped variable is closed.\<close>
theorem red_done:
  assumes inn: "red_inner cs q sn0 tc0 v (length (clits cs (rsn cs ! v))) sn st tc"
  shows "red_inv cs q sn0 tc0 {} sn st tc"
proof -
  note N = red_innerD[OF inn]
  note I = red_invD[OF N(1)]
  have "closed cs (seen_set sn) v"
  proof -
    have "lv cs (lit_var l) = 0 \<or> lit_var l \<in> seen_set sn" if l: "l \<in> set (tl (clits cs (rsn cs ! v)))" for l
    proof -
      obtain k where "k < length (tl (clits cs (rsn cs ! v)))" "tl (clits cs (rsn cs ! v)) ! k = l"
        using l by (auto simp: in_set_conv_nth)
      then have "Suc k \<in> {1..<length (clits cs (rsn cs ! v))}" "clits cs (rsn cs ! v) ! Suc k = l"
        by (auto simp: nth_tl)
      then show ?thesis using N(7) by metis
    qed
    then show ?thesis using N(4) by (simp add: closed_def)
  qed
  then show ?thesis using N(1) unfolding red_inv_def by blast
qed

text \<open>Failure (lines 75-82): resetting the marks of the new \<open>toclear\<close>
  entries restores the entry seen vector, and truncation restores
  \<open>toclear\<close>.\<close>
theorem red_restore:
  assumes inv: "red_inv cs q sn0 tc0 X sn st tc"
  shows "clear_marks (drop (length tc0) tc) sn = sn0" "take (length tc0) tc = tc0"
proof -
  note I = red_invD[OF inv]
  show "take (length tc0) tc = tc0" by (rule I(6))
  show "clear_marks (drop (length tc0) tc) sn = sn0"
  proof (rule nth_equalityI)
    show "length (clear_marks (drop (length tc0) tc) sn) = length sn0" using I(2,3) by simp
    fix v assume "v < length (clear_marks (drop (length tc0) tc) sn)"
    then have v: "v < length sn" "v < length sn0" using I(2,3) by simp_all
    show "clear_marks (drop (length tc0) tc) sn ! v = sn0 ! v"
    proof (cases "v \<in> seen_set sn - seen_set sn0")
      case True
      then have "v \<notin> seen_set sn0" by blast
      then have "sn0 ! v = 0" using v(2) by (simp add: seen_set_def)
      then show ?thesis using True nth_clear_marks[OF v(1)] I(8) by simp
    next
      case False
      then have "v \<notin> lit_var ` set (drop (length tc0) tc)" using I(8) by simp
      then have "clear_marks (drop (length tc0) tc) sn ! v = sn ! v" using nth_clear_marks[OF v(1)] by simp
      also have "sn ! v = sn0 ! v" using I(5) False by blast
      finally show ?thesis .
    qed
  qed
qed

text \<open>Success (stack empty, line 88).\<close>
theorem red_exit:
  assumes inv: "red_inv cs q sn0 tc0 {} sn [] tc"
  shows "seen_set sn0 \<subseteq> seen_set sn" "\<forall>v\<in>seen_set sn - seen_set sn0. closed cs (seen_set sn) v"
    "closed cs (seen_set sn) (lit_var q)" "take (length tc0) tc = tc0"
    "lit_var ` set (drop (length tc0) tc) = seen_set sn - seen_set sn0"
    "\<forall>l\<in>set (drop (length tc0) tc). lit_var l < nv cs"
    "seen_set sn - seen_set sn0 \<subseteq> lit_var ` set (trail cs)" "length sn = nv cs"
  using red_invD[OF inv] by auto

section \<open>3.4.6 \<open>ms_solver_analyze\<close>: clause minimisation (lines 129-170)\<close>

text \<open>Loop state \<open>(sn, tc, i, kept, ln)\<close>, \<open>ln\<close> the learned vector being
  compacted in place, \<open>Lc0\<close> its value at line 128. \<open>take kept ln\<close> is the
  clause kept so far. Covers \<open>ccmin_mode\<close> 1 (\<open>sn\<close> fixed) and 2 (\<open>sn\<close>,
  \<open>tc\<close> grow through \<open>lit_redundant\<close>); for other modes \<open>kept = |Lc0|\<close>.\<close>
definition min_inv :: "cst \<Rightarrow> lit list \<Rightarrow> int list \<Rightarrow> lit list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lit list \<Rightarrow> bool" where
  "min_inv cs Lc0 sn tc i kept ln \<longleftrightarrow>
     lc_ok cs Lc0 \<and> length sn = nv cs \<and>
     1 \<le> kept \<and> kept \<le> i \<and> i \<le> length Lc0 \<and> length ln = length Lc0 \<and>
     drop i ln = drop i Lc0 \<and> ln ! 0 = Lc0 ! 0 \<and>
     set (tl (take kept ln)) \<subseteq> set (tl (take i Lc0)) \<and> distinct (map lit_var (take kept ln)) \<and>
     (\<forall>l\<in>set (tl (take i Lc0)) - set (tl (take kept ln)). closed cs (seen_set sn) (lit_var l)) \<and>
     lit_var ` set (tl Lc0) \<subseteq> seen_set sn \<and> seen_set sn \<subseteq> lit_var ` set (trail cs) \<and>
     (\<forall>v\<in>seen_set sn - lit_var ` set Lc0. closed cs (seen_set sn) v) \<and>
     seen_set sn \<subseteq> lit_var ` set tc \<and> (\<forall>l\<in>set tc. lit_var l < nv cs)"

lemma min_invD:
  assumes "min_inv cs Lc0 sn tc i kept ln"
  shows "lc_ok cs Lc0" "length sn = nv cs" "1 \<le> kept" "kept \<le> i" "i \<le> length Lc0"
    "length ln = length Lc0" "drop i ln = drop i Lc0" "ln ! 0 = Lc0 ! 0"
    "set (tl (take kept ln)) \<subseteq> set (tl (take i Lc0))" "distinct (map lit_var (take kept ln))"
    "\<forall>l\<in>set (tl (take i Lc0)) - set (tl (take kept ln)). closed cs (seen_set sn) (lit_var l)"
    "lit_var ` set (tl Lc0) \<subseteq> seen_set sn" "seen_set sn \<subseteq> lit_var ` set (trail cs)"
    "\<forall>v\<in>seen_set sn - lit_var ` set Lc0. closed cs (seen_set sn) v"
    "seen_set sn \<subseteq> lit_var ` set tc" "\<forall>l\<in>set tc. lit_var l < nv cs"
  using assms unfolding min_inv_def by blast+

lemma lc_okD:
  assumes "lc_ok cs Lc"
  shows "wf_except_W7 cs" "0 < dl cs" "Lc \<noteq> []" "G cs \<Turnstile>c Lc"
    "lit_neg (hd Lc) \<in> set (trail cs)" "lv cs (lit_var (hd Lc)) = dl cs"
    "\<forall>l\<in>set (tl Lc). false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> lv cs (lit_var l) < dl cs"
    "distinct (map lit_var Lc)"
  using assms unfolding lc_ok_def by blast+

lemma lc_ok_false: "lc_ok cs Lc \<Longrightarrow> l \<in> set Lc \<Longrightarrow> false_lit cs l"
  using lc_okD[of cs Lc] by (cases Lc) (auto simp: false_lit_def)

text \<open>Entry (line 128-130: \<open>toclear := learned\<close>, \<open>kept = 1\<close>, \<open>i = 1\<close>).\<close>
theorem min_init:
  assumes "ana_exit cs sn Lc0"
  shows "min_inv cs Lc0 sn Lc0 1 1 Lc0"
proof -
  have lc: "lc_ok cs Lc0" and len: "length sn = nv cs" and ss: "seen_set sn = lit_var ` set (tl Lc0)"
    using assms by (simp_all add: ana_exit_def)
  note C = lc_okD[OF lc]
  note W = wf7D[OF C(1)]
  have ne: "Lc0 = hd Lc0 # tl Lc0" using C(3) by simp
  have fa: "\<forall>l\<in>set Lc0. false_lit cs l" using lc_ok_false[OF lc] by blast
  have "seen_set sn \<subseteq> lit_var ` set (trail cs)"
  proof
    fix v assume "v \<in> seen_set sn"
    then obtain l where l: "l \<in> set (tl Lc0)" "v = lit_var l" using ss by auto
    then have "false_lit cs l" using C(7) by blast
    then show "v \<in> lit_var ` set (trail cs)" using false_var_assigned l(2) by blast
  qed
  moreover have "\<forall>l\<in>set Lc0. lit_var l < nv cs"
    using fa false_var_assigned trail_var_lt[OF W(2)] by (metis lit_var_neg false_lit_def)
  moreover have "seen_set sn \<subseteq> lit_var ` set Lc0" using ss ne by (metis set_subset_Cons image_mono)
  moreover have e: "lit_var ` set (tl Lc0) - lit_var ` set Lc0 = {}" using ne by (metis Diff_eq_empty_iff
    image_mono set_subset_Cons)
  moreover have "\<forall>x\<in>lit_var ` set (tl Lc0) - lit_var ` set Lc0. closed cs (lit_var ` set (tl Lc0)) x"
    by (simp only: e ball_empty)
  moreover have "Suc 0 \<le> length Lc0" using C(3) by (cases Lc0) auto
  ultimately show ?thesis using lc len ss C(3)
    by (simp add: min_inv_def take_Suc hd_conv_nth[symmetric] distinct_map)
qed

text \<open>Keep \<open>Lc0 ! i\<close> (\<open>learned[kept++] = learned[i]\<close>).\<close>
theorem min_keep:
  assumes inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
  shows "min_inv cs Lc0 sn tc (Suc i) (Suc kept) (ln[kept := ln ! i])"
proof -
  note M = min_invD[OF inv]
  note C = lc_okD[OF M(1)]
  have lni: "ln ! i = Lc0 ! i" using hd_drop_conv_nth[of i ln] hd_drop_conv_nth[of i Lc0] M(7) i M(6) by simp
  let ?ln = "ln[kept := ln ! i]"
  have kl: "kept < length ln" using M(4) i M(6) by simp
  have tk: "take (Suc kept) ?ln = take kept ln @ [Lc0 ! i]"
    using kl lni by (simp add: take_Suc_conv_app_nth)
  have tki: "take (Suc i) Lc0 = take i Lc0 @ [Lc0 ! i]" using i by (simp add: take_Suc_conv_app_nth)
  have i1: "1 \<le> i" using M(3,4) by simp
  have "take kept ln \<noteq> []" using M(3) kl by auto
  then have tlk: "tl (take (Suc kept) ?ln) = tl (take kept ln) @ [Lc0 ! i]"
    using tk by simp
  have "take i Lc0 \<noteq> []" using i1 i by auto
  then have tli: "tl (take (Suc i) Lc0) = tl (take i Lc0) @ [Lc0 ! i]"
    using tki by simp
  have dr: "drop (Suc i) ?ln = drop (Suc i) Lc0"
    using M(7) M(4) by (metis drop_Suc drop_update_cancel le_imp_less_Suc tl_drop)
  have h0: "?ln ! 0 = Lc0 ! 0" using M(8) M(3) by (simp add: nth_list_update)
  have vi: "lit_var (Lc0 ! i) \<notin> lit_var ` set (take kept ln)"
  proof
    assume "lit_var (Lc0 ! i) \<in> lit_var ` set (take kept ln)"
    moreover have "set (take kept ln) \<subseteq> set (take i Lc0)"
    proof -
      have "take kept ln = ln ! 0 # tl (take kept ln)" using M(3) kl
        by (cases ln; cases kept) auto
      moreover have "Lc0 ! 0 \<in> set (take i Lc0)"
      proof -
        have "0 < length (take i Lc0)" using i1 i by simp
        then have "take i Lc0 ! 0 \<in> set (take i Lc0)" by (rule nth_mem)
        then show ?thesis using i1 by simp
      qed
      moreover have "set (tl (take i Lc0)) \<subseteq> set (take i Lc0)" by (auto dest: in_set_tl)
      ultimately show ?thesis using M(8,9) by (metis insert_subset list.simps(15) subset_trans)
    qed
    ultimately have "lit_var (Lc0 ! i) \<in> lit_var ` set (take i Lc0)" by blast
    moreover have "distinct (map lit_var (take (Suc i) Lc0))" using C(8) by (metis distinct_take take_map)
    ultimately show False using tki by simp
  qed
  have dk: "distinct (map lit_var (take (Suc kept) ?ln))" using tk M(10) vi by simp
  have sub: "set (tl (take (Suc kept) ?ln)) \<subseteq> set (tl (take (Suc i) Lc0))" using tlk tli M(9) by auto
  have dropped: "\<forall>l\<in>set (tl (take (Suc i) Lc0)) - set (tl (take (Suc kept) ?ln)).
                   closed cs (seen_set sn) (lit_var l)"
    using M(11) tlk tli by auto
  show ?thesis using M dk sub dropped dr h0 i unfolding min_inv_def by simp
qed

text \<open>Drop \<open>Lc0 ! i\<close>, whose variable is closed (redundant).\<close>
theorem min_drop:
  assumes inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and cl: "closed cs (seen_set sn) (lit_var (Lc0 ! i))"
  shows "min_inv cs Lc0 sn tc (Suc i) kept ln"
proof -
  note M = min_invD[OF inv]
  have i1: "1 \<le> i" using M(3,4) by simp
  have tki: "take (Suc i) Lc0 = take i Lc0 @ [Lc0 ! i]" using i by (simp add: take_Suc_conv_app_nth)
  have "take i Lc0 \<noteq> []" using i1 i by auto
  then have tli: "tl (take (Suc i) Lc0) = tl (take i Lc0) @ [Lc0 ! i]"
    using tki by simp
  have dr: "drop (Suc i) ln = drop (Suc i) Lc0" using M(7) by (metis drop_Suc tl_drop)
  show ?thesis using M tli dr cl i unfolding min_inv_def by auto
qed

text \<open>The seen set grows by closed variables (a successful
  \<open>lit_redundant\<close> call).\<close>
theorem min_grow:
  assumes inv: "min_inv cs Lc0 sn tc i kept ln"
    and red: "red_inv cs q sn tc {} sn' [] tc'"
  shows "min_inv cs Lc0 sn' tc' i kept ln"
proof -
  note M = min_invD[OF inv]
  note R = red_exit[OF red]
  have sub: "seen_set sn \<subseteq> seen_set sn'" by (rule R(1))
  have cl: "\<forall>v\<in>seen_set sn' - lit_var ` set Lc0. closed cs (seen_set sn') v"
  proof
    fix v assume v: "v \<in> seen_set sn' - lit_var ` set Lc0"
    show "closed cs (seen_set sn') v"
    proof (cases "v \<in> seen_set sn")
      case True
      then have "closed cs (seen_set sn) v" using M(14) v by blast
      then show ?thesis using closed_mono[OF _ sub] by blast
    next
      case False then show ?thesis using R(2) v by blast
    qed
  qed
  have tcs: "seen_set sn' \<subseteq> lit_var ` set tc'"
  proof -
    have "set tc \<subseteq> set tc'" using R(4) by (metis set_take_subset)
    moreover have "set (drop (length tc) tc') \<subseteq> set tc'" by (rule set_drop_subset)
    ultimately show ?thesis using M(15) R(5) by blast
  qed
  have tcv: "\<forall>l\<in>set tc'. lit_var l < nv cs"
  proof
    fix l assume "l \<in> set tc'"
    then have "l \<in> set (take (length tc) tc') \<or> l \<in> set (drop (length tc) tc')"
      by (metis append_take_drop_id Un_iff set_append)
    then show "lit_var l < nv cs" using M(16) R(4,6) by auto
  qed
  have tr: "seen_set sn' \<subseteq> lit_var ` set (trail cs)" using M(13) R(7) by blast
  have d': "\<forall>l\<in>set (tl (take i Lc0)) - set (tl (take kept ln)). closed cs (seen_set sn') (lit_var l)"
  proof
    fix l assume "l \<in> set (tl (take i Lc0)) - set (tl (take kept ln))"
    then have "closed cs (seen_set sn) (lit_var l)" using M(11) by blast
    then show "closed cs (seen_set sn') (lit_var l)" using closed_mono[OF _ sub] by blast
  qed
  have v': "lit_var ` set (tl Lc0) \<subseteq> seen_set sn'" using M(12) sub by blast
  show ?thesis unfolding min_inv_def
    by (intro conjI M(1) R(8) M(3) M(4) M(5) M(6) M(7) M(8) M(9) M(10) d' v' tr cl tcs tcv)
qed

text \<open>\<open>ccmin_mode = 2\<close>, one iteration with a successful \<open>lit_redundant\<close>.\<close>
theorem min_redundant:
  assumes inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and red: "red_inv cs (Lc0 ! i) sn tc {} sn' [] tc'"
  shows "min_inv cs Lc0 sn' tc' (Suc i) kept ln"
  using min_drop[OF min_grow[OF inv red] i] red_exit(3)[OF red] by blast

text \<open>Preconditions of \<open>lit_redundant\<close> at the call of line 145.\<close>
lemma min_red_pre:
  assumes inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and r: "rsn cs ! lit_var (Lc0 ! i) \<noteq> cref_undef"
  shows "red_inv cs (Lc0 ! i) sn tc {} sn [Lc0 ! i] tc"
proof -
  note M = min_invD[OF inv]
  note C = lc_okD[OF M(1)]
  have i1: "1 \<le> i" using M(3,4) by simp
  have "Lc0 ! i \<in> set (tl Lc0)" by (rule nth_in_tl[OF i1 i])
  then have f: "false_lit cs (Lc0 ! i) \<and> 0 < lv cs (lit_var (Lc0 ! i))" using C(7) by blast
  show ?thesis by (rule red_init[OF C(1) M(2) conjunct1[OF f] conjunct2[OF f] r])
qed

text \<open>\<open>ccmin_mode = 1\<close> (lines 155-166): if every reason literal \<open>c[k]\<close>,
  \<open>k \<ge> 1\<close>, is marked or at level 0, the variable is closed w.r.t. the
  seen set.\<close>
theorem min1_closed:
  assumes inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and r: "rsn cs ! lit_var (Lc0 ! i) \<noteq> cref_undef"
    and all: "\<forall>k\<in>{1..<length (clits cs (rsn cs ! lit_var (Lc0 ! i)))}.
                \<not> (sn ! lit_var (clits cs (rsn cs ! lit_var (Lc0 ! i)) ! k) = 0 \<and>
                   0 < lvl cs ! lit_var (clits cs (rsn cs ! lit_var (Lc0 ! i)) ! k))"
  shows "closed cs (seen_set sn) (lit_var (Lc0 ! i))"
proof -
  note M = min_invD[OF inv]
  note C = lc_okD[OF M(1)]
  note W = wf7D[OF C(1)]
  let ?c = "clits cs (rsn cs ! lit_var (Lc0 ! i))"
  have i1: "1 \<le> i" using M(3,4) by simp
  have f: "false_lit cs (Lc0 ! i)" using nth_in_tl[OF i1 i] C(7) by blast
  have db: "rsn cs ! lit_var (Lc0 ! i) \<in> db_refs cs" using reason_of_false(1)[OF W(2,5,6) f r] .
  have "lv cs (lit_var l) = 0 \<or> lit_var l \<in> seen_set sn" if l: "l \<in> set (tl ?c)" for l
  proof -
    obtain k where "k < length (tl ?c)" "tl ?c ! k = l" using l by (auto simp: in_set_conv_nth)
    then have k: "Suc k \<in> {1..<length ?c}" "?c ! Suc k = l" by (auto simp: nth_tl)
    have "lit_var l < nv cs" using db_lits_valid[OF W(6) db] l by (auto dest: in_set_tl)
    then show ?thesis using all k M(2) by (auto simp: lv_def seen_set_def)
  qed
  then show ?thesis using r by (simp add: closed_def)
qed

text \<open>Exit (\<open>i = |Lc0|\<close>, line 172 \<open>learned.size = kept\<close>): L-MIN gives the
  entailment of the minimised clause, and the level facts carry over.\<close>
theorem min_exit:
  assumes inv: "min_inv cs Lc0 sn tc (length Lc0) kept ln"
  shows "lc_ok cs (take kept ln)" "hd (take kept ln) = hd Lc0"
    "set (take kept ln) \<subseteq> set Lc0" "seen_set sn \<subseteq> lit_var ` set tc" "length sn = nv cs"
    "\<forall>l\<in>set tc. lit_var l < nv cs"
proof -
  note M = min_invD[OF inv]
  note C = lc_okD[OF M(1)]
  note W = wf7D[OF C(1)]
  let ?K = "take kept ln"
  have kl: "kept \<le> length ln" using M(4,5,6) by simp
  have Kc: "?K = Lc0 ! 0 # tl ?K" using M(3) kl M(8) by (cases ln; cases kept) auto
  have L0: "Lc0 = Lc0 ! 0 # tl Lc0" using C(3) by (cases Lc0) auto
  show hd: "hd ?K = hd Lc0" using Kc L0 by (metis list.sel(1))
  have tlK: "set (tl ?K) \<subseteq> set (tl Lc0)" using M(9) by simp
  show sK: "set ?K \<subseteq> set Lc0" using Kc L0 tlK by (metis insert_mono list.simps(15))
  have fa: "\<forall>l\<in>set Lc0. false_lit cs l" using lc_ok_false[OF M(1)] by blast
  have cl1: "\<forall>l\<in>set Lc0 - set ?K. closed cs (seen_set sn) (lit_var l)"
  proof
    fix l assume l: "l \<in> set Lc0 - set ?K"
    then have "l \<noteq> Lc0 ! 0" using Kc by (metis DiffD2 list.set_intros(1))
    then have "l \<in> set (tl Lc0) - set (tl ?K)" using l L0 Kc by (metis DiffD1 DiffD2 DiffI set_ConsD list.set_intros(2))
    then show "closed cs (seen_set sn) (lit_var l)" using M(11) by simp
  qed
  have cl2: "\<forall>v\<in>seen_set sn - lit_var ` set ?K. closed cs (seen_set sn) v"
  proof
    fix v assume v: "v \<in> seen_set sn - lit_var ` set ?K"
    show "closed cs (seen_set sn) v"
    proof (cases "v \<in> lit_var ` set Lc0")
      case True
      then obtain l where "l \<in> set Lc0" "v = lit_var l" by blast
      then show ?thesis using cl1 v by blast
    next
      case False then show ?thesis using M(14) v by blast
    qed
  qed
  have ent: "G cs \<Turnstile>c ?K" by (rule L_MIN[OF W(2,3,5,6) fa sK M(13) cl1 cl2 C(4)])
  have tlf: "\<forall>l\<in>set (tl ?K). false_lit cs l \<and> 0 < lv cs (lit_var l) \<and> lv cs (lit_var l) < dl cs"
    using C(7) tlK by blast
  show "lc_ok cs ?K" unfolding lc_ok_def
    using C(1,2,5,6) ent hd tlf M(10) Kc by (metis list.distinct(1))
  show "seen_set sn \<subseteq> lit_var ` set tc" "length sn = nv cs" "\<forall>l\<in>set tc. lit_var l < nv cs"
    using M by auto
qed

section \<open>3.4.6 \<open>ms_solver_analyze\<close>: backjump level (lines 174-190) and clearing\<close>

text \<open>Exit facts of \<open>analyze\<close> as needed by the conflict step of the search
  loop: the learned clause \<open>K\<close> and the backjump level \<open>bj\<close>.\<close>
definition learn_ok :: "cst \<Rightarrow> lit list \<Rightarrow> nat \<Rightarrow> bool" where
  "learn_ok cs K bj \<longleftrightarrow>
     lc_ok cs K \<and> bj = (if length K = 1 then 0 else lv cs (lit_var (K ! 1))) \<and>
     (\<forall>l\<in>set (tl K). lv cs (lit_var l) \<le> bj) \<and> bj < dl cs"

text \<open>Loop of lines 178-185 (\<open>max_i\<close> = \<open>mi\<close>).\<close>
definition bj_inv :: "cst \<Rightarrow> lit list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "bj_inv cs K i mi \<longleftrightarrow>
     1 \<le> mi \<and> mi < i \<and> i \<le> length K \<and>
     (\<forall>k\<in>{1..<i}. lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! mi)))"

theorem bj_unit: "lc_ok cs K \<Longrightarrow> length K = 1 \<Longrightarrow> learn_ok cs K 0"
  by (cases K) (auto simp: learn_ok_def lc_ok_def)

theorem bj_init: "2 \<le> length K \<Longrightarrow> bj_inv cs K 2 1"
proof -
  have "{1..<2::nat} = {1}" by auto
  then show "2 \<le> length K \<Longrightarrow> bj_inv cs K 2 1" by (simp add: bj_inv_def)
qed

text \<open>\<open>levels\<close> of the literals of \<open>K\<close> are their (nonnegative) levels.\<close>
lemma lc_ok_lvl:
  assumes "lc_ok cs K" "l \<in> set K"
  shows "lvl cs ! lit_var l = int (lv cs (lit_var l))"
proof -
  note W = wf7D[OF lc_okD(1)[OF assms(1)]]
  show ?thesis using lvl_lv[OF W(2,3) false_var_assigned[OF lc_ok_false[OF assms]]] .
qed

theorem bj_step:
  assumes lc: "lc_ok cs K" and inv: "bj_inv cs K i mi" and i: "i < length K"
  shows "bj_inv cs K (Suc i) (if lvl cs ! lit_var (K ! mi) < lvl cs ! lit_var (K ! i) then i else mi)"
proof -
  have mi: "mi < length K" using inv i by (simp add: bj_inv_def)
  have e: "lvl cs ! lit_var (K ! mi) < lvl cs ! lit_var (K ! i) \<longleftrightarrow>
           lv cs (lit_var (K ! mi)) < lv cs (lit_var (K ! i))"
    using lc_ok_lvl[OF lc, of "K ! mi"] lc_ok_lvl[OF lc, of "K ! i"] mi i by simp
  have I: "1 \<le> mi" "mi < i" "i \<le> length K" "\<forall>k\<in>{1..<i}. lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! mi))"
    using inv unfolding bj_inv_def by blast+
  show ?thesis
  proof (cases "lv cs (lit_var (K ! mi)) < lv cs (lit_var (K ! i))")
    case True
    have "\<forall>k\<in>{1..<Suc i}. lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! i))"
    proof
      fix k assume k: "k \<in> {1..<Suc i}"
      show "lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! i))"
      proof (cases "k = i")
        case False
        then have "k \<in> {1..<i}" using k by auto
        then show ?thesis using I(4) True by fastforce
      qed simp
    qed
    then show ?thesis using True e I i by (simp add: bj_inv_def)
  next
    case False
    have "\<forall>k\<in>{1..<Suc i}. lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! mi))"
    proof
      fix k assume k: "k \<in> {1..<Suc i}"
      show "lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! mi))"
      proof (cases "k = i")
        case False
        then have "k \<in> {1..<i}" using k by auto
        then show ?thesis using I(4) by blast
      qed (use False in simp)
    qed
    then show ?thesis using False e I i by (simp add: bj_inv_def)
  qed
qed

lemma set_tl_distinct: "distinct xs \<Longrightarrow> set (tl xs) = set xs - {hd xs}"
  by (cases xs) auto

text \<open>Exit and swap (lines 186-189): \<open>bj = levels[var (K ! max_i)]\<close>.\<close>
theorem bj_exit:
  assumes lc: "lc_ok cs K" and inv: "bj_inv cs K (length K) mi"
  shows "learn_ok cs (K[mi := K ! 1, 1 := K ! mi]) (lv cs (lit_var (K ! mi)))"
    "lvl cs ! lit_var (K ! mi) = int (lv cs (lit_var (K ! mi)))"
proof -
  note C = lc_okD[OF lc]
  let ?K = "K[mi := K ! 1, 1 := K ! mi]"
  have mi: "1 \<le> mi" "mi < length K" and le: "\<forall>k\<in>{1..<length K}. lv cs (lit_var (K ! k)) \<le> lv cs (lit_var (K ! mi))"
    using inv by (auto simp: bj_inv_def)
  have l2: "2 \<le> length K" using mi by simp
  have sK: "set ?K = set K" using mi l2 by simp
  have mK: "map lit_var ?K = (map lit_var K)[mi := map lit_var K ! 1, 1 := map lit_var K ! mi]"
    using mi l2 by (simp add: map_update)
  have dK: "distinct (map lit_var ?K)" unfolding mK by (subst distinct_swap) (use C(8) mi l2 in simp_all)
  have dist: "distinct K" "distinct ?K" using C(8) dK by (simp_all add: distinct_map)
  have h0: "?K ! 0 = K ! 0" using mi by simp
  have ne: "K \<noteq> []" "?K \<noteq> []" using l2 by auto
  have hd: "hd ?K = hd K" using h0 hd_conv_nth[OF ne(1)] hd_conv_nth[OF ne(2)] by simp
  have tl: "set (tl ?K) = set (tl K)"
    using set_tl_distinct[OF dist(1)] set_tl_distinct[OF dist(2)] sK hd by simp
  have k1: "?K ! 1 = K ! mi" using l2 by simp
  have ent: "G cs \<Turnstile>c ?K" using entails_weaken[OF C(4)] sK by simp
  have "lc_ok cs ?K" unfolding lc_ok_def using C hd tl ent dK l2 by auto
  moreover have "\<forall>l\<in>set (tl ?K). lv cs (lit_var l) \<le> lv cs (lit_var (K ! mi))"
  proof
    fix l assume "l \<in> set (tl ?K)"
    then have "l \<in> set (tl K)" using tl by simp
    then obtain k where "k < length (tl K)" "tl K ! k = l" by (auto simp: in_set_conv_nth)
    then have "Suc k \<in> {1..<length K}" "K ! Suc k = l" by (auto simp: nth_tl)
    then show "lv cs (lit_var l) \<le> lv cs (lit_var (K ! mi))" using le by metis
  qed
  moreover have "lv cs (lit_var (K ! mi)) < dl cs" using C(7) nth_in_tl[OF mi] by blast
  ultimately show "learn_ok cs ?K (lv cs (lit_var (K ! mi)))"
    using k1 l2 by (simp add: learn_ok_def)
  show "lvl cs ! lit_var (K ! mi) = int (lv cs (lit_var (K ! mi)))"
    using lc_ok_lvl[OF lc] mi by simp
qed

text \<open>Clear loop (lines 192-197) after minimisation: all marks are reset,
  restoring W9.\<close>
theorem analyze_clear:
  assumes "min_inv cs Lc0 sn tc (length Lc0) kept ln"
  shows "clear_marks tc sn = replicate (nv cs) 0" "\<forall>l\<in>set tc. lit_var l < nv cs"
  using clear_marks_all min_exit(4,5,6)[OF assms] by auto

section \<open>The conflict step of the search loop (INVARIANTS 3.6.2)\<close>

text \<open>\<open>ASM\<close> is preserved by backtracking using only W2 (\<open>cancel_ASM\<close> of
  Assign_Steps assumes all of \<open>solver_wf\<close>, which conflict mode lacks).\<close>
theorem cancel_ASM_W2:
  assumes W2: "W2 cs" and asm: "ASM cs"
  shows "ASM (cancel cs lev H IX)"
proof (cases "lev < dl cs")
  case True
  let ?b = "nat (tlim cs ! lev)" and ?M = "trail cs" and ?c = "cancel cs lev H IX"
  have bM: "?b \<le> length ?M" using W2_tlim_le[OF W2 True] .
  have f: "trail ?c = take ?b ?M" "rsn ?c = rsn cs" "lvl ?c = lvl cs" "asm ?c = asm cs"
    "dl ?c = lev"
    using True by (simp_all add: cancel_def dl_def)
  have lvc: "lv ?c = lv cs" using f by (simp add: lv_def fun_eq_iff)
  show ?thesis
    unfolding ASM_def
  proof (rule conjI; intro allI impI)
    fix i assume "i < length (trail ?c)"
      "rsn ?c ! lit_var (trail ?c ! i) = cref_undef \<and> 0 < lv ?c (lit_var (trail ?c ! i)) \<and>
       lv ?c (lit_var (trail ?c ! i)) \<le> length (asm ?c)"
    then show "trail ?c ! i = asm ?c ! (lv ?c (lit_var (trail ?c ! i)) - 1)"
      using asm f lvc bM by (simp add: ASM_def)
  next
    fix k assume k: "k < min (dl ?c) (length (asm ?c))"
    then have a: "asm cs ! k \<in> set ?M" "lv cs (lit_var (asm cs ! k)) \<le> k + 1"
      using asm f True by (simp_all add: ASM_def)
    from a(1) obtain i where i: "i < length ?M" "?M ! i = asm cs ! k" by (auto simp: in_set_conv_nth)
    have "level_at cs i \<le> lev" using lv_trail[OF W2 i(1)] i(2) a(2) k f by simp
    then have "i < ?b" using below_boundary_iff[OF W2 True] by simp
    then have "asm cs ! k \<in> set (take ?b ?M)"
      using i bM by (metis in_set_conv_nth length_take min_absorb2 nth_take)
    then show "asm ?c ! k \<in> set (trail ?c) \<and> lv ?c (lit_var (asm ?c ! k)) \<le> k + 1"
      using a f lvc by simp
  qed
qed (use asm in \<open>simp add: cancel_noop\<close>)

text \<open>Facts about the learned clause after \<open>cancel_until(bj)\<close>.\<close>
theorem learn_cancel:
  assumes lo: "learn_ok cs K bj"
  shows "dl (cancel cs bj H IX) = bj" "G (cancel cs bj H IX) = G cs"
    "lv (cancel cs bj H IX) = lv cs" "enq_pre (cancel cs bj H IX) (hd K)"
    "\<forall>l\<in>set (tl K). lit_neg l \<in> set (trail (cancel cs bj H IX)) \<and>
                    lv (cancel cs bj H IX) (lit_var l) \<le> dl (cancel cs bj H IX)"
    "2 \<le> length K \<Longrightarrow> lv (cancel cs bj H IX) (lit_var (K ! 1)) = dl (cancel cs bj H IX)"
proof -
  have C0: "lc_ok cs K" and bjd: "bj < dl cs" and bjv: "bj = (if length K = 1 then 0 else lv cs (lit_var (K ! 1)))"
    and tle: "\<forall>l\<in>set (tl K). lv cs (lit_var l) \<le> bj" using lo unfolding learn_ok_def by blast+
  note C = lc_okD[OF C0]
  note W = wf7D[OF C(1)]
  let ?c = "cancel cs bj H IX" and ?b = "nat (tlim cs ! bj)"
  have bM: "?b \<le> length (trail cs)" using W2_tlim_le[OF W(3) bjd] .
  have f: "trail ?c = take ?b (trail cs)" "tlim ?c = take bj (tlim cs)" "lvl ?c = lvl cs"
    "ass ?c = cancel_ass cs ?b" "nv ?c = nv cs"
    using bjd by (simp_all add: cancel_def dl_def)
  show d: "dl ?c = bj" using f(2) bjd by (simp add: dl_def)
  show lv: "lv ?c = lv cs" using f(3) by (simp add: lv_def fun_eq_iff)
  show "G ?c = G cs" using cancel_alpha[OF W(3) bjd] by (simp add: G_def base_def db_def)
  have below: "tpos cs v < ?b \<longleftrightarrow> lv cs v \<le> bj" if "v \<in> lit_var ` set (trail cs)" for v
    using below_boundary_iff[OF W(3) bjd, of "tpos cs v"] lv_trail[OF W(3) tpos_props(1)[OF W(2) that]]
      tpos_props(2)[OF W(2) that] by simp
  let ?p = "lit_neg (hd K)"
  have pM: "?p \<in> set (trail cs)" by (rule C(5))
  have pa: "lit_var (hd K) \<in> lit_var ` set (trail cs)" using pM by (metis image_eqI lit_var_neg)
  have pos: "?b \<le> tpos cs (lit_var (hd K))" using below[OF pa] C(6) bjd by simp
  have vl: "lit_var (hd K) < nv cs" using trail_var_lt[OF W(2) pM] by simp
  have "cancel_ass cs ?b ! lit_var (hd K) = 2"
  proof -
    have "lit_var (hd K) < length (ass cs)" using vl W(1) by (simp add: W0_def)
    moreover have "lit_var (hd K) \<in> (\<lambda>i. lit_var (trail cs ! i)) ` {?b..<length (trail cs)}"
      using pos tpos_props[OF W(2) pa] by (metis atLeastLessThan_iff image_eqI)
    ultimately show ?thesis by (simp add: nth_cancel_ass)
  qed
  moreover have "lit_ok (hd K)" using W1_lit_ok[OF W(2) pM] by simp
  ultimately show "enq_pre ?c (hd K)"
    using vl f by (simp add: enq_pre_def assigned_def valid_lit_def lit_ok_def)
  show "\<forall>l\<in>set (tl K). lit_neg l \<in> set (trail ?c) \<and> lv ?c (lit_var l) \<le> dl ?c"
  proof
    fix l assume l: "l \<in> set (tl K)"
    then have fl: "lit_neg l \<in> set (trail cs)" using C(7) by (simp add: false_lit_def)
    have la: "lit_var l \<in> lit_var ` set (trail cs)" using fl by (metis image_eqI lit_var_neg)
    have "tpos cs (lit_var l) < ?b" using below[OF la] tle l by simp
    then have "lit_neg l \<in> set (take ?b (trail cs))"
      using tpos_lit[OF W(2) fl] by (metis in_set_conv_nth length_take lit_var_neg min_less_iff_conj nth_take)
    then show "lit_neg l \<in> set (trail ?c) \<and> lv ?c (lit_var l) \<le> dl ?c" using f(1) lv d tle l by simp
  qed
  show "lv ?c (lit_var (K ! 1)) = dl ?c" if "2 \<le> length K"
    using that bjv lv d by simp
qed

text \<open>A clause entailed by \<open>G\<close> whose other literals are root-false gives
  the unit (the \<open>bj = 0\<close> root enqueue).\<close>
lemma learn_unit_entailed:
  assumes "G cs \<Turnstile>c K" "K \<noteq> []" "\<forall>l\<in>set (tl K). lit_neg l \<in> set (take (rootlen cs) (trail cs))"
  shows "G cs \<Turnstile>c [hd K]"
  unfolding entails_def
proof (intro allI impI)
  fix \<sigma> assume m: "models \<sigma> (G cs)"
  then obtain l where l: "l \<in> set K" "lit_true \<sigma> l" using assms(1) by (auto simp: entails_def clause_true_def)
  have "l = hd K"
  proof (rule ccontr)
    assume "l \<noteq> hd K"
    then have "l \<in> set (tl K)" using l(1) assms(2) by (cases K) auto
    then show False using G_models_root[OF m] assms(3) l(2) by fastforce
  qed
  then show "clause_true \<sigma> [hd K]" using l(2) by simp
qed

lemma learn_ok_root_false:
  assumes "learn_ok cs K 0"
  shows "\<forall>l\<in>set (tl K). lit_neg l \<in> set (take (rootlen cs) (trail cs))"
proof
  fix l assume l: "l \<in> set (tl K)"
  have C0: "lc_ok cs K" and t: "\<forall>l\<in>set (tl K). lv cs (lit_var l) \<le> 0"
    using assms unfolding learn_ok_def by blast+
  note W = wf7D[OF lc_okD(1)[OF C0]]
  have "lit_neg l \<in> set (trail cs)" using lc_okD(7)[OF C0] l by (simp add: false_lit_def)
  moreover have "lv cs (lit_var (lit_neg l)) = 0" using t l by simp
  ultimately show "lit_neg l \<in> set (take (rootlen cs) (trail cs))" by (rule lv0_root_lit[OF W(2,3)])
qed

text \<open>Unit learned clause (\<open>|K| = 1\<close>, so \<open>bj = 0\<close>): the whole conflict
  step up to the decays is \<open>cancel\<close> then an UNDEF-reason enqueue at level
  0; it restores \<open>solver_wf\<close>, \<open>AINV\<close> and \<open>ASM\<close>.\<close>
theorem learn_unit_step:
  assumes lo: "learn_ok cs K bj" and one: "length K = 1"
    and cm: "tlast cs \<le> qc" "wl_inv qc cs" and hp: "cancel_heap cs bj H IX"
    and ai: "AINV F0 cs" and asm: "ASM cs"
  shows "solver_wf (enq (cancel cs bj H IX) (hd K) cref_undef)"
    "AINV F0 (enq (cancel cs bj H IX) (hd K) cref_undef)"
    "ASM (enq (cancel cs bj H IX) (hd K) cref_undef)"
    "dl (enq (cancel cs bj H IX) (hd K) cref_undef) = 0"
proof -
  have C0: "lc_ok cs K" and bjd: "bj < dl cs" and b0: "bj = 0" using lo one by (simp_all add: learn_ok_def)
  note C = lc_okD[OF C0]
  note W = wf7D[OF C(1)]
  note LC = learn_cancel[OF lo, of H IX]
  let ?c = "cancel cs bj H IX"
  have wf1: "solver_wf ?c" by (rule cancel_wf_CM[OF C(1) cm bjd hp])
  have d0: "dl ?c = 0" using LC(1) b0 by simp
  have ro: "reason_ok ?c (hd K) cref_undef" using d0 by (simp add: reason_ok_def)
  show "solver_wf (enq ?c (hd K) cref_undef)" by (rule enq_wf[OF wf1 LC(4) ro])
  have Kc: "K = [hd K]" using one by (cases K) auto
  have root: "F0 \<Turnstile>c [hd K]" if "ok ?c" "dl ?c = 0"
  proof -
    have "ok cs" using that(1) by (simp add: cancel_def split: if_splits)
    then have "solver_inv F0 (\<alpha> cs)" using ai by (simp add: AINV_def ainv_def)
    then show ?thesis using L_G[of F0 cs K] C(4) Kc by simp
  qed
  show "AINV F0 (enq ?c (hd K) cref_undef)"
    by (rule enq_AINV[OF wf1 LC(4) cancel_AINV[OF W(3) ai] root])
  show "ASM (enq ?c (hd K) cref_undef)"
    by (rule enq_ASM[OF wf1 LC(4) cancel_ASM_W2[OF W(3) asm]]) (simp add: asm_ok_def d0)
  show "dl (enq ?c (hd K) cref_undef) = 0" using d0 by simp
qed

text \<open>Clause of length \<open>\<ge> 2\<close>: the facts the attach/enqueue part of the
  conflict step needs (the attach effect itself is defined in
  BCP_Steps.thy), and the abstract effect of learn-then-enqueue.\<close>
definition learn_attach_ok :: "formula \<Rightarrow> cst \<Rightarrow> lit list \<Rightarrow> bool" where
  "learn_attach_ok F0 cs1 K \<longleftrightarrow>
     2 \<le> length K \<and> F0 \<Turnstile>c K \<and> enq_pre cs1 (hd K) \<and>
     (\<forall>l\<in>set (tl K). lit_neg l \<in> set (trail cs1) \<and> lv cs1 (lit_var l) \<le> dl cs1) \<and>
     lv cs1 (lit_var (K ! 1)) = dl cs1 \<and> distinct (map lit_var K) \<and>
     (\<forall>l\<in>set K. valid_lit (nv cs1) l) \<and> (dl cs1 = 0 \<longrightarrow> F0 \<Turnstile>c [hd K])"

theorem learn_long_step:
  assumes lo: "learn_ok cs K bj" and two: "2 \<le> length K"
    and cm: "tlast cs \<le> qc" "wl_inv qc cs" and hp: "cancel_heap cs bj H IX"
    and inv: "solver_inv F0 (\<alpha> cs)"
  shows "solver_wf (cancel cs bj H IX)" "learn_attach_ok F0 (cancel cs bj H IX) K"
    "solver_inv F0
       (if bj = 0
        then (\<alpha> (cancel cs bj H IX))\<lparr>learnt := learnt (\<alpha> (cancel cs bj H IX)) @ [K],
               root := root (\<alpha> (cancel cs bj H IX)) @ [hd K], trl := trl (\<alpha> (cancel cs bj H IX)) @ [hd K]\<rparr>
        else (\<alpha> (cancel cs bj H IX))\<lparr>learnt := learnt (\<alpha> (cancel cs bj H IX)) @ [K],
               trl := trl (\<alpha> (cancel cs bj H IX)) @ [hd K]\<rparr>)"
proof -
  have C0: "lc_ok cs K" and bjd: "bj < dl cs" using lo by (simp_all add: learn_ok_def)
  note C = lc_okD[OF C0]
  note W = wf7D[OF C(1)]
  note LC = learn_cancel[OF lo, of H IX]
  let ?c = "cancel cs bj H IX"
  show wf1: "solver_wf ?c" by (rule cancel_wf_CM[OF C(1) cm bjd hp])
  note W1 = solver_wfD[OF wf1]
  have FK: "F0 \<Turnstile>c K" using L_G[OF inv C(4)] .
  have unit: "F0 \<Turnstile>c [hd K]" if "bj = 0"
  proof -
    have "learn_ok cs K 0" using lo that by simp
    then have "G cs \<Turnstile>c [hd K]" using learn_unit_entailed[OF C(4) C(3)] learn_ok_root_false by blast
    then show ?thesis using L_G[OF inv] by blast
  qed
  have vK: "\<forall>l\<in>set K. valid_lit (nv ?c) l"
  proof
    fix l assume l: "l \<in> set K"
    have "lit_neg l \<in> set (trail cs)" using lc_ok_false[OF C0 l] by (simp add: false_lit_def)
    then have "valid_lit (nv cs) (lit_neg l)" by (rule W1_valid[OF W(2)])
    then show "valid_lit (nv ?c) l"
      by (simp add: valid_lit_def cancel_def) (metis lit_ok_def lit_ok_neg)
  qed
  show "learn_attach_ok F0 ?c K"
    unfolding learn_attach_ok_def using two FK LC(4,5) LC(6)[OF two] C(8) vK unit LC(1) by simp
  have i1: "solver_inv F0 (\<alpha> ?c)" by (rule cancel_solver_inv[OF W(3) inv])
  have i2: "solver_inv F0 ((\<alpha> ?c)\<lparr>learnt := learnt (\<alpha> ?c) @ [K]\<rparr>)" by (rule inv_learn[OF i1 FK])
  have lok: "lit_ok (hd K)" using LC(4) by (simp add: enq_pre_def valid_lit_def lit_ok_def)
  have nin: "lit_var (hd K) \<notin> lit_var ` set (trail ?c)"
    using W1_unassigned_not_in_trail[OF W1(2)] LC(4) by (simp add: enq_pre_def)
  show "solver_inv F0
       (if bj = 0
        then (\<alpha> ?c)\<lparr>learnt := learnt (\<alpha> ?c) @ [K], root := root (\<alpha> ?c) @ [hd K], trl := trl (\<alpha> ?c) @ [hd K]\<rparr>
        else (\<alpha> ?c)\<lparr>learnt := learnt (\<alpha> ?c) @ [K], trl := trl (\<alpha> ?c) @ [hd K]\<rparr>)"
  proof (cases "bj = 0")
    case True
    have d0: "dl ?c = 0" using LC(1) True by simp
    have "solver_inv F0 (((\<alpha> ?c)\<lparr>learnt := learnt (\<alpha> ?c) @ [K]\<rparr>)\<lparr>
            root := root (\<alpha> ?c) @ [hd K], trl := trl (\<alpha> ?c) @ [hd K]\<rparr>)"
      using inv_root_enqueue[OF i2 _ unit[OF True] lok] root_eq_trail_dl0[OF d0]
        enq_val_none[OF W1(2) LC(4)] by (simp add: \<alpha>_def)
    then show ?thesis using True by simp
  next
    case False
    have "solver_inv F0 (((\<alpha> ?c)\<lparr>learnt := learnt (\<alpha> ?c) @ [K]\<rparr>)\<lparr>trl := trl (\<alpha> ?c) @ [hd K]\<rparr>)"
      using inv_push[OF i2 lok] nin by (simp add: \<alpha>_def)
    then show ?thesis using False by simp
  qed
qed

section \<open>Running analysis on a state in the frame\<close>

text \<open>The loops above are stated over the entry state \<open>cs\<close>; the C code
  runs on states \<open>cs'\<close> with \<open>ana_frame cs cs'\<close> (activities, heap,
  increments changed by the bumps). They read the same trail, levels,
  reasons and clause literals.\<close>
lemma ana_frame_reads:
  assumes "ana_frame cs cs'"
  shows "trail cs' = trail cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs" "tlim cs' = tlim cs"
    "clits cs' = clits cs" "nv cs' = nv cs" "lrn cs' = lrn cs" "cls cs' = cls cs"
    "ccmin_mode (cfg cs') = ccmin_mode (cfg cs)" "failed cs' = failed cs"
  using ana_frameD[OF assms] ana_frame_derived(1)[OF assms] by simp_all

text \<open>A learnt clause met by the analysis is in \<open>learnts\<close>, so
  \<open>clause_bump\<close>'s checks (line 26) and those of its rescaling loop (line 34)
  succeed on every state of the frame.\<close>
lemma db_learnt_in_lrn: "W5 cs \<Longrightarrow> r \<in> db_refs cs \<Longrightarrow> c_learnt (cl cs r) \<Longrightarrow> r \<in> set (lrn cs)"
  by (auto simp: W5_def db_refs_def)

lemma clause_bump_checks_frame:
  assumes "W5 cs" "ana_frame cs cs'" "r \<in> set (lrn cs)"
  shows "r \<in> arefs (ar cs')" "c_learnt (cl cs' r)" "c_xtra (cl cs' r)"
  using clause_bump_checks[OF assms(1,3)] act_equiv_arena(2)[OF ana_frameD(15)[OF assms(2)]]
    ana_frame_derived(2,3)[OF assms(2)] by simp_all

text \<open>Exit of \<open>analyze\<close>: the post state (seen cleared) is in the frame of
  the entry state, so the learn package and the conflict-mode facts carry
  over to it.\<close>
theorem learn_ok_frame:
  assumes lo: "learn_ok cs K bj" and fr: "ana_frame cs cs'" and w9: "W9 cs'"
  shows "learn_ok cs' K bj"
proof -
  have C0: "lc_ok cs K" using lo by (simp add: learn_ok_def)
  note C = lc_okD[OF C0]
  have wf': "wf_except_W7 cs'" by (rule ana_frame_wf_except_W7[OF C(1) fr w9])
  note d = ana_frame_derived[OF fr]
  have lc': "lc_ok cs' K" using C0 wf' d ana_frameD(9)[OF fr] by (simp add: lc_ok_def)
  have L: "bj = (if length K = 1 then 0 else lv cs (lit_var (K ! 1)))"
    "\<forall>l\<in>set (tl K). lv cs (lit_var l) \<le> bj" "bj < dl cs"
    using lo unfolding learn_ok_def by blast+
  show ?thesis unfolding learn_ok_def using lc' L d(6,7) by simp
qed

theorem analyze_post_frame:
  assumes fr: "ana_frame cs cs'" and w9: "W9 cs'"
  shows "wf_except_W7 cs \<Longrightarrow> wf_except_W7 cs'" "wl_inv Q cs' = wl_inv Q cs" "tlast cs' = tlast cs"
    "\<alpha> cs' = \<alpha> cs" "G cs' = G cs" "AINV F0 cs' = AINV F0 cs" "ASM cs' = ASM cs"
    "ok cs' = ok cs" "qh cs' = qh cs"
proof -
  note d = ana_frame_derived[OF fr]
  show "wf_except_W7 cs \<Longrightarrow> wf_except_W7 cs'" by (rule ana_frame_wf_except_W7[OF _ fr w9])
  show "wl_inv Q cs' = wl_inv Q cs" by (rule d(16))
  show "tlast cs' = tlast cs" by (rule d(10))
  show "\<alpha> cs' = \<alpha> cs" by (rule d(14))
  show "G cs' = G cs" by (rule d(15))
  show "AINV F0 cs' = AINV F0 cs" by (rule ana_frame_AINV[OF fr])
  show "ASM cs' = ASM cs" by (rule ana_frame_ASM[OF fr])
  show "ok cs' = ok cs" by (rule ana_frameD(1)[OF fr])
  show "qh cs' = qh cs" by (rule ana_frameD(11)[OF fr])
qed

end
