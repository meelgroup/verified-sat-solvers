(* Pure (C-free) state transformers of the assignment layer
   (c/minisat_assign.c, INVARIANTS.md 3.2) and their invariant preservation:
   solver_wf, the abstraction alpha, AINV, ASM and DC.

   Each step function is the exact effect of the success path of the C
   function on the record cst. Parts the C code determines only through
   opaque or unverified-order components (heap order after insertion,
   activity float bits, random seed, trail capacity) are parameters of the
   step, constrained by a separate predicate.

   This theory imports no AutoCorres theory. *)
theory Assign_Steps
  imports Implication_Graph Solver_State
begin

section \<open>Generic facts\<close>

lemma nth_fold_upd_const:
  "j < length A \<Longrightarrow>
   fold (\<lambda>i B. B[f i := x]) is A ! j = (if j \<in> f ` set is then x else A ! j)"
  by (induction "is" arbitrary: A) auto

lemma length_fold_upd [simp]:
  "length (fold (\<lambda>i B. B[f i := g i]) is A) = length A"
  by (induction "is" arbitrary: A) auto

lemma level_at_cong:
  "tlim cs' = tlim cs \<Longrightarrow> level_at cs' i = level_at cs i"
  by (simp add: level_at_def dl_def)

lemma alpha_cong:
  "cls cs' = cls cs \<Longrightarrow> lrn cs' = lrn cs \<Longrightarrow> ar cs' = ar cs \<Longrightarrow>
   trail cs' = trail cs \<Longrightarrow> tlim cs' = tlim cs \<Longrightarrow> \<alpha> cs' = \<alpha> cs"
  by (simp add: \<alpha>_def clits_def cl_def rootlen_def)

lemma AINV_cong:
  "\<alpha> cs' = \<alpha> cs \<Longrightarrow> ok cs' = ok cs \<Longrightarrow> AINV F0 cs' = AINV F0 cs"
  by (simp add: AINV_def)

lemma valid_lit_mono: "valid_lit n l \<Longrightarrow> n \<le> m \<Longrightarrow> valid_lit m l"
  by (simp add: valid_lit_def)

lemma W2_tlim_le:
  "W2 cs \<Longrightarrow> k < dl cs \<Longrightarrow> nat (tlim cs ! k) \<le> length (trail cs)"
  by (simp add: W2_def)

lemma W2_sorted_le:
  assumes "W2 cs" "j \<le> k" "k < dl cs"
  shows "nat (tlim cs ! j) \<le> nat (tlim cs ! k)"
proof -
  have "sorted (map nat (tlim cs))" using assms(1) by (simp add: W2_def)
  then show ?thesis using assms(2,3) by (auto simp: sorted_iff_nth_mono dl_def)
qed

lemma level_at_full:
  assumes "W2 cs"
  shows "level_at cs (length (trail cs)) = dl cs"
proof -
  have "{k. k < dl cs \<and> nat (tlim cs ! k) \<le> length (trail cs)} = {..<dl cs}"
    using W2_tlim_le[OF assms] by auto
  then show ?thesis by (simp add: level_at_def)
qed

lemma W1_unassigned_not_in_trail:
  assumes "W1 cs" "\<not> assigned cs (lit_var l)"
  shows "lit_var l \<notin> lit_var ` set (trail cs)"
  using assms by (auto simp: W1_def assigned_def split: if_splits)

lemma clits_cong: "ar cs' = ar cs \<Longrightarrow> clits cs' = clits cs"
  by (simp add: clits_def cl_def fun_eq_iff)

lemma db_refs_cong: "cls cs' = cls cs \<Longrightarrow> lrn cs' = lrn cs \<Longrightarrow> db_refs cs' = db_refs cs"
  by (simp add: db_refs_def)

section \<open>Congruence of the conjuncts of \<open>solver_wf\<close>\<close>

lemma W5_cong:
  "ar cs' = ar cs \<Longrightarrow> cls cs' = cls cs \<Longrightarrow> lrn cs' = lrn cs \<Longrightarrow> nv cs' = nv cs \<Longrightarrow>
   W5 cs' = W5 cs"
  by (simp add: W5_def db_refs_def clits_def cl_def)

lemma W6_cong:
  "ar cs' = ar cs \<Longrightarrow> cls cs' = cls cs \<Longrightarrow> lrn cs' = lrn cs \<Longrightarrow> nv cs' = nv cs \<Longrightarrow>
   wl cs' = wl cs \<Longrightarrow> dirties cs' = dirties cs \<Longrightarrow> W6 cs' = W6 cs"
  by (simp add: W6_def db_refs_def clits_def cl_def)

lemma W9_cong: "seen cs' = seen cs \<Longrightarrow> nv cs' = nv cs \<Longrightarrow> W9 cs' = W9 cs"
  by (simp add: W9_def)

lemma W10_cong:
  "dec_vars (ctr cs') = dec_vars (ctr cs) \<Longrightarrow> clauses_literals (ctr cs') = clauses_literals (ctr cs) \<Longrightarrow>
   learnts_literals (ctr cs') = learnts_literals (ctr cs) \<Longrightarrow> nv cs' = nv cs \<Longrightarrow>
   dec cs' = dec cs \<Longrightarrow> ar cs' = ar cs \<Longrightarrow> cls cs' = cls cs \<Longrightarrow> lrn cs' = lrn cs \<Longrightarrow>
   W10 cs' = W10 cs"
  by (simp add: W10_def clits_def cl_def)

lemma W11_cong: "hooks cs' = hooks cs \<Longrightarrow> W11 cs' = W11 cs"
  by (simp add: W11_def)

lemma DC_cong:
  "cls cs' = cls cs \<Longrightarrow> ar cs' = ar cs \<Longrightarrow> dec cs' = dec cs \<Longrightarrow> DC cs' = DC cs"
  by (simp add: DC_def clits_def cl_def)

text \<open>W4 position by position.\<close>
definition W4_at :: "cst \<Rightarrow> nat \<Rightarrow> bool" where
  "W4_at cs i \<longleftrightarrow>
     (rsn cs ! lit_var (trail cs ! i) \<noteq> cref_undef \<longrightarrow>
        alive (ar cs) (rsn cs ! lit_var (trail cs ! i)) \<and>
        rsn cs ! lit_var (trail cs ! i) \<in> db_refs cs \<and>
        clits cs (rsn cs ! lit_var (trail cs ! i)) ! 0 = trail cs ! i \<and>
        (\<forall>l'\<in>set (tl (clits cs (rsn cs ! lit_var (trail cs ! i)))).
           lit_neg l' \<in> set (take i (trail cs)))) \<and>
     (rsn cs ! lit_var (trail cs ! i) = cref_undef \<and> 0 < lv cs (lit_var (trail cs ! i)) \<longrightarrow>
        i = nat (tlim cs ! (lv cs (lit_var (trail cs ! i)) - 1)))"

lemma W4_alt: "W4 cs \<longleftrightarrow> (\<forall>i<length (trail cs). W4_at cs i)"
  by (simp add: W4_def W4_at_def)

section \<open>3.2.10 \<open>ms_solver_unchecked_enqueue\<close>\<close>

text \<open>Success path (lines 218-222): \<open>assigns[v] := sign l\<close>, \<open>reasons[v] := r\<close>,
  \<open>levels[v] := (int) trail_lim.size\<close>, push \<open>l\<close> on the trail.\<close>
definition enq :: "cst \<Rightarrow> lit \<Rightarrow> 32 word \<Rightarrow> cst" where
  "enq cs l r = cs\<lparr>ass := (ass cs)[lit_var l := (if lit_sign l then 1 else 0)],
                   rsn := (rsn cs)[lit_var l := r],
                   lvl := (lvl cs)[lit_var l := int (dl cs)],
                   trail := trail cs @ [l]\<rparr>"

text \<open>What the C checks establish (value defined and undef).\<close>
definition enq_pre :: "cst \<Rightarrow> lit \<Rightarrow> bool" where
  "enq_pre cs l \<longleftrightarrow> valid_lit (nv cs) l \<and> \<not> assigned cs (lit_var l)"

text \<open>The caller's obligation: W4 at the new trail position \<open>|M|\<close>.\<close>
definition reason_ok :: "cst \<Rightarrow> lit \<Rightarrow> 32 word \<Rightarrow> bool" where
  "reason_ok cs l r \<longleftrightarrow>
     (r \<noteq> cref_undef \<longrightarrow>
        r \<in> db_refs cs \<and> clits cs r ! 0 = l \<and>
        (\<forall>l'\<in>set (tl (clits cs r)). lit_neg l' \<in> set (trail cs))) \<and>
     (r = cref_undef \<and> 0 < dl cs \<longrightarrow> length (trail cs) = nat (last (tlim cs)))"

lemma enq_fields [simp]:
  "trail (enq cs l r) = trail cs @ [l]" "tlim (enq cs l r) = tlim cs"
  "ass (enq cs l r) = (ass cs)[lit_var l := (if lit_sign l then 1 else 0)]"
  "rsn (enq cs l r) = (rsn cs)[lit_var l := r]"
  "lvl (enq cs l r) = (lvl cs)[lit_var l := int (dl cs)]"
  "ok (enq cs l r) = ok cs" "failed (enq cs l r) = failed cs" "nv (enq cs l r) = nv cs"
  "pol (enq cs l r) = pol cs" "dec (enq cs l r) = dec cs" "seen (enq cs l r) = seen cs"
  "act (enq cs l r) = act cs" "qh (enq cs l r) = qh cs" "tcap (enq cs l r) = tcap cs"
  "dirties (enq cs l r) = dirties cs" "wl (enq cs l r) = wl cs" "ar (enq cs l r) = ar cs"
  "cls (enq cs l r) = cls cs" "lrn (enq cs l r) = lrn cs" "hp (enq cs l r) = hp cs"
  "hix (enq cs l r) = hix cs" "asm (enq cs l r) = asm cs" "ctr (enq cs l r) = ctr cs"
  "hooks (enq cs l r) = hooks cs"
  by (simp_all add: enq_def)

lemma enq_derived [simp]:
  "dl (enq cs l r) = dl cs" "clits (enq cs l r) = clits cs" "db_refs (enq cs l r) = db_refs cs"
  "level_at (enq cs l r) = level_at cs"
  by (simp_all add: dl_def clits_def cl_def db_refs_def level_at_def fun_eq_iff)

text \<open>The capacity test of line 216 cannot fail on a well-formed state.\<close>
lemma enq_trail_room:
  assumes "W0 cs" "W1 cs" "enq_pre cs l"
  shows "length (trail cs) < tcap cs"
proof -
  have v: "lit_var l < nv cs" "lit_var l \<notin> lit_var ` set (trail cs)"
    using assms W1_unassigned_not_in_trail[OF assms(2)]
    by (auto simp: enq_pre_def valid_lit_def)
  have "lit_var ` set (trail cs) \<subseteq> {..<nv cs} - {lit_var l}"
    using assms(2) v by (auto simp: W1_def valid_lit_def)
  then have "card (lit_var ` set (trail cs)) \<le> card ({..<nv cs} - {lit_var l})"
    by (intro card_mono) auto
  moreover have "card (lit_var ` set (trail cs)) = length (trail cs)"
    using W1_distinct[OF assms(2)] by (metis distinct_card length_map set_map)
  ultimately have "length (trail cs) < nv cs" using v by simp
  then show ?thesis using assms(1) by (simp add: W0_def)
qed

lemma enq_reason_in_arena:
  assumes "W5 cs" "reason_ok cs l r" "r \<noteq> cref_undef"
  shows "r \<in> arefs (ar cs)"
  using assms W5_alive[of cs r] by (auto simp: reason_ok_def alive_def)

lemma enq_value_undef:
  assumes "W0 cs" "W1 cs" "enq_pre cs l"
  shows "lbool_eq (lit_value (ass cs) l) 2"
  using L_VAL(3)[OF assms(1,2)] assms(3) by (simp add: enq_pre_def)

theorem enq_wf:
  assumes wf: "solver_wf cs" and pre: "enq_pre cs l" and rs: "reason_ok cs l r"
  shows "solver_wf (enq cs l r)"
proof -
  note W = solver_wfD[OF wf]
  let ?v = "lit_var l" and ?M = "trail cs" and ?c = "enq cs l r"
  have vl: "valid_lit (nv cs) l" and un: "\<not> assigned cs ?v" using pre by (simp_all add: enq_pre_def)
  have v_lt: "?v < nv cs" using vl by (simp add: valid_lit_def)
  have notin: "?v \<notin> lit_var ` set ?M" by (rule W1_unassigned_not_in_trail[OF W(2) un])
  have ne: "lit_var x \<noteq> ?v" "?v \<noteq> lit_var x" if "x \<in> set ?M" for x using notin that by (metis image_eqI)+
  have len: "length (ass cs) = nv cs" "length (rsn cs) = nv cs" "length (lvl cs) = nv cs"
    using W(1) by (simp_all add: W0_def)
  have lv_old: "lv ?c (lit_var x) = lv cs (lit_var x)" if "x \<in> set ?M" for x
    using ne[OF that] by (simp add: lv_def)
  have lv_new: "lv ?c ?v = dl cs" using v_lt len by (simp add: lv_def)
  have w0: "W0 ?c" using W(1) v_lt by (auto simp: W0_def dl_def nth_list_update)
  have w1: "W1 ?c"
    using W(2) notin vl valid_lit_ok[OF vl] ne len v_lt
    by (auto simp: W1_def trail_consistent_def nth_list_update lit_ok_def)
  have w2: "W2 ?c"
    unfolding W2_def
  proof (intro conjI)
    show "sorted (map nat (tlim ?c))" using W(3) by (simp add: W2_def)
  next
    show "\<forall>k<dl ?c. 0 \<le> tlim ?c ! k \<and> nat (tlim ?c ! k) \<le> length (trail ?c)"
      using W(3) by (fastforce simp: W2_def)
  next
    show "\<forall>i<length (trail ?c). lvl ?c ! lit_var (trail ?c ! i) = int (level_at ?c i)"
    proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    show "lvl ?c ! lit_var (trail ?c ! i) = int (level_at ?c i)"
    proof (cases "i < length ?M")
      case True
      then have "?M ! i \<in> set ?M" by simp
      then show ?thesis using True W(3) ne by (simp add: nth_append W2_def)
    next
      case False
      then have "i = length ?M" using i by simp
      then show ?thesis using v_lt len level_at_full[OF W(3)] by simp
    qed
    qed
  qed
  have w3: "W3 ?c" using W(4) by (auto simp: W3_def tlast_def split: if_splits)
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    show "W4_at ?c i"
    proof (cases "i < length ?M")
      case True
      then have m: "?M ! i \<in> set ?M" by simp
      have "W4_at cs i" using W(5) True by (simp add: W4_alt)
      then show ?thesis using True ne[OF m] lv_old[OF m] by (simp add: W4_at_def nth_append)
    next
      case False
      then have ii: "i = length ?M" using i by simp
      have t: "trail ?c ! i = l" using ii by simp
      have rv: "rsn ?c ! ?v = r" using v_lt len by simp
      show ?thesis unfolding W4_at_def t rv lv_new
        using rs ii W5_alive[OF W(6)] by (auto simp: reason_ok_def last_conv_nth dl_def)
    qed
  qed
  have w5: "W5 ?c" by (rule W5_cong[of ?c cs, THEN iffD2]) (simp_all add: W(6))
  have w6: "W6 ?c" by (rule W6_cong[of ?c cs, THEN iffD2]) (simp_all add: W(7))
  have w7: "W7 ?c"
    unfolding W7_def wl_inv_def
  proof (intro impI ballI allI)
    fix r' k assume okc: "ok ?c" and r': "r' \<in> db_refs ?c" and k: "k < 2"
      and p: "lit_neg (clits ?c r' ! k) \<in> set (take (qh ?c) (trail ?c))"
    have "qh cs \<le> length ?M" using W(4) by (simp add: W3_def)
    then have p': "lit_neg (clits cs r' ! k) \<in> set (take (qh cs) ?M)" using p by simp
    obtain K where K: "K \<in> set (clits cs r')" "K \<in> set ?M"
      "lv cs (lit_var K) \<le> lv cs (lit_var (clits cs r' ! k))"
      using W(8) okc r' k p' unfolding W7_def wl_inv_def by auto
    have "lit_neg (clits cs r' ! k) \<in> set ?M" using p' by (meson in_set_takeD)
    from lv_old[OF this] have "lv ?c (lit_var (clits cs r' ! k)) = lv cs (lit_var (clits cs r' ! k))"
      by simp
    then show "\<exists>K\<in>set (clits ?c r'). K \<in> set (trail ?c) \<and> lv ?c (lit_var K) \<le> lv ?c (lit_var (clits ?c r' ! k))"
      using K lv_old[OF K(2)] by auto
  qed
  have w8: "W8 ?c" using W(9) len v_lt by (auto simp: W8_def nth_list_update)
  have w9: "W9 ?c" by (rule W9_cong[of ?c cs, THEN iffD2]) (simp_all add: W(10))
  have w10: "W10 ?c" by (rule W10_cong[of ?c cs, THEN iffD2]) (simp_all add: W(11))
  have w11: "W11 ?c" by (rule W11_cong[of ?c cs, THEN iffD2]) (simp_all add: W(12))
  show ?thesis using w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 by (simp add: solver_wf_def)
qed

text \<open>Abstraction: \<open>inv_root_enqueue\<close>'s update at level 0, \<open>inv_push\<close>'s above.\<close>
theorem enq_alpha:
  assumes "W2 cs"
  shows "\<alpha> (enq cs l r) =
           (if dl cs = 0 then (\<alpha> cs)\<lparr>root := root (\<alpha> cs) @ [l], trl := trl (\<alpha> cs) @ [l]\<rparr>
            else (\<alpha> cs)\<lparr>trl := trl (\<alpha> cs) @ [l]\<rparr>)"
proof (cases "tlim cs = []")
  case True
  then show ?thesis by (simp add: \<alpha>_def rootlen_def dl_def)
next
  case False
  then have "nat (tlim cs ! 0) \<le> length (trail cs)"
    using W2_tlim_le[OF assms, of 0] by (simp add: dl_def)
  then show ?thesis using False by (simp add: \<alpha>_def rootlen_def dl_def)
qed

lemma enq_val_none:
  assumes "W1 cs" "enq_pre cs l"
  shows "val (trail cs) l = None"
proof -
  have "lit_var l \<notin> lit_var ` set (trail cs)"
    using assms W1_unassigned_not_in_trail by (simp add: enq_pre_def)
  then have "l \<notin> set (trail cs)" "lit_neg l \<notin> set (trail cs)"
    by (force, metis image_eqI lit_var_neg)
  then show ?thesis by (simp add: val_def)
qed

lemma root_eq_trail_dl0: "dl cs = 0 \<Longrightarrow> root (\<alpha> cs) = trl (\<alpha> cs)"
  by (simp add: \<alpha>_def rootlen_def dl_def)

theorem enq_solver_inv:
  assumes "solver_wf cs" "enq_pre cs l" "solver_inv F0 (\<alpha> cs)"
    and root: "dl cs = 0 \<Longrightarrow> F0 \<Turnstile>c [l]"
  shows "solver_inv F0 (\<alpha> (enq cs l r))"
proof -
  note W = solver_wfD[OF assms(1)]
  have lok: "lit_ok l" using assms(2) by (simp add: enq_pre_def valid_lit_def lit_ok_def)
  show ?thesis
  proof (cases "dl cs = 0")
    case True
    have "solver_inv F0 ((\<alpha> cs)\<lparr>root := root (\<alpha> cs) @ [l], trl := trl (\<alpha> cs) @ [l]\<rparr>)"
      by (rule inv_root_enqueue[OF assms(3) root_eq_trail_dl0[OF True, symmetric] root[OF True] lok])
         (use enq_val_none[OF W(2) assms(2)] in \<open>simp add: \<alpha>_def\<close>)
    then show ?thesis using True by (simp add: enq_alpha[OF W(3)])
  next
    case False
    have "solver_inv F0 ((\<alpha> cs)\<lparr>trl := trl (\<alpha> cs) @ [l]\<rparr>)"
      by (rule inv_push[OF assms(3) lok])
         (use W1_unassigned_not_in_trail[OF W(2)] assms(2) in \<open>simp add: \<alpha>_def enq_pre_def\<close>)
    then show ?thesis using False by (simp add: enq_alpha[OF W(3)])
  qed
qed

theorem enq_AINV:
  assumes "solver_wf cs" "enq_pre cs l" "AINV F0 cs"
    and root: "ok cs \<Longrightarrow> dl cs = 0 \<Longrightarrow> F0 \<Turnstile>c [l]"
  shows "AINV F0 (enq cs l r)"
  using assms enq_solver_inv[OF assms(1,2)] by (auto simp: AINV_def ainv_def)

text \<open>Root-level propagation supplies the entailment of \<open>enq_AINV\<close>: the
  reason clause is entailed (database) and its other literals are false at
  the root (L-ROOT).\<close>
theorem enq_root_entailed:
  assumes wf: "solver_wf cs" and inv: "solver_inv F0 (\<alpha> cs)" and d0: "dl cs = 0"
    and rs: "reason_ok cs l r" and r: "r \<noteq> cref_undef"
  shows "F0 \<Turnstile>c [l]"
proof -
  note W = solver_wfD[OF wf]
  have rdb: "r \<in> db_refs cs" and l0: "clits cs r ! 0 = l"
    and oth: "\<forall>l'\<in>set (tl (clits cs r)). lit_neg l' \<in> set (trail cs)"
    using rs r by (simp_all add: reason_ok_def)
  have "2 \<le> length (clits cs r)" using W5_clause[OF W(6) rdb] by simp
  then have cl: "clits cs r = l # tl (clits cs r)" using l0 by (cases "clits cs r") auto
  have "clits cs r \<in> set (db (\<alpha> cs))"
    using rdb by (auto simp: db_def \<alpha>_def db_refs_def)
  then have ent: "F0 \<Turnstile>c clits cs r" by (rule inv_db_entailed[OF inv])
  have rt: "root (\<alpha> cs) = trail cs" using d0 by (simp add: \<alpha>_def rootlen_def dl_def)
  have neg: "F0 \<Turnstile>c [lit_neg l']" if "l' \<in> set (tl (clits cs r))" for l'
    using inv_root_implied[OF inv] oth that rt by (auto simp: root_implied_def)
  show ?thesis
    unfolding entails_def
  proof (intro allI impI)
    fix \<sigma> assume m: "models \<sigma> F0"
    have "\<not> lit_true \<sigma> l'" if "l' \<in> set (tl (clits cs r))" for l'
      using neg[OF that] m by (auto simp: entails_def)
    moreover have "clause_true \<sigma> (l # tl (clits cs r))" using ent m cl by (metis entails_def)
    ultimately show "clause_true \<sigma> [l]" by (auto simp: clause_true_def)
  qed
qed

text \<open>A unit input clause (\<open>ms_solver_add_clause\<close> at level 0 enqueues it
  without storing it): L-UNIT.\<close>
theorem enq_add_unit_AINV:
  assumes "solver_wf cs" "enq_pre cs l" "AINV F0 cs" "dl cs = 0"
  shows "AINV (F0 @ [[l]]) (enq cs l r)"
proof (cases "ok cs")
  case True
  note W = solver_wfD[OF assms(1)]
  have lok: "lit_ok l" using assms(2) by (simp add: enq_pre_def valid_lit_def lit_ok_def)
  have "solver_inv F0 (\<alpha> cs)" using True assms(3) by (simp add: AINV_def ainv_def)
  from inv_add_unit[OF this root_eq_trail_dl0[OF assms(4), symmetric] lok]
  have "solver_inv (F0 @ [[l]]) ((\<alpha> cs)\<lparr>root := root (\<alpha> cs) @ [l], trl := trl (\<alpha> cs) @ [l]\<rparr>)"
    using enq_val_none[OF W(2) assms(2)] by (simp add: \<alpha>_def)
  then show ?thesis using True assms(4) by (simp add: AINV_def ainv_def enq_alpha[OF W(3)])
next
  case False
  then show ?thesis using assms(3) by (simp add: AINV_def ainv_def unsat_append)
qed

text \<open>ASM: a new decision (reason UNDEF) at an assumption level must be that
  level's assumption.\<close>
definition asm_ok :: "cst \<Rightarrow> lit \<Rightarrow> 32 word \<Rightarrow> bool" where
  "asm_ok cs l r \<longleftrightarrow>
     (r = cref_undef \<and> 0 < dl cs \<and> dl cs \<le> length (asm cs) \<longrightarrow> l = asm cs ! (dl cs - 1))"

theorem enq_ASM:
  assumes "solver_wf cs" "enq_pre cs l" "ASM cs" "asm_ok cs l r"
  shows "ASM (enq cs l r)"
proof -
  note W = solver_wfD[OF assms(1)]
  let ?v = "lit_var l" and ?M = "trail cs" and ?c = "enq cs l r"
  have v_lt: "?v < nv cs" using assms(2) by (simp add: enq_pre_def valid_lit_def)
  have len: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs"
    using W(1) by (simp_all add: W0_def)
  have notin: "?v \<notin> lit_var ` set ?M"
    using W1_unassigned_not_in_trail[OF W(2)] assms(2) by (simp add: enq_pre_def)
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
      then show ?thesis using assms(3) True h ne[OF m] lv_old[OF m]
        by (simp add: ASM_def nth_append)
    next
      case False
      then have "i = length ?M" using i by simp
      then show ?thesis using h assms(4) lv_new v_lt len by (simp add: asm_ok_def)
    qed
  next
    fix k assume k: "k < min (dl ?c) (length (asm ?c))"
    then have "asm cs ! k \<in> set ?M" "lv cs (lit_var (asm cs ! k)) \<le> k + 1"
      using assms(3) by (simp_all add: ASM_def)
    then show "asm ?c ! k \<in> set (trail ?c) \<and> lv ?c (lit_var (asm ?c ! k)) \<le> k + 1"
      using lv_old by simp
  qed
qed

lemma enq_DC: "DC (enq cs l r) = DC cs"
  by (rule DC_cong) simp_all

section \<open>3.2.9 \<open>ms_solver_new_decision_level\<close>\<close>

text \<open>Success path: \<open>ms_vec_push(&trail_lim, (int) trail.size)\<close>; the push
  fails (FAIL) iff \<open>|trail_lim| \<ge> INT_MAX - 1\<close> or on allocation failure.\<close>
definition new_level :: "cst \<Rightarrow> cst" where
  "new_level cs = cs\<lparr>tlim := tlim cs @ [int (length (trail cs))]\<rparr>"

lemma new_level_level_at:
  assumes "W2 cs" "i < length (trail cs)"
  shows "level_at (new_level cs) i = level_at cs i"
proof -
  have "{k. k < dl (new_level cs) \<and> nat (tlim (new_level cs) ! k) \<le> i} =
        {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}"
    using assms(2) by (auto simp: new_level_def dl_def nth_append less_Suc_eq)
  then show ?thesis by (simp add: level_at_def)
qed

lemma new_level_wl_inv: "wl_inv Q (new_level cs) = wl_inv Q cs"
  by (simp add: new_level_def wl_inv_def lv_def db_refs_def clits_def cl_def)

lemma new_level_W2:
  assumes "W2 cs"
  shows "W2 (new_level cs)"
proof -
  have "\<forall>x\<in>set (tlim cs). nat x \<le> length (trail cs)"
    using W2_tlim_le[OF assms] by (auto simp: in_set_conv_nth dl_def)
  then show ?thesis
    using assms new_level_level_at[OF assms]
    by (auto simp: W2_def new_level_def dl_def nth_append sorted_append less_Suc_eq)
qed

theorem new_level_wf:
  assumes wf: "solver_wf cs" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
  shows "solver_wf (new_level cs)"
proof -
  note W = solver_wfD[OF wf]
  let ?c = "new_level cs" and ?M = "trail cs"
  have lvle: "lv cs (lit_var (?M ! i)) \<le> dl cs" if "i < length ?M" for i
    using lv_trail[OF W(3) that] level_at_le_dl by simp
  have w0: "W0 ?c" using W(1) d by (simp add: W0_def new_level_def dl_def)
  have w1: "W1 ?c" using W(2) by (simp add: W1_def new_level_def)
  have w2: "W2 ?c" by (rule new_level_W2[OF W(3)])
  have w3: "W3 ?c" using W(4) q by (simp add: W3_def tlast_def new_level_def)
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have i': "i < length ?M" by (simp add: new_level_def)
    have "W4_at cs i" using W(5) i' by (simp add: W4_alt)
    moreover have "lv ?c = lv cs" by (simp add: new_level_def lv_def fun_eq_iff)
    moreover have "0 < lv cs (lit_var (?M ! i)) \<Longrightarrow>
        tlim ?c ! (lv cs (lit_var (?M ! i)) - 1) = tlim cs ! (lv cs (lit_var (?M ! i)) - 1)"
    proof -
      assume "0 < lv cs (lit_var (?M ! i))"
      then have "lv cs (lit_var (?M ! i)) - 1 < dl cs" using lvle[OF i'] by linarith
      then show ?thesis by (simp add: new_level_def nth_append dl_def)
    qed
    ultimately show "W4_at ?c i"
      by (simp add: W4_at_def new_level_def db_refs_def clits_def cl_def)
  qed
  have w5: "W5 ?c" by (rule W5_cong[of ?c cs, THEN iffD2]) (simp_all add: W(6) new_level_def)
  have w6: "W6 ?c" by (rule W6_cong[of ?c cs, THEN iffD2]) (simp_all add: W(7) new_level_def)
  have w7: "W7 ?c" using W(8) by (simp add: W7_def new_level_wl_inv) (simp add: new_level_def)
  have w8: "W8 ?c" using W(9) by (simp add: W8_def new_level_def)
  have w9: "W9 ?c" by (rule W9_cong[of ?c cs, THEN iffD2]) (simp_all add: W(10) new_level_def)
  have w10: "W10 ?c" by (rule W10_cong[of ?c cs, THEN iffD2]) (simp_all add: W(11) new_level_def)
  have w11: "W11 ?c" by (rule W11_cong[of ?c cs, THEN iffD2]) (simp_all add: W(12) new_level_def)
  show ?thesis using w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 by (simp add: solver_wf_def)
qed

theorem new_level_alpha: "\<alpha> (new_level cs) = \<alpha> cs"
  by (simp add: new_level_def \<alpha>_def rootlen_def nth_append clits_def cl_def)

theorem new_level_AINV: "AINV F0 (new_level cs) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: new_level_alpha, simp add: new_level_def)

lemma new_level_DC: "DC (new_level cs) = DC cs"
  by (rule DC_cong) (simp_all add: new_level_def)

text \<open>ASM: a level opened without a decision (MiniSat's dummy level for an
  assumption that is already true) keeps ASM iff that assumption is true.\<close>
theorem new_level_ASM:
  assumes "solver_wf cs" "ASM cs"
    and "dl cs < length (asm cs) \<Longrightarrow> asm cs ! dl cs \<in> set (trail cs)"
  shows "ASM (new_level cs)"
proof -
  note W = solver_wfD[OF assms(1)]
  have lvc: "lv (new_level cs) = lv cs" by (simp add: new_level_def lv_def fun_eq_iff)
  have lvle: "lv cs (lit_var x) \<le> dl cs" if "x \<in> set (trail cs)" for x
    using that lv_trail[OF W(3)] level_at_le_dl by (metis in_set_conv_nth)
  show ?thesis
    unfolding ASM_def
  proof (rule conjI; intro allI impI)
    fix i assume "i < length (trail (new_level cs))"
      "rsn (new_level cs) ! lit_var (trail (new_level cs) ! i) = cref_undef \<and>
       0 < lv (new_level cs) (lit_var (trail (new_level cs) ! i)) \<and>
       lv (new_level cs) (lit_var (trail (new_level cs) ! i)) \<le> length (asm (new_level cs))"
    then show "trail (new_level cs) ! i =
               asm (new_level cs) ! (lv (new_level cs) (lit_var (trail (new_level cs) ! i)) - 1)"
      using assms(2) lvc by (simp add: ASM_def new_level_def)
  next
    fix k assume k: "k < min (dl (new_level cs)) (length (asm (new_level cs)))"
    show "asm (new_level cs) ! k \<in> set (trail (new_level cs)) \<and>
          lv (new_level cs) (lit_var (asm (new_level cs) ! k)) \<le> k + 1"
    proof (cases "k < dl cs")
      case True
      then show ?thesis using k assms(2) lvc by (simp add: ASM_def new_level_def)
    next
      case False
      then have "k = dl cs" "dl cs < length (asm cs)" using k by (simp_all add: new_level_def dl_def)
      then show ?thesis using assms(3) lvle lvc by (fastforce simp: new_level_def)
    qed
  qed
qed

section \<open>Decisions: \<open>new_decision_level\<close> followed by an UNDEF-reason enqueue\<close>

lemma reason_ok_decision: "reason_ok (new_level cs) l cref_undef"
  by (simp add: reason_ok_def new_level_def dl_def)

lemma new_level_enq_pre: "enq_pre (new_level cs) l = enq_pre cs l"
  by (simp add: enq_pre_def new_level_def assigned_def)

theorem decide_wf:
  assumes "solver_wf cs" "qh cs = length (trail cs)" "dl cs < ms_int_max - 1" "enq_pre cs l"
  shows "solver_wf (enq (new_level cs) l cref_undef)"
  using enq_wf[OF new_level_wf[OF assms(1-3)]] assms(4) reason_ok_decision
  by (simp add: new_level_enq_pre)

theorem decide_alpha:
  assumes "W2 cs"
  shows "\<alpha> (enq (new_level cs) l cref_undef) = (\<alpha> cs)\<lparr>trl := trl (\<alpha> cs) @ [l]\<rparr>"
proof -
  have "W2 (new_level cs)" by (rule new_level_W2[OF assms])
  then show ?thesis by (simp add: enq_alpha new_level_alpha) (simp add: new_level_def dl_def)
qed

theorem decide_AINV:
  assumes "solver_wf cs" "qh cs = length (trail cs)" "dl cs < ms_int_max - 1" "enq_pre cs l"
    "AINV F0 cs"
  shows "AINV F0 (enq (new_level cs) l cref_undef)"
proof -
  have "dl (new_level cs) \<noteq> 0" by (simp add: new_level_def dl_def)
  then show ?thesis
    using enq_AINV[OF new_level_wf[OF assms(1-3)], of l F0 cref_undef] assms(4,5)
    by (simp add: new_level_enq_pre new_level_AINV)
qed

text \<open>ASM for a decision: at an assumption level (\<open>dl < |asm|\<close>) the decided
  literal is the next assumption (\<open>search_decide\<close>).\<close>
theorem decide_ASM:
  assumes wf: "solver_wf cs" and asm: "ASM cs" and pre: "enq_pre cs l"
    and nxt: "dl cs < length (asm cs) \<Longrightarrow> l = asm cs ! dl cs"
  shows "ASM (enq (new_level cs) l cref_undef)"
proof -
  note W = solver_wfD[OF wf]
  let ?v = "lit_var l" and ?M = "trail cs" and ?c = "enq (new_level cs) l cref_undef"
  have v_lt: "?v < nv cs" using pre by (simp add: enq_pre_def valid_lit_def)
  have len: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs"
    using W(1) by (simp_all add: W0_def)
  have notin: "?v \<notin> lit_var ` set ?M"
    using W1_unassigned_not_in_trail[OF W(2)] pre by (simp add: enq_pre_def)
  have ne: "lit_var x \<noteq> ?v" "?v \<noteq> lit_var x" if "x \<in> set ?M" for x
    using notin that by (metis image_eqI)+
  have f: "trail ?c = ?M @ [l]" "rsn ?c = (rsn cs)[?v := cref_undef]"
    "lvl ?c = (lvl cs)[?v := int (Suc (dl cs))]" "asm ?c = asm cs" "dl ?c = Suc (dl cs)"
    by (simp_all add: new_level_def dl_def)
  have lv_old: "lv ?c (lit_var x) = lv cs (lit_var x)" if "x \<in> set ?M" for x
    using ne[OF that] f by (simp add: lv_def)
  have lv_new: "lv ?c ?v = Suc (dl cs)" using v_lt len f by (simp add: lv_def)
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
      then show ?thesis using asm True h ne[OF m] lv_old[OF m] f
        by (simp add: ASM_def nth_append)
    next
      case False
      then have "i = length ?M" using i f by simp
      then show ?thesis using h nxt lv_new f by simp
    qed
  next
    fix k assume k: "k < min (dl ?c) (length (asm ?c))"
    show "asm ?c ! k \<in> set (trail ?c) \<and> lv ?c (lit_var (asm ?c ! k)) \<le> k + 1"
    proof (cases "k < dl cs")
      case True
      then have "asm cs ! k \<in> set ?M" "lv cs (lit_var (asm cs ! k)) \<le> k + 1"
        using asm k f by (simp_all add: ASM_def)
      then show ?thesis using lv_old f by simp
    next
      case False
      then have "k = dl cs" "dl cs < length (asm cs)" using k f by simp_all
      then show ?thesis using nxt lv_new f by simp
    qed
  qed
qed

section \<open>3.2.12 \<open>ms_solver_cancel_until\<close>\<close>

text \<open>The loop (245-254) runs over trail positions \<open>|M|-1, \<dots>, b\<close>; it
  unassigns each variable and saves its phase under the phase-saving rule.
  The two arrays are written independently, so they are two folds in the
  loop order.\<close>
definition phase_rule :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "phase_rule ps lst i \<longleftrightarrow> 1 < ps \<or> (ps = 1 \<and> lst < i)"

definition cancel_ass :: "cst \<Rightarrow> nat \<Rightarrow> int list" where
  "cancel_ass cs b =
     fold (\<lambda>i A. A[lit_var (trail cs ! i) := 2]) (rev [b..<length (trail cs)]) (ass cs)"

definition cancel_pol :: "cst \<Rightarrow> nat \<Rightarrow> int list" where
  "cancel_pol cs b =
     fold (\<lambda>i P. if phase_rule (phase_saving (cfg cs)) (nat (last (tlim cs))) i
                 then P[lit_var (trail cs ! i) := (if lit_sign (trail cs ! i) then 1 else 0)] else P)
          (rev [b..<length (trail cs)]) (pol cs)"

text \<open>The heap after the loop is a parameter: the C code inserts every
  decision variable it unassigns that is not yet present; only key membership
  is specified (\<open>cancel_heap\<close>).\<close>
definition cancel :: "cst \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> cst" where
  "cancel cs lev H IX =
     (if dl cs \<le> lev then cs
      else cs\<lparr>ass := cancel_ass cs (nat (tlim cs ! lev)), pol := cancel_pol cs (nat (tlim cs ! lev)),
              hp := H, hix := IX, trail := take (nat (tlim cs ! lev)) (trail cs),
              tlim := take lev (tlim cs), qh := nat (tlim cs ! lev)\<rparr>)"

definition cancel_heap :: "cst \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "cancel_heap cs lev H IX \<longleftrightarrow>
     heap_keys_ok H IX \<and> length IX = length (hix cs) \<and>
     set H = set (hp cs) \<union>
             {int (lit_var (trail cs ! i)) |i. nat (tlim cs ! lev) \<le> i \<and> i < length (trail cs) \<and>
                                              dec cs ! lit_var (trail cs ! i) \<noteq> 0}"

lemma cancel_noop: "dl cs \<le> lev \<Longrightarrow> cancel cs lev H IX = cs"
  by (simp add: cancel_def)

lemma length_fold_upd_if [simp]:
  "length (fold (\<lambda>i P. if c i then P[f i := g i] else P) is A) = length A"
  by (induction "is" arbitrary: A) auto

lemma length_cancel_ass [simp]: "length (cancel_ass cs b) = length (ass cs)"
  by (simp add: cancel_ass_def)

lemma length_cancel_pol [simp]: "length (cancel_pol cs b) = length (pol cs)"
  by (simp add: cancel_pol_def)

lemma nth_cancel_ass:
  "j < length (ass cs) \<Longrightarrow>
   cancel_ass cs b ! j =
     (if j \<in> (\<lambda>i. lit_var (trail cs ! i)) ` {b..<length (trail cs)} then 2 else ass cs ! j)"
  unfolding cancel_ass_def by (subst nth_fold_upd_const) (auto simp: image_comp)

text \<open>A trail position is below the boundary of level \<open>lev\<close> iff its level
  is at most \<open>lev\<close>.\<close>
lemma below_boundary_iff:
  assumes "W2 cs" "lev < dl cs"
  shows "i < nat (tlim cs ! lev) \<longleftrightarrow> level_at cs i \<le> lev"
proof
  assume i: "i < nat (tlim cs ! lev)"
  have "{k. k < dl cs \<and> nat (tlim cs ! k) \<le> i} \<subseteq> {..<lev}"
  proof
    fix k assume k: "k \<in> {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}"
    show "k \<in> {..<lev}"
    proof (rule ccontr)
      assume "k \<notin> {..<lev}"
      then have "nat (tlim cs ! lev) \<le> nat (tlim cs ! k)" using W2_sorted_le[OF assms(1)] k by simp
      then show False using k i by simp
    qed
  qed
  from card_mono[OF finite_lessThan this] show "level_at cs i \<le> lev" by (simp add: level_at_def)
next
  assume l: "level_at cs i \<le> lev"
  show "i < nat (tlim cs ! lev)"
  proof (rule ccontr)
    assume "\<not> i < nat (tlim cs ! lev)"
    then have "{..lev} \<subseteq> {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}"
      using W2_sorted_le[OF assms(1)] assms(2) by fastforce
    from card_mono[OF _ this] have "Suc lev \<le> level_at cs i" by (simp add: level_at_def)
    then show False using l by simp
  qed
qed

definition wf_except_W7 :: "cst \<Rightarrow> bool" where
  "wf_except_W7 cs \<longleftrightarrow>
     W0 cs \<and> W1 cs \<and> W2 cs \<and> W3 cs \<and> W4 cs \<and> W5 cs \<and> W6 cs \<and> W8 cs \<and> W9 cs \<and> W10 cs \<and> W11 cs"

lemma solver_wf_except_W7: "solver_wf cs \<longleftrightarrow> wf_except_W7 cs \<and> W7 cs"
  by (auto simp: solver_wf_def wf_except_W7_def)

theorem cancel_wf_gen:
  assumes wf: "wf_except_W7 cs" and lev: "lev < dl cs"
    and wq: "ok cs \<Longrightarrow> wl_inv Q cs" and bq: "nat (tlim cs ! lev) \<le> Q"
    and hp: "cancel_heap cs lev H IX"
  shows "solver_wf (cancel cs lev H IX)"
proof -
  have W: "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5 cs" "W6 cs" "W8 cs" "W9 cs" "W10 cs" "W11 cs"
    using wf by (simp_all add: wf_except_W7_def)
  let ?b = "nat (tlim cs ! lev)" and ?M = "trail cs" and ?c = "cancel cs lev H IX"
  let ?D = "(\<lambda>i. lit_var (trail cs ! i)) ` {?b..<length ?M}"
  have bM: "?b \<le> length ?M" using W2_tlim_le[OF W(3) lev] .
  have f: "trail ?c = take ?b ?M" "tlim ?c = take lev (tlim cs)" "qh ?c = ?b"
    "ass ?c = cancel_ass cs ?b" "pol ?c = cancel_pol cs ?b" "hp ?c = H" "hix ?c = IX"
    "nv ?c = nv cs" "failed ?c = failed cs" "ok ?c = ok cs" "rsn ?c = rsn cs" "lvl ?c = lvl cs"
    "dec ?c = dec cs" "seen ?c = seen cs" "act ?c = act cs" "wl ?c = wl cs" "ar ?c = ar cs"
    "cls ?c = cls cs" "lrn ?c = lrn cs" "dirties ?c = dirties cs" "tcap ?c = tcap cs"
    "ctr ?c = ctr cs" "hooks ?c = hooks cs" "asm ?c = asm cs"
    using lev by (simp_all add: cancel_def)
  have dlc: "dl ?c = lev" using f lev by (simp add: dl_def)
  have lens: "length (ass cs) = nv cs" "length (pol cs) = nv cs" "length (lvl cs) = nv cs"
    using W(1) by (simp_all add: W0_def)
  have dist: "distinct (map lit_var ?M)" by (rule W1_distinct[OF W(2)])
  have notD: "lit_var (?M ! i) \<notin> ?D" if "i < ?b" for i
  proof
    assume "lit_var (?M ! i) \<in> ?D"
    then obtain j where "?b \<le> j" "j < length ?M" "lit_var (?M ! j) = lit_var (?M ! i)" by auto
    with distinct_map_nth_inj[OF dist, of j i] that bM show False by simp
  qed
  have vlt: "lit_var x < nv cs" if "x \<in> set ?M" for x using W1_valid[OF W(2) that] by (simp add: valid_lit_def)
  have ass_keep: "cancel_ass cs ?b ! lit_var (?M ! i) = ass cs ! lit_var (?M ! i)" if "i < ?b" for i
    using notD[OF that] vlt[of "?M ! i"] that bM lens by (simp add: nth_cancel_ass)
  have la: "level_at ?c i = level_at cs i" if "i < ?b" for i
  proof -
    have "{k. k < dl ?c \<and> nat (tlim ?c ! k) \<le> i} = {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}"
    proof (intro set_eqI iffI)
      fix k assume "k \<in> {k. k < dl ?c \<and> nat (tlim ?c ! k) \<le> i}"
      then show "k \<in> {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}" using dlc f lev by auto
    next
      fix k assume k: "k \<in> {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}"
      have "k < lev"
      proof (rule ccontr)
        assume "\<not> k < lev"
        then have "?b \<le> nat (tlim cs ! k)" using W2_sorted_le[OF W(3)] k by simp
        then show False using k that by simp
      qed
      then show "k \<in> {k. k < dl ?c \<and> nat (tlim ?c ! k) \<le> i}" using k dlc f by auto
    qed
    then show ?thesis by (simp add: level_at_def)
  qed
  have lvc: "lv ?c = lv cs" using f by (simp add: lv_def fun_eq_iff)
  have lv_le: "lv cs (lit_var (?M ! i)) \<le> lev" if "i < ?b" for i
    using lv_trail[OF W(3), of i] below_boundary_iff[OF W(3) lev, of i] that bM by simp
  have w0: "W0 ?c" using W(1) f dlc lev hp
    by (auto simp: W0_def cancel_heap_def nth_cancel_ass)
  have w1: "W1 ?c"
    unfolding W1_def f
  proof (intro conjI ballI allI impI)
    show "trail_consistent (take ?b ?M)"
      using W1_trail_consistent[OF W(2)]
      by (auto simp: trail_consistent_def take_map[symmetric] dest: in_set_takeD)
  next
    fix l assume "l \<in> set (take ?b ?M)"
    then show "valid_lit (nv cs) l" using W1_valid[OF W(2)] by (auto dest: in_set_takeD)
  next
    fix l assume "l \<in> set (take ?b ?M)"
    then obtain i where i: "i < ?b" "l = ?M ! i" using bM by (auto simp: in_set_conv_nth)
    then show "cancel_ass cs ?b ! lit_var l = (if lit_sign l then 1 else 0)"
      using ass_keep[OF i(1)] W1_ass[OF W(2)] bM by simp
  next
    fix v assume v: "v < nv cs" "cancel_ass cs ?b ! v \<noteq> 2"
    then have "v \<notin> ?D" "ass cs ! v \<noteq> 2" using lens by (simp_all add: nth_cancel_ass split: if_splits)
    moreover from this(2) obtain x where "x \<in> set ?M" "v = lit_var x"
      using W(2) v(1) by (auto simp: W1_def)
    then obtain i where "i < length ?M" "v = lit_var (?M ! i)" by (auto simp: in_set_conv_nth)
    ultimately show "v \<in> lit_var ` set (take ?b ?M)"
      by (metis atLeastLessThan_iff image_eqI not_le_imp_less in_set_conv_nth length_take
                min_absorb2 bM nth_take)
  qed
  have w2: "W2 ?c"
    unfolding W2_def
  proof (intro conjI)
    show "sorted (map nat (tlim ?c))"
      using W(3) f by (simp add: W2_def take_map[symmetric])
  next
    show "\<forall>k<dl ?c. 0 \<le> tlim ?c ! k \<and> nat (tlim ?c ! k) \<le> length (trail ?c)"
      using W(3) f dlc lev bM W2_sorted_le[OF W(3), of _ lev] by (auto simp: W2_def)
  next
    show "\<forall>i<length (trail ?c). lvl ?c ! lit_var (trail ?c ! i) = int (level_at ?c i)"
      using W(3) f la bM by (auto simp: W2_def)
  qed
  have w3: "W3 ?c"
  proof -
    have tl: "tlast ?c = (if lev = 0 then 0 else nat (last (take lev (tlim cs))))"
      using f lev by (auto simp: tlast_def dl_def)
    have "tlast ?c \<le> ?b"
    proof (cases "lev = 0")
      case False
      then have "last (take lev (tlim cs)) = tlim cs ! (lev - 1)"
        using lev by (subst last_conv_nth) (auto simp: dl_def min_def)
      then show ?thesis using tl False W2_sorted_le[OF W(3), of "lev - 1" lev] lev
        by simp
    qed (use tl in simp)
    then show ?thesis using f bM by (simp add: W3_def)
  qed
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have ib: "i < ?b" using f by simp
    have "W4_at cs i" using W(5) ib bM by (simp add: W4_alt)
    moreover have "0 < lv cs (lit_var (?M ! i)) \<Longrightarrow>
        tlim ?c ! (lv cs (lit_var (?M ! i)) - 1) = tlim cs ! (lv cs (lit_var (?M ! i)) - 1)"
      using lv_le[OF ib] f by simp
    moreover have "take i (take ?b ?M) = take i ?M" using ib by (simp add: min_def)
    ultimately show "W4_at ?c i"
      using ib f lvc by (simp add: W4_at_def db_refs_def clits_def cl_def)
  qed
  have w5: "W5 ?c" by (rule W5_cong[of ?c cs, THEN iffD2]) (simp_all add: W(6) f)
  have w6: "W6 ?c" by (rule W6_cong[of ?c cs, THEN iffD2]) (simp_all add: W(7) f)
  have w7: "W7 ?c"
    unfolding W7_def wl_inv_def
  proof (intro impI ballI allI)
    fix r k assume okc: "ok ?c" and r: "r \<in> db_refs ?c" and k: "k < 2"
      and p: "lit_neg (clits ?c r ! k) \<in> set (take (qh ?c) (trail ?c))"
    have cl: "clits ?c = clits cs" "db_refs ?c = db_refs cs" using f by (simp_all add: clits_def cl_def db_refs_def fun_eq_iff)
    have p1: "lit_neg (clits cs r ! k) \<in> set (take ?b ?M)" using p f cl by simp
    then have p2: "lit_neg (clits cs r ! k) \<in> set (take Q ?M)"
      using bq by (meson set_take_subset_set_take subsetD)
    have okcs: "ok cs" and rcs: "r \<in> db_refs cs" using okc r f cl by simp_all
    obtain K where K: "K \<in> set (clits cs r)" "K \<in> set ?M"
      "lv cs (lit_var K) \<le> lv cs (lit_var (clits cs r ! k))"
      using wq[OF okcs] rcs k p2 unfolding wl_inv_def by blast
    from p1 obtain j where j: "j < ?b" "?M ! j = lit_neg (clits cs r ! k)"
      using bM by (auto simp: in_set_conv_nth)
    have lvp: "lv cs (lit_var (clits cs r ! k)) \<le> lev" using lv_le[OF j(1)] j(2) by simp
    obtain i where i: "i < length ?M" "?M ! i = K" using K(2) by (auto simp: in_set_conv_nth)
    have "level_at cs i \<le> lev" using lv_trail[OF W(3) i(1)] i(2) K(3) lvp by simp
    then have "i < ?b" using below_boundary_iff[OF W(3) lev] by simp
    then have "K \<in> set (take ?b ?M)" using i bM by (metis in_set_conv_nth length_take min_absorb2 nth_take)
    then show "\<exists>K\<in>set (clits ?c r). K \<in> set (trail ?c) \<and> lv ?c (lit_var K) \<le> lv ?c (lit_var (clits ?c r ! k))"
      using K f cl lvc by auto
  qed
  have w8: "W8 ?c"
    unfolding W8_def f
  proof (intro conjI allI impI)
    show "length IX = nv cs" using hp W(8) by (simp add: cancel_heap_def W8_def)
    show "heap_keys_ok H IX" using hp by (simp add: cancel_heap_def)
  next
    fix v assume v: "v < nv cs" "cancel_ass cs ?b ! v = 2 \<and> dec cs ! v = 1"
    show "int v \<in> set H"
    proof (cases "v \<in> ?D")
      case True
      then obtain i where "?b \<le> i" "i < length ?M" "v = lit_var (?M ! i)" by auto
      then show ?thesis using hp v by (auto simp: cancel_heap_def)
    next
      case False
      then have "ass cs ! v = 2" using v lens by (simp add: nth_cancel_ass)
      then show ?thesis using W(8) v hp by (auto simp: W8_def cancel_heap_def)
    qed
  qed
  have w9: "W9 ?c" by (rule W9_cong[of ?c cs, THEN iffD2]) (simp_all add: W(9) f)
  have w10: "W10 ?c" by (rule W10_cong[of ?c cs, THEN iffD2]) (simp_all add: W(10) f)
  have w11: "W11 ?c" by (rule W11_cong[of ?c cs, THEN iffD2]) (simp_all add: W(11) f)
  show ?thesis using w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 by (simp add: solver_wf_def)
qed

lemma boundary_le_tlast:
  assumes "W2 cs" "lev < dl cs"
  shows "nat (tlim cs ! lev) \<le> tlast cs"
proof -
  have "tlim cs \<noteq> []" using assms(2) by (auto simp: dl_def)
  then have "tlast cs = nat (tlim cs ! (dl cs - 1))" by (simp add: tlast_def last_conv_nth dl_def)
  then show ?thesis using W2_sorted_le[OF assms(1), of lev "dl cs - 1"] assms(2) by simp
qed

theorem cancel_wf:
  assumes "solver_wf cs" "cancel_heap cs lev H IX"
  shows "solver_wf (cancel cs lev H IX)"
proof (cases "lev < dl cs")
  case True
  note W = solver_wfD[OF assms(1)]
  have "nat (tlim cs ! lev) \<le> qh cs"
    using boundary_le_tlast[OF W(3) True] W(4) by (simp add: W3_def)
  then show ?thesis
    using cancel_wf_gen[OF _ True _ _ assms(2), of "qh cs"] assms(1) W(8)
    by (simp add: solver_wf_except_W7 W7_def)
qed (use assms in \<open>simp add: cancel_noop\<close>)

text \<open>From conflict mode (\<open>CM cs cr qc\<close> of INVARIANTS 2.3: everything but
  W7, \<open>ok\<close>, \<open>tlast \<le> qc\<close>, \<open>wl_inv qc\<close>), backtracking to a lower level
  restores \<open>solver_wf\<close>.\<close>
theorem cancel_wf_CM:
  assumes "wf_except_W7 cs" "tlast cs \<le> qc" "wl_inv qc cs" "lev < dl cs"
    "cancel_heap cs lev H IX"
  shows "solver_wf (cancel cs lev H IX)"
proof -
  have "W2 cs" using assms(1) by (simp add: wf_except_W7_def)
  from boundary_le_tlast[OF this assms(4)] assms(2)
  have "nat (tlim cs ! lev) \<le> qc" by simp
  then show ?thesis using cancel_wf_gen[OF assms(1,4) _ _ assms(5)] assms(3) by blast
qed

theorem cancel_alpha:
  assumes "W2 cs" "lev < dl cs"
  shows "\<alpha> (cancel cs lev H IX) = (\<alpha> cs)\<lparr>trl := take (nat (tlim cs ! lev)) (trail cs)\<rparr>"
proof -
  let ?b = "nat (tlim cs ! lev)"
  have ne: "tlim cs \<noteq> []" using assms(2) by (auto simp: dl_def)
  have r0: "nat (tlim cs ! 0) \<le> ?b" using W2_sorted_le[OF assms(1), of 0 lev] assms(2) by simp
  have "rootlen (cancel cs lev H IX) = nat (tlim cs ! 0)"
    using assms(2) ne W2_tlim_le[OF assms] by (auto simp: rootlen_def cancel_def dl_def min_def)
  then show ?thesis
    using assms(2) ne r0 by (simp add: \<alpha>_def cancel_def rootlen_def clits_def cl_def min_def)
qed

theorem cancel_solver_inv:
  assumes "W2 cs" "solver_inv F0 (\<alpha> cs)"
  shows "solver_inv F0 (\<alpha> (cancel cs lev H IX))"
proof (cases "lev < dl cs")
  case True
  let ?b = "nat (tlim cs ! lev)"
  have ne: "tlim cs \<noteq> []" using True by (auto simp: dl_def)
  have r0: "nat (tlim cs ! 0) \<le> ?b" using W2_sorted_le[OF assms(1), of 0 lev] True by simp
  have "prefix (take (nat (tlim cs ! 0)) (trail cs)) (take ?b (trail cs))"
    using r0 by (metis min_absorb1 take_is_prefix take_take)
  then have "prefix (root (\<alpha> cs)) (take ?b (trail cs))" using ne by (simp add: \<alpha>_def rootlen_def)
  moreover have "prefix (take ?b (trail cs)) (trl (\<alpha> cs))" by (simp add: \<alpha>_def take_is_prefix)
  ultimately show ?thesis
    using inv_backtrack[OF assms(2)] cancel_alpha[OF assms(1) True] by simp
qed (use assms in \<open>simp add: cancel_noop\<close>)

theorem cancel_AINV:
  assumes "W2 cs" "AINV F0 cs"
  shows "AINV F0 (cancel cs lev H IX)"
proof -
  have "ok (cancel cs lev H IX) = ok cs" by (simp add: cancel_def)
  then show ?thesis using assms cancel_solver_inv[OF assms(1)] by (auto simp: AINV_def ainv_def)
qed

lemma cancel_DC: "DC (cancel cs lev H IX) = DC cs"
  by (rule DC_cong) (simp_all add: cancel_def)

theorem cancel_ASM:
  assumes "solver_wf cs" "ASM cs"
  shows "ASM (cancel cs lev H IX)"
proof (cases "lev < dl cs")
  case True
  note W = solver_wfD[OF assms(1)]
  let ?b = "nat (tlim cs ! lev)" and ?M = "trail cs" and ?c = "cancel cs lev H IX"
  have bM: "?b \<le> length ?M" using W2_tlim_le[OF W(3) True] .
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
      using assms(2) f lvc bM by (simp add: ASM_def)
  next
    fix k assume k: "k < min (dl ?c) (length (asm ?c))"
    then have a: "asm cs ! k \<in> set ?M" "lv cs (lit_var (asm cs ! k)) \<le> k + 1"
      using assms(2) f True by (simp_all add: ASM_def)
    from a(1) obtain i where i: "i < length ?M" "?M ! i = asm cs ! k" by (auto simp: in_set_conv_nth)
    have "level_at cs i \<le> lev" using lv_trail[OF W(3) i(1)] i(2) a(2) k f by simp
    then have "i < ?b" using below_boundary_iff[OF W(3) True] by simp
    then have "asm cs ! k \<in> set (take ?b ?M)"
      using i bM by (metis in_set_conv_nth length_take min_absorb2 nth_take)
    then show "asm ?c ! k \<in> set (trail ?c) \<and> lv ?c (lit_var (asm ?c ! k)) \<le> k + 1"
      using a f lvc by simp
  qed
qed (use assms in \<open>simp add: cancel_noop\<close>)

section \<open>Steps that only touch heap, counters, settings, activity or polarity\<close>

lemmas aux_unfolds = wl_inv_def clits_def cl_def lv_def level_at_def tlast_def dl_def db_refs_def

text \<open>Frame lemma: \<open>solver_wf\<close> reads no other field than these (and only
  the lengths of \<open>pol\<close>, \<open>act\<close>, \<open>hix\<close>, three counters); the heap
  conjunct W8 is supplied separately.\<close>
lemma wf_frame:
  assumes wf: "solver_wf cs"
    and e: "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
      "dec cs' = dec cs" "seen cs' = seen cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
      "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs" "tcap cs' = tcap cs"
      "dirties cs' = dirties cs" "wl cs' = wl cs" "ar cs' = ar cs" "cls cs' = cls cs"
      "lrn cs' = lrn cs" "hooks cs' = hooks cs"
      "length (pol cs') = length (pol cs)" "length (act cs') = length (act cs)"
      "length (hix cs') = length (hix cs)"
      "dec_vars (ctr cs') = dec_vars (ctr cs)" "clauses_literals (ctr cs') = clauses_literals (ctr cs)"
      "learnts_literals (ctr cs') = learnts_literals (ctr cs)"
    and w8: "W8 cs'"
  shows "solver_wf cs'"
proof -
  have a: "dl cs' = dl cs" "level_at cs' = level_at cs" "lv cs' = lv cs" "tlast cs' = tlast cs"
    "clits cs' = clits cs" "db_refs cs' = db_refs cs" "cl cs' = cl cs"
    using e by (simp_all add: dl_def level_at_def lv_def tlast_def clits_def cl_def db_refs_def fun_eq_iff)
  have "W0 cs' = W0 cs" by (simp only: W0_def e a)
  moreover have "W1 cs' = W1 cs" by (simp only: W1_def e a)
  moreover have "W2 cs' = W2 cs" by (simp only: W2_def e a)
  moreover have "W3 cs' = W3 cs" by (simp only: W3_def e a)
  moreover have "W4 cs' = W4 cs" by (simp only: W4_def e a)
  moreover have "W5 cs' = W5 cs" by (simp only: W5_def e a)
  moreover have "W6 cs' = W6 cs" by (simp only: W6_def e a)
  moreover have "W7 cs' = W7 cs" by (simp only: W7_def wl_inv_def e a)
  moreover have "W9 cs' = W9 cs" by (simp only: W9_def e a)
  moreover have "W10 cs' = W10 cs" by (simp only: W10_def e a)
  moreover have "W11 cs' = W11 cs" by (simp only: W11_def e a)
  ultimately show ?thesis using w8 wf by (simp add: solver_wf_def)
qed

text \<open>Replacing the order heap by any key set that still covers the
  unassigned decision variables keeps \<open>solver_wf\<close>.\<close>
lemma wf_heap_swap:
  assumes "solver_wf X" "heap_keys_ok H IX" "length IX = length (hix X)"
    and "\<forall>u<nv X. ass X ! u = 2 \<and> dec X ! u = 1 \<longrightarrow> int u \<in> set H"
  shows "solver_wf (X\<lparr>hp := H, hix := IX\<rparr>)"
proof (rule wf_frame[OF assms(1)])
  show "W8 (X\<lparr>hp := H, hix := IX\<rparr>)"
    using solver_wfD(1)[OF assms(1)] assms(2-4) by (simp add: W8_def W0_def)
qed (simp_all add: assms(3))

subsection \<open>3.2.6 \<open>ms_solver_set_polarity\<close>\<close>

definition set_pol :: "cst \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> cst" where
  "set_pol cs v s = cs\<lparr>pol := (pol cs)[v := (if s then 1 else 0)]\<rparr>"

theorem set_pol_wf:
  assumes "solver_wf cs"
  shows "solver_wf (set_pol cs v s)"
  by (rule wf_frame[OF assms]) (use solver_wfD(9)[OF assms] in \<open>simp_all add: set_pol_def W8_def\<close>)

theorem set_pol_alpha: "\<alpha> (set_pol cs v s) = \<alpha> cs"
  by (rule alpha_cong) (simp_all add: set_pol_def)

theorem set_pol_AINV: "AINV F0 (set_pol cs v s) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: set_pol_alpha, simp add: set_pol_def)

lemma set_pol_ASM: "ASM (set_pol cs v s) = ASM cs"
  by (simp add: set_pol_def ASM_def aux_unfolds)

lemma set_pol_DC: "DC (set_pol cs v s) = DC cs"
  by (rule DC_cong) (simp_all add: set_pol_def)

subsection \<open>3.2.14 \<open>ms_solver_var_decay\<close>\<close>

text \<open>\<open>var_inc := var_inc * (1 / var_decay)\<close> by the float unit: an opaque
  new bit pattern \<open>vi\<close>.\<close>
definition decay :: "cst \<Rightarrow> 64 word \<Rightarrow> cst" where
  "decay cs vi = cs\<lparr>cfg := (cfg cs)\<lparr>var_inc := vi\<rparr>\<rparr>"

theorem decay_wf:
  assumes "solver_wf cs"
  shows "solver_wf (decay cs vi)"
  by (rule wf_frame[OF assms]) (use solver_wfD(9)[OF assms] in \<open>simp_all add: decay_def W8_def\<close>)

theorem decay_alpha: "\<alpha> (decay cs vi) = \<alpha> cs"
  by (rule alpha_cong) (simp_all add: decay_def)

theorem decay_AINV: "AINV F0 (decay cs vi) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: decay_alpha, simp add: decay_def)

lemma decay_ASM: "ASM (decay cs vi) = ASM cs"
  by (simp add: decay_def ASM_def aux_unfolds)

lemma decay_DC: "DC (decay cs vi) = DC cs"
  by (rule DC_cong) (simp_all add: decay_def)

subsection \<open>3.2.13 \<open>ms_solver_var_bump\<close>\<close>

text \<open>New activity vector \<open>A\<close> (opaque float bits: one entry increased,
  possibly all rescaled), new \<open>var_inc\<close> \<open>vi\<close> (rescaled or unchanged), and the
  heap after \<open>ms_heap_decrease\<close> (same keys).\<close>
definition bump :: "cst \<Rightarrow> 64 word list \<Rightarrow> 64 word \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> cst" where
  "bump cs A vi H IX = cs\<lparr>act := A, cfg := (cfg cs)\<lparr>var_inc := vi\<rparr>, hp := H, hix := IX\<rparr>"

definition bump_ok :: "cst \<Rightarrow> 64 word list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "bump_ok cs A H IX \<longleftrightarrow>
     length A = length (act cs) \<and> heap_keys_ok H IX \<and> length IX = length (hix cs) \<and>
     set H = set (hp cs)"

theorem bump_wf:
  assumes "solver_wf cs" "bump_ok cs A H IX"
  shows "solver_wf (bump cs A vi H IX)"
proof -
  let ?X = "cs\<lparr>act := A, cfg := (cfg cs)\<lparr>var_inc := vi\<rparr>\<rparr>"
  have "solver_wf ?X"
    by (rule wf_frame[OF assms(1)])
       (use assms(2) solver_wfD(9)[OF assms(1)] in \<open>simp_all add: bump_ok_def W8_def\<close>)
  moreover have "bump cs A vi H IX = ?X\<lparr>hp := H, hix := IX\<rparr>" by (simp add: bump_def)
  moreover have "\<forall>u<nv ?X. ass ?X ! u = 2 \<and> dec ?X ! u = 1 \<longrightarrow> int u \<in> set H"
    using solver_wfD(9)[OF assms(1)] assms(2) by (simp add: W8_def bump_ok_def)
  ultimately show ?thesis using wf_heap_swap assms(2) by (simp add: bump_ok_def)
qed

theorem bump_alpha: "\<alpha> (bump cs A vi H IX) = \<alpha> cs"
  by (rule alpha_cong) (simp_all add: bump_def)

theorem bump_AINV: "AINV F0 (bump cs A vi H IX) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: bump_alpha, simp add: bump_def)

lemma bump_ASM: "ASM (bump cs A vi H IX) = ASM cs"
  by (simp add: bump_def ASM_def aux_unfolds)

lemma bump_DC: "DC (bump cs A vi H IX) = DC cs"
  by (rule DC_cong) (simp_all add: bump_def)

subsection \<open>3.2.7 \<open>ms_solver_set_decision_var\<close>\<close>

text \<open>Lines 186-191: heap insertion when \<open>e\<close> and \<open>v\<close> is absent, the
  \<open>dec_vars\<close> adjustment exactly as the C code tests it, \<open>decision[v] := e\<close>.\<close>
definition set_dec :: "cst \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> cst" where
  "set_dec cs v e H IX =
     cs\<lparr>hp := H, hix := IX, dec := (dec cs)[v := (if e then 1 else 0)],
        ctr := (ctr cs)\<lparr>dec_vars :=
                 (if e \<and> dec cs ! v = 0 then dec_vars (ctr cs) + 1
                  else if \<not> e \<and> dec cs ! v \<noteq> 0 then dec_vars (ctr cs) - 1
                  else dec_vars (ctr cs))\<rparr>\<rparr>"

definition set_dec_heap :: "cst \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "set_dec_heap cs v e H IX \<longleftrightarrow>
     heap_keys_ok H IX \<and> length IX = length (hix cs) \<and>
     (if e then set H = insert (int v) (set (hp cs)) else H = hp cs \<and> IX = hix cs)"

text \<open>Frame lemma for steps that change \<open>dec\<close>, counters and the heap:
  W0, W8 and W10 are supplied.\<close>
lemma wf_frame_dec:
  assumes wf: "solver_wf cs"
    and e: "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
      "seen cs' = seen cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
      "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs"
      "dirties cs' = dirties cs" "wl cs' = wl cs" "ar cs' = ar cs" "cls cs' = cls cs"
      "lrn cs' = lrn cs" "hooks cs' = hooks cs"
    and w: "W0 cs'" "W8 cs'" "W10 cs'"
  shows "solver_wf cs'"
proof -
  have a: "dl cs' = dl cs" "level_at cs' = level_at cs" "lv cs' = lv cs" "tlast cs' = tlast cs"
    "clits cs' = clits cs" "db_refs cs' = db_refs cs" "cl cs' = cl cs"
    using e by (simp_all add: dl_def level_at_def lv_def tlast_def clits_def cl_def db_refs_def fun_eq_iff)
  have "W1 cs' = W1 cs" by (simp only: W1_def e a)
  moreover have "W2 cs' = W2 cs" by (simp only: W2_def e a)
  moreover have "W3 cs' = W3 cs" by (simp only: W3_def e a)
  moreover have "W4 cs' = W4 cs" by (simp only: W4_def e a)
  moreover have "W5 cs' = W5 cs" by (simp only: W5_def e a)
  moreover have "W6 cs' = W6 cs" by (simp only: W6_def e a)
  moreover have "W7 cs' = W7 cs" by (simp only: W7_def wl_inv_def e a)
  moreover have "W9 cs' = W9 cs" by (simp only: W9_def e a)
  moreover have "W11 cs' = W11 cs" by (simp only: W11_def e a)
  ultimately show ?thesis using w wf by (simp add: solver_wf_def)
qed

theorem set_dec_wf:
  assumes wf: "solver_wf cs" and v: "v < nv cs" and h: "set_dec_heap cs v e H IX"
  shows "solver_wf (set_dec cs v e H IX)"
proof (rule wf_frame_dec[OF wf])
  note W = solver_wfD[OF wf]
  let ?c = "set_dec cs v e H IX"
  have lens: "length (dec cs) = nv cs" "length (hix cs) = nv cs" using W(1) by (simp_all add: W0_def)
  show "W0 ?c" using W(1) h v by (auto simp: W0_def set_dec_def set_dec_heap_def nth_list_update dl_def)
  show "W8 ?c"
    unfolding W8_def
  proof (intro conjI allI impI)
    show "length (hix ?c) = nv ?c" "heap_keys_ok (hp ?c) (hix ?c)"
      using h lens by (simp_all add: set_dec_def set_dec_heap_def)
  next
    fix u assume u: "u < nv ?c" "ass ?c ! u = 2 \<and> dec ?c ! u = 1"
    show "int u \<in> set (hp ?c)"
    proof (cases "u = v")
      case True
      then show ?thesis using u h lens by (auto simp: set_dec_def set_dec_heap_def split: if_splits)
    next
      case False
      then have "int u \<in> set (hp cs)" using u W(9) by (simp add: set_dec_def W8_def)
      then show ?thesis using h by (auto simp: set_dec_def set_dec_heap_def split: if_splits)
    qed
  qed
  show "W10 ?c"
  proof -
    let ?S = "{u. u < nv cs \<and> dec cs ! u = 1}"
    have S': "{u. u < nv cs \<and> (dec cs)[v := (if e then 1 else 0)] ! u = 1} =
              (if e then insert v ?S else ?S - {v})"
      using v lens by (auto simp: nth_list_update)
    have d01: "dec cs ! v = 0 \<or> dec cs ! v = 1" using W(1) v by (simp add: W0_def)
    have fin: "finite ?S" by simp
    have dv: "dec_vars (ctr cs) = of_nat (card ?S)" using W(11) by (simp add: W10_def)
    have "dec_vars (ctr ?c) = of_nat (card {u. u < nv ?c \<and> dec ?c ! u = 1})"
    proof (cases e)
      case True
      show ?thesis
      proof (cases "dec cs ! v = 0")
        case True
        then have "v \<notin> ?S" by simp
        then show ?thesis using \<open>e\<close> True dv S' fin by (simp add: set_dec_def)
      next
        case False
        then have "v \<in> ?S" using d01 v by simp
        then show ?thesis using \<open>e\<close> False dv S' by (simp add: set_dec_def insert_absorb)
      qed
    next
      case False
      show ?thesis
      proof (cases "dec cs ! v = 0")
        case True
        then have "v \<notin> ?S" by simp
        then show ?thesis using \<open>\<not> e\<close> True dv S' by (simp add: set_dec_def)
      next
        case dv1: False
        then have vin: "v \<in> ?S" using d01 v by simp
        have c: "card (?S - {v}) = card ?S - 1" "1 \<le> card ?S"
          using card_Diff_singleton[OF vin] card_gt_0_iff[of ?S] fin vin by auto
        have "(of_nat (card ?S - 1) :: 64 word) = of_nat (card ?S) - 1"
          using c(2) by simp
        then show ?thesis using \<open>\<not> e\<close> dv1 dv S' c(1) by (simp add: set_dec_def)
      qed
    qed
    then show ?thesis using W(11) by (simp add: W10_def set_dec_def clits_def cl_def)
  qed
qed (simp_all add: set_dec_def)

theorem set_dec_alpha: "\<alpha> (set_dec cs v e H IX) = \<alpha> cs"
  by (rule alpha_cong) (simp_all add: set_dec_def)

theorem set_dec_AINV: "AINV F0 (set_dec cs v e H IX) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: set_dec_alpha, simp add: set_dec_def)

lemma set_dec_ASM: "ASM (set_dec cs v e H IX) = ASM cs"
  by (simp add: set_dec_def ASM_def aux_unfolds)

text \<open>DC survives \<open>set_decision_var(v, true)\<close>, and \<open>set_decision_var(v,
  false)\<close> only for a variable no original clause mentions (finding A4).\<close>
theorem set_dec_DC:
  assumes "DC cs" "v < length (dec cs)"
    and "e \<or> (\<forall>r\<in>set (cls cs). \<forall>l\<in>set (clits cs r). lit_var l \<noteq> v)"
  shows "DC (set_dec cs v e H IX)"
  using assms by (auto simp: DC_def set_dec_def nth_list_update clits_def cl_def)

subsection \<open>3.2.5 \<open>ms_solver_new_var\<close>\<close>

text \<open>Lines 151-166 (success path up to the \<open>set_decision_var\<close> call):
  \<open>indices\<close> grown with \<open>-1\<close>, two empty clean watch lists, the new entries
  \<open>assigns 2, polarity sign, decision 0, levels 0, seen 0, reasons UNDEF,
  activity a\<close>. Parameters: \<open>a\<close> (0 or the opaque random activity), the new
  trail capacity \<open>tc\<close> (after \<open>ms_vec_reserve\<close>) and the random seed (changed
  by \<open>solver_random\<close> when \<open>rnd_init_act\<close>).\<close>
definition new_var_raw :: "cst \<Rightarrow> bool \<Rightarrow> 64 word \<Rightarrow> nat \<Rightarrow> 64 word \<Rightarrow> cst" where
  "new_var_raw cs s a tc seed =
     cs\<lparr>nv := Suc (nv cs), ass := ass cs @ [2], pol := pol cs @ [if s then 1 else 0],
        dec := dec cs @ [0], seen := seen cs @ [0], lvl := lvl cs @ [0],
        rsn := rsn cs @ [cref_undef], act := act cs @ [a],
        wl := wl cs @ [([], False), ([], False)], hix := hix cs @ [-1], tcap := tc,
        cfg := (cfg cs)\<lparr>random_seed := seed\<rparr>\<rparr>"

text \<open>The whole success path: then \<open>ms_solver_set_decision_var(n, eligible)\<close>.\<close>
definition new_var :: "cst \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> 64 word \<Rightarrow> nat \<Rightarrow> 64 word \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> cst" where
  "new_var cs s e a tc seed H IX = set_dec (new_var_raw cs s a tc seed) (nv cs) e H IX"

text \<open>What the C code guarantees about the parameters on success.\<close>
definition new_var_ok :: "cst \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "new_var_ok cs e tc H IX \<longleftrightarrow>
     Suc (nv cs) \<le> tc \<and> heap_keys_ok H IX \<and> length IX = Suc (length (hix cs)) \<and>
     (if e then set H = insert (int (nv cs)) (set (hp cs)) else H = hp cs \<and> IX = hix cs @ [-1])"

lemma lit_neg_index_lt:
  assumes "valid_lit n l"
  shows "nat (lit_neg l) < 2 * n"
proof -
  have "valid_lit n (lit_neg l)" using assms by (simp add: valid_lit_def lit_ok_def[symmetric])
  then have "0 \<le> lit_neg l" "nat (lit_neg l div 2) < n" by (simp_all add: valid_lit_def lit_var_def)
  then show ?thesis by (simp add: nat_less_iff)
qed

theorem new_var_raw_wf:
  assumes wf: "solver_wf cs" and b: "Suc (nv cs) < (ms_int_max - 1) div 2"
    and tc: "Suc (nv cs) \<le> tc"
  shows "solver_wf (new_var_raw cs s a tc seed)"
proof -
  note W = solver_wfD[OF wf]
  let ?c = "new_var_raw cs s a tc seed" and ?n = "nv cs" and ?M = "trail cs"
  have lens: "length (ass cs) = ?n" "length (pol cs) = ?n" "length (dec cs) = ?n"
    "length (seen cs) = ?n" "length (lvl cs) = ?n" "length (rsn cs) = ?n" "length (act cs) = ?n"
    "length (hix cs) = ?n" "length (wl cs) = 2 * ?n"
    using W(1) by (simp_all add: W0_def)
  have f: "trail ?c = ?M" "tlim ?c = tlim cs" "qh ?c = qh cs" "ar ?c = ar cs" "cls ?c = cls cs"
    "lrn ?c = lrn cs" "ok ?c = ok cs" "nv ?c = Suc ?n" "hp ?c = hp cs" "dirties ?c = dirties cs"
    "hooks ?c = hooks cs" "ctr ?c = ctr cs"
    by (simp_all add: new_var_raw_def)
  have a: "dl ?c = dl cs" "level_at ?c = level_at cs" "tlast ?c = tlast cs"
    "clits ?c = clits cs" "db_refs ?c = db_refs cs" "cl ?c = cl cs"
    by (simp_all add: new_var_raw_def dl_def level_at_def tlast_def clits_def cl_def db_refs_def fun_eq_iff)
  have nth_old: "ass ?c ! u = ass cs ! u" "dec ?c ! u = dec cs ! u" "lvl ?c ! u = lvl cs ! u"
    "rsn ?c ! u = rsn cs ! u" "wl ?c ! u = wl cs ! (u :: nat)" if "u < ?n" for u
    using that lens by (simp_all add: new_var_raw_def nth_append)
  have nth_new: "ass ?c ! ?n = 2" "dec ?c ! ?n = 0"
    using lens by (simp_all add: new_var_raw_def nth_append)
  have tv: "lit_var x < ?n" if "x \<in> set ?M" for x using W1_valid[OF W(2) that] by (simp add: valid_lit_def)
  have lv_old: "lv ?c (lit_var x) = lv cs (lit_var x)" if "lit_var x < ?n" for x
    using nth_old(3)[OF that] by (simp add: lv_def)
  have w0: "W0 ?c" using W(1) b tc lens nth_old nth_new
    by (auto simp: W0_def new_var_raw_def dl_def nth_append less_Suc_eq)
  have w1: "W1 ?c"
    unfolding W1_def f
  proof (intro conjI ballI allI impI)
    show "trail_consistent ?M" by (rule W1_trail_consistent[OF W(2)])
  next
    fix l assume "l \<in> set ?M" then show "valid_lit (Suc ?n) l"
      using W1_valid[OF W(2)] valid_lit_mono by fastforce
  next
    fix l assume l: "l \<in> set ?M"
    then show "ass ?c ! lit_var l = (if lit_sign l then 1 else 0)"
      using nth_old(1)[OF tv[OF l]] W1_ass[OF W(2) l] by simp
  next
    fix v assume v: "v < Suc ?n" "ass ?c ! v \<noteq> 2"
    then have "v < ?n" using nth_new by (metis less_Suc_eq)
    then show "v \<in> lit_var ` set ?M" using v nth_old(1) W(2) by (auto simp: W1_def)
  qed
  have w2: "W2 ?c" using W(3) nth_old(3) tv by (simp add: W2_def a f)
  have w3: "W3 ?c" using W(4) by (simp add: W3_def a f)
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have m: "?M ! i \<in> set ?M" by (simp add: f)
    have "W4_at cs i" using W(5) i by (simp add: W4_alt f)
    then show "W4_at ?c i"
      using nth_old(4)[OF tv[OF m]] lv_old[OF tv[OF m]] by (simp add: W4_at_def a f)
  qed
  have w5: "W5 ?c" using W(6) valid_lit_mono[of ?n _ "Suc ?n"] by (auto simp: W5_def a f)
  have w6: "W6 ?c"
    unfolding W6_def a f
  proof (rule conjI; (rule conjI)?; intro allI impI ballI)
    fix x w assume x: "x < 2 * Suc ?n" and w: "w \<in> set (fst (wl ?c ! x))"
    have "x < 2 * ?n" using x w lens
      by (auto simp: new_var_raw_def nth_append less_Suc_eq numeral_2_eq_2 split: if_splits)
    then show "wref w \<in> arefs (ar cs) \<and> valid_lit (Suc ?n) (wblk w) \<and>
         (alive (ar cs) (wref w) \<longrightarrow>
            int x \<in> {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} \<and>
            wblk w \<in> set (clits cs (wref w))) \<and>
         (\<not> alive (ar cs) (wref w) \<longrightarrow> snd (wl ?c ! x))"
      using W(7) w lens valid_lit_mono[of ?n "wblk w" "Suc ?n"]
      by (auto simp: W6_def new_var_raw_def nth_append)
  next
    fix r k assume r: "r \<in> db_refs cs" and k: "k < (2 :: nat)"
    have "2 \<le> length (clits cs r)" "\<forall>l\<in>set (clits cs r). valid_lit ?n l" using W5_clause[OF W(6) r] by simp_all
    then have "nat (lit_neg (clits cs r ! k)) < 2 * ?n" using k lit_neg_index_lt by simp
    then show "count_list (map wref (fst (wl ?c ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W(7) r k lens by (simp add: W6_def new_var_raw_def nth_append)
  next
    fix x assume x: "x < 2 * Suc ?n" and d: "snd (wl ?c ! x)"
    have "x < 2 * ?n" using x d lens
      by (auto simp: new_var_raw_def nth_append less_Suc_eq numeral_2_eq_2 split: if_splits)
    then show "int x \<in> set (dirties cs)" using W(7) d lens by (auto simp: W6_def new_var_raw_def nth_append)
  qed
  have w7: "W7 ?c"
    unfolding W7_def wl_inv_def a f
  proof (intro impI ballI allI)
    fix r k assume okc: "ok cs" and r: "r \<in> db_refs cs" and k: "k < 2"
      and p: "lit_neg (clits cs r ! k) \<in> set (take (qh cs) ?M)"
    obtain K where K: "K \<in> set (clits cs r)" "K \<in> set ?M"
      "lv cs (lit_var K) \<le> lv cs (lit_var (clits cs r ! k))"
      using W(8) okc r k p unfolding W7_def wl_inv_def by blast
    have "lit_neg (clits cs r ! k) \<in> set ?M" using p by (meson in_set_takeD)
    then have "lv ?c (lit_var (clits cs r ! k)) = lv cs (lit_var (clits cs r ! k))"
      using lv_old tv by (metis lit_var_neg)
    then show "\<exists>K\<in>set (clits cs r). K \<in> set ?M \<and> lv ?c (lit_var K) \<le> lv ?c (lit_var (clits cs r ! k))"
      using K lv_old[OF tv[OF K(2)]] by auto
  qed
  have w8: "W8 ?c"
  proof -
    have hk: "heap_keys_ok (hp cs) (hix cs)" and cov: "\<forall>v<?n. ass cs ! v = 2 \<and> dec cs ! v = 1 \<longrightarrow> int v \<in> set (hp cs)"
      using W(9) by (simp_all add: W8_def)
    have nin: "int ?n \<notin> set (hp cs)" using hk lens by (auto simp: heap_keys_ok_def)
    have "heap_keys_ok (hp cs) (hix cs @ [-1])"
      using hk nin lens
      by (auto simp: heap_keys_ok_def nth_append less_Suc_eq)
    then show ?thesis using cov nth_old nth_new lens
      by (auto simp: W8_def new_var_raw_def less_Suc_eq)
  qed
  have w9: "W9 ?c" using W(10) by (simp add: W9_def new_var_raw_def replicate_append_same)
  have w10: "W10 ?c"
  proof -
    have "{v. v < Suc ?n \<and> dec ?c ! v = 1} = {v. v < ?n \<and> dec cs ! v = 1}"
      using nth_old(2) nth_new by (auto simp: less_Suc_eq)
    then show ?thesis using W(11) by (simp add: W10_def a f)
  qed
  have w11: "W11 ?c" using W(12) by (simp add: W11_def f)
  show ?thesis using w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 by (simp add: solver_wf_def)
qed

theorem new_var_wf:
  assumes "solver_wf cs" "Suc (nv cs) < (ms_int_max - 1) div 2" "new_var_ok cs e tc H IX"
  shows "solver_wf (new_var cs s e a tc seed H IX)"
  unfolding new_var_def
proof (rule set_dec_wf)
  show "solver_wf (new_var_raw cs s a tc seed)"
    using new_var_raw_wf assms by (simp add: new_var_ok_def)
  show "set_dec_heap (new_var_raw cs s a tc seed) (nv cs) e H IX"
    using assms(3) by (simp add: new_var_ok_def set_dec_heap_def new_var_raw_def)
qed (simp add: new_var_raw_def)

theorem new_var_alpha: "\<alpha> (new_var cs s e a tc seed H IX) = \<alpha> cs"
  by (simp add: new_var_def set_dec_alpha, rule alpha_cong) (simp_all add: new_var_raw_def)

theorem new_var_AINV: "AINV F0 (new_var cs s e a tc seed H IX) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: new_var_alpha, simp add: new_var_def set_dec_def new_var_raw_def)

theorem new_var_ASM:
  assumes "solver_wf cs" "ASM cs"
  shows "ASM (new_var cs s e a tc seed H IX)"
proof -
  note W = solver_wfD[OF assms(1)]
  let ?c = "new_var cs s e a tc seed H IX"
  have lens: "length (lvl cs) = nv cs" "length (rsn cs) = nv cs" using W(1) by (simp_all add: W0_def)
  have tv: "lit_var x < nv cs" if "x \<in> set (trail cs)" for x
    using W1_valid[OF W(2) that] by (simp add: valid_lit_def)
  have f: "trail ?c = trail cs" "tlim ?c = tlim cs" "asm ?c = asm cs"
    by (simp_all add: new_var_def set_dec_def new_var_raw_def)
  have o: "lvl ?c ! lit_var x = lvl cs ! lit_var x" "rsn ?c ! lit_var x = rsn cs ! lit_var x"
    if "x \<in> set (trail cs)" for x
    using tv[OF that] lens by (simp_all add: new_var_def set_dec_def new_var_raw_def nth_append)
  have asm_in: "asm cs ! k \<in> set (trail cs)" if "k < min (dl cs) (length (asm cs))" for k
    using assms(2) that by (simp add: ASM_def)
  show ?thesis
    using assms(2) o asm_in unfolding ASM_def lv_def dl_def f by (auto simp: dl_def)
qed

theorem new_var_DC:
  assumes "solver_wf cs" "DC cs"
  shows "DC (new_var cs s e a tc seed H IX)"
proof -
  note W = solver_wfD[OF assms(1)]
  have lens: "length (dec cs) = nv cs" using W(1) by (simp add: W0_def)
  have cv: "lit_var l < nv cs" if "r \<in> set (cls cs)" "l \<in> set (clits cs r)" for r l
    using W5_clause(3)[OF W(6)] that by (auto simp: db_refs_def valid_lit_def)
  show ?thesis
    unfolding new_var_def
  proof (rule set_dec_DC)
    show "DC (new_var_raw cs s a tc seed)"
      using assms(2) cv lens by (auto simp: DC_def new_var_raw_def nth_append clits_def cl_def)
    show "nv cs < length (dec (new_var_raw cs s a tc seed))" using lens by (simp add: new_var_raw_def)
    show "e \<or> (\<forall>r\<in>set (cls (new_var_raw cs s a tc seed)). \<forall>l\<in>set (clits (new_var_raw cs s a tc seed) r). lit_var l \<noteq> nv cs)"
      using cv by (fastforce simp: new_var_raw_def clits_def cl_def)
  qed
qed

subsection \<open>3.2.15 \<open>ms_solver_pick_branch_lit\<close>\<close>

text \<open>Effect: the heap loses keys (\<open>ms_heap_remove_min\<close>), \<open>rnd_decisions\<close> and
  the random seed may change. \<open>pick_heap cs vo H IX\<close>: every removed key is
  assigned, a non-decision variable, or the returned variable \<open>vo\<close>.\<close>
definition pick :: "cst \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> cst" where
  "pick cs H IX rd seed =
     cs\<lparr>hp := H, hix := IX, ctr := (ctr cs)\<lparr>rnd_decisions := rd\<rparr>,
        cfg := (cfg cs)\<lparr>random_seed := seed\<rparr>\<rparr>"

definition pick_heap :: "cst \<Rightarrow> nat option \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "pick_heap cs vo H IX \<longleftrightarrow>
     heap_keys_ok H IX \<and> length IX = length (hix cs) \<and> set H \<subseteq> set (hp cs) \<and>
     (\<forall>u. int u \<in> set (hp cs) - set H \<longrightarrow> ass cs ! u \<noteq> 2 \<or> dec cs ! u = 0 \<or> vo = Some u)"

lemma pick_alpha: "\<alpha> (pick cs H IX rd seed) = \<alpha> cs"
  by (rule alpha_cong) (simp_all add: pick_def)

lemma pick_AINV: "AINV F0 (pick cs H IX rd seed) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: pick_alpha, simp add: pick_def)

lemma pick_ASM: "ASM (pick cs H IX rd seed) = ASM cs"
  by (simp add: pick_def ASM_def aux_unfolds)

lemma pick_DC: "DC (pick cs H IX rd seed) = DC cs"
  by (rule DC_cong) (simp_all add: pick_def)

text \<open>Result \<open>MS_LIT_UNDEF\<close>: the state stays well-formed, and when the heap
  is empty every decision variable is assigned.\<close>
theorem pick_none_wf:
  assumes "solver_wf cs" "pick_heap cs None H IX"
  shows "solver_wf (pick cs H IX rd seed)"
proof -
  have "pick cs H IX rd seed = (cs\<lparr>ctr := (ctr cs)\<lparr>rnd_decisions := rd\<rparr>,
          cfg := (cfg cs)\<lparr>random_seed := seed\<rparr>\<rparr>)\<lparr>hp := H, hix := IX\<rparr>"
    by (simp add: pick_def)
  moreover have "solver_wf (cs\<lparr>ctr := (ctr cs)\<lparr>rnd_decisions := rd\<rparr>, cfg := (cfg cs)\<lparr>random_seed := seed\<rparr>\<rparr>)"
    by (rule wf_frame[OF assms(1)]) (use solver_wfD(9)[OF assms(1)] in \<open>simp_all add: W8_def\<close>)
  moreover have "\<forall>u<nv cs. ass cs ! u = 2 \<and> dec cs ! u = 1 \<longrightarrow> int u \<in> set H"
    using solver_wfD(9)[OF assms(1)] assms(2) by (force simp: W8_def pick_heap_def)
  ultimately show ?thesis using wf_heap_swap assms(2) by (simp add: pick_heap_def)
qed

theorem pick_none_all_assigned:
  assumes "solver_wf cs" "pick_heap cs None [] IX"
  shows "\<forall>v<nv cs. dec cs ! v = 1 \<longrightarrow> assigned cs v"
  using solver_wfD(9)[OF assms(1)] assms(2) by (force simp: W8_def pick_heap_def assigned_def)

text \<open>Result a variable \<open>v\<close>: the C code guarantees \<open>v < nv\<close>, \<open>v\<close> unassigned
  and \<open>dec ! v \<noteq> 0\<close>; the caller (\<open>search_decide\<close>) opens a level and enqueues
  a literal of \<open>v\<close> with reason UNDEF.\<close>
lemma pick_decide_eq:
  "enq (new_level (pick cs H IX rd seed)) l r =
   (enq (new_level (pick cs (hp cs) (hix cs) rd seed)) l r)\<lparr>hp := H, hix := IX\<rparr>"
  by (simp add: enq_def new_level_def pick_def dl_def)

lemma pick_wf_frame:
  assumes "solver_wf cs"
  shows "solver_wf (pick cs (hp cs) (hix cs) rd seed)"
  by (rule wf_frame[OF assms]) (use solver_wfD(9)[OF assms] in \<open>simp_all add: pick_def W8_def\<close>)

theorem decide_pick_wf:
  assumes wf: "solver_wf cs" and ph: "pick_heap cs (Some (lit_var l)) H IX"
    and pre: "enq_pre cs l" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
  shows "solver_wf (enq (new_level (pick cs H IX rd seed)) l cref_undef)"
proof -
  let ?P = "pick cs (hp cs) (hix cs) rd seed"
  let ?X = "enq (new_level ?P) l cref_undef"
  have x1: "solver_wf ?X"
    by (rule decide_wf[OF pick_wf_frame[OF wf]])
       (use q d pre in \<open>simp_all add: pick_def dl_def enq_pre_def assigned_def\<close>)
  have x2: "\<forall>u<nv ?X. ass ?X ! u = 2 \<and> dec ?X ! u = 1 \<longrightarrow> int u \<in> set H"
  proof (intro allI impI)
    fix u assume u: "u < nv ?X" "ass ?X ! u = 2 \<and> dec ?X ! u = 1"
    have "u \<noteq> lit_var l" using u solver_wfD(1)[OF wf]
      by (auto simp: pick_def new_level_def nth_list_update W0_def split: if_splits)
    then have "ass cs ! u = 2" "dec cs ! u = 1" "u < nv cs" using u by (simp_all add: pick_def new_level_def)
    then have "int u \<in> set (hp cs)" using solver_wfD(9)[OF wf] by (simp add: W8_def)
    then show "int u \<in> set H" using ph \<open>u \<noteq> lit_var l\<close> \<open>ass cs ! u = 2\<close> \<open>dec cs ! u = 1\<close>
      by (auto simp: pick_heap_def)
  qed
  have x3: "length IX = length (hix ?X)" using ph by (simp add: pick_heap_def pick_def new_level_def)
  have "heap_keys_ok H IX" using ph by (simp add: pick_heap_def)
  from wf_heap_swap[OF x1 this x3 x2] show ?thesis by (simp only: pick_decide_eq[of cs H IX rd seed l cref_undef])
qed

theorem decide_pick_alpha:
  assumes "W2 cs"
  shows "\<alpha> (enq (new_level (pick cs H IX rd seed)) l cref_undef) = (\<alpha> cs)\<lparr>trl := trl (\<alpha> cs) @ [l]\<rparr>"
proof -
  have "W2 (pick cs H IX rd seed)" using assms by (simp add: W2_def pick_def aux_unfolds)
  then show ?thesis by (simp add: decide_alpha pick_alpha)
qed

theorem decide_pick_AINV:
  assumes "solver_wf cs" "qh cs = length (trail cs)" "dl cs < ms_int_max - 1" "enq_pre cs l"
    "AINV F0 cs"
  shows "AINV F0 (enq (new_level (pick cs H IX rd seed)) l cref_undef)"
proof -
  let ?P = "pick cs (hp cs) (hix cs) rd seed"
  let ?X = "enq (new_level ?P) l cref_undef"
  have "AINV F0 ?P" using assms(5) pick_AINV by simp
  then have "AINV F0 ?X"
    by (intro decide_AINV[OF pick_wf_frame[OF assms(1)]])
       (use assms in \<open>simp_all add: pick_def dl_def enq_pre_def assigned_def\<close>)
  moreover have "AINV F0 (?X\<lparr>hp := H, hix := IX\<rparr>) = AINV F0 ?X"
    by (intro AINV_cong alpha_cong) simp_all
  ultimately show ?thesis by (simp only: pick_decide_eq[of cs H IX rd seed l cref_undef])
qed

theorem decide_pick_ASM:
  assumes "solver_wf cs" "ASM cs" "enq_pre cs l"
    and "dl cs < length (asm cs) \<Longrightarrow> l = asm cs ! dl cs"
  shows "ASM (enq (new_level (pick cs H IX rd seed)) l cref_undef)"
proof -
  let ?P = "pick cs (hp cs) (hix cs) rd seed"
  let ?X = "enq (new_level ?P) l cref_undef"
  have "ASM ?P" using assms(2) pick_ASM by simp
  then have "ASM ?X"
    by (intro decide_ASM[OF pick_wf_frame[OF assms(1)]])
       (use assms in \<open>simp_all add: pick_def dl_def enq_pre_def assigned_def\<close>)
  moreover have "ASM (?X\<lparr>hp := H, hix := IX\<rparr>) = ASM ?X" by (simp add: ASM_def lv_def dl_def)
  ultimately show ?thesis by (simp only: pick_decide_eq[of cs H IX rd seed l cref_undef])
qed

end
