(* Pure (C-free) account of clause input (c/minisat_input.c,
   ms_solver_add_clause; INVARIANTS.md 3.5.5), the instantiation of the
   database-maintenance hypothesis maint_ok of Search_Steps by the effects of
   Maintain_Steps, and an end-to-end pure skeleton: an inductive reachability
   relation over cst (init, add_clause, solve, the search-loop steps, the
   solve exits) whose invariant yields solve_post for every TRUE/FALSE
   result.

   ms_solver_propagate is used through its pure result only: a relation P
   with inp_prop_ok P (exit in PO with qh = |M|, or in conflict mode CM,
   keeping AINV, ASM, DC, tlim, asm and confl). The C proof of propagate
   supplies P.

   This theory imports no AutoCorres theory. *)
theory Input_Steps
  imports Search_Steps Maintain_Steps
begin

section ‹Normalisation of the sorted literal vector (lines 56-68)›

text ‹The loop of lines 58-68 on the sorted vector, with predicates ‹T›
  (value ‹TRUE›) and ‹Fa› (value ‹FALSE›), the variable ‹previous›
  (‹p›, initially ‹MS_LIT_UNDEF.x = -2›; ‹p ^ 1› is ‹lit_neg p›) and
  the kept prefix ‹acc› (‹literals[0..j)›). ‹None›: the early return
  of lines 62-64 (satisfied or tautology); ‹Some K›: the kept literals.›
fun inp_norm :: "(lit ⇒ bool) ⇒ (lit ⇒ bool) ⇒ lit ⇒ lit list ⇒ lit list ⇒ lit list option" where
  "inp_norm T Fa p acc [] = Some acc"
| "inp_norm T Fa p acc (x # xs) =
     (if T x ∨ x = lit_neg p then None
      else if ¬ Fa x ∧ x ≠ p then inp_norm T Fa x (acc @ [x]) xs
      else inp_norm T Fa p acc xs)"

text ‹The C reads values through ‹ms_solver_value› and ‹ms_lbool_equal›;
  on a state with W0 and W1 these are trail membership (L_VAL).›
definition inp_normC :: "cst ⇒ lit list ⇒ lit list option" where
  "inp_normC cs Cs = inp_norm (λl. lbool_eq (lit_value (ass cs) l) 0)
                              (λl. lbool_eq (lit_value (ass cs) l) 1) (-2) [] Cs"

definition inp_normT :: "cst ⇒ lit list ⇒ lit list option" where
  "inp_normT cs Cs = inp_norm (true_lit cs) (false_lit cs) (-2) [] Cs"

lemma inp_norm_cong:
  assumes "∀x∈set xs. (T x ⟷ T' x) ∧ (Fa x ⟷ Fa' x)"
  shows "inp_norm T Fa p acc xs = inp_norm T' Fa' p acc xs"
  using assms by (induction xs arbitrary: p acc) auto

lemma inp_normC_T:
  assumes "W0 cs" "W1 cs" "∀l∈set Cs. valid_lit (nv cs) l"
  shows "inp_normC cs Cs = inp_normT cs Cs"
  unfolding inp_normC_def inp_normT_def
  by (rule inp_norm_cong) (use L_VAL[OF assms(1,2)] assms(3) in blast)

lemma lit_neg_neg_int: "p < 0 ⟹ lit_neg p < 0"
  unfolding lit_neg_def by presburger

lemma lit_var_eq_lt:
  assumes "0 ≤ a" "a < x" "lit_var a = lit_var x"
  shows "x = a + 1 ∧ even a"
proof -
  have "a div 2 = x div 2" using assms by (simp add: lit_var_def)
  then show ?thesis using assms(1,2) by presburger
qed

text ‹Structural facts of the kept list.›
definition inp_acc_ok :: "(lit ⇒ bool) ⇒ (lit ⇒ bool) ⇒ lit ⇒ lit list ⇒ bool" where
  "inp_acc_ok T Fa p acc ⟷
     sorted_wrt (<) acc ∧ distinct (map lit_var acc) ∧ (∀a∈set acc. ¬ T a ∧ ¬ Fa a ∧ 0 ≤ a) ∧
     (acc = [] ⟶ p < 0) ∧ (acc ≠ [] ⟶ p = last acc)"

lemma inp_acc_ok_init: "inp_acc_ok T Fa (-2) []"
  by (simp add: inp_acc_ok_def)

lemma inp_acc_ok_le:
  assumes "inp_acc_ok T Fa p acc" "a ∈ set acc"
  shows "a ≤ p"
proof -
  have "acc ≠ []" using assms(2) by auto
  then have p: "p = last acc" using assms(1) by (simp add: inp_acc_ok_def)
  have s: "sorted_wrt (<) acc" using assms(1) by (simp add: inp_acc_ok_def)
  obtain ys where ys: "acc = ys @ [last acc]" using ‹acc ≠ []› by (metis append_butlast_last_id)
  then have "a ∈ set ys ∨ a = last acc" using assms(2) by (metis rotate1.simps(2) set_ConsD set_rotate1)
  then show ?thesis using s ys p by (metis sorted_wrt_append less_le list.set_intros(1) order_refl)
qed

lemma inp_acc_ok_snoc:
  assumes ok: "inp_acc_ok T Fa p acc" and x: "0 ≤ x" "p ≤ x" "x ≠ p" "x ≠ lit_neg p" "¬ T x" "¬ Fa x"
  shows "inp_acc_ok T Fa x (acc @ [x])"
proof -
  have lt: "a < x" if "a ∈ set acc" for a using inp_acc_ok_le[OF ok that] x(2,3) by simp
  have nv: "lit_var x ∉ lit_var ` set acc"
  proof
    assume "lit_var x ∈ lit_var ` set acc"
    then obtain a where a: "a ∈ set acc" "lit_var a = lit_var x" by auto
    have a0: "0 ≤ a" using ok a(1) by (simp add: inp_acc_ok_def)
    have e: "x = a + 1 ∧ even a" by (rule lit_var_eq_lt[OF a0 lt[OF a(1)] a(2)])
    have "a ≤ p" by (rule inp_acc_ok_le[OF ok a(1)])
    then have "p = a" using e x(2,3) by simp
    then show False using e x(4) by (simp add: lit_neg_def)
  qed
  show ?thesis using ok x lt nv by (auto simp: inp_acc_ok_def sorted_wrt_append)
qed

text ‹Structural result: the kept literals are strictly increasing, have
  distinct variables, are neither true nor false, and come from the input.›
theorem inp_norm_some:
  assumes "inp_norm T Fa p acc xs = Some K" "inp_acc_ok T Fa p acc"
    and "sorted xs" "∀x∈set xs. 0 ≤ x" "∀x∈set xs. p ≤ x"
  shows "inp_acc_ok T Fa (if K = [] then p else last K) K ∧ set K ⊆ set acc ∪ set xs"
  using assms
proof (induction xs arbitrary: p acc)
  case Nil
  then show ?case by (auto simp: inp_acc_ok_def)
next
  case (Cons x xs)
  have nt: "¬ T x" "x ≠ lit_neg p" using Cons.prems(1) by (auto split: if_splits)
  show ?case
  proof (cases "¬ Fa x ∧ x ≠ p")
    case True
    then have e: "inp_norm T Fa x (acc @ [x]) xs = Some K" using Cons.prems(1) nt by simp
    have ok: "inp_acc_ok T Fa x (acc @ [x])"
      by (rule inp_acc_ok_snoc[OF Cons.prems(2)]) (use Cons.prems(4,5) True nt in auto)
    have "∀y∈set xs. x ≤ y" using Cons.prems(3) by simp
    then have IH: "inp_acc_ok T Fa (if K = [] then x else last K) K ∧ set K ⊆ set (acc @ [x]) ∪ set xs"
      using Cons.IH[OF e ok] Cons.prems(3,4) by simp
    have "K ≠ []" using IH Cons.prems(4) by (auto simp: inp_acc_ok_def)
    then show ?thesis using IH by auto
  next
    case False
    then have e: "inp_norm T Fa p acc xs = Some K" using Cons.prems(1) nt by auto
    have "∀y∈set xs. p ≤ y" using Cons.prems(5) by simp
    then show ?thesis using Cons.IH[OF e Cons.prems(2)] Cons.prems(3,4) by auto
  qed
qed

text ‹Semantic result, for any assignment under which ‹T›-literals are
  true and ‹Fa›-literals false. Only the relation between ‹previous›
  and the kept prefix is needed (no sortedness).›
definition inp_prev_ok :: "lit ⇒ lit list ⇒ bool" where
  "inp_prev_ok p acc ⟷ (acc = [] ⟶ p < 0) ∧ (acc ≠ [] ⟶ p ∈ set acc)"

theorem inp_norm_sem:
  assumes hT: "∀x. T x ⟶ lit_true σ x" and hF: "∀x. Fa x ⟶ ¬ lit_true σ x"
    and ok: "inp_prev_ok p acc" and x0: "∀x∈set xs. 0 ≤ x"
  shows "(inp_norm T Fa p acc xs = None ⟶ clause_true σ (acc @ xs)) ∧
         (inp_norm T Fa p acc xs = Some K ⟶ (clause_true σ (acc @ xs) ⟷ clause_true σ K))"
  using ok x0
proof (induction xs arbitrary: p acc)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have x0: "0 ≤ x" "∀y∈set xs. 0 ≤ y" using Cons.prems(2) by simp_all
  have pin: "p ∈ set acc" if "x = lit_neg p ∨ x = p"
  proof -
    have "acc ≠ []"
    proof
      assume "acc = []"
      then have "p < 0" using Cons.prems(1) by (simp add: inp_prev_ok_def)
      then show False using that x0(1) lit_neg_neg_int by fastforce
    qed
    then show ?thesis using Cons.prems(1) by (simp add: inp_prev_ok_def)
  qed
  show ?case
  proof (cases "T x ∨ x = lit_neg p")
    case True
    have "clause_true σ (acc @ x # xs)"
      using True
    proof
      assume "T x" then show ?thesis using hT by (auto simp: clause_true_def)
    next
      assume n: "x = lit_neg p"
      then have "p ∈ set acc" using pin by simp
      then show ?thesis using n by (cases "lit_true σ p") (auto simp: clause_true_def)
    qed
    then show ?thesis using True by simp
  next
    case nT: False
    show ?thesis
    proof (cases "¬ Fa x ∧ x ≠ p")
      case True
      have ok': "inp_prev_ok x (acc @ [x])" by (simp add: inp_prev_ok_def)
      show ?thesis using Cons.IH[OF ok' x0(2)] nT True by simp
    next
      case False
      have "clause_true σ (acc @ x # xs) ⟷ clause_true σ (acc @ xs)"
      proof (cases "Fa x")
        case True then show ?thesis using hF by (auto simp: clause_true_def)
      next
        case False
        then have "x = p" using ‹¬ (¬ Fa x ∧ x ≠ p)› by simp
        then show ?thesis using pin by (auto simp: clause_true_def)
      qed
      moreover have "inp_norm T Fa p acc (x # xs) = inp_norm T Fa p acc xs" using nT False by auto
      ultimately show ?thesis using Cons.IH[OF Cons.prems(1) x0(2)] by simp
    qed
  qed
qed

text \<open>The input conditions established by lines 48-55: literal range check
  and the sort (a permutation that is sorted, finding: \<open>int\<close> comparison).\<close>
definition inp_in :: "cst \<Rightarrow> lit list \<Rightarrow> lit list \<Rightarrow> bool" where
  "inp_in cs C Cs \<longleftrightarrow> (\<forall>l\<in>set C. valid_lit (nv cs) l) \<and> mset Cs = mset C \<and> sorted Cs"

lemma inp_in_Cs:
  assumes "inp_in cs C Cs"
  shows "set Cs = set C" "\<forall>l\<in>set Cs. valid_lit (nv cs) l" "\<forall>l\<in>set Cs. 0 \<le> l" "sorted Cs"
    "\<And>\<sigma>. clause_true \<sigma> Cs \<longleftrightarrow> clause_true \<sigma> C"
proof -
  show s: "set Cs = set C" using assms by (metis inp_in_def set_mset_mset)
  show v: "\<forall>l\<in>set Cs. valid_lit (nv cs) l" using assms s by (simp add: inp_in_def)
  then show "\<forall>l\<in>set Cs. 0 \<le> l" by (simp add: valid_lit_def)
  show "sorted Cs" using assms by (simp add: inp_in_def)
  show "\<And>\<sigma>. clause_true \<sigma> Cs \<longleftrightarrow> clause_true \<sigma> C" using s by (simp add: clause_true_def)
qed

text \<open>The normalisation lemma of INVARIANTS 3.5.5 (\<open>norm\<close>).\<close>
theorem inp_normT_props:
  assumes W0: "W0 cs" and W1: "W1 cs" and inp: "inp_in cs C Cs"
  shows "inp_normT cs Cs = None \<Longrightarrow> \<forall>\<sigma>. extends \<sigma> (trail cs) \<longrightarrow> clause_true \<sigma> C"
    "inp_normT cs Cs = Some K \<Longrightarrow> \<forall>\<sigma>. extends \<sigma> (trail cs) \<longrightarrow> (clause_true \<sigma> C \<longleftrightarrow> clause_true \<sigma> K)"
    "inp_normT cs Cs = Some K \<Longrightarrow> distinct (map lit_var K) \<and> sorted_wrt (<) K \<and> set K \<subseteq> set C \<and>
       (\<forall>l\<in>set K. valid_lit (nv cs) l \<and> \<not> true_lit cs l \<and> \<not> false_lit cs l)"
proof -
  note I = inp_in_Cs[OF inp]
  have sem: "(inp_normT cs Cs = None \<longrightarrow> clause_true \<sigma> Cs) \<and>
             (inp_normT cs Cs = Some K \<longrightarrow> (clause_true \<sigma> Cs \<longleftrightarrow> clause_true \<sigma> K))"
    if "extends \<sigma> (trail cs)" for \<sigma>
  proof -
    have hT: "\<forall>x. true_lit cs x \<longrightarrow> lit_true \<sigma> x" using that by (auto simp: extends_def true_lit_def)
    have hF: "\<forall>x. false_lit cs x \<longrightarrow> \<not> lit_true \<sigma> x"
      using that by (auto simp: extends_def false_lit_def dest!: bspec)
    have "inp_prev_ok (-2) []" by (simp add: inp_prev_ok_def)
    from inp_norm_sem[OF hT hF this I(3), of K] show ?thesis by (simp add: inp_normT_def)
  qed
  show "inp_normT cs Cs = None \<Longrightarrow> \<forall>\<sigma>. extends \<sigma> (trail cs) \<longrightarrow> clause_true \<sigma> C"
    using sem I(5) by blast
  show "inp_normT cs Cs = Some K \<Longrightarrow> \<forall>\<sigma>. extends \<sigma> (trail cs) \<longrightarrow> (clause_true \<sigma> C \<longleftrightarrow> clause_true \<sigma> K)"
    using sem I(5) by blast
  assume e: "inp_normT cs Cs = Some K"
  have "\<forall>x\<in>set Cs. -2 \<le> x" using I(3) by force
  then have st: "inp_acc_ok (true_lit cs) (false_lit cs) (if K = [] then -2 else last K) K \<and> set K \<subseteq> set Cs"
    using inp_norm_some[OF e[unfolded inp_normT_def] inp_acc_ok_init I(4,3)] by simp
  then show "distinct (map lit_var K) \<and> sorted_wrt (<) K \<and> set K \<subseteq> set C \<and>
       (\<forall>l\<in>set K. valid_lit (nv cs) l \<and> \<not> true_lit cs l \<and> \<not> false_lit cs l)"
    using I(1,2) by (auto simp: inp_acc_ok_def)
qed

section \<open>The pure result of \<open>ms_solver_propagate\<close>\<close>

text \<open>A relation \<open>P\<close> between the entry and the exit state of
  \<open>ms_solver_propagate\<close>: exit with complete propagation (\<open>PO\<close>, the
  BCP_Steps outer-loop invariant, with \<open>qh = |M|\<close>; then \<open>srch_prop_exit\<close>
  gives \<open>solver_wf\<close>) or in conflict mode \<open>CM\<close>; every propagation step
  keeps \<open>AINV\<close> for every formula, \<open>ASM\<close>, \<open>DC\<close>, the decision levels,
  the assumptions and the conflict vector (PF_* of Search_Steps). The C proof
  of propagate (loop composition of the BCP_Steps steps) supplies this.\<close>
definition inp_prop_ok :: "(cst \<Rightarrow> cst \<Rightarrow> bool) \<Rightarrow> bool" where
  "inp_prop_ok P \<longleftrightarrow>
     (\<forall>c c'. P c c' \<longrightarrow> solver_wf c \<longrightarrow> ok c \<longrightarrow>
        (\<forall>F0. AINV F0 c \<longrightarrow> AINV F0 c') \<and> (ASM c \<longrightarrow> ASM c') \<and> (DC c \<longrightarrow> DC c') \<and>
        tlim c' = tlim c \<and> asm c' = asm c \<and> confl c' = confl c \<and>
        ((PO c' \<and> qh c' = length (trail c')) \<or> (\<exists>cr qc. CM c' cr qc)))"

lemma inp_propD:
  assumes "inp_prop_ok P" "P c c'" "solver_wf c" "ok c"
  shows "AINV F0 c \<Longrightarrow> AINV F0 c'" "ASM c \<Longrightarrow> ASM c'" "DC c \<Longrightarrow> DC c'"
    "tlim c' = tlim c" "asm c' = asm c" "confl c' = confl c"
    "(PO c' \<and> qh c' = length (trail c')) \<or> (\<exists>cr qc. CM c' cr qc)"
  using assms unfolding inp_prop_ok_def by blast+

text \<open>Exit without conflict: \<open>SL\<close>-type facts.\<close>
lemma inp_prop_PO:
  assumes "PO c'" "qh c' = length (trail c')"
  shows "solver_wf c'" "ok c'"
  using PO_exit[OF assms] assms(1) by (simp_all add: PO_def)

text \<open>Exit with a conflict at level 0: setting \<open>ok := false\<close> gives a
  well-formed state, and the formula is unsatisfiable.\<close>
lemma inp_prop_CM0:
  assumes "CM c' cr qc" "tlim c' = []" "AINV F0 c'"
  shows "solver_wf (c'\<lparr>ok := False\<rparr>)" "\<not> satisfiable F0" "AINV F0 (c'\<lparr>ok := False\<rparr>)"
proof -
  note C = CMD[OF assms(1)]
  show "solver_wf (c'\<lparr>ok := False\<rparr>)" by (rule wf_set_not_ok[OF C(1)])
  show u: "\<not> satisfiable F0" by (rule unsat_level0_conflict[OF assms(3) C(3,4) assms(2) C(5)])
  show "AINV F0 (c'\<lparr>ok := False\<rparr>)" using u by (simp add: AINV_def ainv_def)
qed

section \<open>\<open>ms_solver_add_clause\<close> (lines 48-86)\<close>

text \<open>Allocation of an original clause (\<open>learnt = false\<close>), cf.
  \<open>alloc_ok\<close> of Search_Steps.\<close>
definition inp_alloc_ok :: "arena_abs \<Rightarrow> arena_abs \<Rightarrow> 32 word \<Rightarrow> lit list \<Rightarrow> bool" where
  "inp_alloc_ok A A' r K \<longleftrightarrow>
     arena_wf A' \<and> a_xfield A' = a_xfield A \<and> r \<notin> arefs A \<and> arefs A' = insert r (arefs A) \<and>
     (\<forall>r'\<in>arefs A. aclause A' r' = aclause A r' \<and> alive A' r' = alive A r') \<and>
     alive A' r \<and> c_lits (aclause A' r) = K \<and> \<not> c_learnt (aclause A' r) \<and> c_mark (aclause A' r) = 0 \<and>
     (\<forall>s\<in>set (a_slots A'). s \<in> set (a_slots A) \<or> s = a_slots A' ! aidx A' r)"

definition inp_push :: "cst \<Rightarrow> arena_abs \<Rightarrow> 32 word \<Rightarrow> cst" where
  "inp_push cs A' r = cs\<lparr>ar := A', cls := cls cs @ [r]\<rparr>"

lemma inp_push_sel [simp]:
  "ar (inp_push cs A' r) = A'" "cls (inp_push cs A' r) = cls cs @ [r]"
  "lrn (inp_push cs A' r) = lrn cs" "trail (inp_push cs A' r) = trail cs"
  "tlim (inp_push cs A' r) = tlim cs" "lvl (inp_push cs A' r) = lvl cs" "rsn (inp_push cs A' r) = rsn cs"
  "ass (inp_push cs A' r) = ass cs" "nv (inp_push cs A' r) = nv cs" "qh (inp_push cs A' r) = qh cs"
  "ok (inp_push cs A' r) = ok cs" "dec (inp_push cs A' r) = dec cs" "wl (inp_push cs A' r) = wl cs"
  "dirties (inp_push cs A' r) = dirties cs" "asm (inp_push cs A' r) = asm cs"
  "confl (inp_push cs A' r) = confl cs" "seen (inp_push cs A' r) = seen cs"
  "dl (inp_push cs A' r) = dl cs" "lv (inp_push cs A' r) = lv cs"
  "db_refs (inp_push cs A' r) = insert r (db_refs cs)"
  by (auto simp: inp_push_def dl_def lv_def db_refs_def fun_eq_iff)

lemma inp_alloc_facts:
  assumes W5: "W5 cs" and al: "inp_alloc_ok (ar cs) A' r K"
  shows "r \<notin> db_refs cs"
    "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> cl (inp_push cs A' r) r' = cl cs r'"
    "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> clits (inp_push cs A' r) r' = clits cs r'"
    "\<And>r'. r' \<in> arefs (ar cs) \<Longrightarrow> alive A' r' = alive (ar cs) r'"
    "clits (inp_push cs A' r) r = K" "\<not> c_learnt (cl (inp_push cs A' r) r)"
    "c_mark (cl (inp_push cs A' r) r) = 0"
  using al W5_db_arefs[OF W5] by (auto simp: inp_alloc_ok_def cl_def clits_def)

lemma inp_push_alpha:
  assumes W5: "W5 cs" and al: "inp_alloc_ok (ar cs) A' r K"
  shows "\<alpha> (inp_push cs A' r) = (\<alpha> cs)\<lparr>orig := orig (\<alpha> cs) @ [K]\<rparr>"
proof -
  note F = inp_alloc_facts[OF W5 al]
  have "map (clits (inp_push cs A' r)) (cls cs) = map (clits cs) (cls cs)"
    "map (clits (inp_push cs A' r)) (lrn cs) = map (clits cs) (lrn cs)"
    using F(3) W5_db_arefs[OF W5] by (auto simp: db_refs_def)
  then show ?thesis using F(5) by (simp add: \<alpha>_def rootlen_def)
qed

lemma inp_push_drop:
  assumes "r \<notin> db_refs cs"
  shows "drop_refs {r} (inp_push cs A' r) = cs\<lparr>ar := A'\<rparr>"
proof -
  have "filter (\<lambda>r'. r' \<notin> {r}) (cls cs) = cls cs" "filter (\<lambda>r'. r' \<notin> {r}) (lrn cs) = lrn cs"
    using assms by (auto simp: db_refs_def intro: filter_True)
  then show ?thesis by (simp add: drop_refs_def inp_push_def)
qed

theorem inp_push_attach_pre:
  assumes wf: "solver_wf cs" and al: "inp_alloc_ok (ar cs) A' r K"
    and K: "2 \<le> length K" "distinct (map lit_var K)" "\<forall>l\<in>set K. valid_lit (nv cs) l"
  shows "attach_pre (inp_push cs A' r) r"
proof -
  note W = solver_wfD[OF wf]
  note F = inp_alloc_facts[OF W(6) al]
  let ?c = "inp_push cs A' r" and ?d = "cs\<lparr>ar := A'\<rparr>"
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
    using al nx by (simp_all add: inp_alloc_ok_def)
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
      using lc F(2,6) dba by (auto simp: db_refs_def)
    show "\<forall>r'\<in>set (lrn ?c). c_learnt (cl ?c r')"
      using ll F(2) dba by (auto simp: db_refs_def)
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
  have drop: "drop_refs {r} ?c = ?d" by (rule inp_push_drop[OF F(1)])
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
    using P6 al by (auto simp: inp_alloc_ok_def)
  have W10c: "W10 (drop_refs {r} ?c)"
  proof -
    have "(\<Sum>r'\<in>set (cls cs). length (clits ?d r')) = (\<Sum>r'\<in>set (cls cs). length (clits cs r'))"
      "(\<Sum>r'\<in>set (lrn cs). length (clits ?d r')) = (\<Sum>r'\<in>set (lrn cs). length (clits cs r'))"
      using c0 dba by (auto simp: db_refs_def intro!: sum.cong)
    then show ?thesis using W(11) unfolding drop by (simp add: W10_def)
  qed
  have "W0 ?c" using W(1) W0_cong[of ?c cs] by (simp add: inp_push_def)
  moreover have "W1 ?c" using W(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using W(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using W(4) W3_cong[of ?c cs] by simp
  moreover have "W8 ?c" using W(9) by (simp add: W8_def inp_push_def)
  moreover have "W9 ?c" using W(10) by (simp add: W9_def)
  moreover have "W11 ?c" using W(12) by (simp add: W11_def inp_push_def)
  ultimately show ?thesis using W4c W5c W6c nw W10c by (simp add: attach_pre_def)
qed

text \<open>W7 for the pushed clause: its literals are unassigned, so no
  watched literal is false.\<close>
lemma inp_push_wl_inv:
  assumes W5: "W5 cs" and al: "inp_alloc_ok (ar cs) A' r K" and two: "2 \<le> length K"
    and un: "\<forall>l\<in>set K. lit_neg l \<notin> set (trail cs)" and wi: "wl_inv Q cs"
  shows "wl_inv Q (inp_push cs A' r)"
  unfolding wl_inv_def
proof (intro ballI allI impI)
  note F = inp_alloc_facts[OF W5 al]
  let ?c = "inp_push cs A' r"
  fix r' k assume r': "r' \<in> db_refs ?c" and k: "k < (2::nat)"
    and f: "lit_neg (clits ?c r' ! k) \<in> set (take Q (trail ?c))"
  show "\<exists>K'\<in>set (clits ?c r'). K' \<in> set (trail ?c) \<and> lv ?c (lit_var K') \<le> lv ?c (lit_var (clits ?c r' ! k))"
  proof (cases "r' = r")
    case True
    then have "clits ?c r' ! k \<in> set K" using F(5) k two by simp
    then show ?thesis using f un by (auto dest: in_set_takeD)
  next
    case False
    then have r1: "r' \<in> db_refs cs" using r' by simp
    then have e: "clits ?c r' = clits cs r'" using F(3) W5_db_arefs[OF W5] by blast
    show ?thesis using wi r1 k f unfolding e wl_inv_def by simp
  qed
qed

text \<open>The generalisation of \<open>inv_add_unit\<close> to an input clause \<open>C\<close>
  that is equivalent to the unit \<open>[l]\<close> on the root (L-UNIT after
  normalisation).\<close>
lemma inp_inv_add_unit:
  assumes inv: "solver_inv F0 S" and rt: "trl S = root S" and lok: "lit_ok l" and vn: "val (trl S) l = None"
    and ag: "\<forall>\<sigma>. extends \<sigma> (root S) \<longrightarrow> clause_true \<sigma> C \<longleftrightarrow> lit_true \<sigma> l"
  shows "solver_inv (F0 @ [C]) (S\<lparr>root := root S @ [l], trl := trl S @ [l]\<rparr>)"
proof -
  let ?S1 = "S\<lparr>orig := orig S @ [[l]]\<rparr>"
  have 1: "solver_inv (F0 @ [C]) ?S1"
    by (rule inv_add_clause[OF inv]) (use ag in simp)
  have ent: "F0 @ [C] \<Turnstile>c [l]"
    unfolding entails_def
  proof (intro allI impI)
    fix \<sigma> assume m: "models \<sigma> (F0 @ [C])"
    then have "extends \<sigma> (root S)" using inv by (simp add: solver_inv_def)
    then show "clause_true \<sigma> [l]" using m ag by simp
  qed
  have 2: "solver_inv (F0 @ [C]) (?S1\<lparr>root := root ?S1 @ [l], trl := trl ?S1 @ [l]\<rparr>)"
    by (rule inv_root_enqueue[OF 1]) (use rt ent lok vn in simp_all)
  have "solver_inv (F0 @ [C]) ((?S1\<lparr>root := root ?S1 @ [l], trl := trl ?S1 @ [l]\<rparr>)\<lparr>orig := orig S\<rparr>)"
    by (rule inv_remove_satisfied[OF 2]) auto
  then show ?thesis by simp
qed

text \<open>The C behaviour of \<open>ms_solver_add_clause\<close> on a well-formed
  level-0 state, for the normal (non-FAIL) outcomes. \<open>C\<close> is the input
  clause (the vector's contents on entry), \<open>Cs\<close> the vector after
  \<open>literal_sort\<close>. The literal vector itself is not part of \<open>cst\<close> unless
  it is \<open>add_tmp\<close>; its final contents (D7) are covered by
  \<open>inp_API_addtmp\<close> below. Propagation is the relation \<open>P\<close>.\<close>
inductive inp_add :: "(cst \<Rightarrow> cst \<Rightarrow> bool) \<Rightarrow> cst \<Rightarrow> lit list \<Rightarrow> cst \<Rightarrow> bool" for P where
  not_ok: "\<not> ok cs \<Longrightarrow> inp_add P cs C cs"
| sat: "ok cs \<Longrightarrow> inp_in cs C Cs \<Longrightarrow> inp_normC cs Cs = None \<Longrightarrow> inp_add P cs C cs"
| empty: "ok cs \<Longrightarrow> inp_in cs C Cs \<Longrightarrow> inp_normC cs Cs = Some [] \<Longrightarrow> inp_add P cs C (cs\<lparr>ok := False\<rparr>)"
| unit: "ok cs \<Longrightarrow> inp_in cs C Cs \<Longrightarrow> inp_normC cs Cs = Some [l] \<Longrightarrow> P (enq cs l cref_undef) c' \<Longrightarrow>
         PO c' \<Longrightarrow> qh c' = length (trail c') \<Longrightarrow> inp_add P cs C c'"
| unit_confl: "ok cs \<Longrightarrow> inp_in cs C Cs \<Longrightarrow> inp_normC cs Cs = Some [l] \<Longrightarrow> P (enq cs l cref_undef) c' \<Longrightarrow>
         CM c' cr qc \<Longrightarrow> inp_add P cs C (c'\<lparr>ok := False\<rparr>)"
| long: "ok cs \<Longrightarrow> inp_in cs C Cs \<Longrightarrow> inp_normC cs Cs = Some K \<Longrightarrow> 2 \<le> length K \<Longrightarrow>
         inp_alloc_ok (ar cs) A' r K \<Longrightarrow> inp_add P cs C (attach_eff (inp_push cs A' r) r)"

lemma inp_APID:
  assumes "API F0 cs"
  shows "solver_wf cs" "tlim cs = []" "ok cs \<Longrightarrow> qh cs = length (trail cs)" "AINV F0 cs" "DC cs"
    "dl cs = 0" "ok cs \<Longrightarrow> solver_inv F0 (\<alpha> cs)" "root (\<alpha> cs) = trail cs"
  using assms by (simp_all add: API_def dl_def AINV_def ainv_def) (simp add: API_def \<alpha>_def rootlen_def)

text \<open>\<open>add_tmp\<close> (scratch vector of the API wrappers) is read by none of the
  invariants.\<close>
lemma inp_API_addtmp: "API F0 (cs\<lparr>addtmp := X\<rparr>) = API F0 cs"
proof -
  have "solver_wf (cs\<lparr>addtmp := X\<rparr>) = solver_wf cs"
    by (simp add: solver_wf_def W0_def W1_def W2_def W3_def W4_def W5_def W6_def W7_def W8_def W9_def
        W10_def W11_def aux_unfolds alive_def tpos_def)
  moreover have "\<alpha> (cs\<lparr>addtmp := X\<rparr>) = \<alpha> cs" by (simp add: \<alpha>_def rootlen_def clits_def cl_def)
  ultimately show ?thesis by (simp add: API_def AINV_def DC_def clits_def cl_def)
qed

lemma inp_normC_eq:
  assumes "API F0 cs" "inp_in cs C Cs"
  shows "inp_normC cs Cs = inp_normT cs Cs"
  using inp_normC_T[OF solver_wfD(1,2)[OF inp_APID(1)[OF assms(1)]] inp_in_Cs(2)[OF assms(2)]] .

theorem inp_add_not_ok:
  assumes "API F0 cs" "\<not> ok cs"
  shows "API (F0 @ [C]) cs"
  using assms unsat_not_ok(1)[OF inp_APID(4)[OF assms(1)] assms(2)] unsat_append
  by (simp add: API_def AINV_def ainv_def)

theorem inp_add_sat:
  assumes api: "API F0 cs" and okc: "ok cs" and inp: "inp_in cs C Cs" and n: "inp_normC cs Cs = None"
  shows "API (F0 @ [C]) cs"
proof -
  note A = inp_APID[OF api]
  have n': "inp_normT cs Cs = None" using n inp_normC_eq[OF api inp] by simp
  have ag: "\<forall>\<sigma>. extends \<sigma> (root (\<alpha> cs)) \<longrightarrow> clause_true \<sigma> C \<longleftrightarrow> models \<sigma> []"
    using inp_normT_props(1)[OF solver_wfD(1,2)[OF A(1)] inp n'] A(8) by simp
  have "solver_inv (F0 @ [C]) ((\<alpha> cs)\<lparr>orig := orig (\<alpha> cs) @ []\<rparr>)" by (rule inv_add_clause[OF A(7)[OF okc] ag])
  then show ?thesis using A okc by (simp add: API_def AINV_def ainv_def)
qed

theorem inp_add_empty:
  assumes api: "API F0 cs" and okc: "ok cs" and inp: "inp_in cs C Cs" and n: "inp_normC cs Cs = Some []"
  shows "API (F0 @ [C]) (cs\<lparr>ok := False\<rparr>)" "\<not> satisfiable (F0 @ [C])"
proof -
  note A = inp_APID[OF api]
  have n': "inp_normT cs Cs = Some []" using n inp_normC_eq[OF api inp] by simp
  have ag: "\<forall>\<sigma>. extends \<sigma> (trail cs) \<longrightarrow> \<not> clause_true \<sigma> C"
    using inp_normT_props(2)[OF solver_wfD(1,2)[OF A(1)] inp n'] by simp
  show u: "\<not> satisfiable (F0 @ [C])"
  proof
    assume "satisfiable (F0 @ [C])"
    then obtain \<sigma> where m: "models \<sigma> F0" "clause_true \<sigma> C" by (auto simp: satisfiable_def)
    then have "extends \<sigma> (root (\<alpha> cs))" using A(7)[OF okc] by (simp add: solver_inv_def)
    then show False using ag m(2) A(8) by simp
  qed
  have wf: "solver_wf (cs\<lparr>ok := False\<rparr>)" using wf_set_not_ok A(1) solver_wf_m7_iff by blast
  show "API (F0 @ [C]) (cs\<lparr>ok := False\<rparr>)"
    using wf u A by (simp add: API_def AINV_def ainv_def DC_def clits_def cl_def)
qed

text \<open>The state after the root-level enqueue of the unit (line 73).\<close>
theorem inp_add_unit_entry:
  assumes api: "API F0 cs" and okc: "ok cs" and inp: "inp_in cs C Cs" and n: "inp_normC cs Cs = Some [l]"
  shows "solver_wf (enq cs l cref_undef)" "ok (enq cs l cref_undef)" "AINV (F0 @ [C]) (enq cs l cref_undef)"
    "DC (enq cs l cref_undef)" "tlim (enq cs l cref_undef) = []"
proof -
  note A = inp_APID[OF api] and W = solver_wfD[OF inp_APID(1)[OF api]]
  have n': "inp_normT cs Cs = Some [l]" using n inp_normC_eq[OF api inp] by simp
  note N = inp_normT_props[OF W(1,2) inp]
  have lf: "valid_lit (nv cs) l" "\<not> true_lit cs l" "\<not> false_lit cs l" using N(3)[OF n'] by simp_all
  have pre: "enq_pre cs l" using assigned_lit_cases[OF W(1,2) lf(1)] lf by (simp add: enq_pre_def)
  have ro: "reason_ok cs l cref_undef" using A(6) by (simp add: reason_ok_def)
  show "solver_wf (enq cs l cref_undef)" by (rule enq_wf[OF A(1) pre ro])
  show "ok (enq cs l cref_undef)" using okc by simp
  show "DC (enq cs l cref_undef)" using A(5) enq_DC by simp
  show "tlim (enq cs l cref_undef) = []" using A(2) by simp
  have lok: "lit_ok l" using lf(1) by (rule valid_lit_ok)
  have ag: "\<forall>\<sigma>. extends \<sigma> (root (\<alpha> cs)) \<longrightarrow> clause_true \<sigma> C \<longleftrightarrow> lit_true \<sigma> l"
    using N(2)[OF n'] A(8) by simp
  have "solver_inv (F0 @ [C]) ((\<alpha> cs)\<lparr>root := root (\<alpha> cs) @ [l], trl := trl (\<alpha> cs) @ [l]\<rparr>)"
    by (rule inp_inv_add_unit[OF A(7)[OF okc] _ lok _ ag])
       (use root_eq_trail_dl0[OF A(6)] enq_val_none[OF W(2) pre] in \<open>simp_all add: \<alpha>_def\<close>)
  then show "AINV (F0 @ [C]) (enq cs l cref_undef)"
    using okc A(6) by (simp add: AINV_def ainv_def enq_alpha[OF W(3)])
qed

theorem inp_add_unit:
  assumes po: "inp_prop_ok P" and api: "API F0 cs" and okc: "ok cs" and inp: "inp_in cs C Cs"
    and n: "inp_normC cs Cs = Some [l]" and p: "P (enq cs l cref_undef) c'"
  shows "PO c' \<Longrightarrow> qh c' = length (trail c') \<Longrightarrow> API (F0 @ [C]) c'"
    "CM c' cr qc \<Longrightarrow> API (F0 @ [C]) (c'\<lparr>ok := False\<rparr>)"
    "CM c' cr qc \<Longrightarrow> \<not> satisfiable (F0 @ [C])"
proof -
  note E = inp_add_unit_entry[OF api okc inp n]
  note D = inp_propD[OF po p E(1,2)]
  have ai: "AINV (F0 @ [C]) c'" by (rule D(1)[OF E(3)])
  have dc: "DC c'" by (rule D(3)[OF E(4)])
  have t: "tlim c' = []" using D(4) E(5) by simp
  show "PO c' \<Longrightarrow> qh c' = length (trail c') \<Longrightarrow> API (F0 @ [C]) c'"
    using inp_prop_PO ai dc t by (simp add: API_def)
  assume cm: "CM c' cr qc"
  note Z = inp_prop_CM0[OF cm t ai]
  show "API (F0 @ [C]) (c'\<lparr>ok := False\<rparr>)"
    using Z t dc by (simp add: API_def DC_def clits_def cl_def)
  show "\<not> satisfiable (F0 @ [C])" by (rule Z(2))
qed

text \<open>A stored clause (lines 78-81). DC needs the variables of the clause
  to be decision variables (finding A4/E5: a corrected precondition of
  3.5.5, which claims \<open>API\<close> unconditionally).\<close>
theorem inp_add_long:
  assumes api: "API F0 cs" and okc: "ok cs" and inp: "inp_in cs C Cs"
    and n: "inp_normC cs Cs = Some K" and two: "2 \<le> length K" and al: "inp_alloc_ok (ar cs) A' r K"
    and dv: "\<forall>l\<in>set C. dec cs ! lit_var l = 1"
  shows "API (F0 @ [C]) (attach_eff (inp_push cs A' r) r)"
proof -
  note A = inp_APID[OF api] and W = solver_wfD[OF inp_APID(1)[OF api]]
  have n': "inp_normT cs Cs = Some K" using n inp_normC_eq[OF api inp] by simp
  note N = inp_normT_props[OF W(1,2) inp]
  have K: "distinct (map lit_var K)" "set K \<subseteq> set C" "\<forall>l\<in>set K. valid_lit (nv cs) l"
    "\<forall>l\<in>set K. \<not> false_lit cs l" using N(3)[OF n'] by auto
  let ?c2 = "inp_push cs A' r" and ?c3 = "attach_eff (inp_push cs A' r) r"
  note F = inp_alloc_facts[OF W(6) al]
  have m3: "solver_wf_m7 ?c3" by (rule attach_wf[OF inp_push_attach_pre[OF A(1) al two K(1,3)]])
  have "wl_inv (qh cs) ?c2"
    by (rule inp_push_wl_inv[OF W(6) al two]) (use K(4) W(8) okc in \<open>simp_all add: false_lit_def W7_def\<close>)
  then have "W7 ?c3" using okc by (simp add: W7_def)
  then have wf3: "solver_wf ?c3" using m3 by (simp add: solver_wf_m7_iff)
  have ag: "\<forall>\<sigma>. extends \<sigma> (root (\<alpha> cs)) \<longrightarrow> clause_true \<sigma> C \<longleftrightarrow> models \<sigma> [K]"
    using N(2)[OF n'] A(8) by simp
  have "solver_inv (F0 @ [C]) ((\<alpha> cs)\<lparr>orig := orig (\<alpha> cs) @ [K]\<rparr>)" by (rule inv_add_clause[OF A(7)[OF okc] ag])
  then have ai: "AINV (F0 @ [C]) ?c3" using okc inp_push_alpha[OF W(6) al] by (simp add: AINV_def ainv_def)
  have dba: "db_refs cs \<subseteq> arefs (ar cs)" using W5_db_arefs[OF W(6)] by blast
  have dc: "DC ?c3"
    unfolding DC_def
  proof
    fix r' assume r': "r' \<in> set (cls ?c3)"
    show "\<forall>l\<in>set (clits ?c3 r'). dec ?c3 ! lit_var l = 1"
    proof (cases "r' = r")
      case True then show ?thesis using F(5) K(2) dv by auto
    next
      case False
      then have "r' \<in> set (cls cs)" using r' by simp
      moreover then have "clits ?c3 r' = clits cs r'" using F(3) dba by (auto simp: db_refs_def)
      ultimately show ?thesis using A(5) by (simp add: DC_def)
    qed
  qed
  show ?thesis using wf3 ai dc A(2) A(3) okc by (simp add: API_def)
qed

text \<open>API preservation by \<open>ms_solver_add_clause\<close> (the gap left by
  Search_Steps): the input formula grows by the original clause \<open>C\<close>.\<close>
theorem inp_add_API:
  assumes po: "inp_prop_ok P" and st: "inp_add P cs C cs'" and api: "API F0 cs"
    and dv: "\<forall>l\<in>set C. dec cs ! lit_var l = 1"
  shows "API (F0 @ [C]) cs'"
  using st
proof cases
  case not_ok then show ?thesis using inp_add_not_ok[OF api] by simp
next
  case (sat Cs) then show ?thesis using inp_add_sat[OF api] by simp
next
  case (empty Cs) then show ?thesis using inp_add_empty(1)[OF api] by simp
next
  case (unit Cs l) then show ?thesis using inp_add_unit(1)[OF po api] by simp
next
  case (unit_confl Cs l c' cr qc) then show ?thesis using inp_add_unit(2)[OF po api] by blast
next
  case (long Cs K A' r) then show ?thesis using inp_add_long[OF api _ _ _ _ _ dv] by simp
qed

text \<open>When \<open>add_clause\<close> clears \<open>ok\<close>, the extended formula is unsatisfiable
  (from the \<open>API\<close> post, \<open>AINV\<close>).\<close>
corollary inp_add_unsat:
  "inp_prop_ok P \<Longrightarrow> inp_add P cs C cs' \<Longrightarrow> API F0 cs \<Longrightarrow> \<forall>l\<in>set C. dec cs ! lit_var l = 1 \<Longrightarrow>
   \<not> ok cs' \<Longrightarrow> \<not> satisfiable (F0 @ [C])"
  using inp_add_API unsat_not_ok(1) by (blast dest: inp_APID(4))


section \<open>Database maintenance: \<open>maint_ok\<close> for the effects of Maintain_Steps\<close>

subsection \<open>Fields untouched by maintenance\<close>

lemma inp_confl_asm_basic [simp]:
  "confl (mark_dirty x cs) = confl cs" "confl (detach_eff cs r) = confl cs"
  "confl (remove_eff cs r) = confl cs" "confl (drop_refs R cs) = confl cs"
  "confl (clean_watch_eff cs x) = confl cs" "asm (clean_watch_eff cs x) = asm cs"
  "confl (clean_step cs y) = confl cs" "asm (clean_step cs y) = asm cs"
  by (simp_all add: mark_dirty_def detach_eff_def remove_eff_unfold Let_def drop_refs_def
      clean_watch_eff_def clean_step_def)

lemma inp_foldl_confl [simp]:
  "confl (foldl remove_eff cs rs) = confl cs"
  "confl (foldl clean_step cs xs) = confl cs" "asm (foldl clean_step cs xs) = asm cs"
  by (induction rs arbitrary: cs; simp; fail) (induction xs arbitrary: cs; simp)+

lemma inp_maint_confl_asm [simp]:
  "confl (remove_all cs rs) = confl cs" "confl (clean_all_eff cs) = confl cs" "asm (clean_all_eff cs) = asm cs"
  "confl (garbage_collect_eff cs \<rho> B) = confl cs" "asm (garbage_collect_eff cs \<rho> B) = asm cs"
  "confl (check_garbage_eff t \<rho> B cs) = confl cs" "asm (check_garbage_eff t \<rho> B cs) = asm cs"
  "confl (reduce_eff cs P thr) = confl cs" "asm (reduce_eff cs P thr) = asm cs"
  "confl (reduce_db_eff cs P thr t \<rho> B) = confl cs" "asm (reduce_db_eff cs P thr t \<rho> B) = asm cs"
  "confl (remove_satisfied_eff cs lr) = confl cs" "confl (simp_removed cs) = confl cs"
  "confl (rebuild_eff cs H IX) = confl cs" "confl (simpdb_upd cs n) = confl cs"
  "confl (simplify_eff cs t \<rho> B H IX) = confl cs" "asm (simplify_eff cs t \<rho> B H IX) = asm cs"
  by (simp_all add: remove_all_def clean_all_eff_def garbage_collect_eff_def gc_reloc_def
      check_garbage_eff_def reduce_eff_def reduce_db_eff_def remove_satisfied_eff_def simp_removed_def
      Let_def rebuild_eff_def simpdb_upd_def simplify_eff_def)

subsection \<open>ASM and DC\<close>

text \<open>Removing unlocked clauses keeps ASM at any level: under W4 a trail
  reason is locked (\<open>trail_reason_locked\<close>), so it is not removed and keeps
  its reason; removal only erases reasons (\<open>foldl_remove_rsn\<close>).\<close>
theorem inp_remove_all_ASM:
  assumes wf: "solver_wf cs" and nl: "\<forall>r\<in>set rs. \<not> locked cs r" and asm: "ASM cs"
  shows "ASM (remove_all cs rs)"
proof -
  note W = solver_wfD[OF wf]
  let ?c = "remove_all cs rs" and ?f = "foldl remove_eff cs rs"
  have rc: "rsn ?c = rsn ?f" by (simp add: remove_all_def)
  have key: "(rsn ?c ! lit_var (trail cs ! i) = cref_undef) = (rsn cs ! lit_var (trail cs ! i) = cref_undef)"
    if i: "i < length (trail cs)" for i
  proof -
    let ?p = "trail cs ! i"
    have pin: "?p \<in> set (trail cs)" using i by simp
    show ?thesis
    proof
      assume u: "rsn ?c ! lit_var ?p = cref_undef"
      show "rsn cs ! lit_var ?p = cref_undef"
      proof (rule ccontr)
        assume ne: "rsn cs ! lit_var ?p \<noteq> cref_undef"
        have lk: "locked cs (rsn cs ! lit_var ?p)" by (rule trail_reason_locked[OF W(2,5,6) pin ne])
        have nr: "rsn cs ! lit_var ?p \<notin> set rs" using nl lk by blast
        have "locked ?f (rsn cs ! lit_var ?p)" using foldl_remove_locked_iff[OF ne nr] lk by simp
        moreover have "clits cs (rsn cs ! lit_var ?p) ! 0 = ?p" by (rule W4_reason(2)[OF W(2,5,6) pin ne])
        ultimately have "rsn ?f ! lit_var ?p = rsn cs ! lit_var ?p" by (simp add: locked_def)
        then show False using u ne rc by simp
      qed
    next
      assume u: "rsn cs ! lit_var ?p = cref_undef"
      show "rsn ?c ! lit_var ?p = cref_undef"
      proof (rule ccontr)
        assume "rsn ?c ! lit_var ?p \<noteq> cref_undef"
        then have ne: "rsn ?f ! lit_var ?p \<noteq> cref_undef" using rc by simp
        from foldl_remove_rsn[OF ne refl] u ne show False by simp
      qed
    qed
  qed
  have e: "trail ?c = trail cs" "lv ?c = lv cs" "asm ?c = asm cs" "dl ?c = dl cs"
    by (simp_all add: lv_def dl_def fun_eq_iff)
  show ?thesis using asm key unfolding ASM_def e by auto
qed

lemma inp_remove_all_DC: "DC cs \<Longrightarrow> DC (remove_all cs rs)"
  by (auto simp: DC_def)

theorem inp_reduce_ASM_DC:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)" and asm: "ASM cs" and dc: "DC cs"
  shows "ASM (reduce_eff cs P thr)" "DC (reduce_eff cs P thr)"
proof -
  have wf': "solver_wf (cs\<lparr>lrn := P\<rparr>)" by (rule lrn_perm_wf[OF wf P])
  have dP: "distinct P" using W5_distinct(2)[OF solver_wfD(6)[OF wf']] by simp
  have nl: "\<forall>r\<in>set (reduce_removed cs P thr). \<not> locked (cs\<lparr>lrn := P\<rparr>) r"
    using reduce_removed_props(3)[OF dP] by simp
  have "ASM (cs\<lparr>lrn := P\<rparr>)" using asm by (simp add: ASM_def lv_def dl_def)
  then show "ASM (reduce_eff cs P thr)" unfolding reduce_eff_def by (rule inp_remove_all_ASM[OF wf' nl])
  have "DC (cs\<lparr>lrn := P\<rparr>)" using dc by (simp add: DC_def)
  then show "DC (reduce_eff cs P thr)" unfolding reduce_eff_def by (rule inp_remove_all_DC)
qed

lemma inp_simp_removed_DC: "DC cs \<Longrightarrow> DC (simp_removed cs)"
  by (simp add: simp_removed_def Let_def remove_satisfied_eff_def inp_remove_all_DC)

subsection \<open>The two maintenance functions as one step relation\<close>

text \<open>\<open>ms_solver_reduce_db\<close> (success path) with its caller obligations:
  \<open>reduction_sort\<close> permutes the learnts, the relocation map of the final
  \<open>check_garbage\<close> is valid when a collection happens.\<close>
definition inp_reduce :: "cst \<Rightarrow> cst \<Rightarrow> bool" where
  "inp_reduce cs cs' \<longleftrightarrow>
     (\<exists>P thr t \<rho> B. mset P = mset (lrn cs) \<and> (t \<longrightarrow> gc_map_ok (reduce_eff cs P thr) \<rho> B) \<and>
        cs' = reduce_db_eff cs P thr t \<rho> B)"

text \<open>\<open>ms_solver_simplify\<close> at level 0 (\<open>ok\<close> on entry, as in the search
  loop): \<open>propagate\<close> (relation \<open>Pr\<close>); on a conflict \<open>ok := false\<close>;
  otherwise either the \<open>simpDB\<close> shortcut (state = propagate post) or the
  simplification path \<open>simplify_eff\<close> under its obligations.\<close>
definition inp_simplify :: "(cst \<Rightarrow> cst \<Rightarrow> bool) \<Rightarrow> cst \<Rightarrow> cst \<Rightarrow> bool" where
  "inp_simplify Pr cs cs' \<longleftrightarrow> dl cs = 0 \<and>
     (\<exists>c1. Pr cs c1 \<and>
        ((PO c1 \<and> qh c1 = length (trail c1) \<and>
          (cs' = c1 \<or> (\<exists>t \<rho> B H IX. (t \<longrightarrow> gc_map_ok (simp_removed c1) \<rho> B) \<and> rebuild_ok c1 H IX \<and>
                                     cs' = simplify_eff c1 t \<rho> B H IX))) \<or>
         ((\<exists>cr qc. CM c1 cr qc) \<and> cs' = c1\<lparr>ok := False\<rparr>)))"

definition inp_maint :: "(cst \<Rightarrow> cst \<Rightarrow> bool) \<Rightarrow> cst \<Rightarrow> cst \<Rightarrow> bool" where
  "inp_maint Pr cs cs' \<longleftrightarrow> inp_reduce cs cs' \<or> inp_simplify Pr cs cs'"

abbreviation inp_maint_post :: "formula \<Rightarrow> cst \<Rightarrow> cst \<Rightarrow> bool" where
  "inp_maint_post F0 cs cs' \<equiv>
     solver_wf cs' \<and> AINV F0 cs' \<and> ASM cs' \<and> DC cs' \<and> asm cs' = asm cs \<and> confl cs' = confl cs \<and>
     (ok cs' \<longrightarrow> qh cs' = length (trail cs'))"

theorem inp_reduce_post:
  assumes st: "inp_reduce cs cs'" and wf: "solver_wf cs" and ai: "AINV F0 cs" and asm: "ASM cs"
    and dc: "DC cs" and q: "qh cs = length (trail cs)"
  shows "inp_maint_post F0 cs cs'"
proof -
  obtain P thr t \<rho> B where P: "mset P = mset (lrn cs)" and g: "t \<Longrightarrow> gc_map_ok (reduce_eff cs P thr) \<rho> B"
    and e: "cs' = reduce_db_eff cs P thr t \<rho> B" using st unfolding inp_reduce_def by blast
  have wr: "solver_wf (reduce_eff cs P thr)" by (rule reduce_wf[OF wf P])
  note CG = check_garbage_wf[OF wr g] and CS = check_garbage_sel[OF wr, of t \<rho> B]
  note AD = inp_reduce_ASM_DC[OF wf P asm dc, of thr]
  have "solver_wf cs'" unfolding e by (rule reduce_db_wf[OF wf P g])
  moreover have "AINV F0 cs'" unfolding e by (rule reduce_db_AINV[OF wf P g ai])
  moreover have "ASM cs'" "DC cs'" using CG(3,4) AD by (simp_all add: e reduce_db_eff_def)
  moreover have "qh cs' = length (trail cs')" using CS q by (simp add: e reduce_db_eff_def reduce_eff_def)
  ultimately show ?thesis by (simp add: e)
qed

theorem inp_simplify_post:
  assumes po: "inp_prop_ok Pr" and st: "inp_simplify Pr cs cs'" and wf: "solver_wf cs" and okc: "ok cs"
    and ai: "AINV F0 cs" and dc: "DC cs"
  shows "inp_maint_post F0 cs cs'"
proof -
  have d0: "dl cs = 0" using st by (simp add: inp_simplify_def)
  obtain c1 where p: "Pr cs c1"
    and br: "(PO c1 \<and> qh c1 = length (trail c1) \<and>
          (cs' = c1 \<or> (\<exists>t \<rho> B H IX. (t \<longrightarrow> gc_map_ok (simp_removed c1) \<rho> B) \<and> rebuild_ok c1 H IX \<and>
                                     cs' = simplify_eff c1 t \<rho> B H IX))) \<or>
         ((\<exists>cr qc. CM c1 cr qc) \<and> cs' = c1\<lparr>ok := False\<rparr>)"
    using st unfolding inp_simplify_def by blast
  note D = inp_propD[OF po p wf okc]
  have ai1: "AINV F0 c1" by (rule D(1)[OF ai])
  have dc1: "DC c1" by (rule D(3)[OF dc])
  have t1: "tlim c1 = []" using D(4) d0 by (simp add: dl_def)
  have d1: "dl c1 = 0" using t1 by (simp add: dl_def)
  show ?thesis using br
  proof (elim disjE conjE exE)
    assume pc: "PO c1" "qh c1 = length (trail c1)" and e: "cs' = c1"
    note PP = inp_prop_PO[OF pc]
    have "ASM c1" by (rule ASM_level0[OF solver_wfD(3)[OF PP(1)] t1])
    then show ?thesis using PP ai1 dc1 D(5,6) pc(2) e by simp
  next
    fix t \<rho> B H IX
    assume pc: "PO c1" "qh c1 = length (trail c1)" and g: "t \<longrightarrow> gc_map_ok (simp_removed c1) \<rho> B"
      and hp: "rebuild_ok c1 H IX" and e: "cs' = simplify_eff c1 t \<rho> B H IX"
    note PP = inp_prop_PO[OF pc]
    have g': "t \<Longrightarrow> gc_map_ok (simp_removed c1) \<rho> B" using g by blast
    note SS = simplify_sel[OF PP(1) d1, of t \<rho> B H IX]
    have wf2: "solver_wf cs'" unfolding e by (rule simplify_wf[OF PP(1) d1 g' hp])
    have "AINV F0 cs'" unfolding e by (rule simplify_AINV[OF PP(1) d1 ai1 g'])
    moreover have "ASM cs'" by (rule ASM_level0[OF solver_wfD(3)[OF wf2]]) (use SS t1 e in simp)
    moreover have "DC cs'"
    proof -
      have w0: "solver_wf (simp_removed c1)" by (rule simp_removed_wf[OF PP(1) d1])
      have "DC (check_garbage_eff t \<rho> B (simp_removed c1))"
        using check_garbage_wf(4)[OF w0 g'] inp_simp_removed_DC[OF dc1] by simp
      then show ?thesis unfolding e simplify_eff_def
        by (simp add: DC_def clits_def cl_def rebuild_eff_def simpdb_upd_def)
    qed
    ultimately show ?thesis using wf2 SS D(5,6) pc(2) e by simp
  next
    fix cr qc assume cm: "CM c1 cr qc" and e: "cs' = c1\<lparr>ok := False\<rparr>"
    note Z = inp_prop_CM0[OF cm t1 ai1]
    have "ASM cs'" unfolding e by (rule ASM_level0[OF solver_wfD(3)[OF Z(1)]]) (use t1 in simp)
    moreover have "DC cs'" using dc1 e by (simp add: DC_def clits_def cl_def)
    ultimately show ?thesis using Z D(5,6) e by simp
  qed
qed

text \<open>The maintenance hypothesis of Search_Steps holds for the two
  functions. ASM after \<open>simplify\<close>: \<open>simplify\<close> runs at level 0, where ASM
  holds for every state with W2 (\<open>ASM_level0\<close>: no trail literal has a
  positive level and no assumption level is open), so the open ASM question
  of Maintain_Steps is vacuous; \<open>reduce_db\<close> removes only unlocked clauses,
  which keeps every trail reason (\<open>inp_remove_all_ASM\<close>).\<close>
theorem inp_maint_ok:
  assumes po: "inp_prop_ok Pr"
  shows "maint_ok F0 (inp_maint Pr)"
  unfolding maint_ok_def
proof (intro allI impI)
  fix cs cs' assume st: "inp_maint Pr cs cs'" and wf: "solver_wf cs" and okc: "ok cs" and ai: "AINV F0 cs"
    and asm: "ASM cs" and dc: "DC cs" and q: "qh cs = length (trail cs)"
  show "inp_maint_post F0 cs cs'"
    using st inp_reduce_post[OF _ wf ai asm dc q] inp_simplify_post[OF po _ wf okc ai dc]
    unfolding inp_maint_def by blast
qed


section \<open>End-to-end pure skeleton\<close>

text \<open>Control points of the API and of \<open>ms_solver_solve\<close> with assumption
  vector \<open>A\<close>: between API calls (\<open>Api\<close>), the search-loop head before
  propagation (\<open>Head\<close>), after a complete propagation without conflict
  (\<open>Prop\<close>), the three search exits (\<open>Sat\<close>, \<open>Fls\<close>, \<open>Und\<close>; \<open>Und\<close> is
  also the restart point where the solve loop re-enters the search), and the
  normal return of solve with its result (\<open>Done\<close>).\<close>
datatype inp_mode = Api | Head "lit list" | Prop "lit list" | Sat "lit list" | Fls "lit list"
  | Und "lit list" | Done "lit list" sres

text \<open>States reachable through the pure steps, with the ghost input
  formula \<open>F0\<close> (the clauses passed to \<open>add_clause\<close>, in order).
  \<open>Pr\<close> is the pure result of \<open>ms_solver_propagate\<close>; database maintenance
  is \<open>inp_maint Pr\<close>. The step hypotheses are those of the Search_Steps
  lemmas (the obligations the C proof discharges).\<close>
inductive inp_reach :: "(cst \<Rightarrow> cst \<Rightarrow> bool) \<Rightarrow> formula \<Rightarrow> inp_mode \<Rightarrow> cst \<Rightarrow> bool" for Pr where
  init: "solver_wf cs \<Longrightarrow> ok cs \<Longrightarrow> cls cs = [] \<Longrightarrow> lrn cs = [] \<Longrightarrow> trail cs = [] \<Longrightarrow> tlim cs = [] \<Longrightarrow>
         qh cs = 0 \<Longrightarrow> inp_reach Pr [] Api cs"
| addtmp: "inp_reach Pr F0 Api cs \<Longrightarrow> inp_reach Pr F0 Api (cs\<lparr>addtmp := X\<rparr>)"
| add: "inp_reach Pr F0 Api cs \<Longrightarrow> inp_add Pr cs C cs' \<Longrightarrow> \<forall>l\<in>set C. dec cs ! lit_var l = 1 \<Longrightarrow>
        inp_reach Pr (F0 @ [C]) Api cs'"
| solve_not_ok: "inp_reach Pr F0 Api cs \<Longrightarrow> \<not> ok cs \<Longrightarrow> inp_reach Pr F0 (Done A SR_False) (solve_init cs A)"
| solve_start: "inp_reach Pr F0 Api cs \<Longrightarrow> ok cs \<Longrightarrow> inp_reach Pr F0 (Und A) (solve_init cs A)"
| scal_und: "inp_reach Pr F0 (Und A) cs \<Longrightarrow> srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow>
             inp_reach Pr F0 (Und A) cs'"
| scal_head: "inp_reach Pr F0 (Head A) cs \<Longrightarrow> srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow>
             inp_reach Pr F0 (Head A) cs'"
| scal_prop: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow>
             inp_reach Pr F0 (Prop A) cs'"
| enter: "inp_reach Pr F0 (Und A) cs \<Longrightarrow> inp_reach Pr F0 (Head A) cs"
| propagate: "inp_reach Pr F0 (Head A) cs \<Longrightarrow> Pr cs c' \<Longrightarrow> PO c' \<Longrightarrow> qh c' = length (trail c') \<Longrightarrow>
         inp_reach Pr F0 (Prop A) c'"
| confl_root: "inp_reach Pr F0 (Head A) cs \<Longrightarrow> Pr cs c' \<Longrightarrow> CM c' cr qc \<Longrightarrow> dl c' = 0 \<Longrightarrow>
         inp_reach Pr F0 (Fls A) c'"
| confl_unit: "inp_reach Pr F0 (Head A) cs \<Longrightarrow> Pr cs c' \<Longrightarrow> CM c' cr qc \<Longrightarrow> 0 < dl c' \<Longrightarrow>
         ana_frame c' ca \<Longrightarrow> W9 ca \<Longrightarrow> learn_ok c' K bj \<Longrightarrow> length K = 1 \<Longrightarrow> cancel_heap ca bj H IX \<Longrightarrow>
         inp_reach Pr F0 (Head A) (enq (cancel ca bj H IX) (hd K) cref_undef)"
| confl_long: "inp_reach Pr F0 (Head A) cs \<Longrightarrow> Pr cs c' \<Longrightarrow> CM c' cr qc \<Longrightarrow> 0 < dl c' \<Longrightarrow>
         ana_frame c' ca \<Longrightarrow> W9 ca \<Longrightarrow> learn_ok c' K bj \<Longrightarrow> 2 \<le> length K \<Longrightarrow> cancel_heap ca bj H IX \<Longrightarrow>
         alloc_ok (ar (cancel ca bj H IX)) A' r K \<Longrightarrow>
         act_equiv (ar (attach_eff (srch_push (cancel ca bj H IX) A' r) r)) A'' \<Longrightarrow>
         inp_reach Pr F0 (Head A) (enq (clause_bump (attach_eff (srch_push (cancel ca bj H IX) A' r) r) A'' ci) (hd K) r)"
| maint: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> inp_maint Pr cs cs' \<Longrightarrow> ok cs' \<Longrightarrow> inp_reach Pr F0 (Prop A) cs'"
| maint_false: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> inp_maint Pr cs cs' \<Longrightarrow> \<not> ok cs' \<Longrightarrow> inp_reach Pr F0 (Fls A) cs'"
| assume_true: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> dl cs < ms_int_max - 1 \<Longrightarrow> dl cs < length A \<Longrightarrow>
         A ! dl cs \<in> set (trail cs) \<Longrightarrow> inp_reach Pr F0 (Prop A) (new_level cs)"
| assume_false: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> dl cs < length A \<Longrightarrow> lit_neg (A ! dl cs) \<in> set (trail cs) \<Longrightarrow>
         (tlim cs = [] \<and> Cf = [lit_neg (A ! dl cs)]) \<or> (\<exists>sn. fin_inv cs (lit_neg (A ! dl cs)) sn (rootlen cs) Cf) \<Longrightarrow>
         inp_reach Pr F0 (Fls A) (cs\<lparr>confl := Cf\<rparr>)"
| assume_decide: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> dl cs < ms_int_max - 1 \<Longrightarrow> dl cs < length A \<Longrightarrow>
         enq_pre cs (A ! dl cs) \<Longrightarrow> inp_reach Pr F0 (Head A) (enq (new_level cs) (A ! dl cs) cref_undef)"
| pick_none: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> length A \<le> dl cs \<Longrightarrow> pick_heap cs None [] IX \<Longrightarrow>
         inp_reach Pr F0 (Sat A) (pick cs [] IX rd seed)"
| pick_some: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> dl cs < ms_int_max - 1 \<Longrightarrow> length A \<le> dl cs \<Longrightarrow>
         pick_heap cs (Some (lit_var l)) H IX \<Longrightarrow> enq_pre cs l \<Longrightarrow>
         inp_reach Pr F0 (Head A) (enq (new_level (pick cs H IX rd seed)) l cref_undef)"
| stop: "inp_reach Pr F0 (Prop A) cs \<Longrightarrow> cancel_heap cs 0 H IX \<Longrightarrow> inp_reach Pr F0 (Und A) (cancel cs 0 H IX)"
| fin_sat: "inp_reach Pr F0 (Sat A) cs \<Longrightarrow> cancel_heap (cs\<lparr>model := ass cs\<rparr>) 0 H IX \<Longrightarrow>
         inp_reach Pr F0 (Done A SR_True) (cancel (cs\<lparr>model := ass cs\<rparr>) 0 H IX)"
| fin_false: "inp_reach Pr F0 (Fls A) cs \<Longrightarrow> cancel_heap (false_fix cs) 0 H IX \<Longrightarrow>
         inp_reach Pr F0 (Done A SR_False) (cancel (false_fix cs) 0 H IX)"
| fin_undef: "inp_reach Pr F0 (Und A) cs \<Longrightarrow> inp_reach Pr F0 (Done A SR_Undef) (cancel cs 0 H IX)"
| return: "inp_reach Pr F0 (Done A res) cs \<Longrightarrow> inp_reach Pr F0 Api cs"

text \<open>The invariant at each control point.\<close>
fun inp_minv :: "formula \<Rightarrow> inp_mode \<Rightarrow> cst \<Rightarrow> bool" where
  "inp_minv F0 Api cs = API F0 cs"
| "inp_minv F0 (Head A) cs = SL F0 A cs"
| "inp_minv F0 (Prop A) cs = (SL F0 A cs \<and> qh cs = length (trail cs))"
| "inp_minv F0 (Sat A) cs = srch_sat F0 A cs"
| "inp_minv F0 (Fls A) cs = srch_false F0 A cs"
| "inp_minv F0 (Und A) cs = srch_undef F0 A cs"
| "inp_minv F0 (Done A res) cs = solve_post F0 A res cs"

text \<open>Propagation from a loop-head state.\<close>
lemma inp_prop_step:
  assumes po: "inp_prop_ok Pr" and sl: "SL F0 A cs" and p: "Pr cs c'"
  shows "ok c' \<Longrightarrow> PF F0 A c'" "dl c' = dl cs"
    "PO c' \<Longrightarrow> qh c' = length (trail c') \<Longrightarrow> SL F0 A c'"
proof -
  note S = SLD[OF sl] and D = inp_propD[OF po p SLD(1,3)[OF sl]]
  show pf: "ok c' \<Longrightarrow> PF F0 A c'" using D(1)[OF S(4)] D(2)[OF S(5)] D(3)[OF S(6)] D(5,6) S(7,8)
    by (simp add: PF_def)
  show "dl c' = dl cs" using D(4) by (simp add: dl_def)
  show "PO c' \<Longrightarrow> qh c' = length (trail c') \<Longrightarrow> SL F0 A c'"
    using pf inp_prop_PO by (simp add: SL_def)
qed

lemma inp_srch_undef_scal:
  "srch_undef F0 A cs \<Longrightarrow> srch_scal cs cs' \<Longrightarrow> confl cs' = confl cs \<Longrightarrow> srch_undef F0 A cs'"
  using srch_scal_SL[of cs cs' F0 A] srch_scalD[of cs cs'] by (simp add: srch_undef_def)

theorem inp_reach_inv:
  assumes po: "inp_prop_ok Pr" and r: "inp_reach Pr F0 m cs"
  shows "inp_minv F0 m cs"
  using r
proof (induction rule: inp_reach.induct)
  case (init cs) then show ?case using API_init by simp
next
  case (addtmp F0 cs X) then show ?case using inp_API_addtmp by simp
next
  case (add F0 cs C cs') then show ?case by (auto intro: inp_add_API[OF po])
next
  case (solve_not_ok F0 cs A) then show ?case using Search_Steps.solve_not_ok by simp
next
  case (solve_start F0 cs A) then show ?case using Search_Steps.solve_start by simp
next
  case (scal_und F0 A cs cs') then show ?case using inp_srch_undef_scal by simp
next
  case (scal_head F0 A cs cs') then show ?case using srch_scal_SL by simp
next
  case (scal_prop F0 A cs cs') then show ?case using srch_scal_SL srch_scalD(11,13) by simp
next
  case (enter F0 A cs) then show ?case using srch_undef_SL by simp
next
  case (propagate F0 A cs c') then show ?case using inp_prop_step(3)[OF po] by simp
next
  case (confl_root F0 A cs c' cr qc)
  have "PF F0 A c'" using inp_prop_step(1)[OF po _ confl_root(2)] confl_root CMD(3) by simp
  then show ?case using srch_conflict_root[OF confl_root(3)] confl_root(4) by simp
next
  case (confl_unit F0 A cs c' cr qc ca K bj H IX)
  have "PF F0 A c'" using inp_prop_step(1)[OF po _ confl_unit(2)] confl_unit CMD(3) by simp
  then show ?case using srch_conflict_unit(1)[OF confl_unit(3) _ confl_unit(5,6,7,8,9)] by simp
next
  case (confl_long F0 A cs c' cr qc ca K bj H IX A' r A'' ci)
  have "PF F0 A c'" using inp_prop_step(1)[OF po _ confl_long(2)] confl_long CMD(3) by simp
  then show ?case using srch_conflict_long(1)[OF confl_long(3) _ confl_long(5,6,7,8,9,10,11)] by simp
next
  case (maint F0 A cs cs') then show ?case using srch_maint(1)[OF inp_maint_ok[OF po]] by auto
next
  case (maint_false F0 A cs cs') then show ?case using srch_maint(2)[OF inp_maint_ok[OF po]] by simp
next
  case (assume_true F0 A cs) then show ?case using srch_assume_true(1,2) by auto
next
  case (assume_false F0 A cs Cf) then show ?case using srch_assume_false by simp
next
  case (assume_decide F0 A cs) then show ?case using srch_assume_decide by simp
next
  case (pick_none F0 A cs IX rd seed) then show ?case using srch_pick_none by simp
next
  case (pick_some F0 A cs l H IX rd seed) then show ?case using srch_pick_some by simp
next
  case (stop F0 A cs H IX) then show ?case using srch_stop by simp
next
  case (fin_sat F0 A cs H IX) then show ?case using solve_finish_sat by simp
next
  case (fin_false F0 A cs H IX) then show ?case using solve_finish_false by simp
next
  case (fin_undef F0 A cs H IX) then show ?case using solve_finish_undef by simp
next
  case (return F0 A res cs) then show ?case by (simp add: solve_post_def)
qed

text \<open>The pure end-to-end theorem: for every normal return of solve
  reached through the pure steps, the reported result is sound for the
  formula of all clauses added so far, and the state is an API state again.\<close>
theorem inp_end_to_end:
  assumes po: "inp_prop_ok Pr" and r: "inp_reach Pr F0 (Done A res) cs"
  shows "solve_post F0 A res cs" "API F0 cs"
    "res = SR_True \<Longrightarrow> \<forall>\<sigma>. (\<forall>v<nv cs. model cs ! v \<noteq> 2 \<longrightarrow> \<sigma> v = (model cs ! v = 0)) \<longrightarrow>
                          models \<sigma> F0 \<and> (\<forall>a\<in>set A. lit_true \<sigma> a)"
    "res = SR_False \<Longrightarrow> \<not> sat_under F0 A"
proof -
  show sp: "solve_post F0 A res cs" using inp_reach_inv[OF po r] by simp
  then show "API F0 cs" by (simp add: solve_post_def)
  show "res = SR_True \<Longrightarrow> \<forall>\<sigma>. (\<forall>v<nv cs. model cs ! v \<noteq> 2 \<longrightarrow> \<sigma> v = (model cs ! v = 0)) \<longrightarrow>
                          models \<sigma> F0 \<and> (\<forall>a\<in>set A. lit_true \<sigma> a)"
    using sp by (simp add: solve_post_def)
  show "res = SR_False \<Longrightarrow> \<not> sat_under F0 A"
    using sp unsat_not_sat_under by (auto simp: solve_post_def)
qed

end
