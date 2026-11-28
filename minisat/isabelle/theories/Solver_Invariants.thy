(* Solver-level invariants for the MiniSAT C port, stated over an abstract
   view of the solver state. Each C function will be proved to refine one of
   the transitions below (via representation predicates relating the
   AutoCorres2 heap to this view); the transitions preserve the invariant, and
   the invariant yields the SAT/UNSAT soundness theorems.

   Abstract view of MsSolver:
     F0      the input formula (all clauses ever passed to addClause)
     orig    problem clauses currently in the database (solver->clauses)
     learnt  learned clauses currently in the database (solver->learnts)
     M0      the root-level part of the trail (trail[0 .. trail_lim[0]))
     M       the whole trail

   Invariant (solver_inv):
     I1  models of F0 = models of orig that extend the root trail
     I2  every learned clause is entailed by F0
     I3  the root trail is a prefix of the trail, and the trail is consistent *)
theory Solver_Invariants
  imports CNF "HOL-Library.Sublist"
begin

record astate =
  orig :: formula
  learnt :: formula
  root :: trail
  trl :: trail

definition db :: "astate \<Rightarrow> formula" where
  "db S = orig S @ learnt S"

definition solver_inv :: "formula \<Rightarrow> astate \<Rightarrow> bool" where
  "solver_inv F0 S \<longleftrightarrow>
     (\<forall>\<sigma>. models \<sigma> F0 \<longleftrightarrow> models \<sigma> (orig S) \<and> extends \<sigma> (root S)) \<and>
     (\<forall>C \<in> set (learnt S). F0 \<Turnstile>c C) \<and>
     prefix (root S) (trl S) \<and> trail_consistent (trl S)"

lemma inv_root_implied: "solver_inv F0 S \<Longrightarrow> root_implied F0 (root S)"
  by (auto simp: solver_inv_def root_implied_def entails_def extends_def)

lemma inv_orig_entailed: "solver_inv F0 S \<Longrightarrow> C \<in> set (orig S) \<Longrightarrow> F0 \<Turnstile>c C"
  by (auto simp: solver_inv_def entails_def models_def)

lemma inv_db_entailed: "solver_inv F0 S \<Longrightarrow> C \<in> set (db S) \<Longrightarrow> F0 \<Turnstile>c C"
  using inv_orig_entailed[of F0 S C] by (auto simp: db_def solver_inv_def)

section \<open>Initial state and adding input clauses\<close>

lemma inv_init: "solver_inv [] \<lparr>orig = [], learnt = [], root = [], trl = []\<rparr>"
  by (simp add: solver_inv_def extends_def trail_consistent_def)

text \<open>\<open>addClause\<close> at root level (MiniSat requires decision level 0) stores
  the clause after removing root-false literals and duplicates, or drops it
  when it is root-satisfied. All three outcomes are covered by this lemma: the
  stored clause \<open>C'\<close> agrees with \<open>C\<close> on every assignment extending the root
  trail.\<close>
lemma inv_add_clause:
  assumes "solver_inv F0 S"
    and agree: "\<forall>\<sigma>. extends \<sigma> (root S) \<longrightarrow> clause_true \<sigma> C \<longleftrightarrow> models \<sigma> C'"
  shows "solver_inv (F0 @ [C]) (S\<lparr>orig := orig S @ C'\<rparr>)"
  using assms unfolding solver_inv_def
  by (auto simp: entails_def)

text \<open>A unit clause, or a clause with all but one literal false at the root,
  enqueues its remaining literal at the root (\<open>uncheckedEnqueue\<close> at level 0).\<close>
lemma inv_root_enqueue:
  assumes "solver_inv F0 S" "trl S = root S"
    and "F0 \<Turnstile>c [l]" "lit_ok l" "val (trl S) l = None"
  shows "solver_inv F0 (S\<lparr>root := root S @ [l], trl := trl S @ [l]\<rparr>)"
proof -
  have "lit_var l \<notin> lit_var ` set (trl S)"
  proof
    assume "lit_var l \<in> lit_var ` set (trl S)"
    then obtain x where x: "x \<in> set (trl S)" "lit_var x = lit_var l" by auto
    with assms(1) have "lit_ok x" by (auto simp: solver_inv_def trail_consistent_def)
    with x assms(4) have "x = l \<or> x = lit_neg l"
      by (cases "lit_sign x = lit_sign l") (auto simp: lit_eq_iff)
    with x assms(5) show False by (auto simp: val_def split: if_splits)
  qed
  with assms show ?thesis
    by (auto simp: solver_inv_def extends_def trail_consistent_def entails_def)
qed

section \<open>Search: decisions, propagation, backtracking\<close>

text \<open>Decisions and propagations above the root only extend the trail.\<close>
lemma inv_push:
  assumes "solver_inv F0 S" "lit_ok l" "lit_var l \<notin> lit_var ` set (trl S)"
  shows "solver_inv F0 (S\<lparr>trl := trl S @ [l]\<rparr>)"
  using assms by (auto simp: solver_inv_def trail_consistent_def prefix_def)

text \<open>\<open>cancelUntil\<close>: backtracking keeps a prefix that contains the root.\<close>
lemma inv_backtrack:
  assumes "solver_inv F0 S" "prefix (root S) M'" "prefix M' (trl S)"
  shows "solver_inv F0 (S\<lparr>trl := M'\<rparr>)"
  using assms
  by (auto simp: solver_inv_def trail_consistent_def prefix_def; blast)

section \<open>Clause learning and database reduction\<close>

text \<open>Conflict analysis learns a clause entailed by the database. The
  entailment itself is established from the resolution derivation (see
  \<open>resolve_sound\<close>); this lemma records that adding it preserves the invariant.\<close>
lemma inv_learn:
  assumes "solver_inv F0 S" "F0 \<Turnstile>c C"
  shows "solver_inv F0 (S\<lparr>learnt := learnt S @ [C]\<rparr>)"
  using assms by (auto simp: solver_inv_def)

lemma inv_learn_from_db:
  assumes "solver_inv F0 S" "\<forall>D \<in> set G. D \<in> set (db S)" "\<forall>D \<in> set G. G \<Turnstile>c D"
    and "G \<Turnstile>c C"
  shows "solver_inv F0 (S\<lparr>learnt := learnt S @ [C]\<rparr>)"
proof (rule inv_learn[OF assms(1)])
  show "F0 \<Turnstile>c C"
    using assms(1,2,4) inv_db_entailed by (auto simp: entails_def models_def)
qed

text \<open>\<open>reduceDB\<close> and garbage collection keep any sublist of the learned
  clauses (relocation preserves clause contents).\<close>
lemma inv_reduce:
  assumes "solver_inv F0 S" "set L \<subseteq> set (learnt S)"
  shows "solver_inv F0 (S\<lparr>learnt := L\<rparr>)"
  using assms by (auto simp: solver_inv_def)

text \<open>\<open>simplify\<close>/\<open>removeSatisfied\<close> at the root drops clauses satisfied by
  the root trail.\<close>
lemma inv_remove_satisfied:
  assumes "solver_inv F0 S"
    and "set O' \<subseteq> set (orig S)"
    and "\<forall>C \<in> set (orig S) - set O'. \<exists>l \<in> set C. l \<in> set (root S)"
  shows "solver_inv F0 (S\<lparr>orig := O'\<rparr>)"
proof -
  have "models \<sigma> (orig S) \<longleftrightarrow> models \<sigma> O'" if "extends \<sigma> (root S)" for \<sigma>
    using assms(2,3) that
    by (auto simp: models_def clause_true_def extends_def) blast
  with assms(1) show ?thesis by (auto simp: solver_inv_def)
qed

section \<open>Soundness of the answers\<close>

text \<open>UNSAT: a database clause false at the root (a conflict at decision
  level 0), or an empty learned clause.\<close>
theorem unsat_sound_root_conflict:
  assumes "solver_inv F0 S" "C \<in> set (db S)" "\<forall>l \<in> set C. lit_false_in (root S) l"
  shows "\<not> satisfiable F0"
proof
  assume "satisfiable F0"
  then obtain \<sigma> where m: "models \<sigma> F0" by (auto simp: satisfiable_def)
  have "F0 \<Turnstile>c C" using assms(1,2) by (rule inv_db_entailed)
  with m obtain l where "l \<in> set C" "lit_true \<sigma> l"
    by (auto simp: entails_def clause_true_def)
  moreover have "extends \<sigma> (root S)" using assms(1) m by (auto simp: solver_inv_def)
  ultimately have "lit_true \<sigma> (lit_neg l)" using assms(3)
    by (auto simp: lit_false_in_def extends_def simp del: lit_true_neg)
  with \<open>lit_true \<sigma> l\<close> show False by simp
qed

text \<open>UNSAT under assumptions: \<open>analyzeFinal\<close> returns a clause of negated
  assumptions entailed by the database.\<close>
theorem unsat_sound_assumptions:
  assumes "solver_inv F0 S" "\<forall>D \<in> set G. D \<in> set (db S)" "G \<Turnstile>c C"
    and "\<forall>l \<in> set C. lit_neg l \<in> set A"
  shows "\<not> sat_under F0 A"
proof (rule final_conflict_unsat_under[OF _ assms(4)])
  show "F0 \<Turnstile>c C"
    using assms(1-3) inv_db_entailed by (auto simp: entails_def models_def)
qed

text \<open>SAT: when search stops with every original clause containing a
  literal true on the trail, the model read off any total extension of the
  trail satisfies the input formula. (The two-watched-literal invariant and
  "all decision variables assigned, no conflict" establish the premise; that
  is a separate obligation of \<open>propagate\<close>/\<open>search\<close>.)\<close>
theorem sat_sound:
  assumes "solver_inv F0 S" "\<forall>C \<in> set (orig S). \<exists>l \<in> set C. l \<in> set (trl S)"
    and "extends \<sigma> (trl S)"
  shows "models \<sigma> F0"
proof -
  have "extends \<sigma> (root S)"
    using assms(1,3) by (auto simp: solver_inv_def extends_def prefix_def)
  moreover have "models \<sigma> (orig S)"
    using assms(2,3) by (rule trail_satisfies_models)
  ultimately show ?thesis using assms(1) by (auto simp: solver_inv_def)
qed

theorem sat_sound_assumptions:
  assumes "solver_inv F0 S" "\<forall>C \<in> set (orig S). \<exists>l \<in> set C. l \<in> set (trl S)"
    and "extends \<sigma> (trl S)" "set A \<subseteq> set (trl S)"
  shows "models \<sigma> F0 \<and> (\<forall>a \<in> set A. lit_true \<sigma> a)"
  using sat_sound[OF assms(1-3)] assms(3,4) by (auto simp: extends_def)

section \<open>Derivation base with root units (INVARIANTS.md, finding A1)\<close>

text \<open>Conflict analysis drops root-false literals and unit clauses are never
  stored, so a learned clause is entailed by the database together with the
  root trail as unit clauses, not by the database alone.\<close>

definition units :: "trail \<Rightarrow> formula" where
  "units M = map (\<lambda>l. [l]) M"

definition base :: "astate \<Rightarrow> formula" where
  "base S = db S @ units (root S)"

lemma models_units [simp]: "models \<sigma> (units M) \<longleftrightarrow> extends \<sigma> M"
  by (auto simp: units_def models_def extends_def clause_true_def)

lemma inv_base_entailed: "solver_inv F0 S \<Longrightarrow> D \<in> set (base S) \<Longrightarrow> F0 \<Turnstile>c D"
  using inv_db_entailed[of F0 S D] inv_root_implied[of F0 S]
  by (auto simp: base_def units_def root_implied_def)

lemma inv_entails_from_base:
  assumes "solver_inv F0 S" "set G \<subseteq> set (base S)" "G \<Turnstile>c C"
  shows "F0 \<Turnstile>c C"
  unfolding entails_def
proof (intro allI impI)
  fix \<sigma> assume "models \<sigma> F0"
  then have "models \<sigma> G"
    using assms(1,2) inv_base_entailed[of F0 S]
    by (auto simp: models_def entails_def)
  with assms(3) show "clause_true \<sigma> C" by (simp add: entails_def)
qed

lemma inv_learn_base:
  "solver_inv F0 S \<Longrightarrow> set G \<subseteq> set (base S) \<Longrightarrow> G \<Turnstile>c C \<Longrightarrow>
   solver_inv F0 (S\<lparr>learnt := learnt S @ [C]\<rparr>)"
  using inv_learn inv_entails_from_base by blast

theorem unsat_sound_base:
  "solver_inv F0 S \<Longrightarrow> set G \<subseteq> set (base S) \<Longrightarrow> G \<Turnstile>c [] \<Longrightarrow> \<not> satisfiable F0"
  using inv_entails_from_base empty_entailed_unsat by blast

theorem unsat_sound_assumptions_base:
  assumes "solver_inv F0 S" "set G \<subseteq> set (base S)" "G \<Turnstile>c C"
    and "\<forall>l \<in> set C. lit_neg l \<in> set A"
  shows "\<not> sat_under F0 A"
  by (rule final_conflict_unsat_under[OF inv_entails_from_base[OF assms(1-3)] assms(4)])

section \<open>Clause order and literal order are irrelevant (finding A2)\<close>

text \<open>\<open>propagate\<close> permutes literals inside stored clauses; \<open>reduceDB\<close>
  permutes the learned clauses.\<close>

lemma clause_true_set_cong: "set C = set D \<Longrightarrow> clause_true \<sigma> C \<longleftrightarrow> clause_true \<sigma> D"
  by (simp add: clause_true_def)

lemma models_set_cong:
  assumes "set ` set F = set ` set G"
  shows "models \<sigma> F \<longleftrightarrow> models \<sigma> G"
proof -
  have "models \<sigma> F \<longleftrightarrow> (\<forall>c \<in> set ` set F. \<exists>l \<in> c. lit_true \<sigma> l)"
    by (auto simp: models_def clause_true_def)
  also have "\<dots> \<longleftrightarrow> (\<forall>c \<in> set ` set G. \<exists>l \<in> c. lit_true \<sigma> l)"
    using assms by simp
  also have "\<dots> \<longleftrightarrow> models \<sigma> G"
    by (auto simp: models_def clause_true_def)
  finally show ?thesis .
qed

lemma solver_inv_cong:
  assumes "solver_inv F0 S"
    and "set ` set (orig S') = set ` set (orig S)"
    and "\<forall>C' \<in> set (learnt S'). \<exists>C \<in> set (learnt S). set C \<subseteq> set C'"
    and "root S' = root S" "trl S' = trl S"
  shows "solver_inv F0 S'"
proof -
  have "models \<sigma> (orig S') \<longleftrightarrow> models \<sigma> (orig S)" for \<sigma>
    using assms(2) by (rule models_set_cong)
  moreover have "F0 \<Turnstile>c C'" if "C' \<in> set (learnt S')" for C'
  proof -
    from assms(3) that obtain C where "C \<in> set (learnt S)" "set C \<subseteq> set C'"
      by (meson bspec)
    with assms(1) show ?thesis by (auto simp: solver_inv_def intro: entails_weaken)
  qed
  ultimately show ?thesis
    using assms(1,4,5) by (auto simp: solver_inv_def)
qed

section \<open>Unit input clauses and the \<open>ok\<close> flag (finding A3)\<close>

text \<open>\<open>addClause\<close> of a unit clause at the root enqueues the literal and does
  not store the clause.\<close>
lemma inv_add_unit:
  assumes "solver_inv F0 S" "trl S = root S" "lit_ok l" "val (trl S) l = None"
  shows "solver_inv (F0 @ [[l]]) (S\<lparr>root := root S @ [l], trl := trl S @ [l]\<rparr>)"
proof -
  let ?S1 = "S\<lparr>orig := orig S @ [[l]]\<rparr>"
  have 1: "solver_inv (F0 @ [[l]]) ?S1"
    by (rule inv_add_clause[OF assms(1)]) simp
  have 2: "solver_inv (F0 @ [[l]]) (?S1\<lparr>root := root ?S1 @ [l], trl := trl ?S1 @ [l]\<rparr>)"
    by (rule inv_root_enqueue[OF 1]) (use assms in \<open>simp_all add: entails_member\<close>)
  have "solver_inv (F0 @ [[l]])
          ((?S1\<lparr>root := root ?S1 @ [l], trl := trl ?S1 @ [l]\<rparr>)\<lparr>orig := orig S\<rparr>)"
    by (rule inv_remove_satisfied[OF 2]) auto
  then show ?thesis by simp
qed

text \<open>The C solver keeps a flag \<open>ok\<close>; once it is false the input formula is
  unsatisfiable and further clauses are ignored.\<close>
definition ainv :: "formula \<Rightarrow> bool \<Rightarrow> astate \<Rightarrow> bool" where
  "ainv F0 ok S \<longleftrightarrow> (ok \<longrightarrow> solver_inv F0 S) \<and> (\<not> ok \<longrightarrow> \<not> satisfiable F0)"

lemma unsat_append: "\<not> satisfiable F \<Longrightarrow> \<not> satisfiable (F @ G)"
  by (auto simp: satisfiable_def)

lemma ainv_not_ok_add: "ainv F0 False S \<Longrightarrow> ainv (F0 @ G) False S'"
  by (simp add: ainv_def unsat_append)

lemma ainv_set_not_ok: "\<not> satisfiable F0 \<Longrightarrow> ainv F0 False S"
  by (simp add: ainv_def)

lemma ainv_ok: "ainv F0 True S \<longleftrightarrow> solver_inv F0 S"
  by (simp add: ainv_def)

lemma unsat_not_sat_under: "\<not> satisfiable F \<Longrightarrow> \<not> sat_under F A"
  by (auto simp: satisfiable_def sat_under_def)

end
