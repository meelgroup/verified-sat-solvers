(* Mathematical layer for the AutoCorres2 verification of the MiniSAT C port.
   Literals are the C port's integer encoding (c/minisat_types.h):
   lit = 2 * var + sign, where sign = True denotes the negative literal.
   Everything here is pure HOL; the connection to the C state is made by
   representation predicates in later theories. *)
theory CNF
  imports Main
begin

section \<open>Literals in the C encoding\<close>

type_synonym lit = int
type_synonym var = nat

definition lit_ok :: "lit \<Rightarrow> bool" where
  "lit_ok l \<longleftrightarrow> 0 \<le> l"

definition lit_var :: "lit \<Rightarrow> var" where
  "lit_var l = nat (l div 2)"

definition lit_sign :: "lit \<Rightarrow> bool" where
  "lit_sign l \<longleftrightarrow> odd l"

definition mk_lit :: "var \<Rightarrow> bool \<Rightarrow> lit" where
  "mk_lit v s = 2 * int v + (if s then 1 else 0)"

text \<open>\<open>ms_lit_neg\<close> flips bit 0 (C: \<open>x ^ 1\<close>).\<close>
definition lit_neg :: "lit \<Rightarrow> lit" where
  "lit_neg l = (if odd l then l - 1 else l + 1)"

lemma lit_var_mk [simp]: "lit_var (mk_lit v s) = v"
  by (simp add: lit_var_def mk_lit_def)

lemma lit_sign_mk [simp]: "lit_sign (mk_lit v s) = s"
  by (simp add: lit_sign_def mk_lit_def)

lemma lit_ok_mk [simp]: "lit_ok (mk_lit v s)"
  by (simp add: lit_ok_def mk_lit_def)

lemma mk_lit_var_sign [simp]: "lit_ok l \<Longrightarrow> mk_lit (lit_var l) (lit_sign l) = l"
  by (simp add: lit_ok_def lit_var_def lit_sign_def mk_lit_def)

lemma lit_neg_neg [simp]: "lit_neg (lit_neg l) = l"
  by (simp add: lit_neg_def)

lemma lit_ok_neg [simp]: "lit_ok (lit_neg l) \<longleftrightarrow> lit_ok l"
  by (auto simp: lit_ok_def lit_neg_def) (metis dual_order.order_iff_strict even_zero)

lemma lit_var_neg [simp]: "lit_var (lit_neg l) = lit_var l"
  by (auto simp: lit_var_def lit_neg_def elim: oddE)

lemma lit_sign_neg [simp]: "lit_sign (lit_neg l) \<longleftrightarrow> \<not> lit_sign l"
  by (simp add: lit_sign_def lit_neg_def)

lemma lit_neg_mk [simp]: "lit_neg (mk_lit v s) = mk_lit v (\<not> s)"
  by (simp add: lit_neg_def mk_lit_def)

lemma lit_neg_ne [simp]: "lit_neg l \<noteq> l"
  by (simp add: lit_neg_def)

lemma lit_eq_iff:
  "lit_ok l \<Longrightarrow> lit_ok l' \<Longrightarrow> l = l' \<longleftrightarrow> lit_var l = lit_var l' \<and> lit_sign l = lit_sign l'"
proof
  assume "lit_ok l" "lit_ok l'" "lit_var l = lit_var l' \<and> lit_sign l = lit_sign l'"
  then have "mk_lit (lit_var l) (lit_sign l) = mk_lit (lit_var l') (lit_sign l')" by simp
  with \<open>lit_ok l\<close> \<open>lit_ok l'\<close> show "l = l'" by simp
qed simp

section \<open>Total assignments, clauses and formulas\<close>

type_synonym assignment = "var \<Rightarrow> bool"
type_synonym clause = "lit list"
type_synonym formula = "clause list"

definition lit_true :: "assignment \<Rightarrow> lit \<Rightarrow> bool" where
  "lit_true \<sigma> l \<longleftrightarrow> \<sigma> (lit_var l) \<noteq> lit_sign l"

definition clause_true :: "assignment \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_true \<sigma> C \<longleftrightarrow> (\<exists>l \<in> set C. lit_true \<sigma> l)"

definition models :: "assignment \<Rightarrow> formula \<Rightarrow> bool" where
  "models \<sigma> F \<longleftrightarrow> (\<forall>C \<in> set F. clause_true \<sigma> C)"

definition satisfiable :: "formula \<Rightarrow> bool" where
  "satisfiable F \<longleftrightarrow> (\<exists>\<sigma>. models \<sigma> F)"

text \<open>Assumptions are a list of literals that must all hold.\<close>
definition sat_under :: "formula \<Rightarrow> lit list \<Rightarrow> bool" where
  "sat_under F A \<longleftrightarrow> (\<exists>\<sigma>. models \<sigma> F \<and> (\<forall>a \<in> set A. lit_true \<sigma> a))"

definition entails :: "formula \<Rightarrow> clause \<Rightarrow> bool" (infix "\<Turnstile>c" 50) where
  "F \<Turnstile>c C \<longleftrightarrow> (\<forall>\<sigma>. models \<sigma> F \<longrightarrow> clause_true \<sigma> C)"

definition equiv_models :: "formula \<Rightarrow> formula \<Rightarrow> bool" where
  "equiv_models F G \<longleftrightarrow> (\<forall>\<sigma>. models \<sigma> F \<longleftrightarrow> models \<sigma> G)"

lemma lit_true_neg [simp]: "lit_true \<sigma> (lit_neg l) \<longleftrightarrow> \<not> lit_true \<sigma> l"
  by (simp add: lit_true_def)

lemma models_append [simp]: "models \<sigma> (F @ G) \<longleftrightarrow> models \<sigma> F \<and> models \<sigma> G"
  by (auto simp: models_def)

lemma models_Cons [simp]: "models \<sigma> (C # F) \<longleftrightarrow> clause_true \<sigma> C \<and> models \<sigma> F"
  by (simp add: models_def)

lemma models_Nil [simp]: "models \<sigma> []"
  by (simp add: models_def)

lemma clause_true_Nil [simp]: "\<not> clause_true \<sigma> []"
  by (simp add: clause_true_def)

lemma clause_true_Cons [simp]: "clause_true \<sigma> (l # C) \<longleftrightarrow> lit_true \<sigma> l \<or> clause_true \<sigma> C"
  by (simp add: clause_true_def)

lemma entails_member: "C \<in> set F \<Longrightarrow> F \<Turnstile>c C"
  by (simp add: entails_def models_def)

lemma entails_weaken: "F \<Turnstile>c C \<Longrightarrow> set C \<subseteq> set D \<Longrightarrow> F \<Turnstile>c D"
  by (auto simp: entails_def clause_true_def)

lemma empty_entailed_unsat: "F \<Turnstile>c [] \<Longrightarrow> \<not> satisfiable F"
  by (simp add: entails_def satisfiable_def)

text \<open>Adding entailed clauses does not change the models.\<close>
lemma equiv_models_add_entailed:
  "\<forall>C \<in> set G. F \<Turnstile>c C \<Longrightarrow> equiv_models F (F @ G)"
  by (auto simp: equiv_models_def entails_def models_def)

lemma entails_mono: "F \<Turnstile>c C \<Longrightarrow> set F \<subseteq> set G \<Longrightarrow> G \<Turnstile>c C"
  by (auto simp: entails_def models_def)

lemma entails_equiv: "equiv_models F G \<Longrightarrow> F \<Turnstile>c C \<longleftrightarrow> G \<Turnstile>c C"
  by (simp add: equiv_models_def entails_def)

section \<open>Resolution\<close>

text \<open>Resolving \<open>C\<close> (containing \<open>l\<close>) with \<open>D\<close> (containing \<open>lit_neg l\<close>).
  MiniSat's conflict analysis is a sequence of such steps; its learned clause
  is entailed by the clause database.\<close>
definition resolve :: "lit \<Rightarrow> clause \<Rightarrow> clause \<Rightarrow> clause" where
  "resolve l C D = filter (\<lambda>x. x \<noteq> l) C @ filter (\<lambda>x. x \<noteq> lit_neg l) D"

lemma resolve_sound:
  assumes "F \<Turnstile>c C" "F \<Turnstile>c D" "l \<in> set C" "lit_neg l \<in> set D"
  shows "F \<Turnstile>c resolve l C D"
  unfolding entails_def
proof (intro allI impI)
  fix \<sigma> assume m: "models \<sigma> F"
  then obtain x where x: "x \<in> set C" "lit_true \<sigma> x"
    using assms(1) by (auto simp: entails_def clause_true_def)
  obtain y where y: "y \<in> set D" "lit_true \<sigma> y"
    using assms(2) m by (auto simp: entails_def clause_true_def)
  show "clause_true \<sigma> (resolve l C D)"
  proof (cases "x = l")
    case True
    then have "y \<noteq> lit_neg l" using x y by auto
    then show ?thesis using y by (auto simp: resolve_def clause_true_def)
  next
    case False
    then show ?thesis using x by (auto simp: resolve_def clause_true_def)
  qed
qed

section \<open>Partial assignments (the trail)\<close>

text \<open>A trail is the list of literals made true, in order. MiniSat's
  \<open>assigns\<close> array is the induced partial assignment.\<close>
type_synonym trail = "lit list"

definition trail_consistent :: "trail \<Rightarrow> bool" where
  "trail_consistent M \<longleftrightarrow> distinct (map lit_var M) \<and> (\<forall>l \<in> set M. lit_ok l)"

definition val :: "trail \<Rightarrow> lit \<Rightarrow> bool option" where
  "val M l = (if l \<in> set M then Some True else if lit_neg l \<in> set M then Some False else None)"

definition lit_false_in :: "trail \<Rightarrow> lit \<Rightarrow> bool" where
  "lit_false_in M l \<longleftrightarrow> lit_neg l \<in> set M"

text \<open>Literals on the trail are each implied by the formula together with the
  decision literals preceding them. For the soundness theorems the essential
  instance is level 0: every root-level trail literal is entailed by the
  formula.\<close>
definition root_implied :: "formula \<Rightarrow> trail \<Rightarrow> bool" where
  "root_implied F M \<longleftrightarrow> (\<forall>l \<in> set M. F \<Turnstile>c [l])"

text \<open>A total assignment extends a trail.\<close>
definition extends :: "assignment \<Rightarrow> trail \<Rightarrow> bool" where
  "extends \<sigma> M \<longleftrightarrow> (\<forall>l \<in> set M. lit_true \<sigma> l)"

text \<open>If every clause has a literal true on the trail, any total extension
  of the trail is a model. This is the shape of MiniSat's SAT answer: the
  model array is read off the final trail.\<close>
lemma trail_satisfies_models:
  "\<forall>C \<in> set F. \<exists>l \<in> set C. l \<in> set M \<Longrightarrow> extends \<sigma> M \<Longrightarrow> models \<sigma> F"
  by (fastforce simp: models_def clause_true_def extends_def)

text \<open>Conflict at the root: a clause all of whose literals are false on a
  root-implied trail makes the formula unsatisfiable.\<close>
lemma root_conflict_unsat:
  assumes "root_implied F M" "C \<in> set F" "\<forall>l \<in> set C. lit_false_in M l"
  shows "\<not> satisfiable F"
proof
  assume "satisfiable F"
  then obtain \<sigma> where m: "models \<sigma> F" by (auto simp: satisfiable_def)
  then obtain l where "l \<in> set C" "lit_true \<sigma> l"
    using assms(2) by (auto simp: models_def clause_true_def)
  moreover from this assms(3) have "lit_neg l \<in> set M" by (simp add: lit_false_in_def)
  then have "lit_true \<sigma> (lit_neg l)"
    using assms(1) m by (auto simp: root_implied_def entails_def)
  ultimately show False by simp
qed

text \<open>UNSAT under assumptions: MiniSat's \<open>analyzeFinal\<close> produces a clause of
  negated assumptions entailed by the formula.\<close>
lemma final_conflict_unsat_under:
  assumes "F \<Turnstile>c C" "\<forall>l \<in> set C. lit_neg l \<in> set A"
  shows "\<not> sat_under F A"
proof
  assume "sat_under F A"
  then obtain \<sigma> where m: "models \<sigma> F" and a: "\<forall>a \<in> set A. lit_true \<sigma> a"
    by (auto simp: sat_under_def)
  then obtain l where "l \<in> set C" "lit_true \<sigma> l"
    using assms(1) by (auto simp: entails_def clause_true_def)
  with assms(2) a show False by (metis lit_true_neg)
qed

end
