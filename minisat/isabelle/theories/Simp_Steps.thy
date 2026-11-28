(* Pure step layer of the simplifier (c/minisat_simp.c; source
   simp/SimpSolver.cc). isabelle/SIMP_PLAN.md, "Pure layer".

   State: the record sst holds the core state cst (sb) plus the fields of
   MsSimpSolver (c/minisat_simp.h) at HOL types. The later heap-level
   predicate simp_rep maps the C struct to sst. Everything the soundness
   argument needs is read off sst through the view sv:
     vcur   live original clauses (in cls, alive, mark 0) and root units;
     vE     the elimclauses words;
     velim, vfroz, vdec   eliminated / frozen / decision variables;
     vn     the number of variables.
   Invariant linv (I1-I4 of the plan) is stated on views; occ_ok (I5) on the
   occurrence lists. Step lemmas take the effect of a C operation as
   hypotheses on the views before and after, so a C-level spec only has to
   establish those effects. The core's zombie slots (K2) are not live and
   never in vcur; they only have to be present arena slots (queue_ok).

   This theory imports no AutoCorres theory. *)
theory Simp_Steps
  imports Simp_Model
begin

section ‹The simp state›

record sst =
  sb            :: cst
  s_frozen      :: "int list"
  s_elim        :: "int list"
  s_touched     :: "int list"
  s_nocc        :: "int list"
  s_dirty_occ   :: "int list"
  s_occ         :: "(32 word list × bool) list"   ― ‹(refs, dirty) per variable›
  s_ecl         :: "32 word list"                 ― ‹‹elimclauses› words›
  s_queue       :: "32 word list"                 ― ‹‹subsumption› contents›
  s_eheap       :: "int list"
  s_eix         :: "int list"
  s_tmpunit     :: "32 word"
  s_elimorder   :: int
  s_bwd_assigns :: int
  s_ntouched    :: int
  s_grow        :: int
  s_clause_lim  :: int
  s_subsumption_lim :: int
  s_merges      :: int
  s_asymm_lits  :: int
  s_elim_vars   :: int
  s_garbage_frac :: "64 word"
  s_use_simp    :: bool
  s_use_asymm   :: bool
  s_use_rcheck  :: bool
  s_use_elim    :: bool

section ‹Views›

text ‹A live original clause: in ‹clauses›, alive in the arena, mark 0.
  Lazily removed clauses (mark 1, still in ‹clauses›), the dummy unit
  (not in ‹clauses›) and zombies are not live.›
definition slive :: "sst ⇒ 32 word ⇒ bool" where
  "slive S r ⟷ r ∈ set (cls (sb S)) ∧ alive (ar (sb S)) r ∧ c_mark (cl (sb S) r) = 0"

definition scur :: "sst ⇒ formula" where
  "scur S = map (clits (sb S)) (filter (slive S) (cls (sb S))) @ units (root (α (sb S)))"

definition selim :: "sst ⇒ var set" where
  "selim S = {v. v < nv (sb S) ∧ s_elim S ! v ≠ 0}"

definition sfroz :: "sst ⇒ var set" where
  "sfroz S = {v. v < nv (sb S) ∧ s_frozen S ! v ≠ 0}"

definition sdec :: "sst ⇒ var set" where
  "sdec S = {v. v < nv (sb S) ∧ dec (sb S) ! v ≠ 0}"

record sview =
  vcur  :: formula
  vE    :: "32 word list"
  velim :: "var set"
  vfroz :: "var set"
  vdec  :: "var set"
  vn    :: nat

definition sv :: "sst ⇒ sview" where
  "sv S = ⦇vcur = scur S, vE = s_ecl S, velim = selim S, vfroz = sfroz S, vdec = sdec S,
           vn = nv (sb S)⦈"

section ‹The logical invariant (I1-I4)›

definition fvars :: "formula ⇒ var set" where
  "fvars F = (⋃C∈set F. lit_var ` set C)"

definition clause_ok :: "nat ⇒ clause ⇒ bool" where
  "clause_ok n C ⟷ (∀l∈set C. valid_lit n l) ∧ distinct (map lit_var C)"

text ‹Model vectors handed to ‹ext›: values 0/1/2 on the first ‹n›
  variables, defined (0/1) outside ‹X›.›
definition dfd :: "nat ⇒ var set ⇒ int list ⇒ bool" where
  "dfd n X M ⟷ n ≤ length M ∧ (∀u<n. M ! u ∈ {0, 1, 2}) ∧ (∀u<n. u ∉ X ⟶ M ! u ∈ {0, 1})"

text ‹I4: the stack is a sequence of well-formed records, every pivot is
  eliminated, every eliminated variable has a default unit record.›
definition erecs_ok :: "nat ⇒ var set ⇒ 32 word list ⇒ bool" where
  "erecs_ok n X E ⟷
     (∃Rs. ewf_recs n E Rs ∧ rpiv Rs ⊆ X ∧ (∀v∈X. ∃x. [x] ∈ set Rs ∧ lit_var x = v))"

definition linv :: "formula ⇒ sview ⇒ bool" where
  "linv F V ⟷
     vn V < 1073741823 ∧
     (∀C∈set F. ∀l∈set C. valid_lit (vn V) l) ∧
     (∀C∈set (vcur V). clause_ok (vn V) C) ∧
     (∀C∈set (vcur V). F ⊨c C) ∧
     (∀M. dfd (vn V) (velim V) M ⟶ models (asg M) (vcur V) ⟶ models (asg (ext (vE V) M)) F) ∧
     (∀v∈velim V. v < vn V ∧ v ∉ fvars (vcur V) ∧ v ∉ vdec V ∧ v ∉ vfroz V) ∧
     erecs_ok (vn V) (velim V) (vE V)"

lemma linvD:
  assumes "linv F V"
  shows "vn V < 1073741823" "∀C∈set F. ∀l∈set C. valid_lit (vn V) l"
    "∀C∈set (vcur V). clause_ok (vn V) C" "∀C∈set (vcur V). F ⊨c C"
    "⋀M. dfd (vn V) (velim V) M ⟹ models (asg M) (vcur V) ⟹ models (asg (ext (vE V) M)) F"
    "∀v∈velim V. v < vn V ∧ v ∉ fvars (vcur V) ∧ v ∉ vdec V ∧ v ∉ vfroz V"
    "erecs_ok (vn V) (velim V) (vE V)"
  using assms unfolding linv_def by blast+

lemma valid_lit_mono: "valid_lit n l ⟹ n ≤ m ⟹ valid_lit m l"
  by (auto simp: valid_lit_def)

lemma valid_wlit: "n < 1073741823 ⟹ valid_lit n l ⟹ wlit l"
  by (auto simp: valid_lit_def wlit_def lit_var_def)

lemma clause_ok_length: "clause_ok n C ⟹ length C ≤ n"
proof -
  assume c: "clause_ok n C"
  have "length C = card (lit_var ` set C)"
    using c by (simp add: clause_ok_def distinct_card[symmetric] distinct_map card_image)
  also have "… ≤ card {..<n}"
    using c by (intro card_mono) (auto simp: clause_ok_def valid_lit_def)
  finally show ?thesis by simp
qed

lemma clause_ok_rwf:
  assumes "clause_ok n C" "C ≠ []" "n < 1073741823" "n ≤ m"
  shows "rwf m C"
proof -
  have "length C < 2 ^ 32" using clause_ok_length[OF assms(1)] assms(3) by simp
  then show ?thesis using assms valid_wlit by (auto simp: rwf_def clause_ok_def valid_lit_def)
qed

lemma ewf_recs_mono: "ewf_recs n E Rs ⟹ n ≤ m ⟹ ewf_recs m E Rs"
  unfolding ewf_recs_def rwf_def by (meson less_le_trans)

lemma rpiv_append: "rpiv (A @ B) = rpiv A ∪ rpiv B"
  by (auto simp: rpiv_def)

lemma erecs_ok_ewf: "erecs_ok n X E ⟹ ewf n E"
  by (auto simp: erecs_ok_def ewf_def)

text ‹Off the eliminated variables, ‹ext› changes nothing.›
lemma erecs_ext_other:
  assumes "erecs_ok n X E" "u ∉ X"
  shows "ext E M ! u = M ! u" "length (ext E M) = length M"
proof -
  obtain Rs where "ewf_recs n E Rs" "rpiv Rs ⊆ X" using assms(1) by (auto simp: erecs_ok_def)
  then show "ext E M ! u = M ! u" "length (ext E M) = length M"
    using assms(2) ext_other length_ext by blast+
qed

lemma erecs_asg_other: "erecs_ok n X E ⟹ u ∉ X ⟹ asg (ext E M) u = asg M u"
  using erecs_ext_other[of n X E u M] by (simp add: asg_def)

lemma erecs_lit_true_other:
  "erecs_ok n X E ⟹ lit_var l ∉ X ⟹ lit_true (asg (ext E M)) l ⟷ lit_true (asg M) l"
  by (simp add: lit_true_def erecs_asg_other)

section ‹Transfer theorems›

text ‹SAT: a model vector defined on all non-eliminated variables that
  satisfies the current clauses extends (‹ms_simp_extend_model›) to a
  total model of the input formula, agreeing on the non-eliminated
  variables (so it keeps assumptions on them).›
theorem simp_sat_transfer:
  assumes inv: "linv F V" and d: "dfd (vn V) (velim V) M" and m: "models (asg M) (vcur V)"
  shows "models (asg (ext (vE V) M)) F"
    and "∀u<vn V. ext (vE V) M ! u ∈ {0, 1}"
    and "length (ext (vE V) M) = length M"
    and "∀a∈set A. lit_var a ∉ velim V ∧ lit_true (asg M) a ⟶ lit_true (asg (ext (vE V) M)) a"
proof -
  note D = linvD[OF inv]
  show "models (asg (ext (vE V) M)) F" using D(5)[OF d m] .
  obtain Rs where e: "ewf_recs (vn V) (vE V) Rs" and p: "rpiv Rs ⊆ velim V"
    and u: "∀v∈velim V. ∃x. [x] ∈ set Rs ∧ lit_var x = v"
    using D(7) by (auto simp: erecs_ok_def)
  show "length (ext (vE V) M) = length M" using length_ext[OF e] .
  show "∀u<vn V. ext (vE V) M ! u ∈ {0, 1}"
  proof (intro allI impI)
    fix w assume w: "w < vn V"
    show "ext (vE V) M ! w ∈ {0, 1}"
    proof (cases "w ∈ velim V")
      case True
      then obtain x where "[x] ∈ set Rs" "lit_var x = w" using u by blast
      then show ?thesis using ext_total_unit[OF e, of x M] w d by (auto simp: dfd_def)
    next
      case False
      then have "w ∉ rpiv Rs" using p by blast
      then have "ext (vE V) M ! w = M ! w" using ext_other[OF e] by blast
      then show ?thesis using d w False by (simp add: dfd_def)
    qed
  qed
  show "∀a∈set A. lit_var a ∉ velim V ∧ lit_true (asg M) a ⟶ lit_true (asg (ext (vE V) M)) a"
    using erecs_lit_true_other[OF D(7)] by blast
qed

text ‹UNSAT: the current clauses are entailed by the input formula.›
theorem simp_unsat_transfer: "linv F V ⟹ sat_under F A ⟹ sat_under (vcur V) A"
  using linvD(4)[of F V] by (auto simp: sat_under_def entails_def models_def)

corollary simp_unsat_transfer': "linv F V ⟹ ¬ satisfiable (vcur V) ⟹ ¬ satisfiable F"
proof
  assume l: "linv F V" and u: "¬ satisfiable (vcur V)" and s: "satisfiable F"
  then obtain σ where "models σ F" by (auto simp: satisfiable_def)
  then have "models σ (vcur V)" using linvD(4)[OF l] by (auto simp: entails_def models_def)
  then show False using u by (auto simp: satisfiable_def)
qed

text ‹Bridge from the core's SAT postcondition (‹solve_post›: every
  assignment agreeing with the defined model entries satisfies the core
  formula ‹G›) to the hypothesis of ‹simp_sat_transfer›.›
lemma core_model_cur:
  assumes "length M = n" "∀σ. (∀v<n. M ! v ≠ 2 ⟶ σ v = (M ! v = 0)) ⟶ models σ Gs"
    and "equiv_models Gs cur"
  shows "models (asg M) cur"
  using assms by (auto simp: asg_def equiv_models_def)

lemma linv_conflict: "linv F V ⟹ vcur V ⊨c [] ⟹ ¬ satisfiable F"
  using simp_unsat_transfer' empty_entailed_unsat by blast

lemma units_conflict: "[x] ∈ set Gs ⟹ [lit_neg x] ∈ set Gs ⟹ Gs ⊨c []"
  unfolding entails_def models_def by (metis clause_true_Cons clause_true_Nil lit_true_neg)

section ‹Steps on views›

text ‹The parts of the view a clause step leaves alone.›
definition vframe :: "sview ⇒ sview ⇒ bool" where
  "vframe V V' ⟷
     vE V' = vE V ∧ velim V' = velim V ∧ vn V' = vn V ∧
     velim V ∩ vdec V' = {} ∧ velim V ∩ vfroz V' = {}"

definition cur_ok :: "sview ⇒ formula ⇒ bool" where
  "cur_ok V Gs ⟷ (∀D∈set Gs. clause_ok (vn V) D ∧ (∀l∈set D. lit_var l ∉ velim V))"

lemma linv_init:
  "n < 1073741823 ⟹ linv [] ⦇vcur = [], vE = [], velim = {}, vfroz = Fr, vdec = Dc, vn = n⦈"
  by (auto simp: linv_def erecs_ok_def ewf_recs_def rpiv_def)

text ‹New variable (‹ms_simp_new_var›).›
lemma linv_new_var:
  assumes "linv F V" "vcur V' = vcur V" "vE V' = vE V" "velim V' = velim V" "vn V' = Suc (vn V)"
    "vn V' < 1073741823" "velim V ∩ vdec V' = {}" "velim V ∩ vfroz V' = {}"
  shows "linv F V'"
proof -
  note D = linvD[OF assms(1)]
  have "dfd (vn V) (velim V) M" if "dfd (vn V') (velim V) M" for M using that assms(5) by (auto simp: dfd_def)
  moreover have "erecs_ok (vn V') (velim V) (vE V)"
    using D(7) assms(5) ewf_recs_mono[of "vn V" _ _ "vn V'"] by (auto simp: erecs_ok_def)
  moreover have "∀C∈set F. ∀l∈set C. valid_lit (vn V') l"
    using D(2) assms(5) valid_lit_mono[of "vn V" _ "vn V'"] by simp
  moreover have "∀C∈set (vcur V'). clause_ok (vn V') C"
    using D(3) assms(2,5) valid_lit_mono[of "vn V" _ "vn V'"] by (simp add: clause_ok_def)
  moreover have "∀v∈velim V'. v < vn V' ∧ v ∉ fvars (vcur V') ∧ v ∉ vdec V' ∧ v ∉ vfroz V'"
    using D(6) assms(2,4,5,7,8) by auto
  ultimately show ?thesis using D(4,5) assms(2-6) unfolding linv_def by simp
qed

text ‹The general clause step: every new clause is entailed by the old
  current clauses, and the new current clauses imply the old ones. Covers
  subsumption, strengthening, root units, propagation, the cleanup of
  removed clauses and garbage collection.›
theorem linv_replace:
  assumes inv: "linv F V" and fr: "vframe V V'"
    and ent: "∀D∈set (vcur V'). vcur V ⊨c D"
    and sem: "∀σ. models σ (vcur V') ⟶ models σ (vcur V)"
    and ok: "cur_ok V (vcur V')"
  shows "linv F V'"
proof -
  note D = linvD[OF inv]
  have I1: "∀C∈set (vcur V'). F ⊨c C"
    using ent D(4) by (auto simp: entails_def models_def)
  have I2: "models (asg (ext (vE V') M)) F" if "dfd (vn V') (velim V') M" "models (asg M) (vcur V')" for M
    using D(5)[of M] that sem fr by (simp add: vframe_def)
  have I3: "∀v∈velim V'. v < vn V' ∧ v ∉ fvars (vcur V') ∧ v ∉ vdec V' ∧ v ∉ vfroz V'"
    using D(6) ok fr by (auto simp: vframe_def cur_ok_def fvars_def)
  show ?thesis using D I1 I2 I3 ok fr by (simp add: linv_def vframe_def cur_ok_def)
qed

text ‹Input clause (‹ms_simp_add_clause›; its variables are not
  eliminated, line 189). ‹vcur V'› is the result of the core's
  normalisation: it implies the old clauses and ‹C›, and its new clauses
  follow from the old ones and ‹C›.›
theorem linv_add:
  assumes inv: "linv F V" and fr: "vframe V V'"
    and C: "∀l∈set C. valid_lit (vn V) l ∧ lit_var l ∉ velim V"
    and ent: "∀D∈set (vcur V'). (vcur V @ [C]) ⊨c D"
    and sem: "∀σ. models σ (vcur V') ⟶ models σ (vcur V) ∧ clause_true σ C"
    and ok: "cur_ok V (vcur V')"
  shows "linv (F @ [C]) V'"
proof -
  note D = linvD[OF inv]
  have I1: "∀D∈set (vcur V'). (F @ [C]) ⊨c D"
    using ent D(4) by (auto simp: entails_def models_def)
  have I2: "models (asg (ext (vE V') M)) (F @ [C])"
    if d: "dfd (vn V') (velim V') M" and m: "models (asg M) (vcur V')" for M
  proof -
    have d': "dfd (vn V) (velim V) M" using d fr by (simp add: vframe_def)
    have "models (asg (ext (vE V) M)) F" using D(5)[OF d'] m sem by blast
    moreover have "clause_true (asg (ext (vE V) M)) C"
    proof -
      obtain l where "l ∈ set C" "lit_true (asg M) l" using sem m by (auto simp: clause_true_def)
      then show ?thesis using erecs_lit_true_other[OF D(7), of l M] C by (auto simp: clause_true_def)
    qed
    ultimately show ?thesis using fr by (simp add: vframe_def)
  qed
  have I3: "∀v∈velim V'. v < vn V' ∧ v ∉ fvars (vcur V') ∧ v ∉ vdec V' ∧ v ∉ vfroz V'"
    using D(6) ok fr by (auto simp: vframe_def cur_ok_def fvars_def)
  show ?thesis using D I1 I2 I3 ok fr C by (simp add: linv_def vframe_def cur_ok_def)
qed

lemma cur_ok_old: "linv F V ⟹ set Gs ⊆ set (vcur V) ⟹ cur_ok V Gs"
  using linvD(3,6)[of F V] by (fastforce simp: cur_ok_def fvars_def)

text ‹Subsumption removal (‹backward_subsumption›, line 445; also by the
  dummy unit, whose literal is a root unit of ‹vcur›).›
theorem linv_subsume:
  assumes inv: "linv F V" and fr: "vframe V V'"
    and sub: "set (vcur V') ⊆ set (vcur V)"
    and cov: "∀C∈set (vcur V). ∃D∈set (vcur V'). set D ⊆ set C"
  shows "linv F V'"
proof (rule linv_replace[OF inv fr])
  show "∀D∈set (vcur V'). vcur V ⊨c D" using sub entails_member by blast
  show "∀σ. models σ (vcur V') ⟶ models σ (vcur V)"
    using cov by (fastforce simp: models_def clause_true_def)
  show "cur_ok V (vcur V')" using cur_ok_old[OF inv sub] .
qed

text ‹Self-subsuming strengthening (‹ms_simp_strengthen_clause›): ‹D›
  and ‹C› are current, ‹D› without ‹l› is contained in ‹C›, ‹C›
  contains ‹lit_neg l›; ‹C› is replaced by ‹C' = removeAll (lit_neg l) C›.
  The same lemma covers strengthening to a unit (‹C'› then appears as a
  root unit), and strengthening by the dummy unit (‹D = [l]›).›
theorem linv_strengthen:
  assumes inv: "linv F V" and fr: "vframe V V'"
    and DC: "D ∈ set (vcur V)" "C ∈ set (vcur V)" "l ∈ set D" "lit_neg l ∈ set C"
      "set D - {l} ⊆ set C"
    and cur': "set (vcur V) - {C} ⊆ set (vcur V')" "set (vcur V') ⊆ insert (removeAll (lit_neg l) C) (set (vcur V))"
      "removeAll (lit_neg l) C ∈ set (vcur V')"
  shows "linv F V'"
proof -
  let ?C' = "removeAll (lit_neg l) C"
  note Dn = linvD[OF inv]
  have okD: "clause_ok (vn V) D" and okC: "clause_ok (vn V) C" using Dn(3) DC by auto
  have nD: "lit_neg l ∉ set D"
  proof
    assume "lit_neg l ∈ set D"
    then have "lit_neg l = l" using distinct_var_eq[of D "lit_neg l" l] okD DC(3) by (simp add: clause_ok_def)
    then show False by simp
  qed
  have "vcur V ⊨c resolve l D C"
    using resolve_sound[OF entails_member[OF DC(1)] entails_member[OF DC(2)] DC(3,4)] .
  moreover have "set (resolve l D C) ⊆ set ?C'"
    using DC(5) nD by (auto simp: resolve_def)
  ultimately have entC': "vcur V ⊨c ?C'" by (rule entails_weaken)
  show ?thesis
  proof (rule linv_replace[OF inv fr])
    show "∀E∈set (vcur V'). vcur V ⊨c E"
      using cur'(2) entC' entails_member by blast
    show "∀σ. models σ (vcur V') ⟶ models σ (vcur V)"
    proof (intro allI impI)
      fix σ assume m: "models σ (vcur V')"
      have "clause_true σ ?C'" using m cur'(3) by (simp add: models_def)
      then have "clause_true σ C" by (auto simp: clause_true_def)
      then show "models σ (vcur V)" using m cur'(1) by (auto simp: models_def)
    qed
    have okC': "clause_ok (vn V) ?C' ∧ (∀l∈set ?C'. lit_var l ∉ velim V)"
    proof -
      have "cur_ok V [C]" using cur_ok_old[OF inv] DC(2) by simp
      then show ?thesis by (auto simp: cur_ok_def clause_ok_def removeAll_filter_not_eq distinct_map_filter)
    qed
    show "cur_ok V (vcur V')"
      unfolding cur_ok_def
    proof
      fix E assume E: "E ∈ set (vcur V')"
      show "clause_ok (vn V) E ∧ (∀l∈set E. lit_var l ∉ velim V)"
      proof (cases "E = ?C'")
        case True then show ?thesis using okC' by simp
      next
        case False
        then have "E ∈ set (vcur V)" using E cur'(2) by blast
        then show ?thesis using cur_ok_old[OF inv, of "[E]"] by (simp add: cur_ok_def)
      qed
    qed
  qed
qed

text ‹The dummy unit ‹bwdsub_tmpunit› (lines 398-406) carries a root
  literal ‹l›, i.e. a unit ‹[l]› of ‹vcur›: it subsumes the clauses containing
  ‹l› and strengthens those containing ‹lit_neg l›.›
corollary linv_unit_subsume:
  assumes "linv F V" "vframe V V'" "[l] ∈ set (vcur V')" "set (vcur V') ⊆ set (vcur V)"
    and "∀C∈set (vcur V) - set (vcur V'). l ∈ set C"
  shows "linv F V'"
proof (rule linv_subsume[OF assms(1,2,4)])
  show "∀C∈set (vcur V). ∃D∈set (vcur V'). set D ⊆ set C"
  proof
    fix C assume C: "C ∈ set (vcur V)"
    show "∃D∈set (vcur V'). set D ⊆ set C"
    proof (cases "C ∈ set (vcur V')")
      case True then show ?thesis by blast
    next
      case False then show ?thesis using assms(3,5) C by (intro bexI[of _ "[l]"]) auto
    qed
  qed
qed

corollary linv_unit_strengthen:
  assumes "linv F V" "vframe V V'" "[l] ∈ set (vcur V)" "C ∈ set (vcur V)" "lit_neg l ∈ set C"
    and "set (vcur V) - {C} ⊆ set (vcur V')" "set (vcur V') ⊆ insert (removeAll (lit_neg l) C) (set (vcur V))"
      "removeAll (lit_neg l) C ∈ set (vcur V')"
  shows "linv F V'"
  by (rule linv_strengthen[OF assms(1,2,3,4) _ assms(5) _ assms(6-8)]) simp_all

text ‹Root unit (enqueue at level 0 and root propagation): an entailed unit
  on a non-eliminated variable is added.›
theorem linv_root_unit:
  assumes inv: "linv F V" and fr: "vframe V V'"
    and cur': "set (vcur V') = insert [y] (set (vcur V))"
    and y: "vcur V ⊨c [y]" "valid_lit (vn V) y" "lit_var y ∉ velim V"
  shows "linv F V'"
proof (rule linv_replace[OF inv fr])
  show "∀D∈set (vcur V'). vcur V ⊨c D" using cur' y(1) entails_member by auto
  show "∀σ. models σ (vcur V') ⟶ models σ (vcur V)" using cur' by (auto simp: models_def)
  show "cur_ok V (vcur V')"
    using cur' y cur_ok_old[OF inv, of "vcur V"] by (auto simp: cur_ok_def clause_ok_def)
qed

text ‹Steps that keep the clause set (occurrence cleaning, the cleanup of
  removed clauses, garbage collection with reference renaming).›
theorem linv_same:
  "linv F V ⟹ vframe V V' ⟹ set (vcur V') = set (vcur V) ⟹ linv F V'"
  by (rule linv_subsume) auto

section ‹Variable elimination›

text ‹‹ms_simp_eliminate_var› on ‹v› (not eliminated, not frozen, not on
  the trail, so no root unit mentions it). ‹S› are the recorded clauses
  (containing ‹p›), ‹Q› the others (containing ‹lit_neg p›); together they
  are the current clauses on ‹v› (occurrence completeness, ‹occ_exact›).
  The records and the default unit ‹lit_neg p› are pushed; afterwards the
  current clauses no longer mention ‹v›, are entailed by the old ones, and
  imply the old clauses without ‹v› and all resolvents (the C adds the
  non-tautological merges, ‹merge_resolve_true›).›
theorem linv_elim:
  assumes inv: "linv F V"
    and v: "v < vn V" "v ∉ velim V" "v ∉ vfroz V" "lit_var p = v" "lit_ok p"
    and S: "∀C∈set S. C ∈ set (vcur V) ∧ p ∈ set C"
    and Q: "∀D∈set Q. D ∈ set (vcur V) ∧ lit_neg p ∈ set D"
    and occ: "∀C∈set (vcur V). v ∈ lit_var ` set C ⟶ C ∈ set S ∪ set Q"
    and E': "vE V' = vE V @ concat (map (rec_clause v) S) @ rec_unit (lit_neg p)"
    and fr: "velim V' = insert v (velim V)" "vn V' = vn V"
      "insert v (velim V) ∩ vdec V' = {}" "insert v (velim V) ∩ vfroz V' = {}"
    and ent: "∀D∈set (vcur V'). vcur V ⊨c D"
    and sem: "∀σ. models σ (vcur V') ⟶
                (∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true σ C) ∧
                (∀C∈set S. ∀D∈set Q. clause_true σ (resolve p C D))"
    and ok: "∀D∈set (vcur V'). clause_ok (vn V) D ∧ (∀l∈set D. lit_var l ∉ insert v (velim V))"
  shows "linv F V'"
proof -
  note Dn = linvD[OF inv]
  let ?n = "vn V" and ?new = "concat (map (rec_clause v) S) @ rec_unit (lit_neg p)"
  have pv: "valid_lit ?n p" using v by (simp add: valid_lit_def lit_ok_def)
  have wp: "wlit p" using valid_wlit[OF Dn(1) pv] .
  have okS: "C ∈ set S ⟹ clause_ok ?n C" for C using S Dn(3) by auto
  have okQ: "D ∈ set Q ⟹ clause_ok ?n D" for D using Q Dn(3) by auto
  have rwfS: "C ∈ set S ⟹ rwf m C" if "?n ≤ m" for C m
    using clause_ok_rwf[OF okS _ Dn(1) that] S by fastforce
  have SS0: "∀C∈set S. p ∈ set C ∧ distinct (map lit_var C) ∧ rwf ?n C"
    using S okS rwfS[OF order_refl] by (auto simp: clause_ok_def)
  note er = elim_recs[OF v(4) wp v(1) SS0]
  have recs: "ewf_recs ?n ?new (map (rec_lits v) S @ [[lit_neg p]])" using er(1) .
  have piv: "rpiv (map (rec_lits v) S @ [[lit_neg p]]) = {v}" using er(2) .
  obtain Rs where Rs: "ewf_recs ?n (vE V) Rs" "rpiv Rs ⊆ velim V"
    "∀u∈velim V. ∃x. [x] ∈ set Rs ∧ lit_var x = u"
    using Dn(7) by (auto simp: erecs_ok_def)
  have noelim: "C ∈ set (vcur V) ⟹ l ∈ set C ⟹ lit_var l ∉ velim V" for C l
    using Dn(6) by (auto simp: fvars_def)
  ― ‹I2›
  have I2: "models (asg (ext (vE V') M)) F"
    if d: "dfd (vn V') (velim V') M" and m: "models (asg M) (vcur V')" for M
  proof -
    have d': "?n ≤ length M" "∀u<?n. M ! u ∈ {0, 1, 2}" "∀u<?n. u ∉ insert v (velim V) ⟶ M ! u ∈ {0, 1}"
      using d fr by (auto simp: dfd_def)
    have R1: "∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true (asg M) C"
      and R2: "∀C∈set S. ∀D∈set Q. clause_true (asg M) (resolve p C D)" using sem m by blast+
    have def: "∀C∈set S ∪ set Q. ∀l∈set C. lit_var l ≠ v ⟶ lit_var l < length M ∧ M ! lit_var l ∈ {0, 1}"
    proof (intro ballI impI)
      fix C l assume C: "C ∈ set S ∪ set Q" and l: "l ∈ set C" and lv: "lit_var l ≠ v"
      have Cc: "C ∈ set (vcur V)" using C S Q by auto
      have "lit_var l < ?n" using Dn(3) Cc l by (auto simp: clause_ok_def valid_lit_def)
      moreover have "lit_var l ∉ velim V" using noelim[OF Cc l] .
      ultimately show "lit_var l < length M ∧ M ! lit_var l ∈ {0, 1}" using d' lv by auto
    qed
    have SS: "∀C∈set S. p ∈ set C ∧ distinct (map lit_var C) ∧ rwf (length M) C"
      using S okS rwfS[OF d'(1)] by (auto simp: clause_ok_def)
    have QQ: "∀D∈set Q. lit_neg p ∈ set D ∧ distinct (map lit_var D)"
      using Q okQ by (auto simp: clause_ok_def)
    obtain b where b: "b ∈ {0, 1}" and eM: "ext ?new M = M[v := b]"
      and sSQ: "∀C∈set S ∪ set Q. clause_true (asg (M[v := b])) C"
      using ext_elim_sat[OF v(4) _ wp SS QQ def R2] v(1) d'(1) by auto
    have dM1: "dfd ?n (velim V) (M[v := b])"
    proof -
      have "∀u<?n. M[v := b] ! u = (if u = v then b else M ! u)" using v(1) d'(1) by (auto simp: nth_list_update)
      then show ?thesis using d' b v(2) by (auto simp: dfd_def)
    qed
    have mM1: "models (asg (M[v := b])) (vcur V)"
    proof -
      have "clause_true (asg (M[v := b])) C" if C: "C ∈ set (vcur V)" for C
      proof (cases "v ∈ lit_var ` set C")
        case True then show ?thesis using occ C sSQ by blast
      next
        case False
        then obtain l where "l ∈ set C" "lit_true (asg M) l" using R1 C by (auto simp: clause_true_def)
        moreover from this False have "lit_var l ≠ v" by auto
        ultimately show ?thesis using lit_true_upd_other[of l v M b] by (auto simp: clause_true_def)
      qed
      then show ?thesis by (simp add: models_def)
    qed
    have "ext (vE V') M = ext (vE V) (ext ?new M)"
      using E' ext_append[OF erecs_ok_ewf[OF Dn(7)]] recs by (auto simp: ewf_def)
    then show ?thesis using Dn(5)[OF dM1 mM1] eM by simp
  qed
  have I1: "∀C∈set (vcur V'). F ⊨c C"
    using ent Dn(4) by (auto simp: entails_def models_def)
  have I3: "∀u∈velim V'. u < vn V' ∧ u ∉ fvars (vcur V') ∧ u ∉ vdec V' ∧ u ∉ vfroz V'"
    using Dn(6) ok fr v(1) by (auto simp: fvars_def)
  have I4: "erecs_ok (vn V') (velim V') (vE V')"
  proof -
    let ?Rs' = "Rs @ map (rec_lits v) S @ [[lit_neg p]]"
    have a: "ewf_recs ?n (vE V') ?Rs'"
      using ewf_recs_append[OF Rs(1) recs] E' by simp
    have "rpiv ?Rs' = rpiv Rs ∪ {v}"
      by (simp only: rpiv_append[of Rs "map (rec_lits v) S @ [[lit_neg p]]"] piv)
    then have b: "rpiv ?Rs' ⊆ insert v (velim V)" using Rs(2) by blast
    have c: "∀u∈insert v (velim V). ∃x. [x] ∈ set ?Rs' ∧ lit_var x = u"
      using Rs(3) v(4) by auto
    show ?thesis unfolding erecs_ok_def fr(1) fr(2) using a b c by blast
  qed
  show ?thesis using Dn(1,2) I1 I2 I3 I4 ok fr by (simp add: linv_def)
qed

text ‹The C's instance (lines 642-679): the occurrence list of ‹v› split
  into ‹positive› (clauses containing ‹2v›) and ‹negative›; the smaller
  side is recorded (‹positive.size > negative.size ? negative : positive›)
  with the default unit ‹2v + (positive.size > negative.size ? 0 : 1)›; the
  added clauses are the non-tautological merges ‹merge v positive[i]
  negative[j]›.›
corollary linv_elim_merge:
  assumes inv: "linv F V"
    and v: "v < vn V" "v ∉ velim V" "v ∉ vfroz V"
    and P: "∀C∈set Pos. C ∈ set (vcur V) ∧ mk_lit v False ∈ set C"
    and N: "∀D∈set Neg. D ∈ set (vcur V) ∧ mk_lit v True ∈ set D"
    and occ: "∀C∈set (vcur V). v ∈ lit_var ` set C ⟶ C ∈ set Pos ∪ set Neg"
    and E': "vE V' = vE V @ concat (map (rec_clause v) (if length Neg < length Pos then Neg else Pos)) @
                     rec_unit (mk_lit v (¬ length Neg < length Pos))"
    and fr: "velim V' = insert v (velim V)" "vn V' = vn V"
      "insert v (velim V) ∩ vdec V' = {}" "insert v (velim V) ∩ vfroz V' = {}"
    and ent: "∀D∈set (vcur V'). vcur V ⊨c D"
    and sem: "∀σ. models σ (vcur V') ⟶
                (∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true σ C) ∧
                (∀C∈set Pos. ∀D∈set Neg. ∀r. merge v C D = Some r ⟶ clause_true σ r)"
    and ok: "∀D∈set (vcur V'). clause_ok (vn V) D ∧ (∀l∈set D. lit_var l ∉ insert v (velim V))"
  shows "linv F V'"
proof -
  note Dn = linvD[OF inv]
  have okc: "C ∈ set (vcur V) ⟹ distinct (map lit_var C) ∧ (∀x∈set C. lit_ok x)" for C
    using Dn(3) by (auto simp: clause_ok_def valid_lit_def lit_ok_def)
  show ?thesis
  proof (cases "length Neg < length Pos")
    case True
    let ?p = "mk_lit v True"
    show ?thesis
    proof (rule linv_elim[OF inv v, of ?p Neg Pos])
      show "∀σ. models σ (vcur V') ⟶
              (∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true σ C) ∧
              (∀C∈set Neg. ∀D∈set Pos. clause_true σ (resolve ?p C D))"
      proof (intro allI impI conjI ballI)
        fix σ C D assume m: "models σ (vcur V')" and C: "C ∈ set Neg" and D: "D ∈ set Pos"
        have mer: "∀r. merge (lit_var ?p) D C = Some r ⟶ clause_true σ r" using sem m C D by simp
        have cC: "C ∈ set (vcur V)" "?p ∈ set C" using N C by auto
        have cD: "D ∈ set (vcur V)" "lit_neg ?p ∈ set D" using P D by auto
        show "clause_true σ (resolve ?p C D)"
          by (rule merge_resolve_true_swap[OF cC(2) cD(2)]) (use okc[OF cC(1)] okc[OF cD(1)] mer in simp_all)
      qed (use sem in blast)
    qed (use True P N occ E' fr ent ok in auto)
  next
    case False
    let ?p = "mk_lit v False"
    show ?thesis
    proof (rule linv_elim[OF inv v, of ?p Pos Neg])
      show "∀σ. models σ (vcur V') ⟶
              (∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true σ C) ∧
              (∀C∈set Pos. ∀D∈set Neg. clause_true σ (resolve ?p C D))"
      proof (intro allI impI conjI ballI)
        fix σ C D assume m: "models σ (vcur V')" and C: "C ∈ set Pos" and D: "D ∈ set Neg"
        have mer: "∀r. merge (lit_var ?p) C D = Some r ⟶ clause_true σ r" using sem m C D by simp
        have cC: "C ∈ set (vcur V)" "?p ∈ set C" using P C by auto
        have cD: "D ∈ set (vcur V)" "lit_neg ?p ∈ set D" using N D by auto
        show "clause_true σ (resolve ?p C D)"
          by (rule merge_resolve_true[OF cC(2) cD(2)]) (use okc[OF cC(1)] okc[OF cD(1)] mer in simp_all)
      qed (use sem in blast)
    qed (use False P N occ E' fr ent ok in auto)
  qed
qed

section ‹Occurrence lists (I5)›

text ‹‹Oc ! v = (refs, dirty)›; ‹L› liveness, ‹K› clause contents,
  ‹P› the arena references present, ‹D› the ‹dirty_occ› list. Every
  live clause on ‹v› is listed; listed references are present arena slots;
  a listed dead reference makes the list dirty; dirty lists are queued.›
definition occ_ok :: "nat ⇒ (32 word list × bool) list ⇒ (32 word ⇒ bool) ⇒
                      (32 word ⇒ lit list) ⇒ 32 word set ⇒ int list ⇒ bool" where
  "occ_ok n Oc L K P D ⟷
     length Oc = n ∧
     (∀r. L r ⟶ r ∈ P ∧ (∀l∈set (K r). lit_var l < n)) ∧
     (∀v<n. (∀r. L r ∧ v ∈ lit_var ` set (K r) ⟶ r ∈ set (fst (Oc ! v))) ∧
            (∀r∈set (fst (Oc ! v)). r ∈ P ∧ (L r ⟶ v ∈ lit_var ` set (K r)) ∧ (¬ L r ⟶ snd (Oc ! v))) ∧
            distinct (fst (Oc ! v)) ∧ (snd (Oc ! v) ⟶ int v ∈ set D))"

definition occ_inv :: "sst ⇒ bool" where
  "occ_inv S ⟷ occ_ok (nv (sb S)) (s_occ S) (slive S) (clits (sb S)) (arefs (ar (sb S))) (s_dirty_occ S)"

text ‹Queue entries are present arena slots; they may be dead or zombies
  (K2), which ‹backward_subsumption› skips (‹mark != 0›).›
definition queue_ok :: "sst ⇒ bool" where
  "queue_ok S ⟷ (∀r∈set (s_queue S). r ∈ arefs (ar (sb S)))"

definition simp_inv :: "formula ⇒ sst ⇒ bool" where
  "simp_inv F S ⟷
     (ok (sb S) ⟶ linv F (sv S)) ∧ (¬ ok (sb S) ⟶ ¬ satisfiable F) ∧
     (s_use_simp S ⟶ occ_inv S ∧ queue_ok S)"

lemma occ_okI:
  assumes "length Oc = n" "⋀r. L r ⟹ r ∈ P" "⋀r l. L r ⟹ l ∈ set (K r) ⟹ lit_var l < n"
    "⋀v r. v < n ⟹ L r ⟹ v ∈ lit_var ` set (K r) ⟹ r ∈ set (fst (Oc ! v))"
    "⋀v r. v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ r ∈ P"
    "⋀v r. v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ L r ⟹ v ∈ lit_var ` set (K r)"
    "⋀v r. v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ ¬ L r ⟹ snd (Oc ! v)"
    "⋀v. v < n ⟹ distinct (fst (Oc ! v))"
    "⋀v. v < n ⟹ snd (Oc ! v) ⟹ int v ∈ set D"
  shows "occ_ok n Oc L K P D"
  unfolding occ_ok_def using assms(1,3) by (auto intro: assms(2,4-9))

lemma occ_okD:
  assumes "occ_ok n Oc L K P D"
  shows "length Oc = n" "L r ⟹ r ∈ P" "L r ⟹ l ∈ set (K r) ⟹ lit_var l < n"
    "v < n ⟹ L r ⟹ v ∈ lit_var ` set (K r) ⟹ r ∈ set (fst (Oc ! v))"
    "v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ r ∈ P"
    "v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ L r ⟹ v ∈ lit_var ` set (K r)"
    "v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ ¬ L r ⟹ snd (Oc ! v)"
    "v < n ⟹ distinct (fst (Oc ! v))"
    "v < n ⟹ snd (Oc ! v) ⟹ int v ∈ set D"
  using assms unfolding occ_ok_def by blast+

text ‹A clean list is exact: what elimination relies on.›
theorem occ_exact:
  assumes "occ_ok n Oc L K P D" "v < n" "¬ snd (Oc ! v)"
  shows "set (fst (Oc ! v)) = {r. L r ∧ v ∈ lit_var ` set (K r)}"
proof (intro equalityI subsetI)
  note O = occ_okD[OF assms(1)]
  fix r assume r: "r ∈ set (fst (Oc ! v))"
  have "L r" using O(7)[OF assms(2) r] assms(3) by blast
  then show "r ∈ {r. L r ∧ v ∈ lit_var ` set (K r)}" using O(6)[OF assms(2) r] by blast
next
  fix r assume "r ∈ {r. L r ∧ v ∈ lit_var ` set (K r)}"
  then show "r ∈ set (fst (Oc ! v))" using occ_okD(4)[OF assms(1) assms(2)] by blast
qed

text ‹‹ms_simp_clean_occ›: keep exactly the live references.›
theorem occ_clean:
  assumes o: "occ_ok n Oc L K P D" and v: "v < n"
    and keep: "∀r∈set (fst (Oc ! v)). keep r ⟷ L r"
  shows "occ_ok n (Oc[v := (filter keep (fst (Oc ! v)), False)]) L K P D"
proof -
  note O = occ_okD[OF o]
  have nth: "w < n ⟹ Oc[v := (filter keep (fst (Oc ! v)), False)] ! w =
                (if w = v then (filter keep (fst (Oc ! v)), False) else Oc ! w)" for w
    using O(1) v by simp
  show ?thesis
  proof (rule occ_okI)
    fix w r assume "w < n" "L r" "w ∈ lit_var ` set (K r)"
    then show "r ∈ set (fst (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w))"
      using O(4) keep nth by auto
  next
    fix w r assume "w < n" "r ∈ set (fst (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w))"
    then show "r ∈ P" using O(5) nth v by (auto split: if_splits)
  next
    fix w r assume "w < n" "r ∈ set (fst (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w))" "L r"
    then show "w ∈ lit_var ` set (K r)" using O(6) nth v by (auto split: if_splits)
  next
    fix w r assume "w < n" "r ∈ set (fst (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w))" "¬ L r"
    then show "snd (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w)" using O(7) nth keep by (auto split: if_splits)
  next
    fix w assume "w < n"
    then show "distinct (fst (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w))" using O(8) nth v by auto
  next
    fix w assume "w < n" "snd (Oc[v := (filter keep (fst (Oc ! v)), False)] ! w)"
    then show "int w ∈ set D" using O(9) nth by (auto split: if_splits)
  qed (use O in auto)
qed

text ‹Removal of a live clause ‹r› (‹ms_simp_remove_clause›: the lists
  stay, the lists of its variables are smudged).›
theorem occ_remove:
  assumes o: "occ_ok n Oc L K P D" and len: "length Oc' = n"
    and upd: "∀v<n. fst (Oc' ! v) = fst (Oc ! v) ∧ (snd (Oc ! v) ⟶ snd (Oc' ! v)) ∧
                    (v ∈ lit_var ` set (K r) ⟶ snd (Oc' ! v)) ∧ (snd (Oc' ! v) ⟶ int v ∈ set D')"
    and L': "∀u. L' u ⟶ L u ∧ K' u = K u" "∀u. L u ∧ ¬ L' u ⟶ u = r"
    and P: "P ⊆ P'"
  shows "occ_ok n Oc' L' K' P' D'"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  show "length Oc' = n" using len .
  show "u ∈ P'" if "L' u" for u using that O(2) L' P by blast
  show "lit_var l < n" if "L' u" "l ∈ set (K' u)" for u l using that O(3) L' by metis
  show "u ∈ set (fst (Oc' ! v))" if "v < n" "L' u" "v ∈ lit_var ` set (K' u)" for v u
    using that O(4) L' upd by metis
  show "u ∈ P'" if "v < n" "u ∈ set (fst (Oc' ! v))" for v u using that O(5) upd P by auto
  show "v ∈ lit_var ` set (K' u)" if "v < n" "u ∈ set (fst (Oc' ! v))" "L' u" for v u
    using that O(6) upd L' by metis
  show "snd (Oc' ! v)" if v: "v < n" and u: "u ∈ set (fst (Oc' ! v))" and nl: "¬ L' u" for v u
  proof -
    have u0: "u ∈ set (fst (Oc ! v))" using u upd v by simp
    show ?thesis
    proof (cases "L u")
      case True
      then have "u = r" using L'(2) nl by blast
      then have "v ∈ lit_var ` set (K r)" using O(6)[OF v u0] True by blast
      then show ?thesis using upd v by blast
    next
      case False
      then show ?thesis using O(7)[OF v u0] upd v by blast
    qed
  qed
  show "distinct (fst (Oc' ! v))" if "v < n" for v using that O(8) upd by simp
  show "int v ∈ set D'" if "v < n" "snd (Oc' ! v)" for v using that upd by blast
qed

text ‹Adding a stored clause ‹r› (fresh slot) with contents ‹C›
  (‹ms_simp_add_clause›, lines 205-217: ‹r› is appended to the list of each
  of its variables).›
theorem occ_add:
  assumes o: "occ_ok n Oc L K P D" and r: "r ∉ P" and C: "∀l∈set C. lit_var l < n"
    and len: "length Oc' = n"
    and upd: "∀v<n. Oc' ! v = (if v ∈ lit_var ` set C then (fst (Oc ! v) @ [r], snd (Oc ! v)) else Oc ! v)"
    and L': "∀u. L' u ⟷ L u ∨ u = r" and K': "K' r = C" "∀u. L u ⟶ K' u = K u"
    and P: "insert r P ⊆ P'"
  shows "occ_ok n Oc' L' K' P' D"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  have Lr: "L u ⟹ u ≠ r" for u using O(2) r by auto
  have nr: "v < n ⟹ r ∉ set (fst (Oc ! v))" for v using O(5) r by auto
  have mem: "v < n ⟹ u ∈ set (fst (Oc' ! v)) ⟷ u ∈ set (fst (Oc ! v)) ∨ (u = r ∧ v ∈ lit_var ` set C)" for v u
    using upd by auto
  have sn: "v < n ⟹ snd (Oc' ! v) = snd (Oc ! v)" for v using upd by auto
  show "length Oc' = n" using len .
  show "u ∈ P'" if "L' u" for u using that O(2) L' P by blast
  show "lit_var l < n" if "L' u" "l ∈ set (K' u)" for u l using that O(3) L' K' C by metis
  show "u ∈ set (fst (Oc' ! v))" if v: "v < n" and u: "L' u" "v ∈ lit_var ` set (K' u)" for v u
  proof (cases "u = r")
    case True then show ?thesis using u mem[OF v] K' by auto
  next
    case False
    then have "L u" "K' u = K u" using u L' K' by auto
    then show ?thesis using O(4)[OF v] u mem[OF v] by auto
  qed
  show "u ∈ P'" if "v < n" "u ∈ set (fst (Oc' ! v))" for v u using that mem O(5) P by blast
  show "v ∈ lit_var ` set (K' u)" if v: "v < n" and u: "u ∈ set (fst (Oc' ! v))" "L' u" for v u
  proof (cases "u = r")
    case True then show ?thesis using u mem[OF v] nr[OF v] K' by auto
  next
    case False
    then have "u ∈ set (fst (Oc ! v))" "L u" using u mem[OF v] L' by auto
    then show ?thesis using O(6)[OF v] K' by auto
  qed
  show "snd (Oc' ! v)" if v: "v < n" and u: "u ∈ set (fst (Oc' ! v))" "¬ L' u" for v u
    using u mem[OF v] O(7)[OF v] L' sn[OF v] by auto
  show "distinct (fst (Oc' ! v))" if v: "v < n" for v using O(8)[OF v] upd v nr[OF v] by auto
  show "int v ∈ set D" if v: "v < n" "snd (Oc' ! v)" for v using O(9) sn v by auto
qed

text ‹Strengthening ‹r› by removing ‹l› (‹ms_simp_strengthen_clause›,
  long branch: ‹simp_occ_remove› drops ‹r› from the list of ‹l›'s
  variable).›
theorem occ_strengthen:
  assumes o: "occ_ok n Oc L K P D" and r: "L r" "l ∈ set (K r)" "distinct (map lit_var (K r))"
    and K': "K' r = removeAll l (K r)" "∀u. u ≠ r ⟶ K' u = K u"
    and Oc': "Oc' = Oc[lit_var l := (remove1 r (fst (Oc ! lit_var l)), snd (Oc ! lit_var l))]"
  shows "occ_ok n Oc' L K' P D"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  have ln: "lit_var l < n" using O(3)[OF r(1,2)] .
  have vK': "lit_var ` set (K' r) = lit_var ` set (K r) - {lit_var l}"
  proof -
    have "x ∈ set (K r) ⟹ lit_var x = lit_var l ⟹ x = l" for x using distinct_var_eq r(2,3) by blast
    then show ?thesis using K'(1) by auto
  qed
  have Oc'v: "v < n ⟹ Oc' ! v = (if v = lit_var l then (remove1 r (fst (Oc ! v)), snd (Oc ! v)) else Oc ! v)" for v
    using Oc' O(1) ln by auto
  have mem: "v < n ⟹ u ∈ set (fst (Oc' ! v)) ⟷ u ∈ set (fst (Oc ! v)) ∧ (v = lit_var l ⟶ u ≠ r)" for v u
    using Oc'v O(8) by (auto simp: set_remove1_eq)
  have sn: "v < n ⟹ snd (Oc' ! v) = snd (Oc ! v)" for v using Oc'v by simp
  have vu: "v ∈ lit_var ` set (K' u) ⟷ v ∈ lit_var ` set (K u) ∧ (u = r ⟶ v ≠ lit_var l)" for u v
    using vK' K'(2) by (cases "u = r") auto
  show "length Oc' = n" using Oc' O(1) by simp
  show "u ∈ P" if "L u" for u using that O(2) by blast
  show "lit_var x < n" if "L u" "x ∈ set (K' u)" for u x
    using that O(3) K' by (cases "u = r") auto
  show "u ∈ set (fst (Oc' ! v))" if v: "v < n" and u: "L u" "v ∈ lit_var ` set (K' u)" for v u
    using O(4)[OF v] u vu mem[OF v] by blast
  show "u ∈ P" if "v < n" "u ∈ set (fst (Oc' ! v))" for v u using that mem O(5) by blast
  show "v ∈ lit_var ` set (K' u)" if v: "v < n" and u: "u ∈ set (fst (Oc' ! v))" "L u" for v u
    using O(6)[OF v] u mem[OF v] vu by blast
  show "snd (Oc' ! v)" if v: "v < n" and u: "u ∈ set (fst (Oc' ! v))" "¬ L u" for v u
    using O(7)[OF v] u mem[OF v] sn[OF v] by blast
  show "distinct (fst (Oc' ! v))" if v: "v < n" for v
    using Oc'v[OF v] O(8)[OF v] by (cases "v = lit_var l") (simp_all add: distinct_remove1)
  show "int v ∈ set D" if v: "v < n" "snd (Oc' ! v)" for v using O(9) sn v by auto
qed

text ‹Elimination clears the list of ‹v› after removing all its clauses
  (line 680).›
theorem occ_clear:
  assumes o: "occ_ok n Oc L K P D" and v: "v < n" and dead: "∀r∈set (fst (Oc ! v)). ¬ L r"
    and d: "d ⟶ int v ∈ set D"
  shows "occ_ok n (Oc[v := ([], d)]) L K P D"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  have nth: "w < n ⟹ Oc[v := ([], d)] ! w = (if w = v then ([], d) else Oc ! w)" for w using O(1) v by simp
  show "length (Oc[v := ([], d)]) = n" using O(1) by simp
  show "r ∈ set (fst (Oc[v := ([], d)] ! w))" if w: "w < n" and r: "L r" "w ∈ lit_var ` set (K r)" for w r
    using O(4)[OF w r] dead nth[OF w] r(1) by auto
  show "r ∈ P" if "w < n" "r ∈ set (fst (Oc[v := ([], d)] ! w))" for w r
    using that nth O(5) by (auto split: if_splits)
  show "w ∈ lit_var ` set (K r)" if "w < n" "r ∈ set (fst (Oc[v := ([], d)] ! w))" "L r" for w r
    using that nth O(6) by (auto split: if_splits)
  show "snd (Oc[v := ([], d)] ! w)" if "w < n" "r ∈ set (fst (Oc[v := ([], d)] ! w))" "¬ L r" for w r
    using that nth O(7) by (auto split: if_splits)
  show "distinct (fst (Oc[v := ([], d)] ! w))" if "w < n" for w using that nth O(8) by auto
  show "int w ∈ set D" if "w < n" "snd (Oc[v := ([], d)] ! w)" for w
    using that nth O(9) d by (auto split: if_splits)
qed (use occ_okD[OF o] in auto)

text ‹Garbage collection: references are renamed by the injective
  relocation map ‹f›; liveness and contents are kept.›
theorem occ_rename:
  assumes o: "occ_ok n Oc L K P D" and f: "inj_on f P"
    and LK: "∀r∈P. L' (f r) = L r ∧ (L r ⟶ K' (f r) = K r)" and L': "∀u. L' u ⟶ u ∈ f ` P"
  shows "occ_ok n (map (λ(rs, d). (map f rs, d)) Oc) L' K' (f ` P) D"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  let ?Oc = "map (λ(rs, d). (map f rs, d)) Oc"
  have nth: "v < n ⟹ ?Oc ! v = (map f (fst (Oc ! v)), snd (Oc ! v))" for v
    using O(1) by (simp add: case_prod_beta)
  have Lf: "L' u ⟹ ∃r∈P. u = f r ∧ L r ∧ K' u = K r" for u using L' LK by blast
  show "length ?Oc = n" using O(1) by simp
  show "u ∈ f ` P" if "L' u" for u using that L' by blast
  show "lit_var l < n" if u: "L' u" "l ∈ set (K' u)" for u l
  proof -
    obtain r where "L r" "K' u = K r" using Lf[OF u(1)] by blast
    then show ?thesis using O(3) u(2) by simp
  qed
  show "u ∈ set (fst (?Oc ! v))" if v: "v < n" and u: "L' u" "v ∈ lit_var ` set (K' u)" for v u
    using Lf[OF u(1)] u(2) O(4)[OF v] nth[OF v] by auto
  show "u ∈ f ` P" if v: "v < n" and u: "u ∈ set (fst (?Oc ! v))" for v u
    using u nth[OF v] O(5)[OF v] by auto
  show "v ∈ lit_var ` set (K' u)" if v: "v < n" and u: "u ∈ set (fst (?Oc ! v))" "L' u" for v u
  proof -
    obtain r where r: "r ∈ set (fst (Oc ! v))" "u = f r" using u nth[OF v] by auto
    then have "r ∈ P" using O(5)[OF v] by blast
    then show ?thesis using r u(2) LK O(6)[OF v r(1)] by auto
  qed
  show "snd (?Oc ! v)" if v: "v < n" and u: "u ∈ set (fst (?Oc ! v))" "¬ L' u" for v u
  proof -
    obtain r where r: "r ∈ set (fst (Oc ! v))" "u = f r" using u nth[OF v] by auto
    then have "r ∈ P" using O(5)[OF v] by blast
    then show ?thesis using r u(2) LK O(7)[OF v r(1)] nth[OF v] by auto
  qed
  show "distinct (fst (?Oc ! v))" if v: "v < n" for v
  proof -
    have "set (fst (Oc ! v)) ⊆ P" using O(5)[OF v] by blast
    then have "inj_on f (set (fst (Oc ! v)))" using f inj_on_subset by blast
    then show ?thesis using O(8)[OF v] nth[OF v] by (simp add: distinct_map)
  qed
  show "int v ∈ set D" if v: "v < n" "snd (?Oc ! v)" for v using O(9) nth v by auto
qed

text ‹New variable (‹ms_simp_new_var›, lines 88-90).›
theorem occ_new_var:
  assumes o: "occ_ok n Oc L K P D"
  shows "occ_ok (Suc n) (Oc @ [([], False)]) L K P D"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  have nth: "v < Suc n ⟹ (Oc @ [([], False)]) ! v = (if v = n then ([], False) else Oc ! v)" for v
    using O(1) by (auto simp: nth_append)
  show "length (Oc @ [([], False)]) = Suc n" using O(1) by simp
  show "r ∈ P" if "L r" for r using that O(2) by blast
  show "lit_var l < Suc n" if "L r" "l ∈ set (K r)" for r l using that O(3) by fastforce
  show "r ∈ set (fst ((Oc @ [([], False)]) ! v))" if v: "v < Suc n" and r: "L r" "v ∈ lit_var ` set (K r)" for v r
  proof -
    have "v ≠ n" using r O(3)[OF r(1)] by auto
    then show ?thesis using v r O(4) nth[OF v] by auto
  qed
  show "r ∈ P" if "v < Suc n" "r ∈ set (fst ((Oc @ [([], False)]) ! v))" for v r
    using that nth O(5) by (auto simp: less_Suc_eq split: if_splits)
  show "v ∈ lit_var ` set (K r)" if "v < Suc n" "r ∈ set (fst ((Oc @ [([], False)]) ! v))" "L r" for v r
    using that nth O(6) by (auto simp: less_Suc_eq split: if_splits)
  show "snd ((Oc @ [([], False)]) ! v)" if "v < Suc n" "r ∈ set (fst ((Oc @ [([], False)]) ! v))" "¬ L r" for v r
    using that nth O(7) by (auto simp: less_Suc_eq split: if_splits)
  show "distinct (fst ((Oc @ [([], False)]) ! v))" if "v < Suc n" for v using that nth O(8) by (auto simp: less_Suc_eq)
  show "int v ∈ set D" if "v < Suc n" "snd ((Oc @ [([], False)]) ! v)" for v
    using that nth O(9) by (auto simp: less_Suc_eq split: if_splits)
qed

section ‹Termination measures›

text ‹Literals of the live original clauses: removal and strengthening
  decrease it; root units are not counted.›
definition slits :: "sst ⇒ nat" where
  "slits S = sum_list (map (λr. length (clits (sb S) r)) (filter (slive S) (cls (sb S))))"

lemma sum_list_filter_le:
  fixes g g' :: "'a ⇒ nat"
  shows "∀x∈set xs. P' x ⟶ P x ∧ g' x ≤ g x ⟹
   sum_list (map g' (filter P' xs)) ≤ sum_list (map g (filter P xs))"
proof (induction xs)
  case (Cons x xs)
  then have IH: "sum_list (map g' (filter P' xs)) ≤ sum_list (map g (filter P xs))" by simp
  show ?case using Cons.prems IH by (cases "P' x"; cases "P x") (auto intro: add_mono trans_le_add2)
qed simp

lemma sum_list_filter_less:
  fixes g g' :: "'a ⇒ nat"
  assumes "∀x∈set xs. P' x ⟶ P x ∧ g' x ≤ g x" "r ∈ set xs" "P r"
    and "(¬ P' r ∧ 0 < g r) ∨ (P' r ∧ g' r < g r)"
  shows "sum_list (map g' (filter P' xs)) < sum_list (map g (filter P xs))"
  using assms
proof (induction xs)
  case (Cons x xs)
  have le: "sum_list (map g' (filter P' xs)) ≤ sum_list (map g (filter P xs))"
    using sum_list_filter_le[of xs P' P g' g] Cons.prems(1) by simp
  show ?case
  proof (cases "x = r")
    case True
    then show ?thesis using Cons.prems le by auto
  next
    case False
    then have "sum_list (map g' (filter P' xs)) < sum_list (map g (filter P xs))"
      using Cons by simp
    moreover have "P' x ⟶ P x ∧ g' x ≤ g x" using Cons.prems(1) by simp
    ultimately show ?thesis by auto
  qed
qed simp

definition lex3 :: "((nat × nat × nat) × (nat × nat × nat)) set" where
  "lex3 = less_than <*lex*> less_than <*lex*> less_than"

lemma wf_lex3: "wf lex3"
  unfolding lex3_def by (intro wf_lex_prod wf_less_than)

lemma lex3_1: "a' < a ⟹ ((a', b', c'), (a, b, c)) ∈ lex3"
  and lex3_2: "a' = a ⟹ b' < b ⟹ ((a', b', c'), (a, b, c)) ∈ lex3"
  and lex3_3: "a' = a ⟹ b' = b ⟹ c' < c ⟹ ((a', b', c'), (a, b, c)) ∈ lex3"
  by (simp_all add: lex3_def)

text ‹Outer loop of ‹backward_subsumption› (lines 392-457): an iteration
  that removes or strengthens a clause decreases ‹slits›; otherwise one
  that loads the dummy unit increments ‹bwdsub_assigns›
  (‹bwdsub_assigns < |trail| ≤ nv›); otherwise the queue shrinks by the pop.›
definition bsub_meas :: "sst ⇒ nat × nat × nat" where
  "bsub_meas S = (slits S, nv (sb S) - nat (s_bwd_assigns S), length (s_queue S))"

text ‹Inner loop over the occurrence list (lines 433-456): an iteration
  either strengthens (‹slits› decreases; the list may shrink with ‹j›
  kept) or advances ‹j› with the list unchanged.›
definition bsub_inner_meas :: "nat ⇒ nat ⇒ nat ⇒ nat × nat" where
  "bsub_inner_meas lits len j = (lits, len - j)"

lemma wf_lex2: "wf (less_than <*lex*> less_than)"
  by (intro wf_lex_prod wf_less_than)

lemma bsub_inner_dec:
  "lits' < lits ∨ (lits' = lits ∧ len' = len ∧ j < len ∧ j' = Suc j) ⟹
   (bsub_inner_meas lits' len' j', bsub_inner_meas lits len j) ∈ less_than <*lex*> less_than"
  by (auto simp: bsub_inner_meas_def)

text ‹Outer loop of ‹ms_simp_eliminate› (lines 767-802) with its inner
  heap loop (775-800): a successful elimination grows the eliminated set
  (bounded by ‹nv›); an iteration without one does not increase ‹slits›
  and empties the touched counter, the pending trail and at least one heap
  entry.›
definition elim_meas :: "sst ⇒ nat × nat × nat" where
  "elim_meas S =
     (nv (sb S) - card (selim S), slits S,
      (if 0 < s_ntouched S then 1 else 0) + (length (trail (sb S)) - nat (s_bwd_assigns S)) +
      length (s_eheap S))"

definition elim_inner_meas :: "sst ⇒ nat × nat" where
  "elim_inner_meas S = (nv (sb S) - card (selim S), length (s_eheap S))"

lemma selim_finite: "finite (selim S)"
  by (simp add: selim_def)

lemma selim_card_le: "card (selim S) ≤ nv (sb S)"
proof -
  have "selim S ⊆ {..<nv (sb S)}" by (auto simp: selim_def)
  then show ?thesis using card_mono[of "{..<nv (sb S)}"] by fastforce
qed

lemma elim_progress:
  assumes "nv (sb S') = nv (sb S)" "selim S ⊂ selim S'"
  shows "nv (sb S') - card (selim S') < nv (sb S) - card (selim S)"
proof -
  have "card (selim S) < card (selim S')" using assms(2) psubset_card_mono selim_finite by blast
  then show ?thesis using selim_card_le[of S'] assms(1) by linarith
qed

end
