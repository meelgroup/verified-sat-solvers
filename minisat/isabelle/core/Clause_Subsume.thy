(* C-level specs of ms_clause_subsumes and ms_clause_strengthen
   (c/minisat_clause.c; source core/SolverTypes.h Clause::subsumes,
   Clause::strengthen). isabelle/SIMP_PLAN.md WP2.

   Return convention of ms_clause_subsumes (c/minisat_clause.h): the C
   result is 0 for invalid metadata (a learnt clause or one without the
   extra field; the source asserts these away); otherwise 1, and the out
   cell holds -1 (lit_Error: neither), -2 (lit_Undef: c subsumes other) or
   a literal p of c whose complement can be removed from other. *)
theory Clause_Subsume
  imports "MiniSat_AC2.Arena" "MiniSat_AC2.Prims" "MiniSat_AC2.BCP_Steps"
begin

section ‹Pure model of the subsumption test›

text ‹Inner loop (‹j› over ‹other›): the first position holding ‹p›, or,
  while no literal has been chosen yet (‹r = -2›), ‹¬p›.›
fun sub_scan :: "int list ⇒ int ⇒ int ⇒ int option" where
  "sub_scan [] p r = None"
| "sub_scan (q # D) p r =
     (if p = q then Some r else if r = -2 ∧ p = lit_neg q then Some p else sub_scan D p r)"

text ‹Outer loop (‹i› over ‹c›); ‹-1› when a literal is not found.›
fun sub_loop :: "int list ⇒ int list ⇒ int ⇒ int" where
  "sub_loop [] D r = r"
| "sub_loop (p # C) D r = (case sub_scan D p r of None ⇒ -1 | Some r' ⇒ sub_loop C D r')"

text ‹The whole function, with the size/abstraction pre-filter.›
definition subsumes_res :: "int list ⇒ int list ⇒ 32 word ⇒ 32 word ⇒ int" where
  "subsumes_res C D aC aD =
     (if length D < length C ∨ aC AND NOT aD ≠ 0 then -1 else sub_loop C D (-2))"

text ‹Mathematical characterisation. ‹sstr C D l›: ‹C› strengthens ‹D› by
  self-subsuming resolution on ‹l› (remove ‹lit_neg l› from ‹D›).›
definition sstr :: "int list ⇒ int list ⇒ int ⇒ bool" where
  "sstr C D l ⟷ l ∈ set C ∧ lit_neg l ∈ set D ∧ set C - {l} ⊆ set D"

definition subsumes_spec :: "int list ⇒ int list ⇒ int" where
  "subsumes_spec C D =
     (if set C ⊆ set D then -2 else if ∃l. sstr C D l then (THE l. sstr C D l) else -1)"

text ‹Well-formed simplifier clause: real literals, one per variable.›
definition cl_ok :: "int list ⇒ bool" where
  "cl_ok C ⟷ (∀l∈set C. 0 ≤ l) ∧ distinct (map lit_var C)"

lemma dvar_eq: "distinct (map lit_var D) ⟹ x ∈ set D ⟹ y ∈ set D ⟹ lit_var x = lit_var y ⟹ x = y"
  by (meson distinct_map inj_onD)

lemma dvar_neg: "distinct (map lit_var D) ⟹ x ∈ set D ⟹ lit_neg x ∉ set D"
  using dvar_eq[of D x "lit_neg x"] by (metis lit_neg_ne lit_var_neg)

lemma sub_scan_eq:
  "distinct (map lit_var D) ⟹
   sub_scan D p r = (if p ∈ set D then Some r else if r = -2 ∧ lit_neg p ∈ set D then Some p else None)"
proof (induction D)
  case Nil then show ?case by simp
next
  case (Cons q D)
  have dq: "distinct (map lit_var D)" "q ∉ set D" "lit_neg q ∉ set D"
    using Cons.prems dvar_neg[OF Cons.prems, of q] by auto
  have nq: "p = lit_neg q ⟷ lit_neg p = q" by auto
  show ?case
  proof (cases "p = q")
    case True then show ?thesis by simp
  next
    case F: False
    show ?thesis
    proof (cases "r = -2 ∧ p = lit_neg q")
      case True then show ?thesis using F dq by auto
    next
      case False then show ?thesis using F Cons.IH[OF dq(1)] nq by auto
    qed
  qed
qed

lemma sub_loop_chosen:
  "r ≠ -2 ⟹ distinct (map lit_var D) ⟹ sub_loop C D r = (if set C ⊆ set D then r else -1)"
  by (induction C) (auto simp: sub_scan_eq)

lemma sstr_unique: "distinct (map lit_var D) ⟹ sstr C D l ⟹ sstr C D l' ⟹ l = l'"
  unfolding sstr_def using dvar_neg by blast

lemma sstr_not_sub: "distinct (map lit_var D) ⟹ sstr C D l ⟹ ¬ set C ⊆ set D"
  unfolding sstr_def using dvar_neg by (metis subsetD)

lemma sub_loop_spec:
  assumes "distinct C" "distinct (map lit_var D)" "∀l∈set C. l ≠ -2"
  shows "sub_loop C D (-2) = subsumes_spec C D"
  using assms
proof (induction C)
  case Nil then show ?case by (simp add: subsumes_spec_def)
next
  case (Cons p C)
  have pC: "p ∉ set C" "distinct C" "∀l∈set C. l ≠ -2" "p ≠ -2" using Cons.prems by auto
  note dD = Cons.prems(2)
  show ?case
  proof (cases "p ∈ set D")
    case pD: True
    have e: "sstr (p # C) D = sstr C D"
      using pD dvar_neg[OF dD pD] by (auto simp: sstr_def fun_eq_iff)
    have "sub_loop (p # C) D (-2) = subsumes_spec C D"
      using pD Cons.IH[OF pC(2) dD pC(3)] by (simp add: sub_scan_eq[OF dD])
    also have "… = subsumes_spec (p # C) D"
      using pD by (auto simp: subsumes_spec_def e)
    finally show ?thesis .
  next
    case npD: False
    show ?thesis
    proof (cases "lit_neg p ∈ set D")
      case nD: True
      have l: "sub_loop (p # C) D (-2) = (if set C ⊆ set D then p else -1)"
        using npD nD sub_loop_chosen[OF pC(4) dD] by (simp add: sub_scan_eq[OF dD])
      show ?thesis
      proof (cases "set C ⊆ set D")
        case True
        have s: "sstr (p # C) D p" using True nD by (auto simp: sstr_def)
        have "(THE l. sstr (p # C) D l) = p" using sstr_unique[OF dD s] s by blast
        then show ?thesis using l True s npD by (auto simp: subsumes_spec_def)
      next
        case False
        have "¬ sstr (p # C) D l" for l
          using False npD pC(1) by (auto simp: sstr_def)
        then show ?thesis using l False by (auto simp: subsumes_spec_def)
      qed
    next
      case nnD: False
      have "¬ sstr (p # C) D l" for l
        using npD nnD by (auto simp: sstr_def)
      then show ?thesis using npD nnD by (auto simp: subsumes_spec_def sub_scan_eq[OF dD])
    qed
  qed
qed

lemma clause_abstraction_bit:
  "bit (clause_abstraction ls) n ⟷ (∃l∈set ls. n = nat l div 2 mod 32)"
proof (induction ls rule: rev_induct)
  case Nil then show ?case by (simp add: clause_abstraction_def)
next
  case (snoc x xs)
  have "bit (push_bit (nat x div 2 mod 32) (1::32 word)) n ⟷ n = nat x div 2 mod 32"
    by (auto simp: bit_push_bit_iff bit_1_iff possible_bit_def)
  then show ?case using snoc by (auto simp: clause_abstraction_snoc bit_or_iff)
qed

lemma lit_var_nat: "0 ≤ l ⟹ nat l div 2 = lit_var l"
  by (simp add: lit_var_def nat_div_distrib)

lemma abstraction_sub:
  assumes "∀l∈set C. 0 ≤ l" "∀l∈set D. 0 ≤ l" "lit_var ` set C ⊆ lit_var ` set D"
  shows "clause_abstraction C AND NOT (clause_abstraction D) = 0"
proof (rule bit_eqI)
  fix n
  have "¬ (bit (clause_abstraction C) n ∧ ¬ bit (clause_abstraction D) n)"
  proof
    assume b: "bit (clause_abstraction C) n ∧ ¬ bit (clause_abstraction D) n"
    then obtain l where l: "l ∈ set C" "n = nat l div 2 mod 32" by (auto simp: clause_abstraction_bit)
    obtain l' where l': "l' ∈ set D" "lit_var l' = lit_var l"
      using subsetD[OF assms(3) imageI[OF l(1)]] by (auto simp: image_iff)
    have "n = nat l' div 2 mod 32" using l l' assms(1,2) lit_var_nat by metis
    then show False using b l'(1) by (auto simp: clause_abstraction_bit)
  qed
  then show "bit (clause_abstraction C AND NOT (clause_abstraction D)) n = bit (0::32 word) n"
    by (auto simp: bit_and_iff bit_not_iff)
qed

lemma spec_vars:
  assumes "cl_ok D" "subsumes_spec C D ≠ -1"
  shows "lit_var ` set C ⊆ lit_var ` set D"
proof (cases "set C ⊆ set D")
  case True then show ?thesis by blast
next
  case False
  then obtain l where "sstr C D l" using assms(2) by (auto simp: subsumes_spec_def split: if_splits)
  then have "set C ⊆ insert l (set D)" "lit_var l ∈ lit_var ` set D"
    unfolding sstr_def by (auto intro: image_eqI[where x="lit_neg l"])
  then show ?thesis by auto
qed

lemma spec_prefilter:
  assumes "cl_ok C" "cl_ok D" "subsumes_spec C D ≠ -1"
  shows "length C ≤ length D ∧ clause_abstraction C AND NOT (clause_abstraction D) = 0"
proof -
  note v = spec_vars[OF assms(2,3)]
  have "length C = card (lit_var ` set C)" "length D = card (lit_var ` set D)"
    using assms(1,2) distinct_card[of "map lit_var C"] distinct_card[of "map lit_var D"]
    by (simp_all add: cl_ok_def)
  then have "length C ≤ length D" using v by (simp add: card_mono)
  then show ?thesis using abstraction_sub v assms(1,2) by (simp add: cl_ok_def)
qed

text ‹The pre-filter is exact on well-formed clauses with correct
  abstractions: the C function computes ‹subsumes_spec›.›
theorem subsumes_res_spec:
  assumes "cl_ok C" "cl_ok D" "aC = clause_abstraction C" "aD = clause_abstraction D"
  shows "subsumes_res C D aC aD = subsumes_spec C D"
proof (cases "length D < length C ∨ aC AND NOT aD ≠ 0")
  case True
  then have "subsumes_spec C D = -1" using spec_prefilter[OF assms(1,2)] assms(3,4) by fastforce
  then show ?thesis using True by (simp add: subsumes_res_def)
next
  case False
  have "distinct C" "distinct (map lit_var D)" "∀l∈set C. l ≠ -2"
    using assms(1,2) distinct_map by (fastforce simp: cl_ok_def)+
  then show ?thesis using False sub_loop_spec by (simp add: subsumes_res_def)
qed

text ‹The pre-filter alone is sound: if it rejects, the result is ‹-1›.›
lemma subsumes_res_prefilter:
  "length D < length C ∨ aC AND NOT aD ≠ 0 ⟹ subsumes_res C D aC aD = -1"
  by (simp add: subsumes_res_def)

lemma subsumes_spec_cases:
  assumes "cl_ok C" "cl_ok D"
  shows "subsumes_spec C D = -2 ⟷ set C ⊆ set D"
    "0 ≤ subsumes_spec C D ⟷ (∃l. sstr C D l)"
    "sstr C D l ⟹ subsumes_spec C D = l"
    "subsumes_spec C D = -1 ⟷ ¬ set C ⊆ set D ∧ (∄l. sstr C D l)"
    "subsumes_spec C D ∈ {-1, -2} ∪ set C"
proof -
  have dD: "distinct (map lit_var D)" using assms(2) by (simp add: cl_ok_def)
  have the: "sstr C D l ⟹ The (sstr C D) = l" for l using sstr_unique[OF dD] by blast
  have nn: "sstr C D l ⟹ 0 ≤ l" for l using assms(1) by (auto simp: sstr_def cl_ok_def)
  have ns: "sstr C D l ⟹ ¬ set C ⊆ set D" for l by (rule sstr_not_sub[OF dD])
  consider (sub) "set C ⊆ set D" | (str) l0 where "sstr C D l0" | (no) "¬ set C ⊆ set D" "∄l. sstr C D l"
    by blast
  then have e: "(set C ⊆ set D ∧ subsumes_spec C D = -2) ∨
      (∃l0. sstr C D l0 ∧ subsumes_spec C D = l0 ∧ 0 ≤ l0 ∧ l0 ∈ set C) ∨
      (¬ set C ⊆ set D ∧ (∄l. sstr C D l) ∧ subsumes_spec C D = -1)"
  proof cases
    case sub then show ?thesis by (simp add: subsumes_spec_def)
  next
    case str
    then have "subsumes_spec C D = l0" using ns the unfolding subsumes_spec_def by auto
    then show ?thesis using str nn by (auto simp: sstr_def)
  next
    case no then show ?thesis by (auto simp: subsumes_spec_def)
  qed
  show "subsumes_spec C D = -2 ⟷ set C ⊆ set D" using e ns by auto
  show "0 ≤ subsumes_spec C D ⟷ (∃l. sstr C D l)" using e ns by auto
  show "sstr C D l ⟹ subsumes_spec C D = l" using e ns sstr_unique[OF dD] by blast
  show "subsumes_spec C D = -1 ⟷ ¬ set C ⊆ set D ∧ (∄l. sstr C D l)" using e by auto
  show "subsumes_spec C D ∈ {-1, -2} ∪ set C" using e by auto
qed

section ‹‹ms_clause_subsumes››

lemma ms_clause_subsumes'_spec:
  assumes rc: "clause_rep s c cv" and rd: "clause_rep s d dv" and out: "IS_VALID(MsLit_C) s out"
  shows "ms_clause_subsumes' c d out ∙ s ⦃λr t.
    if c_learnt cv ∨ c_learnt dv ∨ ¬ c_xtra cv ∨ ¬ c_xtra dv then r = Result 0 ∧ t = s
    else r = Result 1 ∧ (∃v. t = heap_MsLit_C_update (λh. h(out := v)) s ∧
           lit_of v = subsumes_res (c_lits cv) (c_lits dv) (c_absw cv) (c_absw dv))⦄"
proof -
  let ?C = "c_lits cv" and ?D = "c_lits dv"
  let ?dc = "λs. MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))"
  let ?dd = "λs. MsIntVec_C.data_C (literals_C (heap_MsClause_C s d))"
  note ccC = clause_cells[OF rc] and ccD = clause_cells[OF rd]
  have flc: "clause_fields (heap_MsClause_C s c) cv" and fld: "clause_fields (heap_MsClause_C s d) dv"
    using rc rd by (simp_all add: clause_rep_def)
  have ex: "(learnt_C (heap_MsClause_C s c) ≠ 0) = c_learnt cv" "(has_extra_C (heap_MsClause_C s c) = 0) = (¬ c_xtra cv)"
    "(learnt_C (heap_MsClause_C s d) ≠ 0) = c_learnt dv" "(has_extra_C (heap_MsClause_C s d) = 0) = (¬ c_xtra dv)"
    "abstraction_C (extra_C (heap_MsClause_C s c)) = c_absw cv"
    "abstraction_C (extra_C (heap_MsClause_C s d)) = c_absw dv"
    using flc fld by (auto simp: clause_fields_def)
  have nlt: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s d)) < MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) =
             (length ?D < length ?C)"
    using ccC(1) ccD(1) by (simp add: word_less_nat_alt)
  have cellC: "⋀w. unat w < length ?C ⟹
      IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (?dc s +⇩p uint w)) ∧
      sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (?dc s +⇩p uint w))) = ?C ! unat w ∧
      - 2147483648 ≤ ?C ! unat w ∧ ?C ! unat w ≤ 2147483647"
    using ccC(2,3,4) sint_woi by (simp only: uint_nat)
  have cellD: "⋀w. unat w < length ?D ⟹
      IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (?dd s +⇩p uint w)) ∧
      sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (?dd s +⇩p uint w))) = ?D ! unat w ∧
      - 2147483648 ≤ ?D ! unat w ∧ ?D ! unat w ≤ 2147483647"
    using ccD(2,3,4) sint_woi by (simp only: uint_nat)
  have wit: "subsumes_res ?C ?D (c_absw cv) (c_absw dv) = -1 ⟹
      ∃v. heap_MsLit_C_update (λh. h(out := MsLit_C (- 1))) s = heap_MsLit_C_update (λh. h(out := v)) s ∧
          lit_of v = subsumes_res ?C ?D (c_absw cv) (c_absw dv)"
    by (intro exI[of _ "MsLit_C (- 1)"]) simp
  show ?thesis
    unfolding ms_clause_subsumes'_def
    apply runs_to_vcg
    prefer 19
    subgoal premises P
    proof -
      have pr: "¬ c_learnt cv" "¬ c_learnt dv" "c_xtra cv" "c_xtra dv"
        "¬ (length ?D < length ?C ∨ c_absw cv AND NOT (c_absw dv) ≠ 0)"
        using P ex nlt by auto
      have sr: "subsumes_res ?C ?D (c_absw cv) (c_absw dv) = sub_loop ?C ?D (-2)"
        using pr(5) by (simp only: subsumes_res_def if_False)
      show ?thesis
      apply (rule runs_to_whileLoop[where R="measure (λ((i, res), t). length ?C - unat i)" and
          I="λr t. (∃i res. r = Result (i, res) ∧ t = s ∧ unat i ≤ length ?C ∧ lit_of res ∈ insert (-2) (set ?C) ∧
                    sub_loop ?C ?D (-2) = sub_loop (drop (unat i) ?C) ?D (lit_of res)) ∨
                   (r = Exn 1 ∧ t = heap_MsLit_C_update (λh. h(out := MsLit_C (- 1))) s ∧ sub_loop ?C ?D (-2) = -1)"])
      subgoal by simp
      subgoal by simp
      subgoal premises Q for a t
      proof -
        obtain i res where a: "a = (i, res)" and t: "t = s" and il: "unat i ≤ length ?C"
          and inv: "sub_loop ?C ?D (-2) = sub_loop (drop (unat i) ?C) ?D (lit_of res)"
          using Q(2) by auto
        have "¬ unat i < length ?C" using Q(1) ccC(1) unfolding a t by (simp add: word_less_nat_alt)
        then have r: "lit_of res = subsumes_res ?C ?D (c_absw cv) (c_absw dv)" using inv sr il by simp
        show ?thesis
          unfolding a t
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms all_simps prod.case)
          apply (rule runs_to_weaken[where Q="λr t. r = Exn 1 ∧ t = heap_MsLit_C_update (λh. h(out := res)) s"])
           apply runs_to_vcg
           apply (rule out)
          using r pr(1-4)
          by (auto simp only: Exn_neq_Result Exn_eq_Exn Result_eq_Result simp_thms intro!: exI[of _ res])
      qed
      subgoal premises Q for a t
        apply (insert Q(2))
        apply (elim disjE exE conjE)
         apply (metis Q(1) Result_eq_Exception)
        subgoal premises R
        proof -
          have w: "lit_of (MsLit_C (- 1)) = subsumes_res ?C ?D (c_absw cv) (c_absw dv)" using R(3) sr by simp
          show ?thesis unfolding R(1) using R(2) w pr(1-4)
            by (auto simp only: Exn_neq_Result Exn_eq_Exn Result_eq_Result simp_thms intro!: exI[of _ "MsLit_C (- 1)"])
        qed
        done
      subgoal premises Q for a t
      proof -
        obtain i res where a: "a = (i, res)" and t: "t = s" and il: "unat i ≤ length ?C"
          and rC: "lit_of res ∈ insert (-2) (set ?C)"
          and inv: "sub_loop ?C ?D (-2) = sub_loop (drop (unat i) ?C) ?D (lit_of res)"
          using Q(2) by auto
        have ilt: "unat i < length ?C" using Q(1) ccC(1) unfolding a t by (simp add: word_less_nat_alt)
        note ci = cellC[OF ilt]
        have i1: "unat (i + 1) = Suc (unat i)"
          using ilt ccC(1) unat_lt2p[of "MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))"]
          by (subst unat_add_lem[THEN iffD1]) simp_all
        have dr: "drop (unat i) ?C = ?C ! unat i # drop (Suc (unat i)) ?C" using ilt by (simp add: Cons_nth_drop_Suc)
        let ?pl = "?C ! unat i" and ?rl = "lit_of res" and ?p = "ms_lit_from_int' (?C ! unat i)"
        have lp: "lit_of ?p = ?pl" using ms_lit_from_int'_spec ci by simp
        have pe: "ms_lit_from_int' (sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (?dc s +⇩p uint i)))) = ?p"
          using ci by simp
        have ilC: "?pl ∈ set ?C" using ilt by simp
        show ?thesis
          unfolding a t
          apply (simp only: prod.case)
          apply runs_to_vcg
           apply (rule ci[THEN conjunct1])
          apply (simp only: pe)
          apply (rule runs_to_weaken[where Q="λr t. t = s ∧
                    ((∃j. r = Result (0, j, res) ∧ sub_scan ?D ?pl ?rl = None) ∨
                     (∃v. r = Exn (1, v) ∧ sub_scan ?D ?pl ?rl = Some (lit_of v) ∧ lit_of v ∈ {?rl, ?pl}))"])
           apply (rule runs_to_whileLoop[where R="measure (λ((f, j, r), t). length ?D - unat j)" and
              I="λr t. t = s ∧
                    ((∃j. r = Result (0, j, res) ∧ unat j ≤ length ?D ∧
                          sub_scan ?D ?pl ?rl = sub_scan (drop (unat j) ?D) ?pl ?rl) ∨
                     (∃v. r = Exn (1, v) ∧ sub_scan ?D ?pl ?rl = Some (lit_of v) ∧ lit_of v ∈ {?rl, ?pl}))"])
               apply simp
              apply simp
             subgoal premises T for a t
             proof -
               obtain j where a: "a = (0, j, res)" and t: "t = s" and jl: "unat j ≤ length ?D"
                 and e: "sub_scan ?D ?pl ?rl = sub_scan (drop (unat j) ?D) ?pl ?rl"
                 using T(2) by auto
               have "¬ unat j < length ?D" using T(1) ccD(1) unfolding a t by (simp add: word_less_nat_alt)
               then have "drop (unat j) ?D = []" by simp
               then show ?thesis using e t a by simp
             qed
            subgoal premises T for a t
              using T(1) T(2) Result_eq_Exception by metis
           subgoal premises T for a t
           proof -
             obtain f j r where a: "a = (f, j, r)" by (cases a)
             have f: "f = 0" "r = res" and t: "t = s" and jl: "unat j ≤ length ?D"
               and e: "sub_scan ?D ?pl ?rl = sub_scan (drop (unat j) ?D) ?pl ?rl"
               using T(2) unfolding a by auto
             have jlt: "unat j < length ?D" using T(1) ccD(1) unfolding a t by (simp add: word_less_nat_alt)
             note cj = cellD[OF jlt]
             have j1: "unat (j + 1) = Suc (unat j)"
               using jlt ccD(1) unat_lt2p[of "MsIntVec_C.size_C (literals_C (heap_MsClause_C s d))"]
               by (subst unat_add_lem[THEN iffD1]) simp_all
             let ?q = "?D ! unat j"
             have dd: "drop (unat j) ?D = ?q # drop (Suc (unat j)) ?D" using jlt by (simp add: Cons_nth_drop_Suc)
             have qe: "ms_lit_from_int' (sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (?dd s +⇩p uint j)))) =
                       ms_lit_from_int' ?q" using cj by simp
             have lq: "lit_of (ms_lit_from_int' ?q) = ?q" using ms_lit_from_int'_spec cj by simp
             have eq: "ms_lit_equal' ?p (ms_lit_from_int' ?q) = (if ?pl = ?q then 1 else 0)"
               by (simp add: ms_lit_equal'_spec lp lq)
             have nq: "ms_lit_equal' ?p (ms_lit_neg' (ms_lit_from_int' ?q)) = (if ?pl = lit_neg ?q then 1 else 0)"
               by (simp add: ms_lit_equal'_spec lp lq ms_lit_neg'_spec)
             have sc: "sub_scan ?D ?pl ?rl = (if ?pl = ?q then Some ?rl else if ?rl = -2 ∧ ?pl = lit_neg ?q then Some ?pl
                         else sub_scan (drop (Suc (unat j)) ?D) ?pl ?rl)"
               using e dd by simp
             show ?thesis
               unfolding a t f
               apply (simp only: prod.case)
               apply runs_to_vcg
                apply (rule cj[THEN conjunct1])
               apply runs_to_vcg
               apply (simp_all only: qe eq nq)
               using sc j1 jlt lp by (auto split: if_splits)
           qed
          subgoal premises T for r t'
            using T
          proof (elim conjE disjE exE)
            fix j assume t': "t' = s" and r: "r = Result (0, j, res)" and n: "sub_scan ?D ?pl ?rl = None"
            have m: "sub_loop ?C ?D (-2) = -1" using inv dr n by simp
            show ?thesis
              unfolding r t'
              apply (simp only: Result_eq_Result Result_neq_Exn simp_thms all_simps prod.case)
              apply runs_to_vcg
               apply (rule out)
              using m by (auto simp only: Exn_neq_Result Exn_eq_Exn Result_eq_Result simp_thms)
          next
            fix v assume t': "t' = s" and r: "r = Exn (1, v)" and sv: "sub_scan ?D ?pl ?rl = Some (lit_of v)"
              and vin: "lit_of v ∈ {?rl, ?pl}"
            have m: "sub_loop ?C ?D (-2) = sub_loop (drop (Suc (unat i)) ?C) ?D (lit_of v)" using inv dr sv by simp
            have vC: "lit_of v ∈ insert (-2) (set ?C)" using vin rC ilC by auto
            show ?thesis
              unfolding r t'
              apply (simp only: Result_eq_Result Result_neq_Exn Exn_neq_Result Exn_eq_Exn simp_thms all_simps prod.case)
              apply runs_to_vcg
              using m vC i1 ilt by auto
          qed
          done
      qed
      done
    qed
    apply (simp_all only: ex ex(1,3)[THEN arg_cong[where f=Not], simplified] nlt simp_thms not_not de_Morgan_disj de_Morgan_conj)
    apply (simp_all only: clause_rep_valid[OF rc] clause_rep_valid[OF rd] out simp_thms)
    apply (all ‹rule wit, rule subsumes_res_prefilter, blast›)
    done
qed


section ‹‹ms_clause_strengthen››

subsection ‹Pure facts: first occurrence and ‹remove1››

abbreviation fidx :: "int ⇒ int list ⇒ nat" where
  "fidx x xs ≡ length (takeWhile (λy. y ≠ x) xs)"

lemma fidx_le: "fidx x xs ≤ length xs"
  by (induction xs) auto

lemma fidx_less: "fidx x xs < length xs ⟷ x ∈ set xs"
  by (induction xs) auto

lemma fidx_nth: "x ∈ set xs ⟹ xs ! fidx x xs = x"
  by (induction xs) auto

lemma fidx_before: "i < fidx x xs ⟹ xs ! i ≠ x"
  by (induction xs arbitrary: i) (auto simp: nth_Cons split: nat.splits if_splits)

lemma remove1_fidx: "remove1 x xs = take (fidx x xs) xs @ drop (Suc (fidx x xs)) xs"
  by (induction xs) auto

lemma remove1_nth:
  assumes "x ∈ set xs" "i < length xs - 1"
  shows "remove1 x xs ! i = (if i < fidx x xs then xs ! i else xs ! Suc i)"
proof -
  have k: "fidx x xs < length xs" using assms(1) fidx_less by blast
  show ?thesis
    unfolding remove1_fidx using k assms(2) by (auto simp: nth_append min_def)
qed

lemma remove1_length: "x ∈ set xs ⟹ length (remove1 x xs) = length xs - 1"
  by (simp add: length_remove1)

text ‹A clause has distinct literals, so ‹remove1› and ‹removeAll› agree.›
lemma remove1_removeAll_distinct: "distinct xs ⟹ remove1 x xs = removeAll x xs"
  by (rule distinct_remove1_removeAll)

lemma woi_scast_eq:
  fixes w :: "32 signed word"
  assumes "- 2147483648 ≤ a" "a ≤ 2147483647"
  shows "((word_of_int a :: 32 word) = SCAST(32 signed → 32) w) = (a = sint w)"
proof -
  have e: "SCAST(32 signed → 32) w = word_of_int (sint w)" by (rule word_eqI) (simp add: bit_simps)
  have r: "- 2147483648 ≤ sint w" "sint w ≤ 2147483647" using sint_ge[of w] sint_lt[of w] by simp_all
  show ?thesis unfolding e
  proof
    assume "(word_of_int a :: 32 word) = word_of_int (sint w)"
    then have "sint (word_of_int a :: 32 word) = sint (word_of_int (sint w) :: 32 word)" by simp
    then show "a = sint w" using sint_woi[OF assms] sint_woi[OF r] by simp
  qed simp
qed


subsection ‹The C function›

definition str_cl :: "cval ⇒ int ⇒ cval" where
  "str_cl cv l = (let L' = remove1 l (c_lits cv) in
     if calc_ok L' then cv⦇c_lits := L', c_absw := absw_of L'⦈ else cv⦇c_lits := L'⦈)"

text ‹Frame of an in-place clause update: only the clause struct and its
  literal block change; typing, allocator table and slot metadata are kept.›
definition cl_frame :: "lifted_globals ⇒ lifted_globals ⇒ MsClause_C ptr ⇒ bool" where
  "cl_frame s t c ≡ lframe (clause_fp s c) s t ∧ clause_fp t c = clause_fp s c ∧
     heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s ∧
     dedicated_heap_MsAllocation_C t = dedicated_heap_MsAllocation_C s"

lemma clause_map_alloc[simp]:
  "dedicated_heap_MsAllocation_C (heap_MsClause_C_map c f s) = dedicated_heap_MsAllocation_C s"
  by (simp add: heap_MsClause_C_map_def)

abbreviation lcell :: "lifted_globals ⇒ MsClause_C ptr ⇒ 64 word ⇒ 32 word ptr" where
  "lcell s c j ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p uint j)"

abbreviation lsize :: "lifted_globals ⇒ MsClause_C ptr ⇒ 64 word" where
  "lsize s c ≡ MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))"

text ‹The two loops of ‹ms_clause_strengthen'›: the search for ‹p› and the
  shift of the tail.›
definition str_body where
  "str_body c p ≡ (λ(j, ret). do {
     j ← return (j + 1);
     ret ← gets (λs. j < lsize s c);
     x ← guard (λs. ret ⟶ IS_VALID(32 word) s (lcell s c j));
     ret ← gets (λs. ret ∧ heap_w32 s (lcell s c j) ≠ SCAST(32 signed → 32) (x_C p));
     return (j, if ret then 1 else 0)
   })"

definition shift_body where
  "shift_body c ≡ (λj. do {
     guard (λs. IS_VALID(32 word) s (lcell s c j));
     guard (λs. IS_VALID(32 word) s (lcell s c (j + 1)));
     modify (λs. heap_w32_update (λa. a(lcell s c j := a (lcell s c (j + 1)))) s);
     return (j + 1)
   })"

definition str_cont where
  "str_cont c j ≡ condition (λs. j = lsize s c) (return 0) (do {
     j ← whileLoop (λj s. j + 1 < lsize s c) (shift_body c) j;
     modify (λs. heap_MsClause_C_map c
                   (λ_. literals_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsClause_C s c)) s);
     ms_clause_calc_abstraction' c
   })"

lemma clause_cells_w:
  assumes rep: "clause_rep s c cv" and l: "l = sint (x_C p)"
  shows "unat (lsize s c) = length (c_lits cv)"
    "⋀w. unat w < length (c_lits cv) ⟹ IS_VALID(32 word) s (lcell s c w) ∧
      (heap_w32 s (lcell s c w) ≠ SCAST(32 signed → 32) (x_C p)) = (c_lits cv ! unat w ≠ l)"
proof -
  note cc = clause_cells[OF rep]
  show "unat (lsize s c) = length (c_lits cv)" by (rule cc(1))
  fix w :: "64 word" assume w: "unat w < length (c_lits cv)"
  show "IS_VALID(32 word) s (lcell s c w) ∧
      (heap_w32 s (lcell s c w) ≠ SCAST(32 signed → 32) (x_C p)) = (c_lits cv ! unat w ≠ l)"
    using cc(2,3,4)[OF w] woi_scast_eq[of "c_lits cv ! unat w" "x_C p"] l by (simp only: uint_nat)
qed

lemma str_scan:
  fixes ri :: "'a::zero_neq_one"
  assumes rep: "clause_rep s c cv" and r0: "(ri ≠ 0) = (0 < fidx (lit_of p) (c_lits cv))"
  shows "whileLoop (λ(j, ret) s. ret ≠ 0) (str_body c p) (0, ri) ∙ s
           ⦃λr t. t = s ∧ (∃j ret. r = Result (j, ret) ∧ unat j = fidx (lit_of p) (c_lits cv))⦄"
proof -
  let ?L = "c_lits cv" and ?l = "lit_of p"
  let ?k = "fidx ?l ?L"
  note cw = clause_cells_w[where p=p, OF rep refl]
  have kn: "?k ≤ length ?L" by (rule fidx_le)
  show ?thesis
  apply (rule runs_to_whileLoop[where R="measure (λ((j, r), t). ?k - unat j)" and
        I="λr t. ∃j ret. r = Result (j, ret) ∧ t = s ∧ unat j ≤ ?k ∧ ((ret ≠ 0) = (unat j < ?k))"])
      apply simp
     using r0 apply simp
    subgoal for a t by (cases a) auto
   subgoal for a t using Result_eq_Exception by metis
  subgoal premises T for a t
  proof -
    obtain j ret where a: "a = (j, ret)" by (cases a)
    have t: "t = s" and jk: "unat j ≤ ?k" and rk: "(ret ≠ 0) = (unat j < ?k)" using T(2) unfolding a by auto
    have jlt: "unat j < ?k" using T(1) rk unfolding a by simp
    have j1: "unat (j + 1) = Suc (unat j)"
      using jlt kn cw(1) unat_lt2p[of "lsize s c"] by (subst unat_add_lem[THEN iffD1]) simp_all
    have st: "(unat (j + 1) < length ?L ∧ ?L ! unat (j + 1) ≠ ?l) = (unat (j + 1) < ?k)"
    proof (cases "unat (j + 1) < ?k")
      case True then show ?thesis using kn fidx_before[of "unat (j + 1)" ?l ?L] by simp
    next
      case False
      then have e: "unat (j + 1) = ?k" using j1 jlt by simp
      show ?thesis
      proof (cases "?k < length ?L")
        case True then show ?thesis using e fidx_nth[of ?l ?L] fidx_less[of ?l ?L] by simp
      qed (use e in simp)
    qed
    have lt: "(j + 1 < lsize s c) = (unat (j + 1) < length ?L)" using cw(1) by (simp add: word_less_nat_alt)
    show ?thesis
      unfolding a t str_body_def
      apply (simp only: prod.case)
      apply runs_to_vcg
      using cw(2)[of "j + 1"] lt apply simp
      using cw(2)[of "j + 1"] lt st j1 jlt by (auto simp: of_bool_def)
  qed
  done
qed

abbreviation cellp :: "lifted_globals ⇒ MsClause_C ptr ⇒ nat ⇒ 32 word ptr" where
  "cellp s c i ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of c)) +⇩p int i)"

definition sh_inv :: "lifted_globals ⇒ MsClause_C ptr ⇒ int list ⇒ int list ⇒ nat ⇒ lifted_globals ⇒ bool" where
  "sh_inv s c L M m u ≡ lframe (int.blk s (lits_of c)) s u ∧ heap_typing u = heap_typing s ∧
     ghost'state_'' u = ghost'state_'' s ∧ dedicated_heap_MsAllocation_C u = dedicated_heap_MsAllocation_C s ∧
     heap_MsClause_C u c = heap_MsClause_C s c ∧
     (∀i < length L. heap_w32 u (cellp s c i) = word_of_int (if i < m then M ! i else L ! i))"

lemma lcell_cellp: "heap_MsClause_C u c = heap_MsClause_C s c ⟹ lcell u c w = cellp s c (unat w)"
proof -
  assume h: "heap_MsClause_C u c = heap_MsClause_C s c"
  have "lcell u c w = PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of c)) +⇩p uint w)"
    using h by (simp only: lits_heap[symmetric])
  also have "… = cellp s c (unat w)" by (simp only: uint_nat)
  finally show ?thesis .
qed

lemma str_shift:
  assumes rep: "clause_rep s c cv" and l: "l ∈ set (c_lits cv)" and j0: "unat j0 = fidx l (c_lits cv)"
  shows "whileLoop (λj s. j + 1 < lsize s c) (shift_body c) j0 ∙ s
           ⦃λr u. ∃j. r = Result j ∧ unat j = length (c_lits cv) - 1 ∧
                  sh_inv s c (c_lits cv) (remove1 l (c_lits cv)) (unat j) u⦄"
proof -
  let ?L = "c_lits cv" and ?M = "remove1 l (c_lits cv)" and ?B = "int.blk s (lits_of c)"
  let ?k = "fidx l ?L" and ?n = "length (c_lits cv)"
  have r: "int.rep s (lits_of c) (map word_of_int ?L)" by (rule clause_rep_lits[OF rep])
  have kn: "?k < ?n" using l fidx_less by blast
  have nsz: "unat (lsize s c) = ?n" by (rule clause_cells(1)[OF rep])
  have cap: "?n ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (lits_of c)))"
    using int.rep_cap[OF r] by simp
  have cB: "ptr_span c ∩ ?B = {}" using rep by (simp add: clause_rep_def)
  have cv0: "⋀i. i < ?n ⟹ heap_w32 s (cellp s c i) = word_of_int (?L ! i)"
    using int.rep_cell_val[OF r] by simp
  have vld: "⋀i. i < ?n ⟹ IS_VALID(32 word) s (cellp s c i)"
    using int.rep_cell_valid[OF r] cap by simp
  have spn: "⋀i. i < ?n ⟹ ptr_span (cellp s c i) ⊆ ?B"
    using int.rep_cell_span cap by (simp add: int.span_cc)
  have neq: "⋀i m. i < ?n ⟹ m < ?n ⟹ i ≠ m ⟹ cellp s c i ≠ cellp s c m"
    using int.cell_cc_neq[OF r] cap by simp
  show ?thesis
  apply (rule runs_to_whileLoop[where R="measure (λ(j, t). ?n - unat j)" and
        I="λr u. ∃j. r = Result j ∧ ?k ≤ unat j ∧ unat j ≤ ?n - 1 ∧ sh_inv s c ?L ?M (unat j) u"])
      apply simp
     subgoal using j0 kn cv0 remove1_nth[OF l] by (auto simp: sh_inv_def)
    subgoal premises T for j u
    proof -
      have i: "unat j ≤ ?n - 1" "sh_inv s c ?L ?M (unat j) u" using T(2) by auto
      have "lsize u c = lsize s c" using i(2) by (simp add: sh_inv_def)
      moreover have "unat (j + 1) = Suc (unat j)"
        using i(1) kn nsz unat_lt2p[of "lsize s c"] by (subst unat_add_lem[THEN iffD1]) simp_all
      ultimately have "¬ unat j + 1 < ?n" using T(1) nsz by (simp add: word_less_nat_alt)
      then show ?thesis using i by auto
    qed
   subgoal for a u using Result_eq_Exception by metis
  subgoal premises T for j u
  proof -
    have i: "?k ≤ unat j" "unat j ≤ ?n - 1" and si: "sh_inv s c ?L ?M (unat j) u" using T(2) by auto
    note S = si[unfolded sh_inv_def]
    have hc: "heap_MsClause_C u c = heap_MsClause_C s c" using S by simp
    have j1: "unat (j + 1) = Suc (unat j)"
      using i(2) kn nsz unat_lt2p[of "lsize s c"] by (subst unat_add_lem[THEN iffD1]) simp_all
    have jl: "Suc (unat j) < ?n" using T(1) hc nsz j1 by (simp add: word_less_nat_alt)
    let ?m = "unat j"
    let ?u = "heap_w32_update (λa. a(cellp s c ?m := a (cellp s c (Suc ?m)))) u"
    have vu: "⋀i. i < ?n ⟹ IS_VALID(32 word) u (cellp s c i)" using vld S by simp
    have old: "heap_w32 u (cellp s c (Suc ?m)) = word_of_int (?M ! ?m)"
    proof -
      have "heap_w32 u (cellp s c (Suc ?m)) = word_of_int (?L ! Suc ?m)" using S jl by auto
      then show ?thesis using jl i(1) remove1_nth[OF l, of ?m] by simp
    qed
    have fr1: "lframe ?B u ?u"
      by (rule lframe_heap_w32_upd[where v="cellp s c ?m"]) (use spn[of ?m] jl in ‹simp_all add: fun_upd_apply›)
    have fr: "lframe ?B s ?u" using lframe_trans[OF conjunct1[OF S] fr1] by simp
    have hc': "heap_MsClause_C ?u c = heap_MsClause_C s c"
      using heap_MsClause_C_lframe[OF fr] cB by (simp add: Int_commute)
    have vals: "∀i < ?n. heap_w32 ?u (cellp s c i) = word_of_int (if i < Suc ?m then ?M ! i else ?L ! i)"
    proof (intro allI impI)
      fix i assume il: "i < ?n"
      show "heap_w32 ?u (cellp s c i) = word_of_int (if i < Suc ?m then ?M ! i else ?L ! i)"
      proof (cases "i = ?m")
        case True then show ?thesis using old by simp
      next
        case False
        then have "cellp s c i ≠ cellp s c ?m" using neq[of i ?m] il jl by simp
        then show ?thesis using S il False by (simp add: fun_upd_apply)
      qed
    qed
    have si': "sh_inv s c ?L ?M (Suc ?m) ?u" using fr hc' vals S by (simp add: sh_inv_def)
    show ?thesis
      unfolding shift_body_def
      apply runs_to_vcg
      apply (simp_all only: lcell_cellp[OF hc])
      subgoal using vu[of ?m] jl by simp
      subgoal using vu[of "Suc ?m"] jl by (simp add: j1)
      using si' i j1 jl by auto
  qed
  done
qed

lemma shrink_rep:
  assumes rep: "clause_rep s c cv" and l: "l ∈ set (c_lits cv)"
    and si: "sh_inv s c (c_lits cv) (remove1 l (c_lits cv)) (length (c_lits cv) - 1) u"
  defines "v ≡ heap_MsClause_C_map c
                 (λ_. literals_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsClause_C u c)) u"
  shows "clause_rep v c (cv⦇c_lits := remove1 l (c_lits cv)⦈) ∧ lframe (clause_fp s c) s v ∧
         clause_fp v c = clause_fp s c ∧ heap_typing v = heap_typing s ∧
         ghost'state_'' v = ghost'state_'' s ∧ dedicated_heap_MsAllocation_C v = dedicated_heap_MsAllocation_C s"
proof -
  let ?L = "c_lits cv" and ?M = "remove1 l (c_lits cv)" and ?n = "length (c_lits cv)"
  let ?f = "λ_. literals_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsClause_C u c)"
  note S = si[unfolded sh_inv_def]
  have r: "int.rep s (lits_of c) (map word_of_int ?L)" by (rule clause_rep_lits[OF rep])
  have n1: "1 ≤ ?n" using l by (cases ?L) auto
  have hc: "heap_MsClause_C u c = heap_MsClause_C s c" using S by simp
  have hiv: "heap_MsIntVec_C v (lits_of c) =
             MsIntVec_C.size_C_update (λa. a - 1) (heap_MsIntVec_C s (lits_of c))"
    unfolding v_def by (simp add: hc lits_heap)
  have ty: "heap_typing v = heap_typing s" "ghost'state_'' v = ghost'state_'' s"
    "dedicated_heap_MsAllocation_C v = dedicated_heap_MsAllocation_C s" "heap_w32 v = heap_w32 u"
    using S unfolding v_def by simp_all
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (lits_of c))) = ?n" using int.rep_len[OF r] by simp
  have sz1: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (lits_of c)) - 1) = ?n - 1"
    using sz n1 by (subst unat_minus_one) (auto simp: unat_eq_zero)
  have lenM: "length ?M = ?n - 1" using l by (simp add: length_remove1)
  have R: "int.rep v (lits_of c) (map word_of_int ?M) ∧ int.blk v (lits_of c) = int.blk s (lits_of c) ∧
           int.fp v (lits_of c) = int.fp s (lits_of c)"
  proof (rule int.rep_update[OF r])
    show "heap_typing v = heap_typing s" "ghost'state_'' v = ghost'state_'' s" by (fact ty(1), fact ty(2))
    show "MsIntVec_C.data_C (heap_MsIntVec_C v (lits_of c)) = MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of c))"
      "MsIntVec_C.capacity_C (heap_MsIntVec_C v (lits_of c)) = MsIntVec_C.capacity_C (heap_MsIntVec_C s (lits_of c))"
      by (simp_all add: hiv)
    show "unat (MsIntVec_C.size_C (heap_MsIntVec_C v (lits_of c))) = length (map word_of_int ?M)"
      using sz1 lenM by (simp add: hiv)
    show "length (map word_of_int ?M) ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (lits_of c)))"
      using int.rep_cap[OF r] lenM by simp
    show "∀i<length (map word_of_int ?M). heap_w32 v (cellp s c i) = map word_of_int ?M ! i"
      using S lenM by (simp add: ty(4))
  qed
  have lok: "lits_ok ?M" using rep set_remove1_subset[of l ?L] by (auto simp: clause_rep_def lits_ok_def)
  have hcv: "heap_MsClause_C v c = ?f (heap_MsClause_C u c)"
    unfolding v_def by (rule heap_MsClause_C.read_write_same)
  have fl: "clause_fields (heap_MsClause_C v c) (cv⦇c_lits := ?M⦈)"
    using rep hc hcv by (simp add: clause_rep_def clause_fields_def)
  have vv: "IS_VALID(MsClause_C) v c" using clause_rep_valid[OF rep] ty(1) by simp
  have dis: "ptr_span c ∩ int.blk v (lits_of c) = {}" using rep R by (simp add: clause_rep_def)
  have crep: "clause_rep v c (cv⦇c_lits := ?M⦈)" using vv R lok dis fl by (simp add: clause_rep_def)
  have fp: "clause_fp v c = clause_fp s c" using R by (simp add: clause_fp_def)
  have f1: "lframe (ptr_span c) u v" unfolding v_def by (rule lframe_heap_MsClause_C_map0)
  have "lframe (int.blk s (lits_of c) ∪ ptr_span c) s v" by (rule lframe_trans[OF conjunct1[OF S] f1])
  then have fr: "lframe (clause_fp s c) s v" by (simp add: clause_fp_def Un_commute)
  show ?thesis using crep fr fp ty by simp
qed

definition str_post where
  "str_post s c cv l r t ≡
     if l ∉ set (c_lits cv) ∨ ¬ c_xtra cv ∨ c_learnt cv then r = Result 0 ∧ t = s
     else r = Result (if calc_ok (remove1 l (c_lits cv)) then 1 else 0) ∧
          clause_rep t c (str_cl cv l) ∧ cl_frame s t c"

lemma str_cont_spec:
  assumes rep: "clause_rep s c cv" and xl: "c_xtra cv" "¬ c_learnt cv" and j: "unat j = fidx l (c_lits cv)"
  shows "str_cont c j ∙ s ⦃λr t. str_post s c cv l r t⦄"
proof -
  let ?L = "c_lits cv" and ?M = "remove1 l (c_lits cv)"
  have nsz: "unat (lsize s c) = length ?L" by (rule clause_cells(1)[OF rep])
  have jeq: "(j = lsize s c) = (l ∉ set ?L)"
    using j nsz fidx_less[of l ?L] fidx_le[of l ?L] by (auto simp: word_unat_eq_iff)
  show ?thesis
    unfolding str_cont_def
    apply runs_to_vcg
     subgoal using jeq by (simp add: str_post_def)
    subgoal premises P
    proof -
      have l: "l ∈ set ?L" using P jeq by simp
      show ?thesis
        apply (rule runs_to_weaken[OF str_shift[OF rep l j]])
        apply (elim exE conjE)
        subgoal premises Q for r u j'
        proof -
          let ?v = "heap_MsClause_C_map c
                 (λ_. literals_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsClause_C u c)) u"
          note V = shrink_rep[OF rep l Q(3)[unfolded Q(2)]]
          have cr: "clause_rep ?v c (cv⦇c_lits := ?M⦈)" using V by simp
          show ?thesis
            unfolding Q(1)
            apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF ms_clause_calc_abstraction'_spec[OF cr]])
            subgoal premises W for r t
            proof (cases "calc_ok ?M")
              case True
              have W': "c_xtra (cv⦇c_lits := ?M⦈) ∧ ¬ c_learnt (cv⦇c_lits := ?M⦈) ∧ calc_ok (c_lits (cv⦇c_lits := ?M⦈))"
                using True xl by simp
              note W3 = W[unfolded if_P[OF W']]
              have r: "r = Result 1" by (rule W3[THEN conjunct1])
              have t: "t = heap_MsClause_C_map c (extra_C_update (abstraction_C_update (λ_. absw_of (c_lits (cv⦇c_lits := ?M⦈))))) ?v"
                by (rule W3[THEN conjunct2, THEN conjunct1])
              have ct: "clause_rep t c (cv⦇c_lits := ?M, c_absw := absw_of ?M⦈)"
                using W3[THEN conjunct2, THEN conjunct2] by simp
              have iv: "heap_MsIntVec_C t = heap_MsIntVec_C ?v" unfolding t by (simp add: lits_heap)
              have fpt: "clause_fp t c = clause_fp ?v c"
                using int_rep_cong[OF iv] t by (simp add: clause_fp_def)
              have f2: "lframe (ptr_span c) ?v t" unfolding t by (rule lframe_heap_MsClause_C_map0)
              have fr: "lframe (clause_fp s c) s t"
                by (rule lframe_mono[OF lframe_trans[OF conjunct1[OF conjunct2[OF V]] f2]]) (auto simp: clause_fp_def)
              have "cl_frame s t c" using V fpt fr t by (simp add: cl_frame_def)
              then show ?thesis using r ct True l xl by (simp add: str_post_def str_cl_def Let_def)
            next
              case False
              have W': "¬ (c_xtra (cv⦇c_lits := ?M⦈) ∧ ¬ c_learnt (cv⦇c_lits := ?M⦈) ∧ calc_ok (c_lits (cv⦇c_lits := ?M⦈)))"
                using False by simp
              note W3 = W[unfolded if_not_P[OF W']]
              have "r = Result 0" "t = ?v" by (rule W3[THEN conjunct1], rule W3[THEN conjunct2])
              moreover have "cl_frame s ?v c" using V by (simp add: cl_frame_def)
              ultimately show ?thesis using cr False l xl by (simp add: str_post_def str_cl_def Let_def)
            qed
            done
        qed
        done
    qed
    done
qed

lemma ms_clause_strengthen'_spec:
  assumes rep: "clause_rep s c cv"
  shows "ms_clause_strengthen' c p ∙ s ⦃λr t. str_post s c cv (lit_of p) r t⦄"
proof -
  let ?L = "c_lits cv" and ?l = "lit_of p"
  let ?k = "fidx ?l ?L"
  note cw = clause_cells_w[where p=p, OF rep refl]
  have fl: "clause_fields (heap_MsClause_C s c) cv" using rep by (simp add: clause_rep_def)
  have ex: "(has_extra_C (heap_MsClause_C s c) = 0) = (¬ c_xtra cv)" "(learnt_C (heap_MsClause_C s c) ≠ 0) = c_learnt cv"
    using fl by (auto simp: clause_fields_def)
  have pos: "(0 < lsize s c) = (0 < length ?L)" using cw(1) by (simp add: word_less_nat_alt)
  have c0: "0 < length ?L ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)))) ∧
      (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)))) ≠
       SCAST(32 signed → 32) (x_C p)) = (?L ! 0 ≠ ?l)"
    using cw(2)[of 0] by simp
  have k0: "(0 < length ?L ∧ ?L ! 0 ≠ ?l) = (0 < ?k)"
    by (cases ?L) auto
  show ?thesis
    unfolding ms_clause_strengthen'_def
    apply (fold shift_body_def)
    apply (fold str_cont_def)
    apply (fold str_body_def)
    apply runs_to_vcg
         apply (rule clause_rep_valid[OF rep])
        subgoal using ex by (auto simp: str_post_def)
       subgoal using ex by (auto simp: str_post_def)
      subgoal using c0 pos by simp
     subgoal premises P
     proof -
       have xn: "c_xtra cv" "¬ c_learnt cv" using P ex by auto
       show ?thesis
         apply (rule runs_to_weaken[OF str_scan[where ri=1, OF rep]])
          subgoal using P c0 pos k0 by simp
         apply (elim exE conjE)
         subgoal premises Q for r t j ret
         proof -
           have jk: "unat j = ?k" and rt: "r = Result (j, ret)" "t = s" using Q by blast+
           show ?thesis unfolding rt using str_cont_spec[OF rep xn jk] by simp
         qed
         done
     qed
    subgoal premises P
    proof -
      have xn: "c_xtra cv" "¬ c_learnt cv" using P ex by auto
      show ?thesis
        apply (rule runs_to_weaken[OF str_scan[where ri=0, OF rep]])
         subgoal using P c0 pos k0 by auto
        apply (elim exE conjE)
        subgoal premises Q for r t j ret
        proof -
          have jk: "unat j = ?k" and rt: "r = Result (j, ret)" "t = s" using Q by blast+
          show ?thesis unfolding rt using str_cont_spec[OF rep xn jk] by simp
        qed
        done
    qed
    done
qed

subsection ‹Properties of the strengthened clause›

lemma str_cl_simps[simp]:
  "c_lits (str_cl cv l) = remove1 l (c_lits cv)" "c_learnt (str_cl cv l) = c_learnt cv"
  "c_xtra (str_cl cv l) = c_xtra cv" "c_mark (str_cl cv l) = c_mark cv" "c_act (str_cl cv l) = c_act cv"
  by (simp_all add: str_cl_def Let_def)

lemma str_cl_props:
  "distinct (c_lits cv) ⟹ c_lits (str_cl cv l) = removeAll l (c_lits cv)"
  "l ∈ set (c_lits cv) ⟹ length (c_lits (str_cl cv l)) = length (c_lits cv) - 1"
  "∀x∈set (c_lits cv). 0 ≤ x ⟹ c_absw (str_cl cv l) = clause_abstraction (c_lits (str_cl cv l))"
proof -
  show "distinct (c_lits cv) ⟹ c_lits (str_cl cv l) = removeAll l (c_lits cv)"
    by (simp add: distinct_remove1_removeAll)
  show "l ∈ set (c_lits cv) ⟹ length (c_lits (str_cl cv l)) = length (c_lits cv) - 1"
    by (simp add: length_remove1)
  assume nn: "∀x∈set (c_lits cv). 0 ≤ x"
  then have nn': "∀x∈set (remove1 l (c_lits cv)). 0 ≤ x" using set_remove1_subset by fastforce
  then have "calc_ok (remove1 l (c_lits cv))" by (simp add: calc_ok_def)
  moreover have "remove1 l (c_lits cv) ≠ [-2]" using nn' by auto
  ultimately show "c_absw (str_cl cv l) = clause_abstraction (c_lits (str_cl cv l))"
    by (simp add: str_cl_def Let_def absw_of_def)
qed

text ‹User-facing form of the strengthening spec.›
corollary ms_clause_strengthen'_spec':
  assumes rep: "clause_rep s c cv"
  shows "ms_clause_strengthen' c p ∙ s ⦃λr t.
    if lit_of p ∉ set (c_lits cv) ∨ ¬ c_xtra cv ∨ c_learnt cv then r = Result 0 ∧ t = s
    else r = Result (if calc_ok (remove1 (lit_of p) (c_lits cv)) then 1 else 0) ∧
         clause_rep t c (str_cl cv (lit_of p)) ∧ cl_frame s t c⦄"
  using ms_clause_strengthen'_spec[OF rep] unfolding str_post_def .

section ‹Arena-level corollaries›

text ‹Replacing the clause of one slot in place (same struct, same literal
  block, slot metadata and table untouched) preserves ‹arena_rep›.›
lemma arena_rep_clause_change:
  assumes rep: "arena_rep s a A" and j: "j < length (a_slots A)"
    and cr: "clause_rep t (clause_of (acell s a j)) cv'"
    and fr: "cl_frame s t (clause_of (acell s a j))"
  shows "arena_rep t a (A⦇a_slots := (a_slots A)[j := (a_slots A ! j)⦇s_cl := cv'⦈]⦈) ∧
         arena_fp t a = arena_fp s a"
proof -
  let ?q = "acell s a j" let ?c = "clause_of (acell s a j)" let ?X = "clause_fp s (clause_of (acell s a j))"
  let ?S' = "(a_slots A ! j)⦇s_cl := cv'⦈"
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have len: "length cs = length (a_slots A)" using alloc.rep_len[OF cs] arena_rep_count[OF rep] by simp
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  note F = fr[unfolded cl_frame_def]
  have lf: "lframe ?X s t" using F by simp
  have cellk: "ptr_span (acell s a k) ⊆ alloc.fp s a" if "k < length (a_slots A)" for k
  proof -
    have "k < unat (MsArena_C.capacity_C (heap_MsArena_C s a))" using cap that by simp
    then show ?thesis using arena_cell_span[of k s a] by (auto simp: alloc.fp_def)
  qed
  have lbj: "⋀k. k < length (a_slots A) ⟹ lblk s a k ∩ alloc.fp s a = {}" using rep by (simp add: arena_rep_def)
  have Xs: "?X = ptr_span ?c ∪ lblk s a j" by (simp add: clause_fp_def lblk_def)
  have cq: "ptr_span ?c ⊆ ptr_span ?q" by (rule alloc_clause_span)
  have aX: "ptr_span a ∩ ?X = {}"
    using alloc.rep_disj[OF cs] arena_cell_span[of j s a] cap j cq lbj[OF j] by (auto simp: Xs alloc.fp_def)
  have ha: "heap_MsArena_C t a = heap_MsArena_C s a" by (rule heap_MsArena_C_lframe[OF lf aX])
  have cdisj: "⋀k. k < length (a_slots A) ⟹ k ≠ j ⟹ ptr_span (acell s a k) ∩ ptr_span ?q = {}"
    by (rule root_cells_disj[OF alloc.rep_cells[OF cs] alloc.rep_bound[OF cs]]) (use j cap in simp_all)
  have oth: "?X ∩ (ptr_span (acell s a k) ∪ int.blk s (lits_of (clause_of (acell s a k)))) = {}"
    if k: "k < length (a_slots A)" "k ≠ j" for k
  proof -
    have "lblk s a j ∩ lblk s a k = {}" using rep j k by (auto simp: arena_rep_def)
    then show ?thesis
      using cdisj[OF k] cq lbj[OF j] lbj[OF k(1)] cellk[OF k(1)] cellk[OF j] by (auto simp: Xs lblk_def)
  qed
  have sk: "slot_rep t (acell s a k) (a_slots A ! k) ∧ lblk t a k = lblk s a k"
    if k: "k < length (a_slots A)" "k ≠ j" for k
    using slot_rep_frame[OF arena_rep_slot[OF rep k(1)] lf oth[OF k]] by (simp add: lblk_def ha)
  have hq: "heap_MsAllocation_C t ?q = clause_C_update (λ_. heap_MsClause_C t ?c) (heap_MsAllocation_C s ?q)"
    by (rule alloc_eqI) (use F in simp)
  have sj: "slot_rep t ?q ?S'"
    using cr arena_slot_fields[OF rep j] hq by (simp add: slot_rep_def slot_fields_def)
  have blkj: "lblk t a j = lblk s a j"
  proof -
    have d1: "ptr_span ?c ∩ int.blk t (lits_of ?c) = {}" using cr by (simp add: clause_rep_def)
    have d2: "ptr_span ?c ∩ int.blk s (lits_of ?c) = {}"
      using arena_rep_slot[OF rep j] by (simp add: slot_rep_def clause_rep_def)
    have e: "ptr_span ?c ∪ int.blk t (lits_of ?c) = ptr_span ?c ∪ int.blk s (lits_of ?c)"
      using F by (simp add: clause_fp_def)
    have "int.blk t (lits_of ?c) = int.blk s (lits_of ?c)" using d1 d2 e by blast
    then show ?thesis by (simp add: lblk_def ha)
  qed
  have ho: "heap_MsAllocation_C t (acell s a k) = heap_MsAllocation_C s (acell s a k)"
    if k: "k < length (a_slots A)" "k ≠ j" for k
    using heap_MsAllocation_C_lframe[OF lf] oth[OF k] by blast
  have ar: "alloc.rep t a (cs[j := heap_MsAllocation_C t ?q]) ∧ alloc.blk t a = alloc.blk s a ∧
            alloc.fp t a = alloc.fp s a"
    by (rule alloc.rep_set_cell[OF cs]) (use j len ho alloc.cell_cc_neq[OF cs, of _ j] cap F ha in auto)
  have sl: "∀k<length (a_slots A). slot_rep t (acell t a k) ((a_slots A)[j := ?S'] ! k)"
  proof (intro allI impI)
    fix k assume k: "k < length (a_slots A)"
    have e: "acell t a k = acell s a k" using ha by simp
    show "slot_rep t (acell t a k) ((a_slots A)[j := ?S'] ! k)"
    proof (cases "k = j")
      case True then show ?thesis using sj e j by simp
    next
      case False then show ?thesis using sk[OF k False] e by simp
    qed
  qed
  have lb: "∀k<length (a_slots A). lblk t a k = lblk s a k" using sk blkj by blast
  have "arena_rep t a (A⦇a_slots := (a_slots A)[j := ?S']⦈)"
    unfolding arena_rep_def using ar ha sl lb rep by (auto simp: arena_rep_def)
  moreover have "arena_fp t a = arena_fp s a"
    using ar ha lb arena_rep_count[OF rep] by (auto simp: arena_fp_def)
  ultimately show ?thesis by simp
qed

lemma aclause_aupd_cl:
  assumes "arena_wf A" "r ∈ arefs A" "r' ∈ arefs A"
  shows "aclause (aupd A r (λS. S⦇s_cl := cv⦈)) r' = (if r' = r then cv else aclause A r')"
    "arefs (aupd A r (λS. S⦇s_cl := cv⦈)) = arefs A"
  using aupd_props[of "λS. S⦇s_cl := cv⦈", OF _ assms(1,2)] assms(3) by (auto simp: aclause_def)

lemma arena_absw:
  assumes "arena_wf A" "r ∈ arefs A" "c_xtra (aclause A r)" "¬ c_learnt (aclause A r)"
    "∀l∈set (c_lits (aclause A r)). 0 ≤ l"
  shows "c_absw (aclause A r) = clause_abstraction (c_lits (aclause A r))"
proof -
  have "a_slots A ! aidx A r ∈ set (a_slots A)" using aidx_props(1)[OF assms(1,2)] by simp
  then show ?thesis using assms(1,3-5) unfolding arena_wf_def aclause_def by blast
qed

text ‹Strengthening the clause of arena reference ‹r›: the arena abstraction
  is updated in place (‹aupd›) with the strengthened clause.  Note that the
  slot keeps its ‹s_aw›, so ‹arena_wf›'s ‹s_aw = csize› fails after a
  successful strengthening (as in the source, where ‹shrink› leaves the
  region words allocated); the simplifier-level invariant must allow it.›
corollary ms_clause_strengthen'_arena:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A" and r: "r ∈ arefs A"
  shows "ms_clause_strengthen' (cpt s a A r) p ∙ s ⦃λres t.
    if lit_of p ∉ set (c_lits (aclause A r)) ∨ ¬ c_xtra (aclause A r) ∨ c_learnt (aclause A r)
    then res = Result 0 ∧ t = s
    else res = Result (if calc_ok (remove1 (lit_of p) (c_lits (aclause A r))) then 1 else 0) ∧
         arena_rep t a (aupd A r (λS. S⦇s_cl := str_cl (aclause A r) (lit_of p)⦈)) ∧
         arena_fp t a = arena_fp s a ∧ lframe (arena_fp s a) s t ∧
         heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s⦄"
proof -
  note cr = arena_rep_cpt[OF rep wf r]
  have j: "aidx A r < length (a_slots A)" by (rule aidx_props(1)[OF wf r])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_clause_strengthen'_spec'[OF cr(1)]])
    subgoal premises P for res t
    proof (cases "lit_of p ∉ set (c_lits (aclause A r)) ∨ ¬ c_xtra (aclause A r) ∨ c_learnt (aclause A r)")
      case True then show ?thesis using P by simp
    next
      case False
      let ?cv = "str_cl (aclause A r) (lit_of p)"
      have Q: "res = Result (if calc_ok (remove1 (lit_of p) (c_lits (aclause A r))) then 1 else 0)"
        "clause_rep t (cpt s a A r) ?cv" "cl_frame s t (cpt s a A r)" using P False by simp_all
      have AR: "arena_rep t a (A⦇a_slots := (a_slots A)[aidx A r := (a_slots A ! aidx A r)⦇s_cl := ?cv⦈]⦈) ∧
                arena_fp t a = arena_fp s a"
        by (rule arena_rep_clause_change[OF rep j]) (use Q in ‹simp_all add: cpt_def›)
      have up: "A⦇a_slots := (a_slots A)[aidx A r := (a_slots A ! aidx A r)⦇s_cl := ?cv⦈]⦈ =
                aupd A r (λS. S⦇s_cl := ?cv⦈)" by (simp add: aupd_def)
      have fr: "lframe (arena_fp s a) s t"
        using lframe_mono[OF _ cr(2)] Q(3) by (simp add: cl_frame_def)
      show ?thesis using False Q AR up fr by (simp add: cl_frame_def)
    qed
    done
qed

lemma lframe_lit_upd: "lframe (ptr_span out) s (heap_MsLit_C_update (λh. h(out := v)) s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ out] by auto

text ‹Subsumption test on two arena clauses; with well-formed literal lists
  the result is the mathematical ‹subsumes_spec›.›
corollary ms_clause_subsumes'_arena:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A" and r1: "r1 ∈ arefs A" and r2: "r2 ∈ arefs A"
    and out: "IS_VALID(MsLit_C) s out" and dis: "ptr_span out ∩ arena_fp s a = {}"
  shows "ms_clause_subsumes' (cpt s a A r1) (cpt s a A r2) out ∙ s ⦃λres t.
    if c_learnt (aclause A r1) ∨ c_learnt (aclause A r2) ∨ ¬ c_xtra (aclause A r1) ∨ ¬ c_xtra (aclause A r2)
    then res = Result 0 ∧ t = s
    else res = Result 1 ∧
         lit_of (heap_MsLit_C t out) =
           subsumes_res (c_lits (aclause A r1)) (c_lits (aclause A r2)) (c_absw (aclause A r1)) (c_absw (aclause A r2)) ∧
         (cl_ok (c_lits (aclause A r1)) ∧ cl_ok (c_lits (aclause A r2)) ⟶
            lit_of (heap_MsLit_C t out) = subsumes_spec (c_lits (aclause A r1)) (c_lits (aclause A r2))) ∧
         lframe (ptr_span out) s t ∧ arena_rep t a A ∧ arena_fp t a = arena_fp s a⦄"
proof -
  note c1 = arena_rep_cpt[OF rep wf r1] and c2 = arena_rep_cpt[OF rep wf r2]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_clause_subsumes'_spec[OF c1(1) c2(1) out]])
    subgoal premises P for res t
    proof (cases "c_learnt (aclause A r1) ∨ c_learnt (aclause A r2) ∨ ¬ c_xtra (aclause A r1) ∨ ¬ c_xtra (aclause A r2)")
      case True then show ?thesis using P by simp
    next
      case False
      obtain v where t: "t = heap_MsLit_C_update (λh. h(out := v)) s" and res: "res = Result 1"
        and v: "lit_of v = subsumes_res (c_lits (aclause A r1)) (c_lits (aclause A r2)) (c_absw (aclause A r1)) (c_absw (aclause A r2))"
        using P False by auto
      have fr: "lframe (ptr_span out) s t" unfolding t by (rule lframe_lit_upd)
      have ar: "arena_rep t a A ∧ arena_fp t a = arena_fp s a" by (rule arena_rep_frame[OF rep fr dis])
      have spec: "cl_ok (c_lits (aclause A r1)) ∧ cl_ok (c_lits (aclause A r2)) ⟶
          subsumes_res (c_lits (aclause A r1)) (c_lits (aclause A r2)) (c_absw (aclause A r1)) (c_absw (aclause A r2)) =
          subsumes_spec (c_lits (aclause A r1)) (c_lits (aclause A r2))"
      proof
        assume ok: "cl_ok (c_lits (aclause A r1)) ∧ cl_ok (c_lits (aclause A r2))"
        have "c_absw (aclause A r1) = clause_abstraction (c_lits (aclause A r1))"
          "c_absw (aclause A r2) = clause_abstraction (c_lits (aclause A r2))"
          using arena_absw[OF wf r1] arena_absw[OF wf r2] False ok by (auto simp: cl_ok_def)
        then show "subsumes_res (c_lits (aclause A r1)) (c_lits (aclause A r2)) (c_absw (aclause A r1)) (c_absw (aclause A r2)) =
          subsumes_spec (c_lits (aclause A r1)) (c_lits (aclause A r2))"
          using subsumes_res_spec ok by blast
      qed
      have lv: "lit_of (heap_MsLit_C t out) = lit_of v" unfolding t by simp
      show ?thesis using False res lv v spec fr ar by simp
    qed
    done
qed

end
