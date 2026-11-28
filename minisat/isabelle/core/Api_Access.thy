(* C-level specifications of the read-only base-solver accessors of
   c/minisat_api.c (isabelle/SIMP_PLAN.md WP7, accessors):
   ms_solver_value_var, ms_solver_model_value_var, ms_solver_model_value_lit,
   ms_solver_reason, ms_solver_level, ms_solver_abstract_level,
   ms_solver_n_assigns, ms_solver_n_clauses, ms_solver_n_learnts,
   ms_solver_n_vars, ms_solver_decision_level, ms_solver_okay,
   ms_solver_n_free_vars (and the static helper api_var).

   Each spec is total (runs_to, or ‹= Some› for the option-monad functions)
   and stated over solver_rep s p cs: the result is read off the abstract
   record cst, and the state is unchanged except for the out cell (and, for
   the two functions with an address-taken local, the released stack cell).
   The preconditions are exactly what the C needs: solver_rep and validity of
   the out pointer on the success path.

   Simplifier corollaries (‹*_simp›): the same accessors called on the base
   &q->base (bp q) of a simplifier with sr.simp_rep s q ss, via
   sr.simp_rep_base; the simplifier representation is kept and nothing outside
   the out cell changes.  minisat_api.c has no simp-level accessor wrapper (its
   ms_simp_* functions are add/solve wrappers, out of scope here). *)
theory Api_Access
  imports Simp_Basic "MiniSat_AC2.BCP" "MiniSat_AC2.Assign3"
begin

section ‹Counters (option monad)›

lemma solver_ivec_size:
  "solver_rep s p cs ⟹ MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p f)) = of_nat (length (iget f cs))"
  using int.rep_len[OF solver_rep_ivec_rep[of s p cs f, THEN conjunct1]] by simp

lemma solver_cvec_size:
  "solver_rep s p cs ⟹ MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p f)) = of_nat (length (cget f cs))"
  using cref.rep_len[OF solver_rep_cvec[of s p cs f]] by simp

lemma ms_solver_n_assigns'_spec:
  "solver_rep s p cs ⟹ ms_solver_n_assigns' p s = Some (of_nat (length (trail cs)))"
  using solver_ivec_size[of s p cs ITrail]
  by (simp add: ms_solver_n_assigns'_def solver_rep_valid obind_def oguard_def ogets_def)

lemma ms_solver_n_clauses'_spec:
  "solver_rep s p cs ⟹ ms_solver_n_clauses' p s = Some (of_nat (length (cls cs)))"
  using solver_cvec_size[of s p cs CClauses]
  by (simp add: ms_solver_n_clauses'_def solver_rep_valid obind_def oguard_def ogets_def)

lemma ms_solver_n_learnts'_spec:
  "solver_rep s p cs ⟹ ms_solver_n_learnts' p s = Some (of_nat (length (lrn cs)))"
  using solver_cvec_size[of s p cs CLearnts]
  by (simp add: ms_solver_n_learnts'_def solver_rep_valid obind_def oguard_def ogets_def)

lemma ms_solver_n_vars'_spec:
  "solver_rep s p cs ⟹ ms_solver_n_vars' p s = Some (of_nat (nv cs))"
  using solver_ivec_size[of s p cs IAssigns] solver_rep_nv[of s p cs]
  by (simp add: ms_solver_n_vars'_def solver_rep_valid obind_def oguard_def ogets_def)

lemma ms_solver_decision_level'_spec:
  "solver_rep s p cs ⟹ ms_solver_decision_level' p s = Some (of_nat (dl cs))"
  using solver_ivec_size[of s p cs ITrailLim]
  by (simp add: ms_solver_decision_level'_def solver_rep_valid dl_def obind_def oguard_def ogets_def)

lemma ms_solver_okay'_spec:
  "solver_rep s p cs ⟹ ∃b. ms_solver_okay' p s = Some b ∧ (b ≠ 0) = ok cs"
  using solver_rep_scalars_heap[of s p cs]
  by (simp add: ms_solver_okay'_def solver_rep_valid scalars_fields_def obind_def oguard_def ogets_def)

section ‹‹api_var››

definition api_ok :: "cst ⇒ int ⇒ bool" where
  "api_ok cs v ≡ ¬ failed cs ∧ 0 ≤ v ∧ nat v < nv cs"

lemma scast_wi_lt_size:
  "0 ≤ k ⟹ k < 2^31 ⟹ (SCAST(32 signed → 64) (word_of_int k) < (n::64 word)) ⟷ nat k < unat n"
  using size_le_scast[of k n] by (simp add: not_le[symmetric])

lemma api_var'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
  shows "api_var' p v s = Some (if api_ok cs v then 1 else 0)"
proof -
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))) = nv cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] solver_rep_nv[OF rep] by simp
  show ?thesis
    using fl sz scast_wi_lt_size[OF _ vb, of "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))"]
    by (auto simp: api_var'_def api_ok_def solver_rep_valid[OF rep] obind_def oguard_def ogets_def
        ocondition_def oreturn_def K_def)
qed

section ‹Reading a reference-vector cell›

lemma solver_cvec_read:
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (cget f cs)"
  shows "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p k) ∧
         heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p k) = cget f cs ! nat k"
proof -
  note cr = solver_rep_cvec[OF rep, of f]
  have kk: "k = int (nat k)" using k by simp
  have cap: "nat k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p f)))"
    using cref.rep_cap[OF cr] k by simp
  have v: "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int (nat k))"
    using cref.rep_cell_valid[OF cr cap] by simp
  have r: "heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int (nat k)) = cget f cs ! nat k"
    using cref.rep_cell_val[OF cr, of "nat k"] k by simp
  show ?thesis using v r kk by metis
qed

lemma heap_w32_update_self:
  "heap_w32_update (λa. a(x := a y)) s = heap_w32_update (λa. a(x := heap_w32 s y)) s"
  by (cases s) simp

section ‹‹ms_solver_value_var››

lemma api_var'_vcg:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and Q: "Q (Result (if api_ok cs v then 1 else 0)) s"
  shows "gets_the (api_var' p v) ∙ s ⦃Q⦄"
  apply runs_to_vcg
  using Q api_var'_spec[OF rep vb] by simp

lemma ms_solver_value_var'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and out: "api_ok cs v ⟹ IS_VALID(MsLbool_C) s out"
  shows "ms_solver_value_var' p v out ∙ s ⦃λr t.
     if api_ok cs v
     then r = Result 1 ∧ t = heap_MsLbool_C_update (λh. h(out := MsLbool_C (word_of_int (ass cs ! nat v)))) s
     else r = Result 0 ∧ t = s⦄"
  unfolding ms_solver_value_var'_def
  supply api_var'_vcg[OF rep vb, runs_to_vcg]
  apply runs_to_vcg
  using out solver_rep_valid[OF rep] solver_ivec_read[OF rep, of v IAssigns] solver_rep_nv[OF rep]
  by (auto simp: api_ok_def ucast_wi_32_8)

section ‹‹ms_solver_model_value_var››

definition model_ok :: "cst ⇒ int ⇒ bool" where
  "model_ok cs v ≡ ¬ failed cs ∧ 0 ≤ v ∧ nat v < length (model cs)"

lemma ms_solver_model_value_var'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and out: "model_ok cs v ⟹ IS_VALID(MsLbool_C) s out"
  shows "ms_solver_model_value_var' p v out ∙ s ⦃λr t.
     if model_ok cs v
     then r = Result 1 ∧ t = heap_MsLbool_C_update (λh. h(out := MsLbool_C (word_of_int (model cs ! nat v)))) s
     else r = Result 0 ∧ t = s⦄"
proof -
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IModel))) = length (model cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IModel, THEN conjunct1]] by simp
  have cmp: "0 ≤ v ⟹ (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IModel)) ≤ SCAST(32 signed → 64) (word_of_int v))
               ⟷ length (model cs) ≤ nat v"
    using size_le_scast[of v "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IModel))"] vb sz by simp
  show ?thesis
    unfolding ms_solver_model_value_var'_def
    apply runs_to_vcg
    using out fl cmp solver_rep_valid[OF rep] solver_ivec_read[OF rep, of v IModel]
    by (auto simp: model_ok_def ucast_wi_32_8)
qed

section ‹‹ms_solver_reason››

lemma ms_solver_reason'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and out: "api_ok cs v ⟹ nat v < length (rsn cs) ⟹ IS_VALID(32 word) s out"
  shows "ms_solver_reason' p v out ∙ s ⦃λr t.
     if api_ok cs v ∧ nat v < length (rsn cs)
     then r = Result 1 ∧ t = heap_w32_update (λh. h(out := rsn cs ! nat v)) s
     else r = Result 0 ∧ t = s⦄"
proof -
  have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p CReasons))) = length (rsn cs)"
    using cref.rep_len[OF solver_rep_cvec[OF rep, of CReasons]] by simp
  have cmp: "0 ≤ v ⟹ (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p CReasons)) ≤ SCAST(32 signed → 64) (word_of_int v))
               ⟷ length (rsn cs) ≤ nat v"
    using size_le_scast[of v "MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p CReasons))"] vb sz by simp
  show ?thesis
    unfolding ms_solver_reason'_def
    supply api_var'_vcg[OF rep vb, runs_to_vcg]
    apply runs_to_vcg
    using out cmp solver_rep_valid[OF rep] solver_cvec_read[OF rep, of v CReasons]
    by (auto simp: api_ok_def heap_w32_update_self)
qed

section ‹‹ms_solver_level››

lemma ms_solver_level'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and out: "api_ok cs v ⟹ nat v < length (lvl cs) ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out)"
  shows "ms_solver_level' p v out ∙ s ⦃λr t.
     if api_ok cs v ∧ nat v < length (lvl cs)
     then r = Result 1 ∧ t = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) out := word_of_int (lvl cs ! nat v))) s
     else r = Result 0 ∧ t = s⦄"
proof -
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ILevels))) = length (lvl cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ILevels, THEN conjunct1]] by simp
  have cmp: "0 ≤ v ⟹ (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ILevels)) ≤ SCAST(32 signed → 64) (word_of_int v))
               ⟷ length (lvl cs) ≤ nat v"
    using size_le_scast[of v "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ILevels))"] vb sz by simp
  show ?thesis
    unfolding ms_solver_level'_def
    supply api_var'_vcg[OF rep vb, runs_to_vcg]
    apply runs_to_vcg
    using out cmp solver_rep_valid[OF rep] solver_ivec_read[OF rep, of v ILevels]
    by (auto simp: api_ok_def heap_w32_update_self)
qed

section ‹‹ms_solver_n_free_vars››

lemma w64_small:
  assumes "unat (w::64 word) ≤ 2147483647"
  shows "sint (UCAST(64 → 32 signed) w) = int (unat w)" "UCAST(64 → 32) w = word_of_int (int (unat w))"
proof -
  have b: "unat w < 2^31" using assms by simp
  show "sint (UCAST(64 → 32 signed) w) = int (unat w)"
    using b sint_ucast_64_s32 by blast
  show "UCAST(64 → 32) w = word_of_int (int (unat w))"
    by fastforce
qed

lemma scast_ucast_wi:
  assumes "- (2^31) ≤ x" "x < 2^31"
  shows "SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int x :: 32 word)) = (word_of_int x :: 64 word)"
proof -
  have "sint (UCAST(32 → 32 signed) (word_of_int x :: 32 word)) = x"
    using assms by (simp add: sint_of_int_eq)
  then show ?thesis by (simp add: scast_def)
qed

lemma wi64_gt_max:
  assumes "- (2^31) ≤ x" "x < 2^31"
  shows "(0x7FFFFFFF < (word_of_int x :: 64 word)) ⟷ x < 0"
proof (cases "x < 0")
  case True
  have m: "x mod 2^64 = x + 2^64"
  proof -
    have "(x + 2^64) mod 2^64 = x + 2^64" using True assms by (intro mod_pos_pos_trivial) simp_all
    then show ?thesis by simp
  qed
  then have "unat (word_of_int x :: 64 word) = nat (x + 2^64)"
    by (simp add: unat_def uint_word_of_int_eq take_bit_eq_mod)
  then show ?thesis using True assms by (simp add: word_less_nat_alt)
next
  case False
  then have "unat (word_of_int x :: 64 word) = nat x"
    using assms by (simp add: unat_def uint_word_of_int_eq take_bit_int_eq_self)
  then show ?thesis using False assms by (simp add: word_less_nat_alt)
qed

lemma unat_le_iff_uint: "(unat (w::'a::len word) ≤ n) = (uint w ≤ int n)"
  by (simp add: nat_int_comparison(3))

lemma unat_wi64_small: "0 ≤ x ⟹ x ≤ 2147483647 ⟹ unat (word_of_int x :: 64 word) = nat x"
  by (simp add: unat_def uint_word_of_int_eq take_bit_int_eq_self)

text ‹The number of root-level assignments read by ‹ms_solver_n_free_vars›:
  ‹trail_lim[0]› if a decision level is open, else the trail size.›
definition nfv_roots :: "cst ⇒ int" where
  "nfv_roots cs ≡ if tlim cs = [] then int (length (trail cs)) else tlim cs ! 0"

definition nfv_ok :: "cst ⇒ bool" where
  "nfv_ok cs ≡ ¬ failed cs ∧ unat (dec_vars (ctr cs)) ≤ 2147483647 ∧ 0 ≤ nfv_roots cs ∧ nfv_roots cs ≤ 2147483647"

lemma ms_solver_n_free_vars'_spec:
  assumes rep: "solver_rep s p cs"
    and out: "nfv_ok cs ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out)"
  shows "ms_solver_n_free_vars' p out ∙ s ⦃λr t.
     if nfv_ok cs
     then r = Result 1 ∧
          t = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) out :=
                word_of_int (int (unat (dec_vars (ctr cs))) - nfv_roots cs))) s
     else r = Result 0 ∧ t = s⦄"
proof -
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
   and dv: "dec_vars_C (heap_MsSolver_C s p) = dec_vars (ctr cs)"
    using solver_rep_scalars_heap[OF rep] by (simp_all add: scalars_fields_def)
  have dvc: "(0x7FFFFFFF < dec_vars (ctr cs)) = (¬ unat (dec_vars (ctr cs)) ≤ 2147483647)"
    by (simp add: word_less_nat_alt not_le)
  have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))) = length (tlim cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct1]] by simp
  have tr: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrail))) = length (trail cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
  have tl0: "(MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim)) = 0) = (tlim cs = [])"
    using tl by (metis length_0_conv unat_eq_zero)
  have D: "nfv_ok cs ⟹
      sint (UCAST(64 → 32 signed) (dec_vars (ctr cs))) = int (unat (dec_vars (ctr cs))) ∧
      UCAST(64 → 32) (dec_vars (ctr cs)) = word_of_int (int (unat (dec_vars (ctr cs))))"
    using w64_small[of "dec_vars (ctr cs)"] by (simp add: nfv_ok_def)
  show ?thesis
  proof (cases "tlim cs = []")
    case True
    let ?T = "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrail))"
    have rt: "nfv_roots cs = int (unat ?T)" using True tr by (simp add: nfv_roots_def)
    have tc: "(0x7FFFFFFF < ?T) = (¬ unat ?T ≤ 2147483647)" by (simp add: word_less_nat_alt not_le)
    have T: "unat ?T ≤ 2147483647 ⟹ sint (UCAST(64 → 32 signed) ?T) = int (unat ?T) ∧
             UCAST(64 → 32) ?T = word_of_int (int (unat ?T))"
      using w64_small[of ?T] by simp
    show ?thesis unfolding ms_solver_n_free_vars'_def
      apply runs_to_vcg
      using True tl0 fl dv dvc rt tc T D out solver_rep_valid[OF rep]
       apply (auto simp: nfv_ok_def wi_hom_syms unat_le_iff_uint INT_MAX_def)
      by (insert uint_nonnegative[of "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C''])))"] uint_nonnegative[of "dec_vars (ctr cs)"], linarith)+
  next
    case False
    let ?x = "tlim cs ! 0"
    have k: "0 ≤ (0::int)" "nat 0 < length (iget ITrailLim cs)" using False by simp_all
    note rd = solver_ivec_read[OF rep k]
    have sx: "sint (word_of_int ?x :: 32 word) = ?x" using irange_sint[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct2], of 0] False by simp
    have xb: "- (2^31) ≤ ?x" "?x < 2^31"
      using sx sint_ge[of "word_of_int ?x :: 32 word"] sint_lt[of "word_of_int ?x :: 32 word"] by simp_all
    have rt: "nfv_roots cs = ?x" using False by (simp add: nfv_roots_def)
    have sc: "SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int ?x :: 32 word)) = (word_of_int ?x :: 64 word)"
      by (rule scast_ucast_wi[OF xb])
    have xc: "(0x7FFFFFFF < (word_of_int ?x :: 64 word)) = (?x < 0)" by (rule wi64_gt_max[OF xb])
    have X: "0 ≤ ?x ⟹ sint (UCAST(64 → 32 signed) (word_of_int ?x :: 64 word)) = ?x ∧
             UCAST(64 → 32) (word_of_int ?x :: 64 word) = word_of_int ?x"
      using w64_small[of "word_of_int ?x :: 64 word"] unat_wi64_small[of ?x] xb
      by (simp add: uint_word_of_int_eq take_bit_int_eq_self)
    show ?thesis unfolding ms_solver_n_free_vars'_def
      apply runs_to_vcg
      using False tl0 fl dv dvc rd rt sc xc X D xb out solver_rep_valid[OF rep]
       apply (auto simp: nfv_ok_def wi_hom_syms unat_le_iff_uint INT_MAX_def)
      by (insert uint_nonnegative[of "dec_vars (ctr cs)"], linarith)+
  qed
qed

section ‹Read-only steps›

text ‹‹rdonly X s t›: ‹t› differs from ‹s› only on ‹X› and on memory that is
  untyped or free stack in ‹s› (a released address-taken local).›
definition rdonly :: "addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "rdonly X s t ≡ ∃B. sfresh s X B ∧ lframe (X ∪ B) s t"

lemma rdonly_solver_rep:
  assumes r: "solver_rep s p cs" and ro: "rdonly X s t" and d: "X ∩ sfp s p = {}"
  shows "solver_rep t p cs ∧ sfp t p = sfp s p"
proof -
  obtain B where b: "sfresh s X B" "lframe (X ∪ B) s t" using ro by (auto simp: rdonly_def)
  have "(X ∪ B) ∩ sfp s p = {}"
    by (rule frame_sfresh_disj[OF b(1) d]) (use solver_rep_typed[OF r] solver_rep_stack_disj[OF r] in auto)
  then show ?thesis by (rule solver_rep_frame[OF r b(2)])
qed

lemma rdonly_simp_rep:
  assumes r: "sr.simp_rep s q ss" and ro: "rdonly X s t" and d: "X ∩ sr.ssfp s q = {}"
  shows "sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q"
proof -
  obtain B where b: "sfresh s X B" "lframe (X ∪ B) s t" using ro by (auto simp: rdonly_def)
  show ?thesis using sr.simp_rep_frame_sfresh[OF r b(2) b(1) d] by blast
qed

section ‹‹ms_solver_model_value_lit››

lemma ms_lit_var'_vcg:
  assumes "0 ≤ lit_of l" and "Q (Result (int (lit_var (lit_of l)))) s"
  shows "gets_the (ms_lit_var' l) ∙ s ⦃Q⦄"
  apply runs_to_vcg
  using assms ms_lit_var'_spec[OF assms(1)] by simp

definition mlit_ok :: "cst ⇒ MsLit_C ⇒ bool" where
  "mlit_ok cs l ≡ 0 ≤ lit_of l ∧ model_ok cs (int (lit_var (lit_of l)))"

lemma ms_solver_model_value_lit'_spec:
  assumes rep: "solver_rep s p cs"
    and out: "mlit_ok cs l ⟹ IS_VALID(MsLbool_C) s out"
    and ons: "mlit_ok cs l ⟹ ptr_span out ∩ stack_free (heap_typing s) = {}"
  shows "ms_solver_model_value_lit' p l out ∙ s ⦃λr t.
     if mlit_ok cs l
     then r = Result 1 ∧ rdonly (ptr_span out) s t ∧ heap_MsLbool_C t out = MsLbool_C (lit_value (model cs) (lit_of l))
     else r = Result 0 ∧ rdonly {} s t⦄"
  unfolding ms_solver_model_value_lit'_def
  apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
  subgoal premises P for d ptr vs
  proof -
    note al = P(1)
    let ?s1 = "heap_MsLbool_C.stack_ptr_acquire (Suc 0) vs ptr d s"
    note sfa = stack_alloc_facts[OF al]
    have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
      using lbool_stack_acquire[OF al, of vs] by simp_all
    have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
    have r1: "solver_rep ?s1 p cs" using solver_rep_frame[OF rep fr1 dj0] by blast
    have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
    have sfB: "sfresh s X (ptr_span ptr)" for X using sfa(2) by (auto simp: sfresh_def)
    have rel: "lframe (ptr_span ptr) u (heap_MsLbool_C.stack_ptr_release (Suc 0) ptr u)" if "heap_typing u = d" for u
      using lbool_stack_release_local[OF al, of u] that by simp
    have ro0: "rdonly {} s (heap_MsLbool_C.stack_ptr_release (Suc 0) ptr ?s1)"
      unfolding rdonly_def using sfB[of "{}"] lframe_trans[OF fr1 rel[OF ty1]] by auto
    show ?thesis
    proof (cases "mlit_ok cs l")
      case False
      show ?thesis
      proof (cases "lit_of l < 0")
        case True
        then show ?thesis using False ro0 by runs_to_vcg simp_all
      next
        case F2: False
        have lv: "ms_lit_var' l s' = Some (int (lit_var (lit_of l)))" for s'
          by (rule ms_lit_var'_spec) (use F2 in simp)
        have vb: "int (lit_var (lit_of l)) < 2^31" using lit_var_lt[of l] F2 by simp
        have mvs: "ms_solver_model_value_var' p (int (lit_var (lit_of l))) ptr ∙ ?s1 ⦃λr t. r = Result 0 ∧ t = ?s1⦄"
          by (rule runs_to_weaken[OF ms_solver_model_value_var'_spec[OF r1 vb, of ptr]])
             (use False F2 v1 in ‹auto simp: mlit_ok_def split: if_splits›)
        show ?thesis
          supply runs_to_weaken[OF mvs, runs_to_vcg] ms_lit_var'_vcg[runs_to_vcg]
          apply runs_to_vcg
          using False F2 ro0 by simp_all
      qed
    next
      case True
      have nn: "0 ≤ lit_of l" and mo: "model_ok cs (int (lit_var (lit_of l)))" using True by (auto simp: mlit_ok_def)
      have lv: "ms_lit_var' l s' = Some (int (lit_var (lit_of l)))" for s' by (rule ms_lit_var'_spec[OF nn])
      have vb: "int (lit_var (lit_of l)) < 2^31" using lit_var_lt[OF nn] by simp
      let ?w = "MsLbool_C (word_of_int (model cs ! lit_var (lit_of l)))"
      let ?s2 = "heap_MsLbool_C_update (λh. h(ptr := ?w)) ?s1"
      have mvs: "ms_solver_model_value_var' p (int (lit_var (lit_of l))) ptr ∙ ?s1 ⦃λr t. r = Result 1 ∧ t = ?s2⦄"
        by (rule runs_to_weaken[OF ms_solver_model_value_var'_spec[OF r1 vb, of ptr]]) (use mo v1 in simp_all)
      have vo: "IS_VALID(MsLbool_C) s out" by (rule out[OF True])
      have dop: "ptr_span out ∩ ptr_span ptr = {}"
        using sfa(2) ons[OF True] by blast
      have vo1: "IS_VALID(MsLbool_C) ?s1 out" using lframe_valid[OF fr1, of out] dop vo by blast
      have xv: "ms_lbool_xor' ?w (ms_lit_sign' l) = MsLbool_C (lit_value (model cs) (lit_of l))"
        using lbool_xor_val[of "model cs" l] by (simp add: ucast_wi_32_8)
      let ?X = "MsLbool_C (lit_value (model cs) (lit_of l))"
      let ?u = "heap_MsLbool_C_update (λh. h(out := ?X)) ?s2"
      have tyu: "heap_typing ?u = d" using ty1 by simp
      have f12: "lframe (ptr_span ptr) ?s1 ?s2" by (rule lframe_heap_MsLbool_C_upd0) simp
      have f2u: "lframe (ptr_span out) ?s2 ?u" by (rule lframe_heap_MsLbool_C_upd0) simp
      note fur = rel[OF tyu]
      have ro: "rdonly (ptr_span out) s (heap_MsLbool_C.stack_ptr_release (Suc 0) ptr ?u)"
        unfolding rdonly_def
        using sfB[of "ptr_span out"] lframe_trans[OF lframe_trans[OF lframe_trans[OF fr1 f12] f2u] fur]
        by (auto intro!: exI[of _ "ptr_span ptr"] elim!: lframe_mono)
      have hv: "heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release (Suc 0) ptr ?u) out = ?X"
        using fur dop by (simp add: lframe_def heaps_agree_def Int_commute)
      show ?thesis
        supply runs_to_weaken[OF mvs, runs_to_vcg] ms_lit_var'_vcg[runs_to_vcg]
        apply runs_to_vcg
        using True nn vo1 xv ro hv by simp_all
    qed
  qed
  done

section ‹‹ms_solver_abstract_level››

lemma and31_unat: "unat ((w::32 signed word) && 0x1F) = unat w mod 32"
proof -
  have m: "(0x1F::32 signed word) = mask 5" by (simp add: mask_def)
  have "w && mask 5 = w mod 2^5" by (rule word_mod_2p_is_mask[symmetric]) simp
  then show ?thesis unfolding m by (simp add: unat_mod)
qed

lemma and31_sint: "sint ((w::32 signed word) && 0x1F) = int (unat w mod 32)"
proof -
  let ?a = "w && 0x1F"
  have u: "uint ?a = int (unat w mod 32)" using and31_unat[of w] by (metis uint_nat)
  have b: "0 ≤ uint ?a" "uint ?a < 2^31" using u by simp_all
  have "sint ?a = sint (word_of_int (uint ?a) :: 32 signed word)" by simp
  also have "… = uint ?a"
  proof -
    have b': "- (2^31) ≤ uint ?a" by (rule order_trans[OF _ uint_nonnegative]) simp
    show ?thesis by (rule sint_of_int_eq) (use b(2) b' in simp_all)
  qed
  finally show ?thesis using u by simp
qed

lemma and31_props:
  fixes w :: "32 signed word"
  shows "0 ≤s (w && 0x1F)" "(w && 0x1F) <s 0x20"
  using and31_sint[of w] by (simp_all add: word_sle_def word_sless_alt)

lemma slot_value_wi:
  shows "MsIntSlot_C.value_C (heap_MsIntSlot_C (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (nxp q) := word_of_int L)) u) q) =
         (word_of_int L :: 32 signed word)"
  by (simp add: heap_MsIntSlot_C_def)

lemma slt0_wi:
  assumes "- (2^31) ≤ L" "L < 2^31"
  shows "((word_of_int L :: 32 signed word) <s 0) = (L < 0)"
  using assms by (simp add: word_sless_alt sint_of_int_eq)

lemma unat_wi_s32: "0 ≤ L ⟹ L < 2^31 ⟹ unat (word_of_int L :: 32 signed word) = nat L"
  by (simp add: unat_def uint_word_of_int_eq take_bit_int_eq_self)

definition alev_ok :: "cst ⇒ int ⇒ bool" where
  "alev_ok cs v ≡ api_ok cs v ∧ nat v < length (lvl cs) ∧ 0 ≤ lvl cs ! nat v"

lemma ms_solver_abstract_level'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and out: "alev_ok cs v ⟹ IS_VALID(32 word) s out"
    and ons: "alev_ok cs v ⟹ ptr_span out ∩ stack_free (heap_typing s) = {}"
  shows "ms_solver_abstract_level' p v out ∙ s ⦃λr t.
     if alev_ok cs v
     then r = Result 1 ∧ rdonly (ptr_span out) s t ∧ heap_w32 t out = 2 ^ (nat (lvl cs ! nat v) mod 32)
     else r = Result 0 ∧ rdonly {} s t⦄"
  unfolding ms_solver_abstract_level'_def
  apply (rule MsIntSlot_C.runs_to_with_fresh_stack_ptr(1))
  subgoal premises P for d q vs
  proof -
    note al = P(1)
    let ?s1 = "heap_MsIntSlot_C.stack_ptr_acquire (Suc 0) vs q d s"
    let ?rel = "heap_MsIntSlot_C.stack_ptr_release (Suc 0) q"
    note sfa = stack_alloc_facts[OF al]
    have fr1: "lframe (ptr_span q) s ?s1" and ty1: "heap_typing ?s1 = d"
      using slot_stack_acquire[OF al, of vs] by simp_all
    have dj0: "ptr_span q ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
    have r1: "solver_rep ?s1 p cs" using solver_rep_frame[OF rep fr1 dj0] by blast
    have v1: "IS_VALID(MsIntSlot_C) ?s1 q" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
    have vn: "IS_VALID(32 word) ?s1 (PTR_COERCE(32 signed word → 32 word) (nxp q))" by (rule slot_val_valid[OF v1])
    have sfB: "sfresh s X (ptr_span q)" for X using sfa(2) by (auto simp: sfresh_def)
    have rel: "lframe (ptr_span q) u (?rel u)" if "heap_typing u = d" for u
      using slot_stack_release_local[OF al, of u] that by simp
    have ro0: "rdonly {} s (?rel ?s1)"
      unfolding rdonly_def using sfB[of "{}"] lframe_trans[OF fr1 rel[OF ty1]] by auto
    note lv = ms_solver_level'_spec[OF r1 vb, of "nxp q"]
    show ?thesis
    proof (cases "api_ok cs v ∧ nat v < length (lvl cs)")
      case False
      have nok: "¬ alev_ok cs v" using False unfolding alev_ok_def by blast
      have lvs: "ms_solver_level' p v (nxp q) ∙ ?s1 ⦃λr t. r = Result 0 ∧ t = ?s1⦄"
        by (rule runs_to_weaken[OF lv]) (use False vn in ‹auto split: if_splits›)
      show ?thesis
        supply runs_to_weaken[OF lvs, runs_to_vcg]
        apply runs_to_vcg
        using nok ro0 by simp_all
    next
      case True
      let ?L = "lvl cs ! nat v"
      have k: "0 ≤ v" using True by (simp add: api_ok_def)
      have lr: "- (2^31) ≤ ?L" "?L < 2^31"
        using solver_rep_ivec_rep[OF rep, of ILevels, THEN conjunct2] True
        by (auto simp: irange_def)
      let ?s2 = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (nxp q) := word_of_int ?L)) ?s1"
      have lvs: "ms_solver_level' p v (nxp q) ∙ ?s1 ⦃λr t. r = Result 1 ∧ t = ?s2⦄"
        by (rule runs_to_weaken[OF lv]) (use True vn in simp_all)
      have ty2: "heap_typing ?s2 = d" using ty1 by simp
      have f12: "lframe (ptr_span q) ?s1 ?s2"
        unfolding slot_val_span[of q, symmetric] by (rule lframe_heap_w32_upd0) simp
      have sv: "MsIntSlot_C.value_C (heap_MsIntSlot_C ?s2 q) = word_of_int ?L" by (rule slot_value_wi)
      have neg: "(word_of_int ?L :: 32 signed word) <s 0 ⟷ ?L < 0" by (rule slt0_wi[OF lr])
      show ?thesis
      proof (cases "?L < 0")
        case True
        have nok: "¬ alev_ok cs v" using True by (simp add: alev_ok_def)
        have ro: "rdonly {} s (?rel ?s2)"
          unfolding rdonly_def using sfB[of "{}"] lframe_trans[OF lframe_trans[OF fr1 f12] rel[OF ty2]] by auto
        show ?thesis
          supply runs_to_weaken[OF lvs, runs_to_vcg]
          apply runs_to_vcg
          using nok ro sv neg True by simp_all
      next
        case F2: False
        have ok: "alev_ok cs v" using True F2 by (simp add: alev_ok_def)
        have vo: "IS_VALID(32 word) s out" by (rule out[OF ok])
        have dop: "ptr_span out ∩ ptr_span q = {}" using sfa(2) ons[OF ok] by blast
        have vo2: "IS_VALID(32 word) ?s2 out" using lframe_valid[OF lframe_trans[OF fr1 f12], of out] dop vo by simp
        let ?X = "(2::32 word) ^ (nat ?L mod 32)"
        have xe: "2 ^ unat ((word_of_int ?L :: 32 signed word) && 0x1F) = ?X"
          using and31_unat[of "word_of_int ?L"] unat_wi_s32[of ?L] F2 lr by simp
        let ?u = "heap_w32_update (λh. h(out := ?X)) ?s2"
        have tyu: "heap_typing ?u = d" using ty2 by simp
        have f2u: "lframe (ptr_span out) ?s2 ?u" by (rule lframe_heap_w32_upd0) simp
        note fur = rel[OF tyu]
        have ro: "rdonly (ptr_span out) s (?rel ?u)"
          unfolding rdonly_def
          using sfB[of "ptr_span out"] lframe_trans[OF lframe_trans[OF lframe_trans[OF fr1 f12] f2u] fur]
          by (auto intro!: exI[of _ "ptr_span q"] elim!: lframe_mono)
        have hv: "heap_w32 (?rel ?u) out = ?X"
          using fur dop by (simp add: lframe_def heaps_agree_def Int_commute)
        show ?thesis
          supply runs_to_weaken[OF lvs, runs_to_vcg]
          apply runs_to_vcg
          using ok sv neg F2 vo2 xe ro hv and31_props by simp_all
      qed
    qed
  qed
  done

section ‹The accessors on the base of a simplifier›

text ‹Each accessor called on ‹&q->base› (‹bp q›) of a simplifier with
  ‹sr.simp_rep s q ss› returns the value of the base record ‹sb ss›; the
  simplifier representation and its footprint are kept, and nothing outside
  the out cell changes (premise: the out cell lies outside the simplifier
  footprint).›

lemma ms_solver_n_assigns'_simp:
  "sr.simp_rep s q ss ⟹ ms_solver_n_assigns' (bp q) s = Some (of_nat (length (trail (sb ss))))"
  by (rule ms_solver_n_assigns'_spec[OF sr.simp_rep_base])

lemma ms_solver_n_clauses'_simp:
  "sr.simp_rep s q ss ⟹ ms_solver_n_clauses' (bp q) s = Some (of_nat (length (cls (sb ss))))"
  by (rule ms_solver_n_clauses'_spec[OF sr.simp_rep_base])

lemma ms_solver_n_learnts'_simp:
  "sr.simp_rep s q ss ⟹ ms_solver_n_learnts' (bp q) s = Some (of_nat (length (lrn (sb ss))))"
  by (rule ms_solver_n_learnts'_spec[OF sr.simp_rep_base])

lemma ms_solver_n_vars'_simp:
  "sr.simp_rep s q ss ⟹ ms_solver_n_vars' (bp q) s = Some (of_nat (nv (sb ss)))"
  by (rule ms_solver_n_vars'_spec[OF sr.simp_rep_base])

lemma ms_solver_decision_level'_simp:
  "sr.simp_rep s q ss ⟹ ms_solver_decision_level' (bp q) s = Some (of_nat (dl (sb ss)))"
  by (rule ms_solver_decision_level'_spec[OF sr.simp_rep_base])

lemma ms_solver_okay'_simp:
  "sr.simp_rep s q ss ⟹ ∃b. ms_solver_okay' (bp q) s = Some b ∧ (b ≠ 0) = ok (sb ss)"
  by (rule ms_solver_okay'_spec[OF sr.simp_rep_base])

lemma api_var'_simp:
  "sr.simp_rep s q ss ⟹ v < 2^31 ⟹ api_var' (bp q) v s = Some (if api_ok (sb ss) v then 1 else 0)"
  by (rule api_var'_spec[OF sr.simp_rep_base])

lemma ms_solver_value_var'_simp:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and out: "api_ok (sb ss) v ⟹ IS_VALID(MsLbool_C) s out" and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_solver_value_var' (bp q) v out ∙ s ⦃λr t.
     if api_ok (sb ss) v
     then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe (ptr_span out) s t ∧
          heap_MsLbool_C t out = MsLbool_C (word_of_int (ass (sb ss) ! nat v))
     else r = Result 0 ∧ t = s⦄"
proof -
  have W: "lframe (ptr_span out) s (heap_MsLbool_C_update (λh. h(out := x)) s)" for x
    by (rule lframe_heap_MsLbool_C_upd0) simp
  note F = sr.simp_rep_frame[OF r W od]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_value_var'_spec[OF sr.simp_rep_base[OF r] vb out]]) (use W F in auto)
qed

lemma ms_solver_model_value_var'_simp:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and out: "model_ok (sb ss) v ⟹ IS_VALID(MsLbool_C) s out" and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_solver_model_value_var' (bp q) v out ∙ s ⦃λr t.
     if model_ok (sb ss) v
     then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe (ptr_span out) s t ∧
          heap_MsLbool_C t out = MsLbool_C (word_of_int (model (sb ss) ! nat v))
     else r = Result 0 ∧ t = s⦄"
proof -
  have W: "lframe (ptr_span out) s (heap_MsLbool_C_update (λh. h(out := x)) s)" for x
    by (rule lframe_heap_MsLbool_C_upd0) simp
  note F = sr.simp_rep_frame[OF r W od]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_model_value_var'_spec[OF sr.simp_rep_base[OF r] vb out]]) (use W F in auto)
qed

lemma ms_solver_reason'_simp:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and out: "api_ok (sb ss) v ⟹ nat v < length (rsn (sb ss)) ⟹ IS_VALID(32 word) s out"
    and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_solver_reason' (bp q) v out ∙ s ⦃λr t.
     if api_ok (sb ss) v ∧ nat v < length (rsn (sb ss))
     then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe (ptr_span out) s t ∧
          heap_w32 t out = rsn (sb ss) ! nat v
     else r = Result 0 ∧ t = s⦄"
proof -
  have W: "lframe (ptr_span out) s (heap_w32_update (λh. h(out := x)) s)" for x
    by (rule lframe_heap_w32_upd0) simp
  note F = sr.simp_rep_frame[OF r W od]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_reason'_spec[OF sr.simp_rep_base[OF r] vb out]]) (use W F in auto)
qed

lemma ms_solver_level'_simp:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and out: "api_ok (sb ss) v ⟹ nat v < length (lvl (sb ss)) ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out)"
    and od: "ptr_span (PTR_COERCE(32 signed word → 32 word) out) ∩ sr.ssfp s q = {}"
  shows "ms_solver_level' (bp q) v out ∙ s ⦃λr t.
     if api_ok (sb ss) v ∧ nat v < length (lvl (sb ss))
     then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧
          lframe (ptr_span (PTR_COERCE(32 signed word → 32 word) out)) s t ∧
          heap_w32 t (PTR_COERCE(32 signed word → 32 word) out) = word_of_int (lvl (sb ss) ! nat v)
     else r = Result 0 ∧ t = s⦄"
proof -
  have W: "lframe (ptr_span (PTR_COERCE(32 signed word → 32 word) out)) s
             (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) out := x)) s)" for x
    by (rule lframe_heap_w32_upd0) simp
  note F = sr.simp_rep_frame[OF r W od]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_level'_spec[OF sr.simp_rep_base[OF r] vb out]]) (use W F in auto)
qed

lemma ms_solver_n_free_vars'_simp:
  assumes r: "sr.simp_rep s q ss"
    and out: "nfv_ok (sb ss) ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out)"
    and od: "ptr_span (PTR_COERCE(32 signed word → 32 word) out) ∩ sr.ssfp s q = {}"
  shows "ms_solver_n_free_vars' (bp q) out ∙ s ⦃λr t.
     if nfv_ok (sb ss)
     then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧
          lframe (ptr_span (PTR_COERCE(32 signed word → 32 word) out)) s t ∧
          heap_w32 t (PTR_COERCE(32 signed word → 32 word) out) =
            word_of_int (int (unat (dec_vars (ctr (sb ss)))) - nfv_roots (sb ss))
     else r = Result 0 ∧ t = s⦄"
proof -
  have W: "lframe (ptr_span (PTR_COERCE(32 signed word → 32 word) out)) s
             (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) out := x)) s)" for x
    by (rule lframe_heap_w32_upd0) simp
  note F = sr.simp_rep_frame[OF r W od]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_n_free_vars'_spec[OF sr.simp_rep_base[OF r] out]]) (use W F in auto)
qed

lemma ms_solver_model_value_lit'_simp:
  assumes r: "sr.simp_rep s q ss"
    and out: "mlit_ok (sb ss) l ⟹ IS_VALID(MsLbool_C) s out"
    and ons: "mlit_ok (sb ss) l ⟹ ptr_span out ∩ stack_free (heap_typing s) = {}"
    and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_solver_model_value_lit' (bp q) l out ∙ s ⦃λr t.
     sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧
     (if mlit_ok (sb ss) l
      then r = Result 1 ∧ rdonly (ptr_span out) s t ∧ heap_MsLbool_C t out = MsLbool_C (lit_value (model (sb ss)) (lit_of l))
      else r = Result 0 ∧ rdonly {} s t)⦄"
  by (rule runs_to_weaken[OF ms_solver_model_value_lit'_spec[OF sr.simp_rep_base[OF r] out ons]])
     (use rdonly_simp_rep[OF r _ od] rdonly_simp_rep[OF r, of "{}"] in ‹auto split: if_splits›)

lemma ms_solver_abstract_level'_simp:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and out: "alev_ok (sb ss) v ⟹ IS_VALID(32 word) s out"
    and ons: "alev_ok (sb ss) v ⟹ ptr_span out ∩ stack_free (heap_typing s) = {}"
    and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_solver_abstract_level' (bp q) v out ∙ s ⦃λr t.
     sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧
     (if alev_ok (sb ss) v
      then r = Result 1 ∧ rdonly (ptr_span out) s t ∧ heap_w32 t out = 2 ^ (nat (lvl (sb ss) ! nat v) mod 32)
      else r = Result 0 ∧ rdonly {} s t)⦄"
  by (rule runs_to_weaken[OF ms_solver_abstract_level'_spec[OF sr.simp_rep_base[OF r] vb out ons]])
     (use rdonly_simp_rep[OF r _ od] rdonly_simp_rep[OF r, of "{}"] in ‹auto split: if_splits›)

end
