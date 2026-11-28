(* C-level specifications of the resolvent functions of the simplifier
   (c/minisat_simp.c simp_merge_premises, ms_simp_merge_size, ms_simp_merge;
   source simp/SimpSolver.cc merge, both variants), isabelle/SIMP_PLAN.md WP5a.

   The results are the pure functions merge_size / merge of
   theories/Simp_Model.thy applied to the literal lists of the two clauses:
   for ms_simp_merge_size, *out = 0 iff merge_size v C D = None, and
   otherwise *size = the Some value; for ms_simp_merge, *out = 0 iff
   merge v C D = None, and otherwise the result vector (the base solver's
   add_tmp, the only vector the C passes) holds the Some value.

   The clause pointers are what the two arena lookups return (premise
   mclause: a represented clause owned by the arena component of the base,
   with non-negative literals); arena_mclause discharges it for live clauses
   of a well-formed arena. *)
theory Simp_Merge
  imports Simp_Extend Arena_Wf2
begin

section ‹Clause pointers from the arena›

text ‹A pointer returned by an arena lookup: ‹NULL›, or a represented clause
  whose footprint lies in the blocks of the arena component of the base and
  whose literals are non-negative.›
definition mclause :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ MsClause_C ptr ⇒ cval ⇒ bool" where
  "mclause s q c cv ⟷ c ≠ NULL ⟶
     clause_rep s c cv ∧ clause_fp s c ⊆ cblk s (bp q) CAr ∧ (∀l∈set (c_lits cv). 0 ≤ l)"

lemma arena_clause_blk:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A" and r: "r ∈ arefs A"
  shows "clause_fp s (cpt s a A r) ⊆ arena_fp s a - ptr_span a"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  let ?j = "aidx A r"
  have j: "?j < length (a_slots A)" by (rule aidx_props(1)[OF wf r])
  have jc: "?j < unat (MsArena_C.capacity_C (heap_MsArena_C s a))" using j arena_rep_cap[OF rep] by simp
  have d: "ptr_span a ∩ alloc.blk s a = {}" using alloc.rep_disj[OF cs] by simp
  have c1: "ptr_span (cpt s a A r) ⊆ alloc.blk s a"
    using alloc_clause_span[of "acell s a ?j"] arena_cell_span[OF jc] by (auto simp: cpt_def)
  have l1: "lblk s a ?j ∩ alloc.fp s a = {}" using rep j by (simp add: arena_rep_def)
  have sa: "ptr_span a ⊆ alloc.fp s a" by (simp add: alloc.fp_def)
  have "clause_fp s (cpt s a A r) ⊆ arena_fp s a" by (rule arena_rep_cpt(2)[OF rep wf r])
  moreover have "clause_fp s (cpt s a A r) ∩ ptr_span a = {}"
    using c1 d l1 sa by (auto simp: clause_fp_def cpt_def lblk_def)
  ultimately show ?thesis by blast
qed

lemma arena_mclause:
  assumes r: "sr.simp_rep s q ss" and wf: "arena_wf (ar (sb ss))" and x: "x ∈ arefs (ar (sb ss))"
    and ok: "∀l∈set (c_lits (aclause (ar (sb ss)) x)). 0 ≤ l"
  shows "mclause s q (cpt s (sar (bp q)) (ar (sb ss)) x) (aclause (ar (sb ss)) x)"
proof -
  note rb = sr.simp_rep_base[OF r]
  note ar = solver_rep_arena[OF rb]
  have "clause_fp s (cpt s (sar (bp q)) (ar (sb ss)) x) ⊆ cblk s (bp q) CAr"
    using arena_clause_blk[OF ar wf x] by (simp add: cblk_def)
  then show ?thesis using arena_rep_cpt(1)[OF ar wf x] ok by (simp add: mclause_def)
qed

text ‹The same under the simplifier's relaxed arena invariant ‹arena_wf'› (SR1).›
lemma arena_clause_blk_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "clause_fp s (cpt s a A r) ⊆ arena_fp s a - ptr_span a"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  let ?j = "aidx A r"
  have j: "?j < length (a_slots A)" by (rule aidx_props_w2(1)[OF wf r])
  have jc: "?j < unat (MsArena_C.capacity_C (heap_MsArena_C s a))" using j arena_rep_cap[OF rep] by simp
  have d: "ptr_span a ∩ alloc.blk s a = {}" using alloc.rep_disj[OF cs] by simp
  have c1: "ptr_span (cpt s a A r) ⊆ alloc.blk s a"
    using alloc_clause_span[of "acell s a ?j"] arena_cell_span[OF jc] by (auto simp: cpt_def)
  have l1: "lblk s a ?j ∩ alloc.fp s a = {}" using rep j by (simp add: arena_rep_def)
  have sa: "ptr_span a ⊆ alloc.fp s a" by (simp add: alloc.fp_def)
  have "clause_fp s (cpt s a A r) ⊆ arena_fp s a" by (rule arena_rep_cpt_w2(2)[OF rep wf r])
  moreover have "clause_fp s (cpt s a A r) ∩ ptr_span a = {}"
    using c1 d l1 sa by (auto simp: clause_fp_def cpt_def lblk_def)
  ultimately show ?thesis by blast
qed

lemma arena_mclause_w2:
  assumes r: "sr.simp_rep s q ss" and wf: "arena_wf' (ar (sb ss))" and x: "x ∈ arefs (ar (sb ss))"
    and ok: "∀l∈set (c_lits (aclause (ar (sb ss)) x)). 0 ≤ l"
  shows "mclause s q (cpt s (sar (bp q)) (ar (sb ss)) x) (aclause (ar (sb ss)) x)"
proof -
  note ar = solver_rep_arena[OF sr.simp_rep_base[OF r]]
  have "clause_fp s (cpt s (sar (bp q)) (ar (sb ss)) x) ⊆ cblk s (bp q) CAr"
    using arena_clause_blk_w2[OF ar wf x] by (simp add: cblk_def)
  then show ?thesis using arena_rep_cpt_w2(1)[OF ar wf x] ok by (simp add: mclause_def)
qed

text ‹The lookup itself under ‹arena_wf'›.›
lemma get_const_w2:
  "sr.simp_rep s q ss ⟹ arena_wf' (ar (sb ss)) ⟹
   ms_arena_get_const' (sar (bp q)) x s =
     Some (if x ∈ arefs (ar (sb ss)) then cpt s (sar (bp q)) (ar (sb ss)) x else NULL)"
  by (rule ms_arena_get_const'_spec_w2[OF solver_rep_arena[OF sr.simp_rep_base]])

section ‹Arithmetic facts›

lemma sint_plus1: "sint (w::32 signed word) < 2147483647 ⟹ sint (w + 1) = sint w + 1"
  using sint_ge[of w] by (simp add: sint_word_ariths(1) signed_take_bit_int_eq_self)

lemma sdiv2_nonneg: "0 ≤ (l::int) ⟹ l sdiv 2 = l div 2"
  by (simp add: signed_divide_int_def sgn_if)

lemma div2_eq_lit_var: "0 ≤ (a::int) ⟹ 0 ≤ b ⟹ (a div 2 = b div 2) ⟷ lit_var a = lit_var b"
  by (auto simp: lit_var_def nat_eq_iff2)

lemma div2_eq_var: "0 ≤ (a::int) ⟹ 0 ≤ v ⟹ (a div 2 = v) ⟷ lit_var a = nat v"
  by (auto simp: lit_var_def)

lemma xor1_lit_neg: "0 ≤ (l::int) ⟹ l XOR 1 = lit_neg l"
  by (cases "odd l") (simp_all add: lit_neg_def xor_one_eq)

section ‹‹simp_merge_premises››

lemma screp_merges: "sr.screp u q c (ss⦇s_merges := m⦈) = sr.screp u q c ss"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) simp_all
qed simp_all

definition mpre :: "sst ⇒ int ⇒ MsClause_C ptr ⇒ MsClause_C ptr ⇒ cval ⇒ cval ⇒ bool" where
  "mpre ss v ps qs cp cq ⟷ svar_ok ss v ∧ ps ≠ NULL ∧ qs ≠ NULL ∧ c_lits cp ≠ [] ∧ c_lits cq ≠ [] ∧
     length (c_lits cp) ≤ 2147483647 ∧ length (c_lits cq) ≤ 2147483647 ∧ s_merges ss < 2147483647"

lemma simp_merge_premises'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and cp: "ps ≠ NULL ⟹ clause_rep s ps cp" and cq: "qs ≠ NULL ⟹ clause_rep s qs cq"
  shows "simp_merge_premises' q v ps qs ∙ s ⦃λr t.
     if mpre ss v ps qs cp cq
     then r = Result 1 ∧ sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧
          lframe {ptr_val q} s t ∧
          t = heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s
     else r = Result 0 ∧ sfailed q ss s t⦄"
proof -
  let ?x = "merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)"
  let ?t = "heap_MsSimpSolver_C_map q (λ_. ?x) s"
  have mg: "sint (merges_C (heap_MsSimpSolver_C s q)) = s_merges ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have mlt: "s_merges ss < 2147483648" "- 2147483648 ≤ s_merges ss"
    using mg sint_lt[of "merges_C (heap_MsSimpSolver_C s q)"] sint_ge[of "merges_C (heap_MsSimpSolver_C s q)"]
    by simp_all
  have W: "sr.simp_rep ?t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp ?t q = sr.ssfp s q ∧ lframe {ptr_val q} s ?t"
    if lt: "s_merges ss < 2147483647"
  proof -
    have ae: "saddr_eq ?x (heap_MsSimpSolver_C s q)" by (simp add: saddr_eq_def)
    have sc: "simp_scalars ?x (ss⦇s_merges := s_merges ss + 1⦈)"
      using sr.simp_rep_scalars_heap[OF r] sint_plus1[of "merges_C (heap_MsSimpSolver_C s q)"] mg lt
      by (simp add: simp_scalars_def)
    have k: "sr.simp_rep ?t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp ?t q = sr.ssfp s q"
      by (rule sr.simp_rep_scalar_write[OF r ae sc _ screp_merges]) simp_all
    have "lframe {ptr_val q} s ?t"
      unfolding heap_MsSimpSolver_C_map_keep[OF ae] by (rule lframe_ded_simp0)
    then show ?thesis using k by simp
  qed
  have cl: "(0x7FFFFFFF < MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) ⟷ 2147483647 < length (c_lits cv)"
    "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s c)) = 0) ⟷ c_lits cv = []"
    if "clause_rep s c cv" for c cv
    using clause_cells(1)[OF that] by (simp_all add: word_less_nat_alt unat_eq_zero[symmetric])
  show ?thesis
    unfolding simp_merge_premises'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg] solver_fail'_sfailed_vcg[OF r, runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all add: mg INT_MAX_def)
    using cp cq cl W mlt sr.simp_rep_valid[OF r] clause_rep_valid by (auto simp: mpre_def)
qed

lemma simp_merge_premises'_vcg:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and cp: "ps ≠ NULL ⟹ clause_rep s ps cp" and cq: "qs ≠ NULL ⟹ clause_rep s qs cq"
    and ok: "mpre ss v ps qs cp cq ⟹
               Q (Result 1) (heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s)"
    and nok: "⋀t. ¬ mpre ss v ps qs cp cq ⟹ sfailed q ss s t ⟹ Q (Result 0) t"
  shows "simp_merge_premises' q v ps qs ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF simp_merge_premises'_spec[OF r vb cp cq]]) (auto split: if_splits intro: ok nok)

text ‹The state after a successful ‹simp_merge_premises›.›
lemma merges_state:
  assumes r: "sr.simp_rep s q ss" and lt: "s_merges ss < 2147483647"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe {ptr_val q} s t"
    "heap_w32 t = heap_w32 s" "heap_w8 t = heap_w8 s" "heap_MsClause_C t = heap_MsClause_C s"
    "heap_typing t = heap_typing s"
proof -
  have vb: "0 < (1::int)" by simp
  have ae: "saddr_eq (merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "heap_w32 t = heap_w32 s" "heap_w8 t = heap_w8 s" "heap_MsClause_C t = heap_MsClause_C s"
    "heap_typing t = heap_typing s"
    unfolding t_def k by (simp_all add: heap_MsClause_C_def[abs_def])
  have mg: "sint (merges_C (heap_MsSimpSolver_C s q)) = s_merges ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have sc: "simp_scalars (merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (ss⦇s_merges := s_merges ss + 1⦈)"
    using sr.simp_rep_scalars_heap[OF r] sint_plus1[of "merges_C (heap_MsSimpSolver_C s q)"] mg lt
    by (simp add: simp_scalars_def)
  have "sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q"
    unfolding t_def by (rule sr.simp_rep_scalar_write[OF r ae sc _ screp_merges]) simp_all
  moreover have "lframe {ptr_val q} s t" unfolding t_def k by (rule lframe_ded_simp0)
  ultimately show "sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧
      lframe {ptr_val q} s t" by simp
qed

section ‹Steps of a simplifier function with out cells›

text ‹Like ‹simp_step›, plus the out cells ‹X› of the caller.›
definition xstep :: "MsSimpSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "xstep q X s t ≡ ∃B. sfresh s (sr.ssfp s q) B ∧ lframe (sr.ssfp s q ∪ B ∪ X) s t ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"

lemma xstep_simp: "simp_step q s t ⟹ xstep q X s t"
  unfolding simp_step_def xstep_def by (blast intro: lframe_mono)

lemma xstep_lframe:
  assumes x: "xstep q X s t" and fr: "lframe A t u" and A: "A ⊆ sr.ssfp t q ∪ X" and e: "sr.ssfp u q = sr.ssfp t q"
  shows "xstep q X s u"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using x by (auto simp: xstep_def)
  have "lframe (sr.ssfp s q ∪ B ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use A b(3) in blast)
  then show ?thesis unfolding xstep_def using b e by blast
qed

section ‹Reading the two clauses›

lemma heap_clause_w32_upd[simp]: "heap_MsClause_C (heap_w32_update f u) = heap_MsClause_C u"
  by (simp add: heap_MsClause_C_def[abs_def])

lemma heap_clause_w8_upd[simp]: "heap_MsClause_C (heap_w8_update f u) = heap_MsClause_C u"
  by (simp add: heap_MsClause_C_def[abs_def])

lemma mclause_ssfp: "sr.simp_rep s q ss ⟹ mclause s q c cv ⟹ c ≠ NULL ⟹ clause_fp s c ⊆ sr.ssfp s q"
  using cblk_sfp[of s "bp q" CAr] sr.sfp_ssfp[of s q] by (auto simp: mclause_def)

lemma mclause_q:
  assumes r: "sr.simp_rep s q ss" and m: "mclause s q c cv" and c: "c ≠ NULL"
  shows "clause_fp s c ∩ ptr_span q = {}"
proof -
  have d: "cblk s (bp q) CAr ∩ ptr_span q = {}" using sr.simp_rep_SOWN[OF r] unfolding sr.SOWN_def by blast
  show ?thesis using d m c by (auto simp: mclause_def)
qed

text ‹A clause survives a change confined to ‹A› if ‹A› avoids its footprint.›
lemma mclause_frame:
  "sr.simp_rep s q ss ⟹ mclause s q c cv ⟹ c ≠ NULL ⟹ lframe A s t ⟹ A ∩ clause_fp s c = {} ⟹
   clause_rep t c cv"
  using clause_rep_frame[of s c cv A t] by (auto simp: mclause_def)

lemma clause_cell_read:
  assumes cr: "clause_rep u c cv" and j: "unat j < length (c_lits cv)"
  shows "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint j)) ∧
         sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint j))) = c_lits cv ! unat j ∧
         ptr_span (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint j)) ⊆ clause_fp u c"
proof -
  note cc = clause_cells[OF cr]
  have r: "int.rep u (lits_of c) (map word_of_int (c_lits cv))" using cr by (simp add: clause_rep_def)
  have cap: "unat j < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u (lits_of c)))"
    using int.rep_cap[OF r] j by simp
  have sp: "ptr_span (MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of c)) +⇩p int (unat j)) ⊆ int.blk u (lits_of c)"
    by (rule int.rep_cell_span[OF cap])
  have ui: "uint j = int (unat j)" by (rule uint_nat)
  show ?thesis
    unfolding ui using cc(2)[OF j] cc(3)[OF j] cc(4)[OF j] sp sint_woi[of "c_lits cv ! unat j"]
    by (simp add: lits_heap clause_fp_def) blast
qed

section ‹‹ms_simp_merge_size››

lemma uc64_sint: "unat (w::64 word) ≤ 2147483647 ⟹ sint (UCAST(64 → 32 signed) w) = int (unat w)"
proof -
  assume a: "unat w ≤ 2147483647"
  have u: "unat (UCAST(64 → 32 signed) w) = unat w" using a by (simp add: unat_ucast)
  have "UCAST(64 → 32 signed) w < 2 ^ (LENGTH(32 signed) - 1)" using u a by (simp add: word_less_nat_alt)
  then have "¬ msb (UCAST(64 → 32 signed) w)" by (rule not_msb_from_less)
  then have "sint (UCAST(64 → 32 signed) w) = uint (UCAST(64 → 32 signed) w)" by (rule sint_eq_uint)
  also have "… = int (unat (UCAST(64 → 32 signed) w))" by (rule uint_nat)
  finally show ?thesis unfolding u .
qed

lemma lframe_w32_upd: "lframe (ptr_span p) u (heap_w32_update (λh. h(p := w)) u)"
  by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)

lemma lframe_w8_upd: "lframe (ptr_span p) u (heap_w8_update (λh. h(p := w)) u)"
  by (rule lframe_heap_w8_upd0') (simp add: fun_upd_apply)

section ‹‹ms_simp_merge_size››

lemma ucast_size_m1:
  "unat (w::64 word) = n ⟹ UCAST(64 → 32) w - 1 = (word_of_int (int n - 1) :: 32 word)"
  by (metis of_int_of_nat_eq of_int_diff of_int_1 ucast_nat_def)

lemma sint_woi32: "- 2147483648 ≤ n ⟹ n ≤ 2147483647 ⟹ sint (word_of_int n :: 32 word) = n"
  by (simp add: sint_of_int_eq)

lemma woi32_eq_max: "- 2147483648 ≤ n ⟹ n ≤ 2147483647 ⟹ ((word_of_int n :: 32 word) = 0x7FFFFFFF) ⟷ n = 2147483647"
proof -
  assume a: "- 2147483648 ≤ n" and b: "n ≤ 2147483647"
  show ?thesis
  proof
    assume e: "(word_of_int n :: 32 word) = 0x7FFFFFFF"
    have "sint (word_of_int n :: 32 word) = sint (0x7FFFFFFF :: 32 word)" using e by simp
    then show "n = 2147483647" using sint_woi32[OF a b] by simp
  qed simp
qed

lemma ptr_ne_span: "ptr_span (a::32 word ptr) ⊆ F ⟹ ptr_span b ∩ F = {} ⟹ a ≠ b"
  using ptr_span_self[of a] by blast

section ‹The loops of ‹ms_simp_merge_size››

text ‹The inner scan of ‹ms_simp_merge_size› and ‹ms_simp_merge› (C lines
  545-553), as AutoCorres2 produces it.›
definition merge_scan :: "MsSolver_C ptr ⇒ MsClause_C ptr ⇒ 8 word ptr ⇒ int ⇒ (8 word, 8 word, lifted_globals) exn_monad" where
  "merge_scan p ptL out literal = try (do {
                (duplicate, j) ←
                  whileLoop (λ(duplicate, j) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s ptL)))
                    (λ(duplicate, j). do {
                      guard (λs. IS_VALID(32 word) s
                         (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ptL)) +⇩p uint j)));
                      other ← gets (λs. sint (heap_w32 s
                         (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ptL)) +⇩p uint j))));
                      when (other < 0) (do {
                                          ret ← liftE (solver_fail' p);
                                          throw (Inl ret)
                                        });
                      liftE (do {
                               guard (λs. - INT_MAX - 1 ≤ other sdiv 2);
                               guard (λ_. other sdiv 2 ≤ INT_MAX)
                             });
                      duplicate ←
                        condition (λs. other sdiv 2 = literal sdiv 2)
                          (do {
                             when (other = literal XOR 1)
                              (do {
                                 guard (λs. IS_VALID(8 word) s out);
                                 modify (heap_w8_update (λh. h(out := 0)));
                                 throw (Inl 1)
                               });
                             throw (Inr 1)
                           })
                          (return duplicate);
                      return (duplicate, j + 1)
                    })
                   (0::8 word, 0::64 word);
                return duplicate
              })"

text ‹The inner scan of the large clause for the variable of ‹literal›,
  over abstract states ‹SZ n›.›
lemma merge_scan_loop:
  fixes SZ :: "int ⇒ lifted_globals" and L :: "int list"
  assumes cL: "⋀n (j::64 word). unat j < length L ⟹
      IS_VALID(32 word) (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptL)) +⇩p uint j)) ∧
      sint (heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptL)) +⇩p uint j))) = L ! unat j"
    and nL: "⋀n. unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C (SZ n) ptL))) = length L"
    and w8: "⋀n. IS_VALID(8 word) (SZ n) out"
    and okL: "∀x∈set L. 0 ≤ x ∧ x ≤ 2147483647"
    and l0: "0 ≤ literal" "literal ≤ 2147483647"
  shows "merge_scan p ptL out literal ∙ (SZ n)
    ⦃λr t. (r = Result 0 ∧ mscan literal L = Some False ∧ t = SZ n) ∨
           (r = Result 1 ∧ mscan literal L = Some True ∧ t = SZ n) ∨
           (r = Exn 1 ∧ mscan literal L = None ∧ t = heap_w8_update (λh. h(out := 0)) (SZ n))⦄"
proof -
  define J where "J j t ⟷ t = SZ n ∧ unat j ≤ length L ∧ mscan literal L = mscan literal (drop (unat j) L)"
    for j :: "64 word" and t
  define K where "K e t ⟷ (e = Some (Inl (1::8 word)) ∧ mscan literal L = None ∧
      t = heap_w8_update (λh. h(out := 0)) (SZ n)) ∨ (e = Some (Inr (1::8 word)) ∧ mscan literal L = Some True ∧ t = SZ n)"
    for e and t
  have lt: "unat i < length L" if "i < lsize (SZ m) ptL" for i m
    using that nL[of m] by (simp add: word_less_nat_alt)
  have rd: "sint (heap_w32 (SZ m) (lcell (SZ m) ptL i)) = L ! unat i"
    "IS_VALID(32 word) (SZ m) (lcell (SZ m) ptL i)" if "i < lsize (SZ m) ptL" for i m
    using cL[OF lt[OF that]] by simp_all
  have nn: "0 ≤ L ! unat i" "L ! unat i ≤ 2147483647" if "i < lsize (SZ m) ptL" for i m
    using okL nth_mem[OF lt[OF that]] by blast+
  have suc: "unat (i + 1) = Suc (unat i)" if "i < lsize (SZ m) ptL" for i m
    using that by (metis less_is_non_zero_p1 unatSuc add.commute)
  have dsc: "mscan literal (drop (unat i) L) =
      (if lit_var (L ! unat i) = lit_var literal then (if L ! unat i = lit_neg literal then None else Some True)
       else mscan literal (drop (unat (i + 1)) L))" if "i < lsize (SZ m) ptL" for i m
    unfolding suc[OF that] by (subst Cons_nth_drop_Suc[OF lt[OF that], symmetric]) simp
  have sd: "(L ! unat i sdiv 2 = literal sdiv 2) ⟷ lit_var (L ! unat i) = lit_var literal"
    if "i < lsize (SZ m) ptL" for i m
    using sdiv2_nonneg[OF nn(1)[OF that]] sdiv2_nonneg[OF l0(1)] div2_eq_lit_var[OF nn(1)[OF that] l0(1)] by simp
  have dv: "L ! unat i div 2 ≤ 2147483647" if "i < lsize (SZ m) ptL" for i m
    using zdiv_le_dividend[of "L ! unat i" 2] nn[OF that] by simp
  have xr: "literal XOR 1 = lit_neg literal" by (rule xor1_lit_neg[OF l0(1)])
  have ex: "unat i = length L" if "¬ i < lsize (SZ m) ptL" "unat i ≤ length L" for i m
    using that nL[of m] by (simp add: word_less_nat_alt)
  show ?thesis
    unfolding merge_scan_def
    supply runs_to_whileLoop_fst[where J = J and K = K and
                R = "measure (λ((a::8 word, i::64 word), t::lifted_globals). length L - unat i)", runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all only: J_def K_def)
    apply (all ‹(elim conjE)?›)
    apply (all ‹(hypsubst)?›)
    apply (simp_all add: rd nn sd xr suc INT_MAX_def)
    apply (simp_all add: dsc ex w8 sdiv2_nonneg nn Suc_leI[OF lt] diff_less_mono2[OF lessI] lt)
    apply (all ‹(solves blast)?›)
    apply (all ‹(solves ‹frule nn(1), simp›)?›)
    apply (simp_all add: suc dv)
    done
qed

lemma merge_scan_vcg:
  fixes SZ :: "int ⇒ lifted_globals" and L :: "int list"
  assumes cL: "⋀n (j::64 word). unat j < length L ⟹
      IS_VALID(32 word) (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptL)) +⇩p uint j)) ∧
      sint (heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptL)) +⇩p uint j))) = L ! unat j"
    and nL: "⋀n. unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C (SZ n) ptL))) = length L"
    and w8: "⋀n. IS_VALID(8 word) (SZ n) out"
    and okL: "∀x∈set L. 0 ≤ x ∧ x ≤ 2147483647"
    and l0: "0 ≤ literal" "literal ≤ 2147483647"
    and q0: "mscan literal L = Some False ⟹ Q (Result 0) (SZ n)"
    and q1: "mscan literal L = Some True ⟹ Q (Result 1) (SZ n)"
    and q2: "mscan literal L = None ⟹ Q (Exn 1) (heap_w8_update (λh. h(out := 0)) (SZ n))"
  shows "merge_scan p ptL out literal ∙ (SZ n) ⦃Q⦄"
  by (rule runs_to_weaken[OF merge_scan_loop[of L SZ ptL out literal p n, OF cL nL w8 okL l0]])
     (use q0 q1 q2 in auto)

text ‹The outer loop of ‹ms_simp_merge_size› over the small clause ‹S›,
  with ‹*size› kept in the abstract states ‹SZ n›.›
lemma merge_size_loop:
  fixes SZ :: "int ⇒ lifted_globals" and FP :: "lifted_globals ⇒ bool" and S L :: "int list"
  assumes cS: "⋀n (j::64 word). unat j < length S ⟹
      IS_VALID(32 word) (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptS)) +⇩p uint j)) ∧
      sint (heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptS)) +⇩p uint j))) = S ! unat j"
    and cL: "⋀n (j::64 word). unat j < length L ⟹
      IS_VALID(32 word) (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptL)) +⇩p uint j)) ∧
      sint (heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word)
        (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ n) ptL)) +⇩p uint j))) = L ! unat j"
    and nS: "⋀n. unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C (SZ n) ptS))) = length S"
    and nL: "⋀n. unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C (SZ n) ptL))) = length L"
    and w8: "⋀n. IS_VALID(8 word) (SZ n) out"
    and hsz: "⋀n. heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word) sz) = word_of_int n"
    and inc: "⋀n. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) sz := a (PTR_COERCE(32 signed word → 32 word) sz) + 1)) (SZ n) = SZ (n + 1)"
    and fl: "⋀n. solver_fail' p ∙ (SZ n) ⦃λr t. r = Result 0 ∧ FP t⦄"
    and okS: "∀x∈set S. 0 ≤ x ∧ x ≤ 2147483647" and okL: "∀x∈set L. 0 ≤ x ∧ x ≤ 2147483647"
    and v0: "0 ≤ v" and ne: "L ≠ []" and szL: "length L ≤ 2147483647"
shows "whileLoop (λi s. i < MsIntVec_C.size_C (literals_C (heap_MsClause_C s ptS)))
    (λi. do {
          guard (λs. IS_VALID(32 word) s
                 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ptS)) +⇩p uint i)));
          literal ← gets (λs. sint (heap_w32 s
                     (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ptS)) +⇩p uint i))));
          condition (λs. literal < 0)
            (liftE (solver_fail' p) >>= throw)
            (do {
               liftE (do {
                        guard (λs. - INT_MAX - 1 ≤ literal sdiv 2);
                        guard (λ_. literal sdiv 2 ≤ INT_MAX)
                      });
               unless (literal sdiv 2 = v)
                (do {
                   duplicate ←
                     try (do {
                            (duplicate, j) ←
                              whileLoop (λ(duplicate, j) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s ptL)))
                                (λ(duplicate, j). do {
                                  guard (λs. IS_VALID(32 word) s
                                     (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ptL)) +⇩p uint j)));
                                  other ← gets (λs. sint (heap_w32 s
                                     (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ptL)) +⇩p uint j))));
                                  when (other < 0) (do {
                                                      ret ← liftE (solver_fail' p);
                                                      throw (Inl ret)
                                                    });
                                  liftE (do {
                                           guard (λs. - INT_MAX - 1 ≤ other sdiv 2);
                                           guard (λ_. other sdiv 2 ≤ INT_MAX)
                                         });
                                  duplicate ←
                                    condition (λs. other sdiv 2 = literal sdiv 2)
                                      (do {
                                         when (other = literal XOR 1)
                                          (do {
                                             guard (λs. IS_VALID(8 word) s out);
                                             modify (heap_w8_update (λh. h(out := 0)));
                                             throw (Inl 1)
                                           });
                                         throw (Inr 1)
                                       })
                                      (return duplicate);
                                  return (duplicate, j + 1)
                                })
                               (0::8 word, 0::64 word);
                            return duplicate
                          });
                   when (duplicate = 0)
                    (do {
                       condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) sz) = 0x7FFFFFFF)
                         (liftE (solver_fail' p) >>= throw)
                         skip;
                       liftE
                        (do {
                           guard (λs. 0 ≤ 2147483649 + sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) sz)));
                           guard (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) sz)) < INT_MAX);
                           modify (heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) sz :=
                                     a (PTR_COERCE(32 signed word → 32 word) sz) + 1)))
                         })
                     })
                 })
             });
          return (i + 1)
        })
   (0::64 word) ∙ (SZ (int (length L) - 1))
    ⦃λr t. (∀i. r = Result i ⟶ (∃acc. mfold (nat v) L [] S = Some acc ∧
                 int (length L) - 1 + int (length acc) ≤ 2147483647 ∧
                 t = SZ (int (length L) - 1 + int (length acc)))) ∧
           (∀e. r = Exn e ⟶ (e = 1 ∧ mfold (nat v) L [] S = None ∧
                 (∃n. t = heap_w8_update (λh. h(out := 0)) (SZ n))) ∨
                (e = 0 ∧ FP t ∧ ¬ length L + length S ≤ 2147483647))⦄"
proof -
  define b where "b = int (length L) - 1"
  have b0: "0 ≤ b" "b ≤ 2147483646" using ne szL by (simp_all add: b_def Suc_le_eq)
  define OJ where "OJ i t ⟷ unat i ≤ length S ∧ (∃acc. mfold (nat v) L [] S = mfold (nat v) L acc (drop (unat i) S) ∧
      length acc ≤ unat i ∧ b + int (length acc) ≤ 2147483647 ∧ t = SZ (b + int (length acc)))"
    for i :: "64 word" and t
  define OK where "OK e t ⟷ (e = Some (1::8 word) ∧ mfold (nat v) L [] S = None ∧
      (∃n. t = heap_w8_update (λh. h(out := 0)) (SZ n))) ∨
      (e = Some 0 ∧ FP t ∧ ¬ length L + length S ≤ 2147483647)" for e t
  have lt: "unat i < length S" if "i < lsize (SZ m) ptS" for i m
    using that nS[of m] by (simp add: word_less_nat_alt)
  have rd: "sint (heap_w32 (SZ m) (lcell (SZ m) ptS i)) = S ! unat i"
    "IS_VALID(32 word) (SZ m) (lcell (SZ m) ptS i)" if "i < lsize (SZ m) ptS" for i m
    using cS[OF lt[OF that]] by simp_all
  have nn: "0 ≤ S ! unat i" "S ! unat i ≤ 2147483647" if "i < lsize (SZ m) ptS" for i m
    using okS nth_mem[OF lt[OF that]] by blast+
  have dv: "S ! unat i div 2 ≤ 2147483647" if "i < lsize (SZ m) ptS" for i m
    using zdiv_le_dividend[of "S ! unat i" 2] nn[OF that] by simp
  have suc: "unat (i + 1) = Suc (unat i)" if "i < lsize (SZ m) ptS" for i m
    using that by (metis less_is_non_zero_p1 unatSuc add.commute)
  have ex: "unat i = length S" if "¬ i < lsize (SZ m) ptS" "unat i ≤ length S" for i m
    using that nS[of m] by (simp add: word_less_nat_alt)
  have mst: "mfold (nat v) L acc (drop (unat i) S) =
      (if lit_var (S ! unat i) = nat v then mfold (nat v) L acc (drop (Suc (unat i)) S) else
       (case mscan (S ! unat i) L of None ⇒ None
        | Some True ⇒ mfold (nat v) L acc (drop (Suc (unat i)) S)
        | Some False ⇒ mfold (nat v) L (acc @ [S ! unat i]) (drop (Suc (unat i)) S)))"
    if "i < lsize (SZ m) ptS" for i m acc
    by (subst Cons_nth_drop_Suc[OF lt[OF that], symmetric]) simp
  have sdv: "(S ! unat i sdiv 2 = v) ⟷ lit_var (S ! unat i) = nat v" if "i < lsize (SZ m) ptS" for i m
    using sdiv2_nonneg[OF nn(1)[OF that]] div2_eq_var[OF nn(1)[OF that] v0] by simp
  have flv: "solver_fail' p ∙ (SZ n) ⦃Q⦄" if "⋀t. FP t ⟹ Q (Result 0) t" for n Q
    by (rule runs_to_weaken[OF fl]) (use that in auto)
  have hs: "sint (heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word) sz)) = n" if "- 2147483648 ≤ n" "n ≤ 2147483647" for n
    using sint_woi32[OF that] hsz[of n] by simp
  have hm: "(heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word) sz) = 0x7FFFFFFF) ⟷ n = 2147483647" if "- 2147483648 ≤ n" "n ≤ 2147483647" for n
    using woi32_eq_max[OF that] hsz[of n] by simp
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(i, t). length S - unat i)" and
          I = "λr t. (∃i. r = Result i ∧ OJ i t) ∨ (∃e. r = Exception e ∧ e ≠ default ∧ OK e t)"])
    subgoal by simp
    subgoal unfolding OJ_def b_def using szL by (intro disjI1 exI conjI[OF refl]) (auto intro!: exI[of _ "[]"])
    subgoal for a t by (auto simp: OJ_def b_def dest!: ex)
    subgoal for a t by (auto simp: OK_def)
    subgoal premises pr for i t
    proof -
      obtain acc where a: "unat i ≤ length S" "mfold (nat v) L [] S = mfold (nat v) L acc (drop (unat i) S)"
        "length acc ≤ unat i" "b + int (length acc) ≤ 2147483647" and t: "t = SZ (b + int (length acc))"
        using pr(2) by (auto simp: OJ_def)
      let ?m = "b + int (length acc)"
      have c: "i < lsize (SZ ?m) ptS" using pr(1) t by simp
      have m0: "0 ≤ ?m" "?m ≤ 2147483647" using b0 a(4) by simp_all
      have hs': "sint (heap_w32 (SZ ?m) (PTR_COERCE(32 signed word → 32 word) sz)) = ?m" by (rule hs) (use m0 in simp_all)
      have hm': "(heap_w32 (SZ ?m) (PTR_COERCE(32 signed word → 32 word) sz) = 0x7FFFFFFF) ⟷ ?m = 2147483647" by (rule hm) (use m0 in simp_all)
      have dvv: "(S ! unat i div 2 = v) ⟷ lit_var (S ! unat i) = nat v" by (rule div2_eq_var[OF nn(1)[OF c] v0])
      have nn0: "¬ S ! unat i < 0" using nn(1)[OF c] by simp
      note ui = lt[OF c] and su = suc[OF c] and ms = a(2)[unfolded mst[OF c]]
      show ?thesis
        unfolding t merge_scan_def[symmetric]
        supply merge_scan_vcg[where L = L and SZ = SZ, OF cL nL w8 okL, runs_to_vcg] flv[runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: rd[OF c] nn[OF c] dv[OF c] sdiv2_nonneg[OF nn(1)[OF c]] dvv hs' hm' inc su INT_MAX_def)
        apply (simp_all add: nn0 OJ_def OK_def ms ui su m0)
        subgoal using a(3) ui unfolding b_def by linarith
        subgoal using m0 by linarith
        subgoal using ui a(3) m0 by (intro conjI exI[of _ "acc @ [S ! unat i]"]) (simp_all add: Suc_le_eq ac_simps)
        subgoal using ui by linarith
        subgoal using ui a(3,4) by (intro conjI exI[of _ acc]) (simp_all add: Suc_le_eq)
        subgoal using ui by linarith
        subgoal by blast
        subgoal using ui a(3,4) by (intro conjI exI[of _ acc]) (simp_all add: Suc_le_eq)
        subgoal using ui by linarith
        done
    qed
    done
qed

lemma sint_nat_m1:
  "0 < a ⟹ int a - 1 + int b ≤ 2147483647 ⟹
   sint (word_of_nat a - 1 + word_of_nat b :: 32 word) = int a - 1 + int b"
proof -
  assume h: "0 < a" "int a - 1 + int b ≤ 2147483647"
  have "(word_of_nat a - 1 + word_of_nat b :: 32 word) = word_of_int (int a - 1 + int b)" by simp
  then show ?thesis using sint_woi32[of "int a - 1 + int b"] h by simp
qed

lemma ms_simp_merge_size'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and gl: "ms_arena_get_const' (sar (bp q)) l s = Some ps"
    and gr: "ms_arena_get_const' (sar (bp q)) l' s = Some qs"
    and mp: "mclause s q ps cp" and mq: "mclause s q qs cq"
    and so: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) sz)" and oo: "IS_VALID(8 word) s out"
    and dso: "ptr_span (PTR_COERCE(32 signed word → 32 word) sz) ∩ sr.ssfp s q = {}" and doo: "ptr_span out ∩ sr.ssfp s q = {}"
  defines "X ≡ ptr_span (PTR_COERCE(32 signed word → 32 word) sz) ∪ ptr_span out"
  shows "ms_simp_merge_size' q l l' v sz out ∙ s ⦃λres t.
     (res = Result 1 ∧ sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧
        xstep q X s t ∧
        (case merge_size (nat v) (c_lits cp) (c_lits cq) of None ⇒ heap_w8 t out = 0
         | Some n ⇒ heap_w8 t out = 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) sz)) = n)) ∨
     (res = Result 0 ∧ (∃m. sr.simp_rep t q (sfail (ss⦇s_merges := m⦈))) ∧ sr.SDead t q ∧ xstep q X s t ∧
        ¬ (mpre ss v ps qs cp cq ∧ length (c_lits cp) + length (c_lits cq) ≤ 2147483647))⦄"
proof -
  let ?C = "c_lits cp" and ?D = "c_lits cq"
  let ?ss1 = "ss⦇s_merges := s_merges ss + 1⦈"
  let ?lv = "nat v"
  define T1 where "T1 = heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  define SZ where "SZ n = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) sz := word_of_int n)) T1" for n :: int
  define FP where "FP t ⟷ (∃m. sr.simp_rep t q (sfail (ss⦇s_merges := m⦈))) ∧ sr.SDead t q ∧ xstep q X s t" for t
  define MP where "MP ⟷ mpre ss v ps qs cp cq"
  have g1: "gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) l) ∙ s ⦃Q⦄"
    if "Q (Result ps) s" for Q
    unfolding base_arena_ptr using gl that by (simp add: runs_to_gets_the_iff)
  have g2: "gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) l') ∙ s ⦃Q⦄"
    if "Q (Result qs) s" for Q
    unfolding base_arena_ptr using gr that by (simp add: runs_to_gets_the_iff)
  have cpr: "ps ≠ NULL ⟹ clause_rep s ps cp" and cqr: "qs ≠ NULL ⟹ clause_rep s qs cq"
    using mp mq by (simp_all add: mclause_def)
  ― ‹facts under the premises›
  have M1: "ps ≠ NULL" "qs ≠ NULL" "s_merges ss < 2147483647" "svar_ok ss v" "?C ≠ []" "?D ≠ []"
    if "MP" using that by (simp_all add: MP_def mpre_def)
  note ms = merges_state[OF r, folded T1_def]
  have T1s: "heap_w32 T1 = heap_w32 s" "heap_w8 T1 = heap_w8 s" "heap_MsClause_C T1 = heap_MsClause_C s"
    "heap_typing T1 = heap_typing s" if "MP" using ms(2-5)[OF M1(3)[OF that]] by simp_all
  have SZs: "heap_w32 (SZ n) = (heap_w32 s)(PTR_COERCE(32 signed word → 32 word) sz := word_of_int n)" "heap_w8 (SZ n) = heap_w8 s"
    "heap_MsClause_C (SZ n) = heap_MsClause_C s" "heap_typing (SZ n) = heap_typing s" if "MP" for n
    unfolding SZ_def using T1s[OF that] by (simp_all add: fun_eq_iff)
  have T1st: "sr.simp_rep T1 q ?ss1 ∧ sr.ssfp T1 q = sr.ssfp s q ∧ xstep q X s T1" if "MP"
  proof -
    note k = ms(1)[OF M1(3)[OF that]]
    have "simp_step q s T1"
      by (rule simp_stepI[OF conjunct2[OF conjunct2[OF k]]]) (use sr.span_ssfp[of q s] ptr_span_self[of q] k in auto)
    then show ?thesis using k xstep_simp by blast
  qed
  have SZst: "sr.simp_rep (SZ n) q ?ss1 ∧ sr.ssfp (SZ n) q = sr.ssfp s q ∧ xstep q X s (SZ n)" if "MP" for n
  proof -
    note k = T1st[OF that]
    have fr: "lframe (ptr_span (PTR_COERCE(32 signed word → 32 word) sz)) T1 (SZ n)" unfolding SZ_def by (rule lframe_w32_upd)
    have d: "ptr_span (PTR_COERCE(32 signed word → 32 word) sz) ∩ sr.ssfp T1 q = {}" using k dso by simp
    note f = sr.simp_rep_frame[OF conjunct1[OF k] fr d]
    have "xstep q X s (SZ n)" by (rule xstep_lframe[OF conjunct2[OF conjunct2[OF k]] fr]) (use f X_def in auto)
    then show ?thesis using f k by simp
  qed
  have OUTst: "sr.simp_rep (heap_w8_update (λh. h(out := b)) (SZ m)) q ?ss1 ∧
      sr.ssfp (heap_w8_update (λh. h(out := b)) (SZ m)) q = sr.ssfp s q ∧
      xstep q X s (heap_w8_update (λh. h(out := b)) (SZ m))" if "MP" for m b
  proof -
    note k = SZst[OF that, of m]
    have fr: "lframe (ptr_span out) (SZ m) (heap_w8_update (λh. h(out := b)) (SZ m))" by (rule lframe_w8_upd)
    have d: "ptr_span out ∩ sr.ssfp (SZ m) q = {}" using k doo by simp
    note f = sr.simp_rep_frame[OF conjunct1[OF k] fr d]
    have "xstep q X s (heap_w8_update (λh. h(out := b)) (SZ m))"
      by (rule xstep_lframe[OF conjunct2[OF conjunct2[OF k]] fr]) (use f X_def in auto)
    then show ?thesis using f k by simp
  qed
  have failsz: "solver_fail' (bp q) ∙ u ⦃Q⦄" if "u = SZ n" "MP" "⋀t. FP t ⟹ Q (Result 0) t" for u n Q
  proof -
    note k = SZst[OF that(2), of n]
    show ?thesis
      unfolding that(1)
      apply (rule runs_to_weaken[OF solver_fail'_simp[OF conjunct1[OF k]]])
      subgoal premises p for rr t
      proof -
        have "FP t" unfolding FP_def
        proof (intro conjI exI)
          show "sr.simp_rep t q (sfail (ss⦇s_merges := s_merges ss + 1⦈))" using p by simp
          show "sr.SDead t q" using p by simp
          show "xstep q X s t"
            by (rule xstep_lframe[OF conjunct2[OF conjunct2[OF k]]])
               (use p bp_span_sub[of q] sr.span_ssfp[of q "SZ n"] in auto)
        qed
        then show ?thesis using p that(3) by auto
      qed
      done
  qed
  ― ‹reading a clause in a state ‹SZ m››
  have rd: "IS_VALID(32 word) (SZ m) (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ m) x)) +⇩p uint (j::64 word))) ∧
            sint (heap_w32 (SZ m) (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (literals_C (heap_MsClause_C (SZ m) x)) +⇩p uint j))) = c_lits cv ! unat j"
    if "MP" "clause_rep s x cv" "clause_fp s x ∩ ptr_span (PTR_COERCE(32 signed word → 32 word) sz) = {}" "unat j < length (c_lits cv)" for m x cv j
  proof -
    note c = clause_cell_read[OF that(2,4)]
    have ne: "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s x)) +⇩p uint j)
              ≠ PTR_COERCE(32 signed word → 32 word) sz" by (rule ptr_ne_span[OF conjunct2[OF conjunct2[OF c]]]) (use that(3) in blast)
    show ?thesis using c ne SZs[OF that(1)] by simp
  qed
  have rdsz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C (SZ m) x))) = length (c_lits cv) ∧
              IS_VALID(MsClause_C) (SZ m) x"
    if "MP" "clause_rep s x cv" for m x cv
    using clause_cells(1)[OF that(2)] clause_rep_valid[OF that(2)] SZs[OF that(1)] by simp
  have cdis: "clause_fp s ps ∩ ptr_span (PTR_COERCE(32 signed word → 32 word) sz) = {}" "clause_fp s qs ∩ ptr_span (PTR_COERCE(32 signed word → 32 word) sz) = {}" if "MP"
    using mclause_ssfp[OF r mp M1(1)[OF that]] mclause_ssfp[OF r mq M1(2)[OF that]] dso by blast+
  have lok: "∀x∈set (c_lits cp). 0 ≤ x ∧ x ≤ 2147483647" "∀x∈set (c_lits cq). 0 ≤ x ∧ x ≤ 2147483647" if "MP"
    using mp mq M1(1,2)[OF that] clause_cells(4)[OF cpr] clause_cells(4)[OF cqr]
    by (auto simp: mclause_def in_set_conv_nth)
  have selc: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ps)) <
                MsIntVec_C.size_C (literals_C (heap_MsClause_C s qs))) ⟷ length ?C < length ?D" if "MP"
    using clause_cells(1)[OF cpr[OF M1(1)[OF that]]] clause_cells(1)[OF cqr[OF M1(2)[OF that]]]
    by (simp add: word_less_nat_alt)
  have szinit: "UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s x))) - 1 =
                (word_of_int (int (length (c_lits cv)) - 1) :: 32 word)"
    if "clause_rep s x cv" for x cv
    by (rule ucast_size_m1) (rule clause_cells(1)[OF that])
  have ucg: "sint (UCAST(64 → 32 signed) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s x)))) =
              int (length (c_lits cv))"
    if "clause_rep s x cv" "length (c_lits cv) ≤ 2147483647" for x cv
    using uc64_sint[of "MsIntVec_C.size_C (literals_C (heap_MsClause_C s x))"] clause_cells(1)[OF that(1)] that(2)
    by simp
  have nokP: "(∃m. sr.simp_rep t q (sfail (ss⦇s_merges := m⦈))) ∧ sr.SDead t q ∧ xstep q X s t"
    if "sfailed q ss s t" for t
    using that by (auto simp: sfailed_def intro: xstep_simp exI[of _ "s_merges ss"])
  have w8: "IS_VALID(8 word) (SZ n) out" if "MP" for n using oo SZs[OF that] by simp
  have hsz: "heap_w32 (SZ n) (PTR_COERCE(32 signed word → 32 word) sz) = word_of_int n" if "MP" for n
    using SZs[OF that] by simp
  have inc: "heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) sz :=
      a (PTR_COERCE(32 signed word → 32 word) sz) + 1)) (SZ n) = SZ (n + 1)" for n
    unfolding SZ_def by (simp add: comp_def)
  have fl: "solver_fail' (bp q) ∙ (SZ n) ⦃λr t. r = Result 0 ∧ FP t⦄" if "MP" for n
    by (rule failsz[OF refl that]) simp
  have v0: "0 ≤ v" if "MP" using M1(4)[OF that] by (simp add: svar_ok_def)
  show ?thesis
  proof (cases MP)
    case False
    show ?thesis
      unfolding ms_simp_merge_size'_def
      supply g1[runs_to_vcg] g2[runs_to_vcg] simp_merge_premises'_vcg[OF r vb cpr cqr, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: flip: MP_def)
      using False nokP sr.simp_rep_valid[OF r] by (simp_all add: MP_def)
  next
    case True
    note T1T = T1s[OF True] and cp' = cpr[OF M1(1)[OF True]] and cq' = cqr[OF M1(2)[OF True]]
    have szp: "UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s ps))) - 1 =
               (word_of_int (int (length ?C) - 1) :: 32 word)" by (rule szinit[OF cp'])
    have szq: "UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s qs))) - 1 =
               (word_of_int (int (length ?D) - 1) :: 32 word)" by (rule szinit[OF cq'])
    have lens: "length ?C ≤ 2147483647" "length ?D ≤ 2147483647"
      using True by (simp_all add: MP_def mpre_def)
    have msC: "length ?C < length ?D ⟹ merge_size (nat v) ?C ?D =
        map_option (λr. int (length ?D) - 1 + int (length r)) (mfold (nat v) ?D [] ?C)"
      and msD: "¬ length ?C < length ?D ⟹ merge_size (nat v) ?C ?D =
        map_option (λr. int (length ?C) - 1 + int (length r)) (mfold (nat v) ?C [] ?D)"
      by (simp_all add: merge_size_def mlarge_def msmall_def)
    note LC = merge_size_loop[where SZ = SZ and FP = FP,
                      OF rd[OF True cp' cdis(1)[OF True]] rd[OF True cq' cdis(2)[OF True]]
                         conjunct1[OF rdsz[OF True cp']] conjunct1[OF rdsz[OF True cq']] w8[OF True] hsz[OF True]
                         inc fl[OF True] lok[OF True] v0[OF True] M1(6)[OF True] lens(2)]
    note LD = merge_size_loop[where SZ = SZ and FP = FP,
                      OF rd[OF True cq' cdis(2)[OF True]] rd[OF True cp' cdis(1)[OF True]]
                         conjunct1[OF rdsz[OF True cq']] conjunct1[OF rdsz[OF True cp']] w8[OF True] hsz[OF True]
                         inc fl[OF True] lok(2)[OF True] lok(1)[OF True] v0[OF True] M1(5)[OF True] lens(1)]
    show ?thesis
      unfolding ms_simp_merge_size'_def
      supply g1[runs_to_vcg] g2[runs_to_vcg] simp_merge_premises'_vcg[OF r vb cpr cqr, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: flip: T1_def MP_def)
      apply (simp_all only: True simp_thms T1T selc[OF True] szp szq)
      apply (simp_all only: flip: SZ_def)
      apply (all ‹(solves ‹rule so›)?›)
      apply (all ‹(match conclusion in "whileLoop _ _ _ ∙ _ ⦃_⦄" ⇒ ‹fail› ¦ _ ⇒
         ‹solves ‹use clause_rep_valid[OF cp'] clause_rep_valid[OF cq'] so sr.simp_rep_valid[OF r]
            ucg[OF cp' lens(1)] ucg[OF cq' lens(2)] lens in ‹simp add: INT_MAX_def›››)?›)
      apply (all ‹(rule runs_to_weaken[OF LC], assumption, assumption)?›)
      subgoal premises p for r t
        apply (intro conjI allI impI)
        subgoal for va
          apply (frule p(4)[THEN conjunct1, rule_format])
          apply (elim exE conjE)
          apply runs_to_vcg
          using oo w8[OF True] OUTst[OF True] msC[OF p(2)] M1(6)[OF True, folded length_greater_0_conv] by (simp_all add: SZs[OF True] sint_nat_m1)
        subgoal by simp
        subgoal for e va
          apply (frule p(4)[THEN conjunct2, rule_format])
          apply (elim disjE exE conjE)
          using OUTst[OF True] msC[OF p(2)] True by (simp_all add: FP_def MP_def add.commute)
        done
      apply (rule runs_to_weaken[OF LD], assumption, assumption)
      subgoal premises p for r t
        apply (intro conjI allI impI)
        subgoal for va
          apply (frule p(4)[THEN conjunct1, rule_format])
          apply (elim exE conjE)
          apply runs_to_vcg
          using oo w8[OF True] OUTst[OF True] msD[OF p(2)] M1(5)[OF True, folded length_greater_0_conv] by (simp_all add: SZs[OF True] sint_nat_m1)
        subgoal by simp
        subgoal for e va
          apply (frule p(4)[THEN conjunct2, rule_format])
          apply (elim disjE exE conjE)
          using OUTst[OF True] msD[OF p(2)] True by (simp_all add: FP_def MP_def add.commute)
        done
      done
  qed
qed

section ‹‹ms_simp_merge››

text ‹A change of the base's ‹add_tmp› vector (the result vector of
  ‹ms_simp_merge›), with newly acquired bytes ‹B›.›
lemma addtmp_step:
  assumes r: "sr.simp_rep u q ss"
    and fr: "lframe (int.fp u (ivp (bp q) IAddTmp) ∪ B) u t"
    and fresh: "fresh_in u (int.fp u (ivp (bp q) IAddTmp)) B"
    and new: "irep t (ivp (bp q) IAddTmp) xs"
    and nb: "int.blk t (ivp (bp q) IAddTmp) ⊆ int.blk u (ivp (bp q) IAddTmp) ∪ B"
    and ded: "sd_eq (bp q) u t" and sd: "ssded q u t"
  shows "sr.simp_rep t q (ss⦇sb := iupd IAddTmp (λ_. xs) (sb ss)⦈) ∧ sr.ssfp t q ⊆ sr.ssfp u q ∪ B"
proof -
  note rb = sr.simp_rep_base[OF r]
  have sf: "sfresh u (int.fp u (ivp (bp q) IAddTmp)) B" by (rule fresh_in_sfresh[OF fresh])
  have fps: "int.fp u (ivp (bp q) IAddTmp) ⊆ sfp u (bp q)" using cfp_sfp[of u "bp q" "CI IAddTmp"] by simp
  have k: "solver_rep t (bp q) (iupd IAddTmp (λ_. xs) (sb ss)) ∧ sfp t (bp q) ⊆ sfp u (bp q) ∪ B"
    by (rule solver_rep_upd_ivec[where X = "{}", OF rb fr _ sf _ new nb sd_eq_sded[OF ded]]) simp_all
  have st: "sstep u (bp q) {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use fps k in auto)
  have hk: "coll_hook (hooks (iupd IAddTmp (λ_. xs) (sb ss))) ≠ 0 ⟶
            coll_ctx (hooks (iupd IAddTmp (λ_. xs) (sb ss))) = ptr_val q"
    using sr.simp_rep_ctx[OF r] by simp
  note c = sr.simp_rep_core_step[OF r st conjunct1[OF k] _ sd hk]
  show ?thesis using c k by auto
qed

lemma xstep_fresh:
  assumes x: "xstep q X s u" and fr: "lframe (sr.ssfp u q ∪ B) u t" and fresh: "fresh_in u (sr.ssfp u q) B"
    and sub: "sr.ssfp t q ⊆ sr.ssfp u q ∪ B" and ty: "∀x∈X. fst (heap_typing u x)"
  shows "xstep q X s t"
proof -
  obtain B0 where b: "sfresh s (sr.ssfp s q) B0" "lframe (sr.ssfp s q ∪ B0 ∪ X) s u" "sr.ssfp u q ⊆ sr.ssfp s q ∪ B0"
    using x by (auto simp: xstep_def)
  let ?B = "B0 ∪ (B - sr.ssfp u q)"
  have "sfresh s (sr.ssfp s q) ?B"
    unfolding sfresh_def
  proof
    fix y assume y: "y ∈ ?B"
    show "y ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s y) ∨ y ∈ stack_free (heap_typing s)"
    proof (cases "y ∈ B0")
      case True then show ?thesis using b(1) by (auto simp: sfresh_def)
    next
      case nB: False
      then have yB: "y ∈ B" "y ∉ sr.ssfp u q" using y by auto
      have un: "¬ fst (heap_typing u y)" using fresh yB by (auto simp: fresh_in_def)
      show ?thesis
      proof (cases "y ∈ sr.ssfp s q")
        case False
        have "y ∉ X" using ty un by blast
        then have "heap_typing u y = heap_typing s y" using lframe_typing_out[OF b(2)] False nB by blast
        then show ?thesis using un by simp
      qed simp
    qed
  qed
  moreover have "lframe (sr.ssfp s q ∪ ?B ∪ X) s t"
    by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use b(3) in blast)
  moreover have "sr.ssfp t q ⊆ sr.ssfp s q ∪ ?B" using sub b(3) by blast
  ultimately show ?thesis unfolding xstep_def by blast
qed

text ‹The states of ‹ms_simp_merge› after the premises: the base's ‹add_tmp›
  holds ‹acc›, the two clauses are represented outside its footprint, and
  ‹*out› is outside the simplifier footprint.›
definition mst :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ MsClause_C ptr ⇒ MsClause_C ptr ⇒
    cval ⇒ cval ⇒ 8 word ptr ⇒ int list ⇒ lifted_globals ⇒ bool" where
  "mst q s ss ps qs cp cq out acc u ⟷
     sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈) ∧ xstep q (ptr_span out) s u ∧
     ps ≠ NULL ∧ qs ≠ NULL ∧ clause_rep u ps cp ∧ clause_rep u qs cq ∧
     int.fp u (ivp (bp q) IAddTmp) ∩ clause_fp u ps = {} ∧ int.fp u (ivp (bp q) IAddTmp) ∩ clause_fp u qs = {} ∧
     IS_VALID(8 word) u out ∧ ptr_span out ∩ sr.ssfp u q = {}"

lemma mst_step:
  assumes m: "mst q s ss ps qs cp cq out acc u"
    and fr: "lframe (int.fp u (ivp (bp q) IAddTmp) ∪ B) u t"
    and fresh: "fresh_in u (int.fp u (ivp (bp q) IAddTmp)) B"
    and new: "irep t (ivp (bp q) IAddTmp) xs"
    and nb: "int.blk t (ivp (bp q) IAddTmp) ⊆ int.blk u (ivp (bp q) IAddTmp) ∪ B"
    and ded: "sd_eq (bp q) u t" and sd: "ssded q u t"
  shows "mst q s ss ps qs cp cq out xs t"
proof -
  let ?v = "ivp (bp q) IAddTmp"
  let ?ss = "ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈"
  have r: "sr.simp_rep u q ?ss" and x: "xstep q (ptr_span out) s u" and nn: "ps ≠ NULL" "qs ≠ NULL"
    and cp: "clause_rep u ps cp" "int.fp u ?v ∩ clause_fp u ps = {}"
    and cq: "clause_rep u qs cq" "int.fp u ?v ∩ clause_fp u qs = {}" and ov: "IS_VALID(8 word) u out"
    and od: "ptr_span out ∩ sr.ssfp u q = {}"
    using m by (simp_all add: mst_def)
  note k = addtmp_step[OF r fr fresh new nb ded sd]
  have r': "sr.simp_rep t q (ss⦇sb := iupd IAddTmp (λ_. xs) (sb ss)⦈)" using k by (simp add: comp_def)
  have sf: "sfresh u (int.fp u ?v) B" by (rule fresh_in_sfresh[OF fresh])
  have fpv: "int.fp u ?v ⊆ sr.ssfp u q" using cfp_sfp[of u "bp q" "CI IAddTmp"] sr.sfp_ssfp[of u q] by simp
  have fpt: "int.fp t ?v ⊆ int.fp u ?v ∪ B" using nb by (auto simp: int.fp_def)
  have mc: "clause_rep t c cv ∧ int.fp t ?v ∩ clause_fp t c = {}"
    if "clause_rep u c cv" "int.fp u ?v ∩ clause_fp u c = {}" for c cv
    using clause_rep_frame_sfresh[OF that(1) fr sf that(2)] that(2) fpt by blast
  have oty: "∀y∈ptr_span out. fst (heap_typing u y)" using ptr_valid_typed[OF ov] by blast
  have dob: "ptr_span out ∩ (int.fp u ?v ∪ B) = {}"
    using oty od fpv fresh by (auto simp: fresh_in_def)
  have ov': "IS_VALID(8 word) t out" using lframe_valid[OF fr] dob ov by blast
  have od': "ptr_span out ∩ sr.ssfp t q = {}" using k od dob by blast
  have fr': "lframe (sr.ssfp u q ∪ B) u t" by (rule lframe_mono[OF fr]) (use fpv in blast)
  have fresh': "fresh_in u (sr.ssfp u q) B" using fresh fpv by (auto simp: fresh_in_def)
  have x': "xstep q (ptr_span out) s t" by (rule xstep_fresh[OF x fr' fresh' conjunct2[OF k] oty])
  show ?thesis using r' x' nn mc[OF cp] mc[OF cq] ov' od' by (simp add: mst_def)
qed

text ‹The state after the successful premises.›
lemma mst_init:
  assumes r: "sr.simp_rep s q ss" and lt: "s_merges ss < 2147483647"
    and mp: "mclause s q ps cp" and mq: "mclause s q qs cq" and nn: "ps ≠ NULL" "qs ≠ NULL"
    and oo: "IS_VALID(8 word) s out" and doo: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "mst q s (ss⦇s_merges := s_merges ss + 1⦈) ps qs cp cq out (iget IAddTmp (sb ss))
           (heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s)"
proof -
  let ?t = "heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  note ms = merges_state[OF r lt]
  have ae: "saddr_eq (merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  have b: "int.blk (dedicated_heap_MsSimpSolver_C_update f s) v = int.blk s v" for f v
    by (simp add: int.blk_def)
  have fe: "int.fp ?t v = int.fp s v" "clause_fp ?t c = clause_fp s c" for v c
    unfolding heap_MsSimpSolver_C_map_keep[OF ae] by (simp_all add: int.fp_def b clause_fp_def)
  have st: "simp_step q s ?t"
    by (rule simp_stepI[OF conjunct2[OF conjunct2[OF ms(1)]]]) (use sr.span_ssfp[of q s] ptr_span_self[of q] ms(1) in auto)
  have cl: "clause_rep ?t c cv ∧ int.fp ?t (ivp (bp q) IAddTmp) ∩ clause_fp ?t c = {}"
    if "mclause s q c cv" "c ≠ NULL" for c cv
  proof -
    have cr: "clause_rep s c cv" and sub: "clause_fp s c ⊆ cblk s (bp q) CAr" using that by (simp_all add: mclause_def)
    have dq: "{ptr_val q} ∩ clause_fp s c = {}" using mclause_q[OF r that] ptr_span_self[of q] by blast
    have "clause_rep ?t c cv" using clause_rep_frame[OF cr conjunct2[OF conjunct2[OF ms(1)]] dq] by blast
    moreover have "int.fp s (ivp (bp q) IAddTmp) ∩ clause_fp s c = {}"
      using OWN_cfp_disj[OF solver_rep_OWN[OF sr.simp_rep_base[OF r]], of "CI IAddTmp" CAr] sub
      by (auto simp: cblk_def)
    ultimately show ?thesis by (simp add: fe)
  qed
  have ov: "IS_VALID(8 word) ?t out" using oo ms(5) by simp
  show ?thesis using ms(1) xstep_simp[OF st] nn cl[OF mp nn(1)] cl[OF mq nn(2)] ov doo by (simp add: mst_def)
qed

text ‹‹result->size = 0› (C line 541).›
lemma mst_clear:
  assumes m: "mst q s ss ps qs cp cq out acc u"
  shows "mst q s ss ps qs cp cq out []
    (heap_MsIntVec_C_update (λh. h(ivp (bp q) IAddTmp := MsIntVec_C.size_C_update (λ_. 0) (h (ivp (bp q) IAddTmp)))) u)"
proof -
  let ?v = "ivp (bp q) IAddTmp"
  let ?t = "heap_MsIntVec_C_update (λh. h(?v := MsIntVec_C.size_C_update (λ_. 0) (h ?v))) u"
  have r: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)" using m by (simp add: mst_def)
  have rep: "int.rep u ?v (map word_of_int acc)"
    using solver_rep_ivec_rep[OF sr.simp_rep_base[OF r], of IAddTmp] by simp
  have nr: "int.rep ?t ?v (take 0 (map word_of_int acc)) ∧ int.blk ?t ?v = int.blk u ?v ∧ int.fp ?t ?v = int.fp u ?v"
    by (rule int.rep_truncate[OF rep]) simp_all
  have fr0: "lframe (ptr_span ?v) u ?t" by (rule lframe_heap_MsIntVec_C_upd0) simp
  have fr: "lframe (int.fp u ?v ∪ {}) u ?t" by (rule lframe_mono[OF fr0]) (auto simp: int.fp_def)
  show ?thesis
    by (rule mst_step[OF m fr]) (use nr in ‹simp_all add: fresh_in_def irep_def irange_def sd_eq_def ssded_def›)
qed

text ‹A push onto the result vector.›
lemma mst_push:
  assumes m: "mst q s ss ps qs cp cq out acc u" and x: "0 ≤ x" "x ≤ 2147483647"
  shows "ms_vec_push' (ivp (bp q) IAddTmp) x ∙ u ⦃λr t.
     (r = Result 1 ∧ mst q s ss ps qs cp cq out (acc @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  let ?v = "ivp (bp q) IAddTmp"
  have r: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)" using m by (simp add: mst_def)
  note rb = sr.simp_rep_base[OF r]
  have rep: "int.rep u ?v (map word_of_int acc)" and ir: "irange acc"
    using solver_rep_ivec_rep[OF rb, of IAddTmp] by simp_all
  have x': "- (2^31) ≤ x" "x < 2^31" using x by simp_all
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF
              ms_vec_push'_ssded[OF rep sr.simp_rep_valid[OF r] sr.simp_rep_base_ivec_dj[OF r]]
              ms_vec_push'_spec_sd[OF rep solver_rep_valid[OF rb] solver_rep_ivec_dj[OF rb]]]])
    subgoal for res t
      using mst_step[OF m, where B = "int.blk t ?v" and t = t and xs = "acc @ [x]"] irange_append1[OF ir x']
      by (auto simp: irep_def ucast_s32_wi)
    done
qed

lemma merge_scan_vcg1:
  fixes L :: "int list"
  assumes cL: "⋀(j::64 word). unat j < length L ⟹
      IS_VALID(32 word) u (lcell u ptL j) ∧ sint (heap_w32 u (lcell u ptL j)) = L ! unat j"
    and nL: "unat (lsize u ptL) = length L" and w8: "IS_VALID(8 word) u out"
    and okL: "∀x∈set L. 0 ≤ x ∧ x ≤ 2147483647"
    and l0: "0 ≤ literal" "literal ≤ 2147483647"
    and q0: "mscan literal L = Some False ⟹ Q (Result 0) u"
    and q1: "mscan literal L = Some True ⟹ Q (Result 1) u"
    and q2: "mscan literal L = None ⟹ Q (Exn 1) (heap_w8_update (λh. h(out := 0)) u)"
  shows "merge_scan p ptL out literal ∙ u ⦃Q⦄"
  by (rule merge_scan_vcg[where SZ = "λ_. u" and n = 0]) (use assms in simp_all)

text ‹The first loop of ‹ms_simp_merge› (C lines 542-556) over the small
  clause ‹S›, over abstract states ‹RS acc› where ‹acc› is the content of
  the result vector.›
lemma merge_loop1:
  fixes RS :: "int list ⇒ lifted_globals ⇒ bool" and FP :: "lifted_globals ⇒ bool" and S L :: "int list"
  assumes cS: "⋀acc u (j::64 word). RS acc u ⟹ unat j < length S ⟹
      IS_VALID(32 word) u (lcell u ptS j) ∧ sint (heap_w32 u (lcell u ptS j)) = S ! unat j"
    and cL: "⋀acc u (j::64 word). RS acc u ⟹ unat j < length L ⟹
      IS_VALID(32 word) u (lcell u ptL j) ∧ sint (heap_w32 u (lcell u ptL j)) = L ! unat j"
    and nS: "⋀acc u. RS acc u ⟹ unat (lsize u ptS) = length S"
    and nL: "⋀acc u. RS acc u ⟹ unat (lsize u ptL) = length L"
    and vS: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u ptS"
    and vL: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u ptL"
    and w8: "⋀acc u. RS acc u ⟹ IS_VALID(8 word) u out"
    and push: "⋀acc u x. RS acc u ⟹ 0 ≤ x ⟹ x ≤ 2147483647 ⟹
      ms_vec_push' res x ∙ u ⦃λr t. (r = Result 1 ∧ RS (acc @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
    and fl: "⋀acc u. RS acc u ⟹ solver_fail' p ∙ u ⦃λr t. r = Result 0 ∧ FP t⦄"
    and okS: "∀x∈set S. 0 ≤ x ∧ x ≤ 2147483647" and okL: "∀x∈set L. 0 ≤ x ∧ x ≤ 2147483647"
    and v0: "0 ≤ v" and i0: "RS [] u0"
  shows "whileLoop (λi s. i < lsize s ptS)
     (λi. do {
           liftE (do {
                    guard (λs. IS_VALID(MsClause_C) s ptS);
                    guard (λs. IS_VALID(32 word) s (lcell s ptS i))
                  });
           literal ← gets (λs. sint (heap_w32 s (lcell s ptS i)));
           condition (λs. literal < 0)
             (liftE (solver_fail' p) >>= throw)
             (do {
                liftE (do {
                         guard (λs. - INT_MAX - 1 ≤ literal sdiv 2);
                         guard (λ_. literal sdiv 2 ≤ INT_MAX)
                       });
                unless (literal sdiv 2 = v)
                 (do {
                    guard (λs. IS_VALID(MsClause_C) s ptL);
                    duplicate ← merge_scan p ptL out literal;
                    ret ← liftE (condition (λs. duplicate = 0)
                                   (do {
                                      ret'_Bool'1 ← ms_vec_push' res literal;
                                      return (if ret'_Bool'1 = 0 then 1 else (0::int))
                                    })
                                   (return 0));
                    unless (ret = 0) (liftE (solver_fail' p) >>= throw)
                  })
              });
           liftE (do {
                    guard (λs. IS_VALID(MsClause_C) s ptS);
                    return (i + 1)
                  })
         })
     (0::64 word) ∙ u0
    ⦃λr t. (∀i. r = Result i ⟶ (∃acc. mfold (nat v) L [] S = Some acc ∧ RS acc t)) ∧
           (∀e. r = Exn e ⟶ (e = 1 ∧ mfold (nat v) L [] S = None ∧
                 (∃acc u. RS acc u ∧ t = heap_w8_update (λh. h(out := 0)) u)) ∨ (e = 0 ∧ FP t))⦄"
proof -
  define OJ where "OJ i t ⟷ unat i ≤ length S ∧
      (∃acc. mfold (nat v) L [] S = mfold (nat v) L acc (drop (unat i) S) ∧ RS acc t)"
    for i :: "64 word" and t
  define OK where "OK e t ⟷ (e = Some (1::8 word) ∧ mfold (nat v) L [] S = None ∧
      (∃acc u. RS acc u ∧ t = heap_w8_update (λh. h(out := 0)) u)) ∨ (e = Some 0 ∧ FP t)" for e t
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(i, t). length S - unat i)" and
          I = "λr t. (∃i. r = Result i ∧ OJ i t) ∨ (∃e. r = Exception e ∧ e ≠ default ∧ OK e t)"])
    subgoal by simp
    subgoal unfolding OJ_def using i0 by (intro disjI1 exI conjI[OF refl]) (auto intro!: exI[of _ "[]"])
    subgoal for a t
      apply (clarsimp simp: OJ_def)
      subgoal for acc using nS[of acc t] by (auto simp: word_less_nat_alt intro!: exI[of _ acc])
      done
    subgoal for a t by (auto simp: OK_def)
    subgoal premises pr for i t
    proof -
      obtain acc where a: "unat i ≤ length S" "mfold (nat v) L [] S = mfold (nat v) L acc (drop (unat i) S)"
        and R: "RS acc t"
        using pr(2) by (auto simp: OJ_def)
      have c: "i < lsize t ptS" using pr(1) by simp
      have ui: "unat i < length S" using c nS[OF R] by (simp add: word_less_nat_alt)
      have rd: "IS_VALID(32 word) t (lcell t ptS i)" "sint (heap_w32 t (lcell t ptS i)) = S ! unat i"
        using cS[OF R ui] by simp_all
      have nn: "0 ≤ S ! unat i" "S ! unat i ≤ 2147483647" using okS nth_mem[OF ui] by blast+
      have su: "unat (i + 1) = Suc (unat i)" using c by (metis less_is_non_zero_p1 unatSuc add.commute)
      have dv: "S ! unat i div 2 ≤ 2147483647" using zdiv_le_dividend[of "S ! unat i" 2] nn by simp
      have dvv: "(S ! unat i div 2 = v) ⟷ lit_var (S ! unat i) = nat v" by (rule div2_eq_var[OF nn(1) v0])
      have nn0: "¬ S ! unat i < 0" using nn(1) by simp
      have dv0: "0 ≤ S ! unat i div 2" using nn(1) by simp
      have ms: "mfold (nat v) L [] S =
          (if lit_var (S ! unat i) = nat v then mfold (nat v) L acc (drop (Suc (unat i)) S) else
           (case mscan (S ! unat i) L of None ⇒ None
            | Some True ⇒ mfold (nat v) L acc (drop (Suc (unat i)) S)
            | Some False ⇒ mfold (nat v) L (acc @ [S ! unat i]) (drop (Suc (unat i)) S)))"
        unfolding a(2) by (subst Cons_nth_drop_Suc[OF ui, symmetric]) simp
      have pushv: "ms_vec_push' res x ∙ t ⦃Q⦄"
        if "0 ≤ x" "x ≤ 2147483647" "⋀t'. RS (acc @ [x]) t' ⟹ Q (Result 1) t'" "Q (Result 0) t" for x Q
        by (rule runs_to_weaken[OF push[OF R that(1,2)]]) (use that(3,4) in auto)
      have flv: "solver_fail' p ∙ t ⦃Q⦄" if "⋀t'. FP t' ⟹ Q (Result 0) t'" for Q
        by (rule runs_to_weaken[OF fl[OF R]]) (use that in auto)
      show ?thesis
        supply merge_scan_vcg1[where L = L and u = t, OF cL[OF R] nL[OF R] w8[OF R] okL, runs_to_vcg]
          pushv[runs_to_vcg] flv[runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: rd nn dv dv0 sdiv2_nonneg[OF nn(1)] dvv su nn0 INT_MAX_def vS[OF R] vL[OF R])
        apply (all ‹(solves ‹rule vS, assumption›)?›)
        apply (simp_all add: OJ_def OK_def ms su ui Suc_le_eq)
        apply (all ‹(solves ‹use ui in linarith›)?›)
        subgoal using dv0 by linarith
        using R by blast+
    qed
    done
qed

text ‹The second loop of ‹ms_simp_merge› (C lines 557-561) over the large
  clause ‹L›.›
lemma merge_loop2:
  fixes RS :: "int list ⇒ lifted_globals ⇒ bool" and FP :: "lifted_globals ⇒ bool" and L :: "int list"
  assumes cL: "⋀acc u (j::64 word). RS acc u ⟹ unat j < length L ⟹
      IS_VALID(32 word) u (lcell u ptL j) ∧ sint (heap_w32 u (lcell u ptL j)) = L ! unat j"
    and nL: "⋀acc u. RS acc u ⟹ unat (lsize u ptL) = length L"
    and vL: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u ptL"
    and push: "⋀acc u x. RS acc u ⟹ 0 ≤ x ⟹ x ≤ 2147483647 ⟹
      ms_vec_push' res x ∙ u ⦃λr t. (r = Result 1 ∧ RS (acc @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
    and fl: "⋀acc u. RS acc u ⟹ solver_fail' p ∙ u ⦃λr t. r = Result 0 ∧ FP t⦄"
    and okL: "∀x∈set L. 0 ≤ x ∧ x ≤ 2147483647"
    and v0: "0 ≤ v" and i0: "RS acc0 u0"
  shows "whileLoop (λi s. i < lsize s ptL)
     (λi. do {
           liftE (do {
                    guard (λs. IS_VALID(MsClause_C) s ptL);
                    guard (λs. IS_VALID(32 word) s (lcell s ptL i))
                  });
           literal ← gets (λs. sint (heap_w32 s (lcell s ptL i)));
           when (literal < 0) (liftE (solver_fail' p) >>= throw);
           liftE (do {
                    guard (λs. - INT_MAX - 1 ≤ literal sdiv 2);
                    guard (λ_. literal sdiv 2 ≤ INT_MAX)
                  });
           ret ← liftE (condition (λs. literal sdiv 2 ≠ v)
                          (do {
                             ret'_Bool'1 ← ms_vec_push' res literal;
                             return (if ret'_Bool'1 = 0 then 1 else (0::int))
                           })
                          (return 0));
           unless (ret = 0) (liftE (solver_fail' p) >>= throw);
           liftE (do {
                    guard (λs. IS_VALID(MsClause_C) s ptL);
                    return (i + 1)
                  })
         })
     (0::64 word) ∙ u0
    ⦃λr t. (∀i. r = Result i ⟶ RS (acc0 @ filter (λl. lit_var l ≠ nat v) L) t) ∧
           (∀e. r = Exn e ⟶ e = 0 ∧ FP t)⦄"
proof -
  define OJ where "OJ i t ⟷ unat i ≤ length L ∧ RS (acc0 @ filter (λl. lit_var l ≠ nat v) (take (unat i) L)) t"
    for i :: "64 word" and t
  define OK where "OK e t ⟷ e = Some (0::8 word) ∧ FP t" for e t
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(i, t). length L - unat i)" and
          I = "λr t. (∃i. r = Result i ∧ OJ i t) ∨ (∃e. r = Exception e ∧ e ≠ default ∧ OK e t)"])
    subgoal by simp
    subgoal unfolding OJ_def using i0 by simp
    subgoal for a t
      apply (clarsimp simp: OJ_def)
      subgoal premises pr using nL[OF pr(3)] pr by (simp add: word_less_nat_alt)
      done
    subgoal for a t by (auto simp: OK_def)
    subgoal premises pr for i t
    proof -
      let ?acc = "acc0 @ filter (λl. lit_var l ≠ nat v) (take (unat i) L)"
      have a: "unat i ≤ length L" and R: "RS ?acc t" using pr(2) by (auto simp: OJ_def)
      have c: "i < lsize t ptL" using pr(1) by simp
      have ui: "unat i < length L" using c nL[OF R] by (simp add: word_less_nat_alt)
      have rd: "IS_VALID(32 word) t (lcell t ptL i)" "sint (heap_w32 t (lcell t ptL i)) = L ! unat i"
        using cL[OF R ui] by simp_all
      have nn: "0 ≤ L ! unat i" "L ! unat i ≤ 2147483647" using okL nth_mem[OF ui] by blast+
      have su: "unat (i + 1) = Suc (unat i)" using c by (metis less_is_non_zero_p1 unatSuc add.commute)
      have dv: "L ! unat i div 2 ≤ 2147483647" using zdiv_le_dividend[of "L ! unat i" 2] nn by simp
      have dv0: "0 ≤ L ! unat i div 2" using nn(1) by simp
      have dvv: "(L ! unat i div 2 = v) ⟷ lit_var (L ! unat i) = nat v" by (rule div2_eq_var[OF nn(1) v0])
      have nn0: "¬ L ! unat i < 0" using nn(1) by simp
      have tk: "take (Suc (unat i)) L = take (unat i) L @ [L ! unat i]" by (rule take_Suc_conv_app_nth[OF ui])
      have pushv: "ms_vec_push' res x ∙ t ⦃Q⦄"
        if "0 ≤ x" "x ≤ 2147483647" "⋀t'. RS (?acc @ [x]) t' ⟹ Q (Result 1) t'" "Q (Result 0) t" for x Q
        by (rule runs_to_weaken[OF push[OF R that(1,2)]]) (use that(3,4) in auto)
      have flv: "solver_fail' p ∙ t ⦃Q⦄" if "⋀t'. FP t' ⟹ Q (Result 0) t'" for Q
        by (rule runs_to_weaken[OF fl[OF R]]) (use that in auto)
      show ?thesis
        supply pushv[runs_to_vcg] flv[runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: rd nn dv dv0 sdiv2_nonneg[OF nn(1)] dvv su nn0 INT_MAX_def vL[OF R])
        apply (all ‹(solves ‹rule vL, assumption›)?›)
        apply (simp_all add: OJ_def OK_def su ui Suc_le_eq tk)
        apply (all ‹(solves ‹use ui in linarith›)?›)
        apply (all ‹(solves ‹use dv0 in linarith›)?›)
        using R by simp
    qed
    done
qed

lemma clause_rd:
  "clause_rep u c cv ⟹ unat (j::64 word) < length (c_lits cv) ⟹
   IS_VALID(32 word) u (lcell u c j) ∧ sint (heap_w32 u (lcell u c j)) = c_lits cv ! unat j"
  using clause_cell_read[of u c cv j] by simp

lemma mst_facts:
  assumes "mst q s ss ps qs cp cq out acc u"
  shows "clause_rep u ps cp" "clause_rep u qs cq" "IS_VALID(8 word) u out"
    "unat (lsize u ps) = length (c_lits cp)" "unat (lsize u qs) = length (c_lits cq)"
    "IS_VALID(MsClause_C) u ps" "IS_VALID(MsClause_C) u qs"
  using assms clause_cells(1)[of u ps cp] clause_cells(1)[of u qs cq] clause_rep_valid[of u ps cp]
        clause_rep_valid[of u qs cq]
  by (simp_all add: mst_def)

lemma mst_fail:
  assumes m: "mst q s ss ps qs cp cq out acc u"
  shows "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧
     sr.simp_rep t q (sfail (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)) ∧ sr.SDead t q ∧ xstep q (ptr_span out) s t⦄"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)" and x: "xstep q (ptr_span out) s u"
    using m by (simp_all add: mst_def)
  show ?thesis
    apply (rule runs_to_weaken[OF solver_fail'_simp[OF r]])
    subgoal for rr t
      using xstep_lframe[OF x, of "ptr_span (bp q)" t] bp_span_sub[of q] sr.span_ssfp[of q u] by auto
    done
qed

lemma mst_out:
  assumes m: "mst q s ss ps qs cp cq out acc u"
  shows "sr.simp_rep (heap_w8_update (λh. h(out := b)) u) q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈) ∧
         xstep q (ptr_span out) s (heap_w8_update (λh. h(out := b)) u)"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)" and x: "xstep q (ptr_span out) s u"
    and d: "ptr_span out ∩ sr.ssfp u q = {}"
    using m by (simp_all add: mst_def)
  have fr: "lframe (ptr_span out) u (heap_w8_update (λh. h(out := b)) u)" by (rule lframe_w8_upd)
  note f = sr.simp_rep_frame[OF r fr d]
  have "xstep q (ptr_span out) s (heap_w8_update (λh. h(out := b)) u)"
    by (rule xstep_lframe[OF x fr]) (use f in auto)
  then show ?thesis using f by simp
qed

lemma ms_simp_merge'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and gl: "ms_arena_get_const' (sar (bp q)) l s = Some ps"
    and gr: "ms_arena_get_const' (sar (bp q)) l' s = Some qs"
    and mp: "mclause s q ps cp" and mq: "mclause s q qs cq"
    and oo: "IS_VALID(8 word) s out" and doo: "ptr_span out ∩ sr.ssfp s q = {}"
  defines "ss1 ≡ ss⦇s_merges := s_merges ss + 1⦈"
  shows "ms_simp_merge' q l l' v (ivp (bp q) IAddTmp) out ∙ s ⦃λres t.
     (res = Result 1 ∧ mpre ss v ps qs cp cq ∧ xstep q (ptr_span out) s t ∧
        (case merge (nat v) (c_lits cp) (c_lits cq) of
           None ⇒ heap_w8 t out = 0 ∧ (∃acc. sr.simp_rep t q (ss1⦇sb := iupd IAddTmp (λ_. acc) (sb ss1)⦈))
         | Some rs ⇒ heap_w8 t out = 1 ∧ sr.simp_rep t q (ss1⦇sb := iupd IAddTmp (λ_. rs) (sb ss1)⦈))) ∨
     (res = Result 0 ∧ (∃m acc. sr.simp_rep t q (sfail (ss⦇s_merges := m, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈))) ∧
        sr.SDead t q ∧ xstep q (ptr_span out) s t)⦄"
proof -
  let ?C = "c_lits cp" and ?D = "c_lits cq"
  define T1 where "T1 = heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  define FP where "FP t ⟷ (∃m acc. sr.simp_rep t q (sfail (ss⦇s_merges := m, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈))) ∧
      sr.SDead t q ∧ xstep q (ptr_span out) s t" for t
  define MP where "MP ⟷ mpre ss v ps qs cp cq"
  define RS where "RS = mst q s ss1 ps qs cp cq out"
  have g1: "gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) l) ∙ s ⦃Q⦄"
    if "Q (Result ps) s" for Q
    unfolding base_arena_ptr using gl that by (simp add: runs_to_gets_the_iff)
  have g2: "gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) l') ∙ s ⦃Q⦄"
    if "Q (Result qs) s" for Q
    unfolding base_arena_ptr using gr that by (simp add: runs_to_gets_the_iff)
  have cpr: "ps ≠ NULL ⟹ clause_rep s ps cp" and cqr: "qs ≠ NULL ⟹ clause_rep s qs cq"
    using mp mq by (simp_all add: mclause_def)
  have M1: "ps ≠ NULL" "qs ≠ NULL" "s_merges ss < 2147483647" "svar_ok ss v" "?C ≠ []" "?D ≠ []"
    if "MP" using that by (simp_all add: MP_def mpre_def)
  have nokP: "FP t" if "sfailed q ss s t" for t
    using that unfolding FP_def sfailed_def
    by (auto intro: xstep_simp intro!: exI[of _ "s_merges ss"] exI[of _ "iget IAddTmp (sb ss)"])
  show ?thesis
  proof (cases MP)
    case False
    show ?thesis
      unfolding ms_simp_merge'_def
      supply g1[runs_to_vcg] g2[runs_to_vcg] simp_merge_premises'_vcg[OF r vb cpr cqr, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: flip: MP_def)
      using False nokP sr.simp_rep_valid[OF r] by (simp_all add: MP_def FP_def)
  next
    case True
    note cp' = cpr[OF M1(1)[OF True]] and cq' = cqr[OF M1(2)[OF True]]
    note ms = merges_state[OF r M1(3)[OF True], folded T1_def]
    have T1T: "heap_w32 T1 = heap_w32 s" "heap_w8 T1 = heap_w8 s" "heap_MsClause_C T1 = heap_MsClause_C s"
      "heap_typing T1 = heap_typing s" using ms(2-5) by simp_all
    have selc: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ps)) <
                  MsIntVec_C.size_C (literals_C (heap_MsClause_C s qs))) ⟷ length ?C < length ?D"
      using clause_cells(1)[OF cp'] clause_cells(1)[OF cq'] by (simp add: word_less_nat_alt)
    note I1 = mst_init[OF r M1(3)[OF True] mp mq M1(1,2)[OF True] oo doo, folded T1_def ss1_def]
    note I2 = mst_clear[OF I1, folded RS_def]
    have lok: "∀x∈set ?C. 0 ≤ x ∧ x ≤ 2147483647" "∀x∈set ?D. 0 ≤ x ∧ x ≤ 2147483647"
      using mp mq M1(1,2)[OF True] clause_cells(4)[OF cp'] clause_cells(4)[OF cq']
      by (auto simp: mclause_def in_set_conv_nth)
    have v0: "0 ≤ v" using M1(4)[OF True] by (simp add: svar_ok_def)
    have rv: "IS_VALID(MsIntVec_C) T1 (ivp (bp q) IAddTmp)"
      by (rule int.rep_valid[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF conjunct1[OF ms(1)]], of IAddTmp, THEN conjunct1]])
    have mfC: "length ?C < length ?D ⟹ merge (nat v) ?C ?D =
        (case mfold (nat v) ?D [] ?C of None ⇒ None | Some r ⇒ Some (r @ filter (λl. lit_var l ≠ nat v) ?D))"
      and mfD: "¬ length ?C < length ?D ⟹ merge (nat v) ?C ?D =
        (case mfold (nat v) ?C [] ?D of None ⇒ None | Some r ⇒ Some (r @ filter (λl. lit_var l ≠ nat v) ?C))"
      unfolding merge_def mlarge_def msmall_def by simp_all
    have rdp: "⋀acc u j. RS acc u ⟹ unat j < length ?C ⟹
        IS_VALID(32 word) u (lcell u ps j) ∧ sint (heap_w32 u (lcell u ps j)) = ?C ! unat j"
      unfolding RS_def using clause_rd mst_facts(1) by blast
    have rdq: "⋀acc u j. RS acc u ⟹ unat j < length ?D ⟹
        IS_VALID(32 word) u (lcell u qs j) ∧ sint (heap_w32 u (lcell u qs j)) = ?D ! unat j"
      unfolding RS_def using clause_rd mst_facts(2) by blast
    have nsp: "⋀acc u. RS acc u ⟹ unat (lsize u ps) = length ?C" unfolding RS_def by (rule mst_facts(4))
    have nsq: "⋀acc u. RS acc u ⟹ unat (lsize u qs) = length ?D" unfolding RS_def by (rule mst_facts(5))
    have vp: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u ps" unfolding RS_def by (rule mst_facts(6))
    have vq: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u qs" unfolding RS_def by (rule mst_facts(7))
    have w8: "⋀acc u. RS acc u ⟹ IS_VALID(8 word) u out" unfolding RS_def by (rule mst_facts(3))
    have psh: "⋀acc u x. RS acc u ⟹ 0 ≤ x ⟹ x ≤ 2147483647 ⟹ ms_vec_push' (ivp (bp q) IAddTmp) x ∙ u
        ⦃λr t. (r = Result 1 ∧ RS (acc @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
      unfolding RS_def by (rule mst_push)
    have fl: "⋀acc u. RS acc u ⟹ solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ FP t⦄"
    proof -
      fix acc u assume "RS acc u"
      then show "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ FP t⦄"
        unfolding RS_def
        by (rule runs_to_weaken[OF mst_fail])
           (auto simp: FP_def ss1_def intro!: exI[of _ "s_merges ss + 1"] exI[of _ acc])
    qed
    have RSo: "sr.simp_rep (heap_w8_update (λh. h(out := b)) u) q (ss1⦇sb := iupd IAddTmp (λ_. acc) (sb ss1)⦈) ∧
        xstep q (ptr_span out) s (heap_w8_update (λh. h(out := b)) u)" if "RS acc u" for acc u b
      using that unfolding RS_def by (rule mst_out)
    note L1 = merge_loop1[where RS = RS and FP = FP]
    note L2 = merge_loop2[where RS = RS and FP = FP]
    show ?thesis
      unfolding ms_simp_merge'_def merge_scan_def[symmetric]
      supply g1[runs_to_vcg] g2[runs_to_vcg] simp_merge_premises'_vcg[OF r vb cpr cqr, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: flip: T1_def MP_def)
      apply (simp_all only: True simp_thms T1T selc)
      apply (all ‹(solves ‹use clause_rep_valid[OF cp'] clause_rep_valid[OF cq'] sr.simp_rep_valid[OF r] rv T1T(4) in simp›)?›)
      apply (rule runs_to_weaken[OF L1[where S = ?C and L = ?D]])
      apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
      subgoal using I2 by simp
      subgoal premises p for r t
        apply (intro conjI allI impI)
        subgoal for va
          apply (frule p(4)[THEN conjunct1, rule_format])
          apply (elim exE conjE)
          apply runs_to_vcg
          subgoal by (rule vq)
          apply (rule runs_to_weaken[OF L2[where L = ?D]])
          apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
          apply assumption
          subgoal premises p2 for acc r2 t2
          proof -
            have pst: "(∀i. r2 = Result i ⟶ RS (acc @ filter (λl. lit_var l ≠ nat v) ?D) t2) ∧
                (∀e. r2 = Exn e ⟶ e = 0 ∧ FP t2)" using p2 by blast
            have ms: "mfold (nat v) ?D [] ?C = Some acc" using p2 by blast
            show ?thesis
              apply (intro conjI allI impI)
              subgoal premises pv for va
              proof -
                have R2: "RS (acc @ filter (λl. lit_var l ≠ nat v) ?D) t2" using pst pv by blast
                show ?thesis
                  apply runs_to_vcg
                  using w8[OF R2] RSo[OF R2, of 1] mfC[OF p(2)] ms by auto
              qed
              subgoal by simp
              subgoal for e va using pst by (auto simp: FP_def)
              done
          qed
          done
        subgoal by simp
        subgoal for e va
          apply (frule p(4)[THEN conjunct2, rule_format])
          apply (elim disjE exE conjE)
          subgoal for acc u using RSo[of acc u 0] mfC[OF p(2)] by auto
          subgoal by (auto simp: FP_def)
          done
        done
      apply (rule runs_to_weaken[OF L1[where S = ?D and L = ?C]])
      apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
      subgoal using I2 by simp
      subgoal premises p for r t
        apply (intro conjI allI impI)
        subgoal for va
          apply (frule p(4)[THEN conjunct1, rule_format])
          apply (elim exE conjE)
          apply runs_to_vcg
          subgoal by (rule vp)
          apply (rule runs_to_weaken[OF L2[where L = ?C]])
          apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
          apply assumption
          subgoal premises p2 for acc r2 t2
          proof -
            have pst: "(∀i. r2 = Result i ⟶ RS (acc @ filter (λl. lit_var l ≠ nat v) ?C) t2) ∧
                (∀e. r2 = Exn e ⟶ e = 0 ∧ FP t2)" using p2 by blast
            have ms: "mfold (nat v) ?C [] ?D = Some acc" using p2 by blast
            show ?thesis
              apply (intro conjI allI impI)
              subgoal premises pv for va
              proof -
                have R2: "RS (acc @ filter (λl. lit_var l ≠ nat v) ?C) t2" using pst pv by blast
                show ?thesis
                  apply runs_to_vcg
                  using w8[OF R2] RSo[OF R2, of 1] mfD[OF p(2)] ms by auto
              qed
              subgoal by simp
              subgoal for e va using pst by (auto simp: FP_def)
              done
          qed
          done
        subgoal by simp
        subgoal for e va
          apply (frule p(4)[THEN conjunct2, rule_format])
          apply (elim disjE exE conjE)
          subgoal for acc u using RSo[of acc u 0] mfD[OF p(2)] by auto
          subgoal by (auto simp: FP_def)
          done
        done
      done
  qed
qed

end
