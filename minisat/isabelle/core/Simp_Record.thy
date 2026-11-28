(* C-level specifications of the model-extension record functions and the
   touched-variable gathering of the simplifier (c/minisat_simp.c;
   isabelle/SIMP_PLAN.md WP5): simp_record_literal, simp_record_clause,
   ms_simp_gather_touched. *)
theory Simp_Record
  imports SInput Simp_Merge
begin

section ‹Pushes onto ‹elimclauses››

text ‹A change of ‹elimclauses› keeps every clause whose footprint avoids
  the footprint of the vector.›
definition ecl_keeps :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "ecl_keeps q s t ⟷ (∀c cv. clause_rep s c cv ⟶ sr.scfp s q SEcl ∩ clause_fp s c = {} ⟶
     clause_rep t c cv ∧ clause_fp t c = clause_fp s c ∧ sr.scfp t q SEcl ∩ clause_fp s c = {})"

lemma simp_ecl_push:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s"
  shows "ms_cref_vec_push' (secl q) x ∙ s ⦃λres t. sskeep q inz t ∧
           ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ [x]⦈) ∧ simp_step q s t ∧ ecl_keeps q s t) ∨
            (res = Result 0 ∧ t = s))⦄"
proof -
  have ir: "cref.rep s (secl q) (s_ecl ss)" by (rule sr.simp_rep_ecl[OF r])
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_push'_sk[OF k] ms_cref_vec_push'_spec[OF ir]]])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "sskeep q inz t ∧
      ((res = Result 1 ∧ cref.rep t (secl q) (s_ecl ss @ [x]) ∧
        lframe (cref.fp s (secl q) ∪ cref.blk t (secl q)) s t ∧
        fresh_in s (cref.fp s (secl q)) (cref.blk t (secl q))) ∨
       (res = Result 0 ∧ t = s))"
    show "sskeep q inz t ∧ ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ [x]⦈) ∧ simp_step q s t ∧ ecl_keeps q s t) ∨
            (res = Result 0 ∧ t = s))"
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      let ?B = "cref.blk t (secl q)"
      let ?ss = "ss⦇s_ecl := s_ecl ss @ [x]⦈"
      have kt: "sskeep q inz t" and nr: "cref.rep t (secl q) (s_ecl ss @ [x])"
        and fr0: "lframe (cref.fp s (secl q) ∪ ?B) s t"
        and fi: "fresh_in s (cref.fp s (secl q)) ?B"
        using P True by auto
      have sd: "ssded q s t"
        using sskeep_ssded[OF kt] sskeep_ssded[OF k] sskeep_sdisj[OF k] by (simp add: ssded_def)
      have fr: "lframe (sr.scfp s q SEcl ∪ ?B ∪ {}) s t" using fr0 by simp
      have fs: "sfresh s (sr.scfp s q SEcl) ?B" using fresh_in_sfresh[OF fi] by simp
      have K: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ ?B"
      proof (rule sr.simp_rep_comp_step[where c=SEcl and X="{}", OF r fr fs])
        show "sr.screp t q SEcl ?ss" using nr by simp
        show "sr.scfp t q SEcl ⊆ sr.scfp s q SEcl ∪ ?B" by (auto simp: cref.fp_def)
        show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SEcl" for c' u
          using that by (cases c') simp_all
        show "simp_scalars y ?ss = simp_scalars y ss" for y by (simp add: simp_scalars_def)
      qed (use sd in simp_all)
      have st: "simp_step q s t" using comp_simp_step[OF r _ fs, of t] fr K by simp
      have CL: "ecl_keeps q s t"
        unfolding ecl_keeps_def
      proof (intro allI impI)
        fix c cv assume cr: "clause_rep s c cv" and d: "sr.scfp s q SEcl ∩ clause_fp s c = {}"
        have fr1: "lframe (sr.scfp s q SEcl ∪ ?B) s t" using fr0 by simp
        note X = clause_rep_frame_sfresh[OF cr fr1 fs d]
        have "sr.scfp t q SEcl ⊆ sr.scfp s q SEcl ∪ ?B" by (auto simp: cref.fp_def)
        then show "clause_rep t c cv ∧ clause_fp t c = clause_fp s c ∧ sr.scfp t q SEcl ∩ clause_fp s c = {}"
          using X d by blast
      qed
      show ?thesis using True K st kt CL by simp
    qed
  qed
qed

lemma simp_ecl_push_vcg:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s"
    and ok: "⋀t. sskeep q inz t ⟹ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ [x]⦈) ⟹ simp_step q s t ⟹ ecl_keeps q s t ⟹ Q (Result 1) t"
    and ko: "Q (Result 0) s"
  shows "ms_cref_vec_push' (secl q) x ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF simp_ecl_push[OF r k]]) (use ok ko in auto)

text ‹Writing a represented cell of ‹elimclauses›.›
lemma simp_ecl_set_cell:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "k < length (s_ecl ss)"
  defines "c ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (secl q)) +⇩p int k"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ sr.simp_rep t q (ss⦇s_ecl := (s_ecl ss)[k := y]⦈) ∧ simp_step q s t ∧ ecl_keeps q s t"
proof -
  have R: "cref.rep s (secl q) (s_ecl ss)" by (rule sr.simp_rep_ecl[OF r])
  let ?ss = "ss⦇s_ecl := (s_ecl ss)[k := y]⦈"
  have cap: "k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (secl q)))"
    using cref.rep_cap[OF R] k by simp
  have cv: "IS_VALID(32 word) s c" using cref.rep_cell_valid[OF R cap] by (simp add: c_def)
  have cs: "ptr_span c ⊆ cref.blk s (secl q)" using cref.rep_cell_span[OF cap] by (simp add: c_def)
  have nr: "cref.rep t (secl q) ((s_ecl ss)[k := y]) ∧ cref.blk t (secl q) = cref.blk s (secl q) ∧
            cref.fp t (secl q) = cref.fp s (secl q)"
    apply (rule cref.rep_set_cell[OF R k])
    using k cref.cell_cc_neq[OF R, of _ k] cref.rep_cap[OF R]
    by (auto simp: t_def c_def fun_upd_apply)
  have fr0: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have fr: "lframe (sr.scfp s q SEcl ∪ {} ∪ {}) s t"
    by (rule lframe_mono[OF fr0]) (use cs in ‹auto simp: cref.fp_def›)
  have fs: "sfresh s (sr.scfp s q SEcl) {}" by (simp add: sfresh_def)
  have K: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c=SEcl and X="{}", OF r fr fs])
    show "sr.screp t q SEcl ?ss" using nr by simp
    show "sr.scfp t q SEcl ⊆ sr.scfp s q SEcl ∪ {}" using nr by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SEcl" for c' u
      using that by (cases c') simp_all
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "simp_step q s t" using comp_simp_step[OF r _ fs, of t] fr K by simp
  have CL: "ecl_keeps q s t"
    unfolding ecl_keeps_def
  proof (intro allI impI)
    fix c' cv assume cr: "clause_rep s c' cv" and d: "sr.scfp s q SEcl ∩ clause_fp s c' = {}"
    have d': "ptr_span c ∩ clause_fp s c' = {}" using d cs by (auto simp: cref.fp_def)
    note X = clause_rep_frame[OF cr fr0 d']
    show "clause_rep t c' cv ∧ clause_fp t c' = clause_fp s c' ∧ sr.scfp t q SEcl ∩ clause_fp s c' = {}"
      using X d nr by simp
  qed
  show ?thesis using cv K st CL by simp
qed

section ‹Failure with the scalars kept›

lemma solver_fail'_sfk:
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q s0 u" and st: "simp_step q s u"
  shows "solver_fail' (bp q) ∙ u ⦃λres t. res = Result 0 ∧ sskeep q s0 t ∧ simp_step q s t ∧
           sr.simp_rep t q (sfail ss) ∧ sr.SDead t q⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF k] solver_fail'_sfailed[OF r]]])
     (auto simp: sfailed_def intro: simp_step_trans[OF st])

lemma solver_fail'_sfk_vcg:
  "sr.simp_rep u q ss ⟹ sskeep q s0 u ⟹ simp_step q s u ⟹
   (⋀t. sskeep q s0 t ⟹ simp_step q s t ⟹ sr.simp_rep t q (sfail ss) ⟹ sr.SDead t q ⟹ Q (Result 0) t) ⟹
   solver_fail' (bp q) ∙ u ⦃Q⦄"
  by (rule runs_to_weaken[OF solver_fail'_sfk]) auto

section ‹‹simp_record_literal››

lemma scast_woi: "SCAST(32 signed → 32) w = word_of_int (sint w)"
  by (rule scast_eq)

lemma simp_record_literal'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
  shows "simp_record_literal' q l ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ 0 ≤ lit_of l ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of l)⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
proof -
  have k0: "sskeep q s s" by (rule sskeep_refl[OF sd])
  have v: "IS_VALID(MsSimpSolver_C) s q" by (rule sdisj_valid[OF sd])
  have eu: "s_ecl ss @ [SCAST(32 signed → 32) (x_C l), 1] = s_ecl ss @ rec_unit (lit_of l)"
    unfolding rec_unit_def scast_woi by simp
  have F0: "solver_fail' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ 0 ≤ lit_of l ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of l)⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
    apply (rule solver_fail'_sfk_vcg[OF r k0 simp_step_refl])
    subgoal for t by (intro conjI disjI2 exI[of _ "s_ecl ss"]) simp_all
    done
  show ?thesis
    unfolding simp_record_literal'_def
    apply runs_to_vcg
       apply (simp add: v)
      apply (rule F0)
     apply (simp add: v)
    apply (rule simp_ecl_push_vcg[OF r k0])
     apply simp
     apply runs_to_vcg
     subgoal for t1
       apply (rule simp_ecl_push_vcg, assumption, assumption)
        apply simp
        apply runs_to_vcg
        subgoal for t2
          apply (rule conjI, erule (1) simp_step_trans)
          apply (thin_tac "ecl_keeps _ _ _")+
          apply (simp only: eu[symmetric])
          done
       apply simp
       apply runs_to_vcg
       apply (rule solver_fail'_sfk_vcg, assumption, assumption, assumption)
       subgoal for t2 by (intro conjI disjI2 exI[of _ "s_ecl ss @ [SCAST(32 signed → 32) (x_C l)]"]) simp_all
       done
    apply simp
    apply runs_to_vcg
    apply (rule solver_fail'_sfk_vcg[OF r k0 simp_step_refl])
    subgoal by (intro conjI disjI2 exI[of _ "s_ecl ss"]) simp_all
    done
qed


section ‹‹simp_record_clause››

subsection ‹Pure facts›

text ‹The pivot register of the copy loop after ‹n› literals.›
definition pvf :: "int list ⇒ int ⇒ 64 word ⇒ nat ⇒ 64 word" where
  "pvf C var first n = (let ks = filter (λk. C ! k div 2 = var) [0..<n] in
                          if ks = [] then 0xFFFFFFFFFFFFFFFF else first + of_nat (last ks))"

lemma pvf_0[simp]: "pvf C var first 0 = 0xFFFFFFFFFFFFFFFF"
  by (simp add: pvf_def)

lemma pvf_Suc: "pvf C var first (Suc n) = (if C ! n div 2 = var then first + of_nat n else pvf C var first n)"
  by (simp add: pvf_def Let_def)

lemma piv_idx_if: "piv_idx v C = (let F = filter (λi. lit_var (C ! i) = v) [0..<length C] in if F = [] then 0 else last F)"
  by (simp add: piv_idx_def Let_def split: list.split)

lemma set_rec_lits: "C ≠ [] ⟹ set (rec_lits v C) = set C"
proof -
  assume ne: "C ≠ []"
  have i: "piv_idx v C < length C" by (rule piv_idx_lt[OF ne])
  have "mset (rec_lits v C) = mset C"
    unfolding rec_lits_def Let_def using mset_swap[of 0 C "piv_idx v C"] i ne by simp
  then show ?thesis by (metis set_mset_mset)
qed

lemma length_rec_lits: "length (rec_lits v C) = length C"
  by (simp add: rec_lits_def Let_def)

lemma rec_lits_ne: "C ≠ [] ⟹ rec_lits v C ≠ []"
  by (metis length_rec_lits length_0_conv)

lemma ewf_rec_unit: "ewf n E ⟹ wlit l ⟹ lit_var l < n ⟹ ewf n (E @ rec_unit l)"
  by (rule ewf_append) (auto simp: ewf_def ewf_recs_def rwf_def rec_unit_enc intro!: exI[of _ "[[l]]"])

lemma ewf_rec_clause:
  assumes "ewf n E" "C ≠ []" "length C < 2 ^ 32" "∀l∈set C. wlit l ∧ lit_var l < n"
  shows "ewf n (E @ rec_clause v C)"
proof (rule ewf_append[OF assms(1)])
  have "rwf n (rec_lits v C)"
    using assms(2-4) rec_lits_ne[OF assms(2), of v] by (simp add: rwf_def set_rec_lits length_rec_lits)
  then show "ewf n (rec_clause v C)"
    unfolding ewf_def ewf_recs_def rec_clause_enc by (intro exI[of _ "[rec_lits v C]"]) simp
qed

text ‹The swap of ‹simp_record_clause› on the whole vector.›
lemma swap_append:
  assumes i: "i < length W"
  shows "((A @ W)[length A + i := (A @ W) ! length A])[length A := (A @ W) ! (length A + i)] =
         A @ W[i := W ! 0, 0 := W ! i]"
  using i by (simp add: list_update_append nth_append)

lemma pvf_piv:
  assumes ex: "∃k<length C. C ! k div 2 = var" and nn: "∀l∈set C. 0 ≤ l"
  shows "0 ≤ var" "pvf C var first (length C) = first + of_nat (piv_idx (nat var) C)"
proof -
  obtain k where k: "k < length C" "C ! k div 2 = var" using ex by blast
  show v0: "0 ≤ var" using k nn nth_mem[OF k(1)] by force
  have eq: "filter (λk. C ! k div 2 = var) [0..<length C] = filter (λi. lit_var (C ! i) = nat var) [0..<length C]"
    by (rule filter_cong[OF refl]) (use nn v0 div2_eq_var in auto)
  have ne: "filter (λk. C ! k div 2 = var) [0..<length C] ≠ []" using k by (auto simp: filter_empty_conv)
  show "pvf C var first (length C) = first + of_nat (piv_idx (nat var) C)"
    using ne unfolding pvf_def piv_idx_if eq by (simp add: Let_def)
qed

lemma pvf_none: "¬ (∃k<n. C ! k div 2 = var) ⟹ pvf C var first n = 0xFFFFFFFFFFFFFFFF"
  by (simp add: pvf_def filter_empty_conv)

lemma pvf_lt:
  assumes "∃k<n. C ! k div 2 = var"
  shows "∃k<n. pvf C var first n = first + of_nat k"
proof -
  have ne: "filter (λk. C ! k div 2 = var) [0..<n] ≠ []" using assms by (auto simp: filter_empty_conv)
  have "last (filter (λk. C ! k div 2 = var) [0..<n]) < n"
    using last_in_set[OF ne] by auto
  then show ?thesis using ne unfolding pvf_def Let_def by auto
qed


subsection ‹The copy loop›

text ‹The copy loop of ‹simp_record_clause› (C lines 612-618), as
  AutoCorres2 produces it.›
definition rc_loop :: "MsSimpSolver_C ptr ⇒ int ⇒ 64 word ⇒ MsClause_C ptr ⇒
    (8 word, 64 word × 64 word, lifted_globals) exn_monad" where
  "rc_loop q var first clause =
     whileLoop (λ(i, pivot) s. i < lsize s clause)
       (λ(i, pivot).
           do {
             liftE
              (do {
                 guard (λs. IS_VALID(MsClause_C) s clause);
                 guard (λs. IS_VALID(32 word) s
                        (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint i)))
               });
             literal ←
               gets (λs. sint (heap_w32 s
                        (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint i))));
             when (literal < 0)
              (liftE (solver_fail' (bp q)) >>= throw);
             ret'_Bool'1 ←
               liftE (ms_cref_vec_push' (secl q) (word_of_int literal));
             when (ret'_Bool'1 = 0)
              (liftE (solver_fail' (bp q)) >>= throw);
             liftE
              (do {
                 guard (λs. - INT_MAX - 1 ≤ literal sdiv 2);
                 guard (λ_. literal sdiv 2 ≤ INT_MAX);
                 pivot ← return (if literal sdiv 2 = var then first + i else pivot);
                 (i, pivot) ← return (i + 1, pivot);
                 guard (λs. IS_VALID(MsClause_C) s clause);
                 return (i, pivot)
               })
           })
      (0, 0xFFFFFFFFFFFFFFFF)"

text ‹The part of ‹simp_record_clause› after the copy loop (C lines 619-624).›
definition rc_tail :: "MsSimpSolver_C ptr ⇒ MsClause_C ptr ⇒ 64 word ⇒ 64 word ⇒
    (8 word, 8 word, lifted_globals) exn_monad" where
  "rc_tail q clause first pivot = do {
              when (pivot = 0xFFFFFFFFFFFFFFFF) (liftE (solver_fail' (bp q)) >>= throw);
              guard (λs. IS_VALID(MsSimpSolver_C) s q);
              words ← gets (λs. MsCRefVec_C.data_C (elimclauses_C (heap_MsSimpSolver_C s q)));
              liftE (do {
                  guard (λs. IS_VALID(32 word) s (words +⇩p uint pivot));
                  guard (λs. IS_VALID(32 word) s (words +⇩p uint first))
                });
              temp ← gets (λs. heap_w32 s (words +⇩p uint pivot));
              modify (heap_w32_update (λa. a(words +⇩p uint pivot := a (words +⇩p uint first))));
              guard (λs. IS_VALID(32 word) s (words +⇩p uint first));
              modify (heap_w32_update (λh. h(words +⇩p uint first := temp)));
              guard (λs. IS_VALID(MsClause_C) s clause);
              length ← gets (λs. UCAST(64 → 32) (lsize s clause));
              ret'_Bool'1 ← liftE (ms_cref_vec_push' (secl q) length);
              when (ret'_Bool'1 = 0) (liftE (solver_fail' (bp q)) >>= throw);
              throw 1
            }"

lemma simp_record_clause'_unf:
  "simp_record_clause' q var x = do {
     guard (λs. IS_VALID(MsSimpSolver_C) s q);
     clause ← gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) x);
     guard (λs. clause ≠ NULL ⟶ IS_VALID(MsClause_C) s clause);
     condition (λs. clause = NULL ∨ 0xFFFFFFFF < lsize s clause)
       (solver_fail' (bp q))
       (do {
          first ← gets (λs. MsCRefVec_C.size_C (elimclauses_C (heap_MsSimpSolver_C s q)));
          finally
           (do {
              (i, pivot) ← rc_loop q var first clause;
              rc_tail q clause first pivot
            })
        })
   }"
  unfolding simp_record_clause'_def rc_loop_def rc_tail_def by (rule refl)


lemma rc_loop_spec:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and cr: "clause_rep s c cv"
    and dj: "sr.scfp s q SEcl ∩ clause_fp s c = {}"
  shows "rc_loop q var first c ∙ s ⦃λres t. sskeep q inz t ∧ simp_step q s t ∧
     ((∃i. res = Result (i, pvf (c_lits cv) var first (length (c_lits cv))) ∧ (∀l∈set (c_lits cv). 0 ≤ l) ∧
          sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ map word_of_int (c_lits cv)⦈) ∧
          clause_rep t c cv ∧ clause_fp t c = clause_fp s c ∧ sr.scfp t q SEcl ∩ clause_fp s c = {}) ∨
      (res = Exn 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
proof -
  let ?C = "c_lits cv"
  define J where "J a u ⟷ (case a of (i, pv) ⇒ unat i ≤ length ?C ∧ pv = pvf ?C var first (unat i) ∧
      sskeep q inz u ∧ simp_step q s u ∧
      sr.simp_rep u q (ss⦇s_ecl := s_ecl ss @ map word_of_int (take (unat i) ?C)⦈) ∧
      clause_rep u c cv ∧ clause_fp u c = clause_fp s c ∧ sr.scfp u q SEcl ∩ clause_fp s c = {} ∧
      (∀l∈set (take (unat i) ?C). 0 ≤ l))" for a :: "64 word × 64 word" and u
  define I where "I r u ⟷ (∃a. r = Result a ∧ J a u) ∨
      (r = Exn 0 ∧ sskeep q inz u ∧ simp_step q s u ∧ (∃E. sr.simp_rep u q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead u q)"
    for r :: "(8 word option, 64 word × 64 word) exception_or_result" and u
  have lsz: "unat (lsize u c) = length ?C" if "clause_rep u c cv" for u
    using clause_cells(1)[OF that] by simp
  show ?thesis
    unfolding rc_loop_def
    apply (rule runs_to_whileLoop[where I = I and R = "measure (λ((i, _), _). length ?C - unat i)"])
        apply simp
       apply (insert dj, simp add: I_def J_def r k cr)
    subgoal premises P for a u
    proof (cases a)
      case (Pair i pv)
      have j: "J (i, pv) u" using P(2) Pair by (simp add: I_def)
      then have cu: "clause_rep u c cv" by (simp add: J_def)
      have ie: "unat i = length ?C" using P(1) j lsz[OF cu] Pair by (simp add: J_def word_less_nat_alt)
      show ?thesis using j ie Pair by (simp add: J_def)
    qed
    subgoal premises P for e u using P(1,2) by (auto simp: I_def Result_eq_Exception)
    subgoal premises P for a u
    proof (cases a)
      case (Pair i pv)
      have j: "J (i, pv) u" using P(2) Pair by (simp add: I_def)
      then have cu: "clause_rep u c cv" by (simp add: J_def)
      have lt: "i < lsize u c" using P(1) Pair by simp
      have il: "unat i < length ?C" using lt lsz[OF cu] by (simp add: word_less_nat_alt)
      note rd = clause_cell_read[OF cu il]
      define L where "L = ?C ! unat i"
      let ?ssu = "ss⦇s_ecl := s_ecl ss @ map word_of_int (take (unat i) ?C)⦈"
      have ru: "sr.simp_rep u q ?ssu" and ku: "sskeep q inz u" and su: "simp_step q s u"
        and du: "sr.scfp u q SEcl ∩ clause_fp s c = {}" and fu: "clause_fp u c = clause_fp s c"
        and nnu: "∀l∈set (take (unat i) ?C). 0 ≤ l" and pvu: "pv = pvf ?C var first (unat i)"
        using j by (simp_all add: J_def)
      have rdL: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint i))) = L"
        using rd by (simp add: L_def)
      have Lr: "L ≤ 2147483647" using rd sint_lt[of "heap_w32 u (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint i))"] by (simp add: L_def)
      have suc: "unat (i + 1) = Suc (unat i)" using lt by (metis less_is_non_zero_p1 unatSuc add.commute)
      have oi: "(of_nat (unat i) :: 64 word) = i" by simp
      have F: "solver_fail' (bp q) ∙ u ⦃λres t. res = Result 0 ∧ sskeep q inz t ∧ simp_step q s t ∧
           sr.simp_rep t q (sfail ?ssu) ∧ sr.SDead t q⦄"
        by (rule solver_fail'_sfk[OF ru ku su])
      have FI: "I (Exn 0) t" if "sskeep q inz t" "simp_step q s t" "sr.simp_rep t q (sfail ?ssu)" "sr.SDead t q" for t
        using that by (auto simp: I_def)
      note Pu = simp_ecl_push[OF ru ku, of "word_of_int L"]
      have step: "J (i + 1, if L div 2 = var then first + i else pv) t"
        if "L ≥ 0" "sskeep q inz t" "sr.simp_rep t q (?ssu⦇s_ecl := s_ecl ?ssu @ [word_of_int L]⦈)"
           "simp_step q u t" "ecl_keeps q u t" for t
      proof -
        have ek: "clause_rep t c cv ∧ clause_fp t c = clause_fp u c ∧ sr.scfp t q SEcl ∩ clause_fp u c = {}"
        proof -
          have du': "sr.scfp u q SEcl ∩ clause_fp u c = {}" using du fu by simp
          show ?thesis using that(5)[unfolded ecl_keeps_def, rule_format, OF cu du'] .
        qed
        have tk: "take (Suc (unat i)) ?C = take (unat i) ?C @ [L]"
          using il by (simp add: L_def take_Suc_conv_app_nth)
        show ?thesis
          unfolding J_def using that ek tk suc il nnu fu
          by (simp add: pvu pvf_Suc L_def oi simp_step_trans[OF su])
      qed
      have ok1: "I (Result (i + 1, if L div 2 = var then first + i else pv)) t ∧ IS_VALID(MsClause_C) t c ∧
          length ?C - unat (i + 1) < length ?C - unat i"
        if "0 ≤ L" "sskeep q inz t" "sr.simp_rep t q (?ssu⦇s_ecl := s_ecl ?ssu @ [word_of_int L]⦈)"
           "simp_step q u t" "ecl_keeps q u t" for t
      proof -
        have jt: "J (i + 1, if L div 2 = var then first + i else pv) t" by (rule step[OF that])
        then have "clause_rep t c cv" by (simp add: J_def)
        then show ?thesis using jt suc il by (simp add: I_def clause_rep_valid)
      qed
      have L2: "0 ≤ L ⟹ L sdiv 2 = L div 2" by (rule sdiv2_nonneg)
      have L3: "0 ≤ L ⟹ - INT_MAX - 1 ≤ L div 2 ∧ L div 2 ≤ INT_MAX"
        using Lr zdiv_le_dividend[of L 2] by (simp add: INT_MAX_def)
      show ?thesis
        unfolding Pair
        apply simp
        apply runs_to_vcg
             apply (rule clause_rep_valid[OF cu])
            apply (simp add: rd)
           apply (simp_all only: rdL)
           apply (all ‹(rule runs_to_weaken[OF F], clarsimp, (auto simp: I_def; fail))?›)
         apply (all ‹rule runs_to_weaken[OF Pu], clarsimp›)
         apply (all ‹erule disjE›)
           apply (all ‹elim conjE, simp only: simp_thms if_True if_False›)
           apply (all ‹runs_to_vcg›)
           apply (all ‹(rule runs_to_weaken[OF F], clarsimp, (auto simp: I_def; fail))?›)
           apply (all ‹(simp add: L2 L3 not_less; fail)?›)
           apply (all ‹(simp add: L2 not_less ok1; fail)?›)
         subgoal for t using ok1[of t] by (simp add: L2 not_less)
        subgoal for t using ok1[of t] by (simp add: L2 not_less)
        done
    qed
    done
qed


lemma w32_upd_eq: "f (heap_w32 s) = g (heap_w32 s) ⟹ heap_w32_update f s = heap_w32_update g s"
  by (cases s) simp

lemma crefvec_w32_upd: "heap_MsCRefVec_C (heap_w32_update f u) = heap_MsCRefVec_C u"
  by simp

lemma sskeep_w32[simp]: "sskeep q s0 (heap_w32_update f t) = sskeep q s0 t"
  by (simp add: sskeep_def ssded_def sdisj_def)

lemma rc_tail_spec:
  fixes C :: "int list"
  assumes rt: "sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ map word_of_int C⦈)" and kt: "sskeep q s0 t"
    and st: "simp_step q s t" and ct: "clause_rep t c cv" and cc: "c_lits cv = C"
    and dj: "sr.scfp t q SEcl ∩ clause_fp t c = {}"
    and fs: "unat first = length (s_ecl ss)" and lc: "length C ≤ 0xFFFFFFFF" and nn: "∀l∈set C. 0 ≤ l"
  shows "rc_tail q c first (pvf C var first (length C)) ∙ t ⦃λr u. sskeep q s0 u ∧ simp_step q s u ∧
     ((r = Exn 1 ∧ (∃k<length C. C ! k div 2 = var) ∧ 0 ≤ var ∧
        sr.simp_rep u q (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) C⦈)) ∨
      (r = Exn 0 ∧ (∃E. sr.simp_rep u q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead u q))⦄"
proof (cases "∃k<length C. C ! k div 2 = var")
  case False
  have pn: "pvf C var first (length C) = 0xFFFFFFFFFFFFFFFF" by (rule pvf_none[OF False])
  show ?thesis
    unfolding rc_tail_def pn
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF solver_fail'_sfk[OF rt kt st]])
    apply clarsimp
    apply blast
    done
next
  case True
  let ?p = "piv_idx (nat var) C" and ?n0 = "length (s_ecl ss)" and ?W = "map word_of_int C"
  let ?E = "s_ecl ss @ ?W"
  have v0: "0 ≤ var" and pe: "pvf C var first (length C) = first + of_nat ?p" using pvf_piv[OF True nn] by simp_all
  have ne: "C ≠ []" using True by auto
  have pl: "?p < length C" by (rule piv_idx_lt[OF ne])
  have R: "cref.rep t (secl q) ?E" using sr.simp_rep_ecl[OF rt] by simp
  have bd: "length ?E * 4 ≤ 2 ^ 64"
    using cref.rep_cap[OF R] cref.rep_bound[OF R] by (simp add: addr_card)
  have up: "unat (first + of_nat ?p) = ?n0 + ?p"
  proof -
    have u1: "unat (of_nat ?p :: 64 word) = ?p" using pl bd by (simp add: unat_of_nat)
    have "unat first + unat (of_nat ?p :: 64 word) < 2 ^ 64" using u1 fs pl bd by simp
    then show ?thesis using unat_add_lem[THEN iffD1] u1 fs by (metis len64)
  qed
  have pmax: "first + of_nat ?p ≠ 0xFFFFFFFFFFFFFFFF"
  proof
    assume "first + of_nat ?p = 0xFFFFFFFFFFFFFFFF"
    then have "unat (first + of_nat ?p) = 18446744073709551615" by simp
    then show False using up pl bd by simp
  qed
  have ufp: "uint (first + of_nat ?p) = int (?n0 + ?p)"
  proof -
    have "uint (first + of_nat ?p) = int (unat (first + of_nat ?p))" by (rule uint_nat)
    then show ?thesis using up by simp
  qed
  have uf0: "uint first = int ?n0"
  proof -
    have "uint first = int (unat first)" by (rule uint_nat)
    then show ?thesis using fs by simp
  qed
  let ?d = "MsCRefVec_C.data_C (heap_MsCRefVec_C t (secl q))"
  have lE: "length ?E = ?n0 + length C" by simp
  have i1: "?n0 + ?p < length (s_ecl (ss⦇s_ecl := ?E⦈))" using pl by simp
  note S1 = simp_ecl_set_cell[OF rt i1, where y = "?E ! ?n0"]
  define T1 where "T1 = heap_w32_update (λh. h(?d +⇩p int (?n0 + ?p) := ?E ! ?n0)) t"
  have r1: "sr.simp_rep T1 q (ss⦇s_ecl := ?E[?n0 + ?p := ?E ! ?n0]⦈)" and st1: "simp_step q t T1"
    and ek1: "ecl_keeps q t T1" and cv1: "IS_VALID(32 word) t (?d +⇩p int (?n0 + ?p))"
    using S1 by (simp_all add: T1_def)
  have d1: "MsCRefVec_C.data_C (heap_MsCRefVec_C T1 (secl q)) = ?d" by (simp add: T1_def)
  have i0: "?n0 < length (s_ecl (ss⦇s_ecl := ?E[?n0 + ?p := ?E ! ?n0]⦈))" using ne by simp
  note S2 = simp_ecl_set_cell[OF r1 i0, where y = "?E ! (?n0 + ?p)", unfolded d1]
  define T2 where "T2 = heap_w32_update (λh. h(?d +⇩p int ?n0 := ?E ! (?n0 + ?p))) T1"
  have r2: "sr.simp_rep T2 q (ss⦇s_ecl := (?E[?n0 + ?p := ?E ! ?n0])[?n0 := ?E ! (?n0 + ?p)]⦈)"
    and st2: "simp_step q T1 T2" and ek2: "ecl_keeps q T1 T2" and cv0: "IS_VALID(32 word) T1 (?d +⇩p int ?n0)"
    using S2 by (simp_all add: T2_def)
  have lt0: "?n0 < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (secl q)))"
    using cref.rep_cap[OF R] ne by (cases C) auto
  have cvt0: "IS_VALID(32 word) t (?d +⇩p int ?n0)"
    using cref.rep_cell_valid[OF R lt0] by simp
  have cvals: "heap_w32 t (?d +⇩p int (?n0 + ?p)) = ?E ! (?n0 + ?p)" "heap_w32 t (?d +⇩p int ?n0) = ?E ! ?n0"
    using cref.rep_cell_val[OF R, of "?n0 + ?p"] cref.rep_cell_val[OF R, of ?n0] pl ne by simp_all
  have eqT2: "heap_w32_update ((λh. h(?d +⇩p int ?n0 := heap_w32 t (?d +⇩p int (?n0 + ?p)))) ∘
                (λa. a(?d +⇩p int (?n0 + ?p) := a (?d +⇩p int ?n0)))) t = T2"
  proof -
    have c2: "T2 = heap_w32_update (λh. (h(?d +⇩p int (?n0 + ?p) := ?E ! ?n0))(?d +⇩p int ?n0 := ?E ! (?n0 + ?p))) t"
      unfolding T2_def T1_def by (cases t) simp
    show ?thesis unfolding c2 by (rule w32_upd_eq) (simp only: comp_def cvals)
  qed
  have kT2: "sskeep q s0 T2" using kt by (simp add: T2_def T1_def)
  have sT2: "simp_step q s T2" using simp_step_trans[OF simp_step_trans[OF st st1] st2] .
  have lsz: "UCAST(64 → 32) (lsize t c) = of_nat (length C)"
  proof -
    have "unat (lsize t c) = length C" using clause_cells(1)[OF ct] cc by simp
    then show ?thesis by (metis ucast_nat_def)
  qed
  have lst: "(?E[?n0 + ?p := ?E ! ?n0])[?n0 := ?E ! (?n0 + ?p)] @ [of_nat (length C)] =
             s_ecl ss @ rec_clause (nat var) C"
    using swap_append[of ?p ?W "s_ecl ss"] pl by (simp add: rec_clause_def Let_def)
  have lst2: "(s_ecl ss @ ?W)[?n0 + ?p := (s_ecl ss @ ?W) ! ?n0, ?n0 := ?W ! ?p] @ [of_nat (length C)] =
             s_ecl ss @ rec_clause (nat var) C"
    using lst pl by (simp add: nth_append)
  note P3 = simp_ecl_push[OF r2 kT2, of "of_nat (length C)"]
  show ?thesis
    unfolding rc_tail_def pe
    apply runs_to_vcg
          apply (simp_all only: ufp uf0 eqT2 lsz)
          apply (simp add: pmax)
         apply (rule sdisj_valid[OF sskeep_sdisj[OF kt]])
        apply (rule cv1)
       apply (rule cvt0)
      apply (rule cvt0)
     apply (rule clause_rep_valid[OF ct])
    apply (rule runs_to_weaken[OF P3])
    apply (elim conjE disjE)
     apply simp
     apply runs_to_vcg
     apply (intro conjI)
        apply (erule simp_step_trans[OF sT2])
       apply (rule True)
      apply (rule v0)
     apply (subst lst2[symmetric])
     apply assumption
    apply simp
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF solver_fail'_sfk[OF r2 kT2 sT2]])
    apply clarsimp
    apply blast
    done
qed

subsection ‹The specification›

lemma simp_record_clause'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and wf: "arena_wf' (ar (sb ss))"
  shows "simp_record_clause' q var x ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ x ∈ arefs (ar (sb ss)) ∧ (∀l∈set (c_lits (cl (sb ss) x)). 0 ≤ l) ∧
        (∃k<length (c_lits (cl (sb ss) x)). c_lits (cl (sb ss) x) ! k div 2 = var) ∧ 0 ≤ var ∧
        length (c_lits (cl (sb ss) x)) ≤ 0xFFFFFFFF ∧
        sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) (c_lits (cl (sb ss) x))⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
proof -
  have k0: "sskeep q s s" by (rule sskeep_refl[OF sd])
  have v: "IS_VALID(MsSimpSolver_C) s q" by (rule sdisj_valid[OF sd])
  note rb = sr.simp_rep_base[OF r]
  note G = get_const_w2[OF r wf, of x]
  have F0: "solver_fail' (bp q) ∙ s ⦃λres t. res = Result 0 ∧ sskeep q s t ∧ simp_step q s t ∧
           sr.simp_rep t q (sfail ss) ∧ sr.SDead t q⦄"
    by (rule solver_fail'_sfk[OF r k0 simp_step_refl])
  show ?thesis
  proof (cases "x ∈ arefs (ar (sb ss))")
    case False
    show ?thesis
      unfolding simp_record_clause'_unf
      apply runs_to_vcg
       apply (rule v)
      apply (rule exI[of _ NULL], rule conjI)
       apply (insert G, simp only: False if_False base_arena_ptr)
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF F0])
      apply clarsimp
      apply (rule exI[of _ "s_ecl ss"])
      apply simp
      done
  next
    case True
    let ?A = "ar (sb ss)" and ?C = "c_lits (cl (sb ss) x)"
    let ?c = "cpt s (sar (bp q)) ?A x"
    note CP = clause_ptr_w2[OF rb wf True]
    have cr: "clause_rep s ?c (cl (sb ss) x)" by (rule CP(1))
    have dj: "sr.scfp s q SEcl ∩ clause_fp s ?c = {}"
    proof -
      have "clause_fp s ?c ⊆ sfp s (bp q)"
        using arena_clause_blk_w2[OF solver_rep_arena[OF rb] wf True] cblk_sfp[of s "bp q" CAr]
        by (auto simp: cblk_def)
      then show ?thesis using sr.scfp_sofp[OF r, of SEcl] sr.simp_rep_sofp_sfp[OF r] by blast
    qed
    have lsz: "unat (lsize s ?c) = length ?C" using clause_cells(1)[OF cr] by simp
    show ?thesis
      unfolding simp_record_clause'_unf
      apply runs_to_vcg
       apply (rule v)
      apply (rule exI[of _ ?c], rule conjI)
       apply (insert G, simp only: True if_True base_arena_ptr)
      apply runs_to_vcg
      apply (simp_all only: base_arena_ptr)
      apply (all ‹(solves ‹rule CP(3)›)?›)
      apply (all ‹(solves ‹simp add: CP(2)›)?›)
      apply (all ‹(solves ‹rule runs_to_weaken[OF F0], clarsimp, rule exI[of _ "s_ecl ss"], simp›)?›)
      apply (rule runs_to_weaken[OF rc_loop_spec[OF r k0 cr dj, of var "MsCRefVec_C.size_C (heap_MsCRefVec_C s (secl q))"]])
      apply (elim conjE disjE exE)
       apply simp
       subgoal premises P for res t i
       proof -
         have kt: "sskeep q s t" and st: "simp_step q s t" and nn: "∀l∈set ?C. 0 ≤ l"
           and rt: "sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ map word_of_int ?C⦈)"
           and ct: "clause_rep t ?c (cl (sb ss) x)" and dt: "sr.scfp t q SEcl ∩ clause_fp t ?c = {}"
           using P by auto
         have lc: "length ?C ≤ 0xFFFFFFFF" using P lsz by (simp add: word_less_nat_alt not_less)
         have fs: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (secl q))) = length (s_ecl ss)"
           using cref.rep_len[OF sr.simp_rep_ecl[OF r]] by simp
         show ?thesis
           apply (simp only: base_arena_ptr)
           apply (rule runs_to_weaken[OF rc_tail_spec[OF rt kt st ct refl dt fs lc nn, where var = var]])
           using True nn lc by auto
       qed
      apply simp
      apply blast
      done
  qed
qed

end
