(* Layer 3: C-level specifications of conflict analysis (c/minisat_analyze.c)
   over the AutoCorres2 abstraction (Core_Abs.thy), connected to the pure
   accounts of theories/Analyze_Steps.thy. *)
theory Analyze
  imports Assign3 BCP "../theories/Analyze_Steps"
begin

section ‹‹analysis_var››

lemma sdiv2_nonneg: "0 ≤ (l::int) ⟹ l sdiv 2 = l div 2"
  by (simp add: signed_divide_int_def sgn_if)

lemma ana_failed_write:
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p X t"
proof -
  have ae: "addr_eq (failed_C_update (λ_. 1) (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  note w = solver_rep_failed_write[OF rep]
  show ?thesis using w sstep_scalar_write[OF ae, of X] DeadI[of t p "cs⦇failed := True⦈"] by (simp add: t_def)
qed

text ‹The variable of a literal, with the range check of the C code.›
definition avar_bad :: "cst ⇒ int ⇒ bool" where
  "avar_bad cs l ⟷ failed cs ∨ l < 0 ∨ nv cs ≤ nat (l div 2)"

lemma analysis_var'_spec:
  assumes rep: "solver_rep s p cs" and lb: "l < 2147483648"
  shows "analysis_var' p l ∙ s ⦃λr t.
     if avar_bad cs l then r = Result (-1) ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p X t
     else r = Result (l div 2) ∧ t = s⦄"
proof (cases "l < 0")
  case True
  then show ?thesis unfolding analysis_var'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] ana_failed_write[OF rep, of X] by (simp_all add: avar_bad_def)
next
  case False
  have d: "l sdiv 2 = l div 2" using False by (simp add: sdiv2_nonneg)
  have v: "0 ≤ l div 2" "l div 2 < 2^31" using False lb by simp_all
  note ck = solver_var_check[OF rep v]
  have wsd: "(word_of_int l :: 32 signed word) sdiv 2 = word_of_int (l div 2)"
  proof -
    have "sint (word_of_int l :: 32 signed word) = l" by (rule sint_of_int_eq) (use False lb in simp_all)
    then show ?thesis using False by (simp add: sdiv_word_def sdiv2_nonneg)
  qed
  show ?thesis unfolding analysis_var'_def
    apply runs_to_vcg
    using ana_failed_write[OF rep, of X] solver_failed_read[OF rep] ck v wsd d
    by (simp_all add: solver_rep_valid[OF rep] False INT_MAX_def avar_bad_def)
qed

section ‹Clause activity writes›

lemmas float_vcg2[runs_to_vcg] =
  ms_real_from_realf'_spec[THEN iffD2, OF allI]
  ms_realf_from_real'_spec[THEN iffD2, OF allI]

lemma solver_rep_clause_act_write:
  fixes x :: MsRealF_C
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and r: "r ∈ arefs (ar cs)"
  defines "c ≡ cpt s (sar p) (ar cs) r"
  defines "t ≡ heap_MsClause_C_map c (λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update (λa. x))
                                          (heap_MsClause_C s c)) s"
  shows "solver_rep t p (cs⦇ar := act_upd (ar cs) (aidx (ar cs) r) (MsRealF_C.bits_C x)⦈) ∧ sstep s p {} t"
proof -
  let ?j = "aidx (ar cs) r"
  have j: "?j < length (a_slots (ar cs))" using aidx_props(1)[OF wf r] .
  note ar = solver_rep_arena[OF rep]
  have cr: "clause_rep s c (cl cs r)" using clause_ptr(1)[OF rep wf r] by (simp add: c_def)
  have fl: "clause_fields (heap_MsClause_C s c) (cl cs r)" using cr by (simp add: clause_rep_def)
  let ?f = "λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update (λa. x)) (heap_MsClause_C s c)"
  have cdef: "c = clause_of (acell s (sar p) ?j)" by (simp add: c_def cpt_def)
  have U: "arena_rep t (sar p) (act_upd (ar cs) ?j (MsRealF_C.bits_C x)) ∧ arena_fp t (sar p) = arena_fp s (sar p)"
    unfolding t_def act_upd_def cdef
    by (rule arena_rep_clause_upd[OF ar j])
       (use fl in ‹simp_all add: cdef[symmetric] clause_fields_def cl_def aclause_def›)
  have sp: "ptr_span c ⊆ arena_fp s (sar p)"
    using arena_rep_cpt(2)[OF ar wf r] by (auto simp: c_def clause_fp_def)
  have fr: "lframe (ptr_span c) s t" unfolding t_def by (rule lframe_heap_MsClause_C_map0)
  have ded: "sded p s t" by (rule sd_eq_sded) (simp add: sd_eq_def t_def heap_MsClause_C_map_def)
  have R: "solver_rep t p (cs⦇ar := act_upd (ar cs) ?j (MsRealF_C.bits_C x)⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena[OF rep fr _ _ _ _ _ ded, where B="{}" and X="{}"]) (use sp U in ‹auto simp: sfresh_def›)
  have "sstep s p {} t"
    by (rule sstepI[OF fr, of p "{}"]) (use sp cfp_sfp[of s p CAr] R in ‹auto simp: sfresh_def›)
  then show ?thesis using R by simp
qed

lemma cvec_read:
  assumes rep: "solver_rep s p cs" and k: "k < length (cget f cs)"
  shows "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int k) ∧
         heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int k) = cget f cs ! k ∧
         unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p f))) = length (cget f cs)"
proof -
  have cr: "cref.rep s (cvp p f) (cget f cs)" by (rule solver_rep_cvec[OF rep])
  show ?thesis using cref.rep_cell_valid[OF cr, of k] cref.rep_cell_val[OF cr, of k] cref.rep_cap[OF cr]
      cref.rep_len[OF cr] k by simp
qed

lemma cvec_size:
  "solver_rep s p cs ⟹ unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p f))) = length (cget f cs)"
  using cref.rep_len[OF solver_rep_cvec] by simp

lemma solver_rep_cla_inc_write:
  fixes v :: MsReal_C
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. cla_inc_C_update (λ_. v) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇cfg := (cfg cs)⦇cla_inc := MsReal_C.bits_C v⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (cla_inc_C_update (λ_. v) (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇cfg := (cfg cs)⦇cla_inc := MsReal_C.bits_C v⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

lemma arena_get_vcg:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
    and Q: "Q (Result (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)) s"
  shows "gets_the (ms_arena_get' (sar p) r) ∙ s ⦃Q⦄"
  using clause_get(2)[OF rep wf, of r] Q by runs_to_vcg simp

lemma arena_get_const_vcg:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
    and Q: "Q (Result (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)) s"
  shows "gets_the (ms_arena_get_const' (sar p) r) ∙ s ⦃Q⦄"
  using clause_get(1)[OF rep wf, of r] Q by runs_to_vcg simp

section ‹3.4.3 ‹ms_solver_clause_bump››

text ‹The checks of line 26 on the bumped clause.›
definition cb_bad :: "cst ⇒ 32 word ⇒ bool" where
  "cb_bad cs r ⟷ failed cs ∨ r ∉ arefs (ar cs) ∨ ¬ c_learnt (cl cs r) ∨ ¬ c_xtra (cl cs r)"

text ‹The checks of the rescaling loop (line 32) on every learnt clause.›
definition lrn_act_ok :: "cst ⇒ bool" where
  "lrn_act_ok cs ⟷ (∀q∈set (lrn cs). q ∈ arefs (ar cs) ∧ c_learnt (cl cs q) ∧ c_xtra (cl cs q))"

text ‹Body of the rescaling loop (lines 31-35).›
definition cb_body :: "MsSolver_C ptr ⇒ 32 word ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "cb_body p refs = (λi. do {
       guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
       reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
       c ← gets_the (ms_arena_get' (sar p) reference);
       ret ← liftE (do {
               guard (λs. c ≠ NULL ⟶ IS_VALID(MsClause_C) s c);
               gets (λs. if c = NULL ∨ learnt_C (heap_MsClause_C s c) = 0 then (1::int) else 0)
             });
       ret ← liftE (condition (λs. ret ≠ 0)
               (return ret)
               (do {
                  guard (λs. IS_VALID(MsClause_C) s c);
                  gets (λs. if has_extra_C (heap_MsClause_C s c) = 0 then 1 else 0)
                }));
       unless (ret = 0) (liftE (solver_fail' p) >>= throw);
       liftE (do {
           guard (λs. IS_VALID(MsClause_C) s c);
           x ← gets (λs. MsClause_C'extra_C'struct.activity_C (extra_C (heap_MsClause_C s c)));
           ret'struct_MsReal_C'1 ← ms_real_from_realf' x;
           ret'struct_MsReal_C'2 ← ms_real_mul' ret'struct_MsReal_C'1 (MsReal_C 0x3BC79CA10C924223);
           ret'struct_MsRealF_C'1 ← ms_realf_from_real' ret'struct_MsReal_C'2;
           modify (λs. heap_MsClause_C_map c
                   (λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update (λa. ret'struct_MsRealF_C'1))
                         (heap_MsClause_C s c)) s);
           return (i + 1)
         })
     })"

lemmas cb_fold = ms_solver_clause_bump'_def[folded cb_body_def]


lemma lrn_act_ok_equiv: "act_equiv (ar cs) A ⟹ lrn_act_ok (cs⦇ar := A⦈) = lrn_act_ok cs"
  by (simp add: lrn_act_ok_def cl_def act_equiv_arena(2) act_equiv_aclause)

definition cb_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "cb_inv s0 p cs0 i u ⟷ unat i ≤ length (lrn cs0) ∧
     (∃A. act_equiv (ar cs0) A ∧ solver_rep u p (cs0⦇ar := A⦈)) ∧ sstep s0 p {} u ∧
     heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''learnts_C''])) =
       heap_MsCRefVec_C s0 (PTR(MsCRefVec_C) &(p→[''learnts_C'']))"

lemma cb_loop:
  assumes rep: "solver_rep s0 p cs0" and wf: "arena_wf (ar cs0)"
    and d: "refs = MsCRefVec_C.data_C (heap_MsCRefVec_C s0 (PTR(MsCRefVec_C) &(p→[''learnts_C''])))"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''learnts_C'']))))
           (cb_body p refs) 0 ∙ s0
    ⦃λr u. (∃i. r = Result i) ∧ (∃A. act_equiv (ar cs0) A ∧ solver_rep u p (cs0⦇ar := A⦈)) ∧ sstep s0 p {} u ∨
           r = Exn 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0⦄"
proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (∀i. r = Result i ⟶ cb_inv s0 p cs0 i u) ∧
                  (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0)" and
         R="measure (λ(i, u). length (lrn cs0) - unat i)"])
  fix i u
  assume I: "(∀j. Result i = Result j ⟶ cb_inv s0 p cs0 j u) ∧
             (∀e. Result i = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0)"
    and C: "i < MsCRefVec_C.size_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''learnts_C''])))"
  have inv: "cb_inv s0 p cs0 i u" using I by simp
  obtain A where eA: "act_equiv (ar cs0) A" and ru: "solver_rep u p (cs0⦇ar := A⦈)"
    and st: "sstep s0 p {} u"
    and hv: "heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''learnts_C''])) =
             heap_MsCRefVec_C s0 (PTR(MsCRefVec_C) &(p→[''learnts_C'']))"
    using inv by (auto simp: cb_inv_def)
  have wfA: "arena_wf (ar (cs0⦇ar := A⦈))" using act_equiv_arena(1)[OF eA] wf by simp
  have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p CLearnts))) = length (lrn cs0)"
    using cvec_size[OF ru, of CLearnts] by simp
  have lt: "unat i < length (lrn cs0)" using C sz by (simp add: word_less_nat_alt)
  let ?q = "lrn cs0 ! unat i"
  have qi: "?q ∈ set (lrn cs0)" using lt by simp
  note R = cvec_read[OF ru, of "unat i" CLearnts]
  have rv: "IS_VALID(32 word) u (refs +⇩p uint i)" "heap_w32 u (refs +⇩p uint i) = ?q"
    unfolding uint_nat using R lt hv by (simp_all add: d)
  have i1: "unat (i + 1) = Suc (unat i)"
    using unat_suc_64[OF lt, of "MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p CLearnts))"] sz by simp
  have M: "length (lrn cs0) - unat (i + 1) < length (lrn cs0) - unat i" using i1 lt by simp
  have ar: "arefs A = arefs (ar cs0)" using act_equiv_arena(2)[OF eA] .
  have ac: "c_learnt (cl (cs0⦇ar := A⦈) ?q) = c_learnt (cl cs0 ?q)" "c_xtra (cl (cs0⦇ar := A⦈) ?q) = c_xtra (cl cs0 ?q)"
    using act_equiv_aclause[OF eA] by (simp_all add: cl_def)
  show "cb_body p refs i ∙ u ⦃λr t. ((∀j. r = Result j ⟶ cb_inv s0 p cs0 j t) ∧
             (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p ∧ sstep s0 p {} t ∧ ¬ lrn_act_ok cs0)) ∧
           (∀b. r = Result b ⟶ ((b, t), i, u) ∈ measure (λ(i, u). length (lrn cs0) - unat i))⦄"
  proof (cases "?q ∈ arefs (ar cs0) ∧ c_learnt (cl cs0 ?q) ∧ c_xtra (cl cs0 ?q)")
    case False
    have nok: "¬ lrn_act_ok cs0" using False qi by (auto simp: lrn_act_ok_def)
    show ?thesis unfolding cb_body_def
      supply arena_get_vcg[OF ru wfA, runs_to_vcg] solver_fail'_after[OF ru st, runs_to_vcg]
      apply runs_to_vcg
      using rv False nok ar ac clause_ptr[OF ru wfA] 
      by (simp_all add: clause_rep_def clause_fields_def)
  next
    case True
    have qa: "?q ∈ arefs (ar (cs0⦇ar := A⦈))" using True ar by simp
    note cp = clause_ptr[OF ru wfA qa]
    note W = solver_rep_clause_act_write[OF ru wfA qa]
    have fl: "learnt_C (heap_MsClause_C u (cpt u (sar p) A ?q)) ≠ 0"
      "has_extra_C (heap_MsClause_C u (cpt u (sar p) A ?q)) ≠ 0"
      using cp(1) True ac by (simp_all add: clause_rep_def clause_fields_def)
    show ?thesis unfolding cb_body_def
      supply arena_get_vcg[OF ru wfA, runs_to_vcg]
      apply runs_to_vcg
      using rv qa cp fl M
      apply simp_all
      subgoal for x
      proof -
        note Wx = W[of x]
        let ?A' = "act_upd A (aidx A ?q) (MsRealF_C.bits_C x)"
        let ?t = "heap_MsClause_C_map (cpt u (sar p) A ?q)
                   (λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update (λa. x))
                         (heap_MsClause_C u (cpt u (sar p) A ?q))) u"
        have r': "solver_rep ?t p (cs0⦇ar := ?A'⦈)" and st': "sstep u p {} ?t" using Wx by simp_all
        have e': "act_equiv (ar cs0) ?A'" by (rule act_equiv_trans[OF eA act_upd_equiv])
        have hv': "heap_MsCRefVec_C ?t (PTR(MsCRefVec_C) &(p→[''learnts_C''])) =
                   heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''learnts_C'']))"
          by (simp add: heap_MsClause_C_map_def)
        show ?thesis unfolding cb_inv_def
          using r' e' sstep_trans[OF st st'] hv' hv i1 lt by auto
      qed
      done
  qed
next
  fix i u
  show "(∀j. Result i = Result j ⟶ cb_inv s0 p cs0 j u) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0) ⟹
        ¬ i < MsCRefVec_C.size_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''learnts_C'']))) ⟹
        (∃j. Result i = Result j) ∧ (∃A. act_equiv (ar cs0) A ∧ solver_rep u p (cs0⦇ar := A⦈)) ∧ sstep s0 p {} u ∨
        Result i = Exn 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0"
    by (auto simp: cb_inv_def)
next
  fix e :: "8 word" and u
  show "(∀j. Exn e = Result j ⟶ cb_inv s0 p cs0 j u) ∧ (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0) ⟹
        (∃j. Exn e = Result j) ∧ (∃A. act_equiv (ar cs0) A ∧ solver_rep u p (cs0⦇ar := A⦈)) ∧ sstep s0 p {} u ∨
        Exn e = Exn 0 ∧ Dead u p ∧ sstep s0 p {} u ∧ ¬ lrn_act_ok cs0"
    by auto
qed (use rep in ‹auto simp: cb_inv_def intro!: exI[of _ "ar cs0"]›)


lemma ms_solver_clause_bump'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_solver_clause_bump' p r ∙ s ⦃λres t.
     if cb_bad cs r then res = Result 0 ∧ Dead t p ∧ solver_rep t p (cs⦇failed := True⦈) ∧ sstep s p {} t
     else (res = Result 1 ∧ (∃A ci. act_equiv (ar cs) A ∧ solver_rep t p (clause_bump cs A ci)) ∧ sstep s p {} t) ∨
          (res = Result 0 ∧ ¬ lrn_act_ok cs ∧ Dead t p ∧ sstep s p {} t)⦄"
proof (cases "r ∈ arefs (ar cs)")
  case False
  show ?thesis unfolding ms_solver_clause_bump'_def
    supply solver_fail'_solver[OF rep, runs_to_vcg] arena_get_vcg[OF rep wf, runs_to_vcg]
    apply runs_to_vcg
    using solver_rep_valid[OF rep] False by (simp_all add: cb_bad_def)
next
  case True
  note cp = clause_ptr[OF rep wf True]
  have fl: "(learnt_C (heap_MsClause_C s (cpt s (sar p) (ar cs) r)) ≠ 0) = c_learnt (cl cs r)"
    "(has_extra_C (heap_MsClause_C s (cpt s (sar p) (ar cs) r)) = 0) = (¬ c_xtra (cl cs r))"
    using cp(1) by (simp_all add: clause_rep_def clause_fields_def)
  show ?thesis
  proof (cases "cb_bad cs r")
    case bad: True
    show ?thesis unfolding ms_solver_clause_bump'_def
      supply solver_fail'_solver[OF rep, runs_to_vcg] arena_get_vcg[OF rep wf, runs_to_vcg]
      apply runs_to_vcg
      using solver_rep_valid[OF rep] True cp fl solver_failed_read[OF rep] bad
      by (auto simp: cb_bad_def)
  next
    case good: False
    show ?thesis unfolding cb_fold
      supply arena_get_vcg[OF rep wf, runs_to_vcg]
      apply runs_to_vcg
      using solver_rep_valid[OF rep] True cp fl solver_failed_read[OF rep] good
      apply (simp_all add: cb_bad_def)
      subgoal for x b
      proof -
        let ?A1 = "act_upd (ar cs) (aidx (ar cs) r) (MsRealF_C.bits_C x)"
        let ?t1 = "heap_MsClause_C_map (cpt s (sar p) (ar cs) r)
                   (λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update (λa. x))
                         (heap_MsClause_C s (cpt s (sar p) (ar cs) r))) s"
        note Wx = solver_rep_clause_act_write[OF rep wf True, of x]
        have r1: "solver_rep ?t1 p (cs⦇ar := ?A1⦈)" and st1: "sstep s p {} ?t1" using Wx by simp_all
        have e1: "act_equiv (ar cs) ?A1" by (rule act_upd_equiv)
        have wf1: "arena_wf (ar (cs⦇ar := ?A1⦈))" using act_equiv_arena(1)[OF e1] wf by simp
        have hv: "heap_MsCRefVec_C ?t1 (PTR(MsCRefVec_C) &(p→[''learnts_C''])) =
                  heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''learnts_C'']))"
          by (simp add: heap_MsClause_C_map_def)
        show ?thesis
          apply (rule runs_to_weaken[OF cb_loop[OF r1 wf1, of "MsCRefVec_C.data_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''learnts_C''])))"]])
          subgoal using hv by simp
          subgoal for res u
            apply (erule disjE)
            subgoal
            proof -
              assume P: "(∃i. res = Result i) ∧ (∃A. act_equiv (ar (cs⦇ar := ?A1⦈)) A ∧ solver_rep u p (cs⦇ar := ?A1⦈⦇ar := A⦈)) ∧ sstep ?t1 p {} u"
              obtain i A where res: "res = Result i" and eA: "act_equiv ?A1 A" and ru: "solver_rep u p (cs⦇ar := A⦈)"
                and stu: "sstep ?t1 p {} u"
                using P by auto
              have e: "act_equiv (ar cs) A" by (rule act_equiv_trans[OF e1 eA])
              have st: "sstep s p {} u" by (rule sstep_trans[OF st1 stu])
              show ?thesis
                apply (simp add: res)
                apply runs_to_vcg
                using solver_rep_cla_inc_write[OF ru] sstep_trans[OF st] e
                by (auto simp: clause_bump_def)
            qed
            subgoal using sstep_trans[OF st1] lrn_act_ok_equiv[OF e1] by auto
            done
          done
      qed
      subgoal for x
      proof -
        let ?A1 = "act_upd (ar cs) (aidx (ar cs) r) (MsRealF_C.bits_C x)"
        have eq: "clause_bump cs ?A1 (cla_inc (cfg cs)) = cs⦇ar := ?A1⦈" by (simp add: clause_bump_def)
        show ?thesis using solver_rep_clause_act_write[OF rep wf True, of x] act_upd_equiv[of "ar cs"] eq
          by metis
      qed
      subgoal for x
        using solver_rep_clause_act_write[OF rep wf True, of x] by simp
      done
  qed
qed

lemma wf_arena: "solver_wf cs ⟹ arena_wf (ar cs)"
  using solver_wfD(6) by (simp add: W5_def)

lemma wf_lrn_act_ok: "solver_wf cs ⟹ lrn_act_ok cs"
  using clause_bump_checks[OF solver_wfD(6)] by (simp add: lrn_act_ok_def)

lemma wf_cb_ok: "solver_wf cs ⟹ r ∈ set (lrn cs) ⟹ ¬ cb_bad cs r"
  using clause_bump_checks[OF solver_wfD(6)] wf_not_failed by (simp add: cb_bad_def)

corollary ms_solver_clause_bump'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ai: "AINV F0 cs" and r: "r ∈ set (lrn cs)"
  shows "ms_solver_clause_bump' p r ∙ s ⦃λres t. res = Result 1 ∧
     (∃A ci. act_equiv (ar cs) A ∧ solver_rep t p (clause_bump cs A ci) ∧ solver_wf (clause_bump cs A ci) ∧
             AINV F0 (clause_bump cs A ci) ∧ α (clause_bump cs A ci) = α cs ∧ ana_frame cs (clause_bump cs A ci)) ∧
     sstep s p {} t⦄"
  apply (rule runs_to_weaken[OF ms_solver_clause_bump'_spec[OF rep wf_arena[OF wf]]])
  using wf_cb_ok[OF wf r] wf_lrn_act_ok[OF wf] clause_bump_wf[OF wf] clause_bump_AINV[of cs _ F0] clause_bump_alpha
    clause_bump_frame[OF solver_wfD(9)[OF wf]] ai
  by (auto split: if_splits) blast

section ‹3.4.4 ‹ms_solver_clause_decay››

lemma ms_solver_clause_decay'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_clause_decay' p ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else r = Result 1 ∧ (∃ci. solver_rep t p (clause_decay cs ci)) ∧ sstep s p {} t⦄"
  unfolding ms_solver_clause_decay'_def
  apply runs_to_vcg
  using solver_rep_valid[OF rep] apply simp
  using solver_failed_read[OF rep] apply simp
  using solver_failed_read[OF rep] solver_rep_cla_inc_write[OF rep] by (auto simp: clause_decay_def)

corollary ms_solver_clause_decay'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ai: "AINV F0 cs"
  shows "ms_solver_clause_decay' p ∙ s ⦃λr t. r = Result 1 ∧
     (∃ci. solver_rep t p (clause_decay cs ci) ∧ solver_wf (clause_decay cs ci) ∧ AINV F0 (clause_decay cs ci) ∧
           α (clause_decay cs ci) = α cs) ∧ sstep s p {} t⦄"
  apply (rule runs_to_weaken[OF ms_solver_clause_decay'_spec[OF rep]])
  using wf_not_failed[OF wf] clause_decay_wf[OF wf] clause_decay_AINV[of F0 cs] clause_decay_alpha[of cs] ai by auto

section ‹3.4.5 ‹ms_solver_lit_redundant››

text ‹Loop bodies of the AutoCorres abstraction: the restore loop (lines
  76-79), the clause loop (lines 65-86) and the stack loop (lines 57-87).›
definition lr_rbody :: "MsSolver_C ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "lr_rbody p = (λj. do {
       guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (analyze_toclear_C (heap_MsSolver_C s p)) +⇩p uint j)));
       literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (analyze_toclear_C (heap_MsSolver_C s p)) +⇩p uint j))));
       var ← liftE (analysis_var' p literal);
       when (var < 0) (throw 0);
       liftE (do {
           guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)));
           modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var) := 0)) s);
           return (j + 1)
         })
     })"

definition lr_ibody :: "MsSolver_C ptr ⇒ MsClause_C ptr ⇒ 32 word ⇒ 8 word ptr ⇒ 64 word ⇒ 64 word ⇒
                        (8 word, 64 word, lifted_globals) exn_monad" where
  "lr_ibody p clause al out tp = (λi. do {
       liftE (do {
           guard (λs. IS_VALID(MsClause_C) s clause);
           guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint i)))
         });
       pl ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint i))));
       var ← liftE (analysis_var' p pl);
       when (var < 0) (throw 0);
       liftE (do {
           guard (λs. IS_VALID(MsSolver_C) s p);
           guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)))
         });
       ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)) = 0);
       ret ← liftE (condition (λs. ret)
               (do {
                  x ← guard (λs. IS_VALID(MsSolver_C) s p);
                  guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)));
                  gets (λs. if 0 < sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var))) then (1::int) else 0)
                })
               (return 0));
       unless (ret = 0)
        (do {
           liftE (do {
               guard (λs. IS_VALID(MsSolver_C) s p);
               guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var))
             });
           reason ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
           ret ← liftE (condition (λs. reason ≠ 0xFFFFFFFF)
                   (do {
                      ret'unsigned'1 ← gets_the (analysis_abstract_level' p var);
                      return (if ret'unsigned'1 && al ≠ 0 then (1::int) else 0)
                    })
                   (return 0));
           condition (λs. ret ≠ 0)
             (do {
                liftE (do {
                    guard (λs. IS_VALID(MsSolver_C) s p);
                    guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)))
                  });
                modify (λs. heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var) := 1)) s);
                ret'_Bool'1 ← liftE (ms_vec_push' (PTR(MsIntVec_C) &(p→[''analyze_stack_C''])) pl);
                ret ← liftE (condition (λs. ret'_Bool'1 = 0)
                        (return (1::int))
                        (do {
                           ret'_Bool'2 ← ms_vec_push' (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])) pl;
                           return (if ret'_Bool'2 = 0 then 1 else 0)
                         }));
                unless (ret = 0) (liftE (solver_fail' p) >>= throw)
              })
             (do {
                guard (λs. IS_VALID(MsSolver_C) s p);
                j ← whileLoop (λj s. j < MsIntVec_C.size_C (analyze_toclear_C (heap_MsSolver_C s p)))
                      (lr_rbody p) tp;
                modify (λs. heap_MsSolver_C_map p (λ_. analyze_toclear_C_update
                         (MsIntVec_C.size_C_update (λa. tp)) (heap_MsSolver_C s p)) s);
                guard (λs. IS_VALID(8 word) s out);
                modify (heap_w8_update (λh. h(out := 0)));
                throw 1
              })
         });
       liftE (do {
           guard (λs. IS_VALID(MsClause_C) s clause);
           return (i + 1)
         })
     })"

definition lr_obody :: "MsSolver_C ptr ⇒ 32 word ⇒ 8 word ptr ⇒ 64 word ⇒ unit ⇒
                        (8 word, unit, lifted_globals) exn_monad" where
  "lr_obody p al out tp = (λret. do {
       liftE (do {
           guard (λs. IS_VALID(MsSolver_C) s p);
           guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (analyze_stack_C (heap_MsSolver_C s p)) +⇩p
               uint (MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C s p)) - 1))))
         });
       encoded ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (analyze_stack_C (heap_MsSolver_C s p)) +⇩p
               uint (MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C s p)) - 1)))));
       var ← liftE (analysis_var' p encoded);
       when (var < 0) (throw 0);
       liftE (do {
           guard (λs. IS_VALID(MsSolver_C) s p);
           guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var))
         });
       reason ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
       clause ← gets_the (ms_arena_get_const' (sar p) reason);
       when (reason = 0xFFFFFFFF ∨ clause = NULL) (liftE (solver_fail' p) >>= throw);
       guard (λs. IS_VALID(MsSolver_C) s p);
       modify (λs. heap_MsSolver_C_map p (λ_. analyze_stack_C_update
                (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsSolver_C s p)) s);
       guard (λs. IS_VALID(MsClause_C) s clause);
       i ← whileLoop (λi s. i < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
             (lr_ibody p clause al out tp) 1;
       guard (λs. IS_VALID(MsSolver_C) s p)
     })"

lemmas lr_fold = ms_solver_lit_redundant'_def[folded lr_rbody_def, folded lr_ibody_def, folded lr_obody_def]

subsection ‹Building blocks›

lemma analysis_var_vcg:
  assumes rep: "solver_rep s p cs" and nf: "¬ failed cs" and l: "0 ≤ l" "lit_var l < nv cs" "l < 2147483648"
    and Q: "Q (Result (l div 2)) s"
  shows "analysis_var' p l ∙ s ⦃Q⦄"
  apply (rule runs_to_weaken[OF analysis_var'_spec[OF rep l(3), of "{}"]])
  using nf l Q by (simp add: avar_bad_def lit_var_def)

lemma upd_order_sst [simp]: "cs⦇stk := a, tocl := b, seen := c⦈ = cs⦇seen := c, stk := a, tocl := b⦈"
  by (cases cs) simp

lemma upd_order_sst2 [simp]: "cs⦇seen := a, tocl := b, stk := c⦈ = cs⦇seen := a, stk := c, tocl := b⦈"
  by (cases cs) simp

lemma valid_lit_small: "0 ≤ l ⟹ lit_var l < n ⟹ n < 1073741823 ⟹ l < 2147483648"
  by (simp add: lit_var_def)

lemma lit_div2: "0 ≤ l ⟹ l div 2 = int (lit_var l)"
  by (simp add: lit_var_def)

lemma irep_unique: "irep s v xs ⟹ irep s v ys ⟹ xs = ys"
proof -
  assume a: "irep s v xs" and b: "irep s v ys"
  have l: "length xs = length ys" using irep_len[OF a] irep_len[OF b] by simp
  have "map word_of_int xs = (map word_of_int ys :: 32 word list)"
  proof (rule nth_equalityI)
    show "length (map word_of_int xs :: 32 word list) = length (map word_of_int ys :: 32 word list)" using l by simp
    fix i assume "i < length (map word_of_int xs :: 32 word list)"
    then show "map word_of_int xs ! i = (map word_of_int ys ! i :: 32 word)"
      using int.rep_cell_val[OF irep_rep[OF a], of i] int.rep_cell_val[OF irep_rep[OF b], of i] l by simp
  qed
  moreover have "irange xs" "irange ys" using a b by (simp_all add: irep_def)
  ultimately show "xs = ys"
    by (metis (mono_tags) irange_sint length_map nth_equalityI nth_map)
qed

lemma ivec_the: "solver_rep s p cs ⟹ (THE xs. irep s (ivp p f) xs) = iget f cs"
  using solver_rep_ivec[of s p cs f] irep_unique by blast

lemma clause_lit_read:
  assumes cr: "clause_rep s c cv" and k: "k < length (c_lits cv)"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p int k)) ∧
         sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p int k))) =
           c_lits cv ! k"
proof -
  note ir = clause_rep_lits[OF cr]
  have cap: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (lits_of c)))" using int.rep_cap[OF ir] k by simp
  have lo: "lits_ok (c_lits cv)" using cr by (simp add: clause_rep_def)
  have rg: "- 2147483648 ≤ c_lits cv ! k" "c_lits cv ! k ≤ 2147483647" using lo k by (auto simp: lits_ok_def)
  have "sint (word_of_int (c_lits cv ! k) :: 32 word) = c_lits cv ! k" by (rule sint_of_int_eq) (use rg in simp_all)
  then show ?thesis
    using int.rep_cell_valid[OF ir cap] int.rep_cell_val[OF ir, of k] k by (simp add: lits_heap)
qed

lemma clause_size_read:
  "clause_rep s c cv ⟹ unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) = length (c_lits cv)"
  using int.rep_len[OF clause_rep_lits] by (simp add: lits_heap)

text ‹Int-vector pushes and seen writes keep the arena struct, hence the
  clause pointers ‹cpt›.›
lemma sar_ivec_disj:
  assumes rep: "solver_rep s p cs"
  shows "ptr_span (sar p) ∩ int.fp s (ivp p f) = {}"
proof -
  have "fspan p CAr ⊆ cfp s p CAr" by (rule fspan_sub_cfp)
  then show ?thesis using solver_rep_cfp_disj[OF rep, of CAr "CI f"] by auto
qed

lemma push_ar:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns" "f ≠ ITrail"
      and x: "- (2^31) ≤ x" "x < 2^31"
  shows "ms_vec_push' (ivp p f) x ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (iupd f (λxs. xs @ [x]) cs) ∧ sstep s p {} t ∧
      heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have ra: "irange (iget f cs @ [x])" by (rule irange_append1[OF ir[THEN conjunct2] x])
  have d1: "ptr_span (sar p) ∩ int.fp s (ivp p f) = {}" by (rule sar_ivec_disj[OF rep])
  have ty: "∀y∈ptr_span (sar p). fst (heap_typing s y)"
    using solver_rep_typed[OF rep] fspan_sub[of p CAr] span_sfp[of p s] by auto
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_push'_spec_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep]
                                    solver_rep_ivec_dj[OF rep]]])
    subgoal for r t
    proof (elim conjE disjE)
      assume r: "r = Result 1" "int.rep t (ivp p f) (map word_of_int (iget f cs) @ [UCAST(32 signed → 32) (word_of_int x)])"
        and fr: "lframe (int.fp s (ivp p f) ∪ int.blk t (ivp p f)) s t"
        and fi: "fresh_in s (int.fp s (ivp p f)) (int.blk t (ivp p f))" and sd: "sd_eq p s t"
      have d2: "ptr_span (sar p) ∩ int.blk t (ivp p f) = {}" using fi d1 ty by (auto simp: fresh_in_def)
      have ae: "heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)"
        by (rule heap_MsArena_C_lframe[OF fr]) (use d1 d2 in blast)
      have "solver_rep t p (iupd f (λxs. xs @ [x]) cs) ∧ sstep s p {} t"
        using solver_rep_ivec_step[OF rep, where A="int.fp s (ivp p f) ∪ int.blk t (ivp p f)" and t=t and
              B="int.blk t (ivp p f)" and X="{}" and xs="iget f cs @ [x]" and f=f] ra r fr fi sd
            iupd_comp[of f "λxs. xs @ [x]" cs]
        by (auto simp: f ucast_s32_wi)
      then show ?thesis using r ae by simp
    qed simp
    done
qed

lemma seen_set_ar:
  fixes y :: "32 word"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (seen cs)"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p ISeen)) +⇩p k)"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ solver_rep t p (cs⦇seen := (seen cs)[nat k := sint y]⦈) ∧ sstep s p {} t ∧
         heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)"
proof -
  have "heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)" by (simp add: t_def heap_MsArena_C_def)
  moreover have "IS_VALID(32 word) s c ∧ solver_rep t p (cs⦇seen := (seen cs)[nat k := sint y]⦈) ∧ sstep s p {} t"
  proof -
    have A: "IS_VALID(32 word) s c ∧ solver_rep t p (seen_update (λxs. xs[nat k := sint y]) cs) ∧ sstep s p {} t"
      using solver_rep_ivec_set[OF rep k(1), of ISeen y] k by (simp add: c_def t_def)
    have e: "seen_update (λxs. xs[nat k := sint y]) cs = cs⦇seen := (seen cs)[nat k := sint y]⦈" by (cases cs) simp
    show ?thesis using A unfolding e .
  qed
  ultimately show ?thesis by simp
qed

lemma false_valid: "W1 cs ⟹ false_lit cs l ⟹ 0 ≤ l ∧ lit_var l < nv cs"
  using valid_lit_neg[of "nv cs" l] by (auto simp: false_lit_def W1_def valid_lit_def)

lemma out_write:
  fixes out :: "8 word ptr" and b :: "8 word"
  assumes rep: "solver_rep u p cs'" and st: "sstep s p {} u" and l: "xloc s p (ptr_span out)"
    and v: "IS_VALID(8 word) s out"
  defines "t ≡ heap_w8_update (λh. h(out := b)) u"
  shows "IS_VALID(8 word) u out ∧ solver_rep t p cs' ∧ sstep s p (ptr_span out) t ∧ heap_w8 t out = b ∧
         xloc u p (ptr_span out)"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ {}) s u" using st by (auto simp: sstep_def)
  have dj: "ptr_span out ∩ (sfp s p ∪ B ∪ {}) = {}" using l b(1) by (auto simp: xloc_def sfresh_def)
  have vu: "IS_VALID(8 word) u out" using lframe_valid[OF b(2) dj] v by simp
  have ty: "∀x∈ptr_span out. heap_typing u x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have lu: "xloc u p (ptr_span out)" by (rule xloc_step[OF st l ty])
  have dju: "ptr_span out ∩ sfp u p = {}" using lu by (auto simp: xloc_def)
  have fr: "lframe (ptr_span out) u t" unfolding t_def by (rule lframe_heap_w8_upd0) simp
  have r: "solver_rep t p cs' ∧ sfp t p = sfp u p" by (rule solver_rep_frame[OF rep fr dju])
  have st2: "sstep u p (ptr_span out) t" by (rule sstepI[OF fr, where B="{}"]) (use r in ‹auto simp: sfresh_def›)
  show ?thesis using vu r sstep_trans[OF st st2] lu by (simp add: t_def)
qed

lemma abs_level_vcg:
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (lvl cs)" and Q: "∀x. Q (Result x) s"
  shows "gets_the (analysis_abstract_level' p k) ∙ s ⦃Q⦄"
proof -
  note R = solver_ivec_read[OF rep k(1), of ILevels]
  have "(x::32 word) && 0x1F < 0x20" for x by (rule le_less_trans[OF word_and_le1]) simp
  then show ?thesis unfolding analysis_abstract_level'_def
    apply runs_to_vcg
    using R k solver_rep_valid[OF rep] Q by (auto simp: obind_def oguard_def ogets_def)
qed

subsection ‹The restore loop (lines 76-79)›

definition rr_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ int list ⇒ lit list ⇒ lit list ⇒ 64 word ⇒
                      64 word ⇒ lifted_globals ⇒ bool" where
  "rr_inv u0 p cs sn st tc tp j u ⟷ unat tp ≤ unat j ∧ unat j ≤ length tc ∧
     solver_rep u p (cs⦇seen := clear_marks (take (unat j - unat tp) (drop (unat tp) tc)) sn, stk := st, tocl := tc⦈) ∧
     sstep u0 p {} u"

lemma lr_restore:
  assumes rep: "solver_rep u0 p (cs⦇seen := sn, stk := st, tocl := tc⦈)" and nf: "¬ failed cs"
    and nvb: "nv cs < 1073741823" and len: "length sn = nv cs" and tp: "unat tp ≤ length tc"
    and vl: "∀l∈set (drop (unat tp) tc). 0 ≤ l ∧ lit_var l < nv cs"
  shows "whileLoop (λj s. j < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))))
           (lr_rbody p) tp ∙ u0
         ⦃λr u. (∃j. r = Result j) ∧
                solver_rep u p (cs⦇seen := clear_marks (drop (unat tp) tc) sn, stk := st, tocl := tc⦈) ∧
                sstep u0 p {} u⦄"
proof (rule runs_to_whileLoop_exn'[where I="λr u. ∃j. r = Result j ∧ rr_inv u0 p cs sn st tc tp j u" and
         R="measure (λ(j, u). length tc - unat j)"])
  fix j u
  assume I: "∃j'. Result j = Result j' ∧ rr_inv u0 p cs sn st tc tp j' u"
    and C: "j < MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])))"
  let ?k = "unat j - unat tp"
  let ?sn = "clear_marks (take ?k (drop (unat tp) tc)) sn"
  have tj: "unat tp ≤ unat j" and jl: "unat j ≤ length tc"
    and ru: "solver_rep u p (cs⦇seen := ?sn, stk := st, tocl := tc⦈)" and st: "sstep u0 p {} u"
    using I by (auto simp: rr_inv_def)
  have lt: "unat j < length tc"
    using C bcp_ivec_read[OF ru, of 0 IToclear] int.rep_len[OF solver_rep_ivec_rep[OF ru, of IToclear, THEN conjunct1]]
    by (simp add: word_less_nat_alt)
  let ?l = "tc ! unat j"
  have ld: "?l = drop (unat tp) tc ! ?k" using tj lt by simp
  have kk: "?k < length (drop (unat tp) tc)" using tj lt by simp
  have lin: "?l ∈ set (drop (unat tp) tc)" using nth_mem[OF kk] ld by simp
  have lv: "0 ≤ ?l" "lit_var ?l < nv cs" using vl lin by blast+
  have lb: "?l < 2147483648" by (rule valid_lit_small[OF lv nvb])
  have AV: "⋀Q. Q (Result (?l div 2)) u ⟹ analysis_var' p ?l ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF ru]) (use nf lv lb in simp_all)
  note R = bcp_ivec_read[OF ru, of "unat j" IToclear]
  have rv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))) +⇩p uint j))"
    "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))) +⇩p uint j))) = ?l"
    unfolding uint_nat using R lt by simp_all
  have k0: "0 ≤ ?l div 2" "nat (?l div 2) < length (iget ISeen (cs⦇seen := ?sn, stk := st, tocl := tc⦈))"
    using lv len by (simp_all add: lit_var_def)
  note W = solver_rep_ivec_set[OF ru k0, of 0]
  have i1: "unat (j + 1) = Suc (unat j)"
    using unat_suc_64[OF lt, of "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IToclear))"]
      int.rep_len[OF solver_rep_ivec_rep[OF ru, of IToclear, THEN conjunct1]] by simp
  have nsn: "?sn[lit_var ?l := 0] = clear_marks (take (unat (j + 1) - unat tp) (drop (unat tp) tc)) sn"
  proof -
    have "unat (j + 1) - unat tp = Suc ?k" using i1 tj by simp
    then show ?thesis using fold_take_Suc[OF kk, of "λl s. s[lit_var l := 0]" sn] ld
      by (simp add: clear_marks_def)
  qed
  show "lr_rbody p j ∙ u ⦃λr t. (∃j'. r = Result j' ∧ rr_inv u0 p cs sn st tc tp j' t) ∧
          (∀b. r = Result b ⟶ ((b, t), j, u) ∈ measure (λ(j, u). length tc - unat j))⦄"
    unfolding lr_rbody_def
    supply AV[runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all only: rv)
    apply runs_to_vcg
    using rv nf lv W nsn i1 tj lt sstep_trans[OF st W[THEN conjunct2, THEN conjunct2]]
    apply (simp_all add: rr_inv_def lit_var_def)
    using W[THEN conjunct2, THEN conjunct1] nsn by (simp add: comp_def lit_var_def)
next
  fix j u
  assume I: "∃j'. Result j = Result j' ∧ rr_inv u0 p cs sn st tc tp j' u"
    and C: "¬ j < MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])))"
  have tj: "unat tp ≤ unat j" and jl: "unat j ≤ length tc"
    and ru: "solver_rep u p (cs⦇seen := clear_marks (take (unat j - unat tp) (drop (unat tp) tc)) sn, stk := st, tocl := tc⦈)"
    and st: "sstep u0 p {} u"
    using I by (auto simp: rr_inv_def)
  have "length tc ≤ unat j"
    using C int.rep_len[OF solver_rep_ivec_rep[OF ru, of IToclear, THEN conjunct1]] by (simp add: word_less_nat_alt)
  then have "unat j = length tc" using jl by simp
  then show "(∃j'. Result j = Result j') ∧
      solver_rep u p (cs⦇seen := clear_marks (drop (unat tp) tc) sn, stk := st, tocl := tc⦈) ∧ sstep u0 p {} u"
    using ru st by simp
qed (use rep tp in ‹auto simp: rr_inv_def clear_marks_def›)

subsection ‹The clause loop (lines 65-86)›

lemma wf7_nf: "wf_except_W7 cs ⟹ ¬ failed cs"
  using wf7D(1) by (simp add: W0_def)

lemma wf7_nv: "wf_except_W7 cs ⟹ nv cs < 1073741823"
  using wf7D(1) by (simp add: W0_def ms_int_max_def)

lemma wf7_arena: "wf_except_W7 cs ⟹ arena_wf (ar cs)"
  using wf7D(6) by (simp add: W5_def)

lemma db_arefs: "wf_except_W7 cs ⟹ r ∈ db_refs cs ⟹ r ∈ arefs (ar cs)"
  using W5_alive[OF wf7D(6)] by (auto simp: alive_def)

lemma w32_eq0: "((w::32 word) = 0) ⟷ sint w = 0"
  using word_sint.Rep_inject[of w 0] by simp

definition li_inv :: "cst ⇒ lit ⇒ int list ⇒ lit list ⇒ var ⇒ int list ⇒ lit list ⇒ lifted_globals ⇒
                      MsSolver_C ptr ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "li_inv cs q sn0 tc0 v snE stE s0 p i u ⟷
     (∃sn st tc. red_inner cs q sn0 tc0 v (unat i) sn st tc ∧
        solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ∧
        (∀l∈set (drop (length tc0) tc). 0 ≤ l) ∧
        (∃ns. st = stE @ ns ∧ card (seen_set sn) = card (seen_set snE) + length ns)) ∧
     sstep s0 p {} u ∧ heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"

definition li_post where
  "li_post cs q sn0 tc0 snE stE s0 p out r u ⟷
     ((∃i::64 word. r = Result i) ∧
      (∃sn st tc. red_inv cs q sn0 tc0 {} sn st tc ∧ solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ∧
        (∀l∈set (drop (length tc0) tc). 0 ≤ l) ∧
        (∃ns. st = stE @ ns ∧ card (seen_set sn) = card (seen_set snE) + length ns)) ∧
      sstep s0 p {} u ∧ heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)) ∨
     (r = Exn (0::8 word) ∧ Dead u p ∧ sstep s0 p {} u) ∨
     (r = Exn 1 ∧ (∃st. solver_rep u p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)) ∧
      sstep s0 p (ptr_span (out::8 word ptr)) u ∧ heap_w8 u out = 0)"

lemma lr_inner:
  assumes rep0: "solver_rep s0 p (cs⦇seen := snE, stk := stE, tocl := tcE⦈)"
    and inn0: "red_inner cs q sn0 tc0 v 1 snE stE tcE" and nn0: "∀l∈set (drop (length tc0) tcE). 0 ≤ l"
    and cdef: "c = cpt s0 (sar p) (ar cs) (rsn cs ! v)" and tp: "unat tp = length tc0"
    and ol: "xloc s0 p (ptr_span out)" and vo: "IS_VALID(8 word) s0 out"
  shows "whileLoop (λi s. i < MsIntVec_C.size_C (literals_C (heap_MsClause_C s c)))
           (lr_ibody p c al out tp) 1 ∙ s0 ⦃li_post cs q sn0 tc0 snE stE s0 p out⦄"
proof -
  have wf7: "wf_except_W7 cs" using red_invD(1)[OF red_innerD(1)[OF inn0]] .
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7] and wfa = wf7_arena[OF wf7]
  let ?r = "rsn cs ! v"
  note N0 = red_innerD[OF inn0]
  have rdb: "?r ∈ db_refs cs"
  proof -
    note W = wf7D[OF wf7]
    let ?t = "trail cs ! tpos cs v"
    have t: "?t ∈ set (trail cs)" "lit_var ?t = v" using tpos_props[OF W(2) N0(3)] by auto
    have "rsn cs ! lit_var ?t ≠ cref_undef" using N0(4) t(2) by simp
    from W4_reason(1)[OF W(2,5,6) t(1) this] show ?thesis using t(2) by simp
  qed
  have CR: "⋀u sn st tc. solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ⟹
              heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p) ⟹ clause_rep u c (cl cs ?r)"
  proof -
    fix u sn st tc
    assume ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"
    have cu: "cpt u (sar p) (ar cs) ?r = c" using ae cdef by (simp add: cpt_def)
    have rin: "?r ∈ arefs (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using db_arefs[OF wf7 rdb] by simp
    have wfa': "arena_wf (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using wfa by simp
    show "clause_rep u c (cl cs ?r)" using clause_ptr(1)[OF ru wfa' rin] cu by (simp add: cl_def)
  qed
  have SZ: "⋀u sn st tc. solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ⟹
              heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p) ⟹
              unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))) = length (clits cs ?r)"
    using clause_size_read[OF CR] by (simp add: clits_def)
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (∀i. r = Result i ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i u) ∧
                  (∀e. r = Exn e ⟶ li_post cs q sn0 tc0 snE stE s0 p out r u)" and
         R="measure (λ(i, u). length (clits cs ?r) - unat i)"])
    fix i u
    assume I: "(∀i'. Result i = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' u) ∧
               (∀e. Result i = Exn e ⟶ li_post cs q sn0 tc0 snE stE s0 p out (Result i) u)"
      and C: "i < MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
    obtain sn st tc ns where inn: "red_inner cs q sn0 tc0 v (unat i) sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l" and sts: "st = stE @ ns"
      and cd: "card (seen_set sn) = card (seen_set snE) + length ns"
      and st: "sstep s0 p {} u" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"
      using I by (auto simp: li_inv_def)
    note N = red_innerD[OF inn]
    note IV = red_invD[OF N(1)]
    have cu: "cpt u (sar p) (ar cs) ?r = c" using ae cdef by (simp add: cpt_def)
    have i1: "1 ≤ unat i" using N(5) .
    have wfa': "arena_wf (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using wfa by simp
    show "lr_ibody p c al out tp i ∙ u ⦃λr t. ((∀i'. r = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' t) ∧
            (∀e. r = Exn e ⟶ li_post cs q sn0 tc0 snE stE s0 p out r t)) ∧
            (∀b. r = Result b ⟶ ((b, t), i, u) ∈ measure (λ(i, u). length (clits cs ?r) - unat i))⦄"
    proof (cases "unat i < length (clits cs ?r)")
      case False
      have "False" using C SZ[OF ru ae] False by (simp add: word_less_nat_alt)
      then show ?thesis ..
    next
      case jl: True
      note L = red_lit[OF inn jl]
      have rin: "?r ∈ arefs (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using db_arefs[OF wf7 L(3)] by simp
      have cr: "clause_rep u c (cl cs ?r)" by (rule CR[OF ru ae])
      let ?l = "clits cs ?r ! unat i"
      let ?w = "lit_var ?l"
      have l0: "0 ≤ ?l" using false_valid[OF wf7D(2)[OF wf7] L(1)] by simp
      have lb: "?l < 2147483648" by (rule valid_lit_small[OF l0 L(2) nvb])
      have kw: "?l div 2 = int ?w" by (rule lit_div2[OF l0])
      have AV: "⋀Q. Q (Result (?l div 2)) u ⟹ analysis_var' p ?l ∙ u ⦃Q⦄"
        by (rule analysis_var_vcg[OF ru]) (use nf L(2) l0 lb in simp_all)
      note CL = clause_lit_read[OF cr, of "unat i"]
      have rl: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint i))"
        "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint i))) = ?l"
        unfolding uint_nat using CL jl by (simp_all add: clits_def)
      have wl: "?w < length sn" "?w < length (lvl cs)" "?w < length (rsn cs)"
        using IV(3) L(2) wf7D(1)[OF wf7] by (simp_all add: W0_def)
      note SR = bcp_ivec_read[OF ru, of ?w ISeen] and LR = bcp_ivec_read[OF ru, of ?w ILevels]
        and RR = cvec_read[OF ru, of ?w CReasons]
      have rd: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)))"
        "(heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2))) = 0) = (sn ! ?w = 0)"
        "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))"
        "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))) = lvl cs ! ?w"
        "IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (?l div 2))"
        "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (?l div 2)) = rsn cs ! ?w"
        using SR LR RR wl unfolding kw by (simp_all add: w32_eq0)
      have k0: "0 ≤ ?l div 2" "nat (?l div 2) < length (lvl cs)" "nat (?l div 2) < length (seen (cs⦇seen := sn, stk := st, tocl := tc⦈))"
        using kw wl by simp_all
      have AL: "⋀Q. ∀x. Q (Result x) u ⟹ gets_the (analysis_abstract_level' p (?l div 2)) ∙ u ⦃Q⦄"
        by (rule abs_level_vcg[OF ru k0(1)]) (use k0 in simp_all)
      note W1 = seen_set_ar[OF ru k0(1) k0(3), of 1]
      have nw: "nat (?l div 2) = ?w" using kw by simp
      have r1: "solver_rep (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u) p
                  (cs⦇seen := sn[?w := 1], stk := st, tocl := tc⦈)"
        using W1 nw by simp
      have st1: "sstep s0 p {} (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u)"
        using sstep_trans[OF st W1[THEN conjunct2, THEN conjunct2, THEN conjunct1]] by simp
      have ae1: "heap_MsArena_C (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u) (sar p) =
                 heap_MsArena_C s0 (sar p)" using W1 ae by simp
      have lr: "- 2147483648 ≤ ?l" "?l < 2147483648" using l0 lb by simp_all
      note P1 = push_ar[OF r1, of IStack, simplified, OF lr]
      have szl: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))) = length (clits cs ?r)"
        using clause_size_read[OF cr] by (simp add: clits_def)
      have i1: "unat (i + 1) = Suc (unat i)" using unat_suc_64[OF jl, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"] szl by simp
      have M: "length (clits cs ?r) - unat (i + 1) < length (clits cs ?r) - unat i" using i1 jl by simp
      have skip: "¬ (sn ! ?w = 0 ∧ 0 < lvl cs ! ?w) ⟹ li_inv cs q sn0 tc0 v snE stE s0 p (i + 1) u"
        using red_skip[OF inn jl] ru nn sts cd st ae i1 unfolding li_inv_def by auto
      have tpl: "unat tp ≤ length tc" using tp IV(7) by simp
      have vl: "∀l∈set (drop (unat tp) tc). 0 ≤ l ∧ lit_var l < nv cs" using nn IV(9) tp by simp
      note LRS = lr_restore[OF ru nf nvb IV(3) tpl vl, folded heap_MsSolver_C_comp_reads(10)]
      show ?thesis
        unfolding lr_ibody_def
        supply AV[runs_to_vcg] AL[runs_to_vcg] runs_to_weaken[OF P1, runs_to_vcg]
          solver_fail'_after[OF r1 st1, runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all only: rl)
        subgoal using cr by (simp add: clause_rep_def)
        apply runs_to_vcg
        subgoal using l0 by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal premises P for x t
        proof -
          have c1: "sn ! ?w = 0" "0 < lvl cs ! ?w" "rsn cs ! ?w ≠ cref_undef"
            using P(2,3,4) rd by (simp_all add: cref_undef_def)
          have rt: "solver_rep t p (cs⦇seen := sn[?w := 1], stk := st @ [?l], tocl := tc⦈)"
            using P(6) by (simp add: comp_def)
          have st2: "sstep s0 p {} t" by (rule sstep_trans[OF st1 P(7)])
          have ae2: "heap_MsArena_C t (sar p) = heap_MsArena_C s0 (sar p)" using P(8) ae1 by simp
          note P2 = push_ar[OF rt, of IToclear, simplified, OF lr]
          have RP: "red_inner cs q sn0 tc0 v (Suc (unat i)) (sn[?w := 1]) (st @ [?l]) (tc @ [?l])"
            by (rule red_push[OF inn jl c1])
          have ns: "?w ∉ seen_set sn" using c1(1) seen_set_iff[OF wl(1)] by simp
          have cd': "card (seen_set (sn[?w := 1])) = card (seen_set snE) + length (ns @ [?l])"
            using cd ns seen_set_upd1[OF wl(1)] finite_subset[OF _ finite_lessThan, of "seen_set sn" "length sn"]
              seen_set_lt[of _ sn] by (auto simp: subset_iff)
          have nn': "∀l∈set (drop (length tc0) (tc @ [?l])). 0 ≤ l" using nn l0 IV(7) by simp
          show ?thesis
            supply runs_to_weaken[OF P2, runs_to_vcg] solver_fail'_after[OF rt st2, runs_to_vcg]
            apply runs_to_vcg
            subgoal premises Q for t2
            proof -
              have rt2: "solver_rep t2 p (cs⦇seen := sn[?w := 1], stk := st @ [?l], tocl := tc @ [?l]⦈)"
                using Q(1) by (simp add: comp_def)
              have "cpt t2 (sar p) (ar cs) ?r = c" using Q(3) ae2 cdef by (simp add: cpt_def)
              then show ?thesis using clause_ptr(3)[OF rt2, of ?r] wfa rin by simp
            qed
            subgoal premises Q for t2
            proof -
              have rt2: "solver_rep t2 p (cs⦇seen := sn[?w := 1], stk := st @ [?l], tocl := tc @ [?l]⦈)"
                using Q(1) by (simp add: comp_def)
              have e: "∃ns'. st @ [?l] = stE @ ns' ∧ card (seen_set (sn[?w := 1])) = card (seen_set snE) + length ns'"
                using sts cd' by (intro exI[of _ "ns @ [?l]"]) simp
              have A: "∃sn' st' tc'. red_inner cs q sn0 tc0 v (Suc (unat i)) sn' st' tc' ∧
                  solver_rep t2 p (cs⦇seen := sn', stk := st', tocl := tc'⦈) ∧
                  (∀l∈set (drop (length tc0) tc'). 0 ≤ l) ∧
                  (∃ns. st' = stE @ ns ∧ card (seen_set sn') = card (seen_set snE) + length ns)"
                by (rule exI[of _ "sn[?w := 1]"], rule exI[of _ "st @ [?l]"], rule exI[of _ "tc @ [?l]"])
                   (use RP rt2 nn' e in blast)
              have B: "sstep s0 p {} t2" using sstep_trans[OF st2] Q by blast
              have C: "heap_MsArena_C t2 (sar p) = heap_MsArena_C s0 (sar p)" using Q ae2 by simp
              show ?thesis unfolding li_inv_def i1 using A B C by blast
            qed
            subgoal using M by simp
            subgoal by (auto simp: li_post_def)
            done
        qed
        subgoal by (simp add: li_post_def)
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal
          apply (rule runs_to_weaken[OF LRS])
          subgoal premises R for r t
          proof -
            obtain j where rj: "r = Result j" using R by blast
            have rr: "solver_rep t p (cs⦇seen := sn0, stk := st, tocl := tc⦈)"
              using R red_restore(1)[OF N(1)] tp by simp
            have stt: "sstep s0 p {} t" using sstep_trans[OF st] R by blast
            note SW = solver_rep_ivec_size_write[OF rr, of IToclear tp, simplified, OF tpl]
            have tk: "take (unat tp) tc = tc0" using red_restore(2)[OF N(1)] tp by simp
            let ?t1 = "heap_MsSolver_C_map p (λ_. analyze_toclear_C_update (MsIntVec_C.size_C_update (λa. tp)) (heap_MsSolver_C t p)) t"
            have r1': "solver_rep ?t1 p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)" using SW tk by (simp add: comp_def)
            have st1': "sstep s0 p {} ?t1" using sstep_trans[OF stt] SW by blast
            note OW = out_write[OF r1' st1' ol vo, of 0]
            show ?thesis
              apply (simp add: rj)
              apply runs_to_vcg
              using solver_rep_valid[OF rr] OW by (auto simp: li_post_def)
          qed
          done
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal
          apply (rule runs_to_weaken[OF LRS])
          subgoal premises R for r t
          proof -
            obtain j where rj: "r = Result j" using R by blast
            have rr: "solver_rep t p (cs⦇seen := sn0, stk := st, tocl := tc⦈)"
              using R red_restore(1)[OF N(1)] tp by simp
            have stt: "sstep s0 p {} t" using sstep_trans[OF st] R by blast
            note SW = solver_rep_ivec_size_write[OF rr, of IToclear tp, simplified, OF tpl]
            have tk: "take (unat tp) tc = tc0" using red_restore(2)[OF N(1)] tp by simp
            let ?t1 = "heap_MsSolver_C_map p (λ_. analyze_toclear_C_update (MsIntVec_C.size_C_update (λa. tp)) (heap_MsSolver_C t p)) t"
            have r1': "solver_rep ?t1 p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)" using SW tk by (simp add: comp_def)
            have st1': "sstep s0 p {} ?t1" using sstep_trans[OF stt] SW by blast
            note OW = out_write[OF r1' st1' ol vo, of 0]
            show ?thesis
              apply (simp add: rj)
              apply runs_to_vcg
              using solver_rep_valid[OF rr] OW by (auto simp: li_post_def)
          qed
          done
        subgoal using cr by (simp add: clause_rep_def)
        subgoal using skip rd by simp
        subgoal using M by simp
        subgoal using cr by (simp add: clause_rep_def)
        subgoal using skip rd by simp
        subgoal using M by simp
        done
    qed
  next
    fix i u
    assume I: "(∀i'. Result i = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' u) ∧
               (∀e. Result i = Exn e ⟶ li_post cs q sn0 tc0 snE stE s0 p out (Result i) u)"
      and C: "¬ i < MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
    obtain sn st tc ns where inn: "red_inner cs q sn0 tc0 v (unat i) sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l" and sts: "st = stE @ ns"
      and cd: "card (seen_set sn) = card (seen_set snE) + length ns"
      and st: "sstep s0 p {} u" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"
      using I by (auto simp: li_inv_def)
    have "unat i = length (clits cs ?r)"
      using C SZ[OF ru ae] red_innerD(6)[OF inn] by (simp add: word_less_nat_alt)
    then have RD: "red_inv cs q sn0 tc0 {} sn st tc" using red_done inn by simp
    show "li_post cs q sn0 tc0 snE stE s0 p out (Result i) u"
      unfolding li_post_def using RD ru nn sts cd st ae by blast
  next
    fix e u
    show "(∀i'. Exn e = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' u) ∧
          (∀ea. Exn e = Exn ea ⟶ li_post cs q sn0 tc0 snE stE s0 p out (Exn e) u) ⟹
          li_post cs q sn0 tc0 snE stE s0 p out (Exn e) u" by simp
  next
    show "wf (measure (λ(i, u). length (clits cs ?r) - unat i))" by simp
  next
    have "li_inv cs q sn0 tc0 v snE stE s0 p 1 s0"
      unfolding li_inv_def
      apply (intro conjI)
       apply (rule exI[of _ snE], rule exI[of _ stE], rule exI[of _ tcE])
      using inn0 rep0 nn0 by simp_all
    then show "(∀i'. Result (1::64 word) = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' s0) ∧
          (∀e. Result (1::64 word) = Exn e ⟶ li_post cs q sn0 tc0 snE stE s0 p out (Result 1) s0)" by simp
  qed
qed

subsection ‹The stack loop (lines 57-87)›

definition lo_inv :: "cst ⇒ lit ⇒ int list ⇒ lit list ⇒ lifted_globals ⇒ MsSolver_C ptr ⇒ lifted_globals ⇒ bool" where
  "lo_inv cs q sn0 tc0 s1 p u ⟷
     (∃sn st tc. red_inv cs q sn0 tc0 {} sn st tc ∧ solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ∧
        (∀l∈set (drop (length tc0) tc). 0 ≤ l)) ∧ sstep s1 p {} u"

definition lo_post where
  "lo_post cs q sn0 tc0 s1 p out r u ⟷
     (r = Result () ∧ (∃sn tc. red_inv cs q sn0 tc0 {} sn [] tc ∧ solver_rep u p (cs⦇seen := sn, stk := [], tocl := tc⦈)) ∧
      sstep s1 p {} u) ∨
     (r = Exn (0::8 word) ∧ Dead u p ∧ sstep s1 p {} u) ∨
     (r = Exn 1 ∧ (∃st. solver_rep u p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)) ∧
      sstep s1 p (ptr_span (out::8 word ptr)) u ∧ heap_w8 u out = 0)"

definition lo_mu :: "nat ⇒ MsSolver_C ptr ⇒ lifted_globals ⇒ nat" where
  "lo_mu n p u = 2 * (n - card (seen_set (THE xs. irep u (ivp p ISeen) xs))) + length (THE xs. irep u (ivp p IStack) xs)"

lemma lo_mu_rep: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ⟹ lo_mu n p u = 2 * (n - card (seen_set sn)) + length st"
  using ivec_the[of u p "cs⦇seen := sn, stk := st, tocl := tc⦈" ISeen] ivec_the[of u p "cs⦇seen := sn, stk := st, tocl := tc⦈" IStack]
  by (simp add: lo_mu_def)

lemma card_seen_le: "card (seen_set sn) ≤ length sn"
  using card_mono[of "{..<length sn}" "seen_set sn"] seen_set_lt[of _ sn] by auto

lemma lr_outer:
  assumes rep1: "solver_rep s1 p (cs⦇seen := sn1, stk := st1, tocl := tc1⦈)"
    and inv1: "red_inv cs q sn0 tc0 {} sn1 st1 tc1" and nn1: "∀l∈set (drop (length tc0) tc1). 0 ≤ l"
    and tp: "unat tp = length tc0" and ol: "xloc s1 p (ptr_span out)" and vo: "IS_VALID(8 word) s1 out"
  shows "whileLoop (λret s. 0 < MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C s p)))
           (lr_obody p al out tp) () ∙ s1 ⦃lo_post cs q sn0 tc0 s1 p out⦄"
proof -
  have wf7: "wf_except_W7 cs" using red_invD(1)[OF inv1] .
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7] and wfa = wf7_arena[OF wf7]
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (r = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧ (∀e. r = Exn e ⟶ lo_post cs q sn0 tc0 s1 p out r u)" and
         R="measure (λ(_, u). lo_mu (nv cs) p u)"])
    fix a u
    assume I: "(Result a = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧
               (∀e. Result a = Exn e ⟶ lo_post cs q sn0 tc0 s1 p out (Result a) u)"
      and C: "0 < MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C u p))"
    obtain sn st tc where inv: "red_inv cs q sn0 tc0 {} sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l" and st: "sstep s1 p {} u"
      using I by (auto simp: lo_inv_def)
    note IV = red_invD[OF inv]
    have szs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack))) = length st"
      using int.rep_len[OF solver_rep_ivec_rep[OF ru, of IStack, THEN conjunct1]] by simp
    have z: "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) ≠ 0" using C by (simp add: word_gt_0)
    have ne: "st ≠ []" using z szs by (cases st) (auto simp: unat_eq_zero)
    obtain st0 e where se: "st = st0 @ [e]" using ne by (metis append_butlast_last_id)
    note RP = red_pop[OF inv[unfolded se]]
    have ef: "false_lit cs e" "0 < lv cs (lit_var e)" "rsn cs ! lit_var e ≠ cref_undef"
      using IV(11) se by auto
    have e0: "0 ≤ e" "lit_var e < nv cs" using false_valid[OF wf7D(2)[OF wf7] ef(1)] by simp_all
    have eb: "e < 2147483648" by (rule valid_lit_small[OF e0 nvb])
    have AV: "⋀Q. Q (Result (e div 2)) u ⟹ analysis_var' p e ∙ u ⦃Q⦄"
      by (rule analysis_var_vcg[OF ru]) (use nf e0 eb in simp_all)
    let ?w = "lit_var e" let ?r = "rsn cs ! lit_var e"
    have kw: "e div 2 = int ?w" by (rule lit_div2[OF e0(1)])
    have wl: "?w < length (rsn cs)" using e0 wf7D(1)[OF wf7] by (simp add: W0_def)
    note RR = cvec_read[OF ru, of ?w CReasons]
    have rr: "IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (e div 2))"
      "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (e div 2)) = ?r"
      using RR wl unfolding kw by simp_all
    have wfa': "arena_wf (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using wfa by simp
    have rin: "?r ∈ arefs (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using db_arefs[OF wf7 RP(3)] by simp
    note cp = clause_ptr[OF ru wfa' rin]
    have k1: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) - 1) = length st0"
      using szs se ne C by (simp add: unat_minus_one)
    note TR = bcp_ivec_read[OF ru, of "length st0" IStack]
    have tr: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) +⇩p
               uint (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) - 1)))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) +⇩p
               uint (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) - 1)))) = e"
      unfolding uint_nat using TR k1 se by simp_all
    show "lr_obody p al out tp a ∙ u ⦃λr t. ((r = Result () ⟶ lo_inv cs q sn0 tc0 s1 p t) ∧
            (∀e. r = Exn e ⟶ lo_post cs q sn0 tc0 s1 p out r t)) ∧
            (∀b. r = Result b ⟶ ((b, t), a, u) ∈ measure (λ(_, u). lo_mu (nv cs) p u))⦄"
      unfolding lr_obody_def
      supply AV[runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: tr)
      subgoal using solver_rep_valid[OF ru] by simp
      supply arena_get_const_vcg[OF ru wfa', runs_to_vcg]
      apply runs_to_vcg
      using rr rin cp(2) ef(3) solver_rep_valid[OF ru] apply (simp_all add: cref_undef_def)
      subgoal using e0 by simp
      subgoal using cp(3) by simp
      subgoal
      proof -
        let ?k = "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) - 1"
        let ?u2 = "heap_MsSolver_C_map p (λ_. analyze_stack_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsSolver_C u p)) u"
        have e1: "MsIntVec_C.size_C_update (λa. a - 1) (heap_MsIntVec_C u (ivp p IStack)) =
                  MsIntVec_C.size_C_update (λ_. ?k) (heap_MsIntVec_C u (ivp p IStack))"
          by (cases "heap_MsIntVec_C u (ivp p IStack)") simp
        have u2: "?u2 = heap_MsSolver_C_map p (λ_. isfld IStack (MsIntVec_C.size_C_update (λ_. ?k)) (heap_MsSolver_C u p)) u"
          using solver_map_ivec[of p IStack "MsIntVec_C.size_C_update (λa. a - 1)" u]
                solver_map_ivec[of p IStack "MsIntVec_C.size_C_update (λ_. ?k)" u] e1 by simp
        have kl: "unat ?k ≤ length st" using k1 se by simp
        have SW: "solver_rep (heap_MsSolver_C_map p (λ_. isfld IStack (MsIntVec_C.size_C_update (λ_. ?k)) (heap_MsSolver_C u p)) u) p
                    (iupd IStack (take (unat ?k)) (cs⦇seen := sn, stk := st, tocl := tc⦈)) ∧
                  sstep u p {} (heap_MsSolver_C_map p (λ_. isfld IStack (MsIntVec_C.size_C_update (λ_. ?k)) (heap_MsSolver_C u p)) u)"
          by (rule solver_rep_ivec_size_write[OF ru]) (use kl in simp_all)
        have r2: "solver_rep ?u2 p (cs⦇seen := sn, stk := st0, tocl := tc⦈)"
          using SW k1 se unfolding u2 by (simp add: comp_def)
        have st2: "sstep s1 p {} ?u2" unfolding u2 by (rule sstep_trans[OF st SW[THEN conjunct2]])
        have ae2: "heap_MsArena_C ?u2 (sar p) = heap_MsArena_C u (sar p)"
          unfolding u2 solver_map_ivec by (simp add: heap_MsArena_C_def)
        have cd: "cpt u (sar p) (ar cs) ?r = cpt ?u2 (sar p) (ar cs) ?r" using ae2 by (simp add: cpt_def)
        note OW = out_write[OF r2 st2 ol vo, of 0]
        note LI = lr_inner[OF r2 RP(1) nn cd tp OW[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] OW[THEN conjunct1], of al]
        show ?thesis
          apply (rule runs_to_weaken[OF LI])
          subgoal premises P for r t
            using P unfolding li_post_def
          proof (elim disjE conjE exE)
            fix i sn' st' tc' ns
            assume rr: "r = Result i" and inv': "red_inv cs q sn0 tc0 {} sn' st' tc'"
              and rt: "solver_rep t p (cs⦇seen := sn', stk := st', tocl := tc'⦈)"
              and nn': "∀l∈set (drop (length tc0) tc'). 0 ≤ l" and sts: "st' = st0 @ ns"
              and cd': "card (seen_set sn') = card (seen_set sn) + length ns"
              and stt: "sstep ?u2 p {} t"
            have l': "length sn' = nv cs" using red_invD(3)[OF inv'] .
            have cle: "card (seen_set sn') ≤ nv cs" using card_seen_le[of sn'] l' by simp
            have mu: "lo_mu (nv cs) p t < lo_mu (nv cs) p u"
              using lo_mu_rep[OF rt, of "nv cs"] lo_mu_rep[OF ru, of "nv cs"] cd' cle sts se by simp
            have li: "lo_inv cs q sn0 tc0 s1 p t"
              unfolding lo_inv_def using inv' rt nn' sstep_trans[OF st2 stt] by blast
            show ?thesis
              apply (simp add: rr)
              apply runs_to_vcg
              using solver_rep_valid[OF rt] li mu by simp_all
          next
            assume "r = Exn 0" "Dead t p" "sstep ?u2 p {} t"
            then show ?thesis using sstep_trans[OF st2] by (simp add: lo_post_def)
          next
            fix st'
            assume "r = Exn 1" "solver_rep t p (cs⦇seen := sn0, stk := st', tocl := tc0⦈)"
              "sstep ?u2 p (ptr_span out) t" "heap_w8 t out = 0"
            then show ?thesis using sstep_trans[OF st2] by (auto simp: lo_post_def)
          qed
          done
      qed
      done
  next
    fix a u
    assume I: "(Result a = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧
               (∀e. Result a = Exn e ⟶ lo_post cs q sn0 tc0 s1 p out (Result a) u)"
      and C: "¬ 0 < MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C u p))"
    obtain sn st tc where inv: "red_inv cs q sn0 tc0 {} sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)" and st: "sstep s1 p {} u"
      using I by (auto simp: lo_inv_def)
    have z: "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) = 0" using C by (simp add: word_gt_0)
    have "st = []"
      using z int.rep_len[OF solver_rep_ivec_rep[OF ru, of IStack, THEN conjunct1]] by simp
    then show "lo_post cs q sn0 tc0 s1 p out (Result a) u"
      using inv ru st by (auto simp: lo_post_def)
  next
    fix e u
    show "(Exn e = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧ (∀ea. Exn e = Exn ea ⟶ lo_post cs q sn0 tc0 s1 p out (Exn e) u) ⟹
          lo_post cs q sn0 tc0 s1 p out (Exn e) u" by simp
  qed (use rep1 inv1 nn1 in ‹auto simp: lo_inv_def›)
qed

subsection ‹The whole function›

text ‹Stated for a logical state ‹cs› (Analyze_Steps) and the current marks
  ‹sn›, toclear ‹tc› and stack ‹st›; the precondition is ‹red_inv› at entry
  (‹red_init›, ‹min_red_pre›).›
lemma ms_solver_lit_redundant'_spec:
  assumes rep: "solver_rep s p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
    and red: "red_inv cs (lit_of l) sn tc {} sn [lit_of l] tc"
    and ol: "xloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_lit_redundant' p l al out ∙ s ⦃λr t.
     (r = Result 1 ∧ heap_w8 t out = 1 ∧ sstep s p (ptr_span out) t ∧
       (∃sn' tc'. red_inv cs (lit_of l) sn tc {} sn' [] tc' ∧
                  solver_rep t p (cs⦇seen := sn', stk := [], tocl := tc'⦈))) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ sstep s p (ptr_span out) t ∧
       (∃st'. solver_rep t p (cs⦇seen := sn, stk := st', tocl := tc⦈))) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p (ptr_span out) t)⦄"
proof -
  let ?q = "lit_of l"
  note IV = red_invD[OF red]
  have wf7: "wf_except_W7 cs" by (rule IV(1))
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7]
  have q: "false_lit cs ?q" using IV(11) by simp
  have q0: "0 ≤ ?q" "lit_var ?q < nv cs" using false_valid[OF wf7D(2)[OF wf7] q] by simp_all
  have qb: "?q < 2147483648" by (rule valid_lit_small[OF q0 nvb])
  have AV: "⋀Q. Q (Result (?q div 2)) s ⟹ analysis_var' p ?q ∙ s ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use nf q0 qb in simp_all)
  have inv1: "red_inv cs ?q sn tc {} sn [?q] tc" by (rule red)
  let ?s0 = "heap_MsSolver_C_map p (λ_. analyze_stack_C_update (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C s p)) s"
  have SW: "solver_rep ?s0 p (cs⦇seen := sn, stk := [], tocl := tc⦈) ∧ sstep s p {} ?s0"
    using solver_rep_ivec_size_write[OF rep, of IStack 0] by (simp add: comp_def)
  have r0: "solver_rep ?s0 p (cs⦇seen := sn, stk := [], tocl := tc⦈)" using SW by simp
  have st0: "sstep s p {} ?s0" using SW by simp
  have qr: "- (2^31) ≤ ?q" "?q < 2^31" using q0 qb by simp_all
  note PU = ms_vec_push'_solver[OF r0, of IStack, simplified, OF qr[simplified]]
  show ?thesis
    unfolding lr_fold
    supply AV[runs_to_vcg] runs_to_weaken[OF PU, runs_to_vcg] solver_fail'_after[OF r0 st0, runs_to_vcg]
    apply runs_to_vcg
    subgoal using q0 by simp
    subgoal using solver_rep_valid[OF rep] by simp
    subgoal premises P for t1
      using P by (auto dest: solver_rep_valid)
    subgoal premises P for t1
    proof -
      have r1: "solver_rep t1 p (cs⦇seen := sn, stk := [?q], tocl := tc⦈)" using P by (simp add: comp_def)
      have st1: "sstep s p {} t1" using P sstep_trans[OF st0] by blast
      have tp: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t1 (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])))) = length tc"
        using int.rep_len[OF solver_rep_ivec_rep[OF r1, of IToclear, THEN conjunct1]] by simp
      note OW0 = out_write[OF r1 st1 ol vo, of 0]
      have nn1: "∀l∈set (drop (length tc) tc). 0 ≤ l" by simp
      note LO = lr_outer[OF r1 inv1 nn1 tp OW0[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] OW0[THEN conjunct1]]
      show ?thesis
        apply (rule runs_to_weaken[OF LO])
        subgoal premises Q for r t
          using Q unfolding lo_post_def
        proof (elim disjE conjE exE)
          fix sn' tc'
          assume rr: "r = Result ()" and inv: "red_inv cs ?q sn tc {} sn' [] tc'"
            and rt: "solver_rep t p (cs⦇seen := sn', stk := [], tocl := tc'⦈)" and stt: "sstep t1 p {} t"
          have st2: "sstep s p {} t" by (rule sstep_trans[OF st1 stt])
          note OW = out_write[OF rt st2 ol vo, of 1]
          show ?thesis
            apply (simp add: rr)
            apply runs_to_vcg
            using OW inv by auto
        next
          assume "r = Exn 0" "Dead t p" "sstep t1 p {} t"
          then show ?thesis using sstep_mono[OF sstep_trans[OF st1], of "{}" t "ptr_span out"] by simp
        next
          fix st'
          assume "r = Exn 1" "solver_rep t p (cs⦇seen := sn, stk := st', tocl := tc⦈)"
            "sstep t1 p (ptr_span out) t" "heap_w8 t out = 0"
          then show ?thesis using sstep_trans[OF st1] by auto
        qed
        done
    qed
    subgoal premises P using P sstep_mono by blast
    done
qed

text ‹At the call of line 145 (‹ccmin_mode = 2›): success advances the
  minimisation invariant (‹min_redundant›), the restore path leaves marks and
  toclear unchanged.›
corollary ms_solver_lit_redundant'_min:
  assumes rep: "solver_rep s p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
    and inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and r: "rsn cs ! lit_var (Lc0 ! i) ≠ cref_undef" and lq: "lit_of l = Lc0 ! i"
    and ol: "xloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_lit_redundant' p l al out ∙ s ⦃λr t.
     (r = Result 1 ∧ heap_w8 t out = 1 ∧ sstep s p (ptr_span out) t ∧
       (∃sn' tc'. min_inv cs Lc0 sn' tc' (Suc i) kept ln ∧
                  solver_rep t p (cs⦇seen := sn', stk := [], tocl := tc'⦈))) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ sstep s p (ptr_span out) t ∧
       (∃st'. solver_rep t p (cs⦇seen := sn, stk := st', tocl := tc⦈))) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p (ptr_span out) t)⦄"
proof -
  have red: "red_inv cs (lit_of l) sn tc {} sn [lit_of l] tc" using min_red_pre[OF inv i r] lq by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_lit_redundant'_spec[OF rep red ol vo]])
    using min_redundant[OF inv i] lq by metis
qed

section ‹3.4.7 ‹ms_solver_analyze_final››

text ‹Loop bodies: reason marking (lines 223-228) and the trail scan
  (lines 213-231).›
definition af_mbody :: "MsSolver_C ptr ⇒ MsClause_C ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "af_mbody p clause = (λj. do {
       guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint j)));
       literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint j))));
       v ← liftE (analysis_var' p literal);
       when (v < 0) (throw 0);
       liftE (do {
           guard (λs. IS_VALID(MsSolver_C) s p);
           guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p v)));
           condition (λs. 0 < sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p v))))
             (do {
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p v)));
                modify (λs. heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p v) := 1)) s)
              })
             skip;
           return (j + 1)
         })
     })"

lemmas af_fold0 = ms_solver_analyze_final'_def[folded af_mbody_def]

definition af_obody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "af_obody p conflict = (λi. do {
       liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint (i - 1)))) });
       literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint (i - 1)))));
       x ← liftE (analysis_var' p literal);
       when (x < 0) (throw 0);
       liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p x))) });
       condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p x)) ≠ 0)
         (do {
            liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p x)) });
            reason ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p x));
            condition (λs. reason = 0xFFFFFFFF)
              (do {
                 liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p x))) });
                 root ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p x))) ≤ 0);
                 ret ← liftE (condition (λs. root)
                         (return (1::int))
                         (do {
                            y ← guard (λs. IS_VALID(MsSolver_C) s p);
                            guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint (i - 1))));
                            z ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint (i - 1)))) XOR 1);
                            ret'_Bool'1 ← ms_vec_push' conflict z;
                            return (if ret'_Bool'1 = 0 then 1 else 0)
                          }));
                 unless (ret = 0) (liftE (solver_fail' p) >>= throw)
               })
              (do {
                 clause ← gets_the (ms_arena_get_const' (sar p) reason);
                 when (clause = NULL) (liftE (solver_fail' p) >>= throw);
                 guard (λs. IS_VALID(MsClause_C) s clause);
                 j ← whileLoop (λj s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
                       (af_mbody p clause) 1;
                 skip
               });
            liftE (do {
                xa ← guard (λs. IS_VALID(MsSolver_C) s p);
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p x)));
                modify (λs. heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p x) := 0)) s)
              })
          })
         skip;
       return (i - 1)
     })"

lemmas af_fold = af_fold0[folded af_obody_def]

lemma upd_seen_confl [simp]: "cs⦇seen := a, confl := b, seen := c⦈ = cs⦇seen := c, confl := b⦈"
  by (cases cs) simp

lemma upd_confl_seen [simp]: "cs⦇confl := b, seen := c⦈ = cs⦇seen := c, confl := b⦈"
  by (cases cs) simp

lemma db_lit_valid: "W5 cs ⟹ r ∈ db_refs cs ⟹ l ∈ set (clits cs r) ⟹ 0 ≤ l ∧ lit_var l < nv cs"
  by (auto simp: W5_def valid_lit_def)

lemma db_len2: "W5 cs ⟹ r ∈ db_refs cs ⟹ 2 ≤ length (clits cs r)"
  by (auto simp: W5_def)

definition am_inv :: "cst ⇒ int list ⇒ lit list ⇒ 32 word ⇒ lifted_globals ⇒ MsSolver_C ptr ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "am_inv cs sn Cf r u0 p j u ⟷ 1 ≤ unat j ∧ unat j ≤ length (clits cs r) ∧
     solver_rep u p (cs⦇seen := mark_reason cs (take (unat j - 1) (tl (clits cs r))) sn, confl := Cf⦈) ∧
     sstep u0 p {} u ∧ heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"

lemma af_mark:
  assumes ru0: "solver_rep u0 p (cs⦇seen := sn, confl := Cf⦈)" and wf: "solver_wf cs"
    and rdb: "r ∈ db_refs cs" and cdef: "c = cpt u0 (sar p) (ar cs) r" and len: "length sn = nv cs"
  shows "whileLoop (λj s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) (af_mbody p c) 1 ∙ u0
     ⦃λres u. (∃j. res = Result j) ∧ solver_rep u p (cs⦇seen := mark_reason cs (tl (clits cs r)) sn, confl := Cf⦈) ∧
              sstep u0 p {} u⦄"
proof -
  note W = solver_wfD[OF wf]
  have nf: "¬ failed cs" by (rule wf_not_failed[OF wf])
  have nvb: "nv cs < 1073741823" by (rule wf_nv_small[OF wf])
  have wfa: "arena_wf (ar cs)" using W(6) by (simp add: W5_def)
  have rin: "r ∈ arefs (ar cs)" using W5_alive[OF W(6) rdb] by (simp add: alive_def)
  have CR: "⋀u X. solver_rep u p (cs⦇seen := X, confl := Cf⦈) ⟹ heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p) ⟹
              clause_rep u c (cl cs r)"
  proof -
    fix u X assume ru: "solver_rep u p (cs⦇seen := X, confl := Cf⦈)" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"
    have "cpt u (sar p) (ar cs) r = c" using ae cdef by (simp add: cpt_def)
    then show "clause_rep u c (cl cs r)" using clause_ptr(1)[OF ru, of r] wfa rin by (simp add: cl_def)
  qed
  have l2: "2 ≤ length (clits cs r)" by (rule db_len2[OF W(6) rdb])
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λres u. (∀j. res = Result j ⟶ am_inv cs sn Cf r u0 p j u) ∧ (∀e. res = Exn e ⟶ False)" and
         R="measure (λ(j, u). length (clits cs r) - unat j)"])
    fix j u
    assume I: "(∀j'. Result j = Result j' ⟶ am_inv cs sn Cf r u0 p j' u) ∧ (∀e. Result j = Exn e ⟶ False)"
      and C: "j < MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
    let ?sn = "mark_reason cs (take (unat j - 1) (tl (clits cs r))) sn"
    have j1: "1 ≤ unat j" and jl: "unat j ≤ length (clits cs r)"
      and ru: "solver_rep u p (cs⦇seen := ?sn, confl := Cf⦈)" and st: "sstep u0 p {} u"
      and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"
      using I by (auto simp: am_inv_def)
    note cr = CR[OF ru ae]
    have szl: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))) = length (clits cs r)"
      using clause_size_read[OF cr] by (simp add: clits_def)
    have lt: "unat j < length (clits cs r)" using C szl by (simp add: word_less_nat_alt)
    let ?l = "clits cs r ! unat j" let ?w = "lit_var (clits cs r ! unat j)"
    have lv: "0 ≤ ?l" "?w < nv cs" using db_lit_valid[OF W(6) rdb, of ?l] lt by auto
    have lb: "?l < 2147483648" by (rule valid_lit_small[OF lv nvb])
    have kw: "?l div 2 = int ?w" by (rule lit_div2[OF lv(1)])
    have AV: "⋀Q. Q (Result (?l div 2)) u ⟹ analysis_var' p ?l ∙ u ⦃Q⦄"
      by (rule analysis_var_vcg[OF ru]) (use nf lv lb in simp_all)
    note CL = clause_lit_read[OF cr, of "unat j"]
    have rl: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint j))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint j))) = ?l"
      unfolding uint_nat using CL lt by (simp_all add: clits_def)
    have wl: "?w < length (lvl cs)" "?w < length ?sn" using lv W(1) len by (simp_all add: W0_def)
    note LR = bcp_ivec_read[OF ru, of ?w ILevels]
    have rd: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))) = lvl cs ! ?w"
      using LR wl unfolding kw by simp_all
    have k0: "0 ≤ ?l div 2" "nat (?l div 2) < length (seen (cs⦇seen := ?sn, confl := Cf⦈))" using kw wl by simp_all
    note W1 = seen_set_ar[OF ru k0, of 1]
    have nw: "nat (?l div 2) = ?w" using kw by simp
    have i1: "unat (j + 1) = Suc (unat j)"
      using unat_suc_64[OF lt, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"] szl by simp
    have tk: "take (unat (j + 1) - 1) (tl (clits cs r)) = take (unat j - 1) (tl (clits cs r)) @ [?l]"
    proof -
      have kk: "unat j - 1 < length (tl (clits cs r))" using lt j1 by simp
      have nt: "tl (clits cs r) ! (unat j - 1) = ?l" using j1 lt by (simp add: nth_tl)
      have e: "unat (j + 1) - 1 = Suc (unat j - 1)" using i1 j1 by simp
      show ?thesis unfolding e using take_Suc_conv_app_nth[OF kk] nt by simp
    qed
    have ms: "mark_reason cs (take (unat (j + 1) - 1) (tl (clits cs r))) sn = mark_step cs ?l ?sn"
      unfolding tk by (simp add: mark_reason_def)
    have M: "length (clits cs r) - unat (j + 1) < length (clits cs r) - unat j" using i1 lt by simp
    have r1: "0 < lvl cs ! ?w ⟹ solver_rep (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word)
               (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u) p
               (cs⦇seen := mark_reason cs (take (unat j) (tl (clits cs r))) sn, confl := Cf⦈)"
      using W1 nw ms i1 by (simp add: mark_step_def)
    show "af_mbody p c j ∙ u ⦃λres t. ((∀j'. res = Result j' ⟶ am_inv cs sn Cf r u0 p j' t) ∧ (∀e. res = Exn e ⟶ False)) ∧
            (∀b. res = Result b ⟶ ((b, t), j, u) ∈ measure (λ(j, u). length (clits cs r) - unat j))⦄"
      unfolding af_mbody_def
      supply AV[runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: rl)
      apply runs_to_vcg
      using lv rd solver_rep_valid[OF ru] W1 nw ms M i1 lt j1 ru st ae sstep_trans[OF st W1[THEN conjunct2, THEN conjunct2, THEN conjunct1]]
      by (auto simp: am_inv_def mark_step_def)
  next
    fix j u
    assume I: "(∀j'. Result j = Result j' ⟶ am_inv cs sn Cf r u0 p j' u) ∧ (∀e. Result j = Exn e ⟶ False)"
      and C: "¬ j < MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
    let ?sn = "mark_reason cs (take (unat j - 1) (tl (clits cs r))) sn"
    have jl: "unat j ≤ length (clits cs r)"
      and ru: "solver_rep u p (cs⦇seen := ?sn, confl := Cf⦈)" and st: "sstep u0 p {} u"
      and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"
      using I by (auto simp: am_inv_def)
    have "unat j = length (clits cs r)"
      using C jl clause_size_read[OF CR[OF ru ae]] by (simp add: clits_def word_less_nat_alt)
    then show "(∃j'. Result j = Result j') ∧ solver_rep u p (cs⦇seen := mark_reason cs (tl (clits cs r)) sn, confl := Cf⦈) ∧
               sstep u0 p {} u" using ru st by simp
  next
    show "(∀j'. Result (1::64 word) = Result j' ⟶ am_inv cs sn Cf r u0 p j' u0) ∧ (∀e. Result (1::64 word) = Exn e ⟶ False)"
      using ru0 l2 by (simp add: am_inv_def mark_reason_def)
  qed auto
qed

lemma xor1_lit_neg: "(l::int) XOR 1 = lit_neg l"
  by (simp add: lit_neg_def xor_one_eq)

definition af_inv :: "cst ⇒ lit ⇒ lifted_globals ⇒ MsSolver_C ptr ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "af_inv cs a s1 p i u ⟷ unat i ≤ length (trail cs) ∧
     (∃sn Cf. fin_inv cs a sn (unat i) Cf ∧ solver_rep u p (cs⦇seen := sn, confl := Cf⦈)) ∧ sstep s1 p {} u"

lemma af_loop:
  assumes rep1: "solver_rep s1 p (cs⦇seen := sn1, confl := Cf1⦈)" and wf: "solver_wf cs"
    and inv1: "fin_inv cs a sn1 (length (trail cs)) Cf1" and fi: "unat first = rootlen cs"
    and i0: "unat i0 = length (trail cs)"
  shows "whileLoop (λi s. first < i) (af_obody p (PTR(MsIntVec_C) &(p→[''conflict_C'']))) i0 ∙ s1
     ⦃λr u. (∃i sn Cf. r = Result i ∧ fin_inv cs a sn (rootlen cs) Cf ∧ solver_rep u p (cs⦇seen := sn, confl := Cf⦈) ∧
                       sstep s1 p {} u) ∨
            (r = Exn 0 ∧ Dead u p ∧ sstep s1 p {} u)⦄"
proof -
  note W = solver_wfD[OF wf]
  have nf: "¬ failed cs" by (rule wf_not_failed[OF wf])
  have nvb: "nv cs < 1073741823" by (rule wf_nv_small[OF wf])
  have wfa: "arena_wf (ar cs)" using W(6) by (simp add: W5_def)
  have wf7: "wf_except_W7 cs" using wf by (simp add: solver_wf_except_W7)
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (∀i. r = Result i ⟶ af_inv cs a s1 p i u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s1 p {} u)" and
         R="measure (λ(i, u). unat i)"])
    fix i u
    assume I: "(∀i'. Result i = Result i' ⟶ af_inv cs a s1 p i' u) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s1 p {} u)"
      and C: "first < i"
    obtain sn Cf where il: "unat i ≤ length (trail cs)" and fv: "fin_inv cs a sn (unat i) Cf"
      and ru: "solver_rep u p (cs⦇seen := sn, confl := Cf⦈)" and st: "sstep s1 p {} u"
      using I by (auto simp: af_inv_def)
    have ri: "rootlen cs < unat i" using C fi by (simp add: word_less_nat_alt)
    have i1: "unat (i - 1) = unat i - 1" using ri by (simp add: unat_minus_one word_neq_0_conv[symmetric] unat_gt_0[symmetric])
    have M: "unat (i - 1) < unat i" using i1 ri by simp
    let ?k = "unat i - 1"
    have kl: "?k < length (trail cs)" using ri il by simp
    let ?l = "trail cs ! ?k" let ?x = "lit_var (trail cs ! ?k)"
    have lv: "0 ≤ ?l" "?x < nv cs" using W(2) kl by (auto simp: W1_def valid_lit_def)
    have lb: "?l < 2147483648" by (rule valid_lit_small[OF lv nvb])
    have kw: "?l div 2 = int ?x" by (rule lit_div2[OF lv(1)])
    have AV: "⋀Q. Q (Result (?l div 2)) u ⟹ analysis_var' p ?l ∙ u ⦃Q⦄"
      by (rule analysis_var_vcg[OF ru]) (use nf lv lb in simp_all)
    have len: "length sn = nv cs" using fv by (simp add: fin_inv_def)
    have wl: "?x < length sn" "?x < length (lvl cs)" "?x < length (rsn cs)" using lv W(1) len by (simp_all add: W0_def)
    note TR = bcp_ivec_read[OF ru, of ?k ITrail]
    have tr: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))) = ?l"
      unfolding uint_nat i1 using TR kl by simp_all
    note SR = bcp_ivec_read[OF ru, of ?x ISeen] and LR = bcp_ivec_read[OF ru, of ?x ILevels]
      and RR = cvec_read[OF ru, of ?x CReasons]
    have rd: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)))"
      "(heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2))) ≠ 0) = (sn ! ?x ≠ 0)"
      "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))) = lvl cs ! ?x"
      "IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (?l div 2))"
      "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (?l div 2)) = rsn cs ! ?x"
      using SR LR RR wl unfolding kw by (simp_all add: w32_eq0)
    have lp: "0 < lvl cs ! ?x" using fin_level_pos[OF W(3) ri il] by simp
    have wfa': "arena_wf (ar (cs⦇seen := sn, confl := Cf⦈))" using wfa by simp
    have xe: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))) XOR 1 = lit_neg ?l"
      using tr(2) xor1_lit_neg by simp
    have xr: "- (2^31) ≤ lit_neg ?l" "lit_neg ?l < 2^31" using lit_neg_range[of ?l] lv lb by simp_all
    have xr': "- (2^31) ≤ sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))) XOR 1" "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))) XOR 1 < 2^31" using xe xr by simp_all
    have fA: "IConflict ≠ IAssigns" "IConflict ≠ ITrail" by simp_all
    note PU = ms_vec_push'_solver[OF ru fA xr', unfolded ivname.simps]
    have FS0: "sn ! ?x = 0 ⟹ fin_step cs (unat i) (sn, Cf) = (sn, Cf)" by (simp add: fin_step_def Let_def)
    have FS1: "sn ! ?x ≠ 0 ⟹ rsn cs ! ?x = cref_undef ⟹ fin_step cs (unat i) (sn, Cf) = (sn[?x := 0], Cf @ [lit_neg ?l])"
      by (simp add: fin_step_def Let_def)
    have FS2: "sn ! ?x ≠ 0 ⟹ rsn cs ! ?x ≠ cref_undef ⟹
               fin_step cs (unat i) (sn, Cf) = ((mark_reason cs (tl (clits cs (rsn cs ! ?x))) sn)[?x := 0], Cf)"
      by (simp add: fin_step_def Let_def)
    have nw: "nat (?l div 2) = ?x" using kw by simp
    have FIN: "⋀t S C'. solver_rep t p (cs⦇seen := S, confl := C'⦈) ⟹ sstep s1 p {} t ⟹ length S = nv cs ⟹
                 fin_inv cs a (S[?x := 0]) (unat i - 1) C' ⟹
                 IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2))) ∧
                 af_inv cs a s1 p (i - 1) (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 0)) t)"
    proof -
      fix t S C'
      assume rt: "solver_rep t p (cs⦇seen := S, confl := C'⦈)" and stt: "sstep s1 p {} t" and lS: "length S = nv cs"
        and fv': "fin_inv cs a (S[?x := 0]) (unat i - 1) C'"
      have k0: "0 ≤ ?l div 2" "nat (?l div 2) < length (seen (cs⦇seen := S, confl := C'⦈))" using kw lv lS by simp_all
      note SW = seen_set_ar[OF rt k0, of 0]
      show "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2))) ∧
            af_inv cs a s1 p (i - 1) (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 0)) t)"
        using SW nw fv' sstep_trans[OF stt SW[THEN conjunct2, THEN conjunct2, THEN conjunct1]] i1 kl
        unfolding af_inv_def by auto
    qed
    have FS: "fin_inv cs a (fst (fin_step cs (unat i) (sn, Cf))) (unat i - 1) (snd (fin_step cs (unat i) (sn, Cf)))"
      by (rule fin_step_inv[OF W(2,3,5,6) fv ri])
    show "af_obody p (PTR(MsIntVec_C) &(p→[''conflict_C''])) i ∙ u ⦃λr t. ((∀i'. r = Result i' ⟶ af_inv cs a s1 p i' t) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p ∧ sstep s1 p {} t)) ∧
            (∀b. r = Result b ⟶ ((b, t), i, u) ∈ measure (λ(i, u). unat i))⦄"
      unfolding af_obody_def
      supply AV[runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: tr)
      subgoal using solver_rep_valid[OF ru] by simp
      supply arena_get_const_vcg[OF ru wfa', runs_to_vcg] solver_fail'_after[OF ru st, runs_to_vcg]
      apply runs_to_vcg
      subgoal using lv by simp
      subgoal using lv by simp
      subgoal using solver_rep_valid[OF ru] by simp
      subgoal using rd by simp
      subgoal using solver_rep_valid[OF ru] by simp
      subgoal using rd by simp
      subgoal using solver_rep_valid[OF ru] by simp
      subgoal using rd by simp
      subgoal using solver_rep_valid[OF ru] by simp
      subgoal using tr by simp
      subgoal premises P
      proof -
        have c: "sn ! ?x ≠ 0" "rsn cs ! ?x = cref_undef" using P rd by (simp_all add: cref_undef_def)
        have fv': "fin_inv cs a (sn[?x := 0]) (unat i - 1) (Cf @ [lit_neg ?l])" using FS FS1[OF c] by simp
        show ?thesis
          apply (rule runs_to_weaken[OF PU])
          subgoal premises Q for r t
            using Q
          proof (elim disjE conjE)
            assume r1: "r = Result 1" and rt: "solver_rep t p (iupd IConflict (λxs. xs @ [sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))) XOR 1]) (cs⦇seen := sn, confl := Cf⦈))"
              and stt: "sstep u p {} t"
            have rt': "solver_rep t p (cs⦇seen := sn, confl := Cf @ [lit_neg ?l]⦈)" using rt xe by (simp add: comp_def)
            note F = FIN[OF rt' sstep_trans[OF st stt] len fv']
            show ?thesis
              apply (simp add: r1)
              apply runs_to_vcg
              using F M solver_rep_valid[OF rt'] by simp_all
          next
            assume "r = Result 0" "t = u"
            then show ?thesis
              supply solver_fail'_after[OF ru st, runs_to_vcg]
              by simp runs_to_vcg
          qed
          done
      qed
      subgoal premises P
      proof -
        have c: "rsn cs ! ?x ≠ cref_undef" using P rd by (simp_all add: cref_undef_def)
        have rdb: "rsn cs ! ?x ∈ db_refs cs" using W4_reason(1)[OF W(2,5,6) _ c] kl by simp
        have rin: "rsn cs ! ?x ∈ arefs (ar (cs⦇seen := sn, confl := Cf⦈))" using db_arefs[OF wf7 rdb] by simp
        show ?thesis using clause_ptr(3)[OF ru wfa' rin] rd by simp
      qed
      subgoal premises P
      proof -
        have c: "sn ! ?x ≠ 0" "rsn cs ! ?x ≠ cref_undef" using P rd by (simp_all add: cref_undef_def)
        have rdb: "rsn cs ! ?x ∈ db_refs cs" using W4_reason(1)[OF W(2,5,6) _ c(2)] kl by simp
        have fv': "fin_inv cs a ((mark_reason cs (tl (clits cs (rsn cs ! ?x))) sn)[?x := 0]) (unat i - 1) Cf"
          using FS FS2[OF c] by simp
        have rdx: "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p trail cs ! (unat i - Suc 0) div 2) = rsn cs ! ?x" using rd(6) by simp
        show ?thesis
          apply simp
          apply (rule runs_to_weaken[OF af_mark[OF ru wf _ refl len]])
          subgoal using rdb rdx by simp
          subgoal premises Q for r t
          proof -
            obtain j where r1: "r = Result j" using Q by blast
            have rt: "solver_rep t p (cs⦇seen := mark_reason cs (tl (clits cs (rsn cs ! ?x))) sn, confl := Cf⦈)" using Q rdx by simp
            have stt: "sstep u p {} t" using Q by blast
            note F = FIN[OF rt sstep_trans[OF st stt] _ fv'] 
            show ?thesis
              apply (simp add: r1)
              apply runs_to_vcg
              using F M len solver_rep_valid[OF rt] by simp_all
          qed
          done
      qed
      subgoal premises P using P rd FS FS0 ru st i1 kl unfolding af_inv_def by auto
      subgoal using M by simp
      done
  next
    fix i u
    assume I: "(∀i'. Result i = Result i' ⟶ af_inv cs a s1 p i' u) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s1 p {} u)"
      and C: "¬ first < i"
    obtain sn Cf where fv: "fin_inv cs a sn (unat i) Cf"
      and ru: "solver_rep u p (cs⦇seen := sn, confl := Cf⦈)" and st: "sstep s1 p {} u"
      using I by (auto simp: af_inv_def)
    have "rootlen cs ≤ unat i" using fv by (simp add: fin_inv_def)
    then have "unat i = rootlen cs" using C fi by (simp add: word_less_nat_alt)
    then show "(∃i' sn Cf. Result i = Result i' ∧ fin_inv cs a sn (rootlen cs) Cf ∧ solver_rep u p (cs⦇seen := sn, confl := Cf⦈) ∧
                 sstep s1 p {} u) ∨ (Result i = Exn 0 ∧ Dead u p ∧ sstep s1 p {} u)"
      using fv ru st by auto
  next
    show "(∀i'. Result i0 = Result i' ⟶ af_inv cs a s1 p i' s1) ∧ (∀e. Result i0 = Exn e ⟶ e = 0 ∧ Dead s1 p ∧ sstep s1 p {} s1)"
      using rep1 inv1 i0 by (auto simp: af_inv_def)
  qed auto
qed

lemma ucast_s_unat:
  assumes "0 ≤ x" "x < 2147483648"
  shows "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int x :: 32 word))) = nat x"
proof -
  have n31: "⋀n::nat. n < 32 ⟹ 31 ≤ n ⟹ n = 31" by simp
  have u: "UCAST(32 → 32 signed) (word_of_int x :: 32 word) = (word_of_int x :: 32 signed word)"
    by (rule word_eqI) (auto simp: bit_simps min_def dest: n31)
  have si: "sint (word_of_int x :: 32 signed word) = x" by (rule sint_of_int_eq) (use assms in simp_all)
  have "SCAST(32 signed → 64) (word_of_int x :: 32 signed word) = (word_of_int x :: 64 word)"
    by (metis si scast_eq)
  then show ?thesis unfolding u using wi64_unat[of x] assms by simp
qed

lemma ms_solver_analyze_final'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and a: "lit_of l ∈ set (trail cs)"
  shows "ms_solver_analyze_final' p l (PTR(MsIntVec_C) &(p→[''conflict_C''])) ∙ s ⦃λr t.
     (r = Result 1 ∧ sstep s p {} t ∧
       (∃Cf. solver_rep t p (cs⦇confl := Cf⦈) ∧ (tlim cs = [] ⟶ Cf = [lit_of l]) ∧
             (tlim cs ≠ [] ⟶ (∃sn. fin_inv cs (lit_of l) sn (rootlen cs) Cf)))) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p {} t)⦄"
proof -
  let ?a = "lit_of l"
  note W = solver_wfD[OF wf]
  have nf: "¬ failed cs" by (rule wf_not_failed[OF wf])
  have nvb: "nv cs < 1073741823" by (rule wf_nv_small[OF wf])
  have av: "0 ≤ ?a" "lit_var ?a < nv cs" using W(2) a by (auto simp: W1_def valid_lit_def)
  have ab: "?a < 2147483648" by (rule valid_lit_small[OF av nvb])
  have AV: "⋀Q. Q (Result (?a div 2)) s ⟹ analysis_var' p ?a ∙ s ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use nf av ab in simp_all)
  let ?s0 = "heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''conflict_C'']) :=
                MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''conflict_C'']))))) s"
  have e0: "?s0 = heap_MsSolver_C_map p (λ_. isfld IConflict (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C s p)) s"
    unfolding solver_map_ivec by simp
  have SW: "solver_rep ?s0 p (cs⦇confl := []⦈) ∧ sstep s p {} ?s0"
    unfolding e0 using solver_rep_ivec_size_write[OF rep, of IConflict 0] by (simp add: comp_def)
  have r0: "solver_rep ?s0 p (cs⦇confl := []⦈)" and st0: "sstep s p {} ?s0" using SW by simp_all
  have ar: "- (2^31) ≤ ?a" "?a < 2^31" using av ab by simp_all
  have fA: "IConflict ≠ IAssigns" "IConflict ≠ ITrail" by simp_all
  note PU = ms_vec_push'_solver[OF r0 fA ar, unfolded ivname.simps]
  show ?thesis
    unfolding af_fold
    supply AV[runs_to_vcg] runs_to_weaken[OF PU, runs_to_vcg] solver_fail'_after[OF r0 st0, runs_to_vcg]
    apply runs_to_vcg
    subgoal using av by simp
    subgoal using solver_ivp_valid[OF solver_rep_valid[OF rep], of IConflict] by simp
    subgoal premises P for t using P by (auto dest: solver_rep_valid)
    subgoal premises P for t using P sstep_trans[OF st0] by simp
    subgoal premises P for t
    proof -
      have rt: "solver_rep t p (cs⦇confl := [?a]⦈)" using P by (simp add: comp_def)
      have "tlim cs = []" using P int.rep_len[OF solver_rep_ivec_rep[OF rt, of ITrailLim, THEN conjunct1]] by simp
      then show ?thesis using rt by auto
    qed
    subgoal premises P for t
    proof -
      have rt: "solver_rep t p (cs⦇confl := [?a]⦈)" using P by (simp add: comp_def)
      have k0: "0 ≤ ?a div 2" "nat (?a div 2) < length (seen (cs⦇confl := [?a]⦈))"
        using av W(1) by (simp_all add: W0_def lit_var_def)
      show ?thesis using seen_set_ar[OF rt k0, of 1] by simp
    qed
    subgoal premises P for t
    proof -
      have rt: "solver_rep t p (cs⦇confl := [?a]⦈)" using P by (simp add: comp_def)
      have k0: "0 ≤ ?a div 2" "nat (?a div 2) < length (seen (cs⦇confl := [?a]⦈))"
        using av W(1) by (simp_all add: W0_def lit_var_def)
      note WS = seen_set_ar[OF rt k0, of 1]
      have r1: "solver_rep (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (lit_of l div 2)) := 1)) t) p (cs⦇confl := [?a], seen := (seen cs)[nat (?a div 2) := 1]⦈)"
        using WS by simp
      have tln: "tlim cs ≠ []"
        using P int.rep_len[OF solver_rep_ivec_rep[OF rt, of ITrailLim, THEN conjunct1]] by (auto simp: unat_eq_zero)
      show ?thesis using solver_ivec_read[OF r1, of 0 ITrailLim] tln by simp
    qed
    subgoal premises P for t
    proof -
      have rt: "solver_rep t p (cs⦇confl := [?a]⦈)" using P by (simp add: comp_def)
      have stt: "sstep s p {} t" using sstep_trans[OF st0] P by blast
      have tln: "tlim cs ≠ []"
        using P int.rep_len[OF solver_rep_ivec_rep[OF rt, of ITrailLim, THEN conjunct1]] by (auto simp: unat_eq_zero)
      have k0: "0 ≤ ?a div 2" "nat (?a div 2) < length (seen (cs⦇confl := [?a]⦈))"
        using av W(1) by (simp_all add: W0_def lit_var_def)
      note WS = seen_set_ar[OF rt k0, of 1]
      let ?t1 = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (lit_of l div 2)) := 1)) t"
      have nw: "nat (?a div 2) = lit_var ?a" by (simp add: lit_var_def)
      have r1: "solver_rep ?t1 p (cs⦇seen := (seen cs)[lit_var ?a := 1], confl := [?a]⦈)" using WS nw by simp
      have st1: "sstep s p {} ?t1" using sstep_trans[OF stt WS[THEN conjunct2, THEN conjunct2, THEN conjunct1]] by simp
      have inv1: "fin_inv cs ?a ((seen cs)[lit_var ?a := 1]) (length (trail cs)) [?a]"
        by (rule fin_init[OF W(1) W(2) W(3) W(10) a])
      have i0: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail cs)"
        using int.rep_len[OF solver_rep_ivec_rep[OF rt, of ITrail, THEN conjunct1]] by simp
      have tl0: "0 ≤ tlim cs ! 0" "tlim cs ! 0 < 2147483648"
      proof -
        show "0 ≤ tlim cs ! 0" using W(3) tln by (simp add: W2_def dl_def)
        have "irange (tlim cs)" using solver_rep_ivec_rep[OF rt, of ITrailLim] by simp
        then show "tlim cs ! 0 < 2147483648" using tln by (auto simp: irange_def)
      qed
      have rl: "rootlen cs = nat (tlim cs ! 0)" using tln by (simp add: rootlen_def)
      note TR1 = solver_ivec_read[OF r1, of 0 ITrailLim]
      have ceq: "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (lit_of l div 2))" using P by simp
      have "heap_w32 ?t1 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))))) = 1" using ceq by simp
      then have "(word_of_int (tlim cs ! 0) :: 32 word) = 1" using TR1 tln by (simp add: comp_def)
      then have "sint (word_of_int (tlim cs ! 0) :: 32 word) = 1" by simp
      moreover have "sint (word_of_int (tlim cs ! 0) :: 32 word) = tlim cs ! 0"
        by (rule sint_of_int_eq) (use tl0 in simp_all)
      ultimately have t1: "tlim cs ! 0 = 1" by simp
      have fi: "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (1::32 word))) = rootlen cs"
        using ucast_s_unat[of 1] rl t1 by simp
      show ?thesis
        apply (rule runs_to_weaken[OF af_loop[OF r1 wf inv1 fi i0]])
        subgoal premises Q for r u
          using Q
        proof (elim disjE conjE exE)
          fix i sn Cf
          assume rr: "r = Result i" and fv: "fin_inv cs ?a sn (rootlen cs) Cf"
            and ru: "solver_rep u p (cs⦇seen := sn, confl := Cf⦈)" and stu: "sstep ?t1 p {} u"
          have lsn: "length sn = nv cs" using fv by (simp add: fin_inv_def)
          have k1: "0 ≤ ?a div 2" "nat (?a div 2) < length (seen (cs⦇seen := sn, confl := Cf⦈))"
            using av lsn by (simp_all add: lit_var_def)
          note WZ = seen_set_ar[OF ru k1, of 0]
          have z: "sn[lit_var ?a := 0] = seen cs" using fin_exit(2)[OF W(2) W(3) fv] W(10) by (simp add: W9_def)
          have rz: "cs⦇seen := sn[lit_var ?a := 0], confl := Cf⦈ = cs⦇confl := Cf⦈" using z by simp
          have stz: "sstep s p {} u" by (rule sstep_trans[OF st1 stu])
          show ?thesis
            apply (simp add: rr)
            apply runs_to_vcg
            using WZ nw rz sstep_trans[OF stz WZ[THEN conjunct2, THEN conjunct2, THEN conjunct1]] solver_rep_valid[OF ru] fv tln
            by auto
        next
          assume "r = Exn 0" "Dead u p" "sstep ?t1 p {} u"
          then show ?thesis using sstep_trans[OF st1] by simp
        qed
        done
    qed
    subgoal premises P for t
    proof -
      have rt: "solver_rep t p (cs⦇confl := [?a]⦈)" using P by (simp add: comp_def)
      have stt: "sstep s p {} t" using sstep_trans[OF st0] P by blast
      have tln: "tlim cs ≠ []"
        using P int.rep_len[OF solver_rep_ivec_rep[OF rt, of ITrailLim, THEN conjunct1]] by (auto simp: unat_eq_zero)
      have k0: "0 ≤ ?a div 2" "nat (?a div 2) < length (seen (cs⦇confl := [?a]⦈))"
        using av W(1) by (simp_all add: W0_def lit_var_def)
      note WS = seen_set_ar[OF rt k0, of 1]
      let ?t1 = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (lit_of l div 2)) := 1)) t"
      have nw: "nat (?a div 2) = lit_var ?a" by (simp add: lit_var_def)
      have r1: "solver_rep ?t1 p (cs⦇seen := (seen cs)[lit_var ?a := 1], confl := [?a]⦈)" using WS nw by simp
      have st1: "sstep s p {} ?t1" using sstep_trans[OF stt WS[THEN conjunct2, THEN conjunct2, THEN conjunct1]] by simp
      have inv1: "fin_inv cs ?a ((seen cs)[lit_var ?a := 1]) (length (trail cs)) [?a]"
        by (rule fin_init[OF W(1) W(2) W(3) W(10) a])
      have i0: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail cs)"
        using int.rep_len[OF solver_rep_ivec_rep[OF rt, of ITrail, THEN conjunct1]] by simp
      have tl0: "0 ≤ tlim cs ! 0" "tlim cs ! 0 < 2147483648"
      proof -
        show "0 ≤ tlim cs ! 0" using W(3) tln by (simp add: W2_def dl_def)
        have "irange (tlim cs)" using solver_rep_ivec_rep[OF rt, of ITrailLim] by simp
        then show "tlim cs ! 0 < 2147483648" using tln by (auto simp: irange_def)
      qed
      have rl: "rootlen cs = nat (tlim cs ! 0)" using tln by (simp add: rootlen_def)
      note TR1 = solver_ivec_read[OF r1, of 0 ITrailLim]
      note TR0 = solver_ivec_read[OF rt, of 0 ITrailLim]
      have hv: "heap_w32 t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))))) = word_of_int (tlim cs ! 0)" using TR0 tln by simp
      have fi: "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))))))) = rootlen cs"
        unfolding hv rl by (rule ucast_s_unat[OF tl0])
      show ?thesis
        apply (rule runs_to_weaken[OF af_loop[OF r1 wf inv1 fi i0]])
        subgoal premises Q for r u
          using Q
        proof (elim disjE conjE exE)
          fix i sn Cf
          assume rr: "r = Result i" and fv: "fin_inv cs ?a sn (rootlen cs) Cf"
            and ru: "solver_rep u p (cs⦇seen := sn, confl := Cf⦈)" and stu: "sstep ?t1 p {} u"
          have lsn: "length sn = nv cs" using fv by (simp add: fin_inv_def)
          have k1: "0 ≤ ?a div 2" "nat (?a div 2) < length (seen (cs⦇seen := sn, confl := Cf⦈))"
            using av lsn by (simp_all add: lit_var_def)
          note WZ = seen_set_ar[OF ru k1, of 0]
          have z: "sn[lit_var ?a := 0] = seen cs" using fin_exit(2)[OF W(2) W(3) fv] W(10) by (simp add: W9_def)
          have rz: "cs⦇seen := sn[lit_var ?a := 0], confl := Cf⦈ = cs⦇confl := Cf⦈" using z by simp
          have stz: "sstep s p {} u" by (rule sstep_trans[OF st1 stu])
          show ?thesis
            apply (simp add: rr)
            apply runs_to_vcg
            using WZ nw rz sstep_trans[OF stz WZ[THEN conjunct2, THEN conjunct2, THEN conjunct1]] solver_rep_valid[OF ru] fv tln
            by auto
        next
          assume "r = Exn 0" "Dead u p" "sstep ?t1 p {} u"
          then show ?thesis using sstep_trans[OF st1] by simp
        qed
        done
    qed
    done
qed

text ‹The call of ‹minisat_search.c:174›: the literal is the negation of a
  false assumption ‹q›; on success the assumptions are unsatisfiable
  together with ‹F0› (‹analyze_final_unsat›, ‹analyze_final_unsat_root›).›
corollary ms_solver_analyze_final'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ai: "AINV F0 cs" and ok: "ok cs"
    and lq: "lit_of l = lit_neg q" and tq: "lit_neg q ∈ set (trail cs)" and aq: "q ∈ set (asm cs)"
    and asm: "ASM cs" and dl: "dl cs ≤ length (asm cs)"
  shows "ms_solver_analyze_final' p l (PTR(MsIntVec_C) &(p→[''conflict_C''])) ∙ s ⦃λr t.
     (r = Result 1 ∧ sstep s p {} t ∧ ¬ sat_under F0 (asm cs) ∧
       (∃Cf. solver_rep t p (cs⦇confl := Cf⦈) ∧ solver_wf (cs⦇confl := Cf⦈) ∧ α (cs⦇confl := Cf⦈) = α cs)) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p {} t)⦄"
  apply (rule runs_to_weaken[OF ms_solver_analyze_final'_spec[OF rep wf]])
  subgoal using tq lq by simp
  subgoal for r t
    using analyze_final_unsat[OF wf ai ok _ aq asm dl] analyze_final_unsat_root[OF wf ai ok _ tq aq]
      analyze_final_wf[OF wf] analyze_final_alpha lq
    by (cases "tlim cs = []") auto
  done

end
