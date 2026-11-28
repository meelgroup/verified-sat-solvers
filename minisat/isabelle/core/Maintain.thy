(* Layer 5: C-level specifications of ms_solver_remove_satisfied,
   reduction_less / reduction_sort and the prefix of ms_solver_reduce_db
   (c/minisat_maintain.c) over the AutoCorres2 abstraction.  Success
   post-states represent the pure effects of Maintain_Steps.thy; failure
   paths end in Dead. *)
theory Maintain
  imports BCP3
begin

section ‹Root-vector headers are kept by ‹ms_solver_remove_clause››

text ‹The removal loops read ‹roots->data› once and index it across calls of
  ‹ms_solver_remove_clause›, so the header of the vector must be unchanged
  by a successful removal.›

abbreviation hdr :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cvf ⇒ MsCRefVec_C" where
  "hdr s p f ≡ heap_MsCRefVec_C s (cvp p f)"

lemma ms_arena_free'_hdr: "ms_arena_free' a r ∙ s ?⦃λ_ t. heap_MsCRefVec_C t v = heap_MsCRefVec_C s v⦄"
  unfolding ms_arena_free'_def
  by runs_to_vcg

lemma solver_fail'_hdr: "solver_fail' p ∙ s ?⦃λ_ t. hdr t p f = hdr s p f⦄"
  unfolding solver_fail'_def
  by runs_to_vcg (cases f; simp add: heap_MsSolver_C_map_def)

lemma ms_solver_value'_hdr: "ms_solver_value' p l out ∙ s ?⦃λ_ t. heap_MsCRefVec_C t v = heap_MsCRefVec_C s v⦄"
  unfolding ms_solver_value'_def
  by runs_to_vcg

lemma ms_solver_locked'_hdr: "ms_solver_locked' p r out ∙ s ?⦃λ_ t. hdr t p f = hdr s p f⦄"
  unfolding ms_solver_locked'_def heap_MsLbool_C.assume_with_fresh_stack_ptr_def
    heap_MsLbool_C.assume_stack_alloc_def on_exit'_def
  supply runs_to_partial_weaken[OF ms_solver_value'_hdr[where v="cvp p f"], runs_to_vcg]
    runs_to_partial_weaken[OF solver_fail'_hdr[where f=f], runs_to_vcg]
  by (runs_to_vcg; simp add: heap_MsLbool_C.stack_ptr_release_def heap_MsLbool_C.stack_ptr_acquire_def)

lemma rm_tail_hdr: "rm_tail p r lp ∙ s ?⦃λ_ t. hdr t p f = hdr s p f⦄"
  unfolding rm_tail_def
  supply runs_to_partial_weaken[OF ms_arena_free'_hdr[where v="cvp p f"], runs_to_vcg]
    runs_to_partial_weaken[OF solver_fail'_hdr[where f=f], runs_to_vcg]
  by (runs_to_vcg; simp add: heap_MsClause_C_map_def)

lemma int_realloc_hdr:
  assumes rep: "int.rep s v xs" and ty: "⋀x. x ∈ ptr_span w ⟹ fst (heap_typing s x)"
    and dj: "ptr_span w ∩ int.blk s v = {}"
    and post: "int.realloc_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) n s q t" and q: "q ≠ NULL" and n: "0 < n"
  shows "heap_MsCRefVec_C t w = heap_MsCRefVec_C s w"
proof -
  obtain R where "lframe R s t" "ptr_span w ∩ R = {}" using int.realloc_out[OF rep ty dj post q n] by blast
  then show ?thesis by (simp add: lframe_def heaps_agree_def)
qed

lemma ms_vec_reserve'_hdr:
  assumes rep: "int.rep s v xs" and ty: "⋀x. x ∈ ptr_span w ⟹ fst (heap_typing s x)"
    and dj: "ptr_span w ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ?⦃λr t. heap_MsCRefVec_C t w = heap_MsCRefVec_C s w⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  supply realloc_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp; fail)?›)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p
    apply (rule int_realloc_hdr[OF rep ty dj p(7) p(6)])
     apply assumption
    using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by linarith
  subgoal premises p for q t
    apply (rule int_realloc_hdr[OF rep ty dj p(7) p(6)])
     apply assumption
    using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by linarith
  done

lemma cvp_span: "ptr_span (cvp p f) ⊆ ptr_span p"
  using fspan_sub[of p "CC f"] by simp

lemma dirties_reserve_hdr:
  assumes rep: "solver_rep s p cs"
  shows "ms_vec_reserve' (ivp p IDirties) mc ∙ s ?⦃λr t. hdr t p f = hdr s p f⦄"
proof (rule ms_vec_reserve'_hdr[OF solver_rep_ivec_rep[OF rep, THEN conjunct1]])
  show "⋀x. x ∈ ptr_span (cvp p f) ⟹ fst (heap_typing s x)"
    using ptr_valid_typed[OF solver_rep_valid[OF rep]] cvp_span[of p f] by blast
  show "ptr_span (cvp p f) ∩ int.blk s (ivp p IDirties) = {}"
    using solver_rep_ivec_dj[OF rep, of IDirties] cvp_span[of p f] by blast
qed

lemma cvp_ne: "f ≠ g ⟹ ptr_val (cvp p f) ≠ ptr_val (cvp p g)"
proof
  assume "f ≠ g" "ptr_val (cvp p f) = ptr_val (cvp p g)"
  then have "ptr_span (cvp p f) ∩ ptr_span (cvp p g) = {}" "cvp p f = cvp p g"
    using fspan_disj[of "CC f" "CC g" p] by (simp_all add: ptr_val_inj)
  then have "ptr_span (cvp p f) = {}" by simp
  then show False using mem_type_self[of "cvp p f"] by simp
qed

lemma fld_ne: fixes p :: "MsSolver_C ptr"
  shows "&(p→[''clauses_C'']) ≠ &(p→[''learnts_C''])" "&(p→[''learnts_C'']) ≠ &(p→[''reasons_C''])"
  "&(p→[''clauses_C'']) ≠ &(p→[''reasons_C''])"
  using cvp_ne[of CClauses CLearnts p] cvp_ne[of CLearnts CReasons p] cvp_ne[of CClauses CReasons p] by simp_all

lemma hdr_smap: "hdr (heap_MsSolver_C_map p (λ_. Y) X) p f = cfld f Y"
  by (cases f) (simp_all add: heap_MsSolver_C_map_def fld_ne)

lemma cfld_read: "cfld f (heap_MsSolver_C s p) = hdr s p f"
  by (cases f) simp_all

lemma cfld_dirties [simp]: "cfld f (dirties_C_update g x) = cfld f x"
  by (cases f) simp_all

lemma lazy_blk_hdr:
  assumes rep: "solver_rep s p cs"
  shows "lazy_blk p W a b ∙ s ?⦃λres u. hdr u p f = hdr s p f⦄"
  unfolding lazy_blk_def mark_blk_def
  supply runs_to_partial_weaken[OF dirties_reserve_hdr[OF rep, where f=f, unfolded ivname.simps], runs_to_vcg]
    runs_to_partial_weaken[OF solver_fail'_hdr[where f=f], runs_to_vcg]
  by (runs_to_vcg; simp add: hdr_smap cfld_read heap_MsWatchList_C_map_def)

lemma ctr_blk_hdr: "ctr_blk p c ∙ s ?⦃λ_ t. hdr t p f = hdr s p f⦄"
  unfolding ctr_blk_def
  by (runs_to_vcg; cases f; simp add: heap_MsSolver_C_map_def)

lemma cref_hdr_lframe: "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ heap_MsCRefVec_C t v = heap_MsCRefVec_C s v"
  by (simp add: lframe_def heaps_agree_def)

lemma hdr_lframe:
  assumes "lframe X s t" "ptr_span p ∩ X = {}"
  shows "hdr t p f = hdr s p f"
proof (rule cref_hdr_lframe[OF assms(1)])
  show "ptr_span (cvp p f) ∩ X = {}" using assms(2) cvp_span[of p f] by blast
qed

text ‹‹two_cells_wrap› (BCP2.thy) whose body also knows the frame from the
  entry state (only the two fresh cells changed).›
lemma two_cells_wrapL:
  assumes rep: "solver_rep s p cs"
    and Pst: "⋀X rv t t'. P rv t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ P rv t'"
    and Prep: "⋀rv t. P rv t ⟹ ∃c. solver_rep t p c"
    and body: "⋀a b s2. solver_rep s2 p cs ⟹ root_ptr_valid (heap_typing s2) a ⟹ root_ptr_valid (heap_typing s2) b ⟹
       sloc s2 p (ptr_span a ∪ ptr_span b) ⟹ ptr_span a ∩ ptr_span b = {} ⟹
       lframe (ptr_span a ∪ ptr_span b) s s2 ⟹
       f a b ∙ s2 ⦃λrv t. sstep s2 p (ptr_span a ∪ ptr_span b) t ∧
                     (∀x∈ptr_span a ∪ ptr_span b. heap_typing t x = heap_typing s2 x) ∧ P rv t⦄"
  shows "heap_w64.guard_with_fresh_stack_ptr 1 (λ_. UNIV)
           (λa. heap_w64.guard_with_fresh_stack_ptr 1 (λ_. UNIV) (λb. f a b)) ∙ s ⦃λrv t. sstep s p {} t ∧ P rv t⦄"
  apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises P1 for d1 pa vs1
    apply (rule runs_to_weaken[OF w64_stack_wrapY[OF rep P1(1), where Y="{}" and R=P]])
      defer
      apply (erule (2) Pst)
     apply simp
    subgoal premises Q1 for s1
      apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
      subgoal premises P2 for d2 pb vs2
      proof -
        have dab: "ptr_span pa ∩ ptr_span pb = {}" using Q1(5) stack_alloc_facts(2)[OF P2(1)] by (auto simp: sloc_def)
        show ?thesis
        apply (rule runs_to_weaken[OF w64_stack_wrapY[OF Q1(1) P2(1), where Y="ptr_span pa" and
                 R="λrv t. (∀x∈ptr_span pa. heap_typing t x = heap_typing s1 x) ∧ (∃c. solver_rep t p c) ∧ P rv t"]])
          defer
          subgoal premises R for rv t
          proof -
            have a: "P rv (heap_w64.stack_ptr_release 1 pb t)" by (rule Pst[OF _ R(3) R(2)]) (use R(1) in simp)
            have "∀x∈ptr_span pa. heap_typing (heap_w64.stack_ptr_release 1 pb t) x = heap_typing t x"
              using lframe_typing_out[OF R(3)] dab by blast
            then show ?thesis using a Prep[OF a] R(1) by simp
          qed
         apply simp
        subgoal premises Q2 for s2
        proof -
          note SA = sloc_after_stack[OF Q1(5) Q2(6) Q2(2) Q2(7)]
          have rva: "root_ptr_valid (heap_typing s2) pa" using root_ptr_valid_cong[OF Q1(4)] SA by simp
          have lX: "sloc s2 p (ptr_span pa ∪ ptr_span pb)" using SA Q2(5) by (auto simp: sloc_def)
          have fr: "lframe (ptr_span pa ∪ ptr_span pb) s s2" by (rule lframe_trans[OF Q1(6) Q2(6)])
          show ?thesis
            by (rule runs_to_weaken[OF body[OF Q2(1) rva Q2(4) lX SA[THEN conjunct2, THEN conjunct1] fr]])
               (use SA Prep in ‹auto simp: Un_commute›)
        qed
        done
      qed
      done
    done
  done


text ‹Lazy ‹ms_solver_detach_clause› (as called by ‹ms_solver_remove_clause›)
  keeps the header of every cref vector of the solver on success.›
lemma det_hdr_frame:
  assumes "det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = H)" "lframe X t t'" "X ∩ sfp t p = {}"
  shows "det_post cs r 0 p rv t' ∧ (rv = Result 1 ⟶ hdr t' p f = H)"
proof -
  have "hdr t' p f = hdr t p f" by (rule hdr_lframe[OF assms(2)]) (use assms(3) span_sfp[of p t] in blast)
  then show ?thesis using det_post_frame[of cs r 0 p rv t X t'] assms by simp
qed

lemma ms_solver_detach_clause'_hdr:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_solver_detach_clause' p r 0 ∙ s ⦃λres t. sstep s p {} t ∧ det_post cs r 0 p res t ∧
           (res = Result 1 ⟶ hdr t p f = hdr s p f)⦄"
  unfolding det_unf
proof (rule two_cells_wrapL[OF rep])
  show "⋀X rv t t'. det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = hdr s p f) ⟹ lframe X t t' ⟹
          X ∩ sfp t p = {} ⟹ det_post cs r 0 p rv t' ∧ (rv = Result 1 ⟶ hdr t' p f = hdr s p f)"
    by (rule det_hdr_frame)
  show "⋀rv t. det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = hdr s p f) ⟹ ∃c. solver_rep t p c"
    using det_post_rep by blast
next
  fix a b :: "64 word ptr" and s2
  assume rep2: "solver_rep s2 p cs" and rva: "root_ptr_valid (heap_typing s2) a" and rvb: "root_ptr_valid (heap_typing s2) b"
    and lX: "sloc s2 p (ptr_span a ∪ ptr_span b)" and dab: "ptr_span a ∩ ptr_span b = {}"
    and fr2: "lframe (ptr_span a ∪ ptr_span b) s s2"
  let ?X = "ptr_span a ∪ ptr_span b"
  have va: "IS_VALID(64 word) s2 a" and vb: "IS_VALID(64 word) s2 b"
    using core.root_ptr_valid_ptr_valid[OF rva] core.root_ptr_valid_ptr_valid[OF rvb] by simp_all
  have da: "ptr_span a ∩ sfp s2 p = {}" and db: "ptr_span b ∩ sfp s2 p = {}" using lX by (auto simp: sloc_def)
  have h2: "hdr s2 p f = hdr s p f"
    by (rule hdr_lframe[OF fr2]) (use da db span_sfp[of p s2] in blast)
  have cw: "clause_watches' p r a b ∙ s2 ⦃λres t. heap_typing t = heap_typing s2 ∧
       (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec[OF rep2 wf va vb da db dab]])
  show "(do { ret'_Bool'1 ← clause_watches' p r a b;
              condition (λs. ret'_Bool'1 = 0) (return 0)
                (do { guard (λs. IS_VALID(MsSolver_C) s p);
                      clause ← gets_the (ms_arena_get_const' (sar p) r);
                      lists ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s p)));
                      finally (do { condition (λs. (0::8 word) ≠ 0) (strict_blk p r lists a b) (lazy_blk p lists a b);
                                    guard (λs. IS_VALID(MsClause_C) s clause);
                                    liftE (ctr_blk p clause);
                                    throw 1 }) }) })
        ∙ s2 ⦃λrv t. sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧
                     det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = hdr s p f)⦄"
  proof (cases "cwt_ok cs r")
    case False
    have cw0: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 0 ∧ sstep s2 p ?X t ∧
         (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r 0 p (Result 0) t⦄"
    proof (rule runs_to_weaken[OF cw])
      fix res t
      assume P: "heap_typing t = heap_typing s2 ∧ (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)"
      have st: "sstep s2 p ?X t"
        by (rule sstepI[where B="{}", of "ptr_span p ∪ ptr_span a ∪ ptr_span b"])
           (use P False span_sfp[of p s2] in ‹auto simp: sfresh_def›)
      show "res = Result 0 ∧ sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r 0 p (Result 0) t"
        using P False st by (simp add: det_post_def)
    qed
    show ?thesis
      supply runs_to_weaken[OF cw0, runs_to_vcg]
      by runs_to_vcg auto
  next
    case ok: True
    let ?L = "clits cs r"
    define A where "A = nat (lit_neg (?L ! 0))"
    define B where "B = nat (lit_neg (?L ! 1))"
    define s3 where "s3 = cwt_post s2 r a b cs"
    have okd: "¬ failed cs" "r ∈ arefs (ar cs)" "2 ≤ length ?L" "0 ≤ ?L ! 0" "0 ≤ ?L ! 1"
        "A < length (cst.wl cs)" "B < length (cst.wl cs)"
      using ok by (simp_all add: cwt_ok_def A_def B_def)
    have cw1: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 1 ∧ t = s3⦄"
      by (rule runs_to_weaken[OF cw]) (use ok in ‹simp add: s3_def›)
    have f3: "lframe ?X s2 s3" unfolding s3_def cwt_post_def by (rule lframe_heap_w64_upd2) simp
    have dX: "?X ∩ sfp s2 p = {}" using da db by blast
    have rep3: "solver_rep s3 p cs" and sf3: "sfp s3 p = sfp s2 p" using solver_rep_frame[OF rep2 f3 dX] by simp_all
    have h3: "hdr s3 p f = hdr s p f" using h2 by (simp add: s3_def cwt_post_def)
    have ty3: "heap_typing s3 = heap_typing s2" by (simp add: s3_def cwt_post_def)
    have st3: "sstep s2 p ?X s3" by (rule sstepI[OF f3, where B="{}"]) (use sf3 in ‹auto simp: sfresh_def›)
    have ab: "a ≠ b" using ptr_span_disj_neq dab by blast
    have ha: "heap_w64 s3 a = of_nat A" and hb: "heap_w64 s3 b = of_nat B"
      using ab by (simp_all add: s3_def cwt_post_def A_def B_def)
    have va3: "IS_VALID(64 word) s3 a" and vb3: "IS_VALID(64 word) s3 b" using va vb ty3 by simp_all
    have ty3X: "∀x∈?X. heap_typing s3 x = heap_typing s2 x" using ty3 by simp
    have lX3: "sloc s3 p ?X" using lX ty3 sf3 by (simp add: sloc_def)
    have l01: "0 < length (c_lits (cl cs r))" "1 < length (c_lits (cl cs r))" using okd(3) unfolding clits_def by linarith+
    note CC = clause_cells(4)[OF clause_ptr(1)[OF rep3 wf okd(2)]]
    have xA: "A < 2147483648" using lit_neg_range[OF okd(4)] CC[OF l01(1)] by (simp add: A_def clits_def nat_less_iff)
    have xB: "B < 2147483648" using lit_neg_range[OF okd(5)] CC[OF l01(2)] by (simp add: B_def clits_def nat_less_iff)
    have fin: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x)" if "sstep s3 p {} u" for u
      using lstep_trans[OF st3 ty3X that lX] by simp
    have G3: "ms_arena_get_const' (sar p) r s3 = Some (cpt s3 (sar p) (ar cs) r)"
      using clause_get(1)[OF rep3 wf, of r] okd(2) by simp
    note LZ = runs_to_partial_runs_to_fuse[OF lazy_blk_hdr[OF rep3, where f=f]
                lazy_blk_spec[OF rep3 okd(6) okd(7) xA xB refl ha hb va3 vb3 lX3]]
    show ?thesis
      supply runs_to_weaken[OF cw1, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all add: solver_rep_valid[OF rep3] G3)
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF LZ])
      subgoal premises P for res u
      proof (cases "res = Result ()")
        case True
        let ?c1 = "mark_dirty B (mark_dirty A cs)"
        have Ru: "solver_rep u p ?c1" and stu: "sstep s3 p {} u" and wu: "wfr p s3 u" and ru: "res = Result ()"
          and hu: "hdr u p f = hdr s3 p f"
          using P True by simp_all
        have c3: "cpt s3 (sar p) (ar cs) r = cpt u (sar p) (ar ?c1) r"
          using wu by (simp add: wfr_def cpt_def)
        have wf1: "arena_wf (ar ?c1)" and r1: "r ∈ arefs (ar ?c1)" using wf okd(2) by simp_all
        note CB = ctr_blk_spec[OF Ru wf1 r1 c3]
        note CB2 = runs_to_partial_runs_to_fuse[OF ctr_blk_hdr[where f=f] CB(2)]
        have eqe: "?c1⦇ctr := det_ctr ?c1 r⦈ = detach_eff cs r"
          by (simp add: detach_eff_alt A_def B_def det_ctr_def)
        show ?thesis
          apply (simp add: ru)
          apply runs_to_vcg
           apply (rule CB(1))
          apply (rule runs_to_weaken[OF CB2])
          apply clarsimp
          apply runs_to_vcg
          using ok fin[OF sstep_trans[OF stu]] eqe hu h3 by (auto simp: det_post_def)
      next
        case False
        show ?thesis using P ok False fin by (auto simp: det_post_def)
      qed
      done
  qed
qed


lemma det_post_01: "det_post cs r st p (Result v) t ⟹ v = 0 ∨ v = 1"
  by (auto simp: det_post_def split: if_splits)

lemma ms_solver_remove_clause'_hdr_partial:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_solver_remove_clause' p r ∙ s ?⦃λres t. res = Result 1 ⟶ hdr t p f = hdr s p f⦄"
  unfolding rm_unf heap_w8.assume_with_fresh_stack_ptr_def heap_w8.assume_stack_alloc_def on_exit'_def
  supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_solver_detach_clause'_hdr[OF rep wf, where f=f and r=r]], runs_to_vcg]
    runs_to_partial_weaken[OF ms_solver_locked'_hdr[where f=f], runs_to_vcg]
    runs_to_partial_weaken[OF rm_tail_hdr[where f=f], runs_to_vcg]
  by (runs_to_vcg; use det_post_01 in ‹fastforce simp: heap_w8.stack_ptr_release_def heap_w8.stack_ptr_acquire_def›)

lemma ms_solver_remove_clause'_hdr:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and nx: "¬ a_xfield (ar cs)"
    and lr: "length (rsn cs) = nv cs"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. (sstep s p {} t ∧ rm_post cs r p res t) ∧
           (res = Result 1 ⟶ hdr t p f = hdr s p f)⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_remove_clause'_hdr_partial[OF rep wf, where f=f]
        ms_solver_remove_clause'_spec[OF rep wf nx lr]]]) simp


section ‹3.5.4 ‹ms_solver_remove_satisfied››

subsection ‹The root vector during the compaction loop›

text ‹The processed vector: ‹learnts› (‹lr›) or ‹clauses›.›
definition rf :: "bool ⇒ cvf" where
  "rf lr = (if lr then CLearnts else CClauses)"

definition rset :: "bool ⇒ 32 word list ⇒ cst ⇒ cst" where
  "rset lr V c = (if lr then c⦇lrn := V⦈ else c⦇cls := V⦈)"

lemma cupd_rf: "cupd (rf lr) (λ_. V) c = rset lr V c"
  by (simp add: rf_def rset_def)

lemma cget_rf: "cget (rf lr) c = roots_of c lr"
  by (simp add: rf_def roots_of_def)

lemma rset_sel [simp]:
  "failed (rset lr V c) = failed c" "ar (rset lr V c) = ar c" "ass (rset lr V c) = ass c"
  "nv (rset lr V c) = nv c" "rsn (rset lr V c) = rsn c" "trail (rset lr V c) = trail c"
  "clits (rset lr V c) = clits c" "cl (rset lr V c) = cl c" "lvl (rset lr V c) = lvl c"
  "cst.wl (rset lr V c) = cst.wl c" "tlim (rset lr V c) = tlim c"
  by (simp_all add: rset_def clits_def cl_def fun_eq_iff)

lemma rset_derived [simp]:
  "lk_val (rset lr V c) = lk_val c" "locked (rset lr V c) = locked c" "lv (rset lr V c) = lv c"
  "true_lit (rset lr V c) = true_lit c"
  by (simp_all add: fun_eq_iff lk_val_def locked_def lv_def true_lit_def)

lemma sat_scan_cong: "nv c = nv c' ⟹ ass c = ass c' ⟹ sat_scan c L = sat_scan c' L"
  by (induction L) simp_all

lemma rset_rset [simp]: "rset lr V (rset lr W c) = rset lr V c"
  by (simp add: rset_def)

lemma mark_dirty_rset: "mark_dirty x (rset lr V c) = rset lr V (mark_dirty x c)"
  by (simp add: mark_dirty_def rset_def)

lemma detach_rset: "detach_eff (rset lr V c) r = rset lr V (detach_eff c r)"
  unfolding detach_eff_def Let_def rset_sel mark_dirty_rset by (simp add: rset_def)

lemma remove_rset: "remove_eff (rset lr V c) r = rset lr V (remove_eff c r)"
  unfolding remove_eff_unfold Let_def rset_sel rset_derived detach_rset by (simp add: rset_def)

lemma rm_eff_rset: "rm_eff (rset lr V c) r b = rset lr V (rm_eff c r b)"
  unfolding rm_eff_def Let_def rset_sel detach_rset by (simp add: rset_def)


text ‹‹w8_stack_wrapY› (BCP3.thy) with the root validity needed by
  ‹guard_with_fresh_stack_ptr› (as ‹pg_lbool_wrap› of Propagate2.thy).›
lemma w8_stack_wrapV:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(8 word) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_w8.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_w8.stack_ptr_release 1 ptr t) ∧ R r (heap_w8.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w8.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w8_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(8 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_w8.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w8_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    moreover have "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
    ultimately show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ sstep s p Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed


subsection ‹Loop body›

definition rs_cell where
  "rs_cell p refs i kept sp ≡ do {
     guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
     reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
     ret'_Bool'1 ← liftE (ms_solver_satisfied' p reference sp);
     when (ret'_Bool'1 = 0) (throw 0);
     condition (λs. heap_w8 s sp ≠ 0)
       (do {
          guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
          reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
          ret'_Bool'1 ← liftE (ms_solver_remove_clause' p reference);
          when (ret'_Bool'1 = 0) (throw 0);
          return kept
        })
       (liftE (do {
          guard (λs. IS_VALID(32 word) s (refs +⇩p uint kept));
          guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
          modify (heap_w32_update (λa. a(refs +⇩p uint kept := a (refs +⇩p uint i))));
          return (kept + 1)
        }))
   }"

definition rs_body where
  "rs_body p roots refs ≡ λ(i, kept). do {
     kept ← heap_w8.guard_with_fresh_stack_ptr 1 (λt. UNIV) (rs_cell p refs i kept);
     liftE (do {
       (i, kept) ← return (i + 1, kept);
       guard (λs. IS_VALID(MsCRefVec_C) s roots);
       return (i, kept)
     })
   }"

lemmas rs_unf = ms_solver_remove_satisfied'_def[folded rs_cell_def, folded rs_body_def]



lemma sat_alloc_hdr: "sat_alloc p c out i ∙ s ?⦃λ_ t. hdr t p f = hdr s p f⦄"
  unfolding sat_alloc_def heap_MsLbool_C.assume_with_fresh_stack_ptr_def
    heap_MsLbool_C.assume_stack_alloc_def on_exit'_def
  supply runs_to_partial_weaken[OF ms_solver_value'_hdr[where v="cvp p f"], runs_to_vcg]
    runs_to_partial_weaken[OF solver_fail'_hdr[where f=f], runs_to_vcg]
  by (runs_to_vcg; simp add: heap_MsLbool_C.stack_ptr_release_def heap_MsLbool_C.stack_ptr_acquire_def)

lemma ms_solver_satisfied'_hdr: "ms_solver_satisfied' p r out ∙ s ?⦃λ_ t. hdr t p f = hdr s p f⦄"
  unfolding sat_unf
  supply runs_to_partial_weaken[OF sat_alloc_hdr[where f=f], runs_to_vcg]
    runs_to_partial_weaken[OF solver_fail'_hdr[where f=f], runs_to_vcg]
  apply runs_to_vcg
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. hdr u p f = hdr s p f"])
     apply (all ‹(clarsimp)?›)
     apply (all ‹(runs_to_vcg)?›)
     apply simp_all
  done


subsection ‹Calls inside the loop, on the state with a partly compacted vector›

lemma rs_sat_step:
  assumes rep: "solver_rep s p (rset lr V c)" and wf: "solver_wf (drop_refs R c)"
    and rdb: "r ∈ db_refs c" "r ∉ R"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_satisfied' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ res = Result 1 ∧
     solver_rep t p (rset lr V c) ∧ heap_w8 t out = (if sat_root c r then 1 else 0) ∧ hdr t p f = hdr s p f⦄"
proof -
  let ?c = "drop_refs R c"
  note w = solver_wfD[OF wf]
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  have aw: "arena_wf (ar (rset lr V c))" using wf_cwt_ok(2)[OF w(1) w(6) rdb] by simp
  have ok: "¬ failed c" "r ∈ arefs (ar c)" using wf_cwt_ok(1)[OF w(1) w(6) rdb] by (simp_all add: cwt_ok_def)
  have vl: "∀l∈set (clits c r). valid_lit (nv c) l" using W5_clause[OF w(6) rdb'] by simp
  have sc: "sat_scan (rset lr V c) (clits c r) = Some (sat_root c r)"
  proof -
    have "lbool_eq (lit_value (ass c) l) 0 ⟷ true_lit c l" if "l ∈ set (clits c r)" for l
      using L_VAL(1)[OF w(1) w(2), of l] vl that by (simp add: true_lit_def)
    then have "sat_scan c (clits c r) = Some (sat_root c r)"
      using sat_scan_valid[of "clits c r" c] vl by (auto simp: valid_lit_def sat_root_def)
    then show ?thesis using sat_scan_cong[of "rset lr V c" c] by simp
  qed
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_satisfied'_hdr[where f=f]
          ms_solver_satisfied'_spec[OF rep aw vo lo]]])
       (use ok sc in ‹simp add: sat_post_def›)
qed

lemma rs_rm_step:
  assumes rep: "solver_rep s p (rset lr V c)" and wf: "solver_wf (drop_refs R c)"
    and rdb: "r ∈ db_refs c" "r ∉ R"
    and lk: "locked c r ⟹ lv c (lit_var (clits c r ! 0)) = 0"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (rset lr V (remove_eff c r)) ∧
       solver_wf (drop_refs (insert r R) (remove_eff c r)) ∧ hdr t p f = hdr s p f) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  note w = solver_wfD[OF wf]
  have aw: "arena_wf (ar (rset lr V c))" using wf_cwt_ok(2)[OF w(1) w(6) rdb] by simp
  have nx: "¬ a_xfield (ar (rset lr V c))" using w(6) by (simp add: W5_def)
  have lr: "length (rsn (rset lr V c)) = nv (rset lr V c)" using w(1) by (simp add: W0_def)
  have e: "rm_eff (rset lr V c) r (lk_val (rset lr V c) r) = rset lr V (remove_eff c r)"
    using wf_lk_val[OF wf rdb] by (simp add: rm_eff_rset remove_eff_rm)
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_remove_clause'_hdr[OF rep aw nx lr, where f=f]])
       (use e remove_wf[OF wf rdb lk] in ‹auto simp: rm_post_def›)
qed


subsection ‹Abstract loop state›

definition rs_R :: "cst ⇒ bool ⇒ nat ⇒ 32 word list" where
  "rs_R cs lr i = filter (sat_root cs) (take i (roots_of cs lr))"

definition rs_K :: "cst ⇒ bool ⇒ nat ⇒ 32 word list" where
  "rs_K cs lr i = filter (λr. ¬ sat_root cs r) (take i (roots_of cs lr))"

text ‹After ‹i› iterations: the removed clauses so far, and the vector holding
  the kept ones followed by the untouched suffix.›
definition rs_c :: "cst ⇒ bool ⇒ nat ⇒ cst" where
  "rs_c cs lr i = foldl remove_eff cs (rs_R cs lr i)"

definition rs_V :: "cst ⇒ bool ⇒ nat ⇒ 32 word list" where
  "rs_V cs lr i = rs_K cs lr i @ drop (length (rs_K cs lr i)) (roots_of cs lr)"

lemma rs_K_len: "length (rs_K cs lr i) ≤ i"
  using length_filter_le[of _ "take i (roots_of cs lr)"] by (simp add: rs_K_def)

lemma rs_V_len: "length (rs_V cs lr i) = length (roots_of cs lr)"
proof -
  have "length (rs_K cs lr i) ≤ length (roots_of cs lr)"
    using length_filter_le[of _ "take i (roots_of cs lr)"] by (simp add: rs_K_def)
  then show ?thesis by (simp add: rs_V_def)
qed

lemma rs_V_nth: "i < length (roots_of cs lr) ⟹ rs_V cs lr i ! i = roots_of cs lr ! i"
  using rs_K_len[of cs lr i] by (simp add: rs_V_def nth_append)

lemma take_Suc_nth': "i < length xs ⟹ take (Suc i) xs = take i xs @ [xs ! i]"
  by (simp add: take_Suc_conv_app_nth)

lemma rs_step:
  assumes "i < length (roots_of cs lr)"
  defines "r ≡ roots_of cs lr ! i"
  shows "rs_R cs lr (Suc i) = rs_R cs lr i @ (if sat_root cs r then [r] else [])"
    "rs_K cs lr (Suc i) = rs_K cs lr i @ (if sat_root cs r then [] else [r])"
  using take_Suc_nth'[OF assms(1)] by (simp_all add: rs_R_def rs_K_def r_def)

lemma rs_V_upd:
  assumes i: "i < length (roots_of cs lr)" and ns: "¬ sat_root cs (roots_of cs lr ! i)"
  shows "(rs_V cs lr i)[length (rs_K cs lr i) := roots_of cs lr ! i] = rs_V cs lr (Suc i)"
proof -
  let ?O = "roots_of cs lr" and ?K = "rs_K cs lr i"
  have k: "length ?K < length ?O" using rs_K_len[of cs lr i] i by linarith
  have d: "drop (length ?K) ?O = ?O ! length ?K # drop (Suc (length ?K)) ?O" using k by (simp add: Cons_nth_drop_Suc)
  show ?thesis using rs_step(2)[OF i] ns d by (simp add: rs_V_def list_update_append)
qed

lemma rs_R_distinct_notin:
  assumes "distinct (roots_of cs lr)" "i < length (roots_of cs lr)"
  shows "roots_of cs lr ! i ∉ set (rs_R cs lr i)"
proof
  assume "roots_of cs lr ! i ∈ set (rs_R cs lr i)"
  then have "roots_of cs lr ! i ∈ set (take i (roots_of cs lr))" by (simp add: rs_R_def)
  then obtain j where j: "j < i" "roots_of cs lr ! j = roots_of cs lr ! i" by (auto simp: in_set_conv_nth)
  then show False using assms nth_eq_iff_index_eq[of "roots_of cs lr" j i] by simp
qed

lemma rs_c_sel [simp]: "db_refs (rs_c cs lr i) = db_refs cs" "sat_root (rs_c cs lr i) = sat_root cs"
  "roots_of (rs_c cs lr i) lr' = roots_of cs lr'"
  by (simp_all add: rs_c_def db_refs_def roots_of_def)

lemma roots_db: "r ∈ set (roots_of cs lr) ⟹ r ∈ db_refs cs"
  by (auto simp: roots_of_def db_refs_def split: if_splits)

text ‹The loop end: the C state is ‹remove_satisfied_eff›.›
lemma rs_final:
  assumes w5: "W5 cs"
  shows "rset lr (rs_K cs lr (length (roots_of cs lr))) (rs_c cs lr (length (roots_of cs lr))) =
         remove_satisfied_eff cs lr"
proof -
  let ?R = "rs_removed cs lr" and ?c = "foldl remove_eff cs (rs_removed cs lr)"
  have R: "rs_R cs lr (length (roots_of cs lr)) = ?R" by (simp add: rs_R_def rs_removed_def)
  have K: "rs_K cs lr (length (roots_of cs lr)) = filter (λr. ¬ sat_root cs r) (roots_of cs lr)"
    by (simp add: rs_K_def)
  have e: "remove_satisfied_eff cs lr = ?c⦇cls := cls (remove_satisfied_eff cs lr), lrn := lrn (remove_satisfied_eff cs lr)⦈"
    by (simp add: remove_satisfied_eff_def remove_all_def drop_refs_def)
  show ?thesis
    using remove_satisfied_vectors[OF w5] unfolding rs_c_def R K
    by (subst e) (cases lr; simp add: rset_def roots_of_def)
qed

lemma rs_lk:
  assumes wf: "solver_wf cs" and d0: "dl cs = 0" and nu: "r ≠ cref_undef"
  shows "locked (foldl remove_eff cs R) r ⟹ lv (foldl remove_eff cs R) (lit_var (clits (foldl remove_eff cs R) r ! 0)) = 0"
proof -
  assume "locked (foldl remove_eff cs R) r"
  then have "locked cs r" by (rule foldl_remove_locked[OF nu])
  then show ?thesis using dl0_lv[OF solver_wfD(3)[OF wf] d0] by (auto simp: locked_def true_lit_def)
qed


subsection ‹The loop›

lemma mcvec_read:
  assumes rep: "solver_rep s p cs" and k: "k < length (cget f cs)"
  shows "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int k) ∧
         heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int k) = cget f cs ! k"
proof -
  have cr: "cref.rep s (cvp p f) (cget f cs)" by (rule solver_rep_cvec[OF rep])
  show ?thesis using cref.rep_cell_valid[OF cr, of k] cref.rep_cell_val[OF cr, of k] cref.rep_cap[OF cr]
      cref.rep_len[OF cr] k by simp
qed

lemma mcvec_size:
  "solver_rep s p cs ⟹ unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p f))) = length (cget f cs)"
  using cref.rep_len[OF solver_rep_cvec] by simp

lemma cget_rset [simp]: "cget (rf lr) (rset lr V c) = V"
  by (cases lr) (simp_all add: rf_def rset_def)

lemma cupd_rset [simp]: "cupd (rf lr) g (rset lr V c) = rset lr (g V) c"
  by (cases lr) (simp_all add: rf_def rset_def)

lemma upd_self_w32: "heap_w32_update (λa. a(x := a y)) s = heap_w32_update (λa. a(x := heap_w32 s y)) s"
  by (cases s) simp


definition rs_cpost where
  "rs_cpost cs lr refs p j r t ≡
     (∀k'. r = Result k' ⟶ unat k' = length (rs_K cs lr (Suc j)) ∧
        solver_rep t p (rset lr (rs_V cs lr (Suc j)) (rs_c cs lr (Suc j))) ∧
        solver_wf (drop_refs (set (rs_R cs lr (Suc j))) (rs_c cs lr (Suc j))) ∧
        MsCRefVec_C.data_C (hdr t p (rf lr)) = refs) ∧
     (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)"

lemma rs_cpost_frame:
  assumes "rs_cpost cs lr refs p j r t" "ptr_span X ∩ sfp t p = {}" "lframe (ptr_span X) t t'"
  shows "rs_cpost cs lr refs p j r t'"
proof -
  have h: "hdr t' p (rf lr) = hdr t p (rf lr)" by (rule hdr_lframe[OF assms(3)]) (use assms(2) span_sfp[of p t] in blast)
  have r: "solver_rep t' p c" if "solver_rep t p c" for c
    using solver_rep_frame[OF that assms(3) assms(2)] by simp
  have d: "Dead t' p" if "Dead t p"
    using Dead_frame[of t p "ptr_span X" t'] that assms(2,3) by blast
  show ?thesis using assms(1) r d h unfolding rs_cpost_def by auto
qed

lemma rs_cell_spec:
  fixes i k :: "64 word"
  assumes wf: "solver_wf cs" and d0: "dl cs = 0"
    and j: "j < length (roots_of cs lr)" and ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)"
    and rep1: "solver_rep s1 p (rset lr (rs_V cs lr j) (rs_c cs lr j))"
    and wfj: "solver_wf (drop_refs (set (rs_R cs lr j)) (rs_c cs lr j))"
    and rf1: "MsCRefVec_C.data_C (hdr s1 p (rf lr)) = refs"
    and vo: "IS_VALID(8 word) s1 sp" and lo: "sloc s1 p (ptr_span sp)"
  shows "rs_cell p refs i k sp ∙ s1 ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
           (∃cs'. solver_rep t p cs') ∧ rs_cpost cs lr refs p j r t⦄"
proof -
  let ?O = "roots_of cs lr" and ?c = "rs_c cs lr j" and ?V = "rs_V cs lr j" and ?R = "rs_R cs lr j"
  let ?r = "?O ! j"
  note w = solver_wfD[OF wf]
  have Vj: "?V ! j = ?r" by (rule rs_V_nth[OF j])
  have lV: "length ?V = length ?O" by (rule rs_V_len)
  have ui: "uint i = int j" using ij by (simp add: uint_nat)
  have rd1: "IS_VALID(32 word) s1 (refs +⇩p uint i) ∧ heap_w32 s1 (refs +⇩p uint i) = ?r"
    using mcvec_read[OF rep1, of j "rf lr"] j lV Vj rf1 ui by simp
  have dist: "distinct ?O" using W5_distinct[OF w(6)] by (simp add: roots_of_def)
  have rdb: "?r ∈ db_refs ?c" using roots_db[of ?r cs lr] j by simp
  have rnot: "?r ∉ set ?R" by (rule rs_R_distinct_notin[OF dist j])
  have nu: "?r ≠ cref_undef" using W5_db_ref_ne_undef[OF w(6)] roots_db[of ?r cs lr] j by simp
  have lk: "locked ?c ?r ⟹ lv ?c (lit_var (clits ?c ?r ! 0)) = 0"
    using rs_lk[OF wf d0 nu, of ?R] by (simp add: rs_c_def)
  note SAT = runs_to_partial_runs_to_fuse[OF ms_solver_satisfied_unchanged_typing
               rs_sat_step[OF rep1 wfj rdb rnot vo lo, where f="rf lr"]]
  show ?thesis
    unfolding rs_cell_def
    apply runs_to_vcg
    using rd1 apply simp_all
    apply (rule runs_to_weaken[OF SAT])
    subgoal premises P for res t2
    proof -
      have st2: "sstep s1 p (ptr_span sp) t2" and rep2: "solver_rep t2 p (rset lr ?V ?c)" and res: "res = Result 1"
        and hw: "heap_w8 t2 sp = (if sat_root cs ?r then 1 else 0)" and h2: "hdr t2 p (rf lr) = hdr s1 p (rf lr)"
        and ty2: "heap_typing t2 = heap_typing s1"
        using P by (simp_all add: unchanged_typing_on_def equal_on_def fun_eq_iff)
      have rf2: "MsCRefVec_C.data_C (hdr t2 p (rf lr)) = refs" using h2 rf1 by simp
      have rd2: "IS_VALID(32 word) t2 (refs +⇩p uint i) ∧ heap_w32 t2 (refs +⇩p uint i) = ?r"
        using mcvec_read[OF rep2, of j "rf lr"] j lV Vj rf2 ui by simp
      have ty2X: "∀x∈ptr_span sp. heap_typing t2 x = heap_typing s1 x" using ty2 by simp
      show ?thesis
      proof (cases "sat_root cs ?r")
        case True
        note RM = rs_rm_step[OF rep2 wfj rdb rnot lk, where f="rf lr"]
        have eR: "rs_R cs lr (Suc j) = ?R @ [?r]" "rs_K cs lr (Suc j) = rs_K cs lr j"
          using rs_step[OF j] True by simp_all
        have eV: "rs_V cs lr (Suc j) = ?V" by (simp add: rs_V_def eR)
        have ec: "rs_c cs lr (Suc j) = remove_eff ?c ?r" by (simp add: rs_c_def eR)
        show ?thesis
          apply (simp add: res)
          apply runs_to_vcg
          using hw True rd2 apply simp_all
          apply (rule runs_to_weaken[OF RM])
           apply assumption
          subgoal premises Q for res3 t3
          proof -
            have st3: "sstep t2 p {} t3" using Q by simp
            note L = lstep_trans[OF st2 ty2X st3 lo]
            show ?thesis
            proof (cases "res3 = Result 1")
              case True
              then show ?thesis
                apply simp
                apply runs_to_vcg
                using Q L h2 rf1 kj eR eV ec by (auto simp: rs_cpost_def)
            next
              case False
              then have "res3 = Result 0 ∧ Dead t3 p" using Q by auto
              then show ?thesis
                apply simp
                apply runs_to_vcg
                using L by (auto simp: rs_cpost_def Dead_def)
            qed
          qed
          done
      next
        case False
        have eR: "rs_R cs lr (Suc j) = ?R" "rs_K cs lr (Suc j) = rs_K cs lr j @ [?r]"
          using rs_step[OF j] False by simp_all
        have kn: "unat k < length ?O" using kj rs_K_len[of cs lr j] j by linarith
        have uk: "uint k = int (unat k)" by (rule uint_nat)
        note W = solver_rep_cvec_set[OF rep2, of "int (unat k)" "rf lr" ?r]
        define t3 where "t3 = heap_w32_update (λh. h(refs +⇩p uint k := ?r)) t2"
        have W': "IS_VALID(32 word) t2 (refs +⇩p uint k) ∧ solver_rep t3 p (rset lr (?V[unat k := ?r]) ?c) ∧ sstep t2 p {} t3"
          using W[unfolded uk[symmetric]] kn lV rf2 by (simp add: t3_def)
        have eV: "?V[unat k := ?r] = rs_V cs lr (Suc j)" using rs_V_upd[OF j False] kj by simp
        have k1: "unat (k + 1) = Suc (unat k)"
          by (rule unat_suc_64[OF kn, of "MsCRefVec_C.size_C (hdr t2 p (rf lr))"]) (use mcvec_size[OF rep2, of "rf lr"] lV in simp)
        note L = lstep_trans[OF st2 ty2X W'[THEN conjunct2, THEN conjunct2] lo]
        have h3: "hdr t3 p (rf lr) = hdr t2 p (rf lr)" by (simp add: t3_def)
        show ?thesis
          apply (simp add: res)
          apply runs_to_vcg
          using hw False rd2 W' apply (simp_all add: upd_self_w32 t3_def[symmetric])
          using L W' eV eR k1 kj h2 h3 rf1 wfj ty2 by (auto simp: rs_cpost_def rs_c_def)
      qed
    qed
    done
qed

definition rs_inv where
  "rs_inv cs lr refs p j t ≡ j ≤ length (roots_of cs lr) ∧
     solver_rep t p (rset lr (rs_V cs lr j) (rs_c cs lr j)) ∧
     solver_wf (drop_refs (set (rs_R cs lr j)) (rs_c cs lr j)) ∧
     MsCRefVec_C.data_C (hdr t p (rf lr)) = refs"

lemma rs_body_spec:
  fixes i k :: "64 word"
  assumes wf: "solver_wf cs" and d0: "dl cs = 0"
    and j: "j < length (roots_of cs lr)" and ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)"
    and I: "rs_inv cs lr refs p j u"
  shows "rs_body p (cvp p (rf lr)) refs (i, k) ∙ u ⦃λr t. sstep u p {} t ∧
           (∀v. r = Result v ⟶ unat (fst v) = Suc j ∧ unat (snd v) = length (rs_K cs lr (Suc j)) ∧
               rs_inv cs lr refs p (Suc j) t) ∧
           (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have rep: "solver_rep u p (rset lr (rs_V cs lr j) (rs_c cs lr j))" using I by (simp add: rs_inv_def)
  show ?thesis
    unfolding rs_body_def prod.case
    apply runs_to_vcg
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using A(1) by simp
      have W: "rs_cell p refs i k ptr ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d u) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep u p {} (heap_w8.stack_ptr_release 1 ptr t) ∧ rs_cpost cs lr refs p j r (heap_w8.stack_ptr_release 1 ptr t)⦄"
      proof (rule w8_stack_wrapV[OF rep al])
        fix s1 assume r1: "solver_rep s1 p (rset lr (rs_V cs lr j) (rs_c cs lr j))" and "sfp s1 p = sfp u p"
          and v1: "IS_VALID(8 word) s1 ptr" and l1: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) u s1"
        have dj: "ptr_span ptr ∩ sfp u p = {}" using l1 ‹sfp s1 p = sfp u p› by (auto simp: sloc_def)
        have h1: "hdr s1 p (rf lr) = hdr u p (rf lr)" by (rule hdr_lframe[OF f1]) (use dj span_sfp[of p u] in blast)
        have rf1: "MsCRefVec_C.data_C (hdr s1 p (rf lr)) = refs" using h1 I by (simp add: rs_inv_def)
        have wfj: "solver_wf (drop_refs (set (rs_R cs lr j)) (rs_c cs lr j))" using I by (simp add: rs_inv_def)
        show "rs_cell p refs i k ptr ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ {}) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
             (∃cs'. solver_rep t p cs') ∧ rs_cpost cs lr refs p j r t⦄"
          by (rule rs_cell_spec[OF wf d0 j ij kj r1 wfj rf1 v1 l1])
      next
        fix r t assume "rs_cpost cs lr refs p j r t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t)"
        then show "rs_cpost cs lr refs p j r (heap_w8.stack_ptr_release 1 ptr t)" by (rule rs_cpost_frame)
      qed
      have i1: "unat (i + 1) = Suc j"
        using unat_suc_64[of i "length (roots_of cs lr)" "MsCRefVec_C.size_C (hdr u p (rf lr))"] mcvec_size[OF rep, of "rf lr"]
          rs_V_len[of cs lr j] j ij by simp
      show ?thesis
        apply (simp only: One_nat_def[symmetric])
        apply (rule runs_to_weaken[OF W])
        subgoal premises Q for r t
        proof (cases "∃v. r = Result v")
          case True
          then obtain v where Result: "r = Result v" by blast
          let ?t = "heap_w8.stack_ptr_release 1 ptr t"
          have P: "unat v = length (rs_K cs lr (Suc j))" "solver_rep ?t p (rset lr (rs_V cs lr (Suc j)) (rs_c cs lr (Suc j)))"
            "solver_wf (drop_refs (set (rs_R cs lr (Suc j))) (rs_c cs lr (Suc j)))" "MsCRefVec_C.data_C (hdr ?t p (rf lr)) = refs"
            using Q Result by (simp_all add: rs_cpost_def)
          have vv: "IS_VALID(MsCRefVec_C) ?t (cvp p (rf lr))" by (rule solver_cvp_valid[OF solver_rep_valid[OF P(2)]])
          show ?thesis
            using Q Result
            apply simp
            apply runs_to_vcg
            using vv P i1 j by (simp_all add: rs_inv_def)
        next
          case False
          then show ?thesis using Q by (auto simp: rs_cpost_def)
        qed
        done
    qed
    done
qed

lemma rs_init: "rset lr (rs_V cs lr 0) (rs_c cs lr 0) = cs" "rs_R cs lr 0 = []" "rs_K cs lr 0 = []" "rs_c cs lr 0 = cs"
  by (cases lr; simp add: rset_def rs_V_def rs_K_def rs_R_def rs_c_def roots_of_def)+

lemma rf_ne: "&(p→[cvname (rf lr)]) = &(p→[''clauses_C'']) ∨ &(p→[cvname (rf lr)]) = &(p→[''learnts_C''])"
  by (cases lr) (simp_all add: rf_def)

lemma rs_loop:
  fixes lr :: bool
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and d0: "dl cs = 0"
  defines "refs ≡ MsCRefVec_C.data_C (hdr s p (rf lr))" and "n ≡ length (roots_of cs lr)"
  shows "whileLoop (λ(i, kept) s. i < MsCRefVec_C.size_C (hdr s p (rf lr))) (rs_body p (cvp p (rf lr)) refs) (0, 0 :: 64 word) ∙ s
    ⦃λr t. sstep s p {} t ∧ (∀v. r = Result v ⟶ unat (snd v) = length (rs_K cs lr n) ∧ rs_inv cs lr refs p n t) ∧
           (∀e :: 8 word. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof (rule runs_to_whileLoop_exn'[where
     I="λr u. sstep s p {} u ∧ (∀v :: 64 word × 64 word. r = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv cs lr refs p j u)) ∧
              (∀e :: 8 word. r = Exn e ⟶ e = 0 ∧ Dead u p)" and
     R="measure (λ((i, k), t). n - unat i)"])
  fix ik :: "64 word × 64 word" and u
  assume I: "sstep s p {} u ∧ (∀v. Result ik = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv cs lr refs p j u)) ∧
              (∀e :: 8 word. Result ik = Exn e ⟶ e = 0 ∧ Dead u p)"
    and C: "(case ik of (i, kept) ⇒ λs. i < MsCRefVec_C.size_C (hdr s p (rf lr))) u"
  obtain i k where ik: "ik = (i, k)" by (cases ik)
  obtain j where ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)" and inv: "rs_inv cs lr refs p j u"
    and st: "sstep s p {} u" using I ik by auto
  have ru: "solver_rep u p (rset lr (rs_V cs lr j) (rs_c cs lr j))" using inv by (simp add: rs_inv_def)
  have jn: "j < n" using C ik ij mcvec_size[OF ru, of "rf lr"] rs_V_len[of cs lr j]
    by (simp add: word_less_nat_alt n_def)
  show "rs_body p (cvp p (rf lr)) refs ik ∙ u ⦃λr t. (sstep s p {} t ∧
          (∀v. r = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv cs lr refs p j t)) ∧
          (∀e :: 8 word. r = Exn e ⟶ e = 0 ∧ Dead t p)) ∧ (∀b. r = Result b ⟶ ((b, t), ik, u) ∈ measure (λ((i, k), t). n - unat i))⦄"
    unfolding ik
    apply (rule runs_to_weaken[OF rs_body_spec[OF wf d0 jn[unfolded n_def] ij kj inv]])
    using sstep_trans[OF st] ij jn by auto
next
  show "wf (measure (λ((i, k), t). n - unat i))" by simp
next
  show "sstep s p {} s ∧ (∀v. Result (0, 0) = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv cs lr refs p j s)) ∧
        (∀e :: 8 word. Result (0::64 word, 0::64 word) = Exn e ⟶ e = 0 ∧ Dead s p)"
    using rep wf rs_init by (simp add: rs_inv_def refs_def)
next
  fix v :: "64 word × 64 word" and u
  assume I: "sstep s p {} u ∧ (∀v'. Result v = Result v' ⟶ (∃j. unat (fst v') = j ∧ unat (snd v') = length (rs_K cs lr j) ∧ rs_inv cs lr refs p j u)) ∧
              (∀e :: 8 word. Result v = Exn e ⟶ e = 0 ∧ Dead u p)"
    and C: "¬ (case v of (i, kept) ⇒ λs. i < MsCRefVec_C.size_C (hdr s p (rf lr))) u"
  obtain i k where v: "v = (i, k)" by (cases v)
  obtain j where ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)" and inv: "rs_inv cs lr refs p j u"
    using I v by auto
  have ru: "solver_rep u p (rset lr (rs_V cs lr j) (rs_c cs lr j))" using inv by (simp add: rs_inv_def)
  have "n ≤ j" using C v ij mcvec_size[OF ru, of "rf lr"] rs_V_len[of cs lr j]
    by (simp add: word_less_nat_alt n_def)
  then have "j = n" using inv by (simp add: rs_inv_def n_def)
  then show "sstep s p {} u ∧ (∀v'. Result v = Result v' ⟶ unat (snd v') = length (rs_K cs lr n) ∧ rs_inv cs lr refs p n u) ∧
              (∀e :: 8 word. Result v = Exn e ⟶ e = 0 ∧ Dead u p)"
    using v kj inv I by simp
next
  fix e :: "8 word" and u
  assume I: "sstep s p {} u ∧ (∀v' :: 64 word × 64 word. Exn e = Result v' ⟶ (∃j. unat (fst v') = j ∧ unat (snd v') = length (rs_K cs lr j) ∧ rs_inv cs lr refs p j u)) ∧
              (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p)"
  then show "sstep s p {} u ∧ (∀v' :: 64 word × 64 word. Exn e = Result v' ⟶ unat (snd v') = length (rs_K cs lr n) ∧ rs_inv cs lr refs p n u) ∧
              (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p)" by simp
qed

theorem ms_solver_remove_satisfied'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and d0: "dl cs = 0"
  shows "ms_solver_remove_satisfied' p (cvp p (rf lr)) ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (remove_satisfied_eff cs lr)) ∨ (res = Result 0 ∧ Dead t p))⦄"
proof -
  note w = solver_wfD[OF wf]
  have fin: "(do { guard (λs. IS_VALID(MsCRefVec_C) s (cvp p (rf lr)));
                  modify (heap_MsCRefVec_C_update (λh. h(cvp p (rf lr) := MsCRefVec_C.size_C_update (λ_. k) (h (cvp p (rf lr))))));
                  throw 1 }) ∙ t
        ⦃λr t'. (∀v. r = Result v ⟶ sstep s p {} t' ∧ (Result v = Result 1 ∧ solver_rep t' p (remove_satisfied_eff cs lr) ∨ Result v = Result 0 ∧ Dead t' p)) ∧
                (∀v. r = Exn v ⟶ sstep s p {} t' ∧ (Result v = Result (1::8 word) ∧ solver_rep t' p (remove_satisfied_eff cs lr) ∨ Result v = Result 0 ∧ Dead t' p))⦄"
    if st: "sstep s p {} t" and kn: "unat k = length (rs_K cs lr (length (roots_of cs lr)))"
      and inv: "rs_inv cs lr (MsCRefVec_C.data_C (hdr s p (rf lr))) p (length (roots_of cs lr)) t" for t and k :: "64 word"
  proof -
    let ?n = "length (roots_of cs lr)"
    let ?V = "rs_V cs lr ?n" and ?K = "rs_K cs lr ?n" and ?c = "rs_c cs lr ?n"
    have rt: "solver_rep t p (rset lr ?V ?c)" using inv by (simp add: rs_inv_def)
    have kl: "length ?K ≤ length ?V" using rs_V_len[of cs lr ?n] rs_K_len[of cs lr ?n] by simp
    note U = solver_rep_cvec_size_upd[OF rt, of "λ_. k" "rf lr"]
    have tk: "take (length ?K) (?V @ xs) = ?K" for xs using kl by (simp add: rs_V_def)
    have U': "solver_rep (heap_MsCRefVec_C_update (λh. h(cvp p (rf lr) := MsCRefVec_C.size_C_update (λ_. k) (h (cvp p (rf lr))))) t) p
                (remove_satisfied_eff cs lr) ∧
              sstep t p {} (heap_MsCRefVec_C_update (λh. h(cvp p (rf lr) := MsCRefVec_C.size_C_update (λ_. k) (h (cvp p (rf lr))))) t)"
      using U kn kl tk rs_final[OF w(6), of lr] by simp
    show ?thesis
      apply runs_to_vcg
      using solver_cvp_valid[OF solver_rep_valid[OF rt]] U' sstep_trans[OF st] by auto
  qed
  show ?thesis
    unfolding rs_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule solver_fail'_vcg0[OF rep])
      using rf_ne[of p lr] span_sfp[of p s] by (auto intro!: sstepI[where B="{}"] simp: sfresh_def)
    subgoal by (rule solver_cvp_valid[OF solver_rep_valid[OF rep]])
    subgoal
      apply (rule runs_to_weaken[OF rs_loop[OF rep wf d0]])
      using fin by auto
    subgoal by (rule solver_cvp_valid[OF solver_rep_valid[OF rep]])
    subgoal
      apply (rule runs_to_weaken[OF rs_loop[OF rep wf d0]])
      using fin by auto
    done
qed

corollary ms_solver_remove_satisfied'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and d0: "dl cs = 0"
  shows "ms_solver_remove_satisfied' p (cvp p (rf lr)) ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (remove_satisfied_eff cs lr) ∧ solver_wf (remove_satisfied_eff cs lr)) ∨
      (res = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_remove_satisfied'_spec[OF rep wf d0]])
     (use remove_satisfied_wf[OF wf d0] in auto)

text ‹The two calls of ‹ms_solver_simplify›.›
lemma rf_simps [simp]: "cvp p (rf True) = PTR(MsCRefVec_C) &(p→[''learnts_C''])"
  "cvp p (rf False) = PTR(MsCRefVec_C) &(p→[''clauses_C''])"
  by (simp_all add: rf_def)


end
