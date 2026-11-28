(* Layer 5: C-level specification of the prefix of ms_solver_simplify
   (c/minisat_maintain.c) up to its ms_solver_check_garbage call, over the
   AutoCorres2 abstraction.  The rest of the function (check_garbage,
   rebuild_order_heap, the simpDB updates) is the opaque continuation
   simp_tail, taken as a hypothesis so that the specs of those functions can
   be composed later. *)
theory Maintain2
  imports Maintain Propagate3
begin

section ‹The continuation after the two ‹remove_satisfied› calls›

definition simp_tail :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "simp_tail solver out ≡ do {
    guard (λs. IS_VALID(MsSolver_C) s solver);
    fraction ← gets (λs. garbage_frac_C (heap_MsSolver_C s solver));
    ret'_Bool'1 ← ms_solver_check_garbage' solver fraction;
    condition (λs. ret'_Bool'1 = 0)
      (return 0)
      (do {
         ret'_Bool'1 ← ms_solver_rebuild_order_heap' solver;
         condition (λs. ret'_Bool'1 = 0)
           (return 0)
           (do {
              guard (λs. IS_VALID(MsSolver_C) s solver);
              condition (λs. 0x7FFFFFFF < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s solver)))
                (solver_fail' solver)
                (condition (λs. 0x7FFFFFFFFFFFFFFF < clauses_literals_C (heap_MsSolver_C s solver))
                   (solver_fail' solver)
                   (condition (λs. 0x7FFFFFFFFFFFFFFF - clauses_literals_C (heap_MsSolver_C s solver)
                                   < learnts_literals_C (heap_MsSolver_C s solver))
                      (solver_fail' solver)
                      (do {
                         modify (λs. heap_MsSolver_C_map solver
                                (λ_. simpDB_assigns_C_update
                                      (λr. UCAST(64 → 32 signed) (MsIntVec_C.size_C (trail_C (heap_MsSolver_C s solver))))
                                      (heap_MsSolver_C s solver)) s);
                         modify (λs. heap_MsSolver_C_map solver
                                (λ_. simpDB_props_C_update
                                      (λr. UCAST(64 → 64 signed) (clauses_literals_C (heap_MsSolver_C s solver)) +
                                           UCAST(64 → 64 signed) (learnts_literals_C (heap_MsSolver_C s solver)))
                                      (heap_MsSolver_C s solver)) s);
                         guard (λs. IS_VALID(8 word) s out);
                         modify (heap_w8_update (λh. h(out := 1)));
                         return 1
                       })))
            })
       })
  }"

text ‹After the database removals.›
definition simp_rm :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "simp_rm solver out ≡ do {
     ret'_Bool'1 ← ms_solver_remove_satisfied' solver (PTR(MsCRefVec_C) &(solver→[''learnts_C'']));
     condition (λs. ret'_Bool'1 = 0)
       (return 0)
       (do {
          guard (λs. IS_VALID(MsSolver_C) s solver);
          ret ← gets (λs. remove_satisfied_C (heap_MsSolver_C s solver) ≠ 0);
          ret ← condition (λs. ret)
                  (do {
                     ret'_Bool'1 ← ms_solver_remove_satisfied' solver (PTR(MsCRefVec_C) &(solver→[''clauses_C'']));
                     return (if ret'_Bool'1 = 0 then 1 else (0::int))
                   })
                  (return 0);
          condition (λs. ret ≠ 0) (return 0) (simp_tail solver out)
        })
   }"

text ‹The scope of the stack cell ‹conflict›.›
definition simp_body :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ 32 word ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "simp_body solver out cf ≡ do {
     ret'_Bool'1 ← ms_solver_propagate' solver cf;
     condition (λs. ret'_Bool'1 = 0)
       (return 0)
       (do {
          guard (λs. IS_VALID(32 word) s cf);
          condition (λs. heap_w32 s cf ≠ 0xFFFFFFFF)
            (do {
               guard (λs. IS_VALID(MsSolver_C) s solver);
               modify (λs. heap_MsSolver_C_map solver (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s solver)) s);
               guard (λs. IS_VALID(8 word) s out);
               modify (heap_w8_update (λh. h(out := 0)));
               return 1
             })
            (do {
               guard (λs. IS_VALID(MsSolver_C) s solver);
               ret ← gets (λs. 0 ≤ sint (simpDB_assigns_C (heap_MsSolver_C s solver)));
               ret ← gets (λs. ret ∧ MsIntVec_C.size_C (trail_C (heap_MsSolver_C s solver)) =
                                     SCAST(32 signed → 64) (simpDB_assigns_C (heap_MsSolver_C s solver)));
               ret ← condition (λs. ret) (return 1)
                       (gets (λs. if 0 < sint (simpDB_props_C (heap_MsSolver_C s solver)) then 1 else (0::int)));
               condition (λs. ret ≠ 0)
                 (do {
                    guard (λs. IS_VALID(8 word) s out);
                    modify (heap_w8_update (λh. h(out := 1)));
                    return 1
                  })
                 (simp_rm solver out)
             })
        })
   }"

lemmas simp_unf = ms_solver_simplify'_def[folded simp_tail_def, folded simp_rm_def, folded simp_body_def]



section ‹‹ms_solver_propagate› keeps the typing of the conflict cell›

lemma heap_typing_solver_map [simp]: "heap_typing (heap_MsSolver_C_map p f s) = heap_typing s"
  by (simp add: heap_MsSolver_C_map_def)

lemma pg_fin_typ: "pg_fin p cf cfl np ∙ t ?⦃λ_ u. heap_typing u = heap_typing t⦄"
  unfolding pg_fin_def solver_fail'_def
  by runs_to_vcg

lemma ms_solver_propagate'_spec_ty:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ pg_post cs cs' (heap_w32 t cf))) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c0 = "clean_all_eff cs"
  have po0: "PO ?c0" by (rule PO_entry[OF wf okc])
  have pr0: "prel2 cs ?c0" by (rule pg_prel2_clean_all[OF wf])
  show ?thesis
    unfolding pg_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_wf[OF rep wf]])
    subgoal premises H for r t0
    proof -
      have r1: "r = Result 1" and rt0: "solver_rep t0 p ?c0" and st0: "sstep s p {} t0" using H by simp_all
      note OUT = pg_outer_spec[OF rt0 refl po0 pr0]
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule solver_rep_valid[OF rt0])
        apply (rule runs_to_weaken[OF OUT])
        apply (rule conjI)
         prefer 2
        subgoal for r t
          using sstep_trans[OF st0, of "{}" t] sstep_mono[of s p "{}" t "ptr_span cf"]
            sstep_typing_out[of s p "{}" t "ptr_span cf"] loc by auto
        apply (intro allI impI)
        subgoal premises Q for r t v
        proof -
          obtain cfl np where v: "v = (cfl, np)" by (cases v)
          have st: "sstep s p {} t" by (rule sstep_trans[OF st0]) (use Q in simp)
          have tyt: "∀x∈ptr_span cf. heap_typing t x = heap_typing s x"
            by (rule sstep_typing_out[OF st loc]) simp
          obtain c where rt: "solver_rep t p c" and prc: "prel2 cs c"
            and md: "(cfl = 0xFFFFFFFF ∧ PO c ∧ qh c = length (trail c)) ∨ (∃qc. CM c cfl qc)"
            using Q v by auto
          note CF2 = pg_cf_step[OF st loc vc]
          have pp: "pfin_ok np c ⟹ pg_post cs (pctr np c) cfl"
            unfolding pg_post_def by (intro exI[of _ c] exI[of _ np]) (use prc md in ‹simp add: cref_undef_def›)
          show ?thesis
            unfolding v prod.case
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF pg_fin_typ
                      pg_fin_spec[OF rt CF2[THEN conjunct2] CF2[THEN conjunct1]]]])
            subgoal for r' t'
              using sstep_trans[OF st, of "ptr_span cf" t'] pp tyt by (cases "pfin_ok np c") auto
            done
        qed
        done
    qed
    done
qed


section ‹A 32-bit stack cell around a solver step›

lemma w32_stack_wrapV:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(32 word) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(32 word) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_w32.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_w32.stack_ptr_release 1 ptr t) ∧ R r (heap_w32.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w32.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w32_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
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
    let ?t3 = "heap_w32.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w32_stack_release_local[OF al tyt])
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


section ‹Steps with a set of caller cells›

lemma xst_trans:
  assumes 1: "sstep s1 p X t" and ty1: "∀x∈X. heap_typing t x = heap_typing s1 x" and l: "sloc s1 p X"
    and 2: "sstep t p Y u" and sub: "Y ⊆ X" and ty2: "∀x∈X. heap_typing u x = heap_typing t x"
  shows "sstep s1 p X u ∧ (∀x∈X. heap_typing u x = heap_typing s1 x)"
proof -
  have lt: "sloc t p X" by (rule pg_sloc_step[OF 1 ty1 l])
  show ?thesis using sstep_trans_sloc[OF 1 2 sub lt] ty1 ty2 by simp
qed

lemma xst_trans0:
  assumes 1: "sstep s1 p X t" and ty1: "∀x∈X. heap_typing t x = heap_typing s1 x" and l: "sloc s1 p X"
    and 2: "sstep t p {} u"
  shows "sstep s1 p X u ∧ (∀x∈X. heap_typing u x = heap_typing s1 x)"
proof -
  have lt: "sloc t p X" by (rule pg_sloc_step[OF 1 ty1 l])
  have "∀x∈X. heap_typing u x = heap_typing t x" by (rule sstep_typing_out[OF 2 lt]) simp
  then show ?thesis using xst_trans[OF 1 ty1 l 2] by simp
qed

lemma out_write_step:
  fixes v :: "8 word"
  assumes rep: "solver_rep t p c" and l: "sloc t p (ptr_span out)"
  defines "t' ≡ heap_w8_update (λh. h(out := v)) t"
  shows "solver_rep t' p c ∧ sstep t p (ptr_span out) t' ∧ heap_typing t' = heap_typing t ∧ heap_w8 t' out = v"
proof -
  have fr: "lframe (ptr_span out) t t'" unfolding t'_def by (rule lframe_heap_w8_upd0) simp
  have dj: "ptr_span out ∩ sfp t p = {}" using l by (auto simp: sloc_def)
  have r: "solver_rep t' p c ∧ sfp t' p = sfp t p" by (rule solver_rep_frame[OF rep fr dj])
  have "sstep t p (ptr_span out) t'" by (rule sstepI[OF fr, where B="{}"]) (use r in ‹auto simp: sfresh_def›)
  then show ?thesis using r by (simp add: t'_def)
qed

lemma ok_write_step:
  assumes rep: "solver_rep t p c"
  defines "t' ≡ heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t p)) t"
  shows "solver_rep t' p (c⦇ok := False⦈) ∧ sstep t p {} t'"
proof -
  have R: "solver_rep t' p (c⦇ok := False⦈) ∧ sfp t' p = sfp t p"
    unfolding t'_def
    by (rule solver_rep_scalar_write[OF rep])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  have eq: "t' = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t p)))) t"
    unfolding t'_def by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span p) t t'"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  have "sstep t p {} t'" by (rule sstepI[OF fr, where B="{}"]) (use R span_sfp[of p t] in ‹auto simp: sfresh_def›)
  then show ?thesis using R by simp
qed


lemma sloc_step0:
  fixes q :: "'a::mem_type ptr"
  assumes st: "sstep t p {} u" and l: "sloc t p (ptr_span q)" and v: "IS_VALID('a) t q"
  shows "sloc u p (ptr_span q) ∧ IS_VALID('a) u q"
proof -
  obtain B where b: "sfresh t (sfp t p) B" "lframe (sfp t p ∪ B ∪ {}) t u" using st by (auto simp: sstep_def)
  have dj: "ptr_span q ∩ (sfp t p ∪ B ∪ {}) = {}" using l b(1) by (auto simp: sloc_def sfresh_def)
  have vu: "IS_VALID('a) u q" using lframe_valid[OF b(2) dj] v by simp
  have ty: "∀x∈ptr_span q. heap_typing u x = heap_typing t x" using lframe_typing_out[OF b(2)] dj by blast
  have "sloc u p (ptr_span q)" by (rule pg_sloc_step[OF sstep_mono[OF st] ty l]) simp
  then show ?thesis using vu by simp
qed

lemmas rs_learnts = ms_solver_remove_satisfied'_wf[where lr=True, unfolded rf_simps]
lemmas rs_clauses = ms_solver_remove_satisfied'_wf[where lr=False, unfolded rf_simps]

lemma simp_rm_spec:
  assumes rep: "solver_rep t p c1" and wf1: "solver_wf c1" and d1: "dl c1 = 0"
    and lo: "sloc t p (ptr_span out)" and vo: "IS_VALID(8 word) t out"
    and TL: "⋀u. solver_rep u p (simp_removed c1) ⟹ sstep t p {} u ⟹ sloc u p (ptr_span out) ⟹ IS_VALID(8 word) u out ⟹
               simp_tail p out ∙ u ⦃λr v. sstep u p (ptr_span out) v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧
                                   (∃c'. solver_rep v p c') ∧ Tc r v⦄"
  shows "simp_rm p out ∙ t ⦃λr u. sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
                                  (∃c'. solver_rep u p c') ∧ ((r = Result 0 ∧ Dead u p) ∨ Tc r u)⦄"
proof -
  let ?c2 = "remove_satisfied_eff c1 True"
  have wf2: "solver_wf ?c2" by (rule remove_satisfied_wf[OF wf1 d1])
  have d2: "dl ?c2 = 0" using d1 by simp
  have ty0: "∀x∈ptr_span out. heap_typing u x = heap_typing t x" if "sstep t p {} u" for u
    by (rule sstep_typing_out[OF that lo]) simp
  have tail: "simp_tail p out ∙ u ⦃λr v. sstep t p (ptr_span out) v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing t x) ∧
                (∃c'. solver_rep v p c') ∧ ((r = Result 0 ∧ Dead v p) ∨ Tc r v)⦄"
    if ru: "solver_rep u p (simp_removed c1)" and su: "sstep t p {} u" for u
  proof -
    note L = sloc_step0[OF su lo vo]
    show ?thesis
      by (rule runs_to_weaken[OF TL[OF ru su L[THEN conjunct1] L[THEN conjunct2]]])
         (use sstep_trans[OF su] ty0[OF su] in auto)
  qed
  have dead: "sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
      (∃c'. solver_rep u p c') ∧ ((Result (0::8 word) = Result 0 ∧ Dead u p) ∨ Tc (Result 0) u)"
    if "sstep t p {} u" "Dead u p" for u
    using that sstep_mono[of t p "{}" u "ptr_span out"] ty0[OF that(1)] by (auto simp: Dead_def)
  show ?thesis
    unfolding simp_rm_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF rs_learnts[OF rep wf1 d1]])
    subgoal premises A for r1 t1
    proof (cases "r1 = Result 0")
      case True
      then have "sstep t p {} t1" "Dead t1 p" using A by auto
      then show ?thesis using True dead by (simp; runs_to_vcg; simp)
    next
      case False
      then have r1: "r1 = Result 1" and R1: "solver_rep t1 p ?c2" and st1: "sstep t p {} t1" using A by auto
      have rsf: "(remove_satisfied_C (heap_MsSolver_C t1 p) ≠ 0) = remove_satisfied (cfg c1)"
        using solver_rep_scalars_heap[OF R1] by (simp add: scalars_fields_def)
      show ?thesis
      proof (cases "remove_satisfied (cfg c1)")
        case False
        have e: "simp_removed c1 = ?c2" using False by (simp add: simp_removed_def)
        show ?thesis
          using r1 apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
          subgoal using rsf False by simp
          subgoal by (rule runs_to_weaken[OF tail[OF _ st1]]) (use R1 e in simp_all)
          done
      next
        case True
        let ?c3 = "remove_satisfied_eff ?c2 False"
        have e: "simp_removed c1 = ?c3" using True by (simp add: simp_removed_def)
        show ?thesis
          using r1 apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
           prefer 2 subgoal using rsf True by simp
          apply (rule runs_to_weaken[OF rs_clauses[OF R1 wf2 d2]])
          subgoal premises B for r2 t2
          proof (cases "r2 = Result 0")
            case True
            then have "sstep t p {} t2" "Dead t2 p" using B sstep_trans[OF st1] by auto
            then show ?thesis using True dead by (simp; runs_to_vcg; simp)
          next
            case False
            then have r2: "r2 = Result 1" and R2: "solver_rep t2 p ?c3" and st2: "sstep t p {} t2"
              using B sstep_trans[OF st1] by auto
            show ?thesis
              using r2 apply simp
              apply runs_to_vcg
              by (rule runs_to_weaken[OF tail[OF _ st2]]) (use R2 e in simp_all)
          qed
          done
      qed
    qed
    done
qed


section ‹The prefix of ‹ms_solver_simplify››

text ‹Outcomes of ‹ms_solver_simplify› other than the continuation: failure
  (‹Dead›), not ‹ok› at entry (‹*out = 0›, state unchanged), a propagation
  conflict (‹ok := false›, ‹*out = 0›), the ‹simpDB› shortcut after a
  conflict-free propagation (‹*out = 1›).  The continuation outcome ‹T c1›
  is given by the caller for the state after propagation ‹c1›; the database
  then is ‹simp_removed c1›.›
definition simp_post :: "(cst ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool) ⇒
    cst ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "simp_post T cs p out r t ≡
     (r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ ¬ ok cs ∧ solver_rep t p cs ∧ heap_w8 t out = 0) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ (∃c1 cr qc. pg_post cs c1 cr ∧ CM c1 cr qc ∧ solver_rep t p (c1⦇ok := False⦈))) ∨
     (r = Result 1 ∧ heap_w8 t out = 1 ∧
        (∃c1. pg_post cs c1 cref_undef ∧ PO c1 ∧ qh c1 = length (trail c1) ∧ solver_rep t p c1)) ∨
     (∃c1. pg_post cs c1 cref_undef ∧ PO c1 ∧ qh c1 = length (trail c1) ∧ T c1 r t)"

lemma slocY:
  fixes q :: "'a::mem_type ptr"
  assumes st: "sstep t p Y u" and l: "sloc t p (ptr_span q)" and d: "ptr_span q ∩ Y = {}" and v: "IS_VALID('a) t q"
  shows "sloc u p (ptr_span q) ∧ IS_VALID('a) u q ∧ (∀x∈ptr_span q. heap_typing u x = heap_typing t x)"
proof -
  obtain B where b: "sfresh t (sfp t p) B" "lframe (sfp t p ∪ B ∪ Y) t u" using st by (auto simp: sstep_def)
  have dj: "ptr_span q ∩ (sfp t p ∪ B ∪ Y) = {}" using l b(1) d by (auto simp: sloc_def sfresh_def)
  have vu: "IS_VALID('a) u q" using lframe_valid[OF b(2) dj] v by simp
  have ty: "∀x∈ptr_span q. heap_typing u x = heap_typing t x" using lframe_typing_out[OF b(2)] dj by blast
  obtain B' where b': "sfresh t (sfp t p) B'" "sfp u p ⊆ sfp t p ∪ B'" using st by (auto simp: sstep_def)
  have "sloc u p (ptr_span q)"
    unfolding sloc_def
  proof
    fix x assume x: "x ∈ ptr_span q"
    have l1: "x ∉ sfp t p" "fst (heap_typing t x)" "x ∉ stack_free (heap_typing t)" using l x by (auto simp: sloc_def)
    have "x ∉ B'" using b'(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing u)"
      using l1(3) stack_free_pt[of x "heap_typing u" "heap_typing t"] ty x by auto
    ultimately show "x ∉ sfp u p ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
      using b'(2) l1 ty x by auto
  qed
  then show ?thesis using vu ty by simp
qed

lemma pg_post_undef:
  assumes "pg_post cs c1 cref_undef"
  shows "PO c1 ∧ qh c1 = length (trail c1)"
proof -
  have "¬ CM c1 cref_undef qc" for qc
    using W5_db_ref_ne_undef[OF solver_wf_m7D(6)[OF CMD(1)], of c1 cref_undef] CMD(4) by blast
  then show ?thesis using pg_postD(2)[OF assms] by blast
qed

lemma simp_body_spec:
  assumes rep: "solver_rep s1 p cs" and wf: "solver_wf cs" and okc: "ok cs" and d0: "tlim cs = []"
    and lc: "sloc s1 p (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
    and lo: "sloc s1 p (ptr_span out)" and vo: "IS_VALID(8 word) s1 out"
    and dco: "ptr_span cf ∩ ptr_span out = {}"
    and TL: "⋀t c1. pg_post cs c1 cref_undef ⟹ PO c1 ⟹ qh c1 = length (trail c1) ⟹ solver_rep t p (simp_removed c1) ⟹
               sloc t p (ptr_span out) ⟹ IS_VALID(8 word) t out ⟹
               simp_tail p out ∙ t ⦃λr u. sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
                                      (∃c'. solver_rep u p c') ∧ T c1 r u⦄"
  shows "simp_body p out cf ∙ s1 ⦃λr t. sstep s1 p (ptr_span cf ∪ ptr_span out) t ∧
           (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
           (∃c. solver_rep t p c) ∧ simp_post T cs p out r t⦄"
proof -
  let ?X = "ptr_span cf ∪ ptr_span out"
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  have lX: "sloc s1 p ?X" using lc lo by (auto simp: sloc_def)
  show ?thesis
    unfolding simp_body_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_propagate'_spec_ty[OF rep wf okc lc vc]])
    subgoal premises P for r1 t1
    proof -
      have st1: "sstep s1 p (ptr_span cf) t1" and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x" using P by simp_all
      note O1 = slocY[OF st1 lo _ vo]
      have lo1: "sloc t1 p (ptr_span out)" and vo1: "IS_VALID(8 word) t1 out"
        and to1: "∀x∈ptr_span out. heap_typing t1 x = heap_typing s1 x" using O1 dco by (auto simp: Int_commute)
      have stX: "sstep s1 p ?X t1" by (rule sstep_mono[OF st1]) blast
      have lX1: "sloc t1 p ?X" by (rule pg_sloc_step[OF stX _ lX]) (use tc1 to1 in blast)
      have lc1: "sloc t1 p (ptr_span cf)" using lX1 by (auto simp: sloc_def)
      have vc1: "IS_VALID(32 word) t1 cf"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rc tc1]] by simp
      have fin: "sstep s1 p ?X u ∧ (∀x∈ptr_span cf. heap_typing u x = heap_typing s1 x)"
        if "sstep t1 p (ptr_span out) u" for u
      proof -
        have "∀x∈ptr_span cf. heap_typing u x = heap_typing t1 x"
          by (rule sstep_typing_out[OF that lc1 _]) (use dco in blast)
        then show ?thesis using sstep_trans_sloc[OF stX that _ lX1] tc1 by simp
      qed
      show ?thesis
      proof (cases "r1 = Result 0")
        case True
        then have dd: "Dead t1 p" using P by simp
        show ?thesis using True dd fin[of t1] st1 stX tc1 to1
          by (simp; runs_to_vcg; auto simp: simp_post_def Dead_def)
      next
        case False
        then obtain c1 where r1: "r1 = Result 1" and R1: "solver_rep t1 p c1" and pp: "pg_post cs c1 (heap_w32 t1 cf)"
          using P by auto
        define BP where "BP = (λr t. sstep s1 p ?X t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
                                    (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
                                    (∃c. solver_rep t p c) ∧ simp_post T cs p out r t)"
        have BPI: "BP r u" if "sstep t1 p (ptr_span out) u" "∃c. solver_rep u p c" "simp_post T cs p out r u"
          "∀x∈ptr_span out. heap_typing u x = heap_typing t1 x" for r u
          using fin[OF that(1)] that(2,3,4) to1 by (simp add: BP_def)
        have main: "(do {
            guard (λs. IS_VALID(32 word) s cf);
            condition (λs. heap_w32 s cf ≠ 0xFFFFFFFF)
              (do {
                 guard (λs. IS_VALID(MsSolver_C) s p);
                 modify (λs. heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s p)) s);
                 guard (λs. IS_VALID(8 word) s out);
                 modify (heap_w8_update (λh. h(out := 0)));
                 return 1
               })
              (do {
                 guard (λs. IS_VALID(MsSolver_C) s p);
                 ret ← gets (λs. 0 ≤ sint (simpDB_assigns_C (heap_MsSolver_C s p)));
                 ret ← gets (λs. ret ∧ MsIntVec_C.size_C (trail_C (heap_MsSolver_C s p)) =
                                       SCAST(32 signed → 64) (simpDB_assigns_C (heap_MsSolver_C s p)));
                 ret ← condition (λs. ret) (return 1)
                         (gets (λs. if 0 < sint (simpDB_props_C (heap_MsSolver_C s p)) then 1 else (0::int)));
                 condition (λs. ret ≠ 0)
                   (do {
                      guard (λs. IS_VALID(8 word) s out);
                      modify (heap_w8_update (λh. h(out := 1)));
                      return 1
                    })
                   (simp_rm p out)
               })
          }) ∙ t1 ⦃BP⦄"
        proof (cases "heap_w32 t1 cf = cref_undef")
          case False
          note OK = ok_write_step[OF R1]
          let ?t2 = "heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t1 p)) t1"
          note O2 = slocY[OF OK[THEN conjunct2] lo1 Int_empty_right vo1]
          note W = out_write_step[OF OK[THEN conjunct1] O2[THEN conjunct1], of 0]
          have cm: "∃qc. CM c1 (heap_w32 t1 cf) qc" using pg_postD(2)[OF pp] False by auto
          have s3: "sstep t1 p (ptr_span out) (heap_w8_update (λh. h(out := 0)) ?t2)"
            using sstep_trans[OF OK[THEN conjunct2] W[THEN conjunct2, THEN conjunct1]] .
          have B: "BP (Result 1) (heap_w8_update (λh. h(out := 0)) ?t2)"
            by (rule BPI[OF s3]) (use W pp cm in ‹auto simp: simp_post_def›)
          have ne: "heap_w32 t1 cf ≠ 0xFFFFFFFF" using False by (simp add: cref_undef_def)
          show ?thesis
            apply runs_to_vcg
            using vc1 ne solver_rep_valid[OF OK[THEN conjunct1]] O2 B by simp_all
        next
          case True
          have pu: "pg_post cs c1 cref_undef" using pp True by simp
          note PQ = pg_post_undef[OF pu]
          have wf1: "solver_wf c1" by (rule inp_prop_PO(1)[OF PQ[THEN conjunct1] PQ[THEN conjunct2]])
          have d1: "dl c1 = 0" using pg_postD(1)[OF pu] d0 by (simp add: prel_def dl_def)
          have RM: "simp_rm p out ∙ t1 ⦃λr u. sstep t1 p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t1 x) ∧
                       (∃c'. solver_rep u p c') ∧ ((r = Result 0 ∧ Dead u p) ∨ T c1 r u)⦄"
          proof (rule simp_rm_spec[OF R1 wf1 d1 lo1 vo1, where Tc="T c1"])
            fix u assume "solver_rep u p (simp_removed c1)" "sstep t1 p {} u" "sloc u p (ptr_span out)" "IS_VALID(8 word) u out"
            then show "simp_tail p out ∙ u ⦃λr v. sstep u p (ptr_span out) v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧
                                                (∃c'. solver_rep v p c') ∧ T c1 r v⦄"
              using TL[OF pu PQ[THEN conjunct1] PQ[THEN conjunct2]] by blast
          qed
          have RM': "simp_rm p out ∙ t1 ⦃BP⦄"
            by (rule runs_to_weaken[OF RM]) (use BPI pu PQ in ‹auto simp: simp_post_def›)
          note W = out_write_step[OF R1 lo1, of 1]
          have B: "BP (Result 1) (heap_w8_update (λh. h(out := 1)) t1)"
            by (rule BPI[OF W[THEN conjunct2, THEN conjunct1]]) (use W pu PQ in ‹auto simp: simp_post_def›)
          have eq: "heap_w32 t1 cf = 0xFFFFFFFF" using True by (simp add: cref_undef_def)
          show ?thesis
            supply RM'[runs_to_vcg]
            apply runs_to_vcg
            using vc1 eq solver_rep_valid[OF R1] vo1 B by simp_all
        qed
        show ?thesis
          using r1 main by (simp add: BP_def)
      qed
    qed
    done
qed


lemma simp_post_frame:
  assumes P: "simp_post T cs p out r t" and fr: "lframe X t t'" and d1: "X ∩ sfp t p = {}" and d2: "X ∩ ptr_span out = {}"
    and TF: "⋀c1 r u X u'. T c1 r u ⟹ lframe X u u' ⟹ X ∩ sfp u p = {} ⟹ X ∩ ptr_span out = {} ⟹ T c1 r u'"
  shows "simp_post T cs p out r t'"
proof -
  have w: "heap_w8 t' out = heap_w8 t out" using fr d2 by (auto simp: lframe_def heaps_agree_def Int_commute)
  have R: "solver_rep t' p c" if "solver_rep t p c" for c using solver_rep_frame[OF that fr d1] by simp
  have D: "Dead t' p" if "Dead t p" using Dead_frame[OF that fr d1] .
  have T': "T c1 r t'" if "T c1 r t" for c1 using TF[OF that fr d1 d2] .
  show ?thesis using P R D T' w unfolding simp_post_def by metis
qed

theorem ms_solver_simplify'_prefix:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and lo: "sloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and TL: "⋀t c1. pg_post cs c1 cref_undef ⟹ PO c1 ⟹ qh c1 = length (trail c1) ⟹ solver_rep t p (simp_removed c1) ⟹
               sloc t p (ptr_span out) ⟹ IS_VALID(8 word) t out ⟹
               simp_tail p out ∙ t ⦃λr u. sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
                                      (∃c'. solver_rep u p c') ∧ T c1 r u⦄"
    and TF: "⋀c1 r u X u'. T c1 r u ⟹ lframe X u u' ⟹ X ∩ sfp u p = {} ⟹ X ∩ ptr_span out = {} ⟹ T c1 r u'"
  shows "ms_solver_simplify' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ simp_post T cs p out r t⦄"
proof -
  have SC: "(MsSolver_C.ok_C (heap_MsSolver_C s p) ≠ 0) = ok cs" "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp_all add: scalars_fields_def)
  have TLs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = length (tlim cs)"
    using irep_len[OF solver_rep_ivec[OF rep, of ITrailLim]] by simp
  have dpo: "ptr_span p ∩ ptr_span out = {}" using lo span_sfp[of p s] by (auto simp: sloc_def)
  have tyf: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" if "lframe (ptr_span p) s t" for t
    using lframe_typing_out[OF that] dpo by blast
  show ?thesis
    unfolding simp_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule solver_fail'_vcg0[OF rep])
      subgoal premises P for t
      proof -
        have "∀x∈ptr_span out. heap_typing t x = heap_typing s x" by (rule tyf) (use P in blast)
        then show ?thesis using P span_sfp[of p s] by (auto intro!: sstepI[where B="{}"] simp: sfresh_def simp_post_def)
      qed
      done
    subgoal by (rule vo)
    subgoal using out_write_step[OF rep lo, of 0] by simp
    subgoal using out_write_step[OF rep lo, of 0] SC by (simp add: simp_post_def)
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using A(4) by simp
      have okc: "ok cs" using A(3) SC by simp
      have d0: "tlim cs = []" using A(2) TLs by (simp add: unat_eq_zero)
      have dco: "ptr_span ptr ∩ ptr_span out = {}"
        using stack_alloc_facts(2)[OF al] lo by (auto simp: sloc_def)
      define R where "R = (λr u. simp_post T cs p out r u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing s x))"
      have W: "simp_body p out ptr ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
                 sstep s p (ptr_span out) (heap_w32.stack_ptr_release 1 ptr t) ∧ R r (heap_w32.stack_ptr_release 1 ptr t)⦄"
      proof (rule w32_stack_wrapV[OF rep al])
        fix s1 assume r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp s p" and "IS_VALID(32 word) s1 ptr"
          and rv1: "root_ptr_valid (heap_typing s1) ptr" and lc1: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1"
        have ty: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x"
          using lframe_typing_out[OF f1] dco by blast
        have lo1: "sloc s1 p (ptr_span out)" using lo ty sf1 stack_free_pt[of _ "heap_typing s1" "heap_typing s"]
          by (auto simp: sloc_def)
        have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1, of out] dco vo by (simp add: Int_commute)
        show "simp_body p out ptr ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span out) t ∧
                (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃cs'. solver_rep t p cs') ∧ R r t⦄"
          unfolding R_def by (rule runs_to_weaken[OF simp_body_spec[OF r1 wf okc d0 lc1 rv1 lo1 vo1 dco TL]]) (use ty in auto)
      next
        fix r t assume a: "R r t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t)"
        have "∀x∈ptr_span out. heap_typing (heap_w32.stack_ptr_release 1 ptr t) x = heap_typing t x"
          using lframe_typing_out[OF a(3)] dco by blast
        then show "R r (heap_w32.stack_ptr_release 1 ptr t)"
          using simp_post_frame[OF a(1)[unfolded R_def, THEN conjunct1] a(3) a(2) dco TF] a(1) unfolding R_def by simp
      qed
      show ?thesis
        using W by (simp add: R_def conj_comms)
    qed
    done
qed

text ‹Connection to Input_Steps: every normal outcome of ‹ms_solver_simplify›
  from an ‹ok› state at level 0 is an ‹inp_simplify pg_rel› step, provided
  the continuation outcome represents ‹simplify_eff› with the obligations of
  ‹check_garbage› (‹gc_map_ok›) and ‹rebuild_order_heap› (‹rebuild_ok›).›
lemma simp_post_inp_simplify:
  assumes P: "simp_post T cs p out (Result 1) t" and okc: "ok cs" and d0: "tlim cs = []"
    and TS: "⋀c1. T c1 (Result 1) t ⟹ ∃tg ρ B H IX. (tg ⟶ gc_map_ok (simp_removed c1) ρ B) ∧ rebuild_ok c1 H IX ∧
                                        solver_rep t p (simplify_eff c1 tg ρ B H IX)"
  shows "∃cs'. solver_rep t p cs' ∧ inp_simplify pg_rel cs cs'"
proof -
  have dl: "dl cs = 0" using d0 by (simp add: dl_def)
  show ?thesis
    using P okc unfolding simp_post_def
  proof (elim disjE exE conjE)
    fix c1 cr qc assume "pg_post cs c1 cr" "CM c1 cr qc" "solver_rep t p (c1⦇ok := False⦈)"
    then show ?thesis using dl by (intro exI[of _ "c1⦇ok := False⦈"]) (auto simp: inp_simplify_def pg_rel_def)
  next
    fix c1 assume "pg_post cs c1 cref_undef" "PO c1" "qh c1 = length (trail c1)" "solver_rep t p c1"
    then show ?thesis using dl by (intro exI[of _ c1]) (auto simp: inp_simplify_def pg_rel_def)
  next
    fix c1 assume a: "pg_post cs c1 cref_undef" "PO c1" "qh c1 = length (trail c1)" "T c1 (Result 1) t"
    obtain tg ρ B H IX where o: "tg ⟶ gc_map_ok (simp_removed c1) ρ B" "rebuild_ok c1 H IX"
      "solver_rep t p (simplify_eff c1 tg ρ B H IX)" using TS[OF a(4)] by blast
    show ?thesis
      apply (intro exI[of _ "simplify_eff c1 tg ρ B H IX"] conjI o(3))
      unfolding inp_simplify_def pg_rel_def using dl a(1-3) o(1,2) by blast
  qed simp_all
qed

end
