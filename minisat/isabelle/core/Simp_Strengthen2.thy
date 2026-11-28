(* SR3_DESIGN.md section 4 items 3-5: ms_simp_strengthen_clause under swfB.

   Clause-pointer stability (the blocker of item 3).  The C computes
   `clause` (cpt s (sar p) A r = clause_of (slots_C (heap_MsArena_C s (sar p)) + idx))
   once and uses it after locked, detach and attach.  The published w2
   specs do not say that the arena struct survives, so here:
   - ms_solver_locked'_ar, clause_watches'_ar, detach_strict_ar: partial
     frames (heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)) by
     runs_to_vcg alone (these bodies call no allocator);
   - ms_solver_attach_clause'_spec_ar: copy of ms_solver_attach_clause'_spec_w2
     (Arena_Wf2) with att_postA = att_post plus the arena equation on
     success (the attach body reserves watcher vectors, i.e. calls realloc,
     so the frame is taken from the internal ar4/ar5 facts of wl_reserve
     and attach_tail_ar).
   Also the sskeep lemmas simp_occ_remove'_sk, ms_simp_strengthen_clause'_sk. *)
theory Simp_Strengthen2
  imports SPropagateE Simp_Gather
begin


lemma ar_fold_lbool: "heap_MsArena_C (fold (λi. heap_MsLbool_C_update (f i)) xs t) a = heap_MsArena_C t a"
  by (induct xs arbitrary: t) (simp_all add: heap_MsArena_C_def)
lemma ar_fold_w64: "heap_MsArena_C (fold (λi. heap_w64_update (f i)) xs t) a = heap_MsArena_C t a"
  by (induct xs arbitrary: t) (simp_all add: heap_MsArena_C_def)
lemma ar_fold_w8: "heap_MsArena_C (fold (λi. heap_w8_update (f i)) xs t) a = heap_MsArena_C t a"
  by (induct xs arbitrary: t) (simp_all add: heap_MsArena_C_def)
lemma ar_fold_w32: "heap_MsArena_C (fold (λi. heap_w32_update (f i)) xs t) a = heap_MsArena_C t a"
  by (induct xs arbitrary: t) (simp_all add: heap_MsArena_C_def)
lemma ar_typing: "heap_MsArena_C (t⦇heap_typing := d⦈) a = heap_MsArena_C t a"
  by (simp add: heap_MsArena_C_def)
lemma ar_lbool_rel: "heap_MsArena_C (heap_MsLbool_C.stack_ptr_release n ptr t) a = heap_MsArena_C t a"
  by (simp add: heap_MsLbool_C.stack_ptr_release_def ar_fold_lbool ar_typing)
lemma ar_lbool_acq: "heap_MsArena_C (heap_MsLbool_C.stack_ptr_acquire n vs ptr d t) a = heap_MsArena_C t a"
  by (simp add: heap_MsLbool_C.stack_ptr_acquire_def ar_fold_lbool ar_typing)
lemma ar_w64_rel: "heap_MsArena_C (heap_w64.stack_ptr_release n ptr t) a = heap_MsArena_C t a"
  by (simp add: heap_w64.stack_ptr_release_def ar_fold_w64 ar_typing)
lemma ar_w64_acq: "heap_MsArena_C (heap_w64.stack_ptr_acquire n vs ptr d t) a = heap_MsArena_C t a"
  by (simp add: heap_w64.stack_ptr_acquire_def ar_fold_w64 ar_typing)
lemma ms_solver_locked'_ar: "ms_solver_locked' p r out ∙ s ?⦃λ_ t. heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
  unfolding ms_solver_locked'_def ms_solver_value'_def solver_fail'_def
  apply runs_to_vcg
  apply (all ‹(simp add: arena_of_map ar_lbool_rel ar_lbool_acq ar_typing heap_MsSolver_C_comp_reads)?›)
  done

lemma clause_watches'_ar: "clause_watches' p r a b ∙ s ?⦃λ_ t. heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
  unfolding clause_watches'_def solver_fail'_def
  apply runs_to_vcg
  apply (all ‹(simp add: arena_of_map ar_typing heap_MsSolver_C_comp_reads)?›)
  done

lemma detach_strict_ar: "ms_solver_detach_clause' p r 1 ∙ s ?⦃λ_ t. heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
  unfolding det_unf strict_blk_def ctr_blk_def solver_fail'_def
  supply runs_to_partial_weaken[OF clause_watches'_ar, runs_to_vcg]
    runs_to_partial_weaken[OF watch_remove'_wfr[where p=p], runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: arena_of_map ar_w64_rel ar_w64_acq ar_typing heap_MsSolver_C_comp_reads wfr_def)?›)
  done

lemma sar_sfp: "ptr_span (sar p) ⊆ sfp s p"
  using span_sfp[of p s] fspan_sub[of p CAr] by auto

definition att_postA :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ MsArena_C ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "att_postA cs r p c0 res t ≡ att_post cs r p res t ∧ (res = Result 1 ⟶ heap_MsArena_C t (sar p) = c0)"

lemma att_postA_frame: "att_postA cs r p c0 rv t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ att_postA cs r p c0 rv t'"
  unfolding att_postA_def using att_post_frame[of cs r p rv t X t'] heap_MsArena_C_lframe[of X t t' "sar p"] sar_sfp[of p t]
  by blast

lemma att_postA_rep: "att_postA cs r p c0 rv t ⟹ ∃c. solver_rep t p c"
  unfolding att_postA_def using att_post_rep by blast

lemma ar_cwt_post[simp]: "heap_MsArena_C (cwt_post s r a b cs) x = heap_MsArena_C s x"
  by (simp add: cwt_post_def heap_MsArena_C_def)

lemma attach_tail_ar:
  fixes t :: lifted_globals and W :: "MsWatchList_C ptr" and A B :: nat and r :: "32 word"
    and c :: "MsClause_C ptr" and p :: "MsSolver_C ptr"
  defines "eA ≡ PTR(MsWatcherVec_C) &((W +⇩p int A)→[''entries_C''])"
    and "eB ≡ PTR(MsWatcherVec_C) &((W +⇩p int B)→[''entries_C''])"
  defines "T5 ≡ heap_MsWatcherVec_C_update (λa. a(eA := MsWatcherVec_C.size_C_update (λa. a + 1) (a eA)))
                 (heap_MsWatcher_C_map (MsWatcherVec_C.data_C (heap_MsWatcherVec_C t eA) +⇩p
                    uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t eA)))
                   (λ_. MsWatcher_C r (ms_lit_from_int' (sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c)) +⇩p 1)))))) t)"
  defines "T6 ≡ heap_MsWatcherVec_C_update (λa. a(eB := MsWatcherVec_C.size_C_update (λa. a + 1) (a eB)))
                 (heap_MsWatcher_C_map (MsWatcherVec_C.data_C (heap_MsWatcherVec_C T5 eB) +⇩p
                    uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C T5 eB)))
                   (λ_. MsWatcher_C r (ms_lit_from_int' (sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c)))))))) T5)"
  defines "n ≡ MsIntVec_C.size_C (literals_C (heap_MsClause_C T6 c))"
  defines "TL ≡ heap_MsSolver_C_map p (λ_. learnts_literals_C_update (λa. a + n) (heap_MsSolver_C T6 p)) T6"
    and "TC ≡ heap_MsSolver_C_map p (λ_. clauses_literals_C_update (λa. a + n) (heap_MsSolver_C T6 p)) T6"
  shows "heap_MsArena_C TL (sar p) = heap_MsArena_C t (sar p)" "heap_MsArena_C TC (sar p) = heap_MsArena_C t (sar p)"
proof -
  have "heap_MsArena_C T6 (sar p) = heap_MsArena_C t (sar p)"
    by (simp add: T6_def T5_def heap_MsArena_C_def heap_MsWatcher_C_map_def)
  then show "heap_MsArena_C TL (sar p) = heap_MsArena_C t (sar p)" "heap_MsArena_C TC (sar p) = heap_MsArena_C t (sar p)"
    by (simp_all add: TL_def TC_def arena_of_map heap_MsSolver_C_comp_reads)
qed

lemma ms_solver_attach_clause'_spec_ar:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
  defines "c0 ≡ heap_MsArena_C s (sar p)"
  shows "ms_solver_attach_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧ att_postA cs r p c0 res t⦄"
  unfolding ms_solver_attach_clause'_def
  apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises P1 for d1 pa vs1
    apply (rule runs_to_weaken[OF w64_stack_wrapY[OF rep P1(1), where Y="{}" and R="att_postA cs r p c0"]])
      defer
      apply (erule (2) att_postA_frame)
     apply simp
    subgoal premises Q1 for s1
      apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
      subgoal premises P2 for d2 pb vs2
      proof -
        have dab: "ptr_span pa ∩ ptr_span pb = {}" using Q1(5) stack_alloc_facts(2)[OF P2(1)] by (auto simp: sloc_def)
        show ?thesis
        apply (rule runs_to_weaken[OF w64_stack_wrapY[OF Q1(1) P2(1), where Y="ptr_span pa" and
                 R="λres t. (∀x∈ptr_span pa. heap_typing t x = heap_typing s1 x) ∧ (∃c. solver_rep t p c) ∧ att_postA cs r p c0 res t"]])
          defer
          subgoal premises R for res t
          proof -
            have a: "att_postA cs r p c0 res (heap_w64.stack_ptr_release 1 pb t)" by (rule att_postA_frame[OF _ R(3) R(2)]) (use R(1) in simp)
            have "∀x∈ptr_span pa. heap_typing (heap_w64.stack_ptr_release 1 pb t) x = heap_typing t x"
              using lframe_typing_out[OF R(3)] dab by blast
            then show ?thesis using a att_postA_rep[OF a] R(1) by simp
          qed
         apply simp
        subgoal premises Q2 for s2
        proof -
          note SA = sloc_after_stack[OF Q1(5) Q2(6) Q2(2) Q2(7)]
          let ?X = "ptr_span pa ∪ ptr_span pb"
          have rep2: "solver_rep s2 p cs" by (rule Q2(1))
          have a1: "heap_MsArena_C s1 (sar p) = c0"
            unfolding c0_def by (rule heap_MsArena_C_lframe[OF Q1(6)]) (use Q1(5) sar_sfp[of p s1] in ‹auto simp: sloc_def›)
          have a2: "heap_MsArena_C s2 (sar p) = c0"
            using a1 heap_MsArena_C_lframe[OF Q2(6), of "sar p"] Q2(5) sar_sfp[of p s2] by (auto simp: sloc_def)
          have va: "IS_VALID(64 word) s2 pa" using lframe_valid[OF Q2(6)] Q1(3) SA by blast
          have vb: "IS_VALID(64 word) s2 pb" by (rule Q2(3))
          have lX: "sloc s2 p ?X" using SA Q2(5) by (auto simp: sloc_def)
          have da: "ptr_span pa ∩ sfp s2 p = {}" and db: "ptr_span pb ∩ sfp s2 p = {}" using lX by (auto simp: sloc_def)
          have cw: "clause_watches' p r pa pb ∙ s2 ⦃λres t. heap_typing t = heap_typing s2 ∧
               (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r pa pb cs
                else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span pa ∪ ptr_span pb) s2 t)⦄"
            by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec_w2[OF rep2 wf va vb da db SA[THEN conjunct2, THEN conjunct1]]])
          show ?thesis
            apply (rule runs_to_weaken[where Q="λres t. sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ att_postA cs r p c0 res t"])
             prefer 2 subgoal for rv t using SA att_postA_rep[of cs r p c0 rv t] by (auto simp: Un_commute)
            apply (cases "cwt_ok cs r")
             prefer 2
            subgoal premises F
            proof -
            note False = F(1)
            have cw0: "clause_watches' p r pa pb ∙ s2 ⦃λres t. res = Result 0 ∧ sstep s2 p ?X t ∧
                 (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ att_postA cs r p c0 (Result 0) t⦄"
            proof (rule runs_to_weaken[OF cw])
              fix res t
              assume P: "heap_typing t = heap_typing s2 ∧ (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r pa pb cs
                else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span pa ∪ ptr_span pb) s2 t)"
              have st: "sstep s2 p ?X t"
                by (rule sstepI[where B="{}", of "ptr_span p ∪ ptr_span pa ∪ ptr_span pb"]) 
                   (use P False span_sfp[of p s2] in ‹auto simp: sfresh_def›)
              show "res = Result 0 ∧ sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ att_postA cs r p c0 (Result 0) t"
                using P False st by (simp add: att_postA_def att_post_def)
            qed
            show ?thesis
              supply runs_to_weaken[OF cw0, runs_to_vcg]
              by runs_to_vcg auto
            qed
            subgoal premises ok
            proof -
              let ?L = "clits cs r"
              define A where "A = nat (lit_neg (?L ! 0))"
              define B where "B = nat (lit_neg (?L ! 1))"
              define s3 where "s3 = cwt_post s2 r pa pb cs"
              have okd: "¬ failed cs" "r ∈ arefs (ar cs)" "2 ≤ length ?L" "0 ≤ ?L ! 0" "0 ≤ ?L ! 1"
                  "A < length (cst.wl cs)" "B < length (cst.wl cs)"
                using ok by (simp_all add: cwt_ok_def A_def B_def)
              have cw1: "clause_watches' p r pa pb ∙ s2 ⦃λres t. res = Result 1 ∧ t = s3⦄"
                by (rule runs_to_weaken[OF cw]) (use ok in ‹simp add: s3_def›)
              have f3: "lframe ?X s2 s3" unfolding s3_def cwt_post_def by (rule lframe_heap_w64_upd2) simp
              have dX: "?X ∩ sfp s2 p = {}" using da db by blast
              have rep3: "solver_rep s3 p cs" using solver_rep_frame[OF rep2 f3 dX] by simp
              have sf3: "sfp s3 p = sfp s2 p" using solver_rep_frame[OF rep2 f3 dX] by simp
              have ty3: "heap_typing s3 = heap_typing s2" by (simp add: s3_def cwt_post_def)
              have st3: "sstep s2 p ?X s3" by (rule sstepI[OF f3, where B="{}"]) (use sf3 in ‹auto simp: sfresh_def›)
              have ab: "pa ≠ pb" using ptr_span_disj_neq SA by blast
              have ha: "heap_w64 s3 pa = of_nat A" and hb: "heap_w64 s3 pb = of_nat B"
                using ab by (simp_all add: s3_def cwt_post_def A_def B_def)
              let ?c = "cpt s3 (sar p) (ar cs) r"
              note C3 = clause_ptr_w2[OF rep3 wf okd(2)]
              have G3: "ms_arena_get_const' (sar p) r s3 = Some ?c" using clause_get_w2(1)[OF rep3 wf, of r] okd(2) by simp
              have lw: "length (cst.wl cs) < 2^64" using wl_size_read[OF rep3] unat_lt2p[of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C s3 (swl p))"] by simp
              have uA: "uint (of_nat A :: 64 word) = int A" and uB: "uint (of_nat B :: 64 word) = int B"
                using uint_of_nat_64 okd(6,7) lw by simp_all
              have eqAB: "((of_nat A :: 64 word) = of_nat B) ⟷ A = B"
                using okd(6,7) lw by (auto dest: arg_cong[where f=unat] simp: unat_of_nat_eq)
              note WA = wl_read[OF rep3 okd(6)] and WB = wl_read[OF rep3 okd(7)]
              have r3: "wl_rep s3 (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep3])
              have veA: "IS_VALID(MsWatcherVec_C) s3 (ent s3 (swl p) A)"
                using watcher.rep_valid[OF wl_rep_entry[OF r3 okd(6), THEN conjunct1]] .
              have veB: "IS_VALID(MsWatcherVec_C) s3 (ent s3 (swl p) B)"
                using watcher.rep_valid[OF wl_rep_entry[OF r3 okd(7), THEN conjunct1]] .
              have ty3X: "∀x∈?X. heap_typing s3 x = heap_typing s2 x" using ty3 by simp
              have fl3: "solver_fail' p ∙ s3 ⦃λrv u. sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x) ∧
                           (∃cs'. solver_rep u p cs') ∧ (rv = Result 0 ∧ Dead u p)⦄"
                by (rule fail_local[OF rep3 st3 ty3X lX]) simp
              have fin: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x)"
                if "sstep s3 p {} t4" "sstep t4 p {} u" for t4 u
                using lstep_trans[OF lstep_trans[OF st3 ty3X that(1) lX, THEN conjunct1] _ that(2) lX]
                      lstep_trans[OF st3 ty3X that(1) lX] by simp
              have lenb: "length (fst (cst.wl cs ! i)) ≤ 2^61" if "i < length (cst.wl cs)" for i
              proof -
                note we = wl_rep_entry[OF r3 that, THEN conjunct1]
                show ?thesis using watcher.rep_cap[OF we] watcher.rep_bound[OF we] by (simp add: addr_card)
              qed
              show ?thesis
                supply runs_to_weaken[OF cw1, runs_to_vcg]
                apply runs_to_vcg
                apply (simp_all add: solver_rep_valid[OF rep3] G3)
                apply runs_to_vcg
                apply (simp_all add: ha hb uA uB eqAB WA(1) WB(1) veA veB)
                subgoal premises AB
                  apply (rule runs_to_weaken[OF BCP2.wl_reserve[OF rep3 okd(7)]])
                  apply (elim disjE conjE)
                   prefer 2
                   apply simp
                   apply runs_to_vcg
                   apply (rule runs_to_weaken[OF fl3])
                   apply (simp add: att_postA_def att_post_def ok)
                  subgoal premises R for rv t4
                  proof -
                    have R4: "solver_rep t4 p cs" and st4: "sstep s3 p {} t4"
                      and wl4: "heap_MsWatchListVec_C t4 (swl p) = heap_MsWatchListVec_C s3 (swl p)"
                      and ar4: "heap_MsArena_C t4 (sar p) = heap_MsArena_C s3 (sar p)" using R by simp_all
                    have szB: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s3 (ent s3 (swl p) B))) = length (fst (cst.wl cs ! B))"
                      by (rule WB(3))
                    have u2: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s3 (ent s3 (swl p) B)) + 2) = length (fst (cst.wl cs ! B)) + 2"
                      using szB lenb[OF okd(7)] by (subst unat_add_lem[THEN iffD1]) simp_all
                    have capA: "Suc (length (fst (cst.wl cs ! B))) + (if B = B then 1 else 0) ≤
                      unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t4 (PTR(MsWatcherVec_C) &((wdata s3 (swl p) +⇩p int B)→[''entries_C'']))))"
                      using R u2 by simp
                    have hA': "B = nat (lit_neg (clits cs r ! 0))" using AB A_def by simp
                    have W4: "wdata t4 (swl p) = wdata s3 (swl p)" using wl4 by simp
                    have nBB: "⋀X. B ≠ B ⟹ X" by simp
                    have hc: "cpt s3 (sar p) (ar cs) r = cpt t4 (sar p) (ar cs) r" by (rule cpt_heap_eq[OF ar4[symmetric]])
                    note TT = attach_tail_w2[where A=B and B=B and W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r",
                                OF R4 wf ok hA' B_def W4 capA nBB hc]
                    have rv1: "rv = Result 1" using R by simp
                    have post: "heap_MsArena_C u (sar p) = heap_MsArena_C t4 (sar p) ⟶
                        sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x) ∧ att_postA cs r p c0 (Result 1) u"
                      if "solver_rep u p (attach_eff cs r) ∧ sstep t4 p {} u" for u
                      using fin[OF st4] that ok ar4 a2 by (simp add: att_postA_def att_post_def s3_def)
                    note F1 = TT(12)[THEN post] and F2 = TT(13)[THEN post]
                    note AT = attach_tail_ar[where A=B and B=B and W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r" and t=t4 and p=p and r=r]
                    show ?thesis
                      apply (simp add: rv1)
                      apply runs_to_vcg
                      apply (all ‹(rule TT(1-11) solver_rep_valid[OF R4])?›)
                      apply (insert TT(9) TT(11) F1 F2 AT)
                      apply simp_all
                      done
                  qed
                  done
                subgoal premises nAB
                  apply (rule runs_to_weaken[OF BCP2.wl_reserve[OF rep3 okd(6)]])
                  apply (elim disjE conjE)
                   prefer 2
                   apply simp
                   apply runs_to_vcg
                   apply (rule runs_to_weaken[OF fl3])
                   apply (simp add: att_postA_def att_post_def ok)
                  subgoal premises R for rv t4
                  proof -
                    have R4: "solver_rep t4 p cs" and st4: "sstep s3 p {} t4"
                      and wl4: "heap_MsWatchListVec_C t4 (swl p) = heap_MsWatchListVec_C s3 (swl p)"
                      and ar4: "heap_MsArena_C t4 (sar p) = heap_MsArena_C s3 (sar p)" using R by simp_all
                    have cB4: "heap_MsWatchList_C t4 (wdata s3 (swl p) +⇩p int B) = heap_MsWatchList_C s3 (wdata s3 (swl p) +⇩p int B)"
                      using R okd(7) nAB by simp
                    have eB4: "heap_MsWatcherVec_C t4 (ent s3 (swl p) B) = heap_MsWatcherVec_C s3 (ent s3 (swl p) B)"
                      using cB4 wl_entries_heap[of t4 "wdata s3 (swl p) +⇩p int B"] wl_entries_heap[of s3 "wdata s3 (swl p) +⇩p int B"] by simp
                    have szA: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s3 (ent s3 (swl p) A)) + 1) = Suc (length (fst (cst.wl cs ! A)))"
                      using WA(3) lenb[OF okd(6)] by (subst unat_add_lem[THEN iffD1]) simp_all
                    have szB: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t4 (ent s3 (swl p) B)) + 1) = Suc (length (fst (cst.wl cs ! B)))"
                      using WB(3) lenb[OF okd(7)] eB4 by (subst unat_add_lem[THEN iffD1]) simp_all
                    have capA4: "Suc (length (fst (cst.wl cs ! A))) ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t4 (ent s3 (swl p) A)))"
                      using R szA by simp
                    have rv1: "rv = Result 1" using R by simp
                    have W4: "wdata t4 (swl p) = wdata s3 (swl p)" using wl4 by simp
                    have t4X: "sstep s2 p ?X t4 ∧ (∀x∈?X. heap_typing t4 x = heap_typing s2 x)" by (rule fin[OF st4 sstep_refl])
                    have fl4: "solver_fail' p ∙ t4 ⦃λrv u. sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x) ∧
                                 (∃cs'. solver_rep u p cs') ∧ (rv = Result 0 ∧ Dead u p)⦄"
                      by (rule fail_local[OF R4 t4X[THEN conjunct1] t4X[THEN conjunct2] lX]) simp
                    have veB4: "IS_VALID(MsWatcherVec_C) t4 (ent s3 (swl p) B)"
                      using watcher.rep_valid[OF wl_rep_entry[OF solver_rep_wl[OF R4] okd(7), THEN conjunct1]] W4 by simp
                    note RB = BCP2.wl_reserve[OF R4 okd(7), unfolded W4]
                    show ?thesis
                      apply (simp add: rv1)
                      apply runs_to_vcg
                      apply (simp_all add: veB4 nAB)
                      apply (rule runs_to_weaken[OF RB])
                      apply (elim disjE conjE)
                       prefer 2
                       apply simp
                       apply runs_to_vcg
                       apply (rule runs_to_weaken[OF fl4])
                       apply (simp add: att_postA_def att_post_def ok)
                      subgoal premises R' for rv' t5
                      proof -
                        have R5: "solver_rep t5 p cs" and st5: "sstep t4 p {} t5"
                          and wl5: "heap_MsWatchListVec_C t5 (swl p) = heap_MsWatchListVec_C t4 (swl p)"
                          and ar5: "heap_MsArena_C t5 (sar p) = heap_MsArena_C t4 (sar p)" using R' by simp_all
                        have cA5: "heap_MsWatchList_C t5 (wdata s3 (swl p) +⇩p int A) = heap_MsWatchList_C t4 (wdata s3 (swl p) +⇩p int A)"
                          using R' okd(6) nAB W4 by simp
                        have eA5: "heap_MsWatcherVec_C t5 (ent s3 (swl p) A) = heap_MsWatcherVec_C t4 (ent s3 (swl p) A)"
                          using cA5 wl_entries_heap[of t5 "wdata s3 (swl p) +⇩p int A"] wl_entries_heap[of t4 "wdata s3 (swl p) +⇩p int A"] by simp
                        have capA: "Suc (length (fst (cst.wl cs ! A))) + (if A = B then 1 else 0) ≤
                          unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t5 (PTR(MsWatcherVec_C) &((wdata s3 (swl p) +⇩p int A)→[''entries_C'']))))"
                          using capA4 eA5 nAB by simp
                        have capB: "A ≠ B ⟹ Suc (length (fst (cst.wl cs ! B))) ≤
                          unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t5 (PTR(MsWatcherVec_C) &((wdata s3 (swl p) +⇩p int B)→[''entries_C'']))))"
                          using R' szB by simp
                        have W5: "wdata t5 (swl p) = wdata s3 (swl p)" using wl5 W4 by simp
                        have hc: "cpt s3 (sar p) (ar cs) r = cpt t5 (sar p) (ar cs) r" by (rule cpt_heap_eq) (use ar5 ar4 in simp)
                        note TT = attach_tail_w2[where W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r",
                                    OF R5 wf ok A_def B_def W5 capA capB hc]
                        have veB5: "IS_VALID(MsWatcherVec_C) t5 (ent s3 (swl p) B)"
                          using watcher.rep_valid[OF wl_rep_entry[OF solver_rep_wl[OF R5] okd(7), THEN conjunct1]] W5 by simp
                        have rv1': "rv' = Result 1" using R' by simp
                        have st45: "sstep s3 p {} t5" by (rule sstep_trans[OF st4 st5])
                        have post: "heap_MsArena_C u (sar p) = heap_MsArena_C t5 (sar p) ⟶
                            sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x) ∧ att_postA cs r p c0 (Result 1) u"
                          if "solver_rep u p (attach_eff cs r) ∧ sstep t5 p {} u" for u
                          using fin[OF st45] that ok ar4 ar5 a2 by (simp add: att_postA_def att_post_def s3_def)
                        note F1 = TT(12)[THEN post] and F2 = TT(13)[THEN post]
                        note AT = attach_tail_ar[where W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r" and t=t5 and p=p and r=r and A=A and B=B]
                        show ?thesis
                          apply (simp add: rv1')
                          apply runs_to_vcg
                          apply (all ‹(rule TT(1-11) solver_rep_valid[OF R5] veB5)?›)
                          apply (insert TT(9) TT(11) F1 F2 AT)
                          apply simp_all
                          done
                      qed
                      done
                  qed
                  done
                done
            qed
            done
        qed
        done
      qed
      done
    done
  done

section ‹The arena slot pointer under the simplifier (‹akeep›, size-2 branch)›

text ‹‹ms_simp_remove_clause› frees the clause, and ‹ms_arena_free› writes the
  ‹wasted› field of the arena struct; the clause pointer depends only on
  ‹slots_C› (‹aslots›).  ‹akeep q inz t›: ‹sskeep› plus the slot pointer of the
  base arena unchanged.  As for ‹sskeep› (Simp_Ssded) and ‹hkeep› (SInput),
  the allocator calls keep it under ‹sdisj q›: the base solver lies inside the
  simplifier struct, which every allocator block avoids.›

definition bak :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsAllocation_C ptr" where
  "bak q s ≡ aslots s (sar (bp q))"

definition akeep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "akeep q inz t ≡ sskeep q inz t ∧ bak q t = bak q inz"

lemma akeep_sskeep: "akeep q inz t ⟹ sskeep q inz t"
  by (simp add: akeep_def)

lemma akeep_bak: "akeep q inz t ⟹ bak q t = bak q inz"
  by (simp add: akeep_def)

lemma akeep_refl: "sdisj q s ⟹ akeep q s s"
  by (simp add: akeep_def sskeep_refl)

lemma akeep_trans: "akeep q s t ⟹ akeep q t u ⟹ akeep q s u"
  by (auto simp: akeep_def intro: sskeep_trans)

lemma slots_fld_span: "ptr_span (PTR(MsAllocation_C ptr) &(sar p→[''slots_C''])) ⊆ ptr_span (sar p)"
  using field_tag_sub[where p="sar p" and f="[''slots_C'']"] by (simp add: size_of_def)

lemma slots_fld_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsAllocation_C ptr) s (PTR(MsAllocation_C ptr) &(sar p→[''slots_C'']))"
  apply (rule core.ptr_valid_addressable_field_field_lvalue)
   apply (rule core.ptr_valid_addressable_field_field_lvalue)
  apply (simp_all add: addressable_field_exec)
  done

lemma bak_heap: "bak q s = heap_MsAllocation_C'ptr s (PTR(MsAllocation_C ptr) &(sar (bp q)→[''slots_C'']))"
  by (simp add: bak_def heap_MsArena_C_def)


text ‹An allocator call that leaves typing and memory of the simplifier struct
  unchanged keeps the slot pointer (as ‹lift_bhk›, SInput).›
lemma lift_bak:
  assumes sd: "sdisj q (lift_global_heap g)"
  assumes ty: "∀a ∈ ptr_span q. hrs_htd h' a = hrs_htd (t_hrs_' g) a"
  assumes mem: "∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem (t_hrs_' g) a"
  shows "bak q (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈)) = bak q (lift_global_heap g)"
proof -
  let ?g' = "g⦇t_hrs_' := h', ghost'state_' := tbl'⦈"
  let ?x = "PTR(MsAllocation_C ptr) &(sar (bp q)→[''slots_C''])"
  have rv: "root_ptr_valid (hrs_htd (t_hrs_' g)) q"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have rv': "root_ptr_valid (hrs_htd h') q"
    using rv root_ptr_valid_frame[of q "hrs_htd h'" "hrs_htd (t_hrs_' g)"] ty by simp
  have v: "IS_VALID(MsSolver_C) (lift_global_heap g) (bp q)"
    by (rule simp_bp_valid) (use core.root_ptr_valid_ptr_valid[OF rv] in ‹simp add: lift_global_heap_def›)
  have v': "IS_VALID(MsSolver_C) (lift_global_heap ?g') (bp q)"
    by (rule simp_bp_valid) (use core.root_ptr_valid_ptr_valid[OF rv'] in ‹simp add: lift_global_heap_def›)
  have vx: "IS_VALID(MsAllocation_C ptr) (lift_global_heap g) ?x" by (rule slots_fld_valid[OF v])
  have vx': "IS_VALID(MsAllocation_C ptr) (lift_global_heap ?g') ?x" by (rule slots_fld_valid[OF v'])
  have sub: "ptr_span ?x ⊆ ptr_span q"
    using slots_fld_span[of "bp q"] fspan_sub[of "bp q" CAr] bp_span_sub[of q] by auto
  have mem': "∀a ∈ ptr_span ?x. hrs_mem h' a = hrs_mem (t_hrs_' g) a"
    using mem sub by blast
  have "read_dedicated_heap h' ?x = read_dedicated_heap (t_hrs_' g) ?x"
    by (rule read_ded_eq[OF _ _ mem']) (use vx vx' in ‹simp_all add: lift_global_heap_def›)
  then show ?thesis by (simp add: bak_heap lift_global_heap_def)
qed

lemma exec_realloc_ak:
  fixes p :: "'e::mem_type ptr"
  assumes sd: "sdisj q s" and Q: "⋀r t. akeep q s t ⟹ Q (Result r) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. realloc_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     (ra, (a, b), tbl') ∈ realloc_rel p (unat n) (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal premises P for g v a b tbl'
  proof -
    have sd': "sdisj q (lift_global_heap g)" using sd P(1) by simp
    show ?thesis
      apply (rule Q)
      unfolding akeep_def P(1)
      using realloc_rel_sskeep[OF P(3) P(2) sd'] realloc_rel_qmem[OF P(3) P(2) sd'] lift_bak[OF sd'] by simp
  qed
  done

lemma exec_free_ak:
  fixes p :: "'e::c_type ptr"
  assumes sd: "sdisj q s" and Q: "⋀t. akeep q s t ⟹ Q (Result ()) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. free_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     ((), (a, b), tbl') ∈ free_rel p (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal premises P for g a b tbl'
  proof -
    have sd': "sdisj q (lift_global_heap g)" using sd P(1) by simp
    show ?thesis
      apply (rule Q)
      unfolding akeep_def P(1)
      using free_rel_sskeep[OF P(3) P(2) sd'] free_rel_qmem[OF P(3) P(2) sd'] lift_bak[OF sd'] by simp
  qed
  done


section ‹Keeping the simplifier scalars (‹sskeep›)›

lemma simp_occ_remove'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ simp_occ_remove' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding simp_occ_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma simp_occ_remove'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ simp_occ_remove' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_occ_remove'_sk]) auto

lemma ms_simp_strengthen_clause'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_strengthen_clause' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_strengthen_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_strengthen_clause'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_strengthen_clause' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_strengthen_clause'_sk]) auto

section ‹‹akeep› through the remove-clause call chain›

lemma ak_anchor:
  "(sdisj q s ⟹ (⋀r t. akeep q s t ⟹ Q r t) ⟹ P) ⟹ akeep q inz s ⟹
   (⋀r t. akeep q inz t ⟹ Q r t) ⟹ P"
  by (meson akeep_sskeep sskeep_sdisj akeep_trans)

lemma realloc_ints_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_ints_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_ints_L_def ms_realloc_ints'_def, rule exec_realloc_ak)

lemma free_ints_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_ints_L_def ms_free_ints'_def, rule exec_free_ak)

lemma realloc_crefs_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_crefs_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_crefs_L_def ms_realloc_crefs'_def, rule exec_realloc_ak)

lemma free_crefs_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_crefs_L_def ms_free_crefs'_def, rule exec_free_ak)

lemma realloc_reals_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_reals_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_reals_L_def ms_realloc_reals'_def, rule exec_realloc_ak)

lemma free_reals_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_reals_L_def ms_free_reals'_def, rule exec_free_ak)

lemma realloc_watchers_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_watchers_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_watchers_L_def ms_realloc_watchers'_def, rule exec_realloc_ak)

lemma free_watchers_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_watchers_L_def ms_free_watchers'_def, rule exec_free_ak)

lemma realloc_watch_lists_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_watch_lists_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_watch_lists_L_def ms_realloc_watch_lists'_def, rule exec_realloc_ak)

lemma free_watch_lists_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_watch_lists_L_def ms_free_watch_lists'_def, rule exec_free_ak)

lemma realloc_allocations_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_allocations_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_allocations_L_def ms_realloc_allocations'_def, rule exec_realloc_ak)

lemma free_allocations_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_allocations_L_def ms_free_allocations'_def, rule exec_free_ak)

lemma realloc_occurrences_L_aka:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q (Result r) t) ⟹ realloc_occurrences_L p n ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_occurrences_L_def ms_realloc_occurrences'_def, rule exec_realloc_ak)

lemma free_occurrences_L_aka:
  "akeep q inz s ⟹ (⋀t. akeep q inz t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ?⦃Q⦄"
  by (rule ak_anchor[where Q="λr. Q (Result ())"]) (unfold free_occurrences_L_def ms_free_occurrences'_def, rule exec_free_ak)

lemmas ak_alloc = realloc_ints_L_aka free_ints_L_aka realloc_crefs_L_aka free_crefs_L_aka realloc_reals_L_aka free_reals_L_aka realloc_watchers_L_aka free_watchers_L_aka realloc_watch_lists_L_aka free_watch_lists_L_aka realloc_allocations_L_aka free_allocations_L_aka realloc_occurrences_L_aka free_occurrences_L_aka

lemma ak_upd:
  "akeep q inz (heap_w64_update g0 t) = akeep q inz t"
  "akeep q inz (heap_w32_update g1 t) = akeep q inz t"
  "akeep q inz (heap_w8_update g2 t) = akeep q inz t"
  "akeep q inz (heap_w32'ptr_update g3 t) = akeep q inz t"
  "akeep q inz (heap_MsReal_C'ptr_update g4 t) = akeep q inz t"
  "akeep q inz (heap_unit'ptr_update g5 t) = akeep q inz t"
  "akeep q inz (heap_MsArena_C'ptr_update g6 t) = akeep q inz t"
  "akeep q inz (heap_MsWatcher_C'ptr_update g7 t) = akeep q inz t"
  "akeep q inz (heap_MsWatchList_C'ptr_update g8 t) = akeep q inz t"
  "akeep q inz (heap_MsLit_C_update g9 t) = akeep q inz t"
  "akeep q inz (heap_MsReal_C_update g10 t) = akeep q inz t"
  "akeep q inz (heap_MsLbool_C_update g11 t) = akeep q inz t"
  "akeep q inz (heap_MsRealF_C_update g12 t) = akeep q inz t"
  "akeep q inz (heap_MsIntVec_C_update g13 t) = akeep q inz t"
  "akeep q inz (heap_MsCRefVec_C_update g14 t) = akeep q inz t"
  "akeep q inz (heap_MsRealVec_C_update g15 t) = akeep q inz t"
  "akeep q inz (heap_MsWatcherVec_C_update g16 t) = akeep q inz t"
  "akeep q inz (heap_MsClause_C'extra_C'struct_update g17 t) = akeep q inz t"
  "akeep q inz (heap_MsOccurrence_C'ptr_update g18 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsClause_C_update g19 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsAllocation_C_update g20 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsWatchList_C_update g21 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsRefQueue_C_update g22 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsWatcher_C_update g23 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsWatchListVec_C_update g24 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsArena_C_update g25 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsHeap_C_update g26 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsSolver_C_update g27 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsOccurrenceVec_C_update g28 t) = akeep q inz t"
  "akeep q inz (dedicated_heap_MsOccurrence_C_update g29 t) = akeep q inz t"
  "akeep q inz (heap_MsIntSlot_C_map p0 h0 t) = akeep q inz t"
  "akeep q inz (heap_MsOccurrenceVec_C_map p1 h1 t) = akeep q inz t"
  "akeep q inz (heap_MsOccurrence_C_map p2 h2 t) = akeep q inz t"
  "akeep q inz (heap_MsWatchListVec_C_map p3 h3 t) = akeep q inz t"
  "akeep q inz (heap_MsClause_C_map p4 h4 t) = akeep q inz t"
  "akeep q inz (heap_MsAllocation_C_map p5 h5 t) = akeep q inz t"
  "akeep q inz (heap_MsRefQueue_C_map p6 h6 t) = akeep q inz t"
  "akeep q inz (heap_MsWatchList_C_map p7 h7 t) = akeep q inz t"
  "akeep q inz (heap_MsWatcher_C_map p8 h8 t) = akeep q inz t"
  "akeep q inz (heap_MsHeap_C_map p9 h9 t) = akeep q inz t"
  by (simp_all add: akeep_def sk_upd bak_heap heap_MsIntSlot_C_map_def heap_MsOccurrenceVec_C_map_def heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def)

lemma ak_arena_map:
  "akeep q inz t ⟹ slots_C (f (heap_MsArena_C t a)) = slots_C (heap_MsArena_C t a) ⟹ akeep q inz (heap_MsArena_C_map a f t)"
  unfolding akeep_def by (simp add: sk_upd bak_heap heap_MsArena_C_map_def heap_MsArena_C_def)

lemma ak_solver_map:
  "akeep q inz t ⟹ slots_C (arena_C (f (heap_MsSolver_C t p))) = slots_C (arena_C (heap_MsSolver_C t p)) ⟹
   akeep q inz (heap_MsSolver_C_map p f t)"
  unfolding akeep_def by (simp add: sk_upd bak_heap heap_MsSolver_C_map_def heap_MsArena_C_map_def heap_MsArena_C_def)

lemma akeep_cong:
  "akeep q inz t ⟹ dedicated_heap_MsSimpSolver_C u = dedicated_heap_MsSimpSolver_C t ⟹
   heap_typing u = heap_typing t ⟹ ghost'state_'' u = ghost'state_'' t ⟹
   heap_MsAllocation_C'ptr u = heap_MsAllocation_C'ptr t ⟹ akeep q inz u"
  unfolding akeep_def by (auto intro: sskeep_cong simp: bak_heap)

lemma ak_acq_MsHeap_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹ akeep q inz (heap_MsHeap_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsHeap_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsHeap_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsHeap_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsHeap_C.stack_ptr_release n p t)"
  using sk_rel_MsHeap_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsHeap_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsClause_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹ akeep q inz (heap_MsClause_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsClause_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsClause_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsClause_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsClause_C.stack_ptr_release n p t)"
  using sk_rel_MsClause_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsClause_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsIntSlot_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹ akeep q inz (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsIntSlot_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsIntSlot_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsIntSlot_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsIntSlot_C.stack_ptr_release n p t)"
  using sk_rel_MsIntSlot_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsIntSlot_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsWatcher_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹ akeep q inz (heap_MsWatcher_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsWatcher_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsWatcher_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsWatcher_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsWatcher_C.stack_ptr_release n p t)"
  using sk_rel_MsWatcher_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsWatcher_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsRefQueue_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹ akeep q inz (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsRefQueue_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsRefQueue_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsRefQueue_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsRefQueue_C.stack_ptr_release n p t)"
  using sk_rel_MsRefQueue_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsRefQueue_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsWatchList_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹ akeep q inz (heap_MsWatchList_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsWatchList_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsWatchList_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsWatchList_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsWatchList_C.stack_ptr_release n p t)"
  using sk_rel_MsWatchList_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsWatchList_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsAllocation_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹ akeep q inz (heap_MsAllocation_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsAllocation_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsAllocation_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsAllocation_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsAllocation_C.stack_ptr_release n p t)"
  using sk_rel_MsAllocation_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsAllocation_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsOccurrence_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹ akeep q inz (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsOccurrence_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsOccurrence_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsOccurrence_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsOccurrence_C.stack_ptr_release n p t)"
  using sk_rel_MsOccurrence_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsOccurrence_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsWatchListVec_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹ akeep q inz (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsWatchListVec_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsWatchListVec_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsWatchListVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsWatchListVec_C.stack_ptr_release n p t)"
  using sk_rel_MsWatchListVec_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsWatchListVec_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsOccurrenceVec_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s) ⟹ akeep q inz (heap_MsOccurrenceVec_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsOccurrenceVec_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsOccurrenceVec_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsOccurrenceVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsOccurrenceVec_C.stack_ptr_release n p t)"
  using sk_rel_MsOccurrenceVec_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsOccurrenceVec_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_w64:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹ akeep q inz (heap_w64.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_w64[of q inz s p d n S vs]
  by (simp add: bak_heap heap_w64.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_w64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_w64.stack_ptr_release n p t)"
  using sk_rel_w64[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_w64.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_w32:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹ akeep q inz (heap_w32.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_w32[of q inz s p d n S vs]
  by (simp add: bak_heap heap_w32.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_w32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_w32.stack_ptr_release n p t)"
  using sk_rel_w32[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_w32.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_w8:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹ akeep q inz (heap_w8.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_w8[of q inz s p d n S vs]
  by (simp add: bak_heap heap_w8.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_w8:
  assumes "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_w8.stack_ptr_release n p t)"
  using sk_rel_w8[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_w8.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_w32_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹ akeep q inz (heap_w32'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_w32_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_w32'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_w32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_w32'ptr.stack_ptr_release n p t)"
  using sk_rel_w32_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_w32'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsReal_C_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹ akeep q inz (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsReal_C_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsReal_C'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsReal_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsReal_C'ptr.stack_ptr_release n p t)"
  using sk_rel_MsReal_C_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsReal_C'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_unit_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹ akeep q inz (heap_unit'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_unit_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_unit'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_unit_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_unit'ptr.stack_ptr_release n p t)"
  using sk_rel_unit_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_unit'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsArena_C_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹ akeep q inz (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsArena_C_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsArena_C'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsArena_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsArena_C'ptr.stack_ptr_release n p t)"
  using sk_rel_MsArena_C_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsArena_C'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsWatcher_C_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹ akeep q inz (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsWatcher_C_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsWatcher_C'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsWatcher_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsWatcher_C'ptr.stack_ptr_release n p t)"
  using sk_rel_MsWatcher_C_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsWatcher_C'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsWatchList_C_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹ akeep q inz (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsWatchList_C_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsWatchList_C'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsWatchList_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsWatchList_C'ptr.stack_ptr_release n p t)"
  using sk_rel_MsWatchList_C_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsWatchList_C'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsOccurrence_C_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s) ⟹ akeep q inz (heap_MsOccurrence_C'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsOccurrence_C_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsOccurrence_C'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsOccurrence_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsOccurrence_C'ptr.stack_ptr_release n p t)"
  using sk_rel_MsOccurrence_C_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsOccurrence_C'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsLit_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹ akeep q inz (heap_MsLit_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsLit_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsLit_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsLit_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsLit_C.stack_ptr_release n p t)"
  using sk_rel_MsLit_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsLit_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsReal_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹ akeep q inz (heap_MsReal_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsReal_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsReal_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsReal_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsReal_C.stack_ptr_release n p t)"
  using sk_rel_MsReal_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsReal_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsLbool_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹ akeep q inz (heap_MsLbool_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsLbool_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsLbool_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsLbool_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsLbool_C.stack_ptr_release n p t)"
  using sk_rel_MsLbool_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsLbool_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsRealF_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹ akeep q inz (heap_MsRealF_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsRealF_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsRealF_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsRealF_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsRealF_C.stack_ptr_release n p t)"
  using sk_rel_MsRealF_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsRealF_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsIntVec_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹ akeep q inz (heap_MsIntVec_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsIntVec_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsIntVec_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsIntVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsIntVec_C.stack_ptr_release n p t)"
  using sk_rel_MsIntVec_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsIntVec_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsCRefVec_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹ akeep q inz (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsCRefVec_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsCRefVec_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsCRefVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsCRefVec_C.stack_ptr_release n p t)"
  using sk_rel_MsCRefVec_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsCRefVec_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsRealVec_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹ akeep q inz (heap_MsRealVec_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsRealVec_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsRealVec_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsRealVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsRealVec_C.stack_ptr_release n p t)"
  using sk_rel_MsRealVec_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsRealVec_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsWatcherVec_C:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹ akeep q inz (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsWatcherVec_C[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsWatcherVec_C.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsWatcherVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsWatcherVec_C.stack_ptr_release n p t)"
  using sk_rel_MsWatcherVec_C[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsWatcherVec_C.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_MsClause_C_extra_C_struct:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹ akeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_MsClause_C_extra_C_struct[of q inz s p d n S vs]
  by (simp add: bak_heap heap_MsClause_C'extra_C'struct.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_MsClause_C_extra_C_struct:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_release n p t)"
  using sk_rel_MsClause_C_extra_C_struct[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_MsClause_C'extra_C'struct.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_s64:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹ akeep q inz (heap_s64.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_s64[of q inz s p d n S vs]
  by (simp add: bak_heap heap_s64.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_s64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_s64.stack_ptr_release n p t)"
  using sk_rel_s64[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_s64.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_s32:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹ akeep q inz (heap_s32.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_s32[of q inz s p d n S vs]
  by (simp add: bak_heap heap_s32.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_s32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_s32.stack_ptr_release n p t)"
  using sk_rel_s32[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_s32.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_acq_s32_ptr:
  "akeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹ akeep q inz (heap_s32'ptr.stack_ptr_acquire n vs p d s)"
  unfolding akeep_def using sk_acq_s32_ptr[of q inz s p d n S vs]
  by (simp add: bak_heap heap_s32'ptr.stack_ptr_acquire_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemma ak_rel_s32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s)" "akeep q inz t" "akeep q inz s"
  shows "akeep q inz (heap_s32'ptr.stack_ptr_release n p t)"
  using sk_rel_s32_ptr[OF assms(1) akeep_sskeep[OF assms(2)] akeep_sskeep[OF assms(3)]] akeep_bak[OF assms(2)]
  unfolding akeep_def by (simp add: bak_heap heap_s32'ptr.stack_ptr_release_def fold_keep[where g=heap_MsAllocation_C'ptr])

lemmas ak_acq = ak_acq_MsHeap_C ak_acq_MsClause_C ak_acq_MsIntSlot_C ak_acq_MsWatcher_C ak_acq_MsRefQueue_C ak_acq_MsWatchList_C ak_acq_MsAllocation_C ak_acq_MsOccurrence_C ak_acq_MsWatchListVec_C ak_acq_MsOccurrenceVec_C ak_acq_w64 ak_acq_w32 ak_acq_w8 ak_acq_w32_ptr ak_acq_MsReal_C_ptr ak_acq_unit_ptr ak_acq_MsArena_C_ptr ak_acq_MsWatcher_C_ptr ak_acq_MsWatchList_C_ptr ak_acq_MsOccurrence_C_ptr ak_acq_MsLit_C ak_acq_MsReal_C ak_acq_MsLbool_C ak_acq_MsRealF_C ak_acq_MsIntVec_C ak_acq_MsCRefVec_C ak_acq_MsRealVec_C ak_acq_MsWatcherVec_C ak_acq_MsClause_C_extra_C_struct ak_acq_s64 ak_acq_s32 ak_acq_s32_ptr
lemmas ak_rel = ak_rel_MsHeap_C ak_rel_MsClause_C ak_rel_MsIntSlot_C ak_rel_MsWatcher_C ak_rel_MsRefQueue_C ak_rel_MsWatchList_C ak_rel_MsAllocation_C ak_rel_MsOccurrence_C ak_rel_MsWatchListVec_C ak_rel_MsOccurrenceVec_C ak_rel_w64 ak_rel_w32 ak_rel_w8 ak_rel_w32_ptr ak_rel_MsReal_C_ptr ak_rel_unit_ptr ak_rel_MsArena_C_ptr ak_rel_MsWatcher_C_ptr ak_rel_MsWatchList_C_ptr ak_rel_MsOccurrence_C_ptr ak_rel_MsLit_C ak_rel_MsReal_C ak_rel_MsLbool_C ak_rel_MsRealF_C ak_rel_MsIntVec_C ak_rel_MsCRefVec_C ak_rel_MsRealVec_C ak_rel_MsWatcherVec_C ak_rel_MsClause_C_extra_C_struct ak_rel_s64 ak_rel_s32 ak_rel_s32_ptr

lemmas ak_reads = heap_MsArena_C_def heap_MsIntSlot_C_map_def heap_MsOccurrenceVec_C_map_def heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def

lemma ak_solver_upd:
  "akeep q inz t ⟹ (⋀Y. slots_C (arena_C (g Y)) = slots_C (arena_C Y)) ⟹
   akeep q inz (heap_MsSolver_C_map p (λ_. g (heap_MsSolver_C t p)) t)"
  by (rule ak_solver_map) simp_all

lemma ak_arena_upd:
  "akeep q inz t ⟹ (⋀Y. slots_C (g Y) = slots_C Y) ⟹ akeep q inz (heap_MsArena_C_map a (λ_. g (heap_MsArena_C t a)) t)"
  by (rule ak_arena_map) simp_all

method ak = (assumption | (simp (no_asm) only: ak_upd, ((ak)[1])?) |
  (rule ak_solver_upd[rotated], (simp; fail), (ak)[1]) | (rule ak_arena_upd[rotated], (simp; fail), (ak)[1]) |
  (rule ak_acq, (ak)[1], (assumption | (simp; fail))) | (rule ak_rel, assumption, (ak)[1], (ak)[1]) |
  (rule ak_arena_map[rotated], (simp; fail), (ak)[1]) |
  (rule ak_solver_map[rotated], (simp; fail), (ak)[1]) | (rule ak_solver_map[rotated], (simp add: ak_reads; fail), (ak)[1]) |
  (erule akeep_cong; simp (no_asm); fail))

named_theorems akv "runs_to_vcg rules keeping akeep (instantiate q and inz)"

lemma whileLoop_akv[akv]:
  "akeep q inz s ⟹ (⋀a u. C a u ⟹ akeep q inz u ⟹ B a ∙ u ?⦃λ_ u'. akeep q inz u'⦄) ⟹
   (⋀r u. akeep q inz u ⟹ P r u) ⟹ whileLoop C B a ∙ s ?⦃P⦄"
  by (rule runs_to_partial_whileLoop[where I="λ_ u. akeep q inz u"]) auto


lemma float_akv[akv]:
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_real_mul' x y ∙ s ?⦃Q⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_real_div' x y ∙ s ?⦃Q⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_real_sub_mul' x y z ∙ s ?⦃Q⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_real_from_int' i ∙ s ?⦃Q⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q' r t) ⟹ ms_real_to_int' x ∙ s ?⦃Q'⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q'' r t) ⟹ ms_real_gt' x y ∙ s ?⦃Q''⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q'' r t) ⟹ ms_real_lt' x y ∙ s ?⦃Q''⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q'' r t) ⟹ ms_real_le' x y ∙ s ?⦃Q''⦄"
  "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q'' r t) ⟹ ms_real_ge' x y ∙ s ?⦃Q''⦄"
  by (all ‹rule runs_to_partial_of_runs_to,
      simp add: ms_real_mul'_spec ms_real_div'_spec ms_real_sub_mul'_spec ms_real_from_int'_spec ms_real_to_int'_spec
                ms_real_gt'_spec ms_real_lt'_spec ms_real_le'_spec ms_real_ge'_spec›)

lemma ms_vec_reserve'_ak: "akeep q inz s ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_vec_reserve'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_ak]) auto

lemma ms_vec_push'_ak: "akeep q inz s ⟹ ms_vec_push' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_vec_push'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_push'_ak]) auto

lemma solver_fail'_ak: "akeep q inz s ⟹ solver_fail' x1 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding solver_fail'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma solver_fail'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ solver_fail' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_ak]) auto

lemma simp_var'_ak: "akeep q inz s ⟹ simp_var' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding simp_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma simp_var'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ simp_var' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_var'_ak]) auto

lemma ms_vec_grow_to'_ak: "akeep q inz s ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_vec_grow_to'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_vec_grow_to'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_grow_to'_ak]) auto

lemma clause_watches'_ak: "akeep q inz s ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding clause_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma clause_watches'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF clause_watches'_ak]) auto

lemma watch_index'_ak: "akeep q inz s ⟹ watch_index' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding watch_index'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma watch_index'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ watch_index' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_index'_ak]) auto

lemma watch_remove'_ak: "akeep q inz s ⟹ watch_remove' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding watch_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma watch_remove'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ watch_remove' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_remove'_ak]) auto

lemma mark_blk_ak: "akeep q inz s ⟹ mark_blk p W a ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding mark_blk_def
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma mark_blk_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ mark_blk p W a ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF mark_blk_ak]) auto

lemma lazy_blk_ak: "akeep q inz s ⟹ lazy_blk p W a b ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding lazy_blk_def
  supply akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma strict_blk_ak: "akeep q inz s ⟹ strict_blk p r W a b ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding strict_blk_def
  supply akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ctr_blk_ak: "akeep q inz s ⟹ ctr_blk p c ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ctr_blk_def
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_detach_clause'_ak: "akeep q inz s ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding det_unf
  supply akv[where q=q and inz=inz, runs_to_vcg] runs_to_partial_weaken[OF lazy_blk_ak, runs_to_vcg]
    runs_to_partial_weaken[OF strict_blk_ak, runs_to_vcg] runs_to_partial_weaken[OF ctr_blk_ak, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_detach_clause'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_detach_clause'_ak]) auto

lemma ms_solver_value'_ak: "akeep q inz s ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_value'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_value'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_value'_ak]) auto

lemma ms_solver_locked'_ak: "akeep q inz s ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_locked'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_locked'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_locked'_ak]) auto

lemma ms_arena_free'_ak: "akeep q inz s ⟹ ms_arena_free' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_arena_free'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_arena_free'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_arena_free' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_free'_ak]) auto

lemma ms_solver_remove_clause'_ak: "akeep q inz s ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_remove_clause'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_remove_clause'_ak]) auto

lemma solver_var_order'_ak: "akeep q inz s ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding solver_var_order'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma solver_var_order'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_var_order'_ak]) auto

lemma heap_percolate_up'_ak: "akeep q inz s ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding heap_percolate_up'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma heap_percolate_up'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_up'_ak]) auto

lemma heap_percolate_down'_ak: "akeep q inz s ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding heap_percolate_down'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma heap_percolate_down'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_down'_ak]) auto

lemma ms_heap_insert'_ak: "akeep q inz s ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_heap_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_heap_insert'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_insert'_ak]) auto

lemma ms_heap_update'_ak: "akeep q inz s ⟹ ms_heap_update' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_heap_update'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_heap_update'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_heap_update' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_update'_ak]) auto

lemma ms_simp_update_elim_heap'_ak: "akeep q inz s ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_simp_update_elim_heap'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_simp_update_elim_heap'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_update_elim_heap'_ak]) auto

lemma ms_simp_smudge'_ak: "akeep q inz s ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_simp_smudge'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_simp_smudge'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_smudge'_ak]) auto

lemma ms_simp_remove_clause'_ak: "akeep q inz s ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_simp_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_simp_remove_clause'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_remove_clause'_ak]) auto



section ‹The pointers cached by backward subsumption (‹pk›)›

text ‹Backward subsumption caches, across the strengthening call, the arena
  slot array (‹bak›), the occurrence table data pointer and the data pointer
  of one occurrence list.  ‹opk q s t›: the occurrence vector struct and the
  data pointers of its ‹refs› lists below the table size are unchanged.
  (A statement for every index cannot hold: beyond the table the address is
  arbitrary memory.)›

definition opk :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "opk q s t ⟷ heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q) ∧
     (∀i<osize s (socc q). MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s (socc q) i)) =
                           MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) i)))"

lemma opk_refl[simp]: "opk q s s"
  by (simp add: opk_def)

lemma opk_trans: "opk q s t ⟹ opk q t u ⟹ opk q s u"
  by (simp add: opk_def)

lemma opk_lframe:
  assumes r: "sr.simp_rep s q ss" and fr: "lframe A s t" and d: "A ∩ sr.scfp s q SOcc = {}"
  shows "opk q s t"
proof -
  note OR = sr_simp_rep_occ[OF r]
  have d': "A ∩ occ_fp s (socc q) = {}" using d by simp
  have v: "heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q)"
    by (rule heap_MsOccurrenceVec_C_lframe[OF fr]) (use d' occ_fp_span[of "socc q" s] in blast)
  have "heap_MsCRefVec_C t (oref s (socc q) i) = heap_MsCRefVec_C s (oref s (socc q) i)"
    if i: "i < osize s (socc q)" for i
  proof -
    have "ptr_span (oref s (socc q) i) ⊆ occv.blk s (socc q)"
      by (rule oref_span_blk) (use i occ_rep_len[OF OR] occ_rep_cap[OF OR] in simp)
    then have "ptr_span (oref s (socc q) i) ⊆ occ_fp s (socc q)" using occ_fp_occv[of s "socc q"] by (auto simp: occv.fp_def)
    then show ?thesis using heap_MsCRefVec_C_lframe'[OF fr, of "oref s (socc q) i"] d' by blast
  qed
  then show ?thesis using v by (simp add: opk_def)
qed

lemma bak_lframe: "lframe A s t ⟹ A ∩ sfp s (bp q) = {} ⟹ bak q t = bak q s"
proof -
  assume fr: "lframe A s t" and d: "A ∩ sfp s (bp q) = {}"
  have "heap_MsArena_C t (sar (bp q)) = heap_MsArena_C s (sar (bp q))"
    using heap_MsArena_C_lframe[OF fr, of "sar (bp q)"] sar_sfp[of "bp q" s] d by blast
  then show ?thesis by (simp add: bak_def)
qed

text ‹A fresh-block step of a simplifier component other than the
  occurrence table (queue, elimination heap, int vectors).›
lemma comp_spk:
  assumes r: "sr.simp_rep s q ss" and c: "c ≠ SOcc" and fr: "lframe (sr.scfp s q c ∪ B) s t"
    and f: "sfresh s (sr.scfp s q c) B"
  shows "opk q s t ∧ bak q t = bak q s"
proof -
  have dO: "(sr.scfp s q c ∪ B) ∩ sr.scfp s q SOcc = {}"
  proof (rule frame_sfresh_disj[OF f])
    show "sr.scfp s q c ∩ sr.scfp s q SOcc = {}" using sr.scfp_other_disj[OF r, of c SOcc] c by simp
    have "sr.scfp s q SOcc ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r, of SOcc] sr.sofp_ssfp[of s q] by blast
    then show "∀x∈sr.scfp s q SOcc. fst (heap_typing s x)" "sr.scfp s q SOcc ∩ stack_free (heap_typing s) = {}"
      using sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] by blast+
  qed
  have dB: "(sr.scfp s q c ∪ B) ∩ sfp s (bp q) = {}"
  proof (rule frame_sfresh_disj[OF f])
    show "sr.scfp s q c ∩ sfp s (bp q) = {}" using sr.scfp_sofp[OF r, of c] sr.simp_rep_sofp_sfp[OF r] by blast
    have "sfp s (bp q) ⊆ sr.ssfp s q" by (rule sr.sfp_ssfp)
    then show "∀x∈sfp s (bp q). fst (heap_typing s x)" "sfp s (bp q) ∩ stack_free (heap_typing s) = {}"
      using sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] by blast+
  qed
  show ?thesis using opk_lframe[OF r fr dO] bak_lframe[OF fr dB] by simp
qed

text ‹A base solver step leaves the occurrence table alone.›
lemma sstep_opk:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) X t" and dX: "X ∩ sr.scfp s q SOcc = {}"
  shows "opk q s t"
proof -
  obtain B where f: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ X) s t"
    using st by (auto simp: sstep_def)
  have dO: "(sfp s (bp q) ∪ B) ∩ sr.scfp s q SOcc = {}"
  proof (rule frame_sfresh_disj[OF f])
    show "sfp s (bp q) ∩ sr.scfp s q SOcc = {}" using sr.scfp_sofp[OF r, of SOcc] sr.simp_rep_sofp_sfp[OF r] by blast
    have "sr.scfp s q SOcc ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r, of SOcc] sr.sofp_ssfp[of s q] by blast
    then show "∀x∈sr.scfp s q SOcc. fst (heap_typing s x)" "sr.scfp s q SOcc ∩ stack_free (heap_typing s) = {}"
      using sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] by blast+
  qed
  show ?thesis by (rule opk_lframe[OF r fr]) (use dO dX in blast)
qed

text ‹A step confined to the simplifier-only footprint leaves the base alone.›
lemma sostep_bak:
  assumes r: "sr.simp_rep s q ss" and st: "sostep q s t"
  shows "bak q t = bak q s"
proof -
  obtain B where f: "sfresh s (sr.sofp s q) B" and fr: "lframe (sr.sofp s q ∪ B) s t"
    using st by (auto simp: sostep_def)
  have dB: "(sr.sofp s q ∪ B) ∩ sfp s (bp q) = {}"
  proof (rule frame_sfresh_disj[OF f])
    show "sr.sofp s q ∩ sfp s (bp q) = {}" using sr.simp_rep_sofp_sfp[OF r] by blast
    have "sfp s (bp q) ⊆ sr.ssfp s q" by (rule sr.sfp_ssfp)
    then show "∀x∈sfp s (bp q). fst (heap_typing s x)" "sfp s (bp q) ∩ stack_free (heap_typing s) = {}"
      using sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] by blast+
  qed
  show ?thesis by (rule bak_lframe[OF fr dB])
qed

definition spk :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "spk q s t ⟷ opk q s t ∧ bak q t = bak q s"

lemma spk_refl[simp]: "spk q s s"
  by (simp add: spk_def)

lemma spk_trans: "spk q s t ⟹ spk q t u ⟹ spk q s u"
  by (auto simp: spk_def intro: opk_trans)

lemma solver_fail'_r0: "solver_fail' p ∙ s ?⦃λr t. r = Result 0⦄"
  unfolding solver_fail'_def by runs_to_vcg

lemma solver_fail'_r0v: "(⋀t. Q (Result 0) t) ⟹ solver_fail' p ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_r0]) auto

subsection ‹The elimination heap›

text ‹As ‹ms_heap_update'_so› (Simp_Clause), with the frame facts kept.›
lemma ms_heap_update'_spk:
  assumes r: "sr.simp_rep s q ss" and kr: "key < 2^31" and ed: "elim_fn_distinct"
    and n: "n < 2^31" "2 * n ≤ length (s_nocc ss)" "length (s_eix ss) ≤ n" "key < int n"
  shows "ms_heap_update' (seh q) key ∙ s ⦃λ_ t. spk q s t⦄"
proof -
  let ?HS = "s_eheap ss" and ?IX = "s_eix ss"
  note hr = sr.simp_rep_eheap[OF r]
  note cmp = simp_rep_ecmp_ok[OF r ed n(1,2)]
  have ne: "SEh ≠ SOcc" by simp
  show ?thesis
    apply (rule runs_to_weaken[OF elim.ms_heap_update'_spec_c[OF hr kr cmp n(3,4)]])
    subgoal premises p for res t
    proof (cases "key ∈ set ?HS")
      case True
      then have "heap_moved s (seh q) ?HS ?IX t" using p by simp
      then have m: "lframe (int.blk s (hh (seh q)) ∪ int.blk s (hi (seh q))) s t"
        unfolding heap_moved_def by blast
      have fr: "lframe (sr.scfp s q SEh ∪ {}) s t"
        by (rule lframe_mono[OF m]) (auto simp: heap_fp_def)
      show ?thesis using comp_spk[OF r ne fr sfresh_empty] by (simp add: spk_def)
    next
      case False
      show ?thesis
      proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ 2147483646 ≤ length ?HS ∨ fst (hfields s (seh q)) = NULL")
        case True
        then have "t = s" using p False by simp
        then show ?thesis by simp
      next
        case nf: False
        then have Q: "lframe (heap_fp s (seh q) ∪ heap_fp t (seh q)) s t"
            "fresh_in s (heap_fp s (seh q)) (heap_fp t (seh q))"
          using p False by (simp_all only: if_False if_not_P not_False_eq_True)
        have fr: "lframe (sr.scfp s q SEh ∪ heap_fp t (seh q)) s t" using Q(1) by simp
        have f: "sfresh s (sr.scfp s q SEh) (heap_fp t (seh q))" using fresh_in_sfresh[OF Q(2)] by simp
        show ?thesis using comp_spk[OF r ne fr f] by (simp add: spk_def)
      qed
    qed
    done
qed

lemma simp_var'_pvcg:
  "sr.simp_rep s q ss ⟹ v < 2^31 ⟹ (svar_ok ss v ⟹ Q (Result 1) s) ⟹
   (⋀t. ¬ svar_ok ss v ⟹ sfailed q ss s t ⟹ Q (Result 0) t) ⟹ simp_var' q v ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to, rule simp_var'_vcg)

text ‹Only the successful path matters for the caller.›
lemma ms_simp_update_elim_heap'_spk:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31" and ed: "elim_fn_distinct"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)" "nv (sb ss) < 2^31"
  shows "ms_simp_update_elim_heap' q v ∙ s ?⦃λres t. res = Result 1 ⟶ spk q s t⦄"
proof -
  have hu: "ms_heap_update' (seh q) v ∙ s ?⦃λ_ t. spk q s t⦄" if sv: "svar_ok ss v"
  proof -
    have v0: "0 ≤ v" and vn: "v < int (nv (sb ss))" using sv by (auto simp: svar_ok_def)
    show ?thesis by (rule runs_to_partial_of_runs_to[OF ms_heap_update'_spk[OF r vb ed L(3) _ L(2) vn]]) (use L(1) in simp)
  qed
  show ?thesis
    unfolding ms_simp_update_elim_heap'_def
    supply simp_var'_pvcg[OF r vb, runs_to_vcg] solver_fail'_r0v[runs_to_vcg]
      runs_to_partial_weaken[OF hu, runs_to_vcg]
    apply runs_to_vcg
    done
qed

lemma dirty_write_spk: "spk q s (heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s c)) s)"
  unfolding spk_def opk_def bak_heap
  by (simp add: heap_MsOccurrence_C_map_def heap_MsOccurrenceVec_C_def heap_MsOccurrence_C_def)

lemma smudge_push_spk:
  assumes r: "sr.simp_rep s q ss" and nl: "n < length (s_occ ss)"
  defines "c ≡ odata s (socc q) +⇩p int n"
  defines "u1 ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s c)) s"
  shows "ms_vec_push' (PTR(MsIntVec_C) &(q→[''dirty_occ_C''])) (int n) ∙ u1 ⦃λres t. spk q s t⦄"
proof -
  let ?OC = "s_occ ss" and ?w = "socc q"
  let ?ss1 = "ss⦇s_occ := ?OC[n := (fst (?OC ! n), True)]⦈"
  note DW = occ_rep_dirty_write[OF sr_simp_rep_occ[OF r] nl, of 1, folded c_def u1_def]
  have sd1: "ssded q s u1" by (rule ssdedI) (simp add: u1_def)
  have e: "PTR(MsCRefVec_C) &(c→[''refs_C'']) = oref s ?w n" by (simp add: c_def)
  have S1: "sr.simp_rep u1 q ?ss1 ∧ sostep q s u1"
    by (rule simp_rep_occ_so[OF r _ _ _ _ sd1]) (use DW occ_ent_fp[OF sr_simp_rep_occ[OF r] nl] e in ‹auto simp: cref.fp_def›)
  have r1: "sr.simp_rep u1 q ?ss1" using S1 by simp
  have k1: "spk q s u1" unfolding u1_def by (rule dirty_write_spk)
  have vp: "PTR(MsIntVec_C) &(q→[''dirty_occ_C'']) = sivp q SDirty" by simp
  have ir: "irep u1 (sivp q SDirty) (s_dirty_occ ss)" using sr.simp_rep_ivec[OF r1, of SDirty] by simp
  note rep = irep_rep[OF ir]
  have ne: "SV SDirty ≠ SOcc" by simp
  show ?thesis
    unfolding vp
  proof (rule runs_to_weaken[OF ms_vec_push'_spec[OF rep]])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "(res = Result 1 ∧ int.rep t (sivp q SDirty) (map word_of_int (s_dirty_occ ss) @ [UCAST(32 signed → 32) (word_of_int (int n))]) ∧
        lframe (int.fp u1 (sivp q SDirty) ∪ int.blk t (sivp q SDirty)) u1 t ∧
        fresh_in u1 (int.fp u1 (sivp q SDirty)) (int.blk t (sivp q SDirty))) ∨
       (res = Result 0 ∧ t = u1)"
    show "spk q s t"
    proof (cases "res = Result 1")
      case False then show ?thesis using P k1 by auto
    next
      case True
      let ?B = "int.blk t (sivp q SDirty)"
      have fr: "lframe (sr.scfp u1 q (SV SDirty) ∪ ?B) u1 t" using P True by simp
      have f: "sfresh u1 (sr.scfp u1 q (SV SDirty)) ?B" using P True fresh_in_sfresh by simp
      have "spk q u1 t" using comp_spk[OF r1 ne fr f] by (simp add: spk_def)
      then show ?thesis by (rule spk_trans[OF k1])
    qed
  qed
qed

lemma ms_simp_smudge'_spk:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
  shows "ms_simp_smudge' q v ∙ s ?⦃λres t. res = Result 1 ⟶ spk q s t⦄"
proof -
  have pr: "ms_vec_push' (PTR(MsIntVec_C) &(q→[''dirty_occ_C''])) v ∙
       (heap_MsOccurrence_C_map (odata s (socc q) +⇩p v) (λ_. MsOccurrence_C.dirty_C_update (λ_. 1)
         (heap_MsOccurrence_C s (odata s (socc q) +⇩p v))) s) ?⦃λres t. spk q s t⦄"
    if v0: "0 ≤ v" and nl: "nat v < length (s_occ ss)"
  proof -
    obtain n where vn: "v = int n" using v0 nonneg_eq_int by blast
    show ?thesis unfolding vn by (rule runs_to_partial_of_runs_to[OF smudge_push_spk[OF r]]) (use nl vn in simp)
  qed
  have pr': "0 ≤ v ⟹ nat v < length (s_occ ss) ⟹ (⋀r t. spk q s t ⟹ Q r t) ⟹ ms_vec_push' (PTR(MsIntVec_C) &(q→[''dirty_occ_C''])) v ∙
       (heap_MsOccurrence_C_map (odata s (socc q) +⇩p v) (λ_. MsOccurrence_C.dirty_C_update (λ_. 1)
         (heap_MsOccurrence_C s (odata s (socc q) +⇩p v))) s) ?⦃Q⦄" for Q
    using runs_to_partial_weaken[OF pr] by blast
  show ?thesis
    unfolding ms_simp_smudge'_def
    supply simp_var'_pvcg[OF r vb, runs_to_vcg] solver_fail'_r0v[runs_to_vcg] pr'[runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P using P(1) by (simp add: svar_ok_def)
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      show ?thesis using P(3) simp_occ_range_test[OF r v0 vb] by simp
    qed
    done
qed



lemma opk_w32: "opk q u (heap_w32_update f u)"
  by (simp add: opk_def heap_MsOccurrenceVec_C_def)

text ‹‹tyk q s t›: every typed non-stack cell outside the footprint keeps its
  typing (in every outcome, also after a failure).›
definition tyk :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "tyk q s t ⟷ (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶
                    heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q))"

lemma simp_step_tyk: "simp_step q s t ⟹ tyk q s t"
  unfolding simp_step_def tyk_def sfresh_def using lframe_typing_out sr.sfp_ssfp by blast

lemma tyk_ss_ss: "simp_step q s u ⟹ simp_step q u t ⟹ tyk q s t"
  by (rule simp_step_tyk, rule simp_step_trans)

lemma tyk_ss_sstep:
  assumes 1: "simp_step q s u" and 2: "sstep u (bp q) {} t"
  shows "tyk q s t"
  unfolding tyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1) s u" "sr.ssfp u q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: simp_step_def)
  have aB1: "a ∉ B1" using a b1(1) by (auto simp: sfresh_def)
  have tu: "heap_typing u a = heap_typing s a" using lframe_typing_out[OF b1(2)] a aB1 by blast
  have au: "a ∉ sfp u (bp q)" using b1(3) a aB1 sr.sfp_ssfp[of u q] by blast
  obtain B2 where b2: "sfresh u (sfp u (bp q)) B2" "lframe (sfp u (bp q) ∪ B2 ∪ {}) u t" "sfp t (bp q) ⊆ sfp u (bp q) ∪ B2"
    using 2 by (auto simp: sstep_def)
  have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
  have sf: "a ∉ stack_free (heap_typing u)"
    using a root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing s" "heap_typing u"] sp tu by (auto simp: stack_free_def)
  have aB2: "a ∉ B2" using b2(1) au a tu sf by (auto simp: sfresh_def)
  show "heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q)"
    using lframe_typing_out[OF b2(2)] b2(3) au aB2 tu by auto
qed

text ‹The final base call of ‹ms_simp_remove_clause› leaves the occurrence table alone.›
lemma srm_tail_o:
  assumes ru: "sr.simp_rep u q ss1" and aw: "arena_wf' (ar (sb ss1))" and lr: "length (rsn (sb ss1)) = nv (sb ss1)"
  shows "ms_solver_remove_clause' (bp q) x ∙ u ⦃λ_ t. opk q u t ∧ sstep u (bp q) {} t⦄"
  by (rule runs_to_weaken[OF ms_solver_remove_clause'_spec_x[OF sr.simp_rep_base[OF ru] aw lr]]) (auto intro: sstep_opk[OF ru])

subsection ‹‹ms_simp_remove_clause›: the occurrence pointers›

text ‹A copy of ‹ms_simp_remove_clause'_spec› (Simp_Clause) with ‹opk› in the
  loop invariant; only ‹swf_m7› is assumed, so that it serves ‹swf› and ‹swfB›.›
lemma ms_simp_remove_clause'_opk:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "swf_m7 H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. tyk q s t ∧ (res = Result 1 ⟶ opk q s t)⦄"
proof -
  let ?cs = "sb ss" and ?A = "ar (sb ss)"
  let ?LL = "clits (sb ss) x"
  have W: "W0 (sb ss)" "SW5 R X Z (sb ss)" using w by (simp_all add: swf_m7_def)
  have nf: "¬ failed ?cs" using W(1) by (simp add: W0_def)
  have nv31: "nv ?cs < 2^31" using W(1) by (simp add: W0_def ms_int_max_def)
  have nv30: "nv ?cs < 2^30" using W(1) by (simp add: W0_def ms_int_max_def)
  have xdb: "x ∈ db_refs ?cs" using xc by (simp add: db_refs_def)
  note C = SW5_clause[OF W(2) xdb xR]
  have aw: "arena_wf' ?A" by (rule SW5_arena[OF W(2)])
  have lr0: "length (rsn ?cs) = nv ?cs" using W(1) by (simp add: W0_def)
  note rb = sr.simp_rep_base[OF r]
  define cp where "cp = cpt s (sar (bp q)) ?A x"
  note CP = clause_ptr_w2[OF rb aw C(2), folded cp_def]
  have lv: "∀l∈set ?LL. valid_lit (nv ?cs) l" by (rule C(5))
  have nn: "∀l∈set (c_lits (aclause ?A x)). 0 ≤ l" using lv by (simp add: clits_def cl_def valid_lit_def)
  have cfp: "clause_fp s cp ⊆ sfp s (bp q)"
    using arena_mclause_w2[OF r aw C(2) nn] CP(2) cblk_sfp unfolding mclause_def cp_def by blast
  have fl: "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = False" using simp_rep_failed[OF r] nf by simp
  define RI where "RI i u ⟷ unat i ≤ length ?LL ∧ sdisj q u ∧ opk q s u ∧
     (∃ssi. sr.simp_rep u q ssi ∧ sostep q s u ∧ rml (take (unat i) ?LL) (nv ?cs) ss ssi)"
    for i :: "64 word" and u
  have gc: "ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) x s = Some cp"
    using get_const_w2[OF r aw] C(2) unfolding cp_def base_arena_ptr by simp
  show ?thesis
    unfolding ms_simp_remove_clause'_def
    supply gc[simp] CP(2)[simp] fl[simp]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal by (rule CP(3))
    defer
    subgoal premises P
      by (rule runs_to_weaken[OF srm_tail_o[OF r aw lr0]]) (runs_to_vcg; auto intro: tyk_ss_sstep[OF simp_step_refl])
    subgoal premises P
      apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length ?LL - unat i)" and
              I="λr u. (∀i. r = Result i ⟶ RI i u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead u (bp q) ∧ tyk q s u)"])
      subgoal by simp
      subgoal using sd r by (simp add: RI_def)
      subgoal premises E for i u
      proof -
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          and ok: "opk q s u"
          using E(2) unfolding RI_def by auto
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ie: "unat i = length ?LL" using E(1) il ls by (simp add: word_less_nat_alt)
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv O[OF us] by (auto simp: valid_lit_def dest: in_set_takeD)
        have bs: "sb ssi = sb ss" using rml_ok[OF rm lvo] by (auto simp: rml_ok_def)
        have rm': "rml ?LL (nv ?cs) ss ssi" using rm ie by simp
        show ?thesis
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF srm_tail_o[OF ru]])
          using aw lr0 bs apply simp_all
          apply runs_to_vcg
          using ok tyk_ss_sstep[OF sostep_simp_step[OF r so]] by (auto intro: opk_trans)
      qed
      subgoal for e u by runs_to_vcg auto
      subgoal premises B for i u
      proof -
        have RI: "RI i u" using B(2) by simp
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          and ok: "opk q s u"
          using RI unfolding RI_def by blast
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        note Oc = O[OF us]
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ilt: "unat i < length ?LL" using B(1) ls by (simp add: word_less_nat_alt)
        define l where "l = ?LL ! unat i"
        have vl: "valid_lit (nv ?cs) l" using lv ilt by (simp add: l_def)
        note CR = clause_cell_read[OF cr, of i, folded clits_def, OF ilt, folded l_def]
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv Oc by (auto simp: valid_lit_def dest: in_set_takeD)
        obtain N OC D HS IX where ei: "ssi = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
          and lN: "length N = length (s_nocc ss)" and lOC: "length OC = length (s_occ ss)"
          and IXc: "take (unat i) ?LL = [] ⟶ IX = s_eix ss" "take (unat i) ?LL ≠ [] ⟶ length IX ≤ nv ?cs"
          using rml_ok[OF rm lvo] unfolding rml_ok_def by (elim exE conjE) (rule that, assumption+)
        have lIX: "length IX ≤ nv ?cs" using IXc L(2) by (cases "take (unat i) ?LL = []") simp_all
        have l0a: "0 ≤ l" "nat l < 2 * nv ?cs" using valid_lit_idx[OF vl] by linarith+
        have e1: "int (nat l) < int (2 * nv ?cs)" using l0a(2) by (simp only: of_nat_less_iff)
        have e2: "int (nv ?cs) < 2^30" using nv30 by simp
        have l0: "0 ≤ l" "nat l < 2 * nv ?cs" "l < 2^31" using l0a e1 e2 by simp_all
        have rN: "s_nocc ssi = N" using ei by simp
        have NL: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))) = 2 * nv ?cs"
          using simp_rep_sivec_len[OF ru, of SNocc] rN lN L(1) by simp
        have nlN: "nat l < length N" using lN L(1) l0 by simp
        have irN: "irange N" using sr.simp_rep_ivec[OF ru, of SNocc] rN by (simp add: irep_def)
        have NC: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) ∧
                  heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) =
                    word_of_int (N ! nat l)"
          using simp_rep_scell[OF ru l0(1), of SNocc] rN nlN by simp
        have NCs: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l))) =
                    N ! nat l" using NC irange_sint[OF irN nlN] by simp
        have szt: "(MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q)) ≤ SCAST(32 signed → 64) (word_of_int l)) = False"
          using size_le_scast_s[OF l0(1,3), of "MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))"] NL l0(2) by simp
        have sdv: "l sdiv 2 = int (lit_var l)" using l0(1) by (simp add: sdiv2_nonneg lit_var_def)
        show ?thesis
          supply CR[THEN conjunct1, simp] CR[THEN conjunct2, THEN conjunct1, simp] NC[THEN conjunct1, simp]
            NCs[simp] szt[simp] sdv[simp] clause_rep_valid[OF cr, simp] sr.simp_rep_valid[OF ru, simp]
          apply runs_to_vcg
          subgoal by (simp add: INT_MAX_def)
          subgoal using vl nv30 by (simp add: valid_lit_def INT_MAX_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead tyk_ss_ss[OF sostep_simp_step[OF r so]] by (auto simp: sfailed_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead tyk_ss_ss[OF sostep_simp_step[OF r so]] by (auto simp: sfailed_def)
          subgoal using irN nlN by (auto simp: irange_def INT_MAX_def)
          subgoal using irN nth_mem[OF nlN] by (fastforce simp: irange_def INT_MAX_def)
          subgoal premises G
          proof -
            let ?p = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)"
            let ?u1 = "heap_w32_update (λh. h(?p := heap_w32 u ?p - 1)) u"
            let ?v = "lit_var l"
            have pos: "0 < N ! nat l" using G by auto
            have nlN': "nat l < length (s_nocc ssi)" using rN nlN by simp
            note NW = simp_rep_nocc_write_so[OF ru l0(1) nlN', of "heap_w32 u ?p - 1"]
            have sw: "sint (heap_w32 u ?p - 1) = N ! nat l - 1" using sint_minus1[of "heap_w32 u ?p"] NCs pos by simp
            define ss1 where "ss1 = ssi⦇s_nocc := N[nat l := N ! nat l - 1]⦈"
            have r1: "sr.simp_rep ?u1 q ss1" and so1: "sostep q u ?u1" using NW sw rN unfolding ss1_def by auto
            have sd1: "sdisj q ?u1" using sdu by simp
            have ok1: "opk q s ?u1" by (rule opk_trans[OF ok opk_w32])
            have vb: "int ?v < 2^31" using vl nv30 by (simp add: valid_lit_def)
            have b1: "sb ss1 = sb ss" using ei by (simp add: ss1_def)
            have L1: "length (s_nocc ss1) = 2 * nv (sb ss1)" using lN L(1) ei b1 by (simp add: ss1_def)
            have L2: "length (s_eix ss1) ≤ nv (sb ss1)" using lIX ei b1 by (simp add: ss1_def)
            have L3: "nv (sb ss1) < 2^31" using nv31 b1 by simp
            have sv1: "svar_ok ss1 (int ?v)" using b1 nf vl Oc ei by (simp add: ss1_def svar_ok_def valid_lit_def)
            have us1: "s_use_simp ss1" using us ei by (simp add: ss1_def)
            have i1: "unat (i + 1) = Suc (unat i)"
              by (rule unat_Suc2) (use B(1) word_order.extremum[of "lsize u cp"] in ‹auto›)
            have tk: "take (Suc (unat i)) ?LL = take (unat i) ?LL @ [l]"
              using ilt by (simp add: take_Suc_conv_app_nth l_def)
            show ?thesis
              unfolding w32_upd_dec
              apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_simp_update_elim_heap'_sk[OF sskeep_refl[OF sd1]]
                                             ms_simp_update_elim_heap'_spk[OF r1 vb ed L1 L2 L3]] ms_simp_update_elim_heap'_spec[OF r1 sd1 vb ed L1 L2 L3]]])
              subgoal premises H for res t
              proof -
                have sk: "sskeep q ?u1 t" using H by simp
                obtain HS IX where lx: "length IX ≤ nv (sb ss1)" and
                  C: "(res = Result 1 ∧ sostep q ?u1 t ∧ sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)) ∨
                      (res = Result 0 ∧ sr.SDead t q)"
                  using H sv1 us1 by (auto simp: sfailed_def)
                from C show ?thesis
                proof (elim disjE conjE)
                  assume a: "res = Result 0" "sr.SDead t q"
                  have "simp_step q ?u1 t" using H sv1 us1 by auto
                  then have "tyk q s t" by (rule tyk_ss_ss[OF sostep_simp_step[OF r sostep_trans[OF so so1]]])
                  then show ?thesis unfolding a(1) apply simp apply runs_to_vcg using SDead_Dead[OF a(2)] by simp
                next
                  assume a: "res = Result 1" "sostep q ?u1 t" "sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)"
                  define ss2 where "ss2 = ss1⦇s_eheap := HS, s_eix := IX⦈"
                  have r2: "sr.simp_rep t q ss2" using a(3) by (simp add: ss2_def)
                  have ok2: "opk q s t" using H a(1) ok1 by (auto simp: spk_def intro: opk_trans)
                  have sd2: "sdisj q t" by (rule sskeep_sdisj[OF sk])
                  have sv2: "svar_ok ss2 (int ?v)" "nat (int ?v) < length (s_occ ss2)"
                    using sv1 Oc lOC ei vl by (simp_all add: ss2_def ss1_def svar_ok_def valid_lit_def)
                  have dd: "snd (s_occ ss2 ! ?v) = snd (s_occ ssi ! ?v)" by (simp add: ss2_def ss1_def)
                  have e2: "ss2 = ssi⦇s_nocc := (s_nocc ssi)[nat l := s_nocc ssi ! nat l - 1], s_eheap := HS, s_eix := IX⦈"
                    using rN by (simp add: ss2_def ss1_def)
                  have so2: "sostep q s t" using sostep_trans[OF sostep_trans[OF so so1] a(2)] .
                  have RIok: "RI (i + 1) t2" if "sdisj q t2" "sr.simp_rep t2 q ss3" "sostep q t t2"
                    "ss3 = (if snd (s_occ ssi ! ?v) then ss2 else smudge_eff ss2 ?v)" "opk q s t2" for t2 ss3
                  proof -
                    have "rml_step l (nv ?cs) ssi ss3" unfolding that(4) e2 by (rule rml_step_I[OF lx[unfolded b1]])
                    then have "rml (take (unat (i + 1)) ?LL) (nv ?cs) ss ss3" using rm i1 tk rml_snoc by auto
                    then show ?thesis unfolding RI_def using that(1-3) that(5) i1 ilt sostep_trans[OF so2 that(3)] by auto
                  qed
                  have ms: "((i + 1, t2), i, u) ∈ measure (λ(i, u). length ?LL - unat i)" for t2
                    using i1 ilt by simp
                  show ?thesis
                    unfolding a(1)
                    apply simp
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_simp_smudge'_sk[OF sskeep_refl[OF sd2]]
                                                   ms_simp_smudge'_spk[OF r2 vb]] ms_simp_smudge'_so[OF r2 vb]]])
                    subgoal premises S for res2 t2
                    proof -
                      have sd3: "sdisj q t2" using S sskeep_sdisj by blast
                      show ?thesis
                      proof (cases "snd (s_occ ss2 ! ?v)")
                        case True
                        then have "res2 = Result 1" "t2 = t" using S sv2 by auto
                        then show ?thesis apply simp apply runs_to_vcg
                          using RIok[of t ss2] sd2 r2 True dd ms ok2 clause_rep_valid[OF sostep_clause[OF r so2 CP(1) cfp]] by auto
                      next
                        case False
                        then have "(res2 = Result 1 ∧ sostep q t t2 ∧ sr.simp_rep t2 q (smudge_eff ss2 ?v)) ∨
                                   (res2 = Result 0 ∧ sr.SDead t2 q)" using S sv2 by auto
                        then show ?thesis
                        proof (elim disjE conjE)
                          assume b: "res2 = Result 1" "sostep q t t2" "sr.simp_rep t2 q (smudge_eff ss2 ?v)"
                          have so3: "sostep q s t2" by (rule sostep_trans[OF so2 b(2)])
                          have ok3: "opk q s t2" using S b(1) ok2 by (auto simp: spk_def intro: opk_trans)
                          show ?thesis unfolding b(1) apply simp apply runs_to_vcg
                            using RIok[of t2 "smudge_eff ss2 ?v"] sd3 b False dd ms ok3
                              clause_rep_valid[OF sostep_clause[OF r so3 CP(1) cfp]] by auto
                        next
                          assume b: "res2 = Result 0" "sr.SDead t2 q"
                          have "simp_step q t t2" using S sv2 False by auto
                          then have "tyk q s t2" by (rule tyk_ss_ss[OF sostep_simp_step[OF r so2]])
                          then show ?thesis unfolding b(1) apply simp apply runs_to_vcg using SDead_Dead[OF b(2)] by simp
                        qed
                      qed
                    qed
                    done
                qed
              qed
              done
          qed
          done
      qed
      done
    done
qed

subsection ‹The invariant across a removal (subsumption step)›



text ‹The pointer facts of a successful removal, for any caller (in particular
  backward subsumption, Simp_Subsume ‹rm_pk_hyp›): the base arena slot
  pointer and the occurrence pointers are unchanged.›
lemma ms_simp_remove_clause'_spk:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "swf_m7 H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ?⦃λres t. tyk q s t ∧ (res = Result 1 ⟶ spk q s t)⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_conj[OF ms_simp_remove_clause'_ak[OF akeep_refl[OF sd]]
        runs_to_partial_of_runs_to[OF ms_simp_remove_clause'_opk[OF r sd ed w xc xR L O]]]])
     (auto simp: spk_def akeep_def)



subsection ‹‹akeep› through the strengthening›

lemma ms_watcher_vec_reserve'_ak: "akeep q inz s ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_watcher_vec_reserve'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_ak]) auto

lemma ms_watcher_vec_push'_ak: "akeep q inz s ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_watcher_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_watcher_vec_push'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_push'_ak]) auto



lemma ms_cref_vec_init'_ak: "akeep q inz s ⟹ ms_cref_vec_init' x1 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_cref_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_cref_vec_init'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_init'_ak]) auto

lemma ms_cref_vec_reserve'_ak: "akeep q inz s ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_cref_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_cref_vec_reserve'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_ak]) auto

lemma ms_cref_vec_clear'_ak: "akeep q inz s ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_cref_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_cref_vec_clear'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_clear'_ak]) auto

lemma ms_solver_clean_watch'_ak: "akeep q inz s ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_clean_watch'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_clean_watch'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_watch'_ak]) auto

lemma ms_solver_clean_all_watches'_ak: "akeep q inz s ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_clean_all_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_clean_all_watches'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_all_watches'_ak]) auto

lemma ms_queue_insert'_ak: "akeep q inz s ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_queue_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg] report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_queue_insert'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_insert'_ak]) auto

lemma ms_clause_calc_abstraction'_ak: "akeep q inz s ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_clause_calc_abstraction'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_clause_calc_abstraction'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_calc_abstraction'_ak]) auto

lemma ms_clause_strengthen'_ak: "akeep q inz s ⟹ ms_clause_strengthen' x1 x2 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_clause_strengthen'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_clause_strengthen'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_clause_strengthen' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_strengthen'_ak]) auto

lemma simp_occ_remove'_ak: "akeep q inz s ⟹ simp_occ_remove' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding simp_occ_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma simp_occ_remove'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ simp_occ_remove' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_occ_remove'_ak]) auto

lemma ms_solver_unchecked_enqueue'_ak: "akeep q inz s ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_unchecked_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_unchecked_enqueue'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_unchecked_enqueue'_ak]) auto

lemma ms_solver_enqueue'_ak: "akeep q inz s ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding ms_solver_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_enqueue'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_enqueue'_ak]) auto



subsection ‹‹simp_occ_remove›: the cached pointers›

lemma spk_w32: "spk q s u ⟹ spk q s (heap_w32_update f u)"
  by (erule spk_trans) (simp add: spk_def opk_w32 bak_heap)

lemma spk_cref_size: "spk q s u ⟹ spk q s (heap_MsCRefVec_C_update (λa. a(l := MsCRefVec_C.size_C_update g (a l))) u)"
  by (rule spk_trans) (auto simp: spk_def opk_def bak_heap heap_MsOccurrenceVec_C_def)

lemma whileLoop_spkv:
  "spk q s u0 ⟹ (⋀a u. C a u ⟹ spk q s u ⟹ B a ∙ u ?⦃λ_ u'. spk q s u'⦄) ⟹
   (⋀r u. spk q s u ⟹ P r u) ⟹ whileLoop C B a ∙ u0 ?⦃P⦄"
  by (rule runs_to_partial_whileLoop[where I="λ_ u. spk q s u"]) auto

lemma simp_occ_remove'_spk:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
  shows "simp_occ_remove' q v x ∙ s ?⦃λres t. res = Result 1 ⟶ spk q s t⦄"
  unfolding simp_occ_remove'_def
  supply simp_var'_pvcg[OF r vb, runs_to_vcg] solver_fail'_r0v[runs_to_vcg] whileLoop_spkv[where q=q and s=s, runs_to_vcg]
  apply runs_to_vcg
  apply (auto intro: spk_w32 spk_cref_size)
  done

section ‹The body of ‹ms_simp_strengthen_clause'› in blocks›

text ‹SR5 (A12): clear the reason of a locked clause whose first literal is removed.›
definition sc_sr5 :: "MsSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_sr5 bs reference literal ≡
     heap_w8.assume_with_fresh_stack_ptr 1 (λt. UNIV)
         (λlocked⇩p.
             do {
               ret'_Bool'1 ← liftE (ms_solver_locked' bs reference locked⇩p);
               when (ret'_Bool'1 = 0) (throw 0);
               liftE
                (condition (λs. heap_w8 s locked⇩p ≠ 0)
                   (do {
                      ret'int'1 ← gets_the (ms_lit_var' literal);
                      x ← guard (λs. IS_VALID(MsSolver_C) s bs);
                      guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s bs)) +⇩p ret'int'1));
                      modify (λs. heap_w32_update (λh. h(MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s bs)) +⇩p ret'int'1 := 0xFFFFFFFF)) s)
                    })
                   skip)
             })"

text ‹Size-2 branch (C lines 267-269).›
definition sc_two :: "MsSimpSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ MsClause_C ptr ⇒ MsSolver_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_two solver reference literal clause bs ≡ do {
     ret'_Bool'1 ← liftE (ms_simp_remove_clause' solver reference);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                (do { ret'_Bool'2 ← ms_clause_strengthen' clause literal; return (if ret'_Bool'2 = 0 then 1 else 0) }));
     unless (ret = 0) (liftE (solver_fail' bs) >>= throw)
   }"

text ‹Long branch (C lines 271-286).›
definition sc_long :: "MsSimpSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ MsClause_C ptr ⇒ MsSolver_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_long solver reference literal clause bs ≡ do {
     guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))));
     condition (λs. heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))) = SCAST(32 signed → 32) (x_C literal))
       (sc_sr5 bs reference literal)
       skip;
     ret'_Bool'1 ← liftE (ms_solver_detach_clause' bs reference 1);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                (do { ret'_Bool'2 ← ms_clause_strengthen' clause literal; return (if ret'_Bool'2 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                (do { ret'_Bool'3 ← ms_solver_attach_clause' bs reference; return (if ret'_Bool'3 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                (do { guard (λs. - INT_MAX - 1 ≤ lit_of literal sdiv 2);
                      guard (λ_. lit_of literal sdiv 2 ≤ INT_MAX);
                      ret'_Bool'4 ← simp_occ_remove' solver (lit_of literal sdiv 2) reference;
                      return (if ret'_Bool'4 = 0 then 1 else 0) }));
     unless (ret = 0) (liftE (solver_fail' bs) >>= throw);
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))) });
     condition (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))) ≤ 0)
       (liftE (solver_fail' bs) >>= throw)
       skip;
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal)));
                 guard (λs. - INT_MAX - 1 < sint (heap_w32 s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))));
                 guard (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))) ≤ INT_MAX + 1) });
     modify (λs. heap_w32_update (λa. a(outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal) :=
                     a (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal)) - 1)) s);
     liftE (do { guard (λs. - INT_MAX - 1 ≤ lit_of literal sdiv 2); guard (λ_. lit_of literal sdiv 2 ≤ INT_MAX) });
     ret'_Bool'1 ← liftE (ms_simp_update_elim_heap' solver (lit_of literal sdiv 2));
     when (ret'_Bool'1 = 0) (throw 0)
   }"

text ‹The base-solver prefix of the long branch (SR5, detach, strengthen, attach)
  and the simplifier tail.›
definition sc_lcore :: "MsSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ MsClause_C ptr ⇒ (8 word, int, lifted_globals) exn_monad" where
  "sc_lcore bs reference literal clause ≡ do {
     guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))));
     condition (λs. heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))) = SCAST(32 signed → 32) (x_C literal))
       (sc_sr5 bs reference literal)
       skip;
     ret'_Bool'1 ← liftE (ms_solver_detach_clause' bs reference 1);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                (do { ret'_Bool'2 ← ms_clause_strengthen' clause literal; return (if ret'_Bool'2 = 0 then 1 else 0) }));
     liftE (condition (λs. ret ≠ 0) (return ret)
                (do { ret'_Bool'3 ← ms_solver_attach_clause' bs reference; return (if ret'_Bool'3 = 0 then 1 else 0) }))
   }"

definition sc_ltail :: "MsSimpSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ MsSolver_C ptr ⇒ int ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_ltail solver reference literal bs ret ≡ do {
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                (do { guard (λs. - INT_MAX - 1 ≤ lit_of literal sdiv 2);
                      guard (λ_. lit_of literal sdiv 2 ≤ INT_MAX);
                      ret'_Bool'4 ← simp_occ_remove' solver (lit_of literal sdiv 2) reference;
                      return (if ret'_Bool'4 = 0 then 1 else 0) }));
     unless (ret = 0) (liftE (solver_fail' bs) >>= throw);
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))) });
     condition (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))) ≤ 0)
       (liftE (solver_fail' bs) >>= throw)
       skip;
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal)));
                 guard (λs. - INT_MAX - 1 < sint (heap_w32 s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))));
                 guard (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal))) ≤ INT_MAX + 1) });
     modify (λs. heap_w32_update (λa. a(outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal) :=
                     a (outp (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver)) +⇩p lit_of literal)) - 1)) s);
     liftE (do { guard (λs. - INT_MAX - 1 ≤ lit_of literal sdiv 2); guard (λ_. lit_of literal sdiv 2 ≤ INT_MAX) });
     ret'_Bool'1 ← liftE (ms_simp_update_elim_heap' solver (lit_of literal sdiv 2));
     when (ret'_Bool'1 = 0) (throw 0)
   }"

lemma sc_long_eq:
  fixes q :: "MsSimpSolver_C ptr" and b :: "MsSolver_C ptr" and c :: "MsClause_C ptr"
  shows "sc_long q r lt c b = do { ret ← sc_lcore b r lt c; sc_ltail q r lt b ret }"
  unfolding sc_long_def sc_lcore_def sc_ltail_def by (simp add: bind_assoc)

text ‹Root propagation after the unit enqueue (C lines 291-293).›
definition sc_prop :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_prop bs out ≡
     heap_w32.guard_with_fresh_stack_ptr 1 (λt. UNIV)
      (λconflict⇩p.
          do {
            ret'_Bool'1 ← liftE (ms_solver_propagate' bs conflict⇩p);
            when (ret'_Bool'1 = 0) (throw 0);
            liftE (do {
                x ← guard (λs. IS_VALID(32 word) s conflict⇩p);
                guard (λs. IS_VALID(8 word) s out);
                modify (λs. heap_w8_update (λh. h(out := if heap_w32 s conflict⇩p = 0xFFFFFFFF then 1 else 0)) s)
              })
          })"

text ‹The unit case (C lines 286-294).›
definition sc_unit :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ MsClause_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_unit bs out clause ≡ do {
     guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))));
     x ← gets (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))))));
     ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
     ret'_Bool'1 ← liftE (ms_solver_enqueue' bs ret'struct_MsLit_C'1 0xFFFFFFFF);
     when (ret'_Bool'1 = 0)
      (do { guard (λs. IS_VALID(MsSolver_C) s bs);
            condition (λs. failed_C (heap_MsSolver_C s bs) ≠ 0) (throw 0) skip;
            modify (heap_w8_update (λh. h(out := 0)));
            throw 1 });
     sc_prop bs out
   }"

lemmas sc_fold = ms_simp_strengthen_clause'_def[folded sc_sr5_def sc_prop_def, folded sc_two_def sc_long_def sc_unit_def]



subsection ‹‹akeep› through propagation (by the blocks of Propagate.thy)›

lemma pg_kloop_ak: "akeep q inz s ⟹ pg_kloop p lsts lp literals clause flit watcher vp ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_kloop_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma pg_kloop_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_kloop p lsts lp literals clause flit watcher vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_kloop_ak]) auto

lemma pg_ctail_ak: "akeep q inz s ⟹ pg_ctail p entries end cr i j ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_ctail_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma pg_ctail_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_ctail p entries end cr i j ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_ctail_ak]) auto

lemma pg_after_ak: "akeep q inz s ⟹ pg_after p lsts entries end lp cfl i j cr literals clause flit first watcher vp ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_after_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma pg_after_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_after p lsts entries end lp cfl i j cr literals clause flit first watcher vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_after_ak]) auto

lemma pg_body_ak: "akeep q inz s ⟹ pg_body p lsts entries end lp cfl i j blocker vp ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_body_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma pg_body_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_body p lsts entries end lp cfl i j blocker vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_body_ak]) auto

lemma pg_iter_ak: "akeep q inz s ⟹ pg_iter p lsts entries end lp a ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_iter_def case_prod_unfold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma pg_iter_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_iter p lsts entries end lp a ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_iter_ak]) auto

lemma pg_obody_ak: "akeep q inz s ⟹ pg_obody p lsts a ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_obody_def case_prod_unfold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma pg_obody_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_obody p lsts a ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_obody_ak]) auto

lemma pg_fin_ak: "akeep q inz s ⟹ pg_fin p cf cfl num_props ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_fin_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  apply (rule ak_solver_map, assumption)
  apply (simp add: heap_MsSolver_C_comp_reads arena_of_map)
  done

lemma pg_fin_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ pg_fin p cf cfl num_props ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_fin_ak]) auto

lemma ms_solver_propagate'_ak: "akeep q inz s ⟹ ms_solver_propagate' p cf ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding pg_fold
  supply akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma ms_solver_propagate'_akv[akv]: "akeep q inz s ⟹ (⋀r t. akeep q inz t ⟹ Q r t) ⟹ ms_solver_propagate' p cf ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_propagate'_ak]) auto



subsection ‹The SR5 block at the solver level›

definition sr5_post :: "cst ⇒ 32 word ⇒ lit ⇒ MsSolver_C ptr ⇒ (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sr5_post cs r l p res t ⟷
     (res = Result () ∧ lk_ok cs r ∧
        solver_rep t p (if lk_val cs r then cs⦇rsn := (rsn cs)[lit_var l := cref_undef]⦈ else cs)) ∨
     (res = Exn 0 ∧ Dead t p)"

lemma sr5_post_frame: "sr5_post cs r l p res t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ sr5_post cs r l p res t'"
  unfolding sr5_post_def using solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] by blast

lemma sr5_post_rep: "sr5_post cs r l p res t ⟹ ∃c. solver_rep t p c"
  unfolding sr5_post_def Dead_def by blast

lemma sc_sr5_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and lr: "length (rsn cs) = nv cs"
    and l0: "0 ≤ lit_of lt" "lit_var (lit_of lt) < nv cs"
  shows "sc_sr5 p r lt ∙ s ⦃λres t. sstep s p {} t ∧ sr5_post cs r (lit_of lt) p res t⦄"
  unfolding sc_sr5_def
  apply (rule w8.runs_to_with_fresh_stack_ptr(1))
  subgoal premises A for d ptr vs
    apply (rule runs_to_weaken[OF w8_stack_wrapY[OF rep A(1), where Y="{}" and R="sr5_post cs r (lit_of lt) p"]])
      defer
      apply (erule (2) sr5_post_frame)
     apply simp
    subgoal premises P for s1
    proof -
      have r1: "solver_rep s1 p cs" and v1: "IS_VALID(8 word) s1 ptr" and loc: "sloc s1 p (ptr_span ptr)"
        using P by simp_all
      note LK = ms_solver_locked'_spec_w2[OF r1 wf lr v1 loc, of r]
      show ?thesis
      proof (cases "lk_ok cs r")
        case False
        have LK0: "ms_solver_locked' p r ptr ∙ s1 ⦃λres t. res = Result 0 ∧ sstep s1 p (ptr_span ptr) t ∧
                     (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ Dead t p⦄"
          by (rule runs_to_weaken[OF LK]) (use False in ‹auto simp: lk_post_def›)
        show ?thesis
          supply runs_to_weaken[OF LK0, runs_to_vcg]
          apply runs_to_vcg
          using False by (auto simp: sr5_post_def Dead_def)
      next
        case True
        have LK1: "ms_solver_locked' p r ptr ∙ s1 ⦃λres t. res = Result 1 ∧ sstep s1 p (ptr_span ptr) t ∧
                     (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ solver_rep t p cs ∧
                     heap_w8 t ptr = (if lk_val cs r then 1 else 0)⦄"
          by (rule runs_to_weaken[OF LK]) (use True in ‹auto simp: lk_post_def›)
        have W: "IS_VALID(32 word) t (MsCRefVec_C.data_C (heap_MsCRefVec_C t (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int (lit_var (lit_of lt))) ∧
                 solver_rep (heap_w32_update (λh. h(MsCRefVec_C.data_C (heap_MsCRefVec_C t (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p
                    int (lit_var (lit_of lt)) := 0xFFFFFFFF)) t) p (cs⦇rsn := (rsn cs)[lit_var (lit_of lt) := cref_undef]⦈) ∧
                 sstep t p {} (heap_w32_update (λh. h(MsCRefVec_C.data_C (heap_MsCRefVec_C t (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p
                    int (lit_var (lit_of lt)) := 0xFFFFFFFF)) t)"
          if rt: "solver_rep t p cs" for t
        proof -
          have k0: "0 ≤ int (lit_var (lit_of lt))" by simp
          have kv: "nat (int (lit_var (lit_of lt))) < length (cget CReasons cs)" using l0(2) lr by simp
          note CV = solver_rep_cvec_set[OF rt k0 kv, where y="0xFFFFFFFF"]
          have e: "cupd CReasons (λxs. xs[nat (int (lit_var (lit_of lt))) := 0xFFFFFFFF]) cs =
                   cs⦇rsn := (rsn cs)[lit_var (lit_of lt) := cref_undef]⦈" by (cases cs) (simp add: cref_undef_def)
          show ?thesis using CV e by simp
        qed
        have lv: "ms_lit_var' lt u = Some (int (lit_var (lit_of lt)))" for u by (rule ms_lit_var'_spec[OF l0(1)])
        have tyw: "heap_typing (heap_w32_update f u) = heap_typing u" for f u by simp
        have comp: "sstep s1 p (ptr_span ptr) u"
          if "sstep s1 p (ptr_span ptr) t" "∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x" "sstep t p {} u" for t u
          by (rule sstep_trans_sloc[OF that(1) that(3) _ pg_sloc_step[OF that(1) that(2) loc]]) simp
        show ?thesis
          supply runs_to_weaken[OF LK1, runs_to_vcg] lv[simp]
          apply runs_to_vcg
          using W comp solver_rep_valid True by (auto simp: sr5_post_def Dead_def split: if_splits)
      qed
    qed
    done
  done


subsection ‹The base prefix of the long branch›

lemma sc_sr5_ar: "sc_sr5 p r lt ∙ s ?⦃λ_ t. heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
  unfolding sc_sr5_def
  supply runs_to_partial_weaken[OF ms_solver_locked'_ar, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: arena_of_map ar_typing heap_MsSolver_C_comp_reads heap_MsArena_C_def
                         heap_w8.stack_ptr_release_def heap_w8.stack_ptr_acquire_def ar_fold_w8)?›)
  done

lemma cwt_ok_sr5: "cwt_ok (sr5_eff cs r l) r = cwt_ok cs r"
  by (simp add: sr5_eff_def cwt_ok_def clits_def cl_def)

lemma dstrict_ok_sr5: "dstrict_ok (sr5_eff cs r l) r = dstrict_ok cs r"
  by (simp add: sr5_eff_def dstrict_ok_def clits_def cl_def)

lemma ar_sr5[simp]: "ar (sr5_eff cs r l) = ar cs" "hooks (sr5_eff cs r l) = hooks cs"
  by (simp_all add: sr5_eff_def)

lemma cwt_ok_okF: "cwt_ok (cs⦇ok := b⦈) r = cwt_ok cs r" and dstrict_ok_okF: "dstrict_ok (cs⦇ok := b⦈) r = dstrict_ok cs r"
  by (simp_all add: cwt_ok_def dstrict_ok_def clits_def cl_def)

lemma attach_spre_cwt: "attach_spre H R X Z cs r ⟹ cwt_ok cs r"
proof -
  assume pre: "attach_spre H R X Z cs r"
  note P = pre[unfolded attach_spre_def]
  have W5: "SW5 R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R" and W0: "W0 cs" using P by simp_all
  note C = SW5_clause[OF W5 rdb] and V = SW5_l01(3,4)[OF W5 rdb]
  have lw: "length (cst.wl cs) = 2 * nv cs" and nf: "¬ failed cs" using W0 by (simp_all add: W0_def)
  show ?thesis unfolding cwt_ok_def
    using nf C(2,3) valid_lit_idx[OF V(1)] valid_lit_idx[OF V(2)] valid_lit_neg_idx(1)[OF V(1)]
      valid_lit_neg_idx(1)[OF V(2)] lw by (metis of_nat_0_le_iff)
qed

definition lc_post :: "cst ⇒ 32 word ⇒ lit ⇒ MsSolver_C ptr ⇒ MsAllocation_C ptr ⇒ (8 word option, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "lc_post cs r l p a0 res t ⟷
     (res = Result 0 ∧ l ∈ set (clits cs r) ∧ solver_rep t p (strl_eff cs r l) ∧ aslots t (sar p) = a0) ∨
     (res = Result 1 ∧ (∃c. solver_rep t p c)) ∨ (res = Exn 0 ∧ Dead t p)"


end
