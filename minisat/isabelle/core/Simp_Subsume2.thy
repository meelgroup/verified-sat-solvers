(* WP5 Simp_Subsume2: per-iteration body, dummy load, outer loop and the main
   theorem of ms_simp_backward_subsumption_verbose' and its wrapper
   ms_simp_backward_subsumption' (continuation of Simp_Subsume). *)
theory Simp_Subsume2
  imports Simp_Subsume
begin

section ‹Queue operations on the simplifier›

lemma ms_queue_pop'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_pop' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_pop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_queue_init'_skv:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_init'_sk]) auto

lemma ms_queue_release'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_release' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_queue_release'_skv:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_release'_sk]) auto

lemma ms_queue_clear'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    ms_queue_init'_skv[where q=q and ini=ini, runs_to_vcg] ms_queue_release'_skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_queue_peek'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_peek' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_peek'_def by (rule ms_queue_get'_sk)

text ‹A queue step (frame inside the queue footprint and fresh blocks) on the simplifier.›
lemma simp_queue_gen:
  assumes r: "sr.simp_rep s q ss" and sd: "ssded q s t"
    and fr: "lframe (queue_fp s (sque q) ∪ B) s t" and f: "sfresh s (queue_fp s (sque q)) B"
    and new: "queue_rep t (sque q) Q'" and nfp: "queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B"
  shows "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ simp_step q s t"
proof -
  have fr': "lframe (sr.scfp s q SQue ∪ B ∪ {}) s t" using fr by simp
  have f': "sfresh s (sr.scfp s q SQue) B" using f by simp
  have K: "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  proof (rule sr.simp_rep_comp_step[where c=SQue and X="{}", OF r fr' f' _ _ _ _ _ _ _ sd])
    show "sr.screp t q SQue (ss⦇s_queue := Q'⦈)" using new by simp
    show "sr.scfp t q SQue ⊆ sr.scfp s q SQue ∪ B" using nfp by simp
    show "sr.screp u q c' (ss⦇s_queue := Q'⦈) = sr.screp u q c' ss" if "c' ≠ SQue" for c' u
      using that by (cases c') simp_all
    show "simp_scalars x (ss⦇s_queue := Q'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed simp_all
  have fq: "lframe (sr.scfp s q SQue ∪ B) s t" using fr by simp
  show ?thesis using K comp_simp_step[OF r fq f'] by blast
qed

lemma simp_queue_pop:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and ne: "s_queue ss ≠ []"
  shows "ms_queue_pop' (sque q) ∙ s ⦃λres t. res = Result 1 ∧ sskeep q s0 t ∧ simp_step q s t ∧
     sr.simp_rep t q (ss⦇s_queue := tl (s_queue ss)⦈)⦄"
proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_queue_pop'_sk[OF k]
                               ms_queue_pop'_spec[OF sr_simp_rep_queue[OF r]]]])
  fix res t
  assume P: "sskeep q s0 t ∧ (if s_queue ss = [] then res = Result 0 ∧ t = s
     else res = Result 1 ∧ queue_rep t (sque q) (tl (s_queue ss)) ∧ queue_fp t (sque q) = queue_fp s (sque q) ∧
          lframe (ptr_span (sque q)) s t)"
  have kt: "sskeep q s0 t" using P by blast
  have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
  have fr: "lframe (queue_fp s (sque q) ∪ {}) s t"
    using P ne queue_rep_span[OF sr_simp_rep_queue[OF r]] by (auto elim: lframe_mono)
  have "sr.simp_rep t q (ss⦇s_queue := tl (s_queue ss)⦈) ∧ simp_step q s t"
    by (rule simp_queue_gen[OF r sd fr]) (use P ne in ‹auto simp: sfresh_def›)
  then show "res = Result 1 ∧ sskeep q s0 t ∧ simp_step q s t ∧ sr.simp_rep t q (ss⦇s_queue := tl (s_queue ss)⦈)"
    using P ne kt by simp
qed

lemma simp_queue_clear:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "ms_queue_clear' (sque q) d ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := []⦈)) ∨ (res = Result 0 ∧ sr.simp_rep t q ss))⦄"
proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_queue_clear'_sk[OF k]
                               ms_queue_clear'_spec[OF sr_simp_rep_queue[OF r]]]])
  fix res t
  assume P: "sskeep q s0 t ∧
     ((res = Result 1 ∧ queue_rep t (sque q) [] ∧
        (∃B. lframe (queue_fp s (sque q) ∪ B) s t ∧ sfresh s (queue_fp s (sque q)) B ∧
             queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B)) ∨
      (res = Result 0 ∧ queue_rep t (sque q) (s_queue ss) ∧ queue_fp t (sque q) = queue_fp s (sque q) ∧
        (∃B. lframe B s t ∧ sfresh s {} B)))"
  have kt: "sskeep q s0 t" using P by blast
  have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
  from P show "sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := []⦈)) ∨ (res = Result 0 ∧ sr.simp_rep t q ss))"
  proof (elim conjE disjE exE)
    fix B assume a: "res = Result 1" "queue_rep t (sque q) []" "lframe (queue_fp s (sque q) ∪ B) s t"
      "sfresh s (queue_fp s (sque q)) B" "queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B"
    then show ?thesis using simp_queue_gen[OF r sd a(3,4,2,5)] kt by blast
  next
    fix B assume a: "res = Result 0" "queue_rep t (sque q) (s_queue ss)"
      "queue_fp t (sque q) = queue_fp s (sque q)" "lframe B s t" "sfresh s {} B"
    have "lframe (queue_fp s (sque q) ∪ B) s t" using a(4) by (rule lframe_mono) blast
    moreover have "sfresh s (queue_fp s (sque q)) B" using a(5) by (rule sfresh_mono) simp_all
    ultimately have "sr.simp_rep t q (ss⦇s_queue := s_queue ss⦈) ∧ simp_step q s t"
      using simp_queue_gen[OF r sd _ _ a(2)] a(3) by blast
    then show ?thesis using a(1) kt by simp
  qed
qed


section ‹Scalar writes of the loop›

lemma screp_bwd: "sr.screp u q c (ss⦇s_bwd_assigns := m⦈) = sr.screp u q c ss"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) simp_all
qed simp_all

text ‹‹++solver->bwdsub_assigns› (copy of Simp_Elim's ‹elim_vars_state›).›
lemma bwd_state:
  assumes r: "sr.simp_rep s q ss" and lt: "s_bwd_assigns ss < 2147483647"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_bwd_assigns := s_bwd_assigns ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe {ptr_val q} s t"
    "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
proof -
  have ae: "saddr_eq (bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s" unfolding t_def k by simp_all
  have mg: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C s q)) = s_bwd_assigns ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have sc: "simp_scalars (bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (ss⦇s_bwd_assigns := s_bwd_assigns ss + 1⦈)"
    using sr.simp_rep_scalars_heap[OF r] sint_plus1[of "bwdsub_assigns_C (heap_MsSimpSolver_C s q)"] mg lt
    by (simp add: simp_scalars_def)
  have "sr.simp_rep t q (ss⦇s_bwd_assigns := s_bwd_assigns ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q"
    unfolding t_def by (rule sr.simp_rep_scalar_write[OF r ae sc _ screp_bwd]) simp_all
  moreover have "lframe {ptr_val q} s t" unfolding t_def k by (rule lframe_ded_simp0)
  ultimately show "sr.simp_rep t q (ss⦇s_bwd_assigns := s_bwd_assigns ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧
      lframe {ptr_val q} s t" by simp
qed

text ‹Copy of Api's ‹solver_scalar_write› (Api is not an ancestor).›
lemma solver_scalar_writeS:
  assumes rep: "solver_rep s p cs" and ae: "addr_eq x (heap_MsSolver_C s p)"
    and sc: "scalars_fields x (heap_MsReal_C s (spe p)) cs'"
    and oth: "⋀c u. crep u p c cs' = crep u p c cs"
    and nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. x) s) p cs' ∧
         sfp (heap_MsSolver_C_map p (λ_. x) s) p = sfp s p ∧
         lframe (ptr_span p) s (heap_MsSolver_C_map p (λ_. x) s)"
proof -
  have fr: "lframe (ptr_span p) s (heap_MsSolver_C_map p (λ_. x) s)"
    unfolding heap_MsSolver_C_map_keep[OF ae]
    by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  show ?thesis using solver_rep_scalar_write[OF rep ae sc oth nv tc] fr by simp
qed

text ‹A write of base scalars confined to the base struct, on the simplifier.›
lemma simp_base_write:
  assumes r: "sr.simp_rep s q ss" and b: "solver_rep t (bp q) cs'" and lf: "lframe (ptr_span (bp q)) s t"
    and sf: "sfp t (bp q) = sfp s (bp q)" and sd: "ssded q s t" and hk: "hooks cs' = hooks (sb ss)"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ simp_step q s t"
proof (rule simp_rep_sstep_g[OF r _ b sd hk])
  show "sstep s (bp q) {} t"
    by (rule sstepI[OF lf, of _ "{}"]) (use span_sfp[of "bp q" s] sf in ‹auto simp: sfresh_def›)
qed

lemma intr_state:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. asynch_interrupt_C_update (λ_. 1) (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  have W: "solver_rep t (bp q) ((sb ss)⦇cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈) ∧ sfp t (bp q) = sfp s (bp q) ∧
           lframe (ptr_span (bp q)) s t"
    unfolding t_def
    by (rule solver_scalar_writeS[OF rep])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  show sd: "ssded q s t" unfolding t_def by (simp add: ssded_def)
  show "sdisj q s ⟹ sdisj q t" unfolding t_def by (simp add: sdisj_def)
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈⦈) ∧ simp_step q s t"
    by (rule simp_base_write[OF r]) (use W sd in simp_all)
qed

lemma qhead_state:
  fixes v :: "64 word"
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. qhead_C_update (λ_. v) (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇qh := unat v⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  have W: "solver_rep t (bp q) ((sb ss)⦇qh := unat v⦈) ∧ sfp t (bp q) = sfp s (bp q)"
    unfolding t_def by (rule solver_rep_qhead_write[OF rep])
  have lf: "lframe (ptr_span (bp q)) s t"
  proof -
    have ae: "addr_eq (qhead_C_update (λ_. v) (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
      by (simp add: addr_eq_def)
    show ?thesis
      unfolding t_def heap_MsSolver_C_map_keep[OF ae]
      by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of "bp q"] in blast)
  qed
  show sd: "ssded q s t" unfolding t_def by (simp add: ssded_def)
  show "sdisj q s ⟹ sdisj q t" unfolding t_def by (simp add: sdisj_def)
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇qh := unat v⦈⦈) ∧ simp_step q s t"
    by (rule simp_base_write[OF r]) (use W lf sd in simp_all)
qed


lemma bwd_unat: "0 ≤ sint (w::32 signed word) ⟹ unat (SCAST(32 signed → 64) w) = nat (sint w)"
  using lev_conv[of "sint w"] sint_lt[of w] by simp

lemma dfr_step_failed: "simp_step q s t ⟹ sfailed q ss t t' ⟹ dfr q s t'"
  by (rule dfr_nstep[OF nstep_simp[where X="{}"]]) (auto intro: dfr_sfailed)

lemma fstepG_step_failed: "simp_step q s t ⟹ sfailed q ss t t' ⟹ fstepG q {} s t'"
  by (rule fstepG_simp[OF _ fstepG_sfailed])

lemma fstepG_mono0:
  "fstepG q {} u t ⟹ ∀x∈Y. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u) ⟹ fstepG q Y u t"
  using fstepG_pre[OF nstep_refl[of q Y u], of "{}" t] by simp

section ‹The interrupt exit (C lines 413-431, change A11)›

definition bs_intr :: "MsSimpSolver_C ptr ⇒ MsSolver_C ptr ⇒ (8 word + unit, unit, lifted_globals) exn_monad" where
  "bs_intr solver bs ≡ do {
     ret'_Bool'1 ← liftE (ms_queue_clear' (sque solver) 0);
     when (ret'_Bool'1 = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
     guard (λs. IS_VALID(MsSolver_C) s bs);
     modify (λs. heap_MsSolver_C_map bs (λ_. asynch_interrupt_C_update (λ_. 1) (heap_MsSolver_C s bs)) s);
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     liftE (condition (λs. SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) < qhead_C (heap_MsSolver_C s bs))
              (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                    modify (λs. heap_MsSolver_C_map bs (λ_. qhead_C_update (λra. SCAST(32 signed → 64)
                                  (bwdsub_assigns_C (heap_MsSimpSolver_C s solver))) (heap_MsSolver_C s bs)) s) })
              skip);
     throw (Inr ())
   }"

lemma bs_intr_spec:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and w: "simp_wfB L B H F R X Z ss"
    and bw: "s_bwd_assigns ss = int B"
  shows "bs_intr q (bp q) ∙ u ⦃λres t. sdisj q t ∧
     ((res = Exn (Inr ()) ∧ simp_step q u t ∧
        sr.simp_rep t q (ss⦇sb := (sb ss)⦇qh := min (qh (sb ss)) B, cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈, s_queue := []⦈) ∧
        simp_wf_full H F R X Z
          (ss⦇sb := (sb ss)⦇qh := min (qh (sb ss)) B, cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈, s_queue := []⦈)) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q {} u t))⦄"
proof -
  have bv: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) = int B" if "sr.simp_rep t q ss'" "s_bwd_assigns ss' = int B" for t ss'
    using sr.simp_rep_scalars_heap[OF that(1)] that(2) by (simp add: simp_scalars_def)
  have qv: "unat (qhead_C (heap_MsSolver_C t (bp q))) = qh (sb ss')" if "sr.simp_rep t q ss'" for t ss'
    using solver_rep_scalars_heap[OF sr.simp_rep_base[OF that]] by (simp add: scalars_fields_def)
  note WI = simp_wfB_interrupt[OF w]
  have CL: "ms_queue_clear' (sque q) 0 ∙ u ⦃Q⦄"
    if "⋀res t. sskeep q inz t ⟹ simp_step q u t ⟹
          (res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := []⦈)) ∨ (res = Result 0 ∧ sr.simp_rep t q ss) ⟹ Q res t" for Q
    by (rule runs_to_weaken[OF simp_queue_clear[OF r k]]) (use that in blast)
  have FAIL: "solver_fail' (bp q) ∙ t ⦃Q⦄"
    if "sr.simp_rep t q ss" "sskeep q inz t" "simp_step q u t" "⋀t'. sdisj q t' ⟹ dfr q u t' ⟹ fstepG q {} u t' ⟹ Q (Result 0) t'" for t Q
    by (rule solver_fail'_skf[OF that(1,2)]) (use that(3,4) sskeep_sdisj dfr_step_failed fstepG_step_failed in blast)
  have POST: "let t1 = heap_MsSolver_C_map (bp q) (λ_. asynch_interrupt_C_update (λ_. 1) (heap_MsSolver_C t0 (bp q))) t0;
        v = SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C t1 q));
        t2 = heap_MsSolver_C_map (bp q) (λ_. qhead_C_update (λra. v) (heap_MsSolver_C t1 (bp q))) t1;
        S = ss⦇sb := (sb ss)⦇qh := min (qh (sb ss)) B, cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈, s_queue := []⦈ in
     IS_VALID(MsSolver_C) t0 (bp q) ∧ IS_VALID(MsSimpSolver_C) t0 q ∧ IS_VALID(MsSimpSolver_C) t1 q ∧
     (v < qhead_C (heap_MsSolver_C t1 (bp q)) ⟶ sdisj q t2 ∧ simp_step q u t2 ∧ sr.simp_rep t2 q S) ∧
     (¬ v < qhead_C (heap_MsSolver_C t1 (bp q)) ⟶ sdisj q t1 ∧ simp_step q u t1 ∧ sr.simp_rep t1 q S)"
    if K: "sskeep q inz t0" and S0: "simp_step q u t0" and R0: "sr.simp_rep t0 q (ss⦇s_queue := []⦈)" for t0
  proof -
    let ?t1 = "heap_MsSolver_C_map (bp q) (λ_. asynch_interrupt_C_update (λ_. 1) (heap_MsSolver_C t0 (bp q))) t0"
    let ?S1 = "(ss⦇s_queue := []⦈)⦇sb := (sb ss)⦇cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈⦈"
    note I1 = intr_state[OF R0]
    have d1: "sdisj q ?t1" using I1(3) sskeep_sdisj[OF K] by simp
    have R1: "sr.simp_rep ?t1 q ?S1" and S1: "simp_step q u ?t1" using I1(1) simp_step_trans[OF S0] by auto
    let ?v = "SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C ?t1 q))"
    have b1: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C ?t1 q)) = int B" by (rule bv[OF R1]) (simp add: bw)
    have uv: "unat ?v = B" using bwd_unat[of "bwdsub_assigns_C (heap_MsSimpSolver_C ?t1 q)"] b1 by simp
    have q1: "unat (qhead_C (heap_MsSolver_C ?t1 (bp q))) = qh (sb ss)" using qv[OF R1] by simp
    have lt: "(?v < qhead_C (heap_MsSolver_C ?t1 (bp q))) = (B < qh (sb ss))" using uv q1 by (simp add: word_less_nat_alt)
    let ?t2 = "heap_MsSolver_C_map (bp q) (λ_. qhead_C_update (λra. ?v) (heap_MsSolver_C ?t1 (bp q))) ?t1"
    note Q2 = qhead_state[OF R1, of ?v]
    have V: "IS_VALID(MsSolver_C) t0 (bp q)" "IS_VALID(MsSimpSolver_C) t0 q" "IS_VALID(MsSimpSolver_C) ?t1 q"
      using solver_rep_valid[OF sr.simp_rep_base[OF R0]] sr.simp_rep_valid[OF R0] sr.simp_rep_valid[OF R1] by simp_all
    let ?S = "ss⦇sb := (sb ss)⦇qh := min (qh (sb ss)) B, cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈, s_queue := []⦈"
    have A: "sdisj q ?t2 ∧ simp_step q u ?t2 ∧ sr.simp_rep ?t2 q ?S" if a: "?v < qhead_C (heap_MsSolver_C ?t1 (bp q))"
    proof -
      have m: "min (qh (sb ss)) B = B" using a lt by simp
      have eq: "?S1⦇sb := (sb ?S1)⦇qh := unat ?v⦈⦈ = ?S" unfolding m uv by simp
      have R2: "sr.simp_rep ?t2 q (?S1⦇sb := (sb ?S1)⦇qh := unat ?v⦈⦈)" "simp_step q ?t1 ?t2"
        by (rule conjunct1[OF Q2(1)], rule conjunct2[OF Q2(1)])
      show ?thesis by (intro conjI Q2(3)[OF d1] R2(1)[unfolded eq] simp_step_trans[OF S1 R2(2)])
    qed
    have N: "sdisj q ?t1 ∧ simp_step q u ?t1 ∧ sr.simp_rep ?t1 q ?S" if a: "¬ ?v < qhead_C (heap_MsSolver_C ?t1 (bp q))"
    proof -
      have m: "min (qh (sb ss)) B = qh (sb ss)" using a lt by simp
      have eq: "?S1 = ?S" unfolding m by simp
      show ?thesis using d1 S1 R1 eq by simp
    qed
    show ?thesis unfolding Let_def using V A N by blast
  qed
  show ?thesis
    unfolding bs_intr_def
    supply CL[runs_to_vcg] FAIL[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(match premises in P: "sr.simp_rep _ q (ss⦇s_queue := []⦈)" ⇒ ‹fail› ¦ _ ⇒ ‹succeed›)?›)
    apply (all ‹(match premises in K: "sskeep q inz t0" and S: "simp_step q u t0" and R: "sr.simp_rep t0 q (ss⦇s_queue := []⦈)" for t0 ⇒
                  ‹insert POST[OF K S R] WI›)›)
    apply (all ‹(simp add: Let_def; fail)?›)
    done
qed


section ‹The outer loop body as AutoCorres2 produces it›

text ‹The size-1 check (C lines 446-450) with its ‹value› cell.›
definition bs_unit where
  "bs_unit bs clause ≡
     heap_MsLbool_C.assume_with_fresh_stack_ptr 1 (λt. UNIV)
       (λvalue⇩p. do {
          guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))));
          x ← gets (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))))));
          ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
          ret'_Bool'1 ← liftE (ms_solver_value' bs ret'struct_MsLit_C'1 value⇩p);
          ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                         (do { a ← gets (λs. heap_MsLbool_C s value⇩p);
                               ret'_Bool'2 ← return (ms_lbool_equal' a (MsLbool_C 0));
                               return (if ret'_Bool'2 = 0 then 1 else 0) }));
          unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) })
        })"

text ‹The verbose report (C lines 440-444).›
definition bs_verb where
  "bs_verb solver bs cnt subsumed deleted_literals ret ≡
     condition (λs. (ret::int) ≠ 0)
       (do {
          ret ← liftE (condition (λs. cnt = INT_MAX) (return (1::int))
                         (do { ret'unsigned_long'1 ← gets_the (ms_queue_size' (sque solver));
                               return (if 0x7FFFFFFF < ret'unsigned_long'1 then 1 else 0) }));
          unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
          liftE (do {
            guard (λs. - INT_MAX - 1 ≤ cnt smod 1000);
            guard (λs. cnt smod 1000 ≤ INT_MAX);
            condition (λs. cnt smod 1000 = 0)
              (do { guard (λs. 0 ≤ 2147483649 + cnt);
                    guard (λs. cnt < INT_MAX);
                    ret'unsigned_long'1 ← gets_the (ms_queue_size' (sque solver));
                    ret ← ms_report_subsumption_left' (sint (UCAST(64 → 32 signed) ret'unsigned_long'1)) subsumed deleted_literals;
                    return (cnt + 1) })
              (do { guard (λs. 0 ≤ 2147483649 + cnt);
                    guard (λs. cnt < INT_MAX);
                    return (cnt + 1) })
          })
        })
       (return cnt)"

text ‹One iteration after the dummy load, inside the ‹reference› cell (C lines 435-492).›
definition bs_iter where
  "bs_iter solver verbose out bs cnt deleted_literals subsumed ≡
     heap_w32.guard_with_fresh_stack_ptr 1 (λt. UNIV)
      (λreference⇩p. do {
         ret'_Bool'1 ← liftE (ms_queue_peek' (sque solver) reference⇩p);
         ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                        (do { ret'_Bool'2 ← ms_queue_pop' (sque solver);
                              return (if ret'_Bool'2 = 0 then 1 else 0) }));
         unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
         reference ← gets (λs. heap_w32 s reference⇩p);
         clause ← gets_the (ms_arena_get' (sar bs) reference);
         when (clause = NULL) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
         guard (λs. IS_VALID(MsClause_C) s clause);
         condition (λs. mark_C (heap_MsClause_C s clause) ≠ 0)
           (return (cnt, deleted_literals, subsumed))
           (do {
              ret ← liftE (do { guard (λs. verbose ≠ 0 ⟶ IS_VALID(MsSolver_C) s bs);
                                gets (λs. if verbose ≠ 0 ∧ 2 ≤ sint (verbosity_C (heap_MsSolver_C s bs)) then 1 else 0) });
              cnt ← bs_verb solver bs cnt subsumed deleted_literals ret;
              condition (λs. lsize s clause = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) }) skip;
              condition (λs. lsize s clause = 1) (bs_unit bs clause) skip;
              guard (λs. IS_VALID(MsSimpSolver_C) s solver);
              occurs ← gets (λs. MsOccurrenceVec_C.data_C (occurs_C (heap_MsSimpSolver_C s solver)));
              (best, i) ← whileLoop (λ(best, i) s. i < lsize s clause) (bs_bbody solver bs clause occurs) (- 1, 0);
              guard (λs. IS_VALID(MsOccurrence_C) s (occurs +⇩p best));
              ret ← gets (λs. MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (occurs +⇩p best)) ≠ 0);
              ret ← liftE (condition (λs. ret)
                             (do { ret'_Bool'1 ← ms_simp_clean_occ' solver best;
                                   return (if ret'_Bool'1 = 0 then 1 else 0) })
                             (return (0::int)));
              unless (ret = 0) (throw (Inl 0));
              list ← return (PTR(MsCRefVec_C) &(occurs +⇩p best→[''refs_C'']));
              guard (λs. IS_VALID(MsCRefVec_C) s list);
              refs ← gets (λs. MsCRefVec_C.data_C (heap_MsCRefVec_C s list));
              try (do {
                (deleted_literals, j, subsumed) ←
                  whileLoop (λ(deleted_literals, j, subsumed) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
                    (bs_jbody solver out bs clause reference⇩p list refs best cnt)
                    (deleted_literals, 0, subsumed);
                return (cnt, deleted_literals, subsumed)
              })
            })
       })"

text ‹The rest of an iteration after the size checks (C lines 452-491).›
definition bs_main where
  "bs_main solver out bs clause reference⇩p cnt deleted_literals subsumed ≡ do {
    guard (λs. IS_VALID(MsSimpSolver_C) s solver);
    occurs ← gets (λs. MsOccurrenceVec_C.data_C (occurs_C (heap_MsSimpSolver_C s solver)));
    (best, i) ← whileLoop (λ(best, i) s. i < lsize s clause) (bs_bbody solver bs clause occurs) (- 1, 0);
    guard (λs. IS_VALID(MsOccurrence_C) s (occurs +⇩p best));
    ret ← gets (λs. MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (occurs +⇩p best)) ≠ 0);
    ret ← liftE (condition (λs. ret)
                   (do { ret'_Bool'1 ← ms_simp_clean_occ' solver best;
                         return (if ret'_Bool'1 = 0 then 1 else 0) })
                   (return (0::int)));
    unless (ret = 0) (throw (Inl 0));
    list ← return (PTR(MsCRefVec_C) &(occurs +⇩p best→[''refs_C'']));
    guard (λs. IS_VALID(MsCRefVec_C) s list);
    refs ← gets (λs. MsCRefVec_C.data_C (heap_MsCRefVec_C s list));
    try (do {
      (deleted_literals, j, subsumed) ←
        whileLoop (λ(deleted_literals, j, subsumed) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
          (bs_jbody solver out bs clause reference⇩p list refs best cnt)
          (deleted_literals, 0, subsumed);
      return (cnt, deleted_literals, subsumed)
    })
   }"

lemmas bs_iter_fold = bs_iter_def[folded bs_main_def]

definition bs_clean where
  "bs_clean solver best ret ≡ condition (λs. ret)
                   (do { ret'_Bool'1 ← ms_simp_clean_occ' solver best;
                         return (if ret'_Bool'1 = 0 then 1 else 0) })
                   (return (0::int))"

definition bs_jtry where
  "bs_jtry solver out bs clause reference⇩p list refs best cnt deleted_literals subsumed ≡
    try (do {
      (deleted_literals, j, subsumed) ←
        whileLoop (λ(deleted_literals, j, subsumed) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
          (bs_jbody solver out bs clause reference⇩p list refs best cnt)
          (deleted_literals, 0, subsumed);
      return (cnt, deleted_literals, subsumed)
    })"

definition bs_best where
  "bs_best solver bs clause occurs ≡ whileLoop (λ(best, i) s. i < lsize s clause) (bs_bbody solver bs clause occurs) (- 1, 0)"

lemmas bs_main_fold = bs_main_def[folded bs_clean_def bs_jtry_def bs_best_def]

lemmas bs_fold2 = bs_fold[folded bs_intr_def bs_unit_def bs_verb_def, folded bs_iter_def]



section ‹The popped clause›

text ‹A queued clause other than the dummy with mark 0 is live (cf. ‹occ_mark0_slive›).›
lemma queue_mark0_slive:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and r: "r ∈ set (s_queue ss)"
    and nt: "r ≠ s_tmpunit ss" and m: "c_mark (cl (sb ss) r) = 0" and ln: "lrn (sb ss) = []"
  shows "slive ss r"
proof -
  note W = simp_wfBD[OF w]
  have qo: "queue_ok ss" using W(5) us by (simp add: simp_inv_def)
  have ra: "r ∈ arefs (ar (sb ss))" using qo r by (simp add: queue_ok_def)
  have X: "X = {s_tmpunit ss}" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(4))
  note S5 = swfBD(6)[OF W(1)]
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF S5])
  have al: "alive (ar (sb ss)) r" by (rule SW5_mark_alive[OF S5 ra]) (use m in ‹simp add: cl_def›)
  have sl: "a_slots (ar (sb ss)) ! aidx (ar (sb ss)) r ∈ set (a_slots (ar (sb ss)))"
    "s_ref (a_slots (ar (sb ss)) ! aidx (ar (sb ss)) r) = r"
    using aidx_props_w2[OF aw ra] by simp_all
  have rZ: "r ∉ Z"
  proof
    assume "r ∈ Z"
    then have "c_mark (s_cl (a_slots (ar (sb ss)) ! aidx (ar (sb ss)) r)) = 1"
      using S5 sl unfolding SW5_def by metis
    then show False using m by (simp add: cl_def aclause_def)
  qed
  have "r ∈ db_refs (SD R (sb ss)) ∪ X ∪ Z" using S5 al unfolding SW5_def by blast
  then have "r ∈ set (cls (sb ss))" "r ∉ R" using X nt rZ ln by (auto simp: db_refs_drop)
  then show ?thesis using slive_swfB[OF W(1)] by blast
qed

lemma slive_cinv:
  assumes w: "simp_wfB L B H F R X Z ss" and sl: "slive ss r"
  shows "cinv ss r (clits (sb ss) r)" "cl_ok (clits (sb ss) r)"
proof -
  note W = simp_wfBD[OF w]
  have rR: "r ∈ set (cls (sb ss))" "r ∉ R" using sl slive_swfB[OF W(1)] by blast+
  note V = swfB_live[OF W(1) rR]
  show "cinv ss r (clits (sb ss) r)" using V sl by (simp add: cinv_def)
  show "cl_ok (clits (sb ss) r)" using V(5,6) by (auto simp: cl_ok_def valid_lit_def)
qed


section ‹The verbose report (‹bs_verb›)›

lemma bs_verb_spec:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and c: "0 ≤ cnt" "cnt ≤ INT_MAX"
  shows "bs_verb q (bp q) cnt sub del ret ∙ u ⦃λres t. sskeep q inz t ∧
     ((∃c'. res = Result c' ∧ t = u ∧ 0 ≤ c' ∧ c' ≤ INT_MAX) ∨ (res = Exn (Inl 0) ∧ sfailed q ss u t))⦄"
proof -
  have FAIL: "solver_fail' (bp q) ∙ u ⦃Q⦄" if "⋀t. sskeep q inz t ⟹ sfailed q ss u t ⟹ Q (Result 0) t" for Q
    by (rule solver_fail'_skf[OF r k]) (use that in blast)
  have e: "cnt smod 1000 = cnt mod 1000" using c(1) by (cases "cnt = 0") (simp_all add: smod_int_def sgn_if)
  have sm: "- INT_MAX - 1 ≤ cnt smod 1000" "cnt smod 1000 ≤ INT_MAX"
    using e pos_mod_sign[of 1000 cnt] pos_mod_bound[of 1000 cnt] by (simp_all add: INT_MAX_def)
  show ?thesis
    unfolding bs_verb_def
    supply queue_size_vcg[OF sr_simp_rep_queue[OF r], runs_to_vcg] FAIL[runs_to_vcg]
      ms_report_subsumption_left'_spec[simp]
    apply runs_to_vcg
    using c sm k by (auto simp: INT_MAX_def)
qed

section ‹The dummy-unit load at the abstract level›

definition dmy_cl :: "cval ⇒ int ⇒ cval" where
  "dmy_cl c l = c⦇c_lits := [l], c_absw := absw_of [l]⦈"

definition dmy_eff :: "cst ⇒ 32 word ⇒ int ⇒ cst" where
  "dmy_eff cs d l = cs⦇ar := aupd (ar cs) d (λS. S⦇s_cl := dmy_cl (s_cl S) l⦈)⦈"

lemma dmy_cl_sel[simp]: "c_mark (dmy_cl c l) = c_mark c" "c_learnt (dmy_cl c l) = c_learnt c"
  "c_xtra (dmy_cl c l) = c_xtra c" "c_lits (dmy_cl c l) = [l]" "c_absw (dmy_cl c l) = absw_of [l]"
  by (simp_all add: dmy_cl_def)

lemma dmy_arena:
  fixes A :: arena_abs and l :: int
  assumes wf: "arena_wf' A" and d: "d ∈ arefs A"
  defines "A' ≡ aupd A d (λS. S⦇s_cl := dmy_cl (s_cl S) l⦈)"
  shows "aidx A' = aidx A" "arefs A' = arefs A" "alive A' = alive A"
    "⋀r. c_mark (aclause A' r) = c_mark (aclause A r)" "⋀r. c_learnt (aclause A' r) = c_learnt (aclause A r)"
    "⋀r. r ∈ arefs A ⟹ r ≠ d ⟹ aclause A' r = aclause A r"
    "aclause A' d = dmy_cl (aclause A d) l"
    "⋀s. s ∈ set (a_slots A') ⟹ ∃s0∈set (a_slots A). s_freed s = s_freed s0 ∧ s_reloced s = s_reloced s0 ∧
          s_ref s = s_ref s0 ∧ c_mark (s_cl s) = c_mark (s_cl s0)"
    "a_xfield A' = a_xfield A" "a_slots A' = (a_slots A)[aidx A d := (a_slots A ! aidx A d)⦇s_cl := dmy_cl (aclause A d) l⦈]"
proof -
  let ?f = "λS::aslot. S⦇s_cl := dmy_cl (s_cl S) l⦈" let ?j = "aidx A d"
  have j: "?j < length (a_slots A)" by (rule aidx_props_w2(1)[OF wf d])
  have m: "map s_ref (a_slots A') = map s_ref (a_slots A)" unfolding A'_def by (rule map_s_ref_aupd) simp
  show ai: "aidx A' = aidx A" using aidx_cong[OF m] by blast
  show ar: "arefs A' = arefs A" unfolding arefs_def by (metis m set_map)
  have nth: "a_slots A' ! k = (if k = ?j then ?f (a_slots A ! k) else a_slots A ! k)" for k
    using j by (cases "k < length (a_slots A)") (auto simp: A'_def aupd_def nth_update_beyond)
  show "alive A' = alive A" by (rule ext) (simp add: alive_def ai ar nth)
  show "c_mark (aclause A' r) = c_mark (aclause A r)" "c_learnt (aclause A' r) = c_learnt (aclause A r)" for r
    by (simp_all add: aclause_def ai nth)
  show "aclause A' r = aclause A r" if "r ∈ arefs A" "r ≠ d" for r
  proof -
    have "aidx A r ≠ ?j" using aidx_props_w2[OF wf] that d by metis
    then show ?thesis by (simp add: aclause_def ai nth)
  qed
  show "aclause A' d = dmy_cl (aclause A d) l" by (simp add: aclause_def ai nth)
  show "a_xfield A' = a_xfield A" by (simp add: A'_def)
  show sl: "a_slots A' = (a_slots A)[aidx A d := (a_slots A ! aidx A d)⦇s_cl := dmy_cl (aclause A d) l⦈]"
    by (simp add: A'_def aupd_def aclause_def)
  show "∃s0∈set (a_slots A). s_freed s = s_freed s0 ∧ s_reloced s = s_reloced s0 ∧
          s_ref s = s_ref s0 ∧ c_mark (s_cl s) = c_mark (s_cl s0)" if "s ∈ set (a_slots A')" for s
  proof -
    have "s ∈ insert (?f (a_slots A ! ?j)) (set (a_slots A))"
      using that set_update_subset_insert[of "a_slots A" ?j] by (auto simp: A'_def aupd_def)
    then show ?thesis using j by (auto intro: bexI[of _ "a_slots A ! ?j"])
  qed
qed

lemma arena_wf'_dmy:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A" and len: "length (c_lits (aclause A r)) = 1" and l: "0 ≤ l"
  shows "arena_wf' (aupd A r (λS. S⦇s_cl := dmy_cl (s_cl S) l⦈))"
proof -
  let ?cv = "dmy_cl (aclause A r) l"
  let ?f = "λS::aslot. S⦇s_cl := dmy_cl (s_cl S) l⦈"
  let ?A = "aupd A r ?f" and ?j = "aidx A r"
  have j: "?j < length (a_slots A)" using aidx_props_w2(1)[OF wf r] .
  have cvj: "s_cl (a_slots A ! ?j) = aclause A r" by (simp add: aclause_def)
  have sl: "a_slots ?A = (a_slots A)[?j := ?f (a_slots A ! ?j)]" by (simp add: aupd_def)
  have len': "length (a_slots ?A) = length (a_slots A)" by (simp add: sl)
  have maw: "map s_aw (a_slots ?A) = map s_aw (a_slots A)" by (rule aupd_map) simp
  have take: "sum_list (map s_aw (take k (a_slots ?A))) = sum_list (map s_aw (take k (a_slots A)))" for k
    by (metis maw take_map)
  have nth: "a_slots ?A ! k = (if k = ?j then ?f (a_slots A ! ?j) else a_slots A ! k)"
    if "k < length (a_slots A)" for k using that j sl by simp
  have csz: "csize ?cv = csize (aclause A r)" using len by (simp add: csize_def)
  have set: "set (a_slots ?A) ⊆ insert (?f (a_slots A ! ?j)) (set (a_slots A))"
    using sl by (metis set_update_subset_insert)
  have mem: "a_slots A ! ?j ∈ set (a_slots A)" using j by simp
  have W: "∀k<length (a_slots A). unat (s_ref (a_slots A ! k)) = sum_list (map s_aw (take k (a_slots A))) ∧
              csize (s_cl (a_slots A ! k)) ≤ s_aw (a_slots A ! k)"
    "a_words A = sum_list (map s_aw (a_slots A))" "a_words A ≤ 2^32 - 1"
    "a_wasted A ≤ a_words A"
    "∀s∈set (a_slots A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)"
    "∀s∈set (a_slots A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
    "∀s∈set (a_slots A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
        c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    using wf unfolding arena_wf'_def by blast+
  have WW: "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A))) ≤ a_wasted A"
    "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots A)))"
    using wf unfolding arena_wf'_def by blast+
  have A1: "∀k<length (a_slots ?A). unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
              csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
  proof (intro allI impI)
    fix k assume "k < length (a_slots ?A)"
    then have k: "k < length (a_slots A)" using len' by simp
    have o: "unat (s_ref (a_slots A ! k)) = sum_list (map s_aw (take k (a_slots A)))"
      "csize (s_cl (a_slots A ! k)) ≤ s_aw (a_slots A ! k)" using W(1) k by simp_all
    show "unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
          csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
    proof (cases "k = ?j")
      case True
      have "csize ?cv ≤ s_aw (a_slots A ! k)" using o(2) csz cvj True by simp
      then show ?thesis using o(1) nth[OF k] take[of k] True cvj by simp
    next
      case False then show ?thesis using o nth[OF k] take[of k] by simp
    qed
  qed
  have wst1: "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots ?A))) ≤ a_wasted A"
    using sum_filter_upd_le[of ?j "a_slots A" s_freed "?f (a_slots A ! ?j)" "csize ∘ s_cl"] j csz cvj WW(1)
    unfolding sl by simp
  have wst2: "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots ?A)))"
    using sum_filter_upd_eq[of ?j "a_slots A" s_freed "?f (a_slots A ! ?j)" s_aw] j WW(2)
    unfolding sl by simp
  have xt: "∀s∈set (a_slots ?A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)"
    proof
      assume "s = ?f (a_slots A ! ?j)"
      moreover have "c_xtra (aclause A r) = (c_learnt (aclause A r) ∨ a_xfield A)" using W(5) mem cvj by metis
      ultimately show ?thesis using cvj by simp
    qed (use W(5) in blast)
  qed
  have ml: "∀s∈set (a_slots ?A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
    proof
      assume "s = ?f (a_slots A ! ?j)"
      moreover have "length (c_lits (aclause A r)) ≤ ms_clause_max_lits" using W(6) mem cvj by metis
      ultimately show ?thesis using len by simp
    qed (use W(6) in blast)
  qed
  have ab: "∀s∈set (a_slots ?A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    proof
      assume "s = ?f (a_slots A ! ?j)"
      then show ?thesis using l by (simp add: absw_of_def)
    qed (use W(7) in blast)
  qed
  have ws: "a_words A = sum_list (map s_aw (a_slots ?A))" using W(2) maw by simp
  show ?thesis unfolding arena_wf'_def aupd_sel
    by (intro conjI; (rule A1 xt ml ab ws wst1 wst2 W(3) W(4))?)
qed

lemma db_refs_ar[simp]: "db_refs (cs⦇ar := A⦈) = db_refs cs"
  by (simp add: db_refs_def)

lemma drop_refs_ar: "Simp_State.drop_refs R (cs⦇ar := A⦈) = (Simp_State.drop_refs R cs)⦇ar := A⦈"
  by (simp add: Simp_State.drop_refs_def)

text ‹Changing the arena so that only the clause of ‹d› (not in the database,
  not watched) changes keeps the database-level conjuncts.›
lemma darena_W4:
  assumes ae: "alive A' = alive (ar cs)" and ce: "⋀r. r ∈ db_refs cs ⟹ clits (cs⦇ar := A'⦈) r = clits cs r"
  shows "W4 (cs⦇ar := A'⦈) = W4 cs"
proof -
  have "W4_at (cs⦇ar := A'⦈) i = W4_at cs i" for i
    using ce[of "rsn cs ! lit_var (trail cs ! i)"]
    by (cases "rsn cs ! lit_var (trail cs ! i) ∈ db_refs cs") (simp_all add: W4_at_def ae lv_def)
  then show ?thesis by (simp add: W4_alt)
qed

lemma darena_wl_inv:
  assumes ce: "⋀r. r ∈ db_refs cs ⟹ clits (cs⦇ar := A'⦈) r = clits cs r"
  shows "wl_inv Q (cs⦇ar := A'⦈) = wl_inv Q cs" "wl_invB L B Q (cs⦇ar := A'⦈) = wl_invB L B Q cs"
  using ce by (simp_all add: wl_inv_def wl_invB_def small_def lv_def)

lemma darena_W10:
  assumes ce: "⋀r. r ∈ db_refs cs ⟹ clits (cs⦇ar := A'⦈) r = clits cs r"
  shows "W10 (cs⦇ar := A'⦈) = W10 cs"
proof -
  have "(∑r∈set (cls cs). length (clits (cs⦇ar := A'⦈) r)) = (∑r∈set (cls cs). length (clits cs r))"
    by (rule sum.cong) (use ce in ‹auto simp: db_refs_def›)
  moreover have "(∑r∈set (lrn cs). length (clits (cs⦇ar := A'⦈) r)) = (∑r∈set (lrn cs). length (clits cs r))"
    by (rule sum.cong) (use ce in ‹auto simp: db_refs_def›)
  ultimately show ?thesis by (simp add: W10_def)
qed

lemma darena_W6:
  assumes ae: "alive A' = alive (ar cs)" and re: "arefs A' = arefs (ar cs)"
    and ce: "⋀r. alive (ar cs) r ⟹ r ≠ d ⟹ clits (cs⦇ar := A'⦈) r = clits cs r"
    and dd: "d ∉ db_refs cs" and dba: "∀r∈db_refs cs. alive (ar cs) r"
    and wd: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)). wref w ≠ d"
  shows "W6 (cs⦇ar := A'⦈) = W6 cs"
proof -
  have cd: "clits (cs⦇ar := A'⦈) r = clits cs r" if "r ∈ db_refs cs" for r
    using ce[of r] dba dd that by blast
  have cw: "clits (cs⦇ar := A'⦈) (wref w) = clits cs (wref w)"
    if "x < 2 * nv cs" "w ∈ set (fst (cst.wl cs ! x))" "alive (ar cs) (wref w)" for x w
    using ce[of "wref w"] wd that by blast
  have P1: "(∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs A' ∧ valid_lit (nv cs) (wblk w) ∧
        (alive A' (wref w) ⟶
           int x ∈ {lit_neg (clits (cs⦇ar := A'⦈) (wref w) ! 0), lit_neg (clits (cs⦇ar := A'⦈) (wref w) ! 1)} ∧
           wblk w ∈ set (clits (cs⦇ar := A'⦈) (wref w))) ∧
        (¬ alive A' (wref w) ⟶ snd (cst.wl cs ! x))) =
      (∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x)))"
    using cw by (auto simp: ae re)
  show ?thesis unfolding W6_def using P1 cd by simp
qed

lemma dmy_basics:
  fixes l :: int
  assumes S5: "SW5 R X Z cs" and dX: "d ∈ X"
  shows "arena_wf' (ar cs)" "d ∈ arefs (ar cs)" "d ∉ db_refs cs" "length (clits cs d) = 1"
    "alive (ar (dmy_eff cs d l)) = alive (ar cs)" "arefs (ar (dmy_eff cs d l)) = arefs (ar cs)"
    "⋀r. alive (ar cs) r ⟹ r ≠ d ⟹ clits (dmy_eff cs d l) r = clits cs r"
    "⋀r. c_mark (cl (dmy_eff cs d l) r) = c_mark (cl cs r)"
    "⋀r. c_learnt (cl (dmy_eff cs d l) r) = c_learnt (cl cs r)"
    "clits (dmy_eff cs d l) d = [l]"
    "∀r∈db_refs (SD R cs). alive (ar cs) r" "∀r∈db_refs (SD R cs). r ≠ d"
    "⋀r. r ∈ db_refs (SD R cs) ⟹ clits (dmy_eff cs d l) r = clits cs r"
    "SD R (dmy_eff cs d l) = (SD R cs)⦇ar := ar (dmy_eff cs d l)⦈"
    "dmy_eff cs d l = cs⦇ar := ar (dmy_eff cs d l)⦈"
proof -
  show aw: "arena_wf' (ar cs)" using S5 by (simp add: SW5_def)
  have al: "alive (ar cs) d" "d ∉ db_refs cs" using SW5_X_alive[OF S5 dX] by simp_all
  show da: "d ∈ arefs (ar cs)" using al by (simp add: alive_def)
  show "d ∉ db_refs cs" by (rule al(2))
  show "length (clits cs d) = 1" using S5 dX unfolding SW5_def by blast
  note D = dmy_arena[where l=l, OF aw da]
  have ea: "ar (dmy_eff cs d l) = aupd (ar cs) d (λS. S⦇s_cl := dmy_cl (s_cl S) l⦈)" by (simp add: dmy_eff_def)
  show "alive (ar (dmy_eff cs d l)) = alive (ar cs)" "arefs (ar (dmy_eff cs d l)) = arefs (ar cs)"
    unfolding ea by (rule D(3), rule D(2))
  show ce: "clits (dmy_eff cs d l) r = clits cs r" if "alive (ar cs) r" "r ≠ d" for r
    using D(6)[of r] that by (simp add: clits_def cl_def ea alive_def)
  show "c_mark (cl (dmy_eff cs d l) r) = c_mark (cl cs r)" "c_learnt (cl (dmy_eff cs d l) r) = c_learnt (cl cs r)" for r
    using D(4,5) by (simp_all add: cl_def ea)
  show "clits (dmy_eff cs d l) d = [l]" using D(7) by (simp add: clits_def cl_def ea)
  show dba: "∀r∈db_refs (SD R cs). alive (ar cs) r" using S5 unfolding SW5_def by blast
  show dbd: "∀r∈db_refs (SD R cs). r ≠ d" using al(2) by (auto simp: db_refs_drop db_refs_def)
  show "clits (dmy_eff cs d l) r = clits cs r" if "r ∈ db_refs (SD R cs)" for r using ce dba dbd that by blast
  show "SD R (dmy_eff cs d l) = (SD R cs)⦇ar := ar (dmy_eff cs d l)⦈" by (simp add: dmy_eff_def drop_refs_ar)
  show "dmy_eff cs d l = cs⦇ar := ar (dmy_eff cs d l)⦈" by (simp add: dmy_eff_def)
qed

lemma dmy_SW5:
  assumes S5: "SW5 R X Z cs" and dX: "d ∈ X" and l: "0 ≤ l"
  shows "SW5 R X Z (dmy_eff cs d l)"
proof -
  note B = dmy_basics(1-4)[OF S5 dX] dmy_basics(5-10)[where l=l, OF S5 dX] dmy_basics(11-12)[OF S5 dX] dmy_basics(13-15)[where l=l, OF S5 dX]
  let ?c = "dmy_eff cs d l" let ?A = "ar ?c"
  have ea: "?A = aupd (ar cs) d (λS. S⦇s_cl := dmy_cl (s_cl S) l⦈)" by (simp add: dmy_eff_def)
  note D = dmy_arena[where l=l, OF B(1,2), folded ea]
  have aw: "arena_wf' ?A" unfolding ea by (rule arena_wf'_dmy[OF B(1,2) _ l]) (use B(4) in ‹simp add: clits_def cl_def›)
  have e: "cls ?c = cls cs" "lrn ?c = lrn cs" "nv ?c = nv cs" "db_refs (SD R ?c) = db_refs (SD R cs)" "db_refs ?c = db_refs cs"
    by (simp_all add: dmy_eff_def db_refs_drop)
  note S = S5[unfolded SW5_def]
  have c12: "∀r∈db_refs (SD R ?c). 2 ≤ length (clits ?c r) ∧ distinct (map lit_var (clits ?c r)) ∧
                     (∀l∈set (clits ?c r). valid_lit (nv ?c) l) ∧ c_mark (cl ?c r) = 0"
    using S B(13,8) e by simp
  have c13: "∀r∈X. length (clits ?c r) = 1 ∧ ¬ c_learnt (cl ?c r) ∧ c_mark (cl ?c r) = 0"
  proof
    fix r assume r: "r ∈ X"
    show "length (clits ?c r) = 1 ∧ ¬ c_learnt (cl ?c r) ∧ c_mark (cl ?c r) = 0"
    proof (cases "r = d")
      case True then show ?thesis using B(10,8,9) S r by simp
    next
      case False
      have "alive (ar cs) r" using SW5_X_alive[OF S5 r] by simp
      then show ?thesis using B(7)[OF _ False] B(8,9) S r by simp
    qed
  qed
  have c14: "∀s∈set (a_slots ?A). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    then obtain s0 where "s0 ∈ set (a_slots (ar cs))" "s_freed s = s_freed s0" "s_ref s = s_ref s0"
      "c_mark (s_cl s) = c_mark (s_cl s0)" using D(8) by blast
    then show "(s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1" using S by simp
  qed
  have c2: "∀s∈set (a_slots ?A). ¬ s_reloced s"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    then obtain s0 where "s0 ∈ set (a_slots (ar cs))" "s_reloced s = s_reloced s0" using D(8) by blast
    then show "¬ s_reloced s" using S by simp
  qed
  show ?thesis unfolding SW5_def
    using aw c2 c12 c13 c14 S B(5,6,9) e by (simp add: cl_def)
qed

lemma dmy_swf_m7:
  assumes w: "swf_m7 H R X Z cs" and dX: "d ∈ X" and l: "0 ≤ l"
  shows "swf_m7 H R X Z (dmy_eff cs d l)"
proof -
  have S5: "SW5 R X Z cs" and SX: "SWX (X ∪ Z) cs" using w by (simp_all add: swf_m7_def)
  note B = dmy_basics(1-4)[OF S5 dX] dmy_basics(5-10)[where l=l, OF S5 dX] dmy_basics(11-12)[OF S5 dX] dmy_basics(13-15)[where l=l, OF S5 dX]
  let ?A = "ar (dmy_eff cs d l)"
  have ce: "⋀r. r ∈ db_refs (SD R cs) ⟹ clits ((SD R cs)⦇ar := ?A⦈) r = clits (SD R cs) r"
    using B(13) B(14) by (metis drop_refs_cl(2))
  have ae: "alive ?A = alive (ar (SD R cs))" using B(5) by simp
  have W4: "W4 (SD R (dmy_eff cs d l)) = W4 (SD R cs)" unfolding B(14) by (rule darena_W4[OF ae ce])
  have W10: "W10 (SD R (dmy_eff cs d l)) = W10 (SD R cs)" unfolding B(14) by (rule darena_W10[OF ce])
  have wd: "∀x<2 * nv (SD R cs). ∀w∈set (fst (cst.wl (SD R cs) ! x)). wref w ≠ d"
    using SX dX by (auto simp: SWX_def)
  have ce6: "⋀r. alive (ar (SD R cs)) r ⟹ r ≠ d ⟹ clits ((SD R cs)⦇ar := ?A⦈) r = clits (SD R cs) r"
    using B(7) B(14) by (metis drop_refs_cl(2) drop_refs_simps)
  have W6: "W6 (SD R (dmy_eff cs d l)) = W6 (SD R cs)" unfolding B(14)
    by (rule darena_W6[OF ae _ ce6 _ _ wd]) (use B(6,11,12) in ‹auto simp: db_refs_drop db_refs_def›)
  have o: "W0 (dmy_eff cs d l) = W0 cs" "W1 (dmy_eff cs d l) = W1 cs" "W2 (dmy_eff cs d l) = W2 cs"
    "W3 (dmy_eff cs d l) = W3 cs" "W8 (dmy_eff cs d l) = W8 cs" "W9 (dmy_eff cs d l) = W9 cs"
    "SW11 H (dmy_eff cs d l) = SW11 H cs" "SWX (X ∪ Z) (dmy_eff cs d l) = SWX (X ∪ Z) cs"
    by (simp_all add: dmy_eff_def W0_def W1_def W2_def W3_def W8_def W9_def SW11_def SWX_def level_at_def dl_def tlast_def)
  show ?thesis using w dmy_SW5[OF S5 dX l] W4 W6 W10 o by (simp add: swf_m7_def)
qed

lemma dmy_W7B:
  assumes S5: "SW5 R X Z cs" and dX: "d ∈ X"
  shows "W7B L B (SD R (dmy_eff cs d l)) = W7B L B (SD R cs)" "W7 (SD R (dmy_eff cs d l)) = W7 (SD R cs)"
proof -
  note Bs = dmy_basics(1-4)[OF S5 dX] dmy_basics(5-10)[where l=l, OF S5 dX] dmy_basics(11-12)[OF S5 dX] dmy_basics(13-15)[where l=l, OF S5 dX]
  let ?A = "ar (dmy_eff cs d l)"
  have ce: "⋀r. r ∈ db_refs (SD R cs) ⟹ clits ((SD R cs)⦇ar := ?A⦈) r = clits (SD R cs) r"
    using Bs(13) Bs(14) by (metis drop_refs_cl(2))
  note WI = darena_wl_inv[OF ce]
  show "W7B L B (SD R (dmy_eff cs d l)) = W7B L B (SD R cs)" "W7 (SD R (dmy_eff cs d l)) = W7 (SD R cs)"
    unfolding Bs(14) W7B_def W7_def using WI by simp_all
qed

lemma dmy_eff_sel[simp]:
  "nv (dmy_eff cs d l) = nv cs" "cls (dmy_eff cs d l) = cls cs" "lrn (dmy_eff cs d l) = lrn cs"
  "trail (dmy_eff cs d l) = trail cs" "tlim (dmy_eff cs d l) = tlim cs" "ok (dmy_eff cs d l) = ok cs"
  "dec (dmy_eff cs d l) = dec cs" "qh (dmy_eff cs d l) = qh cs" "failed (dmy_eff cs d l) = failed cs"
  "hooks (dmy_eff cs d l) = hooks cs" "lvl (dmy_eff cs d l) = lvl cs" "a_xfield (ar (dmy_eff cs d l)) = a_xfield (ar cs)"
  "rootlen (dmy_eff cs d l) = rootlen cs" "tcap (dmy_eff cs d l) = tcap cs"
  by (simp_all add: dmy_eff_def rootlen_def)

lemma dmy_eff_qh: "(dmy_eff cs d l)⦇qh := n⦈ = dmy_eff (cs⦇qh := n⦈) d l"
  by (simp add: dmy_eff_def)

lemma occ_ok_cong_K: "(⋀r. L r ⟹ K1 r = K2 r) ⟹ occ_ok n Oc L K1 P D = occ_ok n Oc L K2 P D"
  unfolding occ_ok_def by auto

lemma simp_wf_full_dmy:
  fixes l b :: int
  assumes w: "simp_wf_full H F R X Z T" and us: "s_use_simp T" and l: "0 ≤ l"
  defines "T' ≡ T⦇sb := dmy_eff (sb T) (s_tmpunit T) l, s_bwd_assigns := b, s_queue := [s_tmpunit T]⦈"
  shows "simp_wf_full H F R X Z T'"
proof -
  let ?d = "s_tmpunit T"
  note O = simp_wf_fullD(1)[OF w]
  have X: "X = {?d}" and xf: "a_xfield (ar (sb T))" using simp_wfD(4,5)[OF simp_wf_occD(1)[OF O] us] by simp_all
  have sw: "swf H R X Z (sb T)" by (rule simp_wf_fullD(3)[OF w])
  have S5: "SW5 R X Z (sb T)" by (rule swfD(6)[OF sw])
  have dX: "?d ∈ X" using X by simp
  note B = dmy_basics(1-4)[OF S5 dX] dmy_basics(5-10)[where l=l, OF S5 dX] dmy_basics(11-12)[OF S5 dX]
    dmy_basics(13-15)[where l=l, OF S5 dX]
  have sw': "swf H R X Z (sb T')"
    using sw dmy_swf_m7[OF _ dX l] dmy_W7B(2)[OF S5 dX, where l=l] by (simp add: swf_m7_iff T'_def)
  have sl: "slive T' = slive T"
    by (rule ext) (simp add: slive_def T'_def B(5) B(8))
  have cl: "clits (sb T') r = clits (sb T) r" if "slive T r" for r
  proof -
    have "r ∈ db_refs (SD R (sb T))" using that slive_def S5 SW5_R[OF S5] by (auto simp: db_refs_drop)
    then show ?thesis using B(13) by (simp add: T'_def)
  qed
  have sc: "scur T' = scur T"
  proof -
    have "map (clits (sb T')) (filter (slive T) (cls (sb T))) = map (clits (sb T)) (filter (slive T) (cls (sb T)))"
      by (rule map_cong[OF refl]) (use cl in simp)
    then show ?thesis using sl by (simp add: scur_def T'_def α_def)
  qed
  have sv: "sv T' = sv T" using sc by (simp add: sv_def selim_def sfroz_def sdec_def T'_def)
  have oi: "occ_inv T' = occ_inv T"
    unfolding occ_inv_def sl using occ_ok_cong_K[of "slive T" "clits (sb T')" "clits (sb T)"] cl B(6)
    by (simp add: T'_def)
  have qo: "queue_ok T'" using B(2) B(6) by (simp add: queue_ok_def T'_def)
  have si: "simp_inv F T" using simp_wfD(2)[OF simp_wf_occD(1)[OF O]] .
  have si': "simp_inv F T'" using si sv oi qo by (simp add: simp_inv_def T'_def)
  have oe: "occ_ext X T'" using simp_wf_fullD(13)[OF w us] by (simp add: occ_ext_def T'_def)
  have so: "slen_ok T'" using simp_wf_occD(5)[OF O] by (simp add: slen_ok_def T'_def)
  have sln: "simp_lens T'" using simp_wf_fullD(2)[OF w] by (simp add: simp_lens_def T'_def)
  have "simp_wf H F R X Z T'" using sw' si' X xf B(5) by (simp add: simp_wf_def T'_def)
  then show ?thesis using oe so sln us by (simp add: simp_wf_full_def simp_wf_occ_def T'_def)
qed

lemma simp_wfB_dmy:
  fixes l :: int
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and l: "0 ≤ l"
  shows "simp_wfB L B H F R X Z (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) l, s_bwd_assigns := b, s_queue := [s_tmpunit ss]⦈)"
proof -
  note W = simp_wfBD[OF w]
  have X: "X = {s_tmpunit ss}" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(4))
  have S5: "SW5 R X Z (sb ss)" by (rule swfBD(6)[OF W(1)])
  have dX: "s_tmpunit ss ∈ X" using X by simp
  have m7: "swf_m7 H R X Z (sb ss)" and w7: "W7B L B (SD R (sb ss))" using W(1) by (simp_all add: swfB_def)
  have sB: "swfB L B H R X Z (dmy_eff (sb ss) (s_tmpunit ss) l)"
    using dmy_swf_m7[OF m7 dX l] dmy_W7B(1)[OF S5 dX, where l=l] w7 by (simp add: swfB_def)
  have q0: "qh0 (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) l, s_bwd_assigns := b, s_queue := [s_tmpunit ss]⦈) =
      (qh0 ss)⦇sb := dmy_eff (sb (qh0 ss)) (s_tmpunit (qh0 ss)) l, s_bwd_assigns := b, s_queue := [s_tmpunit (qh0 ss)]⦈"
    by (simp add: qh0_def dmy_eff_def)
  have us0: "s_use_simp (qh0 ss)" using us by (simp add: qh0_def)
  have F: "simp_wf_full H F R X Z (qh0 (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) l, s_bwd_assigns := b, s_queue := [s_tmpunit ss]⦈))"
    unfolding q0 by (rule simp_wf_full_dmy[OF W(2) us0 l])
  have bf: "bfree L B R (dmy_eff (sb ss) (s_tmpunit ss) l)"
  proof -
    note Bs = dmy_basics(13)[where l=l, OF S5 dX]
    have "r ∈ db_refs (SD R (sb ss))" if "r ∈ set (cls (sb ss))" "r ∉ R" for r using that by (simp add: db_refs_drop)
    then show ?thesis using W(4) Bs unfolding bfree_def small_def by simp
  qed
  show ?thesis using sB F W(3) bf by (simp add: simp_wfB_def)
qed


section ‹The dummy-unit load on the heap›

lemma clause_lit0_write:
  assumes cr: "clause_rep s c cv" and len: "length (c_lits cv) = 1" and v: "- 2147483648 ≤ v" "v ≤ 2147483647"
  defines "q ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of c)))"
  defines "t ≡ heap_w32_update (λh. h(q := word_of_int v)) s"
  shows "IS_VALID(32 word) s q ∧ clause_rep t c (cv⦇c_lits := [v]⦈) ∧ cl_frame s t c"
proof -
  let ?lv = "lits_of c" let ?L = "c_lits cv"
  have ir: "int.rep s ?lv (map word_of_int ?L)" by (rule clause_rep_lits[OF cr])
  have kc: "0 < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s ?lv))" using int.rep_cap[OF ir] len by simp
  have cv: "IS_VALID(32 word) s q" using int.rep_cell_valid[OF ir kc] by (simp add: q_def)
  have qs: "ptr_span q ⊆ int.blk s ?lv" using int.rep_cell_span[OF kc] by (simp add: q_def)
  have fr: "lframe (ptr_span q) s t" unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have hv: "heap_MsIntVec_C t = heap_MsIntVec_C s" by (simp add: t_def)
  have nr: "int.rep t ?lv ((map word_of_int ?L)[0 := word_of_int v])"
    apply (rule int.rep_set_cell[OF ir, THEN conjunct1])
    using len int.cell_cc_neq[OF ir, of _ 0] int.rep_cap[OF ir]
    by (auto simp: t_def q_def fun_upd_apply)
  have bk: "int.blk t ?lv = int.blk s ?lv" by (simp add: int.blk_def hv)
  have cspan: "ptr_span c ∩ ptr_span q = {}" using cr qs by (auto simp: clause_rep_def)
  have hc: "heap_MsClause_C t c = heap_MsClause_C s c" by (rule heap_MsClause_C_lframe[OF fr cspan])
  have vt: "IS_VALID(MsClause_C) t c" using clause_rep_valid[OF cr] by (simp add: t_def)
  have lo: "lits_ok [v]" using v by (simp add: lits_ok_def)
  obtain x where x: "?L = [x]" using len by (cases ?L) auto
  have crt: "clause_rep t c (cv⦇c_lits := [v]⦈)" using cr nr lo hc bk vt x by (simp add: clause_rep_def clause_fields_def)
  have lf: "lframe (clause_fp s c) s t" by (rule lframe_mono[OF fr]) (use qs in ‹auto simp: clause_fp_def›)
  have cf: "cl_frame s t c" using lf bk by (simp add: cl_frame_def clause_fp_def t_def)
  show ?thesis using cv crt cf by simp
qed

lemma dmy_clause_calc:
  assumes cr: "clause_rep s c cv" and len: "length (c_lits cv) = 1" and xt: "c_xtra cv" and nl: "¬ c_learnt cv"
    and l: "0 ≤ l" "l ≤ 2147483647"
  defines "s2 ≡ heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))) := word_of_int l)) s"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))))"
    "ms_clause_calc_abstraction' c ∙ s2 ⦃λres t. res = Result 1 ∧ clause_rep t c (dmy_cl cv l) ∧ cl_frame s t c ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s⦄"
proof -
  have lb: "- 2147483648 ≤ l" using l by simp
  note W = clause_lit0_write[OF cr len lb l(2), folded lits_heap, folded s2_def]
  show "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))))"
    using W by simp
  have cr2: "clause_rep s2 c (cv⦇c_lits := [l]⦈)" and cf2: "cl_frame s s2 c" using W by simp_all
  have co: "c_xtra (cv⦇c_lits := [l]⦈) ∧ ¬ c_learnt (cv⦇c_lits := [l]⦈) ∧ calc_ok (c_lits (cv⦇c_lits := [l]⦈))"
    using xt nl l by (simp add: calc_ok_def)
  show "ms_clause_calc_abstraction' c ∙ s2 ⦃λres t. res = Result 1 ∧ clause_rep t c (dmy_cl cv l) ∧ cl_frame s t c ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s⦄"
  proof (rule runs_to_weaken[OF ms_clause_calc_abstraction'_spec[OF cr2]])
    fix res t
    assume P: "if c_xtra (cv⦇c_lits := [l]⦈) ∧ ¬ c_learnt (cv⦇c_lits := [l]⦈) ∧ calc_ok (c_lits (cv⦇c_lits := [l]⦈))
      then res = Result 1 ∧
           t = heap_MsClause_C_map c (extra_C_update (abstraction_C_update (λ_. absw_of (c_lits (cv⦇c_lits := [l]⦈))))) s2 ∧
           clause_rep t c ((cv⦇c_lits := [l]⦈)⦇c_absw := absw_of (c_lits (cv⦇c_lits := [l]⦈))⦈)
      else res = Result 0 ∧ t = s2"
    note P3 = P[unfolded if_P[OF co]]
    have t: "t = heap_MsClause_C_map c (extra_C_update (abstraction_C_update (λ_. absw_of [l]))) s2" using P3 by simp
    have ct: "clause_rep t c (dmy_cl cv l)" using P3[THEN conjunct2, THEN conjunct2] by (simp add: dmy_cl_def)
    have iv: "heap_MsIntVec_C t = heap_MsIntVec_C s2" unfolding t by (simp add: lits_heap)
    have fpt: "clause_fp t c = clause_fp s2 c" using int_rep_cong[OF iv] t by (simp add: clause_fp_def)
    have f2: "lframe (ptr_span c) s2 t" unfolding t by (rule lframe_heap_MsClause_C_map0)
    have fr: "lframe (clause_fp s c) s t"
      by (rule lframe_mono[OF lframe_trans[OF conjunct1[OF cf2[unfolded cl_frame_def]] f2]])
         (use cf2 in ‹auto simp: clause_fp_def cl_frame_def›)
    have "cl_frame s t c" using cf2 fpt fr t by (simp add: cl_frame_def)
    moreover have "dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s" by (simp add: t s2_def)
    ultimately show "res = Result 1 ∧ clause_rep t c (dmy_cl cv l) ∧ cl_frame s t c ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s" using P3 ct by simp
  qed
qed

lemma dmy_solver:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf' (ar cs)" and d: "d ∈ arefs (ar cs)"
    and len: "length (clits cs d) = 1" and xt: "c_xtra (cl cs d)" and nl: "¬ c_learnt (cl cs d)"
    and l: "0 ≤ l" "l ≤ 2147483647"
  defines "cp ≡ cpt s (sar p) (ar cs) d"
  defines "s2 ≡ heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s cp))) := word_of_int l)) s"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s cp))))"
    "ms_clause_calc_abstraction' cp ∙ s2 ⦃λres t. res = Result 1 ∧ solver_rep t p (dmy_eff cs d l) ∧ sstep s p {} t ∧
        heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s⦄"
proof -
  let ?A = "ar cs" let ?a = "sar p" let ?j = "aidx (ar cs) d"
  note ar = solver_rep_arena[OF rep]
  note cr = arena_rep_cpt_w2[OF ar aw d, folded cp_def]
  have j: "?j < length (a_slots ?A)" by (rule aidx_props_w2(1)[OF aw d])
  have cdef: "cp = clause_of (acell s ?a ?j)" by (simp add: cp_def cpt_def)
  have e1: "length (c_lits (aclause ?A d)) = 1" "c_xtra (aclause ?A d)" "¬ c_learnt (aclause ?A d)"
    using len xt nl by (simp_all add: clits_def cl_def)
  note C = dmy_clause_calc[OF cr(1) e1 l, folded s2_def]
  show "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s cp))))"
    by (rule C(1))
  obtain c0 where c0: "alloc.rep s ?a c0" using arena_rep_alloc[OF ar] by blast
  have cap: "length (a_slots ?A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s ?a))" by (rule arena_rep_cap[OF ar])
  have lbj: "lblk s ?a ?j ∩ alloc.fp s ?a = {}" using ar j by (simp add: arena_rep_def)
  have Xs: "clause_fp s cp = ptr_span (clause_of (acell s ?a ?j)) ∪ lblk s ?a ?j"
    by (simp add: cdef clause_fp_def lblk_def)
  have cq: "ptr_span (clause_of (acell s ?a ?j)) ⊆ ptr_span (acell s ?a ?j)" by (rule alloc_clause_span)
  have aX: "ptr_span ?a ∩ clause_fp s cp = {}"
    using alloc.rep_disj[OF c0] arena_cell_span[of ?j s ?a] cap j cq lbj by (auto simp: Xs alloc.fp_def)
  have pin: "ptr_span p ∩ (arena_fp s ?a - ptr_span ?a) = {}" by (rule solver_arena_inner[OF rep])
  have pX: "ptr_span p ∩ clause_fp s cp = {}" using pin aX cr(2) by blast
  show "ms_clause_calc_abstraction' cp ∙ s2 ⦃λres t. res = Result 1 ∧ solver_rep t p (dmy_eff cs d l) ∧ sstep s p {} t ∧
        heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s⦄"
  proof (rule runs_to_weaken[OF C(2)])
    fix res t
    assume P: "res = Result 1 ∧ clause_rep t cp (dmy_cl (aclause ?A d) l) ∧ cl_frame s t cp ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s"
    have cf: "cl_frame s t cp" using P by simp
    have lf: "lframe (clause_fp s cp) s t" using cf by (simp add: cl_frame_def)
    have AR: "arena_rep t ?a (?A⦇a_slots := (a_slots ?A)[?j := (a_slots ?A ! ?j)⦇s_cl := dmy_cl (aclause ?A d) l⦈]⦈) ∧
              arena_fp t ?a = arena_fp s ?a"
      by (rule arena_rep_clause_change[OF ar j]) (use P in ‹simp_all add: cdef›)
    have up: "?A⦇a_slots := (a_slots ?A)[?j := (a_slots ?A ! ?j)⦇s_cl := dmy_cl (aclause ?A d) l⦈]⦈ = ar (dmy_eff cs d l)"
      by (simp add: dmy_eff_def aupd_def aclause_def)
    have ded: "sded p s t" by (rule sd_eq_sded[OF lframe_sd_eq[OF lf pX]])
    have R: "solver_rep t p (cs⦇ar := ar (dmy_eff cs d l)⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
      by (rule solver_rep_upd_arena[OF rep lf _ _ _ _ _ ded, where B="{}" and X="{}"])
         (use cr(2) AR up in ‹auto simp: sfresh_def›)
    have st: "sstep s p {} t"
      by (rule sstepI[OF lf, of p "{}"]) (use cr(2) solver_arena_fp_sfp[of s p] R in ‹auto simp: sfresh_def›)
    have e: "cs⦇ar := ar (dmy_eff cs d l)⦈ = dmy_eff cs d l" by (simp add: dmy_eff_def)
    show "res = Result 1 ∧ solver_rep t p (dmy_eff cs d l) ∧ sstep s p {} t ∧
        heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s ∧
        dedicated_heap_MsSimpSolver_C t = dedicated_heap_MsSimpSolver_C s"
      using P R st cf e by (simp add: cl_frame_def)
  qed
qed

lemma bwd_heaps:
  fixes s :: lifted_globals and q :: "MsSimpSolver_C ptr"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  shows "heap_MsArena_C t = heap_MsArena_C s" "heap_MsClause_C t = heap_MsClause_C s" "heap_w32 t = heap_w32 s"
    "heap_MsIntVec_C t = heap_MsIntVec_C s" "heap_MsSolver_C t = heap_MsSolver_C s"
    "heap_MsAllocation_C'ptr t = heap_MsAllocation_C'ptr s"
    "bwdsub_tmpunit_C (heap_MsSimpSolver_C t q) = bwdsub_tmpunit_C (heap_MsSimpSolver_C s q)"
    "sdisj q s ⟹ sdisj q t"
proof -
  have ae: "saddr_eq (bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "heap_MsArena_C t = heap_MsArena_C s" "heap_MsClause_C t = heap_MsClause_C s" "heap_w32 t = heap_w32 s"
    "heap_MsIntVec_C t = heap_MsIntVec_C s" "heap_MsSolver_C t = heap_MsSolver_C s"
    "heap_MsAllocation_C'ptr t = heap_MsAllocation_C'ptr s"
    "bwdsub_tmpunit_C (heap_MsSimpSolver_C t q) = bwdsub_tmpunit_C (heap_MsSimpSolver_C s q)"
    unfolding t_def k by (simp_all add: heap_MsSimpSolver_C_def heap_MsArena_C_def[abs_def] heap_MsClause_C_def[abs_def])
  show "sdisj q s ⟹ sdisj q t" unfolding t_def k by (simp add: sdisj_def)
qed

lemma heap_w32_update_cong: "f (heap_w32 s) = g (heap_w32 s) ⟹ heap_w32_update f s = heap_w32_update g s"
  by (cases s) simp

text ‹The dummy load after ‹++bwdsub_assigns› (C lines 438-440).›
definition bs_dtail :: "MsSimpSolver_C ptr ⇒ MsSolver_C ptr ⇒ MsClause_C ptr ⇒ int ⇒ (8 word + 'a, unit, lifted_globals) exn_monad" where
  "bs_dtail solver bs dummy bwd_i ≡ do {
     liftE (do { guard (λs. IS_VALID(MsClause_C) s dummy);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s dummy)))));
                 guard (λs. IS_VALID(MsSolver_C) s bs);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s bs)) +⇩p bwd_i))) });
     modify (λs. heap_w32_update (λa. a(outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s dummy))) :=
                     a (outp (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s bs)) +⇩p bwd_i)))) s);
     ret'_Bool'1 ← liftE (ms_clause_calc_abstraction' dummy);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return 1)
             (do { value ← gets (λs. bwdsub_tmpunit_C (heap_MsSimpSolver_C s solver));
                   ret'_Bool'2 ← ms_queue_insert' (sque solver) value;
                   return (if ret'_Bool'2 = 0 then (1::int) else 0) }));
     unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) })
   }"

lemma bs_dummy_fold: "bs_dummy solver bs = do {
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     reference ← gets (λs. bwdsub_tmpunit_C (heap_MsSimpSolver_C s solver));
     dummy ← gets_the (ms_arena_get' (sar bs) reference);
     ret ← liftE (do { guard (λs. dummy ≠ NULL ⟶ IS_VALID(MsClause_C) s dummy);
                       gets (λs. if dummy = NULL ∨ lsize s dummy ≠ 1 then (1::int) else 0) });
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                  (gets (λs. if sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) = INT_MAX then 1 else 0)));
     unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
     liftE (do { guard (λs. 0 ≤ 2147483649 + sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)));
                 guard (λs. sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) < INT_MAX) });
     assigned ← gets (λs. sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)));
     modify (λs. heap_MsSimpSolver_C_map solver (λ_. bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s solver)) s);
     bs_dtail solver bs dummy assigned
   }"
  unfolding bs_dummy_def bs_dtail_def by (simp only: bind_assoc)

lemma base_trail_ptr: "PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C'']) = ivp (bp q) ITrail"
  by (simp add: field_lvalue_def)

lemma simp_tmpunit_read: "sr.simp_rep t q S ⟹ bwdsub_tmpunit_C (heap_MsSimpSolver_C t q) = s_tmpunit S"
  using sr.simp_rep_tmpunit[of t q S] by (simp add: heap_MsSimpSolver_C_def)

lemma sdisj_cong: "heap_typing t = heap_typing s ⟹ ghost'state_'' t = ghost'state_'' s ⟹ sdisj q t = sdisj q s"
  by (simp add: sdisj_def)

lemma bs_dtail_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and aw: "arena_wf' (ar (sb ss))"
    and da: "s_tmpunit ss ∈ arefs (ar (sb ss))" and len: "length (clits (sb ss) (s_tmpunit ss)) = 1"
    and xt: "c_xtra (cl (sb ss) (s_tmpunit ss))" and nl: "¬ c_learnt (cl (sb ss) (s_tmpunit ss))"
    and bl: "B < length (trail (sb ss))" and l: "0 ≤ trail (sb ss) ! B"
  defines "cp ≡ cpt s (sar (bp q)) (ar (sb ss)) (s_tmpunit ss)"
  shows "bs_dtail q (bp q) cp (int B) ∙ s ⦃λres t. sdisj q t ∧
     ((res = Result () ∧ simp_step q s t ∧
        sr.simp_rep t q (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) (trail (sb ss) ! B), s_queue := s_queue ss @ [s_tmpunit ss]⦈)) ∨
      (res = Exn (Inl 0) ∧ dfr q s t ∧ fstepG q {} s t))⦄"
proof -
  let ?cs = "sb ss" let ?d = "s_tmpunit ss" let ?l = "trail (sb ss) ! B" let ?p = "bp q"
  note rep = sr.simp_rep_base[OF r]
  note TR = solver_rep_ivec_rep[OF rep, of ITrail]
  have ir: "int.rep s (ivp ?p ITrail) (map word_of_int (trail ?cs))" using TR by simp
  have lr: "?l < 2^31" using TR bl by (simp add: irange_def)
  have l2: "?l ≤ 2147483647" using lr by simp
  note DS = dmy_solver[OF rep aw da len xt nl l l2, folded cp_def]
  have ir': "int.rep s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C''])) (map word_of_int (trail ?cs))"
    using ir unfolding base_trail_ptr .
  have bc: "B < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C'']))))"
    using int.rep_cap[OF ir'] bl by simp
  have tv: "IS_VALID(32 word) s (outp (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s ?p)) +⇩p int B))"
    using int.rep_cell_valid[OF ir' bc] by simp
  have tw: "heap_w32 s (outp (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C'']))) +⇩p int B)) =
             word_of_int ?l"
    using int.rep_cell_val[OF ir', of B] bl by simp
  have EQ: "heap_w32_update (λa. a(outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s cp))) :=
                     a (outp (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C'']))) +⇩p int B)))) s =
            heap_w32_update (λh. h(outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s cp))) := word_of_int ?l)) s"
    by (rule heap_w32_update_cong) (simp add: tw)
  let ?SS3 = "ss⦇sb := dmy_eff ?cs ?d ?l⦈"
  have CALC: "ms_clause_calc_abstraction' cp ∙ (heap_w32_update (λa. a(outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s cp))) :=
                     a (outp (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C'']))) +⇩p int B)))) s) ⦃Q⦄"
    if C: "⋀t. sdisj q t ⟹ simp_step q s t ⟹ sr.simp_rep t q ?SS3 ⟹ Q (Result 1) t" for Q
    unfolding EQ
    apply (rule runs_to_weaken[OF DS(2)])
    subgoal premises P for res t
  proof -
    have sdd: "ssded q s t" using P by (simp add: ssded_def)
    have R3: "sr.simp_rep t q ?SS3 ∧ simp_step q s t"
      by (rule simp_rep_sstep_g[OF r]) (use P sdd in simp_all)
    have "sdisj q t" using sd sdisj_cong[of t s q] P by simp
    then show ?thesis using C R3 P by simp
  qed
  done
  have INS: "ms_queue_insert' (sque q) ?d ∙ t ⦃Q⦄"
    if R: "sr.simp_rep t q ?SS3" and dt: "sdisj q t" and st: "simp_step q s t"
      and C1: "⋀t'. sdisj q t' ⟹ simp_step q s t' ⟹ sr.simp_rep t' q (?SS3⦇s_queue := s_queue ss @ [?d]⦈) ⟹ Q (Result 1) t'"
      and C0: "⋀t'. sdisj q t' ⟹ sr.simp_rep t' q ?SS3 ⟹ simp_step q s t' ⟹ Q (Result 0) t'" for t Q
    apply (rule runs_to_weaken[OF simp_queue_insert[OF R sskeep_refl[OF dt]]])
    subgoal premises P for res t'
  proof -
    have d': "sdisj q t'" using P sskeep_sdisj by blast
    have st': "simp_step q s t'" using simp_step_trans[OF st] P by blast
    show ?thesis using P C1[OF d' st'] C0[OF d' _ st'] by auto
  qed
  done
  have TU: "heap_w32 t (stu q) = ?d" if "sr.simp_rep t q ?SS3" for t
    using sr.simp_rep_tmpunit[OF that] by simp
  have vcp: "IS_VALID(MsClause_C) s cp" using DS(1) clause_ptr_w2[OF rep aw da] by (simp add: cp_def)
  show ?thesis
    unfolding bs_dtail_def
    apply runs_to_vcg
    using vcp DS(1) solver_rep_valid[OF rep] tv apply simp_all
    apply (rule CALC)
    subgoal premises P for t
      apply simp
      apply runs_to_vcg
      apply (simp only: TU[OF P(7)])
      apply (rule INS[OF P(7) P(5) P(6)])
       apply runs_to_vcg
       apply simp
      apply simp
      apply runs_to_vcg
      apply (rule solver_fail'_skf, assumption, erule sskeep_refl)
      apply (auto dest: sskeep_sdisj intro: dfr_step_failed fstepG_step_failed)
      done
    done
qed

lemma sst_upd_swap: "S⦇s_bwd_assigns := b, sb := X, s_queue := Y⦈ = S⦇sb := X, s_bwd_assigns := b, s_queue := Y⦈"
  by (cases S) simp

lemma bs_dummy_spec:
  assumes r: "sr.simp_rep u q ss" and sd: "sdisj q u" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
    and bw: "s_bwd_assigns ss = int B" and bl: "B < length (trail (sb ss))"
  shows "bs_dummy q (bp q) ∙ u ⦃λres t. sdisj q t ∧
     ((res = Result () ∧ simp_step q u t ∧
        sr.simp_rep t q (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) (trail (sb ss) ! B), s_bwd_assigns := int B + 1,
                            s_queue := s_queue ss @ [s_tmpunit ss]⦈)) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q {} u t))⦄"
proof -
  let ?cs = "sb ss" let ?d = "s_tmpunit ss" let ?p = "bp q" let ?A = "ar (sb ss)"
  note W = simp_wfBD[OF w]
  have X: "X = {?d}" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(4))
  have xf: "a_xfield ?A" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(5))
  have S5: "SW5 R X Z ?cs" by (rule swfBD(6)[OF W(1)])
  have dX: "?d ∈ X" using X by simp
  note DB = dmy_basics(1-4)[OF S5 dX]
  have nl: "¬ c_learnt (cl ?cs ?d)" using S5 dX unfolding SW5_def by blast
  have xt: "c_xtra (cl ?cs ?d)"
    using DB(1) aidx_props_w2(1)[OF DB(1,2)] xf unfolding arena_wf'_def cl_def aclause_def by auto
  note rep = sr.simp_rep_base[OF r]
  note ar = solver_rep_arena[OF rep]
  define cp where "cp = cpt u (sar ?p) ?A ?d"
  note CP = pg_lits_read_w2[OF rep DB(1) DB(2), folded cp_def]
  have ls: "lsize u cp = 1" using CP(3,4) DB(4) by (simp add: word_unat_eq_iff)
  have tu: "bwdsub_tmpunit_C (heap_MsSimpSolver_C u q) = ?d" by (rule simp_tmpunit_read[OF r])
  have get: "ms_arena_get' (sar ?p) ?d u = Some cp" using ms_arena_get'_spec_w2[OF ar DB(1)] DB(2) by (simp add: cp_def)
  have bv: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C u q)) = int B"
    using sr.simp_rep_scalars_heap[OF r] bw by (simp add: simp_scalars_def)
  have tu2: "heap_w32 u (stu q) = ?d" by (rule sr.simp_rep_tmpunit[OF r])
  have get': "ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) ?d u = Some cp"
    using get by (simp only: base_arena_ptr)
  have W1: "W1 ?cs" by (rule swfBD(2)[OF W(1)])
  have tl: "length (trail ?cs) ≤ nv ?cs" by (rule wf_trail_le_nv[OF W1])
  have Bm: "int B < 2147483647" using bl tl W(7) by simp
  have lt: "s_bwd_assigns ss < 2147483647" using Bm bw by simp
  note B1 = bwd_state[OF r lt]
  note BH = bwd_heaps[of q u]
  let ?t1 = "heap_MsSimpSolver_C_map q (λ_. bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C u q)) u"
  have R1: "sr.simp_rep ?t1 q (ss⦇s_bwd_assigns := int B + 1⦈)" using B1(1) bw by simp
  have sd1: "sdisj q ?t1" by (rule BH(8)[OF sd])
  have cp1: "cpt ?t1 (sar ?p) ?A ?d = cp" by (simp add: cp_def cpt_def BH(1))
  have st1: "simp_step q u ?t1"
    by (rule simp_stepI[of "{ptr_val q}"]) (use B1(1) ptr_span_self[of q] sr.span_ssfp[of q u] in auto)
  have l0: "0 ≤ trail ?cs ! B" using W1 bl by (auto simp: W1_def valid_lit_def)
  have sbe: "sb (ss⦇s_bwd_assigns := int B + 1⦈) = sb ss" "s_tmpunit (ss⦇s_bwd_assigns := int B + 1⦈) = s_tmpunit ss"
    "s_queue (ss⦇s_bwd_assigns := int B + 1⦈) = s_queue ss" by simp_all
  note DT = bs_dtail_spec[OF R1 sd1, unfolded sbe, OF DB(1,2,4) xt nl bl l0, unfolded cp1]
  have DTV: "bs_dtail q (bp q) cp (int B) ∙ ?t1 ⦃Q⦄"
    if C: "⋀res t. sdisj q t ⟹
       (res = Result () ∧ simp_step q u t ∧
        sr.simp_rep t q (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) (trail (sb ss) ! B), s_bwd_assigns := int B + 1,
                            s_queue := s_queue ss @ [s_tmpunit ss]⦈)) ∨ (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q {} u t) ⟹ Q res t" for Q
    by (rule runs_to_weaken[OF DT]) (use C simp_step_trans[OF st1] dfr_nstep[OF nstep_simp[OF st1, of "{}"]] fstepG_simp[OF st1] in ‹auto simp: sst_upd_swap›)
  show ?thesis
    unfolding bs_dummy_fold
    supply DTV[runs_to_vcg]
    apply runs_to_vcg
    using sr.simp_rep_valid[OF r] CP(1,2) ls tu2 get' bv Bm apply (simp_all add: INT_MAX_def)
    apply runs_to_vcg
    using sr.simp_rep_valid[OF r] CP(1,2) ls tu2 get' bv Bm apply (simp_all add: INT_MAX_def)
    apply (rule DTV)
    apply (simp only: conj_imp_eq_imp_imp)
    done
qed

section ‹The size-1 check (‹bs_unit›)›

lemma ms_solver_value'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_value'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma bs_unit_spec:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u"
    and lv: "IS_VALID(32 word) u (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C u cp))))"
  shows "bs_unit (bp q) cp ∙ u ⦃λres t. sskeep q inz t ∧
     ((res = Result () ∧ (∃A. lframe A u t ∧ A ⊆ stack_free (heap_typing u))) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q {} u t))⦄"
  unfolding bs_unit_def
  apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
  subgoal premises P for d ptr vs
  proof -
    note al = P(1)
    let ?s1 = "heap_MsLbool_C.stack_ptr_acquire (Suc 0) vs ptr d u"
    let ?rel = "heap_MsLbool_C.stack_ptr_release (Suc 0) ptr"
    note sfa = stack_alloc_facts[OF al]
    have fr1: "lframe (ptr_span ptr) u ?s1" and ty1: "heap_typing ?s1 = d"
      using lbool_stack_acquire[OF al, of vs, unfolded One_nat_def] by simp_all
    have dss: "ptr_span ptr ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
    have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
    have k1: "sskeep q inz ?s1" by (rule sk_acq_MsLbool_C[OF k al, unfolded One_nat_def])
    have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
    have nsb: "typ_uinfo_t TYPE(MsLbool_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have yo: "∀a∈ptr_span ptr. a ∉ sr.ssfp u q ∧ fst (d a) ∧ a ∉ stack_free d"
      using dss root_ptr_valid_typed[OF sfa(3)] root_valid_not_stack_free[OF sfa(3) nsb] by blast
    define OK where "OK t0 ⟷ lframe (ptr_span ptr) u t0 ∧ sr.simp_rep t0 q ss ∧ sr.ssfp t0 q = sr.ssfp u q ∧
      heap_typing t0 = d ∧ sskeep q inz t0" for t0
    have ok1: "OK ?s1" using fr1 R1 ty1 k1 by (simp add: OK_def)
    have okw: "OK (heap_MsLbool_C_update (λh. h(ptr := v)) t0)"
      if o: "OK t0" and kw: "sskeep q inz (heap_MsLbool_C_update (λh. h(ptr := v)) t0)" for t0 v
    proof -
      let ?w = "heap_MsLbool_C_update (λh. h(ptr := v)) t0"
      have lw: "lframe (ptr_span ptr) t0 ?w"
        unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ ptr] by auto
      have rt: "sr.simp_rep t0 q ss" "sr.ssfp t0 q = sr.ssfp u q" using o by (simp_all add: OK_def)
      have "sr.simp_rep ?w q ss ∧ sr.ssfp ?w q = sr.ssfp t0 q" by (rule sr.simp_rep_frame[OF rt(1) lw]) (use dss rt(2) in blast)
      moreover have "lframe (ptr_span ptr) u ?w" using lframe_trans[OF _ lw] o by (fastforce simp: OK_def)
      ultimately show ?thesis using o kw rt(2) by (simp add: OK_def)
    qed
    have REL: "sskeep q inz (?rel t0) ∧ lframe (ptr_span ptr) u (?rel t0)" if o: "OK t0" for t0
    proof -
      have l: "lframe (ptr_span ptr) t0 (?rel t0)"
        by (rule lbool_stack_release_local[OF al, unfolded One_nat_def]) (use o in ‹simp add: OK_def›)
      show ?thesis using sk_rel_MsLbool_C[OF al _ k, of t0, unfolded One_nat_def] o lframe_trans[OF _ l] by (fastforce simp: OK_def)
    qed
    have FAIL: "solver_fail' (bp q) ∙ t0 ⦃λres t. res = Result 0 ∧ sskeep q inz (?rel t) ∧ dfr q u (?rel t) ∧ fstepG q {} u (?rel t)⦄"
      if o: "OK t0" for t0
    proof (rule solver_fail'_skf)
      show "sr.simp_rep t0 q ss" "sskeep q inz t0" using o by (simp_all add: OK_def)
    next
      fix t assume kt: "sskeep q inz t" and sf: "sfailed q ss t0 t"
      have y0: "∀a∈ptr_span ptr. a ∉ sr.ssfp t0 q ∧ fst (heap_typing t0 a) ∧ a ∉ stack_free (heap_typing t0)"
        using yo o by (simp add: OK_def)
      have st: "simp_step q t0 t" using sf by (simp add: sfailed_def)
      note SC = simp_step_cells[OF st y0]
      have l: "lframe (ptr_span ptr) t (?rel t)"
        by (rule lbool_stack_release_local[OF al, unfolded One_nat_def]) (use SC(2) o in ‹simp add: OK_def›)
      have d2: "dfr q u (?rel t)"
        by (rule dfr_cell[of "ptr_span ptr", OF _ sfa(2) _ dfr_sfailed[OF sf] l y0]) (use o in ‹simp_all add: OK_def›)
      have f2: "fstepG q {} u (?rel t)"
        by (rule fstepG_cell[OF _ sfa(2) _ _ sfailed_cells(1)[OF sf y0] l]) (use o fstepG_sfailedX[OF sf y0] in ‹simp_all add: OK_def›)
      show "Result 0 = Result 0 ∧ sskeep q inz (?rel t) ∧ dfr q u (?rel t) ∧ fstepG q {} u (?rel t)"
        using sk_rel_MsLbool_C[OF al kt k, unfolded One_nat_def] d2 f2 by simp
    qed
    have v1': "¬ failed (sb ss) ⟹ 0 ≤ lit_of l ⟹ lit_var (lit_of l) < nv (sb ss) ⟹ IS_VALID(MsLbool_C) ?s1 ptr" for l
      using v1 by simp
    have VAL: "ms_solver_value' (bp q) l ptr ∙ ?s1 ⦃λres t. (res = Result 0 ∧ t = ?s1) ∨
                 (res = Result 1 ∧ OK t)⦄" for l
      by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_value'_sk[OF k1]
            ms_solver_value'_spec[OF sr.simp_rep_base[OF R1[THEN conjunct1]] v1']]])
         (use okw[OF ok1] in ‹auto split: if_splits›)
    have lfr: "∃A. lframe A u (?rel t0) ∧ A ⊆ stack_free (heap_typing u)" if "OK t0" for t0
      using REL[OF that] sfa(2) by blast
    have lv1: "IS_VALID(32 word) ?s1 (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C ?s1 cp))))"
    proof -
      have h: "heap_MsClause_C ?s1 cp = heap_MsClause_C u cp" by (simp add: heap_MsLbool_C.stack_ptr_acquire_def)
      have dj: "ptr_span (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C u cp)))) ∩ ptr_span ptr = {}"
        using ptr_valid_stack_free_disj[OF lv] sfa(2) by auto
      show ?thesis unfolding h using lframe_valid[OF fr1 dj] lv by simp
    qed
    show ?thesis
      supply VAL[runs_to_vcg] FAIL[runs_to_vcg]
      apply runs_to_vcg
      subgoal by (rule lv1)
      subgoal by (rule ok1)
      subgoal using REL by blast
      subgoal using lfr by blast
      done
  qed
  done

section ‹The occurrence-list loop inside its ‹try› (‹bs_jtry›)›

lemma bs_jtry_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr" and refp :: "32 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ci: "cinv ss c Kc" and cok: "cl_ok Kc"
    and cp: "cpt u (sar (bp q)) (ar (sb ss)) c = cp"
    and bl: "b < length (s_occ ss)" and lp: "oref u (socc q) b = lp"
    and rf: "MsCRefVec_C.data_C (heap_MsCRefVec_C u lp) = refs"
    and rpv: "root_ptr_valid (heap_typing u) refp" "ptr_span refp ∩ sr.ssfp u q = {}" "heap_w32 u refp = c"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
    and dm: "DM ⟹ set Kc = {lit_neg y} ∧ lit_var y = b ∧
               (∀w. slive ss w ∧ small L (sb ss) w ∧ y ∈ set (clits (sb ss) w) ⟶ w ∈ set (fst (s_occ ss ! b)))"
  shows "bs_jtry q out (bp q) cp refp lp refs (int b) cn del sub ∙ u
   ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃d' s' ss' R'. res = Result (cn, d', s') ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧
         R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ jrel ss ss' ∧ cinv ss' c Kc ∧
         root_ptr_valid (heap_typing t) refp ∧ ptr_span refp ∩ sr.ssfp t q = {} ∧
         root_ptr_valid (heap_typing t) out ∧ ptr_span out ∩ sr.ssfp t q = {} ∧
         0 ≤ d' ∧ d' ≤ INT_MAX ∧ 0 ≤ s' ∧ s' ≤ INT_MAX ∧
         (DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))) ∧
         del + sub ≤ d' + s' ∧ (d' + s' = del + sub ⟶ ss' = ss)) ∨
      (res = Exn (Inl 1) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t))⦄"
  unfolding bs_jtry_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF bs_jloop_spec[where DM=DM, OF r k ed w us Ld ln okc bt SH RH RF RS ci cok cp bl lp rf rpv ov cnt dm]])
   apply assumption
  subgoal for r t
    apply (elim conjE disjE exE)
    subgoal for d' j' s' ss' R'
      apply simp
      apply runs_to_vcg
      apply (rule exI[of _ ss'], simp, rule exI[of _ R'], simp)
      done
    subgoal by simp blast
    subgoal by simp
    done
  done

section ‹The iteration body after the size checks (‹bs_main›)›

lemma occ_keep_qh: "occ_keep (S⦇sb := (sb S)⦇qh := n⦈⦈) = occ_keep S"
  by (simp add: occ_keep_def cl_def fun_eq_iff)

lemma simp_wfB_clean:
  assumes w: "simp_wfB L B H F R X Z ss" and v: "v < length (s_occ ss)"
  shows "simp_wfB L B H F R X Z (clean_occ_eff ss v)"
proof -
  have f: "simp_wf_full H F R X Z (qh0 ss)" using w by (simp add: simp_wfB_def)
  have e: "qh0 (clean_occ_eff ss v) = clean_occ_eff (qh0 ss) v"
    by (simp add: qh0_def clean_occ_eff_def occ_keep_qh)
  have v': "v < length (s_occ (qh0 ss))" using v by (simp add: qh0_def)
  have "simp_wf_full H F R X Z (clean_occ_eff (qh0 ss) v)"
    using simp_wf_occ_clean_occ[OF simp_wf_fullD(1)[OF f] v'] simp_wf_fullD(2)[OF f]
    by (auto simp: simp_wf_full_def simp_lens_def clean_occ_eff_def)
  then show ?thesis using w unfolding simp_wfB_def e by (simp add: clean_occ_eff_def)
qed

lemma jrel_clean: "jrel ss (clean_occ_eff ss v)"
  by (simp add: jrel_def clean_occ_eff_def slits_def slive_def skeep_def)

lemma occ_complete:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and sl: "slive ss w"
    and y: "y ∈ set (clits (sb ss) w)"
  shows "w ∈ set (fst (s_occ ss ! lit_var y))" "lit_var y < length (s_occ ss)"
proof -
  have oi: "occ_inv ss" using simp_wfBD(5)[OF w] us by (simp add: simp_inv_def)
  then have o: "occ_ok (nv (sb ss)) (s_occ ss) (slive ss) (clits (sb ss)) (arefs (ar (sb ss))) (s_dirty_occ ss)"
    by (simp add: occ_inv_def)
  have lt: "lit_var y < nv (sb ss)" using o sl y by (simp add: occ_ok_def)
  have "lit_var y ∈ lit_var ` set (clits (sb ss) w)" using y by blast
  then show "w ∈ set (fst (s_occ ss ! lit_var y))" using o sl lt unfolding occ_ok_def by blast
  show "lit_var y < length (s_occ ss)" using o lt by (simp add: occ_ok_def)
qed

lemma bs_clean_spec:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and w: "simp_wfB L B H F R X Z ss"
    and us: "s_use_simp ss" and bl: "b < length (s_occ ss)"
  shows "bs_clean q (int b) d ∙ u ⦃λres t. sskeep q inz t ∧
     ((res = Result 0 ∧ simp_step q u t ∧ sr.simp_rep t q (if d then clean_occ_eff ss b else ss) ∧
         heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C u (socc q)) ∨
      (res = Result 1 ∧ dfr q u t ∧ fstepG q {} u t))⦄"
proof -
  note W = simp_wfBD[OF w]
  note F = simp_wf_fullD[OF W(2)]
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have lo: "length (s_occ ss) = nv (sb ss)" using F(6,7,12) us by (simp add: qh0_def)
  have vb: "int b < 2^31" using bl lo W(7) by simp
  have pres: "svar_ok ss (int b) ⟹ nat (int b) < length (s_occ ss) ⟹
      ∀x∈set (fst (s_occ ss ! nat (int b))). x ∈ arefs (ar (sb ss))"
    using simp_wf_occ_refs[OF simp_wf_fullD(1)[OF W(2)], of b] us bl by (simp add: qh0_def)
  note CO = runs_to_partial_runs_to_fuse[OF ms_simp_clean_occ'_sk[OF k]
              ms_simp_clean_occ'_spec[OF r vb arena_wf'_cread_ok[OF aw] pres]]
  have COV: "ms_simp_clean_occ' q (int b) ∙ u ⦃Q⦄"
    if "⋀res t. sskeep q inz t ∧ (if svar_ok ss (int b) ∧ nat (int b) < length (s_occ ss)
           then res = Result 1 ∧ sr.simp_rep t q (clean_occ_eff ss (nat (int b))) ∧ simp_step q u t ∧
                heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C u (socc q)
           else res = Result 0 ∧ sfailed q ss u t) ⟹ Q res t" for Q
    by (rule runs_to_weaken[OF CO]; (assumption | erule that))
  show ?thesis
  proof (cases d)
    case True
    show ?thesis
      unfolding bs_clean_def using True
      supply COV[runs_to_vcg]
      apply runs_to_vcg
      apply (auto split: if_splits simp: dfr_sfailed fstepG_sfailed)
      done
  next
    case False
    then show ?thesis unfolding bs_clean_def using k r by runs_to_vcg simp_all
  qed
qed

lemma arena_failed_map[simp]:
  "heap_MsArena_C (heap_MsSolver_C_map (bp q) (λ_. failed_C_update f (heap_MsSolver_C s (bp q))) s)
     (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) = heap_MsArena_C s (PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']))"
  unfolding base_arena_ptr by (rule arena_solver_map(1))

lemma simp_var'_ar: "simp_var' q v ∙ s ?⦃λr t. heap_MsArena_C t (sar (bp q)) = heap_MsArena_C s (sar (bp q))⦄"
  unfolding simp_var'_def solver_fail'_def
  apply runs_to_vcg
  apply (all ‹simp?›)
  done

lemma ms_simp_clean_occ'_ar: "ms_simp_clean_occ' q v ∙ s ?⦃λr t. heap_MsArena_C t (sar (bp q)) = heap_MsArena_C s (sar (bp q))⦄"
  unfolding ms_simp_clean_occ'_def solver_fail'_def
  supply runs_to_partial_weaken[OF simp_var'_ar, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹simp?›)
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_MsArena_C u (sar (bp q)) = heap_MsArena_C s (sar (bp q))"])
  apply (all ‹(clarsimp)?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹simp?›)
  done
lemma bs_clean_ar: "bs_clean q b d ∙ u ?⦃λr t. heap_MsArena_C t (sar (bp q)) = heap_MsArena_C u (sar (bp q))⦄"
  unfolding bs_clean_def
  supply runs_to_partial_weaken[OF ms_simp_clean_occ'_ar, runs_to_vcg]
  by runs_to_vcg

lemma bs_best_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ bs_best q p cp occ ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding bs_best_def bs_bbody_def
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ t. sskeep q ini t"])
  apply (all ‹clarsimp?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹sk?›)
  done

lemma cinv_len:
  assumes ci: "cinv ss c Kc" and w: "simp_wfB L B H F R X Z ss"
  shows "clits (sb ss) c ≠ [] ∧ length (clits (sb ss) c) < 2^31"
proof (cases "slive ss c")
  case True
  note W = simp_wfBD[OF w]
  have xR: "c ∈ set (cls (sb ss))" "c ∉ R" using True slive_swfB[OF W(1)] by blast+
  show ?thesis using swfB_live(4)[OF W(1) xR] slive_len[OF w True] by auto
next
  case False
  then have "clits (sb ss) c ∈ set (units (trail (sb ss)))" using ci by (auto simp: cinv_def)
  then show ?thesis by (auto simp: units_def)
qed

lemma cinv_clean[simp]: "cinv (clean_occ_eff ss b) c Kc = cinv ss c Kc"
  by (simp add: clean_occ_eff_def cinv_def slive_def)

lemma clean_occ_eff_sel[simp]: "sb (clean_occ_eff ss b) = sb ss" "s_queue (clean_occ_eff ss b) = s_queue ss"
  "s_use_simp (clean_occ_eff ss b) = s_use_simp ss" "s_subsumption_lim (clean_occ_eff ss b) = s_subsumption_lim ss"
  "s_tmpunit (clean_occ_eff ss b) = s_tmpunit ss" "length (s_occ (clean_occ_eff ss b)) = length (s_occ ss)"
  "slive (clean_occ_eff ss b) = slive ss"
  by (simp_all add: clean_occ_eff_def slive_def fun_eq_iff)

lemma bs_main_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr" and refp :: "32 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ci: "cinv ss c Kc" and cok: "cl_ok Kc"
    and cp: "cpt u (sar (bp q)) (ar (sb ss)) c = cp"
    and rpv: "root_ptr_valid (heap_typing u) refp" "ptr_span refp ∩ sr.ssfp u q = {}" "heap_w32 u refp = c"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
    and dm: "DM ⟹ set Kc = {lit_neg y}"
  shows "bs_main q out (bp q) cp refp cn del sub ∙ u
   ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃d' s' ss' R'. res = Result (cn, d', s') ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧
         R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ jrel ss ss' ∧ cinv ss' c Kc ∧
         root_ptr_valid (heap_typing t) refp ∧ ptr_span refp ∩ sr.ssfp t q = {} ∧
         root_ptr_valid (heap_typing t) out ∧ ptr_span out ∩ sr.ssfp t q = {} ∧
         0 ≤ d' ∧ d' ≤ INT_MAX ∧ 0 ≤ s' ∧ s' ≤ INT_MAX ∧
         (DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))) ∧
         del + sub ≤ d' + s' ∧ (d' + s' = del + sub ⟶ s_queue ss' = s_queue ss)) ∨
      (res = Exn (Inl 1) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t))⦄"
proof -
  note W = simp_wfBD[OF w]
  note F = simp_wf_fullD[OF W(2)]
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  note rep = sr.simp_rep_base[OF r]
  have ca: "c ∈ arefs (ar (sb ss))" using ci by (simp add: cinv_def)
  have ccr: "clause_rep u cp (cl (sb ss) c)" using clause_ptr_w2(1)[OF rep aw ca] cp by simp
  have cl: "c_lits (cl (sb ss) c) = clits (sb ss) c" by (simp add: clits_def)
  note CL = cinv_len[OF ci w]
  have lo: "length (s_occ ss) = nv (sb ss)" using F(6,7,12) us by (simp add: qh0_def)
  note BL = bs_bloop_spec[OF r ccr cl conjunct1[OF CL] conjunct2[OF CL] lo W(7)]
  have BEST: "bs_best q (bp q) cp (odata u (socc q)) ∙ u ⦃Q⦄"
    if "⋀bb. (∃l∈set (clits (sb ss) c). 0 ≤ l ∧ fst bb = int (lit_var l) ∧ lit_var l < length (s_occ ss)) ⟹ Q (Result bb) u"
      "⋀t. sskeep q inz t ⟹ sfailed q ss u t ⟹ Q (Exn (Inl 0)) t" for Q
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF bs_best_sk[OF k] BL[folded bs_best_def]]])
    subgoal for r t by (cases r) (use that in ‹auto simp: Exn_def default_option_def›)
    done
  have CLEAN: "bs_clean q (int bv) d ∙ u ⦃Q⦄"
    if "bv < length (s_occ ss)" "⋀res t. sskeep q inz t ⟹ heap_MsArena_C t (sar (bp q)) = heap_MsArena_C u (sar (bp q)) ⟹
       (res = Result 0 ∧ simp_step q u t ∧ sr.simp_rep t q (if d then clean_occ_eff ss bv else ss) ∧
         heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C u (socc q)) ∨ (res = Result 1 ∧ dfr q u t ∧ fstepG q {} u t) ⟹ Q res t"
    for bv d Q
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF bs_clean_ar bs_clean_spec[OF r k w us that(1)]]])
       (use that(2) in blast)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have yo: "∀a∈ptr_span out. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    using root_cell_ok[OF ov(1) nsb] ov(2) by blast
  have dfo: "dfr q u t ⟹ ∀a∈ptr_span out. heap_typing t a = heap_typing u a" for t
    using yo by (auto simp: dfr_def)
  have fmo: "fstepG q {} u t ⟹ fstepG q (ptr_span out) u t" for t by (rule fstepG_mono0[OF _ yo])
  have fso: "sfailed q S u t ⟹ fstepG q (ptr_span out) u t" for S t by (rule fstepG_sfailedX[OF _ yo])
  show ?thesis
    unfolding bs_main_fold
    supply BEST[runs_to_vcg] CLEAN[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal for l using occ_cell_valid[OF sr_simp_rep_occ[OF r], of "lit_var l"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] by auto
    subgoal premises P for l t
    proof -
      from P(7) obtain S1 where r1: "sr.simp_rep t q S1" and S1: "S1 = clean_occ_eff ss (lit_var l) ∨ S1 = ss"
        by (auto split: if_splits)
      have w1: "simp_wfB L B H F R X Z S1" using S1 simp_wfB_clean[OF w P(3)] w by blast
      have sb1: "sb S1 = sb ss" "s_queue S1 = s_queue ss" "s_use_simp S1 = s_use_simp ss"
        "s_subsumption_lim S1 = s_subsumption_lim ss" "length (s_occ S1) = length (s_occ ss)" "slive S1 = slive ss"
        "cinv S1 c Kc = cinv ss c Kc" using S1 by auto
      have j1: "jrel ss S1" using S1 jrel_clean by auto
      have od: "odata t (socc q) = odata u (socc q)" using P(8) by simp
      have VL: "IS_VALID(MsCRefVec_C) t (oref t (socc q) (lit_var l))"
        using oref_valid[OF sr_simp_rep_occ[OF r1], of "lit_var l"] occ_rep_cap[OF sr_simp_rep_occ[OF r1]] P(3) sb1(5) by auto
      show ?thesis using VL od by simp
    qed
    subgoal premises P for l t
    proof -
      from P(7) obtain S1 where r1: "sr.simp_rep t q S1" and S1: "S1 = clean_occ_eff ss (lit_var l) ∨ S1 = ss"
        by (auto split: if_splits)
      have w1: "simp_wfB L B H F R X Z S1" using S1 simp_wfB_clean[OF w P(3)] w by blast
      have sb1: "sb S1 = sb ss" "s_queue S1 = s_queue ss" "s_use_simp S1 = s_use_simp ss"
        "s_subsumption_lim S1 = s_subsumption_lim ss" "length (s_occ S1) = length (s_occ ss)" "slive S1 = slive ss"
        "cinv S1 c Kc = cinv ss c Kc" using S1 by auto
      have j1: "jrel ss S1" using S1 jrel_clean by auto
      have od: "odata t (socc q) = odata u (socc q)" using P(8) by simp
      have VL: "IS_VALID(MsCRefVec_C) t (oref t (socc q) (lit_var l))"
        using oref_valid[OF sr_simp_rep_occ[OF r1], of "lit_var l"] occ_rep_cap[OF sr_simp_rep_occ[OF r1]] P(3) sb1(5) by auto
      have k1: "sskeep q inz t" by (rule P(4))
      note NS = nstep_simp[OF P(6), of "ptr_span out"]
      have to1: "∀a∈ptr_span out. heap_typing t a = heap_typing u a" by (rule simp_step_cells(2)[OF P(6) yo])
      note CN = cells_nstep[OF NS to1 rpv(1,2) ov]
      have NT: "nstep q (ptr_span out) t t' ⟹ nstep q (ptr_span out) u t'" for t'
        by (rule nstep_trans[OF NS _ simp_step_cells(1)[OF P(6) yo]])
      have DT: "dfr q t t' ⟹ dfr q u t'" for t'
        by (rule dfr_nstep[OF nstep_simp[OF P(6), of "{}"]]) simp_all
      have FT: "fstepG q (ptr_span out) t t' ⟹ fstepG q (ptr_span out) u t'" for t'
        by (rule fstepG_preS[OF NS simp_step_cells(1)[OF P(6) yo] _ subset_refl])
      have us1: "s_use_simp S1" and Ld1: "L = s_subsumption_lim S1" and ln1: "lrn (sb S1) = []" and okc1: "ok (sb S1)"
        and bt1: "B ≤ length (trail (sb S1))" and ci1: "cinv S1 c Kc" and bl1: "lit_var l < length (s_occ S1)"
        using sb1 us Ld ln okc bt ci P(3) by simp_all
      have cp1: "cpt t (sar (bp q)) (ar (sb S1)) c = cp"
        using cpt_heap_eq[OF P(5)[unfolded base_arena_ptr]] cp sb1(1) by simp
      have lin: "l ∈ set Kc" using P(1) ci by (simp add: cinv_def flip: set_mset_mset)
      have dm1: "DM ⟹ set Kc = {lit_neg y} ∧ lit_var y = lit_var l ∧
               (∀w. slive S1 w ∧ small L (sb S1) w ∧ y ∈ set (clits (sb S1) w) ⟶ w ∈ set (fst (s_occ S1 ! lit_var l)))"
      proof -
        assume D: DM
        have e: "set Kc = {lit_neg y}" by (rule dm[OF D])
        have ly: "lit_var y = lit_var l" using lin e by auto
        show ?thesis using e ly occ_complete(1)[OF w1 us1] by (auto simp flip: ly)
      qed
      note JT = bs_jtry_spec[where DM=DM and y=y, OF r1 k1 ed w1 us1 Ld1 ln1 okc1 bt1 SH RH RF RS ci1 cok cp1 bl1 refl refl
                  CN(1,2) _ CN(4,5) cnt dm1]
      show ?thesis
        unfolding od[symmetric]
        apply (rule runs_to_weaken[OF JT])
        subgoal using CN(3) rpv(3) by simp
        subgoal by assumption
        subgoal for r t'
          apply (elim conjE)
          apply (intro conjI)
          subgoal by assumption
          subgoal using to1 by simp
          apply (elim disjE exE conjE)
          subgoal for d' s' ss' R'
            apply (rule disjI1)
            apply (rule exI[of _ d'], rule exI[of _ s'], rule exI[of _ ss'], rule exI[of _ R'])
            using NT jrel_trans[OF j1, of ss'] sb1(2) by blast
          subgoal for ss' R' apply (rule disjI2, rule disjI1) using NT jrel_ukeep[OF j1, of ss'] by blast
          subgoal apply (rule disjI2, rule disjI2) using DT FT by blast
          done
        done
    qed
    apply (all ‹(fastforce dest: dfo dfr_sfailed intro: fmo[simplified] fso[simplified])›)
    done
qed

section ‹One iteration of the outer loop (‹bs_iter›)›

lemma simp_wf_full_queue_sub:
  assumes w: "simp_wf_full H F R X Z S" and Q: "set Q ⊆ set (s_queue S)"
  shows "simp_wf_full H F R X Z (S⦇s_queue := Q⦈)"
proof -
  have sl: "slive (S⦇s_queue := Q⦈) = slive S" by (simp add: slive_def fun_eq_iff)
  have sv: "sv (S⦇s_queue := Q⦈) = sv S" "slive (S⦇s_queue := Q⦈) = slive S"
    using sl by (simp_all add: sv_def scur_def selim_def sfroz_def sdec_def)
  show ?thesis
    using w sv Q by (auto simp: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def simp_lens_def slen_ok_def
      occ_ext_def occ_inv_def queue_ok_def)
qed

lemma simp_wfB_queue_sub:
  assumes "simp_wfB L B H F R X Z S" "set Q ⊆ set (s_queue S)"
  shows "simp_wfB L B H F R X Z (S⦇s_queue := Q⦈)"
proof -
  have e: "S⦇s_queue := Q, sb := C⦈ = S⦇sb := C, s_queue := Q⦈" for C by (cases S) simp
  show ?thesis using assms simp_wf_full_queue_sub[of H F R X Z "qh0 S" Q] by (simp add: simp_wfB_def qh0_def e)
qed

lemma cinv_queue[simp]: "cinv (S⦇s_queue := Q⦈) c Kc = cinv S c Kc"
  by (simp add: cinv_def slive_def)

definition bs_ibody where
  "bs_ibody solver verbose out bs cnt deleted_literals subsumed reference⇩p ≡ do {
         ret'_Bool'1 ← liftE (ms_queue_peek' (sque solver) reference⇩p);
         ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                        (do { ret'_Bool'2 ← ms_queue_pop' (sque solver);
                              return (if ret'_Bool'2 = 0 then 1 else 0) }));
         unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
         reference ← gets (λs. heap_w32 s reference⇩p);
         clause ← gets_the (ms_arena_get' (sar bs) reference);
         when (clause = NULL) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
         guard (λs. IS_VALID(MsClause_C) s clause);
         condition (λs. mark_C (heap_MsClause_C s clause) ≠ 0)
           (return (cnt, deleted_literals, subsumed))
           (do {
              ret ← liftE (do { guard (λs. verbose ≠ 0 ⟶ IS_VALID(MsSolver_C) s bs);
                                gets (λs. if verbose ≠ 0 ∧ 2 ≤ sint (verbosity_C (heap_MsSolver_C s bs)) then 1 else 0) });
              cnt ← bs_verb solver bs cnt subsumed deleted_literals ret;
              condition (λs. lsize s clause = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) }) skip;
              condition (λs. lsize s clause = 1) (bs_unit bs clause) skip;
              bs_main solver out bs clause reference⇩p cnt deleted_literals subsumed
            })
       }"

lemma bs_iter_eq:
  "bs_iter solver verbose out bs cnt del sub =
     heap_w32.guard_with_fresh_stack_ptr 1 (λt. UNIV) (bs_ibody solver verbose out bs cnt del sub)"
  unfolding bs_iter_fold
  by (rule arg_cong[where f="heap_w32.guard_with_fresh_stack_ptr 1 (λt. UNIV)"]) (simp add: fun_eq_iff bs_ibody_def)

lemma ms_queue_peek'_typ: "ms_queue_peek' x y ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_queue_peek'_def ms_queue_get'_def by runs_to_vcg

lemma nstep_lframe: "lframe A s t ⟹ sr.ssfp t q = sr.ssfp s q ⟹ A ⊆ X ⟹ nstep q X s t"
  unfolding nstep_def by (rule exI[of _ "{}"]) (auto simp: sfresh_def elim: lframe_mono)

lemma nstep_stack: "lframe A s t ⟹ A ⊆ stack_free (heap_typing s) ⟹ sr.ssfp t q ⊆ sr.ssfp s q ∪ A ⟹ nstep q X s t"
  unfolding nstep_def by (rule exI[of _ A]) (auto simp: sfresh_def elim: lframe_mono)

lemma bs_ibody_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr" and refp :: "32 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ne: "s_queue ss ≠ []"
    and tu: "s_tmpunit ss ∈ set (s_queue ss) ⟹
             cinv ss (s_tmpunit ss) (clits (sb ss) (s_tmpunit ss)) ∧ cl_ok (clits (sb ss) (s_tmpunit ss))"
    and dm: "DM ⟹ hd (s_queue ss) = s_tmpunit ss ∧ set (clits (sb ss) (s_tmpunit ss)) = {lit_neg y}"
    and rpv: "root_ptr_valid (heap_typing u) refp" "ptr_span refp ∩ sr.ssfp u q = {}"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ cn" "cn ≤ INT_MAX" "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  defines "FP ≡ λres t. sskeep q inz t ∧ (∀a∈ptr_span refp ∪ ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃cn' d' s' ss' R'. res = Result (cn', d', s') ∧ nstep q (ptr_span refp ∪ ptr_span out) u t ∧
         sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧
         jrel (ss⦇s_queue := tl (s_queue ss)⦈) ss' ∧
         0 ≤ cn' ∧ cn' ≤ INT_MAX ∧ 0 ≤ d' ∧ d' ≤ INT_MAX ∧ 0 ≤ s' ∧ s' ≤ INT_MAX ∧
         (DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))) ∧
         del + sub ≤ d' + s' ∧ (d' + s' = del + sub ⟶ s_queue ss' = tl (s_queue ss))) ∨
      (res = Exn (Inl 1) ∧ nstep q (ptr_span refp ∪ ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧
                   ukeep (ss⦇s_queue := tl (s_queue ss)⦈) ss')) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q (ptr_span refp ∪ ptr_span out) u t))"
  shows "bs_ibody q vb out (bp q) cn del sub refp ∙ u ⦃FP⦄"
proof -
  let ?c = "hd (s_queue ss)" and ?S = "ss⦇s_queue := tl (s_queue ss)⦈"
  note W = simp_wfBD[OF w]
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have qo: "queue_ok ss" using W(5) us by (simp add: simp_inv_def)
  have ca: "?c ∈ arefs (ar (sb ss))" using qo ne by (simp add: queue_ok_def)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(32 word) ≠ typ_uinfo_t TYPE(stack_byte)"
    by simp_all
  have yr: "∀a∈ptr_span refp. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    using root_cell_ok[OF rpv(1) nsb(2)] rpv(2) by blast
  have yo: "∀a∈ptr_span out. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    using root_cell_ok[OF ov(1) nsb(1)] ov(2) by blast
  have w1: "simp_wfB L B H F R X Z ?S" by (rule simp_wfB_queue_sub[OF w]) (simp add: list.set_sel(2)[OF ne] subset_iff)
  have qfp: "queue_fp u (sque q) ⊆ sr.ssfp u q"
    using sr.scfp_sofp[OF r, of SQue] sr.sofp_ssfp[of u q] by simp
  have PEEK: "ms_queue_peek' (sque q) refp ∙ u ⦃Q⦄"
    if "⋀t. sskeep q inz t ⟹ heap_w32 t refp = ?c ⟹ sr.simp_rep t q ss ⟹ sr.ssfp t q = sr.ssfp u q ⟹
           lframe (ptr_span refp) u t ⟹ heap_typing t = heap_typing u ⟹ Q (Result 1) t" for Q
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_queue_peek'_sk[OF k]
                                   ms_queue_peek'_typ] ms_queue_peek'_spec[OF sr_simp_rep_queue[OF r]]]])
    show "s_queue ss ≠ [] ⟹ IS_VALID(32 word) u refp ∧ ptr_span refp ∩ queue_fp u (sque q) = {}"
      using core.root_ptr_valid_ptr_valid[OF rpv(1)] rpv(2) qfp by blast
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "(sskeep q inz t ∧ heap_typing t = heap_typing u) ∧
       (if s_queue ss ≠ [] then res = Result 1 ∧ heap_w32 t refp = hd (s_queue ss) ∧
       queue_rep t (sque q) (s_queue ss) ∧ queue_fp t (sque q) = queue_fp u (sque q) ∧ lframe (ptr_span refp) u t
       else res = Result 0 ∧ t = u)"
    have fr: "lframe (ptr_span refp) u t" using P ne by simp
    have R1: "sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr rpv(2)])
    show "Q res t" using that[of t] P ne R1 by simp
  qed
  note rep = sr.simp_rep_base[OF r]
  have POP: "ms_queue_pop' (sque q) ∙ t ⦃Q⦄"
    if T: "sr.simp_rep t q ss" "sskeep q inz t" "heap_typing t = heap_typing u" "heap_w32 t refp = ?c"
       "sr.ssfp t q = sr.ssfp u q"
     and C: "⋀t'. sskeep q inz t' ⟹ simp_step q t t' ⟹ sr.simp_rep t' q ?S ⟹ heap_w32 t' refp = ?c ⟹
           ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) ?c t' = Some (cpt t' (sar (bp q)) (ar (sb ss)) ?c) ⟹
           cpt t' (sar (bp q)) (ar (sb ss)) ?c ≠ NULL ⟹ IS_VALID(MsClause_C) t' (cpt t' (sar (bp q)) (ar (sb ss)) ?c) ⟹
           mark_C (heap_MsClause_C t' (cpt t' (sar (bp q)) (ar (sb ss)) ?c)) = c_mark (cl (sb ss) ?c) ⟹
           unat (lsize t' (cpt t' (sar (bp q)) (ar (sb ss)) ?c)) = length (clits (sb ss) ?c) ⟹
           Q (Result 1) t'" for t Q
  proof (rule runs_to_weaken[OF simp_queue_pop[OF T(1,2) ne]])
    fix res :: "(unit, 8 word) exception_or_result" and t'
    assume P: "res = Result 1 ∧ sskeep q inz t' ∧ simp_step q t t' ∧ sr.simp_rep t' q ?S"
    have st: "simp_step q t t'" and r': "sr.simp_rep t' q ?S" using P by simp_all
    have rvt: "root_ptr_valid (heap_typing t) refp" "ptr_span refp ∩ sr.ssfp t q = {}"
      "root_ptr_valid (heap_typing t) out" "ptr_span out ∩ sr.ssfp t q = {}" using rpv ov T(3,5) by simp_all
    have yot: "∀a∈ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
      using yo T(3,5) by simp
    note CN = cells_nstep[OF nstep_simp[OF st] simp_step_cells(2)[OF st yot] rvt]
    have rep': "solver_rep t' (bp q) (sb ss)" using sr.simp_rep_base[OF r'] by simp
    have get: "ms_arena_get' (sar (bp q)) ?c t' = Some (cpt t' (sar (bp q)) (ar (sb ss)) ?c)"
      using ms_arena_get'_spec_w2[OF solver_rep_arena[OF rep'] aw] ca by simp
    note CP = pg_lits_read_w2[OF rep' aw ca]
    have ccr: "clause_rep t' (cpt t' (sar (bp q)) (ar (sb ss)) ?c) (cl (sb ss) ?c)"
      using arena_rep_cpt_w2(1)[OF solver_rep_arena[OF rep'] aw ca] by (simp add: cl_def)
    have mk: "mark_C (heap_MsClause_C t' (cpt t' (sar (bp q)) (ar (sb ss)) ?c)) = c_mark (cl (sb ss) ?c)"
      using ccr by (simp add: clause_rep_def clause_fields_def)
    have ls: "unat (lsize t' (cpt t' (sar (bp q)) (ar (sb ss)) ?c)) = length (clits (sb ss) ?c)"
      using clause_cells_w(1)[OF ccr refl] by (simp add: clits_def)
    have get': "ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) ?c t' = Some (cpt t' (sar (bp q)) (ar (sb ss)) ?c)"
      using get by (simp only: base_arena_ptr)
    show "Q res t'" using C[OF _ st r' _ get' CP(2) CP(1) mk ls] P CN(3) T(4) by simp
  qed
  have yro: "∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    using yr yo by blast
  have STEP: "(∀a∈ptr_span refp ∪ ptr_span out. heap_typing t' a = heap_typing u a) ∧
      nstep q (ptr_span refp ∪ ptr_span out) u t' ∧
      (∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t' q ∧ fst (heap_typing t' a) ∧ a ∉ stack_free (heap_typing t'))"
    if fr: "lframe (ptr_span refp) u t" and ty: "heap_typing t = heap_typing u" and e: "sr.ssfp t q = sr.ssfp u q"
      and st: "simp_step q t t'" for t t'
  proof -
    have y1: "∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
      using yro ty e by simp
    show ?thesis
      using simp_step_cells[OF st y1] ty nstep_simp_trans[OF nstep_lframe[OF fr e] st y1] by simp
  qed
  have VERB: "bs_verb q (bp q) cn sub del rt ∙ t ⦃Q⦄"
    if "sr.simp_rep t q ?S" "sskeep q inz t" "⋀c'. 0 ≤ c' ⟹ c' ≤ INT_MAX ⟹ Q (Result c') t"
      "⋀t'. sskeep q inz t' ⟹ sfailed q ?S t t' ⟹ Q (Exn (Inl 0)) t'" for t rt Q
    by (rule runs_to_weaken[OF bs_verb_spec[OF that(1,2) cnt(1,2)]]) (use that(3,4) in blast)
  have FAIL: "solver_fail' (bp q) ∙ t ⦃Q⦄"
    if "sr.simp_rep t q ?S" "sskeep q inz t" "⋀t'. sskeep q inz t' ⟹ sfailed q ?S t t' ⟹ Q (Result 0) t'" for t Q
    by (rule solver_fail'_skf[OF that(1,2)]) (use that(3) in blast)
  have CI: "cinv ss ?c (clits (sb ss) ?c) ∧ cl_ok (clits (sb ss) ?c)" if m: "c_mark (cl (sb ss) ?c) = 0"
  proof (cases "?c = s_tmpunit ss")
    case True then show ?thesis using tu ne by (metis list.set_sel(1))
  next
    case False
    have "slive ss ?c" by (rule queue_mark0_slive[OF w us list.set_sel(1)[OF ne] False m ln])
    then show ?thesis using slive_cinv[OF w] by blast
  qed
  have FPD: "FP (Exn (Inl 0)) t" if "sskeep q inz t" "dfr q u t" "fstepG q (ptr_span refp ∪ ptr_span out) u t" for t
    using that yro unfolding FP_def by (auto simp: dfr_def)
  have FPK: "FP (Result (cn, del, sub)) t'"
    if "lframe (ptr_span refp) u t" "heap_typing t = heap_typing u" "sr.ssfp t q = sr.ssfp u q" "simp_step q t t'"
      "sr.simp_rep t' q ?S" "sskeep q inz t'" "c_mark (cl (sb ss) ?c) ≠ 0" for t t'
  proof -
    note S = STEP[OF that(1-4)]
    have nd: "¬ DM"
    proof
      assume D: DM
      then have h: "?c = s_tmpunit ss" using dm by blast
      then have "s_tmpunit ss ∈ set (s_queue ss)" using list.set_sel(1)[OF ne] by simp
      then have "c_mark (cl (sb ss) (s_tmpunit ss)) = 0" using tu by (simp add: cinv_def)
      then show False using that(7) h by simp
    qed
    show ?thesis unfolding FP_def using S that(5,6) w1 okc cnt nd
      by (intro conjI disjI1 exI[of _ cn] exI[of _ del] exI[of _ sub] exI[of _ ?S] exI[of _ R]) auto
  qed
  have MAIN: "bs_main q out (bp q) cp refp cn' del sub ∙ t ⦃FP⦄"
    if T: "sr.simp_rep t q ?S" "sskeep q inz t" "∀a∈ptr_span refp ∪ ptr_span out. heap_typing t a = heap_typing u a"
      "nstep q (ptr_span refp ∪ ptr_span out) u t"
      "∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
      "heap_w32 t refp = ?c" "c_mark (cl (sb ss) ?c) = 0" "0 ≤ cn'" "cn' ≤ INT_MAX"
      "cpt t (sar (bp q)) (ar (sb ss)) ?c = cp" for t cn' cp
  proof -
    note C = conjunct1[OF CI[OF T(7)]] conjunct2[OF CI[OF T(7)]]
    have rvt: "root_ptr_valid (heap_typing t) refp" "ptr_span refp ∩ sr.ssfp t q = {}"
      "root_ptr_valid (heap_typing t) out" "ptr_span out ∩ sr.ssfp t q = {}"
      using root_ptr_valid_cong[OF rpv(1), of "heap_typing t"] root_ptr_valid_cong[OF ov(1), of "heap_typing t"] T(3,5)
      by auto
    have dm1: "DM ⟹ set (clits (sb ?S) ?c) = {lit_neg y}" using dm by auto
    have SF: "s_use_simp ?S" "L = s_subsumption_lim ?S" "lrn (sb ?S) = []" "ok (sb ?S)" "B ≤ length (trail (sb ?S))"
      "cinv ?S ?c (clits (sb ?S) ?c)" "cl_ok (clits (sb ?S) ?c)"
      "cpt t (sar (bp q)) (ar (sb ?S)) ?c = cp"
      using us Ld ln okc bt C T(10) by simp_all
    note BM = bs_main_spec[where DM=DM and y=y and cn=cn', OF T(1,2) ed w1 SF(1-5) SH RH RF RS SF(6,7,8)
                rvt(1,2) T(6) rvt(3,4) cnt(3-6) dm1]
    have NX: "nstep q (ptr_span refp ∪ ptr_span out) u t' ∧ (∀a∈ptr_span refp ∪ ptr_span out. heap_typing t' a = heap_typing u a)"
      if n: "nstep q (ptr_span out) t t'" and ty: "∀a∈ptr_span out. heap_typing t' a = heap_typing t a" for t'
    proof -
      note CN = cells_nstep[OF n ty rvt]
      have "nstep q (ptr_span refp ∪ ptr_span out) t t'" using nstep_mono[OF n] by blast
      then show ?thesis using nstep_trans[OF T(4) _ T(5)] CN(6) T(3) by auto
    qed
    have DX: "dfr q t t' ⟹ dfr q u t'" for t' by (rule dfr_nstep[OF T(4)]) (use T(3) in simp_all)
    have FX: "fstepG q (ptr_span out) t t' ⟹ fstepG q (ptr_span refp ∪ ptr_span out) u t'" for t'
      by (rule fstepG_preS[OF T(4) T(5)]) auto
    show ?thesis
      apply (rule runs_to_weaken[OF BM])
       apply assumption
      apply (unfold FP_def)
      apply (elim conjE disjE exE)
      subgoal for res t' d' s' ss' R' using NX[of t'] by (intro conjI disjI1 exI[of _ cn'] exI[of _ d'] exI[of _ s'] exI[of _ ss'] exI[of _ R']) (simp_all add: T(8,9))
      subgoal for res t' ss' R' using NX[of t'] by (intro conjI disjI2 disjI1 exI[of _ ss'] exI[of _ R']) simp_all
      subgoal for res t' using DX[of t'] FX[of t'] yro by (auto simp: dfr_def)
      done
  qed
  have FPV: "FP (Exn (Inl 0)) t'"
    if "lframe (ptr_span refp) u t" "heap_typing t = heap_typing u" "sr.ssfp t q = sr.ssfp u q" "simp_step q t t1"
      "sskeep q inz t'" "sfailed q ?S t1 t'" for t t1 t'
  proof -
    note S = STEP[OF that(1-4)]
    have "dfr q u t'" by (rule dfr_nstep[OF conjunct1[OF conjunct2[OF S]] conjunct1[OF S] dfr_sfailed[OF that(6)]])
    moreover have "fstepG q (ptr_span refp ∪ ptr_span out) u t'"
      by (rule fstepG_preS[OF conjunct1[OF conjunct2[OF S]] conjunct2[OF conjunct2[OF S]]
                 fstepG_sfailedX[OF that(6) conjunct2[OF conjunct2[OF S]]] subset_refl])
    ultimately show ?thesis by (rule FPD[OF that(5)])
  qed
  have LS0: "c_mark (cl (sb ss) ?c) = 0 ⟹ length (clits (sb ss) ?c) ≠ 0"
    using CI cinv_len[OF _ w] by blast
  have sar_fp: "ptr_span (sar (bp q)) ⊆ sr.ssfp t q" for t
    using field_lvalue_ptr_span_root_contained[where 'b="MsArena_C" and p="bp q" and f="[''arena_C'']"]
      bp_span_sub[of q] sr.span_ssfp[of q t] by auto
  have MAIN2: "bs_main q out (bp q) cp refp cn' del sub ∙ t' ⦃FP⦄"
    if "lframe (ptr_span refp) u t" "heap_typing t = heap_typing u" "sr.ssfp t q = sr.ssfp u q" "simp_step q t t'"
      "sr.simp_rep t' q ?S" "sskeep q inz t'" "heap_w32 t' refp = ?c" "c_mark (cl (sb ss) ?c) = 0"
      "0 ≤ cn'" "cn' ≤ INT_MAX" "cpt t' (sar (bp q)) (ar (sb ss)) ?c = cp" for t t' cn' cp
    using STEP[OF that(1-4)] by (intro MAIN[OF that(5,6) _ _ _ that(7-11)]) blast+
  have UNIT: "bs_unit (bp q) cp ∙ t' ⦃Q⦄"
    if L: "lframe (ptr_span refp) u t" "heap_typing t = heap_typing u" "sr.ssfp t q = sr.ssfp u q" "simp_step q t t'"
      "sr.simp_rep t' q ?S" "sskeep q inz t'" "heap_w32 t' refp = ?c" "cpt t' (sar (bp q)) (ar (sb ss)) ?c = cp"
      "c_mark (cl (sb ss) ?c) = 0"
     and C1: "⋀t''. sr.simp_rep t'' q ?S ⟹ sskeep q inz t'' ⟹ heap_w32 t'' refp = ?c ⟹
       cpt t'' (sar (bp q)) (ar (sb ss)) ?c = cp ⟹
       ∀a∈ptr_span refp ∪ ptr_span out. heap_typing t'' a = heap_typing u a ⟹
       nstep q (ptr_span refp ∪ ptr_span out) u t'' ⟹
       ∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t'' q ∧ fst (heap_typing t'' a) ∧ a ∉ stack_free (heap_typing t'') ⟹
       Q (Result ()) t''"
     and C0: "⋀t''. sskeep q inz t'' ⟹ dfr q u t'' ⟹ fstepG q (ptr_span refp ∪ ptr_span out) u t'' ⟹ Q (Exn (Inl 0)) t''" for t t' cp Q
  proof -
    have S: "∀a∈ptr_span refp ∪ ptr_span out. heap_typing t' a = heap_typing u a"
      "nstep q (ptr_span refp ∪ ptr_span out) u t'"
      "∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t' q ∧ fst (heap_typing t' a) ∧ a ∉ stack_free (heap_typing t')"
      using STEP[OF L(1-4)] by blast+
    have rep': "solver_rep t' (bp q) (sb ss)" using sr.simp_rep_base[OF L(5)] by simp
    have ca': "?c ∈ arefs (ar (sb ?S))" using ca by simp
    have ccr: "clause_rep t' cp (cl (sb ss) ?c)"
      using arena_rep_cpt_w2(1)[OF solver_rep_arena[OF rep'] aw ca] L(8) by (simp add: cl_def)
    have lv: "IS_VALID(32 word) t' (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C t' cp))))"
      using clause_cells(2)[OF ccr, of 0] LS0[OF L(9)] by (simp add: clits_def)
    have dS: "stack_free (heap_typing t') ∩ sr.ssfp t' q = {}" using sr.simp_rep_stack_disj[OF L(5)] by blast
    show ?thesis
      apply (rule runs_to_weaken[OF bs_unit_spec[OF L(5,6) lv]])
      apply (elim conjE disjE exE)
      subgoal for res t'' A
      proof -
        assume a: "sskeep q inz t''" "res = Result ()" "lframe A t' t''" "A ⊆ stack_free (heap_typing t')"
        have dA: "A ∩ sr.ssfp t' q = {}" using a(4) dS by blast
        have R2: "sr.simp_rep t'' q ?S ∧ sr.ssfp t'' q = sr.ssfp t' q" by (rule sr.simp_rep_frame[OF L(5) a(3) dA])
        have rA: "(ptr_span refp ∪ ptr_span out) ∩ A = {}" using S(3) a(4) by blast
        have ty: "∀a∈ptr_span refp ∪ ptr_span out. heap_typing t'' a = heap_typing t' a"
          using lframe_typing_out[OF a(3)] rA by blast
        have hw: "heap_w32 t'' refp = ?c" using a(3) rA L(7) by (auto simp: lframe_def heaps_agree_def)
        have ce: "cpt t'' (sar (bp q)) (ar (sb ss)) ?c = cp"
          using cpt_heap_eq[OF heap_MsArena_C_lframe[OF a(3)]] sar_fp[of t'] dA L(8) by blast
        have N2: "nstep q (ptr_span refp ∪ ptr_span out) t' t''" by (rule nstep_stack[OF a(3,4)]) (use R2 in simp)
        have y2: "∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t'' q ∧ fst (heap_typing t'' a) ∧ a ∉ stack_free (heap_typing t'')"
          using S(3) ty R2 stack_free_pt by fastforce
        show ?thesis using C1[OF R2[THEN conjunct1] a(1) hw ce _ nstep_trans[OF S(2) N2 S(3)] y2] ty S(1) a(2) by simp
      qed
      subgoal for res t'' using C0 dfr_nstep[OF S(2) S(1)] fstepG_preS[OF S(2) S(3) _ empty_subsetI] by simp
      done
  qed
  show ?thesis
    unfolding bs_ibody_def
    supply PEEK[runs_to_vcg] POP[runs_to_vcg] VERB[runs_to_vcg]
    apply runs_to_vcg
    apply (match premises in H: "heap_w32 _ refp = _" and G: "ms_arena_get' _ _ _ = Some _" ⇒ ‹simp only: H G›)
    apply (rule exI, rule conjI, rule refl)
    apply runs_to_vcg
    apply (all ‹(simp; fail)?›)
    apply (all ‹(match conclusion in "FP (Result _) _" ⇒ ‹rule FPK; (assumption | simp)›)?›)
    apply (all ‹(match conclusion in "FP (Exn _) _" ⇒ ‹rule FPV; (assumption | simp)›)?›)
    apply (all ‹(match conclusion in "IS_VALID(MsSolver_C) _ _" ⇒
                  ‹match premises in R: "sr.simp_rep _ q _" ⇒ ‹rule solver_rep_valid[OF sr.simp_rep_base[OF R]]››)?›)
    apply (all ‹(match conclusion in "solver_fail' _ ∙ _ ⦃_⦄" ⇒ ‹use LS0 in simp›)?›)
    apply (all ‹(match conclusion in "bs_main _ _ _ _ _ _ _ _ ∙ _ ⦃_⦄" ⇒
                  ‹rule runs_to_weaken[OF MAIN2]; (assumption | (simp; fail) | (simp only: base_arena_ptr; fail))?›)?›)
    apply (all ‹(match conclusion in "bs_unit _ _ ∙ _ ⦃_⦄" ⇒
                  ‹rule UNIT; (assumption | (simp; fail) | (simp only: base_arena_ptr; fail))?›)?›)
    apply (all ‹(match conclusion in "(∀v. Result () = Result v ⟶ _) ∧ _" ⇒
                  ‹rule conjI, rule allI, rule impI, rule runs_to_weaken[OF MAIN]; (assumption | (simp; fail))?›)?›)
    apply (all ‹(match conclusion in "(∀v. Exn (Inl 0) = Result v ⟶ _) ∧ _" ⇒ ‹simp add: FPD›)?›)
    done
qed

lemma bs_iter_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ne: "s_queue ss ≠ []"
    and tu: "s_tmpunit ss ∈ set (s_queue ss) ⟹
             cinv ss (s_tmpunit ss) (clits (sb ss) (s_tmpunit ss)) ∧ cl_ok (clits (sb ss) (s_tmpunit ss))"
    and dm: "DM ⟹ hd (s_queue ss) = s_tmpunit ss ∧ set (clits (sb ss) (s_tmpunit ss)) = {lit_neg y}"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ cn" "cn ≤ INT_MAX" "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  defines "IP ≡ λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃cn' d' s' ss' R'. res = Result (cn', d', s') ∧ nstep q (ptr_span out) u t ∧
         sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧
         jrel (ss⦇s_queue := tl (s_queue ss)⦈) ss' ∧
         0 ≤ cn' ∧ cn' ≤ INT_MAX ∧ 0 ≤ d' ∧ d' ≤ INT_MAX ∧ 0 ≤ s' ∧ s' ≤ INT_MAX ∧
         (DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))) ∧
         del + sub ≤ d' + s' ∧ (d' + s' = del + sub ⟶ s_queue ss' = tl (s_queue ss))) ∨
      (res = Exn (Inl 1) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧
                   ukeep (ss⦇s_queue := tl (s_queue ss)⦈) ss')) ∨
      (res = Exn (Inl 0) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t))"
  shows "bs_iter q vb out (bp q) cn del sub ∙ u ⦃IP⦄"
  unfolding bs_iter_eq
  apply (rule w32.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d p vs
  proof -
    have al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing u)" using PA by simp
    let ?s1 = "heap_w32.stack_ptr_acquire 1 vs p d u"
    note sfa = stack_alloc_facts[OF al]
    note AQ = w32_stack_acquire[OF al, of vs]
    have fr1: "lframe (ptr_span p) u ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
    have dss: "ptr_span p ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
    have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
    have k1: "sskeep q inz ?s1" by (rule sk_acq_w32[OF k al])
    have rv1: "root_ptr_valid (heap_typing ?s1) p" using sfa(3) ty1 by simp
    have nsb: "typ_uinfo_t TYPE(32 word) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)"
      by simp_all
    have ou: "∀a∈ptr_span out. fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      by (rule root_cell_ok[OF ov(1) nsb(2)])
    have op: "ptr_span out ∩ ptr_span p = {}" using ou sfa(2) by blast
    have tyo1: "∀a∈ptr_span out. heap_typing ?s1 a = heap_typing u a" using lframe_typing_out[OF fr1] op by blast
    have ov1: "root_ptr_valid (heap_typing ?s1) out" "ptr_span out ∩ sr.ssfp ?s1 q = {}"
      using root_ptr_valid_cong[OF ov(1), of "heap_typing ?s1"] tyo1 ov(2) R1 by auto
    have pd: "ptr_span p ∩ sr.ssfp ?s1 q = {}" using dss R1 by simp
    have c1: "∀a∈ptr_span p. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1)"
      using root_cell_ok[OF rv1 nsb(1)] pd by blast
    note BI = bs_ibody_spec[where DM=DM and y=y, OF R1[THEN conjunct1] k1 ed w us Ld ln okc bt SH RH RF RS ne tu dm rv1 pd ov1 cnt,
                 of vb]
    show ?thesis
      apply (rule runs_to_weaken[OF BI])
       apply (all ‹(assumption)?›)
      subgoal premises P for res t
      proof -
        have kt: "sskeep q inz t" and ty: "∀a∈ptr_span p ∪ ptr_span out. heap_typing t a = heap_typing ?s1 a"
          using P by simp_all
        let ?r = "heap_w32.stack_ptr_release 1 p t"
        have tyS: "∀a∈ptr_span p. heap_typing t a = d a" using ty ty1 by simp
        have lr: "lframe (ptr_span p) t ?r" by (rule w32_stack_release_local[OF al tyS])
        have kr: "sskeep q inz ?r" by (rule sk_rel_w32[OF al kt k])
        have tyo: "∀a∈ptr_span out. heap_typing ?r a = heap_typing u a"
        proof
          fix a assume a: "a ∈ ptr_span out"
          then have "a ∉ ptr_span p" using op by blast
          then show "heap_typing ?r a = heap_typing u a" using lframe_typing_out[OF lr, of a] ty tyo1 a by simp
        qed
        have rvt: "root_ptr_valid (heap_typing t) p" by (rule root_ptr_valid_cong[OF rv1]) (use ty in simp)
        have w8r: "heap_w8 ?r out = heap_w8 t out" using lframe_w8[OF lr] op by (simp add: Int_commute)
        have G: "nstep q (ptr_span out) u ?r ∧ sr.simp_rep ?r q ss'"
          if st: "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" and rt: "sr.simp_rep t q ss'" for ss'
          using cell_wrapN[OF r sfa(2) fr1 rv1 nsb(1) st rt lr] by blast
        have D: "dfr q u ?r" if d: "dfr q ?s1 t"
          by (rule dfr_cell[OF fr1 sfa(2) R1[THEN conjunct2] d lr c1])
        have DF: "fstepG q (ptr_span out) u ?r" if d: "dfr q ?s1 t" and f: "fstepG q (ptr_span p ∪ ptr_span out) ?s1 t"
          by (rule fstepG_cell[OF fr1 sfa(2) R1[THEN conjunct2] _ _ lr]) (use f d in ‹simp_all add: Un_commute dfr_def›)
        from P[THEN conjunct2, THEN conjunct2] have IPr: "IP res ?r"
        proof (elim disjE exE conjE)
          fix cn' d' s' ss' R'
          assume a: "res = Result (cn', d', s')" "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" "sr.simp_rep t q ss'"
            "R ⊆ R'" "simp_wfB L B H F R' X Z ss'" "ok (sb ss')" "jrel (ss⦇s_queue := tl (s_queue ss)⦈) ss'"
            "0 ≤ cn'" "cn' ≤ INT_MAX" "0 ≤ d'" "d' ≤ INT_MAX" "0 ≤ s'" "s' ≤ INT_MAX"
            "DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))"
            "del + sub ≤ d' + s'" "d' + s' = del + sub ⟶ s_queue ss' = tl (s_queue ss)"
          note g = G[OF a(2,3)]
          show ?thesis
            by (unfold IP_def, intro conjI disjI1 exI[of _ cn'] exI[of _ d'] exI[of _ s'] exI[of _ ss'] exI[of _ R'];
                (rule a g[THEN conjunct1] g[THEN conjunct2] kr tyo)?)
        next
          fix ss' R'
          assume a: "res = Exn (Inl 1)" "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" "heap_w8 t out = 0" "¬ satisfiable F"
            "sr.simp_rep t q ss'" "simp_wf_full H F R' X Z (okF ss')" "ukeep (ss⦇s_queue := tl (s_queue ss)⦈) ss'"
          note g = G[OF a(2,5)]
          have w0: "heap_w8 ?r out = 0" using w8r a(3) by simp
          show ?thesis
            by (unfold IP_def, intro conjI disjI2 disjI1 exI[of _ ss'] exI[of _ R'];
                (rule a g[THEN conjunct1] g[THEN conjunct2] kr tyo w0)?)
        next
          assume a: "res = Exn (Inl 0)" "dfr q ?s1 t" "fstepG q (ptr_span p ∪ ptr_span out) ?s1 t"
          show ?thesis unfolding IP_def using a(1) D[OF a(2)] DF[OF a(2,3)] kr tyo by simp
        qed
        show ?thesis using IPr rvt by simp
      qed
      done
  qed
  done

end