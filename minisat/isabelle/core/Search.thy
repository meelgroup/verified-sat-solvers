(* C-level specifications of the search step helpers of core.c
   (search_conflict, search_stop, search_decide) and the search loop
   ms_solver_search over the AutoCorres2 abstraction, connected to the pure
   loop account of Search_Steps (invariant SL). Floating-point values come
   from the opaque float unit and are left unconstrained; the progress
   report is an external call whose spec only frames memory. *)
theory Search
  imports Analyze3 Maintain2 GC2
begin

section ‹‹ms_solver_progress_estimate››

text ‹Only the frame matters for the search: the estimate is a float
  computed by the opaque float unit.  The loop reads the trail limits and
  writes nothing; its failure exits (never taken under ‹solver_wf›) end in
  ‹Dead›.›
lemma search_power'_spec: "search_power' b e ∙ s ⦃λr t. t = s ∧ (∃v. r = Result v)⦄"
  unfolding search_power'_def
  supply ms_real_pow'_spec[THEN iffD2, OF allI, runs_to_vcg]
  by runs_to_vcg

lemma pe_spec:
  assumes rep: "solver_rep s p cs" and v: "IS_VALID(MsReal_C) s out"
  shows "ms_solver_progress_estimate' p out ∙ s ⦃λr t.
     (r = Result 1 ∧ (∃w. t = heap_MsReal_C_update (λh. h(out := w)) s)) ∨
     (r = Result 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p {} t)⦄"
proof -
  have dlu: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))) = length (tlim cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct1]] by simp
  note F = solver_fail'_solver[OF rep, of "{}"]
  show ?thesis
    unfolding ms_solver_progress_estimate'_def
    supply ms_real_add_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
      runs_to_weaken[OF search_power'_spec, runs_to_vcg]
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] .
    subgoal using F by (rule runs_to_weaken) blast
    apply (rule runs_to_whileLoop_exn[where
        I="λr t. (∀b i pr. r = Result (b, i, pr) ⟶ t = s ∧ unat i ≤ length (tlim cs) + 1) ∧
                 (∀e. r = Exn e ⟶ e = 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p {} t)" and
        R="measure (λ((b, i, pr), t). length (tlim cs) + 1 - unat i)"])
        apply simp
       apply simp
    subgoal for n f a sa
      apply (cases a)
      apply clarsimp
      apply runs_to_vcg
      using v by auto
    subgoal for n f a sa by auto
    subgoal premises P for n f a sa
    proof -
      obtain b i pr where a: "a = (b, i, pr)" by (cases a)
      have I: "sa = s" "i ≤ MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))"
        using P a by simp_all
      have sm: "length (tlim cs) ≤ 0x7FFFFFFF" using P(2) dlu by (simp add: word_less_nat_alt not_less)
      have iu: "unat i ≤ length (tlim cs)" using I(2) dlu by (simp add: word_le_nat_alt)
      have i1: "unat (i + 1) = unat i + 1" using iu sm by (simp add: unat_word_ariths)
      have rd: "i ≠ MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim)) ⟹
          IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p ITrailLim)) +⇩p uint i))"
      proof -
        assume "i ≠ MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))"
        then have "unat i < length (tlim cs)" using I(2) dlu word_le_nat_alt word_unat.Rep_inject
          by (metis le_neq_implies_less)
        then have "nat (uint i) < length (iget ITrailLim cs)" by (metis iget.simps(7) unat_eq_nat_uint)
        from solver_ivec_read[OF rep _ this] show ?thesis by simp
      qed
      show ?thesis
        unfolding a I(1) apply (simp only: prod.case)
        supply runs_to_weaken[OF F, runs_to_vcg]
        apply runs_to_vcg
        using rd i1 iu by auto
    qed
    done
qed

text ‹Writing the scalar ‹solver->progress_estimate› (an addressable field,
  stored in ‹heap_MsReal_C›).›
lemma solver_rep_spe_write:
  fixes w :: MsReal_C
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsReal_C_update (λh. h(spe p := w)) s"
  shows "solver_rep t p (cs⦇cfg := (cfg cs)⦇progress_estimate := MsReal_C.bits_C w⦈⦈) ∧ sfp t p = sfp s p ∧
         sstep s p {} t"
proof -
  let ?c = "cs⦇cfg := (cfg cs)⦇progress_estimate := MsReal_C.bits_C w⦈⦈"
  have fr: "lframe (ptr_span (spe p)) s t" unfolding t_def by (rule lframe_heap_MsReal_C_upd0) simp
  have dis: "ptr_span (spe p) ∩ cfp s p c = {}" for c
    using fspan_spe_disj[of p c] OWN_cblk_span[OF solver_rep_OWN[OF rep], of c] spe_sub[of p]
    by (auto simp: cfp_split)
  note cf = crep_frame[OF solver_rep_crep[OF rep] fr dis]
  have cb: "cblk t p c = cblk s p c" for c using cf by (simp add: cblk_def)
  have oth: "crep u p c ?c = crep u p c cs" for u c by (cases c) simp_all
  have sc: "scalars_rep s p cs" by (rule solver_rep_scalars[OF rep])
  have "solver_rep t p ?c"
    unfolding solver_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSolver_C) t p" using solver_rep_valid[OF rep] by (simp add: t_def)
    show "crep t p c ?c" for c using cf oth by simp
    show "OWN t p" using solver_rep_OWN[OF rep] by (simp add: OWN_def cb)
    show "scalars_rep t p ?c" using sc by (simp add: scalars_rep_def scalars_fields_def t_def)
    show "nv ?c = length (ass ?c)" using solver_rep_nv[OF rep] by simp
    show "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap ?c"
      using solver_rep_tcap[OF rep] by (simp add: t_def)
    show "hfields t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
      using solver_rep_hfields[OF rep] by (simp add: t_def hfields_def)
  qed
  moreover have sf: "sfp t p = sfp s p" by (simp add: sfp_def cb)
  moreover have "sstep s p {} t"
    by (rule sstepI[OF fr, where B="{}"]) (use spe_sub[of p] span_sfp[of p s] sf in ‹auto simp: sfresh_def›)
  ultimately show ?thesis by simp
qed

section ‹Address-taken ‹MsLit› locals (copies of the ‹MsLbool› lemmas)›

lemma lit_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsLit_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsLit_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsLit_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsLit_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_MsLit_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_MsLit_C.stack_ptr_acquire_def)
qed

lemma lit_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsLit_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsLit_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsLit_C_update (λh. h(p := ZERO(MsLit_C))) u"
  have f1: "lframe (ptr_span p) u ?u'"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  have rv: "root_ptr_valid (heap_typing u) p" using root_ptr_valid_cong[OF f(3)] ty by simp
  let ?f = "stack_releases 1 p (heap_typing u)"
  have fx: "⋀x. ?f x = (if x ∈ ptr_span p then heap_typing s x else heap_typing u x)"
    using f(4) by (simp add: stack_releases_def override_on_def)
  have tf: "typing_frame (ptr_span p) (heap_typing u) ?f"
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ ptr_span p" then show "?f x = heap_typing u x" using fx by simp
  next
    fix r a
    assume v: "valid_root_footprint (heap_typing u) a r ∨ valid_root_footprint ?f a r"
       and c: "∃x ∈ {a ..+ size_td r}. ?f x ≠ heap_typing u x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "?f x ≠ heap_typing u x" by blast
    have xp: "x ∈ ptr_span p" using x(2) fx by (auto split: if_splits)
    from v show "{a ..+ size_td r} ⊆ ptr_span p"
    proof
      assume v1: "valid_root_footprint (heap_typing u) a r"
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsLit_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsLit_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsLit_C)"
        using valid_root_footprint_disjnt_or_eq[OF v1 pr] by blast
      then show ?thesis by (simp add: size_of_tag)
    next
      assume v2: "valid_root_footprint ?f a r"
      have sb: "valid_root_footprint (heap_typing s) x (typ_uinfo_t TYPE(stack_byte))"
        using f(2) xp by (auto simp: stack_free_def root_ptr_valid_def)
      have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
      have "valid_root_footprint ?f x (typ_uinfo_t TYPE(stack_byte))"
        using valid_root_footprint_cong[OF sb, of ?f] fx xp sz1 by (simp add: intvl_def)
      moreover have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
        using x(1) sz1 by (auto simp: disjnt_def intvl_def)
      ultimately have "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)"
        using valid_root_footprint_disjnt_or_eq[OF v2] by blast
      then show ?thesis using xp sz1 by (simp add: intvl_def)
    qed
  qed
  have "lframe (ptr_span p) ?u' (?u'⦇heap_typing := ?f⦈)"
    by (rule lframe_typing_upd) (use tf in simp)
  then have L: "lframe (ptr_span p) u (?u'⦇heap_typing := ?f⦈)" using lframe_trans[OF f1] by fastforce
  have e1: "heap_typing_update (stack_releases 1 p) ?u' = ?u'⦇heap_typing := ?f⦈"
  proof -
    have "heap_typing_update g X = X⦇heap_typing := g (heap_typing X)⦈" for g X by (cases X) simp
    from this[of "stack_releases 1 p" ?u'] show ?thesis by simp
  qed
  have e2: "heap_MsLit_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsLit_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma lit_stack_wrapY:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLit_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLit_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsLit_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsLit_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsLit_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           sstep s p Y (heap_MsLit_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLit_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsLit_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using lit_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsLit_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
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
    let ?t3 = "heap_MsLit_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule lit_stack_release_local[OF al tyt])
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
    then show "sstep s p Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

text ‹‹ms_solver_pick_branch_lit'_spec› (Assign3) with the typing of the out
  cell kept (needed to release the caller's stack cell); same proof.›
lemma pick_typed_spec:
  assumes rep: "solver_rep s p cs"
    and ln: "length (hix cs) = nv cs" "nv cs ≤ length (act cs)" "length (dec cs) = nv cs" "length (pol cs) = nv cs"
    and nvb: "nv cs < 2^30"
    and ro: "root_ptr_valid (heap_typing s) out" and xo: "xloc s p (ptr_span out)"
  shows "ms_solver_pick_branch_lit' p out ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
          (∃v. r = Result v ∧ pk_post cs p out v t)⦄"
proof (cases "failed cs")
  case True
  show ?thesis unfolding pk_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] True by simp_all
next
  case False
  let ?R = "λr t. (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ (∃v. r = Result v ∧ pk_post cs p out v t)"
  have osf: "ptr_span out ∩ stack_free (heap_typing s) = {}" by (rule xloc_not_sf[OF xo])
  show ?thesis unfolding pk_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] False apply simp_all
    unfolding pk_cells_def
    apply (rule MsIntSlot_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises P0 for d nx vs
    proof -
      have al: "(nx, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing s)" using P0 by blast
      have don0: "ptr_span out ∩ ptr_span nx = {}" using disj_stack_free[OF osf stack_alloc_facts(2)[OF al]] .
      show ?thesis
      apply (rule runs_to_weaken[OF slot_stack_wrapY[OF rep al, where Y="ptr_span out" and R="?R"]])
        defer
        subgoal for r t
          apply (elim exE conjE)
          subgoal for v
            apply (intro conjI)
             apply (rule typing_keep, assumption, assumption) using don0 apply blast
            apply (intro exI[of _ v] conjI, assumption)
            apply (rule pk_post_frame[where A="ptr_span nx"], assumption+)
            by (rule don0)
          done
       apply simp
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp s p" and xl1: "xloc s1 p (ptr_span nx)"
          and fr1: "lframe (ptr_span nx) s s1" and sfs: "ptr_span nx ⊆ stack_free (heap_typing s)"
          and rv1: "root_ptr_valid (heap_typing s1) nx"
          using P by simp_all
        have don: "ptr_span out ∩ ptr_span nx = {}" by (rule don0)
        have xo1: "xloc s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing s1 x = heap_typing s x)"
          by (rule xloc_frame[OF xo fr1 don sf1])
        let ?s1 = "heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C (- 1)) s1"
        have frm1: "lframe (ptr_span nx) s1 ?s1" by (rule slot_map_lframe)
        have dn1: "ptr_span nx ∩ sfp s1 p = {}" using xl1 by (auto simp: xloc_def)
        have r1': "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s1 p" by (rule solver_rep_frame[OF r1 frm1 dn1])
        have ty1': "heap_typing ?s1 = heap_typing s1" by (simp add: heap_MsIntSlot_C_map_def)
        have nv1': "nxv ?s1 nx = -1" using nxv_map[of nx "-1" s1] by simp
        let ?R2 = "λr t. (∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x) ∧ ?R r t"
        show ?thesis
          apply runs_to_vcg
          unfolding pk_inner_def
          apply (rule MsReal_C.runs_to_with_fresh_stack_ptr(1))
          subgoal premises P1 for d' rq vs'
          proof -
            have al': "(rq, d') ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing ?s1)" using P1 by blast
            have sfs2: "ptr_span rq ⊆ stack_free (heap_typing s1)" using stack_alloc_facts(2)[OF al'] ty1' by simp
            have dnr: "ptr_span nx ∩ ptr_span rq = {}" by (rule disj_stack_free[OF xloc_not_sf[OF xl1] sfs2])
            have dor: "ptr_span out ∩ ptr_span rq = {}" by (rule disj_stack_free[OF xloc_not_sf[OF xo1[THEN conjunct1]] sfs2])
            have xs1: "xloc ?s1 p (ptr_span nx ∪ ptr_span out)"
              using xl1 xo1 ty1' r1' by (auto simp: xloc_def)
            show ?thesis
            apply (rule runs_to_weaken[OF real_stack_wrapY[OF r1'[THEN conjunct1] al', where Y="ptr_span nx ∪ ptr_span out" and R="?R2"]])
              defer
              subgoal for r t
                apply (elim exE conjE)
                subgoal for v
                  apply (intro conjI)
                   apply (rule typing_keep, assumption, assumption) using dnr apply (simp add: Int_commute)
                   apply (rule typing_keep, assumption, assumption) using dor apply blast
                  apply (intro exI[of _ v] conjI, assumption)
                  apply (rule pk_post_frame[where A="ptr_span rq"], assumption+)
                  by (rule dor)
                done
             subgoal for r t
               apply (elim conjE exE)
               apply (intro conjI)
                  apply (rule sstep_pre_modify[OF _ frm1 _ ty1' r1'[THEN conjunct2]], assumption, blast)
                 apply blast
                using pk_post_rep apply blast
               by blast+
            subgoal premises P2 for s2
            proof -
              have r2: "solver_rep s2 p cs" and sf2: "sfp s2 p = sfp ?s1 p" and rv2: "root_ptr_valid (heap_typing s2) rq"
                and xl2: "xloc s2 p (ptr_span rq)" and fr2: "lframe (ptr_span rq) ?s1 s2"
                using P2 by simp_all
              have xs2: "xloc s2 p (ptr_span nx ∪ ptr_span out) ∧ (∀x∈ptr_span nx ∪ ptr_span out. heap_typing s2 x = heap_typing ?s1 x)"
                by (rule xloc_frame[OF xs1 fr2 _ sf2]) (use dnr dor in blast)
              have tyn: "∀x∈ptr_span nx. heap_typing s2 x = heap_typing s1 x" using xs2 ty1' by simp
              have tyo: "∀x∈ptr_span out. heap_typing s2 x = heap_typing s x" using xs2 ty1' xo1 by simp
              have L: "pkc s2 p cs nx rq out"
              proof
                show "xloc s2 p (ptr_span rq ∪ ptr_span nx ∪ ptr_span out)" using xl2 xs2 by (auto simp: xloc_def)
                show "root_ptr_valid (heap_typing s2) nx" by (rule root_ptr_valid_cong[OF rv1]) (use tyn in simp)
                show "root_ptr_valid (heap_typing s2) rq" by (rule rv2)
                show "root_ptr_valid (heap_typing s2) out" by (rule root_ptr_valid_cong[OF ro]) (use tyo in simp)
                show "ptr_span rq ∩ ptr_span nx = {}" using dnr by blast
                show "ptr_span out ∩ (ptr_span rq ∪ ptr_span nx) = {}" using dor don by blast
              qed (use False ln nvb in simp_all)
              have n2: "nxv s2 nx = -1" using lframe_nxv[OF fr2] dnr nv1' by (simp add: Int_commute)
              have f2: "pkc.frm s2 p nx rq out s2" by (simp add: pkc.frm_def[OF L])
              show ?thesis
                apply (rule runs_to_weaken[OF pkc.body_spec_any[OF L f2 r2 n2]])
                apply (elim exE conjE)
                subgoal for r t v
                  using pkc.fin_post[OF L, of v t] tyn tyo
                  by (auto simp: pkc.fin_def[OF L] pkc.frm_def[OF L] Un_assoc)
                done
            qed
            done
          qed
          done
      qed
      done
    qed
    done
qed


text ‹Stack-cell wrappers for ‹guard_with_fresh_stack_ptr› (root validity at
  the end), copies of ‹w32_stack_wrapV› (Maintain2).›
lemma lbool_stack_wrapV:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLbool_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_MsLbool_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using lbool_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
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
    let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule lbool_stack_release_local[OF al tyt])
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

lemma lit_stack_wrapV:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLit_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLit_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
                heap_MsLit_C s1 ptr = vs ! 0 ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsLit_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsLit_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsLit_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_MsLit_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLit_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsLit_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using lit_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsLit_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  have hv: "heap_MsLit_C ?s1 ptr = vs ! 0" by (simp add: heap_MsLit_C.stack_ptr_acquire_def)
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs hv]])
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
    let ?t3 = "heap_MsLit_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule lit_stack_release_local[OF al tyt])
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

section ‹‹search_decide› (no conflict, within budget)›

text ‹Trail-limit invariant behind finding S3: every decision level ‹i›
  starts at trail position ‹≥ i - |A|› (only assumption levels can be
  empty), and the current level count is bounded the same way by the trail
  length (the last decision level is not empty).  With ‹nv < 2^30› and a
  bound on ‹|A|› it bounds ‹dl›.›
definition dlinv :: "lit list ⇒ cst ⇒ bool" where
  "dlinv A c ⟷ (∀i<dl c. i ≤ length A + nat (tlim c ! i)) ∧ dl c ≤ length A + length (trail c)"

lemma dlinv_nil: "tlim c = [] ⟹ dlinv A c"
  by (simp add: dlinv_def dl_def)

lemma dlinv_same: "dlinv A c ⟹ tlim c' = tlim c ⟹ length (trail c) ≤ length (trail c') ⟹ dlinv A c'"
  by (auto simp: dlinv_def dl_def)

lemma dlinv_take:
  assumes d: "dlinv A c" and b: "bj < dl c" and t: "tlim c' = take bj (tlim c)"
    and l: "nat (tlim c ! bj) ≤ length (trail c')"
  shows "dlinv A c'"
proof -
  have "bj ≤ length A + nat (tlim c ! bj)" using d b by (simp add: dlinv_def)
  then show ?thesis using d b t l by (auto simp: dlinv_def dl_def min_def)
qed

lemma dlinv_push:
  assumes d: "dlinv A c" and t: "tlim c' = tlim c @ [int (length (trail c))]"
    and l: "length (trail c) ≤ length (trail c')" and g: "dl c < length A ∨ length (trail c) < length (trail c')"
  shows "dlinv A c'"
  unfolding dlinv_def
proof (intro conjI allI impI)
  fix i assume i: "i < dl c'"
  have dc: "dl c' = Suc (dl c)" using t by (simp add: dl_def)
  show "i ≤ length A + nat (tlim c' ! i)"
  proof (cases "i < dl c")
    case True then show ?thesis using d t by (simp add: dlinv_def dl_def nth_append)
  next
    case False then have "i = dl c" using i dc by simp
    then show ?thesis using d t by (simp add: dlinv_def dl_def nth_append)
  qed
next
  show "dl c' ≤ length A + length (trail c')" using d t l g by (auto simp: dlinv_def dl_def)
qed

text ‹C-level facts of the search loop that the pure invariant ‹SL› does not
  carry: the configuration (‹rnd_pol›, verbosity), the learnt-size counter
  (overflow guards of ‹search_conflict›), the hooks (configuration condition
  ‹coll_hook = NULL› of the maintenance functions), the assumptions, and the
  trail-limit invariant ‹dlinv› (finding S3).›
definition skeep :: "cst ⇒ cst ⇒ bool" where
  "skeep cs c ⟷ rnd_pol (cfg c) = rnd_pol (cfg cs) ∧ verbosity (cfg c) = verbosity (cfg cs) ∧
                 learntsize_adjust_cnt (ctr c) = learntsize_adjust_cnt (ctr cs) ∧
                 hooks c = hooks cs ∧ asm c = asm cs ∧ (dlinv (asm cs) cs ⟶ dlinv (asm cs) c)"

lemma skeep_refl [simp]: "skeep cs cs" by (simp add: skeep_def)
lemma skeep_trans: "skeep a b ⟹ skeep b c ⟹ skeep a c" by (auto simp: skeep_def)

lemma skeep_push:
  assumes "tlim c' = tlim c @ [int (length (trail c))]" "length (trail c) ≤ length (trail c')"
    "dl c < length (asm c) ∨ length (trail c) < length (trail c')"
    "rnd_pol (cfg c') = rnd_pol (cfg c)" "verbosity (cfg c') = verbosity (cfg c)"
    "learntsize_adjust_cnt (ctr c') = learntsize_adjust_cnt (ctr c)" "hooks c' = hooks c" "asm c' = asm c"
  shows "skeep c c'"
  using dlinv_push[OF _ assms(1-3)] assms(4-8) by (simp add: skeep_def)

text ‹Normal outcomes of ‹search_decide›: ‹SEARCH_CONTINUE› (1) with the
  loop invariant, ‹SEARCH_FALSE› (2), ‹SEARCH_TRUE› (3).›
definition dec_res :: "formula ⇒ lit list ⇒ cst ⇒ int ⇒ cst ⇒ bool" where
  "dec_res F0 A cs v c ⟷
     (v = 1 ∧ SL F0 A c ∧ skeep cs c) ∨ (v = 2 ∧ srch_false F0 A c) ∨ (v = 3 ∧ srch_sat F0 A c)"

text ‹‹ms_solver_simplify› and ‹ms_solver_reduce_db› enter as hypotheses
  (their full C-level specs are in progress, Maintain2/Maintain3): a step
  relation ‹R› with Search_Steps' ‹maint_ok›, which also keeps ‹skeep› and
  the trail limits; simplify reports ‹ok› in its out cell.›
definition simp_hyp :: "formula ⇒ lit list ⇒ (cst ⇒ cst ⇒ bool) ⇒ MsSolver_C ptr ⇒ bool" where
  "simp_hyp F0 A R p ⟷ (∀u c out. solver_rep u p c ⟶ SL F0 A c ⟶ qh c = length (trail c) ⟶ tlim c = [] ⟶
       coll_hook (hooks c) = 0 ⟶
       sloc u p (ptr_span out) ⟶ IS_VALID(8 word) u out ⟶
       ms_solver_simplify' p out ∙ u ⦃λr t. sstep u p (ptr_span out) t ∧
          (∀x∈ptr_span out. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ R c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧
                                                (heap_w8 t out ≠ 0 ⟷ ok c'))))⦄)"

definition red_hyp :: "formula ⇒ lit list ⇒ (cst ⇒ cst ⇒ bool) ⇒ MsSolver_C ptr ⇒ bool" where
  "red_hyp F0 A R p ⟷ (∀u c. solver_rep u p c ⟶ SL F0 A c ⟶ qh c = length (trail c) ⟶ coll_hook (hooks c) = 0 ⟶
       ms_solver_reduce_db' p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ R c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧
                                                ok c')))⦄)"

definition dd_vbody where
  "dd_vbody p nx literal valp ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_value' p literal valp);
     when (ret'_Bool'1 = 0) (throw (Inl (sint SEARCH_FAIL)));
     a ← gets (λs. heap_MsLbool_C s valp);
     ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
     condition (λs. ret'_Bool'1 ≠ 0)
       (do { ret'_Bool'1 ← liftE (ms_solver_new_decision_level' p);
             when (ret'_Bool'1 = 0) (throw (Inl (sint SEARCH_FAIL))) })
       (do {
          a ← gets (λs. heap_MsLbool_C s valp);
          ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 1));
          condition (λs. ret'_Bool'1 ≠ 0)
            (do {
               ret'struct_MsLit_C'1 ← return (ms_lit_neg' literal);
               ret'_Bool'1 ← liftE (ms_solver_analyze_final' p ret'struct_MsLit_C'1 (PTR(MsIntVec_C) &(p→[''conflict_C''])));
               when (ret'_Bool'1 = 0) (throw (Inl (sint SEARCH_FAIL)));
               throw (Inl (sint SEARCH_FALSE))
             })
            (do {
               guard (λs. IS_VALID(MsLit_C) s nx);
               modify (heap_MsLit_C_update (λh. h(nx := literal)));
               throw (Inr ())
             })
        })
   }"

definition dd_lbody where
  "dd_lbody p nx ≡ do {
     liftE (do {
        guard (λs. IS_VALID(MsSolver_C) s p);
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (assumptions_C (heap_MsSolver_C s p)) +⇩p
                  uint (MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s p))))))
      });
     x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (assumptions_C (heap_MsSolver_C s p)) +⇩p
             uint (MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s p)))))));
     literal ← return (ms_lit_from_int' x);
     heap_MsLbool_C.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λv. dd_vbody p nx literal v);
     guard (λs. IS_VALID(MsSolver_C) s p)
   }"

definition dd_tail where
  "dd_tail p nx ≡ do {
     guard (λs. IS_VALID(MsLit_C) s nx);
     pa ← gets (λs. heap_MsLit_C s nx);
     ret'_Bool'1 ← return (ms_lit_equal' pa (MsLit_C 0xFFFFFFFE));
     unless (ret'_Bool'1 = 0)
      (do {
         guard (λs. IS_VALID(MsSolver_C) s p);
         modify (λs. heap_MsSolver_C_map p (λ_. decisions_C_update (λa. a + 1) (heap_MsSolver_C s p)) s);
         ret'_Bool'1 ← liftE (ms_solver_pick_branch_lit' p nx);
         when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
         q ← gets (λs. heap_MsLit_C s nx);
         ret'_Bool'1 ← return (ms_lit_equal' q (MsLit_C 0xFFFFFFFE));
         unless (ret'_Bool'1 = 0) (throw (sint SEARCH_TRUE))
       });
     ret'_Bool'1 ← liftE (ms_solver_new_decision_level' p);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     guard (λs. IS_VALID(MsLit_C) s nx);
     literal ← gets (λs. heap_MsLit_C s nx);
     ret'_Bool'1 ← liftE (ms_solver_unchecked_enqueue' p literal 0xFFFFFFFF);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     throw (sint SEARCH_CONTINUE)
   }"

definition dd_loop where
  "dd_loop p nx ≡ whileLoop (λret s. MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s p))
                                     < MsIntVec_C.size_C (assumptions_C (heap_MsSolver_C s p)))
                    (λret. dd_lbody p nx) ()"

definition dd_simp where
  "dd_simp p ≡ heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV) (λc. do {
     ret'_Bool'1 ← liftE (ms_solver_simplify' p c);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     guard (λs. IS_VALID(8 word) s c);
     condition (λs. heap_w8 s c = 0) (throw (sint SEARCH_FALSE)) skip
   })"

definition dd_lit where
  "dd_lit p ≡ heap_MsLit_C.guard_with_fresh_stack_ptr 1 (λt. {[MsLit_C 0xFFFFFFFE]})
     (λnext⇩p. do { guard (λs. IS_VALID(MsSolver_C) s p); ret ← try (dd_loop p next⇩p); dd_tail p next⇩p })"

definition dd_rest where
  "dd_rest p ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     x ← gets (λs. MsCRefVec_C.size_C (learnts_C (heap_MsSolver_C s p)));
     ret'struct_MsReal_C'1 ← liftE (ms_real_from_size' x);
     x ← gets (λs. MsIntVec_C.size_C (trail_C (heap_MsSolver_C s p)));
     ret'struct_MsReal_C'2 ← liftE (ms_real_from_size' x);
     ret'struct_MsReal_C'3 ← liftE (ms_real_sub' ret'struct_MsReal_C'1 ret'struct_MsReal_C'2);
     b ← gets (λs. max_learnts_C (heap_MsSolver_C s p));
     ret'_Bool'1 ← liftE (ms_real_ge' ret'struct_MsReal_C'3 b);
     unless (ret'_Bool'1 = 0)
      (do { ret'_Bool'1 ← liftE (ms_solver_reduce_db' p); when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL)) });
     dd_lit p
   }"

lemmas dd_fold = search_decide'_def[folded dd_vbody_def, folded dd_lbody_def dd_tail_def, folded dd_loop_def,
  folded dd_simp_def dd_lit_def, folded dd_rest_def]

text ‹Frame composition for steps that keep a caller cell region ‹X›.›
lemma lst_trans0:
  assumes "sstep s p X t" "∀x∈X. heap_typing t x = heap_typing s x" "xloc s p X" "sstep t p {} u"
  shows "sstep s p X u ∧ (∀x∈X. heap_typing u x = heap_typing s x)"
proof -
  have "xloc t p X" by (rule xloc_step[OF assms(1,3,2)])
  then have "sstep s p X u ∧ (∀x∈X. heap_typing u x = heap_typing t x)"
    by (intro sstep_trans_local[OF assms(1,4)]) (auto simp: xloc_def)
  then show ?thesis using assms(2) by simp
qed

lemma lst_transX:
  assumes "sstep s p X t" "∀x∈X. heap_typing t x = heap_typing s x" "xloc s p X"
    "sstep t p X u" "∀x∈X. heap_typing u x = heap_typing t x"
  shows "sstep s p X u ∧ (∀x∈X. heap_typing u x = heap_typing s x)"
proof -
  have "xloc t p X" by (rule xloc_step[OF assms(1,3,2)])
  then show ?thesis using sstep_trans_xloc[OF assms(1,4) subset_refl] assms(2,5) by simp
qed

text ‹‹++solver->decisions›.›
lemma decisions_write:
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. decisions_C_update (λa. a + 1) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇decisions := decisions (ctr cs) + 1⦈⦈) ∧ sfp t p = sfp s p ∧
         sstep s p {} t ∧ heap_typing t = heap_typing s ∧ lframe (ptr_span p) s t"
proof -
  let ?x = "decisions_C_update (λa. a + 1) (heap_MsSolver_C s p)"
  have ae: "addr_eq ?x (heap_MsSolver_C s p)" by (simp add: addr_eq_def)
  have sc: "scalars_fields ?x (heap_MsReal_C s (spe p)) (cs⦇ctr := (ctr cs)⦇decisions := decisions (ctr cs) + 1⦈⦈)"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have oth: "crep u p c (cs⦇ctr := (ctr cs)⦇decisions := decisions (ctr cs) + 1⦈⦈) = crep u p c cs" for u c
    by (cases c) simp_all
  note R = solver_rep_scalar_write[OF rep ae sc oth]
  have fr: "lframe (ptr_span p) s t"
    unfolding t_def heap_MsSolver_C_map_keep[OF ae]
    by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr, where B="{}"]) (use span_sfp[of p s] R solver_rep_nv[OF rep] in ‹auto simp: sfresh_def t_def›)
  show ?thesis using R st fr solver_rep_nv[OF rep] by (simp add: t_def)
qed

lemma srch_scal_ctr: "srch_scal cs (cs⦇ctr := Kc⦈) ⟷
    dec_vars Kc = dec_vars (ctr cs) ∧ clauses_literals Kc = clauses_literals (ctr cs) ∧
    learnts_literals Kc = learnts_literals (ctr cs)"
  unfolding srch_scal_def
  apply (rule iffI)
   apply simp
  apply (rule conjI)
   apply (rule exI[of _ Kc], rule exI[of _ "cfg cs"], rule exI[of _ "confl cs"], rule exI[of _ "model cs"])
  by simp_all

definition dec_out :: "formula ⇒ lit list ⇒ cst ⇒ MsSolver_C ptr ⇒ (int option, 'a) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "dec_out F0 A cs p r t ⟷ (∃c'. solver_rep t p c') ∧
     (r = Exn 0 ∨ (∃v c'. r = Exn v ∧ solver_rep t p c' ∧ dec_res F0 A cs v c'))"

definition dd_pick where
  "dd_pick p nx ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. decisions_C_update (λa. a + 1) (heap_MsSolver_C s p)) s);
     ret'_Bool'1 ← liftE (ms_solver_pick_branch_lit' p nx);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     q ← gets (λs. heap_MsLit_C s nx);
     ret'_Bool'1 ← return (ms_lit_equal' q (MsLit_C 0xFFFFFFFE));
     unless (ret'_Bool'1 = 0) (throw (sint SEARCH_TRUE))
   }"

definition dd_tail2 where
  "dd_tail2 p nx ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_new_decision_level' p);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     guard (λs. IS_VALID(MsLit_C) s nx);
     literal ← gets (λs. heap_MsLit_C s nx);
     ret'_Bool'1 ← liftE (ms_solver_unchecked_enqueue' p literal 0xFFFFFFFF);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     throw (sint SEARCH_CONTINUE)
   }"

lemmas dd_tail_fold = dd_tail_def[folded dd_tail2_def dd_pick_def]

lemma lit_keep: "sstep u p {} t ⟹ xloc u p (ptr_span nx) ⟹ heap_MsLit_C t nx = heap_MsLit_C u nx"
  using sstep_lframe_xloc[of u p "{}" t "ptr_span nx"] lframe_lit[of _ u t nx] by blast

text ‹New level and enqueue of the decision literal held in the cell.›
lemma dd_tail2_spec:
  assumes rep: "solver_rep u p c" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
    and tl: "length (trail c) < 2^31" and lr: "length (rsn c) = nv c" and ll: "length (lvl c) = nv c"
    and aw: "arena_wf (ar c)" and d: "dl c < 2^31 - 1"
    and uo: "uenq_ok (new_level c) (heap_MsLit_C u nx) cref_undef"
    and Q: "⋀t. solver_rep t p (enq (new_level c) (lit_of (heap_MsLit_C u nx)) cref_undef) ⟹ Q (Exn 1) t"
    and Q0: "⋀t. Dead t p ⟹ Q (Exn 0) t"
  shows "dd_tail2 p nx ∙ u ⦃λr t. sstep u p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧ Q r t⦄"
proof -
  have nl: "¬ failed c" using uo by (simp add: uenq_ok_def new_level_def)
  show ?thesis
    unfolding dd_tail2_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_solver_new_decision_level'_spec[OF rep tl]])
    subgoal for r t1
    proof (elim disjE conjE)
      assume r: "r = Result 1" and r1: "solver_rep t1 p (new_level c)" and st1: "sstep u p {} t1"
      have L1: "sstep u p (ptr_span nx) t1 ∧ (∀x∈ptr_span nx. heap_typing t1 x = heap_typing u x)"
        by (rule lst_trans0[OF sstep_refl _ xl st1]) simp
      have xl1: "xloc t1 p (ptr_span nx)" by (rule xloc_step[OF st1 xl]) (use L1 in simp)
      have lk1: "heap_MsLit_C t1 nx = heap_MsLit_C u nx" by (rule lit_keep[OF st1 xl])
      have vn1: "IS_VALID(MsLit_C) t1 nx"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rn]] L1 by simp
      have E: "ms_solver_unchecked_enqueue' p (heap_MsLit_C u nx) 0xFFFFFFFF ∙ t1 ⦃λres t. sstep t1 p {} t ∧
          (res = Result 1 ∧ solver_rep t p (enq (new_level c) (lit_of (heap_MsLit_C u nx)) cref_undef))⦄"
        apply (rule runs_to_weaken[OF ms_solver_unchecked_enqueue'_spec[OF r1]])
        using lr ll aw d uo by (simp_all add: new_level_def dl_def cref_undef_def)
      show ?thesis
        unfolding r apply simp
        apply runs_to_vcg
        subgoal by (rule vn1)
        apply (simp only: lk1)
        apply (rule runs_to_weaken[OF E])
        subgoal for r2 t2
          apply (elim conjE)
          apply simp
          apply runs_to_vcg
          using lst_trans0[OF L1[THEN conjunct1] L1[THEN conjunct2] xl] Q by (auto simp: SEARCH_CONTINUE_def)
        done
    next
      assume r: "r = Result 0" and dd: "Dead t1 p" and st1: "sstep u p {} t1"
      have L1: "sstep u p (ptr_span nx) t1 ∧ (∀x∈ptr_span nx. heap_typing t1 x = heap_typing u x)"
        by (rule lst_trans0[OF sstep_refl _ xl st1]) simp
      show ?thesis
        unfolding r apply simp
        apply runs_to_vcg
        using L1 dd Q0 by (auto simp: SEARCH_FAIL_def Dead_def)
    qed
    done
qed

lemma dd_pick_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and al: "length A ≤ dl c"
    and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
  defines "c1 ≡ c⦇ctr := (ctr c)⦇decisions := decisions (ctr c) + 1⦈⦈"
  shows "dd_pick p nx ∙ u ⦃λr t. sstep u p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧
     (r = Exn 0 ∨ (r = Exn 3 ∧ (∃c'. solver_rep t p c' ∧ srch_sat F0 A c')) ∨
      (r = Result () ∧ (∃H IX rd sd x sg. solver_rep t p (pick c1 H IX rd sd) ∧
          lit_of (heap_MsLit_C t nx) = mk_lit x sg ∧ x < nv c ∧ ass c ! x = 2 ∧ dec c ! x ≠ 0 ∧
          pick_heap c1 (Some x) H IX)))⦄"
proof -
  let ?t1 = "heap_MsSolver_C_map p (λ_. decisions_C_update (λa. a + 1) (heap_MsSolver_C u p)) u"
  note D = decisions_write[OF rep, folded c1_def]
  have sc: "srch_scal c c1" unfolding c1_def by (simp add: srch_scal_ctr)
  have sl1: "SL F0 A c1" by (rule srch_scal_SL[OF sc _ sl]) (simp add: c1_def)
  have q1: "qh c1 = length (trail c1)" and al1: "length A ≤ dl c1" using q al by (simp_all add: c1_def dl_def)
  have dj: "ptr_span nx ∩ ptr_span p = {}" using xl span_sfp[of p u] by (auto simp: xloc_def)
  have xl1: "xloc ?t1 p (ptr_span nx)" using xloc_frame[OF xl D[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] dj]
    D by simp
  have rn1: "root_ptr_valid (heap_typing ?t1) nx" using rn D by simp
  have L0: "sstep u p (ptr_span nx) ?t1 ∧ (∀x∈ptr_span nx. heap_typing ?t1 x = heap_typing u x)"
    by (rule lst_trans0[OF sstep_refl _ xl]) (use D in simp_all)
  have wf1: "solver_wf c1" by (rule SLD(1)[OF sl1])
  have ln: "length (hix c1) = nv c1" "nv c1 ≤ length (act c1)" "length (dec c1) = nv c1" "length (pol c1) = nv c1"
    using solver_wfD(1)[OF wf1] by (simp_all add: W0_def)
  have nvb: "nv c1 < 2^30" using wf_nv_small[OF wf1] by simp
  have nf1: "¬ failed c1" by (rule wf_not_failed[OF wf1])
  note P = pick_typed_spec[OF D[THEN conjunct1] ln nvb rn1 xl1]
  have f1: "(ass c1, dec c1, nv c1) = (ass c, dec c, nv c)" by (simp add: c1_def)
  show ?thesis
    unfolding dd_pick_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    apply (rule runs_to_weaken[OF P])
    subgoal for r t2
    proof -
      assume H: "if failed c1 then r = Result 0 ∧ t2 = ?t1
        else sstep ?t1 p (ptr_span nx) t2 ∧ (∀x∈ptr_span nx. heap_typing t2 x = heap_typing ?t1 x) ∧
             (∃v. r = Result v ∧ pk_post c1 p nx v t2)"
      then have st2: "sstep ?t1 p (ptr_span nx) t2" "∀x∈ptr_span nx. heap_typing t2 x = heap_typing ?t1 x"
        and pk: "∃v. r = Result v ∧ pk_post c1 p nx v t2" using nf1 by simp_all
      have L2: "sstep u p (ptr_span nx) t2 ∧ (∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x)"
        by (rule lst_transX[OF L0[THEN conjunct1] L0[THEN conjunct2] xl st2])
      obtain v where r: "r = Result v" and pk': "pk_post c1 p nx v t2" using pk by blast
      show ?thesis
        using pk'[unfolded pk_post_def]
      proof (elim disjE conjE exE)
        fix H IX rd sd
        assume v: "v = 1" and r2: "solver_rep t2 p (pick c1 H IX rd sd)" and n2: "heap_MsLit_C t2 nx = MsLit_C 0xFFFFFFFE"
          and h: "H = []" and ph: "pick_heap c1 None H IX"
        have ss: "srch_sat F0 A (pick c1 [] IX rd sd)" by (rule srch_pick_none[OF sl1 q1 al1 ph[unfolded h]])
        show ?thesis
          unfolding r v apply simp
          apply runs_to_vcg
          using L2 r2 ss n2 h by (auto simp: ms_lit_equal'_spec SEARCH_TRUE_def)
      next
        fix H IX rd sd x sg
        assume v: "v = 1" and r2: "solver_rep t2 p (pick c1 H IX rd sd)" and lx: "lit_of (heap_MsLit_C t2 nx) = mk_lit x sg"
          and x: "x < nv c1" "ass c1 ! x = 2" "dec c1 ! x ≠ 0" and ph: "pick_heap c1 (Some x) H IX"
        have ne: "lit_of (heap_MsLit_C t2 nx) ≠ lit_of (MsLit_C 0xFFFFFFFE)"
          using lx lit_ok_mk[of x sg] by (auto simp: lit_ok_def)
        show ?thesis
          unfolding r v apply simp
          apply runs_to_vcg
          using L2 r2 lx x ph f1 ne by (auto simp: ms_lit_equal'_spec)
      next
        assume v: "v = 0" and dd: "Dead t2 p"
        show ?thesis
          unfolding r v apply simp
          apply runs_to_vcg
          using L2 dd by (auto simp: SEARCH_FAIL_def Dead_def)
      qed
    qed
    done
qed

lemma dd_tail_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and dlb: "dl c < ms_int_max - 1" and sk: "skeep cs c"
    and vn: "IS_VALID(MsLit_C) u nx" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
    and nxt: "(heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE ∧ length A ≤ dl c) ∨
              (dl c < length A ∧ lit_of (heap_MsLit_C u nx) = A ! dl c ∧ enq_pre c (A ! dl c))"
  shows "dd_tail p nx ∙ u ⦃λr t. sstep u p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧
     dec_out F0 A cs p r t⦄"
proof -
  note S = SLD[OF sl] and W = solver_wfD[OF SLD(1)[OF sl]]
  have nf: "¬ failed c" by (rule wf_not_failed[OF S(1)])
  from nxt show ?thesis
  proof (elim disjE conjE)
    assume n2: "heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE" and al: "length A ≤ dl c"
    let ?c1 = "c⦇ctr := (ctr c)⦇decisions := decisions (ctr c) + 1⦈⦈"
    have sl1: "SL F0 A ?c1" by (rule srch_scal_SL[OF _ _ sl]) (simp_all add: srch_scal_ctr)
    have q1: "qh ?c1 = length (trail ?c1)" and al1: "length A ≤ dl ?c1" and d1: "dl ?c1 < ms_int_max - 1"
      using q al dlb by (simp_all add: dl_def)
    have W0: "W0 c" "W1 c" "W5 c" using W by simp_all
    show ?thesis
      unfolding dd_tail_fold
      apply runs_to_vcg
      subgoal by (rule vn)
      apply (rule runs_to_weaken[OF dd_pick_spec[OF rep sl q al rn xl]])
      subgoal premises P for r t2
      proof -
        have L2: "sstep u p (ptr_span nx) t2" "∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x"
          and rr: "∃c'. solver_rep t2 p c'" using P by simp_all
        from P(2)[THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim disjE conjE exE)
        assume r: "r = Exn 0"
        then show ?thesis using L2 rr by (simp add: dec_out_def)
      next
        fix c' assume r: "r = Exn 3" and rc: "solver_rep t2 p c'" and ss: "srch_sat F0 A c'"
        then show ?thesis using L2 by (auto simp: dec_out_def dec_res_def)
      next
        fix H IX rd sd x sg
        assume r: "r = Result ()" and r2: "solver_rep t2 p (pick ?c1 H IX rd sd)"
          and lx: "lit_of (heap_MsLit_C t2 nx) = mk_lit x sg" and x: "x < nv c" "ass c ! x = 2" "dec c ! x ≠ 0"
          and ph: "pick_heap ?c1 (Some x) H IX"
        let ?l = "mk_lit x sg" and ?c2 = "pick ?c1 H IX rd sd"
        have xl2: "xloc t2 p (ptr_span nx)" by (rule xloc_step[OF L2(1) xl L2(2)])
        have rn2: "root_ptr_valid (heap_typing t2) nx" by (rule root_ptr_valid_cong[OF rn]) (use L2 in simp)
        have vl: "valid_lit (nv c) ?l" using x(1) lit_ok_mk[of x sg] by (simp add: valid_lit_def lit_ok_def)
        have pre: "enq_pre c ?l" using vl x(2) by (simp add: enq_pre_def assigned_def)
        have pre1: "enq_pre ?c1 ?l" using pre by (simp add: enq_pre_def assigned_def)
        have uo: "uenq_ok (new_level ?c2) (heap_MsLit_C t2 nx) cref_undef"
          using wf_not_failed[OF S(1)] vl lx L_VAL(3)[OF W0(1,2) vl] x(2) enq_trail_room[OF W0(1,2) pre]
          by (simp add: uenq_ok_def new_level_def pick_def valid_lit_def assigned_def)
        have tl: "length (trail ?c2) < 2^31" using wf_trail_small[OF S(1)] by (simp add: pick_def)
        have lr: "length (rsn ?c2) = nv ?c2" "length (lvl ?c2) = nv ?c2" using W0(1) by (simp_all add: pick_def W0_def)
        have aw: "arena_wf (ar ?c2)" using W0(3) by (simp add: pick_def W5_def)
        have dd: "dl ?c2 < 2^31 - 1" using dlb by (simp add: pick_def dl_def ms_int_max_def)
        have ph': "pick_heap ?c1 (Some (lit_var ?l)) H IX" using ph by simp
        have SLf: "SL F0 A (enq (new_level ?c2) ?l cref_undef)" by (rule srch_pick_some[OF sl1 q1 d1 al1 ph' pre1])
        have skf: "skeep cs (enq (new_level ?c2) ?l cref_undef)"
          by (rule skeep_trans[OF sk skeep_push]) (simp_all add: enq_def new_level_def pick_def)
        show ?thesis
          unfolding r apply simp
          apply (rule runs_to_weaken[OF dd_tail2_spec[OF r2 rn2 xl2 tl lr aw dd uo,
                where Q="λr t. dec_out F0 A cs p r t"]])
          subgoal for t3 using SLf skf lx by (auto simp: dec_out_def dec_res_def)
          subgoal for t3 by (auto simp: dec_out_def Dead_def)
          subgoal for r3 t3 using lst_transX[OF L2 xl, of t3] by auto
          done
      qed
      qed
      subgoal using n2 by (simp add: ms_lit_equal'_spec)
      done
  next
    assume lt: "dl c < length A" and la: "lit_of (heap_MsLit_C u nx) = A ! dl c" and pre: "enq_pre c (A ! dl c)"
    have vl: "valid_lit (nv c) (A ! dl c)" using pre by (simp add: enq_pre_def)
    have ne: "lit_of (heap_MsLit_C u nx) ≠ lit_of (MsLit_C 0xFFFFFFFE)" using vl la by (simp add: valid_lit_def)
    have wfn: "solver_wf (new_level c)" by (rule new_level_wf[OF S(1) q dlb])
    have ro: "reason_ok (new_level c) (lit_of (heap_MsLit_C u nx)) cref_undef"
      by (simp add: reason_ok_def new_level_def dl_def)
    have uo: "uenq_ok (new_level c) (heap_MsLit_C u nx) cref_undef"
      by (rule wf_uenq_ok[OF wfn _ ro]) (use pre la in ‹simp add: new_level_enq_pre›)
    have tl: "length (trail c) < 2^31" by (rule wf_trail_small[OF S(1)])
    have lr: "length (rsn c) = nv c" "length (lvl c) = nv c" using W(1) by (simp_all add: W0_def)
    have aw: "arena_wf (ar c)" using W(6) by (simp add: W5_def)
    have dd: "dl c < 2^31 - 1" using dlb by (simp add: ms_int_max_def)
    have SLf: "SL F0 A (enq (new_level c) (A ! dl c) cref_undef)" by (rule srch_assume_decide[OF sl q dlb lt pre])
    have skf: "skeep cs (enq (new_level c) (A ! dl c) cref_undef)"
      by (rule skeep_trans[OF sk skeep_push]) (simp_all add: enq_def new_level_def)
    show ?thesis
      unfolding dd_tail_fold
      apply runs_to_vcg
      subgoal by (rule vn)
      subgoal using ne by (simp add: ms_lit_equal'_spec)
      apply (rule runs_to_weaken[OF dd_tail2_spec[OF rep rn xl tl lr aw dd uo, where Q="λr t. dec_out F0 A cs p r t"]])
      subgoal for t3 using SLf skf la by (auto simp: dec_out_def dec_res_def)
      subgoal for t3 by (auto simp: dec_out_def Dead_def)
      subgoal for r3 t3 by blast
      done
  qed
qed

lemma lframe_heap_MsLit_C_upd0:
  "(⋀q. q ≠ v ⟹ f (heap_MsLit_C s) q = heap_MsLit_C s q) ⟹ lframe (ptr_span v) s (heap_MsLit_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

text ‹A write to a caller cell inside the region ‹X› outside the solver.›
lemma cell_write_step:
  assumes rep: "solver_rep s p c" and fr: "lframe (ptr_span q) s t" and ty: "heap_typing t = heap_typing s"
    and xl: "xloc s p X" and qX: "ptr_span q ⊆ X"
  shows "solver_rep t p c ∧ sfp t p = sfp s p ∧ sstep s p X t ∧ (∀x∈X. heap_typing t x = heap_typing s x)"
proof -
  have dj: "ptr_span q ∩ sfp s p = {}" using xl qX by (auto simp: xloc_def)
  note R = solver_rep_frame[OF rep fr dj]
  have "sstep s p X t" by (rule sstepI[OF fr, where B="{}"]) (use qX R in ‹auto simp: sfresh_def›)
  then show ?thesis using R ty by simp
qed

definition vb_post :: "formula ⇒ lit list ⇒ cst ⇒ MsSolver_C ptr ⇒ MsLit_C ptr ⇒ lifted_globals ⇒
    ((int + unit) option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "vb_post F0 A c p nx u r t ⟷
     (r = Result () ∧ heap_MsLit_C t nx = heap_MsLit_C u nx ∧
        (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ dl c' = Suc (dl c) ∧ skeep c c')) ∨
     r = Exn (Inl 0) ∨
     (r = Exn (Inl 2) ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')) ∨
     (r = Exn (Inr ()) ∧ solver_rep t p c ∧ lit_of (heap_MsLit_C t nx) = A ! dl c ∧ enq_pre c (A ! dl c))"

lemma dd_vbody_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and lt: "dl c < length A" and alb: "length A < ms_int_max - 1" and la: "lit_of l = A ! dl c"
    and vv: "IS_VALID(MsLbool_C) u vp" and vn: "IS_VALID(MsLit_C) u nx"
    and xl: "xloc u p (ptr_span vp ∪ ptr_span nx)" and dj: "ptr_span vp ∩ ptr_span nx = {}"
  shows "dd_vbody p nx l vp ∙ u ⦃λr t. sstep u p (ptr_span vp ∪ ptr_span nx) t ∧
     (∀x∈ptr_span vp ∪ ptr_span nx. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
     vb_post F0 A c p nx u r t⦄"
proof -
  let ?X = "ptr_span vp ∪ ptr_span nx" and ?a = "A ! dl c"
  note S = SLD[OF sl] and W = solver_wfD[OF SLD(1)[OF sl]]
  have nf: "¬ failed c" by (rule wf_not_failed[OF S(1)])
  have asmA: "asm c = A" by (rule S(7))
  show ?thesis
  proof (cases "valid_lit (nv c) ?a")
    case False
    have V: "ms_solver_value' p l vp ∙ u ⦃λr t. r = Result 0 ∧ t = u⦄"
      by (rule runs_to_weaken[OF ms_solver_value'_spec[OF rep]]) (use False la vv in ‹auto simp: valid_lit_def›)
    show ?thesis
      unfolding dd_vbody_def
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF V])
      using rep by (auto simp: vb_post_def SEARCH_FAIL_def)
  next
    case vl: True
    let ?t1 = "heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (lit_of l)))) u"
    have V: "ms_solver_value' p l vp ∙ u ⦃λr t. r = Result 1 ∧ t = ?t1⦄"
      by (rule runs_to_weaken[OF ms_solver_value'_spec[OF rep]]) (use vl la vv nf in ‹auto simp: valid_lit_def›)
    have C1: "solver_rep ?t1 p c ∧ sfp ?t1 p = sfp u p ∧ sstep u p ?X ?t1 ∧ (∀x∈?X. heap_typing ?t1 x = heap_typing u x)"
      by (rule cell_write_step[OF rep lframe_heap_MsLbool_C_upd0 _ xl]) auto
    have xl1: "xloc ?t1 p ?X" by (rule xloc_step[OF C1[THEN conjunct2, THEN conjunct2, THEN conjunct1] xl]) (use C1 in simp)
    have n1: "heap_MsLit_C ?t1 nx = heap_MsLit_C u nx" by simp
    have vn1: "IS_VALID(MsLit_C) ?t1 nx" using vn by simp
    note LV = L_VAL[OF W(1,2) vl]
    have dlb: "dl c < ms_int_max - 1" using lt alb by simp
    show ?thesis
      unfolding dd_vbody_def
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF V])
      apply simp
      apply runs_to_vcg
      subgoal premises P
      proof -
        have tr: "?a ∈ set (trail c)" using P LV(1) la by (simp add: ms_lbool_equal'_spec true_lit_def)
        note NL = srch_assume_true[OF sl q dlb lt tr]
        have sk: "skeep c (new_level c)" by (rule skeep_push) (use lt asmA in ‹simp_all add: new_level_def›)
        have xn1: "xloc ?t1 p (ptr_span nx)" using xl1 by (auto simp: xloc_def)
        show ?thesis
          apply (rule runs_to_weaken[OF ms_solver_new_decision_level'_wf[OF C1[THEN conjunct1] S(1) q dlb S(4)]])
          subgoal for r t2
          proof (elim disjE conjE)
            assume r: "r = Result 1" and r2: "solver_rep t2 p (new_level c)" and st2: "sstep ?t1 p {} t2"
            have L: "sstep u p ?X t2 ∧ (∀x∈?X. heap_typing t2 x = heap_typing u x)"
              by (rule lst_trans0[OF C1[THEN conjunct2, THEN conjunct2, THEN conjunct1] C1[THEN conjunct2, THEN conjunct2, THEN conjunct2] xl st2])
            have n2: "heap_MsLit_C t2 nx = heap_MsLit_C u nx" using lit_keep[OF st2 xn1] by simp
            show ?thesis
              unfolding r apply simp apply runs_to_vcg
              using L r2 NL n2 sk by (auto simp: vb_post_def)
          next
            assume r: "r = Result 0" and dd: "Dead t2 p" and st2: "sstep ?t1 p {} t2"
            have L: "sstep u p ?X t2 ∧ (∀x∈?X. heap_typing t2 x = heap_typing u x)"
              by (rule lst_trans0[OF C1[THEN conjunct2, THEN conjunct2, THEN conjunct1] C1[THEN conjunct2, THEN conjunct2, THEN conjunct2] xl st2])
            show ?thesis
              unfolding r apply simp apply runs_to_vcg
              using L dd by (auto simp: vb_post_def Dead_def SEARCH_FAIL_def)
          qed
          done
      qed
      subgoal premises P
      proof -
        have fl: "lit_neg ?a ∈ set (trail c)" using P LV(2) la by (simp add: ms_lbool_equal'_spec false_lit_def)
        have a': "lit_of (ms_lit_neg' l) ∈ set (trail c)" using fl la by (simp add: ms_lit_neg'_spec)
        show ?thesis
          apply (rule runs_to_weaken[OF ms_solver_analyze_final'_spec[OF C1[THEN conjunct1] S(1) a']])
          subgoal for r t2
          proof (elim disjE conjE exE)
            fix Cf assume r: "r = Result 1" and st2: "sstep ?t1 p {} t2" and r2: "solver_rep t2 p (c⦇confl := Cf⦈)"
              and f0: "tlim c = [] ⟶ Cf = [lit_of (ms_lit_neg' l)]"
              and f1: "tlim c ≠ [] ⟶ (∃sn. fin_inv c (lit_of (ms_lit_neg' l)) sn (rootlen c) Cf)"
            have fin: "(tlim c = [] ∧ Cf = [lit_neg ?a]) ∨ (∃sn. fin_inv c (lit_neg ?a) sn (rootlen c) Cf)"
              using f0 f1 la by (cases "tlim c = []") (simp_all add: ms_lit_neg'_spec)
            have sf: "srch_false F0 A (c⦇confl := Cf⦈)" by (rule srch_assume_false[OF sl q lt fl fin])
            have L: "sstep u p ?X t2 ∧ (∀x∈?X. heap_typing t2 x = heap_typing u x)"
              by (rule lst_trans0[OF C1[THEN conjunct2, THEN conjunct2, THEN conjunct1] C1[THEN conjunct2, THEN conjunct2, THEN conjunct2] xl st2])
            show ?thesis
              unfolding r apply simp apply runs_to_vcg
              using L r2 sf by (auto simp: vb_post_def SEARCH_FALSE_def)
          next
            assume r: "r = Result 0" and dd: "Dead t2 p" and st2: "sstep ?t1 p {} t2"
            have L: "sstep u p ?X t2 ∧ (∀x∈?X. heap_typing t2 x = heap_typing u x)"
              by (rule lst_trans0[OF C1[THEN conjunct2, THEN conjunct2, THEN conjunct1] C1[THEN conjunct2, THEN conjunct2, THEN conjunct2] xl st2])
            show ?thesis
              unfolding r apply simp apply runs_to_vcg
              using L dd by (auto simp: vb_post_def Dead_def SEARCH_FAIL_def)
          qed
          done
      qed
      subgoal by (rule vn)
      subgoal premises P
      proof -
        let ?t2 = "heap_MsLit_C_update (λh. h(nx := l)) ?t1"
        have C2: "solver_rep ?t2 p c ∧ sfp ?t2 p = sfp ?t1 p ∧ sstep ?t1 p ?X ?t2 ∧ (∀x∈?X. heap_typing ?t2 x = heap_typing ?t1 x)"
          by (rule cell_write_step[OF C1[THEN conjunct1] lframe_heap_MsLit_C_upd0 _ xl1]) auto
        have L: "sstep u p ?X ?t2 ∧ (∀x∈?X. heap_typing ?t2 x = heap_typing u x)"
          by (rule lst_transX[OF C1[THEN conjunct2, THEN conjunct2, THEN conjunct1] C1[THEN conjunct2, THEN conjunct2, THEN conjunct2] xl])
             (use C2 in simp_all)
        then show ?thesis by simp
      qed
      subgoal
        using cell_write_step[OF C1[THEN conjunct1] lframe_heap_MsLit_C_upd0 _ xl1, of nx "λh. h(nx := l)"] by auto
      subgoal premises P
      proof -
        have un: "?a ∉ set (trail c)" "lit_neg ?a ∉ set (trail c)"
          using P LV(1,2) la by (simp_all add: ms_lbool_equal'_spec true_lit_def false_lit_def)
        have pre: "enq_pre c ?a" by (rule srch_enq_pre[OF W(1,2) vl un])
        have r2: "solver_rep (heap_MsLit_C_update (λh. h(nx := l)) ?t1) p c"
          using cell_write_step[OF C1[THEN conjunct1] lframe_heap_MsLit_C_upd0 _ xl1, of nx "λh. h(nx := l)"] by auto
        show ?thesis using r2 pre la by (simp add: vb_post_def)
      qed
      done
  qed
qed

lemma vb_post_frame:
  assumes P: "vb_post F0 A c p nx u r t" and fr: "lframe X t t'" and d1: "X ∩ sfp t p = {}" and d2: "X ∩ ptr_span nx = {}"
  shows "vb_post F0 A c p nx u r t'"
proof -
  have L: "heap_MsLit_C t' nx = heap_MsLit_C t nx" by (rule lframe_lit[OF fr]) (use d2 in blast)
  have R: "solver_rep t' p c'" if "solver_rep t p c'" for c' using solver_rep_frame[OF that fr d1] by simp
  show ?thesis using P L R unfolding vb_post_def by metis
qed

lemma dd_lbody_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and lt: "dl c < length A" and alb: "length A < ms_int_max - 1"
    and vn: "IS_VALID(MsLit_C) u nx" and xl: "xloc u p (ptr_span nx)"
  shows "dd_lbody p nx ∙ u ⦃λr t. sstep u p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧ vb_post F0 A c p nx u r t⦄"
proof -
  note S = SLD[OF sl]
  have dlu: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrailLim))) = dl c"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct1]] by (simp add: dl_def)
  have k: "0 ≤ uint (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrailLim)))"
    "nat (uint (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrailLim)))) < length (iget IAssumptions c)"
    using dlu lt S(7) by (simp_all add: unat_eq_nat_uint[symmetric])
  note RD = solver_ivec_read[OF rep k]
  have ix: "nat (uint (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrailLim)))) = dl c"
    using dlu by (simp add: unat_eq_nat_uint[symmetric])
  define x where "x = sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p IAssumptions)) +⇩p
          uint (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrailLim))))))"
  have xa: "x = A ! dl c" unfolding x_def using RD[THEN conjunct2, THEN conjunct2] ix S(7) by simp
  have rng: "- 2147483648 ≤ x" "x ≤ 2147483647" unfolding x_def
    using sint_ge[of "heap_w32 u _"] sint_lt[of "heap_w32 u _"] by (simp_all, smt (verit))
  have la: "lit_of (ms_lit_from_int' x) = A ! dl c" using ms_lit_from_int'_spec[OF rng] xa by simp
  have nsf: "ptr_span nx ∩ stack_free (heap_typing u) = {}" by (rule xloc_not_sf[OF xl])
  let ?R = "λr t. (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
                  vb_post F0 A c p nx u r t"
  show ?thesis
    unfolding dd_lbody_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using RD by simp
    subgoal premises A for d vp vs
    proof -
      have al: "(vp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)" using A by simp
      note sfa = stack_alloc_facts[OF al]
      have dj: "ptr_span vp ∩ ptr_span nx = {}" using sfa(2) nsf by blast
      show ?thesis
        apply (rule runs_to_weaken[OF lbool_stack_wrapV[OF rep al, where Y="ptr_span nx" and R="?R", unfolded One_nat_def]])
          defer
        subgoal for r t
          apply (elim conjE)
          apply (intro conjI)
            apply (rule typing_keep, assumption, assumption) using dj apply blast
           using solver_rep_frame apply blast
          apply (rule vb_post_frame, assumption+)
          using dj by blast
         subgoal for r t
           apply (elim conjE exE)
           apply (intro conjI allI impI)
             apply simp
            apply simp
            apply runs_to_vcg
            apply (auto intro: solver_rep_valid)
           done
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p c" and sf1: "sfp s1 p = sfp u p" and vv1: "IS_VALID(MsLbool_C) s1 vp"
            and lo1: "sloc s1 p (ptr_span vp)" and f1: "lframe (ptr_span vp) u s1" using P by simp_all
          have xn1: "xloc s1 p (ptr_span nx) ∧ (∀x∈ptr_span nx. heap_typing s1 x = heap_typing u x)"
            by (rule xloc_frame[OF xl f1 _ sf1]) (use dj in blast)
          have xl1: "xloc s1 p (ptr_span vp ∪ ptr_span nx)" using lo1 xn1 by (auto simp: xloc_def sloc_def)
          have vn1: "IS_VALID(MsLit_C) s1 nx" using lframe_valid[OF f1, of nx] dj vn by (simp add: Int_commute)
          have n1: "heap_MsLit_C s1 nx = heap_MsLit_C u nx" by (rule lframe_lit[OF f1]) (use dj in blast)
          show ?thesis
            apply (rule runs_to_weaken[OF dd_vbody_spec[OF r1 sl q lt alb _ vv1 vn1 xl1 dj]])
             using la apply (simp add: x_def)
            using xn1 n1 by (auto simp: vb_post_def)
        qed
        done
    qed
    done
qed

definition lp_inv :: "formula ⇒ lit list ⇒ cst ⇒ MsSolver_C ptr ⇒ MsLit_C ptr ⇒ lifted_globals ⇒ bool ⇒
    ((int + unit) option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "lp_inv F0 A cs p nx u0 ex r t ⟷ sstep u0 p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u0 x) ∧
     (∃c'. solver_rep t p c') ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ skeep cs c' ∧
                            dl c' < ms_int_max - 1 ∧ heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE ∧ (ex ⟶ length A ≤ dl c'))) ∨
      r = Exn (Inl 0) ∨ (r = Exn (Inl 2) ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')) ∨
      (r = Exn (Inr ()) ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ skeep cs c' ∧
                               dl c' < ms_int_max - 1 ∧ dl c' < length A ∧ lit_of (heap_MsLit_C t nx) = A ! dl c' ∧
                               enq_pre c' (A ! dl c'))))"

lemma solver_dl_cond:
  assumes "solver_rep t p c"
  shows "(MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) <
          MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''assumptions_C''])))) ⟷ dl c < length (asm c)"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = dl c"
  using int.rep_len[OF solver_rep_ivec_rep[OF assms, of ITrailLim, THEN conjunct1]]
    int.rep_len[OF solver_rep_ivec_rep[OF assms, of IAssumptions, THEN conjunct1]]
  by (simp_all add: word_less_nat_alt dl_def)

lemma dd_loop_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "skeep cs c"
    and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and n2: "heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
  shows "dd_loop p nx ∙ u ⦃lp_inv F0 A cs p nx u True⦄"
proof -
  have I0: "lp_inv F0 A cs p nx u False (Result ()) u" using rep sl q sk dlb n2 by (auto simp: lp_inv_def)
  show ?thesis
    unfolding dd_loop_def
    apply (rule runs_to_whileLoop_exn[where I="lp_inv F0 A cs p nx u False" and
        R="measure (λ(r, t). length A - unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))))"])
        apply simp
       apply (rule I0)
    subgoal premises P for r t
    proof -
      obtain c' where r': "solver_rep t p c'" and sl': "SL F0 A c'" and q': "qh c' = length (trail c')"
        and sk': "skeep cs c'" and d': "dl c' < ms_int_max - 1" and n': "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE"
        using P(2) by (auto simp: lp_inv_def)
      have "¬ dl c' < length A" using P(1) solver_dl_cond(1)[OF r'] SLD(7)[OF sl'] by simp
      then show ?thesis using P(2) r' sl' q' sk' d' n' unfolding lp_inv_def by (intro conjI disjI1) (auto simp del: One_nat_def)
    qed
    subgoal for e t by (simp add: lp_inv_def)
    subgoal premises P for r t
    proof -
      have L: "sstep u p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing u x"
        using P(2) by (simp_all add: lp_inv_def)
      obtain c' where r': "solver_rep t p c'" and sl': "SL F0 A c'" and q': "qh c' = length (trail c')"
        and sk': "skeep cs c'" and nt: "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE" and rr: "r = ()"
        using P(2) by (auto simp: lp_inv_def)
      have lt: "dl c' < length A" using P(1) r' SLD(7)[OF sl'] by (simp add: solver_dl_cond)
      have xt: "xloc t p (ptr_span nx)" by (rule xloc_step[OF L(1) xl L(2)])
      have vt: "IS_VALID(MsLit_C) t nx"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rn]] L(2) by simp
      show ?thesis
        apply (simp only: rr)
        apply (rule runs_to_weaken[OF dd_lbody_spec[OF r' sl' q' lt alb vt xt]])
        subgoal for r2 t2
        proof (elim conjE)
          assume st2: "sstep t p (ptr_span nx) t2" and ty2: "∀x∈ptr_span nx. heap_typing t2 x = heap_typing t x"
            and ex2: "∃c'. solver_rep t2 p c'" and vb: "vb_post F0 A c' p nx t r2 t2"
          have L2: "sstep u p (ptr_span nx) t2 ∧ (∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x)"
            by (rule lst_transX[OF L xl st2 ty2])
          show ?thesis
            using vb[unfolded vb_post_def]
          proof (elim disjE conjE exE)
            fix c2 assume r2: "r2 = Result ()" and nn: "heap_MsLit_C t2 nx = heap_MsLit_C t nx"
              and rc2: "solver_rep t2 p c2" and sl2: "SL F0 A c2" and q2: "qh c2 = length (trail c2)"
              and d2: "dl c2 = Suc (dl c')" and k2: "skeep c' c2"
            have m: "length A - dl c2 < length A - dl c'" using d2 lt by simp
            show ?thesis
              using L2 ex2 rc2 sl2 q2 skeep_trans[OF sk' k2] d2 lt alb nn nt m r2 r'
              by (auto simp: lp_inv_def solver_dl_cond)
          next
            assume "r2 = Exn (Inl 0)" then show ?thesis using L2 ex2 by (simp add: lp_inv_def)
          next
            fix c2 assume "r2 = Exn (Inl 2)" "solver_rep t2 p c2" "srch_false F0 A c2"
            then show ?thesis using L2 ex2 by (auto simp: lp_inv_def)
          next
            assume "r2 = Exn (Inr ())" "solver_rep t2 p c'" "lit_of (heap_MsLit_C t2 nx) = A ! dl c'" "enq_pre c' (A ! dl c')"
            then show ?thesis using L2 sl' q' sk' lt alb by (auto simp: lp_inv_def)
          qed
        qed
        done
    qed
    done
qed

lemma dec_out_frame:
  assumes "dec_out F0 A cs p r t" "lframe X t t'" "X ∩ sfp t p = {}"
  shows "dec_out F0 A cs p r t'"
  using assms solver_rep_frame[of t p _ X t'] unfolding dec_out_def by metis

lemma dd_lit_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "skeep cs c"
    and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
  shows "dd_lit p ∙ u ⦃λr t. sstep u p {} t ∧ dec_out F0 A cs p r t⦄"
  unfolding dd_lit_def
  apply (rule MsLit_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d nx vs
  proof -
    have al: "(nx, d) ∈ stack_allocs 1 𝒮 TYPE(MsLit_C) (heap_typing u)" using PA by simp
    show ?thesis
      apply (rule runs_to_weaken[OF lit_stack_wrapV[OF rep al, where Y="{}" and R="λr t. dec_out F0 A cs p r t"]])
        defer
        apply (erule (2) dec_out_frame)
       apply (auto simp: dec_out_def)[1]
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and rv1: "root_ptr_valid (heap_typing s1) nx"
          and lo1: "sloc s1 p (ptr_span nx)" and hv: "heap_MsLit_C s1 nx = MsLit_C 0xFFFFFFFE" using P PA by simp_all
        have xl1: "xloc s1 p (ptr_span nx)" using lo1 by (simp add: xloc_def sloc_def)
        note LP = dd_loop_spec[OF r1 sl q sk dlb alb hv rv1 xl1]
        have TL: "dd_tail p nx ∙ t ⦃λr t'. sstep s1 p (ptr_span nx) t' ∧ (∀x∈ptr_span nx. heap_typing t' x = heap_typing s1 x) ∧
                     (∃c'. solver_rep t' p c') ∧ dec_out F0 A cs p r t'⦄"
          if L: "sstep s1 p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x"
            and c': "solver_rep t p c'" "SL F0 A c'" "qh c' = length (trail c')" "skeep cs c'" "dl c' < ms_int_max - 1"
            and nxt: "(heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE ∧ length A ≤ dl c') ∨
              (dl c' < length A ∧ lit_of (heap_MsLit_C t nx) = A ! dl c' ∧ enq_pre c' (A ! dl c'))"
          for t c'
        proof -
          have xt: "xloc t p (ptr_span nx)" by (rule xloc_step[OF L(1) xl1 L(2)])
          have rt: "root_ptr_valid (heap_typing t) nx" by (rule root_ptr_valid_cong[OF rv1]) (use L in simp)
          have vt: "IS_VALID(MsLit_C) t nx" by (rule core.root_ptr_valid_ptr_valid[OF rt])
          have sk': "skeep cs c'" by (rule c'(4))
          show ?thesis
            apply (rule runs_to_weaken[OF dd_tail_spec[OF c'(1-3) c'(5) sk' vt rt xt nxt]])
            subgoal for r t'
              using lst_transX[OF L xl1, of t'] by (simp add: dec_out_def)
            done
        qed
        show ?thesis
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF r1])
          apply (rule runs_to_weaken[OF LP])
          subgoal premises PP for r t
          proof -
            have L: "sstep s1 p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x"
              and ex: "∃c'. solver_rep t p c'" using PP by (simp_all add: lp_inv_def)
            from PP[unfolded lp_inv_def, THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
            proof (elim disjE conjE exE)
            fix c' assume r: "r = Result ()" and C: "solver_rep t p c'" "SL F0 A c'"
              "qh c' = length (trail c')" "skeep cs c'" "dl c' < ms_int_max - 1"
              and n: "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE" and al': "True ⟶ length A ≤ dl c'"
            show ?thesis unfolding r using TL[OF L C] n al' by simp
          next
            assume r: "r = Exn (Inl 0)"
            show ?thesis using L ex r by (simp add: dec_out_def)
          next
            fix c' assume r: "r = Exn (Inl 2)" and C: "solver_rep t p c'" "srch_false F0 A c'"
            show ?thesis using L ex r C by (auto simp: dec_out_def dec_res_def)
          next
            fix c' assume r: "r = Exn (Inr ())" and C: "solver_rep t p c'" "SL F0 A c'"
              "qh c' = length (trail c')" "skeep cs c'" "dl c' < ms_int_max - 1"
              and nx': "dl c' < length A" "lit_of (heap_MsLit_C t nx) = A ! dl c'" "enq_pre c' (A ! dl c')"
            show ?thesis unfolding r using TL[OF L C] nx' by simp
            qed
          qed
          done
      qed
      done
  qed
  done

lemma dd_rest_spec:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "skeep cs c"
    and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and nh: "coll_hook (hooks cs) = 0" and mo: "maint_ok F0 R" and RH: "red_hyp F0 A R p"
  shows "dd_rest p ∙ u ⦃λr t. sstep u p {} t ∧ dec_out F0 A cs p r t⦄"
proof -
  have nhc: "coll_hook (hooks c) = 0" using nh sk by (simp add: skeep_def)
  have RD: "ms_solver_reduce_db' p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ R c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧ ok c')))⦄"
    using RH rep sl q nhc by (simp add: red_hyp_def)
  show ?thesis
    unfolding dd_rest_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule runs_to_weaken[OF RD])
      subgoal premises PP for r t
      proof -
        have st: "sstep u p {} t" and ex: "∃c'. solver_rep t p c'" using PP by simp_all
        from PP(2)[THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim conjE disjE exE)
        assume r: "r = Result 0"
        show ?thesis unfolding r apply simp apply runs_to_vcg using st ex by (auto simp: dec_out_def SEARCH_FAIL_def)
      next
        fix c' assume r: "r = Result 1"
          and C: "solver_rep t p c'" "R c c'" "skeep c c'" "tlim c' = tlim c" "ok c'"
        have M: "SL F0 A c' ∧ qh c' = length (trail c')" by (rule srch_maint(1)[OF mo C(2) sl q C(5)])
        have d': "dl c' < ms_int_max - 1" using dlb C(4) by (simp add: dl_def)
        show ?thesis
          unfolding r apply simp apply runs_to_vcg
          apply (rule runs_to_weaken[OF dd_lit_spec[OF C(1) M[THEN conjunct1] M[THEN conjunct2] skeep_trans[OF sk C(3)] d' alb]])
          using sstep_trans[OF st] by blast
        qed
      qed
      done
    apply (rule runs_to_weaken[OF dd_lit_spec[OF rep sl q sk dlb alb]])
    by blast
qed

lemma dd_simp_spec:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and t0: "tlim cs = []"
    and nh: "coll_hook (hooks cs) = 0" and mo: "maint_ok F0 R" and SH: "simp_hyp F0 A R p"
  shows "dd_simp p ∙ s ⦃λr t. sstep s p {} t ∧ (∃c. solver_rep t p c) ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ skeep cs c' ∧ tlim c' = [])) ∨
      r = Exn 0 ∨ (r = Exn 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')))⦄"
proof -
  let ?R = "λr t. (∃c. solver_rep t p c) ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ skeep cs c' ∧ tlim c' = [])) ∨
      r = Exn 0 ∨ (r = Exn 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')))"
  have Rst: "?R r t'" if "?R r t" "lframe X t t'" "X ∩ sfp t p = {}" for r t t' X
    using that solver_rep_frame[of t p _ X t'] by metis
  show ?thesis
    unfolding dd_simp_def
    apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d cp vs
    proof -
      have al: "(cp, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
      show ?thesis
        apply (rule runs_to_weaken[OF w8_stack_wrapV[OF rep al, where Y="{}" and R="?R"]])
          defer
          apply (erule (2) Rst)
         apply blast
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" and v1: "IS_VALID(8 word) s1 cp" and rv1: "root_ptr_valid (heap_typing s1) cp"
            and lo1: "sloc s1 p (ptr_span cp)" using P by simp_all
          have S: "ms_solver_simplify' p cp ∙ s1 ⦃λr t. sstep s1 p (ptr_span cp) t ∧
              (∀x∈ptr_span cp. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧
              (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ R cs c' ∧ skeep cs c' ∧ tlim c' = tlim cs ∧
                                                    (heap_w8 t cp ≠ 0 ⟷ ok c'))))⦄"
            using SH r1 sl q t0 nh lo1 v1 by (simp add: simp_hyp_def)
          show ?thesis
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF S])
            subgoal premises PP for r t
            proof -
              have st: "sstep s1 p (ptr_span cp) t" and ty: "∀x∈ptr_span cp. heap_typing t x = heap_typing s1 x"
                and ex: "∃c'. solver_rep t p c'" using PP by simp_all
              have vt: "IS_VALID(8 word) t cp"
                using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv1]] ty by simp
              from PP[THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
              proof (elim disjE conjE exE)
                assume r: "r = Result 0"
                show ?thesis unfolding r apply simp apply runs_to_vcg using st ty ex by (auto simp: SEARCH_FAIL_def)
              next
                fix c' assume r: "r = Result 1" and C: "solver_rep t p c'" "R cs c'" "skeep cs c'" "tlim c' = tlim cs"
                  "(heap_w8 t cp ≠ 0) = ok c'"
                have M1: "ok c' ⟹ SL F0 A c' ∧ qh c' = length (trail c')" by (rule srch_maint(1)[OF mo C(2) sl q])
                have M2: "¬ ok c' ⟹ srch_false F0 A c'" by (rule srch_maint(2)[OF mo C(2) sl q])
                show ?thesis
                  unfolding r apply simp apply runs_to_vcg
                  using st ty ex vt C M1 M2 t0 by (auto simp: SEARCH_FALSE_def)
              qed
            qed
            done
        qed
        done
    qed
    done
qed

text ‹For every configuration (finding S4 resolved); the configuration
  condition ‹coll_hook = NULL› is that of the maintenance functions.›
lemma search_decide'_spec_any:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and dlb: "dl cs < ms_int_max - 1" and alb: "length A < ms_int_max - 1" and nh: "coll_hook (hooks cs) = 0"
    and mo: "maint_ok F0 R" and SH: "simp_hyp F0 A R p" and RH: "red_hyp F0 A R p"
  shows "search_decide' p ∙ s ⦃λr t. sstep s p {} t ∧ (∃c. solver_rep t p c) ∧
     (r = Result 0 ∨ (∃v c. r = Result v ∧ solver_rep t p c ∧ dec_res F0 A cs v c))⦄"
proof -
  have dlu: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = dl cs"
    by (rule solver_dl_cond(2)[OF rep])
  have FIN: "dec_out F0 A cs p r t ⟹ (∃c. solver_rep t p c) ∧
     (∀v. r = Exn v ⟶ (Result v = Result 0 ∨ (∃va c. Result v = Result va ∧ solver_rep t p c ∧ dec_res F0 A cs va c))) ∧
     (∀v. r ≠ Result v)" for r :: "(int option, 'a) exception_or_result" and t
    by (auto simp: dec_out_def)
  show ?thesis
    unfolding dd_fold
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    defer
    subgoal
      apply (rule runs_to_weaken[OF dd_rest_spec[OF rep sl q skeep_refl dlb alb nh mo RH]])
      subgoal for r t using FIN[of r t] by blast
      done
    subgoal premises P
    proof -
      have t0: "tlim cs = []" using P dlu by (simp add: dl_def unat_eq_zero)
      show ?thesis
        apply (rule runs_to_weaken[OF dd_simp_spec[OF rep sl q t0 nh mo SH]])
        subgoal premises PP for r t
        proof -
          have st: "sstep s p {} t" and ex: "∃c. solver_rep t p c" using PP by simp_all
          from PP[THEN conjunct2, THEN conjunct2] show ?thesis
          proof (elim disjE conjE exE)
            fix c' assume r: "r = Result ()" and C: "solver_rep t p c'" "SL F0 A c'" "qh c' = length (trail c')"
              "skeep cs c'" "tlim c' = []"
            have d': "dl c' < ms_int_max - 1" using C(5) by (simp add: dl_def ms_int_max_def)
            show ?thesis
              unfolding r apply simp
              apply (rule runs_to_weaken[OF dd_rest_spec[OF C(1-4) d' alb nh mo RH]])
              subgoal for r' t' using FIN[of r' t'] sstep_trans[OF st, of "{}" t'] by auto
              done
          next
            assume r: "r = Exn 0" then show ?thesis using st ex by simp
          next
            fix c' assume r: "r = Exn 2" and C: "solver_rep t p c'" "srch_false F0 A c'"
            then show ?thesis using st by (auto simp: dec_res_def)
          qed
        qed
        done
    qed
    done
qed

text ‹Old interface (premise ‹np› unused).›
corollary search_decide'_spec:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and np: "¬ rnd_pol (cfg cs)" and dlb: "dl cs < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and nh: "coll_hook (hooks cs) = 0"
    and mo: "maint_ok F0 R" and SH: "simp_hyp F0 A R p" and RH: "red_hyp F0 A R p"
  shows "search_decide' p ∙ s ⦃λr t. sstep s p {} t ∧ (∃c. solver_rep t p c) ∧
     (r = Result 0 ∨ (∃v c. r = Result v ∧ solver_rep t p c ∧ dec_res F0 A cs v c))⦄"
  by (rule search_decide'_spec_any[OF rep sl q dlb alb nh mo SH RH])

text ‹The decision step keeps the trail-limit invariant (finding S3).›
lemma dlinv_decide:
  assumes "dec_res F0 A cs 1 c" and sl: "SL F0 A cs" and "dlinv A cs"
  shows "dlinv A c"
proof -
  have "asm cs = A" by (rule SLD(7)[OF sl])
  then show ?thesis using assms(1,3) by (simp add: dec_res_def skeep_def)
qed

section ‹‹search_conflict› (partial: the level-0 exit)›

text ‹A conflict at decision level 0 returns ‹SEARCH_FALSE› without touching
  the state; ‹srch_conflict_root› gives the UNSAT fact.  The learning branch
  (analysis with the caller's ‹learned› vector and the ‹MsIntSlot› stack cell,
  backjump, learnt allocation, attach, bump, enqueue, decays and the
  learnt-size adjustment with the verbosity report) is not yet specified at
  the C level.›
lemma search_conflict'_root:
  assumes rep: "solver_rep s p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs" and d0: "dl cs = 0"
  shows "search_conflict' p cr lvp ∙ s ⦃λr t. r = Result 2 ∧ t = s ∧ srch_false F0 A cs⦄"
proof -
  have z: "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) = 0"
    using solver_dl_cond(2)[OF rep] d0 by (simp add: unat_eq_zero)
  show ?thesis
    unfolding search_conflict'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] z srch_conflict_root[OF cm pf d0] by (simp_all add: SEARCH_FALSE_def)
qed

section ‹‹search_stop› (budget exhausted: restart)›

lemma search_stop'_spec:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
  shows "search_stop' p ∙ s ⦃λr t. sstep s p {} t ∧
     ((r = Result 4 ∧ (∃cs'. solver_rep t p cs' ∧ srch_undef F0 A cs')) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  have vs: "IS_VALID(MsReal_C) s (spe p)" by (rule solver_spe_valid[OF solver_rep_valid[OF rep]])
  show ?thesis
    unfolding search_stop'_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    apply (rule runs_to_weaken[OF pe_spec[OF rep vs]])
    subgoal for r t
    proof (elim disjE conjE exE)
      assume "r = Result 0" "solver_rep t p (cs⦇failed := True⦈)" "Dead t p" "sstep s p {} t"
      then show ?thesis by runs_to_vcg (simp add: SEARCH_FAIL_def)
    next
      fix w assume r: "r = Result 1" and t: "t = heap_MsReal_C_update (λh. h(spe p := w)) s"
      let ?c = "cs⦇cfg := (cfg cs)⦇progress_estimate := MsReal_C.bits_C w⦈⦈"
      have S: "solver_rep t p ?c" "sstep s p {} t" using solver_rep_spe_write[OF rep, of w] t by simp_all
      have sc: "srch_scal cs ?c" unfolding srch_scal_def
        by (intro conjI exI[of _ "ctr cs"] exI[of _ "(cfg cs)⦇progress_estimate := MsReal_C.bits_C w⦈"]
            exI[of _ "confl cs"] exI[of _ "model cs"]) simp_all
      have sl1: "SL F0 A ?c" by (rule srch_scal_SL[OF sc _ sl]) simp
      have q1: "qh ?c = length (trail ?c)" using q by simp
      note W = solver_wfD[OF SLD(1)[OF sl1]]
      note P = cu_pre_W012[OF W(1-3)]
      show ?thesis
        unfolding r t[symmetric]
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF ms_solver_cancel_until'_spec[OF S(1) _ P(7,1-6)]])
         apply simp
        subgoal for r' u
        proof -
          assume U: "sstep t p {} u ∧
             (if failed ?c ∨ (0::int) < 0 then r' = Result 0 ∧ Dead u p
              else if dl ?c ≤ nat 0 then r' = Result 1 ∧ u = t
              else (r' = Result 1 ∧ (∃H IX. cancel_heap ?c (nat 0) H IX ∧ solver_rep u p (cancel ?c (nat 0) H IX))) ∨
                   (r' = Result 0 ∧ Dead u p))"
          have st: "sstep s p {} u" using sstep_trans[OF S(2)] U by blast
          show ?thesis
          proof (cases "dl ?c = 0")
            case True
            have "srch_undef F0 A ?c" using sl1 q1 True by (simp add: srch_undef_def dl_def)
            then show ?thesis using U P(8) True S(1) st by (auto simp: SEARCH_UNDEF_def SEARCH_FAIL_def)
          next
            case False
            then show ?thesis using U P(8) st srch_stop[OF sl1 q1]
              by (auto simp: SEARCH_UNDEF_def SEARCH_FAIL_def)
          qed
        qed
        done
    qed
    done
qed

end
