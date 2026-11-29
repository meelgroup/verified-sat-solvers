(* Discharging G-NV (Simp_Solve.solve_nd_hyp): ms_solver_solve' preserves
   the number of variables (nv) and the decision flags (dec) on every normal
   exit (Result 1).

   Every callee of ms_solver_solve' already has a total C-level specification;
   for ms_solver_propagate' we fuse with SPropagate.ms_solver_propagate'_swf_ms
   (via solver_wf_swf), which already exports dec cs' = dec cs and nv cs' = nv cs.
   Uniqueness of ass and dec under solver_rep (irep_unique) transfers nd_eq
   across fused specifications. *)
theory Simp_SolveNd
  imports Simp_Solve
begin

section ‹Variable-count and decision-flag equivalence›

definition nd_eq :: "cst ⇒ cst ⇒ bool" where
  "nd_eq c0 c ⟷ nv c = nv c0 ∧ dec c = dec c0"

lemma nd_eq_refl[simp]: "nd_eq c c"
  by (simp add: nd_eq_def)

lemma nd_eq_sym: "nd_eq a b ⟹ nd_eq b a"
  by (simp add: nd_eq_def)

lemma nd_eq_trans: "nd_eq a b ⟹ nd_eq b c ⟹ nd_eq a c"
  by (simp add: nd_eq_def)

lemma solver_rep_nd_eq:
  assumes a: "solver_rep s p c1" and b: "solver_rep s p c2"
  shows "nd_eq c1 c2"
proof -
  have "ass c2 = ass c1"
    using irep_unique[OF solver_rep_ivec[OF b, of IAssigns] solver_rep_ivec[OF a, of IAssigns]] by simp
  moreover have "dec c2 = dec c1"
    using irep_unique[OF solver_rep_ivec[OF b, of IDecision] solver_rep_ivec[OF a, of IDecision]] by simp
  ultimately show ?thesis using solver_rep_nv[OF a] solver_rep_nv[OF b] by (simp add: nd_eq_def)
qed

definition nd_ok :: "MsSolver_C ptr ⇒ cst ⇒ lifted_globals ⇒ bool" where
  "nd_ok p c0 t ⟷ (∃c. solver_rep t p c ∧ nd_eq c0 c)"

lemma nd_okI: "solver_rep t p c ⟹ nd_eq c0 c ⟹ nd_ok p c0 t"
  by (auto simp: nd_ok_def)

lemma nd_ok_refl: "solver_rep s p c ⟹ nd_ok p c s"
  by (auto simp: nd_ok_def)

lemma nd_ok_rep: "nd_ok p c0 t ⟹ solver_rep t p c' ⟹ nd_eq c0 c'"
  unfolding nd_ok_def using solver_rep_nd_eq nd_eq_trans by blast

lemma nd_ok_step: "nd_eq c0 c1 ⟹ nd_ok p c1 t ⟹ nd_ok p c0 t"
  unfolding nd_ok_def using nd_eq_trans by blast

lemma nd_ok_chain: "nd_ok p c0 s ⟹ solver_rep s p c1 ⟹ nd_ok p c1 t ⟹ nd_ok p c0 t"
  using nd_ok_rep nd_ok_step by blast

lemma nd_ok_frame:
  "nd_ok p c0 t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ nd_ok p c0 t'"
  unfolding nd_ok_def using solver_rep_frame by blast

lemma nd_ok_afp_frame:
  "nd_ok p c0 t ⟹ lframe X t t' ⟹ X ∩ afp t p lvp = {} ⟹ nd_ok p c0 t'"
  by (rule nd_ok_frame) (auto simp: afp_def)

section ‹Pure step preservation of ‹nd_eq››

lemma nd_eq_srch_scal: "srch_scal c c' ⟹ nd_eq c c'"
  using srch_scalD(3,6) by (simp add: nd_eq_def)

lemma nd_eq_sc_eff: "sc_eff c c' ⟹ nd_eq c c'"
  by (auto simp: sc_eff_def intro: nd_eq_srch_scal)

lemma nd_eq_ana_frame: "ana_frame c c' ⟹ nd_eq c c'"
  by (simp add: ana_frame_def nd_eq_def)

lemma foldl_clean_nd: "nv (foldl clean_step cs ds) = nv cs ∧ dec (foldl clean_step cs ds) = dec cs"
  by (induction ds arbitrary: cs) (simp_all add: clean_step_def clean_watch_eff_def split: if_split)

lemma nd_eq_steps[simp]:
  "nd_eq c (enq c l r)"
  "nd_eq c (new_level c)"
  "nd_eq c (pick c H IX rd sd)"
  "nd_eq c (cancel c lev H IX)"
  "nd_eq c (false_fix c)"
  "nd_eq c (simp_removed c)"
  "nd_eq c (rebuild_eff c H IX)"
  "nd_eq c (simpdb_upd c n)"
  "nd_eq c (clean_all_eff c)"
  "nd_eq c (gc_reloc c ρ B)"
  "nd_eq c (garbage_collect_eff c ρ B)"
  "nd_eq c (c⦇ok := b⦈)"
  "nd_eq c (c⦇confl := cf⦈)"
  "nd_eq c (c⦇model := m⦈)"
  "nd_eq c (c⦇confl := cf, model := m⦈)"
  "nd_eq c (c⦇ctr := k⦈)"
  "nd_eq c (c⦇cfg := g⦈)"
  "nd_eq c (c⦇ctr := k, cfg := g⦈)"
  "nd_eq c (c⦇lrn := P⦈)"
  using foldl_clean_nd
  by (simp_all add: nd_eq_def enq_def new_level_def pick_def cancel_def false_fix_def
      simp_removed_def Let_def remove_satisfied_eff_def
      rebuild_eff_def simpdb_upd_def clean_all_eff_def gc_reloc_def garbage_collect_eff_def)

lemma nd_eq_check_garbage[simp]: "nd_eq c (check_garbage_eff tg ρ B c)"
  using foldl_clean_nd by (cases tg) (simp_all add: check_garbage_eff_def garbage_collect_eff_def
      gc_reloc_def clean_all_eff_def nd_eq_def)

lemma nd_eq_simplify_eff[simp]: "nd_eq c (simplify_eff c tg ρ B H IX)"
  unfolding simplify_eff_def
  by (meson nd_eq_steps(6,7,8) nd_eq_check_garbage nd_eq_trans)

lemma foldl_remove_nd: "nv (foldl remove_eff cs rs) = nv cs ∧ dec (foldl remove_eff cs rs) = dec cs"
  by (induction rs arbitrary: cs)
     (simp_all add: remove_eff_def detach_eff_def Let_def mark_dirty_def split: if_split)

lemma nd_eq_remove_all[simp]: "nd_eq c (remove_all c rs)"
  using foldl_remove_nd by (simp add: remove_all_def drop_refs_def nd_eq_def)

lemma nd_eq_rdx[simp]: "nd_eq c (rdx_eff c P B)"
  unfolding rdx_eff_def by (rule nd_eq_trans[OF nd_eq_steps(19) nd_eq_remove_all])

lemma nd_eq_rdb_rel: "rdb_rel c c' ⟹ nd_eq c c'"
  unfolding rdb_rel_def using nd_eq_rdx nd_eq_steps(11) nd_eq_trans by blast

lemma nd_eq_lg_state[simp]: "nd_eq c (lg_state c Kl A'' ci)"
  by (simp add: lg_state_def clause_bump_def attach_eff_def Let_def srch_push_def nd_eq_def)

section ‹Propagation and database maintenance›

lemma ms_solver_propagate'_nd:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ pg_post cs cs' (heap_w32 t cf) ∧ nd_eq cs cs')) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  note P1 = ms_solver_propagate'_spec_ty[OF rep wf okc loc vc]
  note P2 = runs_to_partial_of_runs_to[OF ms_solver_propagate'_swf_ms[OF rep solver_wf_swf[OF wf, of 0] okc loc vc]]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF P2 P1]], goal_cases)
    case (1 r t)
    then show ?case
    proof (cases "r = Result 1")
      case True
      then obtain c1 c2 where r1: "solver_rep t p c1" "pg_post cs c1 (heap_w32 t cf)"
        and r2: "solver_rep t p c2" "spg_post 0 {} {} {} cs c2 (heap_w32 t cf)" "dec c2 = dec cs"
        using 1 by auto
      have "nv c2 = nv cs" using spg_postD(1)[OF r2(2)] by (simp add: prel_def)
      then have "nd_eq cs c2" using r2(3) by (simp add: nd_eq_def)
      then have "nd_eq cs c1" using solver_rep_nd_eq[OF r2(1) r1(1)] nd_eq_trans by blast
      then show ?thesis using 1 True r1 by auto
    next
      case False then show ?thesis using 1 by auto
    qed
  qed
qed

lemma simp_body_nd:
  assumes rep: "solver_rep s1 p cs" and wf: "solver_wf cs" and okc: "ok cs" and d0: "tlim cs = []"
    and nh0: "coll_hook (hooks cs) = 0"
    and lc: "sloc s1 p (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
    and lo: "sloc s1 p (ptr_span out)" and vo: "IS_VALID(8 word) s1 out"
    and dco: "ptr_span cf ∩ ptr_span out = {}"
  shows "simp_body p out cf ∙ s1 ⦃λr t. sstep s1 p (ptr_span cf ∪ ptr_span out) t ∧
           (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
           (∃c. solver_rep t p c) ∧ (r = Result 1 ⟶ nd_ok p cs t)⦄"
proof -
  let ?X = "ptr_span cf ∪ ptr_span out"
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  have lX: "sloc s1 p ?X" using lc lo by (auto simp: sloc_def)
  show ?thesis
    unfolding simp_body_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_propagate'_nd[OF rep wf okc lc vc]])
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
          by (rule sstep_typing_out[OF that lc1[unfolded sloc_xloc] dco])
        then show ?thesis using sstep_trans_sloc[OF stX that _ lX1] tc1 by simp
      qed
      show ?thesis
      proof (cases "r1 = Result 0")
        case True
        then have dd: "Dead t1 p" using P by simp
        show ?thesis using True dd fin[of t1] st1 stX tc1 to1
          by (simp; runs_to_vcg; auto simp: Dead_def)
      next
        case False
        then obtain c1 where r1: "r1 = Result 1" and R1: "solver_rep t1 p c1"
          and pp: "pg_post cs c1 (heap_w32 t1 cf)" and nd1: "nd_eq cs c1"
          using P by auto
        define BP :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
          where "BP = (λr t. sstep s1 p ?X t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
                             (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
                             (∃c. solver_rep t p c) ∧ (r = Result 1 ⟶ nd_ok p cs t))"
        have BPI: "BP r u" if "sstep t1 p (ptr_span out) u" "∃c. solver_rep u p c"
          "r = Result 1 ⟹ nd_ok p cs u" "∀x∈ptr_span out. heap_typing u x = heap_typing t1 x" for r u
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
          have s3: "sstep t1 p (ptr_span out) (heap_w8_update (λh. h(out := 0)) ?t2)"
            using sstep_trans[OF OK[THEN conjunct2] W[THEN conjunct2, THEN conjunct1]] .
          have nd2: "nd_ok p cs (heap_w8_update (λh. h(out := 0)) ?t2)"
            using W[THEN conjunct1] nd_eq_trans[OF nd1 nd_eq_steps(12)] by (rule nd_okI)
          have B: "BP (Result 1) (heap_w8_update (λh. h(out := 0)) ?t2)"
            by (rule BPI[OF s3]) (use W nd2 in auto)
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
          have wf2: "solver_wf (simp_removed c1)" by (rule simp_removed_wf[OF wf1 d1])
          have nh: "coll_hook (hooks (simp_removed c1)) = 0" using pg_postD(1)[OF pu] nh0 by (simp add: prel_def)
          have RM: "simp_rm p out ∙ t1 ⦃λr u. sstep t1 p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t1 x) ∧
                       (∃c'. solver_rep u p c') ∧ ((r = Result 0 ∧ Dead u p) ∨ simp_T p out c1 r u)⦄"
          proof (rule simp_rm_spec[OF R1 wf1 d1 lo1 vo1, where Tc="simp_T p out c1"])
            fix u assume "solver_rep u p (simp_removed c1)" "sstep t1 p {} u" "sloc u p (ptr_span out)" "IS_VALID(8 word) u out"
            then show "simp_tail p out ∙ u ⦃λr v. sstep u p (ptr_span out) v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧
                                                (∃c'. solver_rep v p c') ∧ simp_T p out c1 r v⦄"
              using simp_tail_spec[OF _ wf2 nh, of u p out] by blast
          qed
          have Tnd: "nd_ok p cs u" if "simp_T p out c1 (Result 1) u" for u
          proof -
            have n10: "Result (1::8 word) ≠ Result 0" by simp
            have "∃tg ρ B H IX. solver_rep u p (simpdb_upd (rebuild_eff (check_garbage_eff tg ρ B (simp_removed c1)) H IX) (length (trail (simp_removed c1))))"
              using that n10 unfolding simp_tail_post_def by blast
            then obtain tg ρ B H IX where "solver_rep u p (simpdb_upd (rebuild_eff (check_garbage_eff tg ρ B (simp_removed c1)) H IX) (length (trail (simp_removed c1))))"
              by blast
            then have "solver_rep u p (simplify_eff c1 tg ρ B H IX)" by (simp add: simplify_eff_def)
            then show ?thesis using nd_eq_trans[OF nd1 nd_eq_simplify_eff] by (rule nd_okI)
          qed
          have T01: "v = 0 ∨ v = 1" if "simp_T p out c1 (Result v) u" for v u
            using that by (auto simp: simp_tail_post_def)
          have RM': "simp_rm p out ∙ t1 ⦃BP⦄"
            by (rule runs_to_weaken[OF RM]) (use Tnd T01 in ‹auto intro!: BPI›)
          note W = out_write_step[OF R1 lo1, of 1]
          have B: "BP (Result 1) (heap_w8_update (λh. h(out := 1)) t1)"
            by (rule BPI[OF W[THEN conjunct2, THEN conjunct1]]) (use W nd_okI[OF W[THEN conjunct1] nd1] in auto)
          have eq: "heap_w32 t1 cf = 0xFFFFFFFF" using True by (simp add: cref_undef_def)
          show ?thesis
            supply RM'[runs_to_vcg]
            apply runs_to_vcg
            using vc1 eq solver_rep_valid[OF R1] vo1 B by simp_all
        qed
        show ?thesis using r1 main by (simp add: BP_def)
      qed
    qed
    done
qed

lemma ms_solver_simplify'_nd:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and lo: "sloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and nh0: "coll_hook (hooks cs) = 0"
  shows "ms_solver_simplify' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ (r = Result 1 ⟶ nd_ok p cs t)⦄"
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
        using P tyf[of t] span_sfp[of p s] by (auto intro!: sstepI[where B="{}"] simp: sfresh_def)
      done
    subgoal by (rule vo)
    subgoal using out_write_step[OF rep lo, of 0] by simp
    subgoal using out_write_step[OF rep lo, of 0] nd_okI[OF _ nd_eq_refl] by simp
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using A(4) by simp
      have okc: "ok cs" using A(3) SC by simp
      have d0: "tlim cs = []" using A(2) TLs by (simp add: unat_eq_zero)
      have dco: "ptr_span ptr ∩ ptr_span out = {}"
        using stack_alloc_facts(2)[OF al] lo by (auto simp: sloc_def)
      define R :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
        where "R = (λr u. (r = Result 1 ⟶ nd_ok p cs u) ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing s x))"
      have W: "simp_body p out ptr ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
                 sstep s p (ptr_span out) (heap_w32.stack_ptr_release 1 ptr t) ∧ R r (heap_w32.stack_ptr_release 1 ptr t)⦄"
      proof (rule w32_stack_wrapV[OF rep al])
        fix s1 assume r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp s p"
          and rv1: "root_ptr_valid (heap_typing s1) ptr" and lc1: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1"
        have ty: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x"
          using lframe_typing_out[OF f1] dco by blast
        have lo1: "sloc s1 p (ptr_span out)" using lo ty sf1 stack_free_pt[of _ "heap_typing s1" "heap_typing s"]
          by (auto simp: sloc_def)
        have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1, of out] dco vo by (simp add: Int_commute)
        show "simp_body p out ptr ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span out) t ∧
                (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃cs'. solver_rep t p cs') ∧ R r t⦄"
          unfolding R_def by (rule runs_to_weaken[OF simp_body_nd[OF r1 wf okc d0 nh0 lc1 rv1 lo1 vo1 dco]]) (use ty in auto)
      next
        fix r t assume a: "R r t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t)"
        have "∀x∈ptr_span out. heap_typing (heap_w32.stack_ptr_release 1 ptr t) x = heap_typing t x"
          using lframe_typing_out[OF a(3)] dco by blast
        then show "R r (heap_w32.stack_ptr_release 1 ptr t)"
          using a nd_ok_frame[OF _ a(3) a(2)] unfolding R_def by auto
      qed
      show ?thesis using W by (simp add: R_def conj_comms)
    qed
    done
qed

lemma ms_solver_reduce_db'_nd:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and nh: "coll_hook (hooks cs) = 0"
  shows "ms_solver_reduce_db' p ∙ s ?⦃λr t. r = Result 1 ⟶ nd_ok p cs t⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_solver_reduce_db'_spec[OF rep wf nh]]])
     (auto intro: nd_okI nd_eq_rdb_rel)

section ‹‹search_decide› and ‹search_stop››

lemma dd_vbody_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and lt: "dl c < length A" and alb: "length A < ms_int_max - 1" and la: "lit_of l = A ! dl c"
    and vv: "IS_VALID(MsLbool_C) u vp" and vn: "IS_VALID(MsLit_C) u nx"
    and xl: "xloc u p (ptr_span vp ∪ ptr_span nx)" and dj: "ptr_span vp ∩ ptr_span nx = {}"
  shows "dd_vbody p nx l vp ∙ u ⦃λr t. sstep u p (ptr_span vp ∪ ptr_span nx) t ∧
     (∀x∈ptr_span vp ∪ ptr_span nx. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
     vb_post F0 A c p nx u r t ∧ (r ≠ Exn (Inl 0) ⟶ nd_ok p c t)⦄"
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
              using L r2 NL n2 sk nd_okI[OF r2 nd_eq_steps(2)] by (auto simp: vb_post_def)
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
              using L r2 sf nd_okI[OF r2 nd_eq_steps(13)] by (auto simp: vb_post_def SEARCH_FALSE_def)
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
      subgoal
        using cell_write_step[OF C1[THEN conjunct1] lframe_heap_MsLit_C_upd0 _ xl1, of nx "λh. h(nx := l)"] nd_ok_refl by auto
      done
  qed
qed

lemma dd_lbody_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and lt: "dl c < length A" and alb: "length A < ms_int_max - 1"
    and vn: "IS_VALID(MsLit_C) u nx" and xl: "xloc u p (ptr_span nx)"
  shows "dd_lbody p nx ∙ u ⦃λr t. sstep u p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧ vb_post F0 A c p nx u r t ∧ (r ≠ Exn (Inl 0) ⟶ nd_ok p c t)⦄"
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
                  vb_post F0 A c p nx u r t ∧ (r ≠ Exn (Inl 0) ⟶ nd_ok p c t)"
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
          apply (intro conjI impI)
             apply (rule typing_keep, assumption, assumption) using dj apply blast
            using solver_rep_frame apply blast
           apply (rule vb_post_frame, assumption+) using dj apply blast
          by (blast intro: nd_ok_frame)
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
            apply (rule runs_to_weaken[OF dd_vbody_nd[OF r1 sl q lt alb _ vv1 vn1 xl1 dj]])
             using la apply (simp add: x_def)
            using xn1 n1 by (auto simp: vb_post_def)
        qed
        done
    qed
    done
qed

lemma dd_pick_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and al: "length A ≤ dl c"
    and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
  shows "dd_pick p nx ∙ u ?⦃λr t. r ≠ Exn 0 ⟶ nd_ok p c t⦄"
proof -
  define c1 where "c1 = c⦇ctr := (ctr c)⦇decisions := decisions (ctr c) + 1⦈⦈"
  let ?t1 = "heap_MsSolver_C_map p (λ_. decisions_C_update (λa. a + 1) (heap_MsSolver_C u p)) u"
  note D = decisions_write[OF rep, folded c1_def]
  have sc: "srch_scal c c1" unfolding c1_def by (simp add: srch_scal_ctr)
  have sl1: "SL F0 A c1" by (rule srch_scal_SL[OF sc _ sl]) (simp add: c1_def)
  have wf1: "solver_wf c1" by (rule SLD(1)[OF sl1])
  have ln: "length (hix c1) = nv c1" "nv c1 ≤ length (act c1)" "length (dec c1) = nv c1" "length (pol c1) = nv c1"
    using solver_wfD(1)[OF wf1] by (simp_all add: W0_def)
  have nvb: "nv c1 < 2^30" using wf_nv_small[OF wf1] by simp
  have nf1: "¬ failed c1" by (rule wf_not_failed[OF wf1])
  have dj: "ptr_span nx ∩ ptr_span p = {}" using xl span_sfp[of p u] by (auto simp: xloc_def)
  have xl1: "xloc ?t1 p (ptr_span nx)" using xloc_frame[OF xl D[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] dj]
    D by simp
  have rn1: "root_ptr_valid (heap_typing ?t1) nx" using rn D by simp
  note P = runs_to_partial_of_runs_to[OF pick_typed_spec[OF D[THEN conjunct1] ln nvb rn1 xl1]]
  have nd1: "nd_eq c c1" by (simp add: c1_def)
  have ndp: "nd_eq c (pick c1 H IX rd sd)" for H IX rd sd
    by (rule nd_eq_trans[OF nd1 nd_eq_steps(3)])
  show ?thesis
    unfolding dd_pick_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF P])
    subgoal for r t2
      using nf1 ndp
      apply (auto simp: pk_post_def SEARCH_FAIL_def SEARCH_TRUE_def)
      apply (all ‹runs_to_vcg›)
      by (auto intro: nd_okI)
    done
qed

lemma dd_tail_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and dlb: "dl c < ms_int_max - 1" and sk: "sk2 cs c" and nd0: "nd_eq cs c"
    and vn: "IS_VALID(MsLit_C) u nx" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
    and nxt: "(heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE ∧ length A ≤ dl c) ∨
              (dl c < length A ∧ lit_of (heap_MsLit_C u nx) = A ! dl c ∧ enq_pre c (A ! dl c))"
  shows "dd_tail p nx ∙ u ?⦃λr t. r ≠ Exn 0 ⟶ nd_ok p cs t⦄"
proof -
  note S = SLD[OF sl] and W = solver_wfD[OF SLD(1)[OF sl]]
  from nxt show ?thesis
  proof (elim disjE conjE)
    assume n2: "heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE" and al: "length A ≤ dl c"
    let ?c1 = "c⦇ctr := (ctr c)⦇decisions := decisions (ctr c) + 1⦈⦈"
    have W0: "W0 c" "W1 c" "W5 c" using W by simp_all
    note PK = runs_to_partial_runs_to_fuse[OF dd_pick_nd[OF rep sl q al rn xl] dd_pick_spec[OF rep sl q al rn xl]]
    show ?thesis
      unfolding dd_tail_fold
      apply runs_to_vcg
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF PK]])
      subgoal premises P for r t2
      proof -
        have L2: "sstep u p (ptr_span nx) t2" "∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x"
          and pk: "r ≠ Exn 0 ⟶ nd_ok p c t2" using P by simp_all
        consider (e0) "r = Exn 0"
          | (e3) "r = Exn 3"
          | (ok) H IX rd sd x sg where "r = Result ()" "solver_rep t2 p (pick ?c1 H IX rd sd)"
              "lit_of (heap_MsLit_C t2 nx) = mk_lit x sg" "x < nv c" "ass c ! x = 2" "dec c ! x ≠ 0"
          using P by blast
        then show ?thesis
        proof cases
          case e0 then show ?thesis by simp
        next
          case e3 then show ?thesis using pk nd_ok_step[OF nd0] by simp
        next
          case (ok H IX rd sd x sg)
          note r = ok(1) and r2 = ok(2) and lx = ok(3)
          have x: "x < nv c" "ass c ! x = 2" "dec c ! x ≠ 0" using ok(4-6) .
          let ?l = "mk_lit x sg" and ?c2 = "pick ?c1 H IX rd sd"
          have xl2: "xloc t2 p (ptr_span nx)" by (rule xloc_step[OF L2(1) xl L2(2)])
          have rn2: "root_ptr_valid (heap_typing t2) nx" by (rule root_ptr_valid_cong[OF rn]) (use L2 in simp)
          have vl: "valid_lit (nv c) ?l" using x(1) lit_ok_mk[of x sg] by (simp add: valid_lit_def lit_ok_def)
          have pre: "enq_pre c ?l" using vl x(2) by (simp add: enq_pre_def assigned_def)
          have uo: "uenq_ok (new_level ?c2) (heap_MsLit_C t2 nx) cref_undef"
            using wf_not_failed[OF S(1)] vl lx L_VAL(3)[OF W0(1,2) vl] x(2) enq_trail_room[OF W0(1,2) pre]
            by (simp add: uenq_ok_def new_level_def pick_def valid_lit_def assigned_def)
          have tl: "length (trail ?c2) < 2^31" using wf_trail_small[OF S(1)] by (simp add: pick_def)
          have lr: "length (rsn ?c2) = nv ?c2" "length (lvl ?c2) = nv ?c2" using W0(1) by (simp_all add: pick_def W0_def)
          have aw: "arena_wf (ar ?c2)" using W0(3) by (simp add: pick_def W5_def)
          have dd: "dl ?c2 < 2^31 - 1" using dlb by (simp add: pick_def dl_def ms_int_max_def)
          have nd2: "nd_eq cs (enq (new_level ?c2) (lit_of (heap_MsLit_C t2 nx)) cref_undef)"
            using nd0 by (simp add: nd_eq_def enq_def new_level_def pick_def)
          note T2 = runs_to_partial_of_runs_to[OF dd_tail2_spec[OF r2 rn2 xl2 tl lr aw dd uo,
                where Q="λr t. r ≠ Exn 0 ⟶ nd_ok p cs t"]]
          show ?thesis
            unfolding r apply simp
            by (rule runs_to_partial_weaken[OF T2]) (use nd2 in ‹auto intro: nd_okI›)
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
    have nd2: "nd_eq cs (enq (new_level c) (lit_of (heap_MsLit_C u nx)) cref_undef)"
      using nd0 by (simp add: nd_eq_def enq_def new_level_def)
    note T2 = runs_to_partial_of_runs_to[OF dd_tail2_spec[OF rep rn xl tl lr aw dd uo,
          where Q="λr t. r ≠ Exn 0 ⟶ nd_ok p cs t"]]
    show ?thesis
      unfolding dd_tail_fold
      apply runs_to_vcg
      subgoal using ne by (simp add: ms_lit_equal'_spec)
      by (rule runs_to_partial_weaken[OF T2]) (use nd2 in ‹auto intro: nd_okI›)
  qed
qed

lemma dd_loop_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "sk2 cs c"
    and nd0: "nd_eq cs c" and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and n2: "heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
  shows "dd_loop p nx ∙ u ?⦃λr t. r ≠ Exn (Inl 0) ⟶ nd_ok p cs t⦄"
proof -
  let ?I = "λr t. lp_inv2 F0 A cs p nx u False r t ∧ (r ≠ Exn (Inl 0) ⟶ nd_ok p cs t)"
  show ?thesis
    unfolding dd_loop_def
    apply (rule runs_to_partial_whileLoop_exn[where I="?I"])
    subgoal using rep sl q sk dlb n2 nd_okI[OF rep nd0] by (auto simp: lp_inv2_def)
    subgoal by simp
    subgoal by simp
    subgoal premises P for r t
    proof -
      have L: "sstep u p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing u x"
        and ndt: "nd_ok p cs t" using P(2) by (simp_all add: lp_inv2_def)
      obtain c' where r': "solver_rep t p c'" and sl': "SL F0 A c'" and q': "qh c' = length (trail c')"
        and sk': "sk2 cs c'" and nt: "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE" and rr: "r = ()"
        using P(2) by (auto simp: lp_inv2_def)
      have nd': "nd_eq cs c'" by (rule nd_ok_rep[OF ndt r'])
      have lt: "dl c' < length A" using P(1) r' SLD(7)[OF sl'] by (simp add: solver_dl_cond)
      have xt: "xloc t p (ptr_span nx)" by (rule xloc_step[OF L(1) xl L(2)])
      have vt: "IS_VALID(MsLit_C) t nx"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rn]] L(2) by simp
      show ?thesis
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF dd_lbody_nd[OF r' sl' q' lt alb vt xt]]])
        subgoal for r2 t2
        proof (elim conjE)
          assume st2: "sstep t p (ptr_span nx) t2" and ty2: "∀x∈ptr_span nx. heap_typing t2 x = heap_typing t x"
            and ex2: "∃c'. solver_rep t2 p c'" and vb: "vb_post F0 A c' p nx t r2 t2"
            and nd2: "r2 ≠ Exn (Inl 0) ⟶ nd_ok p c' t2"
          have L2: "sstep u p (ptr_span nx) t2 ∧ (∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x)"
            by (rule lst_transX[OF L xl st2 ty2])
          have nd2': "r2 ≠ Exn (Inl 0) ⟶ nd_ok p cs t2" using nd2 nd_ok_step[OF nd'] by blast
          show ?thesis
            using vb[unfolded vb_post_def]
          proof (elim disjE conjE exE)
            fix c2 assume "r2 = Result ()" "heap_MsLit_C t2 nx = heap_MsLit_C t nx"
              "solver_rep t2 p c2" "SL F0 A c2" "qh c2 = length (trail c2)" "dl c2 = Suc (dl c')" "skeep c' c2"
            then show ?thesis using L2 ex2 sk2_step[OF sk', of c2 "dl c2"] lt alb nt nd2' by (auto simp: lp_inv2_def)
          next
            assume "r2 = Exn (Inl 0)" then show ?thesis using L2 ex2 by (simp add: lp_inv2_def)
          next
            fix c2 assume "r2 = Exn (Inl 2)" "solver_rep t2 p c2" "srch_false F0 A c2"
            then show ?thesis using L2 ex2 nd2' by (auto simp: lp_inv2_def)
          next
            assume "r2 = Exn (Inr ())" "solver_rep t2 p c'" "lit_of (heap_MsLit_C t2 nx) = A ! dl c'" "enq_pre c' (A ! dl c')"
            then show ?thesis using L2 sl' q' sk' lt alb nd2' by (auto simp: lp_inv2_def)
          qed
        qed
        done
    qed
    done
qed

lemma dd_lit_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "sk2 cs c"
    and nd0: "nd_eq cs c" and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
  shows "dd_lit p ∙ u ?⦃λr t. r ≠ Exn 0 ⟶ nd_ok p cs t⦄"
proof -
  let ?R = "λr t. dec_out2 F0 A cs p r t ∧ (r ≠ Exn 0 ⟶ nd_ok p cs t)"
  have R: "dd_lit p ∙ u ⦃λr t. sstep u p {} t ∧ ?R r t⦄"
    unfolding dd_lit_def
    apply (rule MsLit_C.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d nx vs
    proof -
      have al: "(nx, d) ∈ stack_allocs 1 𝒮 TYPE(MsLit_C) (heap_typing u)" using PA by simp
      show ?thesis
        apply (rule runs_to_weaken[OF lit_stack_wrapV[OF rep al, where Y="{}" and R="?R"]])
          defer
          apply (blast intro: dec_out2_frame nd_ok_frame)
         apply (auto simp: dec_out2_def)[1]
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p c" and rv1: "root_ptr_valid (heap_typing s1) nx"
            and lo1: "sloc s1 p (ptr_span nx)" and hv: "heap_MsLit_C s1 nx = MsLit_C 0xFFFFFFFE" using P PA by simp_all
          have xl1: "xloc s1 p (ptr_span nx)" using lo1 by (simp add: xloc_def sloc_def)
          note LP = runs_to_partial_runs_to_fuse[OF dd_loop_nd[OF r1 sl q sk nd0 dlb alb hv rv1 xl1]
                      dd_loop_spec2[OF r1 sl q sk dlb alb hv rv1 xl1]]
          have TL: "dd_tail p nx ∙ t ⦃λr t'. sstep s1 p (ptr_span nx) t' ∧ (∀x∈ptr_span nx. heap_typing t' x = heap_typing s1 x) ∧
                       (∃c'. solver_rep t' p c') ∧ ?R r t'⦄"
            if L: "sstep s1 p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x"
              and c': "solver_rep t p c'" "SL F0 A c'" "qh c' = length (trail c')" "sk2 cs c'" "dl c' < ms_int_max - 1"
              and nd': "nd_eq cs c'"
              and nxt: "(heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE ∧ length A ≤ dl c') ∨
                (dl c' < length A ∧ lit_of (heap_MsLit_C t nx) = A ! dl c' ∧ enq_pre c' (A ! dl c'))"
            for t c'
          proof -
            have xt: "xloc t p (ptr_span nx)" by (rule xloc_step[OF L(1) xl1 L(2)])
            have rt: "root_ptr_valid (heap_typing t) nx" by (rule root_ptr_valid_cong[OF rv1]) (use L in simp)
            have vt: "IS_VALID(MsLit_C) t nx" by (rule core.root_ptr_valid_ptr_valid[OF rt])
            note T = runs_to_partial_runs_to_fuse[OF dd_tail_nd[OF c'(1-3) c'(5) c'(4) nd' vt rt xt nxt]
                       dd_tail_spec2[OF c'(1-3) c'(5) c'(4) vt rt xt nxt]]
            show ?thesis
              apply (rule runs_to_weaken[OF T])
              subgoal for r t'
                using lst_transX[OF L xl1, of t'] by (auto simp: dec_out2_def)
              done
          qed
          show ?thesis
            apply runs_to_vcg
            subgoal by (rule solver_rep_valid[OF r1])
            apply (rule runs_to_weaken[OF LP])
            subgoal premises PP for r t
            proof -
              have ndt: "r ≠ Exn (Inl 0) ⟶ nd_ok p cs t"
                and L: "sstep s1 p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x"
                and ex: "∃c'. solver_rep t p c'" using PP by (simp_all add: lp_inv2_def)
              from PP[THEN conjunct2, unfolded lp_inv2_def, THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
              proof (elim disjE conjE exE)
                fix c' assume r: "r = Result ()" and C: "solver_rep t p c'" "SL F0 A c'"
                  "qh c' = length (trail c')" "sk2 cs c'" "dl c' < ms_int_max - 1"
                  and n: "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE" and al': "True ⟶ length A ≤ dl c'"
                have nd': "nd_eq cs c'" using ndt r nd_ok_rep[OF _ C(1)] by simp
                show ?thesis unfolding r using TL[OF L C nd'] n al' by simp
              next
                assume r: "r = Exn (Inl 0)"
                show ?thesis using L ex r by (simp add: dec_out2_def)
              next
                fix c' assume r: "r = Exn (Inl 2)" and C: "solver_rep t p c'" "srch_false F0 A c'"
                show ?thesis using L ex r C ndt by (auto simp: dec_out2_def dec_res2_def dec_res_def)
              next
                fix c' assume r: "r = Exn (Inr ())" and C: "solver_rep t p c'" "SL F0 A c'"
                  "qh c' = length (trail c')" "sk2 cs c'" "dl c' < ms_int_max - 1"
                  and nx': "dl c' < length A" "lit_of (heap_MsLit_C t nx) = A ! dl c'" "enq_pre c' (A ! dl c')"
                have nd': "nd_eq cs c'" using ndt r nd_ok_rep[OF _ C(1)] by simp
                show ?thesis unfolding r using TL[OF L C nd'] nx' by simp
              qed
            qed
            done
        qed
        done
    qed
    done
  show ?thesis by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF R]]) auto
qed

lemma dd_rest_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "sk2 cs c"
    and nd0: "nd_eq cs c" and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and nh: "coll_hook (hooks cs) = 0"
  shows "dd_rest p ∙ u ?⦃λr t. r ≠ Exn 0 ⟶ nd_ok p cs t⦄"
proof -
  have nhc: "coll_hook (hooks c) = 0" using nh sk by (simp add: sk2_def skeep_def)
  have wf: "solver_wf c" by (rule SLD(1)[OF sl])
  note RD0 = red_hyp_holds[of F0 A p, unfolded red_hyp_def, rule_format, OF rep sl q nhc]
  note RD = runs_to_partial_runs_to_fuse[OF ms_solver_reduce_db'_nd[OF rep wf nhc] RD0]
  show ?thesis
    unfolding dd_rest_def
    supply ms_real_from_size'_spec[THEN iffD2, OF allI, THEN runs_to_partial_of_runs_to, runs_to_vcg]
      ms_real_sub'_spec[THEN iffD2, OF allI, THEN runs_to_partial_of_runs_to, runs_to_vcg]
      ms_real_ge'_spec[THEN iffD2, OF allI, THEN runs_to_partial_of_runs_to, runs_to_vcg]
    apply runs_to_vcg
    subgoal
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF RD]])
      subgoal premises PP for r t
      proof -
        consider (r0) "r = Result 0"
          | (r1) c' where "r = Result 1" "solver_rep t p c'" "maint4 c c'" "skeep c c'" "tlim c' = tlim c" "ok c'"
          using PP by blast
        then show ?thesis
        proof cases
          case r0
          show ?thesis unfolding r0 by (simp; runs_to_vcg; simp add: SEARCH_FAIL_def)
        next
          case (r1 c')
          note r = r1(1)
          have C: "solver_rep t p c'" "maint4 c c'" "skeep c c'" "tlim c' = tlim c" "ok c'" using r1(2-6) .
          have "nd_ok p c t" using PP r by simp
          then have nd': "nd_eq cs c'" using nd_ok_rep[OF _ C(1)] nd_ok_step[OF nd0] by blast
          have M: "SL F0 A c' ∧ qh c' = length (trail c')" by (rule srch_maint(1)[OF maint4_ok C(2) sl q C(5)])
          have d': "dl c' < ms_int_max - 1" using dlb C(4) by (simp add: dl_def)
          show ?thesis
            unfolding r apply simp apply runs_to_vcg
            by (rule dd_lit_nd[OF C(1) M[THEN conjunct1] M[THEN conjunct2] sk2_tl[OF sk C(3) C(4)] nd' d' alb])
        qed
      qed
      done
    by (rule dd_lit_nd[OF rep sl q sk nd0 dlb alb])
qed

lemma dd_simp_nd:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and t0: "tlim cs = []"
    and nh: "coll_hook (hooks cs) = 0"
  shows "dd_simp p ∙ s ?⦃λr t. r ≠ Exn 0 ⟶ nd_ok p cs t⦄"
proof -
  have wf: "solver_wf cs" by (rule SLD(1)[OF sl])
  let ?R = "λr t. (r ≠ Exn (0::int) ⟶ nd_ok p cs t)"
  have R: "dd_simp p ∙ s ⦃λr t. sstep s p {} t ∧ ?R r t⦄"
    unfolding dd_simp_def
    apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d cp vs
    proof -
      have al: "(cp, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
      show ?thesis
        apply (rule runs_to_weaken[OF w8_stack_wrapV[OF rep al, where Y="{}" and R="?R"]])
          defer
          apply (blast intro: nd_ok_frame)
         apply blast
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" and v1: "IS_VALID(8 word) s1 cp" and rv1: "root_ptr_valid (heap_typing s1) cp"
            and lo1: "sloc s1 p (ptr_span cp)" using P by simp_all
          note S0 = simp_hyp_holds[of F0 A p, unfolded simp_hyp_def, rule_format, OF r1 sl q t0 nh lo1 v1]
          note S = runs_to_partial_runs_to_fuse[OF runs_to_partial_of_runs_to[OF ms_solver_simplify'_nd[OF r1 wf lo1 v1 nh]] S0]
          show ?thesis
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF S])
            subgoal premises PP for r t
            proof -
              have ty: "∀x∈ptr_span cp. heap_typing t x = heap_typing s1 x"
                and ex: "∃c'. solver_rep t p c'" and nd: "r = Result 1 ⟶ nd_ok p cs t" using PP by simp_all
              have vt: "IS_VALID(8 word) t cp"
                using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv1]] ty by simp
              show ?thesis
              proof (cases "r = Result 0")
                case True
                then show ?thesis using PP ex by (simp; runs_to_vcg; simp add: SEARCH_FAIL_def)
              next
                case False
                then have r: "r = Result 1" using PP by auto
                show ?thesis
                  unfolding r apply simp apply runs_to_vcg
                  using PP vt ex nd r by (auto simp: SEARCH_FALSE_def)
              qed
            qed
            done
        qed
        done
    qed
    done
  show ?thesis by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF R]]) auto
qed

lemma search_decide'_nd:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and dlb: "dl cs < ms_int_max - 1" and alb: "length A < ms_int_max - 1" and nh: "coll_hook (hooks cs) = 0"
  shows "search_decide' p ∙ s ?⦃λr t. r ≠ Result 0 ⟶ nd_ok p cs t⦄"
proof -
  have dlu: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = dl cs"
    by (rule solver_dl_cond(2)[OF rep])
  show ?thesis
    unfolding dd_fold
    apply runs_to_vcg
    defer
    subgoal
      by (rule runs_to_partial_weaken[OF dd_rest_nd[OF rep sl q sk2_refl nd_eq_refl dlb alb nh]]) auto
    subgoal premises P
    proof -
      have t0: "tlim cs = []" using P dlu by (simp add: dl_def unat_eq_zero)
      note DS = runs_to_partial_runs_to_fuse[OF dd_simp_nd[OF rep sl q t0 nh]
                  dd_simp_spec2[OF rep sl q t0 nh maint4_ok simp_hyp_holds]]
      show ?thesis
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF DS]])
        subgoal premises PP for r t
        proof -
          from PP[THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
          proof (elim disjE conjE exE)
            fix c' assume r: "r = Result ()" and C: "solver_rep t p c'" "SL F0 A c'" "qh c' = length (trail c')"
              "sk2 cs c'" "tlim c' = []"
            have "nd_ok p cs t" using PP r by simp
            from nd_ok_rep[OF this C(1)] have nd': "nd_eq cs c'" .
            have d': "dl c' < ms_int_max - 1" using C(5) by (simp add: dl_def ms_int_max_def)
            show ?thesis
              unfolding r apply simp
              by (rule runs_to_partial_weaken[OF dd_rest_nd[OF C(1-4) nd' d' alb nh]]) auto
          next
            assume "r = Exn 0" then show ?thesis by simp
          next
            fix c' assume "r = Exn 2" then show ?thesis using PP by simp
          qed
        qed
        done
    qed
    done
qed

lemma search_stop'_nd:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
  shows "search_stop' p ∙ s ?⦃λr t. r ≠ Result 0 ⟶ nd_ok p cs t⦄"
proof -
  have vs: "IS_VALID(MsReal_C) s (spe p)" by (rule solver_spe_valid[OF solver_rep_valid[OF rep]])
  show ?thesis
    unfolding search_stop'_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF pe_spec[OF rep vs]]])
    subgoal for r t
    proof (elim disjE conjE exE)
      assume "r = Result 0" then show ?thesis by runs_to_vcg (simp add: SEARCH_FAIL_def)
    next
      fix w assume r: "r = Result 1" and t: "t = heap_MsReal_C_update (λh. h(spe p := w)) s"
      let ?c = "cs⦇cfg := (cfg cs)⦇progress_estimate := MsReal_C.bits_C w⦈⦈"
      have S: "solver_rep t p ?c" using solver_rep_spe_write[OF rep, of w] t by simp
      have sc: "srch_scal cs ?c" unfolding srch_scal_def
        by (intro conjI exI[of _ "ctr cs"] exI[of _ "(cfg cs)⦇progress_estimate := MsReal_C.bits_C w⦈"]
            exI[of _ "confl cs"] exI[of _ "model cs"]) simp_all
      have sl1: "SL F0 A ?c" by (rule srch_scal_SL[OF sc _ sl]) simp
      note W = solver_wfD[OF SLD(1)[OF sl1]]
      note P = cu_pre_W012[OF W(1-3)]
      have nd1: "nd_eq cs ?c" by simp
      have ndc: "nd_eq cs (cancel ?c 0 H IX)" for H IX by (rule nd_eq_trans[OF nd1 nd_eq_steps(4)])
      show ?thesis
        unfolding r t[symmetric]
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_solver_cancel_until'_spec[OF S _ P(7,1-6)]]])
         apply simp
        using S P(8) nd1 ndc
        by (auto simp: SEARCH_UNDEF_def SEARCH_FAIL_def split: if_splits intro: nd_okI)
    qed
    done
qed

section ‹‹search_conflict››

lemma sc_rs_nd:
  assumes rep: "solver_rep u p c1" and ir: "irep u lvp Kl" and ls: "lsep u p lvp" and kn: "Kl ≠ []"
    and vr: "IS_VALID(32 word) u rp" and rv: "root_ptr_valid (heap_typing u) rp" and xr: "xloc u p (ptr_span rp)"
    and dj: "ptr_span rp ∩ int.fp u lvp = {}" and r0: "heap_w32 u rp = 0xFFFFFFFF"
    and cp: "0 < learntsize_adjust_cnt (ctr c1)"
    and U: "length Kl = 1 ⟹ SL F0 A (enq c1 (hd Kl) cref_undef)"
    and Lg: "length Kl ≠ 1 ⟹ 2 ≤ length Kl ∧ arena_wf (ar c1) ∧
              (∀A' r. Search_Steps.alloc_ok (ar c1) A' r Kl ⟶ attach_pre (srch_push c1 A' r) r) ∧
              (∀A'' ci. Search_Steps.alloc_ok (ar c1) (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))) Kl ⟶
                        act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ⟶
                        SL F0 A (enq (lg_state c1 Kl A'' ci) (hd Kl) (of_nat (length (a_slots (ar c1))))))"
  shows "sc_rs p lvp rp ∙ u ?⦃λr t. r = Result 1 ⟶ nd_ok p c1 t⦄"
proof -
  note R = irep_rep[OF ir]
  have cok: "- (2^31) < learntsize_adjust_cnt (ctr c1)" using cp by simp
  have lenK: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) = length Kl" using int.rep_len[OF R] by simp
  show ?thesis
  proof (cases "length Kl = 1")
    case True
    have sz1: "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) = 1" using lenK True by (simp add: unat_eq_1)
    have sl: "SL F0 A (enq c1 (hd Kl) 0xFFFFFFFF)" using U[OF True] by (simp add: cref_undef_def)
    note E = SL_enq_pre[OF sl]
    have ndu: "nd_eq c1 (enq c1 (hd Kl) 0xFFFFFFFF)" by simp
    show ?thesis
      unfolding sc_rs_def sc_long_def
      apply runs_to_vcg
      using sz1 apply simp_all
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sc_enq_spec[OF rep ir kn vr r0 E sl cok]]])
      using nd_eq_trans[OF ndu nd_eq_sc_eff]
      by (auto intro: nd_okI)
  next
    case False
    obtain two: "2 ≤ length Kl" and aw: "arena_wf (ar c1)"
      and ap: "⋀A' r. Search_Steps.alloc_ok (ar c1) A' r Kl ⟹ attach_pre (srch_push c1 A' r) r"
      and sls: "⋀A'' ci. Search_Steps.alloc_ok (ar c1) (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))) Kl ⟹
                        act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ⟹
                        SL F0 A (enq (lg_state c1 Kl A'' ci) (hd Kl) (of_nat (length (a_slots (ar c1)))))"
      using Lg[OF False] by blast
    show ?thesis
      unfolding sc_rs_def
      apply runs_to_vcg
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sc_long_spec[OF rep ir two vr rv xr aw]]])
      subgoal using ap by blast
      subgoal for r1 t1
      proof (elim conjE disjE)
        assume "r1 = Exn 0" then show ?thesis by simp
      next
        assume st1: "sstep u p (ptr_span rp) t1" and ty1: "∀x∈ptr_span rp. heap_typing t1 x = heap_typing u x"
          and rr: "r1 = Result ()" and hv: "heap_w32 t1 rp = of_nat (length (a_slots (ar c1)))"
          and okA: "Arena.alloc_ok (ar c1) Kl True"
          and EX: "∃A'' ci. act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ∧ solver_rep t1 p (lg_state c1 Kl A'' ci)"
        obtain A'' ci where ae: "act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A''"
          and r1: "solver_rep t1 p (lg_state c1 Kl A'' ci)" using EX by blast
        let ?l = "lg_state c1 Kl A'' ci" and ?r = "of_nat (length (a_slots (ar c1))) :: 32 word"
        note sl = sls[OF srch_alloc_aalloc[OF aw okA] ae, of ci]
        note E = SL_enq_pre[OF sl]
        note SA = sstep_astep[OF rep ir ls st1 dj]
        have vr1: "IS_VALID(32 word) t1 rp"
          using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv]] ty1 by simp
        have ck: "- (2^31) < learntsize_adjust_cnt (ctr ?l)"
          using lg_state_sel(3)[of c1 Kl A'' ci "hd Kl" ?r] cok by (simp add: enq_def)
        have ndl: "nd_eq c1 (enq ?l (hd Kl) ?r)"
          by (rule nd_eq_trans[OF nd_eq_lg_state nd_eq_steps(1)])
        show ?thesis
          unfolding rr apply simp
          apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sc_enq_spec[OF r1 SA[THEN conjunct1] kn vr1 hv E sl ck]]])
          using ndl nd_eq_sc_eff nd_eq_trans by (auto intro: nd_okI)
      qed
      done
  qed
qed

lemma sc_bj_nd:
  assumes rep: "solver_rep s1 p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs" and d: "0 < dl cs"
    and ir: "irep s1 lvp []" and ls: "lsep s1 p lvp" and xs: "xsep s1 p lvp (ptr_span bj)"
    and vb: "IS_VALID(MsIntSlot_C) s1 bj" and rvb: "root_ptr_valid (heap_typing s1) bj"
    and cp: "0 < learntsize_adjust_cnt (ctr cs)"
  shows "sc_bj p cr lvp bj ∙ s1 ⦃λr t. (∀x∈ptr_span bj. heap_typing t x = heap_typing s1 x) ∧
     astep s1 p lvp (ptr_span bj ∪ {}) t ∧ Analyze3.aok t p lvp ∧ (r = Result 1 ⟶ nd_ok p cs t)⦄"
proof -
  have lk1: "lvok s1 p lvp" by (rule lvokI[OF ir ls])
  have xs': "xsep s1 p lvp (ptr_span (nxp bj))" unfolding nxp_span by (rule xs)
  have bv: "IS_VALID(32 word) s1 (PTR_COERCE(32 signed word → 32 word) (nxp bj))" using slot_val_valid[OF vb] by simp
  show ?thesis
    unfolding sc_bj_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_analyze'_CMT[OF rep cm d ir ls xs' bv]])
    subgoal for r t
      unfolding nxp_span
    proof (elim conjE disjE exE)
      assume st: "astep s1 p lvp (ptr_span bj) t" and ty: "∀x∈ptr_span bj. heap_typing t x = heap_typing s1 x"
        and r: "r = Result 0" and dd: "Dead t p"
      have ao: "Analyze3.aok t p lvp" by (rule dead_lvok_aok[OF dd astep_lvok[OF st lk1]])
      show ?thesis unfolding r apply simp apply runs_to_vcg using ty st ao by (simp add: SEARCH_FAIL_def)
    next
      fix Kl bjl ca
      assume st: "astep s1 p lvp (ptr_span bj) t" and ty: "∀x∈ptr_span bj. heap_typing t x = heap_typing s1 x"
        and r: "r = Result 1" and lo: "learn_ok cs Kl bjl" and fr: "ana_frame cs ca" and w9: "W9 ca"
        and rt: "solver_rep t p ca" and irt: "irep t lvp Kl" and lst: "lsep t p lvp"
        and bjv: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (nxp bj))) = int bjl"
        and w7: "wf_except_W7 ca"
      have nda: "nd_eq cs ca" by (rule nd_eq_ana_frame[OF fr])
      have xst: "xsep t p lvp (ptr_span bj)" by (rule xsep_keep[OF st xs ty])
      have xlt: "xloc t p (ptr_span bj)" by (rule xsep_xloc[OF xst])
      have rvt: "root_ptr_valid (heap_typing t) bj" using root_ptr_valid_cong[OF rvb] ty by simp
      have vbt: "IS_VALID(MsIntSlot_C) t bj" by (rule core.root_ptr_valid_ptr_valid[OF rvt])
      have lev: "nxv t bj = int bjl" using bjv by (simp add: nxv_heap)
      have W: "W0 ca" "W1 ca" "W2 ca" using w7 by (simp_all add: wf_except_W7_def)
      note P = cu_pre_W012[OF W]
      have bjd: "bjl < dl cs" using lo by (simp add: learn_ok_def)
      have dla: "dl ca = dl cs" using fr by (simp add: ana_frame_def dl_def)
      have dlb: "dl ca ≤ ms_int_max - 1" using W(1) by (simp add: W0_def)
      have lb: "int bjl < 2^31" using bjd dla dlb by (simp add: ms_int_max_def)
      note CU = ms_solver_cancel_until'_spec[OF rt lb P(7,1-6)]
      show ?thesis
        unfolding r apply simp
        apply runs_to_vcg
        subgoal by (rule vbt)
        apply (simp only: lev)
        apply (rule runs_to_weaken[OF CU])
        subgoal for r2 t2
        proof (elim conjE)
          assume st2: "sstep t p {} t2" and C: "if failed ca ∨ int bjl < 0 then r2 = Result 0 ∧ Dead t2 p
              else if dl ca ≤ nat (int bjl) then r2 = Result 1 ∧ t2 = t
              else (r2 = Result 1 ∧ (∃H IX. cancel_heap ca (nat (int bjl)) H IX ∧ solver_rep t2 p (cancel ca (nat (int bjl)) H IX))) ∨
                   (r2 = Result 0 ∧ Dead t2 p)"
          have ty2: "∀x∈ptr_span bj. heap_typing t2 x = heap_typing s1 x" using sstep_xloc_ty[OF st2 xlt] ty by simp
          note SA = sstep_astep[OF rt irt lst st2]
          have C': "(r2 = Result 1 ∧ (∃H IX. cancel_heap ca bjl H IX ∧ solver_rep t2 p (cancel ca bjl H IX))) ∨
                    (r2 = Result 0 ∧ Dead t2 p)" using C P(8) bjd dla by (auto split: if_splits)
          from C' show ?thesis
          proof (elim disjE conjE exE)
            assume r2: "r2 = Result 0" and dd2: "Dead t2 p"
            have ir2: "irep t2 lvp Kl" and ls2: "lsep t2 p lvp" and a2: "astep t p lvp {} t2" using SA by simp_all
            have a02: "astep s1 p lvp (ptr_span bj) t2" by (rule astep_trans_x[OF st a2 _ xst]) simp
            have ao2: "Analyze3.aok t2 p lvp" by (rule dead_lvok_aok[OF dd2 lvokI[OF ir2 ls2]])
            show ?thesis unfolding r2 apply simp apply runs_to_vcg using ty2 a02 ao2 by (simp add: SEARCH_FAIL_def)
          next
            fix H IX assume r2: "r2 = Result 1" and hp: "cancel_heap ca bjl H IX"
              and rc: "solver_rep t2 p (cancel ca bjl H IX)"
            let ?c1 = "cancel ca bjl H IX"
            have ndc: "nd_eq cs ?c1" by (rule nd_eq_trans[OF nda nd_eq_steps(4)])
            note LB = learn_branch_facts[OF cm pf fr w9 lo hp]
            have ir2: "irep t2 lvp Kl" and ls2: "lsep t2 p lvp" and a2: "astep t p lvp {} t2" using SA by simp_all
            have xst2: "xsep t2 p lvp (ptr_span bj)" using xsep_step[OF a2 xst] by blast
            have cp1: "0 < learntsize_adjust_cnt (ctr ?c1)" using LB(7) cp by simp
            show ?thesis
              unfolding r2 apply simp
              apply runs_to_vcg
              subgoal premises PA for d rp
              proof -
                have al: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing t2)" using PA by simp
                let ?R = "λr t. (∃c'. solver_rep t p c') ∧ (r = Result (1::int) ⟶ nd_ok p cs t)"
                have sfs: "ptr_span rp ⊆ stack_free (heap_typing t2)" using stack_alloc_facts(2)[OF al] by blast
                have djl: "ptr_span rp ∩ int.fp t2 lvp = {}" using ls2 sfs by (auto simp: lsep_def)
                show ?thesis
                  unfolding One_nat_def[symmetric]
                  apply (rule runs_to_weaken[OF w32_stack_wrapH[OF rc al, where Y="{}" and R="?R"]])
                    defer
                    subgoal for r3 t3
                      using solver_rep_frame[of t3 p _ "ptr_span rp" "heap_w32.stack_ptr_release 1 rp t3"]
                            nd_ok_frame[of p cs t3 "ptr_span rp" "heap_w32.stack_ptr_release 1 rp t3"] by blast
                   prefer 2
                  subgoal premises B for s3
                  proof -
                    have r3: "solver_rep s3 p ?c1" and v3: "IS_VALID(32 word) s3 rp"
                      and rv3: "root_ptr_valid (heap_typing s3) rp" and sl3: "sloc s3 p (ptr_span rp)"
                      and fr3: "lframe (ptr_span rp) t2 s3" and hv3: "heap_w32 s3 rp = 0xFFFFFFFF" using B by simp_all
                    note I3 = irep_frame[OF ir2 fr3 djl]
                    have ty3: "∀x∈int.fp t2 lvp. heap_typing s3 x = heap_typing t2 x"
                      using lframe_typing_out[OF fr3] djl by blast
                    have ls3: "lsep s3 p lvp"
                    proof -
                      have "x ∉ stack_free (heap_typing s3)" if x: "x ∈ int.fp s3 lvp" for x
                      proof
                        assume "x ∈ stack_free (heap_typing s3)"
                        then have "x ∈ stack_free (heap_typing t2)"
                          using stack_free_pt[of x "heap_typing s3" "heap_typing t2"] ty3 x I3 by simp
                        then show False using ls2 x I3 by (auto simp: lsep_def)
                      qed
                      moreover have "int.fp s3 lvp ∩ sfp s3 p = {}"
                        using ls2 I3 solver_rep_frame[OF rc fr3] B by (auto simp: lsep_def)
                      ultimately show ?thesis by (auto simp: lsep_def)
                    qed
                    have xr3: "xloc s3 p (ptr_span rp)" using sl3 by (simp add: xloc_def sloc_def)
                    have dj3: "ptr_span rp ∩ int.fp s3 lvp = {}" using djl I3 by simp
                    note RS = runs_to_partial_runs_to_fuse[OF
                      sc_rs_nd[OF r3 I3[THEN conjunct1] ls3 LB(1) v3 rv3 xr3 dj3 hv3 cp1 LB(3) LB(4)]
                      sc_rs_spec[OF r3 I3[THEN conjunct1] ls3 LB(1) v3 rv3 xr3 dj3 hv3 cp1 LB(3) LB(4)]]
                    show ?thesis
                      by (rule runs_to_weaken[OF RS]) (use nd_ok_step[OF ndc] in auto)
                  qed
                  subgoal premises Q for r3 t3
                  proof -
                    let ?t4 = "heap_w32.stack_ptr_release 1 rp t3"
                    have st4: "sstep t2 p {} ?t4" and R4: "?R r3 ?t4" using Q by simp_all
                    have rv: "∀i<1. root_ptr_valid (heap_typing t3) (rp +⇩p int i)" using Q by simp
                    have ty4: "∀x∈ptr_span bj. heap_typing ?t4 x = heap_typing s1 x"
                      using sstep_xloc_ty[OF st4 xsep_xloc[OF xst2]] ty2 by simp
                    note SA4 = sstep_astep[OF rc ir2 ls2 st4]
                    have a04: "astep s1 p lvp (ptr_span bj) ?t4"
                      by (rule astep_trans_x[OF st astep_trans[OF a2 SA4[THEN conjunct2, THEN conjunct2, THEN conjunct2]] _ xst]) simp_all
                    have ao: "Analyze3.aok ?t4 p lvp" using R4 SA4 by (auto simp: Analyze3.aok_def)
                    show ?thesis using rv ty4 a04 ao R4 by simp
                  qed
                  done
              qed
              done
          qed
        qed
        done
    qed
    done
qed

lemma search_conflict'_nd:
  assumes rep: "solver_rep s p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs"
    and ir: "irep s lvp L" and ls: "lsep s p lvp" and cp: "0 < learntsize_adjust_cnt (ctr cs)"
  shows "search_conflict' p cr lvp ∙ s ?⦃λr t. r ≠ Result 0 ⟶ nd_ok p cs t⦄"
proof (cases "dl cs = 0")
  case True
  show ?thesis
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF search_conflict'_root[OF rep cm pf True]]])
       (use nd_ok_refl[OF rep] in auto)
next
  case False
  then have d: "0 < dl cs" by simp
  have tl0: "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) ≠ 0"
    using solver_dl_cond(2)[OF rep] d by (auto simp: unat_eq_zero)
  let ?t0 = "heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. 0) (h lvp))) s"
  note LR = learned_reset[OF rep ir ls]
  have r0: "solver_rep ?t0 p cs" and ir0: "irep ?t0 lvp []" and ls0: "lsep ?t0 p lvp" and a0: "astep s p lvp {} ?t0"
    using LR by simp_all
  have ao0: "Analyze3.aok ?t0 p lvp" using r0 ir0 ls0 by (auto simp: Analyze3.aok_def)
  have T: "search_conflict' p cr lvp ∙ s ⦃λr t. astep s p lvp {} t ∧ Analyze3.aok t p lvp ∧ (r = Result 1 ⟶ nd_ok p cs t)⦄"
    unfolding sc_fold
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using tl0 by simp
    subgoal using tl0 by simp
    subgoal using int.rep_valid[OF irep_rep[OF ir]] .
    subgoal premises PA for d0 bj vs
    proof -
      have al: "(bj, d0) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing ?t0)" using PA by simp
      note sfa = stack_alloc_facts[OF al]
      let ?s1 = "heap_MsIntSlot_C.stack_ptr_acquire 1 vs bj d0 ?t0"
      note AQ = slot_stack_acquire[OF al, of vs]
      have sfs: "ptr_span bj ⊆ stack_free (heap_typing ?t0)" using sfa(2) by blast
      have dj0: "ptr_span bj ∩ afp ?t0 p lvp = {}"
        using solver_rep_stack_disj[OF r0] sfs ls0 by (auto simp: afp_def lsep_def)
      have dj1: "ptr_span bj ∩ sfp ?t0 p = {}" "ptr_span bj ∩ int.fp ?t0 lvp = {}" using dj0 by (auto simp: afp_def)
      note R1 = solver_rep_frame[OF r0 AQ[THEN conjunct1] dj1(1)]
      note I1 = irep_frame[OF ir0 AQ[THEN conjunct1] dj1(2)]
      have rv1: "root_ptr_valid (heap_typing ?s1) bj" using sfa(3) AQ by simp
      have vb1: "IS_VALID(MsIntSlot_C) ?s1 bj" by (rule core.root_ptr_valid_ptr_valid[OF rv1])
      show ?thesis
        unfolding One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF cell_wrapA[OF ao0 sfs sfa(3) _ AQ[THEN conjunct1] AQ[THEN conjunct2],
                 where Y="{}" and R="λr t. Analyze3.aok t p lvp ∧ (r = Result (1::int) ⟶ nd_ok p cs t)" and F="λr. False"
                   and relf="heap_MsIntSlot_C.stack_ptr_release 1 bj"]])
        subgoal by simp
        subgoal for u using slot_stack_release_local[OF al, of u] by simp
        subgoal premises B
        proof -
          have ls1: "lsep ?s1 p lvp" using B(1) by (auto simp: Analyze3.aok_def)
          show ?thesis
            by (rule runs_to_weaken[OF sc_bj_nd[OF R1[THEN conjunct1] cm pf d I1[THEN conjunct1] ls1 B(3) vb1 rv1 cp]]) auto
        qed
        subgoal for r t by (meson Analyze3.aok_frame nd_ok_afp_frame)
        subgoal for r t using astep_trans[OF a0] by auto
        done
    qed
    done
  note T2 = search_conflict'_learn[OF rep cm pf d ir ls cp]
  show ?thesis
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF
          runs_to_partial_runs_to_fuse[OF runs_to_partial_of_runs_to[OF T] T2]]])
       (auto simp: conf_R_def)
qed

section ‹‹ms_solver_search››

lemma sr_cstep_nd:
  assumes rep: "solver_rep t1 p c1" and cm: "CM c1 cr qc" and pf: "PF F0 A c1"
    and ir: "irep t1 lvp L" and ls: "lsep t1 p lvp" and cp: "0 < learntsize_adjust_cnt (ctr c1)"
    and xc: "xsep t1 p lvp (ptr_span cf)" and hc: "heap_w32 t1 cf = cr" and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "sr_cstep p cc cf lvp ∙ t1 ?⦃λr t. ∀cc' st. r = Result (cc', st) ⟶ st ≠ 0 ⟶ nd_ok p c1 t⦄"
proof -
  let ?c2 = "c1⦇ctr := (ctr c1)⦇conflicts := conflicts (ctr c1) + 1⦈⦈"
  let ?t2 = "heap_MsSolver_C_map p (λ_. conflicts_C_update (λa. a + 1) (heap_MsSolver_C t1 p)) t1"
  note W = conflicts_write[OF rep]
  have r2: "solver_rep ?t2 p ?c2" and st2: "sstep t1 p {} ?t2" using W by simp_all
  note SA = sstep_astep[OF rep ir ls st2]
  have ir2: "irep ?t2 lvp L" and ls2: "lsep ?t2 p lvp" using SA by simp_all
  have sc: "srch_scal c1 ?c2" by (simp add: srch_scal_ctr)
  have cm2: "CM ?c2 cr qc" using srch_scal_CM[OF sc] cm by simp
  have pf2: "PF F0 A ?c2" using srch_scal_PF[OF sc] pf by simp
  have cp2: "0 < learntsize_adjust_cnt (ctr ?c2)" using cp by simp
  have nd12: "nd_eq c1 ?c2" by simp
  show ?thesis
    unfolding sr_cstep_def
    apply runs_to_vcg
    apply (simp only: hc)
    apply (rule runs_to_partial_weaken[OF search_conflict'_nd[OF r2 cm2 pf2 ir2 ls2 cp2]])
    apply runs_to_vcg
    using nd_ok_step[OF nd12] by auto
qed

lemma sr_dstep_nd:
  assumes rep: "solver_rep t1 p c1" and sl: "SL F0 A c1" and q: "qh c1 = length (trail c1)"
    and dlb: "dl c1 < ms_int_max - 1" and alb: "length A < ms_int_max - 1" and nh: "coll_hook (hooks c1) = 0"
  shows "sr_dstep p lim cc ∙ t1 ?⦃λr t. ∀cc' st. r = Result (cc', st) ⟶ st ≠ 0 ⟶ nd_ok p c1 t⦄"
proof -
  have hk: "hook_ok c1" by (rule SL_hook_ok[OF sl])
  note WB = runs_to_partial_of_runs_to[OF ms_solver_within_budget'_spec[OF rep hk]]
  note ST = search_stop'_nd[OF rep sl q]
  note DC = search_decide'_nd[OF rep sl q dlb alb nh]
  show ?thesis
    unfolding sr_dstep_def
    supply runs_to_partial_weaken[OF WB, runs_to_vcg]
      runs_to_partial_weaken[OF ST, runs_to_vcg]
      runs_to_partial_weaken[OF DC, runs_to_vcg]
    by runs_to_vcg
qed

lemma sr_disp_nd:
  assumes nd: "st ≠ 0 ⟹ nd_ok p c0 t"
    and ao: "Analyze3.aok t p lvp" and xo: "xsep t p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) t out"
  shows "sr_disp lvp out st cc' ∙ t ?⦃λr u. (∀cc''. r = Result cc'' ⟶ nd_ok p c0 u) ∧
     (r = Exn (Inl 1) ⟶ nd_ok p c0 u)⦄"
proof -
  obtain c L where rep: "solver_rep t p c" and ir: "irep t lvp L" and ls: "lsep t p lvp"
    using ao by (auto simp: Analyze3.aok_def)
  have F: "search_finish' lvp v out ∙ t ?⦃λr u. nd_ok p c0 u⦄" if s0: "st ≠ 0" for v
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF search_finish'_spec[OF rep ir ls xo vo, of v]]])
    using nd_ok_rep[OF nd[OF s0] rep] by (auto intro: nd_okI)
  show ?thesis
    unfolding sr_disp_def
    supply runs_to_partial_weaken[OF F, runs_to_vcg]
    using nd by runs_to_vcg (auto simp: SEARCH_FAIL_def SEARCH_UNDEF_def SEARCH_FALSE_def SEARCH_TRUE_def)
qed

lemma sr_inner_nd:
  assumes rep: "solver_rep s1 p c" and cr: "sr_core F0 A c" and alb: "length A < 2^30"
    and nd0: "nd_eq c0 c"
    and ir: "irep s1 lvp L" and ls: "lsep s1 p lvp"
    and xc: "xsep s1 p lvp (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
    and xo: "xsep s1 p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) s1 out" and dco: "ptr_span cf ∩ ptr_span out = {}"
    and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "sr_inner p lim out lvp cc cf ∙ s1 ?⦃λr t. (∀cc'. r = Result cc' ⟶ nd_ok p c0 t) ∧
     (r = Exn (Inl 1) ⟶ nd_ok p c0 t)⦄"
proof -
  have sl: "SL F0 A c" and di: "dlinv A c" and nh: "coll_hook (hooks c) = 0" and cp: "0 < learntsize_adjust_cnt (ctr c)"
    using cr by (simp_all add: sr_core_def)
  have wf: "solver_wf c" and okc: "ok c" using SLD[OF sl] by simp_all
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  note PG = runs_to_partial_of_runs_to[OF ms_solver_propagate'_nd[OF rep wf okc xsep_sloc[OF xc] vc]]
  have dY: "ptr_span cf ∩ int.fp s1 lvp = {}" using xc by (auto simp: xsep_def afp_def)
  show ?thesis
    unfolding sr_inner_fold sr_rest_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF PG])
    subgoal premises P for r t1
    proof -
      have st1: "sstep s1 p (ptr_span cf) t1" and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x"
        using P by simp_all
      note SA = sstep_astep[OF rep ir ls st1 dY]
      have ir1: "irep t1 lvp L" and ls1: "lsep t1 p lvp" and a1: "astep s1 p lvp (ptr_span cf) t1" using SA by simp_all
      have doc: "ptr_span out ∩ ptr_span cf = {}" using dco by blast
      note XO = astep_out[OF a1 xo doc]
      have xo1: "xsep t1 p lvp (ptr_span out)" using XO by simp
      obtain Af where Af: "lframe Af s1 t1" "Af ∩ ptr_span out = {}" using XO by blast
      have vo1: "IS_VALID(MsLbool_C) t1 out" using lframe_valid[OF Af(1), of out] Af(2) vo by (simp add: Int_commute)
      have xc1: "xsep t1 p lvp (ptr_span cf)" by (rule astep_xsep_ty[OF a1 xc tc1])
      from P[THEN conjunct2, THEN conjunct2] show ?thesis
      proof (elim disjE conjE exE)
        assume "r = Result 0" then show ?thesis by (simp; runs_to_vcg; simp)
      next
        fix c1 assume r: "r = Result 1" and r1: "solver_rep t1 p c1"
          and pp: "pg_post c c1 (heap_w32 t1 cf)" and nd1: "nd_eq c c1"
        have nd01: "nd_eq c0 c1" by (rule nd_eq_trans[OF nd0 nd1])
        note K = pg_post_srch[OF pp sl]
        have di1: "dlinv A c1" by (rule dlinv_same[OF di]) (use K in simp_all)
        have nh1: "coll_hook (hooks c1) = 0" and cp1: "0 < learntsize_adjust_cnt (ctr c1)" using K nh cp by simp_all
        have stt: "(heap_w32 t1 cf = cref_undef ∧ SL F0 A c1 ∧ qh c1 = length (trail c1)) ∨
             (∃qc. CM c1 (heap_w32 t1 cf) qc ∧ PF F0 A c1)" using K by blast
        show ?thesis
          unfolding r apply simp
          apply runs_to_vcg
          subgoal premises H
          proof -
            have ne: "heap_w32 t1 cf ≠ cref_undef" using H by (simp add: cref_undef_def)
            obtain qc where cm: "CM c1 (heap_w32 t1 cf) qc" and pf: "PF F0 A c1" using stt ne by blast
            note CS = runs_to_partial_runs_to_fuse[OF
              sr_cstep_nd[OF r1 cm pf ir1 ls1 cp1 xc1 refl cc0 cc1]
              sr_cstep_spec[OF conf_fail_hyp_holds r1 cm pf ir1 ls1 cp1 xc1 refl cc0 cc1]]
            show ?thesis
              apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CS]])
              subgoal premises Q for rc tc
              proof -
                have a2: "astep t1 p lvp {} tc" and ao: "Analyze3.aok tc p lvp" using Q by simp_all
                have xoc: "xsep tc p lvp (ptr_span out)" using astep_out[OF a2 xo1] by simp
                have voc: "IS_VALID(MsLbool_C) tc out" by (rule xsep_valid[OF a2 xo1 subset_refl vo1])
                consider (e) "rc = Exn (Inr ())" | (v) cc' st where "rc = Result (cc', st)"
                  using Q by (cases rc rule: exception_or_result_cases) (auto simp: default_option_def)
                then show ?thesis
                proof cases
                  case e
                  then show ?thesis by simp
                next
                  case (v cc' st)
                  have ndc: "st ≠ 0 ⟹ nd_ok p c0 tc" using Q v nd_ok_step[OF nd01] by auto
                  show ?thesis
                    unfolding v prod.case
                    apply simp
                    by (rule runs_to_partial_weaken[OF sr_disp_nd[OF ndc ao xoc voc]]) auto
                qed
              qed
              done
          qed
          subgoal premises H
          proof -
            have eu: "heap_w32 t1 cf = cref_undef" using H by (simp add: cref_undef_def)
            have ncm: "¬ CM c1 cref_undef qc" for qc
              using W5_db_ref_ne_undef[OF solver_wf_m7D(6)[OF CMD(1)], of c1 cref_undef] CMD(4) by blast
            have sl1: "SL F0 A c1" and q1: "qh c1 = length (trail c1)" using stt eu ncm by auto
            note DB = sr_dl_bound[OF sl1 di1 alb]
            have alb': "length A < ms_int_max - 1" using alb by (simp add: ms_int_max_def)
            note DS = runs_to_partial_runs_to_fuse[OF
              sr_dstep_nd[OF r1 sl1 q1 DB(1) alb' nh1, of lim cc]
              sr_dstep_spec[OF r1 sl1 q1 DB(1) alb' nh1, of lim cc]]
            show ?thesis
              apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF DS]])
              subgoal premises Q for rd td
              proof -
                have s2: "sstep t1 p {} td" using Q by simp
                note SA2 = sstep_astep[OF r1 ir1 ls1 s2]
                have a2: "astep t1 p lvp {} td" and ir2: "irep td lvp L" and ls2: "lsep td p lvp" using SA2 by simp_all
                have ao: "Analyze3.aok td p lvp" using Q ir2 ls2 by (auto simp: Analyze3.aok_def)
                have xod: "xsep td p lvp (ptr_span out)" using astep_out[OF a2 xo1] by simp
                have vod: "IS_VALID(MsLbool_C) td out" by (rule xsep_valid[OF a2 xo1 subset_refl vo1])
                obtain st where rd: "rd = Result (cc, st)" using Q by blast
                have ndd: "st ≠ 0 ⟹ nd_ok p c0 td" using Q rd nd_ok_step[OF nd01] by auto
                show ?thesis
                  unfolding rd prod.case
                  apply simp
                  by (rule runs_to_partial_weaken[OF sr_disp_nd[OF ndd ao xod vod]]) auto
              qed
              done
          qed
          done
      qed
    qed
    done
qed

lemma sr_body_nd:
  assumes rep: "solver_rep u p c" and cr: "sr_core F0 A c" and alb: "length A < 2^30"
    and nd0: "nd_eq c0 c"
    and ir: "irep u lvp L" and ls: "lsep u p lvp"
    and xo: "xsep u p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) u out"
    and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "heap_w32.guard_with_fresh_stack_ptr 1 (λta. UNIV) (sr_inner p lim out lvp cc) ∙ u
     ?⦃λr t. (∀cc'. r = Result cc' ⟶ nd_ok p c0 t) ∧ (r = Exn (Inl 1) ⟶ nd_ok p c0 t)⦄"
proof -
  let ?N = "λr t. (∀cc'. r = Result cc' ⟶ nd_ok p c0 t) ∧ (r = Exn (Inl (1::8 word)) ⟶ nd_ok p c0 t)"
  let ?R = "λr t. sr_bpost F0 A p lvp out cc (dl c) u r t ∧ ?N r t"
  have ao: "Analyze3.aok u p lvp" using rep ir ls by (auto simp: Analyze3.aok_def)
  have T: "heap_w32.guard_with_fresh_stack_ptr 1 (λta. UNIV) (sr_inner p lim out lvp cc) ∙ u
     ⦃λr t. astep u p lvp (ptr_span out) t ∧ ?R r t⦄"
    apply (rule w32.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d cf vs
    proof -
      have al: "(cf, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing u)" using PA by simp
      note sfa = stack_alloc_facts[OF al]
      let ?s1 = "heap_w32.stack_ptr_acquire 1 vs cf d u"
      note AQ = w32_stack_acquire[OF al, of vs]
      have sfs: "ptr_span cf ⊆ stack_free (heap_typing u)" using sfa(2) by blast
      have dco: "ptr_span cf ∩ ptr_span out = {}" using sfs xo by (auto simp: xsep_def)
      have dj0: "ptr_span cf ∩ afp u p lvp = {}"
        using solver_rep_stack_disj[OF rep] sfs ls by (auto simp: afp_def lsep_def)
      have dj1: "ptr_span cf ∩ sfp u p = {}" "ptr_span cf ∩ int.fp u lvp = {}" using dj0 by (auto simp: afp_def)
      note R1 = solver_rep_frame[OF rep AQ[THEN conjunct1] dj1(1)]
      note I1 = irep_frame[OF ir AQ[THEN conjunct1] dj1(2)]
      have rv1: "root_ptr_valid (heap_typing ?s1) cf" using sfa(3) AQ by simp
      have tls1: "lty lvp u ?s1" by (rule lty_lframe[OF AQ[THEN conjunct1]]) (use dj1(2) in ‹auto simp: int.fp_def›)
      have tyo: "∀x∈ptr_span out. heap_typing ?s1 x = heap_typing u x"
        using lframe_typing_out[OF AQ[THEN conjunct1]] dco by blast
      have vo1: "IS_VALID(MsLbool_C) ?s1 out"
        using lframe_valid[OF AQ[THEN conjunct1], of out] dco vo by (simp add: Int_commute)
      show ?thesis
        unfolding One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF cell_wrapA[OF ao sfs sfa(3) _ AQ[THEN conjunct1] AQ[THEN conjunct2],
                 where Y="ptr_span out" and R="?R" and F="λr. False"
                   and relf="heap_w32.stack_ptr_release 1 cf"]])
        subgoal by simp
        subgoal for u' using w32_stack_release_local[OF al, of u'] by simp
        subgoal premises B
        proof -
          have ls1: "lsep ?s1 p lvp" using B(1) by (auto simp: Analyze3.aok_def)
          have xs1: "xsep ?s1 p lvp (ptr_span cf)" by (rule B(3))
          have xo1: "xsep ?s1 p lvp (ptr_span out)"
            unfolding xsep_def
          proof
            fix x assume x: "x ∈ ptr_span out"
            have l: "x ∉ afp u p lvp" "fst (heap_typing u x)" "x ∉ stack_free (heap_typing u)"
              using xo x by (auto simp: xsep_def)
            have "x ∉ stack_free (heap_typing ?s1)"
              using l(3) stack_free_pt[of x "heap_typing ?s1" "heap_typing u"] tyo x by auto
            then show "x ∉ afp ?s1 p lvp ∧ fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
              using l tyo x B(2) by simp
          qed
          note IN = runs_to_partial_runs_to_fuse[OF
            sr_inner_nd[OF R1[THEN conjunct1] cr alb nd0 I1[THEN conjunct1] ls1 xs1 rv1 xo1 vo1 dco cc0 cc1, of lim]
            sr_inner_spec[OF conf_fail_hyp_holds R1[THEN conjunct1] cr alb I1[THEN conjunct1] ls1 xs1 rv1 xo1 vo1 dco cc0 cc1, of lim]]
          show ?thesis
            by (rule runs_to_weaken[OF IN]) (use tyo lty_trans[OF tls1] in ‹auto simp: sr_bpost_def›)
        qed
        subgoal premises Q for r t
          using sr_bpost_frame[OF _ Q(3) Q(2) dco] nd_ok_afp_frame[OF _ Q(3) Q(2)] Q(1) by blast
        subgoal for r t by simp
        done
    qed
    done
  show ?thesis by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF T]]) auto
qed

lemma sr_loop_nd:
  assumes rep: "solver_rep s0 p c0" and cr: "sr_core F0 A c0" and alb: "length A < 2^30"
    and ir: "irep s0 lvp L0" and ls: "lsep s0 p lvp"
    and xo: "xsep s0 p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) s0 out"
  shows "sr_loop p lim out lvp ∙ s0 ?⦃λr t. r = Exn (Inl 1) ⟶ nd_ok p c0 t⦄"
proof -
  let ?I = "λr t. sr_inv F0 A p lvp out s0 r t ∧
     (∀cc. r = Result cc ⟶ nd_ok p c0 t) ∧ (r = Exn (Inl 1) ⟶ nd_ok p c0 t)"
  have ao: "Analyze3.aok s0 p lvp" using rep ir ls by (auto simp: Analyze3.aok_def)
  show ?thesis
    unfolding sr_loop_def
    apply (rule runs_to_partial_whileLoop_exn[where I="?I"])
    subgoal using ao xo vo rep cr nd_ok_refl[OF rep] by (auto simp: sr_inv_def INT_MAX_def)
    subgoal by simp
    subgoal by simp
    subgoal premises P for a s
    proof -
      have a0: "astep s0 p lvp (ptr_span out) s" and aos: "Analyze3.aok s p lvp" and tl0: "lty lvp s0 s"
        and tys: "∀x∈ptr_span out. heap_typing s x = heap_typing s0 x"
        and cc0: "0 ≤ a" and cc1: "a ≤ INT_MAX" and xs: "xsep s p lvp (ptr_span out)" and vs: "IS_VALID(MsLbool_C) s out"
        and nds: "nd_ok p c0 s"
        using P(2) by (simp_all add: sr_inv_def)
      obtain c where rs: "solver_rep s p c" and crs: "sr_core F0 A c" using P(2) by (auto simp: sr_inv_def)
      obtain L where irs: "irep s lvp L" and lss: "lsep s p lvp" using aos by (auto simp: Analyze3.aok_def)
      have nd0: "nd_eq c0 c" by (rule nd_ok_rep[OF nds rs])
      note BD = runs_to_partial_runs_to_fuse[OF
        sr_body_nd[OF rs crs alb nd0 irs lss xs vs cc0 cc1, of lim]
        sr_body_spec[OF conf_fail_hyp_holds rs crs alb irs lss xs vs cc0 cc1, of lim]]
      show ?thesis
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF BD]])
        subgoal premises Q for r t
        proof -
          have at: "astep s p lvp (ptr_span out) t" and aot: "Analyze3.aok t p lvp"
            and tyt: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" and sr: "sr_res F0 A p out a (dl c) r t"
            and tlt: "lty lvp s t" using Q by (simp_all add: sr_bpost_def)
          have A0: "astep s0 p lvp (ptr_span out) t" by (rule astep_trans_x[OF a0 at subset_refl xs])
          have T0: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x" using tyt tys by simp
          have xt: "xsep t p lvp (ptr_span out)" by (rule astep_xsep_ty[OF at xs tyt])
          have R1: "∀cc. r = Result cc ⟶ 0 ≤ cc ∧ cc ≤ INT_MAX ∧ xsep t p lvp (ptr_span out) ∧ IS_VALID(MsLbool_C) t out ∧
                              (∃c. solver_rep t p c ∧ sr_core F0 A c)"
            using sr cc0 xt by (auto simp: sr_res_def)
          have R2: "∀e. r = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t)" using sr by (simp add: sr_res_def)
          show ?thesis using A0 aot T0 R1 R2 lty_trans[OF tl0 tlt] Q unfolding sr_inv_def by blast
        qed
        done
    qed
    done
qed

lemma ms_solver_search'_nd:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and di: "dlinv A c"
    and alb: "length A < 2^30" and lo: "sloc u p (ptr_span out)" and vo: "IS_VALID(MsLbool_C) u out"
  shows "ms_solver_search' p lim out ∙ u ?⦃λr t. r = Result 1 ⟶ nd_ok p c t⦄"
proof -
  have wf: "solver_wf c" and okc: "ok c" using SLD[OF sl] by simp_all
  have nf: "¬ failed c" by (rule wf_not_failed[OF wf])
  have fr: "(failed_C (heap_MsSolver_C u p) ≠ 0) = failed c" by (rule solver_failed_read[OF rep])
  have okr: "(MsSolver_C.ok_C (heap_MsSolver_C u p) = 0) = (¬ ok c)"
    using solver_rep_scalars_heap[OF rep, unfolded scalars_fields_def, THEN conjunct1] by (cases "ok c") simp_all
  have cnr: "sint (learntsize_adjust_cnt_C (heap_MsSolver_C u p)) = learntsize_adjust_cnt (ctr c)"
    by (rule rep_scal_get(1)[OF rep])
  have FAIL: "solver_fail' p ∙ u ?⦃λr t. r = Result 1 ⟶ nd_ok p c t⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF solver_fail'_spec[OF rep]]]) auto
  show ?thesis
    unfolding sr_fold
    apply runs_to_vcg
    subgoal using fr okr nf okc by simp
    subgoal using FAIL by simp
    subgoal premises PA for d lvp vs
    proof -
      have al: "(lvp, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing u)" using PA by simp
      have cpos: "0 < learntsize_adjust_cnt (ctr c)" using PA cnr by simp
      note f = hb_stack_alloc_facts[OF al]
      let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs lvp d u"
      note a = ivec_stack_acquire[OF al, of vs]
      have v1: "IS_VALID(MsIntVec_C) ?s1 lvp" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
      have dj: "ptr_span lvp ∩ sfp u p = {}" using f(2) solver_rep_stack_disj[OF rep] by blast
      have dout: "ptr_span lvp ∩ ptr_span out = {}" using f(2) lo by (auto simp: sloc_def)
      have stk: "stk u lvp" using f(2,4) by (simp add: stk_def)
      show ?thesis
        unfolding One_nat_def[symmetric]
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_vec_init'_spec_ty[OF v1]]])
        subgoal premises P for r t0
        proof (cases r)
          case (Exception e)
          then show ?thesis by (simp add: default_unit_def)
        next
          case (Result v)
          have ty0: "heap_typing t0 = heap_typing ?s1" and r0: "int.rep t0 lvp []" and b0: "int.blk t0 lvp = {}"
            and fr0: "lframe (ptr_span lvp) ?s1 t0" using P by simp_all
          have L0: "lframe (ptr_span lvp) u t0" using lframe_trans[OF a[THEN conjunct1] fr0] by simp
          note R0 = solver_rep_frame[OF rep L0 dj]
          have fp0: "int.fp t0 lvp = ptr_span lvp" using b0 by (simp add: int.fp_def)
          have rv0: "root_ptr_valid (heap_typing t0) lvp" using f(3) ty0 a by simp
          have ns0: "ptr_span lvp ∩ stack_free (heap_typing t0) = {}" by (rule root_valid_not_stack_free[OF rv0]) simp
          have ls0: "lsep t0 p lvp" using fp0 ns0 R0 dj by (simp add: lsep_def)
          have ir0: "irep t0 lvp []" using r0 by (simp add: irep_def irange_def)
          let ?t1 = "heap_MsSolver_C_map p (λ_. starts_C_update (λa. a + 1) (heap_MsSolver_C t0 p)) t0"
          let ?c1 = "c⦇ctr := (ctr c)⦇starts := starts (ctr c) + 1⦈⦈"
          note W = starts_write[OF R0[THEN conjunct1]]
          have r1: "solver_rep ?t1 p ?c1" and st1: "sstep t0 p {} ?t1" and ht1: "heap_typing ?t1 = heap_typing t0"
            using W by simp_all
          note SA = sstep_astep[OF R0[THEN conjunct1] ir0 ls0 st1]
          have ir1: "irep ?t1 lvp []" and ls1: "lsep ?t1 p lvp" and a01: "astep t0 p lvp {} ?t1" using SA by simp_all
          have sc: "srch_scal c ?c1" by (simp add: srch_scal_ctr)
          have sl1: "SL F0 A ?c1" using srch_scal_SL[OF sc _ sl] by simp
          have nh1: "coll_hook (hooks ?c1) = 0" using solver_wfD(12)[OF wf] by (simp add: W11_def)
          have cr1: "sr_core F0 A ?c1" using sl1 di nh1 cpos by (simp add: sr_core_def dlinv_def dl_def)
          have tyo0: "∀x∈ptr_span out. heap_typing t0 x = heap_typing u x"
            using lframe_typing_out[OF L0] dout by blast
          have xo0: "xsep t0 p lvp (ptr_span out)"
            unfolding xsep_def
          proof
            fix x assume x: "x ∈ ptr_span out"
            have l: "x ∉ sfp u p" "fst (heap_typing u x)" "x ∉ stack_free (heap_typing u)" using lo x by (auto simp: sloc_def)
            have "x ∉ stack_free (heap_typing t0)"
              using l(3) stack_free_pt[of x "heap_typing t0" "heap_typing u"] tyo0 x by auto
            then show "x ∉ afp t0 p lvp ∧ fst (heap_typing t0 x) ∧ x ∉ stack_free (heap_typing t0)"
              using l tyo0 x R0 fp0 dout by (auto simp: afp_def)
          qed
          have xo1: "xsep ?t1 p lvp (ptr_span out)" using astep_out[OF a01 xo0] by simp
          have vo0: "IS_VALID(MsLbool_C) t0 out" using lframe_valid[OF L0, of out] dout vo by (simp add: Int_commute)
          have vo1: "IS_VALID(MsLbool_C) ?t1 out" by (rule xsep_valid[OF a01 xo0 subset_refl vo0])
          have rv1: "root_ptr_valid (heap_typing ?t1) lvp" using rv0 ht1 by simp
          note LP = runs_to_partial_runs_to_fuse[OF
            sr_loop_nd[OF r1 cr1 alb ir1 ls1 xo1 vo1, of lim]
            sr_loop_spec[OF conf_fail_hyp_holds r1 cr1 alb ir1 ls1 xo1 vo1, of lim]]
          show ?thesis
            unfolding Result apply simp
            apply runs_to_vcg
            apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF LP]])
            subgoal premises Q for rl tf
            proof -
              have aof: "Analyze3.aok tf p lvp" and ltf: "lty lvp ?t1 tf"
                and R2: "∀e. rl = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out tf)"
                and ndf: "rl = Exn (Inl 1) ⟶ nd_ok p ?c1 tf"
                using Q by simp_all
              have lsf: "lsep tf p lvp" using aof by (simp add: Analyze3.aok_def)
              have dS: "ptr_span lvp ∩ sfp tf p = {}" using lsf by (auto simp: lsep_def int.fp_def)
              have rvw: "root_ptr_valid (heap_typing tf) lvp"
                by (rule hb_root_ptr_valid_cong[OF rv1]) (use ltf in ‹simp add: lty_def›)
              have rel: "lframe (ptr_span lvp) tf (heap_MsIntVec_C.stack_ptr_release 1 lvp tf)"
                by (rule ivec_stack_release_local[OF stk rvw])
              have EX0: "(do { ret ← liftE (ms_vec_clear' lvp 1); liftE (solver_fail' p) >>= throw }) ∙ tf
                 ?⦃λr t. (∀v. r = Result v ⟶ Result v = Result 1 ⟶ nd_ok p c (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp t)) ∧
                         (∀v. r = Exn v ⟶ Result v = Result 1 ⟶ nd_ok p c (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp t))⦄"
                by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF search_fail_exit[OF aof]]]) auto
              have FIN: "nd_ok p c (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp tf)"
                if "rl = Exn (Inl 1)"
                using nd_ok_frame[OF nd_ok_step[OF nd_eq_steps(16) mp[OF ndf that]] rel dS] by (simp add: One_nat_def)
              show ?thesis
                apply (intro conjI allI impI)
                subgoal by (simp; rule runs_to_partial_weaken[OF EX0]; auto)
                subgoal by (simp; rule runs_to_partial_weaken[OF EX0]; auto)
                subgoal by simp
                subgoal using FIN by simp
                done
            qed
            done
        qed
        done
    qed
    done
qed

section ‹‹ms_solver_solve› and ‹solve_nd_hyp››

lemma sv_tl_nd:
  assumes rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and st: "sloc u p (ptr_span stp)" "IS_VALID(MsLbool_C) u stp"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_tl p stp restart b ∙ u ?⦃λr t. (∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t⦄"
proof -
  have sl: "SL F0 A c" and t0: "tlim c = []" using su by (simp_all add: srch_undef0_def)
  have di: "dlinv A c" by (rule dlinv_nil[OF t0])
  note H0 = search_hyp0_full[OF al, of F0 p]
  note S = runs_to_partial_runs_to_fuse[OF ms_solver_search'_nd[OF rep sl di al st]
             search_hyp0_D[OF H0 rep su al st, of _]]
  have bt: "sv_bt p restart ∙ t0 ?⦃λr t. (∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t⦄"
    if q: "svQ F0 A p stp t0" and nd0: "nd_ok p c t0" for t0
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sv_bt_spec[OF q r0]]])
    subgoal for r t
      by (cases r rule: exception_or_result_cases) (use nd0 in ‹auto simp: default_option_def›)
    done
  show ?thesis
    unfolding sv_tl_fold
    supply ms_real_from_int'_spec[THEN iffD2, OF allI, THEN runs_to_partial_of_runs_to, runs_to_vcg]
      ms_real_mul'_spec[THEN iffD2, OF allI, THEN runs_to_partial_of_runs_to, runs_to_vcg]
      ms_real_to_int'_spec[THEN iffD2, OF allI, THEN runs_to_partial_of_runs_to, runs_to_vcg]
      runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF S], runs_to_vcg]
      runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF solver_fail'_solver[OF rep, where X="{}"]], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹simp?›)
    apply (rule bt; simp)
    done
qed

lemma sv_stk_nd:
  assumes rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and st: "sloc u p (ptr_span stp)" "IS_VALID(MsLbool_C) u stp"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_stk p stp restart ∙ u ?⦃λr t. (∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t⦄"
proof -
  note H0 = search_hyp0_full[OF al, of F0 p]
  let ?N = "λr t. (∀e. r ≠ Exn (Inl e :: 8 word + unit)) ⟶ nd_ok p c t"
  let ?R = "λr t. (∀x∈ptr_span stp. heap_typing t x = heap_typing u x) ∧ svR F0 A p stp restart r t ∧ ?N r t"
  have T: "sv_stk p stp restart ∙ u ⦃λr t. sstep u p (ptr_span stp) t ∧
           (∀x∈ptr_span stp. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p stp restart r t ∧ ?N r t⦄"
    unfolding sv_stk_def
    apply (rule MsReal_C.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d ptr vs
    proof -
      have al': "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing u)" using PA by (simp add: One_nat_def)
      have xst: "xloc u p (ptr_span stp)" using st(1) by (simp add: sloc_xloc)
      have ds: "ptr_span stp ∩ ptr_span ptr = {}"
        by (rule disj_stack_free[OF xloc_not_sf[OF xst]]) (use stack_alloc_facts(2)[OF al'] in simp)
      show ?thesis
        apply (rule runs_to_weaken[OF real_stack_wrapV_s[OF rep al', where Y="ptr_span stp" and R="?R"]])
          defer
        subgoal premises P for r t
        proof -
          have ds': "ptr_span ptr ∩ ptr_span stp = {}" using ds by blast
          show ?thesis
            using svR_frame[OF P(1)[THEN conjunct2, THEN conjunct1] P(3) P(2) ds]
                  typing_keep[OF P(1)[THEN conjunct1] P(3) ds']
                  nd_ok_frame[OF _ P(3) P(2), of c] P(1) by simp
        qed
        subgoal for r t using svR_rep by (auto; meson)
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p c" and sf1: "sfp s1 p = sfp u p" and vb: "IS_VALID(MsReal_C) s1 ptr"
            and xb: "xloc s1 p (ptr_span ptr)" and fr1: "lframe (ptr_span ptr) u s1"
            using P by simp_all
          have xs1: "xloc s1 p (ptr_span stp) ∧ (∀x∈ptr_span stp. heap_typing s1 x = heap_typing u x)"
            by (rule xloc_frame[OF xst fr1 ds sf1])
          have xX: "xloc s1 p (ptr_span ptr ∪ ptr_span stp)" using xb xs1 by (auto simp: xloc_def)
          have K: "sv_tl p stp restart ptr ∙ s2 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span stp) t ∧
                     (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧ ?R r t⦄"
            if f2: "lframe (ptr_span ptr) s1 s2" and t2: "heap_typing s2 = heap_typing s1" for s2
          proof -
            note CW = cell_write_step[OF r1 f2 t2 xX Un_upper1]
            have xs2: "xloc s2 p (ptr_span stp)" using xs1 CW t2 by (auto simp: xloc_def)
            have vs2: "IS_VALID(MsLbool_C) s2 stp"
              using st(2) t2 lframe_valid[OF fr1, of stp] ds by (simp add: Int_commute)
            note TL = runs_to_partial_runs_to_fuse[OF
              sv_tl_nd[OF CW[THEN conjunct1] su al xs2[folded sloc_xloc] vs2 r0, of ptr]
              sv_tl_spec0[OF CW[THEN conjunct1] su al H0 xs2[folded sloc_xloc] vs2 r0, of ptr]]
            show ?thesis
            proof (rule runs_to_weaken[OF TL])
              fix r :: "((8 word + unit) option, int) exception_or_result" and t
              assume Q: "((∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t) ∧ sstep s2 p (ptr_span stp) t ∧
                         (∀x∈ptr_span stp. heap_typing t x = heap_typing s2 x) ∧
                         (∃c'. solver_rep t p c') ∧ svR F0 A p stp restart r t"
              have xX2: "xloc s2 p (ptr_span ptr ∪ ptr_span stp)" using xX CW t2 by (auto simp: xloc_def)
              have "sstep s1 p (ptr_span ptr ∪ ptr_span stp) t"
                by (rule sstep_trans_xloc[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1]]) (use Q xX2 in auto)
              moreover have "∀x∈ptr_span ptr. heap_typing t x = heap_typing s2 x"
                by (rule sstep_typing_out[OF Q[THEN conjunct2, THEN conjunct1]]) (use xb t2 CW ds in ‹auto simp: xloc_def›)
              ultimately show "sstep s1 p (ptr_span ptr ∪ ptr_span stp) t ∧
                     (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧ ?R r t"
                using Q xs1 t2 by auto
            qed
          qed
          show ?thesis
            supply runs_to_weaken[OF ms_solver_luby'_spec[OF vb r0(2)], runs_to_vcg]
              runs_to_weaken[OF search_power'_spec, runs_to_vcg]
              runs_to_weaken[OF solver_fail'_solver[OF r1, where X="{}"], runs_to_vcg]
            apply runs_to_vcg
               apply (rule solver_rep_valid[OF r1])
            subgoal premises Pf for v t
            proof -
              have ex: "lframe (ptr_span ptr) s1 t ∧ heap_typing t = heap_typing s1"
                using Pf(2) by (auto split: if_splits simp: real_cell_lframe')
              note CW = cell_write_step[OF r1 ex[THEN conjunct1] ex[THEN conjunct2] xX Un_upper1]
              have xXt: "xloc t p (ptr_span ptr ∪ ptr_span stp)" by (rule xloc_step[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1] xX]) (use CW in blast)
              have FP: "sstep s1 p (ptr_span ptr ∪ ptr_span stp) t' ∧ (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧
                        (∀x∈ptr_span stp. heap_typing t' x = heap_typing u x)" if "sstep t p {} t'" for t'
              proof -
                have "sstep s1 p (ptr_span ptr ∪ ptr_span stp) t'"
                  by (rule sstep_trans_xloc[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1] sstep_mono[OF that] _ xXt]) auto
                moreover have "∀x∈ptr_span ptr ∪ ptr_span stp. heap_typing t' x = heap_typing t x"
                  by (rule sstep_xloc_ty[OF that xXt])
                ultimately show ?thesis using CW xs1 by auto
              qed
              show ?thesis
                apply (rule runs_to_weaken[OF solver_fail'_solver[OF CW[THEN conjunct1], where X="{}"]])
                using FP by (auto simp: svR_def)
            qed
            subgoal premises Pg for v t
            proof -
              obtain w where tw: "t = heap_MsReal_C_update (λh. h(ptr := w)) s1" using Pg(2,3) by (auto split: if_splits)
              show ?thesis unfolding tw by (rule runs_to_weaken[OF K[OF real_cell_lframe]]) simp_all
            qed
            subgoal premises Ph for v
              by (rule runs_to_weaken[OF K[OF real_cell_lframe]]) simp_all
            done
        qed
        done
    qed
    done
  show ?thesis by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF T]]) auto
qed

lemma sv_iter_nd:
  assumes rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and st: "sloc u p (ptr_span stp)" "root_ptr_valid (heap_typing u) stp"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_iter p stp (restart, b) ∙ u ?⦃λr t. (∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t⦄"
proof -
  have vs: "IS_VALID(MsLbool_C) u stp" by (rule core.root_ptr_valid_ptr_valid[OF st(2)])
  show ?thesis
    unfolding sv_iter_fold
    apply (simp only: prod.case)
    supply runs_to_partial_weaken[OF sv_stk_nd[OF rep su al st(1) vs r0], runs_to_vcg]
    by runs_to_vcg
qed

lemma sv_loop_nd:
  assumes rep: "solver_rep u p c" and al: "length A < 2^30"
    and st: "sloc u p (ptr_span stp)" "root_ptr_valid (heap_typing u) stp"
    and hu: "heap_MsLbool_C u stp = MsLbool_C 2" "srch_undef0 F0 A c" and bb0: "bb0 ≠ 0"
  shows "whileLoop (λ(restart, ret) s. ret ≠ 0) (sv_iter p stp) (0, bb0) ∙ u
     ?⦃λr t. (∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t⦄"
proof -
  note H = search_hyp_full[OF al, of F0 p] and H0 = search_hyp0_full[OF al, of F0 p]
  let ?I = "λr t. sstep u p (ptr_span stp) t ∧ (∀x∈ptr_span stp. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ (∀rs b. r = Result (rs, b) ⟶ svI0 F0 A p stp rs b t) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p stp t) ∧
           ((∀e. r ≠ Exn (Inl e)) ⟶ nd_ok p c t)"
  have xs: "xloc u p (ptr_span stp)" using st(1) by (simp add: sloc_xloc)
  show ?thesis
    apply (rule runs_to_partial_whileLoop_exn[where I="?I"])
    subgoal using rep hu bb0 nd_ok_refl[OF rep] by (auto simp: svI0_def INT_MAX_def)
    subgoal by simp
    subgoal by simp
    subgoal premises P for a t
    proof -
      obtain rs b where a: "a = (rs, b)" by (cases a)
      have s1: "sstep u p (ptr_span stp) t" and ty1: "∀x∈ptr_span stp. heap_typing t x = heap_typing u x"
        and sv: "svI0 F0 A p stp rs b t" and ndt: "nd_ok p c t" using P(2) a by auto
      have bn: "b ≠ 0" using P(1) a by simp
      have rr: "0 ≤ rs" "rs ≤ INT_MAX" using sv by (auto simp: svI0_def svI_def)
      have xt: "xloc t p (ptr_span stp)" by (rule xloc_step[OF s1 xs ty1])
      have rvt: "root_ptr_valid (heap_typing t) stp" by (rule root_ptr_valid_ty[OF st(2)]) (use ty1 in simp)
      obtain c1 where r1: "solver_rep t p c1" and su1: "srch_undef0 F0 A c1"
        using sv bn srch_undef_0 by (auto simp: svI0_def svI_def svQ_def sres_ok_def)
      have nd1: "nd_eq c c1" by (rule nd_ok_rep[OF ndt r1])
      note IT = runs_to_partial_runs_to_fuse[OF
        sv_iter_nd[OF r1 su1 al xt[folded sloc_xloc] rvt rr, of b]
        sv_iter_spec0[OF r1 su1 al H0 xt[folded sloc_xloc] rvt rr, of b]]
      show ?thesis
        unfolding a
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF IT]])
        subgoal for r t'
          using sstep_trans_xloc[OF s1 _ subset_refl xt, of t'] ty1 nd_ok_step[OF nd1]
          by (auto simp: svI0_def)
        done
    qed
    done
qed

lemma sv_end_nd:
  assumes rep: "solver_rep t1 p c1" and W: "W0 c1" "W1 c1" "W2 c1"
    and xl: "xloc t1 p (ptr_span stp ∪ ptr_span out)"
  shows "sv_end p out stp ∙ t1 ?⦃λr t. (∀v. r ≠ Result v) ∧ (r = Exn (1::8 word) ⟶ nd_ok p c1 t)⦄"
proof -
  note P = cu_pre_W012[OF W]
  have xo: "xloc t1 p (ptr_span out)" using xl by (auto simp: xloc_def)
  have WR: "nd_ok p c1 (heap_MsLbool_C_update (λa. a(out := a stp)) t)"
    if st0: "sstep t1 p {} t" and rt: "solver_rep t p c2" and nd: "nd_eq c1 c2" for t c2
  proof -
    let ?t = "heap_MsLbool_C_update (λa. a(out := a stp)) t"
    let ?t' = "heap_MsLbool_C_update (λh. h(out := heap_MsLbool_C t stp)) t"
    have teq: "?t = ?t'" by (simp add: fun_upd_def)
    have ty: "∀x∈ptr_span stp ∪ ptr_span out. heap_typing t x = heap_typing t1 x" by (rule sstep_xloc_ty[OF st0 xl])
    have xot: "xloc t p (ptr_span out)" by (rule xloc_step[OF st0 xo]) (use ty in simp)
    note CW = cell_write_step[OF rt lbool_cell_lframe[of out t "heap_MsLbool_C t stp"] _ xot subset_refl]
    have "solver_rep ?t' p c2" using CW by simp
    then show ?thesis unfolding teq using nd by (rule nd_okI)
  qed
  have CU: "ms_solver_cancel_until' p 0 ∙ t1 ?⦃λr t. (r = Result 0 ∨ r = Result 1) ∧
              (r = Result 1 ⟶ sstep t1 p {} t ∧ (∃c2. solver_rep t p c2 ∧ nd_eq c1 c2))⦄"
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_solver_cancel_until'_spec[OF rep _ P(7,1-6), where lev=0]]])
    using P(8) rep nd_eq_steps(4) by (auto split: if_splits)
  show ?thesis
    unfolding sv_end_def
    supply runs_to_partial_weaken[OF CU, runs_to_vcg]
    by runs_to_vcg (auto split: if_splits intro: WR)
qed

lemma sv_fin_nd:
  assumes q: "svQ F0 A p stp u" and nd0: "nd_ok p c0 u" and xl: "xloc u p (ptr_span stp ∪ ptr_span out)"
  shows "sv_fin p out stp ∙ u ?⦃λr t. (∀v. r ≠ Result v) ∧ (r = Exn (1::8 word) ⟶ nd_ok p c0 t)⦄"
proof -
  obtain c where rep: "solver_rep u p c" and so: "sres_ok F0 A (heap_MsLbool_C u stp) c"
    using q by (auto simp: svQ_def)
  have ndc: "nd_eq c0 c" by (rule nd_ok_rep[OF nd0 rep])
  have END: "sv_end p out stp ∙ t1 ?⦃λr t. (∀v. r ≠ Result v) ∧ (r = Exn (1::8 word) ⟶ nd_ok p c0 t)⦄"
    if s1: "sstep u p {} t1" and r1: "solver_rep t1 p c1" and W: "W0 c1" "W1 c1" "W2 c1"
      and nd1: "nd_eq c c1" for t1 c1
  proof -
    have ty1: "∀x∈ptr_span stp ∪ ptr_span out. heap_typing t1 x = heap_typing u x" by (rule sstep_xloc_ty[OF s1 xl])
    have xl1: "xloc t1 p (ptr_span stp ∪ ptr_span out)" by (rule xloc_step[OF s1 xl ty1])
    show ?thesis
      by (rule runs_to_partial_weaken[OF sv_end_nd[OF r1 W xl1]])
         (use nd_ok_step[OF nd_eq_trans[OF ndc nd1]] in auto)
  qed
  have FAIL: "solver_fail' p ∙ u ?⦃λr t. ∀v. r = Result v ⟶ v = 0⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF solver_fail'_solver[OF rep, where X="{}"]]]) auto
  consider (T) "heap_MsLbool_C u stp = MsLbool_C 0" "srch_sat F0 A c"
    | (F) "heap_MsLbool_C u stp = MsLbool_C 1" "srch_false F0 A c"
    | (U) "heap_MsLbool_C u stp = MsLbool_C 2" "srch_undef F0 A c"
    using so by (auto simp: sres_ok_def)
  then show ?thesis
  proof cases
    case T
    have sl: "SL F0 A c" using T(2) by (simp add: srch_sat_def)
    note S = SLD[OF sl] and Wc = solver_wfD[OF S(1)]
    let ?c1 = "c⦇model := ass c⦈"
    have wf1: "solver_wf ?c1" by (rule wf_frame[OF S(1)]) (use Wc(9) in ‹simp_all add: W8_def›)
    note W1 = solver_wfD[OF wf1]
    have ir: "irange (ass c)" using solver_rep_ivec_rep[OF rep, of IAssigns] by simp
    have rs: "int.rep u (ivp p IAssigns) (map word_of_int (ass c))" using solver_rep_ivec_rep[OF rep, of IAssigns] by simp
    have dis: "int.fp u (ivp p IAssigns) ∩ int.fp u (ivp p IModel) = {}"
      using solver_rep_cfp_disj[OF rep, of "CI IAssigns" "CI IModel"] by simp
    have eq: "map (sint ∘ (word_of_int :: int ⇒ 32 word)) (ass c) = ass c"
      using map_sint_woi[OF ir] by (simp add: comp_def)
    show ?thesis
      unfolding sv_fin_fold
      supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_vec_copy'_solver[OF rep _ _ rs dis, simplified]], runs_to_vcg]
        ms_report_rule'_spec[THEN iffD2, THEN runs_to_partial_of_runs_to, runs_to_vcg]
        runs_to_partial_weaken[OF FAIL, runs_to_vcg]
        T(1)[simp] ms_lbool_equal'_spec[simp] lbool_eq_def[simp]
      apply runs_to_vcg
      apply (all ‹simp?›)
      apply (all ‹(simp only: eq, rule END[OF _ _ W1(1-3) nd_eq_steps(14)], assumption+)?›)
      done
  next
    case F
    have m7: "solver_wf_m7 c" using F(2) by (simp add: srch_false_def)
    have oth: "crep v p cc (c⦇ok := False⦈) = crep v p cc c" for v cc by (cases cc) simp_all
    let ?u0 = "heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C u p)) u"
    have OK0: "solver_rep ?u0 p (c⦇ok := False⦈) ∧ sstep u p {} ?u0"
    proof -
      have SW: "solver_rep ?u0 p (c⦇ok := False⦈) ∧ sfp ?u0 p = sfp u p ∧ lframe (ptr_span p) u ?u0"
        by (rule solver_scalar_write[OF rep _ _ oth])
           (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
      then show ?thesis using scalar_sstep[OF rep] by simp
    qed
    note W7 = solver_wf_m7D[OF m7]
    have Wf: "W0 (c⦇ok := False⦈)" "W1 (c⦇ok := False⦈)" "W2 (c⦇ok := False⦈)"
      using wf_set_not_ok[OF m7] solver_wfD(1-3) by blast+
    show ?thesis
      unfolding sv_fin_fold
      supply ms_report_rule'_spec[THEN iffD2, THEN runs_to_partial_of_runs_to, runs_to_vcg]
        F(1)[simp] ms_lbool_equal'_spec[simp] lbool_eq_def[simp]
      apply runs_to_vcg
      apply (all ‹simp?›)
      apply (all ‹(rule END[OF OK0[THEN conjunct2] OK0[THEN conjunct1] Wf nd_eq_steps(12)] |
                   rule END[OF sstep_refl rep W7(1-3) nd_eq_refl])›)
      done
  next
    case U
    note W = solver_wfD[OF SLD(1)[OF conjunct1[OF U(2)[unfolded srch_undef_def]]]]
    show ?thesis
      unfolding sv_fin_fold
      supply ms_report_rule'_spec[THEN iffD2, THEN runs_to_partial_of_runs_to, runs_to_vcg]
        U(1)[simp] ms_lbool_equal'_spec[simp] lbool_eq_def[simp]
      apply runs_to_vcg
      apply (all ‹simp?›)
      apply (all ‹rule END[OF sstep_refl rep W(1-3) nd_eq_refl]›)
      done
  qed
qed

lemma sv_body_nd:
  assumes rep: "solver_rep s1 p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and xl: "xloc s1 p (ptr_span stp ∪ ptr_span out)"
    and rvs: "root_ptr_valid (heap_typing s1) stp" and rvo: "root_ptr_valid (heap_typing s1) out"
    and h2: "heap_MsLbool_C s1 stp = MsLbool_C 2" and ds: "ptr_span out ∩ ptr_span stp = {}"
  shows "sv_body p out stp ∙ s1 ?⦃λr t. r = Result 1 ⟶ nd_ok p c t⦄"
proof -
  have sl: "sloc s1 p (ptr_span stp)" using xl by (auto simp: xloc_def sloc_def)
  have b0: "ms_lbool_equal' (heap_MsLbool_C s1 stp) (MsLbool_C 2) ≠ 0"
    using h2 by (simp add: ms_lbool_equal'_spec lbool_eq_def)
  note LP = runs_to_partial_runs_to_fuse[OF
    sv_loop_nd[OF rep al sl rvs h2 su b0]
    sv_loop_spec0[OF rep al sl rvs h2 su b0]]
  have FIN: "sv_fin p out stp ∙ t ?⦃λr t'. (∀v. r ≠ Result v) ∧ (∀e. r = Exn e ⟶ e = 1 ⟶ nd_ok p c t')⦄"
    if s0: "sstep s1 p (ptr_span stp) t" and ty0: "∀x∈ptr_span stp. heap_typing t x = heap_typing s1 x"
      and q: "svQ F0 A p stp t" and nd0: "nd_ok p c t" for t
  proof -
    have xo: "xloc s1 p (ptr_span out)" using xl by (auto simp: xloc_def)
    have tyo: "∀x∈ptr_span out. heap_typing t x = heap_typing s1 x"
      by (rule sstep_typing_out[OF s0 xo ds])
    have xlt: "xloc t p (ptr_span stp ∪ ptr_span out)" by (rule xloc_step[OF s0 xl]) (use ty0 tyo in auto)
    show ?thesis by (rule runs_to_partial_weaken[OF sv_fin_nd[OF q nd0 xlt]]) auto
  qed
  show ?thesis
    unfolding sv_body_def
    supply ms_report_search_header'_spec[THEN iffD2, THEN runs_to_partial_of_runs_to, runs_to_vcg]
      runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF LP], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule runs_to_partial_weaken[OF FIN])?›)
    by (auto simp: svL_def)
qed

theorem ms_solver_solve'_nd:
  assumes rep: "solver_rep s p cs" and api: "API0 F0 cs" and al: "length (asm cs) < 2^30"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve' p out ∙ s ?⦃λr t. r = Result 1 ⟶ nd_ok p cs t⦄"
proof -
  let ?A = "asm cs"
  let ?s0 = "heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s"
  let ?c0 = "cs⦇confl := [], model := []⦈"
  note S0 = solve_sizes[OF rep]
  have r0: "solver_rep ?s0 p ?c0" and st0: "sstep s p {} ?s0" using S0 by simp_all
  have c0: "solve_init cs ?A = ?c0" by (simp add: solve_init_def)
  have ty0: "heap_typing ?s0 = heap_typing s" by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def
       heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def)
  have xo0: "xloc ?s0 p (ptr_span out)" by (rule xloc_step[OF st0 xo]) (simp add: ty0)
  have okr0: "(MsSolver_C.ok_C (heap_MsSolver_C s p) = 0) = (¬ ok cs)"
    using solver_rep_scalars_heap[OF rep, unfolded scalars_fields_def, THEN conjunct1] by (cases "ok cs") simp_all
  have NOK: "nd_ok p cs (heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0)"
  proof -
    let ?t = "heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0"
    note CW = cell_write_step[OF r0 lbool_cell_lframe[of out ?s0 "MsLbool_C 1"] _ xo0 subset_refl]
    have "solver_rep ?t p ?c0" using CW by simp
    then show ?thesis using nd_eq_steps(15) by (rule nd_okI)
  qed
  let ?G6 = "λa b x. learntsize_adjust_confl_C_update (λ_. a) (max_learnts_C_update (λ_. b) (solves_C_update (λa. a + 1) x))"
  let ?c6 = "λa b. ?c0⦇ctr := (ctr cs)⦇solves := solves (ctr cs) + 1⦈,
                      cfg := (cfg cs)⦇max_learnts := MsReal_C.bits_C b, learntsize_adjust_confl := MsReal_C.bits_C a⦈⦈"
  have SC6: "solver_rep (heap_MsSolver_C_map p (λ_. ?G6 a b (sz0 (heap_MsSolver_C s p))) s) p (?c6 a b) ∧
             sstep s p {} (heap_MsSolver_C_map p (λ_. ?G6 a b (sz0 (heap_MsSolver_C s p))) s)" for a b
  proof -
    have SW: "solver_rep (heap_MsSolver_C_map p (λ_. ?G6 a b (heap_MsSolver_C ?s0 p)) ?s0) p (?c6 a b) ∧
              sfp (heap_MsSolver_C_map p (λ_. ?G6 a b (heap_MsSolver_C ?s0 p)) ?s0) p = sfp ?s0 p ∧
              lframe (ptr_span p) ?s0 (heap_MsSolver_C_map p (λ_. ?G6 a b (heap_MsSolver_C ?s0 p)) ?s0)"
      by (rule solver_scalar_write[OF r0 _ _ crep_scal])
         (use solver_rep_scalars_heap[OF r0] solver_rep_nv[OF r0] in ‹simp_all add: addr_eq_def scalars_fields_def›)
    show ?thesis
      unfolding solve_scalars_map[where g="?G6 a b"]
      using SW sstep_trans[OF st0 scalar_sstep[OF r0 SW[THEN conjunct2, THEN conjunct2] SW[THEN conjunct2, THEN conjunct1]]]
      by simp
  qed
  let ?G7 = "λa b x. learntsize_adjust_cnt_C_update (λr. learntsize_adjust_start_confl_C (?G6 a b x)) (?G6 a b x)"
  let ?c7 = "λa b. ?c0⦇ctr := (ctr cs)⦇solves := solves (ctr cs) + 1,
                                     learntsize_adjust_cnt := learntsize_adjust_start_confl (cfg cs)⦈,
                      cfg := (cfg cs)⦇max_learnts := MsReal_C.bits_C b, learntsize_adjust_confl := MsReal_C.bits_C a⦈⦈"
  have SC7: "solver_rep (heap_MsSolver_C_map p (λ_. ?G7 a b (sz0 (heap_MsSolver_C s p))) s) p (?c7 a b) ∧
             sstep s p {} (heap_MsSolver_C_map p (λ_. ?G7 a b (sz0 (heap_MsSolver_C s p))) s)" for a b
  proof -
    have sc0: "scalars_fields (heap_MsSolver_C ?s0 p) (heap_MsReal_C ?s0 (spe p)) ?c0"
      by (rule solver_rep_scalars_heap[OF r0])
    have scr: "sint (learntsize_adjust_start_confl_C (heap_MsSolver_C ?s0 p)) = learntsize_adjust_start_confl (cfg cs)"
      using sc0[unfolded scalars_fields_def] by (elim conjE) simp
    have SW: "solver_rep (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0) p (?c7 a b) ∧
              sfp (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0) p = sfp ?s0 p ∧
              lframe (ptr_span p) ?s0 (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0)"
      by (rule solver_scalar_write[OF r0 _ _ crep_scal])
         (use sc0 scr solver_rep_nv[OF r0] in ‹simp_all add: addr_eq_def scalars_fields_def›)
    show ?thesis
      unfolding solve_scalars_map[where g="?G7 a b"]
      using SW sstep_trans[OF st0 scalar_sstep[OF r0 SW[THEN conjunct2, THEN conjunct2] SW[THEN conjunct2, THEN conjunct1]]]
      by simp
  qed
  have su0: "srch_undef0 F0 ?A ?c0" if okc: "ok cs" using solve_start0[OF api okc, of ?A] c0 by simp
  have su7: "srch_undef0 F0 ?A (?c7 a b)" if okc: "ok cs" for a b
    by (rule srch_undef0_scal[OF su0[OF okc] srch_scal_upd]) simp_all
  have T: "ms_solver_solve' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ (r = Result 1 ⟶ nd_ok p cs t)⦄"
  proof -
    have wf: "solver_wf cs" using api by (simp add: API0_def)
    have nf: "¬ failed cs" using solver_wfD(1)[OF wf] by (simp add: W0_def)
    have rvo0: "root_ptr_valid (heap_typing ?s0) out" using rvo ty0 by simp
    show ?thesis
      unfolding sv_fold
      supply ms_real_from_size'_spec[THEN iffD2, OF allI, runs_to_vcg]
        ms_real_from_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
        ms_real_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(simp only: heap_MsSolver_C.read_write_same heap_MsSolver_C.write_comp o_def)?›)
      subgoal by (rule solver_rep_valid[OF rep])
      subgoal using core.root_ptr_valid_ptr_valid[OF rvo0] by simp
      subgoal premises P
      proof -
        let ?t = "heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0"
        note CW = cell_write_step[OF r0 lbool_cell_lframe[of out ?s0 "MsLbool_C 1"] _ xo0 subset_refl]
        have "sstep s p (ptr_span out) ?t" using sstep_trans[OF st0] CW by simp
        moreover have sz: "size_of TYPE(MsLbool_C) = Suc 0" by simp
        ultimately show ?thesis unfolding sz by simp
      qed
      subgoal using NOK by simp
      subgoal
        apply (rule runs_to_weaken[OF solver_fail'_solver[OF SC6[THEN conjunct1], where X="{}"]])
        using sstep_mono[OF sstep_trans[OF SC6[THEN conjunct2]]] by auto
      subgoal premises P for x1 x2 x3 x4 x5
      proof -
        let ?s7 = "heap_MsSolver_C_map p (λ_. ?G7 x3 x2 (sz0 (heap_MsSolver_C s p))) s"
        have okc: "ok cs" using P(2) okr0 by simp
        note R7 = SC7[of x3 x2]
        have r7: "solver_rep ?s7 p (?c7 x3 x2)" and st7: "sstep s p {} ?s7" using R7 by simp_all
        have ty7: "heap_typing ?s7 = heap_typing s"
          by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def)
        have al7: "(x5, x4) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing ?s7)" using P(4) ty7 by simp
        note sfa = stack_alloc_facts[OF al7]
        have xo7: "xloc ?s7 p (ptr_span out)" by (rule xloc_step[OF st7 xo]) (simp add: ty7)
        have ds: "ptr_span out ∩ ptr_span x5 = {}"
          by (rule disj_stack_free[OF xloc_not_sf[OF xo7]]) (use sfa(2) in simp)
        let ?R = "λr t. r = Result (1::8 word) ⟶ nd_ok p cs t"
        have nd7: "nd_eq cs (?c7 x3 x2)" by (simp add: nd_eq_def)
        have W: "sv_body p out x5 ∙ (heap_MsLbool_C.stack_ptr_acquire 1 [MsLbool_C 2] x5 x4 ?s7) ⦃λr t.
                   (∀i<1. root_ptr_valid (heap_typing t) (x5 +⇩p int i)) ∧
                   sstep ?s7 p (ptr_span out) (heap_MsLbool_C.stack_ptr_release 1 x5 t) ∧
                   ?R r (heap_MsLbool_C.stack_ptr_release 1 x5 t)⦄"
        proof (rule lbool_stack_wrapV_s[OF r7 al7, where Y="ptr_span out" and R="?R"])
          fix s1
          assume r1: "solver_rep s1 p (?c7 x3 x2)" and sf1: "sfp s1 p = sfp ?s7 p"
            and rv1: "root_ptr_valid (heap_typing s1) x5" and h1: "heap_MsLbool_C s1 x5 = [MsLbool_C 2] ! 0"
            and sl1: "sloc s1 p (ptr_span x5)" and fr1: "lframe (ptr_span x5) ?s7 s1"
          have xo1: "xloc s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing s1 x = heap_typing ?s7 x)"
            by (rule xloc_frame[OF xo7 fr1 ds sf1])
          have xl1: "xloc s1 p (ptr_span x5 ∪ ptr_span out)" using xo1 sl1 by (auto simp: xloc_def sloc_def)
          have rvo1: "root_ptr_valid (heap_typing s1) out"
            by (rule root_ptr_valid_ty[OF rvo]) (use xo1 ty7 in simp)
          have h2: "heap_MsLbool_C s1 x5 = MsLbool_C 2" using h1 by simp
          note BD = runs_to_partial_runs_to_fuse[OF
            sv_body_nd[OF r1 su7[OF okc] al xl1 rv1 rvo1 h2 ds]
            sv_body_spec0[OF r1 su7[OF okc] al xl1 rv1 rvo1 h2 ds]]
          show "sv_body p out x5 ∙ s1 ⦃λr t. sstep s1 p (ptr_span x5 ∪ ptr_span out) t ∧
                  (∀x∈ptr_span x5. heap_typing t x = heap_typing s1 x) ∧ (∃cs'. solver_rep t p cs') ∧ ?R r t⦄"
            by (rule runs_to_weaken[OF BD]) (use nd_ok_step[OF nd7] in auto)
        next
          fix r t
          assume "?R r t" "ptr_span x5 ∩ sfp t p = {}" "lframe (ptr_span x5) t (heap_MsLbool_C.stack_ptr_release 1 x5 t)"
          then show "?R r (heap_MsLbool_C.stack_ptr_release 1 x5 t)" using nd_ok_frame[of p cs t] by auto
        qed
        show ?thesis
          apply (simp only: One_nat_def[symmetric])
          apply (rule runs_to_weaken[OF W])
          using sstep_trans[OF st7] by simp
      qed
      done
  qed
  show ?thesis by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF T]]) auto
qed

theorem solve_nd_hyp_holds: "solve_nd_hyp q"
  unfolding solve_nd_hyp_def
  apply (intro allI impI)
  subgoal for s cs F0 rp
    by (rule runs_to_partial_weaken[OF ms_solver_solve'_nd]) (auto dest: nd_ok_rep simp: nd_eq_def)
  done

end
