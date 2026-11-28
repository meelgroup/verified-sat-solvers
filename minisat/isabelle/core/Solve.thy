(* C-level specifications of ms_solver_solve and ms_solver_solve_limited
   (core.c) over the AutoCorres2 abstraction.  The search call enters as a
   hypothesis on ms_solver_search' (its C-level spec is in progress,
   Search2.thy); the restart loop, budget test, model copy, final ok update
   and cancel_until(0) are proved here, connected to Search_Steps'
   solve_post.  Floating-point values (luby / search_power base, restart
   limit) come from the opaque float unit. *)
theory Solve
  imports Search Api
begin

section ‹Folding the restart loop›

definition sv_iter where
  "sv_iter solver st = (λ(restart, ret).
   do {
     restart ←
       heap_MsReal_C.guard_with_fresh_stack_ptr 1 (λt. UNIV)
        (λbase⇩p.
            do {
              guard (λs. IS_VALID(MsSolver_C) s solver);
              condition (λs. luby_restart_C (heap_MsSolver_C s solver) ≠ 0)
                (do {
                   base ← gets (λs. restart_inc_C (heap_MsSolver_C s solver));
                   ret'_Bool'1 ← liftE (ms_solver_luby' base restart base⇩p);
                   when (ret'_Bool'1 = 0)
                    (do {
                       ret ← liftE (solver_fail' solver);
                       throw (Inl ret)
                     })
                 })
                (liftE
                  (do {
                     base ← gets (λs. restart_inc_C (heap_MsSolver_C s solver));
                     ret ← search_power' base restart;
                     modify (heap_MsReal_C_update (λh. h(base⇩p := ret)))
                   }));
              x ← gets (λs. sint (restart_first_C (heap_MsSolver_C s solver)));
              ret'struct_MsReal_C'1 ← liftE (ms_real_from_int' x);
              a ← gets (λs. heap_MsReal_C s base⇩p);
              ret'struct_MsReal_C'2 ← liftE (ms_real_mul' a ret'struct_MsReal_C'1);
              limit ← liftE (ms_real_to_int' ret'struct_MsReal_C'2);
              when (MsRealInt_C.ok_C limit = 0 ∨ sint (MsRealInt_C.value_C limit) < 0)
               (do {
                  ret ← liftE (solver_fail' solver);
                  throw (Inl ret)
                });
              ret'_Bool'1 ← liftE (ms_solver_search' solver (sint (MsRealInt_C.value_C limit)) st);
              when (ret'_Bool'1 = 0) (throw (Inl 0));
              ret'_Bool'1 ← liftE (ms_solver_within_budget' solver);
              when (ret'_Bool'1 = 0) (throw (Inr ()));
              when (restart = INT_MAX)
               (do {
                  ret ← liftE (solver_fail' solver);
                  throw (Inl ret)
                });
              liftE (do {
                       guard (λs. 0 ≤ 2147483649 + restart);
                       guard (λs. restart < INT_MAX);
                       return (restart + 1)
                     })
            });
     liftE (do {
              guard (λs. IS_VALID(MsLbool_C) s st);
              a ← gets (λs. heap_MsLbool_C s st);
              ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 2));
              return (restart, ret'_Bool'1)
            })
   })"

definition sv_fin where
  "sv_fin solver out st =
   do {
     guard (λs. IS_VALID(MsSolver_C) s solver);
     ret ← liftE (condition (λs. 1 ≤ sint (verbosity_C (heap_MsSolver_C s solver))) ms_report_rule' skip);
     guard (λs. IS_VALID(MsLbool_C) s st);
     a ← gets (λs. heap_MsLbool_C s st);
     ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
     condition (λs. ret'_Bool'1 ≠ 0)
       (do {
          ret'_Bool'1 ← liftE (ms_vec_copy' (PTR(MsIntVec_C) &(solver→[''assigns_C'']))
                                            (PTR(MsIntVec_C) &(solver→[''model_C''])));
          when (ret'_Bool'1 = 0) (liftE (solver_fail' solver) >>= throw)
        })
       (liftE
         (do {
            a ← gets (λs. heap_MsLbool_C s st);
            ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 1));
            ret ← gets (λs. ret'_Bool'1 ≠ 0 ∧ MsIntVec_C.size_C (conflict_C (heap_MsSolver_C s solver)) = 0);
            when ret (modify (λs. heap_MsSolver_C_map solver
                                    (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s solver)) s))
          }));
     ret'_Bool'1 ← liftE (ms_solver_cancel_until' solver 0);
     when (ret'_Bool'1 = 0) (throw 0);
     liftE (do {
              guard (λs. IS_VALID(MsLbool_C) s out);
              guard (λs. IS_VALID(MsLbool_C) s st)
            });
     modify (heap_MsLbool_C_update (λa. a(out := a st)));
     throw 1
   }"

definition sv_tl where
  "sv_tl solver st restart base⇩p =
            do {
              x ← gets (λs. sint (restart_first_C (heap_MsSolver_C s solver)));
              ret'struct_MsReal_C'1 ← liftE (ms_real_from_int' x);
              a ← gets (λs. heap_MsReal_C s base⇩p);
              ret'struct_MsReal_C'2 ← liftE (ms_real_mul' a ret'struct_MsReal_C'1);
              limit ← liftE (ms_real_to_int' ret'struct_MsReal_C'2);
              when (MsRealInt_C.ok_C limit = 0 ∨ sint (MsRealInt_C.value_C limit) < 0)
               (do {
                  ret ← liftE (solver_fail' solver);
                  throw (Inl ret)
                });
              ret'_Bool'1 ← liftE (ms_solver_search' solver (sint (MsRealInt_C.value_C limit)) st);
              when (ret'_Bool'1 = 0) (throw (Inl 0));
              ret'_Bool'1 ← liftE (ms_solver_within_budget' solver);
              when (ret'_Bool'1 = 0) (throw (Inr ()));
              when (restart = INT_MAX)
               (do {
                  ret ← liftE (solver_fail' solver);
                  throw (Inl ret)
                });
              liftE (do {
                       guard (λs. 0 ≤ 2147483649 + restart);
                       guard (λs. restart < INT_MAX);
                       return (restart + 1)
                     })
            }"

definition sv_bt where
  "sv_bt solver restart =
            do {
              ret'_Bool'1 ← liftE (ms_solver_within_budget' solver);
              when (ret'_Bool'1 = 0) (throw (Inr ()));
              when (restart = INT_MAX)
               (do {
                  ret ← liftE (solver_fail' solver);
                  throw (Inl ret)
                });
              liftE (do {
                       guard (λs. 0 ≤ 2147483649 + restart);
                       guard (λs. restart < INT_MAX);
                       return (restart + 1)
                     })
            }"

definition sv_stk where
  "sv_stk solver st restart =
       heap_MsReal_C.guard_with_fresh_stack_ptr 1 (λt. UNIV)
        (λbase⇩p.
            do {
              guard (λs. IS_VALID(MsSolver_C) s solver);
              condition (λs. luby_restart_C (heap_MsSolver_C s solver) ≠ 0)
                (do {
                   base ← gets (λs. restart_inc_C (heap_MsSolver_C s solver));
                   ret'_Bool'1 ← liftE (ms_solver_luby' base restart base⇩p);
                   when (ret'_Bool'1 = 0)
                    (do {
                       ret ← liftE (solver_fail' solver);
                       throw (Inl ret)
                     })
                 })
                (liftE
                  (do {
                     base ← gets (λs. restart_inc_C (heap_MsSolver_C s solver));
                     ret ← search_power' base restart;
                     modify (heap_MsReal_C_update (λh. h(base⇩p := ret)))
                   }));
              sv_tl solver st restart base⇩p
            })"

definition sv_end where
  "sv_end solver out st =
   do {
     ret'_Bool'1 ← liftE (ms_solver_cancel_until' solver 0);
     when (ret'_Bool'1 = 0) (throw 0);
     liftE (do {
              guard (λs. IS_VALID(MsLbool_C) s out);
              guard (λs. IS_VALID(MsLbool_C) s st)
            });
     modify (heap_MsLbool_C_update (λa. a(out := a st)));
     throw 1
   }"

definition sv_body where
  "sv_body solver out st =
     do {
       ret ← condition (λs. 1 ≤ sint (verbosity_C (heap_MsSolver_C s solver))) ms_report_search_header' skip;
       a ← gets (λs. heap_MsLbool_C s st);
       ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 2));
       finally
        (do {
           try (do {
                  whileLoop (λ(restart, ret) s. ret ≠ 0) (sv_iter solver st) (0, ret'_Bool'1);
                  skip
                });
           sv_fin solver out st
         })
     }"

lemmas sv_fold = ms_solver_solve'_def[folded sv_iter_def sv_fin_def, folded sv_body_def]
lemmas sv_fin_fold = sv_fin_def[folded sv_end_def]
lemmas sv_iter_fold = sv_iter_def[folded sv_tl_def, folded sv_stk_def]
lemmas sv_tl_fold = sv_tl_def[folded sv_bt_def]


section ‹The search call as a hypothesis›

text ‹Normal results of ‹ms_solver_search› (value written to its out cell):
  ‹TRUE› (0) with ‹srch_sat›, ‹FALSE› (1) with ‹srch_false›, ‹UNDEF› (2)
  with ‹srch_undef› (Search_Steps).›
definition sres_ok :: "formula ⇒ lit list ⇒ MsLbool_C ⇒ cst ⇒ bool" where
  "sres_ok F0 A v c ⟷
     (v = MsLbool_C 0 ∧ srch_sat F0 A c) ∨ (v = MsLbool_C 1 ∧ srch_false F0 A c) ∨
     (v = MsLbool_C 2 ∧ srch_undef F0 A c)"

text ‹The total-correctness contract of ‹ms_solver_search› assumed here
  (to be discharged by the search proof, Search2.thy): entered from an
  ‹srch_undef› state with a nonnegative conflict limit (‹ms_solver_solve›
  fails before the call otherwise), it either fails (‹Dead›) or returns 1
  with a normal result in its out cell; frame ‹sstep› plus the out cell.
  The bound on the assumptions keeps the decision level (at most
  ‹|A| + nv›) below ‹INT_MAX› (‹search_hyp_holds› in Search3).›
definition search_hyp :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ bool" where
  "search_hyp F0 A p ⟷ (∀u c lim st. solver_rep u p c ⟶ srch_undef F0 A c ⟶ length A < 2^30 ⟶
       0 ≤ lim ⟶ lim ≤ INT_MAX ⟶ sloc u p (ptr_span st) ⟶ IS_VALID(MsLbool_C) u st ⟶
       ms_solver_search' p lim st ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
          (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          ((r = Result 0 ∧ Dead t p) ∨
           (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c')))⦄)"

lemma sres_ok_hook: "sres_ok F0 A v c ⟹ hook_ok c"
  by (auto simp: sres_ok_def srch_sat_def srch_false_def srch_undef_def SL_def solver_wf_def
                 solver_wf_m7_def W11_def hook_ok_def)

lemma sres_ok_lb: "sres_ok F0 A v c ⟹ v = MsLbool_C 0 ∨ v = MsLbool_C 1 ∨ v = MsLbool_C 2"
  by (auto simp: sres_ok_def)


section ‹One restart: limit, search, budget›

definition svQ :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsLbool_C ptr ⇒ lifted_globals ⇒ bool" where
  "svQ F0 A p st t ⟷ (∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c')"

definition svR where
  "svR F0 A p st (restart :: int) r t ⟷
     (∀rs'. r = Result rs' ⟶ rs' = restart + 1 ∧ restart < INT_MAX ∧ svQ F0 A p st t) ∧
     (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧
     (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t)"

lemma sstep0_typing:
  "sstep u p {} t ⟹ sloc u p X ⟹ ∀x∈X. heap_typing t x = heap_typing u x"
  using sstep_lframe_xloc[of u p "{}" t X] lframe_typing_out by (fastforce simp: xloc_def sloc_def)

lemma search_hyp_D:
  assumes "search_hyp F0 A p" "solver_rep u p c" "srch_undef F0 A c" "length A < 2^30"
    "sloc u p (ptr_span st)" "IS_VALID(MsLbool_C) u st" "0 ≤ lim" "lim ≤ INT_MAX"
  shows "ms_solver_search' p lim st ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
          (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ svQ F0 A p st t))⦄"
  using assms unfolding search_hyp_def svQ_def by blast

lemma sloc_xloc: "sloc = xloc"
  by (simp add: fun_eq_iff sloc_def xloc_def)

lemma sv_bt_spec:
  assumes q: "svQ F0 A p st t0" and r0: "0 ≤ restart" and r1: "restart ≤ INT_MAX"
  shows "sv_bt p restart ∙ t0 ⦃λr t. sstep t0 p {} t ∧ (∃c'. solver_rep t p c') ∧
           (∀rs'. r = Result rs' ⟶ rs' = restart + 1 ∧ restart < INT_MAX ∧ t = t0) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ t = t0)⦄"
proof -
  obtain c' where rep: "solver_rep t0 p c'" and so: "sres_ok F0 A (heap_MsLbool_C t0 st) c'"
    using q by (auto simp: svQ_def)
  show ?thesis
    unfolding sv_bt_def
    supply runs_to_weaken[OF ms_solver_within_budget'_spec[OF rep sres_ok_hook[OF so]], runs_to_vcg]
      runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"], runs_to_vcg]
    apply runs_to_vcg
    using rep r0 r1 by (auto simp: INT_MAX_def)
qed

lemma sv_tl_spec:
  assumes rep: "solver_rep u p c" and su: "srch_undef F0 A c" and al: "length A < 2^30"
    and H: "search_hyp F0 A p" and st: "sloc u p (ptr_span st)" "IS_VALID(MsLbool_C) u st"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_tl p st restart b ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p st restart r t⦄"
proof -
  have fail: "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x)"
    if "sstep u p {} t" for t
    using sstep_mono[OF that] sstep0_typing[OF that st(1)] by simp
  have bt: "sv_bt p restart ∙ t0 ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p st restart r t⦄"
    if s0: "sstep u p (ptr_span st) t0" "∀x∈ptr_span st. heap_typing t0 x = heap_typing u x"
       "svQ F0 A p st t0" for t0
  proof (rule runs_to_weaken[OF sv_bt_spec[OF s0(3) r0(1) r0(2)]])
    fix r t
    assume P: "sstep t0 p {} t ∧ (∃c'. solver_rep t p c') ∧
           (∀rs'. r = Result rs' ⟶ rs' = restart + 1 ∧ restart < INT_MAX ∧ t = t0) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ t = t0)"
    have xl: "xloc t0 p (ptr_span st)" by (rule xloc_step[OF s0(1) st(1)[unfolded sloc_xloc] s0(2)])
    have L: "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing t0 x)"
      by (rule sstep_trans_local[OF s0(1)]) (use P xl in ‹auto simp: xloc_def›)
    show "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
          (∃c'. solver_rep t p c') ∧ svR F0 A p st restart r t"
      using L P s0 by (auto simp: svR_def)
  qed
  show ?thesis
    unfolding sv_tl_fold
    supply ms_real_from_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_to_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
      runs_to_weaken[OF search_hyp_D[OF H rep su al st], runs_to_vcg]
      runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(fastforce simp: svR_def dest: fail)?›)
    apply (rule bt; simp)
    done
qed


section ‹Cells: validity from typing on the span›

lemma root_ptr_valid_ty:
  fixes q :: "'a::mem_type ptr"
  assumes r: "root_ptr_valid d q" and ty: "∀x∈ptr_span q. d' x = d x"
  shows "root_ptr_valid d' q"
  using r ty unfolding root_ptr_valid_def valid_root_footprint_def valid_footprint_def Let_def
  by (auto simp: size_of_def intvl_def)


section ‹The restart step with its stack cell for the base›

lemma sstep_typing_out:
  assumes "sstep s p Y t" "xloc s p X" "X ∩ Y = {}"
  shows "∀x∈X. heap_typing t x = heap_typing s x"
proof -
  obtain A where "lframe A s t" "X ∩ A ⊆ Y" using sstep_lframe_xloc[OF assms(1,2)] by blast
  then show ?thesis using assms(3) lframe_typing_out by blast
qed

text ‹Copy of Assign4's ‹real_stack_wrapV› (Assign4 is not imported).›
lemma real_stack_wrapV_s:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsReal_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsReal_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                xloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsReal_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsReal_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsReal_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. root_ptr_valid (heap_typing t) ptr ∧
           sstep s p Y (heap_MsReal_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsReal_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsReal_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using real_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsReal_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "xloc ?s1 p (ptr_span ptr)" unfolding xloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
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
    let ?t3 = "heap_MsReal_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule real_stack_release_local[OF al tyt])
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
    have rvt: "root_ptr_valid (heap_typing t) ptr" by (rule root_ptr_valid_cong[OF rv1]) (use P in auto)
    then show "root_ptr_valid (heap_typing t) ptr ∧ sstep s p Y ?t3 ∧ R r ?t3" using Rst[OF _ djt lr] P ‹sstep s p Y ?t3› by blast
  qed
qed

lemma real_cell_lframe: "lframe (ptr_span q) s (heap_MsReal_C_update (λh. h(q := w)) s)"
  by (rule lframe_heap_MsReal_C_upd0) simp

lemmas real_cell_lframe' = real_cell_lframe[simplified]

lemma svR_rep: "svR F0 A p st restart r t ⟹ ∃c'. solver_rep t p c'"
  apply (cases r rule: exception_or_result_cases)
   apply (auto simp: svR_def svQ_def Dead_def default_option_def)
  subgoal for e by (cases e; simp) (metis sum.exhaust)
  done

lemma svR_frame:
  assumes R: "svR F0 A p st restart r t" and fr: "lframe X t t'" and d: "X ∩ sfp t p = {}"
    and ds: "ptr_span st ∩ X = {}"
  shows "svR F0 A p st restart r t'"
proof -
  have Q: "svQ F0 A p st t'" if q: "svQ F0 A p st t"
  proof -
    obtain c' where "solver_rep t p c'" "sres_ok F0 A (heap_MsLbool_C t st) c'" using q unfolding svQ_def by blast
    moreover have "heap_MsLbool_C t' st = heap_MsLbool_C t st"
      using fr ds by (simp add: lframe_def heaps_agree_def Int_commute)
    ultimately show ?thesis using solver_rep_frame[OF _ fr d] by (auto simp: svQ_def)
  qed
  show ?thesis using R Q Dead_frame[OF _ fr d] by (auto simp: svR_def)
qed

lemma sv_stk_spec:
  assumes rep: "solver_rep u p c" and su: "srch_undef F0 A c" and al: "length A < 2^30"
    and H: "search_hyp F0 A p" and st: "sloc u p (ptr_span st)" "IS_VALID(MsLbool_C) u st"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_stk p st restart ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p st restart r t⦄"
  unfolding sv_stk_def
  apply (rule MsReal_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d ptr vs
  proof -
    have al': "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing u)" using PA by (simp add: One_nat_def)
    let ?R = "λr t. (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ svR F0 A p st restart r t"
    have xst: "xloc u p (ptr_span st)" using st(1) by (simp add: sloc_xloc)
    have ds: "ptr_span st ∩ ptr_span ptr = {}"
      by (rule disj_stack_free[OF xloc_not_sf[OF xst]]) (use stack_alloc_facts(2)[OF al'] in simp)
    show ?thesis
      apply (rule runs_to_weaken[OF real_stack_wrapV_s[OF rep al', where Y="ptr_span st" and R="?R"]])
        defer
      subgoal premises P for r t
      proof -
        have "ptr_span st ∩ ptr_span ptr = {}" "ptr_span ptr ∩ ptr_span st = {}" using ds by blast+
        then show ?thesis
          using svR_frame[OF P(1)[THEN conjunct2] P(3) P(2)] typing_keep[OF P(1)[THEN conjunct1] P(3)] by simp
      qed
      subgoal for r t using svR_rep by auto
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and sf1: "sfp s1 p = sfp u p" and vb: "IS_VALID(MsReal_C) s1 ptr"
          and xb: "xloc s1 p (ptr_span ptr)" and fr1: "lframe (ptr_span ptr) u s1"
          using P by simp_all
        have xs1: "xloc s1 p (ptr_span st) ∧ (∀x∈ptr_span st. heap_typing s1 x = heap_typing u x)"
          by (rule xloc_frame[OF xst fr1 ds sf1])
        have xX: "xloc s1 p (ptr_span ptr ∪ ptr_span st)" using xb xs1 by (auto simp: xloc_def)
        have K: "sv_tl p st restart ptr ∙ s2 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span st) t ∧
                   (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧ ?R r t⦄"
          if f2: "lframe (ptr_span ptr) s1 s2" and t2: "heap_typing s2 = heap_typing s1" for s2
        proof -
          note CW = cell_write_step[OF r1 f2 t2 xX Un_upper1]
          have xs2: "xloc s2 p (ptr_span st)" using xs1 CW t2 by (auto simp: xloc_def)
          have vs2: "IS_VALID(MsLbool_C) s2 st"
            using st(2) t2 lframe_valid[OF fr1, of st] ds by (simp add: Int_commute)
          show ?thesis
          proof (rule runs_to_weaken[OF sv_tl_spec[OF CW[THEN conjunct1] su al H xs2[folded sloc_xloc] vs2 r0]])
            fix r t
            assume Q: "sstep s2 p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing s2 x) ∧
                       (∃c'. solver_rep t p c') ∧ svR F0 A p st restart r t"
            have xX2: "xloc s2 p (ptr_span ptr ∪ ptr_span st)" using xX CW t2 by (auto simp: xloc_def)
            have "sstep s1 p (ptr_span ptr ∪ ptr_span st) t"
              by (rule sstep_trans_xloc[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1]]) (use Q xX2 in auto)
            moreover have "∀x∈ptr_span ptr. heap_typing t x = heap_typing s2 x"
              by (rule sstep_typing_out[OF Q[THEN conjunct1]]) (use xb t2 CW ds in ‹auto simp: xloc_def›)
            ultimately show "sstep s1 p (ptr_span ptr ∪ ptr_span st) t ∧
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
            have xXt: "xloc t p (ptr_span ptr ∪ ptr_span st)" by (rule xloc_step[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1] xX]) (use CW in blast)
            have FP: "sstep s1 p (ptr_span ptr ∪ ptr_span st) t' ∧ (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧
                      (∀x∈ptr_span st. heap_typing t' x = heap_typing u x)" if "sstep t p {} t'" for t'
            proof -
              have "sstep s1 p (ptr_span ptr ∪ ptr_span st) t'"
                by (rule sstep_trans_xloc[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1] sstep_mono[OF that] _ xXt]) auto
              moreover have "∀x∈ptr_span ptr ∪ ptr_span st. heap_typing t' x = heap_typing t x"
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


section ‹One loop iteration and the restart loop›

lemma lb_eqs:
  assumes "v = MsLbool_C 0 ∨ v = MsLbool_C 1 ∨ v = MsLbool_C 2"
  shows "(ms_lbool_equal' v (MsLbool_C 2) ≠ 0) = (v = MsLbool_C 2)"
    "(ms_lbool_equal' v (MsLbool_C 0) ≠ 0) = (v = MsLbool_C 0)"
    "(ms_lbool_equal' v (MsLbool_C 1) ≠ 0) = (v = MsLbool_C 1)"
  using assms by (auto simp: ms_lbool_equal'_spec lbool_eq_def)

lemma svQ_lb: "svQ F0 A p st t ⟹
    heap_MsLbool_C t st = MsLbool_C 0 ∨ heap_MsLbool_C t st = MsLbool_C 1 ∨ heap_MsLbool_C t st = MsLbool_C 2"
  by (auto simp: svQ_def dest: sres_ok_lb)

definition svI where
  "svI F0 A p st (rs :: int) (b :: 8 word) t ⟷ 0 ≤ rs ∧ rs ≤ INT_MAX ∧ svQ F0 A p st t ∧
     (b ≠ 0 ⟷ heap_MsLbool_C t st = MsLbool_C 2)"

lemma sv_iter_spec:
  assumes rep: "solver_rep u p c" and su: "srch_undef F0 A c" and al: "length A < 2^30"
    and H: "search_hyp F0 A p" and st: "sloc u p (ptr_span st)" "root_ptr_valid (heap_typing u) st"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_iter p st (restart, b) ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           (∀rs' b'. r = Result (rs', b') ⟶ rs' = restart + 1 ∧ svI F0 A p st rs' b' t) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t)⦄"
proof -
  have vs: "IS_VALID(MsLbool_C) u st" by (rule core.root_ptr_valid_ptr_valid[OF st(2)])
  have vt: "IS_VALID(MsLbool_C) t st" if "∀x∈ptr_span st. heap_typing t x = heap_typing u x" for t
    by (rule core.root_ptr_valid_ptr_valid[OF root_ptr_valid_ty[OF st(2)]]) (use that in simp)
  show ?thesis
    unfolding sv_iter_fold
    apply (simp only: prod.case)
    supply runs_to_weaken[OF sv_stk_spec[OF rep su al H st(1) vs r0], runs_to_vcg]
    apply runs_to_vcg
    using vt svR_rep lb_eqs(1)[OF svQ_lb] r0 by (auto simp: svR_def svI_def ms_lbool_equal'_spec lbool_eq_def)
qed


definition svL where
  "svL F0 A p st r t ⟷
     (∀v. r = Result v ⟶ svQ F0 A p st t) ∧ (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧
     (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t)"

lemma sv_loop_spec:
  assumes rep: "solver_rep u p c" and al: "length A < 2^30"
    and H: "search_hyp F0 A p" and st: "sloc u p (ptr_span st)" "root_ptr_valid (heap_typing u) st"
    and hu: "heap_MsLbool_C u st = MsLbool_C 2" "srch_undef F0 A c" and b0: "b0 ≠ 0"
  shows "whileLoop (λ(restart, ret) s. ret ≠ 0) (sv_iter p st) (0, b0) ∙ u ⦃λr t.
           sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ svL F0 A p st r t⦄"
proof -
  let ?I = "λr t. sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ (∀rs b. r = Result (rs, b) ⟶ svI F0 A p st rs b t) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t)"
  have xs: "xloc u p (ptr_span st)" using st(1) by (simp add: sloc_xloc)
  show ?thesis
  proof (rule runs_to_whileLoop_exn[where I="?I" and R="measure (λ((rs, b), t). nat (INT_MAX - rs))"])
    show "wf (measure (λ((rs, b), t). nat (INT_MAX - rs)))" by simp
    show "?I (Result (0, b0)) u"
      using rep hu b0 by (auto simp: svI_def svQ_def sres_ok_def INT_MAX_def)
  next
    fix a t assume "¬ (case a of (restart, ret) ⇒ λs. ret ≠ 0) t" "?I (Result a) t"
    then show "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ svL F0 A p st (Result a) t"
      by (cases a) (auto simp: svL_def svI_def)
  next
    fix a t assume "?I (Exn a) t"
    then show "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ svL F0 A p st (Exn a) t"
      by (auto simp: svL_def)
  next
    fix a t assume C: "(case a of (restart, ret) ⇒ λs. ret ≠ 0) t" and I: "?I (Result a) t"
    obtain rs b where a: "a = (rs, b)" by (cases a)
    have s1: "sstep u p (ptr_span st) t" and ty1: "∀x∈ptr_span st. heap_typing t x = heap_typing u x"
      and sv: "svI F0 A p st rs b t" using I a by auto
    have bn: "b ≠ 0" using C a by simp
    obtain c1 where r1: "solver_rep t p c1" and su1: "srch_undef F0 A c1"
      using sv bn by (auto simp: svI_def svQ_def sres_ok_def)
    have rr: "0 ≤ rs" "rs ≤ INT_MAX" using sv by (auto simp: svI_def)
    have xt: "xloc t p (ptr_span st)" by (rule xloc_step[OF s1 xs ty1])
    have rvt: "root_ptr_valid (heap_typing t) st" by (rule root_ptr_valid_ty[OF st(2)]) (use ty1 in simp)
    show "sv_iter p st a ∙ t ⦃λr t'. ?I r t' ∧ (∀b. r = Result b ⟶ ((b, t'), a, t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs)))⦄"
      unfolding a
    proof (rule runs_to_weaken[OF sv_iter_spec[OF r1 su1 al H xt[folded sloc_xloc] rvt rr]])
      fix r t'
      assume Q: "sstep t p (ptr_span st) t' ∧ (∀x∈ptr_span st. heap_typing t' x = heap_typing t x) ∧
           (∃c'. solver_rep t' p c') ∧
           (∀rs' b'. r = Result (rs', b') ⟶ rs' = rs + 1 ∧ svI F0 A p st rs' b' t') ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t' p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t')"
      have "sstep u p (ptr_span st) t'"
        by (rule sstep_trans_xloc[OF s1 Q[THEN conjunct1] subset_refl xt])
      moreover have "∀x∈ptr_span st. heap_typing t' x = heap_typing u x" using Q ty1 by simp
      moreover have "∀b'. r = Result b' ⟶ ((b', t'), (rs, b), t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs))"
        using Q rr by (auto simp: svI_def)
      ultimately show "?I r t' ∧ (∀b'. r = Result b' ⟶ ((b', t'), (rs, b), t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs)))"
        using Q by (auto simp: svI_def)
    qed
  qed
qed


section ‹The end of solve: model copy, ok update, cancel_until(0), result›

fun sres_enc :: "sres ⇒ MsLbool_C" where
  "sres_enc SR_True = MsLbool_C 0" | "sres_enc SR_False = MsLbool_C 1" | "sres_enc SR_Undef = MsLbool_C 2"

text ‹‹cancel_until(0)› at level 0 is the identity, for which ‹cancel_heap›
  need not hold; the two finishing theorems of Search_Steps in that case.›
lemma solve_finish_sat0:
  assumes ss: "srch_sat F0 A cs" and d: "dl cs = 0"
  shows "solve_post F0 A SR_True (cs⦇model := ass cs⦈)"
proof -
  let ?m = "cs⦇model := ass cs⦈"
  have sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and aa: "∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v" using ss by (simp_all add: srch_sat_def)
  note S = SLD[OF sl] and W = solver_wfD[OF S(1)]
  have wfm: "solver_wf ?m"
    by (rule wf_frame[OF S(1)]) (use W(9) in ‹simp_all add: W8_def›)
  have am: "AINV F0 ?m" using S(4) AINV_cong[OF alpha_cong, of ?m cs] by simp
  have dm: "DC ?m" using S(6) by (simp add: DC_def clits_def cl_def)
  have len: "length (ass cs) = nv cs" "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}" using W(1) by (simp_all add: W0_def)
  have mod: "∀σ. (∀v<nv cs. ass cs ! v ≠ 2 ⟶ σ v = (ass cs ! v = 0)) ⟶
             models σ F0 ∧ (∀a∈set A. lit_true σ a)"
    using srch_sat_model[OF ss] by blast
  show ?thesis
    using wfm am dm len mod aa S(3,7) q d by (simp add: solve_post_def API_def assigned_def dl_def)
qed

lemma solve_finish_false0:
  assumes sf: "srch_false F0 A cs" and d: "dl cs = 0"
  shows "solve_post F0 A SR_False (false_fix cs)"
proof (cases "confl cs = []")
  case True
  let ?f = "cs⦇ok := False⦈"
  have m7: "solver_wf_m7 cs" and u: "¬ satisfiable F0" and dc: "DC cs" and a: "asm cs = A"
    using sf True by (simp_all add: srch_false_def)
  have wf: "solver_wf ?f" by (rule wf_set_not_ok[OF m7])
  have af: "AINV F0 ?f" using u by (simp add: AINV_def ainv_def)
  have df: "DC ?f" using dc by (simp add: DC_def clits_def cl_def)
  show ?thesis
    using wf af df True u a d by (simp add: false_fix_def solve_post_def API_def dl_def)
next
  case False
  have F: "solver_wf cs" "ok cs" "qh cs = length (trail cs)" "F0 ⊨c confl cs"
    "∀l∈set (confl cs). lit_neg l ∈ set A" "AINV F0 cs" "DC cs" "asm cs = A" "¬ sat_under F0 A"
    using sf False by (simp_all add: srch_false_def)
  show ?thesis using F False d by (simp add: false_fix_def solve_post_def API_def dl_def)
qed


lemma lbool_cell_lframe: "lframe (ptr_span q) s (heap_MsLbool_C_update (λh. h(q := w)) s)"
  by (rule lframe_heap_MsLbool_C_upd0) simp

lemma sstep_lbool_val:
  assumes "sstep s p {} t" "xloc s p X" "ptr_span q ⊆ X"
  shows "heap_MsLbool_C t q = heap_MsLbool_C s q"
proof -
  obtain A where fr: "lframe A s t" and xa: "X ∩ A ⊆ {}" using sstep_lframe_xloc[OF assms(1,2)] by blast
  have d: "ptr_span q ∩ A = {}" using xa assms(3) by blast
  then show ?thesis using fr by (simp add: lframe_def heaps_agree_def)
qed

definition finR where
  "finR F0 A p out r t ⟷ (∀v. r ≠ Result v) ∧
     (∀e. r = Exn e ⟶ (e = 0 ∧ Dead t p) ∨
        (e = 1 ∧ (∃c' res. solver_rep t p c' ∧ solve_post F0 A res c' ∧ heap_MsLbool_C t out = sres_enc res)))"

lemma sv_end_spec:
  assumes rep: "solver_rep t1 p c1" and W: "W0 c1" "W1 c1" "W2 c1"
    and PP: "dl c1 = 0 ⟹ solve_post F0 A res c1"
    and PQ: "⋀H IX. cancel_heap c1 0 H IX ⟹ solve_post F0 A res (cancel c1 0 H IX)"
    and hst: "heap_MsLbool_C t1 st = sres_enc res"
    and xl: "xloc t1 p (ptr_span st ∪ ptr_span out)"
    and rvs: "root_ptr_valid (heap_typing t1) st" and rvo: "root_ptr_valid (heap_typing t1) out"
  shows "sv_end p out st ∙ t1 ⦃λr t. sstep t1 p (ptr_span out) t ∧
           (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing t1 x) ∧
           (∃c'. solver_rep t p c') ∧ finR F0 A p out r t⦄"
proof -
  note P = cu_pre_W012[OF W]
  have xo: "xloc t1 p (ptr_span out)" using xl by (auto simp: xloc_def)
  have WR: "(∃c'. solver_rep t' p c' ∧ solve_post F0 A res c') ∧ heap_MsLbool_C t' out = sres_enc res ∧
            sstep t1 p (ptr_span out) t' ∧ (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing t1 x) ∧
            (∃c'. solver_rep t' p c')"
    if t': "t' = heap_MsLbool_C_update (λa. a(out := a st)) t" and st0: "sstep t1 p {} t"
      and rt: "solver_rep t p c2" and sp: "solve_post F0 A res c2" for t c2 t'
  proof -
    have ty: "∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing t1 x" by (rule sstep_xloc_ty[OF st0 xl])
    have xot: "xloc t p (ptr_span out)" by (rule xloc_step[OF st0 xo]) (use ty in simp)
    have vst: "heap_MsLbool_C t st = sres_enc res" using sstep_lbool_val[OF st0 xl] hst by simp
    have t'': "t' = heap_MsLbool_C_update (λh. h(out := heap_MsLbool_C t st)) t" using t' by (simp add: fun_upd_def)
    note CW = cell_write_step[OF rt lbool_cell_lframe[of out t "heap_MsLbool_C t st", folded t''] _ xot subset_refl]
    have CW': "solver_rep t' p c2 ∧ sfp t' p = sfp t p ∧ sstep t p (ptr_span out) t' ∧
               (∀x∈ptr_span out. heap_typing t' x = heap_typing t x)" by (rule CW) (simp add: t'')
    have "sstep t1 p (ptr_span out) t'" by (rule sstep_trans[OF st0 CW'[THEN conjunct2, THEN conjunct2, THEN conjunct1]])
    moreover have "heap_MsLbool_C t' out = sres_enc res" using vst by (simp add: t')
    moreover have "∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing t1 x" using ty by (simp add: t'')
    ultimately show ?thesis using CW' sp by blast
  qed
  have CU: "ms_solver_cancel_until' p 0 ∙ t1 ⦃λr t. sstep t1 p {} t ∧
      ((r = Result 1 ∧ (∃c2. solver_rep t p c2 ∧ solve_post F0 A res c2)) ∨ (r = Result 0 ∧ Dead t p))⦄"
    apply (rule runs_to_weaken[OF ms_solver_cancel_until'_spec[OF rep _ P(7,1-6), where lev=0]])
    using P(8) PP PQ rep by (auto simp: dl_def split: if_splits)
  have ty: "∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing t1 x" if "sstep t1 p {} t" for t
    by (rule sstep_xloc_ty[OF that xl])
  have vv: "IS_VALID(MsLbool_C) t out ∧ IS_VALID(MsLbool_C) t st" if "sstep t1 p {} t" for t
    using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_ty[OF rvo]] core.root_ptr_valid_ptr_valid[OF root_ptr_valid_ty[OF rvs]]
      ty[OF that] by simp
  show ?thesis
    unfolding sv_end_def
    supply runs_to_weaken[OF CU, runs_to_vcg]
    apply runs_to_vcg
    subgoal using vv by blast
    subgoal using vv by blast
    subgoal using WR[OF refl] by simp
    subgoal for t c2 x using ty[of t] by simp
    subgoal for t c2 x using ty[of t] by simp
    subgoal using WR[OF refl] by blast
    subgoal using WR[OF refl] by (simp add: finR_def) blast
    subgoal using sstep_mono by fastforce
    subgoal for t x using ty[of t] by simp
    subgoal for t x using ty[of t] by simp
    subgoal by (auto simp: Dead_def)
    subgoal by (simp add: finR_def)
    done
qed


lemma map_sint_woi: "irange xs ⟹ map (λx. sint (word_of_int x :: 32 word)) xs = xs"
  by (rule nth_equalityI) (simp_all add: irange_sint)

lemma scalar_sstep:
  assumes r: "solver_rep s p cs" and fr: "lframe (ptr_span p) s t" and e: "sfp t p = sfp s p"
  shows "sstep s p {} t"
  unfolding sstep_def
  by (rule exI[of _ "{}"]) (use fr e span_sfp[of p s] in ‹auto simp: sfresh_def elim: lframe_mono›)

lemma sv_fin_spec:
  assumes q: "svQ F0 A p st u" and xl: "xloc u p (ptr_span st ∪ ptr_span out)"
    and rvs: "root_ptr_valid (heap_typing u) st" and rvo: "root_ptr_valid (heap_typing u) out"
  shows "sv_fin p out st ∙ u ⦃λr t. sstep u p (ptr_span out) t ∧
           (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ finR F0 A p out r t⦄"
proof -
  obtain c where rep: "solver_rep u p c" and so: "sres_ok F0 A (heap_MsLbool_C u st) c"
    using q by (auto simp: svQ_def)
  let ?Post = "λr t. sstep u p (ptr_span out) t ∧
           (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ finR F0 A p out r t"
  have END: "sv_end p out st ∙ t1 ⦃?Post⦄"
    if s1: "sstep u p {} t1" and r1: "solver_rep t1 p c1" and W: "W0 c1" "W1 c1" "W2 c1"
      and PP: "dl c1 = 0 ⟹ solve_post F0 A res c1"
      and PQ: "⋀H IX. cancel_heap c1 0 H IX ⟹ solve_post F0 A res (cancel c1 0 H IX)"
      and hu: "heap_MsLbool_C u st = sres_enc res" for t1 c1 res
  proof -
    have ty1: "∀x∈ptr_span st ∪ ptr_span out. heap_typing t1 x = heap_typing u x" by (rule sstep_xloc_ty[OF s1 xl])
    have xl1: "xloc t1 p (ptr_span st ∪ ptr_span out)" by (rule xloc_step[OF s1 xl ty1])
    have h1: "heap_MsLbool_C t1 st = sres_enc res" using sstep_lbool_val[OF s1 xl] hu by simp
    have rv: "root_ptr_valid (heap_typing t1) st" "root_ptr_valid (heap_typing t1) out"
      using root_ptr_valid_ty[OF rvs, of "heap_typing t1"] root_ptr_valid_ty[OF rvo, of "heap_typing t1"] ty1 by auto
    show ?thesis
    proof (rule runs_to_weaken[OF sv_end_spec[OF r1 W PP PQ h1 xl1 rv]])
      fix r t
      assume E: "sstep t1 p (ptr_span out) t ∧ (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing t1 x) ∧
           (∃c'. solver_rep t p c') ∧ finR F0 A p out r t"
      show "?Post r t" using sstep_trans[OF s1, of "ptr_span out" t] E ty1 by auto
    qed
  qed
  have FAIL: "solver_fail' p ∙ u ⦃λr t. ∀v. r = Result v ⟶ throw v ∙ t ⦃?Post⦄⦄"
    apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"]])
    apply (intro allI impI)
    apply (elim conjE)
    apply simp
    apply runs_to_vcg
    subgoal premises P for v t
    proof -
      have s0: "sstep u p {} t" and d: "Dead t p" using P by simp_all
      have "sstep u p (ptr_span out) t" using sstep_mono[OF s0] by simp
      moreover have "∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing u x"
        by (rule sstep_xloc_ty[OF s0 xl])
      ultimately show ?thesis using d P by (simp add: finR_def Dead_def) blast
    qed
    done
  have vu: "IS_VALID(MsSolver_C) u p" "IS_VALID(MsLbool_C) u st"
    using solver_rep_valid[OF rep] core.root_ptr_valid_ptr_valid[OF rvs] by simp_all
  note lbs = lb_eqs[OF sres_ok_lb[OF so]]
  have csz: "(MsIntVec_C.size_C (conflict_C (heap_MsSolver_C u p)) = 0) = (confl c = [])"
  proof -
    have "length (confl c) = unat (MsIntVec_C.size_C (conflict_C (heap_MsSolver_C u p)))"
      using irep_len[OF solver_rep_ivec[OF rep, of IConflict]] by simp
    then show ?thesis by (metis length_0_conv unat_eq_zero)
  qed
  consider (T) "heap_MsLbool_C u st = MsLbool_C 0" "srch_sat F0 A c"
    | (F) "heap_MsLbool_C u st = MsLbool_C 1" "srch_false F0 A c"
    | (U) "heap_MsLbool_C u st = MsLbool_C 2" "srch_undef F0 A c"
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
    have eq: "iupd IModel (λ_. map sint (map word_of_int (ass c) :: 32 word list)) c = ?c1"
      using map_sint_woi[OF ir] by (simp add: comp_def)
    show ?thesis
      unfolding sv_fin_fold
      supply runs_to_weaken[OF ms_vec_copy'_solver[OF rep _ _ rs dis, simplified], runs_to_vcg]
        ms_report_rule'_spec[THEN iffD2, runs_to_vcg] T(1)[simp] ms_lbool_equal'_spec[simp] lbool_eq_def[simp]
      apply runs_to_vcg
      apply (all ‹(rule vu)?›)
      subgoal premises P for t
      proof -
        have s1: "sstep u p {} t" and r1: "solver_rep t p ?c1" using P eq by simp_all
        show ?thesis
          by (rule END[OF s1 r1 W1(1-3), of SR_True])
             (use solve_finish_sat0[OF T(2)] solve_finish_sat[OF T(2)] T(1) in ‹simp_all add: dl_def›)
      qed
      subgoal by (rule runs_to_weaken[OF FAIL]) simp
      subgoal premises P for t
      proof -
        have s1: "sstep u p {} t" and r1: "solver_rep t p ?c1" using P eq by simp_all
        show ?thesis
          by (rule END[OF s1 r1 W1(1-3), of SR_True])
             (use solve_finish_sat0[OF T(2)] solve_finish_sat[OF T(2)] T(1) in ‹simp_all add: dl_def›)
      qed
      subgoal by (rule runs_to_weaken[OF FAIL]) simp
      done
  next
    case F
    have m7: "solver_wf_m7 c" using F(2) by (simp add: srch_false_def)
    have oth: "crep v p cc (c⦇ok := False⦈) = crep v p cc c" for v cc
      apply (cases cc)
      subgoal for f by (cases f) simp_all
      subgoal for f by (cases f) simp_all
      by simp_all
    have dlf: "dl (false_fix c) = dl c" by (simp add: false_fix_def dl_def)
    have WRT: "sv_end p out st ∙ (heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C u p)) u) ⦃?Post⦄"
      if e: "confl c = []"
    proof -
      have SW: "solver_rep (heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C u p)) u) p (c⦇ok := False⦈) ∧
                sfp (heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C u p)) u) p = sfp u p ∧
                lframe (ptr_span p) u (heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C u p)) u)"
        by (rule solver_scalar_write[OF rep _ _ oth])
           (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
      have ff: "false_fix c = c⦇ok := False⦈" using e by (simp add: false_fix_def)
      have wf1: "solver_wf (c⦇ok := False⦈)" by (rule wf_set_not_ok[OF m7])
      note W1 = solver_wfD[OF wf1]
      show ?thesis
        by (rule END[OF scalar_sstep[OF rep SW[THEN conjunct2, THEN conjunct2] SW[THEN conjunct2, THEN conjunct1]]
                        SW[THEN conjunct1] W1(1-3), of SR_False])
           (use solve_finish_false0[OF F(2)] solve_finish_false[OF F(2)] F(1) ff dlf in ‹simp_all add: dl_def›)
    qed
    have NW: "sv_end p out st ∙ u ⦃?Post⦄" if e: "confl c ≠ []"
    proof -
      have ff: "false_fix c = c" using e by (simp add: false_fix_def)
      have wf1: "solver_wf c" using F(2) e by (simp add: srch_false_def)
      note W1 = solver_wfD[OF wf1]
      show ?thesis
        by (rule END[OF sstep_refl rep W1(1-3), of SR_False])
           (use solve_finish_false0[OF F(2)] solve_finish_false[OF F(2)] F(1) ff in ‹simp_all add: dl_def›)
    qed
    show ?thesis
      unfolding sv_fin_fold
      supply ms_report_rule'_spec[THEN iffD2, runs_to_vcg] F(1)[simp] ms_lbool_equal'_spec[simp] lbool_eq_def[simp]
        csz[simplified, simp]
      apply runs_to_vcg
      apply (all ‹(rule vu)?›)
      apply (all ‹(rule WRT NW; simp)?›)
      done
  next
    case U
    have sl: "SL F0 A c" using U(2) by (simp add: srch_undef_def)
    note Wc = solver_wfD[OF SLD(1)[OF sl]]
    show ?thesis
      unfolding sv_fin_fold
      supply ms_report_rule'_spec[THEN iffD2, runs_to_vcg] U(1)[simp] ms_lbool_equal'_spec[simp] lbool_eq_def[simp]
      apply runs_to_vcg
      apply (all ‹(rule vu)?›)
      apply (all ‹(rule END[OF sstep_refl rep Wc(1-3), of SR_Undef])?›)
      apply (all ‹(use solve_finish_undef[OF U(2)] U(1) in simp)?›)
      done
  qed
qed


section ‹The status cell›

text ‹Search's ‹lbool_stack_wrapV› with the initial cell value exposed.›
lemma lbool_stack_wrapV_s:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLbool_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                heap_MsLbool_C s1 ptr = vs ! 0 ⟹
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
  have hv1: "heap_MsLbool_C ?s1 ptr = vs ! 0" by (simp add: heap_MsLbool_C.stack_ptr_acquire_def)
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 hv1 xl1 fr1 sfs]])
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



definition bodyR where
  "bodyR F0 A p out r t ⟷
     (∃v. r = Result v ∧ ((v = 0 ∧ Dead t p) ∨
        (v = 1 ∧ (∃c' res. solver_rep t p c' ∧ solve_post F0 A res c' ∧ heap_MsLbool_C t out = sres_enc res))))"

lemma sv_body_spec:
  assumes rep: "solver_rep s1 p c" and su: "srch_undef F0 A c" and al: "length A < 2^30"
    and H: "search_hyp F0 A p" and xl: "xloc s1 p (ptr_span st ∪ ptr_span out)"
    and rvs: "root_ptr_valid (heap_typing s1) st" and rvo: "root_ptr_valid (heap_typing s1) out"
    and h2: "heap_MsLbool_C s1 st = MsLbool_C 2" and ds: "ptr_span out ∩ ptr_span st = {}"
  shows "sv_body p out st ∙ s1 ⦃λr t. sstep s1 p (ptr_span st ∪ ptr_span out) t ∧
           (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing s1 x) ∧
           (∃c'. solver_rep t p c') ∧ bodyR F0 A p out r t⦄"
proof -
  have sl: "sloc s1 p (ptr_span st)" using xl by (auto simp: xloc_def sloc_def)
  have b0: "ms_lbool_equal' (heap_MsLbool_C s1 st) (MsLbool_C 2) ≠ 0"
    using h2 by (simp add: ms_lbool_equal'_spec lbool_eq_def)
  have FIN: "sv_fin p out st ∙ t ⦃λr t'. (∀v. r ≠ Result v) ∧ (∀e. r = Exn e ⟶
               sstep s1 p (ptr_span st ∪ ptr_span out) t' ∧
               (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing s1 x) ∧
               (∃c'. solver_rep t' p c') ∧ bodyR F0 A p out (Result e) t')⦄"
    if s0: "sstep s1 p (ptr_span st) t" and ty0: "∀x∈ptr_span st. heap_typing t x = heap_typing s1 x"
      and q: "svQ F0 A p st t" for t
  proof -
    have xo: "xloc s1 p (ptr_span out)" using xl by (auto simp: xloc_def)
    have tyo: "∀x∈ptr_span out. heap_typing t x = heap_typing s1 x"
      by (rule sstep_typing_out[OF s0 xo ds])
    have xlt: "xloc t p (ptr_span st ∪ ptr_span out)" by (rule xloc_step[OF s0 xl]) (use ty0 tyo in auto)
    have rv: "root_ptr_valid (heap_typing t) st" "root_ptr_valid (heap_typing t) out"
      using root_ptr_valid_ty[OF rvs, of "heap_typing t"] root_ptr_valid_ty[OF rvo, of "heap_typing t"] ty0 tyo by auto
    show ?thesis
    proof (rule runs_to_weaken[OF sv_fin_spec[OF q xlt rv]])
      fix r t'
      assume F: "sstep t p (ptr_span out) t' ∧ (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing t x) ∧
           (∃c'. solver_rep t' p c') ∧ finR F0 A p out r t'"
      have "sstep s1 p (ptr_span st ∪ ptr_span out) t'"
        by (rule sstep_trans_xloc[OF sstep_mono[OF s0] sstep_mono[OF F[THEN conjunct1]] _ xlt]) auto
      then show "(∀v. r ≠ Result v) ∧ (∀e. r = Exn e ⟶
               sstep s1 p (ptr_span st ∪ ptr_span out) t' ∧
               (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing s1 x) ∧
               (∃c'. solver_rep t' p c') ∧ bodyR F0 A p out (Result e) t')"
        using F ty0 tyo by (auto simp: finR_def bodyR_def)
    qed
  qed
  have INL: "∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing s1 x"
    if s0: "sstep s1 p (ptr_span st) t" and ty0: "∀x∈ptr_span st. heap_typing t x = heap_typing s1 x" for t
    using sstep_typing_out[OF s0, of "ptr_span out"] xl ds ty0 by (auto simp: xloc_def)
  have INLF: "sstep s1 p (ptr_span st ∪ ptr_span out) t ∧ (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing s1 x) ∧
              (∃c'. solver_rep t p c') ∧ bodyR F0 A p out (Result e) t"
    if s0: "sstep s1 p (ptr_span st) t" and ty0: "∀x∈ptr_span st. heap_typing t x = heap_typing s1 x"
      and L: "svL F0 A p st (Exn (Inl e)) t" for t e
  proof -
    have d: "e = 0" "Dead t p" using L by (simp_all add: svL_def)
    show ?thesis using sstep_mono[OF s0, of "ptr_span st ∪ ptr_span out"] INL[OF s0 ty0] d
      by (simp add: bodyR_def Dead_def) blast
  qed
  note INLF' = INLF[simplified]
  show ?thesis
  unfolding sv_body_def
  supply ms_report_search_header'_spec[THEN iffD2, runs_to_vcg]
    runs_to_weaken[OF sv_loop_spec[OF rep al H sl rvs h2 su b0], runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(rule runs_to_weaken[OF FIN])?›)
  apply (all ‹(assumption | (simp add: svL_def; fail) | (simp; blast))?›)
  apply (all ‹(drule (2) INLF'; blast)?›)
  done
qed


section ‹‹ms_solver_solve››

definition solveR where
  "solveR F0 A p out r t ⟷
     (r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ (∃c' res. solver_rep t p c' ∧ solve_post F0 A res c' ∧ heap_MsLbool_C t out = sres_enc res))"

abbreviation sz0 where
  "sz0 x ≡ model_C_update (MsIntVec_C.size_C_update (λa. 0)) (conflict_C_update (MsIntVec_C.size_C_update (λa. 0)) x)"

lemma solve_sizes:
  assumes rep: "solver_rep s p cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s) p (cs⦇confl := [], model := []⦈) ∧
         sstep s p {} (heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s)"
proof -
  let ?s1 = "heap_MsSolver_C_map p (λ_. isfld IConflict (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C s p)) s"
  have A: "solver_rep ?s1 p (iupd IConflict (take (unat (0::64 word))) cs) ∧ sstep s p {} ?s1"
    by (rule solver_rep_ivec_size_write[OF rep]) simp_all
  let ?s2 = "heap_MsSolver_C_map p (λ_. isfld IModel (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C ?s1 p)) ?s1"
  have B: "solver_rep ?s2 p (iupd IModel (take (unat (0::64 word))) (iupd IConflict (take (unat (0::64 word))) cs)) ∧ sstep ?s1 p {} ?s2"
    by (rule solver_rep_ivec_size_write[OF A[THEN conjunct1]]) simp_all
  have e: "?s2 = heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s"
    by (simp add: heap_MsSolver_C.read_write_same heap_MsSolver_C.write_comp o_def)
  show ?thesis using A B sstep_trans[of s p ?s1 "{}" ?s2] unfolding e by simp
qed

lemma solve_scalars_map:
  "heap_MsSolver_C_map p (λ_. g (sz0 (heap_MsSolver_C s p))) s =
   heap_MsSolver_C_map p (λ_. g (heap_MsSolver_C (heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s) p))
     (heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s)"
  by (simp add: heap_MsSolver_C.read_write_same heap_MsSolver_C.write_comp o_def)

lemma srch_scal_upd:
  "dec_vars x = dec_vars (ctr c) ⟹ clauses_literals x = clauses_literals (ctr c) ⟹
   learnts_literals x = learnts_literals (ctr c) ⟹ srch_scal c (c⦇ctr := x, cfg := y⦈)"
  unfolding srch_scal_def
  by (intro conjI exI[of _ x] exI[of _ y] exI[of _ "confl c"] exI[of _ "model c"]) simp_all

lemma crep_scal: "crep v p cc (c⦇ctr := x, cfg := y⦈) = crep v p cc c"
  apply (cases cc)
  subgoal for f by (cases f) simp_all
  subgoal for f by (cases f) simp_all
  by simp_all

theorem ms_solver_solve'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length (asm cs) < 2^30"
    and H: "search_hyp F0 (asm cs) p" and xo: "xloc s p (ptr_span out)"
    and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ solveR F0 (asm cs) p out r t⦄"
proof -
  let ?A = "asm cs"
  let ?s0 = "heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s"
  let ?c0 = "cs⦇confl := [], model := []⦈"
  note S0 = solve_sizes[OF rep]
  have r0: "solver_rep ?s0 p ?c0" and st0: "sstep s p {} ?s0" using S0 by simp_all
  have c0: "solve_init cs ?A = ?c0" by (simp add: solve_init_def)
  have wf: "solver_wf cs" using api by (simp add: API_def)
  have nf: "¬ failed cs" using solver_wfD(1)[OF wf] by (simp add: W0_def)
  have ty0: "heap_typing ?s0 = heap_typing s" by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def
       heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def)
  have xo0: "xloc ?s0 p (ptr_span out)" by (rule xloc_step[OF st0 xo]) (simp add: ty0)
  have rvo0: "root_ptr_valid (heap_typing ?s0) out" using rvo ty0 by simp
  have sc0: "scalars_fields (heap_MsSolver_C ?s0 p) (heap_MsReal_C ?s0 (spe p)) ?c0"
    by (rule solver_rep_scalars_heap[OF r0])
  have okr: "(MsSolver_C.ok_C (heap_MsSolver_C ?s0 p) = 0) = (¬ ok cs)"
    using sc0[unfolded scalars_fields_def, THEN conjunct1] by (cases "ok cs") simp_all
  have scr: "sint (learntsize_adjust_start_confl_C (heap_MsSolver_C ?s0 p)) = learntsize_adjust_start_confl (cfg cs)"
    using sc0[unfolded scalars_fields_def] by (elim conjE) simp
  have okr0: "(MsSolver_C.ok_C (heap_MsSolver_C s p) = 0) = (¬ ok cs)"
    using solver_rep_scalars_heap[OF rep, unfolded scalars_fields_def, THEN conjunct1] by (cases "ok cs") simp_all
  have NOK: "sstep s p (ptr_span out) (heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0) ∧
             solveR F0 ?A p out (Result 1) (heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0)"
    if nok: "¬ ok cs"
  proof -
    let ?t = "heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0"
    note CW = cell_write_step[OF r0 lbool_cell_lframe[of out ?s0 "MsLbool_C 1"] _ xo0 subset_refl]
    have CW': "solver_rep ?t p ?c0 ∧ sfp ?t p = sfp ?s0 p ∧ sstep ?s0 p (ptr_span out) ?t ∧
               (∀x∈ptr_span out. heap_typing ?t x = heap_typing ?s0 x)" by (rule CW) simp
    have sp: "solve_post F0 ?A SR_False ?c0" using Search_Steps.solve_not_ok[OF api nok, of ?A] c0 by simp
    show ?thesis using sstep_trans[OF st0 CW'[THEN conjunct2, THEN conjunct2, THEN conjunct1]] CW' sp
      by (auto simp: solveR_def intro!: exI[of _ ?c0] exI[of _ SR_False])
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
         (use sc0 solver_rep_nv[OF r0] in ‹simp_all add: addr_eq_def scalars_fields_def›)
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
    have SW: "solver_rep (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0) p (?c7 a b) ∧
              sfp (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0) p = sfp ?s0 p ∧
              lframe (ptr_span p) ?s0 (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0)"
      by (rule solver_scalar_write[OF r0 _ _ crep_scal])
         (use sc0 solver_rep_nv[OF r0] in ‹simp_all add: addr_eq_def scalars_fields_def›)
    show ?thesis
      unfolding solve_scalars_map[where g="?G7 a b"]
      using SW sstep_trans[OF st0 scalar_sstep[OF r0 SW[THEN conjunct2, THEN conjunct2] SW[THEN conjunct2, THEN conjunct1]]]
      by simp
  qed
  have su0: "srch_undef F0 ?A ?c0" if okc: "ok cs" using Search_Steps.solve_start[OF api okc, of ?A] c0 by simp
  have su7: "srch_undef F0 ?A (?c7 a b)" if okc: "ok cs" for a b
    by (rule inp_srch_undef_scal[OF su0[OF okc] srch_scal_upd]) simp_all
  show ?thesis
    unfolding sv_fold
    supply ms_real_from_size'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_from_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp only: heap_MsSolver_C.read_write_same heap_MsSolver_C.write_comp o_def)?›)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using solver_failed_read[OF rep] nf by simp
    subgoal using core.root_ptr_valid_ptr_valid[OF rvo0] by simp
    subgoal premises P
    proof -
      have "¬ ok cs" using P(2) okr0 by simp
      moreover have sz: "size_of TYPE(MsLbool_C) = Suc 0" by simp
      ultimately show ?thesis using NOK unfolding sz by blast
    qed
    subgoal premises P
    proof -
      have "¬ ok cs" using P(2) okr0 by simp
      from NOK[OF this] show ?thesis by blast
    qed
    subgoal
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF SC6[THEN conjunct1], where X="{}"]])
      apply (elim conjE)
      apply (rule conjI)
       apply (rule sstep_mono[OF sstep_trans[OF SC6[THEN conjunct2]]], assumption, simp)
      by (simp add: solveR_def)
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
      let ?R = "λr t. solveR F0 ?A p out r t"
      have W: "sv_body p out x5 ∙ (heap_MsLbool_C.stack_ptr_acquire 1 [MsLbool_C 2] x5 x4 ?s7) ⦃λr t.
                 (∀i<1. root_ptr_valid (heap_typing t) (x5 +⇩p int i)) ∧
                 sstep ?s7 p (ptr_span out) (heap_MsLbool_C.stack_ptr_release 1 x5 t) ∧
                 ?R r (heap_MsLbool_C.stack_ptr_release 1 x5 t)⦄"
      proof (rule lbool_stack_wrapV_s[OF r7 al7, where Y="ptr_span out" and R="?R"])
        fix s1
        assume r1: "solver_rep s1 p (?c7 x3 x2)" and sf1: "sfp s1 p = sfp ?s7 p" and v1: "IS_VALID(MsLbool_C) s1 x5"
          and rv1: "root_ptr_valid (heap_typing s1) x5" and h1: "heap_MsLbool_C s1 x5 = [MsLbool_C 2] ! 0"
          and sl1: "sloc s1 p (ptr_span x5)" and fr1: "lframe (ptr_span x5) ?s7 s1"
          and sfs: "ptr_span x5 ⊆ stack_free (heap_typing ?s7)"
        have xo1: "xloc s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing s1 x = heap_typing ?s7 x)"
          by (rule xloc_frame[OF xo7 fr1 ds sf1])
        have xl1: "xloc s1 p (ptr_span x5 ∪ ptr_span out)" using xo1 sl1 by (auto simp: xloc_def sloc_def)
        have rvo1: "root_ptr_valid (heap_typing s1) out"
          by (rule root_ptr_valid_ty[OF rvo]) (use xo1 ty7 in simp)
        show "sv_body p out x5 ∙ s1 ⦃λr t. sstep s1 p (ptr_span x5 ∪ ptr_span out) t ∧
                (∀x∈ptr_span x5. heap_typing t x = heap_typing s1 x) ∧ (∃cs'. solver_rep t p cs') ∧ ?R r t⦄"
          apply (rule runs_to_weaken[OF sv_body_spec[OF r1 su7[OF okc] al H xl1 rv1 rvo1 _ ds]])
          using h1 apply simp
          by (auto simp: bodyR_def solveR_def)
      next
        fix r t
        assume R: "?R r t" and d: "ptr_span x5 ∩ sfp t p = {}"
          and fr: "lframe (ptr_span x5) t (heap_MsLbool_C.stack_ptr_release 1 x5 t)"
        have hv: "heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release 1 x5 t) out = heap_MsLbool_C t out"
          using fr ds by (simp add: lframe_def heaps_agree_def Int_commute)
        show "?R r (heap_MsLbool_C.stack_ptr_release 1 x5 t)"
          using R unfolding solveR_def
        proof (elim disjE conjE exE)
          assume "r = Result 0" "Dead t p"
          then show "r = Result 0 ∧ Dead (heap_MsLbool_C.stack_ptr_release 1 x5 t) p ∨
              r = Result 1 ∧ (∃c' res. solver_rep (heap_MsLbool_C.stack_ptr_release 1 x5 t) p c' ∧
                solve_post F0 ?A res c' ∧ heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release 1 x5 t) out = sres_enc res)"
            using Dead_frame[OF _ fr d] by blast
        next
          fix c' res assume a: "r = Result 1" "solver_rep t p c'" "solve_post F0 ?A res c'"
            "heap_MsLbool_C t out = sres_enc res"
          have rr: "solver_rep (heap_MsLbool_C.stack_ptr_release 1 x5 t) p c'"
            using solver_rep_frame[OF a(2) fr d] by blast
          show "r = Result 0 ∧ Dead (heap_MsLbool_C.stack_ptr_release 1 x5 t) p ∨
              r = Result 1 ∧ (∃c' res. solver_rep (heap_MsLbool_C.stack_ptr_release 1 x5 t) p c' ∧
                solve_post F0 ?A res c' ∧ heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release 1 x5 t) out = sres_enc res)"
            apply (rule disjI2)
            apply (intro conjI exI[of _ c'] exI[of _ res])
            using rr a hv by simp_all
        qed
      qed
      show ?thesis
        apply (simp only: One_nat_def[symmetric])
        apply (rule runs_to_weaken[OF W])
        using sstep_trans[OF st7] by simp
    qed
    done
qed


section ‹‹ms_solver_solve_limited››

lemma API_asm: "API F0 cs ⟹ API F0 (cs⦇asm := A⦈)"
proof -
  assume a: "API F0 cs"
  have wf: "solver_wf cs" using a by (simp add: API_def)
  have "solver_wf (cs⦇asm := A⦈)"
    by (rule wf_frame[OF wf]) (use solver_wfD(9)[OF wf] in ‹simp_all add: W8_def›)
  moreover have "AINV F0 (cs⦇asm := A⦈)" using a AINV_cong[OF alpha_cong, of "cs⦇asm := A⦈" cs] by (simp add: API_def)
  moreover have "DC (cs⦇asm := A⦈)" using a by (simp add: API_def DC_def clits_def cl_def)
  ultimately show ?thesis using a by (simp add: API_def)
qed

theorem ms_solver_solve_limited'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp p IAssumptions) = {}"
    and H: "search_hyp F0 A p" and xo: "xloc s p (ptr_span out)"
    and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_limited' p av out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ solveR F0 A p out r t⦄"
proof -
  have nf: "¬ failed cs" using api by (simp add: API_def solver_wf_def W0_def)
  have eq: "iupd IAssumptions (λ_. map sint (map word_of_int A :: 32 word list)) cs = cs⦇asm := A⦈"
    using map_sint_woi[OF av(2)] by (simp add: comp_def)
  have SOLVE: "ms_solver_solve' p out ∙ t ⦃λr t'. sstep s p (ptr_span out) t' ∧ solveR F0 A p out r t'⦄"
    if r1: "solver_rep t p (cs⦇asm := A⦈)" and s1: "sstep s p {} t" for t
  proof -
    have ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" by (rule sstep_xloc_ty[OF s1 xo])
    have xo1: "xloc t p (ptr_span out)" by (rule xloc_step[OF s1 xo ty])
    have rvo1: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_ty[OF rvo]) (use ty in simp)
    show ?thesis
      apply (rule runs_to_weaken[OF ms_solver_solve'_spec[OF r1 API_asm[OF api] _ _ xo1 rvo1]])
      using al H sstep_trans[OF s1] by simp_all
  qed
  show ?thesis
    unfolding ms_solver_solve_limited'_def
    supply runs_to_weaken[OF ms_vec_copy'_solver[OF rep _ _ av(1) dis, simplified], runs_to_vcg]
      runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using solver_failed_read[OF rep] nf by simp
    subgoal premises P for t by (rule SOLVE) (use P eq in simp_all)
    subgoal using sstep_mono by fastforce
    subgoal by (simp add: solveR_def)
    done
qed

end
