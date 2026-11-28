(*
  The "simp scalars kept" frame (sskeep) for the core solve entry
  ms_solver_solve' and its transitive callees (partial correctness):
  ms_solver_solve' and every callee keeps the simplifier scalars, the
  dedicated heaps outside the base solver and the simplifier typing.
*)
theory Simp_SolveSk
  imports SMaintain "MiniSat_AC2.Search3"
begin

section ‹The float unit and the report functions only frame memory›

lemma ms_real_add_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_add' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_add'_spec)

lemma ms_real_sub_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_sub' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_sub'_spec)

lemma ms_real_mul_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_mul' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_mul'_spec)

lemma ms_real_div_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_div' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_div'_spec)

lemma ms_real_add_mul_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_add_mul' x y z ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_add_mul'_spec)

lemma ms_real_sub_mul_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_sub_mul' x y z ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_sub_mul'_spec)

lemma ms_real_pow_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_pow' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_pow'_spec)

lemma ms_real_from_int_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_from_int' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_from_int'_spec)

lemma ms_real_from_size_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_from_size' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_from_size'_spec)

lemma ms_real_from_uint64_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_from_uint64' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_from_uint64'_spec)

lemma ms_real_to_int_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_to_int' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_to_int'_spec)

lemma ms_real_to_size_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_to_size' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_to_size'_spec)

lemma ms_real_from_realf_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_from_realf' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_real_from_realf'_spec)

lemma ms_realf_from_real_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_realf_from_real' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_realf_from_real'_spec)

lemma ms_realf_lt_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_realf_lt' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_realf_lt'_spec)

lemma ms_report_search_header_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_report_search_header' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_report_search_header'_spec)

lemma ms_report_search_progress_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_report_search_progress' x0 x1 x2 x3 x4 x5 x6 x7 x8 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_report_search_progress'_spec)

lemma ms_report_rule_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_report_rule' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_report_rule'_spec)

lemma ms_report_garbage_collection_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_report_garbage_collection' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_report_garbage_collection'_spec)

lemma ms_external_interrupt_hook_ext_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_external_interrupt_hook' x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_external_interrupt_hook'_spec)

section ‹Callees of ‹ms_solver_solve››

lemma ms_solver_interrupted'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_interrupted' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_interrupted'_def interrupt_hook.𝒫_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_interrupted'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_interrupted' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_interrupted'_sk]) auto

lemma ms_heap_get'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_get' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_get'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_get'_sk]) auto

lemma ms_heap_decrease'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_decrease' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_decrease'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_decrease'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_decrease' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_decrease'_sk]) auto

lemma ms_solver_within_budget'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_within_budget' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_within_budget'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_within_budget'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_within_budget' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_within_budget'_sk]) auto

lemma solver_random'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ solver_random' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding solver_random'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma solver_random'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ solver_random' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_random'_sk]) auto

lemma ms_heap_remove_min'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_remove_min' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_remove_min'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_remove_min'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_remove_min' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_remove_min'_sk]) auto

lemma ms_mk_lit'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_mk_lit' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_mk_lit'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_mk_lit'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_mk_lit' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_mk_lit'_sk]) auto

text ‹‹ms_solver_pick_branch_lit› through its pieces (‹pk_fold›), so that
  the verification condition generator does not duplicate continuations.›

lemma pk_test_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_test x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_test_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_test_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_test x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_test_sk]) auto

lemma pk_rnd2_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_rnd2 x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_rnd2_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_rnd2_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_rnd2 x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_rnd2_sk]) auto

lemma pk_rnd_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_rnd x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_rnd_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_rnd_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_rnd x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_rnd_sk]) auto

lemma pk_pre_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_pre x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_pre_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_pre_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_pre x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_pre_sk]) auto

lemma pk_loop_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_loop x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_loop_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_loop_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_loop x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_loop_sk]) auto

lemma pk_fin_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_fin x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_fin_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_fin_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_fin x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_fin_sk]) auto

lemma pk_try_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_try x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_try_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_try_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_try x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_try_sk]) auto

lemma pk_tail_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_tail x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_tail_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_tail_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_tail x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_tail_sk]) auto

lemma pk_main_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_main x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_main_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_main_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_main x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_main_sk]) auto

lemma pk_body2_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_body2 x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_body2_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_body2_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_body2 x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_body2_sk]) auto

lemma pk_body_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_body x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_body_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_body_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_body x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_body_sk]) auto

lemma pk_inner_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_inner x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_inner_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_inner_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_inner x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_inner_sk]) auto

lemma pk_cells_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ pk_cells x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_cells_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma pk_cells_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ pk_cells x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_cells_sk]) auto

lemma ms_solver_pick_branch_lit'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_pick_branch_lit' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding pk_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_pick_branch_lit'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_pick_branch_lit' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_pick_branch_lit'_sk]) auto

lemma ms_solver_var_bump'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_var_bump' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_var_bump'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_var_bump'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_var_bump' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_var_bump'_sk]) auto

lemma ms_solver_var_decay'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_var_decay' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_var_decay'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_var_decay'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_var_decay' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_var_decay'_sk]) auto

lemma ms_solver_clause_bump'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_clause_bump' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_clause_bump'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_clause_bump'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_clause_bump' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clause_bump'_sk]) auto

lemma ms_solver_clause_decay'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_clause_decay' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_clause_decay'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_clause_decay'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_clause_decay' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clause_decay'_sk]) auto

lemma analysis_var'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ analysis_var' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding analysis_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma analysis_var'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ analysis_var' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF analysis_var'_sk]) auto

lemma ms_solver_lit_redundant'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_lit_redundant' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_lit_redundant'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_lit_redundant'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_lit_redundant' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_lit_redundant'_sk]) auto

text ‹‹ms_solver_analyze› through its loop bodies (‹an_fold›).›

lemma lr_rbody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ lr_rbody x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding lr_rbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma lr_rbody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ lr_rbody x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF lr_rbody_sk]) auto

lemma an_cbody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_cbody x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_cbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_cbody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_cbody x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_cbody_sk]) auto

lemma an_sbody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_sbody x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_sbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_sbody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_sbody x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_sbody_sk]) auto

lemma an_obody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_obody x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_obody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_obody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_obody x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_obody_sk]) auto

lemma an_albody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_albody x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_albody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_albody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_albody x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_albody_sk]) auto

lemma an_m2in_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_m2in x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_m2in_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_m2in_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_m2in x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m2in_sk]) auto

lemma an_m2body_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_m2body x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_m2body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_m2body_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_m2body x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m2body_sk]) auto

lemma an_m1k_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_m1k x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_m1k_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_m1k_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_m1k x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m1k_sk]) auto

lemma an_m1body_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_m1body x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_m1body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_m1body_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_m1body x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m1body_sk]) auto

lemma an_bjbody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_bjbody x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_bjbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_bjbody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_bjbody x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_bjbody_sk]) auto

lemma an_kept_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_kept x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_kept_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_kept_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_kept x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_kept_sk]) auto

lemma an_bjset_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ an_bjset x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_bjset_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma an_bjset_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ an_bjset x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_bjset_sk]) auto

lemma ms_solver_analyze'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_analyze' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding an_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_analyze'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_analyze' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_analyze'_sk]) auto

lemma ms_solver_analyze_final'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_analyze_final' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_analyze_final'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_analyze_final'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_analyze_final' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_analyze_final'_sk]) auto

lemma search_power'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ search_power' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding search_power'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma search_power'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ search_power' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_power'_sk]) auto

lemma ms_solver_progress_estimate'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_progress_estimate' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_progress_estimate'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_progress_estimate'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_progress_estimate' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_progress_estimate'_sk]) auto

lemma ms_solver_luby'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_luby' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_luby'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_luby'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_luby' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_luby'_sk]) auto

section ‹The simplifier collection on an arbitrary simplifier›

text ‹The collect hook passes its context (any simplifier ‹q'›); a write
  to the struct at ‹q' ≠ q› leaves the dedicated heap at ‹q›, the typing
  and the ghost state unchanged.›
lemma sk_simp_map_other:
  "q' ≠ q ⟹ sskeep q i0 (heap_MsSimpSolver_C_map q' f u) = sskeep q i0 u"
  unfolding sskeep_def ssded_def sdisj_def heap_MsSimpSolver_C_map_def
  by (simp add: upd_fun_def)

lemma sk_simp_map_dirty_any:
  "sskeep q i0 u ⟹ sskeep q i0 (heap_MsSimpSolver_C_map q' (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C u q')) u)"
  by (cases "q' = q") (simp_all add: sk_simp_map_dirty sk_simp_map_other)

lemma ms_simp_clean_all_occ'_skq:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_clean_all_occ' q' ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_clean_all_occ'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(rule sk_simp_map_dirty_any)?›)
  apply (all ‹sk?›)
  done

lemma ms_simp_clean_all_occ'_skqv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_clean_all_occ' q' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_clean_all_occ'_skq]) auto

lemma ms_simp_cleanup_clauses'_skq:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_cleanup_clauses' q' ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_cleanup_clauses'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_cleanup_clauses'_skqv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_cleanup_clauses' q' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_cleanup_clauses'_skq]) auto

lemma ms_simp_garbage_collect'_skq:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_garbage_collect' q' ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_garbage_collect'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_garbage_collect'_skqv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_garbage_collect' q' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_garbage_collect'_skq]) auto

lemma simp_collect_hook'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ simp_collect_hook' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding simp_collect_hook'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma simp_collect_hook'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ simp_collect_hook' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_collect_hook'_sk]) auto

lemma ms_solver_garbage_collect'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_garbage_collect' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_garbage_collect'_def ms_solver_garbage_collect.solver.collect_hook.𝒫_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_garbage_collect'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_garbage_collect' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_garbage_collect'_sk]) auto

lemma ms_solver_check_garbage'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_check_garbage' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_check_garbage'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_check_garbage'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_check_garbage' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_check_garbage'_sk]) auto

lemma reduction_less'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ reduction_less' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding reduction_less'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma reduction_less'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ reduction_less' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF reduction_less'_sk]) auto

text ‹Partial correctness is admissible, so the fixed-point induction of
  the recursive ‹reduction_sort› applies (as for ‹literal_sort›).›
lemma adm3_partial:
  "ccpo.admissible (fun_lub (fun_lub gfp.lub_fun)) (fun_ord (fun_ord gfp.le_fun)) (λf. ∀a b c s. P s ⟶ f a b c ∙ s ?⦃Q⦄)"
  unfolding gfp_lub_fun gfp_le_fun
  apply (intro admissible_all)
  apply (rule ccpo.admissibleI)
  subgoal for a b c s A
    using ccpo.admissibleD[OF admissible_runs_to_partial, of "(λf. f a b c) ` A" s Q]
    by (fastforce intro: chain_imageI simp: le_fun_def image_image)
  done

lemma reduction_sort'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ reduction_sort' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
proof -
  have "∀a b c s. sskeep q ini s ⟶ reduction_sort' a b c ∙ s ?⦃λ_ t. sskeep q ini t⦄"
    apply (rule reduction_sort'.induct)
      apply (rule adm3_partial)
     apply simp
    apply (intro allI impI)
    subgoal premises p for f a b c s
    proof -
      have IHv: "⋀s a b c Q. sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ f a b c ∙ s ?⦃Q⦄"
        using p(1) by (blast intro: runs_to_partial_weaken)
      show ?thesis
        using p(2)
        unfolding fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
        supply IHv[runs_to_vcg] sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹sk?›)
        done
    qed
    done
  then show "sskeep q ini s ⟹ reduction_sort' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄" by blast
qed

lemma reduction_sort'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ reduction_sort' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF reduction_sort'_sk]) auto

lemma ms_solver_reduce_db'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_reduce_db' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_reduce_db'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_reduce_db'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_reduce_db' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_reduce_db'_sk]) auto

lemma ms_solver_simplify'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_simplify' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_simplify'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_simplify'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_simplify' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_simplify'_sk]) auto

lemma search_finish'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ search_finish' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding search_finish'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma search_finish'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ search_finish' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_finish'_sk]) auto

text ‹‹search_conflict› through its pieces (‹sc_fold›).›

lemma sc_reset_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_reset x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_reset_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_reset_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sc_reset x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_reset_sk]) auto

lemma sc_tl_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_tl x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_tl_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_tl_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sc_tl x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_tl_sk]) auto

lemma sc_enq_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_enq x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_enq_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_enq_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sc_enq x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_enq_sk]) auto

lemma sc_long_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_long x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_long_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_long_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sc_long x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_long_sk]) auto

lemma sc_rs_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_rs x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_rs_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_rs_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sc_rs x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_rs_sk]) auto

lemma sc_bj_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_bj x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_bj_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_bj_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sc_bj x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_bj_sk]) auto

lemma search_conflict'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ search_conflict' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma search_conflict'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ search_conflict' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_conflict'_sk]) auto

text ‹‹search_decide› through its pieces (‹dd_fold›).›

lemma dd_vbody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_vbody x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_vbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_vbody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_vbody x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_vbody_sk]) auto

lemma dd_lbody_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_lbody x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_lbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_lbody_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_lbody x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_lbody_sk]) auto

lemma dd_tail_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_tail x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_tail_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_tail_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_tail x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_tail_sk]) auto

lemma dd_loop_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_loop x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_loop_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_loop_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_loop x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_loop_sk]) auto

lemma dd_simp_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_simp x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_simp_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_simp_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_simp x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_simp_sk]) auto

lemma dd_lit_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_lit x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_lit_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_lit_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_lit x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_lit_sk]) auto

lemma dd_rest_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ dd_rest x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_rest_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma dd_rest_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ dd_rest x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_rest_sk]) auto

lemma search_decide'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ search_decide' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding dd_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma search_decide'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ search_decide' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_decide'_sk]) auto

lemma search_stop'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ search_stop' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding search_stop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma search_stop'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ search_stop' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_stop'_sk]) auto

lemma ms_solver_search'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_search' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_search'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_search'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_search' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_search'_sk]) auto

text ‹‹ms_solver_solve› through its pieces (‹sv_fold›).›

lemma sv_iter_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sv_iter x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sv_iter_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sv_iter_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sv_iter x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sv_iter_sk]) auto

lemma sv_fin_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sv_fin x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sv_fin_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sv_fin_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sv_fin x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sv_fin_sk]) auto

lemma sv_body_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sv_body x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sv_body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sv_body_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ sv_body x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sv_body_sk]) auto

lemma ms_solver_solve'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_solve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sv_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_solve'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_solve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_solve'_sk]) auto

end
