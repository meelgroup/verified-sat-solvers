(* Authoritative AutoCorres2 base theory of the MiniSAT C translation unit:
   core solver, simplifier and API wrappers.
   Input: core.c, generated from ../survey/core_all.c.in (see README.md).
   TRUSTED additions: the prototype bodies below (allocator contract, float
   unit, reporting, external interrupt hook); see verification/TRUST.md. *)
theory Core_Abs
  imports "../alloc/Alloc_Spec"
begin

install_C_file "core.c" [ghostty="alloc_table"]

init-autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences]
  "core.c"

text ‹‹addressable_fields›: the list of ‹../survey/Core_Survey.thy› (the fields
  AutoCorres2 itself asks for) plus ‹MsWatchList_C.entries_C› and
  ‹MsWatcher_C.reference_C›.  The core takes their addresses inside array
  elements (‹&lists[a].entries›, ‹&watches[i].entries›,
  ‹&watchers[j].reference›), which AutoCorres2's check does not report.  Without
  them such a field pointer is never ‹PTR_VALID› (the bytes belong to a root
  ‹MsWatchList›/‹MsWatcher› object), so the callee's validity guard could never
  be discharged.  The simplifier fields (‹MsSimpSolver_C.*›,
  ‹MsOccurrenceVec_C.data_C›, ‹MsOccurrence_C.refs_C›) are exactly those
  ‹init-autocorres› asks for (‹../survey/SIMP_SURVEY.md›).  The same options are
  repeated on every ‹autocorres› call below.›

section ‹Prototype specifications (trusted contracts)›

text ‹Every bodiless function of the translation unit gets a body, defined
  (not axiomatised) by overloading the constant the C parser declared for the
  prototype, and registered with ‹declare_prototype›.  Each body is an
  ‹exec_spec_monad› over an ‹L2_guarded›/‹L2_assume› specification.

  Vacuity pitfall: ‹exec_spec_monad› maps an empty outcome set to
  ‹Fault AssumeError›, which ‹L1corres› treats as non-failure; an outcome set
  that is empty for some state would act as ‹assume False›.  The outcome set of
  every specification whose guard holds is proved non-empty below
  (‹*_nonempty›).›

subsection ‹Specification shapes›

text ‹Typed ‹realloc›/‹free› wrappers: the generic libc contract of
  ‹Alloc_Spec›, instantiated at the element type.›
abbreviation (input) realloc_spec ::
  "'a::mem_type ptr ⇒ 64 word ⇒ (exit_status, 'a ptr, globals) exn_monad" where
  "realloc_spec p n ≡
     L2_guarded (λs. realloc_pre (ghost'state_' s) p)
      (L2_assume (λs. {(r, t). ∃h' tbl'.
          (r, h', tbl') ∈ realloc_rel p (unat n) (t_hrs_' s, ghost'state_' s) ∧
          t = s⦇t_hrs_' := h', ghost'state_' := tbl'⦈}))"

abbreviation (input) free_spec ::
  "'a::mem_type ptr ⇒ (exit_status, unit, globals) exn_monad" where
  "free_spec p ≡
     L2_guarded (λs. free_pre (ghost'state_' s) p)
      (L2_assume (λs. {(r, t). ∃h' tbl'.
          (r, h', tbl') ∈ free_rel p (t_hrs_' s, ghost'state_' s) ∧
          t = s⦇t_hrs_' := h', ghost'state_' := tbl'⦈}))"

text ‹No guard, any result, state unchanged: the user-installed interrupt
  hook (trusted assumption: the hook writes no program state).  The float unit
  has the same contract, but its bodies come from the C parser (see below).›
abbreviation (input) any_result_spec :: "(exit_status, 'r, globals) exn_monad" where
  "any_result_spec ≡ L2_assume (λs. {(r, t). t = s})"

text ‹Reporting (‹c/minisat_report.h›): printing is outside the model; state
  unchanged.›
abbreviation (input) report_spec :: "(exit_status, unit, globals) exn_monad" where
  "report_spec ≡ L2_assume (λs. {((), s)})"

subsection ‹Non-vacuity of the outcome sets›

lemma realloc_spec_nonempty:
  "(NULL, s) ∈ {(r, t). ∃h' tbl'.
      (r, h', tbl') ∈ realloc_rel p n (t_hrs_' s, ghost'state_' s) ∧
      t = s⦇t_hrs_' := h', ghost'state_' := tbl'⦈}"
proof -
  have "s = s⦇t_hrs_' := t_hrs_' s, ghost'state_' := ghost'state_' s⦈" by simp
  then show ?thesis
    using realloc_rel_nonempty[of "t_hrs_' s" "ghost'state_' s" p n] by blast
qed

lemma free_spec_nonempty:
  "∃t. ((), t) ∈ {(r, t). ∃h' tbl'.
      (r, h', tbl') ∈ free_rel p (t_hrs_' s, ghost'state_' s) ∧
      t = s⦇t_hrs_' := h', ghost'state_' := tbl'⦈}"
  using free_rel_nonempty[of p "ghost'state_' s" "t_hrs_' s"] by blast

lemma any_result_spec_nonempty: "(r, s) ∈ {(r, t). t = s}"
  by simp

lemma report_spec_nonempty: "((), s) ∈ {((), s)}"
  by simp

subsection ‹Float unit (19 functions)›

text ‹The 19 float-unit prototypes of ‹c/minisat_real.h› carry the trusted
  C-parser annotation ‹/** MODIFIES: */› (no targets).  For such a prototype
  the C parser itself defines the body, so it cannot be overloaded; e.g.
  @{thm ms_real_add_body_def}.  This is exactly the intended contract: no
  guard, any result, globals (heap, ghost allocator table, phantom state)
  unchanged.  It over-approximates the real deterministic IEEE functions; it is
  sound for safety and partial correctness, and no proof may depend on float
  values.›

lemmas float_unit_bodies =
  ms_real_add_body_def ms_real_sub_body_def ms_real_mul_body_def ms_real_div_body_def
  ms_real_add_mul_body_def ms_real_sub_mul_body_def ms_real_pow_body_def
  ms_real_lt_body_def ms_real_gt_body_def ms_real_le_body_def ms_real_ge_body_def
  ms_real_from_int_body_def ms_real_from_size_body_def ms_real_from_uint64_body_def
  ms_real_to_int_body_def ms_real_to_size_body_def ms_real_from_realf_body_def
  ms_realf_from_real_body_def ms_realf_lt_body_def

lemma float_unit_spec_nonempty: "(s, s) ∈ {(s, t). t may_not_modify_globals s}"
  by (simp add: meq_def)

subsection ‹Reporting (7 functions)›

overloading ms_report_search_header_body ≡ ms_report_search_header_body
begin
definition
  "ms_report_search_header_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. ())
     (λ_::unit. report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_search_header_body_def
  done

overloading ms_report_search_progress_body ≡ ms_report_search_progress_body
begin
definition
  "ms_report_search_progress_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s), clookup 5 (locals s), clookup 6 (locals s), clookup 7 (locals s), clookup 8 (locals s)))
     (λ(conflicts::32 signed word, free_vars::32 signed word, clauses::32 signed word, clause_literals::32 signed word, max_learnts::32 signed word, learnts::32 signed word, learnts_literals::64 word, learnts_size::64 word, progress::MsReal_C). report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_search_progress_body_def
  done

overloading ms_report_rule_body ≡ ms_report_rule_body
begin
definition
  "ms_report_rule_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. ())
     (λ_::unit. report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_rule_body_def
  done

overloading ms_report_garbage_collection_body ≡ ms_report_garbage_collection_body
begin
definition
  "ms_report_garbage_collection_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(bytes_before::32 signed word, bytes_after::32 signed word). report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_garbage_collection_body_def
  done

overloading ms_report_subsumption_left_body ≡ ms_report_subsumption_left_body
begin
definition
  "ms_report_subsumption_left_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (λ(left::32 signed word, subsumed::32 signed word, deleted_literals::32 signed word). report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_subsumption_left_body_def
  done

overloading ms_report_elimination_left_body ≡ ms_report_elimination_left_body
begin
definition
  "ms_report_elimination_left_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λleft::32 signed word. report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_elimination_left_body_def
  done

overloading ms_report_eliminated_clauses_body ≡ ms_report_eliminated_clauses_body
begin
definition
  "ms_report_eliminated_clauses_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λbytes::64 word. report_spec :: (exit_status, unit, globals) exn_monad)
     (λupd. (λs. s))"
end
declare_prototype ms_report_eliminated_clauses_body_def
  done

subsection ‹External interrupt hook›

overloading ms_external_interrupt_hook_body ≡ ms_external_interrupt_hook_body
begin
definition
  "ms_external_interrupt_hook_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λcontext::unit ptr. any_result_spec :: (exit_status, 8 word, globals) exn_monad)
     (λupd. locals_update (cupdate 1 upd))"
end
declare_prototype ms_external_interrupt_hook_body_def
  done

subsection ‹Typed allocation wrappers (14 functions)›

overloading ms_realloc_ints_body ≡ ms_realloc_ints_body
begin
definition
  "ms_realloc_ints_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::32 signed word ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_ints_body_def
  done

overloading ms_free_ints_body ≡ ms_free_ints_body
begin
definition
  "ms_free_ints_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::32 signed word ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_ints_body_def
  done

overloading ms_realloc_crefs_body ≡ ms_realloc_crefs_body
begin
definition
  "ms_realloc_crefs_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::32 word ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_crefs_body_def
  done

overloading ms_free_crefs_body ≡ ms_free_crefs_body
begin
definition
  "ms_free_crefs_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::32 word ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_crefs_body_def
  done

overloading ms_realloc_reals_body ≡ ms_realloc_reals_body
begin
definition
  "ms_realloc_reals_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::MsReal_C ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_reals_body_def
  done

overloading ms_free_reals_body ≡ ms_free_reals_body
begin
definition
  "ms_free_reals_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::MsReal_C ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_reals_body_def
  done

overloading ms_realloc_watchers_body ≡ ms_realloc_watchers_body
begin
definition
  "ms_realloc_watchers_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::MsWatcher_C ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_watchers_body_def
  done

overloading ms_free_watchers_body ≡ ms_free_watchers_body
begin
definition
  "ms_free_watchers_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::MsWatcher_C ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_watchers_body_def
  done

overloading ms_realloc_watch_lists_body ≡ ms_realloc_watch_lists_body
begin
definition
  "ms_realloc_watch_lists_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::MsWatchList_C ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_watch_lists_body_def
  done

overloading ms_free_watch_lists_body ≡ ms_free_watch_lists_body
begin
definition
  "ms_free_watch_lists_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::MsWatchList_C ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_watch_lists_body_def
  done

overloading ms_realloc_allocations_body ≡ ms_realloc_allocations_body
begin
definition
  "ms_realloc_allocations_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::MsAllocation_C ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_allocations_body_def
  done

overloading ms_free_allocations_body ≡ ms_free_allocations_body
begin
definition
  "ms_free_allocations_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::MsAllocation_C ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_allocations_body_def
  done

overloading ms_realloc_occurrences_body ≡ ms_realloc_occurrences_body
begin
definition
  "ms_realloc_occurrences_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. (clookup 0 (locals s), clookup 1 (locals s)))
     (λ(p::MsOccurrence_C ptr, n::64 word). realloc_spec p n)
     (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_occurrences_body_def
  done

overloading ms_free_occurrences_body ≡ ms_free_occurrences_body
begin
definition
  "ms_free_occurrences_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (λs. clookup 0 (locals s))
     (λp::MsOccurrence_C ptr. free_spec p)
     (λupd. (λs. s))"
end
declare_prototype ms_free_occurrences_body_def
  done

section ‹Abstraction›

text ‹The 22 core scopes are staged exactly as ‹../survey/Core_Survey.thy› (one ‹scope› per module); the 10 simplifier stages are inserted as in ‹../survey/Simp_Survey.thy› (‹../survey/SIMP_SURVEY.md›), with the final unscoped call covering the API wrappers.  The options are repeated on every call.›

declare [[verbose = -1]]

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_wrap_int ms_mk_lit ms_lit_neg ms_lit_xor ms_lit_equal ms_lit_less ms_lit_sign ms_lit_var ms_lit_to_int ms_lit_from_int ms_lbool_from_bool ms_lbool_equal ms_lbool_xor ms_lbool_and ms_lbool_or ms_vec_init ms_vec_reserve ms_vec_push ms_vec_get ms_vec_set ms_vec_pop ms_vec_shrink ms_vec_grow_to ms_vec_copy ms_vec_clear ms_vec_move ms_cref_vec_init ms_cref_vec_reserve ms_cref_vec_push ms_cref_vec_clear ms_real_vec_init ms_real_vec_reserve ms_real_vec_clear ms_watcher_vec_init ms_watcher_vec_reserve ms_watcher_vec_push ms_watcher_vec_clear ms_watch_list_vec_init ms_watch_list_vec_reserve ms_watch_list_vec_clear]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_occurrence_vec_init ms_occurrence_vec_reserve ms_occurrence_vec_clear]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    arena_index arena_reserve_slot ms_arena_init ms_arena_alloc ms_arena_get ms_arena_get_const ms_arena_relocated ms_arena_free ms_arena_reloc ms_arena_release ms_arena_move ms_clause_calc_abstraction ms_clause_create ms_clause_subsumes ms_clause_strengthen ms_clause_release]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    simp_var_elim_order]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    heap_percolate_up heap_percolate_down ms_heap_init ms_heap_contains ms_heap_get ms_heap_insert ms_heap_decrease ms_heap_increase ms_heap_update ms_heap_remove_min ms_heap_build ms_heap_clear ms_heap_release queue_index ms_queue_init ms_queue_size ms_queue_get ms_queue_set ms_queue_peek ms_queue_pop ms_queue_insert ms_queue_clear ms_queue_release]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    solver_fail solver_var_order solver_random]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_init ms_solver_release ms_solver_new_var]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_set_polarity ms_solver_set_decision_var ms_solver_value ms_solver_new_decision_level]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_unchecked_enqueue ms_solver_enqueue ms_solver_cancel_until]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_var_bump ms_solver_var_decay]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_pick_branch_lit]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    watch_index watch_remove clause_watches ms_solver_attach_clause ms_solver_detach_clause ms_solver_locked ms_solver_satisfied ms_solver_remove_clause ms_solver_clean_watch ms_solver_clean_all_watches ms_solver_propagate]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    analysis_var analysis_abstract_level ms_solver_clause_bump ms_solver_clause_decay ms_solver_lit_redundant ms_solver_analyze ms_solver_analyze_final]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    budget_at ms_solver_within_budget ms_solver_interrupted ms_solver_set_conf_budget ms_solver_set_prop_budget ms_solver_budget_off ms_solver_interrupt search_power ms_solver_progress_estimate ms_solver_luby search_finish]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_reloc_all]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    simp_var ms_simp_clean_occ ms_simp_clean_all_occ ms_simp_cleanup_clauses
    ms_simp_reloc_all ms_simp_garbage_collect simp_collect_hook]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_garbage_collect ms_solver_check_garbage]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    reduction_less reduction_sort ms_solver_remove_satisfied ms_solver_rebuild_order_heap]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_reduce_db]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_simplify]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    search_conflict]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    search_decide]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    search_stop]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_search]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_solver_solve ms_solver_solve_limited]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    literal_selection_sort literal_sort ms_solver_add_clause]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_simp_init ms_simp_release ms_simp_new_var ms_simp_is_eliminated
    ms_simp_update_elim_heap ms_simp_set_frozen ms_simp_smudge ms_simp_implied
    ms_simp_add_clause ms_simp_remove_clause simp_occ_remove
    ms_simp_strengthen_clause ms_simp_gather_touched]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_simp_backward_subsumption_verbose ms_simp_backward_subsumption
    ms_simp_asymm ms_simp_asymm_var]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    simp_merge_premises ms_simp_merge ms_simp_merge_size simp_record_literal
    simp_record_clause ms_simp_eliminate_var]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_simp_substitute ms_simp_extend_model]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    simp_eliminate_candidate simp_eliminate_round ms_simp_eliminate]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences,
  scope =
    ms_simp_solve ms_simp_solve_limited]
  "core.c"

autocorres [addressable_fields =
    MsAllocation_C.clause_C MsClause_C.literals_C MsArena_C.slots_C
    MsHeap_C.heap_C MsHeap_C.indices_C MsRefQueue_C.buffer_C MsSolver_C.seen_C
    MsSolver_C.arena_C MsSolver_C.model_C MsSolver_C.trail_C
    MsSolver_C.levels_C MsSolver_C.add_tmp_C MsSolver_C.assigns_C
    MsSolver_C.clauses_C MsSolver_C.dirties_C MsSolver_C.learnts_C
    MsSolver_C.reasons_C MsSolver_C.watches_C MsSolver_C.activity_C
    MsSolver_C.conflict_C MsSolver_C.decision_C MsSolver_C.polarity_C
    MsSolver_C.trail_lim_C MsSolver_C.order_heap_C MsSolver_C.assumptions_C
    MsSolver_C.analyze_stack_C MsSolver_C.analyze_toclear_C
    MsSolver_C.progress_estimate_C MsWatchListVec_C.data_C MsIntSlot_C.value_C
    MsWatchList_C.entries_C MsWatcher_C.reference_C MsSimpSolver_C.base_C
    MsSimpSolver_C.frozen_C MsSimpSolver_C.eliminated_C
    MsSimpSolver_C.touched_C MsSimpSolver_C.n_occ_C MsSimpSolver_C.dirty_occ_C
    MsSimpSolver_C.occurs_C MsSimpSolver_C.elimclauses_C
    MsSimpSolver_C.subsumption_C MsSimpSolver_C.elim_heap_C
    MsSimpSolver_C.bwdsub_tmpunit_C MsOccurrenceVec_C.data_C
    MsOccurrence_C.refs_C,
  no_heap_abs =
    ms_realloc_ints ms_free_ints ms_realloc_crefs ms_free_crefs
    ms_realloc_reals ms_free_reals ms_realloc_watchers ms_free_watchers
    ms_realloc_watch_lists ms_free_watch_lists ms_realloc_allocations
    ms_free_allocations ms_realloc_occurrences ms_free_occurrences]
  "core.c"

section ‹Abstracted prototypes: specifications and non-vacuity›

text ‹What callers of the abstracted prototypes may assume.  The float-unit
  bodies abstract to ‹assert_result_and_state› (failure on an empty outcome set,
  so they could not be vacuous anyway), the reporting and interrupt-hook bodies
  to ‹assume_result_and_state›.  The
  ‹*_nonvacuous› lemmas show at the abstract level that each function with a
  true guard has an outcome in every state.›

lemma ms_real_add'_spec: "ms_real_add' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_add'_def runs_to_assert_result_and_state_iff)

lemma ms_real_sub'_spec: "ms_real_sub' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_sub'_def runs_to_assert_result_and_state_iff)

lemma ms_real_mul'_spec: "ms_real_mul' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_mul'_def runs_to_assert_result_and_state_iff)

lemma ms_real_div'_spec: "ms_real_div' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_div'_def runs_to_assert_result_and_state_iff)

lemma ms_real_add_mul'_spec: "ms_real_add_mul' x0 x1 x2 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_add_mul'_def runs_to_assert_result_and_state_iff)

lemma ms_real_sub_mul'_spec: "ms_real_sub_mul' x0 x1 x2 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_sub_mul'_def runs_to_assert_result_and_state_iff)

lemma ms_real_pow'_spec: "ms_real_pow' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_pow'_def runs_to_assert_result_and_state_iff)

lemma ms_real_lt'_spec: "ms_real_lt' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_lt'_def runs_to_assert_result_and_state_iff)

lemma ms_real_gt'_spec: "ms_real_gt' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_gt'_def runs_to_assert_result_and_state_iff)

lemma ms_real_le'_spec: "ms_real_le' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_le'_def runs_to_assert_result_and_state_iff)

lemma ms_real_ge'_spec: "ms_real_ge' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_ge'_def runs_to_assert_result_and_state_iff)

lemma ms_real_from_int'_spec: "ms_real_from_int' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_from_int'_def runs_to_assert_result_and_state_iff)

lemma ms_real_from_size'_spec: "ms_real_from_size' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_from_size'_def runs_to_assert_result_and_state_iff)

lemma ms_real_from_uint64'_spec: "ms_real_from_uint64' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_from_uint64'_def runs_to_assert_result_and_state_iff)

lemma ms_real_to_int'_spec: "ms_real_to_int' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_to_int'_def runs_to_assert_result_and_state_iff)

lemma ms_real_to_size'_spec: "ms_real_to_size' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_to_size'_def runs_to_assert_result_and_state_iff)

lemma ms_real_from_realf'_spec: "ms_real_from_realf' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_real_from_realf'_def runs_to_assert_result_and_state_iff)

lemma ms_realf_from_real'_spec: "ms_realf_from_real' x0 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_realf_from_real'_def runs_to_assert_result_and_state_iff)

lemma ms_realf_lt'_spec: "ms_realf_lt' x0 x1 ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_realf_lt'_def runs_to_assert_result_and_state_iff)

lemma ms_report_search_header'_spec: "ms_report_search_header' ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_search_header'_def runs_to_assume_result_and_state_iff)

lemma ms_report_search_progress'_spec: "ms_report_search_progress' x0 x1 x2 x3 x4 x5 x6 x7 x8 ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_search_progress'_def runs_to_assume_result_and_state_iff)

lemma ms_report_rule'_spec: "ms_report_rule' ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_rule'_def runs_to_assume_result_and_state_iff)

lemma ms_report_garbage_collection'_spec: "ms_report_garbage_collection' x0 x1 ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_garbage_collection'_def runs_to_assume_result_and_state_iff)

lemma ms_report_subsumption_left'_spec: "ms_report_subsumption_left' x0 x1 x2 ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_subsumption_left'_def runs_to_assume_result_and_state_iff)

lemma ms_report_elimination_left'_spec: "ms_report_elimination_left' x0 ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_elimination_left'_def runs_to_assume_result_and_state_iff)

lemma ms_report_eliminated_clauses'_spec: "ms_report_eliminated_clauses' x0 ∙ s ⦃Q⦄ ⟷ Q (Result ()) s"
  by (simp add: ms_report_eliminated_clauses'_def runs_to_assume_result_and_state_iff)

lemma ms_external_interrupt_hook'_spec:
  "ms_external_interrupt_hook' c ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)"
  by (simp add: ms_external_interrupt_hook'_def runs_to_assume_result_and_state_iff)

lemma ms_real_add'_nonvacuous: "¬ (ms_real_add' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_add'_spec)

lemma ms_real_sub'_nonvacuous: "¬ (ms_real_sub' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_sub'_spec)

lemma ms_real_mul'_nonvacuous: "¬ (ms_real_mul' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_mul'_spec)

lemma ms_real_div'_nonvacuous: "¬ (ms_real_div' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_div'_spec)

lemma ms_real_add_mul'_nonvacuous: "¬ (ms_real_add_mul' x0 x1 x2 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_add_mul'_spec)

lemma ms_real_sub_mul'_nonvacuous: "¬ (ms_real_sub_mul' x0 x1 x2 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_sub_mul'_spec)

lemma ms_real_pow'_nonvacuous: "¬ (ms_real_pow' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_pow'_spec)

lemma ms_real_lt'_nonvacuous: "¬ (ms_real_lt' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_lt'_spec)

lemma ms_real_gt'_nonvacuous: "¬ (ms_real_gt' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_gt'_spec)

lemma ms_real_le'_nonvacuous: "¬ (ms_real_le' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_le'_spec)

lemma ms_real_ge'_nonvacuous: "¬ (ms_real_ge' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_ge'_spec)

lemma ms_real_from_int'_nonvacuous: "¬ (ms_real_from_int' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_from_int'_spec)

lemma ms_real_from_size'_nonvacuous: "¬ (ms_real_from_size' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_from_size'_spec)

lemma ms_real_from_uint64'_nonvacuous: "¬ (ms_real_from_uint64' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_from_uint64'_spec)

lemma ms_real_to_int'_nonvacuous: "¬ (ms_real_to_int' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_to_int'_spec)

lemma ms_real_to_size'_nonvacuous: "¬ (ms_real_to_size' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_to_size'_spec)

lemma ms_real_from_realf'_nonvacuous: "¬ (ms_real_from_realf' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_real_from_realf'_spec)

lemma ms_realf_from_real'_nonvacuous: "¬ (ms_realf_from_real' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_realf_from_real'_spec)

lemma ms_realf_lt'_nonvacuous: "¬ (ms_realf_lt' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_realf_lt'_spec)

lemma ms_report_search_header'_nonvacuous: "¬ (ms_report_search_header' ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_search_header'_spec)

lemma ms_report_search_progress'_nonvacuous: "¬ (ms_report_search_progress' x0 x1 x2 x3 x4 x5 x6 x7 x8 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_search_progress'_spec)

lemma ms_report_rule'_nonvacuous: "¬ (ms_report_rule' ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_rule'_spec)

lemma ms_report_garbage_collection'_nonvacuous: "¬ (ms_report_garbage_collection' x0 x1 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_garbage_collection'_spec)

lemma ms_report_subsumption_left'_nonvacuous: "¬ (ms_report_subsumption_left' x0 x1 x2 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_subsumption_left'_spec)

lemma ms_report_elimination_left'_nonvacuous: "¬ (ms_report_elimination_left' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_elimination_left'_spec)

lemma ms_report_eliminated_clauses'_nonvacuous: "¬ (ms_report_eliminated_clauses' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_report_eliminated_clauses'_spec)

lemma ms_external_interrupt_hook'_nonvacuous: "¬ (ms_external_interrupt_hook' x0 ∙ s ⦃λ_ _. False⦄)"
  by (simp add: ms_external_interrupt_hook'_spec)

lemma ms_realloc_ints'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_ints' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_ints'_def runs_to_iff)

lemma ms_free_ints'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_ints' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_ints'_def runs_to_iff)

lemma ms_realloc_crefs'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_crefs' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_crefs'_def runs_to_iff)

lemma ms_free_crefs'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_crefs' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_crefs'_def runs_to_iff)

lemma ms_realloc_reals'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_reals' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_reals'_def runs_to_iff)

lemma ms_free_reals'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_reals' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_reals'_def runs_to_iff)

lemma ms_realloc_watchers'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_watchers' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_watchers'_def runs_to_iff)

lemma ms_free_watchers'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_watchers' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_watchers'_def runs_to_iff)

lemma ms_realloc_watch_lists'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_watch_lists' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_watch_lists'_def runs_to_iff)

lemma ms_free_watch_lists'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_watch_lists' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_watch_lists'_def runs_to_iff)

lemma ms_realloc_allocations'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_allocations' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_allocations'_def runs_to_iff)

lemma ms_free_allocations'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_allocations' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_allocations'_def runs_to_iff)

lemma ms_realloc_occurrences'_nonvacuous:
  "realloc_pre (ghost'state_' s) p ⟹ ¬ (ms_realloc_occurrences' p n ∙ s ⦃λ_ _. False⦄)"
  using realloc_spec_nonempty[of s p "unat n"] by (auto simp: ms_realloc_occurrences'_def runs_to_iff)

lemma ms_free_occurrences'_nonvacuous:
  "free_pre (ghost'state_' s) p ⟹ ¬ (ms_free_occurrences' p ∙ s ⦃λ_ _. False⦄)"
  using free_spec_nonempty[of p s] by (auto simp: ms_free_occurrences'_def runs_to_iff)

end
