(* The simplifier scalars survive every core function the simplifier calls
   on its embedded base solver (isabelle/SIMP_PLAN.md WP3 open item 1,
   prerequisite of WP4).

   ssded q s t (Simp_Rep) says that the scalars in
   dedicated_heap_MsSimpSolver_C at q are unchanged.  No C statement of the
   core writes that heap; only the opaque allocator calls (specified by
   realloc_rel / free_rel) can change it, and only if the released or
   acquired block meets the struct at q.

   Side condition sdisj q s: the struct at q is a root object of the typing,
   and every block of the allocator table avoids its span.  This is a
   property of the allocator table alone, so it is preserved by every
   allocator call (the old block is released, the new one is fresh) and by
   every other statement; hence every core function f gets

       sdisj q s ⟹ f' args ∙ s ?⦃λ_ t. sskeep q s t⦄,
       sskeep q s t ≡ ssded q s t ∧ sdisj q t

   by runs_to_vcg alone, with no representation invariant: the allocator
   rules below are [runs_to_vcg] rules whose only premise is sdisj, and loops
   take the invariant sskeep.  simp_rep gives the block part for the base and
   simplifier blocks (SOWN); the remaining blocks of the table are the
   client's (tbl_exact), which must avoid the struct.  *)
theory Simp_Ssded
  imports Simp_Rep Occ_Vec "MiniSat_AC2.Arena_Rep"
begin

section ‹The side condition›

definition sdisj :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ bool" where
  "sdisj q s ≡ root_ptr_valid (heap_typing s) q ∧
     (∀a sz. ghost'state_'' s a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {})"

definition sskeep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sskeep q s t ≡ ssded q s t ∧ sdisj q t"

lemma sskeep_refl: "sdisj q s ⟹ sskeep q s s"
  by (simp add: sskeep_def)

lemma sskeep_trans: "sskeep q s t ⟹ sskeep q t u ⟹ sskeep q s u"
  by (auto simp: sskeep_def ssded_def)

lemma sskeep_sdisj: "sskeep q s t ⟹ sdisj q t"
  by (simp add: sskeep_def)

lemma sskeep_ssded: "sskeep q s t ⟹ ssded q s t"
  by (simp add: sskeep_def)

lemma sdisj_valid: "sdisj q s ⟹ IS_VALID(MsSimpSolver_C) s q"
  unfolding sdisj_def by (rule core.root_ptr_valid_ptr_valid) simp

lemma sdisj_typed: "sdisj q s ⟹ x ∈ ptr_span q ⟹ fst (heap_typing s x)"
  unfolding sdisj_def using root_ptr_valid_typed by blast

text ‹Anchored forms: the side condition and the result are taken relative
  to a fixed initial state ‹ini›, so ‹runs_to_vcg› chains them without
  transitivity steps.›

lemma sskeep_cong:
  "sskeep q ini t ⟹ dedicated_heap_MsSimpSolver_C u = dedicated_heap_MsSimpSolver_C t ⟹
   heap_typing u = heap_typing t ⟹ ghost'state_'' u = ghost'state_'' t ⟹ sskeep q ini u"
  by (simp add: sskeep_def ssded_def sdisj_def)

text ‹The derived heap writes leave the three components of ‹sskeep› alone.›
lemma sk_map_simps[simp]:
  "dedicated_heap_MsSimpSolver_C (heap_MsIntSlot_C_map p0 g0 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsIntSlot_C_map p0 g0 h) = heap_typing h"
  "ghost'state_'' (heap_MsIntSlot_C_map p0 g0 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsOccurrenceVec_C_map p1 g1 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsOccurrenceVec_C_map p1 g1 h) = heap_typing h"
  "ghost'state_'' (heap_MsOccurrenceVec_C_map p1 g1 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsOccurrence_C_map p2 g2 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsOccurrence_C_map p2 g2 h) = heap_typing h"
  "ghost'state_'' (heap_MsOccurrence_C_map p2 g2 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsWatchListVec_C_map p3 g3 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsWatchListVec_C_map p3 g3 h) = heap_typing h"
  "ghost'state_'' (heap_MsWatchListVec_C_map p3 g3 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsArena_C_map p4 g4 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsArena_C_map p4 g4 h) = heap_typing h"
  "ghost'state_'' (heap_MsArena_C_map p4 g4 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsClause_C_map p5 g5 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsClause_C_map p5 g5 h) = heap_typing h"
  "ghost'state_'' (heap_MsClause_C_map p5 g5 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsAllocation_C_map p6 g6 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsAllocation_C_map p6 g6 h) = heap_typing h"
  "ghost'state_'' (heap_MsAllocation_C_map p6 g6 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsRefQueue_C_map p7 g7 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsRefQueue_C_map p7 g7 h) = heap_typing h"
  "ghost'state_'' (heap_MsRefQueue_C_map p7 g7 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsWatchList_C_map p8 g8 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsWatchList_C_map p8 g8 h) = heap_typing h"
  "ghost'state_'' (heap_MsWatchList_C_map p8 g8 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsWatcher_C_map p9 g9 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsWatcher_C_map p9 g9 h) = heap_typing h"
  "ghost'state_'' (heap_MsWatcher_C_map p9 g9 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsHeap_C_map p10 g10 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsHeap_C_map p10 g10 h) = heap_typing h"
  "ghost'state_'' (heap_MsHeap_C_map p10 g10 h) = ghost'state_'' h"
  "dedicated_heap_MsSimpSolver_C (heap_MsSolver_C_map p11 g11 h) = dedicated_heap_MsSimpSolver_C h"
  "heap_typing (heap_MsSolver_C_map p11 g11 h) = heap_typing h"
  "ghost'state_'' (heap_MsSolver_C_map p11 g11 h) = ghost'state_'' h"
  by (simp_all add: heap_MsIntSlot_C_map_def heap_MsOccurrenceVec_C_map_def heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def heap_MsSolver_C_map_def)

lemma sk_anchor:
  "(sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q r t) ⟹ P) ⟹ sskeep q ini s ⟹
   (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ P"
  by (meson sskeep_sdisj sskeep_trans)

section ‹The allocator calls›

lemma read_ded_eq:
  fixes q :: "'a::mem_type ptr"
  assumes v: "PTR_VALID('a) (hrs_htd h) q" and v': "PTR_VALID('a) (hrs_htd h') q"
  assumes mem: "∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem h a"
  shows "read_dedicated_heap h' q = read_dedicated_heap h q"
proof -
  have "h_val (hrs_mem h') q = h_val (hrs_mem h) q"
    unfolding h_val_def using mem by (auto intro!: arg_cong[where f=from_bytes] heap_list_h_eq2)
  then show ?thesis
    using v v' by (simp add: core.read_dedicated_heap_def core.ptr_valid.ptr_valid_plift_Some_hval)
qed

lemma lift_sskeep:
  assumes sd: "sdisj q (lift_global_heap g)"
  assumes ty: "∀a ∈ ptr_span q. hrs_htd h' a = hrs_htd (t_hrs_' g) a"
  assumes mem: "∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem (t_hrs_' g) a"
  assumes gh: "∀a sz. tbl' a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
  shows "sskeep q (lift_global_heap g) (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  have rv: "root_ptr_valid (hrs_htd (t_hrs_' g)) q"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have rv': "root_ptr_valid (hrs_htd h') q"
    using rv root_ptr_valid_frame[of q "hrs_htd h'" "hrs_htd (t_hrs_' g)"] ty by simp
  have "read_dedicated_heap h' q = read_dedicated_heap (t_hrs_' g) q"
    by (rule read_ded_eq[OF core.root_ptr_valid_ptr_valid[OF rv] core.root_ptr_valid_ptr_valid[OF rv'] mem])
  then show ?thesis
    using rv' gh by (simp add: sskeep_def ssded_def sdisj_def lift_global_heap_def)
qed

lemma realloc_rel_sskeep:
  assumes rel: "(v, h', tbl') ∈ realloc_rel (p :: 'e::mem_type ptr) n (t_hrs_' g, ghost'state_' g)"
    and pre: "realloc_pre (ghost'state_' g) p"
    and sd: "sdisj q (lift_global_heap g)"
  shows "sskeep q (lift_global_heap g) (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?m = "hrs_mem ?h" let ?tbl = "ghost'state_' g"
  let ?z = "size_of TYPE('e)"
  let ?osz = "old_size ?tbl p"
  let ?OB = "{ptr_val p ..+ ?osz}"
  have tblq: "∀a sz. ?tbl a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have tyq: "∀x ∈ ptr_span q. fst (?d x)"
    using sdisj_typed[OF sd] by (simp add: lift_global_heap_def)
  have obq: "?OB ∩ ptr_span q = {}"
  proof (cases "p = NULL")
    case True then show ?thesis by (simp add: old_size_def)
  next
    case False
    then obtain sz where "?tbl (ptr_val p) = Some sz" using pre by (auto simp: realloc_pre_def)
    then show ?thesis using tblq False by (simp add: old_size_def)
  qed
  from rel consider
      (fail) "hrs_htd h' = ?d" "tbl' = ?tbl" "mem_agree ?d ?m (hrs_mem h')"
    | (ok) "fresh_block TYPE('e) (if p = NULL then ?tbl else ?tbl(ptr_val p := None))
             (release ?OB ?d) (ptr_val v) (n * ?z)"
        "hrs_htd h' = alloc_typing v n (release ?OB ?d)"
        "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))(ptr_val v ↦ n * ?z)"
        "mem_agree (release ?OB ?d) ?m (hrs_mem h')"
    by (auto simp: realloc_rel_def Let_def)
  then show ?thesis
  proof cases
    case fail
    show ?thesis
      by (rule lift_sskeep[OF sd]) (use fail tyq tblq in ‹auto simp: mem_agree_def›)
  next
    case ok
    let ?NB = "{ptr_val v ..+ n * ?z}"
    have d0q: "∀x ∈ ptr_span q. release ?OB ?d x = ?d x"
    proof
        fix x assume "x ∈ ptr_span q"
        then have "x ∉ ?OB" using obq by blast
        then show "release ?OB ?d x = ?d x" by (simp add: release_def)
      qed
    have nbq: "?NB ∩ ptr_span q = {}"
      using ok(1) d0q tyq by (fastforce simp: fresh_block_def)
    have tyeq: "∀x ∈ ptr_span q. hrs_htd h' x = ?d x"
    proof
      fix x assume x: "x ∈ ptr_span q"
      then have nx: "x ∉ ?NB" using nbq by blast
      show "hrs_htd h' x = ?d x" using ok(2) alloc_typing_other[OF nx] d0q x by simp
    qed
    show ?thesis
    proof (rule lift_sskeep[OF sd tyeq])
      show "∀a ∈ ptr_span q. hrs_mem h' a = ?m a"
        using ok(4) d0q tyq by (simp add: mem_agree_def)
      show "∀a sz. tbl' a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
        using ok(3) tblq nbq by (auto simp: fun_upd_apply split: if_splits)
    qed
  qed
qed

lemma free_rel_sskeep:
  assumes rel: "((), h', tbl') ∈ free_rel (p :: 'e::c_type ptr) (t_hrs_' g, ghost'state_' g)"
    and pre: "free_pre (ghost'state_' g) p"
    and sd: "sdisj q (lift_global_heap g)"
  shows "sskeep q (lift_global_heap g) (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?m = "hrs_mem ?h" let ?tbl = "ghost'state_' g"
  let ?OB = "{ptr_val p ..+ old_size ?tbl p}"
  have tblq: "∀a sz. ?tbl a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have tyq: "∀x ∈ ptr_span q. fst (?d x)"
    using sdisj_typed[OF sd] by (simp add: lift_global_heap_def)
  have obq: "?OB ∩ ptr_span q = {}"
  proof (cases "p = NULL")
    case True then show ?thesis by (simp add: old_size_def)
  next
    case False
    then obtain sz where "?tbl (ptr_val p) = Some sz" using pre by (auto simp: free_pre_def)
    then show ?thesis using tblq False by (simp add: old_size_def)
  qed
  from rel have r: "hrs_htd h' = release ?OB ?d" "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))"
    "mem_agree (release ?OB ?d) ?m (hrs_mem h')"
    by (auto simp: free_rel_def Let_def)
  have d0q: "∀x ∈ ptr_span q. release ?OB ?d x = ?d x"
  proof
    fix x assume "x ∈ ptr_span q"
    then have "x ∉ ?OB" using obq by blast
    then show "release ?OB ?d x = ?d x" by (simp add: release_def)
  qed
  show ?thesis
  proof (rule lift_sskeep[OF sd])
    show "∀a ∈ ptr_span q. hrs_htd h' a = ?d a" using r(1) d0q by simp
    show "∀a ∈ ptr_span q. hrs_mem h' a = ?m a" using r(3) d0q tyq by (simp add: mem_agree_def)
    show "∀a sz. tbl' a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
      using r(2) tblq by (auto simp: fun_upd_apply split: if_splits)
  qed
qed

lemma exec_realloc_sskeep:
  fixes p :: "'e::mem_type ptr"
  assumes sd: "sdisj q s" and Q: "⋀r t. sskeep q s t ⟹ Q (Result r) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. realloc_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     (ra, (a, b), tbl') ∈ realloc_rel p (unat n) (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal for g v a b tbl' using Q realloc_rel_sskeep[of v "(a, b)" tbl' p "unat n" g q] sd by simp
  done

lemma exec_free_sskeep:
  fixes p :: "'e::c_type ptr"
  assumes sd: "sdisj q s" and Q: "⋀t. sskeep q s t ⟹ Q (Result ()) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. free_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     ((), (a, b), tbl') ∈ free_rel p (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal for g a b tbl' using Q free_rel_sskeep[of "(a, b)" tbl' p g q] sd by simp
  done

text ‹The allocator wrappers of every element type, as ‹runs_to_vcg› rules
  whose only premise is the side condition.›

lemma realloc_ints_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_ints_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_ints_L_def ms_realloc_ints'_def by (rule exec_realloc_sskeep)

lemma free_ints_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  unfolding free_ints_L_def ms_free_ints'_def by (rule exec_free_sskeep)

lemma realloc_ints_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_ints_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_ints_L_sk])

lemma free_ints_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_ints_L_sk])

lemma realloc_crefs_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_crefs_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_crefs_L_def ms_realloc_crefs'_def by (rule exec_realloc_sskeep)

lemma free_crefs_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ?⦃Q⦄"
  unfolding free_crefs_L_def ms_free_crefs'_def by (rule exec_free_sskeep)

lemma realloc_crefs_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_crefs_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_crefs_L_sk])

lemma free_crefs_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_crefs_L_sk])

lemma realloc_reals_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_reals_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_reals_L_def ms_realloc_reals'_def by (rule exec_realloc_sskeep)

lemma free_reals_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ?⦃Q⦄"
  unfolding free_reals_L_def ms_free_reals'_def by (rule exec_free_sskeep)

lemma realloc_reals_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_reals_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_reals_L_sk])

lemma free_reals_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_reals_L_sk])

lemma realloc_watchers_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_watchers_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_watchers_L_def ms_realloc_watchers'_def by (rule exec_realloc_sskeep)

lemma free_watchers_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ?⦃Q⦄"
  unfolding free_watchers_L_def ms_free_watchers'_def by (rule exec_free_sskeep)

lemma realloc_watchers_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_watchers_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_watchers_L_sk])

lemma free_watchers_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_watchers_L_sk])

lemma realloc_watch_lists_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_watch_lists_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_watch_lists_L_def ms_realloc_watch_lists'_def by (rule exec_realloc_sskeep)

lemma free_watch_lists_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ?⦃Q⦄"
  unfolding free_watch_lists_L_def ms_free_watch_lists'_def by (rule exec_free_sskeep)

lemma realloc_watch_lists_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_watch_lists_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_watch_lists_L_sk])

lemma free_watch_lists_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_watch_lists_L_sk])

lemma realloc_allocations_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_allocations_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_allocations_L_def ms_realloc_allocations'_def by (rule exec_realloc_sskeep)

lemma free_allocations_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ?⦃Q⦄"
  unfolding free_allocations_L_def ms_free_allocations'_def by (rule exec_free_sskeep)

lemma realloc_allocations_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_allocations_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_allocations_L_sk])

lemma free_allocations_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_allocations_L_sk])

lemma realloc_occurrences_L_sk:
  "sdisj q s ⟹ (⋀r t. sskeep q s t ⟹ Q (Result r) t) ⟹ realloc_occurrences_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_occurrences_L_def ms_realloc_occurrences'_def by (rule exec_realloc_sskeep)

lemma free_occurrences_L_sk:
  "sdisj q s ⟹ (⋀t. sskeep q s t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ?⦃Q⦄"
  unfolding free_occurrences_L_def ms_free_occurrences'_def by (rule exec_free_sskeep)

lemma realloc_occurrences_L_ska:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q (Result r) t) ⟹ realloc_occurrences_L p n ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result r)", OF realloc_occurrences_L_sk])

lemma free_occurrences_L_ska:
  "sskeep q ini s ⟹ (⋀t. sskeep q ini t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ?⦃Q⦄"
  by (rule sk_anchor[where Q="λr. Q (Result ())", OF free_occurrences_L_sk])

lemmas sk_alloc =
  realloc_ints_L_ska
  free_ints_L_ska
  realloc_crefs_L_ska
  free_crefs_L_ska
  realloc_reals_L_ska
  free_reals_L_ska
  realloc_watchers_L_ska
  free_watchers_L_ska
  realloc_watch_lists_L_ska
  free_watch_lists_L_ska
  realloc_allocations_L_ska
  free_allocations_L_ska
  realloc_occurrences_L_ska
  free_occurrences_L_ska

subsection ‹Stack-allocated locals›

text ‹Partial-correctness rules for the three stack-allocation combinators.›

lemma (in typ_heap_typing) runs_to_partial_guard_with_fresh_stack_ptr[runs_to_vcg]:
  assumes "⋀d ptr vs. (ptr, d) ∈ stack_allocs n 𝒮 TYPE('a) (heap_typing s) ⟹ vs ∈ init s ⟹ length vs = n ⟹
     f ptr ∙ (stack_ptr_acquire n vs ptr d s) ?⦃λr u. Q r (stack_ptr_release n ptr u)⦄"
  shows "guard_with_fresh_stack_ptr n init f ∙ s ?⦃Q⦄"
  unfolding guard_with_fresh_stack_ptr_def assume_stack_alloc_def
  apply runs_to_vcg
  apply (rule runs_to_partial_weaken[OF assms], assumption+)
  apply runs_to_vcg
  done

lemma (in typ_heap_typing) runs_to_partial_with_fresh_stack_ptr[runs_to_vcg]:
  assumes "⋀d ptr vs. (ptr, d) ∈ stack_allocs n 𝒮 TYPE('a) (heap_typing s) ⟹ vs ∈ init s ⟹ length vs = n ⟹
     f ptr ∙ (stack_ptr_acquire n vs ptr d s) ?⦃λr u. Q r (stack_ptr_release n ptr u)⦄"
  shows "with_fresh_stack_ptr n init f ∙ s ?⦃Q⦄"
  unfolding with_fresh_stack_ptr_def assume_stack_alloc_def on_exit_def
  apply runs_to_vcg
  apply (rule runs_to_partial_weaken[OF assms], assumption+)
  apply runs_to_vcg
  done

lemma (in typ_heap_typing) runs_to_partial_assume_with_fresh_stack_ptr[runs_to_vcg]:
  assumes "⋀d ptr vs. (ptr, d) ∈ stack_allocs n 𝒮 TYPE('a) (heap_typing s) ⟹ vs ∈ init s ⟹ length vs = n ⟹
     f ptr ∙ (stack_ptr_acquire n vs ptr d s) ?⦃λr u. Q r (stack_ptr_release n ptr u)⦄"
  shows "assume_with_fresh_stack_ptr n init f ∙ s ?⦃Q⦄"
  unfolding assume_with_fresh_stack_ptr_def assume_stack_alloc_def
  apply runs_to_vcg
  apply (rule runs_to_partial_weaken[OF assms], assumption+)
  apply runs_to_vcg
  done

lemma fold_keep: "(⋀i s. g (F i s) = g s) ⟹ g (fold F xs s) = g s"
  by (induct xs arbitrary: s) simp_all


text ‹A stack allocation avoids the struct (it is a root object of size
  greater than one, so not stack-free), and so does its release.›
lemma stack_alloc_sdisj:
  fixes p :: "'a::mem_type ptr"
  assumes sd: "sdisj q s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
  shows "{ptr_val p ..+ n * size_of TYPE('a)} ∩ ptr_span q = {}"
proof -
  have "{ptr_val p ..+ n * size_of TYPE('a)} ⊆ stack_free (heap_typing s)"
    using al by (rule stack_allocs_cases) simp
  moreover have "ptr_span q ∩ stack_free (heap_typing s) = {}"
    using sd by (intro root_ptr_valid_stack_free_disj) (simp_all add: sdisj_def)
  ultimately show ?thesis by blast
qed

lemma sskeep_acquire:
  fixes p :: "'a::mem_type ptr"
  assumes k: "sskeep q ini s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "dedicated_heap_MsSimpSolver_C u = dedicated_heap_MsSimpSolver_C s"
       "ghost'state_'' u = ghost'state_'' s" "heap_typing u = d"
  shows "sskeep q ini u"
proof -
  have "root_ptr_valid (heap_typing s) q" using k by (simp add: sskeep_def sdisj_def)
  then have "root_ptr_valid d q"
    by (rule stack_allocs_preserves_root_ptr_valid[OF al, rotated]) simp
  then show ?thesis using k e by (simp add: sskeep_def ssded_def sdisj_def)
qed

lemma sskeep_release:
  fixes p :: "'a::mem_type ptr"
  assumes k: "sskeep q ini t" and k0: "sskeep q ini s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "dedicated_heap_MsSimpSolver_C u = dedicated_heap_MsSimpSolver_C t"
       "ghost'state_'' u = ghost'state_'' t" "heap_typing u = stack_releases n p (heap_typing t)"
  shows "sskeep q ini u"
proof -
  have dj: "{ptr_val p ..+ n * size_of TYPE('a)} ∩ ptr_span q = {}"
    by (rule stack_alloc_sdisj[OF sskeep_sdisj[OF k0] al])
  have "root_ptr_valid (heap_typing t) q" using k by (simp add: sskeep_def sdisj_def)
  then have "root_ptr_valid (stack_releases n p (heap_typing t)) q"
    using root_ptr_valid_frame[of q "stack_releases n p (heap_typing t)" "heap_typing t"]
          stack_releases_other[of _ p n "heap_typing t"] dj by blast
  then show ?thesis using k e by (simp add: sskeep_def ssded_def sdisj_def)
qed

lemma sk_acq_MsHeap_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsHeap_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsHeap_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsHeap_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsHeap_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsHeap_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsArena_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsArena_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsArena_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsArena_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsArena_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsArena_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsClause_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsClause_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsClause_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsClause_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsClause_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsClause_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsSolver_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsSolver_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsSolver_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsSolver_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsSolver_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsSolver_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsSolver_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsSolver_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsIntSlot_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsIntSlot_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsIntSlot_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsIntSlot_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsIntSlot_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsWatcher_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsWatcher_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsWatcher_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsWatcher_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsWatcher_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatcher_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsRefQueue_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsRefQueue_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsRefQueue_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsRefQueue_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsRefQueue_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsWatchList_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsWatchList_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsWatchList_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsWatchList_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsWatchList_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatchList_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsAllocation_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsAllocation_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsAllocation_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsAllocation_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsAllocation_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsAllocation_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsOccurrence_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsOccurrence_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsOccurrence_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsOccurrence_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsOccurrence_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsWatchListVec_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsWatchListVec_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsWatchListVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsWatchListVec_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatchListVec_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsOccurrenceVec_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsOccurrenceVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsOccurrenceVec_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsOccurrenceVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsOccurrenceVec_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsOccurrenceVec_C.stack_ptr_release_def fold_keep)

lemma sk_acq_w64:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹
   sskeep q ini (heap_w64.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_w64.stack_ptr_acquire_def fold_keep)

lemma sk_rel_w64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_w64.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_w64.stack_ptr_release_def fold_keep)

lemma sk_acq_w32:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹
   sskeep q ini (heap_w32.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_w32.stack_ptr_acquire_def fold_keep)

lemma sk_rel_w32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_w32.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_w32.stack_ptr_release_def fold_keep)

lemma sk_acq_w8:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹
   sskeep q ini (heap_w8.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_w8.stack_ptr_acquire_def fold_keep)

lemma sk_rel_w8:
  assumes "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_w8.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_w8.stack_ptr_release_def fold_keep)

lemma sk_acq_w32_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹
   sskeep q ini (heap_w32'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_w32'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_w32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_w32'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_w32'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsReal_C_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹
   sskeep q ini (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsReal_C'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsReal_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsReal_C'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsReal_C'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_unit_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹
   sskeep q ini (heap_unit'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_unit'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_unit_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_unit'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_unit'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsArena_C_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹
   sskeep q ini (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsArena_C'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsArena_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsArena_C'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsArena_C'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsWatcher_C_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹
   sskeep q ini (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsWatcher_C'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsWatcher_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsWatcher_C'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatcher_C'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsWatchList_C_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹
   sskeep q ini (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsWatchList_C'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsWatchList_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsWatchList_C'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatchList_C'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsAllocation_C_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s) ⟹
   sskeep q ini (heap_MsAllocation_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsAllocation_C'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsAllocation_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsAllocation_C'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsAllocation_C'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsOccurrence_C_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s) ⟹
   sskeep q ini (heap_MsOccurrence_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsOccurrence_C'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsOccurrence_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsOccurrence_C'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsOccurrence_C'ptr.stack_ptr_release_def fold_keep)

lemma sk_acq_MsLit_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsLit_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsLit_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsLit_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsLit_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsLit_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsReal_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsReal_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsReal_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsReal_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsReal_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsReal_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsLbool_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsLbool_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsLbool_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsLbool_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsLbool_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsLbool_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsRealF_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsRealF_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsRealF_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsRealF_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsRealF_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsRealF_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsIntVec_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsIntVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsIntVec_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsIntVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsIntVec_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsIntVec_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsCRefVec_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsCRefVec_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsCRefVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsCRefVec_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsCRefVec_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsRealVec_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsRealVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsRealVec_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsRealVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsRealVec_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsRealVec_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsWatcherVec_C:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹
   sskeep q ini (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsWatcherVec_C.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsWatcherVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsWatcherVec_C.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatcherVec_C.stack_ptr_release_def fold_keep)

lemma sk_acq_MsClause_C_extra_C_struct:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹
   sskeep q ini (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_MsClause_C'extra_C'struct.stack_ptr_acquire_def fold_keep)

lemma sk_rel_MsClause_C_extra_C_struct:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_MsClause_C'extra_C'struct.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_MsClause_C'extra_C'struct.stack_ptr_release_def fold_keep)

lemma sk_acq_s64:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹
   sskeep q ini (heap_s64.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_s64.stack_ptr_acquire_def fold_keep)

lemma sk_rel_s64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_s64.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_s64.stack_ptr_release_def fold_keep)

lemma sk_acq_s32:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹
   sskeep q ini (heap_s32.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_s32.stack_ptr_acquire_def fold_keep)

lemma sk_rel_s32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_s32.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_s32.stack_ptr_release_def fold_keep)

lemma sk_acq_s32_ptr:
  "sskeep q ini s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹
   sskeep q ini (heap_s32'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) sskeep_acquire) (simp_all add: heap_s32'ptr.stack_ptr_acquire_def fold_keep)

lemma sk_rel_s32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s)" "sskeep q ini t" "sskeep q ini s"
  shows "sskeep q ini (heap_s32'ptr.stack_ptr_release n p t)"
  by (rule sskeep_release[OF assms(2,3,1)]) (simp_all add: heap_s32'ptr.stack_ptr_release_def fold_keep)

lemmas sk_acq = sk_acq_MsHeap_C sk_acq_MsArena_C sk_acq_MsClause_C sk_acq_MsSolver_C sk_acq_MsIntSlot_C sk_acq_MsWatcher_C sk_acq_MsRefQueue_C sk_acq_MsWatchList_C sk_acq_MsAllocation_C sk_acq_MsOccurrence_C sk_acq_MsWatchListVec_C sk_acq_MsOccurrenceVec_C sk_acq_w64 sk_acq_w32 sk_acq_w8 sk_acq_w32_ptr sk_acq_MsReal_C_ptr sk_acq_unit_ptr sk_acq_MsArena_C_ptr sk_acq_MsWatcher_C_ptr sk_acq_MsWatchList_C_ptr sk_acq_MsAllocation_C_ptr sk_acq_MsOccurrence_C_ptr sk_acq_MsLit_C sk_acq_MsReal_C sk_acq_MsLbool_C sk_acq_MsRealF_C sk_acq_MsIntVec_C sk_acq_MsCRefVec_C sk_acq_MsRealVec_C sk_acq_MsWatcherVec_C sk_acq_MsClause_C_extra_C_struct sk_acq_s64 sk_acq_s32 sk_acq_s32_ptr
lemmas sk_rel = sk_rel_MsHeap_C sk_rel_MsArena_C sk_rel_MsClause_C sk_rel_MsSolver_C sk_rel_MsIntSlot_C sk_rel_MsWatcher_C sk_rel_MsRefQueue_C sk_rel_MsWatchList_C sk_rel_MsAllocation_C sk_rel_MsOccurrence_C sk_rel_MsWatchListVec_C sk_rel_MsOccurrenceVec_C sk_rel_w64 sk_rel_w32 sk_rel_w8 sk_rel_w32_ptr sk_rel_MsReal_C_ptr sk_rel_unit_ptr sk_rel_MsArena_C_ptr sk_rel_MsWatcher_C_ptr sk_rel_MsWatchList_C_ptr sk_rel_MsAllocation_C_ptr sk_rel_MsOccurrence_C_ptr sk_rel_MsLit_C sk_rel_MsReal_C sk_rel_MsLbool_C sk_rel_MsRealF_C sk_rel_MsIntVec_C sk_rel_MsCRefVec_C sk_rel_MsRealVec_C sk_rel_MsWatcherVec_C sk_rel_MsClause_C_extra_C_struct sk_rel_s64 sk_rel_s32 sk_rel_s32_ptr

text ‹Every state update of a core function other than an allocator call or
  a stack allocation keeps the three components of ‹sskeep›.›
lemma sk_upd:
  "sskeep q ini (heap_w64_update g0 t) = sskeep q ini t"
  "sskeep q ini (heap_w32_update g1 t) = sskeep q ini t"
  "sskeep q ini (heap_w8_update g2 t) = sskeep q ini t"
  "sskeep q ini (heap_w32'ptr_update g3 t) = sskeep q ini t"
  "sskeep q ini (heap_MsReal_C'ptr_update g4 t) = sskeep q ini t"
  "sskeep q ini (heap_unit'ptr_update g5 t) = sskeep q ini t"
  "sskeep q ini (heap_MsArena_C'ptr_update g6 t) = sskeep q ini t"
  "sskeep q ini (heap_MsWatcher_C'ptr_update g7 t) = sskeep q ini t"
  "sskeep q ini (heap_MsWatchList_C'ptr_update g8 t) = sskeep q ini t"
  "sskeep q ini (heap_MsAllocation_C'ptr_update g9 t) = sskeep q ini t"
  "sskeep q ini (heap_MsLit_C_update g10 t) = sskeep q ini t"
  "sskeep q ini (heap_MsReal_C_update g11 t) = sskeep q ini t"
  "sskeep q ini (heap_MsLbool_C_update g12 t) = sskeep q ini t"
  "sskeep q ini (heap_MsRealF_C_update g13 t) = sskeep q ini t"
  "sskeep q ini (heap_MsIntVec_C_update g14 t) = sskeep q ini t"
  "sskeep q ini (heap_MsCRefVec_C_update g15 t) = sskeep q ini t"
  "sskeep q ini (heap_MsRealVec_C_update g16 t) = sskeep q ini t"
  "sskeep q ini (heap_MsWatcherVec_C_update g17 t) = sskeep q ini t"
  "sskeep q ini (heap_MsClause_C'extra_C'struct_update g18 t) = sskeep q ini t"
  "sskeep q ini (heap_MsOccurrence_C'ptr_update g19 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsClause_C_update g20 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsAllocation_C_update g21 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsWatchList_C_update g22 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsRefQueue_C_update g23 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsWatcher_C_update g24 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsWatchListVec_C_update g25 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsArena_C_update g26 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsHeap_C_update g27 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsSolver_C_update g28 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsOccurrenceVec_C_update g29 t) = sskeep q ini t"
  "sskeep q ini (dedicated_heap_MsOccurrence_C_update g30 t) = sskeep q ini t"
  "sskeep q ini (heap_MsIntSlot_C_map p0 h0 t) = sskeep q ini t"
  "sskeep q ini (heap_MsOccurrenceVec_C_map p1 h1 t) = sskeep q ini t"
  "sskeep q ini (heap_MsOccurrence_C_map p2 h2 t) = sskeep q ini t"
  "sskeep q ini (heap_MsWatchListVec_C_map p3 h3 t) = sskeep q ini t"
  "sskeep q ini (heap_MsArena_C_map p4 h4 t) = sskeep q ini t"
  "sskeep q ini (heap_MsClause_C_map p5 h5 t) = sskeep q ini t"
  "sskeep q ini (heap_MsAllocation_C_map p6 h6 t) = sskeep q ini t"
  "sskeep q ini (heap_MsRefQueue_C_map p7 h7 t) = sskeep q ini t"
  "sskeep q ini (heap_MsWatchList_C_map p8 h8 t) = sskeep q ini t"
  "sskeep q ini (heap_MsWatcher_C_map p9 h9 t) = sskeep q ini t"
  "sskeep q ini (heap_MsHeap_C_map p10 h10 t) = sskeep q ini t"
  "sskeep q ini (heap_MsSolver_C_map p11 h11 t) = sskeep q ini t"
  by (simp_all add: sskeep_def ssded_def sdisj_def)

method sk = (assumption | (rule sk_acq, (sk)[1], (assumption | (simp; fail))) | (rule sk_rel, assumption, (sk)[1], (sk)[1]) |
  (simp (no_asm) only: sk_upd, ((sk)[1])?) | (erule sskeep_cong; simp (no_asm); fail))

section ‹Loops›

named_theorems skv "runs_to_vcg rules keeping sskeep (instantiate q and ini)"

lemma whileLoop_skv[skv]:
  "sskeep q ini s ⟹ (⋀a u. C a u ⟹ sskeep q ini u ⟹ B a ∙ u ?⦃λ_ u'. sskeep q ini u'⦄) ⟹
   (⋀r u. sskeep q ini u ⟹ P r u) ⟹ whileLoop C B a ∙ s ?⦃P⦄"
  by (rule runs_to_partial_whileLoop[where I="λ_ u. sskeep q ini u"]) auto

section ‹Container primitives›

lemma ms_vec_reserve'_sk: "sskeep q ini s ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_reserve'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_sk]) auto

lemma ms_vec_init'_sk: "sskeep q ini s ⟹ ms_vec_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_init'_sk]) auto

lemma ms_vec_push'_sk: "sskeep q ini s ⟹ ms_vec_push' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_push'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_push'_sk]) auto

lemma ms_vec_get'_sk: "sskeep q ini s ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_get'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_get'_sk]) auto

lemma ms_vec_set'_sk: "sskeep q ini s ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_set'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_set'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_set'_sk]) auto

lemma ms_vec_pop'_sk: "sskeep q ini s ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_pop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_pop'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_pop'_sk]) auto

lemma ms_vec_shrink'_sk: "sskeep q ini s ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_shrink'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_shrink'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_shrink'_sk]) auto

lemma ms_vec_grow_to'_sk: "sskeep q ini s ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_grow_to'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_grow_to'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_grow_to'_sk]) auto

lemma ms_vec_copy'_sk: "sskeep q ini s ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_copy'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_copy'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_copy'_sk]) auto

lemma ms_vec_clear'_sk: "sskeep q ini s ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_clear'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_sk]) auto

lemma ms_vec_move'_sk: "sskeep q ini s ⟹ ms_vec_move' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_vec_move'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_vec_move'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_vec_move' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_move'_sk]) auto

lemma ms_cref_vec_init'_sk: "sskeep q ini s ⟹ ms_cref_vec_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_cref_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_cref_vec_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_cref_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_init'_sk]) auto

lemma ms_cref_vec_reserve'_sk: "sskeep q ini s ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_cref_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_cref_vec_reserve'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_sk]) auto

lemma ms_cref_vec_push'_sk: "sskeep q ini s ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_cref_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_cref_vec_push'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_push'_sk]) auto

lemma ms_cref_vec_clear'_sk: "sskeep q ini s ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_cref_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_cref_vec_clear'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_clear'_sk]) auto

lemma ms_real_vec_init'_sk: "sskeep q ini s ⟹ ms_real_vec_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_real_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_real_vec_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_init'_sk]) auto

lemma ms_real_vec_reserve'_sk: "sskeep q ini s ⟹ ms_real_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_real_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_real_vec_reserve'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_reserve'_sk]) auto

lemma ms_real_vec_clear'_sk: "sskeep q ini s ⟹ ms_real_vec_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_real_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_real_vec_clear'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_clear'_sk]) auto

lemma ms_watcher_vec_init'_sk: "sskeep q ini s ⟹ ms_watcher_vec_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watcher_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watcher_vec_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watcher_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_init'_sk]) auto

lemma ms_watcher_vec_reserve'_sk: "sskeep q ini s ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watcher_vec_reserve'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_sk]) auto

lemma ms_watcher_vec_push'_sk: "sskeep q ini s ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watcher_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watcher_vec_push'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_push'_sk]) auto

lemma ms_watcher_vec_clear'_sk: "sskeep q ini s ⟹ ms_watcher_vec_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watcher_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watcher_vec_clear'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watcher_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_clear'_sk]) auto

lemma ms_watch_list_vec_init'_sk: "sskeep q ini s ⟹ ms_watch_list_vec_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watch_list_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watch_list_vec_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watch_list_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_init'_sk]) auto

lemma ms_watch_list_vec_reserve'_sk: "sskeep q ini s ⟹ ms_watch_list_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watch_list_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watch_list_vec_reserve'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watch_list_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_reserve'_sk]) auto

lemma ms_watch_list_vec_clear'_sk: "sskeep q ini s ⟹ ms_watch_list_vec_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_watch_list_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_watch_list_vec_clear'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_watch_list_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_clear'_sk]) auto

lemma ms_occurrence_vec_init'_sk: "sskeep q ini s ⟹ ms_occurrence_vec_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_occurrence_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_occurrence_vec_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_occurrence_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_occurrence_vec_init'_sk]) auto

lemma ms_occurrence_vec_reserve'_sk: "sskeep q ini s ⟹ ms_occurrence_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_occurrence_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_occurrence_vec_reserve'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_occurrence_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_occurrence_vec_reserve'_sk]) auto

lemma ms_occurrence_vec_clear'_sk: "sskeep q ini s ⟹ ms_occurrence_vec_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_occurrence_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_occurrence_vec_clear'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_occurrence_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_occurrence_vec_clear'_sk]) auto


section ‹Arena, clause and core functions›



lemma literal_selection_sort'_sk: "sskeep q ini s ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding literal_selection_sort'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma literal_selection_sort'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_selection_sort'_sk]) auto


text ‹Partial correctness is admissible, so the fixed-point induction of a
  recursive function applies (‹literal_sort›).›
lemma adm2_partial:
  "ccpo.admissible (fun_lub gfp.lub_fun) (fun_ord gfp.le_fun) (λf. ∀a n s. P s ⟶ f a n ∙ s ?⦃Q⦄)"
  unfolding gfp_lub_fun gfp_le_fun
  apply (intro admissible_all)
  apply (rule ccpo.admissibleI)
  subgoal for a n s A
    using ccpo.admissibleD[OF admissible_runs_to_partial, of "(λf. f a n) ` A" s Q]
    by (fastforce intro: chain_imageI simp: le_fun_def image_image)
  done

lemma literal_sort'_sk: "sskeep q ini s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
proof -
  have "∀a n s. sskeep q ini s ⟶ literal_sort' a n ∙ s ?⦃λ_ t. sskeep q ini t⦄"
    apply (rule literal_sort'.induct)
      apply (rule adm2_partial)
     apply simp
    apply (intro allI impI)
    subgoal premises p for f a n s
    proof -
      have IHv: "⋀s a n Q. sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ f a n ∙ s ?⦃Q⦄"
        using p(1) by (blast intro: runs_to_partial_weaken)
      show ?thesis
        using p(2)
        supply IHv[runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
        apply runs_to_vcg
        apply (all sk)
        done
    qed
    done
  then show "sskeep q ini s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄" by blast
qed

lemma literal_sort'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ literal_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_sort'_sk]) auto

lemma arena_reserve_slot'_sk: "sskeep q ini s ⟹ arena_reserve_slot' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding arena_reserve_slot'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma arena_reserve_slot'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ arena_reserve_slot' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF arena_reserve_slot'_sk]) auto

lemma ms_clause_calc_abstraction'_sk: "sskeep q ini s ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_clause_calc_abstraction'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_clause_calc_abstraction'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_calc_abstraction'_sk]) auto

lemma ms_clause_create'_sk: "sskeep q ini s ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_clause_create'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_clause_create'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_create'_sk]) auto

lemma ms_clause_release'_sk: "sskeep q ini s ⟹ ms_clause_release' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_clause_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_clause_release'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_clause_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_release'_sk]) auto

lemma ms_arena_alloc'_sk: "sskeep q ini s ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_arena_alloc'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_arena_alloc'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_alloc'_sk]) auto

lemma solver_fail'_sk: "sskeep q ini s ⟹ solver_fail' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding solver_fail'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma solver_fail'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ solver_fail' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_sk]) auto

lemma clause_watches'_sk: "sskeep q ini s ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding clause_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma clause_watches'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF clause_watches'_sk]) auto

lemma ms_solver_attach_clause'_sk: "sskeep q ini s ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_attach_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_attach_clause'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_attach_clause'_sk]) auto

lemma ms_solver_clean_watch'_sk: "sskeep q ini s ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_clean_watch'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_clean_watch'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_watch'_sk]) auto

lemma ms_solver_clean_all_watches'_sk: "sskeep q ini s ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_clean_all_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_clean_all_watches'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_all_watches'_sk]) auto

lemma ms_solver_value'_sk: "sskeep q ini s ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_value'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_value'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_value'_sk]) auto

lemma ms_solver_unchecked_enqueue'_sk: "sskeep q ini s ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_unchecked_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_unchecked_enqueue'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_unchecked_enqueue'_sk]) auto

lemma ms_solver_propagate'_sk: "sskeep q ini s ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_propagate'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_propagate'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_propagate'_sk]) auto

lemma ms_solver_add_clause'_sk: "sskeep q ini s ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_add_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_add_clause'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_add_clause'_sk]) auto

lemma ms_arena_free'_sk: "sskeep q ini s ⟹ ms_arena_free' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_arena_free'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_arena_free'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_arena_free' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_free'_sk]) auto

lemma watch_index'_sk: "sskeep q ini s ⟹ watch_index' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding watch_index'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma watch_index'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ watch_index' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_index'_sk]) auto

lemma watch_remove'_sk: "sskeep q ini s ⟹ watch_remove' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding watch_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma watch_remove'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ watch_remove' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_remove'_sk]) auto

lemma ms_solver_detach_clause'_sk: "sskeep q ini s ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_detach_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_detach_clause'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_detach_clause'_sk]) auto

lemma ms_solver_locked'_sk: "sskeep q ini s ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_locked'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_locked'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_locked'_sk]) auto

lemma ms_solver_remove_clause'_sk: "sskeep q ini s ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_remove_clause'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_remove_clause'_sk]) auto

lemma ms_solver_satisfied'_sk: "sskeep q ini s ⟹ ms_solver_satisfied' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_satisfied'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_satisfied'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_satisfied' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_satisfied'_sk]) auto

lemma ms_solver_enqueue'_sk: "sskeep q ini s ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_enqueue'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_enqueue'_sk]) auto

lemma ms_solver_new_decision_level'_sk: "sskeep q ini s ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_new_decision_level'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_new_decision_level'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_new_decision_level'_sk]) auto

text ‹The float unit only frames memory.›
lemma float_skv[skv]:
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_gt' x y ∙ s ?⦃Q⦄"
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_lt' x y ∙ s ?⦃Q⦄"
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_le' x y ∙ s ?⦃Q⦄"
  "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_real_ge' x y ∙ s ?⦃Q⦄"
  by (all ‹rule runs_to_partial_of_runs_to,
      simp add: ms_real_gt'_spec ms_real_lt'_spec ms_real_le'_spec ms_real_ge'_spec›)

lemma solver_var_order'_sk: "sskeep q ini s ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding solver_var_order'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma solver_var_order'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_var_order'_sk]) auto

lemma heap_percolate_up'_sk: "sskeep q ini s ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding heap_percolate_up'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma heap_percolate_up'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_up'_sk]) auto

lemma ms_heap_insert'_sk: "sskeep q ini s ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_insert'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_insert'_sk]) auto

lemma ms_solver_cancel_until'_sk: "sskeep q ini s ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_cancel_until'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_cancel_until'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_cancel_until'_sk]) auto

lemma ms_clause_strengthen'_sk: "sskeep q ini s ⟹ ms_clause_strengthen' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_clause_strengthen'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_clause_strengthen'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_clause_strengthen' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_strengthen'_sk]) auto

lemma ms_clause_subsumes'_sk: "sskeep q ini s ⟹ ms_clause_subsumes' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_clause_subsumes'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_clause_subsumes'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_clause_subsumes' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_subsumes'_sk]) auto

lemma ms_arena_reloc'_sk: "sskeep q ini s ⟹ ms_arena_reloc' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_arena_reloc'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_arena_reloc'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_arena_reloc' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_reloc'_sk]) auto

lemma ms_arena_init'_sk: "sskeep q ini s ⟹ ms_arena_init' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_arena_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_arena_init'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_arena_init' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_init'_sk]) auto

lemma ms_arena_release'_sk: "sskeep q ini s ⟹ ms_arena_release' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_arena_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_arena_release'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_arena_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_release'_sk]) auto

lemma ms_arena_move'_sk: "sskeep q ini s ⟹ ms_arena_move' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_arena_move'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_arena_move'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_arena_move' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_move'_sk]) auto

lemma ms_solver_reloc_all'_sk: "sskeep q ini s ⟹ ms_solver_reloc_all' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_reloc_all'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_reloc_all'_skv[skv]: "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_reloc_all' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_reloc_all'_sk]) auto


end
