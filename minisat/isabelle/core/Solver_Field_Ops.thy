theory Solver_Field_Ops
  imports Solver_Rep Heap_Ops2 Vectors_Extra
begin

section ‹The dedicated solver heap survives container operations›

definition sd_eq :: "MsSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sd_eq p s t ≡ dedicated_heap_MsSolver_C t p = dedicated_heap_MsSolver_C s p"

lemma sd_eq_sded: "sd_eq p s t ⟹ sded p s t"
  by (simp add: sd_eq_def sdedI)

lemma sd_eq_refl[simp]: "sd_eq p s s"
  by (simp add: sd_eq_def)

lemma sd_eq_trans: "sd_eq p s t ⟹ sd_eq p t u ⟹ sd_eq p s u"
  by (simp add: sd_eq_def)

lemma lframe_sd_eq: "lframe A s t ⟹ ptr_span p ∩ A = {} ⟹ sd_eq p s t"
  by (simp add: lframe_def heaps_agree_def sd_eq_def)

context vec_inst
begin

lemma realloc_sd:
  assumes rep: "rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ blk s v = {}"
      and post: "realloc_post (vdata s v) n s q t" and q: "q ≠ NULL" and n: "0 < n"
  shows "sd_eq p s t"
proof -
  let ?p = "vdata s v"
  let ?NB = "{ptr_val q ..+ n * size_of TYPE('e)}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (vcap s v) * size_of TYPE('e)"
    by (rule rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = blk s v" by (simp add: osz blk_def)
  have P: "lframe (blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
          "∀x ∈ ?NB. x ∈ blk s v ∨ ¬ fst (heap_typing s x)"
    using post q unfolding realloc_post_def Let_def ob by blast+
  have qin: "ptr_val q ∈ ?NB" using n by (auto simp: intvl_def intro!: exI[of _ 0])
  have pin: "?p ≠ NULL ⟹ ptr_val ?p ∈ blk s v" by (rule rep_data_in_blk[OF rep])
  have ty: "⋀x. x ∈ ptr_span p ⟹ fst (heap_typing s x)" using pv ptr_valid_typed by blast
  have "ptr_span p ∩ (blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span p"
      have "x ∉ blk s v" using x dj by blast
      moreover have "x ∉ ?NB" using x ty P(2) ‹x ∉ blk s v› by blast
      moreover have "x ≠ ptr_val q" using qin ‹x ∉ ?NB› by blast
      moreover have "?p ≠ NULL ⟹ x ≠ ptr_val ?p" using pin ‹x ∉ blk s v› by blast
      ultimately have "x ∉ blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}" by auto }
    then show ?thesis by blast
  qed
  then show ?thesis by (rule lframe_sd_eq[OF P(1)])
qed

text ‹A reallocation of the vector's block leaves every typed region outside
  the old block alone.›
lemma realloc_out:
  assumes rep: "rep s v xs" and ty: "⋀x. x ∈ Y ⟹ fst (heap_typing s x)" and dj: "Y ∩ blk s v = {}"
      and post: "realloc_post (vdata s v) n s q t" and q: "q ≠ NULL" and n: "0 < n"
  shows "∃R. lframe R s t ∧ Y ∩ R = {}"
proof -
  let ?p = "vdata s v"
  let ?NB = "{ptr_val q ..+ n * size_of TYPE('e)}"
  let ?R = "blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (vcap s v) * size_of TYPE('e)"
    by (rule rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = blk s v" by (simp add: osz blk_def)
  have P: "lframe ?R s t" "∀x ∈ ?NB. x ∈ blk s v ∨ ¬ fst (heap_typing s x)"
    using post q unfolding realloc_post_def Let_def ob by blast+
  have qin: "ptr_val q ∈ ?NB" using n by (auto simp: intvl_def intro!: exI[of _ 0])
  have pin: "?p ≠ NULL ⟹ ptr_val ?p ∈ blk s v" by (rule rep_data_in_blk[OF rep])
  have "Y ∩ ?R = {}"
  proof -
    { fix x assume x: "x ∈ Y"
      have "x ∉ blk s v" using x dj by blast
      moreover have "x ∉ ?NB" using x ty P(2) ‹x ∉ blk s v› by blast
      moreover have "x ≠ ptr_val q" using qin ‹x ∉ ?NB› by blast
      moreover have "?p ≠ NULL ⟹ x ≠ ptr_val ?p" using pin ‹x ∉ blk s v› by blast
      ultimately have "x ∉ ?R" by auto }
    then show ?thesis by blast
  qed
  then show ?thesis using P(1) by blast
qed

lemma free_sd:
  assumes rep: "rep s v xs" and dj: "ptr_span p ∩ blk s v = {}" and fp: "free_post (vdata s v) s t"
  shows "sd_eq p s t"
  using free_step[OF rep fp] dj by (metis lframe_sd_eq)

lemma free_post_sd:
  assumes fp: "free_post q s t" and dj: "ptr_span p ∩ {ptr_val q ..+ old_size (ghost'state_'' s) q} = {}"
      and qn: "q ≠ NULL ⟹ ptr_val q ∉ ptr_span p"
  shows "sd_eq p s t"
proof (rule lframe_sd_eq)
  show "lframe ({ptr_val q ..+ old_size (ghost'state_'' s) q} ∪ (if q = NULL then {} else {ptr_val q})) s t"
    using fp by (simp add: free_post_def Let_def)
  show "ptr_span p ∩ ({ptr_val q ..+ old_size (ghost'state_'' s) q} ∪ (if q = NULL then {} else {ptr_val q})) = {}"
    using dj qn by auto
qed

text ‹The hypotheses of ‹free_post_sd› for the block of a represented vector.›
lemma blk_free_hyps:
  assumes rep: "rep s v xs" and dj: "ptr_span p ∩ blk s v = {}"
  shows "ptr_span p ∩ {ptr_val (vdata s v) ..+ old_size (ghost'state_'' s) (vdata s v)} = {}"
        "vdata s v ≠ NULL ⟹ ptr_val (vdata s v) ∉ ptr_span p"
  using dj rep_data_in_blk[OF rep] by (auto simp: rep_old_size[OF rep] blk_def)

end

lemma ms_vec_reserve'_sd:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  supply realloc_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def; fail)?›)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p
    by (rule int.realloc_sd[OF rep pv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "sd_eq p s t"
      apply (rule int.realloc_sd[OF rep pv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: sd_eq_def)
  qed
  done

lemma ms_vec_reserve'_sd_vcg:
  "int.rep s v xs ⟹ IS_VALID(MsSolver_C) s p ⟹ ptr_span p ∩ int.blk s v = {} ⟹
   (⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_sd]) auto

lemma ms_vec_push'_sd:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_push' v x ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_push'_def
  supply ms_vec_reserve'_sd_vcg[OF rep pv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def)?›)
  done

lemma ms_vec_grow_to'_sd:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_grow_to' v n pad ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_grow_to'_def
  supply ms_vec_reserve'_sd_vcg[OF rep pv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def; fail)?›)
  apply (rule runs_to_partial_whileLoop[where I="λ_ u. sd_eq p s u"])
     apply (simp_all add: sd_eq_def)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: sd_eq_def)?›)
  done

lemma ms_vec_clear'_sd:
  assumes rep: "int.rep s v xs" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_clear' v d ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_clear'_def fold_ints_L
  supply free_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def; fail)?›)
  subgoal by (rule int.rep_free_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p for t
    using int.free_post_sd[OF p(3)] int.blk_free_hyps[OF rep dj] by (simp add: sd_eq_def)
  done

lemma ms_vec_pop'_sd: "ms_vec_pop' v out ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_pop'_def by runs_to_vcg (simp_all add: sd_eq_def)

lemma ms_vec_shrink'_sd: "ms_vec_shrink' v n ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_shrink'_def by runs_to_vcg (simp_all add: sd_eq_def)

subsection ‹‹MsCRefVec››

lemma realloc_crefs_L_partial:
  "realloc_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   Q (Result NULL) s ⟹ (⋀q' t. q' ≠ NULL ⟹ cref.realloc_post q (unat n) s q' t ⟹ Q (Result q') t) ⟹
   realloc_crefs_L q n ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule realloc_crefs_L_vcg)

lemma free_crefs_L_partial:
  "free_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   (⋀t. cref.free_post q s t ⟹ Q (Result ()) t) ⟹ free_crefs_L q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule free_crefs_L_vcg)

lemma ms_cref_vec_reserve'_sd:
  assumes rep: "cref.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ cref.blk s v = {}"
  shows "ms_cref_vec_reserve' v mc ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_cref_vec_reserve'_def fold_crefs_L if_less_max limit_cref
  supply realloc_crefs_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def ; fail)?›)
  subgoal by (rule cref.rep_realloc_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p
    by (rule cref.realloc_sd[OF rep pv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "sd_eq p s t"
      apply (rule cref.realloc_sd[OF rep pv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: sd_eq_def )
  qed
  done

lemma ms_cref_vec_reserve'_sd_vcg:
  "cref.rep s v xs ⟹ IS_VALID(MsSolver_C) s p ⟹ ptr_span p ∩ cref.blk s v = {} ⟹
   (⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_cref_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_sd]) auto

lemma ms_cref_vec_clear'_sd:
  assumes rep: "cref.rep s v xs" and dj: "ptr_span p ∩ cref.blk s v = {}"
  shows "ms_cref_vec_clear' v d ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_cref_vec_clear'_def fold_crefs_L
  supply free_crefs_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def ; fail)?›)
  subgoal by (rule cref.rep_free_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p for t
    using cref.free_post_sd[OF p(3)] cref.blk_free_hyps[OF rep dj] by (simp add: sd_eq_def )
  done

lemma ms_cref_vec_push'_sd:
  assumes rep: "cref.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ cref.blk s v = {}"
  shows "ms_cref_vec_push' v x ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_cref_vec_push'_def
  supply ms_cref_vec_reserve'_sd_vcg[OF rep pv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def )?›)
  done

subsection ‹‹MsRealVec››

lemma realloc_reals_L_partial:
  "realloc_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   Q (Result NULL) s ⟹ (⋀q' t. q' ≠ NULL ⟹ real.realloc_post q (unat n) s q' t ⟹ Q (Result q') t) ⟹
   realloc_reals_L q n ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule realloc_reals_L_vcg)

lemma free_reals_L_partial:
  "free_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   (⋀t. real.free_post q s t ⟹ Q (Result ()) t) ⟹ free_reals_L q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule free_reals_L_vcg)

lemma ms_real_vec_reserve'_sd:
  assumes rep: "real.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ real.blk s v = {}"
  shows "ms_real_vec_reserve' v mc ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_real_vec_reserve'_def fold_reals_L if_less_max limit_real
  supply realloc_reals_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def ; fail)?›)
  subgoal by (rule real.rep_realloc_pre[OF rep])
  subgoal by (rule real.rep_old_cells[OF rep])
  subgoal premises p
    by (rule real.realloc_sd[OF rep pv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "sd_eq p s t"
      apply (rule real.realloc_sd[OF rep pv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: sd_eq_def )
  qed
  done

lemma ms_real_vec_reserve'_sd_vcg:
  "real.rep s v xs ⟹ IS_VALID(MsSolver_C) s p ⟹ ptr_span p ∩ real.blk s v = {} ⟹
   (⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_real_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_reserve'_sd]) auto

lemma ms_real_vec_clear'_sd:
  assumes rep: "real.rep s v xs" and dj: "ptr_span p ∩ real.blk s v = {}"
  shows "ms_real_vec_clear' v d ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_real_vec_clear'_def fold_reals_L
  supply free_reals_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def ; fail)?›)
  subgoal by (rule real.rep_free_pre[OF rep])
  subgoal by (rule real.rep_old_cells[OF rep])
  subgoal premises p for t
    using real.free_post_sd[OF p(3)] real.blk_free_hyps[OF rep dj] by (simp add: sd_eq_def )
  done

subsection ‹‹MsWatcherVec››

lemma realloc_watchers_L_partial:
  "realloc_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   Q (Result NULL) s ⟹ (⋀q' t. q' ≠ NULL ⟹ watcher.realloc_post q (unat n) s q' t ⟹ Q (Result q') t) ⟹
   realloc_watchers_L q n ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule realloc_watchers_L_vcg)

lemma free_watchers_L_partial:
  "free_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   (⋀t. watcher.free_post q s t ⟹ Q (Result ()) t) ⟹ free_watchers_L q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule free_watchers_L_vcg)

lemma ms_watcher_vec_reserve'_sd:
  assumes rep: "watcher.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_reserve' v mc ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_watchers_L if_less_max limit_watcher
  supply realloc_watchers_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def heap_MsWatcher_C_map_def; fail)?›)
  subgoal by (rule watcher.rep_realloc_pre[OF rep])
  subgoal by (rule watcher.rep_old_cells[OF rep])
  subgoal premises p
    by (rule watcher.realloc_sd[OF rep pv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "sd_eq p s t"
      apply (rule watcher.realloc_sd[OF rep pv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: sd_eq_def heap_MsWatcher_C_map_def)
  qed
  done

lemma ms_watcher_vec_reserve'_sd_vcg:
  "watcher.rep s v xs ⟹ IS_VALID(MsSolver_C) s p ⟹ ptr_span p ∩ watcher.blk s v = {} ⟹
   (⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_sd]) auto

lemma ms_watcher_vec_clear'_sd:
  assumes rep: "watcher.rep s v xs" and dj: "ptr_span p ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_clear' v d ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watcher_vec_clear'_def fold_watchers_L
  supply free_watchers_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def heap_MsWatcher_C_map_def; fail)?›)
  subgoal by (rule watcher.rep_free_pre[OF rep])
  subgoal by (rule watcher.rep_old_cells[OF rep])
  subgoal premises p for t
    using watcher.free_post_sd[OF p(3)] watcher.blk_free_hyps[OF rep dj] by (simp add: sd_eq_def heap_MsWatcher_C_map_def)
  done

lemma ms_watcher_vec_push'_sd:
  assumes rep: "watcher.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_push' v x ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watcher_vec_push'_def
  supply ms_watcher_vec_reserve'_sd_vcg[OF rep pv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def heap_MsWatcher_C_map_def)?›)
  done

lemma ms_watcher_vec_init'_sd: "ms_watcher_vec_init' v ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watcher_vec_init'_def by runs_to_vcg (simp_all add: sd_eq_def heap_MsWatcher_C_map_def)

subsection ‹‹MsWatchListVec››

lemma realloc_watch_lists_L_partial:
  "realloc_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   Q (Result NULL) s ⟹ (⋀q' t. q' ≠ NULL ⟹ wlist.realloc_post q (unat n) s q' t ⟹ Q (Result q') t) ⟹
   realloc_watch_lists_L q n ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule realloc_watch_lists_L_vcg)

lemma free_watch_lists_L_partial:
  "free_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   (⋀t. wlist.free_post q s t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule free_watch_lists_L_vcg)

lemma ms_watch_list_vec_reserve'_sd:
  assumes rep: "wlist.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ wlist.blk s v = {}"
  shows "ms_watch_list_vec_reserve' v mc ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watch_list_vec_reserve'_def fold_watch_lists_L if_less_max limit_wlist
  supply realloc_watch_lists_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def heap_MsWatchListVec_C_map_def; fail)?›)
  subgoal by (rule wlist.rep_realloc_pre[OF rep])
  subgoal using wlist.rep_old_cells[OF rep] by (simp add: heap_MsWatchListVec_C.read_write_same)
  subgoal premises p
    by (rule wlist.realloc_sd[OF rep pv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "sd_eq p s t"
      apply (rule wlist.realloc_sd[OF rep pv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: sd_eq_def heap_MsWatchListVec_C_map_def)
  qed
  done

lemma ms_watch_list_vec_reserve'_sd_vcg:
  "wlist.rep s v xs ⟹ IS_VALID(MsSolver_C) s p ⟹ ptr_span p ∩ wlist.blk s v = {} ⟹
   (⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_watch_list_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_reserve'_sd]) auto

lemma ms_watch_list_vec_clear'_sd:
  assumes rep: "wlist.rep s v xs" and dj: "ptr_span p ∩ wlist.blk s v = {}"
  shows "ms_watch_list_vec_clear' v d ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watch_list_vec_clear'_def fold_watch_lists_L
  supply free_watch_lists_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def heap_MsWatchListVec_C_map_def; fail)?›)
  subgoal using wlist.rep_free_pre[OF rep] by (simp add: heap_MsWatchListVec_C.read_write_same)
  subgoal using wlist.rep_old_cells[OF rep] by (simp add: heap_MsWatchListVec_C.read_write_same)
  subgoal premises p for t
    using wlist.free_post_sd[OF p(3)] wlist.blk_free_hyps[OF rep dj]
    by (simp add: sd_eq_def heap_MsWatchListVec_C.read_write_same) (simp add: heap_MsWatchListVec_C_map_def)
  done

lemma ms_watch_list_vec_init'_sd: "ms_watch_list_vec_init' v ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_watch_list_vec_init'_def by runs_to_vcg (simp_all add: sd_eq_def heap_MsWatchListVec_C_map_def)


section ‹Solver-level frames and field facts›

text ‹The effect of a solver operation on the rest of the state: outside the
  old solver footprint, newly acquired bytes ‹B› (fresh in ‹s›) and an external
  region ‹X› (out cells of the caller) nothing changes, and the new solver
  footprint lies in the old one plus ‹B›.›
definition sstep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "sstep s p X t ≡ ∃B. sfresh s (sfp s p) B ∧ lframe (sfp s p ∪ B ∪ X) s t ∧ sfp t p ⊆ sfp s p ∪ B"

lemma sstep_refl[simp]: "sstep s p X s"
  unfolding sstep_def by (rule exI[of _ "{}"]) (simp add: sfresh_def)

lemma sstep_mono: "sstep s p X t ⟹ X ⊆ Y ⟹ sstep s p Y t"
  unfolding sstep_def by (blast intro: lframe_mono)

lemma sstepI:
  assumes "lframe A s t" "A ⊆ sfp s p ∪ B ∪ X" "sfresh s (sfp s p) B" "sfp t p ⊆ sfp s p ∪ B"
  shows "sstep s p X t"
  unfolding sstep_def using assms by (blast intro: lframe_mono)

text ‹Outside the solver footprint and ‹X› nothing changes.›
lemma sstep_lframe: "sstep s p X t ⟹ ∃B. lframe (sfp s p ∪ B ∪ X) s t ∧ sfresh s (sfp s p) B"
  by (auto simp: sstep_def)

lemma solver_rep_cblk_span: "solver_rep s p cs ⟹ ptr_span p ∩ cblk s p c = {}"
  using OWN_cblk_span[OF solver_rep_OWN] by blast

lemma int_blk_cblk: "int.rep s (ivp p f) xs ⟹ int.blk s (ivp p f) ⊆ cblk s p (CI f)"
  using int.rep_disj[of s "ivp p f" xs] by (auto simp: cblk_def int.fp_def)

lemma cref_blk_cblk: "cref.rep s (cvp p f) xs ⟹ cref.blk s (cvp p f) ⊆ cblk s p (CC f)"
  using cref.rep_disj[of s "cvp p f" xs] by (auto simp: cblk_def cref.fp_def)

lemma real_blk_cblk: "real.rep s (sact p) xs ⟹ real.blk s (sact p) ⊆ cblk s p CAct"
  using real.rep_disj[of s "sact p" xs] by (auto simp: cblk_def real.fp_def)

lemma solver_rep_ivec_dj: "solver_rep s p cs ⟹ ptr_span p ∩ int.blk s (ivp p f) = {}"
  using solver_rep_cblk_span[of s p cs "CI f"] int_blk_cblk[OF solver_rep_ivec_rep[THEN conjunct1]] by blast

lemma solver_rep_cvec_dj: "solver_rep s p cs ⟹ ptr_span p ∩ cref.blk s (cvp p f) = {}"
  using solver_rep_cblk_span[of s p cs "CC f"] cref_blk_cblk[OF solver_rep_cvec] by blast

lemma solver_rep_act_dj: "solver_rep s p cs ⟹ ptr_span p ∩ real.blk s (sact p) = {}"
  using solver_rep_cblk_span[of s p cs CAct] real_blk_cblk[OF solver_rep_act] by blast

subsection ‹Validity of the field pointers›

lemma solver_ivp_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsIntVec_C) s (ivp p f)"
  by (cases f; simp; rule core.ptr_valid_addressable_field_field_lvalue; simp add: addressable_field_exec)

lemma solver_cvp_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsCRefVec_C) s (cvp p f)"
  by (cases f; simp; rule core.ptr_valid_addressable_field_field_lvalue; simp add: addressable_field_exec)

lemma solver_sact_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsRealVec_C) s (sact p)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma solver_swl_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsWatchListVec_C) s (swl p)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma solver_sar_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsArena_C) s (sar p)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma solver_shp_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsHeap_C) s (shp p)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma solver_spe_valid: "IS_VALID(MsSolver_C) s p ⟹ IS_VALID(MsReal_C) s (spe p)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemmas solver_rep_field_valid =
  solver_ivp_valid[OF solver_rep_valid] solver_cvp_valid[OF solver_rep_valid]
  solver_sact_valid[OF solver_rep_valid] solver_swl_valid[OF solver_rep_valid]
  solver_sar_valid[OF solver_rep_valid] solver_shp_valid[OF solver_rep_valid]
  solver_spe_valid[OF solver_rep_valid]


section ‹Integer-vector fields›

subsection ‹Fused specifications›

lemma ms_vec_reserve'_spec_sd:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ⦃λr t. sd_eq p s t ∧
    ((r = Result 1 ∧ int.rep t v xs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v)) ∧
       lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v) ∧
       (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_reserve'_sd[OF rep pv dj] ms_vec_reserve'_spec[OF rep]])

lemma ms_vec_push'_spec_sd:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_push' v x ∙ s ⦃λr t. sd_eq p s t ∧
     ((r = Result 1 ∧ int.rep t v (xs @ [UCAST(32 signed → 32) (word_of_int x)]) ∧
        lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v)) ∨
      (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_push'_sd[OF rep pv dj] ms_vec_push'_spec[OF rep]])

lemma ms_vec_grow_to'_spec_sd:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_grow_to' v n pad ∙ s ⦃λr t. sd_eq p s t ∧
     (if unat n ≤ length xs then r = Result 1 ∧ t = s
      else (r = Result 1 ∧ int.rep t v (xs @ replicate (unat n - length xs) (UCAST(32 signed → 32) (word_of_int pad))) ∧
              lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v)) ∨
           (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_grow_to'_sd[OF rep pv dj] ms_vec_grow_to'_spec[OF rep]])

lemma ms_vec_clear'_spec_sd:
  assumes rep: "int.rep s v xs" and dj: "ptr_span p ∩ int.blk s v = {}"
  shows "ms_vec_clear' v d ∙ s ⦃λr t. sd_eq p s t ∧
     (if d = 0 then int.rep t v [] ∧ int.blk t v = int.blk s v ∧ lframe (ptr_span v) s t
      else int.rep t v [] ∧ int.blk t v = {} ∧ lframe (int.fp s v) s t ∧
           (∀x ∈ int.blk s v. ¬ fst (heap_typing t x)) ∧
           (MsIntVec_C.data_C (heap_MsIntVec_C s v) ≠ NULL ⟶
              ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v))) = None))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_clear'_sd[OF rep dj] ms_vec_clear'_spec[OF rep]])

lemma ms_vec_shrink'_spec_sd:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_shrink' v n ∙ s ⦃λr t. sd_eq p s t ∧
     (if unat n ≤ length xs
      then r = Result 1 ∧ int.rep t v (take (length xs - unat n) xs) ∧
           int.blk t v = int.blk s v ∧ lframe (ptr_span v) s t
      else r = Result 0 ∧ t = s)⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_shrink'_sd ms_vec_shrink'_spec[OF rep]])

lemma ms_vec_pop'_spec_sd:
  assumes rep: "int.rep s v xs"
  assumes out: "xs ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
             ptr_span out ∩ int.fp s v = {}"
  shows "ms_vec_pop' v out ∙ s
   ⦃λr t. sd_eq p s t ∧ (if xs ≠ []
          then r = Result 1 ∧ heap_w32 t (PTR_COERCE(32 signed word → 32 word) out) = last xs ∧
               int.rep t v (butlast xs) ∧ lframe (ptr_span out ∪ ptr_span v) s t
          else r = Result 0 ∧ t = s)⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_pop'_sd ms_vec_pop'_spec[OF rep out]])

subsection ‹Solver-level step lemma›

lemma ucast_s32_wi: "UCAST(32 signed → 32) (word_of_int x) = (word_of_int x :: 32 word)"
  by (rule word_eqI) (simp add: bit_simps)

lemma irange_append1: "irange xs ⟹ - (2^31) ≤ x ⟹ x < 2^31 ⟹ irange (xs @ [x])"
  by (simp add: irange_def)

lemma irange_take: "irange xs ⟹ irange (take n xs)"
  by (auto simp: irange_def dest: in_set_takeD)

lemma irange_upd: "irange xs ⟹ - (2^31) ≤ x ⟹ x < 2^31 ⟹ irange (xs[i := x])"
  by (auto simp: irange_def dest: subsetD[OF set_update_subset_insert])

lemma iupd_iget[simp]: "iupd f (λ_. iget f cs) cs = cs"
  by (cases f) simp_all

lemma cupd_cget[simp]: "cupd f (λ_. cget f cs) cs = cs"
  by (cases f) simp_all

lemma iupd_comp: "iupd f (λ_. g (iget f cs)) cs = iupd f g cs"
  by (cases f) simp_all

lemma cupd_comp: "cupd f (λ_. g (cget f cs)) cs = cupd f g cs"
  by (cases f) simp_all

text ‹An operation on the integer vector of field ‹f›, given the frame of the
  vector specifications.›
lemma solver_rep_ivec_step:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ int.fp s (ivp p f) ∪ B ∪ X"
  assumes fresh: "fresh_in s (int.fp s (ivp p f)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "int.rep t (ivp p f) (map word_of_int xs)" "irange xs"
  assumes nb: "int.blk t (ivp p f) ⊆ int.blk s (ivp p f) ∪ B"
  assumes ded: "sd_eq p s t"
  assumes na: "f = IAssigns ⟹ length xs = nv cs"
  assumes nt: "f = ITrail ⟹ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs"
  shows "solver_rep t p (iupd f (λ_. xs) cs) ∧ sstep s p X t"
proof -
  have sf: "sfresh s (int.fp s (ivp p f)) B" by (rule fresh_in_sfresh[OF fresh])
  have fps: "int.fp s (ivp p f) ⊆ sfp s p" using cfp_sfp[of s p "CI f"] by simp
  note r = solver_rep_upd_ivec[OF rep fr A sf X _ nb sd_eq_sded[OF ded] na nt]
  have "solver_rep t p (iupd f (λ_. xs) cs) ∧ sfp t p ⊆ sfp s p ∪ B"
    by (rule r) (use new in ‹simp add: irep_def›)
  moreover have "sstep s p X t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use A fps calculation in auto)
  ultimately show ?thesis by blast
qed

lemma solver_rep_trail_step:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ int.fp s (ivp p ITrail) ∪ B ∪ X"
  assumes fresh: "fresh_in s (int.fp s (ivp p ITrail)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "int.rep t (ivp p ITrail) (map word_of_int xs)" "irange xs"
  assumes nb: "int.blk t (ivp p ITrail) ⊆ int.blk s (ivp p ITrail) ∪ B"
  assumes ded: "sd_eq p s t"
  shows "solver_rep t p (cs⦇trail := xs, tcap := unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)))⦈) ∧
         sstep s p X t"
proof -
  have sf: "sfresh s (int.fp s (ivp p ITrail)) B" by (rule fresh_in_sfresh[OF fresh])
  have fps: "int.fp s (ivp p ITrail) ⊆ sfp s p" using cfp_sfp[of s p "CI ITrail"] by simp
  note r = solver_rep_upd_trail[OF rep fr A sf X _ nb sd_eq_sded[OF ded], of xs]
  have "solver_rep t p (cs⦇trail := xs, tcap := unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)))⦈) ∧
        sfp t p ⊆ sfp s p ∪ B"
    by (rule r) (use new in ‹simp add: irep_def›)
  moreover have "sstep s p X t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use A fps calculation in auto)
  ultimately show ?thesis by blast
qed

subsection ‹Solver-level specifications›

lemma ms_vec_reserve'_solver:
  assumes rep: "solver_rep s p cs" and f: "f ≠ ITrail"
  shows "ms_vec_reserve' (ivp p f) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p f))) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_reserve'_spec_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep]
                                    solver_rep_ivec_dj[OF rep]]])
    subgoal for r t
      using solver_rep_ivec_step[OF rep, where A="int.fp s (ivp p f) ∪ int.blk t (ivp p f)" and t=t and
              B="int.blk t (ivp p f)" and X="{}" and xs="iget f cs" and f=f] ir
      by (auto simp: f solver_rep_nv[OF rep])
    done
qed

lemma ms_vec_reserve'_solver_trail:
  assumes rep: "solver_rep s p cs"
  shows "ms_vec_reserve' (ivp p ITrail) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (cs⦇tcap := unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)))⦈) ∧
      unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of ITrail]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_reserve'_spec_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep]
                                    solver_rep_ivec_dj[OF rep]]])
    subgoal for r t
      using solver_rep_trail_step[OF rep, where A="int.fp s (ivp p ITrail) ∪ int.blk t (ivp p ITrail)" and t=t and
              B="int.blk t (ivp p ITrail)" and X="{}" and xs="trail cs"] ir
      by auto
    done
qed

lemma ms_vec_push'_solver:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns" "f ≠ ITrail"
      and x: "- (2^31) ≤ x" "x < 2^31"
  shows "ms_vec_push' (ivp p f) x ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (iupd f (λxs. xs @ [x]) cs) ∧ sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have ra: "irange (iget f cs @ [x])" by (rule irange_append1[OF ir[THEN conjunct2] x])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_push'_spec_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep]
                                    solver_rep_ivec_dj[OF rep]]])
    subgoal for r t
      using solver_rep_ivec_step[OF rep, where A="int.fp s (ivp p f) ∪ int.blk t (ivp p f)" and t=t and
              B="int.blk t (ivp p f)" and X="{}" and xs="iget f cs @ [x]" and f=f] ra
            iupd_comp[of f "λxs. xs @ [x]" cs]
      by (auto simp: f ucast_s32_wi)
    done
qed

lemma ms_vec_shrink'_solver:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns" "f ≠ ITrail"
  shows "ms_vec_shrink' (ivp p f) n ∙ s ⦃λr t.
     if unat n ≤ length (iget f cs)
     then r = Result 1 ∧ solver_rep t p (iupd f (λxs. take (length xs - unat n) xs) cs) ∧ sstep s p {} t
     else r = Result 0 ∧ t = s⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have ra: "irange (take (length (iget f cs) - unat n) (iget f cs))" by (rule irange_take[OF ir[THEN conjunct2]])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_shrink'_spec_sd[OF ir[THEN conjunct1], of _ p]])
    subgoal for r t
      using solver_rep_ivec_step[OF rep, where A="ptr_span (ivp p f)" and t=t and
              B="{}" and X="{}" and xs="take (length (iget f cs) - unat n) (iget f cs)" and f=f] ra
      iupd_comp[of f "λxs. take (length xs - unat n) xs" cs]
      by (auto simp: f take_map int.fp_def fresh_in_def split: if_splits)
    done
qed

lemma ms_vec_clear'_solver:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns" "f ≠ ITrail"
  shows "ms_vec_clear' (ivp p f) 0 ∙ s ⦃λr t. solver_rep t p (iupd f (λ_. []) cs) ∧ sstep s p {} t⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_clear'_spec_sd[OF ir[THEN conjunct1] solver_rep_ivec_dj[OF rep]]])
    subgoal for r t
      using solver_rep_ivec_step[OF rep, where A="ptr_span (ivp p f)" and t=t and
              B="{}" and X="{}" and xs="[]" and f=f]
      by (auto simp: f int.fp_def fresh_in_def irange_def)
    done
qed


section ‹Clause-reference and activity vectors›

lemma ms_cref_vec_reserve'_spec_sd:
  assumes rep: "cref.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ cref.blk s v = {}"
  shows "ms_cref_vec_reserve' v mc ∙ s ⦃λr t. sd_eq p s t ∧
    ((r = Result 1 ∧ cref.rep t v xs ∧ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t v)) ∧
       lframe (cref.fp s v ∪ cref.blk t v) s t ∧ fresh_in s (cref.fp s v) (cref.blk t v) ∧
       (unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_cref_vec_reserve'_sd[OF rep pv dj] ms_cref_vec_reserve'_spec[OF rep]])

lemma ms_cref_vec_push'_spec_sd:
  assumes rep: "cref.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ cref.blk s v = {}"
  shows "ms_cref_vec_push' v x ∙ s ⦃λr t. sd_eq p s t ∧
     ((r = Result 1 ∧ cref.rep t v (xs @ [x]) ∧
        lframe (cref.fp s v ∪ cref.blk t v) s t ∧ fresh_in s (cref.fp s v) (cref.blk t v)) ∨
      (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_cref_vec_push'_sd[OF rep pv dj] ms_cref_vec_push'_spec[OF rep]])

lemma ms_real_vec_reserve'_spec_sd:
  assumes rep: "real.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ real.blk s v = {}"
  shows "ms_real_vec_reserve' v mc ∙ s ⦃λr t. sd_eq p s t ∧
    ((r = Result 1 ∧ real.rep t v xs ∧ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t v)) ∧
       lframe (real.fp s v ∪ real.blk t v) s t ∧ fresh_in s (real.fp s v) (real.blk t v) ∧
       (unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_real_vec_reserve'_sd[OF rep pv dj] ms_real_vec_reserve'_spec[OF rep]])

lemma solver_rep_cvec_step:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ cref.fp s (cvp p f) ∪ B ∪ X"
  assumes fresh: "fresh_in s (cref.fp s (cvp p f)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "cref.rep t (cvp p f) xs"
  assumes nb: "cref.blk t (cvp p f) ⊆ cref.blk s (cvp p f) ∪ B"
  assumes ded: "sd_eq p s t"
  shows "solver_rep t p (cupd f (λ_. xs) cs) ∧ sstep s p X t"
proof -
  have sf: "sfresh s (cref.fp s (cvp p f)) B" by (rule fresh_in_sfresh[OF fresh])
  have fps: "cref.fp s (cvp p f) ⊆ sfp s p" using cfp_sfp[of s p "CC f"] by simp
  have "solver_rep t p (cupd f (λ_. xs) cs) ∧ sfp t p ⊆ sfp s p ∪ B"
    by (rule solver_rep_upd_cvec[OF rep fr A sf X new nb sd_eq_sded[OF ded]])
  moreover have "sstep s p X t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use A fps calculation in auto)
  ultimately show ?thesis by blast
qed

lemma solver_rep_act_step:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ real.fp s (sact p) ∪ B ∪ X"
  assumes fresh: "fresh_in s (real.fp s (sact p)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "real.rep t (sact p) (map MsReal_C ys)"
  assumes nb: "real.blk t (sact p) ⊆ real.blk s (sact p) ∪ B"
  assumes ded: "sd_eq p s t"
  shows "solver_rep t p (cs⦇act := ys⦈) ∧ sstep s p X t"
proof -
  have sf: "sfresh s (real.fp s (sact p)) B" by (rule fresh_in_sfresh[OF fresh])
  have fps: "real.fp s (sact p) ⊆ sfp s p" using cfp_sfp[of s p CAct] by simp
  have "solver_rep t p (cs⦇act := ys⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
    by (rule solver_rep_upd_act[OF rep fr A sf X new nb sd_eq_sded[OF ded]])
  moreover have "sstep s p X t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use A fps calculation in auto)
  ultimately show ?thesis by blast
qed

lemma ms_cref_vec_reserve'_solver:
  assumes rep: "solver_rep s p cs"
  shows "ms_cref_vec_reserve' (cvp p f) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (cvp p f))) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
  apply (rule runs_to_weaken[OF ms_cref_vec_reserve'_spec_sd[OF solver_rep_cvec[OF rep] solver_rep_valid[OF rep]
                                  solver_rep_cvec_dj[OF rep]]])
  subgoal for r t
    using solver_rep_cvec_step[OF rep, where A="cref.fp s (cvp p f) ∪ cref.blk t (cvp p f)" and t=t and
            B="cref.blk t (cvp p f)" and X="{}" and xs="cget f cs" and f=f]
    by auto
  done

lemma ms_cref_vec_push'_solver:
  assumes rep: "solver_rep s p cs"
  shows "ms_cref_vec_push' (cvp p f) x ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (cupd f (λxs. xs @ [x]) cs) ∧ sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
  apply (rule runs_to_weaken[OF ms_cref_vec_push'_spec_sd[OF solver_rep_cvec[OF rep] solver_rep_valid[OF rep]
                                  solver_rep_cvec_dj[OF rep]]])
  subgoal for r t
    using solver_rep_cvec_step[OF rep, where A="cref.fp s (cvp p f) ∪ cref.blk t (cvp p f)" and t=t and
            B="cref.blk t (cvp p f)" and X="{}" and xs="cget f cs @ [x]" and f=f]
          cupd_comp[of f "λxs. xs @ [x]" cs]
    by auto
  done

lemma ms_real_vec_reserve'_solver:
  assumes rep: "solver_rep s p cs"
  shows "ms_real_vec_reserve' (sact p) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t (sact p))) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
  apply (rule runs_to_weaken[OF ms_real_vec_reserve'_spec_sd[OF solver_rep_act[OF rep] solver_rep_valid[OF rep]
                                  solver_rep_act_dj[OF rep]]])
  subgoal for r t
    using solver_rep_act_step[OF rep, where A="real.fp s (sact p) ∪ real.blk t (sact p)" and t=t and
            B="real.blk t (sact p)" and X="{}" and ys="act cs"]
    by auto
  done



section ‹Writes of a vector struct through ‹heap_MsSolver_C_map››

text ‹‹solver->f.size = k› is rendered as
  ‹heap_MsSolver_C_map p (λ_. f_C_update (size_C_update g) (heap_MsSolver_C s p)) s›.
  It is exactly an update of the ‹MsIntVec› heap at the field pointer.›

fun isfld :: "ivf ⇒ (MsIntVec_C ⇒ MsIntVec_C) ⇒ MsSolver_C ⇒ MsSolver_C" where
  "isfld IAssigns = assigns_C_update"
| "isfld IPolarity = polarity_C_update"
| "isfld IDecision = decision_C_update"
| "isfld ISeen = seen_C_update"
| "isfld ILevels = levels_C_update"
| "isfld ITrail = trail_C_update"
| "isfld ITrailLim = trail_lim_C_update"
| "isfld IDirties = dirties_C_update"
| "isfld IStack = analyze_stack_C_update"
| "isfld IToclear = analyze_toclear_C_update"
| "isfld IAssumptions = assumptions_C_update"
| "isfld IConflict = conflict_C_update"
| "isfld IModel = model_C_update"
| "isfld IAddTmp = add_tmp_C_update"

lemma solver_read_ivec_upd:
  "heap_MsSolver_C (heap_MsIntVec_C_update (λh. h(ivp p f := y)) s) p = isfld f (λ_. y) (heap_MsSolver_C s p)"
  by (cases f) (simp_all add: heap_MsSolver_C_def heap_MsHeap_C_def heap_MsArena_C_def field_lvalue_def)

lemma solver_map_absorb_ivec:
  "heap_MsSolver_C_map p (λ_. X) (heap_MsIntVec_C_update (λh. h(ivp p f := a)) s) = heap_MsSolver_C_map p (λ_. X) s"
  by (cases f) (simp_all add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def heap_MsArena_C_map_def
                              heap_MsWatchListVec_C_map_def)

fun ifld :: "ivf ⇒ MsSolver_C ⇒ MsIntVec_C" where
  "ifld IAssigns = assigns_C"
| "ifld IPolarity = polarity_C"
| "ifld IDecision = decision_C"
| "ifld ISeen = seen_C"
| "ifld ILevels = levels_C"
| "ifld ITrail = trail_C"
| "ifld ITrailLim = trail_lim_C"
| "ifld IDirties = dirties_C"
| "ifld IStack = analyze_stack_C"
| "ifld IToclear = analyze_toclear_C"
| "ifld IAssumptions = assumptions_C"
| "ifld IConflict = conflict_C"
| "ifld IModel = model_C"
| "ifld IAddTmp = add_tmp_C"

lemma isfld_sel: "isfld f (λ_. gv (ifld f x)) x = isfld f gv x"
  by (cases f; cases x) simp_all

lemma ifld_heap: "ifld f (heap_MsSolver_C s p) = heap_MsIntVec_C s (ivp p f)"
  by (cases f) simp_all

lemma isfld_comp: "isfld f (λ_. gv (heap_MsIntVec_C s (ivp p f))) (heap_MsSolver_C s p) = isfld f gv (heap_MsSolver_C s p)"
  using isfld_sel[of f gv "heap_MsSolver_C s p"] by (simp only: ifld_heap)

lemma solver_map_ivec:
  "heap_MsSolver_C_map p (λ_. isfld f gv (heap_MsSolver_C s p)) s =
   heap_MsIntVec_C_update (λh. h(ivp p f := gv (heap_MsIntVec_C s (ivp p f)))) s"
proof -
  let ?t = "heap_MsIntVec_C_update (λh. h(ivp p f := gv (heap_MsIntVec_C s (ivp p f)))) s"
  have rd: "heap_MsSolver_C ?t p = isfld f gv (heap_MsSolver_C s p)"
    by (simp add: solver_read_ivec_upd isfld_comp)
  have "heap_MsSolver_C_map p (λ_. isfld f gv (heap_MsSolver_C s p)) s =
        heap_MsSolver_C_map p (λ_. isfld f gv (heap_MsSolver_C s p)) ?t"
    by (rule solver_map_absorb_ivec[symmetric])
  also have "… = ?t" by (rule heap_MsSolver_C.write_same) (simp add: rd)
  finally show ?thesis .
qed

lemma int_rep_size_upd:
  assumes rep: "int.rep s v xs" and k: "unat k ≤ length xs"
  shows "int.rep (heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. k) (heap_MsIntVec_C s v))) s) v
           (take (unat k) xs)"
  by (rule int.rep_truncate[OF rep, THEN conjunct1]) (use k in ‹simp_all add: fun_upd_apply›)

text ‹‹solver->f.size = k› with ‹k ≤ size›.›
lemma solver_rep_ivec_size_write:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns" and k: "unat k ≤ length (iget f cs)"
  defines "t ≡ heap_MsSolver_C_map p (λ_. isfld f (MsIntVec_C.size_C_update (λ_. k)) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (iupd f (take (unat k)) cs) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have t: "t = heap_MsIntVec_C_update (λh. h(ivp p f := MsIntVec_C.size_C_update (λ_. k) (heap_MsIntVec_C s (ivp p f)))) s"
    unfolding t_def by (rule solver_map_ivec)
  have nr: "int.rep t (ivp p f) (map word_of_int (take (unat k) (iget f cs)))"
    using int_rep_size_upd[OF ir[THEN conjunct1], of k] k by (simp add: t take_map)
  have fr: "lframe (ptr_span (ivp p f)) s t"
    unfolding t by (rule lframe_heap_MsIntVec_C_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (iupd f (λ_. take (unat k) (iget f cs)) cs) ∧ sstep s p {} t"
    by (rule solver_rep_ivec_step[OF rep fr _ _ _ nr irange_take[OF ir[THEN conjunct2]], where B="{}"])
       (use f solver_rep_tcap[OF rep] in ‹auto simp: int.fp_def fresh_in_def t int.blk_def sd_eq_def fun_upd_apply›)
  then show ?thesis using iupd_comp[of f "take (unat k)" cs] by simp
qed

text ‹‹++solver->f.size› after the spare cell at index ‹size› has been written.›
lemma solver_rep_ivec_size_inc:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns"
      and lt: "length (iget f cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)))"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int (length (iget f cs)))"
  defines "t ≡ heap_MsSolver_C_map p (λ_. isfld f (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (iupd f (λxs. xs @ [sint (heap_w32 s c)]) cs) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  let ?v = "ivp p f"
  have t: "t = heap_MsIntVec_C_update (λh. h(?v := MsIntVec_C.size_C_update (λa. a + 1) (heap_MsIntVec_C s ?v))) s"
    unfolding t_def by (rule solver_map_ivec)
  have len: "length (iget f cs) = unat (MsIntVec_C.size_C (heap_MsIntVec_C s ?v))"
    using int.rep_len[OF ir[THEN conjunct1]] by simp
  have su: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s ?v) + 1) = Suc (length (iget f cs))"
    using lt len int.rep_bound[OF ir[THEN conjunct1]]
          unat_lt2p[of "MsIntVec_C.capacity_C (heap_MsIntVec_C s ?v)"]
    by (subst unat_add_lem[THEN iffD1]) simp_all
  have nr: "int.rep t ?v (map word_of_int (iget f cs) @ [heap_w32 s c])"
    unfolding t c_def by (rule int.rep_append[OF ir[THEN conjunct1], THEN conjunct1]) (use lt su in ‹simp_all add: fun_upd_apply›)
  have nr': "int.rep t ?v (map word_of_int (iget f cs @ [sint (heap_w32 s c)]))" using nr by simp
  have ra: "irange (iget f cs @ [sint (heap_w32 s c)])"
    by (rule irange_append1[OF ir[THEN conjunct2]]) (use sint_ge[of "heap_w32 s c"] sint_lt[of "heap_w32 s c"] in simp_all)
  have fr: "lframe (ptr_span ?v) s t"
    unfolding t by (rule lframe_heap_MsIntVec_C_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (iupd f (λ_. iget f cs @ [sint (heap_w32 s c)]) cs) ∧ sstep s p {} t"
    by (rule solver_rep_ivec_step[OF rep fr _ _ _ nr' ra, where B="{}"])
       (use f solver_rep_tcap[OF rep] in ‹auto simp: int.fp_def fresh_in_def t int.blk_def sd_eq_def fun_upd_apply›)
  then show ?thesis using iupd_comp[of f "λxs. xs @ [sint (heap_w32 s c)]" cs] by simp
qed

section ‹Element writes into solver vectors›

lemma solver_rep_ivec_set:
  fixes y :: "32 word"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (iget f cs)"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p k)"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ solver_rep t p (iupd f (λxs. xs[nat k := sint y]) cs) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  let ?v = "ivp p f"
  have kk: "k = int (nat k)" using k by simp
  have cap: "nat k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s ?v))"
    using int.rep_cap[OF ir[THEN conjunct1]] k by simp
  have cv: "IS_VALID(32 word) s c"
    using int.rep_cell_valid[OF ir[THEN conjunct1] cap] by (subst c_def, subst kk) simp
  have cs: "ptr_span c ⊆ int.blk s ?v"
    using int.rep_cell_span[OF cap] by (subst c_def, subst kk) simp
  have nr: "int.rep t ?v ((map word_of_int (iget f cs))[nat k := y])"
    apply (rule int.rep_set_cell[OF ir[THEN conjunct1], THEN conjunct1])
    using k int.cell_cc_neq[OF ir[THEN conjunct1], of _ "nat k"] int.rep_cap[OF ir[THEN conjunct1]]
    by (auto simp: t_def c_def fun_upd_apply)
  have nr': "int.rep t ?v (map word_of_int ((iget f cs)[nat k := sint y]))" using nr by (simp add: map_update)
  have ra: "irange ((iget f cs)[nat k := sint y])"
    by (rule irange_upd[OF ir[THEN conjunct2]]) (use sint_ge[of y] sint_lt[of y] in simp_all)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (iupd f (λ_. (iget f cs)[nat k := sint y]) cs) ∧ sstep s p {} t"
    by (rule solver_rep_ivec_step[OF rep fr _ _ _ nr' ra, where B="{}"])
       (use cs solver_rep_tcap[OF rep] in ‹auto simp: int.fp_def fresh_in_def t_def int.blk_def sd_eq_def
                              solver_rep_nv[OF rep]›)
  then show ?thesis using cv iupd_comp[of f "λxs. xs[nat k := sint y]" cs] by simp
qed

text ‹A write into the spare capacity (index ‹size ≤ k < capacity›).›
lemma solver_rep_ivec_spare:
  fixes y :: "32 word"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "length (iget f cs) ≤ nat k"
      "nat k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)))"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p k)"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ heap_w32 t c = y ∧ solver_rep t p cs ∧ sstep s p {} t"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  let ?v = "ivp p f"
  have kk: "k = int (nat k)" using k by simp
  have cv: "IS_VALID(32 word) s c"
    using int.rep_cell_valid[OF ir[THEN conjunct1] k(3)] by (subst c_def, subst kk) simp
  have cs: "ptr_span c ⊆ int.blk s ?v"
    using int.rep_cell_span[OF k(3)] by (subst c_def, subst kk) simp
  have nr: "int.rep t ?v (take (length (iget f cs)) (map word_of_int (iget f cs)))"
    apply (rule int.rep_truncate[OF ir[THEN conjunct1], THEN conjunct1])
    using k int.cell_cc_neq[OF ir[THEN conjunct1], of _ "nat k"] int.rep_cap[OF ir[THEN conjunct1]]
          int.rep_len[OF ir[THEN conjunct1]]
    by (auto simp: t_def c_def fun_upd_apply)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (iupd f (λ_. iget f cs) cs) ∧ sstep s p {} t"
    by (rule solver_rep_ivec_step[OF rep fr _ _ _ _ ir[THEN conjunct2], where B="{}"])
       (use cs nr solver_rep_tcap[OF rep] in ‹auto simp: int.fp_def fresh_in_def t_def int.blk_def sd_eq_def
                              solver_rep_nv[OF rep]›)
  then show ?thesis using cv by (simp add: t_def)
qed

lemma solver_rep_cvec_set:
  fixes y :: "32 word"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (cget f cs)"
  defines "c ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p k"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ solver_rep t p (cupd f (λxs. xs[nat k := y]) cs) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_cvec[OF rep, of f]
  let ?v = "cvp p f"
  have kk: "k = int (nat k)" using k by simp
  have cap: "nat k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s ?v))"
    using cref.rep_cap[OF ir] k by simp
  have cv: "IS_VALID(32 word) s c"
    using cref.rep_cell_valid[OF ir cap] by (subst c_def, subst kk) simp
  have cs: "ptr_span c ⊆ cref.blk s ?v"
    using cref.rep_cell_span[OF cap] by (subst c_def, subst kk) simp
  have nr: "cref.rep t ?v ((cget f cs)[nat k := y])"
    apply (rule cref.rep_set_cell[OF ir, THEN conjunct1])
    using k cref.cell_cc_neq[OF ir, of _ "nat k"] cref.rep_cap[OF ir]
    by (auto simp: t_def c_def fun_upd_apply)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (cupd f (λ_. (cget f cs)[nat k := y]) cs) ∧ sstep s p {} t"
    by (rule solver_rep_cvec_step[OF rep fr _ _ _ nr, where B="{}"])
       (use cs in ‹auto simp: cref.fp_def fresh_in_def t_def cref.blk_def sd_eq_def›)
  then show ?thesis using cv cupd_comp[of f "λxs. xs[nat k := y]" cs] by simp
qed

lemma solver_rep_act_set:
  fixes y :: "MsReal_C"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (act cs)"
  defines "c ≡ MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p k"
  defines "t ≡ heap_MsReal_C_update (λh. h(c := y)) s"
  shows "IS_VALID(MsReal_C) s c ∧ solver_rep t p (cs⦇act := (act cs)[nat k := MsReal_C.bits_C y]⦈) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_act[OF rep]
  let ?v = "sact p"
  have kk: "k = int (nat k)" using k by simp
  have cap: "nat k < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s ?v))"
    using real.rep_cap[OF ir] k by simp
  have cv: "IS_VALID(MsReal_C) s c"
    using real.rep_cell_valid[OF ir cap] by (subst c_def, subst kk) simp
  have cs: "ptr_span c ⊆ real.blk s ?v"
    using real.rep_cell_span[OF cap] by (subst c_def, subst kk) simp
  have nr: "real.rep t ?v ((map MsReal_C (act cs))[nat k := y])"
    apply (rule real.rep_set_cell[OF ir, THEN conjunct1])
    using k real.cell_cc_neq[OF ir, of _ "nat k"] real.rep_cap[OF ir]
    by (auto simp: t_def c_def fun_upd_apply)
  have nr': "real.rep t ?v (map MsReal_C ((act cs)[nat k := MsReal_C.bits_C y]))"
    using nr by (simp add: map_update)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_MsReal_C_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (cs⦇act := (act cs)[nat k := MsReal_C.bits_C y]⦈) ∧ sstep s p {} t"
    by (rule solver_rep_act_step[OF rep fr _ _ _ nr', where B="{}"])
       (use cs in ‹auto simp: real.fp_def fresh_in_def t_def real.blk_def sd_eq_def›)
  then show ?thesis using cv by simp
qed

section ‹Scalar writes and ‹solver_fail››

lemma solver_rep_failed_write:
  assumes rep: "solver_rep s p cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C s p)) s) p (cs⦇failed := True⦈) ∧
         sfp (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C s p)) s) p = sfp s p"
  by (rule solver_rep_scalar_write[OF rep])
     (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)

lemma solver_fail'_spec:
  assumes rep: "solver_rep s p cs"
  shows "solver_fail' p ∙ s ⦃λr t. r = Result 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ sfp t p = sfp s p ∧
                                   Dead t p ∧ lframe (ptr_span p) s t⦄"
proof -
  let ?t = "heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C s p)) s"
  have eq: "?t = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (failed_C_update (λ_. 1) (heap_MsSolver_C s p)))) s"
    by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span p) s ?t"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  show ?thesis
    unfolding solver_fail'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_rep_failed_write[OF rep] fr
    by (auto intro: DeadI)
qed

text ‹‹solver->qhead = v›.›
lemma solver_rep_qhead_write:
  assumes rep: "solver_rep s p cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. qhead_C_update (λ_. v) (heap_MsSolver_C s p)) s) p (cs⦇qh := unat v⦈) ∧
         sfp (heap_MsSolver_C_map p (λ_. qhead_C_update (λ_. v) (heap_MsSolver_C s p)) s) p = sfp s p"
  by (rule solver_rep_scalar_write[OF rep])
     (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)


section ‹Order-heap operations›

subsection ‹The dedicated solver heap›

lemma less_down_sd: "heap_percolate_down.heap.less.𝒫1 f c x y ∙ s ?⦃λr t. t = s⦄"
  unfolding heap_percolate_down.heap.less.𝒫1_def map_of_default_def solver_var_order'_def
  apply (simp split: if_split)
  apply (intro conjI impI)
  apply (all ‹(rule runs_to_partial_gets_the, simp)?›)
  apply (all ‹runs_to_vcg›)
  apply (all ‹rule runs_to_partial_of_runs_to, simp add: ms_real_gt'_spec›)
  done

lemma less_down2_sd: "heap_percolate_down.heap.less.𝒫2 f c x y ∙ s ?⦃λr t. t = s⦄"
  unfolding heap_percolate_down.heap.less.𝒫2_def map_of_default_def solver_var_order'_def
  apply (simp split: if_split)
  apply (intro conjI impI)
  apply (all ‹(rule runs_to_partial_gets_the, simp)?›)
  apply (all ‹runs_to_vcg›)
  apply (all ‹rule runs_to_partial_of_runs_to, simp add: ms_real_gt'_spec›)
  done


lemma less_up_sd: "heap_percolate_up.heap.less.𝒫 f c x y ∙ s ?⦃λr t. t = s⦄"
  unfolding heap_percolate_up.heap.less.𝒫_def map_of_default_def solver_var_order'_def
  apply (simp split: if_split)
  apply (intro conjI impI)
  apply (all ‹(rule runs_to_partial_gets_the, simp)?›)
  apply (all ‹runs_to_vcg›)
  apply (all ‹rule runs_to_partial_of_runs_to, simp add: ms_real_gt'_spec›)
  done

lemma less_down_sd_vcg[runs_to_vcg]: "(⋀r. Q r s) ⟹ heap_percolate_down.heap.less.𝒫1 f c x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF less_down_sd]) auto

lemma less_down2_sd_vcg[runs_to_vcg]: "(⋀r. Q r s) ⟹ heap_percolate_down.heap.less.𝒫2 f c x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF less_down2_sd]) auto

lemma less_up_sd_vcg[runs_to_vcg]: "(⋀r. Q r s) ⟹ heap_percolate_up.heap.less.𝒫 f c x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF less_up_sd]) auto

lemma heap_percolate_down'_sd: "heap_percolate_down' h i ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding heap_percolate_down'_def
  apply runs_to_vcg
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. sd_eq p s u"])
     apply (all ‹(clarsimp simp: sd_eq_def)?›)
     apply (all ‹(runs_to_vcg)?›)
     apply (simp_all add: sd_eq_def)
  done

lemma heap_percolate_up'_sd: "heap_percolate_up' h i ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding heap_percolate_up'_def
  apply runs_to_vcg
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. sd_eq p s u"])
     apply (all ‹(clarsimp simp: sd_eq_def)?›)
     apply (all ‹(runs_to_vcg)?›)
     apply (simp_all add: sd_eq_def)
  done

lemma heap_percolate_down'_sd_vcg:
  "(⋀r t. sd_eq p s t ⟹ Q r t) ⟹ heap_percolate_down' h i ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_down'_sd]) auto

lemma heap_percolate_up'_sd_vcg:
  "(⋀r t. sd_eq p s t ⟹ Q r t) ⟹ heap_percolate_up' h i ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_up'_sd]) auto

lemma ms_heap_remove_min'_sd: "ms_heap_remove_min' h out ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_heap_remove_min'_def
  supply heap_percolate_down'_sd_vcg[where p=p, runs_to_vcg]
  apply runs_to_vcg
  apply (simp_all add: sd_eq_def heap_MsHeap_C_map_def)
  done

lemma ms_heap_decrease'_sd: "ms_heap_decrease' h key ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_heap_decrease'_def
  supply heap_percolate_up'_sd_vcg[where p=p, runs_to_vcg]
  by runs_to_vcg


text ‹After a heap step confined to the old and new heap footprint (new bytes
  fresh), the solver struct is still valid and the heap's blocks still avoid
  it.›
lemma heap_step_sd_pre:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe (heap_fp s (shp p) ∪ heap_fp t (shp p)) s t"
      and fresh: "fresh_in s (heap_fp s (shp p)) (heap_fp t (shp p))" and r: "hraw t (shp p) H I"
  shows "IS_VALID(MsSolver_C) t p ∧ ptr_span p ∩ int.blk t (hh (shp p)) = {} ∧ ptr_span p ∩ int.blk t (hi (shp p)) = {}"
proof -
  have own: "OWN s p" by (rule solver_rep_OWN[OF rep])
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have ty: "⋀x. x ∈ ptr_span p ⟹ fst (heap_typing s x)" using vp ptr_valid_typed by blast
  have F: "heap_fp s (shp p) ∩ ptr_span p = ptr_span (shp p)"
    using OWN_cfp_span[OF own, of CHp] by simp
  have new: "⋀x. x ∈ heap_fp t (shp p) ⟹ x ∈ ptr_span p ⟹ x ∈ ptr_span (shp p)"
    using fresh ty F by (auto simp: fresh_in_def)
  have hb: "ptr_span (shp p) ∩ int.blk t (hh (shp p)) = {}" "ptr_span (shp p) ∩ int.blk t (hi (shp p)) = {}"
    using r by (simp_all add: hraw_def)
  have d1: "ptr_span p ∩ int.blk t (hh (shp p)) = {}" "ptr_span p ∩ int.blk t (hi (shp p)) = {}"
    using new hb by (auto simp: heap_fp_def)
  have pv0: "ptr_val p ∉ heap_fp s (shp p)"
    using ptr_val_notin_fspan[of p CHp] F ptr_span_self[of p] by auto
  have pv1: "ptr_val p ∉ heap_fp t (shp p)"
    using new[of "ptr_val p"] ptr_span_self[of p] ptr_val_notin_fspan[of p CHp] by auto
  have "¬ ptr_span p ⊆ heap_fp s (shp p) ∪ heap_fp t (shp p)" using pv0 pv1 ptr_span_self[of p] by blast
  then have "IS_VALID(MsSolver_C) t p" by (rule lframe_valid_notin[OF fr _ vp])
  then show ?thesis using d1 by simp
qed

lemma ins_grow_sd:
  fixes Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and cmp: "heap_cmp_ok s h n"
      and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s (hi h) = {}"
      and Q1: "⋀(v :: 8 word) t. v ≠ 0 ⟹ ins_ok s h HS IX key n t ⟹ sd_eq p s t ⟹ Q (Result v) t"
      and Q0: "Q (Result 0) s"
  shows "ms_vec_grow_to' (hi h) (SCAST(32 signed → 64) (word_of_int key) + 1) (- 1) ∙ s ?⦃Q⦄"
proof -
  have ri: "int.rep s (hi h) (wl IX)" using hr by (simp add: heap_rep_pair hraw_def)
  note g = ins_grow_vcg[OF hr k cmp, where Q="λr t. sd_eq p s t ⟶ Q r t"]
  have "ms_vec_grow_to' (hi h) (SCAST(32 signed → 64) (word_of_int key) + 1) (- 1) ∙ s
          ⦃λr t. sd_eq p s t ∧ (sd_eq p s t ⟶ Q r t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF ms_vec_grow_to'_sd[OF ri pv dj] g]) (use Q1 Q0 in auto)
  then show ?thesis by (rule runs_to_partial_of_runs_to[OF runs_to_weaken]) auto
qed

lemma ins_res_sd:
  fixes Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and l: "length HS < 2147483646"
      and g: "ins_ok s h HS IX key n t"
      and pv: "IS_VALID(MsSolver_C) t p" and dj: "ptr_span p ∩ int.blk t (hh h) = {}"
      and Q1: "⋀(w :: 8 word) u. w ≠ 0 ⟹ ins_rok s h HS IX key n u ⟹ sd_eq p t u ⟹ Q (Result w) u"
      and Q0: "Q (Result 0) t"
  shows "ms_vec_reserve' (hh h) (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ∙ t ?⦃Q⦄"
proof -
  have rh: "int.rep t (hh h) (wl HS)" using g by (simp add: ins_ok_def hraw_def)
  note r = ins_res_vcg[OF hr k l g, where Q="λr u. sd_eq p t u ⟶ Q r u"]
  have "ms_vec_reserve' (hh h) (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ∙ t
          ⦃λr u. sd_eq p t u ∧ (sd_eq p t u ⟶ Q r u)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF ms_vec_reserve'_sd[OF rh pv dj] r]) (use Q1 Q0 in auto)
  then show ?thesis by (rule runs_to_partial_of_runs_to[OF runs_to_weaken]) auto
qed

lemma ms_heap_insert'_sd:
  assumes rep: "solver_rep s p cs" and cmp: "heap_cmp_ok s (shp p) n"
  shows "ms_heap_insert' (shp p) key ∙ s ?⦃λr t. sd_eq p s t⦄"
proof -
  let ?h = "shp p" let ?HS = "hp cs" let ?IX = "hix cs"
  have hr: "heap_rep s ?h (?HS, ?IX)" by (rule solver_rep_heap[OF rep])
  have len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (hh ?h))) = length ?HS"
    using hr int.rep_len[of s "hh ?h" "wl ?HS"] by (simp add: heap_rep_pair hraw_def)
  have dj: "ptr_span p ∩ int.blk s (hi ?h) = {}"
    using heap_step_sd_pre[OF rep lframe_refl[of _ s] _ conjunct1[OF hr[unfolded heap_rep_pair]]]
    by (simp add: fresh_in_def)
  show ?thesis
  proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set ?HS ∨ 2147483646 ≤ length ?HS ∨ fst (hfields s ?h) = NULL")
    case True
    show ?thesis
      unfolding ms_heap_insert'_def if_P[OF True]
      apply runs_to_vcg
      apply (rule FalseE)
      using True len ms_heap_contains'_spec[OF hr, of key]
      by (simp add: INT_MAX_def hfields_def word_le_nat_alt split: if_splits)
  next
    case False
    then have k: "0 ≤ key" "key < 2147483646" "length ?HS < 2147483646" by auto
    have pre: "⋀t. ins_ok s ?h ?HS ?IX key n t ⟹ IS_VALID(MsSolver_C) t p ∧ ptr_span p ∩ int.blk t (hh ?h) = {}"
      using heap_step_sd_pre[OF rep] by (auto simp: ins_ok_def)
    show ?thesis
      unfolding ms_heap_insert'_def if_not_P[OF False]
      supply ins_grow_sd[OF hr k(1,2) cmp solver_rep_valid[OF rep] dj, runs_to_vcg]
      apply runs_to_vcg
      subgoal premises P for v t
      proof -
        have ok: "ins_ok s ?h ?HS ?IX key n t" using P by simp
        have rh: "int.rep t (hh ?h) (wl ?HS)" using ok by (simp add: ins_ok_def hraw_def)
        have sd: "sd_eq p s t" using P by (simp add: sd_eq_def)
        note pr = pre[OF ok]
        show ?thesis
          supply heap_percolate_up'_sd_vcg[where p=p, runs_to_vcg]
          apply (rule ms_vec_reserve'_sd_vcg[OF rh pr[THEN conjunct1] pr[THEN conjunct2]])
          apply runs_to_vcg
          apply (all ‹(clarsimp, runs_to_vcg)?›)
          using sd by (simp_all add: sd_eq_def heap_MsHeap_C_map_def)
      qed
      done
  qed
qed


subsection ‹Fused heap specifications›

lemma ms_heap_remove_min'_spec_sd:
  assumes hr: "heap_rep s h (HS, IX)" and cmp: "heap_cmp_ok s h n" and n: "length IX ≤ n"
  assumes out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t. sd_eq p s t ∧
     (if HS = [] then r = Result 0 ∧ t = s
      else r = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = HS ! 0 ∧
          (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS - {#HS ! 0#} ∧ length IX' = length IX) ∧
          hfields t h = hfields s h ∧ heap_fp t h = heap_fp s h ∧ lframe (heap_fp s h ∪ ptr_span out) s t)⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_heap_remove_min'_sd ms_heap_remove_min'_spec[OF hr cmp n out]])

lemma ms_heap_insert'_spec_sd:
  assumes rep: "solver_rep s p cs" and kr: "key < 2^31" and cmp: "heap_cmp_ok s (shp p) n"
      and n: "length (hix cs) ≤ n" and kn: "key < int n"
  shows "ms_heap_insert' (shp p) key ∙ s ⦃λr t. sd_eq p s t ∧
     (if key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set (hp cs) ∨ 2147483646 ≤ length (hp cs) ∨ fst (hfields s (shp p)) = NULL
     then r = Result 0 ∧ t = s
     else hfields t (shp p) = hfields s (shp p) ∧ heap_cmp_ok t (shp p) n ∧
          lframe (heap_fp s (shp p) ∪ heap_fp t (shp p)) s t ∧ fresh_in s (heap_fp s (shp p)) (heap_fp t (shp p)) ∧
          ((r = Result 1 ∧ (∃HS' IX'. heap_rep t (shp p) (HS', IX') ∧ mset HS' = mset (hp cs) + {#key#} ∧
                                      length IX' = max (length (hix cs)) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX'. heap_rep t (shp p) (hp cs, IX') ∧ length (hix cs) ≤ length IX' ∧
                                  length IX' ≤ max (length (hix cs)) (nat key + 1)))))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_heap_insert'_sd[OF rep cmp]
                                           ms_heap_insert'_spec[OF solver_rep_heap[OF rep] kr cmp n kn]])

subsection ‹Solver-level heap specifications›

lemma solver_rep_heap_step:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ heap_fp s (shp p) ∪ B ∪ X"
  assumes fresh: "fresh_in s (heap_fp s (shp p)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "heap_rep t (shp p) (HS, IX)" and nb: "heap_fp t (shp p) ⊆ heap_fp s (shp p) ∪ B"
  assumes ded: "sd_eq p s t" and hf: "hfields t (shp p) = hfields s (shp p)"
  shows "solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sstep s p X t"
proof -
  have sf: "sfresh s (heap_fp s (shp p)) B" by (rule fresh_in_sfresh[OF fresh])
  have fps: "heap_fp s (shp p) ⊆ sfp s p" using cfp_sfp[of s p CHp] by simp
  have "solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
    by (rule solver_rep_upd_heap[OF rep fr A sf X new nb sd_eq_sded[OF ded] hf])
  moreover have "sstep s p X t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use A fps calculation in auto)
  ultimately show ?thesis by blast
qed

lemma ms_heap_contains'_solver:
  "solver_rep s p cs ⟹ key < 2^31 ⟹ ms_heap_contains' (shp p) key s = Some (if key ∈ set (hp cs) then 1 else 0)"
  by (rule ms_heap_contains'_spec[OF solver_rep_heap])

lemma ms_heap_decrease'_solver:
  assumes rep: "solver_rep s p cs" and k: "key < 2^31"
      and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
  shows "ms_heap_decrease' (shp p) key ∙ s ⦃λr t.
     if key ∈ set (hp cs)
     then r = Result 1 ∧ (∃HS IX. solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ mset HS = mset (hp cs) ∧
                                  length IX = length (hix cs)) ∧ sstep s p {} t
     else r = Result 0 ∧ t = s⦄"
proof -
  have fps: "heap_fp s (shp p) ⊆ sfp s p" using cfp_sfp[of s p CHp] by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_heap_decrease'_spec[OF solver_rep_heap[OF rep] k
                                    solver_rep_heap_cmp_ok[OF rep na] ni]])
    subgoal for r t
      apply (cases "key ∈ set (hp cs)"; simp)
      subgoal premises P
      proof -
        have hm: "heap_moved s (shp p) (hp cs) (hix cs) t" using P by simp
        note m = solver_rep_heap_moved[OF rep hm]
        have fr: "lframe (int.blk s (hh (shp p)) ∪ int.blk s (hi (shp p))) s t"
          using hm by (auto simp: heap_moved_def)
        have "sstep s p {} t"
          by (rule sstepI[OF fr, where B="{}"]) (use fps m in ‹auto simp: heap_fp_def sfresh_def›)
        then show ?thesis using m by blast
      qed
      done
    done
qed

lemma ms_heap_remove_min'_solver:
  assumes rep: "solver_rep s p cs" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
  assumes out: "hp cs ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ sfp s p = {}"
  shows "ms_heap_remove_min' (shp p) out ∙ s ⦃λr t.
     if hp cs = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = hp cs ! 0 ∧
          (∃HS IX. solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ mset HS = mset (hp cs) - {#hp cs ! 0#} ∧
                   length IX = length (hix cs)) ∧ sstep s p (ptr_span out) t⦄"
proof -
  have fps: "heap_fp s (shp p) ⊆ sfp s p" using cfp_sfp[of s p CHp] by simp
  have out': "hp cs ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s (shp p) = {}"
    using out fps by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_heap_remove_min'_spec_sd[OF solver_rep_heap[OF rep]
                                    solver_rep_heap_cmp_ok[OF rep na] ni out', where p=p]])
     apply simp
    subgoal premises P for r t
    proof (cases "hp cs = []")
      case True then show ?thesis using P by simp
    next
      case False
      from P False obtain HS IX where
        h: "heap_rep t (shp p) (HS, IX)" "mset HS = mset (hp cs) - {#hp cs ! 0#}" "length IX = length (hix cs)"
        and o: "r = Result 1" "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = hp cs ! 0"
               "hfields t (shp p) = hfields s (shp p)" "heap_fp t (shp p) = heap_fp s (shp p)"
               "lframe (heap_fp s (shp p) ∪ ptr_span out) s t" "sd_eq p s t"
        by auto
      have "solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sstep s p (ptr_span out) t"
        by (rule solver_rep_heap_step[OF rep o(5) _ _ _ h(1) _ o(6) o(3), where B="{}"])
           (use out False o(4) in ‹auto simp: fresh_in_def›)
      then show ?thesis using False o h by auto
    qed
    done
qed

lemma ms_heap_insert'_solver:
  assumes rep: "solver_rep s p cs" and kr: "key < 2^31" and kn: "key < int (nv cs)"
      and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
  shows "ms_heap_insert' (shp p) key ∙ s ⦃λr t.
     if key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set (hp cs) ∨ 2147483646 ≤ length (hp cs) ∨ fst (hfields s (shp p)) = NULL
     then r = Result 0 ∧ t = s
     else sstep s p {} t ∧
          ((r = Result 1 ∧ (∃HS IX. solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ mset HS = mset (hp cs) + {#key#} ∧
                                    length IX = max (length (hix cs)) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX. solver_rep t p (cs⦇hix := IX⦈) ∧ length (hix cs) ≤ length IX ∧
                                 length IX ≤ max (length (hix cs)) (nat key + 1))))⦄"
proof -
  note cmp = solver_rep_heap_cmp_ok[OF rep na]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_heap_insert'_spec_sd[OF rep kr cmp ni kn]])
    subgoal premises P for r t
    proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set (hp cs) ∨ 2147483646 ≤ length (hp cs) ∨
                  fst (hfields s (shp p)) = NULL")
      case True then show ?thesis using P by simp
    next
      case False
      have o: "sd_eq p s t" "hfields t (shp p) = hfields s (shp p)"
              "lframe (heap_fp s (shp p) ∪ heap_fp t (shp p)) s t" "fresh_in s (heap_fp s (shp p)) (heap_fp t (shp p))"
        using P False by auto
      have st: "⋀HS IX. heap_rep t (shp p) (HS, IX) ⟹ solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sstep s p {} t"
        by (rule solver_rep_heap_step[OF rep o(3) _ o(4) _ _ _ o(1) o(2)]) auto
      have "(r = Result 1 ∧ (∃HS' IX'. heap_rep t (shp p) (HS', IX') ∧ mset HS' = mset (hp cs) + {#key#} ∧
                                      length IX' = max (length (hix cs)) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX'. heap_rep t (shp p) (hp cs, IX') ∧ length (hix cs) ≤ length IX' ∧
                                  length IX' ≤ max (length (hix cs)) (nat key + 1)))"
        using P False by simp
      then show ?thesis
      proof (elim disjE conjE exE)
        fix HS IX assume "r = Result 1" "heap_rep t (shp p) (HS, IX)" "mset HS = mset (hp cs) + {#key#}"
          "length IX = max (length (hix cs)) (nat key + 1)"
        then show ?thesis using False st[of HS IX] by auto
      next
        fix IX assume "r = Result 0" "heap_rep t (shp p) (hp cs, IX)" "length (hix cs) ≤ length IX"
          "length IX ≤ max (length (hix cs)) (nat key + 1)"
        then show ?thesis using False st[of "hp cs" IX] by auto
      qed
    qed
    done
qed


section ‹Operations on the entries of one watch list›

text ‹What the watcher-vector operations on ‹&lists[i].entries› must
  additionally preserve (see ‹wl_rep_upd_entry›): the dedicated solver heap,
  the dedicated heap of the list cell ‹c› (its ‹dirty› flag) and the ghost
  table at the base address ‹a› of the list array.›
definition went :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ addr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "went p c a s t ≡ sd_eq p s t ∧ dedicated_heap_MsWatchList_C t c = dedicated_heap_MsWatchList_C s c ∧
                    ghost'state_'' t a = ghost'state_'' s a"

lemma lframe_went: "lframe R s t ⟹ (ptr_span p ∪ ptr_span c ∪ {a}) ∩ R = {} ⟹ went p c a s t"
  by (auto simp: went_def sd_eq_def lframe_def heaps_agree_def)

lemma went_refl[simp]: "went p c a s s"
  by (simp add: went_def)

lemma ms_watcher_vec_reserve'_went:
  assumes rep: "watcher.rep s v xs"
      and ty: "⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
      and dj: "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_reserve' v mc ∙ s ?⦃λr t. went p c a s t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_watchers_L if_less_max limit_watcher
  supply realloc_watchers_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: went_def sd_eq_def; fail)?›)
  subgoal by (rule watcher.rep_realloc_pre[OF rep])
  subgoal by (rule watcher.rep_old_cells[OF rep])
  subgoal premises p
    apply (rule exE[OF watcher.realloc_out[OF rep ty dj p(7) p(6)
             le_less_trans[OF zero_le less_le_trans[OF reserve_arith(3)[OF p(2,3,4) max.cobounded2 p(5)]
                                                    reserve_arith(2)[OF p(2,3,4) max.cobounded2 p(5)]]]]])
     apply assumption
    apply (erule conjE)
    apply (erule (1) lframe_went)
    done
  subgoal premises p for q t
  proof -
    obtain R where "lframe R s t" "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ R = {}"
      using watcher.realloc_out[OF rep ty dj p(7) p(6)
             le_less_trans[OF zero_le less_le_trans[OF reserve_arith(3)[OF p(2,3,4) max.cobounded2 p(5)]
                                                    reserve_arith(2)[OF p(2,3,4) max.cobounded2 p(5)]]]]
      by blast
    then have "went p c a s t" by (rule lframe_went)
    then show ?thesis by (simp add: went_def sd_eq_def)
  qed
  done

lemma ms_watcher_vec_reserve'_went_vcg:
  "watcher.rep s v xs ⟹ (⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)) ⟹
   (ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {} ⟹
   (⋀r t. went p c a s t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_went]) auto

lemma ms_watcher_vec_push'_went:
  assumes rep: "watcher.rep s v xs"
      and ty: "⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
      and dj: "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_push' v x ∙ s ?⦃λr t. went p c a s t⦄"
  unfolding ms_watcher_vec_push'_def
  supply ms_watcher_vec_reserve'_went_vcg[OF rep ty dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: went_def sd_eq_def heap_MsWatcher_C_map_def)?›)
  done

lemma ms_watcher_vec_reserve'_spec_went:
  assumes rep: "watcher.rep s v xs"
      and ty: "⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
      and dj: "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_reserve' v mc ∙ s ⦃λr t. went p c a s t ∧
    ((r = Result 1 ∧ watcher.rep t v xs ∧ unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t v)) ∧
       lframe (watcher.fp s v ∪ watcher.blk t v) s t ∧ fresh_in s (watcher.fp s v) (watcher.blk t v) ∧
       (unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_watcher_vec_reserve'_went[OF rep ty dj] ms_watcher_vec_reserve'_spec[OF rep]])

lemma ms_watcher_vec_push'_spec_went:
  assumes rep: "watcher.rep s v xs"
      and ty: "⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
      and dj: "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_push' v x ∙ s ⦃λr t. went p c a s t ∧
     ((r = Result 1 ∧ watcher.rep t v (xs @ [x]) ∧
        lframe (watcher.fp s v ∪ watcher.blk t v) s t ∧ fresh_in s (watcher.fp s v) (watcher.blk t v)) ∨
      (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_watcher_vec_push'_went[OF rep ty dj] ms_watcher_vec_push'_spec[OF rep]])

text ‹The hypotheses of the fused specifications for list ‹i› of the solver's
  watch lists.›
lemma solver_rep_entry_hyps:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  defines "c ≡ wdata s (swl p) +⇩p int i" and "a ≡ ptr_val (wdata s (swl p))"
  shows "(⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x))"
    and "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s (ent s (swl p) i) = {}"
    and "(MsWatchList_C.dirty_C (heap_MsWatchList_C s c) ≠ 0) = snd (cst.wl cs ! i)"
proof -
  let ?w = "swl p"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s ?w Ls" "length Ls = length (cst.wl cs)"
      "∀j<length (cst.wl cs). (MsWatchList_C.dirty_C (Ls ! j) ≠ 0) = snd (cst.wl cs ! j)"
    using r by (auto simp: wl_rep_def)
  let ?cap = "unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s ?w))"
  have icap: "i < ?cap" using wl_rep_cap[OF r] i by simp
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (wdata s ?w +⇩p int j)" by (rule wlist.rep_cells[OF ls(1)])
  have dn: "wdata s ?w ≠ NULL" using ls(1) icap by (auto simp: wlist.rep_def split: if_splits)
  have c0: "a ∈ ptr_span (wdata s ?w +⇩p int 0)" using ptr_span_self[of "wdata s ?w"] by (simp add: a_def)
  have cblk: "ptr_span (wdata s ?w +⇩p int j) ⊆ wlist.blk s ?w" if "j < ?cap" for j
    using wlist.rep_cell_span[OF that] .
  have wd: "watcher.blk s (ent s ?w i) ∩ wlist.fp s ?w = {}" using r i by (simp add: wl_rep_def)
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have r0: "root_ptr_valid (heap_typing s) (wdata s ?w +⇩p int 0)" using cells[rule_format, of 0] icap by simp
  have rc: "root_ptr_valid (heap_typing s) c" using cells icap by (simp add: c_def)
  show "⋀x. x ∈ ptr_span p ∪ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
    using ptr_valid_typed[OF vp] root_ptr_valid_typed[OF rc] root_ptr_valid_typed[OF r0 c0]
    by blast
  have b1: "watcher.blk s (ent s ?w i) ⊆ cblk s p CWl"
    using wd wl_rep_len[OF r] i by (auto simp: cblk_def wl_fp_def wlist.fp_def)
  have b2: "ptr_span p ∩ cblk s p CWl = {}" by (rule solver_rep_cblk_span[OF rep])
  have b3: "(ptr_span c ∪ {a}) ⊆ wlist.fp s ?w"
    using cblk[OF icap] cblk[of 0] icap c0 by (auto simp: c_def wlist.fp_def)
  show "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s (ent s ?w i) = {}"
    using b1 b2 b3 wd by blast
  show "(MsWatchList_C.dirty_C (heap_MsWatchList_C s c) ≠ 0) = snd (cst.wl cs ! i)"
    using wlist.rep_cell_val[OF ls(1), of i] ls i by (simp add: c_def)
qed

lemma went_dirty:
  "went p c a s t ⟹ MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = MsWatchList_C.dirty_C (heap_MsWatchList_C s c)"
  by (simp add: went_def heap_MsWatchList_C_def)

lemma wrange_append: "wrange ws ⟹ wrange [w] ⟹ wrange (ws @ [w])"
  by (simp add: wrange_def)

lemma ms_watcher_vec_push'_solver:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)" and wr: "wrange [w]"
  shows "ms_watcher_vec_push' (ent s (swl p) i) (wenc w) ∙ s ⦃λr t.
     (r = Result 1 ∧
      solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i) @ [w], snd (cst.wl cs ! i))]⦈) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  let ?w = "swl p" let ?e = "ent s (swl p) i" let ?c = "wdata s (swl p) +⇩p int i"
  let ?a = "ptr_val (wdata s (swl p))"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note H = solver_rep_entry_hyps[OF rep i]
  have efp: "watcher.fp s ?e ⊆ sfp s p" using wl_ent_fp[OF r i] cfp_sfp[of s p CWl] by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watcher_vec_push'_spec_went[OF we[THEN conjunct1] H(1,2)]])
     apply assumption
    subgoal for r t
      apply (elim conjE disjE)
       apply (rule disjI1)
       apply (rule conjI, assumption)
       subgoal premises P
       proof -
         have wt: "went p ?c ?a s t" using P by simp
         have fr: "lframe (watcher.fp s ?e ∪ watcher.blk t ?e) s t" and fs: "fresh_in s (watcher.fp s ?e) (watcher.blk t ?e)"
           and nr: "watcher.rep t ?e (map wenc (fst (cst.wl cs ! i) @ [w]))" using P by simp_all
         have sf: "sfresh s (watcher.fp s ?e) (watcher.blk t ?e)" by (rule fresh_in_sfresh[OF fs])
         have res: "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i) @ [w], snd (cst.wl cs ! i))]⦈) ∧
                    sfp t p ⊆ sfp s p ∪ watcher.blk t ?e"
           by (rule solver_rep_upd_wl_entry[where B="watcher.blk t ?e" and X="{}"])
              (use rep i fr sf nr wrange_append[OF we[THEN conjunct2] wr] wt H(3) went_dirty[OF wt]
                in ‹auto simp: went_def intro: sd_eq_sded›)
         have st: "sstep s p {} t"
           by (rule sstepI[OF fr _ sfresh_mono[OF sf efp subset_refl]]) (use efp res in auto)
         show ?thesis using res st by blast
       qed
      by simp
    done
qed

lemma ms_watcher_vec_reserve'_solver:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "ms_watcher_vec_reserve' (ent s (swl p) i) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧
      unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (ent s (swl p) i))) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  let ?w = "swl p" let ?e = "ent s (swl p) i" let ?c = "wdata s (swl p) +⇩p int i"
  let ?a = "ptr_val (wdata s (swl p))"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note H = solver_rep_entry_hyps[OF rep i]
  have efp: "watcher.fp s ?e ⊆ sfp s p" using wl_ent_fp[OF r i] cfp_sfp[of s p CWl] by simp
  have wl_same: "(cst.wl cs)[i := (fst (cst.wl cs ! i), snd (cst.wl cs ! i))] = cst.wl cs" by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watcher_vec_reserve'_spec_went[OF we[THEN conjunct1] H(1,2)]])
     apply assumption
    subgoal for r t
      apply (elim conjE disjE)
       apply (rule disjI1)
       apply (intro conjI, assumption)
       defer
        apply assumption
       defer
      subgoal by simp
      subgoal premises P
      proof -
        have wt: "went p ?c ?a s t" using P by simp
        have fr: "lframe (watcher.fp s ?e ∪ watcher.blk t ?e) s t" and fs: "fresh_in s (watcher.fp s ?e) (watcher.blk t ?e)"
          and nr: "watcher.rep t ?e (map wenc (fst (cst.wl cs ! i)))" using P by simp_all
        have sf: "sfresh s (watcher.fp s ?e) (watcher.blk t ?e)" by (rule fresh_in_sfresh[OF fs])
        have "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i), snd (cst.wl cs ! i))]⦈) ∧
              sfp t p ⊆ sfp s p ∪ watcher.blk t ?e"
          by (rule solver_rep_upd_wl_entry[where B="watcher.blk t ?e" and X="{}"])
             (use rep i fr sf nr we[THEN conjunct2] wt H(3) went_dirty[OF wt]
               in ‹auto simp: went_def intro: sd_eq_sded›)
        then show ?thesis using wl_same by simp
      qed
      subgoal premises P
      proof -
        have wt: "went p ?c ?a s t" using P by simp
        have fr: "lframe (watcher.fp s ?e ∪ watcher.blk t ?e) s t" and fs: "fresh_in s (watcher.fp s ?e) (watcher.blk t ?e)"
          and nr: "watcher.rep t ?e (map wenc (fst (cst.wl cs ! i)))" using P by simp_all
        have sf: "sfresh s (watcher.fp s ?e) (watcher.blk t ?e)" by (rule fresh_in_sfresh[OF fs])
        have res: "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i), snd (cst.wl cs ! i))]⦈) ∧
              sfp t p ⊆ sfp s p ∪ watcher.blk t ?e"
          by (rule solver_rep_upd_wl_entry[where B="watcher.blk t ?e" and X="{}"])
             (use rep i fr sf nr we[THEN conjunct2] wt H(3) went_dirty[OF wt]
               in ‹auto simp: went_def intro: sd_eq_sded›)
        show ?thesis
          by (rule sstepI[OF fr _ sfresh_mono[OF sf efp subset_refl]]) (use efp res in auto)
      qed
      done
    done
qed

end
