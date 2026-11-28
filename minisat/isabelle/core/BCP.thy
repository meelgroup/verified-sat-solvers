(* Layer 3: C-level specifications of clause attachment, detachment, removal
   and watch cleaning (c/minisat_bcp.c, all functions except
   ms_solver_propagate) over the AutoCorres2 abstraction (Core_Abs.thy).
   Each success post-state represents exactly the pure effect of
   BCP_Steps.thy (attach_eff, detach_eff, remove_eff, clean_watch_eff,
   clean_all_eff); failure paths end in Dead (solver_fail). *)
theory BCP
  imports Solver_Field_Ops2 Arena Prims "../theories/BCP_Steps"
begin

section ‹Composing solver steps›

text ‹Copies of the composition lemmas of ‹Assign.thy› (not imported here, so
  that this theory does not depend on it).›

lemma bcp_stack_free_pt:
  assumes x: "x ∈ stack_free d" and e: "d' x = d x"
  shows "x ∈ stack_free d'"
proof -
  have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
  have "valid_root_footprint d x (typ_uinfo_t TYPE(stack_byte))"
    using x by (auto simp: stack_free_def root_ptr_valid_def)
  then have "valid_root_footprint d' x (typ_uinfo_t TYPE(stack_byte))"
    by (rule valid_root_footprint_cong) (use e sz1 in ‹simp add: intvl_def›)
  then show ?thesis using x by (auto simp: stack_free_def root_ptr_valid_def)
qed

lemma bcp_sstep_trans:
  assumes 1: "sstep s p {} t" and 2: "sstep t p Y u"
  shows "sstep s p Y u"
proof -
  obtain B1 where b1: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1) s t" "sfp t p ⊆ sfp s p ∪ B1"
    using 1 by (auto simp: sstep_def)
  obtain B2 where b2: "sfresh t (sfp t p) B2" "lframe (sfp t p ∪ B2 ∪ Y) t u" "sfp u p ⊆ sfp t p ∪ B2"
    using 2 by (auto simp: sstep_def)
  have fr: "lframe (sfp s p ∪ (B1 ∪ B2) ∪ Y) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sfp s p) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sfp s p ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sfp s p ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sfp t p" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using bcp_stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding sstep_def using fr sf b2(3) b1(3) by blast
qed

lemma bcp_sstep_fail_after:
  assumes 1: "sstep s p X t" and fr: "lframe (ptr_span p) t u" and e: "sfp u p = sfp t p"
  shows "sstep s p X u"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B"
    using 1 by (auto simp: sstep_def)
  have "ptr_span p ⊆ sfp s p ∪ B" using span_sfp[of p t] b(3) by blast
  then have "lframe (sfp s p ∪ B ∪ X) s u" using lframe_trans[OF b(2) fr] lframe_mono by (metis Un_absorb2 sup.coboundedI1)
  then show ?thesis unfolding sstep_def using b e by blast
qed

lemma bcp_solver_fail'_after:
  assumes rep: "solver_rep t p cs" and st: "sstep s p X t"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ Dead u p ∧ sstep s p X u⦄"
  apply (rule runs_to_weaken[OF solver_fail'_spec[OF rep]])
  using bcp_sstep_fail_after[OF st] by blast

lemma bcp_solver_fail'_vcg:
  "solver_rep t p cs ⟹ sstep s p X t ⟹ (⋀u. Dead u p ⟹ sstep s p X u ⟹ Q (Result 0) u) ⟹
   solver_fail' p ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF bcp_solver_fail'_after]) auto

lemma bcp_sstep_scalar_write:
  assumes ae: "addr_eq x (heap_MsSolver_C s p)"
    and e: "sfp (heap_MsSolver_C_map p (λ_. x) s) p = sfp s p"
  shows "sstep s p X (heap_MsSolver_C_map p (λ_. x) s)"
proof (rule sstepI)
  show "lframe {ptr_val p} s (heap_MsSolver_C_map p (λ_. x) s)"
    unfolding heap_MsSolver_C_map_keep[OF ae] by (rule lframe_ded_solver0)
  show "{ptr_val p} ⊆ sfp s p ∪ {} ∪ X" using ptr_span_self[of p] span_sfp[of p s] by blast
  show "sfresh s (sfp s p) {}" by (simp add: sfresh_def)
  show "sfp (heap_MsSolver_C_map p (λ_. x) s) p ⊆ sfp s p ∪ {}" using e by simp
qed

lemma bcp_failed_read:
  "solver_rep s p cs ⟹ (failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
  using solver_rep_scalars_heap by (simp add: scalars_fields_def)

section ‹Word facts›

lemma bcp_size_le_scast:
  "0 ≤ k ⟹ k < 2^31 ⟹ ((n::64 word) ≤ SCAST(32 signed → 64) (word_of_int k)) ⟷ unat n ≤ nat k"
  by (simp add: scast_wi word_le_nat_alt wi64_unat)

lemma uint_of_nat_64: "k < 2^64 ⟹ uint (of_nat k :: 64 word) = int k"
  by (simp add: uint_nat unat_of_nat_eq)

lemma unat_suc_64: "unat (i::64 word) < n ⟹ n ≤ unat (m::64 word) ⟹ unat (i + 1) = Suc (unat i)"
  using unat_lt2p[of m] by (subst unat_add_lem[THEN iffD1]) simp_all

lemma wdec_wenc: "wrange [w] ⟹ wdec (wenc w) = w"
  by (cases w) (simp add: wenc_def wdec_def wrange_def sint_word_of_int_32)

section ‹Reading the watch lists›

lemma wl_entries_heap:
  "entries_C (heap_MsWatchList_C s c) = heap_MsWatcherVec_C s (PTR(MsWatcherVec_C) &(c→[''entries_C'']))"
  by (simp add: heap_MsWatchList_C_def)

lemma wl_read:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "IS_VALID(MsWatchList_C) s (wdata s (swl p) +⇩p int i)"
    "entries_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)) = heap_MsWatcherVec_C s (ent s (swl p) i)"
    "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) i))) = length (fst (cst.wl cs ! i))"
    "(MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)) ≠ 0) = snd (cst.wl cs ! i)"
    "wrange (fst (cst.wl cs ! i))"
    "⋀k. k < length (fst (cst.wl cs ! i)) ⟹
       IS_VALID(MsWatcher_C) s (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k)"
    "⋀k. k < length (fst (cst.wl cs ! i)) ⟹
       heap_MsWatcher_C s (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k) =
       wenc (fst (cst.wl cs ! i) ! k)"
proof -
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s (swl p) Ls" "length Ls = length (cst.wl cs)"
    using wl_rep_wlist[OF r] by blast
  have icap: "i < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
    using wl_rep_cap[OF r] i by simp
  show "IS_VALID(MsWatchList_C) s (wdata s (swl p) +⇩p int i)"
    using wlist.rep_cells[OF ls(1)] icap by (auto intro: core.root_ptr_valid_ptr_valid)
  show "entries_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)) = heap_MsWatcherVec_C s (ent s (swl p) i)"
    by (rule wl_entries_heap)
  note we = wl_rep_entry[OF r i]
  show "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) i))) = length (fst (cst.wl cs ! i))"
    using watcher.rep_len[OF we[THEN conjunct1]] by simp
  show "(MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)) ≠ 0) = snd (cst.wl cs ! i)"
    by (rule wl_rep_dirty[OF r i])
  show "wrange (fst (cst.wl cs ! i))" using we by simp
  fix k assume k: "k < length (fst (cst.wl cs ! i))"
  show "IS_VALID(MsWatcher_C) s (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k)"
    using watcher.rep_cell_valid[OF we[THEN conjunct1], of k] watcher.rep_cap[OF we[THEN conjunct1]] k by simp
  show "heap_MsWatcher_C s (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k) =
       wenc (fst (cst.wl cs ! i) ! k)"
    using watcher.rep_cell_val[OF we[THEN conjunct1], of k] k by simp
qed

lemma wl_size_read:
  "solver_rep s p cs ⟹ unat (MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p))) = length (cst.wl cs)"
  using wl_rep_len[OF solver_rep_wl] by simp

text ‹The range test ‹x < 0 ∨ watches.size ≤ x› on an ‹int›.›
lemma wl_range_test:
  assumes rep: "solver_rep s p cs" and x: "0 ≤ x" "x < 2^31"
  shows "(MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p)) ≤ SCAST(32 signed → 64) (word_of_int x))
         ⟷ length (cst.wl cs) ≤ nat x"
  using bcp_size_le_scast[OF x, of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p))"] wl_size_read[OF rep]
  by simp

section ‹Reading clauses›

lemma clause_get:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_arena_get_const' (sar p) r s = Some (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)"
    "ms_arena_get' (sar p) r s = Some (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)"
  using ms_arena_get_const'_spec[OF solver_rep_arena[OF rep] wf] ms_arena_get'_spec[OF solver_rep_arena[OF rep] wf]
  by simp_all

lemma clause_ptr:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and r: "r ∈ arefs (ar cs)"
  shows "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)" "cpt s (sar p) (ar cs) r ≠ NULL"
    "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)"
proof -
  note cr = arena_rep_cpt(1)[OF solver_rep_arena[OF rep] wf r]
  show "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)" using cr by (simp add: cl_def)
  show "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)" by (rule clause_rep_valid[OF cr])
  then show "cpt s (sar p) (ar cs) r ≠ NULL"
    using core.ptr_valid.ptr_valid_c_guard c_guard_NULL by blast
qed

lemma clause_fields_read:
  assumes "clause_rep s c cv"
  shows "(learnt_C (heap_MsClause_C s c) ≠ 0) = c_learnt cv" "mark_C (heap_MsClause_C s c) = c_mark cv"
  using assms by (simp_all add: clause_rep_def clause_fields_def)

section ‹3.3.9 ‹ms_solver_clean_watch››

definition cw_keep :: "cst ⇒ watcher ⇒ bool" where
  "cw_keep cs w ⟷ c_mark (aclause (ar cs) (wref w)) ≠ 1"

lemma clean_watch_eff_alt: "clean_watch_eff cs x = cs⦇cst.wl := (cst.wl cs)[x := (filter (cw_keep cs) (fst (cst.wl cs ! x)), False)]⦈"
  by (simp add: clean_watch_eff_def cw_keep_def[abs_def])

definition cw_ok :: "cst ⇒ int ⇒ bool" where
  "cw_ok cs x ⟷ ¬ failed cs ∧ 0 ≤ x ∧ nat x < length (cst.wl cs) ∧ (∀w∈set (fst (cst.wl cs ! nat x)). wref w ∈ arefs (ar cs))"

text ‹Loop state after ‹i› watchers, ‹j› of them kept.›
definition cw_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ nat ⇒ MsWatcher_C ptr ⇒ 64 word × 64 word ⇒ lifted_globals ⇒ bool" where
  "cw_inv s p cs x E ij u ⟷
     (∃ws'. solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', snd (cst.wl cs ! x))]⦈) ∧ sstep s p {} u ∧
        length ws' = length (fst (cst.wl cs ! x)) ∧ unat (snd ij) ≤ unat (fst ij) ∧
        unat (fst ij) ≤ length (fst (cst.wl cs ! x)) ∧
        take (unat (snd ij)) ws' = filter (cw_keep cs) (take (unat (fst ij)) (fst (cst.wl cs ! x))) ∧
        drop (unat (fst ij)) ws' = drop (unat (fst ij)) (fst (cst.wl cs ! x)) ∧
        (∀k<unat (fst ij). wref (fst (cst.wl cs ! x) ! k) ∈ arefs (ar cs)) ∧
        wdata u (swl p) = wdata s (swl p) ∧ MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) x)) = E)"

lemma cw_inv_init:
  assumes rep: "solver_rep s p cs" and x: "x < length (cst.wl cs)"
  shows "cw_inv s p cs x (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) x))) (0, 0) s"
  unfolding cw_inv_def
  by (rule exI[of _ "fst (cst.wl cs ! x)"]) (simp add: rep)

lemma filter_take_Suc:
  "i < length xs ⟹ filter P (take (Suc i) xs) = filter P (take i xs) @ (if P (xs ! i) then [xs ! i] else [])"
  by (simp add: take_Suc_conv_app_nth)

lemma cw_step_keep:
  assumes inv: "cw_inv s p cs x E (i, j) u" and xl: "x < length (cst.wl cs)"
    and lt: "unat i < length (fst (cst.wl cs ! x))" and kp: "cw_keep cs (fst (cst.wl cs ! x) ! unat i)"
    and rf: "wref (fst (cst.wl cs ! x) ! unat i) ∈ arefs (ar cs)"
  shows "IS_VALID(MsWatcher_C) u (E +⇩p int (unat j)) ∧
         cw_inv s p cs x E (i + 1, j + 1) (heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. heap_MsWatcher_C u (E +⇩p int (unat i))) u)"
proof -
  let ?ws = "fst (cst.wl cs ! x)" and ?b = "snd (cst.wl cs ! x)"
  obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈)" and st: "sstep s p {} u"
    and l: "length ws' = length ?ws" and ji: "unat j ≤ unat i" and tk: "take (unat j) ws' = filter (cw_keep cs) (take (unat i) ?ws)"
    and dr: "drop (unat i) ws' = drop (unat i) ?ws" and rfs: "∀k<unat i. wref (?ws ! k) ∈ arefs (ar cs)"
    and wd: "wdata u (swl p) = wdata s (swl p)" and E: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) x)) = E"
    using inv unfolding cw_inv_def by auto
  let ?cs = "cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈"
  have xl': "x < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! x = (ws', ?b)" using xl by simp_all
  note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd E]
  have ilt: "unat i < length ws'" using lt l by simp
  have jlt: "unat j < length ws'" using ji ilt by simp
  have wi: "ws' ! unat i = ?ws ! unat i"
    using arg_cong[OF dr, of "λl. l ! 0"] ilt lt by simp
  have wr: "wrange [ws' ! unat i]" using R(5) ilt by (auto simp: wrange_def)
  note CW = solver_rep_wl_cell_write[OF r xl', of "unat j" "heap_MsWatcher_C u (E +⇩p int (unat i))", unfolded wx fst_conv snd_conv wd E]
  have y: "heap_MsWatcher_C u (E +⇩p int (unat i)) = wenc (ws' ! unat i)" using R(7)[OF ilt] .
  let ?t = "heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. heap_MsWatcher_C u (E +⇩p int (unat i))) u"
  have cw: "IS_VALID(MsWatcher_C) u (E +⇩p int (unat j)) ∧ solver_rep ?t p (?cs⦇cst.wl := (cst.wl ?cs)[x := (ws'[unat j := ws' ! unat i], ?b)]⦈) ∧
       sstep u p {} ?t ∧ wdata ?t (swl p) = wdata u (swl p) ∧ heap_MsWatcherVec_C ?t = heap_MsWatcherVec_C u"
    using CW[OF jlt] y wdec_wenc[OF wr] wd by simp
  have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)))"
    using R(3) l by simp
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt szb])
  have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_suc_64[OF _ szb]) (use ji lt in simp)
  show ?thesis
    unfolding cw_inv_def fst_conv snd_conv
  proof (intro conjI exI[of _ "ws'[unat j := ws' ! unat i]"])
    show "IS_VALID(MsWatcher_C) u (E +⇩p int (unat j))" using cw by simp
    show "solver_rep ?t p (cs⦇cst.wl := (cst.wl cs)[x := (ws'[unat j := ws' ! unat i], ?b)]⦈)" using cw by simp
    show "sstep s p {} ?t" using bcp_sstep_trans[OF st] cw by blast
    show "length (ws'[unat j := ws' ! unat i]) = length ?ws" using l by simp
    show "unat (j + 1) ≤ unat (i + 1)" using i1 j1 ji by simp
    show "unat (i + 1) ≤ length ?ws" using i1 lt by simp
    show "take (unat (j + 1)) (ws'[unat j := ws' ! unat i]) = filter (cw_keep cs) (take (unat (i + 1)) ?ws)"
      using i1 j1 tk jlt kp wi lt by (simp add: take_Suc_conv_app_nth filter_take_Suc take_update_cancel)
    show "drop (unat (i + 1)) (ws'[unat j := ws' ! unat i]) = drop (unat (i + 1)) ?ws"
    proof -
      have "drop (unat (i + 1)) (ws'[unat j := ws' ! unat i]) = drop (unat (i + 1)) ws'"
        using i1 ji by (simp add: drop_update_cancel)
      also have "… = drop (unat (i + 1)) ?ws" using arg_cong[OF dr, of "drop 1"] i1 by simp
      finally show ?thesis .
    qed
    show "∀k<unat (i + 1). wref (?ws ! k) ∈ arefs (ar cs)" using rfs rf i1 less_Suc_eq by auto
    show "wdata ?t (swl p) = wdata s (swl p)" using cw wd by simp
    show "MsWatcherVec_C.data_C (heap_MsWatcherVec_C ?t (ent s (swl p) x)) = E" using cw E by simp
  qed
qed

lemma cw_step_skip:
  assumes inv: "cw_inv s p cs x E (i, j) u" and xl: "x < length (cst.wl cs)"
    and lt: "unat i < length (fst (cst.wl cs ! x))" and kp: "¬ cw_keep cs (fst (cst.wl cs ! x) ! unat i)"
    and rf: "wref (fst (cst.wl cs ! x) ! unat i) ∈ arefs (ar cs)"
  shows "cw_inv s p cs x E (i + 1, j) u"
proof -
  let ?ws = "fst (cst.wl cs ! x)" and ?b = "snd (cst.wl cs ! x)"
  obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈)" and st: "sstep s p {} u"
    and l: "length ws' = length ?ws" and ji: "unat j ≤ unat i" and tk: "take (unat j) ws' = filter (cw_keep cs) (take (unat i) ?ws)"
    and dr: "drop (unat i) ws' = drop (unat i) ?ws" and rfs: "∀k<unat i. wref (?ws ! k) ∈ arefs (ar cs)"
    and wd: "wdata u (swl p) = wdata s (swl p)" and E: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) x)) = E"
    using inv unfolding cw_inv_def by auto
  let ?cs = "cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈"
  have xl': "x < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! x = (ws', ?b)" using xl by simp_all
  note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd E]
  have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)))"
    using R(3) l by simp
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt szb])
  show ?thesis
    unfolding cw_inv_def fst_conv snd_conv
  proof (intro conjI exI[of _ ws'])
    show "unat j ≤ unat (i + 1)" using i1 ji by simp
    show "unat (i + 1) ≤ length ?ws" using i1 lt by simp
    show "take (unat j) ws' = filter (cw_keep cs) (take (unat (i + 1)) ?ws)"
      using i1 tk kp lt by (simp add: filter_take_Suc)
    show "drop (unat (i + 1)) ws' = drop (unat (i + 1)) ?ws" using arg_cong[OF dr, of "drop 1"] i1 by simp
    show "∀k<unat (i + 1). wref (?ws ! k) ∈ arefs (ar cs)" using rfs rf i1 less_Suc_eq by auto
  qed (use r st l wd E in simp_all)
qed

lemma cw_exit:
  assumes inv: "cw_inv s p cs x E (i, j) u" and xl: "x < length (cst.wl cs)"
    and ge: "length (fst (cst.wl cs ! x)) ≤ unat i"
  defines "c ≡ wdata s (swl p) +⇩p int x"
  defines "u1 ≡ heap_MsWatchList_C_map c (λ_. entries_C_update (MsWatcherVec_C.size_C_update (λ_. j)) (heap_MsWatchList_C u c)) u"
  defines "u2 ≡ heap_MsWatchList_C_map c (λ_. MsWatchList_C.dirty_C_update (λ_. 0) (heap_MsWatchList_C u1 c)) u1"
  shows "solver_rep u2 p (clean_watch_eff cs x) ∧ sstep s p {} u2 ∧ (∀w∈set (fst (cst.wl cs ! x)). wref w ∈ arefs (ar cs)) ∧
         wdata u2 (swl p) = wdata s (swl p)"
proof -
  let ?ws = "fst (cst.wl cs ! x)" and ?b = "snd (cst.wl cs ! x)"
  obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈)" and st: "sstep s p {} u"
    and l: "length ws' = length ?ws" and ji: "unat j ≤ unat i" and il: "unat i ≤ length ?ws"
    and tk: "take (unat j) ws' = filter (cw_keep cs) (take (unat i) ?ws)"
    and rfs: "∀k<unat i. wref (?ws ! k) ∈ arefs (ar cs)"
    and wd: "wdata u (swl p) = wdata s (swl p)"
    using inv unfolding cw_inv_def by auto
  let ?cs = "cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈"
  have xl': "x < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! x = (ws', ?b)" using xl by simp_all
  have ie: "unat i = length ?ws" using il ge by simp
  have jl: "unat j ≤ length (fst (cst.wl ?cs ! x))" using ji ie l wx by simp
  note SW = solver_rep_wl_size_write[OF r xl', of "λ_. j", unfolded wd, folded c_def u1_def, OF jl]
  have r1: "solver_rep u1 p (?cs⦇cst.wl := (cst.wl ?cs)[x := (take (unat j) ws', ?b)]⦈)" and st1: "sstep u p {} u1"
    and wd1: "wdata u1 (swl p) = wdata s (swl p)"
    using SW wx wd by simp_all
  let ?cs1 = "?cs⦇cst.wl := (cst.wl ?cs)[x := (take (unat j) ws', ?b)]⦈"
  have xl1: "x < length (cst.wl ?cs1)" using xl by simp
  note DW = solver_rep_wl_dirty_write[OF r1 xl1, of 0, unfolded wd1, folded c_def u2_def]
  have e: "?cs1⦇cst.wl := (cst.wl ?cs1)[x := (fst (cst.wl ?cs1 ! x), (0::8 word) ≠ 0)]⦈ = clean_watch_eff cs x"
    using tk ie xl by (simp add: clean_watch_eff_alt)
  show ?thesis
  proof (intro conjI)
    show "solver_rep u2 p (clean_watch_eff cs x)" using DW e by simp
    show "sstep s p {} u2" using bcp_sstep_trans[OF st bcp_sstep_trans[OF st1]] DW by blast
    show "∀w∈set ?ws. wref w ∈ arefs (ar cs)"
    proof
      fix w assume "w ∈ set ?ws"
      then obtain k where "k < length ?ws" "w = ?ws ! k" by (auto simp: in_set_conv_nth)
      then show "wref w ∈ arefs (ar cs)" using rfs ie by simp
    qed
    show "wdata u2 (swl p) = wdata s (swl p)" using DW wd1 by simp
  qed
qed

lemma ms_solver_clean_watch'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and xb: "x < 2^31"
  shows "ms_solver_clean_watch' p x ∙ s ⦃λr t.
     if cw_ok cs x then r = Result 1 ∧ solver_rep t p (clean_watch_eff cs (nat x)) ∧ sstep s p {} t ∧
                        wdata t (swl p) = wdata s (swl p)
     else r = Result 0 ∧ Dead t p ∧ sstep s p {} t⦄"
proof (cases "failed cs ∨ x < 0 ∨ length (cst.wl cs) ≤ nat x")
  case True
  then show ?thesis
    unfolding ms_solver_clean_watch'_def
    supply bcp_solver_fail'_vcg[OF rep sstep_refl, runs_to_vcg]
    apply runs_to_vcg
    using True solver_rep_valid[OF rep] bcp_failed_read[OF rep] wl_range_test[OF rep _ xb]
    by (auto simp: cw_ok_def)
next
  case False
  then obtain n where xn: "x = int n" and nl: "n < length (cst.wl cs)" and nf: "¬ failed cs"
    by (metis nat_int nonneg_int_cases not_le not_less)
  have xr: "0 ≤ x" "x < 2^31" using False xb by auto
  have rng: "¬ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p)) ≤ SCAST(32 signed → 64) (word_of_int x))"
    using wl_range_test[OF rep xr] nl xn by simp
  note R0 = wl_read[OF rep nl]
  let ?ws = "fst (cst.wl cs ! n)"
  let ?E = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) n))"
  show ?thesis
    unfolding ms_solver_clean_watch'_def
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] by simp
    subgoal using bcp_failed_read[OF rep] nf xr rng by simp
    subgoal using bcp_failed_read[OF rep] nf xr rng by simp
    subgoal using R0(1) xn by simp
    subgoal using R0(1) xn by simp
    apply (simp only: xn R0(2))
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀ij. r = Result ij ⟶ cw_inv s p cs n ?E ij u) ∧
                    (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s p {} u ∧ ¬ cw_ok cs (int n))" and
           R="measure (λ(ij, u). length ?ws - unat (fst ij))"])
    subgoal premises P for a u
    proof -
      obtain i j where a: "a = (i, j)" by (cases a)
      have inv: "cw_inv s p cs n ?E (i, j) u" using P(4) a by simp
      let ?b = "snd (cst.wl cs ! n)"
      obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈)" and st: "sstep s p {} u"
        and l: "length ws' = length ?ws" and dr: "drop (unat i) ws' = drop (unat i) ?ws"
        and wd: "wdata u (swl p) = wdata s (swl p)" and E: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) n)) = ?E"
        using inv unfolding cw_inv_def by auto
      let ?cs = "cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈"
      have xl': "n < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! n = (ws', ?b)" using nl by simp_all
      note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd E]
      have lt: "unat i < length ?ws"
        using P(5) R(3) l by (simp add: a wl_entries_heap word_less_nat_alt)
      have ilt: "unat i < length ws'" using lt l by simp
      let ?w = "?ws ! unat i"
      have wi: "ws' ! unat i = ?w" using arg_cong[OF dr, of "λl. l ! 0"] ilt lt by simp
      have cv: "IS_VALID(MsWatcher_C) u (?E +⇩p uint i)" unfolding uint_nat by (rule R(6)[OF ilt])
      have rd: "MsWatcher_C.reference_C (heap_MsWatcher_C u (?E +⇩p uint i)) = wref ?w"
        unfolding uint_nat using R(7)[OF ilt] wi by (simp add: wenc_def)
      have arc: "ar ?cs = ar cs" by simp
      have wf': "arena_wf (ar ?cs)" using wf by simp
      note G = clause_get(1)[OF r wf', of "wref ?w", unfolded arc]
      have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) n)))"
        using R(3) l by simp
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt szb])
      have M: "length ?ws - unat (i + 1) < length ?ws - unat i" using i1 lt by simp
      show ?thesis
      proof (cases "wref ?w ∈ arefs (ar cs)")
        case False
        have nok: "¬ cw_ok cs (int n)"
          using False lt by (auto simp: cw_ok_def)
        show ?thesis
          unfolding a prod.case
          supply bcp_solver_fail'_vcg[OF r st, runs_to_vcg]
          apply runs_to_vcg
          apply (simp_all add: cv rd G False)
          apply runs_to_vcg
          using nok by simp_all
      next
        case True
        note C = clause_ptr[OF r wf', of "wref ?w", unfolded arc, OF True]
        have mk: "(mark_C (heap_MsClause_C u (cpt u (sar p) (ar cs) (wref ?w))) ≠ 1) = cw_keep cs ?w"
          using clause_fields_read(2)[OF C(1)] by (simp add: cw_keep_def cl_def)
        note K = cw_step_keep[OF inv nl lt _ True] and S = cw_step_skip[OF inv nl lt _ True]
        show ?thesis
          unfolding a prod.case
          apply runs_to_vcg
          apply (simp_all add: cv rd G True C)
          apply runs_to_vcg
          subgoal by (rule C(3))
          subgoal using mk K unfolding uint_nat by simp
          subgoal using mk K unfolding uint_nat by simp
          subgoal using M by simp
          subgoal using mk S by simp
          subgoal using M by simp
          done
      qed
    qed
    subgoal premises P for a u
    proof -
      obtain i j where a: "a = (i, j)" by (cases a)
      have inv: "cw_inv s p cs n ?E (i, j) u" using P(4) a by simp
      let ?b = "snd (cst.wl cs ! n)"
      obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈)"
        and l: "length ws' = length ?ws" and wd: "wdata u (swl p) = wdata s (swl p)"
        using inv unfolding cw_inv_def by auto
      let ?cs = "cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈"
      have xl': "n < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! n = (ws', ?b)" using nl by simp_all
      note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd]
      have ge: "length ?ws ≤ unat i"
        using P(5) R(3) l by (simp add: a wl_entries_heap word_less_nat_alt)
      note X = cw_exit[OF inv nl ge]
      have ok: "cw_ok cs (int n)" using X nf nl by (simp add: cw_ok_def)
      show ?thesis
        unfolding a
        apply simp
        apply runs_to_vcg
        using X ok by simp_all
    qed
    subgoal by simp
    subgoal by simp
    subgoal using cw_inv_init[OF rep nl] by simp
    done
qed

lemma ms_solver_clean_watch'_vcg:
  assumes "solver_rep s p cs" "arena_wf (ar cs)" "x < 2^31"
    and "⋀t. cw_ok cs x ⟹ solver_rep t p (clean_watch_eff cs (nat x)) ⟹ sstep s p {} t ⟹
             wdata t (swl p) = wdata s (swl p) ⟹ Q (Result 1) t"
    and "⋀t. ¬ cw_ok cs x ⟹ Dead t p ⟹ sstep s p {} t ⟹ Q (Result 0) t"
  shows "ms_solver_clean_watch' p x ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_solver_clean_watch'_spec[OF assms(1-3)]]) (auto split: if_splits intro: assms(4,5))

lemma clean_watch_wf_cor:
  assumes "solver_wf cs" "0 ≤ x" "nat x < 2 * nv cs"
  shows "cw_ok cs x" "solver_wf (clean_watch_eff cs (nat x))" "α (clean_watch_eff cs (nat x)) = α cs"
proof -
  note w = solver_wfD[OF assms(1)]
  have lw: "length (cst.wl cs) = 2 * nv cs" using w(1) by (simp add: W0_def)
  show "cw_ok cs x" using w(1) w(7) assms(2,3) lw by (auto simp: cw_ok_def W0_def W6_def)
  show "solver_wf (clean_watch_eff cs (nat x))" "α (clean_watch_eff cs (nat x)) = α cs"
    using clean_watch_wf[OF assms(1,3)] by simp_all
qed

text ‹Corollary: under ‹solver_wf›, cleaning a valid list succeeds, and the
  post-state is ‹solver_wf› with the same abstraction.›
corollary ms_solver_clean_watch'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and x: "0 ≤ x" "nat x < 2 * nv cs"
  shows "ms_solver_clean_watch' p x ∙ s ⦃λr t. r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ solver_wf cs' ∧ α cs' = α cs) ∧
                                             sstep s p {} t⦄"
proof -
  have aw: "arena_wf (ar cs)" using solver_wfD(6)[OF wf] by (simp add: W5_def)
  have nvb: "nv cs < 1073741823" using solver_wfD(1)[OF wf] by (simp add: W0_def ms_int_max_def)
  have "nat x < 2147483648" using x(2) nvb by linarith
  then have xb: "x < 2^31" using x(1) by (simp add: nat_less_iff)
  note C = clean_watch_wf_cor[OF wf x]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_clean_watch'_spec[OF rep aw xb]]) (use C in auto)
qed

section ‹3.3.10 ‹ms_solver_clean_all_watches››

text ‹Success condition of the loop, step by step on the intermediate states.›
fun clean_ok :: "cst ⇒ int list ⇒ bool" where
  "clean_ok cs [] = True"
| "clean_ok cs (d # ds) =
     (0 ≤ d ∧ nat d < length (cst.wl cs) ∧ (snd (cst.wl cs ! nat d) ⟶ cw_ok cs d) ∧ clean_ok (clean_step cs d) ds)"

lemma clean_ok_append: "clean_ok cs (xs @ ys) ⟷ clean_ok cs xs ∧ clean_ok (foldl clean_step cs xs) ys"
  by (induction xs arbitrary: cs) auto

lemma clean_step_sel:
  "nat d < length (cst.wl cs) ⟹ ar (clean_step cs d) = ar cs ∧ dirties (clean_step cs d) = dirties cs ∧
     length (cst.wl (clean_step cs d)) = length (cst.wl cs) ∧ failed (clean_step cs d) = failed cs ∧
     (∃W. clean_step cs d = cs⦇cst.wl := W⦈)"
  by (auto simp: clean_step_def clean_watch_eff_def intro: exI[of _ "cst.wl cs"])

lemma clean_fold_sel:
  "clean_ok cs ds ⟹ ar (foldl clean_step cs ds) = ar cs ∧ dirties (foldl clean_step cs ds) = dirties cs ∧
     length (cst.wl (foldl clean_step cs ds)) = length (cst.wl cs) ∧ failed (foldl clean_step cs ds) = failed cs ∧
     (∃W. foldl clean_step cs ds = cs⦇cst.wl := W⦈)"
proof (induction ds arbitrary: cs)
  case Nil then show ?case by (simp only: foldl_Nil) (intro conjI refl exI[of _ "cst.wl cs"]; simp)
next
  case (Cons d ds)
  then have d: "nat d < length (cst.wl cs)" and ok: "clean_ok (clean_step cs d) ds" by auto
  note S = clean_step_sel[OF d]
  obtain W where W: "clean_step cs d = cs⦇cst.wl := W⦈" using S by blast
  note IH = Cons.IH[OF ok]
  obtain W' where W': "foldl clean_step (clean_step cs d) ds = (clean_step cs d)⦇cst.wl := W'⦈"
    using IH by blast
  have e: "foldl clean_step cs (d # ds) = cs⦇cst.wl := W'⦈" using W' W by simp
  have lw: "length W' = length (cst.wl cs)" using arg_cong[OF W', of "λc. length (cst.wl c)"] IH S by simp
  show ?case unfolding e by (intro conjI exI[of _ W']) (simp_all add: lw)
qed

lemma bcp_ivec_read:
  assumes rep: "solver_rep s p cs" and k: "k < length (iget f cs)"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int k)) ∧
         sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int k))) =
           iget f cs ! k ∧
         unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p f))) = length (iget f cs)"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have cap: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)))"
    using int.rep_cap[OF ir[THEN conjunct1]] k by simp
  show ?thesis
    using int.rep_cell_valid[OF ir[THEN conjunct1] cap] int.rep_cell_val[OF ir[THEN conjunct1], of k]
          irange_sint[OF ir[THEN conjunct2] k] int.rep_len[OF ir[THEN conjunct1]] k by simp
qed

definition ca_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "ca_inv s p cs i u ⟷
     unat i ≤ length (dirties cs) ∧ clean_ok cs (take (unat i) (dirties cs)) ∧
     solver_rep u p (foldl clean_step cs (take (unat i) (dirties cs))) ∧ sstep s p {} u ∧
     wdata u (swl p) = wdata s (swl p)"

lemma ms_solver_clean_all_watches'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_solver_clean_all_watches' p ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else if clean_ok cs (dirties cs) then r = Result 1 ∧ solver_rep t p (clean_all_eff cs) ∧ sstep s p {} t
     else r = Result 0 ∧ Dead t p ∧ sstep s p {} t⦄"
proof (cases "failed cs")
  case True
  then show ?thesis
    unfolding ms_solver_clean_all_watches'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] bcp_failed_read[OF rep] by simp_all
next
  case False
  let ?ds = "dirties cs"
  have dr: "irange ?ds" using solver_rep_ivec_rep[OF rep, of IDirties] by simp
  show ?thesis
    unfolding ms_solver_clean_all_watches'_def
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] by simp
    subgoal using bcp_failed_read[OF rep] False by simp
    subgoal using bcp_failed_read[OF rep] False by simp
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ ca_inv s p cs i u) ∧
                    (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s p {} u ∧ ¬ clean_ok cs ?ds)" and
           R="measure (λ(i, u). length ?ds - unat i)"])
    subgoal premises P for i u
    proof -
      have inv: "ca_inv s p cs i u" using P(2) by simp
      let ?ci = "foldl clean_step cs (take (unat i) ?ds)"
      have il: "unat i ≤ length ?ds" and okp: "clean_ok cs (take (unat i) ?ds)" and ri: "solver_rep u p ?ci"
        and st: "sstep s p {} u" and wd: "wdata u (swl p) = wdata s (swl p)"
        using inv by (simp_all add: ca_inv_def)
      note FS = clean_fold_sel[OF okp]
      have sel: "ar ?ci = ar cs" "dirties ?ci = ?ds" "length (cst.wl ?ci) = length (cst.wl cs)" using FS by simp_all
      have wfi: "arena_wf (ar ?ci)" using wf sel by simp
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IDirties))) = length ?ds"
        using int.rep_len[OF solver_rep_ivec_rep[OF ri, of IDirties, THEN conjunct1]] sel by simp
      have lt: "unat i < length ?ds" using P(3) sz by (simp add: word_less_nat_alt)
      let ?d = "?ds ! unat i"
      have D: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p IDirties)) +⇩p int (unat i))) ∧
               sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p IDirties)) +⇩p int (unat i)))) = ?d"
        using bcp_ivec_read[OF ri, of "unat i" IDirties] sel lt by simp
      have db: "- (2^31) ≤ ?d" "?d < 2^31" using dr lt by (auto simp: irange_def)
      have i1: "unat (i + 1) = Suc (unat i)"
        using unat_suc_64[OF lt, of "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IDirties))"] sz by simp
      have tk: "take (unat (i + 1)) ?ds = take (unat i) ?ds @ [?d]"
        using i1 lt by (simp add: take_Suc_conv_app_nth)
      have M: "length ?ds - unat (i + 1) < length ?ds - unat i" using i1 lt by simp
      have split: "clean_ok cs ?ds ⟹ clean_ok ?ci [?d]"
      proof -
        assume ok: "clean_ok cs ?ds"
        have "?ds = take (unat i) ?ds @ [?d] @ drop (Suc (unat i)) ?ds" using lt by (simp add: id_take_nth_drop)
        then have "clean_ok cs (take (unat i) ?ds @ [?d] @ drop (Suc (unat i)) ?ds)" using ok by simp
        then show ?thesis by (simp add: clean_ok_append)
      qed
      let ?c = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''dirties_C'']))) +⇩p uint i)"
      have cv: "IS_VALID(32 word) u ?c" unfolding uint_nat using D by simp
      have lv: "sint (heap_w32 u ?c) = ?d" unfolding uint_nat using D by simp
      have sc: "SCAST(32 → 64) (heap_w32 u ?c) = (word_of_int ?d :: 64 word)" using lv by (simp add: scast_eq)
      have sc': "SCAST(32 signed → 64) (word_of_int ?d) = (word_of_int ?d :: 64 word)" by (rule scast_wi[OF db])
      have rt64: "0 ≤ ?d ⟹ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p)) ≤ (word_of_int ?d :: 64 word))
                    ⟷ length (cst.wl cs) ≤ nat ?d"
        using wl_size_read[OF ri] sel db by (simp add: word_le_nat_alt wi64_unat)
      show ?thesis
      proof (cases "0 ≤ ?d ∧ nat ?d < length (cst.wl cs)")
        case False
        have nok: "¬ clean_ok cs ?ds" using split False sel by auto
        show ?thesis
          supply bcp_solver_fail'_vcg[OF ri st, runs_to_vcg]
          apply runs_to_vcg
          using cv lv sc sc' rt64 False nok by (auto simp: not_le)
      next
        case True
        then obtain m where dm: "?d = int m" and ml: "m < length (cst.wl ?ci)" using sel
          by (metis nat_eq_iff nat_less_iff)
        have mb: "int m < 2^31" using db dm by simp
        have rtm: "¬ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p)) ≤ (word_of_int (int m) :: 64 word))"
          using rt64 True dm by simp
        have rtm': "¬ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p)) ≤ (word_of_nat m :: 64 word))"
          using rtm by simp
        note W = wl_read[OF ri ml, unfolded wd]
        have dnext: "foldl clean_step cs (take (unat (i + 1)) ?ds) = clean_step ?ci (int m)" using tk dm by simp
        have okn: "clean_ok ?ci [int m] ⟹ clean_ok cs (take (unat (i + 1)) ?ds)" using okp tk dm by (simp add: clean_ok_append)
        have i1l: "unat (i + 1) ≤ length ?ds" using i1 lt by simp
        show ?thesis
        proof (cases "snd (cst.wl ?ci ! m)")
          case False
          have cs_eq: "clean_step ?ci (int m) = ?ci" using False by (simp add: clean_step_def)
          have I: "ca_inv s p cs (i + 1) u"
            unfolding ca_inv_def using okn dnext cs_eq ri st wd i1l False ml by (simp add: clean_ok.simps)
          show ?thesis
            apply runs_to_vcg
            using cv lv sc sc' rtm rtm' W dm False I M by simp_all
        next
          case dt: True
          note CW = ms_solver_clean_watch'_vcg[OF ri wfi mb]
          have stepeq: "clean_watch_eff ?ci (nat (int m)) = clean_step ?ci (int m)" using dt by (simp add: clean_step_def)
          have I: "⋀t. cw_ok ?ci (int m) ⟹ solver_rep t p (clean_watch_eff ?ci (nat (int m))) ⟹ sstep u p {} t ⟹
                      wdata t (swl p) = wdata u (swl p) ⟹ ca_inv s p cs (i + 1) t"
            unfolding ca_inv_def using okn stepeq dnext bcp_sstep_trans[OF st] i1l ml dt wd
            by (simp add: clean_ok.simps)
          have F: "¬ cw_ok ?ci (int m) ⟹ ¬ clean_ok cs ?ds" using split dm dt by auto
          have dz: "MsWatchList_C.dirty_C (heap_MsWatchList_C u (wdata s (swl p) +⇩p int m)) ≠ 0" using W(4) dt by simp
          show ?thesis
            apply runs_to_vcg
            apply (simp_all add: cv lv sc sc' rtm rtm' W dm dt dz)
            apply (rule CW)
            subgoal for t
              apply runs_to_vcg
              using I[of t] M by simp_all
            subgoal for t
              apply runs_to_vcg
              using F bcp_sstep_trans[OF st] by simp_all
            done
        qed
      qed
    qed
    subgoal premises P for i u
    proof -
      have inv: "ca_inv s p cs i u" using P(2) by simp
      let ?ci = "foldl clean_step cs (take (unat i) ?ds)"
      have il: "unat i ≤ length ?ds" and okp: "clean_ok cs (take (unat i) ?ds)" and ri: "solver_rep u p ?ci"
        and st: "sstep s p {} u"
        using inv by (simp_all add: ca_inv_def)
      note FS = clean_fold_sel[OF okp]
      have sel: "dirties ?ci = ?ds" using FS by simp_all
      have ie: "unat i = length ?ds"
        using P(3) bcp_ivec_read[OF ri, of 0 IDirties] il int.rep_len[OF solver_rep_ivec_rep[OF ri, of IDirties, THEN conjunct1]] sel
        by (simp add: word_less_nat_alt)
      have ok: "clean_ok cs ?ds" and ci: "?ci = foldl clean_step cs ?ds" using okp ie by simp_all
      note SW = solver_rep_ivec_size_write[OF ri, of IDirties 0, simplified]
      have e: "iupd IDirties (take 0) ?ci = clean_all_eff cs" using ci by (simp add: clean_all_eff_def)
      show ?thesis
        apply simp
        apply runs_to_vcg
        using SW e ok bcp_sstep_trans[OF st] False by auto
    qed
    subgoal using False by simp
    subgoal by simp
    subgoal using rep False by (simp add: ca_inv_def)
    done
qed

lemma clean_ok_wf:
  assumes "solver_wf cs" "∀x∈set ds. 0 ≤ x ∧ x < 2 * int (nv cs)"
  shows "clean_ok cs ds"
  using assms
proof (induction ds arbitrary: cs)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have d: "0 ≤ d" "nat d < 2 * nv cs" using Cons.prems(2) by auto
  have lw: "length (cst.wl cs) = 2 * nv cs" using solver_wfD(1)[OF Cons.prems(1)] by (simp add: W0_def)
  note CF = clean_fold[OF Cons.prems(1), of "[d]"]
  have dl: "d < 2 * int (nv cs)" using Cons.prems(2) by simp
  have wf1: "solver_wf (clean_step cs d)" using CF d dl by simp
  obtain W where W: "clean_step cs d = cs⦇cst.wl := W⦈" using CF d dl by auto
  have nv1: "nv (clean_step cs d) = nv cs" using W by simp
  have "clean_ok (clean_step cs d) ds" using Cons.IH[OF wf1] Cons.prems(2) nv1 by simp
  then show ?case using d lw clean_watch_wf_cor(1)[OF Cons.prems(1) d] by simp
qed

text ‹Corollary: under ‹solver_wf› cleaning succeeds and yields ‹solver_wf›,
  no dirty list, empty ‹dirties› and the same abstraction.›
corollary ms_solver_clean_all_watches'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
  shows "ms_solver_clean_all_watches' p ∙ s ⦃λr t. r = Result 1 ∧ solver_rep t p (clean_all_eff cs) ∧
            solver_wf (clean_all_eff cs) ∧ dirties (clean_all_eff cs) = [] ∧ α (clean_all_eff cs) = α cs ∧
            sstep s p {} t⦄"
proof -
  note w = solver_wfD[OF wf]
  have aw: "arena_wf (ar cs)" using w(6) by (simp add: W5_def)
  have nf: "¬ failed cs" using w(1) by (simp add: W0_def)
  have ok: "clean_ok cs (dirties cs)" by (rule clean_ok_wf[OF wf]) (use w(1) in ‹simp add: W0_def›)
  note C = clean_all_wf[OF wf]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_clean_all_watches'_spec[OF rep aw]]) (use nf ok C in auto)
qed

section ‹3.3.3 ‹clause_watches››

lemma lframe_heap_w64_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_w64 s) p = heap_w64 s p) ⟹ lframe (ptr_span v) s (heap_w64_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_w8_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_w8 s) p = heap_w8 s p) ⟹ lframe (ptr_span v) s (heap_w8_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_MsLbool_C_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_MsLbool_C s) p = heap_MsLbool_C s p) ⟹ lframe (ptr_span v) s (heap_MsLbool_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma solver_fail'_vcg0:
  "solver_rep s p cs ⟹ (⋀t. Dead t p ⟹ sfp t p = sfp s p ⟹ lframe (ptr_span p) s t ⟹ Q (Result 0) t) ⟹
   solver_fail' p ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF solver_fail'_spec]) auto

lemma lit_neg_range: "0 ≤ l ⟹ l < 2^31 ⟹ 0 ≤ lit_neg l ∧ lit_neg l < 2^31"
  by (auto simp: lit_neg_def elim!: oddE)

lemma scast_xor_lit:
  assumes "0 ≤ l" "l < 2^31"
  shows "SCAST(32 signed → 64) (word_of_int l XOR 1) = (of_nat (nat (lit_neg l)) :: 64 word)"
proof -
  have s: "sint (word_of_int l XOR 1 :: 32 signed word) = lit_neg l"
    using sint_xor_1[of "word_of_int l"] sint_word_of_int_32[of l] assms by simp
  have "SCAST(32 signed → 64) (word_of_int l XOR 1) = (word_of_int (lit_neg l) :: 64 word)"
    by (metis s scast_eq)
  then show ?thesis using lit_neg_range[OF assms] by (simp add: of_nat_nat)
qed

lemma unat_of_nat_lit: "0 ≤ l ⟹ l < 2^31 ⟹ unat (of_nat (nat (lit_neg l)) :: 64 word) = nat (lit_neg l)"
  using lit_neg_range[of l] wi64_unat[of "lit_neg l"] by (simp add: of_nat_nat)

text ‹Success condition of ‹clause_watches›.›
definition cwt_ok :: "cst ⇒ 32 word ⇒ bool" where
  "cwt_ok cs r ⟷ ¬ failed cs ∧ r ∈ arefs (ar cs) ∧ 2 ≤ length (clits cs r) ∧
     0 ≤ clits cs r ! 0 ∧ 0 ≤ clits cs r ! 1 ∧
     nat (clits cs r ! 0) < length (cst.wl cs) ∧ nat (clits cs r ! 1) < length (cst.wl cs) ∧
     nat (lit_neg (clits cs r ! 0)) < length (cst.wl cs) ∧ nat (lit_neg (clits cs r ! 1)) < length (cst.wl cs)"

definition cwt_post :: "lifted_globals ⇒ 32 word ⇒ 64 word ptr ⇒ 64 word ptr ⇒ cst ⇒ lifted_globals" where
  "cwt_post s r a b cs =
     heap_w64_update (λh. h(a := of_nat (nat (lit_neg (clits cs r ! 0))), b := of_nat (nat (lit_neg (clits cs r ! 1))))) s"

lemma lframe_heap_w64_upd2:
  "(⋀q. q ≠ a ⟹ q ≠ b ⟹ f (heap_w64 s) q = heap_w64 s q) ⟹ lframe (ptr_span a ∪ ptr_span b) s (heap_w64_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ a] ptr_span_disj_neq[of _ b]
  by (auto simp: Int_Un_distrib)

lemma sw1: "- 2147483648 ≤ l ⟹ l ≤ 2147483647 ⟹ SCAST(32 → 64) (word_of_int l :: 32 word) = (word_of_int l :: 64 word)"
  by (metis scast_eq sint_woi)

lemma sw2: "- 2147483648 ≤ l ⟹ l ≤ 2147483647 ⟹ SCAST(32 → 32 signed) (word_of_int l :: 32 word) = (word_of_int l :: 32 signed word)"
  by (metis scast_eq sint_woi)

lemma ms_clause_watches'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
    and va: "IS_VALID(64 word) s a" and vb: "IS_VALID(64 word) s b"
    and da: "ptr_span a ∩ sfp s p = {}" and db: "ptr_span b ∩ sfp s p = {}" and dab: "ptr_span a ∩ ptr_span b = {}"
  shows "clause_watches' p r a b ∙ s ⦃λres t.
     if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s r a b cs
     else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s t⦄"
proof -
  let ?L = "clits cs r"
  note G = clause_get(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have lfs: "⋀t. lframe (ptr_span p) s t ⟹ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s t"
    by (erule lframe_mono) blast
  show ?thesis
  proof (cases "r ∈ arefs (ar cs)")
    case False
    have nok: "¬ cwt_ok cs r" using False by (simp add: cwt_ok_def)
    show ?thesis
      unfolding clause_watches'_def
      supply solver_fail'_vcg0[OF rep, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all add: vs G False)
      apply runs_to_vcg
      using nok lfs by simp_all
  next
    case rin: True
    note C = clause_ptr[OF rep wf rin] and CC = clause_cells[OF clause_ptr(1)[OF rep wf rin]]
    let ?c = "cpt s (sar p) (ar cs) r"
    have szL: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c))) = length ?L"
      using CC(1) by (simp add: clits_def)
    show ?thesis
    proof (cases "failed cs ∨ length ?L < 2")
      case True
      have nok: "¬ cwt_ok cs r" using True by (auto simp: cwt_ok_def)
      have sz2: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c)) < 2) = (length ?L < 2)"
        using szL by (simp add: word_less_nat_alt)
      show ?thesis
        unfolding clause_watches'_def
        supply solver_fail'_vcg0[OF rep, runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using C(2,3) sz2 fr True nok lfs by simp_all
    next
      case False
      then have nf: "¬ failed cs" and l2: "2 ≤ length ?L" by auto
      have sz: "¬ MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c)) < 2"
        using szL l2 by (simp add: word_less_nat_alt)
      have l0: "0 < length (c_lits (cl cs r))" and l1: "1 < length (c_lits (cl cs r))"
        using l2 unfolding clits_def by linarith+
      let ?cA = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c)))"
      let ?cB = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c)) +⇩p 1)"
      have v0: "IS_VALID(32 word) s ?cA" and h0: "heap_w32 s ?cA = word_of_int (?L ! 0)"
        using CC(2)[OF l0] CC(3)[OF l0] by (simp_all add: clits_def)
      have v1: "IS_VALID(32 word) s ?cB" and h1: "heap_w32 s ?cB = word_of_int (?L ! Suc 0)"
        using CC(2)[OF l1] CC(3)[OF l1] by (simp_all add: clits_def)
      have rg: "- 2147483648 ≤ ?L ! 0" "?L ! 0 ≤ 2147483647" "- 2147483648 ≤ ?L ! Suc 0" "?L ! Suc 0 ≤ 2147483647"
        using CC(4)[OF l0] CC(4)[OF l1] by (simp_all add: clits_def)
      have rg': "?L ! 0 < 2^31" "?L ! Suc 0 < 2^31" using rg by simp_all
      have s0: "sint (word_of_int (?L ! 0) :: 32 word) = ?L ! 0" and s1: "sint (word_of_int (?L ! Suc 0) :: 32 word) = ?L ! Suc 0"
        using sint_woi rg by blast+
      note w0 = sw1[OF rg(1,2)] sw2[OF rg(1,2)] and w1 = sw1[OF rg(3,4)] sw2[OF rg(3,4)]
      have cmp: "⋀w. (MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p)) ≤ w) ⟷ length (cst.wl cs) ≤ unat w"
        using wl_size_read[OF rep] by (simp add: word_le_nat_alt)
      have u64: "⋀l. ¬ l < 0 ⟹ l < 2147483648 ⟹ unat (word_of_int l :: 64 word) = nat l" by (simp add: wi64_unat)
      have sc: "⋀l. ¬ l < 0 ⟹ l < 2147483648 ⟹ SCAST(32 signed → 64) (word_of_int l :: 32 signed word) = (word_of_int l :: 64 word)"
        by (simp add: scast_wi)
      have rgN: "?L ! 0 < 2147483648" "?L ! Suc 0 < 2147483648" using rg by simp_all
      show ?thesis
      proof (cases "?L ! 0 < 0 ∨ ?L ! Suc 0 < 0 ∨ length (cst.wl cs) ≤ nat (?L ! 0) ∨ length (cst.wl cs) ≤ nat (?L ! Suc 0)")
        case True
        have nok: "¬ cwt_ok cs r" using True by (auto simp: cwt_ok_def)
        show ?thesis
          unfolding clause_watches'_def
          supply solver_fail'_vcg0[OF rep, runs_to_vcg]
          apply runs_to_vcg
          apply (simp_all add: vs G rin)
          apply runs_to_vcg
          apply (simp_all add: C(2,3) sz v0 v1 h0 h1 s0 s1 w0 w1 fr nf)
          apply (simp_all add: cmp u64 rgN sc va vb)
          using True nok lfs by (simp_all add: not_le)
      next
        case ok1: False
        then have p0: "0 ≤ ?L ! 0" "nat (?L ! 0) < length (cst.wl cs)" and q0: "0 ≤ ?L ! Suc 0" "nat (?L ! Suc 0) < length (cst.wl cs)" by auto
        have x0: "SCAST(32 signed → 64) (word_of_int (?L ! 0) XOR 1) = (of_nat (nat (lit_neg (?L ! 0))) :: 64 word)"
          by (rule scast_xor_lit[OF p0(1) rg'(1)])
        have x1: "SCAST(32 signed → 64) (word_of_int (?L ! Suc 0) XOR 1) = (of_nat (nat (lit_neg (?L ! Suc 0))) :: 64 word)"
          by (rule scast_xor_lit[OF q0(1) rg'(2)])
        let ?s2 = "cwt_post s r a b cs"
        have f12: "lframe (ptr_span a ∪ ptr_span b) s ?s2" unfolding cwt_post_def by (rule lframe_heap_w64_upd2) simp
        have dab': "(ptr_span a ∪ ptr_span b) ∩ sfp s p = {}" using da db by blast
        note R2 = solver_rep_frame[OF rep f12 dab']
        have lfs2: "⋀t. lframe (ptr_span p) ?s2 t ⟹ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s t"
          using lframe_trans[OF f12] by (metis (no_types, lifting) Un_commute lframe_mono sup.cobounded1 sup_assoc)
        have spn: "ptr_span (swl p) ∩ (ptr_span a ∪ ptr_span b) = {}"
          using dab' field_lvalue_ptr_span_root_contained[where 'b="MsWatchListVec_C" and p=p and f="[''watches_C'']"]
                span_sfp[of p s] by auto
        have hw: "heap_MsWatchListVec_C ?s2 (swl p) = heap_MsWatchListVec_C s (swl p)"
          by (rule heap_MsWatchListVec_C_lframe[OF f12 spn])
        have ab: "a ≠ b" using ptr_span_disj_neq[OF dab] .
        have ha: "heap_w64 ?s2 a = of_nat (nat (lit_neg (?L ! 0)))" and hb: "heap_w64 ?s2 b = of_nat (nat (lit_neg (?L ! Suc 0)))"
          using ab by (simp_all add: cwt_post_def)
        have u0: "unat (of_nat (nat (lit_neg (?L ! 0))) :: 64 word) = nat (lit_neg (?L ! 0))" by (rule unat_of_nat_lit[OF p0(1) rg'(1)])
        have u1: "unat (of_nat (nat (lit_neg (?L ! Suc 0))) :: 64 word) = nat (lit_neg (?L ! Suc 0))" by (rule unat_of_nat_lit[OF q0(1) rg'(2)])
        have post_eq: "heap_w64_update ((λh. h(b := of_nat (nat (lit_neg (?L ! Suc 0))))) ∘ (λh. h(a := of_nat (nat (lit_neg (?L ! 0)))))) s = ?s2"
          by (simp add: cwt_post_def comp_def)
        have ok_eq: "cwt_ok cs r ⟷ nat (lit_neg (?L ! 0)) < length (cst.wl cs) ∧ nat (lit_neg (?L ! Suc 0)) < length (cst.wl cs)"
          using nf rin l2 p0 q0 by (simp add: cwt_ok_def)
        show ?thesis
          unfolding clause_watches'_def
          supply solver_fail'_vcg0[OF rep, runs_to_vcg] solver_fail'_vcg0[OF R2[THEN conjunct1], runs_to_vcg]
          apply runs_to_vcg
          apply (simp_all add: vs G rin)
          apply runs_to_vcg
          apply (simp_all add: C(2,3) sz v0 v1 h0 h1 s0 s1 w0 w1 fr nf)
          apply (simp_all add: cmp u64 rgN sc p0 q0 va vb x0 x1 ab post_eq)
          apply (simp_all add: hw ha hb u0 u1 ok_eq)
          apply (all ‹(rule solver_fail'_vcg0[OF R2[THEN conjunct1]])?›)
          using R2 lfs2 ok_eq apply simp_all
          using lfs p0 q0 by auto
      qed
    qed
  qed
qed

section ‹3.3.4 ‹ms_solver_attach_clause›: the size increments are not ‹PTR_VALID››

text ‹Finding (attach).  AutoCorres2 renders ‹++lists[a].entries.size› and
  ‹++lists[b].entries.size› (‹minisat_bcp.c:54-55›) as
  ‹guard (λs. IS_VALID(64 word) s (PTR(64 word) &(lists +⇩p k→[''entries_C'', ''size_C''])))›
  followed by a ‹heap_w64› update.  ‹PTR_VALID› only holds for roots and for
  paths of ‹addressable_fields›, and ‹MsWatcherVec_C.size_C› is not among them
  (Core_Abs.thy).  The path from a root ‹MsWatchList› cell to its
  ‹entries.size› is therefore not addressable, so this guard fails in every
  state whose watch-list cells are roots (which ‹wl_rep› requires): the success
  path of ‹ms_solver_attach_clause'› cannot satisfy any ‹runs_to› post-condition.
  The lemmas below check the two facts the argument rests on.  A fix needs a
  change outside this theory: either ‹MsWatcherVec_C.size_C› in
  ‹addressable_fields›, or the C code writing through a pointer
  (‹MsWatcherVec *e = &lists[a].entries; e->data[e->size++] = first;›), as
  ‹list->entries.size = j› in ‹ms_solver_clean_watch› already does (it is
  rendered as a ‹heap_MsWatchList_C_map› update).›

lemma watcher_vec_size_not_addressable:
  "¬ addressable_field (typ_uinfo_t TYPE(MsWatcherVec_C)) [''size_C''] (typ_uinfo_t TYPE(64 word))"
  by (simp add: addressable_field_exec)

lemma watch_list_entries_size_not_addressable:
  "¬ addressable_field (typ_uinfo_t TYPE(MsWatchList_C)) [''entries_C'', ''size_C''] (typ_uinfo_t TYPE(64 word))"
  by (simp add: addressable_field_exec)

section ‹3.3.1 ‹watch_index››

definition wfind :: "32 word ⇒ watcher list ⇒ nat" where
  "wfind r ws = length (takeWhile (λw. wref w ≠ r) ws)"

lemma wfind_eq:
  assumes "⋀k. k < n ⟹ k < length ws ⟹ wref (ws ! k) ≠ r" and "n < length ws ⟹ wref (ws ! n) = r" and "n ≤ length ws"
  shows "wfind r ws = n"
  unfolding wfind_def using takeWhile_eq_take_P_nth[of n ws "λw. wref w ≠ r"] assms by simp

lemma watch_index'_spec:
  assumes rep: "solver_rep s p cs" and x: "x < length (cst.wl cs)"
  shows "watch_index' (wdata s (swl p) +⇩p int x) r ∙ s ⦃λres t. t = s ∧ res = Result (of_nat (wfind r (fst (cst.wl cs ! x))))⦄"
proof -
  let ?ws = "fst (cst.wl cs ! x)"
  let ?E = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) x))"
  note R = wl_read[OF rep x]
  have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) x)))" using R(3) by simp
  show ?thesis
    unfolding watch_index'_def
    apply runs_to_vcg
    subgoal using R(1) by simp
    apply (simp only: R(2))
    apply (rule runs_to_whileLoop_exn'[where
           I="λres u. u = s ∧ (∀i. res = Result i ⟶ unat i ≤ length ?ws ∧ (∀k<unat i. wref (?ws ! k) ≠ r)) ∧
                    (∀e. res = Exn e ⟶ unat e < length ?ws ∧ wref (?ws ! unat e) = r ∧ (∀k<unat e. wref (?ws ! k) ≠ r))"
           and R="measure (λ(i, u). length ?ws - unat i)"])
    subgoal premises P for i u
    proof -
      have u: "u = s" and il: "∀k<unat i. wref (?ws ! k) ≠ r" using P(1) by simp_all
      have lt: "unat i < length ?ws" using P(2) R(3) u by (simp add: wl_entries_heap word_less_nat_alt)
      have cv: "IS_VALID(MsWatcher_C) s (?E +⇩p uint i)" unfolding uint_nat by (rule R(6)[OF lt])
      have rd: "MsWatcher_C.reference_C (heap_MsWatcher_C s (?E +⇩p uint i)) = wref (?ws ! unat i)"
        unfolding uint_nat using R(7)[OF lt] by (simp add: wenc_def)
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt szb])
      show ?thesis
        unfolding u
        apply runs_to_vcg
        using cv rd lt il i1 less_Suc_eq by auto
    qed
    subgoal premises P for i u
    proof -
      have u: "u = s" and il: "unat i ≤ length ?ws" "∀k<unat i. wref (?ws ! k) ≠ r" using P(1) by simp_all
      have ge: "unat i = length ?ws" using P(2) R(3) u il(1) by (simp add: wl_entries_heap word_less_nat_alt)
      have wf: "wfind r ?ws = length ?ws" by (rule wfind_eq) (use il ge in auto)
      show ?thesis
        unfolding u
        apply simp
        apply runs_to_vcg
        using wf R(3) by (simp add: wl_entries_heap) (metis word_unat.Rep_inverse)
    qed
    subgoal premises P for e u
    proof -
      have u: "u = s" and e: "unat e < length ?ws" "wref (?ws ! unat e) = r" "∀k<unat e. wref (?ws ! k) ≠ r"
        using P(1) by simp_all
      have wf: "wfind r ?ws = unat e" by (rule wfind_eq) (use e in auto)
      show ?thesis using u wf by simp
    qed
    subgoal by simp
    subgoal by simp
    done
qed

section ‹3.3.2 ‹watch_remove››

definition wremove :: "32 word ⇒ watcher list ⇒ watcher list" where
  "wremove r ws = take (wfind r ws) ws @ drop (Suc (wfind r ws)) ws"

lemma wfind_le: "wfind r ws ≤ length ws"
  unfolding wfind_def by (induction ws) auto

definition wr_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ nat ⇒ nat ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "wr_inv s p cs x k E i u ⟷
     (∃ws'. solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', snd (cst.wl cs ! x))]⦈) ∧ sstep s p {} u ∧
        length ws' = length (fst (cst.wl cs ! x)) ∧ k ≤ unat i ∧ unat i < length (fst (cst.wl cs ! x)) ∧
        take (unat i) ws' = take k (fst (cst.wl cs ! x)) @ take (unat i - k) (drop (Suc k) (fst (cst.wl cs ! x))) ∧
        drop (unat i) ws' = drop (unat i) (fst (cst.wl cs ! x)) ∧
        wdata u (swl p) = wdata s (swl p) ∧ MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) x)) = E)"

lemma wr_step:
  assumes inv: "wr_inv s p cs x k E i u" and xl: "x < length (cst.wl cs)"
    and lt: "Suc (unat i) < length (fst (cst.wl cs ! x))"
  shows "IS_VALID(MsWatcher_C) u (E +⇩p int (unat i)) ∧ IS_VALID(MsWatcher_C) u (E +⇩p int (Suc (unat i))) ∧
         wr_inv s p cs x k E (i + 1) (heap_MsWatcher_C_map (E +⇩p int (unat i)) (λ_. heap_MsWatcher_C u (E +⇩p int (Suc (unat i)))) u) ∧
         unat (i + 1) = Suc (unat i)"
proof -
  let ?ws = "fst (cst.wl cs ! x)" and ?b = "snd (cst.wl cs ! x)"
  obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈)" and st: "sstep s p {} u"
    and l: "length ws' = length ?ws" and ki: "k ≤ unat i"
    and tk: "take (unat i) ws' = take k ?ws @ take (unat i - k) (drop (Suc k) ?ws)"
    and dr: "drop (unat i) ws' = drop (unat i) ?ws"
    and wd: "wdata u (swl p) = wdata s (swl p)" and E: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) x)) = E"
    using inv unfolding wr_inv_def by auto
  let ?cs = "cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈"
  have xl': "x < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! x = (ws', ?b)" using xl by simp_all
  note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd E]
  have ilt: "unat i < length ws'" and i1lt: "Suc (unat i) < length ws'" using lt l by simp_all
  have w1: "ws' ! Suc (unat i) = ?ws ! Suc (unat i)"
    using arg_cong[OF dr, of "λl. l ! 1"] i1lt lt by simp
  have wr: "wrange [ws' ! Suc (unat i)]" using R(5) i1lt by (auto simp: wrange_def)
  note CW = solver_rep_wl_cell_write[OF r xl', of "unat i" "heap_MsWatcher_C u (E +⇩p int (Suc (unat i)))", unfolded wx fst_conv snd_conv wd E]
  have y: "heap_MsWatcher_C u (E +⇩p int (Suc (unat i))) = wenc (ws' ! Suc (unat i))" using R(7)[OF i1lt] .
  let ?t = "heap_MsWatcher_C_map (E +⇩p int (unat i)) (λ_. heap_MsWatcher_C u (E +⇩p int (Suc (unat i)))) u"
  have cw: "IS_VALID(MsWatcher_C) u (E +⇩p int (unat i)) ∧
       solver_rep ?t p (?cs⦇cst.wl := (cst.wl ?cs)[x := (ws'[unat i := ws' ! Suc (unat i)], ?b)]⦈) ∧
       sstep u p {} ?t ∧ wdata ?t (swl p) = wdata u (swl p) ∧ heap_MsWatcherVec_C ?t = heap_MsWatcherVec_C u"
    using CW[OF ilt] y wdec_wenc[OF wr] wd by simp
  have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)))"
    using R(3) l by simp
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF _ szb]) (use lt in simp)
  have dk: "drop (Suc k) ?ws ! (unat i - k) = ?ws ! Suc (unat i)" using ki lt by simp
  have tki: "take (unat i - k) (drop (Suc k) ?ws) @ [?ws ! Suc (unat i)] = take (Suc (unat i) - k) (drop (Suc k) ?ws)"
    using ki lt dk by (simp add: Suc_diff_le take_Suc_conv_app_nth)
  show ?thesis
    unfolding wr_inv_def
  proof (intro conjI exI[of _ "ws'[unat i := ws' ! Suc (unat i)]"])
    show "IS_VALID(MsWatcher_C) u (E +⇩p int (unat i))" using cw by simp
    show "IS_VALID(MsWatcher_C) u (E +⇩p int (Suc (unat i)))" using R(6)[OF i1lt] .
    show "solver_rep ?t p (cs⦇cst.wl := (cst.wl cs)[x := (ws'[unat i := ws' ! Suc (unat i)], ?b)]⦈)" using cw by simp
    show "sstep s p {} ?t" using bcp_sstep_trans[OF st] cw by blast
    show "length (ws'[unat i := ws' ! Suc (unat i)]) = length ?ws" using l by simp
    show "k ≤ unat (i + 1)" using i1 ki by simp
    show "unat (i + 1) < length ?ws" using i1 lt by simp
    show "take (unat (i + 1)) (ws'[unat i := ws' ! Suc (unat i)]) =
          take k ?ws @ take (unat (i + 1) - k) (drop (Suc k) ?ws)"
      using i1 tk ilt w1 tki by (simp add: take_Suc_conv_app_nth take_update_cancel)
    show "drop (unat (i + 1)) (ws'[unat i := ws' ! Suc (unat i)]) = drop (unat (i + 1)) ?ws"
      using i1 arg_cong[OF dr, of "drop 1"] by simp
    show "wdata ?t (swl p) = wdata s (swl p)" using cw wd by simp
    show "MsWatcherVec_C.data_C (heap_MsWatcherVec_C ?t (ent s (swl p) x)) = E" using cw E by simp
    show "unat (i + 1) = Suc (unat i)" by (rule i1)
  qed
qed

lemma watch_index'_vcg:
  "solver_rep s p cs ⟹ x < length (cst.wl cs) ⟹ Q (Result (of_nat (wfind r (fst (cst.wl cs ! x))))) s ⟹
   watch_index' (wdata s (swl p) +⇩p int x) r ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF watch_index'_spec]) auto

lemma watch_remove'_spec:
  assumes rep: "solver_rep s p cs" and x: "x < length (cst.wl cs)"
  shows "watch_remove' (wdata s (swl p) +⇩p int x) r ∙ s ⦃λres t.
     if wfind r (fst (cst.wl cs ! x)) = length (fst (cst.wl cs ! x)) then res = Result 0 ∧ t = s
     else res = Result 1 ∧ sstep s p {} t ∧
          solver_rep t p (cs⦇cst.wl := (cst.wl cs)[x := (wremove r (fst (cst.wl cs ! x)), snd (cst.wl cs ! x))]⦈)⦄"
proof -
  let ?ws = "fst (cst.wl cs ! x)" and ?b = "snd (cst.wl cs ! x)" and ?k = "wfind r (fst (cst.wl cs ! x))"
  let ?E = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) x))"
  note R = wl_read[OF rep x]
  have kl: "?k ≤ length ?ws" by (rule wfind_le)
  have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) x)))" using R(3) by simp
  have lb: "length ?ws < 2^64" using R(3) unat_lt2p[of "MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) x))"] by simp
  have uk: "unat (of_nat ?k :: 64 word) = ?k" using kl lb by (simp add: unat_of_nat_eq)
  have keq: "((of_nat ?k :: 64 word) = MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) x))) ⟷ ?k = length ?ws"
    using uk R(3) by (metis word_unat.Rep_inverse)
  show ?thesis
  proof (cases "?k = length ?ws")
    case True
    show ?thesis
      unfolding watch_remove'_def
      supply watch_index'_vcg[OF rep x, runs_to_vcg]
      apply runs_to_vcg
      using R(1,2) keq True by simp_all
  next
    case False
    then have klt: "?k < length ?ws" using kl by simp
    have init: "wr_inv s p cs x ?k ?E (of_nat ?k) s"
      unfolding wr_inv_def using rep uk klt by (intro exI[of _ ?ws]) simp
    show ?thesis
      unfolding watch_remove'_def
      supply watch_index'_vcg[OF rep x, runs_to_vcg]
      apply runs_to_vcg
      subgoal using R(1) by simp
      apply (simp add: R(2) keq False)
      apply (rule runs_to_whileLoop_res'[where I="λi u. wr_inv s p cs x ?k ?E i u" and
               R="measure (λ(i, u). length ?ws - unat i)"])
      subgoal by simp
      subgoal using init by simp
      subgoal premises P for i u
      proof -
        obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈)" and st: "sstep s p {} u"
          and l: "length ws' = length ?ws" and ki: "?k ≤ unat i" and il: "unat i < length ?ws"
          and tk: "take (unat i) ws' = take ?k ?ws @ take (unat i - ?k) (drop (Suc ?k) ?ws)"
          and wd: "wdata u (swl p) = wdata s (swl p)"
          using P(3) unfolding wr_inv_def by auto
        let ?cs = "cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈"
        have xl': "x < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! x = (ws', ?b)" using x by simp_all
        note R1 = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd]
        have szu: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)))" using R1(3) l by simp
        have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF il szu])
        have ie: "Suc (unat i) = length ?ws" using P(2) R1(3) l i1 il by (simp add: wl_entries_heap word_less_nat_alt)
        have wnz: "MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)) ≠ 0"
          using R1(3) l ie by (metis Zero_not_Suc unat_0)
        have n1: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)) - 1) = unat i"
          using unat_minus_one[OF wnz] R1(3) l ie by simp
        have nl: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)) - 1) ≤ length (fst (cst.wl ?cs ! x))"
          using n1 il l wx by simp
        note SW = solver_rep_wl_size_write[OF r xl', of "λa. a - 1", unfolded wd, OF nl]
        have wr: "take (unat i) ws' = wremove r ?ws"
          using tk ie klt by (simp add: wremove_def)
        show ?thesis
          apply simp
          apply runs_to_vcg
          using SW n1 wr wx bcp_sstep_trans[OF st] False by simp_all
      qed
      subgoal premises P for i u
      proof -
        obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈)"
          and l: "length ws' = length ?ws" and il: "unat i < length ?ws"
          and wd: "wdata u (swl p) = wdata s (swl p)"
          using P(3) unfolding wr_inv_def by auto
        let ?cs = "cs⦇cst.wl := (cst.wl cs)[x := (ws', ?b)]⦈"
        have xl': "x < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! x = (ws', ?b)" using x by simp_all
        note R1 = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd]
        have szu: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) x)))" using R1(3) l by simp
        have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF il szu])
        have lt: "Suc (unat i) < length ?ws" using P(2) R1(3) l i1 by (simp add: wl_entries_heap word_less_nat_alt)
        note S = wr_step[OF P(3) x lt]
        have S': "IS_VALID(MsWatcher_C) u (?E +⇩p uint i) ∧ IS_VALID(MsWatcher_C) u (?E +⇩p uint (i + 1)) ∧
            wr_inv s p cs x ?k ?E (i + 1) (heap_MsWatcher_C_map (?E +⇩p uint i) (λ_. heap_MsWatcher_C u (?E +⇩p uint (i + 1))) u)"
          unfolding uint_nat i1 using S by simp
        have M: "length ?ws - unat (i + 1) < length ?ws - unat i" using i1 lt by simp
        show ?thesis
          apply runs_to_vcg
          using S' M by (simp_all add: wl_entries_heap)
      qed
      done
  qed
qed

end
