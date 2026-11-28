(* Layer 3 (continued): C-level specifications of ms_solver_attach_clause,
   ms_solver_detach_clause, ms_solver_locked, ms_solver_satisfied and
   ms_solver_remove_clause (c/minisat_bcp.c) over the AutoCorres2 abstraction.
   Success post-states represent the pure effects of BCP_Steps.thy
   (attach_eff, detach_eff, remove_eff); failure paths end in Dead. *)
theory BCP2
  imports BCP Assign2
begin

section ‹Address-taken ‹size_t› locals›

lemma w64_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(64 word) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_w64.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_w64.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_w64_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_w64_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_w64.stack_ptr_acquire_def)
qed

lemma w64_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(64 word) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_w64.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_w64_update (λh. h(p := ZERO(64 word))) u"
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(64 word))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(64 word))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(64 word)"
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
  have e2: "heap_w64.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_w64.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma w64_stack_wrapY:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(64 word) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(64 word) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_w64.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_w64.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w64.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_w64.stack_ptr_release 1 ptr t) ∧ R r (heap_w64.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w64.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w64_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(64 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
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
    let ?t3 = "heap_w64.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w64_stack_release_local[OF al tyt])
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

section ‹‹clause_watches› keeps the heap typing›

lemma clause_watches'_typing: "clause_watches' p r a b ∙ s ?⦃λ_ t. heap_typing t = heap_typing s⦄"
  unfolding clause_watches'_def solver_fail'_def
  by runs_to_vcg

section ‹Watch lists: frames of one entry vector›

lemma swl_span: "ptr_span (swl p) ⊆ ptr_span p"
  using field_lvalue_ptr_span_root_contained[where 'b="MsWatchListVec_C" and p=p and f="[''watches_C'']"]
  by simp

lemma sar_span: "ptr_span (sar p) ⊆ ptr_span p"
  using field_lvalue_ptr_span_root_contained[where 'b="MsArena_C" and p=p and f="[''arena_C'']"]
  by simp

lemma cpt_heap_eq: "heap_MsArena_C t a = heap_MsArena_C s a ⟹ cpt t a A r = cpt s a A r"
  by (simp add: cpt_def)

text ‹The other list cells and the list-vector struct lie outside the
  footprint of entry vector ‹i› and are typed.›
lemma wl_entry_outside:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "⋀j. j < length (cst.wl cs) ⟹ j ≠ i ⟹
           ptr_span (wdata s (swl p) +⇩p int j) ∩ watcher.fp s (ent s (swl p) i) = {} ∧
           (∀x∈ptr_span (wdata s (swl p) +⇩p int j). fst (heap_typing s x))"
    and "ptr_span p ∩ watcher.fp s (ent s (swl p) i) = {}"
    and "∀x∈ptr_span p. fst (heap_typing s x)"
proof -
  let ?w = "swl p"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s ?w Ls" "length Ls = length (cst.wl cs)"
    using wl_rep_wlist[OF r] by blast
  let ?cap = "unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s ?w))"
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (wdata s ?w +⇩p int j)" by (rule wlist.rep_cells[OF ls(1)])
  have bnd: "?cap * size_of TYPE(MsWatchList_C) ≤ addr_card" by (rule wlist.rep_bound[OF ls(1)])
  have icap: "i < ?cap" using wl_rep_cap[OF r] i by simp
  have wd: "watcher.blk s (ent s ?w i) ∩ wlist.fp s ?w = {}" using r i by (simp add: wl_rep_def)
  have efp: "watcher.fp s (ent s ?w i) ⊆ ptr_span (wdata s ?w +⇩p int i) ∪ watcher.blk s (ent s ?w i)"
    using wlist_entries_span[of "wdata s ?w +⇩p int i"] by (auto simp: watcher.fp_def)
  have cblk: "ptr_span (wdata s ?w +⇩p int j) ⊆ wlist.fp s ?w" if "j < ?cap" for j
    using wlist.rep_cell_span[OF that] by (auto simp: wlist.fp_def)
  { fix j assume j: "j < length (cst.wl cs)" "j ≠ i"
    have jcap: "j < ?cap" using wl_rep_cap[OF r] j by simp
    have "ptr_span (wdata s ?w +⇩p int j) ∩ ptr_span (wdata s ?w +⇩p int i) = {}"
      by (rule root_cells_disj[OF cells bnd jcap icap j(2)])
    then show "ptr_span (wdata s (swl p) +⇩p int j) ∩ watcher.fp s (ent s (swl p) i) = {} ∧
           (∀x∈ptr_span (wdata s (swl p) +⇩p int j). fst (heap_typing s x))"
      using efp cblk[OF jcap] wd root_ptr_valid_typed[OF cells[rule_format, OF jcap]] by blast }
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have b1: "watcher.blk s (ent s ?w i) ⊆ cblk s p CWl"
    using wd wl_rep_len[OF r] i by (auto simp: cblk_def wl_fp_def wlist.fp_def)
  have b2: "ptr_span p ∩ cblk s p CWl = {}" by (rule solver_rep_cblk_span[OF rep])
  have b3: "ptr_span (wdata s ?w +⇩p int i) ⊆ cblk s p CWl"
    using wlist_blk_cblk[OF r] wlist.rep_cell_span[OF icap] by blast
  show "ptr_span p ∩ watcher.fp s (ent s (swl p) i) = {}"
    using b1 b2 b3 efp by blast
  show "∀x∈ptr_span p. fst (heap_typing s x)"
    using ptr_valid_typed[OF vp] by blast
qed

text ‹A change confined to the footprint of entry vector ‹i› and fresh bytes
  keeps the list-vector struct and the other list cells.›
lemma wl_entry_frame:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
    and L: "lframe (watcher.fp s (ent s (swl p) i) ∪ B) s t" and F: "fresh_in s (watcher.fp s (ent s (swl p) i)) B"
  shows "heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
      heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p) ∧
      (∀j<length (cst.wl cs). j ≠ i ⟶
         heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j))"
proof -
  note O = wl_entry_outside[OF rep i]
  have dj: "ptr_span q ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}"
    if "ptr_span q ∩ watcher.fp s (ent s (swl p) i) = {}" "∀x∈ptr_span q. fst (heap_typing s x)" for q :: "'a::mem_type ptr"
    using that F by (auto simp: fresh_in_def)
  have dp: "ptr_span p ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}" by (rule dj[OF O(2,3)])
  have d1: "ptr_span (swl p) ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}" using dp swl_span[of p] by blast
  have d2: "ptr_span (sar p) ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}" using dp sar_span[of p] by blast
  have "∀j<length (cst.wl cs). j ≠ i ⟶
         heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j)"
    using heap_MsWatchList_C_lframe[OF L dj] O(1) by blast
  then show ?thesis
    using heap_MsWatchListVec_C_lframe[OF L d1] heap_MsArena_C_lframe[OF L d2] by blast
qed

text ‹‹ms_watcher_vec_reserve(&lists[i].entries, mc)› at solver level, with the
  frame of the list-vector struct and of the other list cells.›
lemma wl_reserve:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "ms_watcher_vec_reserve' (ent s (swl p) i) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧
      unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (ent s (swl p) i))) ∧
      sstep s p {} t ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
      heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p) ∧
      (∀j<length (cst.wl cs). j ≠ i ⟶
         heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j))) ∨
     (r = Result 0 ∧ t = s)⦄"
proof -
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  show ?thesis
    apply (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI,
             OF ms_watcher_vec_reserve'_solver[OF rep i] ms_watcher_vec_reserve'_spec[OF we[THEN conjunct1]]]])
    using wl_entry_frame[OF rep i] by blast
qed

text ‹‹e->data[e->size] = y; ++e->size;› for ‹e = &lists[i].entries› with a
  spare cell.›
lemma wl_push_write:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)" and wr: "wrange [w]"
    and cap: "Suc (length (fst (cst.wl cs ! i))) ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s (ent s (swl p) i)))"
  defines "e ≡ ent s (swl p) i"
  defines "c ≡ MsWatcherVec_C.data_C (heap_MsWatcherVec_C s e) +⇩p uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s e))"
  defines "t ≡ heap_MsWatcherVec_C_update (λa. a(e := MsWatcherVec_C.size_C_update (λa. a + 1) (a e)))
                  (heap_MsWatcher_C_map c (λ_. wenc w) s)"
  shows "IS_VALID(MsWatcher_C) s c ∧ solver_rep t p (cs⦇cst.wl := wl_push i w (cst.wl cs)⦈) ∧ sstep s p {} t ∧
         heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
         heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p) ∧
         (∀j<length (cst.wl cs). j ≠ i ⟶
            heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j)) ∧
         heap_MsWatcherVec_C t e = MsWatcherVec_C.size_C_update (λa. a + 1) (heap_MsWatcherVec_C s e)"
proof -
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  have fr0: "lframe (watcher.fp s e ∪ watcher.blk s e) s s" by simp
  have fs0: "fresh_in s (watcher.fp s e) (watcher.blk s e)" by (auto simp: fresh_in_def watcher.fp_def)
  have cap': "Suc (length (map wenc (fst (cst.wl cs ! i)))) ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s e))"
    using cap by (simp add: e_def)
  note P = watcher_push_ok[where y="wenc w", OF we[THEN conjunct1, folded e_def] cap' fr0 fs0, folded c_def t_def]
  have fr: "lframe (watcher.fp s e ∪ watcher.blk t e) s t" and fs: "fresh_in s (watcher.fp s e) (watcher.blk t e)"
    and nr: "watcher.rep t e (map wenc (fst (cst.wl cs ! i) @ [w]))" using P unfolding t_def by simp_all
  have sf: "sfresh s (watcher.fp s e) (watcher.blk t e)" by (rule fresh_in_sfresh[OF fs])
  have efp: "watcher.fp s e ⊆ sfp s p" using wl_ent_fp[OF r i] cfp_sfp[of s p CWl] by (simp add: e_def)
  have ty: "ghost'state_'' t = ghost'state_'' s" by (simp add: t_def heap_MsWatcher_C_map_def)
  have dt: "MsWatchList_C.dirty_C (heap_MsWatchList_C t (wdata s (swl p) +⇩p int i)) = MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i))"
    by (simp add: t_def heap_MsWatcher_C_map_def heap_MsWatchList_C_def)
  have sd: "sd_eq p s t" by (simp add: sd_eq_def t_def heap_MsWatcher_C_map_def)
  have res: "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i) @ [w], snd (cst.wl cs ! i))]⦈) ∧
             sfp t p ⊆ sfp s p ∪ watcher.blk t e"
    by (rule solver_rep_upd_wl_entry[where B="watcher.blk t e" and X="{}"])
       (use rep i fr sf nr wrange_append[OF we[THEN conjunct2] wr] ty dt wl_rep_dirty[OF r i] sd
         in ‹auto simp: e_def intro: sd_eq_sded›)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf efp subset_refl]]) (use efp res in auto)
  have hv: "heap_MsWatcherVec_C t e = MsWatcherVec_C.size_C_update (λa. a + 1) (heap_MsWatcherVec_C s e)"
    by (simp add: t_def heap_MsWatcher_C_map_def)
  show ?thesis
    using P res st hv wl_entry_frame[OF rep i fr[unfolded e_def] fs[unfolded e_def]]
    by (simp add: wl_push_def)
qed

section ‹Literal counters›

lemma solver_rep_learnts_literals_write:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. learnts_literals_C_update g (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇learnts_literals := g (learnts_literals (ctr cs))⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (learnts_literals_C_update g (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇ctr := (ctr cs)⦇learnts_literals := g (learnts_literals (ctr cs))⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

lemma solver_rep_clauses_literals_write:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. clauses_literals_C_update g (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇clauses_literals := g (clauses_literals (ctr cs))⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (clauses_literals_C_update g (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇ctr := (ctr cs)⦇clauses_literals := g (clauses_literals (ctr cs))⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

section ‹3.3.4 ‹ms_solver_attach_clause››

text ‹The pushes and the counter update of ‹ms_solver_attach_clause› after
  the reservations, from a state ‹t› with enough spare capacity.›
lemma attach_tail:
  assumes rep: "solver_rep t p cs" and wf: "arena_wf (ar cs)" and ok: "cwt_ok cs r"
    and hA: "A = nat (lit_neg (clits cs r ! 0))" and hB: "B = nat (lit_neg (clits cs r ! 1))"
    and W: "wdata t (swl p) = W"
    and capA: "Suc (length (fst (cst.wl cs ! A))) + (if A = B then 1 else 0) ≤
               unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (PTR(MsWatcherVec_C) &((W +⇩p int A)→[''entries_C'']))))"
    and capB: "A ≠ B ⟹ Suc (length (fst (cst.wl cs ! B))) ≤
               unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (PTR(MsWatcherVec_C) &((W +⇩p int B)→[''entries_C'']))))"
  defines "eA ≡ PTR(MsWatcherVec_C) &((W +⇩p int A)→[''entries_C''])"
    and "eB ≡ PTR(MsWatcherVec_C) &((W +⇩p int B)→[''entries_C''])"
  assumes hc: "c = cpt t (sar p) (ar cs) r"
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
  shows "IS_VALID(MsClause_C) t c"
    "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c)) +⇩p 1))"
    "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c))))"
    "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c)) +⇩p 1))) = clits cs r ! 1"
    "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c))))) = clits cs r ! 0"
    "IS_VALID(MsWatcherVec_C) t eA"
    "IS_VALID(MsWatcher_C) t (MsWatcherVec_C.data_C (heap_MsWatcherVec_C t eA) +⇩p uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t eA)))"
    "IS_VALID(MsWatcherVec_C) T5 eB"
    "IS_VALID(MsWatcher_C) T5 (MsWatcherVec_C.data_C (heap_MsWatcherVec_C T5 eB) +⇩p uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C T5 eB)))"
    "IS_VALID(MsSolver_C) T6 p"
    "(learnt_C (heap_MsClause_C T6 c) ≠ 0) = c_learnt (cl cs r)"
    "c_learnt (cl cs r) ⟹ solver_rep TL p (attach_eff cs r) ∧ sstep t p {} TL"
    "¬ c_learnt (cl cs r) ⟹ solver_rep TC p (attach_eff cs r) ∧ sstep t p {} TC"
proof -
  let ?L = "clits cs r"
  have okd: "r ∈ arefs (ar cs)" "2 ≤ length ?L" "A < length (cst.wl cs)" "B < length (cst.wl cs)"
    using ok by (simp_all add: cwt_ok_def hA hB)
  have l0: "0 < length (c_lits (cl cs r))" and l1: "1 < length (c_lits (cl cs r))"
    using okd(2) unfolding clits_def by linarith+
  note C = clause_ptr[OF rep wf okd(1), folded hc] and CC = clause_cells[OF clause_ptr(1)[OF rep wf okd(1), folded hc]]
  show "IS_VALID(MsClause_C) t c" by (rule C(3))
  show "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c)) +⇩p 1))"
    using CC(2)[OF l1] by simp
  show "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c))))"
    using CC(2)[OF l0] by simp
  have rg: "- 2147483648 ≤ ?L ! 0" "?L ! 0 ≤ 2147483647" "- 2147483648 ≤ ?L ! 1" "?L ! 1 ≤ 2147483647"
    using CC(4)[OF l0] CC(4)[OF l1] by (simp_all add: clits_def)
  show x1: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c)) +⇩p 1))) = ?L ! 1"
    using CC(3)[OF l1] sint_woi[OF rg(3,4)] by (simp add: clits_def)
  show x0: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C t c))))) = ?L ! 0"
    using CC(3)[OF l0] sint_woi[OF rg(1,2)] by (simp add: clits_def)
  have wr1: "wrange [(r, ?L ! 1)]" and wr0: "wrange [(r, ?L ! 0)]" using rg by (simp_all add: wrange_def)
  have w1: "MsWatcher_C r (ms_lit_from_int' (?L ! 1)) = wenc (r, ?L ! 1)" and w0: "MsWatcher_C r (ms_lit_from_int' (?L ! 0)) = wenc (r, ?L ! 0)"
    by (simp_all add: wenc_def ms_lit_from_int'_def)
  have rt: "wl_rep t (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  have eA_eq: "eA = ent t (swl p) A" and eB_eq: "eB = ent t (swl p) B" using W by (simp_all add: eA_def eB_def)
  show "IS_VALID(MsWatcherVec_C) t eA"
    unfolding eA_eq by (rule watcher.rep_valid[OF wl_rep_entry[OF rt okd(3), THEN conjunct1]])
  have capA': "Suc (length (fst (cst.wl cs ! A))) ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (ent t (swl p) A)))"
    using capA eA_eq by (simp add: eA_def split: if_splits)
  note P5 = wl_push_write[OF rep okd(3) wr1 capA']
  have T5e: "T5 = heap_MsWatcherVec_C_update (λa. a(ent t (swl p) A := MsWatcherVec_C.size_C_update (λa. a + 1) (a (ent t (swl p) A))))
                 (heap_MsWatcher_C_map (MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent t (swl p) A)) +⇩p
                    uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t (ent t (swl p) A)))) (λ_. wenc (r, ?L ! 1)) t)"
    unfolding T5_def x1 w1 eA_eq ..
  let ?cs1 = "cs⦇cst.wl := wl_push A (r, ?L ! 1) (cst.wl cs)⦈"
  have R5: "solver_rep T5 p ?cs1" and st5: "sstep t p {} T5"
    and wl5: "heap_MsWatchListVec_C T5 (swl p) = heap_MsWatchListVec_C t (swl p)"
    and ar5: "heap_MsArena_C T5 (sar p) = heap_MsArena_C t (sar p)"
    and oth5: "∀j<length (cst.wl cs). j ≠ A ⟶ heap_MsWatchList_C T5 (wdata t (swl p) +⇩p int j) = heap_MsWatchList_C t (wdata t (swl p) +⇩p int j)"
    and hv5: "heap_MsWatcherVec_C T5 (ent t (swl p) A) = MsWatcherVec_C.size_C_update (λa. a + 1) (heap_MsWatcherVec_C t (ent t (swl p) A))"
    using P5 unfolding T5e[symmetric] by simp_all
  show "IS_VALID(MsWatcher_C) t (MsWatcherVec_C.data_C (heap_MsWatcherVec_C t eA) +⇩p uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t eA)))"
    using P5 eA_eq by simp
  have W5: "wdata T5 (swl p) = W" using wl5 W by simp
  have eB5: "eB = ent T5 (swl p) B" using W5 by (simp add: eB_def)
  have r5: "wl_rep T5 (swl p) (cst.wl ?cs1)" by (rule solver_rep_wl[OF R5])
  have okB1: "B < length (cst.wl ?cs1)" using okd(4) by simp
  show "IS_VALID(MsWatcherVec_C) T5 eB"
    unfolding eB5 by (rule watcher.rep_valid[OF wl_rep_entry[OF r5 okB1, THEN conjunct1]])
  have cap6: "Suc (length (fst (cst.wl ?cs1 ! B))) ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C T5 (ent T5 (swl p) B)))"
  proof (cases "A = B")
    case True
    then show ?thesis using capA hv5 eA_eq eB_eq eB5 okd(3) by (simp add: wl_push_nth eA_def)
  next
    case False
    have "heap_MsWatchList_C T5 (wdata t (swl p) +⇩p int B) = heap_MsWatchList_C t (wdata t (swl p) +⇩p int B)"
      using oth5 okd(4) False by simp
    then have "heap_MsWatcherVec_C T5 eB = heap_MsWatcherVec_C t eB"
      using wl_entries_heap[of T5 "wdata t (swl p) +⇩p int B"] wl_entries_heap[of t "wdata t (swl p) +⇩p int B"] eB_eq by simp
    then show ?thesis using capB[OF False] False eB5 okd(3) by (simp add: wl_push_nth eB_def)
  qed
  note P6 = wl_push_write[OF R5 okB1 wr0 cap6]
  have T6e: "T6 = heap_MsWatcherVec_C_update (λa. a(ent T5 (swl p) B := MsWatcherVec_C.size_C_update (λa. a + 1) (a (ent T5 (swl p) B))))
                 (heap_MsWatcher_C_map (MsWatcherVec_C.data_C (heap_MsWatcherVec_C T5 (ent T5 (swl p) B)) +⇩p
                    uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C T5 (ent T5 (swl p) B)))) (λ_. wenc (r, ?L ! 0)) T5)"
    unfolding T6_def x0 w0 eB5 ..
  let ?cs2 = "?cs1⦇cst.wl := wl_push B (r, ?L ! 0) (cst.wl ?cs1)⦈"
  have R6: "solver_rep T6 p ?cs2" and st6: "sstep T5 p {} T6"
    and ar6: "heap_MsArena_C T6 (sar p) = heap_MsArena_C T5 (sar p)"
    using P6 unfolding T6e[symmetric] by simp_all
  show "IS_VALID(MsWatcher_C) T5 (MsWatcherVec_C.data_C (heap_MsWatcherVec_C T5 eB) +⇩p uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C T5 eB)))"
    using P6 eB5 by simp
  show "IS_VALID(MsSolver_C) T6 p" by (rule solver_rep_valid[OF R6])
  have c6: "cpt T6 (sar p) (ar cs) r = c" using ar6 ar5 by (simp add: hc cpt_def)
  have C6: "clause_rep T6 c (cl cs r)" using clause_ptr(1)[OF R6, of r] wf okd(1) c6 by (simp add: cl_def)
  show lr: "(learnt_C (heap_MsClause_C T6 c) ≠ 0) = c_learnt (cl cs r)" by (rule clause_fields_read(1)[OF C6])
  have "unat n = length ?L" using clause_cells(1)[OF C6] by (simp add: n_def clits_def)
  then have nn: "n = of_nat (length ?L)" by (metis word_unat.Rep_inverse)
  have eff: "?cs2⦇ctr := (ctr ?cs2)⦇learnts_literals := learnts_literals (ctr ?cs2) + n⦈⦈ = attach_eff cs r"
    if "c_learnt (cl cs r)" using that hA hB nn by (simp add: attach_eff_def Let_def)
  have eff': "?cs2⦇ctr := (ctr ?cs2)⦇clauses_literals := clauses_literals (ctr ?cs2) + n⦈⦈ = attach_eff cs r"
    if "¬ c_learnt (cl cs r)" using that hA hB nn by (simp add: attach_eff_def Let_def)
  have st56: "sstep t p {} T6" by (rule sstep_trans[OF st5 st6])
  show "solver_rep TL p (attach_eff cs r) ∧ sstep t p {} TL" if cl: "c_learnt (cl cs r)"
  proof -
    note Wr = solver_rep_learnts_literals_write[OF R6, of "λa. a + n" "{}", folded TL_def]
    show ?thesis using Wr eff[OF cl] sstep_trans[OF st56, of "{}" TL] by simp
  qed
  show "solver_rep TC p (attach_eff cs r) ∧ sstep t p {} TC" if cl: "¬ c_learnt (cl cs r)"
  proof -
    note Wr = solver_rep_clauses_literals_write[OF R6, of "λa. a + n" "{}", folded TC_def]
    show ?thesis using Wr eff'[OF cl] sstep_trans[OF st56, of "{}" TC] by simp
  qed
qed


text ‹Result of ‹ms_solver_attach_clause›: if ‹clause_watches› fails, the
  solver is dead; otherwise either both watchers are pushed (‹attach_eff›) or
  a watcher-vector reservation failed and the solver is dead.›
definition att_post :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "att_post cs r p res t ≡
     if cwt_ok cs r then (res = Result 1 ∧ solver_rep t p (attach_eff cs r)) ∨ (res = Result 0 ∧ Dead t p)
     else res = Result 0 ∧ Dead t p"

lemma att_post_frame: "att_post cs r p rv t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ att_post cs r p rv t'"
  unfolding att_post_def using solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] by (auto split: if_splits)

lemma att_post_rep: "att_post cs r p rv t ⟹ ∃c. solver_rep t p c"
  unfolding att_post_def Dead_def by (auto split: if_splits)

lemma sloc_after_stack:
  assumes l: "sloc s1 p A" and fr: "lframe B s1 s2" and e: "sfp s2 p = sfp s1 p" and sb: "B ⊆ stack_free (heap_typing s1)"
  shows "sloc s2 p A ∧ A ∩ B = {} ∧ (∀x∈A. heap_typing s2 x = heap_typing s1 x)"
proof -
  have d: "A ∩ B = {}" using l sb by (auto simp: sloc_def)
  have ty: "∀x∈A. heap_typing s2 x = heap_typing s1 x" using lframe_typing_out[OF fr] d by blast
  have "sloc s2 p A" unfolding sloc_def
  proof
    fix x assume x: "x ∈ A"
    have "x ∉ stack_free (heap_typing s2)"
      using stack_free_pt[of x "heap_typing s2" "heap_typing s1"] ty x l by (auto simp: sloc_def)
    then show "x ∉ sfp s2 p ∧ fst (heap_typing s2 x) ∧ x ∉ stack_free (heap_typing s2)"
      using l x ty e by (auto simp: sloc_def)
  qed
  then show ?thesis using d ty by blast
qed

lemma ms_solver_attach_clause'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_solver_attach_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧ att_post cs r p res t⦄"
  unfolding ms_solver_attach_clause'_def
  apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises P1 for d1 pa vs1
    apply (rule runs_to_weaken[OF w64_stack_wrapY[OF rep P1(1), where Y="{}" and R="att_post cs r p"]])
      defer
      apply (erule (2) att_post_frame)
     apply simp
    subgoal premises Q1 for s1
      apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
      subgoal premises P2 for d2 pb vs2
      proof -
        have dab: "ptr_span pa ∩ ptr_span pb = {}" using Q1(5) stack_alloc_facts(2)[OF P2(1)] by (auto simp: sloc_def)
        show ?thesis
        apply (rule runs_to_weaken[OF w64_stack_wrapY[OF Q1(1) P2(1), where Y="ptr_span pa" and
                 R="λres t. (∀x∈ptr_span pa. heap_typing t x = heap_typing s1 x) ∧ (∃c. solver_rep t p c) ∧ att_post cs r p res t"]])
          defer
          subgoal premises R for res t
          proof -
            have a: "att_post cs r p res (heap_w64.stack_ptr_release 1 pb t)" by (rule att_post_frame[OF _ R(3) R(2)]) (use R(1) in simp)
            have "∀x∈ptr_span pa. heap_typing (heap_w64.stack_ptr_release 1 pb t) x = heap_typing t x"
              using lframe_typing_out[OF R(3)] dab by blast
            then show ?thesis using a att_post_rep[OF a] R(1) by simp
          qed
         apply simp
        subgoal premises Q2 for s2
        proof -
          note SA = sloc_after_stack[OF Q1(5) Q2(6) Q2(2) Q2(7)]
          let ?X = "ptr_span pa ∪ ptr_span pb"
          have rep2: "solver_rep s2 p cs" by (rule Q2(1))
          have va: "IS_VALID(64 word) s2 pa" using lframe_valid[OF Q2(6)] Q1(3) SA by blast
          have vb: "IS_VALID(64 word) s2 pb" by (rule Q2(3))
          have lX: "sloc s2 p ?X" using SA Q2(5) by (auto simp: sloc_def)
          have da: "ptr_span pa ∩ sfp s2 p = {}" and db: "ptr_span pb ∩ sfp s2 p = {}" using lX by (auto simp: sloc_def)
          have cw: "clause_watches' p r pa pb ∙ s2 ⦃λres t. heap_typing t = heap_typing s2 ∧
               (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r pa pb cs
                else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span pa ∪ ptr_span pb) s2 t)⦄"
            by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec[OF rep2 wf va vb da db SA[THEN conjunct2, THEN conjunct1]]])
          show ?thesis
            apply (rule runs_to_weaken[where Q="λres t. sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ att_post cs r p res t"])
             prefer 2 subgoal for rv t using SA att_post_rep[of cs r p rv t] by (auto simp: Un_commute)
            apply (cases "cwt_ok cs r")
             prefer 2
            subgoal premises F
            proof -
            note False = F(1)
            have cw0: "clause_watches' p r pa pb ∙ s2 ⦃λres t. res = Result 0 ∧ sstep s2 p ?X t ∧
                 (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ att_post cs r p (Result 0) t⦄"
            proof (rule runs_to_weaken[OF cw])
              fix res t
              assume P: "heap_typing t = heap_typing s2 ∧ (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r pa pb cs
                else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span pa ∪ ptr_span pb) s2 t)"
              have st: "sstep s2 p ?X t"
                by (rule sstepI[where B="{}", of "ptr_span p ∪ ptr_span pa ∪ ptr_span pb"]) 
                   (use P False span_sfp[of p s2] in ‹auto simp: sfresh_def›)
              show "res = Result 0 ∧ sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ att_post cs r p (Result 0) t"
                using P False st by (simp add: att_post_def)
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
              note C3 = clause_ptr[OF rep3 wf okd(2)]
              have G3: "ms_arena_get_const' (sar p) r s3 = Some ?c" using clause_get(1)[OF rep3 wf, of r] okd(2) by simp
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
                  apply (rule runs_to_weaken[OF wl_reserve[OF rep3 okd(7)]])
                  apply (elim disjE conjE)
                   prefer 2
                   apply simp
                   apply runs_to_vcg
                   apply (rule runs_to_weaken[OF fl3])
                   apply (simp add: att_post_def ok)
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
                    note TT = attach_tail[where A=B and B=B and W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r",
                                OF R4 wf ok hA' B_def W4 capA nBB hc]
                    have rv1: "rv = Result 1" using R by simp
                    have post: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x) ∧ att_post cs r p (Result 1) u"
                      if "solver_rep u p (attach_eff cs r) ∧ sstep t4 p {} u" for u
                      using fin[OF st4] that ok by (simp add: att_post_def)
                    note F1 = TT(12)[THEN post] and F2 = TT(13)[THEN post]
                    show ?thesis
                      apply (simp add: rv1)
                      apply runs_to_vcg
                      apply (all ‹(rule TT(1-11) solver_rep_valid[OF R4])?›)
                      apply (insert TT(9) TT(11) F1 F2)
                      apply simp_all
                      done
                  qed
                  done
                subgoal premises nAB
                  apply (rule runs_to_weaken[OF wl_reserve[OF rep3 okd(6)]])
                  apply (elim disjE conjE)
                   prefer 2
                   apply simp
                   apply runs_to_vcg
                   apply (rule runs_to_weaken[OF fl3])
                   apply (simp add: att_post_def ok)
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
                    note RB = wl_reserve[OF R4 okd(7), unfolded W4]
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
                       apply (simp add: att_post_def ok)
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
                        note TT = attach_tail[where W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r",
                                    OF R5 wf ok A_def B_def W5 capA capB hc]
                        have veB5: "IS_VALID(MsWatcherVec_C) t5 (ent s3 (swl p) B)"
                          using watcher.rep_valid[OF wl_rep_entry[OF solver_rep_wl[OF R5] okd(7), THEN conjunct1]] W5 by simp
                        have rv1': "rv' = Result 1" using R' by simp
                        have st45: "sstep s3 p {} t5" by (rule sstep_trans[OF st4 st5])
                        have post: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x) ∧ att_post cs r p (Result 1) u"
                          if "solver_rep u p (attach_eff cs r) ∧ sstep t5 p {} u" for u
                          using fin[OF st45] that ok by (simp add: att_post_def)
                        note F1 = TT(12)[THEN post] and F2 = TT(13)[THEN post]
                        show ?thesis
                          apply (simp add: rv1')
                          apply runs_to_vcg
                          apply (all ‹(rule TT(1-11) solver_rep_valid[OF R5] veB5)?›)
                          apply (insert TT(9) TT(11) F1 F2)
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


text ‹From the precondition of ‹attach_wf›: ‹clause_watches› succeeds, and a
  successful attachment yields the well-formed state ‹attach_eff cs r› with
  the same abstraction.›
lemma attach_pre_cwt_ok:
  assumes pre: "attach_pre cs r"
  shows "cwt_ok cs r" "arena_wf (ar cs)"
proof -
  have W0: "W0 cs" and W5: "W5 cs" and rdb: "r ∈ db_refs cs" using pre by (simp_all add: attach_pre_def)
  have lw: "length (cst.wl cs) = 2 * nv cs" and nf: "¬ failed cs" using W0 by (simp_all add: W0_def)
  show "arena_wf (ar cs)" using W5 by (simp add: W5_def)
  have rin: "r ∈ arefs (ar cs)" using W5 rdb by (auto simp: W5_def alive_def)
  have len: "2 ≤ length (clits cs r)" using W5 rdb by (simp add: W5_def)
  note V = W5_l01(3,4)[OF W5 rdb]
  have i0: "0 ≤ clits cs r ! 0" using valid_lit_idx(2)[OF V(1)] by (metis of_nat_0_le_iff)
  have i1: "0 ≤ clits cs r ! 1" using valid_lit_idx(2)[OF V(2)] by (metis of_nat_0_le_iff)
  show "cwt_ok cs r"
    unfolding cwt_ok_def
    using nf rin len i0 i1 valid_lit_idx(1)[OF V(1)] valid_lit_idx(1)[OF V(2)] valid_lit_neg_idx(1)[OF V(1)]
      valid_lit_neg_idx(1)[OF V(2)] lw
    by simp
qed

corollary ms_solver_attach_clause'_wf:
  assumes rep: "solver_rep s p cs" and pre: "attach_pre cs r"
  shows "ms_solver_attach_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (attach_eff cs r) ∧ solver_wf_m7 (attach_eff cs r) ∧ α (attach_eff cs r) = α cs) ∨
      (res = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_attach_clause'_spec[OF rep attach_pre_cwt_ok(2)[OF pre]]])
     (use attach_pre_cwt_ok(1)[OF pre] attach_wf[OF pre] in ‹auto simp: att_post_def›)


section ‹3.3.5 ‹ms_solver_detach_clause››

subsection ‹Frames of ‹watch_remove› and of the ‹dirties› reservation›

definition wfr :: "MsSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "wfr p s t ⟷ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
               heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)"

lemma wfr_refl[simp]: "wfr p s s" by (simp add: wfr_def)

lemma watch_index'_wfr: "watch_index' l r ∙ s ?⦃λ_ t. wfr p s t⦄"
  unfolding watch_index'_def
  apply runs_to_vcg
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. wfr p s u"])
     apply simp_all
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp)?›)
  done

lemma watch_remove'_wfr: "watch_remove' l r ∙ s ?⦃λ_ t. wfr p s t⦄"
  unfolding watch_remove'_def
  supply runs_to_partial_weaken[OF watch_index'_wfr, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp; fail)?›)
  apply (all ‹(rule runs_to_partial_whileLoop[where I="λ_ u. wfr p s u"])?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: wfr_def)?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: wfr_def heap_MsWatchList_C_map_def heap_MsWatchListVec_C_def heap_MsArena_C_def)?›)
  done


lemma watch_remove'_spec_wfr:
  assumes rep: "solver_rep s p cs" and x: "x < length (cst.wl cs)"
  shows "watch_remove' (wdata s (swl p) +⇩p int x) r ∙ s ⦃λres t. wfr p s t ∧
     (if wfind r (fst (cst.wl cs ! x)) = length (fst (cst.wl cs ! x)) then res = Result 0 ∧ t = s
      else res = Result 1 ∧ sstep s p {} t ∧
           solver_rep t p (cs⦇cst.wl := (cst.wl cs)[x := (wremove r (fst (cst.wl cs ! x)), snd (cst.wl cs ! x))]⦈))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF watch_remove'_wfr watch_remove'_spec[OF rep x]])

subsection ‹Two ‹size_t› out cells around a body›

text ‹The stack-cell skeleton shared by ‹attach›, ‹detach›: a body run on two
  fresh, disjoint ‹size_t› cells that frames them and keeps their typing.›
lemma two_cells_wrap:
  assumes rep: "solver_rep s p cs"
    and Pst: "⋀X rv t t'. P rv t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ P rv t'"
    and Prep: "⋀rv t. P rv t ⟹ ∃c. solver_rep t p c"
    and body: "⋀a b s2. solver_rep s2 p cs ⟹ root_ptr_valid (heap_typing s2) a ⟹ root_ptr_valid (heap_typing s2) b ⟹
       sloc s2 p (ptr_span a ∪ ptr_span b) ⟹ ptr_span a ∩ ptr_span b = {} ⟹
       f a b ∙ s2 ⦃λrv t. sstep s2 p (ptr_span a ∪ ptr_span b) t ∧
                     (∀x∈ptr_span a ∪ ptr_span b. heap_typing t x = heap_typing s2 x) ∧ P rv t⦄"
  shows "heap_w64.guard_with_fresh_stack_ptr 1 (λ_. UNIV)
           (λa. heap_w64.guard_with_fresh_stack_ptr 1 (λ_. UNIV) (λb. f a b)) ∙ s ⦃λrv t. sstep s p {} t ∧ P rv t⦄"
  apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises P1 for d1 pa vs1
    apply (rule runs_to_weaken[OF w64_stack_wrapY[OF rep P1(1), where Y="{}" and R=P]])
      defer
      apply (erule (2) Pst)
     apply simp
    subgoal premises Q1 for s1
      apply (rule w64.runs_to_guard_with_fresh_stack_ptr)
      subgoal premises P2 for d2 pb vs2
      proof -
        have dab: "ptr_span pa ∩ ptr_span pb = {}" using Q1(5) stack_alloc_facts(2)[OF P2(1)] by (auto simp: sloc_def)
        show ?thesis
        apply (rule runs_to_weaken[OF w64_stack_wrapY[OF Q1(1) P2(1), where Y="ptr_span pa" and
                 R="λrv t. (∀x∈ptr_span pa. heap_typing t x = heap_typing s1 x) ∧ (∃c. solver_rep t p c) ∧ P rv t"]])
          defer
          subgoal premises R for rv t
          proof -
            have a: "P rv (heap_w64.stack_ptr_release 1 pb t)" by (rule Pst[OF _ R(3) R(2)]) (use R(1) in simp)
            have "∀x∈ptr_span pa. heap_typing (heap_w64.stack_ptr_release 1 pb t) x = heap_typing t x"
              using lframe_typing_out[OF R(3)] dab by blast
            then show ?thesis using a Prep[OF a] R(1) by simp
          qed
         apply simp
        subgoal premises Q2 for s2
        proof -
          note SA = sloc_after_stack[OF Q1(5) Q2(6) Q2(2) Q2(7)]
          have rva: "root_ptr_valid (heap_typing s2) pa" using root_ptr_valid_cong[OF Q1(4)] SA by simp
          have lX: "sloc s2 p (ptr_span pa ∪ ptr_span pb)" using SA Q2(5) by (auto simp: sloc_def)
          show ?thesis
            by (rule runs_to_weaken[OF body[OF Q2(1) rva Q2(4) lX SA[THEN conjunct2, THEN conjunct1]]])
               (use SA Prep in ‹auto simp: Un_commute›)
        qed
        done
      qed
      done
    done
  done


end
