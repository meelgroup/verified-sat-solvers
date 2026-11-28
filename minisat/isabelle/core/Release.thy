(* C-level specification of ms_solver_release (core.c): from any solver
   representation (failed or not) every block owned by the solver is released
   (untyped), nothing outside the solver footprint changes, and the solver is
   marked failed.  Composition with ms_solver_init as a sanity check. *)
theory Release
  imports Lifecycle
begin

section ‹Clearing the entries of one watch list›

lemma ms_watcher_vec_clear'_went:
  assumes rep: "watcher.rep s v xs" and dj: "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_clear' v d ∙ s ?⦃λr t. went p c a s t⦄"
  unfolding ms_watcher_vec_clear'_def fold_watchers_L
  supply free_watchers_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: went_def sd_eq_def heap_MsWatcher_C_map_def; fail)?›)
  subgoal by (rule watcher.rep_free_pre[OF rep])
  subgoal by (rule watcher.rep_old_cells[OF rep])
  subgoal premises P for t
  proof -
    let ?q = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v)"
    let ?s1 = "heap_MsWatcherVec_C_update (λh. h(v := MsWatcherVec_C.size_C_update (λ_. 0) (h v))) s"
    have fr: "lframe (watcher.blk s v ∪ (if ?q = NULL then {} else {ptr_val ?q})) ?s1 t"
      using P(3) watcher.rep_old_size[OF rep] unfolding watcher.free_post_def Let_def
      by (simp add: watcher.blk_def)
    have "went p c a ?s1 t"
      by (rule lframe_went[OF fr]) (use dj watcher.rep_data_in_blk[OF rep] in auto)
    then show ?thesis by (simp add: went_def sd_eq_def)
  qed
  done

lemma ms_watcher_vec_clear'_spec_went:
  assumes rep: "watcher.rep s v xs" and dj: "(ptr_span p ∪ ptr_span c ∪ {a}) ∩ watcher.blk s v = {}"
  shows "ms_watcher_vec_clear' v 1 ∙ s ⦃λr t. went p c a s t ∧
     watcher.rep t v [] ∧ watcher.blk t v = {} ∧ lframe (watcher.fp s v) s t ∧
     (∀x ∈ watcher.blk s v. ¬ fst (heap_typing t x))⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_watcher_vec_clear'_went[OF rep dj]
                                                            ms_watcher_vec_clear'_spec[OF rep]]]) simp

lemma wrange_Nil[simp]: "wrange []"
  by (simp add: wrange_def)

text ‹Solver level: list ‹i› loses its watchers (dirty flag kept), its old
  block is untyped, and only the entries footprint changes.›
lemma ms_watcher_vec_clear'_solver:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "ms_watcher_vec_clear' (ent s (swl p) i) 1 ∙ s ⦃λr t.
     solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ([], snd (cst.wl cs ! i))]⦈) ∧
     lframe (watcher.fp s (ent s (swl p) i)) s t ∧
     (∀x ∈ watcher.blk s (ent s (swl p) i). ¬ fst (heap_typing t x))⦄"
proof -
  let ?w = "swl p" let ?e = "ent s (swl p) i" let ?c = "wdata s (swl p) +⇩p int i"
  let ?a = "ptr_val (wdata s (swl p))"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note H = solver_rep_entry_hyps[OF rep i]
  show ?thesis
  proof (rule runs_to_weaken[OF ms_watcher_vec_clear'_spec_went[OF we[THEN conjunct1] H(2)]], elim conjE)
    fix r t
    assume wt: "went p ?c ?a s t" and nr: "watcher.rep t ?e []" and nb: "watcher.blk t ?e = {}"
      and fr: "lframe (watcher.fp s ?e) s t" and ut: "∀x∈watcher.blk s ?e. ¬ fst (heap_typing t x)"
    have "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ([], snd (cst.wl cs ! i))]⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
      by (rule solver_rep_upd_wl_entry[OF rep i fr, where B="{}" and X="{}"])
         (use nr nb wt H(3) went_dirty[OF wt] in ‹auto simp: went_def sfresh_def intro: sd_eq_sded›)
    then show "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ([], snd (cst.wl cs ! i))]⦈) ∧
       lframe (watcher.fp s ?e) s t ∧ (∀x∈watcher.blk s ?e. ¬ fst (heap_typing t x))"
      using fr ut by simp
  qed
qed

text ‹Disjointness facts of a represented watch table around the entries
  footprint of list ‹j›.›
lemma wl_ent_disjs:
  assumes r: "wl_rep s w WL" and j: "j < length WL"
  shows "ptr_span w ∩ watcher.fp s (ent s w j) = {}"
    and "⋀k. k < length WL ⟹ k ≠ j ⟹ ptr_span (ent s w k) ∩ watcher.fp s (ent s w j) = {}"
    and "⋀k. k < length WL ⟹ k ≠ j ⟹ watcher.blk s (ent s w k) ∩ watcher.fp s (ent s w j) = {}"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" using r by (auto simp: wl_rep_def)
  let ?cap = "unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  have cap: "length WL ≤ ?cap" by (rule wl_rep_cap[OF r])
  have cells: "∀k<?cap. root_ptr_valid (heap_typing s) (wdata s w +⇩p int k)" by (rule wlist.rep_cells[OF ls])
  have bound: "?cap * size_of TYPE(MsWatchList_C) ≤ addr_card" by (rule wlist.rep_bound[OF ls])
  have es: "ptr_span (ent s w k) ⊆ wlist.blk s w" if "k < length WL" for k
    by (rule ent_span_blk) (use cap that in simp)
  have wd: "watcher.blk s (ent s w k) ∩ wlist.fp s w = {}" if "k < length WL" for k
    using r that by (simp add: wl_rep_def)
  have bd: "watcher.blk s (ent s w k) ∩ watcher.blk s (ent s w k') = {}"
    if "k < length WL" "k' < length WL" "k ≠ k'" for k k'
    using r that by (simp add: wl_rep_def)
  have sw: "ptr_span w ∩ wlist.blk s w = {}" by (rule wlist.rep_disj[OF ls])
  have bf: "wlist.blk s w ⊆ wlist.fp s w" "ptr_span w ⊆ wlist.fp s w" by (auto simp: wlist.fp_def)
  show "ptr_span w ∩ watcher.fp s (ent s w j) = {}"
    using sw es[OF j] wd[OF j] bf by (auto simp: watcher.fp_def)
  fix k assume k: "k < length WL" "k ≠ j"
  have cd: "ptr_span (wdata s w +⇩p int k) ∩ ptr_span (wdata s w +⇩p int j) = {}"
    by (rule root_cells_disj[OF cells bound]) (use k j cap in auto)
  have "ptr_span (ent s w k) ∩ ptr_span (ent s w j) = {}"
    using cd wlist_entries_span[of "wdata s w +⇩p int k"] wlist_entries_span[of "wdata s w +⇩p int j"] by blast
  then show "ptr_span (ent s w k) ∩ watcher.fp s (ent s w j) = {}"
    using es[OF k(1)] wd[OF j] bf by (auto simp: watcher.fp_def)
  show "watcher.blk s (ent s w k) ∩ watcher.fp s (ent s w j) = {}"
    using bd[OF k(1) j k(2)] wd[OF k(1)] es[OF j] bf by (auto simp: watcher.fp_def)
qed

section ‹Releasing the components one by one›

text ‹After releasing the components ‹D› (starting from ‹s0›): the struct is
  valid, nothing outside the solver footprint changed, the other components
  are untouched, and the owned blocks of ‹D› are untyped.›
definition rel :: "MsSolver_C ptr ⇒ cst ⇒ comp set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "rel p cs D s0 s ≡ IS_VALID(MsSolver_C) s p ∧ lframe (sfp s0 p) s0 s ∧
     (∀c. c ∉ D ⟶ crep s p c cs ∧ cfp s p c = cfp s0 p c) ∧
     (∀c∈D. ∀x∈cblk s0 p c. ¬ fst (heap_typing s x))"

lemma ptr_val_notin_cfp: "OWN s p ⟹ ptr_val p ∉ cfp s p c"
  using OWN_cfp_span[of s p c] ptr_val_notin_fspan[of p c] ptr_span_self[of p] by blast

lemma rel_step:
  assumes R: "rel p cs D s0 s" and own: "OWN s0 p" and nd: "c ∉ D"
    and fr: "lframe (cfp s p c) s t" and ut: "∀x∈cblk s p c. ¬ fst (heap_typing t x)"
  shows "rel p cs (insert c D) s0 t"
proof -
  have v: "IS_VALID(MsSolver_C) s p" and f0: "lframe (sfp s0 p) s0 s"
    and oth: "⋀c'. c' ∉ D ⟹ crep s p c' cs ∧ cfp s p c' = cfp s0 p c'"
    and un: "⋀c'. c' ∈ D ⟹ ∀x∈cblk s0 p c'. ¬ fst (heap_typing s x)"
    using R by (auto simp: rel_def)
  have ce: "cfp s p c = cfp s0 p c" using oth[OF nd] by simp
  have be: "cblk s p c = cblk s0 p c" using ce by (simp add: cblk_def)
  have fr0: "lframe (cfp s0 p c) s t" using fr ce by simp
  have "¬ ptr_span p ⊆ cfp s0 p c" using ptr_val_notin_cfp[OF own, of c] ptr_span_self[of p] by blast
  then have vt: "IS_VALID(MsSolver_C) t p" by (rule lframe_valid_notin[OF fr0 _ v])
  have ft: "lframe (sfp s0 p) s0 t" using lframe_trans[OF f0 fr0] cfp_sfp[of s0 p c] by (auto elim: lframe_mono)
  have o: "crep t p c' cs ∧ cfp t p c' = cfp s0 p c'" if "c' ∉ insert c D" for c'
  proof -
    have c': "c' ≠ c" "c' ∉ D" using that by auto
    have "cfp s0 p c ∩ cfp s p c' = {}" using OWN_cfp_disj[OF own c'(1)[symmetric]] oth[OF c'(2)] by simp
    then show ?thesis using crep_frame[OF conjunct1[OF oth[OF c'(2)]] fr0] oth[OF c'(2)] by simp
  qed
  have u: "∀x∈cblk s0 p c'. ¬ fst (heap_typing t x)" if "c' ∈ insert c D" for c'
  proof (cases "c' = c")
    case True then show ?thesis using ut be by simp
  next
    case False
    then have c': "c' ∈ D" using that by simp
    have "cblk s0 p c' ∩ cfp s0 p c = {}" using OWN_cfp_disj[OF own False] cfp_split[of s0 p c'] by blast
    then show ?thesis using un[OF c'] lframe_typing_out[OF fr0] by (metis disjoint_iff)
  qed
  show ?thesis unfolding rel_def using vt ft o u by blast
qed

lemma rel_ivec:
  assumes R: "rel p cs D s0 s" and own: "OWN s0 p" and nd: "CI f ∉ D"
  shows "ms_vec_clear' (ivp p f) 1 ∙ s ⦃λr t. rel p cs (insert (CI f) D) s0 t⦄"
proof -
  have cr: "irep s (ivp p f) (iget f cs)"
    using R nd unfolding rel_def by (metis crep.simps(1))
  show ?thesis
    by (rule runs_to_weaken[OF ms_vec_clear'_spec[OF irep_rep[OF cr], of 1]], rule rel_step[OF R own nd])
       (auto simp: cblk_def int.fp_def)
qed

lemma rel_cvec:
  assumes R: "rel p cs D s0 s" and own: "OWN s0 p" and nd: "CC f ∉ D"
  shows "ms_cref_vec_clear' (cvp p f) 1 ∙ s ⦃λr t. rel p cs (insert (CC f) D) s0 t⦄"
proof -
  have cr: "cref.rep s (cvp p f) (cget f cs)"
    using R nd unfolding rel_def by (metis crep.simps(2))
  show ?thesis
    by (rule runs_to_weaken[OF ms_cref_vec_clear'_spec[OF cr, of 1]], rule rel_step[OF R own nd])
       (auto simp: cblk_def cref.fp_def)
qed

lemma rel_act:
  assumes R: "rel p cs D s0 s" and own: "OWN s0 p" and nd: "CAct ∉ D"
  shows "ms_real_vec_clear' (sact p) 1 ∙ s ⦃λr t. rel p cs (insert CAct D) s0 t⦄"
proof -
  have cr: "real.rep s (sact p) (map MsReal_C (act cs))"
    using R nd unfolding rel_def by (metis crep.simps(3))
  show ?thesis
    by (rule runs_to_weaken[OF ms_real_vec_clear'_spec[OF cr, of 1]], rule rel_step[OF R own nd])
       (auto simp: cblk_def real.fp_def)
qed

lemma rel_hp:
  assumes R: "rel p cs D s0 s" and own: "OWN s0 p" and nd: "CHp ∉ D"
  shows "ms_heap_release' (shp p) ∙ s ⦃λr t. rel p cs (insert CHp D) s0 t⦄"
proof -
  have cr: "heap_rep s (shp p) (hp cs, hix cs)"
    using R nd unfolding rel_def by (metis crep.simps(6))
  show ?thesis
    by (rule runs_to_weaken[OF ms_heap_release'_spec[OF cr]], rule rel_step[OF R own nd])
       (auto simp: cblk_def heap_fp_def)
qed

lemma rel_ar:
  assumes R: "rel p cs D s0 s" and own: "OWN s0 p" and nd: "CAr ∉ D"
  shows "ms_arena_release' (sar p) ∙ s ⦃λr t. rel p cs (insert CAr D) s0 t⦄"
proof -
  have cr: "arena_rep s (sar p) (ar cs)"
    using R nd unfolding rel_def by (metis crep.simps(5))
  show ?thesis
    by (rule runs_to_weaken[OF ms_arena_release'_spec[OF cr]], rule rel_step[OF R own nd])
       (auto simp: cblk_def)
qed

section ‹The loop over the watch lists›

text ‹Loop invariant after clearing lists ‹[0, i)›: the solver is represented
  with some watch table of the same length, only the watch-table footprint
  changed, the outer vector struct is unchanged, the remaining lists keep their
  blocks and the cleared lists' old blocks are untyped.›
definition wli :: "MsSolver_C ptr ⇒ cst ⇒ lifted_globals ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "wli p cs s0 i u ≡ unat i ≤ length (cst.wl cs) ∧
     (∃WL'. length WL' = length (cst.wl cs) ∧ solver_rep u p (cs⦇cst.wl := WL'⦈)) ∧
     lframe (wl_fp s0 (swl p)) s0 u ∧ heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C s0 (swl p) ∧
     (∀j. unat i ≤ j ⟶ j < length (cst.wl cs) ⟶
          watcher.blk u (ent s0 (swl p) j) = watcher.blk s0 (ent s0 (swl p) j)) ∧
     (∀k<unat i. ∀x∈watcher.blk s0 (ent s0 (swl p) k). ¬ fst (heap_typing u x))"

lemma wli_init: "solver_rep s p cs ⟹ wli p cs s 0 s"
  unfolding wli_def by (intro conjI exI[of _ "cst.wl cs"]) simp_all

lemma wli_step:
  assumes rep: "solver_rep s p cs" and I: "wli p cs s i u"
    and lt: "i < MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p))"
  shows "IS_VALID(MsWatchList_C) u (wdata s (swl p) +⇩p uint i)"
    and "ms_watcher_vec_clear' (PTR(MsWatcherVec_C) &(wdata s (swl p) +⇩p uint i→[''entries_C''])) 1 ∙ u
           ⦃λr t. wli p cs s (i + 1) t ∧ unat (i + 1) = Suc (unat i) ∧ IS_VALID(MsSolver_C) t p⦄"
proof -
  let ?w = "swl p" let ?n = "length (cst.wl cs)"
  obtain WL' where wl: "length WL' = ?n" and ru: "solver_rep u p (cs⦇cst.wl := WL'⦈)"
    using I by (auto simp: wli_def)
  have fu: "lframe (wl_fp s ?w) s u" and hu: "heap_MsWatchListVec_C u ?w = heap_MsWatchListVec_C s ?w"
    and bu: "⋀j. unat i ≤ j ⟹ j < ?n ⟹ watcher.blk u (ent s ?w j) = watcher.blk s (ent s ?w j)"
    and un: "∀k<unat i. ∀x∈watcher.blk s (ent s ?w k). ¬ fst (heap_typing u x)"
    using I by (simp_all add: wli_def)
  have r0: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  have r1: "wl_rep u ?w WL'" using solver_rep_wl[OF ru] by simp
  define j where "j = unat i"
  have n: "wsize s ?w = ?n" by (rule wl_rep_len[OF r0])
  have jl: "j < ?n" using lt hu n by (simp add: word_less_nat_alt j_def)
  have ui: "uint i = int j" by (simp only: j_def uint_nat)
  have i1: "unat (i + 1) = Suc j"
  proof -
    have "unat i + unat (1::64 word) < 2 ^ LENGTH(64)"
      using jl n unat_lt2p[of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C s ?w)"] by (simp add: j_def)
    then show ?thesis by (subst unat_add_lem[THEN iffD1]) (simp_all add: j_def)
  qed
  have eu: "ent u ?w j = ent s ?w j" using hu by simp
  have pe: "PTR(MsWatcherVec_C) &(wdata s ?w +⇩p uint i→[''entries_C'']) = ent u ?w j" using hu ui by simp
  obtain Ls where ls: "wlist.rep u ?w Ls" using wl_rep_wlist[OF r1] by blast
  have jc: "j < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C u ?w))"
    using wl_rep_cap[OF r1] wl jl by simp
  show "IS_VALID(MsWatchList_C) u (wdata s (swl p) +⇩p uint i)"
    using wlist.rep_cell_valid[OF ls jc] hu ui by simp
  let ?F = "watcher.fp s (ent s ?w j)"
  have bj: "watcher.blk u (ent s ?w j) = watcher.blk s (ent s ?w j)" using bu[of j] jl by (simp add: j_def)
  have fF: "watcher.fp u (ent u ?w j) = ?F" using bj eu by (simp add: watcher.fp_def)
  have jl': "j < length (cst.wl (cs⦇cst.wl := WL'⦈))" using wl jl by simp
  have cl: "ms_watcher_vec_clear' (ent u ?w j) 1 ∙ u ⦃λr t.
     solver_rep t p (cs⦇cst.wl := WL'[j := ([], snd (WL' ! j))]⦈) ∧
     lframe (watcher.fp u (ent u ?w j)) u t ∧ (∀x ∈ watcher.blk u (ent u ?w j). ¬ fst (heap_typing t x))⦄"
    using ms_watcher_vec_clear'_solver[OF ru jl'] by simp
  show "ms_watcher_vec_clear' (PTR(MsWatcherVec_C) &(wdata s (swl p) +⇩p uint i→[''entries_C''])) 1 ∙ u
           ⦃λr t. wli p cs s (i + 1) t ∧ unat (i + 1) = Suc (unat i) ∧ IS_VALID(MsSolver_C) t p⦄"
    unfolding pe
  proof (rule runs_to_weaken[OF cl], elim conjE)
    fix r t
    assume rt': "solver_rep t p (cs⦇cst.wl := WL'[j := ([], snd (WL' ! j))]⦈)"
      and fr0: "lframe (watcher.fp u (ent u ?w j)) u t"
      and ut0: "∀x∈watcher.blk u (ent u ?w j). ¬ fst (heap_typing t x)"
    have fr: "lframe ?F u t" using fr0 fF by simp
    have ut: "∀x∈watcher.blk s (ent s ?w j). ¬ fst (heap_typing t x)" using ut0 eu bj by simp
    have Fs: "?F ⊆ wl_fp s ?w" by (rule wl_ent_fp[OF r0 jl])
    have ft: "lframe (wl_fp s ?w) s t" using lframe_trans[OF fu fr] Fs by (auto elim: lframe_mono)
    have ht: "heap_MsWatchListVec_C t ?w = heap_MsWatchListVec_C s ?w"
      using heap_MsWatchListVec_C_lframe[OF fr] wl_ent_disjs(1)[OF r0 jl] hu by simp
    have bt: "watcher.blk t (ent s ?w j') = watcher.blk s (ent s ?w j')" if "Suc j ≤ j'" "j' < ?n" for j'
    proof -
      have "ptr_span (ent s ?w j') ∩ ?F = {}" by (rule wl_ent_disjs(2)[OF r0 jl]) (use that in simp_all)
      note vf = watcher.view_frame[OF fr this]
      have "watcher.blk u (ent s ?w j') = watcher.blk s (ent s ?w j')" using bu[of j'] that by (simp add: j_def)
      then show ?thesis using vf by (simp add: watcher.blk_def)
    qed
    have ut': "∀k<Suc j. ∀x∈watcher.blk s (ent s ?w k). ¬ fst (heap_typing t x)"
    proof (intro allI impI ballI)
      fix k x assume k: "k < Suc j" and x: "x ∈ watcher.blk s (ent s ?w k)"
      show "¬ fst (heap_typing t x)"
      proof (cases "k = j")
        case True then show ?thesis using ut x by simp
      next
        case False
        then have "watcher.blk s (ent s ?w k) ∩ ?F = {}" by (intro wl_ent_disjs(3)[OF r0 jl]) (use k jl in simp_all)
        then have xF: "x ∉ ?F" using x by blast
        have "k < j" using k False by simp
        then have "¬ fst (heap_typing u x)" using un x unfolding j_def by blast
        then show ?thesis using lframe_typing_out[OF fr xF] by simp
      qed
    qed
    show "wli p cs s (i + 1) t ∧ unat (i + 1) = Suc (unat i) ∧ IS_VALID(MsSolver_C) t p"
    proof -
      have ex: "∃WL''. length WL'' = ?n ∧ solver_rep t p (cs⦇cst.wl := WL''⦈)"
        using rt' wl by (intro exI[of _ "WL'[j := ([], snd (WL' ! j))]"]) simp
      show ?thesis
        unfolding wli_def i1 using jl ex ft ht bt ut' solver_rep_valid[OF rt'] i1 by (simp add: j_def)
    qed
  qed
qed

lemma wli_exit:
  assumes rep: "solver_rep s p cs" and I: "wli p cs s i u"
    and ge: "¬ i < MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p))"
  shows "unat i = length (cst.wl cs)"
proof -
  have "unat i ≤ length (cst.wl cs)" and hu: "heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C s (swl p)"
    using I by (simp_all add: wli_def)
  moreover have "wsize s (swl p) = length (cst.wl cs)" by (rule wl_rep_len[OF solver_rep_wl[OF rep]])
  ultimately show ?thesis using ge by (simp add: word_less_nat_alt)
qed

text ‹After the loop, releasing the watch-table block completes the watch
  lists component.›
lemma wli_done:
  assumes rep: "solver_rep s p cs" and I: "wli p cs s i u" and ie: "unat i = length (cst.wl cs)"
  shows "ms_watch_list_vec_clear' (swl p) 1 ∙ u ⦃λr t. rel p cs {CWl} s t⦄"
proof -
  let ?w = "swl p" let ?n = "length (cst.wl cs)"
  obtain WL' where wl: "length WL' = ?n" and ru: "solver_rep u p (cs⦇cst.wl := WL'⦈)"
    using I by (auto simp: wli_def)
  have fu: "lframe (wl_fp s ?w) s u" and hu: "heap_MsWatchListVec_C u ?w = heap_MsWatchListVec_C s ?w"
    and un: "∀k<?n. ∀x∈watcher.blk s (ent s ?w k). ¬ fst (heap_typing u x)"
    using I ie by (simp_all add: wli_def)
  have r0: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  have own: "OWN s p" by (rule solver_rep_OWN[OF rep])
  obtain Ls where ls: "wlist.rep u ?w Ls" using wl_rep_wlist[OF solver_rep_wl[OF ru]] by auto
  have fpe: "wlist.fp u ?w = wlist.fp s ?w" and ble: "wlist.blk u ?w = wlist.blk s ?w"
    using hu by (simp_all add: wlist.fp_def wlist.blk_def)
  have wsub: "wlist.fp s ?w ⊆ wl_fp s ?w" by (auto simp: wl_fp_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_watch_list_vec_clear'_spec[OF ls, of 1]], simp only: if_False one_neq_zero, elim conjE)
    fix r t
    assume fr0: "lframe (wlist.fp u ?w) u t" and ut0: "∀x∈wlist.blk u ?w. ¬ fst (heap_typing t x)"
    have fr: "lframe (wlist.fp s ?w) u t" using fr0 unfolding fpe .
    have ft: "lframe (wl_fp s ?w) s t" using lframe_trans[OF fu fr] wsub by (auto elim: lframe_mono)
    have cw: "cfp s p CWl = wl_fp s ?w" by simp
    have "¬ ptr_span p ⊆ wlist.fp s ?w" using ptr_val_notin_cfp[OF own, of CWl] ptr_span_self[of p] wsub by auto
    then have vt: "IS_VALID(MsSolver_C) t p" by (rule lframe_valid_notin[OF fr _ solver_rep_valid[OF ru]])
    have f2: "lframe (sfp s p) s t" using ft cfp_sfp[of s p CWl] by (auto elim: lframe_mono)
    have o: "crep t p c cs ∧ cfp t p c = cfp s p c" if "c ∉ {CWl}" for c
    proof -
      have "wl_fp s ?w ∩ cfp s p c = {}" using OWN_cfp_disj[OF own, of CWl c] that by simp
      then show ?thesis using crep_frame[OF solver_rep_crep[OF rep] ft] by simp
    qed
    have u: "∀x∈cblk s p CWl. ¬ fst (heap_typing t x)"
    proof
      fix x assume x: "x ∈ cblk s p CWl"
      then have x': "x ∈ wl_fp s ?w" "x ∉ ptr_span ?w" by (auto simp: cblk_def)
      show "¬ fst (heap_typing t x)"
      proof (cases "x ∈ wlist.fp s ?w")
        case True then have "x ∈ wlist.blk u ?w" using x'(2) ble by (simp add: wlist.fp_def)
        then show ?thesis using ut0 by blast
      next
        case False
        then obtain k where k: "k < ?n" "x ∈ watcher.blk s (ent s ?w k)"
          using x'(1) wl_rep_len[OF r0] by (auto simp: wl_fp_def)
        then show ?thesis using un lframe_typing_out[OF fr] False by auto
      qed
    qed
    show "rel p cs {CWl} s t" unfolding rel_def using vt f2 o u by blast
  qed
qed

lemma rel_final:
  assumes R: "rel p cs D s t" and all0: "set comps ⊆ D" and own: "OWN s p"
  defines "t' ≡ heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C t p)) t"
  shows "lframe (sfp s p) s t' ∧ (∀x ∈ sfp s p - ptr_span p. ¬ fst (heap_typing t' x)) ∧
         IS_VALID(MsSolver_C) t' p ∧ MsSolver_C.failed_C (heap_MsSolver_C t' p) = 1"
proof -
  have all: "⋀c. c ∈ D" using all0 comps_all by blast
  have v: "IS_VALID(MsSolver_C) t p" and f: "lframe (sfp s p) s t"
    and un: "⋀c. ∀x∈cblk s p c. ¬ fst (heap_typing t x)"
    using R all by (auto simp: rel_def)
  have eq: "t' = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (failed_C_update (λ_. 1) (heap_MsSolver_C t p)))) t"
    unfolding t'_def by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have f1: "lframe {ptr_val p} t t'" unfolding eq by (rule lframe_ded_solver0)
  have ty: "heap_typing t' = heap_typing t" by (simp add: eq)
  have "lframe (sfp s p) s t'"
    using lframe_trans[OF f f1] ptr_span_self[of p] span_sfp[of p s] by (auto elim: lframe_mono)
  moreover have "∀x ∈ sfp s p - ptr_span p. ¬ fst (heap_typing t' x)"
    using un ty by (auto simp: sfp_def)
  moreover have "IS_VALID(MsSolver_C) t' p" using v ty by simp
  moreover have "MsSolver_C.failed_C (heap_MsSolver_C t' p) = 1"
    unfolding t'_def by (simp add: heap_MsSolver_C.read_write_same)
  ultimately show ?thesis by blast
qed

lemmas rel_vcg =
  rel_ivec[where f=IAssigns, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IPolarity, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IDecision, simplified, THEN runs_to_weaken]
  rel_ivec[where f=ISeen, simplified, THEN runs_to_weaken]
  rel_ivec[where f=ILevels, simplified, THEN runs_to_weaken]
  rel_ivec[where f=ITrail, simplified, THEN runs_to_weaken]
  rel_ivec[where f=ITrailLim, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IDirties, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IStack, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IToclear, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IAssumptions, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IConflict, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IModel, simplified, THEN runs_to_weaken]
  rel_ivec[where f=IAddTmp, simplified, THEN runs_to_weaken]
  rel_cvec[where f=CReasons, simplified, THEN runs_to_weaken]
  rel_cvec[where f=CClauses, simplified, THEN runs_to_weaken]
  rel_cvec[where f=CLearnts, simplified, THEN runs_to_weaken]
  rel_act[THEN runs_to_weaken] rel_hp[THEN runs_to_weaken] rel_ar[THEN runs_to_weaken]

section ‹‹ms_solver_release››

theorem ms_solver_release'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_release' p ∙ s ⦃λr t. lframe (sfp s p) s t ∧
           (∀x ∈ sfp s p - ptr_span p. ¬ fst (heap_typing t x)) ∧
           IS_VALID(MsSolver_C) t p ∧ MsSolver_C.failed_C (heap_MsSolver_C t p) = 1⦄"
  unfolding ms_solver_release'_def
  apply runs_to_vcg
   apply (rule solver_rep_valid[OF rep])
  apply (rule runs_to_whileLoop[where I="λr u. ∃i. r = Result i ∧ wli p cs s i u"
                                  and R="measure (λ(i, u). length (cst.wl cs) - unat i)"])
  subgoal by simp
  subgoal using wli_init[OF rep] by simp
  subgoal premises q for a u
  proof -
    have I: "wli p cs s a u" using q(2) by simp
    have ie: "unat a = length (cst.wl cs)" by (rule wli_exit[OF rep I]) (use q(1) in simp)
    show ?thesis
      apply (simp only: case_exception_or_result_Result)
      supply rel_vcg[runs_to_vcg] wli_done[OF rep I ie, THEN runs_to_weaken, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(assumption | rule solver_rep_OWN[OF rep])?›)
      apply (all ‹(simp; fail)?›)
      subgoal premises P using P(21) by (simp add: rel_def)
      subgoal premises P using rel_final[OF P(21) _ solver_rep_OWN[OF rep]] by (simp add: comps_def)
      subgoal premises P using rel_final[OF P(21) _ solver_rep_OWN[OF rep]] P(22,23) by (simp add: comps_def)
      subgoal premises P using P(21) by (simp add: rel_def)
      subgoal premises P using rel_final[OF P(21) _ solver_rep_OWN[OF rep]] by (simp add: comps_def)
      done
  qed
  subgoal by simp
  subgoal premises q for a u
  proof -
    have I: "wli p cs s a u" using q(2) by simp
    have lt: "a < MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p))" using q(1) by simp
    have le: "unat a < length (cst.wl cs)"
      using lt I wl_rep_len[OF solver_rep_wl[OF rep]] by (simp add: wli_def word_less_nat_alt)
    note st = wli_step[OF rep I lt]
    show ?thesis
      apply runs_to_vcg
       apply (rule st(1))
      apply (rule runs_to_weaken[OF st(2)])
      apply (elim conjE)
      subgoal premises P for r t
        apply (insert P le)
        apply clarsimp
        apply runs_to_vcg
         apply auto
        done
      done
  qed
  done

text ‹Sanity check: a freshly initialised solver can be released; the
  composition only changes the struct itself and leaves it valid and failed.›
corollary ms_solver_init_release:
  assumes v: "IS_VALID(MsSolver_C) s p"
  shows "(do { ms_solver_init' p; ms_solver_release' p } :: (unit, unit, lifted_globals) spec_monad) ∙ s ⦃λr t.
           lframe (ptr_span p) s t ∧ IS_VALID(MsSolver_C) t p ∧ MsSolver_C.failed_C (heap_MsSolver_C t p) = 1⦄"
proof (rule runs_to_bind[OF runs_to_weaken[OF ms_solver_init'_spec[OF v]]], elim conjE, intro conjI allI impI)
  fix r t v
  assume rep: "solver_rep t p cs_init" and sf: "sfp t p = ptr_span p" and f0: "lframe (ptr_span p) s t"
  show "ms_solver_release' p ∙ t ⦃λr u. lframe (ptr_span p) s u ∧ IS_VALID(MsSolver_C) u p ∧
          MsSolver_C.failed_C (heap_MsSolver_C u p) = 1⦄"
    by (rule runs_to_weaken[OF ms_solver_release'_spec[OF rep]])
       (use f0 sf in ‹auto dest: lframe_trans›)
qed (simp_all add: default_unit_def unit_eq)

end
