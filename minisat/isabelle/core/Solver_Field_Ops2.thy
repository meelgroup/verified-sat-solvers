(* Solver-level adapters, second part: direct watch-list writes of the BCP
   code (dirty flag, watcher cells, entries size), relocation of the list
   array (ms_watch_list_vec_reserve on &solver->watches), spare lists and the
   watches.size write of new_var, and further vector operations on solver
   fields.  Style of Solver_Field_Ops: pre solver_rep s p cs, post solver_rep
   t p cs' with the exact cs' and sstep s p X t, or failure with t = s. *)
theory Solver_Field_Ops2
  imports Solver_Field_Ops Arena
begin

section ‹Premises of the order-heap lemmas›

text ‹The heap lemmas of ‹Solver_Field_Ops› take ‹nv ≤ |act|› and ‹|hix| ≤ nv›;
  both follow from W0.›
lemma solver_wf_heap_premises:
  "solver_wf cs ⟹ nv cs ≤ length (act cs) ∧ length (hix cs) ≤ nv cs"
  by (simp add: solver_wf_def W0_def)

section ‹Direct writes into the watch lists (BCP)›

text ‹Decoding of a watcher cell; ‹wenc ∘ wdec = id›.›
definition wdec :: "MsWatcher_C ⇒ watcher" where
  "wdec y ≡ (MsWatcher_C.reference_C y, sint (MsLit_C.x_C (blocker_C y)))"

lemma wenc_wdec[simp]: "wenc (wdec y) = y"
  by (cases y) (simp add: wenc_def wdec_def)

lemma wrange_wdec: "wrange [wdec y]"
  using sint_ge[of "MsLit_C.x_C (blocker_C y)"] sint_lt[of "MsLit_C.x_C (blocker_C y)"]
  by (simp add: wrange_def wdec_def)

lemma lframe_heap_MsWatchList_C_map_ent:
  "lframe (ptr_span (PTR(MsWatcherVec_C) &(c→[''entries_C'']))) s (heap_MsWatchList_C_map c f s)"
  unfolding heap_MsWatchList_C_map_def lframe_def heaps_agree_def
  using ptr_span_self[of "PTR(MsWatcherVec_C) &(c→[''entries_C''])"] wlist_entries_span[of c]
        ptr_span_disj_neq[of _ "PTR(MsWatcherVec_C) &(c→[''entries_C''])"]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma watcher_rep_cong:
  assumes "heap_MsWatcherVec_C t v = heap_MsWatcherVec_C s v" "heap_MsWatcher_C t = heap_MsWatcher_C s"
          "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  shows "watcher.rep t v xs = watcher.rep s v xs ∧ watcher.blk t v = watcher.blk s v"
  using assms by (simp add: watcher.rep_def watcher.blk_def)

text ‹A write confined to the entries vector of list ‹i› (its struct or its block).›
lemma solver_rep_entry_local:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  assumes fr: "lframe A s t" and A: "A ⊆ watcher.fp s (ent s (swl p) i)"
  assumes new: "watcher.rep t (ent s (swl p) i) (map wenc ws)" "wrange ws"
  assumes nb: "watcher.blk t (ent s (swl p) i) ⊆ watcher.blk s (ent s (swl p) i)"
  assumes gh: "ghost'state_'' t = ghost'state_'' s"
  assumes dirty: "(MsWatchList_C.dirty_C (heap_MsWatchList_C t (wdata s (swl p) +⇩p int i)) ≠ 0) = b"
  assumes ded: "sd_eq p s t"
  shows "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (ws, b)]⦈) ∧ sstep s p {} t"
proof -
  let ?e = "ent s (swl p) i"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  have efp: "watcher.fp s ?e ⊆ sfp s p" using wl_ent_fp[OF r i] cfp_sfp[of s p CWl] by simp
  have sf: "sfresh s (watcher.fp s ?e) {}" by (simp add: sfresh_def)
  have res: "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (ws, b)]⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_wl_entry[where B="{}" and X="{}", OF rep i fr _ sf _ new _ _ dirty sd_eq_sded[OF ded]])
       (use A nb gh in auto)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf efp subset_refl]]) (use A efp res in auto)
  show ?thesis using res st by blast
qed

text ‹‹lists[i].dirty = v›.›
lemma solver_rep_wl_dirty_write:
  fixes v :: "8 word"
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  defines "c ≡ wdata s (swl p) +⇩p int i"
  defines "t ≡ heap_MsWatchList_C_map c (λ_. MsWatchList_C.dirty_C_update (λ_. v) (heap_MsWatchList_C s c)) s"
  shows "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i), v ≠ 0)]⦈) ∧ sstep s p {} t ∧
         wdata t (swl p) = wdata s (swl p) ∧ heap_MsWatcherVec_C t = heap_MsWatcherVec_C s"
proof -
  let ?e = "ent s (swl p) i"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  have hv: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C s"
    by (simp add: t_def c_def heap_MsWatchList_C_map_def heap_MsWatchList_C_def)
  have hw: "heap_MsWatcher_C t = heap_MsWatcher_C s"
    by (simp add: t_def heap_MsWatchList_C_map_def heap_MsWatcher_C_def[abs_def] hv[unfolded t_def])
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsWatchList_C_map_def)
  note rc = watcher_rep_cong[OF _ hw ty, of ?e, unfolded hv, simplified]
  have fr: "lframe (ptr_span ?e) s t"
    unfolding t_def c_def by (rule lframe_heap_MsWatchList_C_map_ent)
  have dt: "MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = v"
    by (simp add: t_def heap_MsWatchList_C.read_write_same)
  have sd: "sd_eq p s t" by (simp add: sd_eq_def t_def heap_MsWatchList_C_map_def)
  have wd: "heap_MsWatchListVec_C t = heap_MsWatchListVec_C s"
    by (simp add: t_def heap_MsWatchList_C_map_def heap_MsWatchListVec_C_def[abs_def])
  have "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (fst (cst.wl cs ! i), v ≠ 0)]⦈) ∧ sstep s p {} t"
    by (rule solver_rep_entry_local[OF rep i fr _ _ _ _ ty(2) _ sd])
       (use we rc dt in ‹auto simp: watcher.fp_def c_def›)
  then show ?thesis using wd hv by simp
qed

text ‹‹entries[k] = y› for a cell of list ‹i› below its size.›
lemma solver_rep_wl_cell_write:
  fixes y :: MsWatcher_C
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)" and k: "k < length (fst (cst.wl cs ! i))"
  defines "q ≡ MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k"
  defines "t ≡ heap_MsWatcher_C_map q (λ_. y) s"
  shows "IS_VALID(MsWatcher_C) s q ∧
         solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ((fst (cst.wl cs ! i))[k := wdec y], snd (cst.wl cs ! i))]⦈) ∧
         sstep s p {} t ∧ wdata t (swl p) = wdata s (swl p) ∧ heap_MsWatcherVec_C t = heap_MsWatcherVec_C s"
proof -
  let ?e = "ent s (swl p) i" let ?ws = "fst (cst.wl cs ! i)"
  let ?d = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s ?e)"
  let ?cap = "unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s ?e))"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note wr = we[THEN conjunct1]
  have cap: "k < ?cap" using watcher.rep_cap[OF wr] k by simp
  have cv: "IS_VALID(MsWatcher_C) s q" using watcher.rep_cell_valid[OF wr cap] by (simp add: q_def)
  have csp: "ptr_span q ⊆ watcher.blk s ?e" using watcher.rep_cell_span[OF cap] by (simp add: q_def)
  have hv: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C s"
    by (simp add: t_def heap_MsWatcher_C_map_def)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsWatcher_C_map_def)
  have fr0: "lframe (ptr_span q) s t" unfolding t_def by (rule lframe_heap_MsWatcher_C_map0)
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?d +⇩p int j)" by (rule watcher.rep_cells[OF wr])
  have bound: "?cap * size_of TYPE(MsWatcher_C) ≤ addr_card" by (rule watcher.rep_bound[OF wr])
  have oth: "heap_MsWatcher_C t (?d +⇩p int j) = heap_MsWatcher_C s (?d +⇩p int j)"
    if "j < length (map wenc ?ws)" "j ≠ k" for j
  proof -
    have j: "j < ?cap" using that watcher.rep_cap[OF wr] by simp
    have "ptr_span (?d +⇩p int j) ∩ ptr_span q = {}"
      using root_cells_disj[OF cells bound j cap that(2)] by (simp add: q_def)
    then show ?thesis by (rule heap_MsWatcher_C_lframe[OF fr0])
  qed
  have nr: "watcher.rep t ?e ((map wenc ?ws)[k := y])"
    by (rule watcher.rep_set_cell[OF wr _ ty, THEN conjunct1])
       (use k oth in ‹simp_all add: hv t_def q_def heap_MsWatcher_C.read_write_same›)
  have nr': "watcher.rep t ?e (map wenc (?ws[k := wdec y]))" using nr by (simp add: map_update)
  have wra: "wrange (?ws[k := wdec y])"
    using we[THEN conjunct2] wrange_wdec[of y] by (auto simp: wrange_def dest: subsetD[OF set_update_subset_insert])
  have dt: "heap_MsWatchList_C t (wdata s (swl p) +⇩p int i) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)"
    by (simp add: t_def heap_MsWatcher_C_map_def heap_MsWatchList_C_def)
  have H3: "(MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)) ≠ 0) = snd (cst.wl cs ! i)"
    using r i by (auto simp: wl_rep_def dest!: wlist.rep_cell_val[where i=i]) 
  have sd: "sd_eq p s t" by (simp add: sd_eq_def t_def heap_MsWatcher_C_map_def)
  have wd: "heap_MsWatchListVec_C t = heap_MsWatchListVec_C s"
    by (simp add: t_def heap_MsWatcher_C_map_def heap_MsWatchListVec_C_def[abs_def])
  have "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (?ws[k := wdec y], snd (cst.wl cs ! i))]⦈) ∧ sstep s p {} t"
    by (rule solver_rep_entry_local[OF rep i fr0 _ nr' wra _ ty(2) _ sd])
       (use csp dt H3 in ‹auto simp: watcher.fp_def watcher.blk_def hv›)
  then show ?thesis using wd hv cv by simp
qed

lemma wl_rep_dirty:
  "wl_rep s w WL ⟹ i < length WL ⟹ (MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s w +⇩p int i)) ≠ 0) = snd (WL ! i)"
  by (auto simp: wl_rep_def dest!: wlist.rep_cell_val[where i=i])

text ‹‹list->entries.size = g size› (‹= j›, ‹-1›), shrinking list ‹i›.›
lemma solver_rep_wl_size_write:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  defines "c ≡ wdata s (swl p) +⇩p int i"
  defines "n ≡ unat (g (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) i))))"
  defines "t ≡ heap_MsWatchList_C_map c (λ_. entries_C_update (MsWatcherVec_C.size_C_update g) (heap_MsWatchList_C s c)) s"
  assumes k: "n ≤ length (fst (cst.wl cs ! i))"
  shows "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (take n (fst (cst.wl cs ! i)), snd (cst.wl cs ! i))]⦈) ∧
         sstep s p {} t ∧ wdata t (swl p) = wdata s (swl p) ∧
         MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent s (swl p) i)) =
           MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i))"
proof -
  let ?e = "ent s (swl p) i" let ?ws = "fst (cst.wl cs ! i)"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note wr = we[THEN conjunct1]
  have hv: "heap_MsWatcherVec_C t = (heap_MsWatcherVec_C s)(?e := MsWatcherVec_C.size_C_update g (heap_MsWatcherVec_C s ?e))"
    by (simp add: t_def c_def heap_MsWatchList_C_map_def heap_MsWatchList_C_def fun_eq_iff)
  have hw: "heap_MsWatcher_C t = heap_MsWatcher_C s"
    by (simp add: t_def heap_MsWatchList_C_map_def heap_MsWatcher_C_def[abs_def])
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsWatchList_C_map_def)
  have fr: "lframe (ptr_span ?e) s t"
    unfolding t_def c_def by (rule lframe_heap_MsWatchList_C_map_ent)
  have nr: "watcher.rep t ?e (take n (map wenc ?ws)) ∧ watcher.blk t ?e = watcher.blk s ?e"
    by (rule watcher.rep_truncate[OF wr ty, THEN conjunct1, THEN conjI])
       (use k in ‹simp_all add: hv hw n_def watcher.blk_def›)
  have dt: "MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = MsWatchList_C.dirty_C (heap_MsWatchList_C s c)"
    by (simp add: t_def heap_MsWatchList_C.read_write_same)
  have sd: "sd_eq p s t" by (simp add: sd_eq_def t_def heap_MsWatchList_C_map_def)
  have wd: "heap_MsWatchListVec_C t = heap_MsWatchListVec_C s"
    by (simp add: t_def heap_MsWatchList_C_map_def heap_MsWatchListVec_C_def[abs_def])
  have wra: "wrange (take n ?ws)" using we[THEN conjunct2] by (auto simp: wrange_def dest: in_set_takeD)
  have "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (take n ?ws, snd (cst.wl cs ! i))]⦈) ∧ sstep s p {} t"
    by (rule solver_rep_entry_local[OF rep i fr _ _ wra _ ty(2) _ sd])
       (use nr dt wl_rep_dirty[OF r i] in ‹auto simp: watcher.fp_def c_def take_map›)
  then show ?thesis using wd hv by simp
qed

section ‹Watch lists under relocation of the list array›

text ‹A watcher vector whose struct moved from ‹v› to ‹v'› (same struct value)
  while its block was not touched.›
lemma watcher_rep_move:
  assumes r: "watcher.rep s v xs"
      and hv: "heap_MsWatcherVec_C t v' = heap_MsWatcherVec_C s v"
      and vv: "IS_VALID(MsWatcherVec_C) t v'"
      and fr: "lframe A s t" and dis: "A ∩ watcher.blk s v = {}"
      and dv: "ptr_span v' ∩ watcher.blk s v = {}"
  shows "watcher.rep t v' xs ∧ watcher.blk t v' = watcher.blk s v"
proof -
  let ?d = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v)"
  let ?cap = "unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v))"
  have blk: "watcher.blk t v' = watcher.blk s v" by (simp add: watcher.blk_def hv)
  have cell: "ptr_span (?d +⇩p int j) ∩ A = {}" if "j < ?cap" for j
    using watcher.rep_cell_span[OF that] dis by blast
  have root: "root_ptr_valid (heap_typing t) (?d +⇩p int j)" if "j < ?cap" for j
  proof -
    have "∀a∈ptr_span (?d +⇩p int j). heap_typing t a = heap_typing s a"
      using cell[OF that] lframe_typing_out[OF fr] by blast
    then show ?thesis using root_ptr_valid_frame watcher.rep_cells[OF r] that by blast
  qed
  have vals: "heap_MsWatcher_C t (?d +⇩p int j) = heap_MsWatcher_C s (?d +⇩p int j)" if "j < ?cap" for j
    by (rule heap_MsWatcher_C_lframe[OF fr]) (use cell[OF that] in blast)
  have gh: "?d ≠ NULL ⟹ ghost'state_'' t (ptr_val ?d) = ghost'state_'' s (ptr_val ?d)"
    using watcher.rep_data_in_blk[OF r] dis fr by (auto simp: lframe_def)
  have "watcher.rep t v' xs"
    using r vv hv root vals gh blk dv watcher.rep_cap[OF r]
    unfolding watcher.rep_def by (auto split: if_splits)
  then show ?thesis using blk by simp
qed

lemma wl_rep_move:
  assumes r: "wl_rep s w WL"
  assumes nr: "⋀Ls. wlist.rep s w Ls ⟹ wlist.rep t w Ls"
  assumes fr: "lframe (wlist.fp s w ∪ wlist.blk t w) s t" and fs: "fresh_in s (wlist.fp s w) (wlist.blk t w)"
  assumes sp: "ptr_span w ∩ wlist.blk t w = {}"
  shows "wl_rep t w WL ∧ wl_fp t w ⊆ wl_fp s w ∪ wlist.blk t w"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" "length Ls = length WL"
      "∀i<length WL. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (WL ! i)"
    using r by (auto simp: wl_rep_def)
  have lt: "wlist.rep t w Ls" by (rule nr[OF ls(1)])
  let ?A = "wlist.fp s w ∪ wlist.blk t w"
  have szs: "wsize t w = wsize s w" using wlist.rep_len[OF lt] wlist.rep_len[OF ls(1)] by simp
  have capt: "length WL ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t w))"
    using wlist.rep_cap[OF lt] ls(2) by simp
  have bdis: "watcher.blk s (ent s w i) ∩ ?A = {}" if i: "i < length WL" for i
  proof -
    have d1: "watcher.blk s (ent s w i) ∩ wlist.fp s w = {}" using r i by (simp add: wl_rep_def)
    have ty: "∀x∈watcher.blk s (ent s w i). fst (heap_typing s x)"
      using watcher.rep_typed[OF wl_rep_entry[OF r i, THEN conjunct1]] by (auto simp: watcher.fp_def)
    have "watcher.blk s (ent s w i) ∩ wlist.blk t w = {}" using fs d1 ty by (auto simp: fresh_in_def)
    then show ?thesis using d1 by blast
  qed
  have ent_t: "ptr_span (ent t w i) ⊆ wlist.blk t w" if "i < length WL" for i
    by (rule ent_span_blk) (use capt that in simp)
  have ev: "heap_MsWatcherVec_C t (ent t w i) = heap_MsWatcherVec_C s (ent s w i)" if i: "i < length WL" for i
  proof -
    have "heap_MsWatchList_C t (wdata t w +⇩p int i) = heap_MsWatchList_C s (wdata s w +⇩p int i)"
      using wlist.rep_cell_val[OF lt, of i] wlist.rep_cell_val[OF ls(1), of i] ls(2) i by simp
    then have "entries_C (heap_MsWatchList_C t (wdata t w +⇩p int i)) =
               entries_C (heap_MsWatchList_C s (wdata s w +⇩p int i))" by simp
    then show ?thesis by (simp add: heap_MsWatchList_C_def)
  qed
  have evalid: "IS_VALID(MsWatcherVec_C) t (ent t w i)" if i: "i < length WL" for i
  proof -
    have "root_ptr_valid (heap_typing t) (wdata t w +⇩p int i)"
      using wlist.rep_cells[OF lt] capt i by simp
    then have "IS_VALID(MsWatchList_C) t (wdata t w +⇩p int i)" by (rule core.root_ptr_valid_ptr_valid)
    then show ?thesis
      by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
  qed
  have em: "watcher.rep t (ent t w i) (map wenc (fst (WL ! i))) ∧ watcher.blk t (ent t w i) = watcher.blk s (ent s w i)"
    if i: "i < length WL" for i
    by (rule watcher_rep_move[OF wl_rep_entry[OF r i, THEN conjunct1] ev[OF i] evalid[OF i] fr])
       (use bdis[OF i] ent_t[OF i] in blast)+
  have wl: "wl_rep t w WL"
    unfolding wl_rep_def
  proof (intro conjI allI impI)
    show "∃Ls. wlist.rep t w Ls ∧ length Ls = length WL ∧ (∀i<length WL. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (WL ! i))"
      using lt ls by blast
  next
    fix i assume i: "i < length WL"
    show "watcher.rep t (ent t w i) (map wenc (fst (WL ! i)))" using em[OF i] by simp
    show "wrange (fst (WL ! i))" using wl_rep_entry[OF r i] by simp
    show "watcher.blk t (ent t w i) ∩ wlist.fp t w = {}"
      using em[OF i] bdis[OF i] sp by (auto simp: wlist.fp_def)
  next
    fix i j assume "i < length WL" "j < length WL" "i ≠ j"
    then show "watcher.blk t (ent t w i) ∩ watcher.blk t (ent t w j) = {}"
      using em r by (simp add: wl_rep_def)
  qed
  have "wl_fp t w ⊆ wl_fp s w ∪ wlist.blk t w"
    using em szs wl_rep_len[OF r] by (auto simp: wl_fp_def wlist.fp_def)
  then show ?thesis using wl by simp
qed

lemma wlist_rep_unique:
  assumes a: "wlist.rep s w Ls" and b: "wlist.rep s w Ls'"
  shows "Ls' = Ls"
  by (rule nth_equalityI)
     (use wlist.rep_len[OF a] wlist.rep_len[OF b] wlist.rep_cell_val[OF a] wlist.rep_cell_val[OF b] in auto)

lemma ms_watch_list_vec_reserve'_spec_sd:
  assumes rep: "wlist.rep s v xs" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ wlist.blk s v = {}"
  shows "ms_watch_list_vec_reserve' v mc ∙ s ⦃λr t. sd_eq p s t ∧
    ((r = Result 1 ∧ wlist.rep t v xs ∧ unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t v)) ∧
       lframe (wlist.fp s v ∪ wlist.blk t v) s t ∧ fresh_in s (wlist.fp s v) (wlist.blk t v) ∧
       (unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_watch_list_vec_reserve'_sd[OF rep pv dj] ms_watch_list_vec_reserve'_spec[OF rep]])

lemma wlist_blk_cblk: "wl_rep s (swl p) WL ⟹ wlist.blk s (swl p) ⊆ cblk s p CWl"
  using wl_rep_wlist[of s "swl p" WL] wlist.rep_disj[of s "swl p"]
  by (fastforce simp: cblk_def wl_fp_def wlist.fp_def)

lemma solver_rep_wl_dj: "solver_rep s p cs ⟹ ptr_span p ∩ wlist.blk s (swl p) = {}"
  using solver_rep_cblk_span[of s p cs CWl] wlist_blk_cblk[OF solver_rep_wl] by blast

text ‹‹ms_watch_list_vec_reserve(&solver->watches, mc)›: the list structs (with
  their embedded entries vectors) move to the new block.›
lemma ms_watch_list_vec_reserve'_solver:
  assumes rep: "solver_rep s p cs"
  shows "ms_watch_list_vec_reserve' (swl p) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧
      unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t (swl p))) ∧
      sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  let ?w = "swl p"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s ?w Ls" using wl_rep_wlist[OF r] by blast
  have fps: "wl_fp s ?w ⊆ sfp s p" using cfp_sfp[of s p CWl] by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watch_list_vec_reserve'_spec_sd[OF ls solver_rep_valid[OF rep]
                                    solver_rep_wl_dj[OF rep]]])
    subgoal premises P for res t
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      have o: "wlist.rep t ?w Ls" "unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t ?w))"
              "lframe (wlist.fp s ?w ∪ wlist.blk t ?w) s t" "fresh_in s (wlist.fp s ?w) (wlist.blk t ?w)"
              "sd_eq p s t"
        using P True by auto
      have nr: "⋀Ls'. wlist.rep s ?w Ls' ⟹ wlist.rep t ?w Ls'" using o(1) wlist_rep_unique[OF ls] by blast
      note m = wl_rep_move[OF r nr o(3) o(4) wlist.rep_disj[OF o(1)]]
      have sf: "sfresh s (wl_fp s ?w) (wlist.blk t ?w)"
        by (rule sfresh_mono[OF fresh_in_sfresh[OF o(4)]]) (auto simp: wl_fp_def)
      have res: "solver_rep t p (cs⦇cst.wl := cst.wl cs⦈) ∧ sfp t p ⊆ sfp s p ∪ wlist.blk t ?w"
        by (rule solver_rep_upd_wl[OF rep o(3) _ sf _ m[THEN conjunct1] m[THEN conjunct2] sd_eq_sded[OF o(5)]])
           (auto simp: wl_fp_def)
      have st: "sstep s p {} t"
        by (rule sstepI[OF o(3) _ sfresh_mono[OF sf fps subset_refl]]) (use fps res in ‹auto simp: wl_fp_def›)
      show ?thesis using True res st o(2) by simp
    qed
    done
qed

section ‹Writes of non-int vector structs through ‹heap_MsSolver_C_map››

lemma solver_read_act[simp]: "MsSolver_C.activity_C (heap_MsSolver_C s p) = heap_MsRealVec_C s (sact p)"
  by (simp add: heap_MsSolver_C_def)

lemma solver_read_wlv_upd:
  "heap_MsSolver_C (heap_MsWatchListVec_C_map (swl p) (λ_. y) s) p = watches_C_update (λ_. y) (heap_MsSolver_C s p)"
  apply (simp only: heap_MsSolver_C_def heap_MsHeap_C_def heap_MsArena_C_def heap_MsWatchListVec_C.read_write_same)
  apply (simp add: heap_MsWatchListVec_C_map_def)
  done

lemma solver_map_absorb_wlv:
  "heap_MsSolver_C_map p (λ_. X) (heap_MsWatchListVec_C_map (swl p) (λ_. a) s) = heap_MsSolver_C_map p (λ_. X) s"
  by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def heap_MsArena_C_map_def heap_MsWatchListVec_C_map_def o_def)

lemma solver_map_wlv:
  "heap_MsSolver_C_map p (λ_. watches_C_update f (heap_MsSolver_C s p)) s =
   heap_MsWatchListVec_C_map (swl p) (λ_. f (heap_MsWatchListVec_C s (swl p))) s"
proof -
  let ?t = "heap_MsWatchListVec_C_map (swl p) (λ_. f (heap_MsWatchListVec_C s (swl p))) s"
  have rd: "heap_MsSolver_C ?t p = watches_C_update f (heap_MsSolver_C s p)"
  proof -
    have aux: "watches_C_update (λ_. f (watches_C X)) X = watches_C_update f X" for X
      by (cases X) simp
    show ?thesis using aux[of "heap_MsSolver_C s p"] by (simp add: solver_read_wlv_upd)
  qed
  have "heap_MsSolver_C_map p (λ_. watches_C_update f (heap_MsSolver_C s p)) s =
        heap_MsSolver_C_map p (λ_. watches_C_update f (heap_MsSolver_C s p)) ?t"
    by (rule solver_map_absorb_wlv[symmetric])
  also have "… = ?t" by (rule heap_MsSolver_C.write_same) (simp add: rd)
  finally show ?thesis .
qed

subsection ‹Spare cells of the list array (‹new_var›)›

lemma wl_rep_spare:
  assumes r: "wl_rep s w WL" and k: "length WL ≤ k" "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  assumes fr: "lframe A s t" and A: "A ⊆ ptr_span (wdata s w +⇩p int k)"
  assumes ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  shows "wl_rep t w WL ∧ wl_fp t w = wl_fp s w ∧ heap_MsWatchListVec_C t w = heap_MsWatchListVec_C s w"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" "length Ls = length WL"
      "∀i<length WL. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (WL ! i)"
    using r by (auto simp: wl_rep_def)
  let ?cap = "unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  let ?c = "λj. wdata s w +⇩p int j"
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?c j)" by (rule wlist.rep_cells[OF ls(1)])
  have bound: "?cap * size_of TYPE(MsWatchList_C) ≤ addr_card" by (rule wlist.rep_bound[OF ls(1)])
  have ck: "ptr_span (?c k) ⊆ wlist.blk s w" by (rule wlist.rep_cell_span[OF k(2)])
  have wsp: "ptr_span w ∩ A = {}" using wlist.rep_disj[OF ls(1)] ck A by blast
  have hw: "heap_MsWatchListVec_C t w = heap_MsWatchListVec_C s w" by (rule heap_MsWatchListVec_C_lframe[OF fr wsp])
  have cj: "ptr_span (?c j) ∩ A = {}" if "j < length WL" for j
  proof -
    have "j < ?cap" "j ≠ k" using that k wl_rep_cap[OF r] by auto
    then show ?thesis using root_cells_disj[OF cells bound _ k(2)] A by blast
  qed
  have lt: "wlist.rep t w Ls ∧ wlist.blk t w = wlist.blk s w ∧ wlist.fp t w = wlist.fp s w"
    by (rule wlist.rep_update[OF ls(1) ty]) (use hw ls wlist.rep_len[OF ls(1)] wlist.rep_cap[OF ls(1)]
          wlist.rep_cell_val[OF ls(1)] cj heap_MsWatchList_C_lframe[OF fr] in auto)
  have edis: "A ∩ watcher.fp s (ent s w j) = {}" if j: "j < length WL" for j
  proof -
    have "ptr_span (ent s w j) ⊆ ptr_span (?c j)" by (rule wlist_entries_span)
    moreover have "watcher.blk s (ent s w j) ∩ wlist.fp s w = {}" using r j by (simp add: wl_rep_def)
    ultimately show ?thesis using cj[OF j] ck A by (auto simp: watcher.fp_def wlist.fp_def)
  qed
  have ef: "watcher.rep t (ent s w j) (map wenc (fst (WL ! j))) ∧ watcher.fp t (ent s w j) = watcher.fp s (ent s w j) ∧
            watcher.blk t (ent s w j) = watcher.blk s (ent s w j)" if j: "j < length WL" for j
    using watcher.rep_frame[OF wl_rep_entry[OF r j, THEN conjunct1] fr edis[OF j]] by simp
  have eq_ent: "⋀j. ent t w j = ent s w j" using hw by simp
  have "wl_rep t w WL"
    unfolding wl_rep_def eq_ent using lt ls ef r by (auto simp: wl_rep_def)
  moreover have "wl_fp t w = wl_fp s w"
    using lt ef hw wl_rep_len[OF r] by (auto simp: wl_fp_def eq_ent)
  ultimately show ?thesis using hw by simp
qed

text ‹An effect confined to the spare cell ‹k› of the list array.›
lemma solver_rep_wl_spare:
  assumes rep: "solver_rep s p cs"
      and k: "wsize s (swl p) ≤ k" "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  assumes fr: "lframe A s t" and A: "A ⊆ ptr_span (wdata s (swl p) +⇩p int k)"
  assumes ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s" and ded: "sd_eq p s t"
  shows "solver_rep t p cs ∧ sstep s p {} t ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)"
proof -
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note m = wl_rep_spare[OF r _ k(2) fr A ty] 
  have m': "wl_rep t (swl p) (cst.wl cs) ∧ wl_fp t (swl p) = wl_fp s (swl p) ∧
            heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)"
    by (rule m) (use k wl_rep_len[OF r] in simp)
  have ck: "ptr_span (wdata s (swl p) +⇩p int k) ⊆ wl_fp s (swl p)"
    using wlist.rep_cell_span[OF k(2)] by (auto simp: wl_fp_def wlist.fp_def)
  have fps: "wl_fp s (swl p) ⊆ sfp s p" using cfp_sfp[of s p CWl] by simp
  have sf: "sfresh s (wl_fp s (swl p)) {}" by (simp add: sfresh_def)
  have res: "solver_rep t p (cs⦇cst.wl := cst.wl cs⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_wl[where B="{}" and X="{}", OF rep fr _ sf _ m'[THEN conjunct1] _ sd_eq_sded[OF ded]])
       (use A ck m' in auto)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use A ck fps res in auto)
  show ?thesis using res st m' by simp
qed

lemma wl_rep_extend:
  fixes M :: "64 word"
  assumes r: "wl_rep s w WL" and m: "length WL ≤ unat M" "unat M ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  assumes spare: "⋀k. length WL ≤ k ⟹ k < unat M ⟹
      MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s w k)) = NULL ∧
      MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s w k)) = 0 ∧
      MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s (ent s w k)) = 0 ∧
      MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s w +⇩p int k)) = 0"
  defines "t ≡ heap_MsWatchListVec_C_map w (λ_. MsWatchListVec_C.size_C_update (λ_. M) (heap_MsWatchListVec_C s w)) s"
  shows "wl_rep t w (WL @ replicate (unat M - length WL) ([], False)) ∧ wl_fp t w = wl_fp s w"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" "length Ls = length WL"
      "∀i<length WL. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (WL ! i)"
    using r by (auto simp: wl_rep_def)
  let ?n = "length WL" let ?WL' = "WL @ replicate (unat M - length WL) ([], False)"
  let ?c = "λj. wdata s w +⇩p int j"
  let ?ys = "Ls @ map (λj. heap_MsWatchList_C s (?c j)) [?n..<unat M]"
  have hw: "heap_MsWatchListVec_C t w = MsWatchListVec_C.size_C_update (λ_. M) (heap_MsWatchListVec_C s w)"
    by (simp add: t_def heap_MsWatchListVec_C.read_write_same)
  have hl: "heap_MsWatchList_C t = heap_MsWatchList_C s"
    by (simp add: t_def heap_MsWatchListVec_C_map_def heap_MsWatchList_C_def[abs_def])
  have hv: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C s" by (simp add: t_def heap_MsWatchListVec_C_map_def)
  have hc: "heap_MsWatcher_C t = heap_MsWatcher_C s"
    by (simp add: t_def heap_MsWatchListVec_C_map_def heap_MsWatcher_C_def[abs_def])
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsWatchListVec_C_map_def)
  have lt: "wlist.rep t w ?ys ∧ wlist.blk t w = wlist.blk s w ∧ wlist.fp t w = wlist.fp s w"
    by (rule wlist.rep_update[OF ls(1) ty]) 
       (use hw hl m ls(2) wlist.rep_cell_val[OF ls(1)] in ‹auto simp: nth_append›)
  have eq_ent: "⋀j. ent t w j = ent s w j" using hw by simp
  have len': "length ?WL' = unat M" using m by simp
  have old: "watcher.rep t (ent s w i) (map wenc (fst (WL ! i))) ∧ watcher.blk t (ent s w i) = watcher.blk s (ent s w i)"
    if "i < ?n" for i
    using watcher_rep_cong[OF hv[THEN fun_cong] hc ty, of "ent s w i"] wl_rep_entry[OF r that] by simp
  have new: "watcher.rep t (ent s w i) [] ∧ watcher.blk t (ent s w i) = {}" if "?n ≤ i" "i < unat M" for i
  proof -
    have rc: "root_ptr_valid (heap_typing t) (?c i)" using wlist.rep_cells[OF ls(1)] m that ty by simp
    have "IS_VALID(MsWatchList_C) t (?c i)" by (rule core.root_ptr_valid_ptr_valid[OF rc])
    then have v: "IS_VALID(MsWatcherVec_C) t (ent s w i)"
      by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
    show ?thesis by (rule watcher.rep_empty[OF v]) (use spare[OF that] hv in simp_all)
  qed
  have wl: "wl_rep t w ?WL'"
    unfolding wl_rep_def eq_ent
  proof (intro conjI allI impI)
    show "∃Ls. wlist.rep t w Ls ∧ length Ls = length ?WL' ∧ (∀i<length ?WL'. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (?WL' ! i))"
      using lt ls m spare by (intro exI[of _ ?ys]) (auto simp: nth_append)
  next
    fix i assume i: "i < length ?WL'"
    show "watcher.rep t (ent s w i) (map wenc (fst (?WL' ! i)))"
      using old new i len' by (cases "i < ?n") (auto simp: nth_append)
    show "wrange (fst (?WL' ! i))"
      using wl_rep_entry[OF r] i len' by (cases "i < ?n") (auto simp: nth_append wrange_def)
    show "watcher.blk t (ent s w i) ∩ wlist.fp t w = {}"
      using old new i len' lt r by (cases "i < ?n") (auto simp: wl_rep_def)
  next
    fix i j assume "i < length ?WL'" "j < length ?WL'" "i ≠ j"
    then show "watcher.blk t (ent s w i) ∩ watcher.blk t (ent s w j) = {}"
      using old new len' r by (cases "i < ?n"; cases "j < ?n") (auto simp: wl_rep_def)
  qed
  have u: "(⋃i<unat M. watcher.blk t (ent s w i)) = (⋃i<?n. watcher.blk s (ent s w i))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x ∈ (⋃i<unat M. watcher.blk t (ent s w i))"
    then obtain i where i: "i < unat M" "x ∈ watcher.blk t (ent s w i)" by blast
    then have "i < ?n" using new[of i] by (cases "i < ?n") auto
    then show "x ∈ (⋃i<?n. watcher.blk s (ent s w i))" using i old by blast
  next
    fix x assume "x ∈ (⋃i<?n. watcher.blk s (ent s w i))"
    then obtain i where i: "i < ?n" "x ∈ watcher.blk s (ent s w i)" by blast
    then show "x ∈ (⋃i<unat M. watcher.blk t (ent s w i))"
      using old[OF i(1)] m(1) by (intro UN_I[of i]) auto
  qed
  have "wl_fp t w = wl_fp s w"
    using u lt hw wl_rep_len[OF r] by (simp add: wl_fp_def eq_ent)
  then show ?thesis using wl by simp
qed

text ‹‹solver->watches.size = M› after the spare lists ‹[|wl|, M)› were
  initialised empty and clean (‹new_var›).›
lemma solver_rep_wl_size_ext:
  fixes M :: "64 word"
  assumes rep: "solver_rep s p cs"
  assumes m: "length (cst.wl cs) ≤ unat M" "unat M ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  assumes spare: "⋀k. length (cst.wl cs) ≤ k ⟹ k < unat M ⟹
      MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) k)) = NULL ∧
      MsWatcherVec_C.size_C (heap_MsWatcherVec_C s (ent s (swl p) k)) = 0 ∧
      MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s (ent s (swl p) k)) = 0 ∧
      MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int k)) = 0"
  defines "t ≡ heap_MsSolver_C_map p (λ_. watches_C_update (MsWatchListVec_C.size_C_update (λ_. M)) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇cst.wl := cst.wl cs @ replicate (unat M - length (cst.wl cs)) ([], False)⦈) ∧ sstep s p {} t"
proof -
  let ?w = "swl p"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  have t: "t = heap_MsWatchListVec_C_map ?w (λ_. MsWatchListVec_C.size_C_update (λ_. M) (heap_MsWatchListVec_C s ?w)) s"
    unfolding t_def by (rule solver_map_wlv)
  note e = wl_rep_extend[OF r m spare, folded t]
  have fr: "lframe (ptr_span ?w) s t" unfolding t by (rule lframe_heap_MsWatchListVec_C_map0)
  have sd: "sd_eq p s t" by (simp add: t sd_eq_def heap_MsWatchListVec_C_map_def)
  have fps: "wl_fp s ?w ⊆ sfp s p" using cfp_sfp[of s p CWl] by simp
  have sf: "sfresh s (wl_fp s ?w) {}" by (simp add: sfresh_def)
  have res: "solver_rep t p (cs⦇cst.wl := cst.wl cs @ replicate (unat M - length (cst.wl cs)) ([], False)⦈) ∧
             sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_wl[where B="{}" and X="{}", OF rep fr _ sf _ e[THEN conjunct1] _ sd_eq_sded[OF sd]])
       (use e wl_fp_span[of ?w s] in auto)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use wl_fp_span[of ?w s] fps res in auto)
  show ?thesis using res st by simp
qed

lemma solver_rep_wvec_upd_spare:
  assumes rep: "solver_rep s p cs"
      and k: "wsize s (swl p) ≤ k" "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
      and f: "⋀q. q ≠ ent s (swl p) k ⟹ f (heap_MsWatcherVec_C s) q = heap_MsWatcherVec_C s q"
  shows "solver_rep (heap_MsWatcherVec_C_update f s) p cs ∧ sstep s p {} (heap_MsWatcherVec_C_update f s)"
proof -
  have fr: "lframe (ptr_span (ent s (swl p) k)) s (heap_MsWatcherVec_C_update f s)"
    by (rule lframe_heap_MsWatcherVec_C_upd0) (rule f)
  show ?thesis
    using solver_rep_wl_spare[OF rep k fr wlist_entries_span] by (simp add: sd_eq_def)
qed

text ‹‹ms_watcher_vec_init(&watches[k].entries)› for a spare list ‹k›.›
lemma ms_watcher_vec_init'_solver_spare:
  assumes rep: "solver_rep s p cs"
      and k: "wsize s (swl p) ≤ k" "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  shows "ms_watcher_vec_init' (ent s (swl p) k) ∙ s ⦃λr t. solver_rep t p cs ∧ sstep s p {} t ∧
     heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
     MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent s (swl p) k)) = NULL ∧
     MsWatcherVec_C.size_C (heap_MsWatcherVec_C t (ent s (swl p) k)) = 0 ∧
     MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (ent s (swl p) k)) = 0 ∧
     MsWatchList_C.dirty_C (heap_MsWatchList_C t (wdata s (swl p) +⇩p int k)) = MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int k))⦄"
proof -
  let ?c = "wdata s (swl p) +⇩p int k" let ?e = "ent s (swl p) k"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s (swl p) Ls" using wl_rep_wlist[OF r] by blast
  have rc: "root_ptr_valid (heap_typing s) ?c" using wlist.rep_cells[OF ls] k by simp
  have "IS_VALID(MsWatchList_C) s ?c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  then have v: "IS_VALID(MsWatcherVec_C) s ?e"
    by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
  show ?thesis
    unfolding ms_watcher_vec_init'_def
    apply runs_to_vcg
    subgoal by (rule v)
    subgoal by (rule solver_rep_wvec_upd_spare[OF rep k, THEN conjunct1]) (simp add: fun_upd_apply)
    subgoal by (rule solver_rep_wvec_upd_spare[OF rep k, THEN conjunct2]) (simp add: fun_upd_apply)
    subgoal by (simp add: heap_MsWatchList_C_def)
    done
qed

text ‹‹watches[k].dirty = v› for a spare list ‹k›.›
lemma solver_rep_wl_spare_dirty_write:
  fixes v :: "8 word"
  assumes rep: "solver_rep s p cs"
      and k: "wsize s (swl p) ≤ k" "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  defines "c ≡ wdata s (swl p) +⇩p int k"
  defines "t ≡ heap_MsWatchList_C_map c (λ_. MsWatchList_C.dirty_C_update (λ_. v) (heap_MsWatchList_C s c)) s"
  shows "solver_rep t p cs ∧ sstep s p {} t ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
         heap_MsWatcherVec_C t = heap_MsWatcherVec_C s ∧ MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = v"
proof -
  have hv: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C s"
    by (simp add: t_def c_def heap_MsWatchList_C_map_def heap_MsWatchList_C_def)
  have fr: "lframe (ptr_span (ent s (swl p) k)) s t"
    unfolding t_def c_def by (rule lframe_heap_MsWatchList_C_map_ent)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsWatchList_C_map_def)
  have sd: "sd_eq p s t" by (simp add: sd_eq_def t_def heap_MsWatchList_C_map_def)
  have dt: "MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = v"
    by (simp add: t_def heap_MsWatchList_C.read_write_same)
  show ?thesis
    using solver_rep_wl_spare[OF rep k fr wlist_entries_span ty sd] hv dt by simp
qed

section ‹Size writes of solver vectors (shrink, or grow by one spare cell)›

text ‹‹v->size = g size› with the new size ‹n› either at most the old size,
  or one more than the old size when the spare cell at index ‹size› has been
  written: in both cases the new contents are ‹take n (xs @ [cell size])›.›

lemma take_Suc_append1: "take (Suc (length xs)) (xs @ [x]) = xs @ [x]"
  by simp

lemma solver_rep_ivec_size_upd:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns"
  defines "v ≡ ivp p f"
  defines "n ≡ unat (g (MsIntVec_C.size_C (heap_MsIntVec_C s v)))"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p int (length (iget f cs)))"
  defines "t ≡ heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update g (h v))) s"
  assumes n: "n ≤ length (iget f cs) ∨
              (n = Suc (length (iget f cs)) ∧ length (iget f cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)))"
  shows "solver_rep t p (iupd f (λxs. take n (xs @ [sint (heap_w32 s c)])) cs) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  let ?xs = "iget f cs" let ?ys = "take n (?xs @ [sint (heap_w32 s c)])"
  have len: "length ?xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C s v))"
    using int.rep_len[OF ir[THEN conjunct1]] by (simp add: v_def)
  have cap: "length ?xs ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))"
    using int.rep_cap[OF ir[THEN conjunct1]] by (simp add: v_def)
  have ly: "length ?ys = n" using n by auto
  have nr: "int.rep t v (map word_of_int ?ys) ∧ int.blk t v = int.blk s v ∧ int.fp t v = int.fp s v"
    by (rule int.rep_update[OF ir[THEN conjunct1, folded v_def]])
       (use n cap int.rep_cell_val[OF ir[THEN conjunct1, folded v_def]]
        in ‹auto simp: t_def c_def n_def fun_upd_apply nth_append less_Suc_eq›)
  have ra: "irange ?ys"
    using ir[THEN conjunct2] sint_ge[of "heap_w32 s c"] sint_lt[of "heap_w32 s c"]
    by (auto simp: irange_def dest!: in_set_takeD)
  have fr: "lframe (ptr_span v) s t"
    unfolding t_def by (rule lframe_heap_MsIntVec_C_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (iupd f (λ_. ?ys) cs) ∧ sstep s p {} t"
    by (rule solver_rep_ivec_step[OF rep fr[unfolded v_def] _ _ _ nr[THEN conjunct1, unfolded v_def] ra, where B="{}"])
       (use f solver_rep_tcap[OF rep] nr in ‹auto simp: int.fp_def fresh_in_def t_def v_def sd_eq_def fun_upd_apply›)
  then show ?thesis using iupd_comp[of f "λxs. take n (xs @ [sint (heap_w32 s c)])" cs] by simp
qed

lemma solver_rep_assigns_size_upd:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "v ≡ ivp p IAssigns"
  defines "n ≡ unat (g (MsIntVec_C.size_C (heap_MsIntVec_C s v)))"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p int (length (ass cs)))"
  defines "t ≡ heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update g (h v))) s"
  assumes n: "n ≤ length (ass cs) ∨
              (n = Suc (length (ass cs)) ∧ length (ass cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)))"
  shows "solver_rep t p (cs⦇ass := take n (ass cs @ [sint (heap_w32 s c)]), nv := n⦈) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of IAssigns]
  have ira: "int.rep s v (map word_of_int (ass cs))" using ir by (simp add: v_def)
  let ?xs = "ass cs" let ?ys = "take n (?xs @ [sint (heap_w32 s c)])"
  have cap: "length ?xs ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))"
    using int.rep_cap[OF ira] by simp
  have ly: "length ?ys = n" using n by auto
  have nr: "int.rep t v (map word_of_int ?ys) ∧ int.blk t v = int.blk s v ∧ int.fp t v = int.fp s v"
    by (rule int.rep_update[OF ira])
       (use n cap int.rep_cell_val[OF ira]
        in ‹auto simp: t_def c_def n_def fun_upd_apply nth_append less_Suc_eq›)
  have ra: "irange ?ys"
    using ir[THEN conjunct2] sint_ge[of "heap_w32 s c"] sint_lt[of "heap_w32 s c"]
    by (auto simp: irange_def dest!: in_set_takeD)
  have fr: "lframe (ptr_span v) s t"
    unfolding t_def by (rule lframe_heap_MsIntVec_C_upd0) (simp add: fun_upd_apply)
  have sf: "sfresh s (int.fp s v) {}" by (simp add: sfresh_def)
  have fps: "int.fp s v ⊆ sfp s p" using cfp_sfp[of s p "CI IAssigns"] by (simp add: v_def)
  have res: "solver_rep t p (cs⦇ass := ?ys, nv := length ?ys⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_assigns[where B="{}" and X="{}", OF rep fr[unfolded v_def] _ sf[unfolded v_def]])
       (use nr ra in ‹auto simp: int.fp_def irep_def t_def v_def sdedI›)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl]]) (use fps res in ‹auto simp: int.fp_def›)
  show ?thesis using res st ly by simp
qed

lemma solver_rep_cvec_size_upd:
  fixes g :: "64 word ⇒ 64 word" and f :: cvf
  assumes rep: "solver_rep s p cs"
  defines "v ≡ cvp p f"
  defines "n ≡ unat (g (MsCRefVec_C.size_C (heap_MsCRefVec_C s v)))"
  defines "c ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s v) +⇩p int (length (cget f cs))"
  defines "t ≡ heap_MsCRefVec_C_update (λh. h(v := MsCRefVec_C.size_C_update g (h v))) s"
  assumes n: "n ≤ length (cget f cs) ∨
              (n = Suc (length (cget f cs)) ∧ length (cget f cs) < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)))"
  shows "solver_rep t p (cupd f (λxs. take n (xs @ [heap_w32 s c])) cs) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_cvec[OF rep, of f]
  let ?xs = "cget f cs" let ?ys = "take n (?xs @ [heap_w32 s c])"
  have cap: "length ?xs ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v))"
    using cref.rep_cap[OF ir] by (simp add: v_def)
  have nr: "cref.rep t v ?ys ∧ cref.blk t v = cref.blk s v ∧ cref.fp t v = cref.fp s v"
    by (rule cref.rep_update[OF ir[folded v_def]])
       (use n cap cref.rep_cell_val[OF ir[folded v_def]]
        in ‹auto simp: t_def c_def n_def fun_upd_apply nth_append less_Suc_eq›)
  have fr: "lframe (ptr_span v) s t"
    unfolding t_def by (rule lframe_heap_MsCRefVec_C_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (cupd f (λ_. ?ys) cs) ∧ sstep s p {} t"
    by (rule solver_rep_cvec_step[OF rep fr[unfolded v_def] _ _ _ nr[THEN conjunct1, unfolded v_def], where B="{}"])
       (use nr in ‹auto simp: cref.fp_def fresh_in_def t_def v_def sd_eq_def›)
  then show ?thesis using cupd_comp[of f "λxs. take n (xs @ [heap_w32 s c])" cs] by simp
qed

lemma solver_rep_act_size_upd:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "v ≡ sact p"
  defines "n ≡ unat (g (MsRealVec_C.size_C (heap_MsRealVec_C s v)))"
  defines "c ≡ MsRealVec_C.data_C (heap_MsRealVec_C s v) +⇩p int (length (act cs))"
  defines "t ≡ heap_MsRealVec_C_update (λh. h(v := MsRealVec_C.size_C_update g (h v))) s"
  assumes n: "n ≤ length (act cs) ∨
              (n = Suc (length (act cs)) ∧ length (act cs) < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v)))"
  shows "solver_rep t p (cs⦇act := take n (act cs @ [MsReal_C.bits_C (heap_MsReal_C s c)])⦈) ∧ sstep s p {} t"
proof -
  note ir = solver_rep_act[OF rep]
  let ?xs = "act cs" let ?ys = "take n (?xs @ [MsReal_C.bits_C (heap_MsReal_C s c)])"
  have cap: "length ?xs ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v))"
    using real.rep_cap[OF ir] by (simp add: v_def)
  have nr: "real.rep t v (map MsReal_C ?ys) ∧ real.blk t v = real.blk s v ∧ real.fp t v = real.fp s v"
    by (rule real.rep_update[OF ir[folded v_def]])
       (use n cap real.rep_cell_val[OF ir[folded v_def]]
        in ‹auto simp: t_def c_def n_def fun_upd_apply nth_append less_Suc_eq›)
  have fr: "lframe (ptr_span v) s t"
    unfolding t_def by (rule lframe_heap_MsRealVec_C_upd0) (simp add: fun_upd_apply)
  show ?thesis
    by (rule solver_rep_act_step[OF rep fr[unfolded v_def] _ _ _ nr[THEN conjunct1, unfolded v_def], where B="{}"])
       (use nr in ‹auto simp: real.fp_def fresh_in_def t_def v_def sd_eq_def›)
qed

subsection ‹The same writes through ‹heap_MsSolver_C_map››

fun csfld :: "cvf ⇒ (MsCRefVec_C ⇒ MsCRefVec_C) ⇒ MsSolver_C ⇒ MsSolver_C" where
  "csfld CReasons = reasons_C_update"
| "csfld CClauses = clauses_C_update"
| "csfld CLearnts = learnts_C_update"

fun cfld :: "cvf ⇒ MsSolver_C ⇒ MsCRefVec_C" where
  "cfld CReasons = reasons_C"
| "cfld CClauses = clauses_C"
| "cfld CLearnts = learnts_C"

lemma solver_read_cvec_upd:
  "heap_MsSolver_C (heap_MsCRefVec_C_update (λh. h(cvp p f := y)) s) p = csfld f (λ_. y) (heap_MsSolver_C s p)"
  by (cases f) (simp_all add: heap_MsSolver_C_def heap_MsHeap_C_def heap_MsArena_C_def field_lvalue_def)

lemma solver_map_absorb_cvec:
  "heap_MsSolver_C_map p (λ_. X) (heap_MsCRefVec_C_update (λh. h(cvp p f := a)) s) = heap_MsSolver_C_map p (λ_. X) s"
  by (cases f) (simp_all add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def heap_MsArena_C_map_def
                              heap_MsWatchListVec_C_map_def)

lemma csfld_comp: "csfld f (λ_. gv (heap_MsCRefVec_C s (cvp p f))) (heap_MsSolver_C s p) = csfld f gv (heap_MsSolver_C s p)"
proof -
  have "csfld f (λ_. gv (cfld f x)) x = csfld f gv x" for x by (cases f; cases x) simp_all
  moreover have "cfld f (heap_MsSolver_C s p) = heap_MsCRefVec_C s (cvp p f)" by (cases f) simp_all
  ultimately show ?thesis by metis
qed

lemma solver_map_cvec:
  "heap_MsSolver_C_map p (λ_. csfld f gv (heap_MsSolver_C s p)) s =
   heap_MsCRefVec_C_update (λh. h(cvp p f := gv (heap_MsCRefVec_C s (cvp p f)))) s"
proof -
  let ?t = "heap_MsCRefVec_C_update (λh. h(cvp p f := gv (heap_MsCRefVec_C s (cvp p f)))) s"
  have rd: "heap_MsSolver_C ?t p = csfld f gv (heap_MsSolver_C s p)"
    by (simp add: solver_read_cvec_upd csfld_comp)
  have "heap_MsSolver_C_map p (λ_. csfld f gv (heap_MsSolver_C s p)) s =
        heap_MsSolver_C_map p (λ_. csfld f gv (heap_MsSolver_C s p)) ?t"
    by (rule solver_map_absorb_cvec[symmetric])
  also have "… = ?t" by (rule heap_MsSolver_C.write_same) (simp add: rd)
  finally show ?thesis .
qed

lemma solver_map_act:
  "heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update gv (heap_MsSolver_C s p)) s =
   heap_MsRealVec_C_update (λh. h(sact p := gv (heap_MsRealVec_C s (sact p)))) s"
proof -
  let ?t = "heap_MsRealVec_C_update (λh. h(sact p := gv (heap_MsRealVec_C s (sact p)))) s"
  have aux: "MsSolver_C.activity_C_update (λ_. gv (MsSolver_C.activity_C x)) x = MsSolver_C.activity_C_update gv x" for x
    by (cases x) simp
  have rd: "heap_MsSolver_C ?t p = MsSolver_C.activity_C_update gv (heap_MsSolver_C s p)"
    using aux[of "heap_MsSolver_C s p"]
    by (simp add: heap_MsSolver_C_def heap_MsHeap_C_def heap_MsArena_C_def field_lvalue_def)
  have ab: "heap_MsSolver_C_map p (λ_. X) ?t = heap_MsSolver_C_map p (λ_. X) s" for X
    by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def heap_MsArena_C_map_def heap_MsWatchListVec_C_map_def)
  have "heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update gv (heap_MsSolver_C s p)) s =
        heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update gv (heap_MsSolver_C s p)) ?t"
    by (rule ab[symmetric])
  also have "… = ?t" by (rule heap_MsSolver_C.write_same) (simp add: rd)
  finally show ?thesis .
qed

lemma upd_self_ivec: "heap_MsIntVec_C_update (λh. h(v := gg (heap_MsIntVec_C s v))) s = heap_MsIntVec_C_update (λh. h(v := gg (h v))) s"
  by (cases s) simp
lemma upd_self_cvec: "heap_MsCRefVec_C_update (λh. h(v := gg (heap_MsCRefVec_C s v))) s = heap_MsCRefVec_C_update (λh. h(v := gg (h v))) s"
  by (cases s) simp
lemma upd_self_rvec: "heap_MsRealVec_C_update (λh. h(v := gg (heap_MsRealVec_C s v))) s = heap_MsRealVec_C_update (λh. h(v := gg (h v))) s"
  by (cases s) simp

text ‹‹solver->f.size = g size› for the solver's own fields (struct-map form).›
lemma solver_rep_ivec_size_map:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns"
  defines "n ≡ unat (g (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p f))))"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int (length (iget f cs)))"
  defines "t ≡ heap_MsSolver_C_map p (λ_. isfld f (MsIntVec_C.size_C_update g) (heap_MsSolver_C s p)) s"
  assumes n: "n ≤ length (iget f cs) ∨
              (n = Suc (length (iget f cs)) ∧ length (iget f cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f))))"
  shows "solver_rep t p (iupd f (λxs. take n (xs @ [sint (heap_w32 s c)])) cs) ∧ sstep s p {} t"
  using solver_rep_ivec_size_upd[OF rep f, of g] n
  unfolding t_def solver_map_ivec upd_self_ivec n_def c_def by simp

lemma solver_rep_cvec_size_map:
  fixes g :: "64 word ⇒ 64 word" and f :: cvf
  assumes rep: "solver_rep s p cs"
  defines "n ≡ unat (g (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p f))))"
  defines "c ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int (length (cget f cs))"
  defines "t ≡ heap_MsSolver_C_map p (λ_. csfld f (MsCRefVec_C.size_C_update g) (heap_MsSolver_C s p)) s"
  assumes n: "n ≤ length (cget f cs) ∨
              (n = Suc (length (cget f cs)) ∧ length (cget f cs) < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p f))))"
  shows "solver_rep t p (cupd f (λxs. take n (xs @ [heap_w32 s c])) cs) ∧ sstep s p {} t"
  using solver_rep_cvec_size_upd[OF rep, where f=f and g=g] n
  unfolding t_def solver_map_cvec upd_self_cvec n_def c_def by simp

lemma solver_rep_act_size_map:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "n ≡ unat (g (MsRealVec_C.size_C (heap_MsRealVec_C s (sact p))))"
  defines "c ≡ MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p int (length (act cs))"
  defines "t ≡ heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update (MsRealVec_C.size_C_update g) (heap_MsSolver_C s p)) s"
  assumes n: "n ≤ length (act cs) ∨
              (n = Suc (length (act cs)) ∧ length (act cs) < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p))))"
  shows "solver_rep t p (cs⦇act := take n (act cs @ [MsReal_C.bits_C (heap_MsReal_C s c)])⦈) ∧ sstep s p {} t"
  using solver_rep_act_size_upd[OF rep, of g] n
  unfolding t_def solver_map_act upd_self_rvec n_def c_def by simp

section ‹Writes into the spare capacity of cref and activity vectors›

lemma solver_rep_cvec_spare:
  fixes y :: "32 word"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "length (cget f cs) ≤ nat k"
      "nat k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p f)))"
  defines "c ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p k"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ heap_w32 t c = y ∧ solver_rep t p cs ∧ sstep s p {} t"
proof -
  note ir = solver_rep_cvec[OF rep, of f]
  let ?v = "cvp p f"
  have kk: "k = int (nat k)" using k by simp
  have cv: "IS_VALID(32 word) s c"
    using cref.rep_cell_valid[OF ir k(3)] by (subst c_def, subst kk) simp
  have csp: "ptr_span c ⊆ cref.blk s ?v"
    using cref.rep_cell_span[OF k(3)] by (subst c_def, subst kk) simp
  have nr: "cref.rep t ?v (take (length (cget f cs)) (cget f cs))"
    apply (rule cref.rep_truncate[OF ir, THEN conjunct1])
    using k cref.cell_cc_neq[OF ir, of _ "nat k"] cref.rep_cap[OF ir] cref.rep_len[OF ir]
    by (auto simp: t_def c_def fun_upd_apply)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (cupd f (λ_. cget f cs) cs) ∧ sstep s p {} t"
    by (rule solver_rep_cvec_step[OF rep fr _ _ _ _, where B="{}"])
       (use csp nr in ‹auto simp: cref.fp_def fresh_in_def t_def cref.blk_def sd_eq_def›)
  then show ?thesis using cv by (simp add: t_def)
qed

lemma solver_rep_act_spare:
  fixes y :: MsReal_C
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "length (act cs) ≤ nat k"
      "nat k < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))"
  defines "c ≡ MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p k"
  defines "t ≡ heap_MsReal_C_update (λh. h(c := y)) s"
  shows "IS_VALID(MsReal_C) s c ∧ heap_MsReal_C t c = y ∧ solver_rep t p cs ∧ sstep s p {} t"
proof -
  note ir = solver_rep_act[OF rep]
  let ?v = "sact p"
  have kk: "k = int (nat k)" using k by simp
  have cv: "IS_VALID(MsReal_C) s c"
    using real.rep_cell_valid[OF ir k(3)] by (subst c_def, subst kk) simp
  have csp: "ptr_span c ⊆ real.blk s ?v"
    using real.rep_cell_span[OF k(3)] by (subst c_def, subst kk) simp
  have nr: "real.rep t ?v (take (length (act cs)) (map MsReal_C (act cs)))"
    apply (rule real.rep_truncate[OF ir, THEN conjunct1])
    using k real.cell_cc_neq[OF ir, of _ "nat k"] real.rep_cap[OF ir] real.rep_len[OF ir]
    by (auto simp: t_def c_def fun_upd_apply)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_MsReal_C_upd0) (simp add: fun_upd_apply)
  have "solver_rep t p (cs⦇act := act cs⦈) ∧ sstep s p {} t"
    by (rule solver_rep_act_step[OF rep fr _ _ _ _, where B="{}"])
       (use csp nr in ‹auto simp: real.fp_def fresh_in_def t_def real.blk_def sd_eq_def›)
  then show ?thesis using cv by (simp add: t_def)
qed

section ‹‹ms_vec_copy› into an integer field of the solver›

lemma ms_vec_copy'_sd:
  assumes rd: "int.rep s dst ys" and pv: "IS_VALID(MsSolver_C) s p" and dj: "ptr_span p ∩ int.blk s dst = {}"
  shows "ms_vec_copy' src dst ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_copy'_def
  supply ms_vec_reserve'_sd_vcg[OF rd pv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def; fail)?›)
  apply (rule runs_to_partial_whileLoop[where I="λ_ u. sd_eq p s u"])
     apply (simp_all add: sd_eq_def)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: sd_eq_def)?›)
  done

lemma irange_sint_map: "irange (map sint (ws :: 32 word list))"
  unfolding irange_def
proof
  fix x assume "x ∈ set (map sint ws)"
  then obtain w :: "32 word" where "x = sint w" by auto
  then show "- (2 ^ 31) ≤ x ∧ x < 2 ^ 31" using sint_ge[of w] sint_lt[of w] by simp
qed

text ‹‹ms_vec_copy(src, &solver->f)› (‹analyze_toclear›, ‹model›, ‹assumptions›);
  ‹src› is any vector whose footprint is disjoint from the field's, e.g. another
  field of the solver (‹solver_rep_ivec_fp_disj›).›
lemma ms_vec_copy'_solver:
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns" "f ≠ ITrail"
  assumes rs: "int.rep s src xs" and dis: "int.fp s src ∩ int.fp s (ivp p f) = {}"
  shows "ms_vec_copy' src (ivp p f) ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (iupd f (λ_. map sint xs) cs) ∧ int.rep t src xs ∧ sstep s p {} t) ∨
     (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have ne: "src ≠ ivp p f" using dis ptr_span_self[of src] by (auto simp: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF
             ms_vec_copy'_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep] solver_rep_ivec_dj[OF rep], of src]
             ms_vec_copy'_spec[OF rs ir[THEN conjunct1]]]])
     apply (use dis in blast)
    subgoal for r t
      using ne solver_rep_ivec_step[OF rep, where A="int.fp s (ivp p f) ∪ int.blk t (ivp p f)" and t=t and
              B="int.blk t (ivp p f)" and X="{}" and xs="map sint xs" and f=f] irange_sint_map[of xs]
      by (auto simp: f woi_sint_comp)
    done
qed

lemma solver_rep_ivec_fp_disj:
  "solver_rep s p cs ⟹ f ≠ g ⟹ int.fp s (ivp p f) ∩ int.fp s (ivp p g) = {}"
  using solver_rep_cfp_disj[of s p cs "CI f" "CI g"] by simp

section ‹Arena operations on ‹&solver->arena››

subsection ‹‹ms_arena_free››

lemma ms_arena_free'_sd: "ms_arena_free' a r ∙ s ?⦃λres t. sd_eq p s t⦄"
  unfolding ms_arena_free'_def
  by runs_to_vcg (simp_all add: sd_eq_def heap_MsArena_C_map_def heap_MsAllocation_C_map_def heap_MsClause_C_map_def)

lemma ms_arena_free'_solver:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_arena_free' (sar p) r ∙ s ⦃λres t.
     if free_ok (ar cs) r
     then res = Result 1 ∧ solver_rep t p (cs⦇ar := afree (ar cs) r⦈) ∧ sstep s p {} t
     else res = Result 0 ∧ t = s⦄"
proof -
  note ar = solver_rep_arena[OF rep]
  have fps: "arena_fp s (sar p) ⊆ sfp s p" using cfp_sfp[of s p CAr] by simp
  have afp: "alloc.fp s (sar p) ⊆ arena_fp s (sar p)" by (simp add: arena_fp_def)
  have sf: "sfresh s (arena_fp s (sar p)) {}" by (simp add: sfresh_def)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_arena_free'_sd[where p=p] ms_arena_free'_spec[OF ar wf]]])
    subgoal premises P for res t
    proof (cases "free_ok (ar cs) r")
      case False then show ?thesis using P by simp
    next
      case True
      have o: "res = Result 1" "arena_rep t (sar p) (afree (ar cs) r)" "arena_fp t (sar p) = arena_fp s (sar p)"
              "lframe (alloc.fp s (sar p)) s t" "sd_eq p s t"
        using P True by auto
      have res: "solver_rep t p (cs⦇ar := afree (ar cs) r⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
        by (rule solver_rep_upd_arena[where B="{}" and X="{}", OF rep o(4) _ sf _ o(2) _ sd_eq_sded[OF o(5)]])
           (use afp o(3) in auto)
      have st: "sstep s p {} t"
        by (rule sstepI[OF o(4) _ sfresh_mono[OF sf fps subset_refl]]) (use afp fps res in auto)
      show ?thesis using True o res st by simp
    qed
    done
qed

end
