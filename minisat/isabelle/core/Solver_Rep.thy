(* Solver-level representation relation (isabelle/INVARIANTS.md 1.5, 1.9).
   solver_rep s p cs relates the MsSolver struct at p (c/minisat_solver.h)
   to the frozen heap-free record cs :: cst of Solver_State.  It is built from
   the proved component representations: vec_inst interpretations (Vectors),
   wl_rep (watch lists, defined here), arena_rep (Arena_Rep) and heap_rep
   (Heap_Rep).  The 21 owned sub-objects are enumerated by the datatype comp;
   each has a field span (fspan, inside ptr_span p, pairwise disjoint by the
   clang layout), a footprint cfp (field span plus owned blocks) and its
   blocks cblk = cfp - fspan.  OWN: blocks pairwise disjoint and outside the
   struct.  sfp = ptr_span p ∪ all blocks.

   Frames: lframe (Vectors) says nothing about the dedicated heap of the
   MsSolver struct (its scalar fields) when the changed region meets
   ptr_span p, which every field operation does.  The update lemmas therefore
   take sded p s t (dedicated_heap_MsSolver_C unchanged) as an explicit
   premise; see solver_rep_upd. *)
theory Solver_Rep
  imports Heap Arena_Rep "../theories/Solver_State"
begin

section ‹Interval arithmetic for field offsets›

lemma intvl_off_disj:
  assumes "a + n ≤ b" "b + m ≤ addr_card"
  shows "{x + of_nat a ..+ n} ∩ {(x::addr) + of_nat b ..+ m} = {}"
proof (rule ccontr)
  assume "{x + of_nat a ..+ n} ∩ {x + of_nat b ..+ m} ≠ {}"
  then obtain k l where kl: "k < n" "l < m" "x + of_nat a + of_nat k = x + of_nat b + of_nat l"
    by (auto simp: intvl_def)
  then have e: "(of_nat (a + k) :: addr) = of_nat (b + l)" by (simp add: add.assoc)
  have "a + k < 2^64" "b + l < 2^64" using assms kl by (simp_all add: addr_card)
  then have "a + k = b + l" using e by (metis of_nat_inverse len64)
  then show False using assms kl by simp
qed

lemma intvl_off_sub:
  assumes "a + n ≤ m"
  shows "{x + of_nat a ..+ n} ⊆ {(x::addr) ..+ m}"
proof
  fix y assume "y ∈ {x + of_nat a ..+ n}"
  then obtain k where k: "k < n" "y = x + of_nat a + of_nat k" by (auto simp: intvl_def)
  then have "y = x + of_nat (a + k)" by (simp add: add.assoc)
  then show "y ∈ {x ..+ m}" using k assms by (auto simp: intvl_def intro!: exI[of _ "a + k"])
qed

lemma intvl_off_notin:
  assumes "0 < a" "a + n ≤ addr_card"
  shows "(x::addr) ∉ {x + of_nat a ..+ n}"
  using intvl_off_disj[of 0 1 a n x] assms intvl_self[of "Suc 0" x] by auto

section ‹Sub-objects of the solver›

datatype ivf = IAssigns | IPolarity | IDecision | ISeen | ILevels | ITrail | ITrailLim | IDirties
  | IStack | IToclear | IAssumptions | IConflict | IModel | IAddTmp

datatype cvf = CReasons | CClauses | CLearnts

text ‹The owned sub-objects: 14 ‹MsIntVec›, 3 ‹MsCRefVec›, the activity
  ‹MsRealVec›, the watch lists, the arena and the order heap.›
datatype comp = CI ivf | CC cvf | CAct | CWl | CAr | CHp

fun ivname :: "ivf ⇒ char list" where
  "ivname IAssigns = ''assigns_C''"
| "ivname IPolarity = ''polarity_C''"
| "ivname IDecision = ''decision_C''"
| "ivname ISeen = ''seen_C''"
| "ivname ILevels = ''levels_C''"
| "ivname ITrail = ''trail_C''"
| "ivname ITrailLim = ''trail_lim_C''"
| "ivname IDirties = ''dirties_C''"
| "ivname IStack = ''analyze_stack_C''"
| "ivname IToclear = ''analyze_toclear_C''"
| "ivname IAssumptions = ''assumptions_C''"
| "ivname IConflict = ''conflict_C''"
| "ivname IModel = ''model_C''"
| "ivname IAddTmp = ''add_tmp_C''"

fun iget :: "ivf ⇒ cst ⇒ int list" where
  "iget IAssigns = ass"
| "iget IPolarity = pol"
| "iget IDecision = dec"
| "iget ISeen = seen"
| "iget ILevels = lvl"
| "iget ITrail = trail"
| "iget ITrailLim = tlim"
| "iget IDirties = dirties"
| "iget IStack = stk"
| "iget IToclear = tocl"
| "iget IAssumptions = asm"
| "iget IConflict = confl"
| "iget IModel = model"
| "iget IAddTmp = addtmp"

fun iupd :: "ivf ⇒ (int list ⇒ int list) ⇒ cst ⇒ cst" where
  "iupd IAssigns = ass_update"
| "iupd IPolarity = pol_update"
| "iupd IDecision = dec_update"
| "iupd ISeen = seen_update"
| "iupd ILevels = lvl_update"
| "iupd ITrail = trail_update"
| "iupd ITrailLim = tlim_update"
| "iupd IDirties = dirties_update"
| "iupd IStack = stk_update"
| "iupd IToclear = tocl_update"
| "iupd IAssumptions = asm_update"
| "iupd IConflict = confl_update"
| "iupd IModel = model_update"
| "iupd IAddTmp = addtmp_update"

fun cvname :: "cvf ⇒ char list" where
  "cvname CReasons = ''reasons_C''"
| "cvname CClauses = ''clauses_C''"
| "cvname CLearnts = ''learnts_C''"

fun cget :: "cvf ⇒ cst ⇒ 32 word list" where
  "cget CReasons = rsn"
| "cget CClauses = cls"
| "cget CLearnts = lrn"

fun cupd :: "cvf ⇒ (32 word list ⇒ 32 word list) ⇒ cst ⇒ cst" where
  "cupd CReasons = rsn_update"
| "cupd CClauses = cls_update"
| "cupd CLearnts = lrn_update"

text ‹Field pointers.  After ‹simp› (‹ivname.simps›) they are syntactically
  the terms AutoCorres2 produces, e.g. ‹PTR(MsIntVec_C) &(p→[''trail_C''])›.›
abbreviation ivp :: "MsSolver_C ptr ⇒ ivf ⇒ MsIntVec_C ptr" where
  "ivp p f ≡ PTR(MsIntVec_C) &(p→[ivname f])"
abbreviation cvp :: "MsSolver_C ptr ⇒ cvf ⇒ MsCRefVec_C ptr" where
  "cvp p f ≡ PTR(MsCRefVec_C) &(p→[cvname f])"
abbreviation swl :: "MsSolver_C ptr ⇒ MsWatchListVec_C ptr" where
  "swl p ≡ PTR(MsWatchListVec_C) &(p→[''watches_C''])"
abbreviation sar :: "MsSolver_C ptr ⇒ MsArena_C ptr" where
  "sar p ≡ PTR(MsArena_C) &(p→[''arena_C''])"
abbreviation shp :: "MsSolver_C ptr ⇒ MsHeap_C ptr" where
  "shp p ≡ PTR(MsHeap_C) &(p→[''order_heap_C''])"
abbreviation spe :: "MsSolver_C ptr ⇒ MsReal_C ptr" where
  "spe p ≡ PTR(MsReal_C) &(p→[''progress_estimate_C''])"

subsection ‹Layout (clang, arm64-apple-darwin; checked against the C parser)›

fun ivoff :: "ivf ⇒ nat" where
  "ivoff IAssigns = 48"
| "ivoff IPolarity = 72"
| "ivoff IDecision = 96"
| "ivoff ISeen = 120"
| "ivoff ILevels = 144"
| "ivoff ITrail = 168"
| "ivoff ITrailLim = 192"
| "ivoff IDirties = 216"
| "ivoff IStack = 240"
| "ivoff IToclear = 264"
| "ivoff IAssumptions = 288"
| "ivoff IConflict = 312"
| "ivoff IModel = 336"
| "ivoff IAddTmp = 360"

fun cvoff :: "cvf ⇒ nat" where
  "cvoff CReasons = 384"
| "cvoff CClauses = 456"
| "cvoff CLearnts = 480"

fun foff :: "comp ⇒ nat" where
  "foff (CI f) = ivoff f"
| "foff (CC f) = cvoff f"
| "foff CAct = 408"
| "foff CWl = 432"
| "foff CAr = 8"
| "foff CHp = 504"

fun fsz :: "comp ⇒ nat" where
  "fsz CAr = 40"
| "fsz CHp = 64"
| "fsz _ = 24"

definition comps :: "comp list" where
  "comps = [CAr, CI IAssigns, CI IPolarity, CI IDecision, CI ISeen, CI ILevels, CI ITrail,
            CI ITrailLim, CI IDirties, CI IStack, CI IToclear, CI IAssumptions, CI IConflict,
            CI IModel, CI IAddTmp, CC CReasons, CAct, CWl, CC CClauses, CC CLearnts, CHp]"

lemma comps_all: "c ∈ set comps"
proof (cases c)
  case (CI f) then show ?thesis by (cases f) (simp_all add: comps_def)
next
  case (CC f) then show ?thesis by (cases f) (simp_all add: comps_def)
qed (simp_all add: comps_def)

lemma foff_disj_all:
  "∀c∈set comps. ∀c'∈set comps. c ≠ c' ⟶ foff c + fsz c ≤ foff c' ∨ foff c' + fsz c' ≤ foff c"
  by (simp add: comps_def)

lemma foff_disj: "c ≠ c' ⟹ foff c + fsz c ≤ foff c' ∨ foff c' + fsz c' ≤ foff c"
  using foff_disj_all comps_all by blast

lemma foff_bounds_all: "∀c∈set comps. 8 ≤ foff c ∧ foff c + fsz c ≤ 672"
  by (simp add: comps_def)

lemma foff_bounds: "8 ≤ foff c" "foff c + fsz c ≤ 672"
  using foff_bounds_all comps_all by blast+

text ‹The field span of a sub-object.›
fun fspan :: "MsSolver_C ptr ⇒ comp ⇒ addr set" where
  "fspan p (CI f) = ptr_span (ivp p f)"
| "fspan p (CC f) = ptr_span (cvp p f)"
| "fspan p CAct = ptr_span (sact p)"
| "fspan p CWl = ptr_span (swl p)"
| "fspan p CAr = ptr_span (sar p)"
| "fspan p CHp = ptr_span (shp p)"

lemma fspan_eq: "fspan p c = {ptr_val p + of_nat (foff c) ..+ fsz c}"
proof (cases c)
  case (CI f) then show ?thesis by (cases f) (simp_all add: field_lvalue_def)
next
  case (CC f) then show ?thesis by (cases f) (simp_all add: field_lvalue_def)
qed (simp_all add: field_lvalue_def)

lemma spe_eq: "ptr_span (spe p) = {ptr_val p + of_nat 672 ..+ 8}"
  by (simp add: field_lvalue_def)

lemma fspan_disj:
  assumes "c ≠ c'"
  shows "fspan p c ∩ fspan p c' = {}"
proof -
  have b: "foff c + fsz c ≤ 672" "foff c' + fsz c' ≤ 672" by (rule foff_bounds)+
  from foff_disj[OF assms] show ?thesis
  proof
    assume "foff c + fsz c ≤ foff c'"
    then show ?thesis unfolding fspan_eq by (rule intvl_off_disj) (use b in ‹simp add: addr_card›)
  next
    assume "foff c' + fsz c' ≤ foff c"
    then show ?thesis unfolding fspan_eq
      by (subst Int_commute, rule intvl_off_disj) (use b in ‹simp add: addr_card›)
  qed
qed

lemma fspan_spe_disj: "fspan p c ∩ ptr_span (spe p) = {}"
  unfolding fspan_eq spe_eq
  by (rule intvl_off_disj) (use foff_bounds[of c] in ‹simp_all add: addr_card›)

lemma ptr_val_notin_fspan: "ptr_val p ∉ fspan p c"
  unfolding fspan_eq
  by (rule intvl_off_notin) (use foff_bounds[of c] in ‹simp_all add: addr_card›)

lemma solver_size: "size_of TYPE(MsSolver_C) = 872"
  by simp

lemma fspan_sub: "fspan p c ⊆ ptr_span p"
proof -
  have "{ptr_val p + of_nat (foff c) ..+ fsz c} ⊆ {ptr_val p + of_nat 0 ..+ 872}"
    using intvl_off_sub[of "foff c" "fsz c" 872 "ptr_val p"] foff_bounds[of c] by simp
  then show ?thesis unfolding fspan_eq by simp
qed

lemma spe_sub: "ptr_span (spe p) ⊆ ptr_span p"
proof -
  have "{ptr_val p + of_nat 672 ..+ 8} ⊆ {ptr_val p + of_nat 0 ..+ 872}"
    using intvl_off_sub[of 672 8 872 "ptr_val p"] by simp
  then show ?thesis unfolding spe_eq by simp
qed

section ‹Integer vectors with ‹int› contents›

definition irange :: "int list ⇒ bool" where
  "irange xs ≡ ∀k∈set xs. - (2^31) ≤ k ∧ k < 2^31"

text ‹An ‹MsIntVec› holding the C ‹int› values ‹xs› (stored as words).›
definition irep :: "lifted_globals ⇒ MsIntVec_C ptr ⇒ int list ⇒ bool" where
  "irep s v xs ≡ int.rep s v (map word_of_int xs) ∧ irange xs"

lemma irep_rep: "irep s v xs ⟹ int.rep s v (map word_of_int xs)"
  by (simp add: irep_def)

lemma irep_frame:
  "irep s v xs ⟹ lframe A s t ⟹ A ∩ int.fp s v = {} ⟹ irep t v xs ∧ int.fp t v = int.fp s v"
  unfolding irep_def using int.rep_frame by blast

lemma irep_len: "irep s v xs ⟹ length xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C s v))"
  using int.rep_len by (fastforce simp: irep_def)

lemma irange_sint: "irange xs ⟹ i < length xs ⟹ sint (word_of_int (xs ! i) :: 32 word) = xs ! i"
  by (auto simp: irange_def sint_wi)

section ‹Watch lists (INVARIANTS.md 1.5)›

abbreviation wdata :: "lifted_globals ⇒ MsWatchListVec_C ptr ⇒ MsWatchList_C ptr" where
  "wdata s w ≡ MsWatchListVec_C.data_C (heap_MsWatchListVec_C s w)"
abbreviation wsize :: "lifted_globals ⇒ MsWatchListVec_C ptr ⇒ nat" where
  "wsize s w ≡ unat (MsWatchListVec_C.size_C (heap_MsWatchListVec_C s w))"

text ‹‹&lists[i].entries›.›
abbreviation ent :: "lifted_globals ⇒ MsWatchListVec_C ptr ⇒ nat ⇒ MsWatcherVec_C ptr" where
  "ent s w i ≡ PTR(MsWatcherVec_C) &((wdata s w +⇩p int i)→[''entries_C''])"

definition wenc :: "watcher ⇒ MsWatcher_C" where
  "wenc w ≡ MsWatcher_C (wref w) (MsLit_C (word_of_int (wblk w)))"

definition wrange :: "watcher list ⇒ bool" where
  "wrange ws ≡ ∀w∈set ws. - (2^31) ≤ wblk w ∧ wblk w < 2^31"

text ‹‹wl_rep s w WL›: the ‹MsWatchListVec› at ‹w› has ‹|WL|› lists; list ‹i›
  has dirty flag ‹snd (WL!i)› and its entries vector represents ‹fst (WL!i)›;
  the entries blocks are pairwise disjoint and disjoint from the outer
  vector (struct and block).›
definition wl_rep :: "lifted_globals ⇒ MsWatchListVec_C ptr ⇒ (watcher list × bool) list ⇒ bool" where
  "wl_rep s w WL ≡
     (∃Ls. wlist.rep s w Ls ∧ length Ls = length WL ∧
           (∀i<length WL. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (WL ! i))) ∧
     (∀i<length WL. watcher.rep s (ent s w i) (map wenc (fst (WL ! i))) ∧ wrange (fst (WL ! i))) ∧
     (∀i<length WL. watcher.blk s (ent s w i) ∩ wlist.fp s w = {}) ∧
     (∀i<length WL. ∀j<length WL. i ≠ j ⟶ watcher.blk s (ent s w i) ∩ watcher.blk s (ent s w j) = {})"

definition wl_fp :: "lifted_globals ⇒ MsWatchListVec_C ptr ⇒ addr set" where
  "wl_fp s w ≡ wlist.fp s w ∪ (⋃i<wsize s w. watcher.blk s (ent s w i))"

lemma wl_rep_wlist: "wl_rep s w WL ⟹ ∃Ls. wlist.rep s w Ls ∧ length Ls = length WL"
  by (auto simp: wl_rep_def)

lemma wl_rep_len: "wl_rep s w WL ⟹ wsize s w = length WL"
  using wlist.rep_len by (fastforce simp: wl_rep_def)

lemma wl_rep_cap: "wl_rep s w WL ⟹ length WL ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  using wlist.rep_cap by (fastforce simp: wl_rep_def)

lemma wl_rep_valid: "wl_rep s w WL ⟹ IS_VALID(MsWatchListVec_C) s w"
  using wlist.rep_valid by (fastforce simp: wl_rep_def)

lemma wl_rep_entry:
  "wl_rep s w WL ⟹ i < length WL ⟹ watcher.rep s (ent s w i) (map wenc (fst (WL ! i))) ∧ wrange (fst (WL ! i))"
  by (simp add: wl_rep_def)

lemma ent_span_blk:
  assumes "i < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  shows "ptr_span (ent s w i) ⊆ wlist.blk s w"
  using wlist_entries_span[of "wdata s w +⇩p int i"] wlist.rep_cell_span[OF assms] by simp

lemma wl_fp_span: "ptr_span w ⊆ wl_fp s w"
  by (auto simp: wl_fp_def wlist.fp_def)

lemma wl_ent_fp:
  assumes r: "wl_rep s w WL" and i: "i < length WL"
  shows "watcher.fp s (ent s w i) ⊆ wl_fp s w"
proof -
  have "ptr_span (ent s w i) ⊆ wlist.blk s w"
    by (rule ent_span_blk) (use wl_rep_cap[OF r] i in simp)
  then show ?thesis using wl_rep_len[OF r] i by (auto simp: watcher.fp_def wl_fp_def wlist.fp_def)
qed

lemma wl_rep_frame:
  assumes r: "wl_rep s w WL" and fr: "lframe A s t" and dis: "A ∩ wl_fp s w = {}"
  shows "wl_rep t w WL ∧ wl_fp t w = wl_fp s w"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" "length Ls = length WL"
      "∀i<length WL. (MsWatchList_C.dirty_C (Ls ! i) ≠ 0) = snd (WL ! i)"
    using r by (auto simp: wl_rep_def)
  have d0: "A ∩ wlist.fp s w = {}" using dis by (auto simp: wl_fp_def)
  note wf = wlist.rep_frame[OF ls(1) fr d0]
  have eq_ent: "⋀i. ent t w i = ent s w i" using wf by simp
  have ef: "⋀i. i < length WL ⟹ watcher.rep t (ent s w i) (map wenc (fst (WL ! i))) ∧
              watcher.fp t (ent s w i) = watcher.fp s (ent s w i) ∧
              watcher.blk t (ent s w i) = watcher.blk s (ent s w i)"
  proof -
    fix i assume i: "i < length WL"
    have "A ∩ watcher.fp s (ent s w i) = {}" using dis wl_ent_fp[OF r i] by blast
    note x = watcher.rep_frame[OF conjunct1[OF wl_rep_entry[OF r i]] fr this]
    then show "?thesis i" by (simp add: watcher.blk_def)
  qed
  have "wl_rep t w WL"
    unfolding wl_rep_def eq_ent
    using wf ls ef r by (auto simp: wl_rep_def)
  moreover have "wl_fp t w = wl_fp s w"
    using wf ef ls wl_rep_len[OF r] by (auto simp: wl_fp_def eq_ent)
  ultimately show ?thesis by simp
qed

lemma wl_rep_typed:
  assumes r: "wl_rep s w WL" and x: "x ∈ wl_fp s w"
  shows "fst (heap_typing s x)"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" using r by (auto simp: wl_rep_def)
  show ?thesis
  proof (cases "x ∈ wlist.fp s w")
    case True then show ?thesis using wlist.rep_typed[OF ls] by blast
  next
    case False
    then obtain i where i: "i < length WL" "x ∈ watcher.blk s (ent s w i)"
      using x wl_rep_len[OF r] by (auto simp: wl_fp_def)
    then show ?thesis using watcher.rep_typed[OF conjunct1[OF wl_rep_entry[OF r i(1)]]]
      by (auto simp: watcher.fp_def)
  qed
qed

lemma wl_rep_stack_disj:
  assumes r: "wl_rep s w WL"
  shows "wl_fp s w ∩ stack_free (heap_typing s) = {}"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" using r by (auto simp: wl_rep_def)
  have "wlist.fp s w ∩ stack_free (heap_typing s) = {}" by (rule wlist.rep_stack_disj[OF ls]) simp_all
  moreover have "watcher.blk s (ent s w i) ∩ stack_free (heap_typing s) = {}" if "i < length WL" for i
    using watcher.rep_stack_disj[OF conjunct1[OF wl_rep_entry[OF r that]]]
    by (auto simp: watcher.fp_def)
  ultimately show ?thesis using wl_rep_len[OF r] by (fastforce simp: wl_fp_def)
qed

subsection ‹Updating the entries of one list›

lemma root_ptr_valid_frame_notin:
  fixes q :: "'a::mem_type ptr"
  assumes tf: "typing_frame A d d'" and sp: "¬ ptr_span q ⊆ A" and v: "root_ptr_valid d q"
  shows "root_ptr_valid d' q"
proof -
  have vr: "valid_root_footprint d (ptr_val q) (typ_uinfo_t TYPE('a))"
    using v by (simp add: root_ptr_valid_def)
  have sz: "{ptr_val q ..+ size_td (typ_uinfo_t TYPE('a))} = ptr_span q" by (simp add: size_of_tag)
  have "∀x ∈ ptr_span q. d' x = d x"
  proof (rule ccontr)
    assume "¬ (∀x ∈ ptr_span q. d' x = d x)"
    then have "ptr_span q ⊆ A" using tf vr sz unfolding typing_frame_def by (metis (no_types, lifting))
    then show False using sp by blast
  qed
  then show ?thesis using root_ptr_valid_frame v by blast
qed

text ‹The ‹dirty› byte of an ‹MsWatchList› lies outside its ‹entries›.›
lemma wlist_dirty_byte:
  "ptr_val c + 24 ∈ ptr_span (c::MsWatchList_C ptr) ∧
   ptr_val c + 24 ∉ ptr_span (PTR(MsWatcherVec_C) &(c→[''entries_C'']))"
proof -
  have e: "ptr_span (PTR(MsWatcherVec_C) &(c→[''entries_C''])) = {ptr_val c + of_nat 0 ..+ 24}"
    by (simp add: field_lvalue_def)
  have c: "ptr_span c = {ptr_val c ..+ 32}" by simp
  have x: "ptr_val c + 24 ∈ {ptr_val c + of_nat 24 ..+ 1}" using intvl_self[of 1 "ptr_val c + 24"] by simp
  have "{ptr_val c + of_nat 24 ..+ 1} ⊆ {ptr_val c ..+ 32}" by (rule intvl_off_sub) simp
  moreover have "{ptr_val c + of_nat 0 ..+ 24} ∩ {ptr_val c + of_nat 24 ..+ 1} = {}"
    by (rule intvl_off_disj) (simp_all add: addr_card)
  ultimately show ?thesis using x e c by blast
qed

text ‹A watcher-vector operation on the entries of list ‹i› (effect within the
  entries footprint, new bytes ‹B› fresh, plus an external region ‹X›).  The
  ‹lframe› specifications of the watcher vectors do not determine the ghost
  table at the base of the list array (when ‹i = 0› it lies in the entries
  struct) nor the ‹dirty› byte (dedicated heap of the cell); both are explicit
  premises.›
lemma wl_rep_upd_entry:
  fixes w :: "MsWatchListVec_C ptr" and s :: lifted_globals and i :: nat
  defines "c ≡ wdata s w +⇩p int i"
  defines "e ≡ ent s w i"
  assumes r: "wl_rep s w WL" and i: "i < length WL"
  assumes fr: "lframe A s t" and A: "A ⊆ watcher.fp s e ∪ B ∪ X"
  assumes fresh: "sfresh s (watcher.fp s e) B" and X: "X ∩ wl_fp s w = {}"
  assumes new: "watcher.rep t e (map wenc ws)" "wrange ws"
  assumes nb: "watcher.blk t e ⊆ watcher.blk s e ∪ B"
  assumes gh: "ghost'state_'' t (ptr_val (wdata s w)) = ghost'state_'' s (ptr_val (wdata s w))"
  assumes dirty: "(MsWatchList_C.dirty_C (heap_MsWatchList_C t c) ≠ 0) = b"
  shows "wl_rep t w (WL[i := (ws, b)]) ∧ wl_fp t w ⊆ wl_fp s w ∪ B"
proof -
  obtain Ls where ls: "wlist.rep s w Ls" "length Ls = length WL"
      "∀j<length WL. (MsWatchList_C.dirty_C (Ls ! j) ≠ 0) = snd (WL ! j)"
    using r by (auto simp: wl_rep_def)
  let ?cap = "unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s w))"
  let ?cell = "λj. wdata s w +⇩p int j"
  have icap: "i < ?cap" using wl_rep_cap[OF r] i by simp
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?cell j)" by (rule wlist.rep_cells[OF ls(1)])
  have bound: "?cap * size_of TYPE(MsWatchList_C) ≤ addr_card" by (rule wlist.rep_bound[OF ls(1)])
  have cdisj: "ptr_span (?cell j) ∩ ptr_span (?cell k) = {}" if "j < ?cap" "k < ?cap" "j ≠ k" for j k
    using root_cells_disj[OF cells bound that] .
  have cblk: "ptr_span (?cell j) ⊆ wlist.blk s w" if "j < ?cap" for j
    using wlist.rep_cell_span[OF that] .
  have es: "ptr_span e ⊆ ptr_span c" unfolding e_def c_def by (rule wlist_entries_span)
  have esj: "ptr_span (ent s w j) ⊆ ptr_span (?cell j)" for j by (rule wlist_entries_span)
  have wdisj: "watcher.blk s (ent s w j) ∩ wlist.fp s w = {}" if "j < length WL" for j
    using r that by (simp add: wl_rep_def)
  have edisj: "watcher.blk s (ent s w j) ∩ watcher.blk s (ent s w k) = {}"
    if "j < length WL" "k < length WL" "j ≠ k" for j k
    using r that by (simp add: wl_rep_def)
  have ty: "⋀x. x ∈ wl_fp s w ⟹ fst (heap_typing s x)" by (rule wl_rep_typed[OF r])
  have st: "wl_fp s w ∩ stack_free (heap_typing s) = {}" by (rule wl_rep_stack_disj[OF r])
  have wlfp: "wlist.fp s w ⊆ wl_fp s w" by (auto simp: wl_fp_def)
  have len: "wsize s w = length WL" by (rule wl_rep_len[OF r])
  have blkfp: "watcher.blk s (ent s w j) ⊆ wl_fp s w" if "j < length WL" for j
    using that len by (auto simp: wl_fp_def)
  have efpi: "ptr_span e ⊆ wlist.fp s w" using es cblk[OF icap] by (auto simp: c_def wlist.fp_def)
  text ‹Parts of the old footprint outside the entries footprint avoid the
    whole changed region.›
  have out: "Y ∩ (watcher.fp s e ∪ B ∪ X) = {}" if "Y ⊆ wl_fp s w" "Y ∩ watcher.fp s e = {}" for Y
  proof -
    { fix x assume x: "x ∈ Y" "x ∈ B"
      then have "x ∈ watcher.fp s e ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
        using fresh by (auto simp: sfresh_def)
      then have False using x that ty st by blast }
    then show ?thesis using that X by blast
  qed
  have outA: "Y ∩ A = {}" if "Y ⊆ wl_fp s w" "Y ∩ watcher.fp s e = {}" for Y
    using out[OF that] A by blast
  have spw: "ptr_span w ∩ A = {}"
  proof (rule outA)
    show "ptr_span w ⊆ wl_fp s w" by (rule wl_fp_span)
    have "ptr_span w ∩ wlist.blk s w = {}" by (rule wlist.rep_disj[OF ls(1)])
    then show "ptr_span w ∩ watcher.fp s e = {}"
      using es cblk[OF icap] wdisj[OF i] by (auto simp: watcher.fp_def e_def c_def wlist.fp_def)
  qed
  have hw: "heap_MsWatchListVec_C t w = heap_MsWatchListVec_C s w"
    by (rule heap_MsWatchListVec_C_lframe[OF fr spw])
  have vw: "IS_VALID(MsWatchListVec_C) t w" using lframe_valid[OF fr spw] wlist.rep_valid[OF ls(1)] by simp
  have cj: "ptr_span (?cell j) ∩ A = {}" if j: "j < ?cap" "j ≠ i" for j
  proof (rule outA)
    show "ptr_span (?cell j) ⊆ wl_fp s w" using cblk[OF j(1)] wlfp by (auto simp: wlist.fp_def)
    show "ptr_span (?cell j) ∩ watcher.fp s e = {}"
      using cdisj[OF j(1) icap j(2)] es cblk[OF j(1)] wdisj[OF i]
      by (auto simp: watcher.fp_def e_def c_def wlist.fp_def)
  qed
  have notsub: "¬ ptr_span (?cell j) ⊆ A" if j: "j < ?cap" for j
  proof (cases "j = i")
    case True
    have db: "ptr_val c + 24 ∈ ptr_span c" "ptr_val c + 24 ∉ ptr_span e"
      using wlist_dirty_byte[of c] by (simp_all add: e_def c_def)
    have "{ptr_val c + 24} ∩ A = {}"
    proof (rule outA)
      show "{ptr_val c + 24} ⊆ wl_fp s w" using db(1) cblk[OF icap] wlfp by (auto simp: c_def wlist.fp_def)
      show "{ptr_val c + 24} ∩ watcher.fp s e = {}"
        using db cblk[OF icap] wdisj[OF i] by (auto simp: watcher.fp_def e_def c_def wlist.fp_def)
    qed
    then show ?thesis using db(1) True by (auto simp: c_def)
  next
    case False then show ?thesis using cj[OF j False] ptr_span_self[of "?cell j"] by blast
  qed
  have roots: "∀j<?cap. root_ptr_valid (heap_typing t) (?cell j)"
    using root_ptr_valid_frame_notin[OF lframe_typing[OF fr] notsub] cells by blast
  have dn: "wdata s w ≠ NULL" using ls(1) icap by (auto simp: wlist.rep_def split: if_splits)
  let ?Ls' = "Ls[i := heap_MsWatchList_C t c]"
  have vals: "heap_MsWatchList_C t (?cell j) = ?Ls' ! j" if "j < length ?Ls'" for j
  proof (cases "j = i")
    case True then show ?thesis using i ls(2) by (simp add: c_def)
  next
    case False
    have j: "j < ?cap" using that wlist.rep_cap[OF ls(1)] by simp
    have "heap_MsWatchList_C t (?cell j) = heap_MsWatchList_C s (?cell j)"
      by (rule heap_MsWatchList_C_lframe[OF fr cj[OF j False]])
    then show ?thesis using False that wlist.rep_cell_val[OF ls(1), of j] by simp
  qed
  have rt: "wlist.rep t w ?Ls'"
    using ls(1) vw dn gh roots vals unfolding wlist.rep_def wlist.blk_def hw
    by (auto split: if_splits)
  have blkw: "wlist.blk t w = wlist.blk s w" and fpw: "wlist.fp t w = wlist.fp s w"
    by (simp_all add: wlist.blk_def wlist.fp_def hw)
  have eq_ent: "ent t w j = ent s w j" for j by (simp add: hw)
  have oth: "watcher.rep t (ent s w j) (map wenc (fst (WL ! j))) ∧
             watcher.blk t (ent s w j) = watcher.blk s (ent s w j)"
    if j: "j < length WL" "j ≠ i" for j
  proof -
    have jc: "j < ?cap" using j(1) wl_rep_cap[OF r] by simp
    have "watcher.blk s (ent s w j) ∩ A = {}"
    proof (rule outA)
      show "watcher.blk s (ent s w j) ⊆ wl_fp s w" by (rule blkfp[OF j(1)])
      show "watcher.blk s (ent s w j) ∩ watcher.fp s e = {}"
        using edisj[OF j(1) i j(2)] wdisj[OF j(1)] efpi by (auto simp: watcher.fp_def e_def)
    qed
    moreover have "ptr_span (ent s w j) ∩ A = {}" using cj[OF jc j(2)] esj[of j] by blast
    ultimately have "A ∩ watcher.fp s (ent s w j) = {}" by (auto simp: watcher.fp_def)
    note f = watcher.rep_frame[OF conjunct1[OF wl_rep_entry[OF r j(1)]] fr this]
    then show ?thesis by (simp add: watcher.blk_def)
  qed
  have newd: "watcher.blk t e ∩ wlist.fp s w = {}"
  proof -
    { fix x assume x: "x ∈ watcher.blk t e" "x ∈ wlist.fp s w"
      have "x ∈ watcher.blk s e ∨ x ∈ B" using x(1) nb by blast
      then have False
      proof
        assume "x ∈ watcher.blk s e" then show False using x(2) wdisj[OF i] by (auto simp: e_def)
      next
        assume xb: "x ∈ B"
        have "x ∈ wl_fp s w" using x(2) wlfp by blast
        then have "x ∈ watcher.fp s e" using xb fresh ty st by (auto simp: sfresh_def)
        moreover have "x ∉ watcher.blk s e" using x(2) wdisj[OF i] by (auto simp: e_def)
        ultimately have "x ∈ ptr_span e" by (auto simp: watcher.fp_def)
        then show False using x(1) watcher.rep_disj[OF new(1)] by blast
      qed }
    then show ?thesis by blast
  qed
  have newj: "watcher.blk t e ∩ watcher.blk s (ent s w j) = {}" if j: "j < length WL" "j ≠ i" for j
  proof -
    have "watcher.blk s (ent s w j) ∩ (watcher.fp s e ∪ B ∪ X) = {}"
    proof (rule out)
      show "watcher.blk s (ent s w j) ⊆ wl_fp s w" by (rule blkfp[OF j(1)])
      show "watcher.blk s (ent s w j) ∩ watcher.fp s e = {}"
        using edisj[OF j(1) i j(2)] wdisj[OF j(1)] efpi by (auto simp: watcher.fp_def e_def)
    qed
    then show ?thesis using nb by (auto simp: watcher.fp_def)
  qed
  let ?WL' = "WL[i := (ws, b)]"
  have "wl_rep t w ?WL'"
    unfolding wl_rep_def eq_ent fpw
  proof (intro conjI allI impI)
    show "∃Ls. wlist.rep t w Ls ∧ length Ls = length ?WL' ∧
               (∀j<length ?WL'. (MsWatchList_C.dirty_C (Ls ! j) ≠ 0) = snd (?WL' ! j))"
      using rt ls dirty i by (intro exI[of _ ?Ls']) (auto simp: nth_list_update)
  next
    fix j assume j: "j < length ?WL'"
    show "watcher.rep t (ent s w j) (map wenc (fst (?WL' ! j)))"
      using new(1) oth[of j] j by (cases "j = i") (simp_all add: e_def)
    show "wrange (fst (?WL' ! j))"
      using new(2) wl_rep_entry[OF r, of j] j by (cases "j = i") simp_all
    show "watcher.blk t (ent s w j) ∩ wlist.fp s w = {}"
      using newd oth[of j] wdisj[of j] j by (cases "j = i") (simp_all add: e_def)
  next
    fix j k assume j: "j < length ?WL'" and k: "k < length ?WL'" and jk: "j ≠ k"
    show "watcher.blk t (ent s w j) ∩ watcher.blk t (ent s w k) = {}"
    proof (cases "j = i ∨ k = i")
      case False then show ?thesis using oth[of j] oth[of k] edisj[of j k] j k jk by simp
    next
      case True
      then show ?thesis
        using newj[of k] newj[of j] oth[of j] oth[of k] j k jk by (auto simp: e_def Int_commute)
    qed
  qed
  moreover have "wl_fp t w ⊆ wl_fp s w ∪ B"
  proof -
    have "watcher.blk t (ent t w j) ⊆ wl_fp s w ∪ B" if "j < wsize t w" for j
    proof -
      have j: "j < length WL" using that hw len by simp
      show ?thesis
      proof (cases "j = i")
        case True then show ?thesis using nb blkfp[OF i] by (auto simp: eq_ent e_def)
      next
        case False then show ?thesis using oth[OF j False] blkfp[OF j] by (auto simp: eq_ent)
      qed
    qed
    then show ?thesis using fpw wlfp by (auto simp: wl_fp_def)
  qed
  ultimately show ?thesis by blast
qed

section ‹Components: representation, footprint, frame›

fun crep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ comp ⇒ cst ⇒ bool" where
  "crep s p (CI f) cs = irep s (ivp p f) (iget f cs)"
| "crep s p (CC f) cs = cref.rep s (cvp p f) (cget f cs)"
| "crep s p CAct cs = real.rep s (sact p) (map MsReal_C (act cs))"
| "crep s p CWl cs = wl_rep s (swl p) (cst.wl cs)"
| "crep s p CAr cs = arena_rep s (sar p) (ar cs)"
| "crep s p CHp cs = heap_rep s (shp p) (hp cs, hix cs)"

fun cfp :: "lifted_globals ⇒ MsSolver_C ptr ⇒ comp ⇒ addr set" where
  "cfp s p (CI f) = int.fp s (ivp p f)"
| "cfp s p (CC f) = cref.fp s (cvp p f)"
| "cfp s p CAct = real.fp s (sact p)"
| "cfp s p CWl = wl_fp s (swl p)"
| "cfp s p CAr = arena_fp s (sar p)"
| "cfp s p CHp = heap_fp s (shp p)"

text ‹The blocks owned by a component (everything outside its field).›
definition cblk :: "lifted_globals ⇒ MsSolver_C ptr ⇒ comp ⇒ addr set" where
  "cblk s p c ≡ cfp s p c - fspan p c"

lemma fspan_sub_cfp: "fspan p c ⊆ cfp s p c"
  by (cases c) (auto simp: int.fp_def cref.fp_def real.fp_def wl_fp_def wlist.fp_def
                           arena_fp_def alloc.fp_def heap_fp_def)

lemma cfp_split: "cfp s p c = fspan p c ∪ cblk s p c"
  using fspan_sub_cfp[of p c s] by (auto simp: cblk_def)

lemma crep_frame:
  assumes r: "crep s p c cs" and fr: "lframe A s t" and dis: "A ∩ cfp s p c = {}"
  shows "crep t p c cs ∧ cfp t p c = cfp s p c"
proof (cases c)
  case (CI f) then show ?thesis using irep_frame[OF _ fr] r dis by simp
next
  case (CC f) then show ?thesis using cref.rep_frame[OF _ fr] r dis by simp
next
  case CAct then show ?thesis using real.rep_frame[OF _ fr] r dis by simp
next
  case CWl then show ?thesis using wl_rep_frame[OF _ fr] r dis by simp
next
  case CAr then show ?thesis using arena_rep_frame[OF _ fr] r dis by simp
next
  case CHp then show ?thesis using heap_rep_frame[OF _ fr] r dis by simp
qed

lemma cblk_frame:
  "crep s p c cs ⟹ lframe A s t ⟹ A ∩ cfp s p c = {} ⟹ cblk t p c = cblk s p c"
  by (drule (2) crep_frame) (simp add: cblk_def)

lemma heap_rep_typed: "heap_rep s h X ⟹ x ∈ heap_fp s h ⟹ fst (heap_typing s x)"
  using hraw_typed by (cases X) (auto simp: heap_rep_def)

lemma heap_rep_stack_disj:
  assumes r: "heap_rep s h X"
  shows "heap_fp s h ∩ stack_free (heap_typing s) = {}"
proof -
  have raw: "hraw s h (fst X) (snd X)" using r by (simp add: heap_rep_def)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  have "ptr_span h ∩ stack_free (heap_typing s) = {}" by (rule ptr_valid_stack_free_disj[OF v]) simp
  moreover have "int.fp s (hh h) ∩ stack_free (heap_typing s) = {}"
    using raw int.rep_stack_disj[of s "hh h" "map word_of_int (fst X)"] by (simp add: hraw_def)
  moreover have "int.fp s (hi h) ∩ stack_free (heap_typing s) = {}"
    using raw int.rep_stack_disj[of s "hi h" "map word_of_int (snd X)"] by (simp add: hraw_def)
  ultimately show ?thesis by (auto simp: heap_fp_def int.fp_def)
qed

lemma crep_typed:
  assumes r: "crep s p c cs" and x: "x ∈ cfp s p c"
  shows "fst (heap_typing s x)"
proof (cases c)
  case (CI f) then show ?thesis using int.rep_typed[OF irep_rep] r x by simp
next
  case (CC f) then show ?thesis using cref.rep_typed r x by simp
next
  case CAct then show ?thesis using real.rep_typed r x by simp
next
  case CWl then show ?thesis using wl_rep_typed r x by simp
next
  case CAr then show ?thesis using arena_rep_typed r x by simp
next
  case CHp then show ?thesis using heap_rep_typed r x by simp
qed

lemma crep_stack:
  assumes r: "crep s p c cs"
  shows "cfp s p c ∩ stack_free (heap_typing s) = {}"
proof (cases c)
  case (CI f) then show ?thesis using int.rep_stack_disj[OF irep_rep] r by simp
next
  case (CC f) then show ?thesis using cref.rep_stack_disj r by simp
next
  case CAct then show ?thesis using real.rep_stack_disj r by simp
next
  case CWl then show ?thesis using wl_rep_stack_disj r by simp
next
  case CAr then show ?thesis using arena_rep_stack_disj r by simp
next
  case CHp then show ?thesis using heap_rep_stack_disj r by simp
qed

section ‹Scalars (counters, settings, hooks)›

text ‹The interrupt hook: ‹NULL›, the trusted external hook (the only
  ‹[[calls]]› target, ‹Core_Abs.thy›), or any other address.›
definition ihook_of :: "unit ptr ⇒ ihook" where
  "ihook_of h ≡ if h = NULL then IH_Null
                else if h = core.ms_external_interrupt_hook then IH_External
                else IH_Other (ptr_val h)"

text ‹Field-by-field equalities of the non-addressable scalars (read from the
  dedicated heap value ‹x›) and the addressable ‹progress_estimate› (value
  ‹pe›).  C ‹bool›s are compared with 0 (the C parser tests ‹≠ 0›), ‹int› and
  ‹int64_t› fields by ‹sint›, ‹uint64_t› fields exactly, ‹MsReal› fields by
  their bit pattern.›
definition scalars_fields :: "MsSolver_C ⇒ MsReal_C ⇒ cst ⇒ bool" where
  "scalars_fields x pe cs ≡
     (MsSolver_C.ok_C x ≠ 0) = ok cs ∧ (MsSolver_C.failed_C x ≠ 0) = failed cs ∧
     unat (MsSolver_C.qhead_C x) = qh cs ∧
     MsSolver_C.dec_vars_C x = dec_vars (ctr cs) ∧
     MsSolver_C.decisions_C x = decisions (ctr cs) ∧
     MsSolver_C.rnd_decisions_C x = rnd_decisions (ctr cs) ∧
     MsSolver_C.propagations_C x = propagations (ctr cs) ∧
     MsSolver_C.clauses_literals_C x = clauses_literals (ctr cs) ∧
     MsSolver_C.learnts_literals_C x = learnts_literals (ctr cs) ∧
     MsSolver_C.max_literals_C x = max_literals (ctr cs) ∧
     MsSolver_C.tot_literals_C x = tot_literals (ctr cs) ∧
     MsSolver_C.conflicts_C x = conflicts (ctr cs) ∧
     MsSolver_C.starts_C x = starts (ctr cs) ∧
     MsSolver_C.solves_C x = solves (ctr cs) ∧
     sint (MsSolver_C.simpDB_props_C x) = simpDB_props (ctr cs) ∧
     sint (MsSolver_C.conflict_budget_C x) = conflict_budget (ctr cs) ∧
     sint (MsSolver_C.propagation_budget_C x) = propagation_budget (ctr cs) ∧
     sint (MsSolver_C.simpDB_assigns_C x) = simpDB_assigns (ctr cs) ∧
     sint (MsSolver_C.learntsize_adjust_cnt_C x) = learntsize_adjust_cnt (ctr cs) ∧
     MsReal_C.bits_C (MsSolver_C.var_inc_C x) = var_inc (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.var_decay_C x) = var_decay (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.random_seed_C x) = random_seed (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.random_var_freq_C x) = random_var_freq (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.cla_inc_C x) = cla_inc (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.clause_decay_C x) = clause_decay (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.garbage_frac_C x) = garbage_frac (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.max_learnts_C x) = max_learnts (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.learntsize_factor_C x) = learntsize_factor (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.learntsize_inc_C x) = learntsize_inc (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.learntsize_adjust_confl_C x) = learntsize_adjust_confl (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.learntsize_adjust_inc_C x) = learntsize_adjust_inc (cfg cs) ∧
     MsReal_C.bits_C pe = progress_estimate (cfg cs) ∧
     MsReal_C.bits_C (MsSolver_C.restart_inc_C x) = restart_inc (cfg cs) ∧
     (MsSolver_C.rnd_pol_C x ≠ 0) = rnd_pol (cfg cs) ∧
     (MsSolver_C.rnd_init_act_C x ≠ 0) = rnd_init_act (cfg cs) ∧
     sint (MsSolver_C.phase_saving_C x) = phase_saving (cfg cs) ∧
     sint (MsSolver_C.ccmin_mode_C x) = ccmin_mode (cfg cs) ∧
     sint (MsSolver_C.learntsize_adjust_start_confl_C x) = learntsize_adjust_start_confl (cfg cs) ∧
     sint (MsSolver_C.restart_first_C x) = restart_first (cfg cs) ∧
     (MsSolver_C.luby_restart_C x ≠ 0) = luby_restart (cfg cs) ∧
     (MsSolver_C.remove_satisfied_C x ≠ 0) = remove_satisfied (cfg cs) ∧
     sint (MsSolver_C.verbosity_C x) = verbosity (cfg cs) ∧
     (MsSolver_C.asynch_interrupt_C x ≠ 0) = asynch_interrupt (cfg cs) ∧
     ihook_of (MsSolver_C.interrupt_hook_C x) = int_hook (hooks cs) ∧
     ptr_val (MsSolver_C.interrupt_context_C x) = int_ctx (hooks cs) ∧
     ptr_val (MsSolver_C.collect_hook_C x) = coll_hook (hooks cs) ∧
     ptr_val (MsSolver_C.collect_context_C x) = coll_ctx (hooks cs)"

definition scalars_rep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ bool" where
  "scalars_rep s p cs ≡ scalars_fields (dedicated_heap_MsSolver_C s p) (heap_MsReal_C s (spe p)) cs"

text ‹The scalar components of the abstract record.›
definition scal_eq :: "cst ⇒ cst ⇒ bool" where
  "scal_eq cs cs' ≡ ok cs' = ok cs ∧ failed cs' = failed cs ∧ qh cs' = qh cs ∧
                    ctr cs' = ctr cs ∧ cfg cs' = cfg cs ∧ hooks cs' = hooks cs"

lemma scalars_fields_cong: "scalars_fields x pe cs ⟹ scal_eq cs cs' ⟹ scalars_fields x pe cs'"
  by (simp add: scalars_fields_def scal_eq_def)

lemma scal_eq_refl[simp]: "scal_eq cs cs"
  by (simp add: scal_eq_def)

section ‹‹solver_rep› (INVARIANTS.md 1.9)›

text ‹OWN: the blocks of the 21 sub-objects are pairwise disjoint and lie
  outside the struct.  (The ghost-table part of OWN in INVARIANTS.md is in
  each component representation.)›
definition OWN :: "lifted_globals ⇒ MsSolver_C ptr ⇒ bool" where
  "OWN s p ≡ (∀c. cblk s p c ∩ ptr_span p = {}) ∧
             (∀c c'. c ≠ c' ⟶ cblk s p c ∩ cblk s p c' = {})"

definition sfp :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set" where
  "sfp s p ≡ ptr_span p ∪ (⋃c. cblk s p c)"

definition solver_rep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ bool" where
  "solver_rep s p cs ≡
     IS_VALID(MsSolver_C) s p ∧ (∀c. crep s p c cs) ∧ OWN s p ∧ scalars_rep s p cs ∧
     nv cs = length (ass cs) ∧
     unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p ITrail))) = tcap cs ∧
     hfields s (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"

text ‹The scalar fields of the dedicated struct heap are unchanged (premise of
  the update lemmas).  Implied by ‹dedicated_heap_MsSolver_C t p =
  dedicated_heap_MsSolver_C s p› (‹sdedI›).›
definition sded :: "MsSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sded p s t ≡ ∀pe cs. scalars_fields (dedicated_heap_MsSolver_C t p) pe cs =
                        scalars_fields (dedicated_heap_MsSolver_C s p) pe cs"

lemma sdedI: "dedicated_heap_MsSolver_C t p = dedicated_heap_MsSolver_C s p ⟹ sded p s t"
  by (simp add: sded_def)

lemma sded_refl[simp]: "sded p s s"
  by (simp add: sded_def)

lemma sded_trans: "sded p s t ⟹ sded p t u ⟹ sded p s u"
  by (simp add: sded_def)

lemma sded_heap_w32_update[simp]: "sded p s (heap_w32_update f s)"
  by (simp add: sded_def)

lemma sded_heap_MsIntVec_C_update[simp]: "sded p s (heap_MsIntVec_C_update f s)"
  by (simp add: sded_def)

subsection ‹Basic facts›

lemma solver_rep_valid: "solver_rep s p cs ⟹ IS_VALID(MsSolver_C) s p"
  by (simp add: solver_rep_def)

lemma solver_rep_crep: "solver_rep s p cs ⟹ crep s p c cs"
  by (simp add: solver_rep_def)

lemma solver_rep_OWN: "solver_rep s p cs ⟹ OWN s p"
  by (simp add: solver_rep_def)

lemma solver_rep_scalars: "solver_rep s p cs ⟹ scalars_rep s p cs"
  by (simp add: solver_rep_def)

lemma solver_rep_nv: "solver_rep s p cs ⟹ nv cs = length (ass cs)"
  by (simp add: solver_rep_def)

lemma solver_rep_tcap:
  "solver_rep s p cs ⟹ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p ITrail))) = tcap cs"
  by (simp add: solver_rep_def)

lemma solver_rep_hfields:
  "solver_rep s p cs ⟹ hfields s (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
  by (simp add: solver_rep_def)

lemma cblk_sfp: "cblk s p c ⊆ sfp s p"
  by (auto simp: sfp_def)

lemma cfp_sfp: "cfp s p c ⊆ sfp s p"
  using fspan_sub[of p c] by (auto simp: cfp_split sfp_def)

lemma span_sfp: "ptr_span p ⊆ sfp s p"
  by (simp add: sfp_def)

lemma sfp_cfp: "sfp s p = ptr_span p ∪ (⋃c. cfp s p c)"
  using cfp_sfp[of s p] by (auto simp: sfp_def cfp_split)

lemma OWN_cblk_span: "OWN s p ⟹ cblk s p c ∩ ptr_span p = {}"
  by (simp add: OWN_def)

lemma OWN_cfp_disj:
  assumes "OWN s p" "c ≠ c'"
  shows "cfp s p c ∩ cfp s p c' = {}"
proof -
  have "fspan p c ∩ fspan p c' = {}" by (rule fspan_disj[OF assms(2)])
  moreover have "cblk s p c ∩ cblk s p c' = {}" using assms by (simp add: OWN_def)
  moreover have "fspan p c ∩ cblk s p c' = {}" "cblk s p c ∩ fspan p c' = {}"
    using OWN_cblk_span[OF assms(1)] fspan_sub[of p] by blast+
  ultimately show ?thesis by (auto simp: cfp_split)
qed

lemma solver_rep_cfp_disj: "solver_rep s p cs ⟹ c ≠ c' ⟹ cfp s p c ∩ cfp s p c' = {}"
  by (rule OWN_cfp_disj[OF solver_rep_OWN])

lemma OWN_cfp_span: "OWN s p ⟹ cfp s p c ∩ ptr_span p = fspan p c"
  using fspan_sub[of p c] OWN_cblk_span[of s p c] by (auto simp: cfp_split)

text ‹A sub-span of the struct that avoids the field of ‹c› avoids its
  whole footprint.›
lemma OWN_inner_disj:
  assumes "OWN s p" "X ⊆ ptr_span p" "X ∩ fspan p c = {}"
  shows "X ∩ cfp s p c = {}"
  using assms OWN_cblk_span[OF assms(1), of c] by (auto simp: cfp_split)

lemma solver_rep_typed:
  assumes r: "solver_rep s p cs" and x: "x ∈ sfp s p"
  shows "fst (heap_typing s x)"
proof (cases "x ∈ ptr_span p")
  case True then show ?thesis using solver_rep_valid[OF r] ptr_valid_typed by blast
next
  case False
  then obtain c where "x ∈ cfp s p c" using x by (auto simp: sfp_cfp)
  then show ?thesis using crep_typed[OF solver_rep_crep[OF r]] by blast
qed

lemma solver_rep_stack_disj:
  assumes r: "solver_rep s p cs"
  shows "sfp s p ∩ stack_free (heap_typing s) = {}"
proof -
  have "ptr_span p ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj[OF solver_rep_valid[OF r]]) simp
  then show ?thesis using crep_stack[OF solver_rep_crep[OF r]] by (fastforce simp: sfp_cfp)
qed

subsection ‹Field access›

lemma solver_rep_ivec:
  "solver_rep s p cs ⟹ irep s (ivp p f) (iget f cs)"
  using solver_rep_crep[of s p cs "CI f"] by simp

lemma solver_rep_ivec_rep:
  "solver_rep s p cs ⟹ int.rep s (ivp p f) (map word_of_int (iget f cs)) ∧ irange (iget f cs)"
  using solver_rep_ivec[of s p cs f] by (simp add: irep_def)

lemma solver_rep_cvec: "solver_rep s p cs ⟹ cref.rep s (cvp p f) (cget f cs)"
  using solver_rep_crep[of s p cs "CC f"] by simp

lemma solver_rep_act: "solver_rep s p cs ⟹ real.rep s (sact p) (map MsReal_C (act cs))"
  using solver_rep_crep[of s p cs CAct] by simp

lemma solver_rep_wl: "solver_rep s p cs ⟹ wl_rep s (swl p) (cst.wl cs)"
  using solver_rep_crep[of s p cs CWl] by simp

lemma solver_rep_arena: "solver_rep s p cs ⟹ arena_rep s (sar p) (ar cs)"
  using solver_rep_crep[of s p cs CAr] by simp

lemma solver_rep_heap: "solver_rep s p cs ⟹ heap_rep s (shp p) (hp cs, hix cs)"
  using solver_rep_crep[of s p cs CHp] by simp

text ‹The comparator hypothesis of the heap specifications.  The only extra
  condition is ‹nv ≤ |activity|› (W0 gives equality).›
lemma solver_rep_heap_cmp_ok:
  assumes r: "solver_rep s p cs" and n: "nv cs ≤ length (act cs)"
  shows "heap_cmp_ok s (shp p) (nv cs)"
proof -
  have "real.fp s (sact p) ∩ heap_fp s (shp p) = {}"
    using solver_rep_cfp_disj[OF r, of CAct CHp] by simp
  then show ?thesis
    using solver_rep_hfields[OF r] solver_rep_valid[OF r] solver_rep_act[OF r] n
    unfolding heap_cmp_ok_def var_order_ok_def
    by (intro exI[of _ p] conjI exI[of _ "map MsReal_C (act cs)"]) auto
qed

lemma solver_rep_heap_cmp_wf:
  "solver_rep s p cs ⟹ solver_wf cs ⟹ heap_cmp_ok s (shp p) (nv cs)"
  by (rule solver_rep_heap_cmp_ok) (auto simp: solver_wf_def W0_def)

section ‹The master update lemma›

text ‹One sub-object ‹c› changes within its footprint, newly acquired bytes
  ‹B› are fresh (‹sfresh›: in the old footprint, untyped or stack-free), an
  external region ‹X› outside the solver may change as well (caller out
  cells), and the dedicated struct heap is unchanged.  If the new state of
  ‹c› represents ‹cs'›, ‹cs'› agrees with ‹cs› on every other component and
  the scalars, then the solver represents ‹cs'›.›
lemma solver_rep_upd:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ cfp s p c ∪ B ∪ X" and fresh: "sfresh s (cfp s p c) B"
  assumes X: "X ∩ sfp s p = {}"
  assumes new: "crep t p c cs'" and nfp: "cfp t p c ⊆ cfp s p c ∪ B"
  assumes ded: "sded p s t"
  assumes oth: "⋀c' u. c' ≠ c ⟹ crep u p c' cs' = crep u p c' cs"
  assumes sc: "scal_eq cs cs'" and nv: "nv cs' = length (ass cs')"
  assumes tc1: "c = CI ITrail ⟹ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs'"
  assumes tc2: "c ≠ CI ITrail ⟹ tcap cs' = tcap cs"
  assumes hf: "c = CHp ⟹ hfields t (shp p) = hfields s (shp p)"
  shows "solver_rep t p cs' ∧ sfp t p ⊆ sfp s p ∪ B"
proof -
  let ?F = "cfp s p c"
  have own: "OWN s p" by (rule solver_rep_OWN[OF rep])
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have Fs: "?F ⊆ sfp s p" by (rule cfp_sfp)
  have ty: "⋀x. x ∈ sfp s p ⟹ fst (heap_typing s x)" by (rule solver_rep_typed[OF rep])
  have st: "sfp s p ∩ stack_free (heap_typing s) = {}" by (rule solver_rep_stack_disj[OF rep])
  text ‹Bytes of the solver outside ‹F› are not in ‹A›.›
  have outA: "⋀x. x ∈ sfp s p ⟹ x ∉ ?F ⟹ x ∉ A"
  proof
    fix x assume x: "x ∈ sfp s p" "x ∉ ?F" "x ∈ A"
    then have "x ∈ B ∨ x ∈ X" using A by blast
    then show False
    proof
      assume "x ∈ B"
      then show False using fresh x ty[OF x(1)] st by (auto simp: sfresh_def)
    next
      assume "x ∈ X" then show False using X x by blast
    qed
  qed
  have dis: "⋀c'. c' ≠ c ⟹ A ∩ cfp s p c' = {}"
    using outA OWN_cfp_disj[OF own] cfp_sfp by blast
  have fr': "⋀c'. c' ≠ c ⟹ crep t p c' cs ∧ cfp t p c' = cfp s p c'"
    using crep_frame[OF solver_rep_crep[OF rep] fr dis] by blast
  have cb': "⋀c'. c' ≠ c ⟹ cblk t p c' = cblk s p c'"
    using fr' by (simp add: cblk_def)
  have crep_t: "crep t p c' cs'" for c'
  proof (cases "c' = c")
    case True then show ?thesis using new by simp
  next
    case False then show ?thesis using fr'[OF False] oth[OF False] by simp
  qed
  text ‹Sub-spans of the struct avoiding the field of ‹c›.›
  have inner: "⋀Y. Y ⊆ ptr_span p ⟹ Y ∩ fspan p c = {} ⟹ Y ∩ A = {}"
  proof -
    fix Y assume Y: "Y ⊆ ptr_span p" "Y ∩ fspan p c = {}"
    have "Y ∩ ?F = {}" by (rule OWN_inner_disj[OF own Y])
    then show "Y ∩ A = {}" using outA Y(1) span_sfp[of p s] by blast
  qed
  have pv: "ptr_val p ∉ A"
    using inner[of "{ptr_val p}"] ptr_span_self[of p] ptr_val_notin_fspan[of p c] by blast
  have "¬ ptr_span p ⊆ A" using pv ptr_span_self[of p] by blast
  then have vp': "IS_VALID(MsSolver_C) t p" by (rule lframe_valid_notin[OF fr _ vp])
  have pe: "heap_MsReal_C t (spe p) = heap_MsReal_C s (spe p)"
  proof -
    have "ptr_span (spe p) ∩ A = {}"
      using inner[OF spe_sub] fspan_spe_disj[of p c] by blast
    then show ?thesis using fr by (auto simp: lframe_def heaps_agree_def)
  qed
  have scal: "scalars_rep t p cs'"
    using solver_rep_scalars[OF rep] ded pe scalars_fields_cong[OF _ sc]
    by (simp add: scalars_rep_def sded_def)
  have hft: "hfields t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
  proof (cases "c = CHp")
    case True then show ?thesis using hf solver_rep_hfields[OF rep] by simp
  next
    case False
    have "ptr_span (shp p) ∩ fspan p c = {}" using fspan_disj[OF False, of p] by (auto simp: Int_commute)
    then have "ptr_span (shp p) ∩ A = {}" by (intro inner) (use fspan_sub[of p CHp] in simp)
    then have "dedicated_heap_MsHeap_C t (shp p) = dedicated_heap_MsHeap_C s (shp p)"
      using fr by (auto simp: lframe_def heaps_agree_def)
    then show ?thesis using solver_rep_hfields[OF rep] by (simp add: hfields_def)
  qed
  have tct: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs'"
  proof (cases "c = CI ITrail")
    case True then show ?thesis using tc1 by simp
  next
    case False
    have "ptr_span (ivp p ITrail) ∩ fspan p c = {}"
      using fspan_disj[of "CI ITrail" c p] False by auto
    then have "ptr_span (ivp p ITrail) ∩ A = {}" by (intro inner) (use fspan_sub[of p "CI ITrail"] in simp)
    then have "heap_MsIntVec_C t (ivp p ITrail) = heap_MsIntVec_C s (ivp p ITrail)"
      using fr by (auto simp: lframe_def heaps_agree_def)
    then show ?thesis using solver_rep_tcap[OF rep] tc2[OF False] by simp
  qed
  text ‹Ownership in ‹t›.›
  have cbc: "cblk t p c ⊆ cblk s p c ∪ B"
    using nfp by (auto simp: cblk_def)
  have Bout: "⋀x. x ∈ B ⟹ x ∉ ?F ⟹ x ∉ sfp s p"
    using fresh ty st by (auto simp: sfresh_def)
  have own_t: "OWN t p"
    unfolding OWN_def
  proof (intro conjI allI impI)
    fix c' show "cblk t p c' ∩ ptr_span p = {}"
    proof (cases "c' = c")
      case True
      { fix x assume x: "x ∈ cblk t p c" "x ∈ ptr_span p"
        have xf: "x ∉ fspan p c" using x(1) by (simp add: cblk_def)
        have "x ∈ cblk s p c ∪ B" using x(1) cbc by blast
        then have False
        proof
          assume "x ∈ cblk s p c" then show False using x(2) OWN_cblk_span[OF own] by blast
        next
          assume "x ∈ B"
          moreover have "x ∉ ?F" using xf x(2) OWN_cfp_span[OF own, of c] by blast
          ultimately show False using Bout x(2) span_sfp by blast
        qed }
      then show ?thesis using True by blast
    next
      case False then show ?thesis using cb' OWN_cblk_span[OF own] by simp
    qed
  next
    fix c1 c2 :: comp assume ne: "c1 ≠ c2"
    show "cblk t p c1 ∩ cblk t p c2 = {}"
    proof (cases "c1 = c ∨ c2 = c")
      case False then show ?thesis using cb' own ne by (simp add: OWN_def)
    next
      case True
      have k: "⋀c'. c' ≠ c ⟹ cblk t p c ∩ cblk t p c' = {}"
      proof -
        fix c' assume c': "c' ≠ c"
        have "(?F ∪ B) ∩ cfp s p c' = {}"
          using OWN_cfp_disj[OF own c'[symmetric]] Bout cfp_sfp by blast
        moreover have "cblk t p c ⊆ ?F ∪ B" using cbc by (auto simp: cblk_def)
        moreover have "cblk t p c' ⊆ cfp s p c'" using cb'[OF c'] by (auto simp: cblk_def)
        ultimately show "cblk t p c ∩ cblk t p c' = {}" by blast
      qed
      show ?thesis using True ne k[of c2] k[of c1] by (auto simp: Int_commute)
    qed
  qed
  have "solver_rep t p cs'"
    unfolding solver_rep_def using vp' crep_t own_t scal nv tct hft by blast
  moreover have "sfp t p ⊆ sfp s p ∪ B"
  proof -
    { fix c' have "cblk t p c' ⊆ sfp s p ∪ B"
        using cbc cb'[of c'] cblk_sfp[of s p] by (cases "c' = c") auto }
    then show ?thesis by (auto simp: sfp_def)
  qed
  ultimately show ?thesis by blast
qed

section ‹Frames›

lemma solver_rep_frame:
  assumes rep: "solver_rep s p cs" and fr: "lframe A s t" and dis: "A ∩ sfp s p = {}"
  shows "solver_rep t p cs ∧ sfp t p = sfp s p"
proof -
  have dc: "⋀c. A ∩ cfp s p c = {}" using dis cfp_sfp by blast
  note cf = crep_frame[OF solver_rep_crep[OF rep] fr dc]
  have "ptr_span p ∩ A = {}" using dis span_sfp[of p s] by blast
  then have ded: "sded p s t" using fr by (intro sdedI) (auto simp: lframe_def heaps_agree_def)
  have "solver_rep t p cs ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd[OF rep fr _ _ _ _ _ ded, of CAct "{}" A])
       (use dis cf[of CAct] solver_rep_nv[OF rep] in ‹auto›)
  moreover have "sfp t p = sfp s p" using cf by (simp add: sfp_def cblk_def)
  ultimately show ?thesis by simp
qed

lemma solver_rep_frame_sfresh:
  assumes rep: "solver_rep s p cs" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
  assumes dis: "F ∩ sfp s p = {}"
  shows "solver_rep t p cs ∧ sfp t p = sfp s p ∧ B ∩ sfp t p = {}"
proof -
  have "(F ∪ B) ∩ sfp s p = {}"
    by (rule frame_sfresh_disj[OF fresh dis])
       (use solver_rep_typed[OF rep] solver_rep_stack_disj[OF rep] in auto)
  then show ?thesis using solver_rep_frame[OF rep fr] by auto
qed

lemma solver_rep_frame_fresh:
  "solver_rep s p cs ⟹ lframe (F ∪ B) s t ⟹ fresh_in s F B ⟹ F ∩ sfp s p = {} ⟹
   solver_rep t p cs ∧ sfp t p = sfp s p ∧ B ∩ sfp t p = {}"
  by (rule solver_rep_frame_sfresh) (auto intro: fresh_in_sfresh)

section ‹Update lemmas, one per kind of sub-object›

lemma iget_upd_simps[simp]:
  "iget g (cs⦇act := y⦈) = iget g cs" "iget g (cs⦇cst.wl := W⦈) = iget g cs"
  "iget g (cs⦇ar := a⦈) = iget g cs" "iget g (cs⦇hp := h⦈) = iget g cs"
  "iget g (cs⦇hix := h⦈) = iget g cs" "iget g (cs⦇nv := n⦈) = iget g cs"
  "iget g (cs⦇tcap := n⦈) = iget g cs"
  "iget g (cs⦇ass := x⦈) = (if g = IAssigns then x else iget g cs)"
  "iget g (cs⦇trail := x⦈) = (if g = ITrail then x else iget g cs)"
  "iget g (cs⦇ok := b⦈) = iget g cs" "iget g (cs⦇failed := b⦈) = iget g cs"
  "iget g (cs⦇qh := n⦈) = iget g cs" "iget g (cs⦇ctr := k⦈) = iget g cs"
  "iget g (cs⦇cfg := k'⦈) = iget g cs" "iget g (cs⦇hooks := k''⦈) = iget g cs"
  by (cases g; simp)+

lemma cget_upd_simps[simp]:
  "cget g (cs⦇act := y⦈) = cget g cs" "cget g (cs⦇cst.wl := W⦈) = cget g cs"
  "cget g (cs⦇ar := a⦈) = cget g cs" "cget g (cs⦇hp := h⦈) = cget g cs"
  "cget g (cs⦇hix := h⦈) = cget g cs" "cget g (cs⦇nv := n⦈) = cget g cs"
  "cget g (cs⦇tcap := n⦈) = cget g cs" "cget g (cs⦇ass := x⦈) = cget g cs"
  "cget g (cs⦇trail := x⦈) = cget g cs"
  "cget g (cs⦇ok := b⦈) = cget g cs" "cget g (cs⦇failed := b⦈) = cget g cs"
  "cget g (cs⦇qh := n⦈) = cget g cs" "cget g (cs⦇ctr := k⦈) = cget g cs"
  "cget g (cs⦇cfg := k'⦈) = cget g cs" "cget g (cs⦇hooks := k''⦈) = cget g cs"
  by (cases g; simp)+

text ‹Scalar updates of the abstract record leave every component alone.›
lemma crep_scal_upd[simp]:
  "crep u p c (cs⦇ok := b⦈) = crep u p c cs" "crep u p c (cs⦇failed := b⦈) = crep u p c cs"
  "crep u p c (cs⦇qh := n⦈) = crep u p c cs" "crep u p c (cs⦇ctr := k⦈) = crep u p c cs"
  "crep u p c (cs⦇cfg := k'⦈) = crep u p c cs" "crep u p c (cs⦇hooks := k''⦈) = crep u p c cs"
  by (cases c; simp)+

lemma iget_iupd_same[simp]: "iget f (iupd f g cs) = g (iget f cs)"
  by (cases f) simp_all

lemma iget_iupd_other[simp]: "f ≠ f' ⟹ iget f' (iupd f g cs) = iget f' cs"
  by (cases f; cases f') simp_all

lemma cget_iupd[simp]: "cget f' (iupd f g cs) = cget f' cs"
  by (cases f; cases f') simp_all

lemma iupd_proj[simp]:
  "act (iupd f g cs) = act cs" "cst.wl (iupd f g cs) = cst.wl cs" "ar (iupd f g cs) = ar cs"
  "hp (iupd f g cs) = hp cs" "hix (iupd f g cs) = hix cs" "nv (iupd f g cs) = nv cs"
  "tcap (iupd f g cs) = tcap cs" "scal_eq cs (iupd f g cs)"
  by (cases f; simp add: scal_eq_def)+

lemma ass_iupd: "f ≠ IAssigns ⟹ ass (iupd f g cs) = ass cs"
  by (cases f) simp_all

lemma iget_cupd[simp]: "iget f' (cupd f g cs) = iget f' cs"
  by (cases f; cases f') simp_all

lemma cget_cupd_same[simp]: "cget f (cupd f g cs) = g (cget f cs)"
  by (cases f) simp_all

lemma cget_cupd_other[simp]: "f ≠ f' ⟹ cget f' (cupd f g cs) = cget f' cs"
  by (cases f; cases f') simp_all

lemma cupd_proj[simp]:
  "act (cupd f g cs) = act cs" "cst.wl (cupd f g cs) = cst.wl cs" "ar (cupd f g cs) = ar cs"
  "hp (cupd f g cs) = hp cs" "hix (cupd f g cs) = hix cs" "nv (cupd f g cs) = nv cs"
  "tcap (cupd f g cs) = tcap cs" "ass (cupd f g cs) = ass cs" "scal_eq cs (cupd f g cs)"
  by (cases f; simp add: scal_eq_def)+

text ‹‹MsIntVec› field ‹f›.  The vector specifications provide
  ‹lframe (int.fp s v ∪ int.blk t v) s t› and ‹fresh_in s (int.fp s v) (int.blk t v)›
  (‹B = int.blk t v›), or ‹lframe (ptr_span v) s t› (‹B = {}›).  Changing the
  length of ‹assigns› or the capacity of ‹trail› needs the variants below.›
lemma solver_rep_upd_ivec:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ int.fp s (ivp p f) ∪ B ∪ X"
  assumes fresh: "sfresh s (int.fp s (ivp p f)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "irep t (ivp p f) xs" and nb: "int.blk t (ivp p f) ⊆ int.blk s (ivp p f) ∪ B"
  assumes ded: "sded p s t"
  assumes na: "f = IAssigns ⟹ length xs = nv cs"
  assumes nt: "f = ITrail ⟹ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs"
  shows "solver_rep t p (iupd f (λ_. xs) cs) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of "CI f" B])
  show "nv (iupd f (λ_. xs) cs) = length (ass (iupd f (λ_. xs) cs))"
    using na solver_rep_nv[OF rep] ass_iupd[of f] by (cases "f = IAssigns") simp_all
  show "crep u p c' (iupd f (λ_. xs) cs) = crep u p c' cs" if "c' ≠ CI f" for c' u
    using that by (cases c') auto
qed (use A fresh new nb nt in ‹auto simp: int.fp_def›)

lemma solver_rep_upd_assigns:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ int.fp s (ivp p IAssigns) ∪ B ∪ X"
  assumes fresh: "sfresh s (int.fp s (ivp p IAssigns)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "irep t (ivp p IAssigns) xs" and nb: "int.blk t (ivp p IAssigns) ⊆ int.blk s (ivp p IAssigns) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇ass := xs, nv := length xs⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of "CI IAssigns" B])
  show "crep u p c' (cs⦇ass := xs, nv := length xs⦈) = crep u p c' cs" if "c' ≠ CI IAssigns" for c' u
    using that by (cases c') auto
qed (use A fresh new nb in ‹auto simp: int.fp_def scal_eq_def›)

lemma solver_rep_upd_trail:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ int.fp s (ivp p ITrail) ∪ B ∪ X"
  assumes fresh: "sfresh s (int.fp s (ivp p ITrail)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "irep t (ivp p ITrail) xs" and nb: "int.blk t (ivp p ITrail) ⊆ int.blk s (ivp p ITrail) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇trail := xs, tcap := unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)))⦈) ∧
         sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of "CI ITrail" B])
  show "crep u p c' (cs⦇trail := xs, tcap := unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)))⦈) = crep u p c' cs" if "c' ≠ CI ITrail" for c' u
    using that by (cases c') auto
qed (use A fresh new nb solver_rep_nv[OF rep] in ‹auto simp: int.fp_def scal_eq_def›)

lemma solver_rep_upd_cvec:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ cref.fp s (cvp p f) ∪ B ∪ X"
  assumes fresh: "sfresh s (cref.fp s (cvp p f)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "cref.rep t (cvp p f) xs" and nb: "cref.blk t (cvp p f) ⊆ cref.blk s (cvp p f) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cupd f (λ_. xs) cs) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of "CC f" B])
  show "crep u p c' (cupd f (λ_. xs) cs) = crep u p c' cs" if "c' ≠ CC f" for c' u
    using that by (cases c') auto
qed (use A fresh new nb solver_rep_nv[OF rep] in ‹auto simp: cref.fp_def›)

lemma solver_rep_upd_act:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ real.fp s (sact p) ∪ B ∪ X"
  assumes fresh: "sfresh s (real.fp s (sact p)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "real.rep t (sact p) (map MsReal_C ys)" and nb: "real.blk t (sact p) ⊆ real.blk s (sact p) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇act := ys⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of CAct B])
  show "crep u p c' (cs⦇act := ys⦈) = crep u p c' cs" if "c' ≠ CAct" for c' u
    using that by (cases c') auto
qed (use A fresh new nb solver_rep_nv[OF rep] in ‹auto simp: real.fp_def scal_eq_def›)

lemma solver_rep_upd_wl:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ wl_fp s (swl p) ∪ B ∪ X"
  assumes fresh: "sfresh s (wl_fp s (swl p)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "wl_rep t (swl p) WL" and nb: "wl_fp t (swl p) ⊆ wl_fp s (swl p) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇cst.wl := WL⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of CWl B])
  show "crep u p c' (cs⦇cst.wl := WL⦈) = crep u p c' cs" if "c' ≠ CWl" for c' u
    using that by (cases c') auto
qed (use A fresh new nb solver_rep_nv[OF rep] in ‹auto simp: scal_eq_def›)

text ‹Watcher-vector operation on the entries of list ‹i› (see ‹wl_rep_upd_entry›
  for the two extra premises ‹gh› and ‹dirty›).›
lemma solver_rep_upd_wl_entry:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  assumes fr: "lframe A s t" and A: "A ⊆ watcher.fp s (ent s (swl p) i) ∪ B ∪ X"
  assumes fresh: "sfresh s (watcher.fp s (ent s (swl p) i)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "watcher.rep t (ent s (swl p) i) (map wenc ws)" "wrange ws"
  assumes nb: "watcher.blk t (ent s (swl p) i) ⊆ watcher.blk s (ent s (swl p) i) ∪ B"
  assumes gh: "ghost'state_'' t (ptr_val (wdata s (swl p))) = ghost'state_'' s (ptr_val (wdata s (swl p)))"
  assumes dirty: "(MsWatchList_C.dirty_C (heap_MsWatchList_C t (wdata s (swl p) +⇩p int i)) ≠ 0) = b"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (ws, b)]⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof -
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  have X': "X ∩ wl_fp s (swl p) = {}" using X cfp_sfp[of s p CWl] by auto
  note w = wl_rep_upd_entry[OF r i fr A fresh X' new nb gh dirty]
  have efp: "watcher.fp s (ent s (swl p) i) ⊆ wl_fp s (swl p)" by (rule wl_ent_fp[OF r i])
  show ?thesis
  proof (rule solver_rep_upd_wl[OF rep fr _ _ X conjunct1[OF w] conjunct2[OF w] ded])
    show "A ⊆ wl_fp s (swl p) ∪ B ∪ X" using A efp by blast
    show "sfresh s (wl_fp s (swl p)) B" by (rule sfresh_mono[OF fresh efp]) simp
  qed
qed

lemma solver_rep_upd_arena:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ arena_fp s (sar p) ∪ B ∪ X"
  assumes fresh: "sfresh s (arena_fp s (sar p)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "arena_rep t (sar p) AR" and nb: "arena_fp t (sar p) ⊆ arena_fp s (sar p) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇ar := AR⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of CAr B])
  show "crep u p c' (cs⦇ar := AR⦈) = crep u p c' cs" if "c' ≠ CAr" for c' u
    using that by (cases c') auto
qed (use A fresh new nb solver_rep_nv[OF rep] in ‹auto simp: scal_eq_def›)

lemma solver_rep_upd_heap:
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ heap_fp s (shp p) ∪ B ∪ X"
  assumes fresh: "sfresh s (heap_fp s (shp p)) B" and X: "X ∩ sfp s p = {}"
  assumes new: "heap_rep t (shp p) (HS, IX)" and nb: "heap_fp t (shp p) ⊆ heap_fp s (shp p) ∪ B"
  assumes ded: "sded p s t" and hf: "hfields t (shp p) = hfields s (shp p)"
  shows "solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd[OF rep fr _ _ X _ _ ded, of CHp B])
  show "crep u p c' (cs⦇hp := HS, hix := IX⦈) = crep u p c' cs" if "c' ≠ CHp" for c' u
    using that by (cases c') auto
qed (use A fresh new nb hf solver_rep_nv[OF rep] in ‹auto simp: scal_eq_def›)

text ‹Percolation results (‹ms_heap_decrease›/‹increase›, the present-key
  case of ‹ms_heap_update›).›
lemma solver_rep_heap_moved:
  assumes rep: "solver_rep s p cs" and hm: "heap_moved s (shp p) (hp cs) (hix cs) t"
  shows "∃HS IX. solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sfp t p = sfp s p ∧
                 mset HS = mset (hp cs) ∧ length IX = length (hix cs)"
proof -
  obtain HS IX f where h: "heap_rep t (shp p) (HS, IX)" "mset HS = mset (hp cs)" "length IX = length (hix cs)"
      and t: "t = heap_w32_update f s"
      and fr: "lframe (int.blk s (hh (shp p)) ∪ int.blk s (hi (shp p))) s t"
    using hm by (auto simp: heap_moved_def)
  have fp: "heap_fp t (shp p) = heap_fp s (shp p)" by (simp add: t heap_fp_def int.blk_def)
  have hf: "hfields t (shp p) = hfields s (shp p)" by (simp add: t hfields_def)
  have r: "solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_heap[OF rep fr _ _ _ h(1) _ _ hf, of "{}" "{}"])
       (auto simp: t heap_fp_def int.blk_def)
  have "sfp t p = sfp s p"
  proof -
    have "⋀c. cfp t p c = cfp s p c"
      subgoal for c by (cases c) (simp_all add: t int.fp_def int.blk_def cref.fp_def cref.blk_def
            real.fp_def real.blk_def heap_fp_def wl_fp_def wlist.fp_def wlist.blk_def
            watcher.blk_def arena_fp_def alloc.fp_def alloc.blk_def lblk_def)
      done
    then show ?thesis by (simp add: sfp_def cblk_def)
  qed
  then show ?thesis using r h by blast
qed

section ‹Reading and writing the struct itself›

text ‹AutoCorres2 reads fields through the derived heap ‹heap_MsSolver_C›.›
lemma heap_MsSolver_C_comp_reads[simp]:
  "seen_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''seen_C'']))"
  "assigns_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C'']))"
  "polarity_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''polarity_C'']))"
  "decision_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''decision_C'']))"
  "levels_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''levels_C'']))"
  "trail_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C'']))"
  "trail_lim_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))"
  "dirties_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''dirties_C'']))"
  "analyze_stack_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))"
  "analyze_toclear_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))"
  "assumptions_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assumptions_C'']))"
  "conflict_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''conflict_C'']))"
  "model_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''model_C'']))"
  "add_tmp_C (heap_MsSolver_C s p) = heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''add_tmp_C'']))"
  "reasons_C (heap_MsSolver_C s p) = heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''reasons_C'']))"
  "clauses_C (heap_MsSolver_C s p) = heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''clauses_C'']))"
  "learnts_C (heap_MsSolver_C s p) = heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''learnts_C'']))"
  "watches_C (heap_MsSolver_C s p) = heap_MsWatchListVec_C s (swl p)"
  "arena_C (heap_MsSolver_C s p) = heap_MsArena_C s (sar p)"
  "order_heap_C (heap_MsSolver_C s p) = heap_MsHeap_C s (shp p)"
  "progress_estimate_C (heap_MsSolver_C s p) = heap_MsReal_C s (spe p)"
  by (simp_all add: heap_MsSolver_C_def)

lemma scalars_fields_heap:
  "scalars_fields (heap_MsSolver_C s p) pe cs = scalars_fields (dedicated_heap_MsSolver_C s p) pe cs"
  by (simp add: scalars_fields_def heap_MsSolver_C_def)

text ‹The scalar equalities, read through ‹heap_MsSolver_C› (unfold
  ‹scalars_fields_def› for the individual fields).›
lemma solver_rep_scalars_heap:
  "solver_rep s p cs ⟹ scalars_fields (heap_MsSolver_C s p) (heap_MsReal_C s (spe p)) cs"
  using solver_rep_scalars by (simp add: scalars_fields_heap scalars_rep_def)

subsection ‹Writes of scalar fields›

text ‹A write ‹heap_MsSolver_C_map p (λ_. x)› that keeps every addressable field
  only changes the dedicated heap.›
definition addr_eq :: "MsSolver_C ⇒ MsSolver_C ⇒ bool" where
 "addr_eq x y ≡ seen_C x = seen_C y ∧ arena_C x = arena_C y ∧ model_C x = model_C y ∧
   trail_C x = trail_C y ∧ levels_C x = levels_C y ∧ add_tmp_C x = add_tmp_C y ∧
   assigns_C x = assigns_C y ∧ clauses_C x = clauses_C y ∧ dirties_C x = dirties_C y ∧
   learnts_C x = learnts_C y ∧ reasons_C x = reasons_C y ∧ watches_C x = watches_C y ∧
   MsSolver_C.activity_C x = MsSolver_C.activity_C y ∧ conflict_C x = conflict_C y ∧
   decision_C x = decision_C y ∧ polarity_C x = polarity_C y ∧ trail_lim_C x = trail_lim_C y ∧
   order_heap_C x = order_heap_C y ∧ assumptions_C x = assumptions_C y ∧
   analyze_stack_C x = analyze_stack_C y ∧ analyze_toclear_C x = analyze_toclear_C y ∧
   progress_estimate_C x = progress_estimate_C y"

lemma upd_triv:
  "heap_MsIntVec_C u q = v ⟹ heap_MsIntVec_C_update (λh. h(q := v)) u = u"
  "heap_MsCRefVec_C u q' = v' ⟹ heap_MsCRefVec_C_update (λh. h(q' := v')) u = u"
  "heap_MsRealVec_C u q'' = v'' ⟹ heap_MsRealVec_C_update (λh. h(q'' := v'')) u = u"
  "heap_MsReal_C u q3 = v3 ⟹ heap_MsReal_C_update (λh. h(q3 := v3)) u = u"
  by (cases u; auto)+

lemma heap_MsSolver_C_map_keep:
  assumes "addr_eq x (heap_MsSolver_C s p)"
  shows "heap_MsSolver_C_map p (λ_. x) s =
         dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old x)) s"
  using assms unfolding heap_MsSolver_C_map_def addr_eq_def
  by (simp add: upd_triv heap_MsArena_C.write_same heap_MsHeap_C.write_same
                heap_MsWatchListVec_C.write_same heap_MsSolver_C_def heap_MsArena_C_def
                heap_MsHeap_C_def heap_MsWatchListVec_C_def)

lemma lframe_ded_solver0:
  "lframe {ptr_val p} s (dedicated_heap_MsSolver_C_update (upd_fun p g) s)"
  unfolding lframe_def heaps_agree_def
  using ptr_span_self[of p] by (auto simp: upd_fun_def)

lemma solver_rep_ded_upd:
  assumes rep: "solver_rep s p cs" and t: "t = dedicated_heap_MsSolver_C_update (upd_fun p g) s"
  assumes sc: "scalars_fields (heap_MsSolver_C t p) (heap_MsReal_C s (spe p)) cs'"
  assumes oth: "⋀c u. crep u p c cs' = crep u p c cs"
  assumes nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap cs"
  shows "solver_rep t p cs' ∧ sfp t p = sfp s p"
proof -
  have fr: "lframe {ptr_val p} s t" unfolding t by (rule lframe_ded_solver0)
  have dis: "{ptr_val p} ∩ cfp s p c = {}" for c
    using ptr_val_notin_fspan[of p c] OWN_cblk_span[OF solver_rep_OWN[OF rep], of c]
          ptr_span_self[of p] by (auto simp: cfp_split)
  note cf = crep_frame[OF solver_rep_crep[OF rep] fr dis]
  have cb: "cblk t p c = cblk s p c" for c using cf by (simp add: cblk_def)
  have "solver_rep t p cs'"
    unfolding solver_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSolver_C) t p" using solver_rep_valid[OF rep] by (simp add: t)
    show "crep t p c cs'" for c using cf oth by simp
    show "OWN t p" using solver_rep_OWN[OF rep] by (simp add: OWN_def cb)
    show "scalars_rep t p cs'" using sc by (simp add: scalars_rep_def scalars_fields_heap t)
    show "nv cs' = length (ass cs')" by (rule nv)
    show "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs'"
      using solver_rep_tcap[OF rep] tc by (simp add: t)
    show "hfields t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
      using solver_rep_hfields[OF rep] by (simp add: t hfields_def)
  qed
  moreover have "sfp t p = sfp s p" by (simp add: sfp_def cb)
  ultimately show ?thesis by simp
qed

text ‹A scalar write (‹solver->qhead = v›, ‹solver->ok = false›, ...).  For
  ‹cs' = cs⦇qh := ...⦈› etc. the premise ‹oth› is solved by ‹simp›.›
lemma solver_rep_scalar_write:
  assumes rep: "solver_rep s p cs" and ae: "addr_eq x (heap_MsSolver_C s p)"
  assumes sc: "scalars_fields x (heap_MsReal_C s (spe p)) cs'"
  assumes oth: "⋀c u. crep u p c cs' = crep u p c cs"
  assumes nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. x) s) p cs' ∧
         sfp (heap_MsSolver_C_map p (λ_. x) s) p = sfp s p"
proof -
  note eq = heap_MsSolver_C_map_keep[OF ae]
  have rd: "heap_MsSolver_C (heap_MsSolver_C_map p (λ_. x) s) p = x"
    by (rule heap_MsSolver_C.read_write_same)
  have sc': "scalars_fields (heap_MsSolver_C (heap_MsSolver_C_map p (λ_. x) s) p) (heap_MsReal_C s (spe p)) cs'"
    using sc rd by simp
  show ?thesis
    unfolding eq by (rule solver_rep_ded_upd[OF rep refl sc'[unfolded eq] oth nv tc])
qed

section ‹Dead state and ghost-table exactness (INVARIANTS.md 0.3, 1.9)›

text ‹The release-only state.›
definition Dead :: "lifted_globals ⇒ MsSolver_C ptr ⇒ bool" where
  "Dead s p ≡ ∃cs. solver_rep s p cs ∧ failed cs"

lemma DeadI: "solver_rep s p cs ⟹ failed cs ⟹ Dead s p"
  by (auto simp: Dead_def)

lemma Dead_frame:
  "Dead s p ⟹ lframe A s t ⟹ A ∩ sfp s p = {} ⟹ Dead t p"
  unfolding Dead_def using solver_rep_frame by blast

abbreviation vbase :: "'a::c_type ptr ⇒ addr set" where
  "vbase d ≡ (if d = NULL then {} else {ptr_val d})"

text ‹Base addresses of all blocks owned by the solver.›
definition owned_bases :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set" where
  "owned_bases s p ≡
     (⋃f. vbase (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)))) ∪
     (⋃f. vbase (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)))) ∪
     vbase (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p))) ∪
     vbase (wdata s (swl p)) ∪
     (⋃i<wsize s (swl p). vbase (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)))) ∪
     vbase (aslots s (sar p)) ∪
     (⋃j<acount s (sar p). vbase (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (clause_of (acell s (sar p) j)))))) ∪
     vbase (MsIntVec_C.data_C (heap_MsIntVec_C s (hh (shp p)))) ∪
     vbase (MsIntVec_C.data_C (heap_MsIntVec_C s (hi (shp p))))"

text ‹Ghost-table exactness at the API boundary: the allocator table holds
  exactly the solver's blocks and the caller's blocks ‹X›.›
definition tbl_exact :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ bool" where
  "tbl_exact s p X ≡ dom (ghost'state_'' s) = owned_bases s p ∪ X"

lemma tbl_exact_owned: "tbl_exact s p X ⟹ owned_bases s p ⊆ dom (ghost'state_'' s)"
  by (simp add: tbl_exact_def)

end
