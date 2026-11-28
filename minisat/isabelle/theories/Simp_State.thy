(* Well-formedness of the base solver during the simplifier phase
   (isabelle/SIMP_PLAN.md WP3, findings K1-K3).

   The base MsSolver inside an MsSimpSolver never satisfies solver_wf
   (Solver_State) while simplification is on:
     - ms_simp_init sets arena.extra_clause_field (W5: not a_xfield);
     - the dummy unit bwdsub_tmpunit is alive but not a root (W5);
     - ms_simp_remove_clause frees a clause but leaves it in clauses until
       ms_simp_cleanup_clauses (W5, W10);
     - ms_simp_reloc_all relocates freed queue entries: live non-root slots
       with mark 1 ("zombies", K2) (W5);
     - ms_simp_init installs simp_collect_hook (W11).
   swf H R X Z cs is solver_wf with these four deviations made explicit:
     R  lazily removed clauses: in clauses, present, not alive (freed);
     X  the dummy unit(s): alive, one literal, mark 0, not a root;
     Z  zombies: alive, mark 1, not a root;
     H  the address of simp_collect_hook (a parameter: this theory is pure;
        Simp_Rep instantiates it with ptr_val core.simp_collect_hook).
   Nothing in X or Z is watched or a reason.  W4, W6, W7 and W10 are stated
   over drop_refs R cs (the clause list without R), which is what the core
   relocation and the counters see.

   The arena invariant of swf is arena_wf' (slack csize <= s_aw allowed,
   finding SR1).
   Bridge: solver_wf cs <-> swf H {} {} {} cs, no xfield, compact arena
   (arena_compact), no collect hook (swf_solver_wf).  K3: after turn-off the base is solver_wf
   (simp_wf_turn_off).

   This theory imports no AutoCorres theory. *)
theory Simp_State
  imports Simp_Steps
begin

section ‹Arena well-formedness with slack (finding SR1)›

text ‹‹arena_wf› requires every slot to occupy exactly the words of its
  clause (‹s_aw = csize›).  After ‹ms_clause_strengthen› the clause shrinks in
  place while the slot keeps its allocated words (as in the source, where
  ‹shrink› leaves the region words allocated).  ‹arena_wf'› relaxes this to
  ‹csize ≤ s_aw›.  Offsets and ‹a_words› are still sums of ‹s_aw› (the C
  allocator advances by the allocated size), and the wasted counter is still
  the sum of the freed slots' current ‹csize›: ‹ms_arena_free› adds the
  clause's current size ‹1 + literals.size + has_extra›, like the source.

  Finding SR4 (lead decision, SR3_DESIGN.md §5/§7): a clause may also be
  shrunk after it was freed (‹ms_simp_strengthen_clause›, size-2 branch:
  ‹ms_simp_remove_clause› frees, then ‹ms_clause_strengthen› shrinks), so
  the wasted counter is only bracketed: at least the sum of the freed slots'
  current ‹csize› and at most the sum of their allocated words ‹s_aw›.  Under
  ‹arena_compact› both bounds coincide, so ‹arena_wf› (with its equation) is
  still ‹arena_wf' ∧ arena_compact› (‹arena_wf_compact›).›
definition arena_wf' :: "arena_abs ⇒ bool" where
  "arena_wf' A ⟷
     (∀j<length (a_slots A).
        unat (s_ref (a_slots A ! j)) = sum_list (map s_aw (take j (a_slots A))) ∧
        csize (s_cl (a_slots A ! j)) ≤ s_aw (a_slots A ! j)) ∧
     a_words A = sum_list (map s_aw (a_slots A)) ∧ a_words A ≤ 2^32 - 1 ∧
     sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A))) ≤ a_wasted A ∧
     a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots A))) ∧
     a_wasted A ≤ a_words A ∧
     (∀s∈set (a_slots A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)) ∧
     (∀s∈set (a_slots A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits) ∧
     (∀s∈set (a_slots A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧
                         (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
                         c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s)))"

text ‹No slack: every slot occupies exactly its clause's words.›
definition arena_compact :: "arena_abs ⇒ bool" where
  "arena_compact A ⟷ (∀s∈set (a_slots A). s_aw s = csize (s_cl s))"

lemma sum_filter_compact:
  "∀s∈set xs. s_aw s = csize (s_cl s) ⟹
   sum_list (map s_aw (filter P xs)) = sum_list (map (csize ∘ s_cl) (filter P xs))"
  by (induction xs) auto

lemma sum_filter_slack:
  "∀s∈set xs. csize (s_cl s) ≤ s_aw s ⟹
   sum_list (map (csize ∘ s_cl) (filter P xs)) ≤ sum_list (map s_aw (filter P xs))"
  by (induction xs) (auto intro: add_mono)

lemma arena_wf_compact: "arena_wf A ⟷ arena_wf' A ∧ arena_compact A"
proof
  assume w: "arena_wf A"
  have "arena_compact A" unfolding arena_compact_def
  proof
    fix s assume "s ∈ set (a_slots A)"
    then obtain j where "j < length (a_slots A)" "s = a_slots A ! j" by (auto simp: in_set_conv_nth)
    then show "s_aw s = csize (s_cl s)" using w by (simp add: arena_wf_def)
  qed
  moreover have "arena_wf' A"
    using w sum_filter_compact[of "a_slots A" s_freed] ‹arena_compact A›
    unfolding arena_wf_def arena_wf'_def arena_compact_def by (simp only:) auto
  ultimately show "arena_wf' A ∧ arena_compact A" by simp
next
  assume w: "arena_wf' A ∧ arena_compact A"
  have "s_aw (a_slots A ! j) = csize (s_cl (a_slots A ! j))" if "j < length (a_slots A)" for j
    using w nth_mem[OF that] by (simp add: arena_compact_def)
  moreover have "a_wasted A = sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A)))"
    using w sum_filter_compact[of "a_slots A" s_freed] unfolding arena_wf'_def arena_compact_def
    by (elim conjE) linarith
  ultimately show "arena_wf A" using w unfolding arena_wf_def arena_wf'_def
    by (elim conjE, intro conjI; (assumption | simp))
qed

lemma arena_wf_w2: "arena_wf A ⟹ arena_wf' A"
  by (simp add: arena_wf_compact)

section ‹Generalised database invariant›

definition drop_refs :: "32 word set ⇒ cst ⇒ cst" where
  "drop_refs R cs = cs⦇cls := filter (λr. r ∉ R) (cls cs)⦈"

lemma drop_refs_empty[simp]: "drop_refs {} cs = cs"
  by (simp add: drop_refs_def)

lemma drop_refs_simps[simp]:
  "ar (drop_refs R cs) = ar cs" "lrn (drop_refs R cs) = lrn cs" "nv (drop_refs R cs) = nv cs"
  "trail (drop_refs R cs) = trail cs" "tlim (drop_refs R cs) = tlim cs" "rsn (drop_refs R cs) = rsn cs"
  "cst.wl (drop_refs R cs) = cst.wl cs" "ass (drop_refs R cs) = ass cs" "lvl (drop_refs R cs) = lvl cs"
  "dec (drop_refs R cs) = dec cs" "dirties (drop_refs R cs) = dirties cs" "qh (drop_refs R cs) = qh cs"
  "ok (drop_refs R cs) = ok cs" "ctr (drop_refs R cs) = ctr cs" "hooks (drop_refs R cs) = hooks cs"
  "cls (drop_refs R cs) = filter (λr. r ∉ R) (cls cs)"
  by (simp_all add: drop_refs_def)

lemma drop_refs_cl[simp]: "cl (drop_refs R cs) = cl cs" "clits (drop_refs R cs) = clits cs"
  by (simp_all add: drop_refs_def cl_def clits_def fun_eq_iff)

lemma db_refs_drop: "db_refs (drop_refs R cs) = (set (cls cs) - R) ∪ set (lrn cs)"
  by (auto simp: db_refs_def)

text ‹W5 with the lazily removed clauses ‹R›, the dummy units ‹X› and the
  zombies ‹Z›; the extra clause field is free, and the arena may have slack
  (‹arena_wf'›, finding SR1: strengthened clauses keep their slot words).›
definition SW5 :: "32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ bool" where
  "SW5 R X Z cs ⟷
     arena_wf' (ar cs) ∧ (∀s∈set (a_slots (ar cs)). ¬ s_reloced s) ∧
     distinct (cls cs @ lrn cs) ∧
     R ⊆ set (cls cs) ∧ (∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r) ∧
     {r. alive (ar cs) r} = db_refs (drop_refs R cs) ∪ X ∪ Z ∧
     X ∩ Z = {} ∧ X ∩ db_refs cs = {} ∧ Z ∩ db_refs cs = {} ∧
     (∀r∈set (cls cs). ¬ c_learnt (cl cs r)) ∧ (∀r∈set (lrn cs). c_learnt (cl cs r)) ∧
     (∀r∈db_refs (drop_refs R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0) ∧
     (∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0) ∧
     (∀s∈set (a_slots (ar cs)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1)"

text ‹Dummy units and zombies are never watched.›
definition SWX :: "32 word set ⇒ cst ⇒ bool" where
  "SWX Y cs ⟷ (∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)). wref w ∉ Y)"

text ‹W11: the collect hook may be the simplifier's.›
definition SW11 :: "64 word ⇒ cst ⇒ bool" where
  "SW11 H cs ⟷ int_hook (hooks cs) ∈ {IH_Null, IH_External} ∧ coll_hook (hooks cs) ∈ {0, H}"

definition swf :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ bool" where
  "swf H R X Z cs ⟷
     W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 (drop_refs R cs) ∧ SW5 R X Z cs ∧
     W6 (drop_refs R cs) ∧ SWX (X ∪ Z) cs ∧ W7 (drop_refs R cs) ∧ W8 cs ∧ W9 cs ∧
     W10 (drop_refs R cs) ∧ SW11 H cs"

lemma swfD:
  assumes "swf H R X Z cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 (drop_refs R cs)" "SW5 R X Z cs"
        "W6 (drop_refs R cs)" "SWX (X ∪ Z) cs" "W7 (drop_refs R cs)" "W8 cs" "W9 cs"
        "W10 (drop_refs R cs)" "SW11 H cs"
  using assms by (simp_all add: swf_def)

section ‹Bridge to ‹solver_wf››

text ‹Going back to ‹W5› needs, besides no extra field, a compact arena
  (‹arena_compact›: no slot has slack).  During the simplifier phase this can
  fail after strengthening (SR1); it is restored by the final collection of
  the turn-off path, whose relocation copies every live clause into a fresh
  arena slot of exactly ‹csize› words (cf. ‹arena_wf_compact›).›
lemma SW5_W5: "SW5 {} {} {} cs ∧ ¬ a_xfield (ar cs) ∧ arena_compact (ar cs) ⟷ W5 cs"
  unfolding SW5_def W5_def arena_wf_compact by auto

lemma SW11_W11: "SW11 H cs ∧ coll_hook (hooks cs) = 0 ⟷ W11 cs"
  unfolding SW11_def W11_def by auto

lemma SWX_empty[simp]: "SWX {} cs"
  by (simp add: SWX_def)

theorem swf_solver_wf:
  "solver_wf cs ⟷
     swf H {} {} {} cs ∧ ¬ a_xfield (ar cs) ∧ arena_compact (ar cs) ∧ coll_hook (hooks cs) = 0"
  unfolding solver_wf_def swf_def using SW5_W5[of cs] SW11_W11[of H cs] by auto

lemma solver_wf_swf: "solver_wf cs ⟹ swf H {} {} {} cs"
  using swf_solver_wf[of cs H] by simp

lemma solver_wf_compact: "solver_wf cs ⟹ arena_compact (ar cs)"
  using swf_solver_wf[of cs 0] by simp

text ‹K3, base level: no lazily removed clauses, no dummy unit, no zombies,
  no extra field, a compact arena and no collect hook give back
  ‹solver_wf›.›
lemma swf_turn_off:
  "swf H {} {} {} cs ⟹ ¬ a_xfield (ar cs) ⟹ arena_compact (ar cs) ⟹ coll_hook (hooks cs) = 0 ⟹
   solver_wf cs"
  using swf_solver_wf[of cs H] by simp

section ‹Consequences of ‹SW5››

lemma SW5_R: "SW5 R X Z cs ⟹ R = {r ∈ set (cls cs). ¬ alive (ar cs) r}"
  unfolding SW5_def db_refs_drop by blast

lemma SW5_alive_cls: "SW5 R X Z cs ⟹ r ∈ set (cls cs) ⟹ r ∉ R ⟹ alive (ar cs) r ∧ c_mark (cl cs r) = 0"
  unfolding SW5_def db_refs_drop by blast

lemma SW5_alive_lrn: "SW5 R X Z cs ⟹ r ∈ set (lrn cs) ⟹ alive (ar cs) r ∧ c_mark (cl cs r) = 0"
  unfolding SW5_def db_refs_drop by blast

lemma SW5_alive_cases:
  "SW5 R X Z cs ⟹ alive (ar cs) r ⟹ r ∈ db_refs (drop_refs R cs) ∨ r ∈ X ∨ r ∈ Z"
  unfolding SW5_def by blast

lemma SW5_X_alive: "SW5 R X Z cs ⟹ r ∈ X ⟹ alive (ar cs) r ∧ r ∉ db_refs cs"
  unfolding SW5_def by blast

lemma SW5_Z_alive: "SW5 R X Z cs ⟹ r ∈ Z ⟹ alive (ar cs) r ∧ r ∉ db_refs cs"
  unfolding SW5_def by blast

lemma SW5_R_lrn: "SW5 R X Z cs ⟹ R ∩ set (lrn cs) = {}"
  unfolding SW5_def by auto

text ‹Without lazily removed clauses every original clause is live in the
  sense of ‹Simp_Steps›, and the current formula is the base formula.›
lemma swf_slive: "swf H {} X Z (sb S) ⟹ r ∈ set (cls (sb S)) ⟹ slive S r"
  using SW5_alive_cls[OF swfD(6), of H "{}" X Z "sb S" r] by (simp add: slive_def)

lemma swf_scur:
  assumes "swf H {} X Z (sb S)"
  shows "scur S = map (clits (sb S)) (cls (sb S)) @ units (root (α (sb S)))"
proof -
  have "filter (slive S) (cls (sb S)) = cls (sb S)"
    using swf_slive[OF assms] by (simp add: filter_id_conv)
  then show ?thesis by (simp add: scur_def)
qed

section ‹The simp-phase invariant›

text ‹‹swf› of the base, the logical invariant of ‹Simp_Steps›, and the
  link between them: the dummy unit is ‹bwdsub_tmpunit›; while
  simplification is on it is alive, the arena has the extra field and the
  collect hook (if installed) is the simplifier's.›
definition simp_wf :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "simp_wf H F R X Z S ⟷
     swf H R X Z (sb S) ∧ simp_inv F S ∧ X ⊆ {s_tmpunit S} ∧
     (s_use_simp S ⟶ X = {s_tmpunit S} ∧ a_xfield (ar (sb S)))"

lemma simp_wfD:
  assumes "simp_wf H F R X Z S"
  shows "swf H R X Z (sb S)" "simp_inv F S" "X ⊆ {s_tmpunit S}"
        "s_use_simp S ⟹ X = {s_tmpunit S}" "s_use_simp S ⟹ a_xfield (ar (sb S))"
  using assms by (simp_all add: simp_wf_def)

text ‹K3: after turn-off (simplifier data released, extra field cleared, the
  final collection dropped the removed clauses, the dummy unit and the
  zombies, its relocation left no slack, and A8 cleared the hook) the base
  satisfies ‹solver_wf›, and the current formula of the simp invariant is the
  formula of the base.›
theorem simp_wf_turn_off:
  assumes w: "simp_wf H F {} {} {} S"
    and x: "¬ a_xfield (ar (sb S))" and c: "arena_compact (ar (sb S))"
    and h: "coll_hook (hooks (sb S)) = 0"
  shows "solver_wf (sb S)"
    and "ok (sb S) ⟹ linv F (sv S)"
    and "¬ ok (sb S) ⟹ ¬ satisfiable F"
    and "scur S = map (clits (sb S)) (cls (sb S)) @ units (root (α (sb S)))"
proof -
  note D = simp_wfD[OF w]
  show "solver_wf (sb S)" by (rule swf_turn_off[OF D(1) x c h])
  show "ok (sb S) ⟹ linv F (sv S)" "¬ ok (sb S) ⟹ ¬ satisfiable F"
    using D(2) by (simp_all add: simp_inv_def)
  show "scur S = map (clits (sb S)) (cls (sb S)) @ units (root (α (sb S)))"
    by (rule swf_scur[OF D(1)])
qed

end
