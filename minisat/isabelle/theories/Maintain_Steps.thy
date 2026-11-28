(* Pure (heap-free) effects of clause-database maintenance and garbage
   collection (c/minisat_maintain.c, c/minisat_gc.c) on the record cst, with
   the preservation of solver_wf and the effect on the abstraction alpha
   (isabelle/INVARIANTS.md 3.5.3, 3.5.4, 4.4 item 3).

   No AutoCorres theory is imported: the heap-level contracts of the C
   functions are proved later by refinement to the effects defined here. *)
theory Maintain_Steps
  imports BCP_Steps
begin

section ‹Removing a list of clauses›

text ‹The removal loops of ‹reduce_db› (102-111) and ‹remove_satisfied›
  (55-61) call ‹ms_solver_remove_clause› on the removed references in vector
  order and compact the vector to the kept ones. The physical state after
  the loop is ‹remove_all cs rs›.›
definition remove_all :: "cst ⇒ 32 word list ⇒ cst" where
  "remove_all cs rs = drop_refs (set rs) (foldl remove_eff cs rs)"

lemma mark_dirty_asm_cfg [simp]: "asm (mark_dirty x cs) = asm cs" "cfg (mark_dirty x cs) = cfg cs"
  by (simp_all add: mark_dirty_def)

lemma detach_eff_asm_cfg [simp]: "asm (detach_eff cs r) = asm cs" "cfg (detach_eff cs r) = cfg cs"
  by (simp_all add: detach_eff_def Let_def)

lemma remove_eff_asm_cfg [simp]: "asm (remove_eff cs r) = asm cs" "cfg (remove_eff cs r) = cfg cs"
  by (simp_all add: remove_eff_unfold Let_def)

lemma drop_refs_asm_cfg [simp]: "asm (drop_refs R cs) = asm cs" "cfg (drop_refs R cs) = cfg cs"
  by (simp_all add: drop_refs_def)

lemma foldl_remove_sel [simp]:
  "trail (foldl remove_eff cs rs) = trail cs" "tlim (foldl remove_eff cs rs) = tlim cs"
  "nv (foldl remove_eff cs rs) = nv cs" "ok (foldl remove_eff cs rs) = ok cs"
  "qh (foldl remove_eff cs rs) = qh cs" "lvl (foldl remove_eff cs rs) = lvl cs"
  "ass (foldl remove_eff cs rs) = ass cs" "cls (foldl remove_eff cs rs) = cls cs"
  "lrn (foldl remove_eff cs rs) = lrn cs" "dec (foldl remove_eff cs rs) = dec cs"
  "failed (foldl remove_eff cs rs) = failed cs" "seen (foldl remove_eff cs rs) = seen cs"
  "hp (foldl remove_eff cs rs) = hp cs" "hix (foldl remove_eff cs rs) = hix cs"
  "hooks (foldl remove_eff cs rs) = hooks cs" "tcap (foldl remove_eff cs rs) = tcap cs"
  "pol (foldl remove_eff cs rs) = pol cs" "act (foldl remove_eff cs rs) = act cs"
  "clits (foldl remove_eff cs rs) = clits cs" "db_refs (foldl remove_eff cs rs) = db_refs cs"
  "asm (foldl remove_eff cs rs) = asm cs" "cfg (foldl remove_eff cs rs) = cfg cs"
  by (induction rs arbitrary: cs)
     (simp_all only: foldl_Cons foldl_Nil remove_eff_sel remove_clits remove_eff_asm_cfg)

lemma foldl_remove_lv [simp]: "lv (foldl remove_eff cs rs) = lv cs"
  by (simp add: lv_def fun_eq_iff)

lemma foldl_remove_true_lit [simp]: "true_lit (foldl remove_eff cs rs) = true_lit cs"
  by (simp add: true_lit_def fun_eq_iff)

text ‹Removal only erases reasons.›
lemma foldl_remove_rsn:
  "r ≠ cref_undef ⟹ rsn (foldl remove_eff cs rs) ! v = r ⟹ rsn cs ! v = r"
proof (induction rs arbitrary: cs)
  case (Cons r' rs)
  have "rsn (remove_eff cs r') ! v = r" using Cons.IH[of "remove_eff cs r'"] Cons.prems by simp
  with Cons.prems(1) show ?case
    by (cases "v = lit_var (clits cs r' ! 0)"; cases "v < length (rsn cs)") (auto simp: not_less list_update_beyond split: if_splits)
qed simp

lemma remove_true_lit [simp]: "true_lit (remove_eff cs r) = true_lit cs"
  by (simp add: true_lit_def fun_eq_iff)

lemma foldl_remove_locked:
  "r ≠ cref_undef ⟹ locked (foldl remove_eff cs rs) r ⟹ locked cs r"
  using foldl_remove_rsn[of r cs rs] by (simp add: locked_def)

text ‹A clause that is not removed keeps its locked status: the reasons
  erased by the removal of ‹r'› belong to ‹r'›.›
lemma foldl_remove_locked_iff:
  assumes "r ≠ cref_undef" "r ∉ set rs"
  shows "locked (foldl remove_eff cs rs) r ⟷ locked cs r"
  using assms
proof (induction rs arbitrary: cs)
  case (Cons r' rs)
  have "locked (remove_eff cs r') r ⟷ locked cs r"
  proof -
    have "rsn (remove_eff cs r') ! lit_var (clits cs r ! 0) = r ⟷ rsn cs ! lit_var (clits cs r ! 0) = r"
      using Cons.prems
      by (cases "lit_var (clits cs r ! 0) = lit_var (clits cs r' ! 0)";
          cases "lit_var (clits cs r ! 0) < length (rsn cs)") (auto simp: locked_def not_less list_update_beyond)
    then show ?thesis by (simp add: locked_def)
  qed
  with Cons show ?case by simp
qed simp

lemma remove_all_snoc:
  "remove_all cs (rs @ [r]) = drop_refs (insert r (set rs)) (remove_eff (foldl remove_eff cs rs) r)"
  by (simp add: remove_all_def)

theorem remove_all_wf:
  assumes wf: "solver_wf cs" and d: "distinct rs" and sub: "set rs ⊆ db_refs cs"
    and lk: "∀r∈set rs. locked cs r ⟶ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "solver_wf (remove_all cs rs)"
  using d sub lk
proof (induction rs rule: rev_induct)
  case Nil
  then show ?case using wf by (simp add: remove_all_def)
next
  case (snoc r rs)
  let ?c = "foldl remove_eff cs rs"
  have IH: "solver_wf (drop_refs (set rs) ?c)" using snoc by (simp add: remove_all_def)
  have r: "r ∈ db_refs ?c" "r ∉ set rs" using snoc.prems by auto
  have nu: "r ≠ cref_undef" using W5_db_ref_ne_undef[OF solver_wfD(6)[OF wf]] snoc.prems by auto
  have rr: "r ∈ set (rs @ [r])" by simp
  have l: "locked cs r ⟶ lv cs (lit_var (clits cs r ! 0)) = 0" by (rule bspec[OF snoc.prems(3) rr])
  have "lv ?c (lit_var (clits ?c r ! 0)) = 0" if "locked ?c r"
    unfolding foldl_remove_lv foldl_remove_sel(19) by (rule mp[OF l foldl_remove_locked[OF nu that]])
  then show ?case unfolding remove_all_snoc by (rule remove_wf[OF IH r])
qed

lemma alpha_remove_all: "α (remove_all cs rs) = α (drop_refs (set rs) cs)"
  by (simp add: remove_all_def alpha_drop_refs) (simp add: α_def rootlen_def)

text ‹Abstract effect of dropping references: ‹inv_remove_satisfied› for the
  original clauses (which must be satisfied by the root trail) and
  ‹inv_reduce› for the learnt ones.›
theorem drop_refs_solver_inv:
  assumes inv: "solver_inv F0 (α cs)"
    and sat: "∀r∈R. r ∈ set (cls cs) ⟶ (∃l∈set (clits cs r). l ∈ set (root (α cs)))"
  shows "solver_inv F0 (α (drop_refs R cs))"
proof -
  let ?S = "α cs"
  let ?O' = "map (clits cs) (filter (λr. r ∉ R) (cls cs))"
  let ?L' = "map (clits cs) (filter (λr. r ∉ R) (lrn cs))"
  have S: "orig ?S = map (clits cs) (cls cs)" "learnt ?S = map (clits cs) (lrn cs)"
    by (simp_all add: α_def)
  have 1: "solver_inv F0 (?S⦇orig := ?O'⦈)"
  proof (rule inv_remove_satisfied[OF inv])
    show "set ?O' ⊆ set (orig ?S)" using S by auto
    show "∀C∈set (orig ?S) - set ?O'. ∃l∈set C. l ∈ set (root ?S)"
      using S sat by auto
  qed
  have "solver_inv F0 (?S⦇orig := ?O', learnt := ?L'⦈)"
    using inv_reduce[OF 1, of ?L'] S by auto
  then show ?thesis by (simp add: alpha_drop_refs)
qed

corollary remove_all_solver_inv:
  assumes "solver_inv F0 (α cs)"
    and "∀r∈set rs. r ∈ set (cls cs) ⟶ (∃l∈set (clits cs r). l ∈ set (root (α cs)))"
  shows "solver_inv F0 (α (remove_all cs rs))"
  using drop_refs_solver_inv[OF assms] by (simp add: alpha_remove_all)

lemma remove_all_sel [simp]:
  "ok (remove_all cs rs) = ok cs" "trail (remove_all cs rs) = trail cs"
  "tlim (remove_all cs rs) = tlim cs" "qh (remove_all cs rs) = qh cs"
  "ass (remove_all cs rs) = ass cs" "dec (remove_all cs rs) = dec cs" "nv (remove_all cs rs) = nv cs"
  "lvl (remove_all cs rs) = lvl cs" "clits (remove_all cs rs) = clits cs"
  "cls (remove_all cs rs) = filter (λr. r ∉ set rs) (cls cs)"
  "lrn (remove_all cs rs) = filter (λr. r ∉ set rs) (lrn cs)"
  "failed (remove_all cs rs) = failed cs" "hooks (remove_all cs rs) = hooks cs"
  "hp (remove_all cs rs) = hp cs" "hix (remove_all cs rs) = hix cs"
  "asm (remove_all cs rs) = asm cs" "cfg (remove_all cs rs) = cfg cs"
  by (simp_all add: remove_all_def)

lemma AINV_of_solver_inv:
  assumes "AINV F0 cs" "ok cs' = ok cs" "ok cs ⟹ solver_inv F0 (α cs')"
  shows "AINV F0 cs'"
  using assms by (simp add: AINV_def ainv_def)

section ‹3.5.4 ‹ms_solver_remove_satisfied››

text ‹The result of ‹ms_solver_satisfied› (3.3.7). It reads only the trail
  and clause literals, so its value in the intermediate states of the loop
  is its value at entry (‹sat_root_foldl›).›
definition sat_root :: "cst ⇒ 32 word ⇒ bool" where
  "sat_root cs r ⟷ (∃l∈set (clits cs r). true_lit cs l)"

lemma sat_root_foldl [simp]: "sat_root (foldl remove_eff cs rs) = sat_root cs"
  by (simp add: sat_root_def fun_eq_iff)

text ‹The vector processed: ‹learnts› (‹lr›) or ‹clauses›.›
definition roots_of :: "cst ⇒ bool ⇒ 32 word list" where
  "roots_of cs lr = (if lr then lrn cs else cls cs)"

definition rs_removed :: "cst ⇒ bool ⇒ 32 word list" where
  "rs_removed cs lr = filter (sat_root cs) (roots_of cs lr)"

definition remove_satisfied_eff :: "cst ⇒ bool ⇒ cst" where
  "remove_satisfied_eff cs lr = remove_all cs (rs_removed cs lr)"

lemma W5_disjoint: "W5 cs ⟹ set (cls cs) ∩ set (lrn cs) = {}"
  by (simp add: W5_def)

lemma W5_distinct: "W5 cs ⟹ distinct (cls cs)" "W5 cs ⟹ distinct (lrn cs)"
  by (simp_all add: W5_def)

text ‹The kept references, in their original order (the C compaction).›
lemma remove_satisfied_vectors:
  assumes "W5 cs"
  shows "lrn (remove_satisfied_eff cs True) = filter (λr. ¬ sat_root cs r) (lrn cs)"
    "cls (remove_satisfied_eff cs True) = cls cs"
    "cls (remove_satisfied_eff cs False) = filter (λr. ¬ sat_root cs r) (cls cs)"
    "lrn (remove_satisfied_eff cs False) = lrn cs"
proof -
  have dj: "set (cls cs) ∩ set (lrn cs) = {}" by (rule W5_disjoint[OF assms])
  show "lrn (remove_satisfied_eff cs True) = filter (λr. ¬ sat_root cs r) (lrn cs)"
    "cls (remove_satisfied_eff cs False) = filter (λr. ¬ sat_root cs r) (cls cs)"
    by (auto simp: remove_satisfied_eff_def rs_removed_def roots_of_def intro!: filter_cong)
  show "cls (remove_satisfied_eff cs True) = cls cs" "lrn (remove_satisfied_eff cs False) = lrn cs"
    using dj by (auto simp: remove_satisfied_eff_def rs_removed_def roots_of_def intro!: filter_True)
qed

lemma dl0_lv:
  assumes "W2 cs" "dl cs = 0" "l ∈ set (trail cs)"
  shows "lv cs (lit_var l) = 0"
proof -
  obtain i where "i < length (trail cs)" "trail cs ! i = l" using assms(3) by (auto simp: in_set_conv_nth)
  then show ?thesis using lv_trail[OF assms(1)] level_at_le_dl[of cs i] assms(2) by auto
qed

theorem remove_satisfied_wf:
  assumes wf: "solver_wf cs" and d0: "dl cs = 0"
  shows "solver_wf (remove_satisfied_eff cs lr)"
  unfolding remove_satisfied_eff_def
proof (rule remove_all_wf[OF wf])
  note w = solver_wfD[OF wf]
  show "distinct (rs_removed cs lr)"
    using W5_distinct[OF w(6)] by (simp add: rs_removed_def roots_of_def)
  show "set (rs_removed cs lr) ⊆ db_refs cs"
    by (auto simp: rs_removed_def roots_of_def db_refs_def)
  show "∀r∈set (rs_removed cs lr). locked cs r ⟶ lv cs (lit_var (clits cs r ! 0)) = 0"
    using dl0_lv[OF w(3) d0] by (auto simp: locked_def true_lit_def)
qed

text ‹Abstraction: ‹inv_remove_satisfied› for ‹clauses› (a satisfied
  clause has a true literal, and at level 0 the trail is the root) and
  ‹inv_reduce› for ‹learnts›.›
theorem remove_satisfied_solver_inv:
  assumes inv: "solver_inv F0 (α cs)" and d0: "dl cs = 0"
  shows "solver_inv F0 (α (remove_satisfied_eff cs lr))"
  unfolding remove_satisfied_eff_def
proof (rule remove_all_solver_inv[OF inv])
  have "root (α cs) = trail cs" using root_eq_trail_dl0[OF d0] by (simp add: α_def)
  then show "∀r∈set (rs_removed cs lr). r ∈ set (cls cs) ⟶ (∃l∈set (clits cs r). l ∈ set (root (α cs)))"
    by (auto simp: rs_removed_def sat_root_def true_lit_def)
qed

lemma remove_satisfied_sel [simp]:
  "ok (remove_satisfied_eff cs lr) = ok cs" "trail (remove_satisfied_eff cs lr) = trail cs"
  "tlim (remove_satisfied_eff cs lr) = tlim cs" "qh (remove_satisfied_eff cs lr) = qh cs"
  "dl (remove_satisfied_eff cs lr) = dl cs" "cfg (remove_satisfied_eff cs lr) = cfg cs"
  "nv (remove_satisfied_eff cs lr) = nv cs" "ass (remove_satisfied_eff cs lr) = ass cs"
  "dec (remove_satisfied_eff cs lr) = dec cs" "asm (remove_satisfied_eff cs lr) = asm cs"
  "hix (remove_satisfied_eff cs lr) = hix cs"
  by (simp_all add: remove_satisfied_eff_def dl_def)

theorem remove_satisfied_AINV:
  assumes "AINV F0 cs" "dl cs = 0"
  shows "AINV F0 (remove_satisfied_eff cs lr)"
proof (rule AINV_of_solver_inv[OF assms(1)])
  show "ok (remove_satisfied_eff cs lr) = ok cs" by simp
  show "solver_inv F0 (α (remove_satisfied_eff cs lr))" if "ok cs"
    by (rule remove_satisfied_solver_inv[OF AINV_ok[OF assms(1) that] assms(2)])
qed

section ‹3.5.4 ‹ms_solver_reduce_db››

text ‹‹reduction_sort› permutes the learnt vector (comparator opaque, no
  ordering property): the vector after sorting is any ‹P› with
  ‹mset P = mset (lrn cs)›.›
lemma lrn_perm_wf:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)"
  shows "solver_wf (cs⦇lrn := P⦈)"
proof -
  note w = solver_wfD[OF wf]
  let ?c = "cs⦇lrn := P⦈"
  have sP: "set P = set (lrn cs)" using P by (metis set_mset_mset)
  have dP: "distinct P = distinct (lrn cs)" using P by (rule mset_eq_imp_distinct_iff)
  have db: "db_refs ?c = db_refs cs" using sP by (simp add: db_refs_def)
  have ce: "clits ?c = clits cs" "cl ?c = cl cs" by (simp_all add: clits_def cl_def fun_eq_iff)
  have "W0 ?c" using w(1) W0_cong[of ?c cs] by simp
  moreover have "W1 ?c" using w(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using w(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using w(4) W3_cong[of ?c cs] by simp
  moreover have "W4 ?c" using w(5) by (simp add: W4_def db ce lv_def)
  moreover have "W5 ?c" using w(6) sP dP by (simp add: W5_def db ce)
  moreover have "W6 ?c" using w(7) by (simp add: W6_def db ce)
  moreover have "W7 ?c" using w(8) by (simp add: W7_def wl_inv_def db ce lv_def)
  moreover have "W8 ?c" using w(9) W8_cong[of ?c cs] by simp
  moreover have "W9 ?c" using w(10) bcp_W9_cong[of ?c cs] by simp
  moreover have "W10 ?c" using w(11) sP by (simp add: W10_def ce)
  moreover have "W11 ?c" using w(12) bcp_W11_cong[of ?c cs] by simp
  ultimately show ?thesis by (simp add: solver_wf_def)
qed

text ‹The removal rule of lines 102-111 on the sorted vector ‹P›: position
  ‹i› is removed iff the clause has more than two literals, is not locked,
  and ‹i < n/2› or its activity is below ‹cla_inc / n›. The float test is
  the opaque predicate ‹thr› on the activity bits.›
definition reduce_removed :: "cst ⇒ 32 word list ⇒ (32 word ⇒ bool) ⇒ 32 word list" where
  "reduce_removed cs P thr =
     map (λi. P ! i)
       (filter (λi. 2 < length (clits cs (P ! i)) ∧ ¬ locked cs (P ! i) ∧
                    (i < length P div 2 ∨ thr (c_act (cl cs (P ! i)))))
         [0..<length P])"

definition reduce_eff :: "cst ⇒ 32 word list ⇒ (32 word ⇒ bool) ⇒ cst" where
  "reduce_eff cs P thr = remove_all (cs⦇lrn := P⦈) (reduce_removed cs P thr)"

text ‹The C evaluates the rule in the intermediate state of the loop; for a
  reference not removed so far it has its entry value.›
lemma aclause_aupd_field:
  assumes "⋀s. s_ref (f s) = s_ref s" "⋀s. g (s_cl (f s)) = g (s_cl s)"
  shows "g (aclause (aupd A r f) r') = g (aclause A r')"
proof -
  have m: "map (g ∘ s_cl) (a_slots (aupd A r f)) = map (g ∘ s_cl) (a_slots A)"
    by (rule aupd_map) (simp add: assms(2))
  have l: "length (a_slots (aupd A r f)) = length (a_slots A)" by (simp add: aupd_def)
  have i: "aidx (aupd A r f) r' = aidx A r'" by (rule aidx_cong[OF map_s_ref_aupd[OF assms(1)]])
  show ?thesis
  proof (cases "aidx A r' < length (a_slots A)")
    case True
    then show ?thesis using m l i unfolding aclause_def by (metis comp_apply nth_map)
  next
    case False
    then show ?thesis unfolding aclause_def i by (simp add: aupd_def not_less nth_update_beyond)
  qed
qed

lemma remove_act [simp]: "c_act (cl (remove_eff cs r) r') = c_act (cl cs r')"
  unfolding cl_def remove_eff_sel arena_wasted_upd
  by (rule aclause_aupd_field) (simp_all add: free_slot_def)

lemma foldl_remove_act [simp]: "c_act (cl (foldl remove_eff cs rs) r) = c_act (cl cs r)"
  by (induction rs arbitrary: cs) simp_all

theorem reduce_rule_stable:
  assumes "r ≠ cref_undef" "r ∉ set rs"
  shows "(2 < length (clits (foldl remove_eff cs rs) r) ∧ ¬ locked (foldl remove_eff cs rs) r ∧
          (b ∨ thr (c_act (cl (foldl remove_eff cs rs) r)))) ⟷
         (2 < length (clits cs r) ∧ ¬ locked cs r ∧ (b ∨ thr (c_act (cl cs r))))"
  using foldl_remove_locked_iff[OF assms] by simp

lemma reduce_removed_props:
  assumes "distinct P"
  shows "distinct (reduce_removed cs P thr)" "set (reduce_removed cs P thr) ⊆ set P"
    "r ∈ set (reduce_removed cs P thr) ⟹ ¬ locked cs r ∧ 2 < length (clits cs r)"
proof -
  have inj: "inj_on (λi. P ! i) {0..<length P}" using assms by (simp add: inj_on_def nth_eq_iff_index_eq)
  have "inj_on (λi. P ! i) (set (filter Q [0..<length P]))" for Q by (rule inj_on_subset[OF inj]) auto
  then show "distinct (reduce_removed cs P thr)" unfolding reduce_removed_def distinct_map by simp
  show "set (reduce_removed cs P thr) ⊆ set P" by (auto simp: reduce_removed_def)
  show "r ∈ set (reduce_removed cs P thr) ⟹ ¬ locked cs r ∧ 2 < length (clits cs r)"
    by (auto simp: reduce_removed_def)
qed

lemma lrn_upd_sel [simp]:
  "locked (cs⦇lrn := P⦈) = locked cs" "clits (cs⦇lrn := P⦈) = clits cs" "cl (cs⦇lrn := P⦈) = cl cs"
  "lv (cs⦇lrn := P⦈) = lv cs"
  by (simp_all add: fun_eq_iff locked_def true_lit_def clits_def cl_def lv_def)

theorem reduce_wf:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)"
  shows "solver_wf (reduce_eff cs P thr)"
proof -
  have wf': "solver_wf (cs⦇lrn := P⦈)" by (rule lrn_perm_wf[OF wf P])
  have dP: "distinct P" using W5_distinct(2)[OF solver_wfD(6)[OF wf']] by simp
  note R = reduce_removed_props[OF dP, where cs = cs and thr = thr]
  show ?thesis unfolding reduce_eff_def
  proof (rule remove_all_wf[OF wf' R(1)])
    show "set (reduce_removed cs P thr) ⊆ db_refs (cs⦇lrn := P⦈)" using R(2) by (auto simp: db_refs_def)
    show "∀r∈set (reduce_removed cs P thr). locked (cs⦇lrn := P⦈) r ⟶
            lv (cs⦇lrn := P⦈) (lit_var (clits (cs⦇lrn := P⦈) r ! 0)) = 0"
      using R(3) by simp
  qed
qed

text ‹The kept learnts: the sorted vector without the removed ones, in
  order; every clause with at most two literals and every locked one is kept.›
lemma reduce_lrn:
  assumes "solver_wf cs" "mset P = mset (lrn cs)"
  shows "lrn (reduce_eff cs P thr) = filter (λr. r ∉ set (reduce_removed cs P thr)) P"
    "cls (reduce_eff cs P thr) = cls cs"
    "r ∈ set (lrn cs) ⟹ length (clits cs r) ≤ 2 ∨ locked cs r ⟹ r ∈ set (lrn (reduce_eff cs P thr))"
proof -
  have sP: "set P = set (lrn cs)" using assms(2) by (metis set_mset_mset)
  have dP: "distinct P" using assms(2) W5_distinct(2)[OF solver_wfD(6)[OF assms(1)]]
    by (metis mset_eq_imp_distinct_iff)
  note R = reduce_removed_props[OF dP, where cs = cs and thr = thr]
  show "lrn (reduce_eff cs P thr) = filter (λr. r ∉ set (reduce_removed cs P thr)) P"
    by (simp add: reduce_eff_def)
  show "cls (reduce_eff cs P thr) = cls cs"
    using R(2) sP W5_disjoint[OF solver_wfD(6)[OF assms(1)]] by (auto simp: reduce_eff_def intro!: filter_True)
  assume r: "r ∈ set (lrn cs)" "length (clits cs r) ≤ 2 ∨ locked cs r"
  then have "r ∉ set (reduce_removed cs P thr)" using R(3) by force
  then show "r ∈ set (lrn (reduce_eff cs P thr))" using r(1) sP by (simp add: reduce_eff_def)
qed

theorem reduce_solver_inv:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)" and inv: "solver_inv F0 (α cs)"
  shows "solver_inv F0 (α (reduce_eff cs P thr))"
proof -
  have sP: "set P = set (lrn cs)" using P by (metis set_mset_mset)
  have e: "α (cs⦇lrn := P⦈) = (α cs)⦇learnt := map (clits cs) P⦈" by (simp add: α_def rootlen_def)
  have inv': "solver_inv F0 (α (cs⦇lrn := P⦈))"
    unfolding e by (rule inv_reduce[OF inv]) (simp add: α_def sP)
  have dP: "distinct P" using P W5_distinct(2)[OF solver_wfD(6)[OF wf]]
    by (metis mset_eq_imp_distinct_iff)
  note R = reduce_removed_props[OF dP, where cs = cs and thr = thr]
  have "∀r∈set (reduce_removed cs P thr). r ∉ set (cls cs)"
    using R(2) sP W5_disjoint[OF solver_wfD(6)[OF wf]] by auto
  then show ?thesis unfolding reduce_eff_def
    by (intro remove_all_solver_inv[OF inv']) simp
qed

theorem reduce_AINV:
  assumes "solver_wf cs" "mset P = mset (lrn cs)" "AINV F0 cs"
  shows "AINV F0 (reduce_eff cs P thr)"
proof (rule AINV_of_solver_inv[OF assms(3)])
  show "ok (reduce_eff cs P thr) = ok cs" by (simp add: reduce_eff_def)
  show "solver_inv F0 (α (reduce_eff cs P thr))" if "ok cs"
    by (rule reduce_solver_inv[OF assms(1,2) AINV_ok[OF assms(3) that]])
qed

section ‹3.5.3 Garbage collection (‹reloc_all›, ‹garbage_collect›)›

text ‹The copy made by ‹ms_arena_reloc› into a target arena without the
  extra clause field (‹garbage_collect› initialises it with ‹false›,
  ‹minisat_gc.c:52›): this is ‹reloc_cl T c› of ‹core/Arena.thy› for
  ‹¬ a_xfield T› (literals, learnt flag and mark copied, activity copied
  for learnt clauses, ‹has_extra = learnt›, abstraction 0).›
definition gc_copy :: "cval ⇒ cval" where
  "gc_copy c = ⦇c_lits = c_lits c, c_learnt = c_learnt c, c_xtra = c_learnt c, c_mark = c_mark c,
                c_act = (if c_learnt c then c_act c else 0), c_absw = 0⦈"

lemma gc_copy_simps [simp]:
  "c_lits (gc_copy c) = c_lits c" "c_learnt (gc_copy c) = c_learnt c" "c_mark (gc_copy c) = c_mark c"
  "c_xtra (gc_copy c) = c_learnt c"
  by (simp_all add: gc_copy_def)

text ‹The relocation-map conditions the C proof of ‹reloc_all› must
  establish for the final target arena ‹B› and the map ‹ρ› recorded in the
  source slots (‹s_reloc›): ‹B› is well formed without the extra field,
  holds no freed or relocated slot, and ‹ρ› maps the live clauses
  (‹db_refs›, which are exactly the clauses reachable from watchers, trail
  reasons, ‹learnts› and ‹clauses› after ‹clean_all_watches›) bijectively
  onto the slots of ‹B›, each slot holding the copy of its source clause.›
definition gc_map_ok :: "cst ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ bool" where
  "gc_map_ok cs ρ B ⟷
     arena_wf B ∧ ¬ a_xfield B ∧ (∀s∈set (a_slots B). ¬ s_freed s ∧ ¬ s_reloced s) ∧
     inj_on ρ (db_refs cs) ∧ ρ ` db_refs cs = arefs B ∧
     (∀r∈db_refs cs. aclause B (ρ r) = gc_copy (aclause (ar cs) r))"

text ‹Watcher references are relocated (blockers and dirty flags kept).›
definition reloc_wl :: "(32 word ⇒ 32 word) ⇒ (watcher list × bool) list ⇒ (watcher list × bool) list" where
  "reloc_wl ρ W = map (apfst (map (apfst ρ))) W"

text ‹Lines 16-33: the reason of every trail variable is relocated when it
  is not UNDEF (under W4 it is locked, so the branch 26-31 always
  relocates, see ‹trail_reason_locked›). Reasons of unassigned variables are
  left unchanged: they are stale and keep their old-arena value (finding
  D4); they are not cleared.›
definition reloc_rsn :: "cst ⇒ (32 word ⇒ 32 word) ⇒ 32 word list" where
  "reloc_rsn cs ρ =
     map (λv. if v ∈ lit_var ` set (trail cs) ∧ rsn cs ! v ≠ cref_undef then ρ (rsn cs ! v) else rsn cs ! v)
       [0..<length (rsn cs)]"

definition gc_reloc :: "cst ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ cst" where
  "gc_reloc cs ρ B = cs⦇ar := B, wl := reloc_wl ρ (wl cs), rsn := reloc_rsn cs ρ,
                        lrn := map ρ (lrn cs), cls := map ρ (cls cs)⦈"

text ‹‹ms_solver_garbage_collect› (success path): ‹clean_all_watches›,
  relocation of all references into the fresh arena ‹B›, then
  ‹ms_arena_move(&target, &arena)›.›
definition garbage_collect_eff :: "cst ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ cst" where
  "garbage_collect_eff cs ρ B = gc_reloc (clean_all_eff cs) ρ B"

lemma reloc_wl_nth:
  "length (reloc_wl ρ W) = length W"
  "x < length W ⟹ reloc_wl ρ W ! x = (map (apfst ρ) (fst (W ! x)), snd (W ! x))"
  by (simp_all add: reloc_wl_def apfst_def map_prod_def split_beta)

lemma reloc_rsn_nth:
  "length (reloc_rsn cs ρ) = length (rsn cs)"
  "v < length (rsn cs) ⟹ reloc_rsn cs ρ ! v =
     (if v ∈ lit_var ` set (trail cs) ∧ rsn cs ! v ≠ cref_undef then ρ (rsn cs ! v) else rsn cs ! v)"
  by (simp_all add: reloc_rsn_def)

lemma gc_reloc_sel [simp]:
  "ar (gc_reloc cs ρ B) = B" "wl (gc_reloc cs ρ B) = reloc_wl ρ (wl cs)"
  "rsn (gc_reloc cs ρ B) = reloc_rsn cs ρ"
  "lrn (gc_reloc cs ρ B) = map ρ (lrn cs)" "cls (gc_reloc cs ρ B) = map ρ (cls cs)"
  "trail (gc_reloc cs ρ B) = trail cs" "tlim (gc_reloc cs ρ B) = tlim cs" "lvl (gc_reloc cs ρ B) = lvl cs"
  "nv (gc_reloc cs ρ B) = nv cs" "ass (gc_reloc cs ρ B) = ass cs" "dec (gc_reloc cs ρ B) = dec cs"
  "ok (gc_reloc cs ρ B) = ok cs" "qh (gc_reloc cs ρ B) = qh cs" "hp (gc_reloc cs ρ B) = hp cs"
  "hix (gc_reloc cs ρ B) = hix cs" "seen (gc_reloc cs ρ B) = seen cs" "failed (gc_reloc cs ρ B) = failed cs"
  "tcap (gc_reloc cs ρ B) = tcap cs" "dirties (gc_reloc cs ρ B) = dirties cs"
  "hooks (gc_reloc cs ρ B) = hooks cs" "ctr (gc_reloc cs ρ B) = ctr cs" "pol (gc_reloc cs ρ B) = pol cs"
  "act (gc_reloc cs ρ B) = act cs" "asm (gc_reloc cs ρ B) = asm cs" "cfg (gc_reloc cs ρ B) = cfg cs"
  by (simp_all add: gc_reloc_def)

lemma gc_reloc_derived [simp]:
  "lv (gc_reloc cs ρ B) = lv cs" "dl (gc_reloc cs ρ B) = dl cs"
  "db_refs (gc_reloc cs ρ B) = ρ ` db_refs cs"
  by (simp_all add: lv_def dl_def db_refs_def fun_eq_iff image_Un)

lemma slot_clause:
  assumes "arena_wf B" "s ∈ set (a_slots B)"
  shows "s_ref s ∈ arefs B" "aclause B (s_ref s) = s_cl s"
proof -
  obtain j where j: "j < length (a_slots B)" "s = a_slots B ! j" using assms(2) by (auto simp: in_set_conv_nth)
  show r: "s_ref s ∈ arefs B" using assms(2) by (simp add: arefs_def)
  note A = aidx_props[OF assms(1) r]
  have "aidx B (s_ref s) = j"
    using distinct_map_nth_inj[OF arena_refs_distinct[OF assms(1)] A(1) j(1)] A(2) j(2) by simp
  then show "aclause B (s_ref s) = s_cl s" using j(2) by (simp add: aclause_def)
qed

lemma gc_alive:
  assumes "gc_map_ok cs ρ B"
  shows "alive B r ⟷ r ∈ arefs B"
proof -
  have "arena_wf B" "∀s∈set (a_slots B). ¬ s_freed s ∧ ¬ s_reloced s" using assms by (simp_all add: gc_map_ok_def)
  then show ?thesis using aidx_props[of B r] by (auto simp: alive_def)
qed

lemma gc_cl:
  assumes "gc_map_ok cs ρ B" "r ∈ db_refs cs"
  shows "cl (gc_reloc cs ρ B) (ρ r) = gc_copy (cl cs r)" "clits (gc_reloc cs ρ B) (ρ r) = clits cs r"
  using assms by (simp_all add: gc_map_ok_def cl_def clits_def)

lemma gc_ref:
  assumes "gc_map_ok cs ρ B" "r ∈ db_refs cs"
  shows "ρ r ∈ arefs B" "ρ r ≠ cref_undef" "alive B (ρ r)"
proof -
  show r: "ρ r ∈ arefs B" using assms by (auto simp: gc_map_ok_def)
  show "ρ r ≠ cref_undef" using assms(1) r arena_ref_ne_undef by (auto simp: gc_map_ok_def)
  show "alive B (ρ r)" using gc_alive[OF assms(1)] r by simp
qed

lemma count_list_map_inj:
  assumes "inj_on f D" "set xs ⊆ D" "r ∈ D"
  shows "count_list (map f xs) (f r) = count_list xs r"
  using assms(2)
proof (induction xs)
  case (Cons a xs)
  have "f a = f r ⟷ a = r" using assms(1,3) Cons.prems by (auto dest: inj_onD)
  then show ?case using Cons by simp
qed simp

text ‹Under W4 every non-UNDEF trail reason is locked, so the C relocates it.›
lemma trail_reason_locked:
  assumes "W1 cs" "W4 cs" "W5 cs" "p ∈ set (trail cs)" "rsn cs ! lit_var p ≠ cref_undef"
  shows "locked cs (rsn cs ! lit_var p)"
  using W4_reason(2)[OF assms] assms(4) by (simp add: locked_def true_lit_def)

text ‹After ‹clean_all_watches› every watcher refers to a live clause.›
lemma clean_watchers_live:
  assumes wf: "solver_wf cs" and nd: "∀x<2 * nv cs. ¬ snd (wl cs ! x)"
    and x: "x < 2 * nv cs" and w: "w ∈ set (fst (wl cs ! x))"
  shows "wref w ∈ db_refs cs" "valid_lit (nv cs) (wblk w)"
    "int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)}"
    "wblk w ∈ set (clits cs (wref w))"
proof -
  note w6 = solver_wfD(7)[OF wf, unfolded W6_def]
  have W: "wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    using conjunct1[OF w6] x w by blast
  have a: "alive (ar cs) (wref w)" using W nd x by blast
  then show "wref w ∈ db_refs cs" using solver_wfD(6)[OF wf] by (auto simp: W5_def)
  show "valid_lit (nv cs) (wblk w)" "int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)}"
    "wblk w ∈ set (clits cs (wref w))" using W a by simp_all
qed

theorem gc_reloc_wf:
  assumes wf: "solver_wf cs" and nd: "∀x<2 * nv cs. ¬ snd (wl cs ! x)" and g: "gc_map_ok cs ρ B"
  shows "solver_wf (gc_reloc cs ρ B)"
proof -
  note w = solver_wfD[OF wf]
  let ?c = "gc_reloc cs ρ B"
  have gB: "arena_wf B" "¬ a_xfield B" "∀s∈set (a_slots B). ¬ s_freed s ∧ ¬ s_reloced s"
    "inj_on ρ (db_refs cs)" "ρ ` db_refs cs = arefs B" "∀r∈db_refs cs. aclause B (ρ r) = gc_copy (aclause (ar cs) r)"
    using g by (simp_all add: gc_map_ok_def)
  have lw: "length (wl cs) = 2 * nv cs" and lr: "length (rsn cs) = nv cs" using w(1) by (simp_all add: W0_def)
  note CL = gc_cl[OF g] and RF = gc_ref[OF g]
  have "W0 ?c" using w(1) W0_cong[of ?c cs] by (simp add: reloc_wl_nth reloc_rsn_nth)
  moreover have "W1 ?c" using w(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using w(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using w(4) W3_cong[of ?c cs] by simp
  moreover have "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have i: "i < length (trail cs)" by simp
    define v where "v = lit_var (trail cs ! i)"
    have vl: "v < length (rsn cs)" using W1_valid[OF w(2)] i lr by (simp add: v_def valid_lit_def)
    have vt: "v ∈ lit_var ` set (trail cs)" using i by (simp add: v_def)
    have w4: "W4_at cs i" using w(5) i by (simp add: W4_alt)
    show "W4_at ?c i"
    proof (cases "rsn cs ! v = cref_undef")
      case True
      then have e: "reloc_rsn cs ρ ! v = cref_undef" using vl by (simp add: reloc_rsn_nth)
      show ?thesis using w4 True unfolding W4_at_def gc_reloc_sel gc_reloc_derived v_def[symmetric] e by simp
    next
      case False
      let ?r = "rsn cs ! v"
      have r: "?r ∈ db_refs cs" "clits cs ?r ! 0 = trail cs ! i"
        "∀l'∈set (tl (clits cs ?r)). lit_neg l' ∈ set (take i (trail cs))"
        using w4 False unfolding W4_at_def v_def[symmetric] by simp_all
      have e: "reloc_rsn cs ρ ! v = ρ ?r" using vl vt False by (simp add: reloc_rsn_nth)
      show ?thesis unfolding W4_at_def gc_reloc_sel gc_reloc_derived v_def[symmetric] e
        using r RF[OF r(1)] CL(2)[OF r(1)] by simp
    qed
  qed
  moreover have "W5 ?c"
  proof -
    have dcl: "distinct (cls cs @ lrn cs)" using w(6) by (simp add: W5_def)
    have "inj_on ρ (set (cls cs @ lrn cs))" using gB(4) by (simp add: db_refs_def)
    then have d: "distinct (map ρ (cls cs) @ map ρ (lrn cs))"
      using dcl by (simp only: map_append[symmetric] distinct_map)
    have al: "{r. alive B r} = ρ ` db_refs cs" using gc_alive[OF g] gB(5) by auto
    have lc: "∀r∈set (map ρ (cls cs)). ¬ c_learnt (cl ?c r)"
      using w(6) CL(1) by (auto simp: W5_def db_refs_def)
    have ll: "∀r∈set (map ρ (lrn cs)). c_learnt (cl ?c r)"
      using w(6) CL(1) by (auto simp: W5_def db_refs_def)
    have cc: "∀r∈ρ ` db_refs cs. 2 ≤ length (clits ?c r) ∧ distinct (map lit_var (clits ?c r)) ∧
                     (∀l∈set (clits ?c r). valid_lit (nv cs) l) ∧ c_mark (cl ?c r) = 0"
    proof
      fix r' assume "r' ∈ ρ ` db_refs cs"
      then obtain r where r: "r ∈ db_refs cs" "r' = ρ r" by blast
      have "2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
            (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
        using w(6) r(1) unfolding W5_def by blast
      then show "2 ≤ length (clits ?c r') ∧ distinct (map lit_var (clits ?c r')) ∧
                 (∀l∈set (clits ?c r'). valid_lit (nv cs) l) ∧ c_mark (cl ?c r') = 0"
        using CL[OF r(1)] r(2) by simp
    qed
    have fm: "∀s∈set (a_slots B). s_freed s ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume s: "s ∈ set (a_slots B)"
      note SC = slot_clause[OF gB(1) s]
      obtain r where r: "r ∈ db_refs cs" "s_ref s = ρ r" using SC(1) gB(5) by force
      have "s_cl s = gc_copy (aclause (ar cs) r)" using SC(2) gB(6) r by simp
      then have "c_mark (s_cl s) = c_mark (cl cs r)" by (simp add: cl_def)
      then show "s_freed s ⟷ c_mark (s_cl s) = 1" using cc r gB(3) s CL(1)[OF r(1)] by force
    qed
    show ?thesis unfolding W5_def gc_reloc_sel gc_reloc_derived
      using gB(1,2,3) d al lc ll cc fm by simp
  qed
  moreover have "W6 ?c"
  proof -
    have nth: "wl ?c ! x = (map (apfst ρ) (fst (wl cs ! x)), snd (wl cs ! x))" if "x < 2 * nv cs" for x
      using that lw by (simp add: reloc_wl_nth)
    note CW = clean_watchers_live[OF wf nd]
    have A: "∀x<2 * nv cs. ∀w∈set (fst (wl ?c ! x)).
        wref w ∈ arefs B ∧ valid_lit (nv cs) (wblk w) ∧
        (alive B (wref w) ⟶
           int x ∈ {lit_neg (clits ?c (wref w) ! 0), lit_neg (clits ?c (wref w) ! 1)} ∧
           wblk w ∈ set (clits ?c (wref w))) ∧
        (¬ alive B (wref w) ⟶ snd (wl ?c ! x))"
    proof (intro allI impI ballI)
      fix x w assume x: "x < 2 * nv cs" and wx: "w ∈ set (fst (wl ?c ! x))"
      then obtain w0 where w0: "w0 ∈ set (fst (wl cs ! x))" "w = apfst ρ w0" using nth by auto
      note C = CW[OF x w0(1)]
      show "wref w ∈ arefs B ∧ valid_lit (nv cs) (wblk w) ∧
        (alive B (wref w) ⟶
           int x ∈ {lit_neg (clits ?c (wref w) ! 0), lit_neg (clits ?c (wref w) ! 1)} ∧
           wblk w ∈ set (clits ?c (wref w))) ∧
        (¬ alive B (wref w) ⟶ snd (wl ?c ! x))"
        using C RF[OF C(1)] CL(2)[OF C(1)] w0(2) by simp
    qed
    have B: "∀r'∈ρ ` db_refs cs. ∀k<2. count_list (map wref (fst (wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
    proof (intro ballI allI impI)
      fix r' k assume r': "r' ∈ ρ ` db_refs cs" and k: "k < (2::nat)"
      then obtain r where r: "r ∈ db_refs cs" "r' = ρ r" by blast
      have len: "2 ≤ length (clits cs r)" and vl: "∀l∈set (clits cs r). valid_lit (nv cs) l"
        using W5_clause[OF w(6) r(1)] by auto
      let ?x = "nat (lit_neg (clits cs r ! k))"
      have x: "?x < 2 * nv cs" using vl len k valid_lit_neg_idx(1)[of "nv cs" "clits cs r ! k"] by auto
      have sub: "set (map wref (fst (wl cs ! ?x))) ⊆ db_refs cs" using CW(1)[OF x] by auto
      have c1: "count_list (map wref (fst (wl cs ! ?x))) r = 1"
        using w(7) r(1) k unfolding W6_def by blast
      have "map wref (map (apfst ρ) (fst (wl cs ! ?x))) = map ρ (map wref (fst (wl cs ! ?x)))" by simp
      then show "count_list (map wref (fst (wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
        using nth[OF x] CL(2)[OF r(1)] r(2) c1 count_list_map_inj[OF gB(4) sub r(1)] by simp
    qed
    have C: "∀x<2 * nv cs. snd (wl ?c ! x) ⟶ int x ∈ set (dirties cs)" using nth nd by simp
    show ?thesis unfolding W6_def gc_reloc_sel(1,9,19) gc_reloc_derived(3) using A B C by blast
  qed
  moreover have wi: "wl_inv Q ?c = wl_inv Q cs" for Q
  proof -
    have "wl_inv Q ?c ⟷ (∀r∈db_refs cs. ∀k<2.
        lit_neg (clits ?c (ρ r) ! k) ∈ set (take Q (trail cs)) ⟶
        (∃K∈set (clits ?c (ρ r)). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits ?c (ρ r) ! k))))"
      unfolding wl_inv_def gc_reloc_sel gc_reloc_derived ball_simps by (rule refl)
    also have "… ⟷ wl_inv Q cs" unfolding wl_inv_def using CL(2) by simp
    finally show ?thesis .
  qed
  then have "W7 ?c" using w(8) by (simp add: W7_def)
  moreover have "W8 ?c" using w(9) W8_cong[of ?c cs] by simp
  moreover have "W9 ?c" using w(10) bcp_W9_cong[of ?c cs] by simp
  moreover have "W10 ?c"
  proof -
    have sm: "(∑r∈set (map ρ xs). length (clits ?c r)) = (∑r∈set xs. length (clits cs r))"
      if "set xs ⊆ db_refs cs" for xs
    proof -
      have inj: "inj_on ρ (set xs)" by (rule inj_on_subset[OF gB(4) that])
      have "(∑r∈ρ ` set xs. length (clits ?c r)) = (∑r∈set xs. length (clits ?c (ρ r)))"
        by (rule sum.reindex[OF inj, unfolded comp_def])
      also have "… = (∑r∈set xs. length (clits cs r))" using CL(2) that by (intro sum.cong) auto
      finally show ?thesis by simp
    qed
    have "set (cls cs) ⊆ db_refs cs" "set (lrn cs) ⊆ db_refs cs" by (auto simp: db_refs_def)
    then show ?thesis using w(11) sm unfolding W10_def gc_reloc_sel by simp
  qed
  moreover have "W11 ?c" using w(12) bcp_W11_cong[of ?c cs] by simp
  ultimately show ?thesis by (simp add: solver_wf_def)
qed

text ‹‹α› reads clause contents only through references, and the contents
  are copied.›
theorem gc_reloc_alpha:
  assumes g: "gc_map_ok cs ρ B"
  shows "α (gc_reloc cs ρ B) = α cs"
proof -
  have "map (clits (gc_reloc cs ρ B)) (map ρ xs) = map (clits cs) xs" if "set xs ⊆ db_refs cs" for xs
    using gc_cl(2)[OF g] that by auto
  moreover have "set (cls cs) ⊆ db_refs cs" "set (lrn cs) ⊆ db_refs cs" by (auto simp: db_refs_def)
  ultimately show ?thesis by (simp add: α_def rootlen_def)
qed

lemma gc_reloc_rsn_undef:
  assumes "W4 cs" "gc_map_ok cs ρ B" "i < length (trail cs)" "lit_var (trail cs ! i) < length (rsn cs)"
  shows "reloc_rsn cs ρ ! lit_var (trail cs ! i) = cref_undef ⟷ rsn cs ! lit_var (trail cs ! i) = cref_undef"
proof (cases "rsn cs ! lit_var (trail cs ! i) = cref_undef")
  case False
  then have "rsn cs ! lit_var (trail cs ! i) ∈ db_refs cs" using assms(1,3) by (simp add: W4_def)
  then show ?thesis using False assms(3,4) gc_ref(2)[OF assms(2)] by (simp add: reloc_rsn_nth)
qed (use assms(4) in ‹simp add: reloc_rsn_nth›)

theorem gc_reloc_ASM:
  assumes wf: "solver_wf cs" and g: "gc_map_ok cs ρ B"
  shows "ASM (gc_reloc cs ρ B) = ASM cs"
proof -
  note w = solver_wfD[OF wf]
  have vl: "lit_var (trail cs ! i) < length (rsn cs)" if "i < length (trail cs)" for i
    using W1_valid[OF w(2)] that w(1) by (simp add: valid_lit_def W0_def)
  show ?thesis unfolding ASM_def gc_reloc_sel gc_reloc_derived
    using gc_reloc_rsn_undef[OF w(5) g] vl by simp
qed

theorem gc_reloc_DC:
  assumes g: "gc_map_ok cs ρ B"
  shows "DC (gc_reloc cs ρ B) = DC cs"
proof -
  have "set (cls cs) ⊆ db_refs cs" by (auto simp: db_refs_def)
  then show ?thesis unfolding DC_def gc_reloc_sel set_map ball_simps using gc_cl(2)[OF g] by auto
qed

subsection ‹The whole collection›

lemma clean_all_form:
  assumes "solver_wf cs"
  obtains W where "clean_all_eff cs = cs⦇wl := W, dirties := []⦈"
  using clean_all_wf(5)[OF assms] by blast

lemma garbage_collect_sel:
  assumes "solver_wf cs"
  shows "trail (garbage_collect_eff cs ρ B) = trail cs" "tlim (garbage_collect_eff cs ρ B) = tlim cs"
    "lvl (garbage_collect_eff cs ρ B) = lvl cs" "nv (garbage_collect_eff cs ρ B) = nv cs"
    "ass (garbage_collect_eff cs ρ B) = ass cs" "dec (garbage_collect_eff cs ρ B) = dec cs"
    "ok (garbage_collect_eff cs ρ B) = ok cs" "qh (garbage_collect_eff cs ρ B) = qh cs"
    "hp (garbage_collect_eff cs ρ B) = hp cs" "hix (garbage_collect_eff cs ρ B) = hix cs"
    "asm (garbage_collect_eff cs ρ B) = asm cs" "cfg (garbage_collect_eff cs ρ B) = cfg cs"
    "dl (garbage_collect_eff cs ρ B) = dl cs" "dirties (garbage_collect_eff cs ρ B) = []"
    "ar (garbage_collect_eff cs ρ B) = B"
    "cls (garbage_collect_eff cs ρ B) = map ρ (cls cs)" "lrn (garbage_collect_eff cs ρ B) = map ρ (lrn cs)"
  by (rule clean_all_form[OF assms]; simp add: garbage_collect_eff_def dl_def)+

theorem garbage_collect_wf:
  assumes wf: "solver_wf cs" and g: "gc_map_ok cs ρ B"
  shows "solver_wf (garbage_collect_eff cs ρ B)" "α (garbage_collect_eff cs ρ B) = α cs"
    "ASM (garbage_collect_eff cs ρ B) = ASM cs" "DC (garbage_collect_eff cs ρ B) = DC cs"
proof -
  note CA = clean_all_wf[OF wf]
  obtain W where W: "clean_all_eff cs = cs⦇wl := W, dirties := []⦈" by (rule clean_all_form[OF wf])
  have g': "gc_map_ok (clean_all_eff cs) ρ B" using g unfolding W by (simp add: gc_map_ok_def db_refs_def)
  have nd: "∀x<2 * nv (clean_all_eff cs). ¬ snd (wl (clean_all_eff cs) ! x)"
  proof (intro allI impI)
    fix x assume "x < 2 * nv (clean_all_eff cs)"
    then have "x < 2 * nv cs" by (simp add: W)
    then show "¬ snd (wl (clean_all_eff cs) ! x)" using spec[OF CA(2), of x] by simp
  qed
  show "solver_wf (garbage_collect_eff cs ρ B)"
    unfolding garbage_collect_eff_def by (rule gc_reloc_wf[OF CA(1) nd g'])
  show "α (garbage_collect_eff cs ρ B) = α cs"
    unfolding garbage_collect_eff_def gc_reloc_alpha[OF g'] by (rule CA(4))
  have "ASM (clean_all_eff cs) = ASM cs" by (simp add: W ASM_def lv_def dl_def)
  then show "ASM (garbage_collect_eff cs ρ B) = ASM cs"
    unfolding garbage_collect_eff_def gc_reloc_ASM[OF CA(1) g'] .
  have "DC (clean_all_eff cs) = DC cs" by (simp add: W DC_def clits_def cl_def)
  then show "DC (garbage_collect_eff cs ρ B) = DC cs"
    unfolding garbage_collect_eff_def gc_reloc_DC[OF g'] .
qed

theorem garbage_collect_AINV:
  "solver_wf cs ⟹ gc_map_ok cs ρ B ⟹ AINV F0 (garbage_collect_eff cs ρ B) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: garbage_collect_wf(2) garbage_collect_sel(7))

section ‹3.5.3 ‹ms_solver_check_garbage››

text ‹After the checks ‹¬ failed› and ‹fraction ≥ 0› (else FAIL), the C
  collects iff ‹wasted > words · fraction› in floating point. The comparison
  is opaque: ‹gt› stands for ‹ms_real_gt (ms_real_from_uint64 w)
  (ms_real_mul (ms_real_from_uint64 W) f)›.›
definition gc_due :: "(nat ⇒ nat ⇒ 64 word ⇒ bool) ⇒ 64 word ⇒ cst ⇒ bool" where
  "gc_due gt frac cs ⟷ gt (a_wasted (ar cs)) (a_words (ar cs)) frac"

text ‹Effect with the (opaque) outcome ‹t› of that comparison.›
definition check_garbage_eff :: "bool ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ cst ⇒ cst" where
  "check_garbage_eff t ρ B cs = (if t then garbage_collect_eff cs ρ B else cs)"

theorem check_garbage_wf:
  assumes "solver_wf cs" "t ⟹ gc_map_ok cs ρ B"
  shows "solver_wf (check_garbage_eff t ρ B cs)" "α (check_garbage_eff t ρ B cs) = α cs"
    "ASM (check_garbage_eff t ρ B cs) = ASM cs" "DC (check_garbage_eff t ρ B cs) = DC cs"
  using garbage_collect_wf[OF assms(1)] assms by (cases t; simp add: check_garbage_eff_def)+

theorem check_garbage_noop: "check_garbage_eff False ρ B cs = cs"
  by (simp add: check_garbage_eff_def)

lemma check_garbage_sel:
  assumes "solver_wf cs"
  shows "trail (check_garbage_eff t ρ B cs) = trail cs" "tlim (check_garbage_eff t ρ B cs) = tlim cs"
    "lvl (check_garbage_eff t ρ B cs) = lvl cs" "nv (check_garbage_eff t ρ B cs) = nv cs"
    "ass (check_garbage_eff t ρ B cs) = ass cs" "dec (check_garbage_eff t ρ B cs) = dec cs"
    "ok (check_garbage_eff t ρ B cs) = ok cs" "qh (check_garbage_eff t ρ B cs) = qh cs"
    "hp (check_garbage_eff t ρ B cs) = hp cs" "hix (check_garbage_eff t ρ B cs) = hix cs"
    "asm (check_garbage_eff t ρ B cs) = asm cs" "cfg (check_garbage_eff t ρ B cs) = cfg cs"
    "dl (check_garbage_eff t ρ B cs) = dl cs"
  using garbage_collect_sel[OF assms] by (simp_all add: check_garbage_eff_def)

theorem check_garbage_AINV:
  "solver_wf cs ⟹ (t ⟹ gc_map_ok cs ρ B) ⟹ AINV F0 (check_garbage_eff t ρ B cs) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: check_garbage_wf(2) check_garbage_sel(7))

section ‹3.5.4 ‹ms_solver_rebuild_order_heap››

text ‹The new heap holds exactly the unassigned decision variables
  (‹ms_heap_build› on the collected vector). The caller obligations
  ‹rebuild_ok› are what the C proof of the loop and of ‹ms_heap_build›
  supply.›
definition rebuild_ok :: "cst ⇒ int list ⇒ int list ⇒ bool" where
  "rebuild_ok cs H IX ⟷
     heap_keys_ok H IX ∧ length IX = length (hix cs) ∧
     set H = {int v | v. v < nv cs ∧ dec cs ! v = 1 ∧ ass cs ! v = 2}"

definition rebuild_eff :: "cst ⇒ int list ⇒ int list ⇒ cst" where
  "rebuild_eff cs H IX = cs⦇hp := H, hix := IX⦈"

theorem rebuild_wf:
  assumes "solver_wf cs" "rebuild_ok cs H IX"
  shows "solver_wf (rebuild_eff cs H IX)" "α (rebuild_eff cs H IX) = α cs"
    "∀v<nv cs. int v ∈ set (hp (rebuild_eff cs H IX)) ⟷ dec cs ! v = 1 ∧ ass cs ! v = 2"
proof -
  show "solver_wf (rebuild_eff cs H IX)" unfolding rebuild_eff_def
    using assms(2) by (intro wf_heap_swap[OF assms(1)]) (auto simp: rebuild_ok_def)
  show "α (rebuild_eff cs H IX) = α cs" by (simp add: rebuild_eff_def α_def rootlen_def clits_def cl_def)
  show "∀v<nv cs. int v ∈ set (hp (rebuild_eff cs H IX)) ⟷ dec cs ! v = 1 ∧ ass cs ! v = 2"
    using assms(2) by (auto simp: rebuild_eff_def rebuild_ok_def)
qed

lemma rebuild_sel [simp]:
  "trail (rebuild_eff cs H IX) = trail cs" "tlim (rebuild_eff cs H IX) = tlim cs"
  "ok (rebuild_eff cs H IX) = ok cs" "qh (rebuild_eff cs H IX) = qh cs" "nv (rebuild_eff cs H IX) = nv cs"
  "ass (rebuild_eff cs H IX) = ass cs" "dec (rebuild_eff cs H IX) = dec cs" "asm (rebuild_eff cs H IX) = asm cs"
  "dl (rebuild_eff cs H IX) = dl cs" "ctr (rebuild_eff cs H IX) = ctr cs"
  by (simp_all add: rebuild_eff_def dl_def)

theorem rebuild_AINV: "AINV F0 (rebuild_eff cs H IX) = AINV F0 cs"
  by (rule AINV_cong) (simp_all add: rebuild_eff_def α_def rootlen_def clits_def cl_def)

theorem rebuild_ASM: "ASM (rebuild_eff cs H IX) = ASM cs"
  by (simp add: rebuild_eff_def ASM_def lv_def dl_def)

section ‹3.5.4 ‹ms_solver_reduce_db› with its final ‹check_garbage››

definition reduce_db_eff :: "cst ⇒ 32 word list ⇒ (32 word ⇒ bool) ⇒ bool ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ cst" where
  "reduce_db_eff cs P thr t ρ B = check_garbage_eff t ρ B (reduce_eff cs P thr)"

theorem reduce_db_wf:
  assumes "solver_wf cs" "mset P = mset (lrn cs)" "t ⟹ gc_map_ok (reduce_eff cs P thr) ρ B"
  shows "solver_wf (reduce_db_eff cs P thr t ρ B)"
  unfolding reduce_db_eff_def using check_garbage_wf(1)[OF reduce_wf[OF assms(1,2)] assms(3)] .

theorem reduce_db_AINV:
  assumes "solver_wf cs" "mset P = mset (lrn cs)" "t ⟹ gc_map_ok (reduce_eff cs P thr) ρ B" "AINV F0 cs"
  shows "AINV F0 (reduce_db_eff cs P thr t ρ B)"
  using check_garbage_AINV[OF reduce_wf[OF assms(1,2)] assms(3)] reduce_AINV[OF assms(1,2,4)]
  by (simp add: reduce_db_eff_def)

section ‹3.5.4 ‹ms_solver_simplify› (the database-simplification path)›

text ‹The path of lines 131-144: ‹dl = 0›, ‹ok›, propagation returned no
  conflict (so ‹qh = |M|›), and the ‹simpDB› shortcut did not fire. Then
  ‹remove_satisfied(learnts)›, ‹remove_satisfied(clauses)› if configured,
  ‹check_garbage›, ‹rebuild_order_heap›, and the two ‹simpDB› updates (the
  overflow checks of 137-140 passed, so the sum is the exact value).›
definition simp_removed :: "cst ⇒ cst" where
  "simp_removed cs =
     (let c1 = remove_satisfied_eff cs True
      in if remove_satisfied (cfg cs) then remove_satisfied_eff c1 False else c1)"

definition simpdb_upd :: "cst ⇒ nat ⇒ cst" where
  "simpdb_upd cs n = cs⦇ctr := (ctr cs)⦇simpDB_assigns := int n,
       simpDB_props := int (unat (clauses_literals (ctr cs)) + unat (learnts_literals (ctr cs)))⦈⦈"

definition simplify_eff :: "cst ⇒ bool ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ int list ⇒ int list ⇒ cst" where
  "simplify_eff cs t ρ B H IX =
     simpdb_upd (rebuild_eff (check_garbage_eff t ρ B (simp_removed cs)) H IX) (length (trail cs))"

lemma simp_removed_sel [simp]:
  "ok (simp_removed cs) = ok cs" "trail (simp_removed cs) = trail cs" "tlim (simp_removed cs) = tlim cs"
  "qh (simp_removed cs) = qh cs" "dl (simp_removed cs) = dl cs" "nv (simp_removed cs) = nv cs"
  "ass (simp_removed cs) = ass cs" "dec (simp_removed cs) = dec cs" "asm (simp_removed cs) = asm cs"
  "hix (simp_removed cs) = hix cs"
  by (simp_all add: simp_removed_def Let_def)

theorem simp_removed_wf:
  assumes "solver_wf cs" "dl cs = 0"
  shows "solver_wf (simp_removed cs)"
proof -
  have 1: "solver_wf (remove_satisfied_eff cs True)" by (rule remove_satisfied_wf[OF assms])
  have "solver_wf (remove_satisfied_eff (remove_satisfied_eff cs True) False)"
    by (rule remove_satisfied_wf[OF 1]) (simp add: assms(2))
  with 1 show ?thesis by (simp add: simp_removed_def Let_def)
qed

theorem simp_removed_AINV:
  assumes "AINV F0 cs" "dl cs = 0"
  shows "AINV F0 (simp_removed cs)"
proof -
  have 1: "AINV F0 (remove_satisfied_eff cs True)" by (rule remove_satisfied_AINV[OF assms])
  have "AINV F0 (remove_satisfied_eff (remove_satisfied_eff cs True) False)"
    by (rule remove_satisfied_AINV[OF 1]) (simp add: assms(2))
  with 1 show ?thesis by (simp add: simp_removed_def Let_def)
qed

lemma simpdb_upd_sel [simp]:
  "trail (simpdb_upd cs n) = trail cs" "tlim (simpdb_upd cs n) = tlim cs" "ok (simpdb_upd cs n) = ok cs"
  "qh (simpdb_upd cs n) = qh cs" "dl (simpdb_upd cs n) = dl cs" "asm (simpdb_upd cs n) = asm cs"
  "simpDB_assigns (ctr (simpdb_upd cs n)) = int n"
  by (simp_all add: simpdb_upd_def dl_def)

lemma simpdb_upd_wf: "solver_wf cs ⟹ solver_wf (simpdb_upd cs n)"
  by (rule wf_frame) (simp_all add: simpdb_upd_def W8_def solver_wf_def)

lemma simpdb_upd_alpha: "α (simpdb_upd cs n) = α cs"
  by (simp add: simpdb_upd_def α_def rootlen_def clits_def cl_def)

theorem simplify_wf:
  assumes wf: "solver_wf cs" and d0: "dl cs = 0"
    and gc: "t ⟹ gc_map_ok (simp_removed cs) ρ B" and hp: "rebuild_ok cs H IX"
  shows "solver_wf (simplify_eff cs t ρ B H IX)"
proof -
  have 1: "solver_wf (simp_removed cs)" by (rule simp_removed_wf[OF wf d0])
  note 2 = check_garbage_wf[OF 1 gc] and S = check_garbage_sel[OF 1, of t ρ B]
  have "rebuild_ok (check_garbage_eff t ρ B (simp_removed cs)) H IX"
    using hp S by (simp add: rebuild_ok_def)
  note 3 = rebuild_wf[OF 2(1) this]
  show ?thesis unfolding simplify_eff_def by (rule simpdb_upd_wf[OF 3(1)])
qed

theorem simplify_AINV:
  assumes wf: "solver_wf cs" and d0: "dl cs = 0" and inv: "AINV F0 cs"
    and gc: "t ⟹ gc_map_ok (simp_removed cs) ρ B"
  shows "AINV F0 (simplify_eff cs t ρ B H IX)"
proof -
  have 1: "solver_wf (simp_removed cs)" by (rule simp_removed_wf[OF wf d0])
  have "AINV F0 (simp_removed cs)" by (rule simp_removed_AINV[OF inv d0])
  then have "AINV F0 (check_garbage_eff t ρ B (simp_removed cs))" using check_garbage_AINV[OF 1 gc] by simp
  then show ?thesis unfolding simplify_eff_def
    using rebuild_AINV AINV_cong[OF simpdb_upd_alpha] by simp
qed

lemma simplify_sel:
  assumes "solver_wf cs" "dl cs = 0"
  shows "ok (simplify_eff cs t ρ B H IX) = ok cs" "trail (simplify_eff cs t ρ B H IX) = trail cs"
    "qh (simplify_eff cs t ρ B H IX) = qh cs" "dl (simplify_eff cs t ρ B H IX) = 0"
    "tlim (simplify_eff cs t ρ B H IX) = tlim cs"
    "simpDB_assigns (ctr (simplify_eff cs t ρ B H IX)) = int (length (trail cs))"
  using check_garbage_sel[OF simp_removed_wf[OF assms], of t ρ B] assms(2)
  by (simp_all add: simplify_eff_def)

end
