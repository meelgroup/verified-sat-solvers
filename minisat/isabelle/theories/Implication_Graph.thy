(* Bridge lemmas between the concrete invariant solver_wf (Solver_State.thy)
   and the abstract invariant solver_inv (Solver_Invariants.thy):
   INVARIANTS.md section 2.4 (L-VAL, L-LOCK, L-ROOT, L-G, L-RES, L-MIN,
   L-FINAL, L-SAT, L-SAT-ALL, L-MODEL) and the top-level SAT/UNSAT
   corollaries in abstract-to-concrete form. Pure HOL, no heap. *)
theory Implication_Graph
  imports Solver_State
begin

section ‹Trail basics›

lemma W1_trail_consistent: "W1 cs ⟹ trail_consistent (trail cs)"
  by (simp add: W1_def)

lemma W1_lit_ok: "W1 cs ⟹ l ∈ set (trail cs) ⟹ lit_ok l"
  by (auto simp: W1_def trail_consistent_def)

lemma W1_valid: "W1 cs ⟹ l ∈ set (trail cs) ⟹ valid_lit (nv cs) l"
  by (auto simp: W1_def)

lemma W1_ass: "W1 cs ⟹ l ∈ set (trail cs) ⟹ ass cs ! lit_var l = (if lit_sign l then 1 else 0)"
  unfolding W1_def by blast

lemma W1_distinct: "W1 cs ⟹ distinct (map lit_var (trail cs))"
  by (simp add: W1_def trail_consistent_def)

lemma distinct_map_nth_inj:
  "distinct (map f xs) ⟹ i < length xs ⟹ j < length xs ⟹ f (xs ! i) = f (xs ! j) ⟹ i = j"
  by (metis length_map nth_eq_iff_index_eq nth_map)

text ‹Two trail literals with the same variable are equal.›
lemma W1_same_var:
  assumes "W1 cs" "l ∈ set (trail cs)" "l' ∈ set (trail cs)" "lit_var l = lit_var l'"
  shows "l = l'"
proof -
  from assms(2) obtain i where i: "i < length (trail cs)" "trail cs ! i = l"
    by (auto simp: in_set_conv_nth)
  from assms(3) obtain j where j: "j < length (trail cs)" "trail cs ! j = l'"
    by (auto simp: in_set_conv_nth)
  have "i = j"
    using distinct_map_nth_inj[OF W1_distinct[OF assms(1)] i(1) j(1)] i j assms(4) by simp
  with i j show ?thesis by simp
qed

text ‹A valid literal and a trail literal with the same variable: equal or
  complementary.›
lemma lit_same_var_cases:
  assumes "lit_ok l" "lit_ok m" "lit_var m = lit_var l"
  shows "m = l ∨ m = lit_neg l"
  using assms by (cases "lit_sign m = lit_sign l") (auto simp: lit_eq_iff)

lemma W1_not_both:
  assumes "W1 cs" "l ∈ set (trail cs)" "lit_neg l ∈ set (trail cs)"
  shows False
  using W1_same_var[OF assms] lit_neg_ne by (metis lit_var_neg)

lemma tpos_unique:
  assumes "W1 cs" "i < length (trail cs)"
  shows "tpos cs (lit_var (trail cs ! i)) = i"
  unfolding tpos_def
proof (rule the_equality)
  fix j assume j: "j < length (trail cs) ∧ lit_var (trail cs ! j) = lit_var (trail cs ! i)"
  then show "j = i" using distinct_map_nth_inj[OF W1_distinct[OF assms(1)], of j i] assms(2) by simp
qed (use assms in simp)

lemma tpos_props:
  assumes "W1 cs" "v ∈ lit_var ` set (trail cs)"
  shows "tpos cs v < length (trail cs)" "lit_var (trail cs ! tpos cs v) = v"
proof -
  from assms(2) obtain i where "i < length (trail cs)" "lit_var (trail cs ! i) = v"
    by (auto simp: in_set_conv_nth)
  with tpos_unique[OF assms(1)] show "tpos cs v < length (trail cs)" "lit_var (trail cs ! tpos cs v) = v"
    by auto
qed

text ‹The trail literal of the variable of a trail literal is that literal.›
lemma tpos_lit:
  assumes "W1 cs" "l ∈ set (trail cs)"
  shows "trail cs ! tpos cs (lit_var l) = l" "tpos cs (lit_var l) < length (trail cs)"
proof -
  from assms(2) obtain i where i: "i < length (trail cs)" "trail cs ! i = l"
    by (auto simp: in_set_conv_nth)
  with tpos_unique[OF assms(1) i(1)] show "trail cs ! tpos cs (lit_var l) = l"
    "tpos cs (lit_var l) < length (trail cs)" by auto
qed

lemma tpos_take:
  assumes "W1 cs" "l ∈ set (take i (trail cs))"
  shows "tpos cs (lit_var l) < i"
proof -
  from assms(2) obtain j where j: "j < length (take i (trail cs))" "take i (trail cs) ! j = l"
    by (auto simp: in_set_conv_nth)
  then have "j < i" "j < length (trail cs)" "trail cs ! j = l" by auto
  with tpos_unique[OF assms(1)] show ?thesis by auto
qed

section ‹L-VAL: ‹ms_solver_value› reads the trail›

lemma W1_true_iff:
  assumes "W0 cs" "W1 cs" "valid_lit (nv cs) l"
  shows "true_lit cs l ⟷ ass cs ! lit_var l = (if lit_sign l then 1 else 0)"
proof
  assume "true_lit cs l" then show "ass cs ! lit_var l = (if lit_sign l then 1 else 0)"
    using assms(2) by (auto simp: true_lit_def W1_def)
next
  assume a: "ass cs ! lit_var l = (if lit_sign l then 1 else 0)"
  have v: "lit_var l < nv cs" "lit_ok l" using assms(3) by (auto simp: valid_lit_def lit_ok_def)
  with a assms(2) have "lit_var l ∈ lit_var ` set (trail cs)"
    by (auto simp: W1_def split: if_splits)
  then obtain m where m: "m ∈ set (trail cs)" "lit_var m = lit_var l" by auto
  have "ass cs ! lit_var m = (if lit_sign m then 1 else 0)" using W1_ass[OF assms(2) m(1)] .
  with a m have "lit_sign m = lit_sign l" by (auto split: if_splits)
  with m v W1_lit_ok[OF assms(2) m(1)] have "m = l" by (simp add: lit_eq_iff)
  with m show "true_lit cs l" by (simp add: true_lit_def)
qed

lemma W1_false_iff:
  assumes "W0 cs" "W1 cs" "valid_lit (nv cs) l"
  shows "false_lit cs l ⟷ ass cs ! lit_var l = (if lit_sign l then 0 else 1)"
proof -
  have "valid_lit (nv cs) (lit_neg l)" using assms(3) by (simp add: valid_lit_def lit_ok_def[symmetric])
  from W1_true_iff[OF assms(1,2) this] show ?thesis
    by (simp add: true_lit_def false_lit_def)
qed

lemma W1_assigned_iff:
  assumes "W0 cs" "W1 cs" "lit_var l < nv cs"
  shows "assigned cs (lit_var l) ⟷ lit_var l ∈ lit_var ` set (trail cs)"
proof
  assume "assigned cs (lit_var l)" then show "lit_var l ∈ lit_var ` set (trail cs)"
    using assms by (auto simp: assigned_def W1_def)
next
  assume "lit_var l ∈ lit_var ` set (trail cs)"
  then obtain m where m: "m ∈ set (trail cs)" "lit_var m = lit_var l" by auto
  then have "ass cs ! lit_var m = (if lit_sign m then 1 else 0)" using W1_ass[OF assms(2)] by blast
  with m show "assigned cs (lit_var l)" by (auto simp: assigned_def split: if_splits)
qed

lemma valid_lit_ok: "valid_lit n l ⟹ lit_ok l"
  by (simp add: valid_lit_def lit_ok_def)

lemma assigned_lit_cases:
  assumes "W0 cs" "W1 cs" "valid_lit (nv cs) l"
  shows "assigned cs (lit_var l) ⟷ true_lit cs l ∨ false_lit cs l"
proof -
  have v: "lit_var l < nv cs" using assms(3) by (simp add: valid_lit_def)
  show ?thesis
  proof
    assume "assigned cs (lit_var l)"
    then obtain m where m: "m ∈ set (trail cs)" "lit_var m = lit_var l"
      using W1_assigned_iff[OF assms(1,2) v] by auto
    with lit_same_var_cases[OF valid_lit_ok[OF assms(3)] W1_lit_ok[OF assms(2) m(1)]]
    show "true_lit cs l ∨ false_lit cs l" by (auto simp: true_lit_def false_lit_def)
  next
    assume "true_lit cs l ∨ false_lit cs l"
    then have "lit_var l ∈ lit_var ` set (trail cs)"
      by (auto simp: true_lit_def false_lit_def intro: rev_image_eqI[where x = "lit_neg l"])
    with W1_assigned_iff[OF assms(1,2) v] show "assigned cs (lit_var l)" by simp
  qed
qed

theorem L_VAL:
  assumes "W0 cs" "W1 cs" "valid_lit (nv cs) l"
  shows "lbool_eq (lit_value (ass cs) l) 0 ⟷ true_lit cs l"
    and "lbool_eq (lit_value (ass cs) l) 1 ⟷ false_lit cs l"
    and "lbool_eq (lit_value (ass cs) l) 2 ⟷ ¬ assigned cs (lit_var l)"
proof -
  have v: "lit_var l < nv cs" using assms(3) by (simp add: valid_lit_def)
  have r: "ass cs ! lit_var l ∈ {0, 1, 2}" using assms(1) v by (simp add: W0_def)
  note T = W1_true_iff[OF assms] and Fa = W1_false_iff[OF assms]
  have A: "assigned cs (lit_var l) ⟷ ass cs ! lit_var l ≠ 2" by (simp add: assigned_def)
  show "lbool_eq (lit_value (ass cs) l) 0 ⟷ true_lit cs l"
    using r by (cases "lit_sign l") (auto simp: T lit_value_def lbool_eq_def)
  show "lbool_eq (lit_value (ass cs) l) 1 ⟷ false_lit cs l"
    using r by (cases "lit_sign l") (auto simp: Fa lit_value_def lbool_eq_def)
  show "lbool_eq (lit_value (ass cs) l) 2 ⟷ ¬ assigned cs (lit_var l)"
    using r by (cases "lit_sign l") (auto simp: A lit_value_def lbool_eq_def)
qed

section ‹Arena references›

lemma sum_list_take_drop_nat:
  "sum_list (map (f :: _ ⇒ nat) (take n xs)) + sum_list (map f (drop n xs)) = sum_list (map f xs)"
  by (metis append_take_drop_id map_append sum_list_append)

lemma sum_list_take_nth_le:
  assumes "j < length xs"
  shows "sum_list (map (f :: _ ⇒ nat) (take j xs)) + f (xs ! j) ≤ sum_list (map f xs)"
proof -
  have "take (Suc j) xs = take j xs @ [xs ! j]" using assms by (simp add: take_Suc_conv_app_nth)
  then have "sum_list (map f (take j xs)) + f (xs ! j) = sum_list (map f (take (Suc j) xs))" by simp
  also have "… ≤ sum_list (map f xs)" using sum_list_take_drop_nat[of f "Suc j" xs] by linarith
  finally show ?thesis .
qed

lemma sum_list_take_mono:
  assumes "j ≤ k"
  shows "sum_list (map (f :: _ ⇒ nat) (take j xs)) ≤ sum_list (map f (take k xs))"
proof -
  have "take k xs = take j xs @ take (k - j) (drop j xs)"
    using assms by (metis le_add_diff_inverse take_add)
  then show ?thesis by (metis le_add1 map_append sum_list_append)
qed

lemma slot_count_le_sum:
  assumes "∀slot∈set slots. 0 < s_aw slot"
  shows "length slots ≤ sum_list (map s_aw slots)"
  using assms by (induction slots) auto

lemma arena_count_le_words:
  "arena_wf A ⟹ length (a_slots A) ≤ a_words A"
  by (auto simp: arena_wf_def csize_def in_set_conv_nth intro!: slot_count_le_sum)

lemma indexed_arefs_iff:
  assumes idx: "⋀j. j < length (a_slots A) ⟹ unat (s_ref (a_slots A ! j)) = j"
  shows "r ∈ arefs A ⟷ unat r < length (a_slots A)"
proof
  assume "r ∈ arefs A"
  then obtain j where "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
    by (auto simp: arefs_def in_set_conv_nth)
  then show "unat r < length (a_slots A)" using idx by metis
next
  assume r: "unat r < length (a_slots A)"
  have eq: "s_ref (a_slots A ! unat r) = r" using idx[OF r] by (simp only: word_unat_eq_iff)
  show "r ∈ arefs A" unfolding arefs_def by (rule image_eqI[where x="a_slots A ! unat r"]) (use eq r in ‹auto intro: nth_mem›)
qed

lemma arena_arefs_iff:
  "arena_wf A ⟹ r ∈ arefs A ⟷ unat r < length (a_slots A)"
  by (rule indexed_arefs_iff) (simp add: arena_wf_def)

lemma arena_ref_lt_undef:
  assumes "arena_wf A" "r ∈ arefs A"
  shows "unat r < 2^32 - 1"
proof -
  have "unat r < length (a_slots A)" using assms by (simp add: arena_arefs_iff)
  moreover have "length (a_slots A) ≤ a_words A" by (rule arena_count_le_words[OF assms(1)])
  moreover have "a_words A ≤ 2^32 - 1" using assms(1) by (simp add: arena_wf_def)
  ultimately show ?thesis by linarith
qed

lemma arena_ref_ne_undef: "arena_wf A ⟹ r ∈ arefs A ⟹ r ≠ cref_undef"
  using arena_ref_lt_undef by (fastforce simp: cref_undef_def)

text ‹References are strictly increasing, so ‹aidx› is well defined.›
lemma arena_ref_mono:
  assumes "arena_wf A" "j < k" "k < length (a_slots A)"
  shows "unat (s_ref (a_slots A ! j)) < unat (s_ref (a_slots A ! k))"
  using assms by (auto simp: arena_wf_def)

lemma arena_refs_distinct:
  assumes "arena_wf A"
  shows "distinct (map s_ref (a_slots A))"
  unfolding distinct_conv_nth
proof (intro allI impI)
  fix i j assume ij: "i < length (map s_ref (a_slots A))" "j < length (map s_ref (a_slots A))" "i ≠ j"
  then consider "i < j" | "j < i" by linarith
  then show "map s_ref (a_slots A) ! i ≠ map s_ref (a_slots A) ! j"
    by cases (use arena_ref_mono[OF assms] ij in fastforce)+
qed

lemma aidx_props:
  assumes "arena_wf A" "r ∈ arefs A"
  shows "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
proof -
  have ex: "∃!j. j < length (a_slots A) ∧ s_ref (a_slots A ! j) = r"
  proof -
    from assms(2) obtain j where j: "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
      by (auto simp: arefs_def in_set_conv_nth)
    moreover have "j' = j" if "j' < length (a_slots A)" "s_ref (a_slots A ! j') = r" for j'
      using distinct_map_nth_inj[OF arena_refs_distinct[OF assms(1)] that(1) j(1)] that j by simp
    ultimately show ?thesis by blast
  qed
  from theI'[OF ex] show "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
    by (simp_all add: aidx_def)
qed

lemma W5_alive: "W5 cs ⟹ r ∈ db_refs cs ⟹ alive (ar cs) r"
  by (auto simp: W5_def)

lemma W5_db_ref_ne_undef: "W5 cs ⟹ r ∈ db_refs cs ⟹ r ≠ cref_undef"
  using W5_alive[of cs r] arena_ref_ne_undef[of "ar cs" r] by (auto simp: W5_def alive_def)

lemma W5_clause:
  assumes "W5 cs" "r ∈ db_refs cs"
  shows "2 ≤ length (clits cs r)" "distinct (map lit_var (clits cs r))"
        "∀l∈set (clits cs r). valid_lit (nv cs) l"
  using assms by (auto simp: W5_def)

section ‹Reasons (W4)›

lemma W4_reason:
  assumes "W1 cs" "W4 cs" "W5 cs" "p ∈ set (trail cs)" "rsn cs ! lit_var p ≠ cref_undef"
  shows "rsn cs ! lit_var p ∈ db_refs cs" "clits cs (rsn cs ! lit_var p) ! 0 = p"
    "clits cs (rsn cs ! lit_var p) = p # tl (clits cs (rsn cs ! lit_var p))"
    "p ∈ set (clits cs (rsn cs ! lit_var p))"
    "∀l'∈set (tl (clits cs (rsn cs ! lit_var p))).
       lit_neg l' ∈ set (take (tpos cs (lit_var p)) (trail cs))"
proof -
  let ?i = "tpos cs (lit_var p)" and ?r = "rsn cs ! lit_var p"
  have i: "?i < length (trail cs)" "trail cs ! ?i = p" using tpos_lit[OF assms(1,4)] by auto
  have W: "?r ∈ db_refs cs ∧ clits cs ?r ! 0 = p ∧
           (∀l'∈set (tl (clits cs ?r)). lit_neg l' ∈ set (take ?i (trail cs)))"
    using assms(2,5) i unfolding W4_def by metis
  then show "?r ∈ db_refs cs" "clits cs ?r ! 0 = p"
    "∀l'∈set (tl (clits cs ?r)). lit_neg l' ∈ set (take ?i (trail cs))" by auto
  have "clits cs ?r ≠ []" using W5_clause(1)[OF assms(3)] W by fastforce
  with W show "clits cs ?r = p # tl (clits cs ?r)" by (cases "clits cs ?r") auto
  then show "p ∈ set (clits cs ?r)" by (metis list.set_intros(1))
qed

section ‹L-LOCK›

theorem L_LOCK:
  assumes "W0 cs" "W1 cs" "W4 cs" "W5 cs" "r ∈ db_refs cs"
  shows "locked cs r ⟷ (∃v<nv cs. assigned cs v ∧ rsn cs ! v = r)"
proof
  assume "locked cs r"
  then have t: "clits cs r ! 0 ∈ set (trail cs)" "rsn cs ! lit_var (clits cs r ! 0) = r"
    by (auto simp: locked_def true_lit_def)
  have "lit_var (clits cs r ! 0) < nv cs" using W1_valid[OF assms(2) t(1)] by (simp add: valid_lit_def)
  moreover have "assigned cs (lit_var (clits cs r ! 0))"
    using W1_ass[OF assms(2) t(1)] by (simp add: assigned_def)
  ultimately show "∃v<nv cs. assigned cs v ∧ rsn cs ! v = r" using t(2) by blast
next
  assume "∃v<nv cs. assigned cs v ∧ rsn cs ! v = r"
  then obtain v where v: "v < nv cs" "assigned cs v" "rsn cs ! v = r" by blast
  then have "v ∈ lit_var ` set (trail cs)" using assms(2) by (auto simp: W1_def assigned_def)
  then obtain p where p: "p ∈ set (trail cs)" "lit_var p = v" by auto
  have "r ≠ cref_undef" using W5_db_ref_ne_undef[OF assms(4,5)] .
  with p v have "clits cs r ! 0 = p" using W4_reason(2)[OF assms(2,3,4) p(1)] by simp
  with p v show "locked cs r" by (simp add: locked_def true_lit_def)
qed

section ‹Levels and the root part of the trail›

lemma rootlen_le: "W2 cs ⟹ rootlen cs ≤ length (trail cs)"
  by (auto simp: rootlen_def W2_def dl_def)

lemma lv_trail: "W2 cs ⟹ i < length (trail cs) ⟹ lv cs (lit_var (trail cs ! i)) = level_at cs i"
  by (simp add: W2_def lv_def)

lemma level_at_le_dl: "level_at cs i ≤ dl cs"
proof -
  have "{k. k < dl cs ∧ nat (tlim cs ! k) ≤ i} ⊆ {..<dl cs}" by auto
  from card_mono[OF finite_lessThan this] show ?thesis unfolding level_at_def by simp
qed

lemma level_at_0_root:
  assumes "W2 cs" "i < length (trail cs)" "level_at cs i = 0"
  shows "i < rootlen cs"
proof (cases "tlim cs = []")
  case True then show ?thesis using assms(2) by (simp add: rootlen_def)
next
  case False
  have "finite {k. k < dl cs ∧ nat (tlim cs ! k) ≤ i}" by simp
  with assms(3) have "{k. k < dl cs ∧ nat (tlim cs ! k) ≤ i} = {}" by (simp add: level_at_def)
  moreover have "0 < dl cs" using False by (simp add: dl_def)
  ultimately have "¬ nat (tlim cs ! 0) ≤ i" by blast
  with False show ?thesis by (simp add: rootlen_def)
qed

lemma level_at_pos:
  assumes "rootlen cs ≤ i" "i < length (trail cs)"
  shows "0 < level_at cs i"
proof -
  have ne: "tlim cs ≠ []" using assms by (auto simp: rootlen_def)
  then have "0 ∈ {k. k < dl cs ∧ nat (tlim cs ! k) ≤ i}" using assms(1) by (simp add: dl_def rootlen_def)
  moreover have "finite {k. k < dl cs ∧ nat (tlim cs ! k) ≤ i}" by simp
  ultimately show ?thesis unfolding level_at_def using card_gt_0_iff by blast
qed

lemma lv0_root_lit:
  assumes "W1 cs" "W2 cs" "l ∈ set (trail cs)" "lv cs (lit_var l) = 0"
  shows "l ∈ set (take (rootlen cs) (trail cs))"
proof -
  let ?i = "tpos cs (lit_var l)"
  have i: "?i < length (trail cs)" "trail cs ! ?i = l" using tpos_lit[OF assms(1,3)] by auto
  then have "level_at cs ?i = 0" using lv_trail[OF assms(2) i(1)] assms(4) by simp
  then have "?i < rootlen cs" using level_at_0_root[OF assms(2) i(1)] by simp
  with i show ?thesis by (metis in_set_conv_nth length_take min_less_iff_conj nth_take)
qed

section ‹L-ROOT and L-G: the derivation base›

lemma G_db: "r ∈ db_refs cs ⟹ clits cs r ∈ set (G cs)"
  by (auto simp: G_def base_def db_def α_def db_refs_def)

lemma G_root: "l ∈ set (take (rootlen cs) (trail cs)) ⟹ [l] ∈ set (G cs)"
  by (auto simp: G_def base_def units_def α_def)

lemma G_models_db: "models σ (G cs) ⟹ r ∈ db_refs cs ⟹ clause_true σ (clits cs r)"
  using G_db by (auto simp: models_def)

lemma G_models_root: "models σ (G cs) ⟹ l ∈ set (take (rootlen cs) (trail cs)) ⟹ lit_true σ l"
  using G_root[of l cs] by (auto simp: models_def)

theorem L_ROOT:
  assumes "W2 cs" "solver_inv F0 (α cs)" "i < rootlen cs"
  shows "F0 ⊨c [trail cs ! i]"
proof -
  have "i < length (trail cs)" using rootlen_le[OF assms(1)] assms(3) by simp
  then have "trail cs ! i ∈ set (root (α cs))"
    using assms(3) by (auto simp: α_def in_set_conv_nth intro!: exI[of _ i])
  with inv_root_implied[OF assms(2)] show ?thesis by (simp add: root_implied_def)
qed

theorem L_G_member: "solver_inv F0 (α cs) ⟹ D ∈ set (G cs) ⟹ F0 ⊨c D"
  unfolding G_def by (rule inv_base_entailed)

theorem L_G: "solver_inv F0 (α cs) ⟹ G cs ⊨c C ⟹ F0 ⊨c C"
  unfolding G_def by (rule inv_entails_from_base) auto

section ‹L-RES: one step of conflict analysis›

theorem L_RES:
  assumes "W1 cs" "W4 cs" "W5 cs" "p ∈ set (trail cs)" "rsn cs ! lit_var p ≠ cref_undef"
    and "G cs ⊨c R" "lit_neg p ∈ set R"
  shows "G cs ⊨c resolve (lit_neg p) R (clits cs (rsn cs ! lit_var p))"
proof (rule resolve_sound[OF assms(6) _ assms(7)])
  show "G cs ⊨c clits cs (rsn cs ! lit_var p)"
    using W4_reason(1)[OF assms(1-5)] by (intro entails_member G_db)
  show "lit_neg (lit_neg p) ∈ set (clits cs (rsn cs ! lit_var p))"
    using W4_reason(4)[OF assms(1-5)] by simp
qed

text ‹Dropping a root-false literal (resolution with a root unit).›
theorem L_RES_root:
  assumes "lit_neg q ∈ set (take (rootlen cs) (trail cs))" "G cs ⊨c R"
  shows "G cs ⊨c filter (λx. x ≠ q) R"
  unfolding entails_def
proof (intro allI impI)
  fix σ assume m: "models σ (G cs)"
  then have "¬ lit_true σ q" using G_models_root[OF m assms(1)] by simp
  moreover obtain x where "x ∈ set R" "lit_true σ x"
    using assms(2) m by (auto simp: entails_def clause_true_def)
  ultimately show "clause_true σ (filter (λx. x ≠ q) R)"
    by (auto simp: clause_true_def)
qed

text ‹The form used by the C code, which tests ‹levels > 0›.›
corollary L_RES_level0:
  assumes "W1 cs" "W2 cs" "false_lit cs q" "lv cs (lit_var q) = 0" "G cs ⊨c R"
  shows "G cs ⊨c filter (λx. x ≠ q) R"
proof (rule L_RES_root[OF _ assms(5)])
  have "lit_neg q ∈ set (trail cs)" "lv cs (lit_var (lit_neg q)) = 0"
    using assms(3,4) by (simp_all add: false_lit_def)
  then show "lit_neg q ∈ set (take (rootlen cs) (trail cs))" by (rule lv0_root_lit[OF assms(1,2)])
qed

section ‹L-MIN: clause minimisation›

theorem L_MIN:
  assumes wf: "W1 cs" "W2 cs" "W4 cs" "W5 cs"
    and Lc_false: "∀l∈set Lc. false_lit cs l"
    and K: "set K ⊆ set Lc"
    and S_ass: "S ⊆ lit_var ` set (trail cs)"
    and cl1: "∀l∈set Lc - set K. closed cs S (lit_var l)"
    and cl2: "∀v∈S - lit_var ` set K. closed cs S v"
    and ent: "G cs ⊨c Lc"
  shows "G cs ⊨c K"
  unfolding entails_def
proof (intro allI impI)
  fix σ assume mG: "models σ (G cs)"
  show "clause_true σ K"
  proof (rule ccontr)
    assume nK: "¬ clause_true σ K"
    then have Kf: "∀k∈set K. ¬ lit_true σ k" by (auto simp: clause_true_def)
    define Cl where "Cl = (S - lit_var ` set K) ∪ lit_var ` (set Lc - set K)"
    have Cl_ass: "v ∈ lit_var ` set (trail cs)" if "v ∈ Cl" for v
    proof -
      { fix l assume "l ∈ set Lc" "v = lit_var l"
        then have "lit_neg l ∈ set (trail cs)" "v = lit_var (lit_neg l)"
          using Lc_false by (auto simp: false_lit_def)
        then have ?thesis by blast }
      then show ?thesis using that S_ass by (auto simp: Cl_def)
    qed
    have Cl_closed: "closed cs S v" if "v ∈ Cl" for v
      using that cl1 cl2 by (auto simp: Cl_def)
    have inK: "¬ lit_true σ l'" if "lit_neg l' ∈ set (trail cs)" "lit_var l' ∈ lit_var ` set K" for l'
    proof -
      from that(2) obtain k where k: "k ∈ set K" "lit_var k = lit_var l'" by auto
      then have "lit_neg k ∈ set (trail cs)" using K Lc_false by (auto simp: false_lit_def)
      with that(1) k have "lit_neg k = lit_neg l'" using W1_same_var[OF wf(1)] by (metis lit_var_neg)
      then have "k = l'" by (metis lit_neg_neg)
      with k Kf show ?thesis by blast
    qed
    have main: "∀v. tpos cs v = n ⟶ v ∈ Cl ⟶ lit_true σ (trail cs ! tpos cs v)" for n
    proof (induction n rule: less_induct)
      case (less n)
      show ?case
      proof (intro allI impI)
        fix v assume vn: "tpos cs v = n" and vC: "v ∈ Cl"
        let ?p = "trail cs ! tpos cs v"
        have vp: "tpos cs v < length (trail cs)" "lit_var ?p = v"
          using tpos_props[OF wf(1) Cl_ass[OF vC]] by auto
        then have pM: "?p ∈ set (trail cs)" by simp
        have cv: "closed cs S v" using Cl_closed[OF vC] .
        then have rne: "rsn cs ! lit_var ?p ≠ cref_undef" using vp by (simp add: closed_def)
        note R = W4_reason[OF wf(1,3,4) pM rne]
        have tl_false: "¬ lit_true σ l'" if l': "l' ∈ set (tl (clits cs (rsn cs ! v)))" for l'
        proof -
          have nl: "lit_neg l' ∈ set (take (tpos cs v) (trail cs))" using R(5) l' vp by simp
          then have nlM: "lit_neg l' ∈ set (trail cs)" by (meson in_set_takeD)
          have pos_lt: "tpos cs (lit_var l') < n"
            using tpos_take[OF wf(1) nl] vn by simp
          from cv l' have "lv cs (lit_var l') = 0 ∨ lit_var l' ∈ S" by (simp add: closed_def)
          then show ?thesis
          proof
            assume "lv cs (lit_var l') = 0"
            then have "lit_neg l' ∈ set (take (rootlen cs) (trail cs))"
              using lv0_root_lit[OF wf(1,2) nlM] by simp
            then show ?thesis using G_models_root[OF mG] by fastforce
          next
            assume S: "lit_var l' ∈ S"
            show ?thesis
            proof (cases "lit_var l' ∈ lit_var ` set K")
              case True then show ?thesis using inK[OF nlM] by blast
            next
              case False
              with S have "lit_var l' ∈ Cl" by (simp add: Cl_def)
              with less pos_lt have "lit_true σ (trail cs ! tpos cs (lit_var l'))" by blast
              moreover have "trail cs ! tpos cs (lit_var l') = lit_neg l'"
                using tpos_lit(1)[OF wf(1) nlM] by simp
              ultimately show ?thesis by simp
            qed
          qed
        qed
        have "clause_true σ (clits cs (rsn cs ! v))"
          using G_models_db[OF mG] R(1) vp by simp
        moreover have "clits cs (rsn cs ! v) = ?p # tl (clits cs (rsn cs ! v))"
          using R(3) vp by simp
        ultimately show "lit_true σ ?p"
          using tl_false by (metis clause_true_Cons clause_true_def)
      qed
    qed
    have "¬ lit_true σ l" if l: "l ∈ set Lc" for l
    proof (cases "l ∈ set K")
      case True with Kf show ?thesis by blast
    next
      case False
      then have "lit_var l ∈ Cl" using l by (auto simp: Cl_def)
      with main have "lit_true σ (trail cs ! tpos cs (lit_var l))" by blast
      moreover have "lit_neg l ∈ set (trail cs)" using l Lc_false by (simp add: false_lit_def)
      then have "trail cs ! tpos cs (lit_var l) = lit_neg l" using tpos_lit(1)[OF wf(1)] by fastforce
      ultimately show ?thesis by simp
    qed
    moreover have "clause_true σ Lc" using ent mG by (simp add: entails_def)
    ultimately show False by (auto simp: clause_true_def)
  qed
qed

section ‹L-FINAL: the frontier invariant of ‹ms_solver_analyze_final››

text ‹Loop state of ‹minisat_analyze.c:211-232›: the conflict vector ‹Cf›
  (‹hd Cf› is the literal ‹a› passed in), the set ‹S› of variables with
  ‹seen = 1›, and the loop index ‹i› (positions ‹≥ i› are processed).
  In every model of ‹G› in which the pushed literals are false and the
  trail literals of the frontier are true, ‹a› is true. Pushed literals are
  negated decisions, in decreasing trail order.›
definition final_inv :: "cst ⇒ lit ⇒ var set ⇒ nat ⇒ lit list ⇒ bool" where
  "final_inv cs a S i Cf ⟷
     Cf ≠ [] ∧ hd Cf = a ∧ i ≤ length (trail cs) ∧
     (∀σ. models σ (G cs) ∧ (∀l∈set (tl Cf). ¬ lit_true σ l) ∧
          (∀v∈S. lit_true σ (trail cs ! tpos cs v)) ⟶ lit_true σ a) ∧
     (∀v∈S. v ∈ lit_var ` set (trail cs) ∧ tpos cs v < i) ∧
     (∀l∈set (tl Cf). lit_neg l ∈ set (trail cs) ∧ rsn cs ! lit_var l = cref_undef ∧
                     0 < lv cs (lit_var l) ∧ i ≤ tpos cs (lit_var l)) ∧
     sorted_wrt (λx y. tpos cs (lit_var y) < tpos cs (lit_var x)) (tl Cf)"

lemma lv_pos_above_root:
  "W2 cs ⟹ rootlen cs ≤ j ⟹ j < length (trail cs) ⟹ 0 < lv cs (lit_var (trail cs ! j))"
  using lv_trail level_at_pos by simp

text ‹Frontier variables other than the current one lie strictly below.›
lemma final_frontier_below:
  assumes "W1 cs" "∀v∈S. v ∈ lit_var ` set (trail cs) ∧ tpos cs v < i" "0 < i"
    "w ∈ S" "w ≠ lit_var (trail cs ! (i - 1))"
  shows "tpos cs w < i - 1"
proof -
  have w: "tpos cs w < i" "lit_var (trail cs ! tpos cs w) = w"
    using assms(2,4) tpos_props(2)[OF assms(1)] by auto
  show ?thesis
  proof (rule ccontr)
    assume "¬ tpos cs w < i - 1"
    with w(1) have "tpos cs w = i - 1" by simp
    with w(2) assms(5) show False by simp
  qed
qed

theorem L_FINAL_init:
  assumes "W1 cs" "a ∈ set (trail cs)"
  shows "final_inv cs a {lit_var a} (length (trail cs)) [a]"
  using tpos_lit[OF assms] assms(2) by (auto simp: final_inv_def)

theorem L_FINAL_skip:
  assumes inv: "final_inv cs a S i Cf" and wf: "W1 cs"
    and i: "0 < i" and nS: "lit_var (trail cs ! (i - 1)) ∉ S"
  shows "final_inv cs a S (i - 1) Cf"
proof -
  have b: "∀v∈S. v ∈ lit_var ` set (trail cs) ∧ tpos cs v < i" using inv by (simp add: final_inv_def)
  have "tpos cs w < i - 1" if "w ∈ S" for w
    using final_frontier_below[OF wf b i that] nS that by blast
  with inv show ?thesis unfolding final_inv_def by fastforce
qed

theorem L_FINAL_decision:
  assumes inv: "final_inv cs a S i Cf" and wf: "W1 cs"
    and i: "0 < i" and vS: "lit_var (trail cs ! (i - 1)) ∈ S"
    and undef: "rsn cs ! lit_var (trail cs ! (i - 1)) = cref_undef"
    and lvp: "0 < lv cs (lit_var (trail cs ! (i - 1)))"
  shows "final_inv cs a (S - {lit_var (trail cs ! (i - 1))}) (i - 1)
           (Cf @ [lit_neg (trail cs ! (i - 1))])"
proof -
  let ?p = "trail cs ! (i - 1)" and ?v = "lit_var (trail cs ! (i - 1))"
  have ne: "Cf ≠ []" and hd: "hd Cf = a" and iM: "i ≤ length (trail cs)"
    and imp: "∀σ. models σ (G cs) ∧ (∀l∈set (tl Cf). ¬ lit_true σ l) ∧
                  (∀v∈S. lit_true σ (trail cs ! tpos cs v)) ⟶ lit_true σ a"
    and b: "∀v∈S. v ∈ lit_var ` set (trail cs) ∧ tpos cs v < i"
    and d: "∀l∈set (tl Cf). lit_neg l ∈ set (trail cs) ∧ rsn cs ! lit_var l = cref_undef ∧
                     0 < lv cs (lit_var l) ∧ i ≤ tpos cs (lit_var l)"
    and srt: "sorted_wrt (λx y. tpos cs (lit_var y) < tpos cs (lit_var x)) (tl Cf)"
    using inv by (simp_all add: final_inv_def)
  have i1: "i - 1 < length (trail cs)" using i iM by simp
  have tp: "tpos cs ?v = i - 1" using tpos_unique[OF wf i1] .
  have below: "tpos cs w < i - 1" if "w ∈ S - {?v}" for w
    using final_frontier_below[OF wf b i] that by blast
  have imp': "lit_true σ a"
    if m: "models σ (G cs)" and f: "∀l∈set (tl (Cf @ [lit_neg ?p])). ¬ lit_true σ l"
       and fr: "∀v∈S - {?v}. lit_true σ (trail cs ! tpos cs v)" for σ
  proof -
    have "lit_true σ ?p" using f ne by (simp)
    then have "∀v∈S. lit_true σ (trail cs ! tpos cs v)" using fr tp by auto
    moreover have "∀l∈set (tl Cf). ¬ lit_true σ l" using f ne by (simp)
    ultimately show ?thesis using imp m by blast
  qed
  have d': "∀l∈set (tl (Cf @ [lit_neg ?p])). lit_neg l ∈ set (trail cs) ∧
              rsn cs ! lit_var l = cref_undef ∧ 0 < lv cs (lit_var l) ∧ i - 1 ≤ tpos cs (lit_var l)"
    using d ne i1 undef lvp tp by auto
  have srt': "sorted_wrt (λx y. tpos cs (lit_var y) < tpos cs (lit_var x)) (tl (Cf @ [lit_neg ?p]))"
    using srt d ne tp i by (fastforce simp: sorted_wrt_append)
  show ?thesis
    unfolding final_inv_def using ne hd i1 imp' b below d' srt' by (auto simp: hd_append)
qed

theorem L_FINAL_reason:
  assumes inv: "final_inv cs a S i Cf" and wf: "W1 cs" "W2 cs" "W4 cs" "W5 cs"
    and i: "0 < i" and vS: "lit_var (trail cs ! (i - 1)) ∈ S"
    and rne: "rsn cs ! lit_var (trail cs ! (i - 1)) ≠ cref_undef"
  shows "final_inv cs a
           ((S ∪ lit_var ` {l ∈ set (tl (clits cs (rsn cs ! lit_var (trail cs ! (i - 1))))).
                               0 < lv cs (lit_var l)})
            - {lit_var (trail cs ! (i - 1))}) (i - 1) Cf"
proof -
  let ?p = "trail cs ! (i - 1)" and ?v = "lit_var (trail cs ! (i - 1))"
  let ?r = "rsn cs ! lit_var (trail cs ! (i - 1))"
  let ?N = "lit_var ` {l ∈ set (tl (clits cs ?r)). 0 < lv cs (lit_var l)}"
  have ne: "Cf ≠ []" and hd: "hd Cf = a" and iM: "i ≤ length (trail cs)"
    and imp: "∀σ. models σ (G cs) ∧ (∀l∈set (tl Cf). ¬ lit_true σ l) ∧
                  (∀v∈S. lit_true σ (trail cs ! tpos cs v)) ⟶ lit_true σ a"
    and b: "∀v∈S. v ∈ lit_var ` set (trail cs) ∧ tpos cs v < i"
    and d: "∀l∈set (tl Cf). lit_neg l ∈ set (trail cs) ∧ rsn cs ! lit_var l = cref_undef ∧
                     0 < lv cs (lit_var l) ∧ i ≤ tpos cs (lit_var l)"
    and srt: "sorted_wrt (λx y. tpos cs (lit_var y) < tpos cs (lit_var x)) (tl Cf)"
    using inv by (simp_all add: final_inv_def)
  have i1: "i - 1 < length (trail cs)" using i iM by simp
  then have pM: "?p ∈ set (trail cs)" by simp
  have tp: "tpos cs ?v = i - 1" using tpos_unique[OF wf(1) i1] .
  note R = W4_reason[OF wf(1,3,4) pM rne]
  have tlR: "lit_neg l' ∈ set (take (i - 1) (trail cs))" if "l' ∈ set (tl (clits cs ?r))" for l'
    using R(5) that tp by simp
  have tlpos: "tpos cs (lit_var l') < i - 1" "lit_neg l' ∈ set (trail cs)"
    if "l' ∈ set (tl (clits cs ?r))" for l'
    using tpos_take[OF wf(1) tlR[OF that]] tlR[OF that] by (auto dest: in_set_takeD)
  have b': "∀w∈(S ∪ ?N) - {?v}. w ∈ lit_var ` set (trail cs) ∧ tpos cs w < i - 1"
  proof
    fix w assume w: "w ∈ (S ∪ ?N) - {?v}"
    show "w ∈ lit_var ` set (trail cs) ∧ tpos cs w < i - 1"
    proof (cases "w ∈ S")
      case True then show ?thesis using b final_frontier_below[OF wf(1) b i] w by blast
    next
      case False
      then obtain l' where l': "l' ∈ set (tl (clits cs ?r))" "w = lit_var l'" using w by auto
      then have "w = lit_var (lit_neg l')" by simp
      with tlpos[OF l'(1)] l' show ?thesis by blast
    qed
  qed
  have imp': "lit_true σ a"
    if m: "models σ (G cs)" and f: "∀l∈set (tl Cf). ¬ lit_true σ l"
       and fr: "∀w∈(S ∪ ?N) - {?v}. lit_true σ (trail cs ! tpos cs w)" for σ
  proof -
    have tl_false: "¬ lit_true σ l'" if l': "l' ∈ set (tl (clits cs ?r))" for l'
    proof (cases "lv cs (lit_var l') = 0")
      case True
      then have "lit_neg l' ∈ set (take (rootlen cs) (trail cs))"
        using lv0_root_lit[OF wf(1,2) tlpos(2)[OF l']] by simp
      then show ?thesis using G_models_root[OF m] by fastforce
    next
      case False
      then have "lit_var l' ∈ ?N" using l' by auto
      moreover have "lit_var l' ≠ ?v" using tlpos(1)[OF l'] tp by auto
      ultimately have "lit_true σ (trail cs ! tpos cs (lit_var l'))" using fr by blast
      moreover have "trail cs ! tpos cs (lit_var l') = lit_neg l'"
        using tpos_lit(1)[OF wf(1) tlpos(2)[OF l']] by simp
      ultimately show ?thesis by simp
    qed
    have "clause_true σ (?p # tl (clits cs ?r))"
      using G_models_db[OF m R(1)] by (subst (asm) R(3))
    then have "lit_true σ ?p" using tl_false by (auto simp: clause_true_def)
    then have "∀w∈S. lit_true σ (trail cs ! tpos cs w)" using fr tp by auto
    then show ?thesis using imp[rule_format, OF conjI[OF m conjI[OF f]]] by blast
  qed
  have d': "∀l∈set (tl Cf). lit_neg l ∈ set (trail cs) ∧ rsn cs ! lit_var l = cref_undef ∧
                     0 < lv cs (lit_var l) ∧ i - 1 ≤ tpos cs (lit_var l)"
    using d by fastforce
  show ?thesis
  proof -
    have imp'': "∀σ. models σ (G cs) ∧ (∀l∈set (tl Cf). ¬ lit_true σ l) ∧
                     (∀w∈(S ∪ ?N) - {?v}. lit_true σ (trail cs ! tpos cs w)) ⟶ lit_true σ a"
      using imp' by blast
    show ?thesis
      unfolding final_inv_def by (intro conjI ne hd less_imp_le[OF i1] imp'' b' d' srt)
  qed
qed

text ‹Loop exit: the frontier lies in the root part, whose literals are units
  of ‹G›. In the C code the exit index is ‹first = trail_lim[0] = rootlen›.›
theorem L_FINAL_exit:
  assumes "final_inv cs a S i Cf" "W1 cs" "W2 cs" "i ≤ rootlen cs"
  shows "G cs ⊨c Cf"
  unfolding entails_def
proof (intro allI impI)
  fix σ assume m: "models σ (G cs)"
  have ne: "Cf ≠ []" and hd: "hd Cf = a"
    and imp: "∀σ. models σ (G cs) ∧ (∀l∈set (tl Cf). ¬ lit_true σ l) ∧
                  (∀v∈S. lit_true σ (trail cs ! tpos cs v)) ⟶ lit_true σ a"
    and b: "∀v∈S. v ∈ lit_var ` set (trail cs) ∧ tpos cs v < i"
    using assms(1) by (simp_all add: final_inv_def)
  have Cf: "Cf = a # tl Cf" using ne hd by (cases Cf) auto
  have fr: "∀v∈S. lit_true σ (trail cs ! tpos cs v)"
  proof
    fix v assume v: "v ∈ S"
    then have "tpos cs v < length (trail cs)" "tpos cs v < rootlen cs"
      using b tpos_props(1)[OF assms(2)] assms(4) by fastforce+
    then have "trail cs ! tpos cs v ∈ set (take (rootlen cs) (trail cs))"
      by (metis in_set_conv_nth length_take min_less_iff_conj nth_take)
    then show "lit_true σ (trail cs ! tpos cs v)" by (rule G_models_root[OF m])
  qed
  show "clause_true σ Cf"
  proof (cases "∃l∈set (tl Cf). lit_true σ l")
    case True then show ?thesis by (subst Cf) (auto simp: clause_true_def)
  next
    case False
    then have "lit_true σ a" using imp m fr by blast
    then show ?thesis by (subst Cf) simp
  qed
qed

text ‹Decision level 0 (‹trail_lim.size == 0›, line 207): ‹Cf = [a]›.›
theorem L_FINAL_root:
  assumes "W1 cs" "W2 cs" "tlim cs = []" "a ∈ set (trail cs)"
  shows "G cs ⊨c [a]"
  using L_FINAL_exit[OF L_FINAL_init[OF assms(1,4)] assms(1,2)] assms(3)
  by (simp add: rootlen_def)

text ‹With assumption tracking, the pushed decisions are assumptions.›
theorem L_FINAL_asm:
  assumes "final_inv cs a S i Cf" "W1 cs" "W2 cs" "ASM cs" "dl cs ≤ length (asm cs)"
  shows "∀l∈set (tl Cf). lit_neg l ∈ set (asm cs)"
proof
  fix l assume l: "l ∈ set (tl Cf)"
  then have d: "lit_neg l ∈ set (trail cs)" "rsn cs ! lit_var l = cref_undef" "0 < lv cs (lit_var l)"
    using assms(1) by (auto simp: final_inv_def)
  let ?j = "tpos cs (lit_var (lit_neg l))"
  have j: "?j < length (trail cs)" "trail cs ! ?j = lit_neg l" using tpos_lit[OF assms(2) d(1)] by auto
  have "lv cs (lit_var (trail cs ! ?j)) = level_at cs ?j" using lv_trail[OF assms(3) j(1)] .
  then have lvle: "lv cs (lit_var l) ≤ length (asm cs)"
    using level_at_le_dl[of cs ?j] assms(5) j(2) by simp
  have A: "⋀i. i < length (trail cs) ⟹ rsn cs ! lit_var (trail cs ! i) = cref_undef ⟹
             0 < lv cs (lit_var (trail cs ! i)) ⟹ lv cs (lit_var (trail cs ! i)) ≤ length (asm cs) ⟹
             trail cs ! i = asm cs ! (lv cs (lit_var (trail cs ! i)) - 1)"
    using assms(4) unfolding ASM_def by blast
  have vj: "lit_var (trail cs ! ?j) = lit_var l" using j(2) by simp
  have "trail cs ! ?j = asm cs ! (lv cs (lit_var (trail cs ! ?j)) - 1)"
    using A[OF j(1)] vj d lvle by simp
  then have "lit_neg l = asm cs ! (lv cs (lit_var l) - 1)" using j(2) by simp
  moreover have "lv cs (lit_var l) - 1 < length (asm cs)" using lvle d(3) by simp
  ultimately show "lit_neg l ∈ set (asm cs)" by simp
qed

section ‹L-SAT, L-SAT-ALL, L-MODEL›

theorem L_SAT:
  assumes "solver_wf cs" "ok cs" "qh cs = length (trail cs)" "r ∈ db_refs cs"
    "assigned cs (lit_var (clits cs r ! 0))"
  shows "∃l∈set (clits cs r). l ∈ set (trail cs)"
proof -
  note wf = solver_wfD[OF assms(1)]
  have len: "2 ≤ length (clits cs r)" and val: "∀l∈set (clits cs r). valid_lit (nv cs) l"
    using W5_clause[OF wf(6) assms(4)] by auto
  then have l0: "clits cs r ! 0 ∈ set (clits cs r)" by (intro nth_mem) linarith
  with val have "valid_lit (nv cs) (clits cs r ! 0)" by blast
  with assigned_lit_cases[OF wf(1,2)] assms(5)
  have "true_lit cs (clits cs r ! 0) ∨ false_lit cs (clits cs r ! 0)" by blast
  then show ?thesis
  proof
    assume "true_lit cs (clits cs r ! 0)" with l0 show ?thesis by (auto simp: true_lit_def)
  next
    assume "false_lit cs (clits cs r ! 0)"
    then have "lit_neg (clits cs r ! 0) ∈ set (take (qh cs) (trail cs))"
      using assms(3) by (simp add: false_lit_def)
    moreover have "wl_inv (qh cs) cs" using wf(8) assms(2) by (simp add: W7_def)
    ultimately show ?thesis using assms(4) unfolding wl_inv_def by fastforce
  qed
qed

theorem L_SAT_ALL:
  assumes "solver_wf cs" "ok cs" "qh cs = length (trail cs)" "DC cs"
    and alldec: "∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v"
  shows "∀C∈set (orig (α cs)). ∃l∈set C. l ∈ set (trl (α cs))"
proof
  fix C assume "C ∈ set (orig (α cs))"
  then obtain r where r: "r ∈ set (cls cs)" "C = clits cs r" by (auto simp: α_def)
  then have rdb: "r ∈ db_refs cs" by (simp add: db_refs_def)
  note wf = solver_wfD[OF assms(1)]
  have "2 ≤ length (clits cs r)" and val: "∀l∈set (clits cs r). valid_lit (nv cs) l"
    using W5_clause[OF wf(6) rdb] by auto
  then have l0: "clits cs r ! 0 ∈ set (clits cs r)" by (intro nth_mem) linarith
  then have "lit_var (clits cs r ! 0) < nv cs" "dec cs ! lit_var (clits cs r ! 0) = 1"
    using val assms(4) r(1) by (auto simp: valid_lit_def DC_def)
  then have "assigned cs (lit_var (clits cs r ! 0))" using alldec by blast
  from L_SAT[OF assms(1-3) rdb this] r show "∃l∈set C. l ∈ set (trl (α cs))"
    by (simp add: α_def)
qed

text ‹The model array: any total assignment agreeing with ‹assigns› on the
  assigned variables extends the trail.›
theorem L_MODEL:
  assumes "W1 cs" "∀v<nv cs. ass cs ! v ≠ 2 ⟶ σ v = (ass cs ! v = 0)"
  shows "extends σ (trail cs)"
  unfolding extends_def
proof
  fix l assume l: "l ∈ set (trail cs)"
  have "lit_var l < nv cs" using W1_valid[OF assms(1) l] by (simp add: valid_lit_def)
  moreover have a: "ass cs ! lit_var l = (if lit_sign l then 1 else 0)" using W1_ass[OF assms(1) l] .
  ultimately have "σ (lit_var l) = (ass cs ! lit_var l = 0)" using assms(2) by auto
  with a show "lit_true σ l" by (simp add: lit_true_def)
qed

section ‹Structural part of ‹solver_inv››

lemma alpha_root_prefix: "prefix (root (α cs)) (trl (α cs))"
  by (simp add: α_def take_is_prefix)

lemma alpha_trail_consistent: "W1 cs ⟹ trail_consistent (trl (α cs))"
  by (simp add: α_def W1_def)

theorem wf_structural:
  "solver_wf cs ⟹ prefix (root (α cs)) (trl (α cs)) ∧ trail_consistent (trl (α cs))"
  using alpha_root_prefix alpha_trail_consistent solver_wfD(2) by blast

text ‹Hence, on well-formed states, ‹solver_inv› reduces to its two
  conjuncts that mention ‹F0›.›
theorem wf_solver_inv_iff:
  assumes "W1 cs"
  shows "solver_inv F0 (α cs) ⟷
           (∀σ. models σ F0 ⟷ models σ (orig (α cs)) ∧ extends σ (root (α cs))) ∧
           (∀C∈set (learnt (α cs)). F0 ⊨c C)"
  using alpha_root_prefix alpha_trail_consistent[OF assms] by (auto simp: solver_inv_def)

section ‹Top-level corollaries (abstract to concrete)›

lemma AINV_ok: "AINV F0 cs ⟹ ok cs ⟹ solver_inv F0 (α cs)"
  by (simp add: AINV_def ainv_def)

theorem sat_sound_concrete:
  assumes "solver_wf cs" "AINV F0 cs" "ok cs" "DC cs" "qh cs = length (trail cs)"
    and "∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v"
    and "∀v<nv cs. ass cs ! v ≠ 2 ⟶ σ v = (ass cs ! v = 0)"
  shows "models σ F0"
proof (rule sat_sound[OF AINV_ok[OF assms(2,3)]])
  show "∀C∈set (orig (α cs)). ∃l∈set C. l ∈ set (trl (α cs))"
    using L_SAT_ALL[OF assms(1,3,5,4,6)] .
  show "extends σ (trl (α cs))"
    using L_MODEL[OF solver_wfD(2)[OF assms(1)] assms(7)] by (simp add: α_def)
qed

theorem sat_sound_assumptions_concrete:
  assumes "solver_wf cs" "AINV F0 cs" "ok cs" "DC cs" "qh cs = length (trail cs)"
    and "∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v"
    and "∀v<nv cs. ass cs ! v ≠ 2 ⟶ σ v = (ass cs ! v = 0)"
    and "set (asm cs) ⊆ set (trail cs)"
  shows "models σ F0 ∧ (∀a∈set (asm cs). lit_true σ a)"
  using sat_sound_concrete[OF assms(1-7)] L_MODEL[OF solver_wfD(2)[OF assms(1)] assms(7)] assms(8)
  by (auto simp: extends_def)

text ‹With assumption tracking: once every assumption level is open
  (‹|asm| ≤ dl›), all assumptions are on the trail.›
lemma ASM_all_true: "ASM cs ⟹ length (asm cs) ≤ dl cs ⟹ set (asm cs) ⊆ set (trail cs)"
  by (auto simp: ASM_def in_set_conv_nth)

corollary sat_sound_ASM:
  assumes "solver_wf cs" "AINV F0 cs" "ok cs" "DC cs" "qh cs = length (trail cs)"
    and "∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v"
    and "∀v<nv cs. ass cs ! v ≠ 2 ⟶ σ v = (ass cs ! v = 0)"
    and "ASM cs" "length (asm cs) ≤ dl cs"
  shows "models σ F0 ∧ (∀a∈set (asm cs). lit_true σ a)"
  using sat_sound_assumptions_concrete[OF assms(1-7) ASM_all_true[OF assms(8,9)]] .

theorem unsat_not_ok:
  assumes "AINV F0 cs" "¬ ok cs"
  shows "¬ satisfiable F0" "¬ sat_under F0 A"
  using assms unsat_not_sat_under by (auto simp: AINV_def ainv_def)

theorem unsat_root_conflict_concrete:
  assumes "AINV F0 cs" "ok cs" "r ∈ db_refs cs"
    and "∀l∈set (clits cs r). lit_neg l ∈ set (take (rootlen cs) (trail cs))"
  shows "¬ satisfiable F0"
proof (rule unsat_sound_root_conflict[OF AINV_ok[OF assms(1,2)]])
  show "clits cs r ∈ set (db (α cs))"
    using assms(3) by (auto simp: db_def α_def db_refs_def)
  show "∀l∈set (clits cs r). lit_false_in (root (α cs)) l"
    using assms(4) by (simp add: lit_false_in_def α_def)
qed

corollary unsat_level0_conflict:
  assumes "AINV F0 cs" "ok cs" "r ∈ db_refs cs" "tlim cs = []"
    and "∀l∈set (clits cs r). false_lit cs l"
  shows "¬ satisfiable F0"
  using unsat_root_conflict_concrete[OF assms(1-3)] assms(4,5)
  by (simp add: rootlen_def false_lit_def)

theorem unsat_base_concrete:
  "AINV F0 cs ⟹ ok cs ⟹ G cs ⊨c [] ⟹ ¬ satisfiable F0"
  using L_G AINV_ok empty_entailed_unsat by blast

theorem unsat_final_concrete:
  assumes "AINV F0 cs" "ok cs" "G cs ⊨c Cf" "∀l∈set Cf. lit_neg l ∈ set A"
  shows "¬ sat_under F0 A"
  using final_conflict_unsat_under[OF L_G[OF AINV_ok[OF assms(1,2)] assms(3)] assms(4)] .

text ‹UNSAT under assumptions from the exit state of ‹analyze_final›, called
  with ‹lit_neg p› for a false assumption ‹p› (‹minisat_search.c›).›
theorem unsat_final_frontier:
  assumes "solver_wf cs" "AINV F0 cs" "ok cs"
    and "final_inv cs (lit_neg p) S i Cf" "i ≤ rootlen cs"
    and "p ∈ set (asm cs)" "ASM cs" "dl cs ≤ length (asm cs)"
  shows "¬ sat_under F0 (asm cs)"
proof (rule unsat_final_concrete[OF assms(2,3)])
  note wf = solver_wfD[OF assms(1)]
  show "G cs ⊨c Cf" using L_FINAL_exit[OF assms(4) wf(2,3) assms(5)] .
  have ne: "Cf ≠ []" "hd Cf = lit_neg p" using assms(4) by (auto simp: final_inv_def)
  then have Cf: "Cf = lit_neg p # tl Cf" by (cases Cf) auto
  have "∀l∈set (tl Cf). lit_neg l ∈ set (asm cs)" using L_FINAL_asm[OF assms(4) wf(2,3) assms(7,8)] .
  with assms(6) show "∀l∈set Cf. lit_neg l ∈ set (asm cs)" by (subst Cf) auto
qed

end
