(* SIMP_PLAN WP4, finding SR1: arena facts and clause-level heap specs under
   arena_wf' (theories/Simp_State.thy), the arena invariant with slack
   (csize <= s_aw) that holds after ms_clause_strengthen.

   arena_wf' differs from arena_wf only in "csize <= s_aw" instead of
   "s_aw = csize" (arena_wf_compact).  Every lemma below named <name>_w2 is a
   copy of the heap-theory lemma <name> (file and line given in the text
   before it) with arena_wf replaced by arena_wf' and the arena_wf-lemmas it
   uses replaced by their _w2 copies.  The proofs only use the strict
   monotonicity of the slot references (arena_ref_mono_w2, which needs
   1 <= csize <= s_aw) and the conjuncts shared with arena_wf; the only
   hand-edited proofs are arena_ref_lt_undef_w2, arena_ref_mono_w2,
   csize_le_w2 and arena_wf'_alloc.

   Not copied (yet): ms_arena_reloc'_spec and the solver-level relocation
   specs (Solver_Arena_Ops, GC/GC2), and the propagate/clean-watch layer
   (class (c) of WP4_AUDIT.md). *)
theory Arena_Wf2
  imports "MiniSat_AC2.BCP3" Clause_Subsume "../theories/Simp_State"
begin

section ‹Pure facts (under ‹arena_wf'›)›

text ‹Copy of ‹arena_ref_lt_undef› (Implication_Graph.thy:205).›
lemma arena_ref_lt_undef_w2:
  assumes "arena_wf' A" "r ∈ arefs A"
  shows "unat r < 2^32 - 1"
proof -
  from assms(2) obtain j where j: "j < length (a_slots A)" "r = s_ref (a_slots A ! j)"
    by (auto simp: arefs_def in_set_conv_nth)
  have "unat r = sum_list (map s_aw (take j (a_slots A)))"
       "csize (s_cl (a_slots A ! j)) ≤ s_aw (a_slots A ! j)"
    using assms(1) j by (auto simp: arena_wf'_def)
  moreover have "1 ≤ csize (s_cl (a_slots A ! j))" by (simp add: csize_def)
  moreover note sum_list_take_nth_le[OF j(1), of s_aw]
  moreover have "sum_list (map s_aw (a_slots A)) ≤ 2^32 - 1"
    using assms(1) by (auto simp: arena_wf'_def)
  ultimately show ?thesis by linarith
qed

text ‹Copy of ‹arena_ref_ne_undef› (Implication_Graph.thy:221).›
lemma arena_ref_ne_undef_w2: "arena_wf' A ⟹ r ∈ arefs A ⟹ r ≠ cref_undef"
  using arena_ref_lt_undef_w2 by (fastforce simp: cref_undef_def)

text ‹Copy of ‹arena_ref_mono› (Implication_Graph.thy:225).›
lemma arena_ref_mono_w2:
  assumes "arena_wf' A" "j < k" "k < length (a_slots A)"
  shows "unat (s_ref (a_slots A ! j)) < unat (s_ref (a_slots A ! k))"
proof -
  have j: "j < length (a_slots A)" using assms by simp
  have "unat (s_ref (a_slots A ! j)) = sum_list (map s_aw (take j (a_slots A)))"
       "csize (s_cl (a_slots A ! j)) ≤ s_aw (a_slots A ! j)"
       "unat (s_ref (a_slots A ! k)) = sum_list (map s_aw (take k (a_slots A)))"
    using assms(1) j assms(3) by (auto simp: arena_wf'_def)
  moreover have "1 ≤ csize (s_cl (a_slots A ! j))" by (simp add: csize_def)
  moreover have "take (Suc j) (a_slots A) = take j (a_slots A) @ [a_slots A ! j]"
    using j by (simp add: take_Suc_conv_app_nth)
  moreover have "sum_list (map s_aw (take (Suc j) (a_slots A))) ≤ sum_list (map s_aw (take k (a_slots A)))"
    using assms(2) by (intro sum_list_take_mono) simp
  ultimately show ?thesis by (simp; linarith?)
qed

text ‹Copy of ‹arena_refs_distinct› (Implication_Graph.thy:242).›
lemma arena_refs_distinct_w2:
  assumes "arena_wf' A"
  shows "distinct (map s_ref (a_slots A))"
  unfolding distinct_conv_nth
proof (intro allI impI)
  fix i j assume ij: "i < length (map s_ref (a_slots A))" "j < length (map s_ref (a_slots A))" "i ≠ j"
  then consider "i < j" | "j < i" by linarith
  then show "map s_ref (a_slots A) ! i ≠ map s_ref (a_slots A) ! j"
    by cases (use arena_ref_mono_w2[OF assms] ij in fastforce)+
qed

text ‹Copy of ‹aidx_props› (Implication_Graph.thy:253).›
lemma aidx_props_w2:
  assumes "arena_wf' A" "r ∈ arefs A"
  shows "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
proof -
  have ex: "∃!j. j < length (a_slots A) ∧ s_ref (a_slots A ! j) = r"
  proof -
    from assms(2) obtain j where j: "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
      by (auto simp: arefs_def in_set_conv_nth)
    moreover have "j' = j" if "j' < length (a_slots A)" "s_ref (a_slots A ! j') = r" for j'
      using distinct_map_nth_inj[OF arena_refs_distinct_w2[OF assms(1)] that(1) j(1)] that j by simp
    ultimately show ?thesis by blast
  qed
  from theI'[OF ex] show "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
    by (simp_all add: aidx_def)
qed

text ‹Copy of ‹aupd_props› (BCP_Steps.thy:184).›
lemma aupd_props_w2:
  assumes "⋀s. s_ref (f s) = s_ref s" "arena_wf' A" "r ∈ arefs A"
  shows "aidx (aupd A r f) r' = aidx A r'" "arefs (aupd A r f) = arefs A"
    "a_slots (aupd A r f) ! aidx A r = f (a_slots A ! aidx A r)"
    "r' ∈ arefs A ⟹ r' ≠ r ⟹ a_slots (aupd A r f) ! aidx A r' = a_slots A ! aidx A r'"
    "length (a_slots (aupd A r f)) = length (a_slots A)"
proof -
  note m = map_s_ref_aupd[of f A r, OF assms(1)]
  show "aidx (aupd A r f) r' = aidx A r'" by (rule aidx_cong[OF m])
  show "arefs (aupd A r f) = arefs A" unfolding arefs_def by (metis m set_map)
  have i: "aidx A r < length (a_slots A)" using aidx_props_w2[OF assms(2,3)] by simp
  then show "a_slots (aupd A r f) ! aidx A r = f (a_slots A ! aidx A r)" by (simp add: aupd_def)
  show "length (a_slots (aupd A r f)) = length (a_slots A)" by (simp add: aupd_def)
  assume r': "r' ∈ arefs A" "r' ≠ r"
  then have "aidx A r' ≠ aidx A r" using aidx_props_w2[OF assms(2)] assms(3) by metis
  then show "a_slots (aupd A r f) ! aidx A r' = a_slots A ! aidx A r'" by (simp add: aupd_def)
qed

text ‹Copy of ‹aidx_eq› (Arena.thy:444).›
lemma aidx_eq_w2:
  assumes "arena_wf' A" "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
  shows "aidx A r = j"
proof -
  have r: "r ∈ arefs A" using assms by (auto simp: arefs_def)
  note p = aidx_props_w2[OF assms(1) r]
  show ?thesis
  proof (rule ccontr)
    assume ne: "aidx A r ≠ j"
    then show False
      using arena_ref_mono_w2[OF assms(1), of "aidx A r" j] arena_ref_mono_w2[OF assms(1), of j "aidx A r"]
            p assms(2,3) by (cases "aidx A r < j") auto
  qed
qed

text ‹Copy of ‹remove_alive› (BCP_Steps.thy:664).›
lemma remove_alive_w2:
  assumes "arena_wf' (ar cs)" "r ∈ arefs (ar cs)"
  shows "arefs (ar (remove_eff cs r)) = arefs (ar cs)"
    "alive (ar (remove_eff cs r)) r' ⟷ alive (ar cs) r' ∧ r' ≠ r"
    "r' ∈ arefs (ar cs) ⟹ r' ≠ r ⟹ cl (remove_eff cs r) r' = cl cs r'"
proof -
  note P = aupd_props_w2[of free_slot "ar cs" r, OF _ assms]
  show "arefs (ar (remove_eff cs r)) = arefs (ar cs)" using P(2) by (simp add: arefs_def)
  show "r' ∈ arefs (ar cs) ⟹ r' ≠ r ⟹ cl (remove_eff cs r) r' = cl cs r'"
    using P(1,4) by (simp add: cl_def aclause_def)
  show "alive (ar (remove_eff cs r)) r' ⟷ alive (ar cs) r' ∧ r' ≠ r"
  proof (cases "r' ∈ arefs (ar cs)")
    case True
    then show ?thesis using P(1,2,3,4)
      by (cases "r' = r") (simp_all add: alive_def arefs_def)
  next
    case False
    then show ?thesis using P(2) by (auto simp: alive_def arefs_def)
  qed
qed

text ‹Updating one slot without changing its freed flag and without growing
  ‹f› does not grow a filtered sum (SR4: shrinking a freed clause).›
lemma sum_filter_upd_le:
  fixes f :: "'a ⇒ nat"
  shows "i < length xs ⟹ P y = P (xs ! i) ⟹ f y ≤ f (xs ! i) ⟹
   sum_list (map f (filter P (xs[i := y]))) ≤ sum_list (map f (filter P xs))"
proof (induct xs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case by (cases i) auto
qed

lemma sum_filter_upd_eq:
  fixes f :: "'a ⇒ nat"
  shows "i < length xs ⟹ P y = P (xs ! i) ⟹ f y = f (xs ! i) ⟹
   sum_list (map f (filter P (xs[i := y]))) = sum_list (map f (filter P xs))"
proof (induct xs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case by (cases i) auto
qed

lemma arena_wf'_wasted:
  assumes "arena_wf' A"
  shows "sum_freed (a_slots A) ≤ a_wasted A" "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots A)))"
  using assms by (simp_all add: arena_wf'_def sum_freed_filter)

text ‹Copy of ‹sum_freed_free› (BCP_Steps.thy:685), as bounds (finding SR4:
  ‹arena_wf'› only brackets the wasted counter).›
lemma sum_freed_free_w2:
  assumes "arena_wf' A" "r ∈ arefs A" "¬ s_freed (a_slots A ! aidx A r)"
  shows "sum_freed (a_slots (aupd A r free_slot)) ≤ a_wasted A + csize (aclause A r)"
    "a_wasted A + csize (aclause A r) ≤ sum_list (map s_aw (filter s_freed (a_slots (aupd A r free_slot))))"
proof -
  let ?j = "aidx A r" and ?xs = "a_slots A"
  have j: "?j < length ?xs" using aidx_props_w2[OF assms(1,2)] by simp
  have sl: "a_slots (aupd A r free_slot) = ?xs[?j := free_slot (?xs ! ?j)]" by (simp add: aupd_def)
  have c: "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots (aupd A r free_slot)))) =
           sum_list (map (csize ∘ s_cl) (filter s_freed ?xs)) + csize (aclause A r)"
    unfolding sl using sum_filter_upd[of ?j ?xs s_freed "free_slot (?xs ! ?j)" "csize ∘ s_cl"] j assms(3)
    by (simp add: free_slot_def csize_def aclause_def)
  have w: "sum_list (map s_aw (filter s_freed (a_slots (aupd A r free_slot)))) =
           sum_list (map s_aw (filter s_freed ?xs)) + s_aw (?xs ! ?j)"
    unfolding sl using sum_filter_upd[of ?j ?xs s_freed "free_slot (?xs ! ?j)" s_aw] j assms(3)
    by (simp add: free_slot_def)
  have le: "csize (aclause A r) ≤ s_aw (?xs ! ?j)" using assms(1) j by (simp add: arena_wf'_def aclause_def)
  note W = arena_wf'_wasted[OF assms(1)]
  show "sum_freed (a_slots (aupd A r free_slot)) ≤ a_wasted A + csize (aclause A r)"
    using c W(1) by (simp add: sum_freed_filter)
  show "a_wasted A + csize (aclause A r) ≤ sum_list (map s_aw (filter s_freed (a_slots (aupd A r free_slot))))"
    using w W(2) le by simp
qed

text ‹Copy of ‹aupd_slot_mem› (BCP_Steps.thy:1273).›
lemma aupd_slot_mem_w2: "arena_wf' A ⟹ r ∈ arefs A ⟹ a_slots A ! aidx A r ∈ set (a_slots A)"
  using aidx_props_w2 by simp

text ‹Copy of ‹afree_mark1› (BCP3.thy:1715).›
lemma afree_mark1_w2:
  assumes "arena_wf' A" "r ∈ arefs A"
  shows "afree (aupd A r mark1) r = (aupd A r free_slot)⦇a_wasted := a_wasted A + csize (aclause A r)⦈"
proof -
  have i: "aidx (aupd A r mark1) r = aidx A r" by (rule aupd_props_w2(1)) (use assms in ‹simp_all add: mark1_def›)
  have j: "aidx A r < length (a_slots A)" using aidx_props_w2(1)[OF assms] .
  have c: "csize (aclause (aupd A r mark1) r) = csize (aclause A r)"
    using i j by (simp add: aclause_def aupd_def mark1_def csize_def)
  show ?thesis using i j c by (simp add: afree_def aupd_def mark1_def free_slot_def)
qed

text ‹Copy of ‹rm_eff_tail› (BCP3.thy:1934).›
lemma rm_eff_tail_w2:
  assumes "arena_wf' (ar cs)" "r ∈ arefs (ar cs)"
  shows "(if b then (detach_eff cs r)⦇rsn := (rsn (detach_eff cs r))[lit_var (clits (detach_eff cs r) r ! 0) := cref_undef]⦈
          else detach_eff cs r)⦇ar := afree (aupd (ar (detach_eff cs r)) r mark1) r⦈ = rm_eff cs r b"
  using afree_mark1_w2[OF assms] by (simp add: rm_eff_def cl_def)

text ‹Copy of ‹arena_wf_free› (Arena.thy:803).›
lemma arena_wf'_free:
  assumes wf: "arena_wf' A" and ok: "free_ok A r"
  shows "arena_wf' (afree A r)"
proof -
  let ?i = "aidx A r" let ?S = "a_slots A ! ?i" let ?S' = "?S⦇s_freed := True⦈"
  have r: "r ∈ arefs A" using ok by (simp add: free_ok_def)
  note ip = aidx_props_w2[OF wf r]
  have aw: "map s_aw ((a_slots A)[?i := ?S']) = map s_aw (a_slots A)"
    apply (rule nth_equalityI)
     apply simp
    subgoal for k by (cases "k = aidx A r") auto
    done
  have awt: "⋀j. map s_aw (take j ((a_slots A)[?i := ?S'])) = map s_aw (take j (a_slots A))"
    by (metis aw take_map)
  have ws: "sum_list (map (csize ∘ s_cl) (filter s_freed ((a_slots A)[?i := ?S']))) =
            sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A))) + csize (s_cl ?S)"
    using sum_filter_upd[of ?i "a_slots A" s_freed ?S' "csize ∘ s_cl"] ip ok by (simp add: free_ok_def)
  have wsa: "sum_list (map s_aw (filter s_freed ((a_slots A)[?i := ?S']))) =
            sum_list (map s_aw (filter s_freed (a_slots A))) + s_aw ?S"
    using sum_filter_upd[of ?i "a_slots A" s_freed ?S' s_aw] ip ok by (simp add: free_ok_def)
  have le: "csize (s_cl ?S) ≤ s_aw ?S" using wf ip by (simp add: arena_wf'_def)
  have st: "set ((a_slots A)[?i := ?S']) ⊆ insert ?S' (set (a_slots A))" by (rule set_update_subset_insert)
  have "?S ∈ set (a_slots A)" using ip by simp
  then show ?thesis
    using wf ok st ws wsa le awt aw ip
    unfolding arena_wf'_def afree_def free_ok_def aclause_def
    by (auto simp: nth_list_update split: if_splits)
qed

text ‹Copy of ‹arena_wf_alloc› (Arena.thy:2512).›
lemma arena_wf'_alloc:
  assumes wf: "arena_wf' A" and ok: "alloc_ok A L lr"
  shows "arena_wf' (aalloc A L lr)"
proof -
  let ?cv = "new_clause L (alloc_x A lr) lr"
  let ?S = "new_slot A L lr"
  have wa: "a_words A = sum_list (map s_aw (a_slots A))" "a_wasted A ≤ a_words A"
    "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A))) ≤ a_wasted A"
    "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots A)))"
    using wf by (simp_all add: arena_wf'_def)
  have bnd: "a_words A + csize ?cv ≤ 2^32 - 1" using ok by (simp add: alloc_ok_def)
  have ur: "unat (s_ref ?S) = a_words A" using bnd by (simp add: new_slot_def unat_of_nat_eq)
  have abs: "c_xtra ?cv ∧ ¬ c_learnt ?cv ∧ (∀l∈set (c_lits ?cv). 0 ≤ l) ⟶ c_absw ?cv = clause_abstraction (c_lits ?cv)"
    by (auto simp: new_clause_def absw_of_def)
  have len: "length (c_lits ?cv) ≤ ms_clause_max_lits" using ok by (simp add: alloc_ok_def new_clause_def)
  have xt: "c_xtra ?cv = (c_learnt ?cv ∨ a_xfield A)" by (simp add: new_clause_def alloc_x_def)
  show ?thesis
    unfolding arena_wf'_def
  proof (intro conjI)
    show "∀j<length (a_slots (aalloc A L lr)).
        unat (s_ref (a_slots (aalloc A L lr) ! j)) = sum_list (map s_aw (take j (a_slots (aalloc A L lr)))) ∧
        csize (s_cl (a_slots (aalloc A L lr) ! j)) ≤ s_aw (a_slots (aalloc A L lr) ! j)"
      using wf ur wa(1) by (auto simp: arena_wf'_def aalloc_def nth_append less_Suc_eq new_slot_def)
    show "a_words (aalloc A L lr) = sum_list (map s_aw (a_slots (aalloc A L lr)))"
      using wa by (simp add: aalloc_def new_slot_def)
    show "a_words (aalloc A L lr) ≤ 2 ^ 32 - 1" using bnd by (simp add: aalloc_def)
    show "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots (aalloc A L lr)))) ≤ a_wasted (aalloc A L lr)"
      using wa by (simp add: aalloc_def new_slot_def)
    show "a_wasted (aalloc A L lr) ≤ sum_list (map s_aw (filter s_freed (a_slots (aalloc A L lr))))"
      using wa by (simp add: aalloc_def new_slot_def)
    show "a_wasted (aalloc A L lr) ≤ a_words (aalloc A L lr)" using wa by (simp add: aalloc_def)
    show "∀s∈set (a_slots (aalloc A L lr)). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield (aalloc A L lr))"
      using wf xt by (auto simp: arena_wf'_def aalloc_def new_slot_def)
    show "∀s∈set (a_slots (aalloc A L lr)). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
      using wf len by (auto simp: arena_wf'_def aalloc_def new_slot_def)
    show "∀s∈set (a_slots (aalloc A L lr)). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
           c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
      using wf abs by (auto simp: arena_wf'_def aalloc_def new_slot_def)
  qed
qed

text ‹Copy of ‹csize_le› (Arena.thy:828).›
lemma csize_le_w2: "arena_wf' A ⟹ j < length (a_slots A) ⟹ csize (s_cl (a_slots A ! j)) ≤ a_words A"
proof -
  assume wf: "arena_wf' A" and j: "j < length (a_slots A)"
  have "csize (s_cl (a_slots A ! j)) ≤ s_aw (a_slots A ! j)" using wf j by (simp add: arena_wf'_def)
  moreover have "s_aw (a_slots A ! j) ≤ sum_list (map s_aw (a_slots A))"
    using j by (metis elem_le_sum_list length_map nth_map)
  ultimately show ?thesis using wf by (simp add: arena_wf'_def)
qed

section ‹Arena access (under ‹arena_wf'›)›

text ‹Copy of ‹arena_index'_spec› (Arena.thy:475).›
lemma arena_index'_spec_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A"
  shows "arena_index' a r s = Some (if r ∈ arefs A then of_nat (aidx A r) else 0xFFFFFFFFFFFFFFFF)"
proof -
  let ?n = "length (a_slots A)"
  let ?R = "λk. s_ref (a_slots A ! k)"
  have cnt: "unat (count_C (heap_MsArena_C s a)) = ?n" using arena_rep_count[OF rep] by simp
  have cap: "?n ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have va: "IS_VALID(MsArena_C) s a" by (rule arena_rep_valid[OF rep])
  have vc: "⋀w::64 word. unat w < ?n ⟹ IS_VALID(MsAllocation_C) s (aslots s a +⇩p uint w)"
    using arena_cell_valid[OF rep] cap by (simp only: uint_nat)
  have rc: "⋀w::64 word. unat w < ?n ⟹
      MsAllocation_C.reference_C (heap_MsAllocation_C s (aslots s a +⇩p uint w)) = ?R (unat w)"
    using arena_slot_ref[OF rep] by (simp only: uint_nat)
  have mono: "⋀j k. j < k ⟹ k < ?n ⟹ unat (?R j) < unat (?R k)" by (rule arena_ref_mono_w2[OF wf])
  have nlt: "?n < 2 ^ 64" using cnt unat_lt2p[of "count_C (heap_MsArena_C s a)"] by simp
  define I where "I = (λ(hi::64 word, lo::64 word) (t::lifted_globals). t = s ∧ lo ≤ hi ∧ unat hi ≤ ?n ∧
       (∀k<unat lo. unat (?R k) < unat r) ∧ (∀k. unat hi ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)))"
  define v0 where "v0 = (if r ∈ arefs A then of_nat (aidx A r) else (0xFFFFFFFFFFFFFFFF :: 64 word))"
  have fin: "⋀hi lo. I (hi, lo) s ⟹ ¬ lo < hi ⟹
      (if lo < count_C (heap_MsArena_C s a) ∧
          MsAllocation_C.reference_C (heap_MsAllocation_C s (aslots s a +⇩p uint lo)) = r
       then lo else 0xFFFFFFFFFFFFFFFF) = v0"
  proof -
    fix hi lo assume i: "I (hi, lo) s" and nl: "¬ lo < hi"
    have lh: "lo = hi" using i nl by (simp add: I_def)
    have lt: "(lo < count_C (heap_MsArena_C s a)) = (unat lo < ?n)" using cnt by (simp add: word_less_nat_alt)
    show "?thesis hi lo"
    proof (cases "unat lo < ?n ∧ ?R (unat lo) = r")
      case True
      then have "r ∈ arefs A" by (auto simp: arefs_def)
      moreover have "aidx A r = unat lo" using aidx_eq_w2[OF wf] True by blast
      ultimately show ?thesis using True lt rc[of lo] by (simp add: v0_def)
    next
      case False
      have "r ∉ arefs A"
      proof
        assume "r ∈ arefs A"
        then obtain j where j: "j < ?n" "?R j = r" by (auto simp: arefs_def in_set_conv_nth)
        have "¬ j < unat lo" using i j lh by (auto simp: I_def)
        moreover have "unat r ≤ unat (?R (unat lo))" if "unat lo < ?n" using i lh that by (auto simp: I_def)
        ultimately show False using False j mono[of "unat lo" j]
          by (cases "j = unat lo") fastforce+
      qed
      then show ?thesis using False lt rc[of lo] by (auto simp: v0_def)
    qed
  qed
  have "gets_the (arena_index' a r) ∙ s ⦃λx t. x = Result v0⦄"
    unfolding arena_index'_def
    apply (simp only: TypeStrengthen.gets_the_obind TypeStrengthen.gets_the_oguard TypeStrengthen.gets_the_ogets
                      Refines_Spec.gets_the_ocondition Refines_Spec.gets_the_oreturn gets_the_whileLoop[symmetric]
                      prod.case_distrib[where h=gets_the])
    apply runs_to_vcg
     apply (rule va)
    apply (rule runs_to_whileLoop[where I="λr t. ∃v. r = Result v ∧ I v t" and
                                        R="measure (λ((hi, lo), t). unat hi - unat lo)"])
    subgoal by simp
    subgoal using cnt by (simp add: I_def)
    subgoal premises q for v t
    proof -
      obtain hi lo where v: "v = (hi, lo)" by (cases v)
      have i: "I (hi, lo) t" and nl: "¬ lo < hi" using q v by auto
      have ts: "t = s" using i by (simp add: I_def)
      have lh: "lo = hi" using i nl by (simp add: I_def)
      have hn: "unat hi ≤ ?n" using i by (simp add: I_def)
      show ?thesis
        unfolding v ts
        apply (simp only: prod.case Result_eq_Result simp_thms all_simps Result_eq_Exception)
        apply (rule conjI)
         apply runs_to_vcg
         using va vc[of lo] cnt lh hn fin[of hi lo] i nl ts apply (auto simp: word_less_nat_alt)
        done
    qed
    subgoal by simp
    subgoal premises q for v t
    proof -
      obtain hi lo where v: "v = (hi, lo)" by (cases v)
      have i: "I (hi, lo) t" and lt: "lo < hi" using q v by auto
      have ts: "t = s" using i by (simp add: I_def)
      have hn: "unat hi ≤ ?n" and lo_r: "∀k<unat lo. unat (?R k) < unat r"
        and hi_r: "∀k. unat hi ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)" using i by (auto simp: I_def)
      let ?m = "lo + (hi - lo) div 2"
      have um: "unat ?m = unat lo + (unat hi - unat lo) div 2" by (rule unat_mid[OF lt])
      have ult: "unat lo < unat hi" using lt by (simp add: word_less_nat_alt)
      have mh: "unat ?m < unat hi" using um ult by simp
      have mn: "unat ?m < ?n" using mh hn by simp
      have m1: "unat (?m + 1) = Suc (unat ?m)"
        using mh unat_lt2p[of hi] by (subst unat_add_lem[THEN iffD1]) simp_all
      have case1: "unat (?R (unat ?m)) < unat r ⟹ I (hi, ?m + 1) s"
      proof -
        assume c: "unat (?R (unat ?m)) < unat r"
        have "∀k<unat (?m + 1). unat (?R k) < unat r"
        proof (intro allI impI)
          fix k assume "k < unat (?m + 1)"
          then have k: "k ≤ unat ?m" using m1 by simp
          show "unat (?R k) < unat r"
          proof (cases "k = unat ?m")
            case True then show ?thesis using c by simp
          next
            case False then have "k < unat ?m" using k by simp
            then show ?thesis using mono[of k "unat ?m"] mn c by simp
          qed
        qed
        then show ?thesis unfolding I_def using hn hi_r m1 mh by (simp add: word_le_nat_alt)
      qed
      have case2: "¬ unat (?R (unat ?m)) < unat r ⟹ I (?m, lo) s"
      proof -
        assume c: "¬ unat (?R (unat ?m)) < unat r"
        have "∀k. unat ?m ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)"
        proof (intro allI impI)
          fix k assume k: "unat ?m ≤ k" "k < ?n"
          show "unat r ≤ unat (?R k)"
          proof (cases "k = unat ?m")
            case True then show ?thesis using c by simp
          next
            case False then have "unat ?m < k" using k by simp
            then show ?thesis using mono[of "unat ?m" k] k c by simp
          qed
        qed
        then show ?thesis unfolding I_def using lo_r um mn by (simp add: word_le_nat_alt)
      qed
      have dec: "unat hi - Suc (unat lo + (unat hi - unat lo) div 2) < unat hi - unat lo"
        using ult mh um by linarith
      show ?thesis
        unfolding v ts
        apply (simp only: prod.case)
        apply runs_to_vcg
        using va vc[of ?m] mn case1 case2 rc[of ?m] m1 mh um ult dec
        by (auto simp: word_less_nat_alt)
    qed
    done
  then show ?thesis by (simp add: runs_to_gets_the_iff v0_def)
qed

text ‹Copy of ‹arena_idx_facts› (Arena.thy:629).›
lemma arena_idx_facts_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "uint (word_of_nat (aidx A r) :: 64 word) = int (aidx A r)"
        "(word_of_nat (aidx A r) :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF"
        "IS_VALID(MsAllocation_C) s (acell s a (aidx A r))"
        "aidx A r < length (a_slots A)"
proof -
  have i: "aidx A r < length (a_slots A)" by (rule aidx_props_w2(1)[OF wf r])
  have b: "aidx A r < 2 ^ 63" using i arena_count_bound[OF rep] by simp
  show "uint (word_of_nat (aidx A r) :: 64 word) = int (aidx A r)" using b by (simp add: uint_of_nat64)
  show "(word_of_nat (aidx A r) :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF" using b by (rule of_nat64_ne_max)
  show "IS_VALID(MsAllocation_C) s (acell s a (aidx A r))"
    using arena_cell_valid[OF rep] arena_rep_cap[OF rep] i by simp
  show "aidx A r < length (a_slots A)" by (rule i)
qed

text ‹Copy of ‹ms_arena_get'_spec› (Arena.thy:645).›
lemma ms_arena_get'_spec_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A"
  shows "ms_arena_get' a r s = Some (if r ∈ arefs A then cpt s a A r else NULL)"
  using arena_idx_facts_w2[OF rep wf] arena_rep_valid[OF rep]
  by (auto simp: ms_arena_get'_def arena_index'_spec_w2[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def cpt_def)

text ‹Copy of ‹ms_arena_get_const'_spec› (Arena.thy:652).›
lemma ms_arena_get_const'_spec_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A"
  shows "ms_arena_get_const' a r s = Some (if r ∈ arefs A then cpt s a A r else NULL)"
  using arena_idx_facts_w2[OF rep wf] arena_rep_valid[OF rep]
  by (auto simp: ms_arena_get_const'_def arena_index'_spec_w2[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def cpt_def)

text ‹Copy of ‹ms_arena_relocated'_spec› (Arena.thy:663).›
lemma ms_arena_relocated'_spec_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A"
  shows "ms_arena_relocated' a r s =
           Some (if r ∈ arefs A ∧ s_reloced (a_slots A ! aidx A r) then 1 else 0)"
  using arena_idx_facts_w2[OF rep wf] arena_rep_valid[OF rep] arena_slot_fields[OF rep, of "aidx A r"]
  by (auto simp: ms_arena_relocated'_def arena_index'_spec_w2[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def slot_fields_def)

text ‹Copy of ‹free_facts› (Arena.thy:837).›
lemma free_facts_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A" and r: "r ∈ arefs A"
  defines "i ≡ aidx A r" and "q ≡ acell s a (aidx A r)"
  shows "clause_rep s (clause_of q) (aclause A r)"
    "(freed_C (heap_MsAllocation_C s q) ≠ 0) = s_freed (a_slots A ! i)"
    "(relocated_C (heap_MsAllocation_C s q) ≠ 0) = s_reloced (a_slots A ! i)"
    "1 + UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q)))) +
       UCAST(8 → 32) (has_extra_C (heap_MsClause_C s (clause_of q))) = (of_nat (csize (aclause A r)) :: 32 word)"
    "(words_C (heap_MsArena_C s a) - wasted_C (heap_MsArena_C s a) < of_nat (csize (aclause A r))) =
       (a_words A - a_wasted A < csize (aclause A r))"
    "csize (aclause A r) ≤ a_words A - a_wasted A ⟹
       unat (wasted_C (heap_MsArena_C s a) + of_nat (csize (aclause A r))) = a_wasted A + csize (aclause A r)"
proof -
  note ip = aidx_props_w2[OF wf r]
  have sr: "slot_rep s q (a_slots A ! i)" using arena_rep_slot[OF rep ip(1)] by (simp add: q_def i_def)
  show cr: "clause_rep s (clause_of q) (aclause A r)" using sr by (simp add: slot_rep_def aclause_def i_def)
  show "(freed_C (heap_MsAllocation_C s q) ≠ 0) = s_freed (a_slots A ! i)"
       "(relocated_C (heap_MsAllocation_C s q) ≠ 0) = s_reloced (a_slots A ! i)"
    using sr by (simp_all add: slot_rep_def slot_fields_def)
  let ?cv = "aclause A r"
  have len: "length (c_lits ?cv) ≤ ms_clause_max_lits"
    using wf ip by (auto simp: arena_wf'_def aclause_def)
  have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q)))) = length (c_lits ?cv)"
    by (rule clause_cells(1)[OF cr])
  have he: "has_extra_C (heap_MsClause_C s (clause_of q)) = (if c_xtra ?cv then 1 else 0)"
    using cr by (simp add: clause_rep_def clause_fields_def)
  have cs: "csize ?cv < 2 ^ 32" using len by (simp add: csize_def ms_clause_max_lits_def)
  have u1: "unat (UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q))))) = length (c_lits ?cv)"
    using sz len by (simp add: unat_ucast_less_no_overflow_simp ms_clause_max_lits_def unat_ucast)
  show w: "1 + UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q)))) +
       UCAST(8 → 32) (has_extra_C (heap_MsClause_C s (clause_of q))) = (of_nat (csize ?cv) :: 32 word)"
    apply (rule word_unat.Rep_eqD)
    using u1 he cs len by (simp add: csize_def unat_of_nat_eq unat_word_ariths ms_clause_max_lits_def)
  have wl: "a_wasted A ≤ a_words A" "a_words A ≤ 2 ^ 32 - 1" using wf by (simp_all add: arena_wf'_def)
  have uw: "unat (words_C (heap_MsArena_C s a)) = a_words A" "unat (wasted_C (heap_MsArena_C s a)) = a_wasted A"
    using rep by (simp_all add: arena_rep_def)
  have "unat (words_C (heap_MsArena_C s a) - wasted_C (heap_MsArena_C s a)) = a_words A - a_wasted A"
    using uw wl by (simp add: unat_sub word_le_nat_alt)
  then show "(words_C (heap_MsArena_C s a) - wasted_C (heap_MsArena_C s a) < of_nat (csize ?cv)) =
       (a_words A - a_wasted A < csize ?cv)"
    using cs by (simp add: word_less_nat_alt unat_of_nat_eq)
  show "csize ?cv ≤ a_words A - a_wasted A ⟹
        unat (wasted_C (heap_MsArena_C s a) + of_nat (csize ?cv)) = a_wasted A + csize ?cv"
    using uw wl cs by (subst unat_add_lem[THEN iffD1]) (simp_all add: unat_of_nat_eq)
qed

text ‹Copy of ‹ms_arena_free'_spec› (Arena.thy:883).›
lemma ms_arena_free'_spec_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A"
  shows "ms_arena_free' a r ∙ s ⦃λres t.
     if free_ok A r
     then res = Result 1 ∧ arena_rep t a (afree A r) ∧ arena_fp t a = arena_fp s a ∧ lframe (alloc.fp s a) s t
     else res = Result 0 ∧ t = s⦄"
proof (cases "r ∈ arefs A")
  case False
  then show ?thesis
    unfolding ms_arena_free'_def
    supply arena_index'_spec_w2[OF rep wf, simp]
    by runs_to_vcg (simp_all add: free_ok_def)
next
  case True
  let ?i = "aidx A r" let ?q = "acell s a (aidx A r)" let ?S = "a_slots A ! aidx A r"
  let ?cv = "aclause A r" let ?w = "of_nat (csize (aclause A r)) :: 32 word"
  note ff = free_facts_w2[OF rep wf True]
  note ix = arena_idx_facts_w2[OF rep wf True]
  let ?s1 = "heap_MsArena_C_map a (λ_. wasted_C_update (λx. x + ?w) (heap_MsArena_C s a)) s"
  let ?t = "heap_MsAllocation_C_map ?q (λ_. freed_C_update (λ_. 1) (heap_MsAllocation_C ?s1 ?q)) ?s1"
  have succ: "free_ok A r ⟹ arena_rep ?t a (afree A r) ∧ arena_fp ?t a = arena_fp s a ∧ lframe (alloc.fp s a) s ?t"
  proof -
    assume ok: "free_ok A r"
    have le: "csize ?cv ≤ a_words A - a_wasted A" using ok by (simp add: free_ok_def)
    note s1 = arena_rep_struct_upd[OF rep, where f="λ_. wasted_C_update (λx. x + ?w) (heap_MsArena_C s a)"]
    have A1: "A⦇a_words := unat (words_C (heap_MsArena_C s a)), a_wasted := a_wasted A + csize ?cv,
               a_xfield := extra_clause_field_C (heap_MsArena_C s a) ≠ 0⦈ = A⦇a_wasted := a_wasted A + csize ?cv⦈"
      using rep by (simp add: arena_rep_def)
    have r1: "arena_rep ?s1 a (A⦇a_wasted := a_wasted A + csize ?cv⦈) ∧ arena_fp ?s1 a = arena_fp s a"
      using s1 ff(6)[OF le] A1 by simp
    have sl1: "aslots ?s1 a = aslots s a" by (simp add: heap_MsArena_C.read_write_same)
    have h1: "heap_MsAllocation_C ?s1 ?q = heap_MsAllocation_C s ?q" by simp
    have sf: "slot_fields (freed_C_update (λ_. 1) (heap_MsAllocation_C s ?q)) (?S⦇s_freed := True⦈)"
      using arena_slot_fields[OF rep ix(4)] by (simp add: slot_fields_def)
    note s2 = arena_rep_slot_upd[OF conjunct1[OF r1], of ?i "λ_. freed_C_update (λ_. 1) (heap_MsAllocation_C s ?q)"
                                 "?S⦇s_freed := True⦈", simplified sl1 h1]
    have sw: "A⦇a_wasted := a_wasted A + csize ?cv, a_slots := (a_slots A)[?i := ?S⦇s_freed := True⦈]⦈ = afree A r"
      by (cases A) (simp add: afree_def)
    have r2: "arena_rep ?t a (afree A r) ∧ arena_fp ?t a = arena_fp s a"
      using s2 sf ix(4) r1 sl1 h1 sw by (simp add: aclause_def)
    have f1: "lframe (ptr_span a) s ?s1" by (rule lframe_heap_MsArena_C_map0)
    have f2: "lframe (ptr_span ?q) ?s1 ?t" by (rule lframe_heap_MsAllocation_C_map0)
    have sp: "ptr_span ?q ⊆ alloc.blk s a"
      by (rule arena_cell_span) (use arena_rep_cap[OF rep] ix(4) in simp)
    have "lframe (alloc.fp s a) s ?t"
      by (rule lframe_mono[OF lframe_trans[OF f1 f2]]) (use sp in ‹auto simp: alloc.fp_def›)
    then show ?thesis using r2 by simp
  qed
  show ?thesis
    unfolding ms_arena_free'_def
    supply arena_index'_spec_w2[OF rep wf, simp]
    apply runs_to_vcg
    using True ix ff succ arena_rep_valid[OF rep] clause_rep_valid[OF ff(1)]
    apply (auto simp: free_ok_def heap_MsArena_C.read_write_same)
    done
qed

text ‹Copy of ‹arena_rep_cpt› (Arena_Rep.thy:501).›
lemma arena_rep_cpt_w2:
  assumes "arena_rep s a A" "arena_wf' A" "r ∈ arefs A"
  shows "clause_rep s (cpt s a A r) (aclause A r)" "clause_fp s (cpt s a A r) ⊆ arena_fp s a"
  using arena_rep_slot[OF assms(1) aidx_props_w2(1)[OF assms(2,3)]]
        slot_clause_fp[OF assms(1) aidx_props_w2(1)[OF assms(2,3)]]
  by (auto simp: cpt_def aclause_def slot_rep_def)

section ‹Solver-level clause access, free and mark (under ‹arena_wf'›)›

text ‹Copy of ‹clause_get› (BCP.thy:171).›
lemma clause_get_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
  shows "ms_arena_get_const' (sar p) r s = Some (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)"
    "ms_arena_get' (sar p) r s = Some (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)"
  using ms_arena_get_const'_spec_w2[OF solver_rep_arena[OF rep] wf] ms_arena_get'_spec_w2[OF solver_rep_arena[OF rep] wf]
  by simp_all

text ‹Copy of ‹clause_ptr› (BCP.thy:178).›
lemma clause_ptr_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
  shows "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)" "cpt s (sar p) (ar cs) r ≠ NULL"
    "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)"
proof -
  note cr = arena_rep_cpt_w2(1)[OF solver_rep_arena[OF rep] wf r]
  show "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)" using cr by (simp add: cl_def)
  show "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)" by (rule clause_rep_valid[OF cr])
  then show "cpt s (sar p) (ar cs) r ≠ NULL"
    using core.ptr_valid.ptr_valid_c_guard c_guard_NULL by blast
qed

text ‹Copy of ‹ms_arena_free'_solver› (Solver_Field_Ops2.thy:981).›
lemma ms_arena_free'_solver_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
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
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_arena_free'_sd[where p=p] ms_arena_free'_spec_w2[OF ar wf]]])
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

text ‹Copy of ‹solver_rep_clause_mark_write› (BCP3.thy:1728).›
lemma solver_rep_clause_mark_write_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
  defines "c ≡ cpt s (sar p) (ar cs) r"
  defines "t ≡ heap_MsClause_C_map c (λ_. mark_C_update (λ_. 1) (heap_MsClause_C s c)) s"
  shows "solver_rep t p (cs⦇ar := aupd (ar cs) r mark1⦈) ∧ sstep s p {} t"
proof -
  let ?j = "aidx (ar cs) r"
  have j: "?j < length (a_slots (ar cs))" using aidx_props_w2(1)[OF wf r] .
  note ar = solver_rep_arena[OF rep]
  have cr: "clause_rep s c (cl cs r)" using clause_ptr_w2(1)[OF rep wf r] by (simp add: c_def)
  have fl: "clause_fields (heap_MsClause_C s c) (cl cs r)" using cr by (simp add: clause_rep_def)
  have cdef: "c = clause_of (acell s (sar p) ?j)" by (simp add: c_def cpt_def)
  have U: "arena_rep t (sar p) (aupd (ar cs) r mark1) ∧ arena_fp t (sar p) = arena_fp s (sar p)"
    unfolding t_def aupd_def mark1_def cdef
    by (rule arena_rep_clause_upd[OF ar j])
       (use fl in ‹simp_all add: cdef[symmetric] clause_fields_def cl_def aclause_def›)
  have sp: "ptr_span c ⊆ arena_fp s (sar p)"
    using arena_rep_cpt_w2(2)[OF ar wf r] by (auto simp: c_def clause_fp_def)
  have fr: "lframe (ptr_span c) s t" unfolding t_def by (rule lframe_heap_MsClause_C_map0)
  have ded: "sded p s t" by (rule sd_eq_sded) (simp add: sd_eq_def t_def heap_MsClause_C_map_def)
  have R: "solver_rep t p (cs⦇ar := aupd (ar cs) r mark1⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena[OF rep fr _ _ _ _ _ ded, where B="{}" and X="{}"]) (use sp U in ‹auto simp: sfresh_def›)
  have "sstep s p {} t"
    by (rule sstepI[OF fr, of p "{}"]) (use sp cfp_sfp[of s p CAr] R in ‹auto simp: sfresh_def›)
  then show ?thesis using R by simp
qed

section ‹Clause watches and attachment (under ‹arena_wf'›)›

text ‹Copy of ‹ms_clause_watches'_spec› (BCP.thy:808).›
lemma ms_clause_watches'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
    and va: "IS_VALID(64 word) s a" and vb: "IS_VALID(64 word) s b"
    and da: "ptr_span a ∩ sfp s p = {}" and db: "ptr_span b ∩ sfp s p = {}" and dab: "ptr_span a ∩ ptr_span b = {}"
  shows "clause_watches' p r a b ∙ s ⦃λres t.
     if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s r a b cs
     else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s t⦄"
proof -
  let ?L = "clits cs r"
  note G = clause_get_w2(1)[OF rep wf, of r]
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
    note C = clause_ptr_w2[OF rep wf rin] and CC = clause_cells[OF clause_ptr_w2(1)[OF rep wf rin]]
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

text ‹Copy of ‹attach_tail› (BCP2.thy:335).›
lemma attach_tail_w2:
  assumes rep: "solver_rep t p cs" and wf: "arena_wf' (ar cs)" and ok: "cwt_ok cs r"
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
  note C = clause_ptr_w2[OF rep wf okd(1), folded hc] and CC = clause_cells[OF clause_ptr_w2(1)[OF rep wf okd(1), folded hc]]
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
  have C6: "clause_rep T6 c (cl cs r)" using clause_ptr_w2(1)[OF R6, of r] wf okd(1) c6 by (simp add: cl_def)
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

text ‹Copy of ‹ms_solver_attach_clause'_spec› (BCP2.thy:497).›
lemma ms_solver_attach_clause'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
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
            by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec_w2[OF rep2 wf va vb da db SA[THEN conjunct2, THEN conjunct1]]])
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
              note C3 = clause_ptr_w2[OF rep3 wf okd(2)]
              have G3: "ms_arena_get_const' (sar p) r s3 = Some ?c" using clause_get_w2(1)[OF rep3 wf, of r] okd(2) by simp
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
                    note TT = attach_tail_w2[where A=B and B=B and W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r",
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
                        note TT = attach_tail_w2[where W="wdata s3 (swl p)" and c="cpt s3 (sar p) (ar cs) r",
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

section ‹Detachment, locked, satisfied (under ‹arena_wf'›)›

text ‹Copy of ‹ctr_blk_spec› (BCP3.thy:345).›
lemma ctr_blk_spec_w2:
  assumes rep: "solver_rep u p cs" and wf: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
    and c: "c = cpt u (sar p) (ar cs) r"
  shows "IS_VALID(MsClause_C) u c"
    "ctr_blk p c ∙ u ⦃λres v. res = Result () ∧ solver_rep v p (cs⦇ctr := det_ctr cs r⦈) ∧ sstep u p {} v⦄"
proof -
  note C = clause_ptr_w2[OF rep wf r, folded c]
  show "IS_VALID(MsClause_C) u c" by (rule C(3))
  have lr: "(learnt_C (heap_MsClause_C u c) ≠ 0) = c_learnt (cl cs r)" by (rule clause_fields_read(1)[OF C(1)])
  define n where "n = MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
  have "unat n = length (clits cs r)" using clause_cells(1)[OF C(1)] by (simp add: n_def clits_def)
  then have nn: "n = of_nat (length (clits cs r))" by (metis word_unat.Rep_inverse)
  note WL = solver_rep_learnts_literals_write[OF rep, of "λa. a - n" "{}"]
  note WC = solver_rep_clauses_literals_write[OF rep, of "λa. a - n" "{}"]
  show "ctr_blk p c ∙ u ⦃λres v. res = Result () ∧ solver_rep v p (cs⦇ctr := det_ctr cs r⦈) ∧ sstep u p {} v⦄"
    unfolding ctr_blk_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] WL WC lr by (simp_all add: det_ctr_def nn[symmetric] n_def)
qed

text ‹Copy of ‹ms_solver_detach_clause'_spec› (BCP3.thy:583).›
lemma ms_solver_detach_clause'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
  shows "ms_solver_detach_clause' p r st ∙ s ⦃λres t. sstep s p {} t ∧ det_post cs r st p res t⦄"
  unfolding det_unf
proof (rule two_cells_wrap[OF rep det_post_frame det_post_rep])
  fix a b :: "64 word ptr" and s2
  assume rep2: "solver_rep s2 p cs" and rva: "root_ptr_valid (heap_typing s2) a" and rvb: "root_ptr_valid (heap_typing s2) b"
    and lX: "sloc s2 p (ptr_span a ∪ ptr_span b)" and dab: "ptr_span a ∩ ptr_span b = {}"
  let ?X = "ptr_span a ∪ ptr_span b"
  have va: "IS_VALID(64 word) s2 a" and vb: "IS_VALID(64 word) s2 b"
    using core.root_ptr_valid_ptr_valid[OF rva] core.root_ptr_valid_ptr_valid[OF rvb] by simp_all
  have da: "ptr_span a ∩ sfp s2 p = {}" and db: "ptr_span b ∩ sfp s2 p = {}" using lX by (auto simp: sloc_def)
  have cw: "clause_watches' p r a b ∙ s2 ⦃λres t. heap_typing t = heap_typing s2 ∧
       (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec_w2[OF rep2 wf va vb da db dab]])
  show "(do { ret'_Bool'1 ← clause_watches' p r a b;
              condition (λs. ret'_Bool'1 = 0) (return 0)
                (do { guard (λs. IS_VALID(MsSolver_C) s p);
                      clause ← gets_the (ms_arena_get_const' (sar p) r);
                      lists ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s p)));
                      finally (do { condition (λs. st ≠ 0) (strict_blk p r lists a b) (lazy_blk p lists a b);
                                    guard (λs. IS_VALID(MsClause_C) s clause);
                                    liftE (ctr_blk p clause);
                                    throw 1 }) }) })
        ∙ s2 ⦃λrv t. sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r st p rv t⦄"
  proof (cases "cwt_ok cs r")
    case False
    have cw0: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 0 ∧ sstep s2 p ?X t ∧
         (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r st p (Result 0) t⦄"
    proof (rule runs_to_weaken[OF cw])
      fix res t
      assume P: "heap_typing t = heap_typing s2 ∧ (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)"
      have st: "sstep s2 p ?X t"
        by (rule sstepI[where B="{}", of "ptr_span p ∪ ptr_span a ∪ ptr_span b"])
           (use P False span_sfp[of p s2] in ‹auto simp: sfresh_def›)
      show "res = Result 0 ∧ sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r st p (Result 0) t"
        using P False st by (simp add: det_post_def)
    qed
    show ?thesis
      supply runs_to_weaken[OF cw0, runs_to_vcg]
      by runs_to_vcg auto
  next
    case ok: True
    let ?L = "clits cs r"
    define A where "A = nat (lit_neg (?L ! 0))"
    define B where "B = nat (lit_neg (?L ! 1))"
    define s3 where "s3 = cwt_post s2 r a b cs"
    have okd: "¬ failed cs" "r ∈ arefs (ar cs)" "2 ≤ length ?L" "0 ≤ ?L ! 0" "0 ≤ ?L ! 1"
        "A < length (cst.wl cs)" "B < length (cst.wl cs)"
      using ok by (simp_all add: cwt_ok_def A_def B_def)
    have cw1: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 1 ∧ t = s3⦄"
      by (rule runs_to_weaken[OF cw]) (use ok in ‹simp add: s3_def›)
    have f3: "lframe ?X s2 s3" unfolding s3_def cwt_post_def by (rule lframe_heap_w64_upd2) simp
    have dX: "?X ∩ sfp s2 p = {}" using da db by blast
    have rep3: "solver_rep s3 p cs" and sf3: "sfp s3 p = sfp s2 p" using solver_rep_frame[OF rep2 f3 dX] by simp_all
    have ty3: "heap_typing s3 = heap_typing s2" by (simp add: s3_def cwt_post_def)
    have st3: "sstep s2 p ?X s3" by (rule sstepI[OF f3, where B="{}"]) (use sf3 in ‹auto simp: sfresh_def›)
    have ab: "a ≠ b" using ptr_span_disj_neq dab by blast
    have ha: "heap_w64 s3 a = of_nat A" and hb: "heap_w64 s3 b = of_nat B"
      using ab by (simp_all add: s3_def cwt_post_def A_def B_def)
    have va3: "IS_VALID(64 word) s3 a" and vb3: "IS_VALID(64 word) s3 b" using va vb ty3 by simp_all
    have ty3X: "∀x∈?X. heap_typing s3 x = heap_typing s2 x" using ty3 by simp
    have lX3: "sloc s3 p ?X" using lX ty3 sf3 by (simp add: sloc_def)
    have lb3: "sloc s3 p (ptr_span b)" using lX3 by (simp add: sloc_def)
    have l01: "0 < length (c_lits (cl cs r))" "1 < length (c_lits (cl cs r))" using okd(3) unfolding clits_def by linarith+
    note CC = clause_cells(4)[OF clause_ptr_w2(1)[OF rep3 wf okd(2)]]
    have xA: "A < 2147483648" using lit_neg_range[OF okd(4)] CC[OF l01(1)] by (simp add: A_def clits_def nat_less_iff)
    have xB: "B < 2147483648" using lit_neg_range[OF okd(5)] CC[OF l01(2)] by (simp add: B_def clits_def nat_less_iff)
    have fin: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x)" if "sstep s3 p {} u" for u
      using lstep_trans[OF st3 ty3X that lX] by simp
    have G3: "ms_arena_get_const' (sar p) r s3 = Some (cpt s3 (sar p) (ar cs) r)"
      using clause_get_w2(1)[OF rep3 wf, of r] okd(2) by simp
    show ?thesis
      supply runs_to_weaken[OF cw1, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all add: solver_rep_valid[OF rep3] G3)
      apply runs_to_vcg
      subgoal premises S
        apply (rule runs_to_weaken[OF strict_blk_spec[OF rep3 okd(6) okd(7) refl ha hb va3 vb3 lb3]])
        subgoal premises P for res u
        proof (cases "dstrict_ok cs r")
          case True
          let ?c1 = "cs⦇cst.wl := wl_rm B r (wl_rm A r (cst.wl cs))⦈"
          have T': "wfind r (fst (cst.wl cs ! A)) < length (fst (cst.wl cs ! A)) ∧
              wfind r (fst (wl_rm A r (cst.wl cs) ! B)) < length (fst (wl_rm A r (cst.wl cs) ! B))"
            using True by (simp add: dstrict_ok_def A_def B_def Let_def)
          have Ru: "solver_rep u p ?c1" and stu: "sstep s3 p {} u" and wu: "wfr p s3 u" and ru: "res = Result ()"
            using P T' by simp_all
          have c3: "cpt s3 (sar p) (ar cs) r = cpt u (sar p) (ar ?c1) r"
            using wu by (simp add: wfr_def cpt_def)
          have wf1: "arena_wf' (ar ?c1)" and r1: "r ∈ arefs (ar ?c1)" using wf okd(2) by simp_all
          note CB = ctr_blk_spec_w2[OF Ru wf1 r1 c3]
          have eqe: "?c1⦇ctr := det_ctr ?c1 r⦈ = detach_strict_eff cs r"
            by (simp add: detach_strict_eff_def det_ctr_def A_def B_def Let_def clits_def cl_def)
          show ?thesis
            apply (simp add: ru)
            apply runs_to_vcg
             apply (rule CB(1))
            apply (rule runs_to_weaken[OF CB(2)])
            apply clarsimp
            apply runs_to_vcg
            using S ok True fin[OF sstep_trans[OF stu]] eqe by (auto simp: det_post_def)
        next
          case False
          have F': "¬ (wfind r (fst (cst.wl cs ! A)) < length (fst (cst.wl cs ! A)) ∧
              wfind r (fst (wl_rm A r (cst.wl cs) ! B)) < length (fst (wl_rm A r (cst.wl cs) ! B)))"
            using False by (simp add: dstrict_ok_def A_def B_def Let_def)
          show ?thesis using P S ok False F' fin by (auto simp: det_post_def)
        qed
        done
      subgoal premises S
        apply (rule runs_to_weaken[OF lazy_blk_spec[OF rep3 okd(6) okd(7) xA xB refl ha hb va3 vb3 lX3]])
        subgoal premises P for res u
        proof (cases "res = Result ()")
          case True
          let ?c1 = "mark_dirty B (mark_dirty A cs)"
          have Ru: "solver_rep u p ?c1" and stu: "sstep s3 p {} u" and wu: "wfr p s3 u" and ru: "res = Result ()"
            using P True by simp_all
          have c3: "cpt s3 (sar p) (ar cs) r = cpt u (sar p) (ar ?c1) r"
            using wu by (simp add: wfr_def cpt_def)
          have wf1: "arena_wf' (ar ?c1)" and r1: "r ∈ arefs (ar ?c1)" using wf okd(2) by simp_all
          note CB = ctr_blk_spec_w2[OF Ru wf1 r1 c3]
          have eqe: "?c1⦇ctr := det_ctr ?c1 r⦈ = detach_eff cs r"
            by (simp add: detach_eff_alt A_def B_def det_ctr_def)
          show ?thesis
            apply (simp add: ru)
            apply runs_to_vcg
             apply (rule CB(1))
            apply (rule runs_to_weaken[OF CB(2)])
            apply clarsimp
            apply runs_to_vcg
            using S ok fin[OF sstep_trans[OF stu]] eqe by (auto simp: det_post_def)
        next
          case False
          show ?thesis using P S ok False fin by (auto simp: det_post_def)
        qed
        done
      done
  qed
qed

text ‹Copy of ‹ms_solver_locked'_spec› (BCP3.thy:1045).›
lemma ms_solver_locked'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and lr: "length (rsn cs) = nv cs"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_locked' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ lk_post cs r p out res t⦄"
proof -
  note G = clause_get_w2(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have dead: "sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
              lk_post cs r p out (Result 0) t"
    if "¬ lk_ok cs r" "Dead t p" "sfp t p = sfp s p" "lframe (ptr_span p) s t" for t
  proof -
    have "sstep s p (ptr_span out) t"
      by (rule sstepI[where B="{}", OF that(4)]) (use that(3) span_sfp[of p s] in ‹auto simp: sfresh_def›)
    moreover have "∀x∈ptr_span out. heap_typing t x = heap_typing s x"
      using lframe_typing_out[OF that(4)] lo span_sfp[of p s] by (auto simp: sloc_def)
    ultimately show ?thesis using that by (simp add: lk_post_def)
  qed
  have fl: "solver_fail' p ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ lk_post cs r p out res t⦄" if "¬ lk_ok cs r"
    by (rule solver_fail'_vcg0[OF rep]) (rule dead[OF that])
  show ?thesis
  proof (cases "failed cs ∨ r ∉ arefs (ar cs)")
    case True
    have nok: "¬ lk_ok cs r" using True by (auto simp: lk_ok_def)
    show ?thesis
    proof (cases "r ∈ arefs (ar cs)")
      case rin: True
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using True rin fr fl[OF nok] by simp_all
    next
      case rn: False
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rn)
        apply runs_to_vcg
        using fl[OF nok] by simp_all
    qed
  next
    case False
    then have nf: "¬ failed cs" and rin: "r ∈ arefs (ar cs)" by auto
    note C = clause_ptr_w2[OF rep wf rin] and CC = clause_cells[OF clause_ptr_w2(1)[OF rep wf rin]]
    let ?c = "cpt s (sar p) (ar cs) r"
    have szL: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c))) = length (clits cs r)"
      using CC(1) by (simp add: clits_def)
    have sz0: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c)) = 0) = (clits cs r = [])"
      using szL by (metis length_0_conv unat_eq_zero)
    show ?thesis
    proof (cases "clits cs r = []")
      case True
      have nok: "¬ lk_ok cs r" using True by (auto simp: lk_ok_def)
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using True fr nf C(2,3) sz0 fl[OF nok] by simp_all
    next
      case ne: False
      have l0: "0 < length (c_lits (cl cs r))" using ne by (simp add: clits_def)
      have rg: "- 2147483648 ≤ clits cs r ! 0" "clits cs r ! 0 ≤ 2147483647" using CC(4)[OF l0] by (simp_all add: clits_def)
      have x0: "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))) = clits cs r ! 0"
        using CC(3)[OF l0] sint_woi[OF rg] by (simp add: clits_def)
      have vx: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))"
        using CC(2)[OF l0] by simp
      have lf: "lit_of (ms_lit_from_int' (clits cs r ! 0)) = clits cs r ! 0" by (rule ms_lit_from_int'_spec[OF rg])
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin nf fr C(2,3) sz0 ne x0 vx)
        apply runs_to_vcg
        apply (simp_all add: vs G rin nf fr C(2,3) sz0 ne x0 vx)
        apply (rule runs_to_weaken[OF lk_tail_spec[OF rep lr vo lo]])
        using lf nf rin ne by (simp add: lk_post_def lk_ok_def lk_val_def)
    qed
  qed
qed

text ‹Copy of ‹sat_alloc_spec› (BCP3.thy:1202).›
lemma sat_alloc_spec_w2:
  assumes rep: "solver_rep u p cs" and wf: "arena_wf' (ar cs)" and rin: "r ∈ arefs (ar cs)"
    and c: "c = cpt u (sar p) (ar cs) r" and k: "unat i < length (clits cs r)"
    and vo: "IS_VALID(8 word) u out" and lo: "sloc u p (ptr_span out)"
  defines "l ≡ clits cs r ! unat i"
  shows "sat_alloc p c out i ∙ u ⦃λres t. sstep u p (ptr_span out) t ∧
     (if ¬ (¬ failed cs ∧ 0 ≤ l ∧ lit_var l < nv cs) then res = Exn 0 ∧ Dead t p
      else if lbool_eq (lit_value (ass cs) l) 0 then res = Exn 1 ∧ solver_rep t p cs ∧ heap_w8 t out = 1
      else res = Result () ∧ solver_rep t p cs ∧ wfr p u t ∧ IS_VALID(8 word) t out ∧ sloc t p (ptr_span out))⦄"
proof -
  define vok where "vok ⟷ ¬ failed cs ∧ 0 ≤ l ∧ lit_var l < nv cs"
  define tr where "tr ⟷ lbool_eq (lit_value (ass cs) l) 0"
  let ?R = "λres t. if ¬ vok then res = Exn 0 ∧ Dead t p
      else if tr then res = Exn 1 ∧ solver_rep t p cs ∧ heap_w8 t out = 1
      else res = Result () ∧ solver_rep t p cs ∧ wfr p u t ∧ IS_VALID(8 word) t out ∧ sloc t p (ptr_span out)"
  have dout: "ptr_span out ∩ sfp u p = {}" and nsf: "∀x∈ptr_span out. x ∉ stack_free (heap_typing u)"
    using lo by (auto simp: sloc_def)
  note C = clause_ptr_w2[OF rep wf rin, folded c] and CC = clause_cells[OF clause_ptr_w2(1)[OF rep wf rin, folded c]]
  have k': "unat i < length (c_lits (cl cs r))" using k by (simp add: clits_def)
  have rg: "- 2147483648 ≤ l" "l ≤ 2147483647" using CC(4)[OF k'] by (simp_all add: l_def clits_def)
  have main: "sat_alloc p c out i ∙ u ⦃λres t. sstep u p (ptr_span out) t ∧ ?R res t⦄"
    unfolding sat_alloc_def
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises A for d ptr vs
    proof -
      note sfa = stack_alloc_facts[OF A(1)]
      have dop: "ptr_span out ∩ ptr_span ptr = {}" using sfa(2) nsf by blast
      have Rst: "?R res (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
        if "?R res t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
        for res t
      proof -
        let ?t = "heap_MsLbool_C.stack_ptr_release 1 ptr t"
        have w8: "heap_w8 ?t out = heap_w8 t out"
          using that(3) dop by (simp add: lframe_def heaps_agree_def Int_commute)
        have vo': "IS_VALID(8 word) ?t out = IS_VALID(8 word) t out"
          using lframe_valid[OF that(3), of out] dop by blast
        have wf': "wfr p t ?t"
          by (rule wfr_lframe2[OF that(3)]) (use that(2) span_sfp[of p t] swl_span[of p] sar_span[of p] in blast)+
        show ?thesis
        proof (cases "vok ∧ ¬ tr")
          case True
          have rt: "solver_rep t p cs" and lt: "sloc t p (ptr_span out)" using that(1) True by simp_all
          have e: "sfp ?t p = sfp t p" using solver_rep_frame[OF rt that(3)] that(2) by blast
          have "sloc ?t p (ptr_span out)" by (rule sloc_lframe[OF lt that(3) _ e]) (use dop in blast)
          then show ?thesis
            using that(1) True solver_rep_frame[OF rt that(3)] that(2) vo' wfr_trans[OF _ wf'] by auto
        next
          case False
          then show ?thesis
            using that w8 solver_rep_frame[of t p cs "ptr_span ptr"] Dead_frame[of t p "ptr_span ptr"]
            by (auto split: if_splits)
        qed
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF lbool_stack_wrapY[OF rep A(1), where Y="ptr_span out" and R="?R"]])
          defer
          apply (erule (2) Rst)
         apply blast
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp u p" and v1: "IS_VALID(MsLbool_C) s1 ptr"
            and loc: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) u s1"
            and sb: "ptr_span ptr ⊆ stack_free (heap_typing u)" using P by simp_all
          have dj1: "ptr_span ptr ∩ sfp s1 p = {}" using loc by (auto simp: sloc_def)
          have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1] dop vo by blast
          have do1: "ptr_span out ∩ sfp s1 p = {}" using dout sf1 by simp
          have ar1: "heap_MsArena_C s1 (sar p) = heap_MsArena_C u (sar p)"
            by (rule heap_MsArena_C_lframe[OF f1]) (use sb span_sfp[of p u] sar_span[of p] solver_rep_stack_disj[OF rep] in blast)
          have c1: "c = cpt s1 (sar p) (ar cs) r" using ar1 c by (simp add: cpt_def)
          note CC1 = clause_cells[OF clause_ptr_w2(1)[OF r1 wf rin, folded c1]]
          have rd: "IS_VALID(32 word) s1 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s1 c)) +⇩p uint i))"
                   "sint (heap_w32 s1 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s1 c)) +⇩p uint i))) = l"
            using CC1(2)[OF k'] CC1(3)[OF k'] sint_woi[OF rg] unfolding uint_nat by (simp_all add: l_def clits_def)
          have lf: "lit_of (ms_lit_from_int' l) = l" by (rule ms_lit_from_int'_spec[OF rg])
          note val' = ms_solver_value'_spec[OF r1, of "ms_lit_from_int' l" ptr]
          have spd: "ptr_span (swl p) ∩ ptr_span ptr = {}" "ptr_span (sar p) ∩ ptr_span ptr = {}"
            using sb span_sfp[of p u] swl_span[of p] sar_span[of p] solver_rep_stack_disj[OF rep] by blast+
          show ?thesis
          proof (cases vok)
            case False
            have vs: "ms_solver_value' p (ms_lit_from_int' l) ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
              by (rule runs_to_weaken[OF val']) (use False lf in ‹auto simp: vok_def split: if_splits›)
            have fl1: "solver_fail' p ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span out) t ∧
                 (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c. solver_rep t p c) ∧ r = Result 0 ∧ Dead t p⦄"
              by (rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])
                 (auto intro: sstep_mono)
            show ?thesis
              apply runs_to_vcg
              apply (simp_all add: rd)
              apply (rule runs_to_weaken[OF vs])
              apply simp
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF fl1])
              using False by simp
          next
            case True
            have nn: "0 ≤ lit_of (ms_lit_from_int' l)" "¬ failed cs" "lit_var (lit_of (ms_lit_from_int' l)) < nv cs"
              using True lf by (auto simp: vok_def)
            let ?v0 = "lit_value (ass cs) l"
            define s2 where "s2 = heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) s1"
            have vs: "ms_solver_value' p (ms_lit_from_int' l) ptr ∙ s1 ⦃λr t. r = Result 1 ∧ t = s2⦄"
              by (rule runs_to_weaken[OF val']) (use nn v1 lf in ‹auto simp: s2_def›)
            have f12: "lframe (ptr_span ptr) s1 s2"
              unfolding s2_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ ptr] by auto
            have r2: "solver_rep s2 p cs" and sf2: "sfp s2 p = sfp s1 p" using solver_rep_frame[OF r1 f12 dj1] by simp_all
            have f02: "lframe (ptr_span ptr) u s2" using lframe_trans[OF f1 f12] by simp
            have vo2: "IS_VALID(8 word) s2 out" using lframe_valid[OF f02, of out] dop vo by blast
            have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 0) = (if tr then 1 else 0)"
              by (simp add: ms_lbool_equal'_spec tr_def)
            show ?thesis
            proof (cases tr)
              case trT: True
              define s3 where "s3 = heap_w8_update (λh. h(out := 1)) s2"
              have f23: "lframe (ptr_span out) s2 s3" unfolding s3_def by (rule lframe_heap_w8_upd0) simp
              have r3: "solver_rep s3 p cs" and sf3: "sfp s3 p = sfp s2 p"
                using solver_rep_frame[OF r2 f23] do1 sf2 by simp_all
              have st3: "sstep s1 p (ptr_span ptr ∪ ptr_span out) s3"
                by (rule sstepI[where B="{}", OF lframe_trans[OF f12 f23]]) (use sf3 sf2 in ‹auto simp: sfresh_def›)
              show ?thesis
                apply runs_to_vcg
                apply (simp_all add: rd)
                apply (rule runs_to_weaken[OF vs])
                apply simp
                apply runs_to_vcg
                using vo2 True trT r3 st3 eqv by (simp_all add: s2_def s3_def) blast+
            next
              case trF: False
              have st2: "sstep s1 p (ptr_span ptr ∪ ptr_span out) s2"
                by (rule sstepI[where B="{}", OF f12]) (use sf2 in ‹auto simp: sfresh_def›)
              have w2: "wfr p u s2" by (rule wfr_lframe2[OF f02 spd(1) spd(2)])
              have l2: "sloc s2 p (ptr_span out)"
                using sloc_after_stack[OF lo f02 _ sb] sf2 sf1 by simp
              show ?thesis
                apply runs_to_vcg
                apply (simp_all add: rd)
                apply (rule runs_to_weaken[OF vs])
                apply simp
                apply runs_to_vcg
                using vo2 True trF r2 st2 w2 l2 eqv by (simp_all add: s2_def) blast+
            qed
          qed
        qed
        done
    qed
    done
  show ?thesis using main unfolding vok_def tr_def .
qed

text ‹Copy of ‹ms_solver_satisfied'_spec› (BCP3.thy:1398).›
lemma ms_solver_satisfied'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_satisfied' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ sat_post cs r p out res t⦄"
proof -
  note G = clause_get_w2(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have fl: "solver_fail' p ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ sat_post cs r p out res t⦄"
    if "failed cs ∨ r ∉ arefs (ar cs)"
  proof (rule solver_fail'_vcg0[OF rep])
    fix t assume d: "Dead t p" "sfp t p = sfp s p" "lframe (ptr_span p) s t"
    have "sstep s p (ptr_span out) t"
      by (rule sstepI[where B="{}", OF d(3)]) (use d(2) span_sfp[of p s] in ‹auto simp: sfresh_def›)
    then show "sstep s p (ptr_span out) t ∧ sat_post cs r p out (Result 0) t"
      using that d(1) by (auto simp: sat_post_def)
  qed
  show ?thesis
  proof (cases "failed cs ∨ r ∉ arefs (ar cs)")
    case True
    show ?thesis
    proof (cases "r ∈ arefs (ar cs)")
      case rin: True
      show ?thesis
        unfolding sat_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using True rin fr fl[OF True] by simp_all
    next
      case rn: False
      show ?thesis
        unfolding sat_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rn)
        apply runs_to_vcg
        using fl[OF True] by simp_all
    qed
  next
    case False
    then have nf: "¬ failed cs" and rin: "r ∈ arefs (ar cs)" by auto
    note C = clause_ptr_w2[OF rep wf rin]
    let ?c = "cpt s (sar p) (ar cs) r"
    let ?L = "clits cs r"
    define SI where "SI = (λra t. sstep s p (ptr_span out) t ∧
       (∀i::64 word. ra = Result i ⟶ unat i ≤ length ?L ∧ (∀k<unat i. ok_lit cs (?L ! k)) ∧ solver_rep t p cs ∧
          wfr p s t ∧ IS_VALID(8 word) t out ∧ sloc t p (ptr_span out)) ∧
       (∀e::8 word. ra = Exn e ⟶ (e = 0 ∧ Dead t p ∧ sat_scan cs ?L = None) ∨
          (e = 1 ∧ solver_rep t p cs ∧ heap_w8 t out = 1 ∧ sat_scan cs ?L = Some True)))"
    show ?thesis
      unfolding sat_unf
      apply runs_to_vcg
      apply (simp_all add: vs G rin nf fr C(2,3))
      apply runs_to_vcg
        subgoal using fr nf by simp
       subgoal by (rule C(3))
      apply (rule runs_to_whileLoop_exn'[where I="SI" and R="measure (λ(i, t). length ?L - unat i)"])
          subgoal premises P for i u
          proof -
            have I: "unat i ≤ length ?L" "∀k<unat i. ok_lit cs (?L ! k)" "solver_rep u p cs" "sstep s p (ptr_span out) u"
              "wfr p s u" "IS_VALID(8 word) u out" "sloc u p (ptr_span out)"
              using P by (simp_all add: SI_def)
            have cu: "cpt s (sar p) (ar cs) r = cpt u (sar p) (ar cs) r" using I(5) by (simp add: wfr_def cpt_def)
            have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u (cpt s (sar p) (ar cs) r)))) = length ?L"
              using clause_cells(1)[OF clause_ptr_w2(1)[OF I(3) wf rin]] cu by (simp add: clits_def)
            have k: "unat i < length ?L" using P sz by (simp add: word_less_nat_alt)
            note SA = sat_alloc_spec_w2[OF I(3) wf rin cu k I(6) I(7)]
            have st: "sstep s p (ptr_span out) t" if "sstep u p (ptr_span out) t" for t
              by (rule sstep_trans_sloc[OF I(4) that subset_refl I(7)])
            have dr: "drop (unat i) ?L = ?L ! unat i # drop (Suc (unat i)) ?L" using k by (simp add: Cons_nth_drop_Suc)
            have sc: "sat_scan cs ?L = sat_scan cs (?L ! unat i # drop (Suc (unat i)) ?L)"
              using sat_scan_drop[of "unat i" ?L cs] I(1,2) dr by (simp add: ok_lit_def)
            have i1: "unat (i + 1) = Suc (unat i)"
              using unat_suc_64[OF k, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u (cpt s (sar p) (ar cs) r)))"] sz by simp
            show ?thesis
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF SA])
              subgoal premises Q for ra t
              proof -
                let ?l = "?L ! unat i"
                have stt: "sstep s p (ptr_span out) t" using Q st by blast
                show ?thesis
                proof (cases "0 ≤ ?l ∧ lit_var ?l < nv cs")
                  case False
                  have "sat_scan cs ?L = None" using sc False by simp
                  then show ?thesis using Q nf False stt by (simp add: SI_def)
                next
                  case vl: True
                  show ?thesis
                  proof (cases "lbool_eq (lit_value (ass cs) ?l) 0")
                    case True
                    have "sat_scan cs ?L = Some True" using sc vl True by simp
                    then show ?thesis using Q nf vl True stt by (simp add: SI_def)
                  next
                    case False
                    have okl: "ok_lit cs ?l" using vl False by (simp add: ok_lit_def)
                    have pre: "∀k<Suc (unat i). ok_lit cs (?L ! k)" using I(2) okl less_Suc_eq by auto
                    have R': "ra = Result ()" "solver_rep t p cs" "wfr p u t" "IS_VALID(8 word) t out" "sloc t p (ptr_span out)"
                      using Q nf vl False by simp_all
                    show ?thesis
                      using R' pre stt k i1 wfr_trans[OF I(5) R'(3)] by (simp add: SI_def)
                  qed
                qed
              qed
              done
          qed
          subgoal premises P for a u
          proof -
            have I: "unat a ≤ length ?L" "∀k<unat a. ok_lit cs (?L ! k)" "solver_rep u p cs" "sstep s p (ptr_span out) u"
              "wfr p s u" "IS_VALID(8 word) u out" "sloc u p (ptr_span out)"
              using P by (simp_all add: SI_def)
            have cu: "cpt s (sar p) (ar cs) r = cpt u (sar p) (ar cs) r" using I(5) by (simp add: wfr_def cpt_def)
            have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u (cpt s (sar p) (ar cs) r)))) = length ?L"
              using clause_cells(1)[OF clause_ptr_w2(1)[OF I(3) wf rin]] cu by (simp add: clits_def)
            have an: "unat a = length ?L" using P I(1) sz by (simp add: word_less_nat_alt)
            have sc: "sat_scan cs ?L = Some False"
              using sat_scan_drop[of "unat a" ?L cs] I(2) an by (simp add: ok_lit_def)
            define t' where "t' = heap_w8_update (λh. h(out := 0)) u"
            have f: "lframe (ptr_span out) u t'" unfolding t'_def by (rule lframe_heap_w8_upd0) simp
            have dj: "ptr_span out ∩ sfp u p = {}" using I(7) by (auto simp: sloc_def)
            have rt: "solver_rep t' p cs" and sft: "sfp t' p = sfp u p" using solver_rep_frame[OF I(3) f dj] by simp_all
            have st: "sstep u p (ptr_span out) t'" by (rule sstepI[where B="{}", OF f]) (use sft in ‹auto simp: sfresh_def›)
            have st': "sstep s p (ptr_span out) t'" by (rule sstep_trans_sloc[OF I(4) st subset_refl I(7)])
            show ?thesis
              apply simp
              apply runs_to_vcg
              using I(6) rt st' sc nf rin by (simp_all add: t'_def sat_post_def)
          qed
         subgoal premises P for a u
           using P nf rin by (auto simp: SI_def sat_post_def)
        subgoal by simp
       subgoal using rep vo lo by (simp add: SI_def)
      done
  qed
qed


section ‹Strengthening preserves ‹arena_wf'››

text ‹SR1: replacing the clause of a slot by its strengthened clause keeps
  the slot's ‹s_aw› and shrinks ‹csize›; the wasted counter is unchanged.
  This is where ‹arena_wf› (‹s_aw = csize›) fails and ‹arena_wf'› holds.
  SR4: the slot may be freed (size-2 branch of ‹ms_simp_strengthen_clause›);
  then the freed ‹csize› sum shrinks and stays below the wasted counter.›
lemma arena_wf'_strengthen_any:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A"
    and pos: "∀x∈set (c_lits (aclause A r)). 0 ≤ x"
  shows "arena_wf' (aupd A r (λS. S⦇s_cl := str_cl (aclause A r) l⦈))"
proof -
  let ?cv = "str_cl (aclause A r) l"
  let ?f = "λS::aslot. S⦇s_cl := ?cv⦈"
  let ?A = "aupd A r ?f" and ?j = "aidx A r"
  have j: "?j < length (a_slots A)" using aidx_props_w2(1)[OF wf r] .
  have sl: "a_slots ?A = (a_slots A)[?j := ?f (a_slots A ! ?j)]" by (simp add: aupd_def)
  have len: "length (a_slots ?A) = length (a_slots A)" by (simp add: sl)
  have maw: "map s_aw (a_slots ?A) = map s_aw (a_slots A)" by (rule aupd_map) simp
  have take: "sum_list (map s_aw (take k (a_slots ?A))) = sum_list (map s_aw (take k (a_slots A)))" for k
    by (metis maw take_map)
  have nth: "a_slots ?A ! k = (if k = ?j then ?f (a_slots A ! ?j) else a_slots A ! k)"
    if "k < length (a_slots A)" for k using that j sl by simp
  have cvj: "s_cl (a_slots A ! ?j) = aclause A r" by (simp add: aclause_def)
  have lcv: "length (c_lits ?cv) ≤ length (c_lits (aclause A r))" by (simp add: length_remove1)
  have csz: "csize ?cv ≤ csize (aclause A r)" using lcv by (simp add: csize_def)
  have set: "set (a_slots ?A) ⊆ insert (?f (a_slots A ! ?j)) (set (a_slots A))"
    using sl by (metis set_update_subset_insert)
  have mem: "a_slots A ! ?j ∈ set (a_slots A)" using j by simp
  have W: "∀k<length (a_slots A). unat (s_ref (a_slots A ! k)) = sum_list (map s_aw (take k (a_slots A))) ∧
              csize (s_cl (a_slots A ! k)) ≤ s_aw (a_slots A ! k)"
    "a_words A = sum_list (map s_aw (a_slots A))" "a_words A ≤ 2^32 - 1"
    "a_wasted A ≤ a_words A"
    "∀s∈set (a_slots A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)"
    "∀s∈set (a_slots A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
    "∀s∈set (a_slots A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
        c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    using wf unfolding arena_wf'_def by blast+
  have WW: "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A))) ≤ a_wasted A"
    "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots A)))"
    using wf unfolding arena_wf'_def by blast+
  have A1: "∀k<length (a_slots ?A). unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
              csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
  proof (intro allI impI)
    fix k assume "k < length (a_slots ?A)"
    then have k: "k < length (a_slots A)" using len by simp
    have o: "unat (s_ref (a_slots A ! k)) = sum_list (map s_aw (take k (a_slots A)))"
      "csize (s_cl (a_slots A ! k)) ≤ s_aw (a_slots A ! k)" using W(1) k by simp_all
    show "unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
          csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
    proof (cases "k = ?j")
      case True
      have "csize ?cv ≤ s_aw (a_slots A ! k)" using o(2) csz cvj True by simp
      then show ?thesis using o(1) nth[OF k] take[of k] True by simp
    next
      case False then show ?thesis using o nth[OF k] take[of k] by simp
    qed
  qed
  have wst1: "sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots ?A))) ≤ a_wasted A"
    using sum_filter_upd_le[of ?j "a_slots A" s_freed "?f (a_slots A ! ?j)" "csize ∘ s_cl"] j csz cvj WW(1)
    unfolding sl by simp
  have wst2: "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots ?A)))"
    using sum_filter_upd_eq[of ?j "a_slots A" s_freed "?f (a_slots A ! ?j)" s_aw] j WW(2)
    unfolding sl by simp
  have fj: "s_cl (?f (a_slots A ! ?j)) = ?cv" by simp
  have xt: "∀s∈set (a_slots ?A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield A)"
    proof
      assume "s = ?f (a_slots A ! ?j)"
      moreover have "c_xtra (aclause A r) = (c_learnt (aclause A r) ∨ a_xfield A)" using W(5) mem cvj by metis
      ultimately show ?thesis by simp
    qed (use W(5) in blast)
  qed
  have ml: "∀s∈set (a_slots ?A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
    proof
      assume "s = ?f (a_slots A ! ?j)"
      moreover have "length (c_lits (aclause A r)) ≤ ms_clause_max_lits" using W(6) mem cvj by metis
      ultimately show ?thesis using lcv by simp
    qed (use W(6) in blast)
  qed
  have ab: "∀s∈set (a_slots ?A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    proof
      assume "s = ?f (a_slots A ! ?j)"
      then have "s_cl s = ?cv" by simp
      then show ?thesis using str_cl_props(3)[OF pos, of l] by simp
    qed (use W(7) in blast)
  qed
  have ws: "a_words A = sum_list (map s_aw (a_slots ?A))" using W(2) maw by simp
  show ?thesis unfolding arena_wf'_def aupd_sel
    by (intro conjI; (rule A1 xt ml ab ws wst1 wst2 W(3) W(4))?)
qed

lemma arena_wf'_strengthen:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A" and nf: "¬ s_freed (a_slots A ! aidx A r)"
    and pos: "∀x∈set (c_lits (aclause A r)). 0 ≤ x"
  shows "arena_wf' (aupd A r (λS. S⦇s_cl := str_cl (aclause A r) l⦈))"
  by (rule arena_wf'_strengthen_any[OF wf r pos])

text ‹Copy of ‹ms_clause_strengthen'_arena› (Clause_Subsume.thy:1015) under
  ‹arena_wf'›; with ‹arena_wf'_strengthen› the post-arena is again ‹arena_wf'›.›
corollary ms_clause_strengthen'_arena_w2:
  assumes rep: "arena_rep s a A" and wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "ms_clause_strengthen' (cpt s a A r) p ∙ s ⦃λres t.
    if lit_of p ∉ set (c_lits (aclause A r)) ∨ ¬ c_xtra (aclause A r) ∨ c_learnt (aclause A r)
    then res = Result 0 ∧ t = s
    else res = Result (if calc_ok (remove1 (lit_of p) (c_lits (aclause A r))) then 1 else 0) ∧
         arena_rep t a (aupd A r (λS. S⦇s_cl := str_cl (aclause A r) (lit_of p)⦈)) ∧
         arena_fp t a = arena_fp s a ∧ lframe (arena_fp s a) s t ∧
         heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s⦄"
proof -
  note cr = arena_rep_cpt_w2[OF rep wf r]
  have j: "aidx A r < length (a_slots A)" by (rule aidx_props_w2(1)[OF wf r])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_clause_strengthen'_spec'[OF cr(1)]])
    subgoal premises P for res t
    proof (cases "lit_of p ∉ set (c_lits (aclause A r)) ∨ ¬ c_xtra (aclause A r) ∨ c_learnt (aclause A r)")
      case True then show ?thesis using P by simp
    next
      case False
      let ?cv = "str_cl (aclause A r) (lit_of p)"
      have Q: "res = Result (if calc_ok (remove1 (lit_of p) (c_lits (aclause A r))) then 1 else 0)"
        "clause_rep t (cpt s a A r) ?cv" "cl_frame s t (cpt s a A r)" using P False by simp_all
      have AR: "arena_rep t a (A⦇a_slots := (a_slots A)[aidx A r := (a_slots A ! aidx A r)⦇s_cl := ?cv⦈]⦈) ∧
                arena_fp t a = arena_fp s a"
        by (rule arena_rep_clause_change[OF rep j]) (use Q in ‹simp_all add: cpt_def›)
      have up: "A⦇a_slots := (a_slots A)[aidx A r := (a_slots A ! aidx A r)⦇s_cl := ?cv⦈]⦈ =
                aupd A r (λS. S⦇s_cl := ?cv⦈)" by (simp add: aupd_def)
      have fr: "lframe (arena_fp s a) s t"
        using lframe_mono[OF _ cr(2)] Q(3) by (simp add: cl_frame_def)
      show ?thesis using False Q AR up fr by (simp add: cl_frame_def)
    qed
    done
qed

end
