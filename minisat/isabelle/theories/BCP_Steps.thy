(* Pure (heap-free) effects of clause attachment, detachment, removal,
   watch cleaning and unit propagation (c/minisat_bcp.c) on the record cst,
   with the preservation of solver_wf and the effect on the abstraction alpha
   (isabelle/INVARIANTS.md 3.3.4-3.3.11, 4.4 item 1).

   No AutoCorres theory is imported: the heap-level contracts of the C
   functions are proved later by refinement to the effects defined here. *)
theory BCP_Steps
  imports Implication_Graph Solver_State Assign_Steps "HOL-Library.Multiset"
begin

section ‹Local notions›

text ‹‹solver_wf› without the two-watched-literal conjunct W7.›
definition solver_wf_m7 :: "cst ⇒ bool" where
  "solver_wf_m7 cs ⟷
     W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 cs ∧ W5 cs ∧ W6 cs ∧ W8 cs ∧ W9 cs ∧ W10 cs ∧ W11 cs"

lemma solver_wf_m7_iff: "solver_wf cs ⟷ solver_wf_m7 cs ∧ W7 cs"
  by (auto simp: solver_wf_def solver_wf_m7_def)

lemma solver_wf_m7D:
  assumes "solver_wf_m7 cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5 cs" "W6 cs" "W8 cs" "W9 cs" "W10 cs" "W11 cs"
  using assms by (simp_all add: solver_wf_m7_def)

text ‹Conflict mode (INVARIANTS.md 2.3): the state after ‹propagate›
  reported the conflict clause ‹cr› while processing trail position ‹qc›.›
definition CM :: "cst ⇒ 32 word ⇒ nat ⇒ bool" where
  "CM cs cr qc ⟷
     solver_wf_m7 cs ∧ ok cs ∧ cr ∈ db_refs cs ∧ (∀l∈set (clits cs cr). false_lit cs l) ∧
     tlast cs ≤ qc ∧ qc < length (trail cs) ∧ lit_neg (trail cs ! qc) ∈ set (clits cs cr) ∧
     qh cs = length (trail cs) ∧ wl_inv qc cs"

section ‹Frame lemmas: which fields each conjunct reads›

lemma W0_cong:
  assumes "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs" "length (pol cs') = length (pol cs)"
    "dec cs' = dec cs" "length (seen cs') = length (seen cs)" "length (lvl cs') = length (lvl cs)"
    "length (rsn cs') = length (rsn cs)" "length (act cs') = length (act cs)" "length (hix cs') = length (hix cs)"
    "length (wl cs') = length (wl cs)" "tcap cs' = tcap cs" "tlim cs' = tlim cs" "dirties cs' = dirties cs"
  shows "W0 cs' = W0 cs"
  unfolding W0_def dl_def using assms by simp

lemma W1_cong: "trail cs' = trail cs ⟹ ass cs' = ass cs ⟹ nv cs' = nv cs ⟹ W1 cs' = W1 cs"
  by (simp add: W1_def)

lemma W2_cong: "trail cs' = trail cs ⟹ tlim cs' = tlim cs ⟹ lvl cs' = lvl cs ⟹ W2 cs' = W2 cs"
  by (simp add: W2_def dl_def level_at_def)

lemma W3_cong: "trail cs' = trail cs ⟹ tlim cs' = tlim cs ⟹ qh cs' = qh cs ⟹ W3 cs' = W3 cs"
  by (simp add: W3_def tlast_def)

lemma W4_cong:
  "trail cs' = trail cs ⟹ tlim cs' = tlim cs ⟹ lvl cs' = lvl cs ⟹ rsn cs' = rsn cs ⟹ ar cs' = ar cs ⟹
   cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹ W4 cs' = W4 cs"
  by (simp add: W4_def db_refs_def clits_def cl_def lv_def)

lemma bcp_W5_cong: "ar cs' = ar cs ⟹ cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹ nv cs' = nv cs ⟹ W5 cs' = W5 cs"
  by (simp add: W5_def db_refs_def clits_def cl_def)

lemma bcp_W6_cong:
  "wl cs' = wl cs ⟹ ar cs' = ar cs ⟹ cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹ nv cs' = nv cs ⟹
   dirties cs' = dirties cs ⟹ W6 cs' = W6 cs"
  by (simp add: W6_def db_refs_def clits_def cl_def)

lemma W8_cong: "hix cs' = hix cs ⟹ hp cs' = hp cs ⟹ ass cs' = ass cs ⟹ dec cs' = dec cs ⟹ nv cs' = nv cs ⟹
   W8 cs' = W8 cs"
  by (simp add: W8_def)

lemma bcp_W9_cong: "seen cs' = seen cs ⟹ nv cs' = nv cs ⟹ W9 cs' = W9 cs"
  by (simp add: W9_def)

lemma bcp_W10_cong: "ctr cs' = ctr cs ⟹ dec cs' = dec cs ⟹ nv cs' = nv cs ⟹ cls cs' = cls cs ⟹
   lrn cs' = lrn cs ⟹ ar cs' = ar cs ⟹ W10 cs' = W10 cs"
  by (simp add: W10_def clits_def cl_def)

lemma bcp_W11_cong: "hooks cs' = hooks cs ⟹ W11 cs' = W11 cs"
  by (simp add: W11_def)

lemma wl_inv_cong:
  "trail cs' = trail cs ⟹ lvl cs' = lvl cs ⟹ ar cs' = ar cs ⟹ cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹
   wl_inv Q cs' = wl_inv Q cs"
  by (simp add: wl_inv_def db_refs_def clits_def cl_def lv_def)

lemma W7_cong:
  "ok cs' = ok cs ⟹ qh cs' = qh cs ⟹ trail cs' = trail cs ⟹ lvl cs' = lvl cs ⟹ ar cs' = ar cs ⟹
   cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹ W7 cs' = W7 cs"
  using wl_inv_cong[of cs' cs "qh cs"] by (simp add: W7_def)

section ‹Literal indices›

lemma valid_lit_neg [simp]: "valid_lit n (lit_neg l) ⟷ valid_lit n l"
  by (simp add: valid_lit_def lit_ok_def[symmetric])

lemma valid_lit_idx:
  assumes "valid_lit n l"
  shows "nat l < 2 * n" "int (nat l) = l"
proof -
  have "0 ≤ l" "nat (l div 2) < n" using assms by (auto simp: valid_lit_def lit_var_def)
  then show "nat l < 2 * n" "int (nat l) = l" by linarith+
qed

lemma valid_lit_neg_idx:
  assumes "valid_lit n l"
  shows "nat (lit_neg l) < 2 * n" "int (nat (lit_neg l)) = lit_neg l"
  using valid_lit_idx[of n "lit_neg l"] assms by simp_all

lemma lit_neg_inj: "lit_neg a = lit_neg b ⟷ a = b"
  by (metis lit_neg_neg)

lemma nat_lit_neg_inj:
  assumes "valid_lit n a" "valid_lit n b"
  shows "nat (lit_neg a) = nat (lit_neg b) ⟷ a = b"
  using valid_lit_neg_idx(2)[OF assms(1)] valid_lit_neg_idx(2)[OF assms(2)]
  by (metis lit_neg_inj)

text ‹The two watched literals of a database clause differ.›
lemma W5_l01:
  assumes "W5 cs" "r ∈ db_refs cs"
  shows "clits cs r ! 0 ≠ clits cs r ! 1" "lit_var (clits cs r ! 0) ≠ lit_var (clits cs r ! 1)"
    "valid_lit (nv cs) (clits cs r ! 0)" "valid_lit (nv cs) (clits cs r ! 1)"
    "clits cs r ! 0 ∈ set (clits cs r)" "clits cs r ! 1 ∈ set (clits cs r)"
proof -
  have len: "2 ≤ length (clits cs r)" and d: "distinct (map lit_var (clits cs r))"
    and v: "∀l∈set (clits cs r). valid_lit (nv cs) l"
    using W5_clause[OF assms] by auto
  show m: "clits cs r ! 0 ∈ set (clits cs r)" "clits cs r ! 1 ∈ set (clits cs r)"
    using len by (auto intro!: nth_mem)
  show "lit_var (clits cs r ! 0) ≠ lit_var (clits cs r ! 1)"
  proof
    assume e: "lit_var (clits cs r ! 0) = lit_var (clits cs r ! 1)"
    have l0: "0 < length (clits cs r)" "1 < length (clits cs r)" using len by auto
    have "map lit_var (clits cs r) ! 0 = map lit_var (clits cs r) ! 1"
      using e l0 by (simp only: nth_map)
    then show False using nth_eq_iff_index_eq[OF d, of 0 1] l0 by (simp only: length_map)
  qed
  then show "clits cs r ! 0 ≠ clits cs r ! 1" by auto
  show "valid_lit (nv cs) (clits cs r ! 0)" "valid_lit (nv cs) (clits cs r ! 1)"
    using v m by auto
qed

section ‹Updating one arena slot›

text ‹Updating the slot of ‹r› with a function that keeps the reference.›
definition aupd :: "arena_abs ⇒ 32 word ⇒ (aslot ⇒ aslot) ⇒ arena_abs" where
  "aupd A r f = A⦇a_slots := (a_slots A)[aidx A r := f (a_slots A ! aidx A r)]⦈"

lemma aupd_sel [simp]:
  "a_words (aupd A r f) = a_words A" "a_wasted (aupd A r f) = a_wasted A"
  "a_xfield (aupd A r f) = a_xfield A"
  by (simp_all add: aupd_def)

lemma arena_wasted_upd [simp]:
  "aidx (A⦇a_wasted := w⦈) = aidx A" "arefs (A⦇a_wasted := w⦈) = arefs A"
  "aclause (A⦇a_wasted := w⦈) = aclause A" "alive (A⦇a_wasted := w⦈) = alive A"
  by (simp_all add: fun_eq_iff aidx_def arefs_def aclause_def alive_def)

lemma nth_update_beyond: "length xs ≤ k ⟹ xs[i := y] ! k = xs ! k"
proof (induction xs arbitrary: i k)
  case (Cons a xs) then show ?case by (cases i; cases k) auto
qed simp

lemma aidx_cong:
  assumes "map s_ref (a_slots A') = map s_ref (a_slots A)"
  shows "aidx A' r = aidx A r"
proof -
  have l: "length (a_slots A') = length (a_slots A)" using assms by (metis length_map)
  have "s_ref (a_slots A' ! j) = s_ref (a_slots A ! j)" if "j < length (a_slots A)" for j
    using assms that l by (metis nth_map)
  then show ?thesis unfolding aidx_def using l by metis
qed

lemma map_s_ref_aupd:
  assumes "⋀s. s_ref (f s) = s_ref s"
  shows "map s_ref (a_slots (aupd A r f)) = map s_ref (a_slots A)"
proof (cases "aidx A r < length (a_slots A)")
  case True
  then show ?thesis by (simp add: aupd_def map_update assms) (metis list_update_id nth_map True)
next
  case False then show ?thesis by (simp add: aupd_def not_less list_update_beyond)
qed

lemma aupd_props:
  assumes "⋀s. s_ref (f s) = s_ref s" "arena_wf A" "r ∈ arefs A"
  shows "aidx (aupd A r f) r' = aidx A r'" "arefs (aupd A r f) = arefs A"
    "a_slots (aupd A r f) ! aidx A r = f (a_slots A ! aidx A r)"
    "r' ∈ arefs A ⟹ r' ≠ r ⟹ a_slots (aupd A r f) ! aidx A r' = a_slots A ! aidx A r'"
    "length (a_slots (aupd A r f)) = length (a_slots A)"
proof -
  note m = map_s_ref_aupd[of f A r, OF assms(1)]
  show "aidx (aupd A r f) r' = aidx A r'" by (rule aidx_cong[OF m])
  show "arefs (aupd A r f) = arefs A" unfolding arefs_def by (metis m set_map)
  have i: "aidx A r < length (a_slots A)" using aidx_props[OF assms(2,3)] by simp
  then show "a_slots (aupd A r f) ! aidx A r = f (a_slots A ! aidx A r)" by (simp add: aupd_def)
  show "length (a_slots (aupd A r f)) = length (a_slots A)" by (simp add: aupd_def)
  assume r': "r' ∈ arefs A" "r' ≠ r"
  then have "aidx A r' ≠ aidx A r" using aidx_props[OF assms(2)] assms(3) by metis
  then show "a_slots (aupd A r f) ! aidx A r' = a_slots A ! aidx A r'" by (simp add: aupd_def)
qed

lemma aupd_map:
  assumes "⋀s. g (f s) = g s"
  shows "map g (a_slots (aupd A r f)) = map g (a_slots A)"
proof (cases "aidx A r < length (a_slots A)")
  case True
  then show ?thesis by (simp add: aupd_def map_update assms) (metis list_update_id nth_map True)
next
  case False then show ?thesis by (simp add: aupd_def not_less list_update_beyond)
qed

text ‹The wasted-word sum of ‹arena_wf› as a plain sum.›
definition sum_freed :: "aslot list ⇒ nat" where
  "sum_freed xs = sum_list (map (λs. if s_freed s then csize (s_cl s) else 0) xs)"

lemma sum_freed_filter: "sum_list (map (csize ∘ s_cl) (filter s_freed xs)) = sum_freed xs"
  by (induction xs) (auto simp: sum_freed_def)

lemma sum_list_update_nat:
  "i < length xs ⟹ sum_list (xs[i := y]) + xs ! i = sum_list xs + (y :: nat)"
proof (induction xs arbitrary: i)
  case (Cons a xs) then show ?case by (cases i) auto
qed simp

lemma sum_freed_le:
  "∀s∈set xs. s_aw s = csize (s_cl s) ⟹ sum_freed xs ≤ sum_list (map s_aw xs)"
  by (induction xs) (auto simp: sum_freed_def)

text ‹‹arena_wf› after updating one slot without changing its reference,
  size, flags or literal count; the wasted counter is recomputed.›
lemma arena_wf_aupd:
  assumes wf: "arena_wf A" "r ∈ arefs A" "¬ a_xfield A"
    and f: "⋀s. s_ref (f s) = s_ref s" "⋀s. s_aw (f s) = s_aw s"
      "⋀s. c_learnt (s_cl (f s)) = c_learnt (s_cl s)" "⋀s. c_xtra (s_cl (f s)) = c_xtra (s_cl s)"
      "length (c_lits (s_cl (f (a_slots A ! aidx A r)))) = length (c_lits (s_cl (a_slots A ! aidx A r)))"
    and W: "W = sum_freed (a_slots (aupd A r f))"
    and nf: "¬ (s_freed (a_slots A ! aidx A r) ∧ ¬ s_freed (f (a_slots A ! aidx A r)))"
  shows "arena_wf ((aupd A r f)⦇a_wasted := W⦈)"
proof -
  let ?A = "aupd A r f" and ?j = "aidx A r"
  have cs: "csize (s_cl (f (a_slots A ! aidx A r))) = csize (s_cl (a_slots A ! aidx A r))"
    using f by (simp add: csize_def)
  have j: "?j < length (a_slots A)" using aidx_props[OF wf(1,2)] by simp
  have sl: "a_slots ?A = (a_slots A)[?j := f (a_slots A ! ?j)]" by (simp add: aupd_def)
  have maw: "map s_aw (a_slots ?A) = map s_aw (a_slots A)" by (rule aupd_map) (rule f(2))
  have mref: "map s_ref (a_slots ?A) = map s_ref (a_slots A)" by (rule aupd_map) (rule f(1))
  have nth: "a_slots ?A ! k = (if k = ?j then f (a_slots A ! ?j) else a_slots A ! k)"
    if "k < length (a_slots A)" for k using that j sl by simp
  have len: "length (a_slots ?A) = length (a_slots A)" by (simp add: sl)
  have set: "set (a_slots ?A) ⊆ insert (f (a_slots A ! ?j)) (set (a_slots A))"
    using sl by (metis set_update_subset_insert)
  have mem: "a_slots A ! ?j ∈ set (a_slots A)" using j by simp
  have take: "sum_list (map s_aw (take k (a_slots ?A))) = sum_list (map s_aw (take k (a_slots A)))" for k
    by (metis maw take_map)
  have refk: "s_ref (a_slots ?A ! k) = s_ref (a_slots A ! k)" if "k < length (a_slots A)" for k
    using nth[OF that] f(1) by simp
  have awk: "s_aw (a_slots ?A ! k) = s_aw (a_slots A ! k)" "csize (s_cl (a_slots ?A ! k)) = csize (s_cl (a_slots A ! k))"
    if "k < length (a_slots A)" for k using nth[OF that] f(2) cs by simp_all
  have sw: "a_words A = sum_list (map s_aw (a_slots ?A))" using wf(1) maw by (simp add: arena_wf_def)
  have aw_all: "∀s∈set (a_slots ?A). s_aw s = csize (s_cl s)"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    then obtain k where k: "k < length (a_slots A)" "s = a_slots ?A ! k" using len by (auto simp: in_set_conv_nth)
    then show "s_aw s = csize (s_cl s)" using awk[OF k(1)] wf(1) by (simp add: arena_wf_def)
  qed
  have Wle: "W ≤ a_words A" using sum_freed_le[OF aw_all] W sw by simp
  have xt: "c_xtra (s_cl s) = c_learnt (s_cl s)" if "s ∈ set (a_slots ?A)" for s
  proof -
    from set that have "s = f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show ?thesis using wf(1,3) mem f(3,4) by (auto simp: arena_wf_def)
  qed
  have ml: "length (c_lits (s_cl s)) ≤ ms_clause_max_lits" if "s ∈ set (a_slots ?A)" for s
  proof -
    from set that have "s = f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show ?thesis using wf(1) mem f(5) by (auto simp: arena_wf_def)
  qed
  have A1: "∀k<length (a_slots ?A). unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
               s_aw (a_slots ?A ! k) = csize (s_cl (a_slots ?A ! k))"
  proof (intro allI impI)
    fix k assume "k < length (a_slots ?A)"
    then have k: "k < length (a_slots A)" using len by simp
    then show "unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
               s_aw (a_slots ?A ! k) = csize (s_cl (a_slots ?A ! k))"
      using wf(1) refk[OF k] awk[OF k] take[of k] by (simp add: arena_wf_def)
  qed
  have A2: "a_words A ≤ 2^32 - 1" using wf(1) by (simp add: arena_wf_def)
  have A3: "∀s∈set (a_slots ?A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    using xt by blast
  show ?thesis
    unfolding arena_wf_def arena_abs.simps
    using A1 A2 A3 sw Wle W xt ml wf(3) by (simp add: sum_freed_filter)
qed

section ‹Dropping references from the clause vectors›

text ‹The clause vectors with the references of ‹R› removed (the state
  after the callers of ‹remove_clause› compact the vectors).›
definition drop_refs :: "32 word set ⇒ cst ⇒ cst" where
  "drop_refs R cs = cs⦇cls := filter (λr. r ∉ R) (cls cs), lrn := filter (λr. r ∉ R) (lrn cs)⦈"

lemma drop_refs_empty [simp]: "drop_refs {} cs = cs"
  by (simp add: drop_refs_def)

lemma drop_refs_insert: "drop_refs (insert r R) cs = drop_refs {r} (drop_refs R cs)"
  by (simp add: drop_refs_def conj_commute)

lemma drop_refs_db [simp]: "db_refs (drop_refs R cs) = db_refs cs - R"
  by (auto simp: drop_refs_def db_refs_def)

lemma drop_refs_sel [simp]:
  "ar (drop_refs R cs) = ar cs" "trail (drop_refs R cs) = trail cs" "tlim (drop_refs R cs) = tlim cs"
  "wl (drop_refs R cs) = wl cs" "nv (drop_refs R cs) = nv cs" "ok (drop_refs R cs) = ok cs"
  "qh (drop_refs R cs) = qh cs" "rsn (drop_refs R cs) = rsn cs" "lvl (drop_refs R cs) = lvl cs"
  "ass (drop_refs R cs) = ass cs" "dec (drop_refs R cs) = dec cs" "failed (drop_refs R cs) = failed cs"
  "pol (drop_refs R cs) = pol cs" "seen (drop_refs R cs) = seen cs" "act (drop_refs R cs) = act cs"
  "hix (drop_refs R cs) = hix cs" "hp (drop_refs R cs) = hp cs" "tcap (drop_refs R cs) = tcap cs"
  "hooks (drop_refs R cs) = hooks cs"
  "dirties (drop_refs R cs) = dirties cs" "ctr (drop_refs R cs) = ctr cs"
  "clits (drop_refs R cs) = clits cs" "cl (drop_refs R cs) = cl cs"
  "cls (drop_refs R cs) = filter (λr. r ∉ R) (cls cs)" "lrn (drop_refs R cs) = filter (λr. r ∉ R) (lrn cs)"
  by (simp_all add: drop_refs_def clits_def cl_def fun_eq_iff)

lemma alpha_drop_refs:
  "α (drop_refs R cs) = (α cs)⦇orig := map (clits cs) (filter (λr. r ∉ R) (cls cs)),
                               learnt := map (clits cs) (filter (λr. r ∉ R) (lrn cs))⦈"
  by (simp add: α_def rootlen_def)

section ‹Watch-list pushes›

definition wl_push :: "nat ⇒ watcher ⇒ (watcher list × bool) list ⇒ (watcher list × bool) list" where
  "wl_push x w W = W[x := (fst (W ! x) @ [w], snd (W ! x))]"

lemma wl_push_length [simp]: "length (wl_push x w W) = length W"
  by (simp add: wl_push_def)

lemma wl_push_nth:
  "x < length W ⟹ wl_push x w W ! y = (if y = x then (fst (W ! x) @ [w], snd (W ! x)) else W ! y)"
  by (simp add: wl_push_def)

lemma wl_push_snd: "x < length W ⟹ snd (wl_push x w W ! y) = snd (W ! y)"
  by (simp add: wl_push_nth)

lemma wl_push_set:
  "x < length W ⟹ set (fst (wl_push x w W ! y)) = set (fst (W ! y)) ∪ (if y = x then {w} else {})"
  by (auto simp: wl_push_nth)

lemma wl_push_count:
  "x < length W ⟹ count_list (map wref (fst (wl_push x w W ! y))) r =
     count_list (map wref (fst (W ! y))) r + (if y = x ∧ wref w = r then 1 else 0)"
  by (auto simp: wl_push_nth)

section ‹Clause attachment (3.3.4)›

definition attach_eff :: "cst ⇒ 32 word ⇒ cst" where
  "attach_eff cs r =
     (let L = clits cs r; a = nat (lit_neg (L ! 0)); b = nat (lit_neg (L ! 1)) in
      cs⦇wl := wl_push b (r, L ! 0) (wl_push a (r, L ! 1) (wl cs)),
         ctr := (if c_learnt (cl cs r)
                 then (ctr cs)⦇learnts_literals := learnts_literals (ctr cs) + of_nat (length L)⦈
                 else (ctr cs)⦇clauses_literals := clauses_literals (ctr cs) + of_nat (length L)⦈)⦈)"

text ‹Fields not touched by attachment.›
lemma attach_eff_sel [simp]:
  "ar (attach_eff cs r) = ar cs" "trail (attach_eff cs r) = trail cs" "tlim (attach_eff cs r) = tlim cs"
  "nv (attach_eff cs r) = nv cs" "ok (attach_eff cs r) = ok cs" "qh (attach_eff cs r) = qh cs"
  "rsn (attach_eff cs r) = rsn cs" "lvl (attach_eff cs r) = lvl cs" "ass (attach_eff cs r) = ass cs"
  "dirties (attach_eff cs r) = dirties cs" "cls (attach_eff cs r) = cls cs"
  "lrn (attach_eff cs r) = lrn cs" "clits (attach_eff cs r) = clits cs" "cl (attach_eff cs r) = cl cs"
  "db_refs (attach_eff cs r) = db_refs cs" "dec (attach_eff cs r) = dec cs"
  "failed (attach_eff cs r) = failed cs" "seen (attach_eff cs r) = seen cs" "hp (attach_eff cs r) = hp cs"
  "hix (attach_eff cs r) = hix cs" "hooks (attach_eff cs r) = hooks cs" "tcap (attach_eff cs r) = tcap cs"
  "pol (attach_eff cs r) = pol cs" "act (attach_eff cs r) = act cs" "length (wl (attach_eff cs r)) = length (wl cs)"
  by (simp_all add: attach_eff_def Let_def clits_def cl_def db_refs_def fun_eq_iff)

lemma attach_ctr:
  "ctr (attach_eff cs r) =
     (if c_learnt (cl cs r)
      then (ctr cs)⦇learnts_literals := learnts_literals (ctr cs) + of_nat (length (clits cs r))⦈
      else (ctr cs)⦇clauses_literals := clauses_literals (ctr cs) + of_nat (length (clits cs r))⦈)"
  by (simp add: attach_eff_def Let_def)

lemma attach_alpha [simp]: "α (attach_eff cs r) = α cs"
  by (simp add: α_def rootlen_def)

lemma attach_wl_inv [simp]: "wl_inv Q (attach_eff cs r) ⟷ wl_inv Q cs"
  by (simp add: wl_inv_def lv_def)

lemma attach_W7 [simp]: "W7 (attach_eff cs r) ⟷ W7 cs"
  by (simp add: W7_def)

text ‹Precondition: ‹r› is a live database clause with no watcher; W6 and
  W10 hold for the other database clauses. W7 is not needed: it is
  unaffected (‹attach_W7›), and its instance for ‹r› is the caller's
  obligation (the learnt clause of ‹search_conflict› satisfies it only after
  the enqueue that follows the attachment).›
definition attach_pre :: "cst ⇒ 32 word ⇒ bool" where
  "attach_pre cs r ⟷
     r ∈ db_refs cs ∧ W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 cs ∧ W5 cs ∧
     W6 (drop_refs {r} cs) ∧ (∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)). wref w ≠ r) ∧
     W8 cs ∧ W9 cs ∧ W10 (drop_refs {r} cs) ∧ W11 cs"

lemma sum_set_filter_remove:
  assumes "r ∈ set xs"
  shows "(∑r'∈set xs. f r' :: nat) = (∑r'∈set (filter (λr'. r' ∉ {r}) xs). f r') + f r"
proof -
  have "set (filter (λr'. r' ∉ {r}) xs) = set xs - {r}" by auto
  with sum.remove[OF finite_set assms, of f] show ?thesis by simp
qed

lemma sum_set_filter_notin:
  "r ∉ set xs ⟹ (∑r'∈set (filter (λr'. r' ∉ {r}) xs). f r') = (∑r'∈set xs. f r')"
  by (metis (mono_tags, lifting) filter_True singletonD)

theorem attach_wf:
  assumes "attach_pre cs r"
  shows "solver_wf_m7 (attach_eff cs r)"
proof -
  note pre = assms[unfolded attach_pre_def]
  have rdb: "r ∈ db_refs cs" and W5: "W5 cs" and W6d: "W6 (drop_refs {r} cs)"
    and fresh: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)). wref w ≠ r"
    and W0: "W0 cs" and W10d: "W10 (drop_refs {r} cs)" using pre by auto
  let ?L = "clits cs r"
  define a where "a = nat (lit_neg (?L ! 0))"
  define b where "b = nat (lit_neg (?L ! 1))"
  note l01 = W5_l01[OF W5 rdb]
  have a: "a < 2 * nv cs" "int a = lit_neg (?L ! 0)" using valid_lit_neg_idx[OF l01(3)] by (simp_all add: a_def)
  have b: "b < 2 * nv cs" "int b = lit_neg (?L ! 1)" using valid_lit_neg_idx[OF l01(4)] by (simp_all add: b_def)
  have ab: "a ≠ b" using nat_lit_neg_inj[OF l01(3,4)] l01(1) by (simp add: a_def b_def)
  have lw: "length (wl cs) = 2 * nv cs" using W0 by (simp add: W0_def)
  let ?W = "wl_push b (r, ?L ! 0) (wl_push a (r, ?L ! 1) (wl cs))"
  have wl': "wl (attach_eff cs r) = ?W" by (simp add: attach_eff_def Let_def a_def b_def)
  have la: "a < length (wl cs)" "b < length (wl_push a (r, ?L ! 1) (wl cs))" using a b lw by simp_all
  have setW: "set (fst (?W ! y)) = set (fst (wl cs ! y)) ∪ (if y = a then {(r, ?L ! 1)} else {})
                 ∪ (if y = b then {(r, ?L ! 0)} else {})" for y
    using wl_push_set[OF la(2)] wl_push_set[OF la(1)] by simp
  have cntW: "count_list (map wref (fst (?W ! y))) r' = count_list (map wref (fst (wl cs ! y))) r'
                + (if y = a ∧ r = r' then 1 else 0) + (if y = b ∧ r = r' then 1 else 0)" for y r'
    using wl_push_count[OF la(2)] wl_push_count[OF la(1)] by simp
  have sndW: "snd (?W ! y) = snd (wl cs ! y)" for y using wl_push_snd[OF la(2)] wl_push_snd[OF la(1)] by simp
  have alr: "alive (ar cs) r" using W5_alive[OF W5 rdb] .
  have arr: "r ∈ arefs (ar cs)" using alr by (simp add: alive_def)
  have C1: "∀x<2 * nv cs. ∀w∈set (fst (?W ! x)).
          wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
          (alive (ar cs) (wref w) ⟶
             int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
             wblk w ∈ set (clits cs (wref w))) ∧
          (¬ alive (ar cs) (wref w) ⟶ snd (?W ! x))"
  proof (intro allI impI ballI)
    fix x w assume x: "x < 2 * nv cs" and w: "w ∈ set (fst (?W ! x))"
    show "wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
          (alive (ar cs) (wref w) ⟶
             int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
             wblk w ∈ set (clits cs (wref w))) ∧
          (¬ alive (ar cs) (wref w) ⟶ snd (?W ! x))"
    proof (cases "w ∈ set (fst (wl cs ! x))")
      case True
      then show ?thesis using W6d x sndW unfolding W6_def by simp
    next
      case False
      with w setW have "x = a ∧ w = (r, ?L ! 1) ∨ x = b ∧ w = (r, ?L ! 0)" by (simp split: if_splits)
      then show ?thesis using arr alr l01 a b by auto
    qed
  qed
  have C2: "∀r'∈db_refs cs. ∀k<2. count_list (map wref (fst (?W ! nat (lit_neg (clits cs r' ! k))))) r' = 1"
  proof (intro allI impI ballI)
    fix r' k assume r': "r' ∈ db_refs cs" and k: "k < (2::nat)"
    show "count_list (map wref (fst (?W ! nat (lit_neg (clits cs r' ! k))))) r' = 1"
    proof (cases "r' = r")
      case True
      have "count_list (map wref (fst (wl cs ! y))) r = 0" if "y < 2 * nv cs" for y
        using fresh that by (auto simp: count_list_0_iff)
      then show ?thesis
        using True k a b ab cntW by (auto simp: a_def b_def less_2_cases_iff)
    next
      case False
      have "count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r' ! k))))) r' = 1"
        using W6d r' k False unfolding W6_def by simp
      then show ?thesis using cntW False by simp
    qed
  qed
  have C3: "∀x<2 * nv cs. snd (?W ! x) ⟶ int x ∈ set (dirties cs)"
    using W6d sndW unfolding W6_def by simp
  have W6': "W6 (attach_eff cs r)"
    unfolding W6_def wl' attach_eff_sel using C1 C2 C3 by blast
  have W10': "W10 (attach_eff cs r)"
  proof -
    have dis: "distinct (cls cs @ lrn cs)" "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
      using W5 by (auto simp: W5_def)
    have D: "dec_vars (ctr cs) = of_nat (card {v. v < nv cs ∧ dec cs ! v = 1})"
      and C: "clauses_literals (ctr cs) = of_nat (∑r'∈set (filter (λr'. r' ∉ {r}) (cls cs)). length (clits cs r'))"
      and Lr: "learnts_literals (ctr cs) = of_nat (∑r'∈set (filter (λr'. r' ∉ {r}) (lrn cs)). length (clits cs r'))"
      using W10d unfolding W10_def drop_refs_sel by blast+
    show ?thesis
    proof (cases "c_learnt (cl cs r)")
      case True
      then have "r ∈ set (lrn cs)" "r ∉ set (cls cs)" using dis rdb by (auto simp: db_refs_def)
      note e = sum_set_filter_remove[OF this(1), of "λr'. length (clits cs r')"]
        sum_set_filter_notin[OF this(2), of "λr'. length (clits cs r')"]
      show ?thesis using D C Lr True e
        by (simp del: of_nat_sum add: W10_def attach_ctr)
    next
      case False
      then have "r ∈ set (cls cs)" "r ∉ set (lrn cs)" using dis rdb by (auto simp: db_refs_def)
      note e = sum_set_filter_remove[OF this(1), of "λr'. length (clits cs r')"]
        sum_set_filter_notin[OF this(2), of "λr'. length (clits cs r')"]
      show ?thesis using D C Lr False e
        by (simp del: of_nat_sum add: W10_def attach_ctr)
    qed
  qed
  let ?c = "attach_eff cs r"
  have rest: "W0 ?c" "W1 ?c" "W2 ?c" "W3 ?c" "W4 ?c" "W5 ?c" "W8 ?c" "W9 ?c" "W11 ?c"
    using pre W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W3_cong[of ?c cs] W4_cong[of ?c cs]
      bcp_W5_cong[of ?c cs] W8_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W11_cong[of ?c cs]
    by simp_all
  show ?thesis using rest W6' W10' by (simp add: solver_wf_m7_def)
qed

section ‹Lazy detachment (3.3.5) and clause removal (3.3.8)›

definition mark_dirty :: "nat ⇒ cst ⇒ cst" where
  "mark_dirty x cs =
     (if snd (wl cs ! x) then cs
      else cs⦇wl := (wl cs)[x := (fst (wl cs ! x), True)], dirties := dirties cs @ [int x]⦈)"

definition detach_eff :: "cst ⇒ 32 word ⇒ cst" where
  "detach_eff cs r =
     (let L = clits cs r;
          cs1 = mark_dirty (nat (lit_neg (L ! 1))) (mark_dirty (nat (lit_neg (L ! 0))) cs) in
      cs1⦇ctr := (if c_learnt (cl cs r)
                  then (ctr cs)⦇learnts_literals := learnts_literals (ctr cs) - of_nat (length L)⦈
                  else (ctr cs)⦇clauses_literals := clauses_literals (ctr cs) - of_nat (length L)⦈)⦈)"

text ‹‹clause->mark = 1› followed by ‹ms_arena_free›.›
definition free_slot :: "aslot ⇒ aslot" where
  "free_slot s = s⦇s_cl := (s_cl s)⦇c_mark := 1⦈, s_freed := True⦈"

definition remove_eff :: "cst ⇒ 32 word ⇒ cst" where
  "remove_eff cs r =
     (let cs1 = detach_eff cs r;
          cs2 = (if locked cs1 r then cs1⦇rsn := (rsn cs1)[lit_var (clits cs1 r ! 0) := cref_undef]⦈
                 else cs1) in
      cs2⦇ar := (aupd (ar cs2) r free_slot)⦇a_wasted := a_wasted (ar cs2) + csize (cl cs2 r)⦈⦈)"

lemma mark_dirty_sel [simp]:
  "ar (mark_dirty x cs) = ar cs" "trail (mark_dirty x cs) = trail cs" "tlim (mark_dirty x cs) = tlim cs"
  "nv (mark_dirty x cs) = nv cs" "ok (mark_dirty x cs) = ok cs" "qh (mark_dirty x cs) = qh cs"
  "rsn (mark_dirty x cs) = rsn cs" "lvl (mark_dirty x cs) = lvl cs" "ass (mark_dirty x cs) = ass cs"
  "cls (mark_dirty x cs) = cls cs" "lrn (mark_dirty x cs) = lrn cs" "ctr (mark_dirty x cs) = ctr cs"
  "dec (mark_dirty x cs) = dec cs" "failed (mark_dirty x cs) = failed cs" "seen (mark_dirty x cs) = seen cs"
  "hp (mark_dirty x cs) = hp cs" "hix (mark_dirty x cs) = hix cs" "hooks (mark_dirty x cs) = hooks cs"
  "tcap (mark_dirty x cs) = tcap cs" "pol (mark_dirty x cs) = pol cs" "act (mark_dirty x cs) = act cs"
  "length (wl (mark_dirty x cs)) = length (wl cs)"
  "clits (mark_dirty x cs) = clits cs" "cl (mark_dirty x cs) = cl cs"
  by (simp_all add: mark_dirty_def clits_def cl_def fun_eq_iff)

lemma mark_dirty_wl:
  assumes "x < length (wl cs)"
  shows "fst (wl (mark_dirty x cs) ! y) = fst (wl cs ! y)"
    "snd (wl (mark_dirty x cs) ! y) ⟷ snd (wl cs ! y) ∨ y = x"
    "set (dirties (mark_dirty x cs)) = set (dirties cs) ∪ (if snd (wl cs ! x) then {} else {int x})"
  using assms by (auto simp: mark_dirty_def nth_list_update)

lemma detach_eff_sel [simp]:
  "ar (detach_eff cs r) = ar cs" "trail (detach_eff cs r) = trail cs" "tlim (detach_eff cs r) = tlim cs"
  "nv (detach_eff cs r) = nv cs" "ok (detach_eff cs r) = ok cs" "qh (detach_eff cs r) = qh cs"
  "rsn (detach_eff cs r) = rsn cs" "lvl (detach_eff cs r) = lvl cs" "ass (detach_eff cs r) = ass cs"
  "cls (detach_eff cs r) = cls cs" "lrn (detach_eff cs r) = lrn cs"
  "dec (detach_eff cs r) = dec cs" "failed (detach_eff cs r) = failed cs" "seen (detach_eff cs r) = seen cs"
  "hp (detach_eff cs r) = hp cs" "hix (detach_eff cs r) = hix cs" "hooks (detach_eff cs r) = hooks cs"
  "tcap (detach_eff cs r) = tcap cs" "pol (detach_eff cs r) = pol cs" "act (detach_eff cs r) = act cs"
  "length (wl (detach_eff cs r)) = length (wl cs)"
  "clits (detach_eff cs r) = clits cs" "cl (detach_eff cs r) = cl cs" "db_refs (detach_eff cs r) = db_refs cs"
  "locked (detach_eff cs r) = locked cs" "true_lit (detach_eff cs r) = true_lit cs"
  by (simp_all add: detach_eff_def Let_def clits_def cl_def fun_eq_iff db_refs_def locked_def true_lit_def)

lemma detach_ctr:
  "ctr (detach_eff cs r) =
     (if c_learnt (cl cs r)
      then (ctr cs)⦇learnts_literals := learnts_literals (ctr cs) - of_nat (length (clits cs r))⦈
      else (ctr cs)⦇clauses_literals := clauses_literals (ctr cs) - of_nat (length (clits cs r))⦈)"
  by (simp add: detach_eff_def Let_def)

lemma detach_wl:
  assumes "nat (lit_neg (clits cs r ! 0)) < length (wl cs)" "nat (lit_neg (clits cs r ! 1)) < length (wl cs)"
  shows "fst (wl (detach_eff cs r) ! y) = fst (wl cs ! y)"
    "snd (wl (detach_eff cs r) ! y) ⟷
       snd (wl cs ! y) ∨ y = nat (lit_neg (clits cs r ! 0)) ∨ y = nat (lit_neg (clits cs r ! 1))"
    "set (dirties cs) ⊆ set (dirties (detach_eff cs r))"
    "set (dirties (detach_eff cs r)) ⊆
       set (dirties cs) ∪ {int (nat (lit_neg (clits cs r ! 0))), int (nat (lit_neg (clits cs r ! 1)))}"
    "snd (wl (detach_eff cs r) ! y) ⟹ ¬ snd (wl cs ! y) ⟹ int y ∈ set (dirties (detach_eff cs r))"
proof -
  let ?a = "nat (lit_neg (clits cs r ! 0))" and ?b = "nat (lit_neg (clits cs r ! 1))"
  let ?c1 = "mark_dirty ?a cs"
  have b1: "?b < length (wl ?c1)" using assms by simp
  have e: "wl (detach_eff cs r) = wl (mark_dirty ?b ?c1)" "dirties (detach_eff cs r) = dirties (mark_dirty ?b ?c1)"
    by (simp_all add: detach_eff_def Let_def)
  note m1 = mark_dirty_wl[OF assms(1)] and m2 = mark_dirty_wl[OF b1]
  show "fst (wl (detach_eff cs r) ! y) = fst (wl cs ! y)" using e m1 m2 by simp
  show "snd (wl (detach_eff cs r) ! y) ⟷ snd (wl cs ! y) ∨ y = ?a ∨ y = ?b" using e m1 m2 by auto
  show "set (dirties cs) ⊆ set (dirties (detach_eff cs r))" using e m1 m2 by auto
  show "set (dirties (detach_eff cs r)) ⊆ set (dirties cs) ∪ {int ?a, int ?b}" using e m1 m2 by auto
  assume "snd (wl (detach_eff cs r) ! y)" "¬ snd (wl cs ! y)"
  then have "y = ?a ∧ ¬ snd (wl cs ! ?a) ∨ y = ?b ∧ ¬ snd (wl ?c1 ! ?b)" using e m1(2) m2(2) by metis
  then show "int y ∈ set (dirties (detach_eff cs r))" using e m1(3) m2(3) by auto
qed

lemma free_slot_simps [simp]:
  "s_ref (free_slot s) = s_ref s" "s_aw (free_slot s) = s_aw s" "s_reloced (free_slot s) = s_reloced s"
  "s_freed (free_slot s)" "c_lits (s_cl (free_slot s)) = c_lits (s_cl s)"
  "c_learnt (s_cl (free_slot s)) = c_learnt (s_cl s)" "c_xtra (s_cl (free_slot s)) = c_xtra (s_cl s)"
  "c_mark (s_cl (free_slot s)) = 1" "csize (s_cl (free_slot s)) = csize (s_cl s)"
  by (simp_all add: free_slot_def csize_def)

text ‹Clause contents are never changed by freeing.›
lemma aclause_lits_aupd:
  assumes "⋀s. s_ref (f s) = s_ref s" "⋀s. c_lits (s_cl (f s)) = c_lits (s_cl s)"
  shows "c_lits (aclause (aupd A r f) r') = c_lits (aclause A r')"
proof -
  have m: "map (c_lits ∘ s_cl) (a_slots (aupd A r f)) = map (c_lits ∘ s_cl) (a_slots A)"
    by (rule aupd_map) (simp add: assms(2))
  have l: "length (a_slots (aupd A r f)) = length (a_slots A)" by (simp add: aupd_def)
  have i: "aidx (aupd A r f) r' = aidx A r'" by (rule aidx_cong[OF map_s_ref_aupd[OF assms(1)]])
  show ?thesis
  proof (cases "aidx A r' < length (a_slots A)")
    case True
    then show ?thesis using m l i unfolding aclause_def by (metis comp_apply nth_map)
  next
    case False
    then show ?thesis unfolding aclause_def i
      by (simp add: aupd_def not_less nth_update_beyond)
  qed
qed

lemma remove_eff_unfold:
  "remove_eff cs r =
     (let cs1 = detach_eff cs r;
          cs2 = (if locked cs r then cs1⦇rsn := (rsn cs)[lit_var (clits cs r ! 0) := cref_undef]⦈ else cs1) in
      cs2⦇ar := (aupd (ar cs) r free_slot)⦇a_wasted := a_wasted (ar cs) + csize (cl cs r)⦈⦈)"
  by (simp add: remove_eff_def Let_def clits_def cl_def)

lemma remove_eff_sel [simp]:
  "trail (remove_eff cs r) = trail cs" "tlim (remove_eff cs r) = tlim cs"
  "nv (remove_eff cs r) = nv cs" "ok (remove_eff cs r) = ok cs" "qh (remove_eff cs r) = qh cs"
  "lvl (remove_eff cs r) = lvl cs" "ass (remove_eff cs r) = ass cs"
  "cls (remove_eff cs r) = cls cs" "lrn (remove_eff cs r) = lrn cs"
  "dec (remove_eff cs r) = dec cs" "failed (remove_eff cs r) = failed cs" "seen (remove_eff cs r) = seen cs"
  "hp (remove_eff cs r) = hp cs" "hix (remove_eff cs r) = hix cs" "hooks (remove_eff cs r) = hooks cs"
  "tcap (remove_eff cs r) = tcap cs" "pol (remove_eff cs r) = pol cs" "act (remove_eff cs r) = act cs"
  "wl (remove_eff cs r) = wl (detach_eff cs r)" "dirties (remove_eff cs r) = dirties (detach_eff cs r)"
  "ctr (remove_eff cs r) = ctr (detach_eff cs r)"
  "ar (remove_eff cs r) = (aupd (ar cs) r free_slot)⦇a_wasted := a_wasted (ar cs) + csize (cl cs r)⦈"
  "rsn (remove_eff cs r) = (if locked cs r then (rsn cs)[lit_var (clits cs r ! 0) := cref_undef] else rsn cs)"
  "db_refs (remove_eff cs r) = db_refs cs"
  by (simp_all add: remove_eff_unfold Let_def db_refs_def)

lemma remove_clits [simp]: "clits (remove_eff cs r) = clits cs"
  by (simp add: fun_eq_iff clits_def cl_def aclause_def[symmetric] aclause_lits_aupd)

lemma remove_alpha [simp]: "α (remove_eff cs r) = α cs"
  by (simp add: α_def rootlen_def)

lemma remove_alive:
  assumes "arena_wf (ar cs)" "r ∈ arefs (ar cs)"
  shows "arefs (ar (remove_eff cs r)) = arefs (ar cs)"
    "alive (ar (remove_eff cs r)) r' ⟷ alive (ar cs) r' ∧ r' ≠ r"
    "r' ∈ arefs (ar cs) ⟹ r' ≠ r ⟹ cl (remove_eff cs r) r' = cl cs r'"
proof -
  note P = aupd_props[of free_slot "ar cs" r, OF _ assms]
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

lemma sum_freed_free:
  assumes "arena_wf A" "r ∈ arefs A" "¬ s_freed (a_slots A ! aidx A r)"
  shows "sum_freed (a_slots (aupd A r free_slot)) = a_wasted A + csize (aclause A r)"
proof -
  let ?j = "aidx A r" and ?g = "λs. if s_freed s then csize (s_cl s) else 0"
  have j: "?j < length (a_slots A)" using aidx_props[OF assms(1,2)] by simp
  have "map ?g (a_slots (aupd A r free_slot)) = (map ?g (a_slots A))[?j := ?g (free_slot (a_slots A ! ?j))]"
    by (simp add: aupd_def map_update)
  moreover have "sum_list ((map ?g (a_slots A))[?j := ?g (free_slot (a_slots A ! ?j))]) + map ?g (a_slots A) ! ?j
       = sum_list (map ?g (a_slots A)) + ?g (free_slot (a_slots A ! ?j))"
    using j by (intro sum_list_update_nat) simp
  moreover have "map ?g (a_slots A) ! ?j = 0" using j assms(3) by simp
  moreover have "a_wasted A = sum_freed (a_slots A)" using assms(1) by (simp add: arena_wf_def sum_freed_filter)
  ultimately show ?thesis by (simp add: sum_freed_def aclause_def)
qed

lemma distinct_filter_append: "distinct (xs @ ys) ⟹ distinct (filter P xs @ filter P ys)"
  by (metis distinct_filter filter_append)

theorem remove_wf0:
  assumes wf: "solver_wf cs" and rdb: "r ∈ db_refs cs"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "solver_wf (drop_refs {r} (remove_eff cs r))"
proof -
  note w = solver_wfD[OF wf]
  let ?c = "remove_eff cs r"
  let ?X = "drop_refs {r} ?c"
  let ?L = "clits cs r"
  define a where "a = nat (lit_neg (?L ! 0))"
  define b where "b = nat (lit_neg (?L ! 1))"
  define v where "v = lit_var (?L ! 0)"
  note l01 = W5_l01[OF w(6) rdb]
  have a: "a < 2 * nv cs" "int a = lit_neg (?L ! 0)" using valid_lit_neg_idx[OF l01(3)] by (simp_all add: a_def)
  have b: "b < 2 * nv cs" "int b = lit_neg (?L ! 1)" using valid_lit_neg_idx[OF l01(4)] by (simp_all add: b_def)
  have lw: "length (wl cs) = 2 * nv cs" using w(1) by (simp add: W0_def)
  have aw: "arena_wf (ar cs)" and nx: "¬ a_xfield (ar cs)" and nrl: "∀s∈set (a_slots (ar cs)). ¬ s_reloced s"
    using w(6) by (auto simp: W5_def)
  have alr: "alive (ar cs) r" using W5_alive[OF w(6) rdb] .
  have arr: "r ∈ arefs (ar cs)" using alr by (simp add: alive_def)
  note RA = remove_alive[OF aw arr]
  note DW = detach_wl[of cs r, folded a_def b_def, OF a(1)[unfolded lw[symmetric]] b(1)[unfolded lw[symmetric]]]
  have lvX: "lv ?X = lv cs" by (simp add: lv_def fun_eq_iff)
  have dbX: "db_refs ?X = db_refs cs - {r}" by simp
  have clX: "clits ?X = clits cs" by simp
  \<comment> ‹W0›
  have W0X: "W0 ?X"
  proof -
    have d0: "∀x∈set (dirties cs). 0 ≤ x ∧ x < 2 * int (nv cs)" using w(1) unfolding W0_def by blast
    have "∀x∈set (dirties ?X). 0 ≤ x ∧ x < 2 * int (nv cs)"
    proof
      fix x assume "x ∈ set (dirties ?X)"
      then have "x ∈ set (dirties cs) ∨ x = int a ∨ x = int b" using DW(4) by auto
      then show "0 ≤ x ∧ x < 2 * int (nv cs)" using d0 a(1) b(1) by auto
    qed
    then show ?thesis using w(1) lw unfolding W0_def dl_def by simp
  qed
  have rest: "W1 ?X" "W2 ?X" "W3 ?X" "W8 ?X" "W9 ?X" "W11 ?X"
    using w W1_cong[of ?X cs] W2_cong[of ?X cs] W3_cong[of ?X cs] W8_cong[of ?X cs] bcp_W9_cong[of ?X cs]
      bcp_W11_cong[of ?X cs] by simp_all
  \<comment> ‹W4›
  have W4X: "W4 ?X"
    unfolding W4_def
  proof (intro allI impI)
    fix i assume "i < length (trail ?X)"
    then have i: "i < length (trail cs)" by simp
    define u where "u = lit_var (trail cs ! i)"
    have u: "u < nv cs" using W1_valid[OF w(2), of "trail cs ! i"] i by (simp add: u_def valid_lit_def)
    have old: "(rsn cs ! u ≠ cref_undef ⟶ alive (ar cs) (rsn cs ! u) ∧ rsn cs ! u ∈ db_refs cs ∧
                 clits cs (rsn cs ! u) ! 0 = trail cs ! i ∧
                 (∀l'∈set (tl (clits cs (rsn cs ! u))). lit_neg l' ∈ set (take i (trail cs)))) ∧
               (rsn cs ! u = cref_undef ∧ 0 < lv cs u ⟶ i = nat (tlim cs ! (lv cs u - 1)))"
      using w(5) i unfolding W4_def u_def by blast
    show "(rsn ?X ! lit_var (trail ?X ! i) ≠ cref_undef ⟶
            alive (ar ?X) (rsn ?X ! lit_var (trail ?X ! i)) ∧ rsn ?X ! lit_var (trail ?X ! i) ∈ db_refs ?X ∧
            clits ?X (rsn ?X ! lit_var (trail ?X ! i)) ! 0 = trail ?X ! i ∧
            (∀l'∈set (tl (clits ?X (rsn ?X ! lit_var (trail ?X ! i)))). lit_neg l' ∈ set (take i (trail ?X)))) ∧
          (rsn ?X ! lit_var (trail ?X ! i) = cref_undef ∧ 0 < lv ?X (lit_var (trail ?X ! i)) ⟶
            i = nat (tlim ?X ! (lv ?X (lit_var (trail ?X ! i)) - 1)))"
    proof (cases "locked cs r ∧ u = v")
      case True
      then have "rsn ?X ! u = cref_undef" "lv cs u = 0" using lk u w(1)
        by (simp_all add: v_def W0_def)
      then show ?thesis using lvX by (simp add: u_def[symmetric])
    next
      case False
      then have ru: "rsn ?X ! u = rsn cs ! u" by (auto simp: v_def)
      have neq: "rsn cs ! u ≠ r" if "rsn cs ! u ≠ cref_undef"
      proof
        assume e: "rsn cs ! u = r"
        with old that have "?L ! 0 = trail cs ! i" by simp
        then have "locked cs r" "u = v" using e i by (simp_all add: locked_def true_lit_def u_def v_def)
        with False show False by simp
      qed
      have tX: "lit_var (trail ?X ! i) = u" "trail ?X = trail cs" "tlim ?X = tlim cs" by (simp_all add: u_def)
      show ?thesis
      proof (cases "rsn cs ! u = cref_undef")
        case True then show ?thesis unfolding tX u_def[symmetric] ru lvX clX dbX using old by simp
      next
        case False
        then have "rsn cs ! u ≠ r" using neq by blast
        then show ?thesis unfolding tX u_def[symmetric] ru lvX clX dbX using old False RA(2) by simp
      qed
    qed
  qed
  \<comment> ‹W5›
  have nf: "¬ s_freed (a_slots (ar cs) ! aidx (ar cs) r)" using alr by (simp add: alive_def)
  have arX: "ar ?X = (aupd (ar cs) r free_slot)⦇a_wasted := a_wasted (ar cs) + csize (cl cs r)⦈" by simp
  have awX: "arena_wf (ar ?X)"
    unfolding arX
    by (rule arena_wf_aupd[OF aw arr nx]) (simp_all add: sum_freed_free[OF aw arr nf] cl_def nf)
  note P = aupd_props[of free_slot "ar cs" r, OF _ aw arr, simplified]
  have setX: "set (a_slots (ar ?X)) ⊆ insert (free_slot (a_slots (ar cs) ! aidx (ar cs) r)) (set (a_slots (ar cs)))"
    by (simp add: aupd_def set_update_subset_insert)
  have W5X: "W5 ?X"
  proof -
    have W5c: "distinct (cls cs @ lrn cs)" "{r. alive (ar cs) r} = db_refs cs"
      "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
      "∀r∈db_refs cs. 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
      "∀s∈set (a_slots (ar cs)). s_freed s ⟷ c_mark (s_cl s) = 1"
      using w(6) by (simp_all add: W5_def)
    have clr: "cl ?X r' = cl cs r'" if "r' ∈ db_refs cs" "r' ≠ r" for r'
      using RA(3) that W5_alive[OF w(6)] by (simp add: alive_def)
    have alX: "{r'. alive (ar ?X) r'} = db_refs ?X" using RA(2) W5c(2) by auto
    have s0: "a_slots (ar cs) ! aidx (ar cs) r ∈ set (a_slots (ar cs))"
      using aidx_props[OF aw arr] by simp
    have nrX: "∀s∈set (a_slots (ar ?X)). ¬ s_reloced s"
    proof
      fix s assume "s ∈ set (a_slots (ar ?X))"
      with setX have "s = free_slot (a_slots (ar cs) ! aidx (ar cs) r) ∨ s ∈ set (a_slots (ar cs))" by blast
      then show "¬ s_reloced s" using nrl s0 by auto
    qed
    have fmX: "∀s∈set (a_slots (ar ?X)). s_freed s ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume "s ∈ set (a_slots (ar ?X))"
      with setX have "s = free_slot (a_slots (ar cs) ! aidx (ar cs) r) ∨ s ∈ set (a_slots (ar cs))" by blast
      then show "s_freed s ⟷ c_mark (s_cl s) = 1" using W5c(6) by auto
    qed
    have "distinct (cls ?X @ lrn ?X)" using distinct_filter_append[OF W5c(1)] by simp
    moreover have "∀r∈set (cls ?X). ¬ c_learnt (cl ?X r)" "∀r∈set (lrn ?X). c_learnt (cl ?X r)"
      using W5c(3,4) clr by (auto simp: db_refs_def)
    moreover have "∀r∈db_refs ?X. 2 ≤ length (clits ?X r) ∧ distinct (map lit_var (clits ?X r)) ∧
                     (∀l∈set (clits ?X r). valid_lit (nv ?X) l) ∧ c_mark (cl ?X r) = 0"
      using W5c(5) clr by auto
    ultimately show ?thesis using awX nx alX nrX fmX unfolding W5_def by simp
  qed
  \<comment> ‹W6›
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using w(7) unfolding W6_def by blast+
  have W6X: "W6 ?X"
  proof -
    have C1: "∀x<2 * nv cs. ∀w∈set (fst (wl ?X ! x)).
        wref w ∈ arefs (ar ?X) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar ?X) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar ?X) (wref w) ⟶ snd (wl ?X ! x))"
    proof (intro allI impI ballI)
      fix x w assume x: "x < 2 * nv cs" and "w ∈ set (fst (wl ?X ! x))"
      then have wx: "w ∈ set (fst (wl cs ! x))" using DW(1) by simp
      note ww = W6c(1)[rule_format, OF x wx]
      have dX: "snd (wl ?X ! x) ⟷ snd (wl cs ! x) ∨ x = a ∨ x = b" using DW(2) by simp
      have "¬ alive (ar ?X) (wref w) ⟶ snd (wl ?X ! x)"
      proof
        assume na: "¬ alive (ar ?X) (wref w)"
        show "snd (wl ?X ! x)"
        proof (cases "wref w = r")
          case True
          then have "int x ∈ {lit_neg (?L ! 0), lit_neg (?L ! 1)}" using ww alr by simp
          then have "x = a ∨ x = b" using a(2) b(2) by auto
          then show ?thesis using dX by blast
        next
          case False
          then have "¬ alive (ar cs) (wref w)" using na RA(2) by simp
          then show ?thesis using ww dX by simp
        qed
      qed
      then show "wref w ∈ arefs (ar ?X) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar ?X) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar ?X) (wref w) ⟶ snd (wl ?X ! x))"
        using ww RA(1,2) by simp
    qed
    have C2: "∀r'∈db_refs ?X. ∀k<2. count_list (map wref (fst (wl ?X ! nat (lit_neg (clits cs r' ! k))))) r' = 1"
      using W6c(2) DW(1) by simp
    have C3: "∀x<2 * nv cs. snd (wl ?X ! x) ⟶ int x ∈ set (dirties ?X)"
    proof (intro allI impI)
      fix x assume "x < 2 * nv cs" "snd (wl ?X ! x)"
      then show "int x ∈ set (dirties ?X)"
        using W6c(3) DW(3,5) by (cases "snd (wl cs ! x)") auto
    qed
    show ?thesis unfolding W6_def using C1 C2 C3 by simp
  qed
  \<comment> ‹W7›
  have W7X: "W7 ?X"
    using w(8) unfolding W7_def wl_inv_def lvX clX dbX by simp
  \<comment> ‹W10›
  have W10X: "W10 ?X"
  proof -
    have dis: "distinct (cls cs @ lrn cs)" "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
      using w(6) by (auto simp: W5_def)
    have D: "dec_vars (ctr cs) = of_nat (card {v. v < nv cs ∧ dec cs ! v = 1})"
      and C: "clauses_literals (ctr cs) = of_nat (∑r'∈set (cls cs). length (clits cs r'))"
      and Lr: "learnts_literals (ctr cs) = of_nat (∑r'∈set (lrn cs). length (clits cs r'))"
      using w(11) unfolding W10_def by blast+
    have cX: "ctr ?X = ctr (detach_eff cs r)" by simp
    show ?thesis
    proof (cases "c_learnt (cl cs r)")
      case True
      then have "r ∈ set (lrn cs)" "r ∉ set (cls cs)" using dis rdb by (auto simp: db_refs_def)
      note e = sum_set_filter_remove[OF this(1), of "λr'. length (clits cs r')"]
        sum_set_filter_notin[OF this(2), of "λr'. length (clits cs r')"]
      show ?thesis using D C Lr True e unfolding W10_def cX detach_ctr
        by (simp del: of_nat_sum)
    next
      case False
      then have "r ∈ set (cls cs)" "r ∉ set (lrn cs)" using dis rdb by (auto simp: db_refs_def)
      note e = sum_set_filter_remove[OF this(1), of "λr'. length (clits cs r')"]
        sum_set_filter_notin[OF this(2), of "λr'. length (clits cs r')"]
      show ?thesis using D C Lr False e unfolding W10_def cX detach_ctr
        by (simp del: of_nat_sum)
    qed
  qed
  show ?thesis using W0X rest W4X W5X W6X W7X W10X by (simp add: solver_wf_def)
qed

text ‹Removal commutes with dropping other references, so the removal loops
  of ‹reduce_db› and ‹remove_satisfied› (which compact the vector after the
  loop) keep the invariant of the compacted view.›
lemma mark_dirty_drop: "mark_dirty x (drop_refs R cs) = drop_refs R (mark_dirty x cs)"
  by (simp add: mark_dirty_def drop_refs_def)

lemma detach_eff_drop: "detach_eff (drop_refs R cs) r = drop_refs R (detach_eff cs r)"
  unfolding detach_eff_def Let_def drop_refs_sel mark_dirty_drop by (simp add: drop_refs_def)

lemma remove_eff_drop: "remove_eff (drop_refs R cs) r = drop_refs R (remove_eff cs r)"
proof -
  have "locked (drop_refs R cs) r = locked cs r" by (simp add: locked_def true_lit_def)
  then show ?thesis
    unfolding remove_eff_unfold Let_def drop_refs_sel detach_eff_drop by (simp add: drop_refs_def)
qed

theorem remove_wf:
  assumes "solver_wf (drop_refs R cs)" "r ∈ db_refs cs" "r ∉ R"
    and "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "solver_wf (drop_refs (insert r R) (remove_eff cs r))"
proof -
  have "locked (drop_refs R cs) r = locked cs r" by (simp add: locked_def true_lit_def)
  moreover have "lv (drop_refs R cs) = lv cs" by (simp add: lv_def fun_eq_iff)
  ultimately have "solver_wf (drop_refs {r} (remove_eff (drop_refs R cs) r))"
    using assms by (intro remove_wf0) auto
  then show ?thesis by (simp add: remove_eff_drop drop_refs_insert[of r R])
qed

text ‹The abstraction after the compaction: dropping a learnt clause is
  ‹inv_reduce›; dropping an original clause needs it satisfied at the root
  (‹inv_remove_satisfied›, the ‹remove_satisfied› case).›
theorem remove_alpha_inv:
  assumes inv: "solver_inv F0 (α (drop_refs R cs))"
    and sat: "r ∈ set (cls cs) ⟹ ∃l∈set (clits cs r). l ∈ set (root (α cs))"
  shows "solver_inv F0 (α (drop_refs (insert r R) (remove_eff cs r)))"
proof -
  let ?S = "α (drop_refs R cs)"
  let ?O' = "map (clits cs) (filter (λr'. r' ∉ insert r R) (cls cs))"
  let ?L' = "map (clits cs) (filter (λr'. r' ∉ insert r R) (lrn cs))"
  have S: "orig ?S = map (clits cs) (filter (λr'. r' ∉ R) (cls cs))"
    "learnt ?S = map (clits cs) (filter (λr'. r' ∉ R) (lrn cs))" "root ?S = root (α cs)"
    by (simp_all add: alpha_drop_refs)
  have 1: "solver_inv F0 (?S⦇orig := ?O'⦈)"
  proof (rule inv_remove_satisfied[OF inv])
    show "set ?O' ⊆ set (orig ?S)" using S by auto
    show "∀C∈set (orig ?S) - set ?O'. ∃l∈set C. l ∈ set (root ?S)"
    proof
      fix C assume "C ∈ set (orig ?S) - set ?O'"
      then obtain r' where "r' ∈ set (cls cs)" "r' ∉ R" "C = clits cs r'" "r' = r" using S by auto
      then show "∃l∈set C. l ∈ set (root ?S)" using sat S by auto
    qed
  qed
  have 2: "solver_inv F0 (?S⦇orig := ?O', learnt := ?L'⦈)"
    using inv_reduce[OF 1, of ?L'] S by auto
  have "α (drop_refs (insert r R) (remove_eff cs r)) = ?S⦇orig := ?O', learnt := ?L'⦈"
    by (simp add: alpha_drop_refs α_def rootlen_def)
  with 2 show ?thesis by simp
qed

section ‹Cleaning watch lists (3.3.9, 3.3.10)›

definition clean_watch_eff :: "cst ⇒ nat ⇒ cst" where
  "clean_watch_eff cs x =
     cs⦇wl := (wl cs)[x := (filter (λw. c_mark (aclause (ar cs) (wref w)) ≠ 1) (fst (wl cs ! x)), False)]⦈"

lemma W5_mark_alive:
  assumes "W5 cs" "r ∈ arefs (ar cs)"
  shows "c_mark (aclause (ar cs) r) ≠ 1 ⟷ alive (ar cs) r"
proof -
  have aw: "arena_wf (ar cs)" using assms(1) by (simp add: W5_def)
  have "a_slots (ar cs) ! aidx (ar cs) r ∈ set (a_slots (ar cs))" using aidx_props[OF aw assms(2)] by simp
  then show ?thesis using assms by (auto simp: W5_def alive_def aclause_def)
qed

lemma count_list_filter_wref:
  "(∀w∈set xs. wref w = r ⟶ P w) ⟹ count_list (map wref (filter P xs)) r = count_list (map wref xs) r"
  by (induction xs) auto

lemma clean_watch_sel [simp]:
  "length (wl (clean_watch_eff cs x)) = length (wl cs)"
  "ar (clean_watch_eff cs x) = ar cs" "trail (clean_watch_eff cs x) = trail cs"
  "tlim (clean_watch_eff cs x) = tlim cs" "dirties (clean_watch_eff cs x) = dirties cs"
  by (simp_all add: clean_watch_eff_def)

lemma clean_watch_eq: "∃W. clean_watch_eff cs x = cs⦇wl := W⦈"
  by (auto simp: clean_watch_eff_def)

lemma upd_wl_frame:
  assumes "length W = length (wl cs)" "solver_wf cs"
  shows "W0 (cs⦇wl := W⦈)" "W1 (cs⦇wl := W⦈)" "W2 (cs⦇wl := W⦈)" "W3 (cs⦇wl := W⦈)" "W4 (cs⦇wl := W⦈)"
    "W5 (cs⦇wl := W⦈)" "W7 (cs⦇wl := W⦈)" "W8 (cs⦇wl := W⦈)" "W9 (cs⦇wl := W⦈)"
    "W10 (cs⦇wl := W⦈)" "W11 (cs⦇wl := W⦈)" "α (cs⦇wl := W⦈) = α cs"
  using solver_wfD[OF assms(2)] assms(1)
    W0_cong[of "cs⦇wl := W⦈" cs] W1_cong[of "cs⦇wl := W⦈" cs] W2_cong[of "cs⦇wl := W⦈" cs]
    W3_cong[of "cs⦇wl := W⦈" cs] W4_cong[of "cs⦇wl := W⦈" cs] bcp_W5_cong[of "cs⦇wl := W⦈" cs]
    W7_cong[of "cs⦇wl := W⦈" cs] W8_cong[of "cs⦇wl := W⦈" cs] bcp_W9_cong[of "cs⦇wl := W⦈" cs]
    bcp_W10_cong[of "cs⦇wl := W⦈" cs] bcp_W11_cong[of "cs⦇wl := W⦈" cs]
  by (simp_all add: α_def rootlen_def clits_def cl_def)

theorem clean_watch_wf:
  assumes wf: "solver_wf cs" and x: "x < 2 * nv cs"
  shows "solver_wf (clean_watch_eff cs x)"
    "¬ snd (wl (clean_watch_eff cs x) ! x)"
    "y ≠ x ⟹ wl (clean_watch_eff cs x) ! y = wl cs ! y"
    "α (clean_watch_eff cs x) = α cs"
proof -
  note w = solver_wfD[OF wf]
  let ?P = "λw. c_mark (aclause (ar cs) (wref w)) ≠ 1"
  let ?W = "(wl cs)[x := (filter ?P (fst (wl cs ! x)), False)]"
  have ce: "clean_watch_eff cs x = cs⦇wl := ?W⦈" by (simp add: clean_watch_eff_def)
  have lw: "length (wl cs) = 2 * nv cs" using w(1) by (simp add: W0_def)
  have lW: "length ?W = length (wl cs)" by simp
  have nth: "?W ! y = (if y = x then (filter ?P (fst (wl cs ! x)), False) else wl cs ! y)" for y
    using x lw by simp
  show "¬ snd (wl (clean_watch_eff cs x) ! x)" "y ≠ x ⟹ wl (clean_watch_eff cs x) ! y = wl cs ! y"
    using nth ce by simp_all
  note F = upd_wl_frame[OF lW wf]
  show "α (clean_watch_eff cs x) = α cs" using F(12) ce by simp
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using w(7) unfolding W6_def by blast+
  have C1: "∀y<2 * nv cs. ∀w∈set (fst (?W ! y)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int y ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (?W ! y))"
  proof (intro allI impI ballI)
    fix y w assume y: "y < 2 * nv cs" and wy: "w ∈ set (fst (?W ! y))"
    show "wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int y ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (?W ! y))"
    proof (cases "y = x")
      case True
      then have w0: "w ∈ set (fst (wl cs ! x))" "?P w" using wy nth by auto
      note ww = W6c(1)[rule_format, OF x w0(1)]
      have "alive (ar cs) (wref w)" using W5_mark_alive[OF w(6)] ww w0(2) by blast
      then show ?thesis using ww True by simp
    next
      case False
      then show ?thesis using W6c(1) y wy nth by simp
    qed
  qed
  have C2: "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (?W ! nat (lit_neg (clits cs r ! k))))) r = 1"
  proof (intro allI impI ballI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
    have "∀w∈set (fst (wl cs ! x)). wref w = r ⟶ ?P w"
      using W5_mark_alive[OF w(6)] W5_alive[OF w(6) r] by (auto simp: alive_def)
    then show "count_list (map wref (fst (?W ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W6c(2) r k nth count_list_filter_wref by (cases "nat (lit_neg (clits cs r ! k)) = x") auto
  qed
  have C3: "∀y<2 * nv cs. snd (?W ! y) ⟶ int y ∈ set (dirties cs)"
    using W6c(3) nth by simp
  have "W6 (cs⦇wl := ?W⦈)" unfolding W6_def using C1 C2 C3 by (simp add: clits_def cl_def db_refs_def)
  then show "solver_wf (clean_watch_eff cs x)" using F ce by (simp add: solver_wf_def)
qed

definition clean_step :: "cst ⇒ int ⇒ cst" where
  "clean_step cs x = (if snd (wl cs ! nat x) then clean_watch_eff cs (nat x) else cs)"

definition clean_all_eff :: "cst ⇒ cst" where
  "clean_all_eff cs = (foldl clean_step cs (dirties cs))⦇dirties := []⦈"

lemma clean_fold:
  assumes "solver_wf cs" "∀x∈set ds. 0 ≤ x ∧ x < 2 * int (nv cs)"
  shows "solver_wf (foldl clean_step cs ds) ∧ (∃W. foldl clean_step cs ds = cs⦇wl := W⦈) ∧
         (∀y. snd (wl (foldl clean_step cs ds) ! y) ⟶ snd (wl cs ! y) ∧ int y ∉ set ds)"
  using assms
proof (induction ds arbitrary: cs)
  case Nil
  show ?case
  proof (intro conjI)
    show "solver_wf (foldl clean_step cs [])" using Nil by simp
    show "∃W. foldl clean_step cs [] = cs⦇wl := W⦈" by (rule exI[of _ "wl cs"]) simp
  qed simp
next
  case (Cons d ds)
  let ?c = "clean_step cs d"
  have d: "nat d < 2 * nv cs" "int (nat d) = d" using Cons.prems(2) by auto
  have c: "solver_wf ?c ∧ (∃W. ?c = cs⦇wl := W⦈) ∧ (∀y. snd (wl ?c ! y) ⟶ snd (wl cs ! y) ∧ y ≠ nat d)"
  proof (cases "snd (wl cs ! nat d)")
    case True
    note CW = clean_watch_wf[OF Cons.prems(1) d(1)]
    have e: "?c = clean_watch_eff cs (nat d)" using True by (simp add: clean_step_def)
    have A: "∀y. snd (wl ?c ! y) ⟶ snd (wl cs ! y) ∧ y ≠ nat d"
    proof (intro allI impI)
      fix y assume "snd (wl ?c ! y)"
      then show "snd (wl cs ! y) ∧ y ≠ nat d" using e CW(2) CW(3)[of y] by (cases "y = nat d") auto
    qed
    have B: "∃W. ?c = cs⦇wl := W⦈" using e clean_watch_eq by metis
    have C: "solver_wf ?c" using e CW(1) by simp
    show ?thesis by (rule conjI[OF C conjI[OF B A]])
  next
    case False
    then have e: "?c = cs" by (simp add: clean_step_def)
    have A: "∀y. snd (wl ?c ! y) ⟶ snd (wl cs ! y) ∧ y ≠ nat d" using e False by auto
    have B: "∃W. ?c = cs⦇wl := W⦈" using e by (intro exI[of _ "wl cs"]) simp
    have C: "solver_wf ?c" using e Cons.prems(1) by simp
    show ?thesis by (rule conjI[OF C conjI[OF B A]])
  qed
  then obtain W where W: "?c = cs⦇wl := W⦈" by blast
  have nvc: "nv ?c = nv cs" using W by simp
  have IH: "solver_wf (foldl clean_step ?c ds) ∧ (∃W. foldl clean_step ?c ds = ?c⦇wl := W⦈) ∧
         (∀y. snd (wl (foldl clean_step ?c ds) ! y) ⟶ snd (wl ?c ! y) ∧ int y ∉ set ds)"
    using Cons.IH[of ?c] c Cons.prems(2) nvc by simp
  show ?case
  proof (intro conjI)
    show "solver_wf (foldl clean_step cs (d # ds))" using IH by simp
    show "∃W. foldl clean_step cs (d # ds) = cs⦇wl := W⦈" using IH W by auto
    show "∀y. snd (wl (foldl clean_step cs (d # ds)) ! y) ⟶ snd (wl cs ! y) ∧ int y ∉ set (d # ds)"
      using IH c d(2) by auto
  qed
qed

theorem clean_all_wf:
  assumes wf: "solver_wf cs"
  shows "solver_wf (clean_all_eff cs)" "∀x. ¬ snd (wl (clean_all_eff cs) ! x) ∨ 2 * nv cs ≤ x"
    "dirties (clean_all_eff cs) = []" "α (clean_all_eff cs) = α cs"
    "∃W. clean_all_eff cs = cs⦇wl := W, dirties := []⦈"
proof -
  note w = solver_wfD[OF wf]
  have rng: "∀x∈set (dirties cs). 0 ≤ x ∧ x < 2 * int (nv cs)" using w(1) by (simp add: W0_def)
  note CF = clean_fold[OF wf rng]
  obtain W where W: "foldl clean_step cs (dirties cs) = cs⦇wl := W⦈" using CF by blast
  have ca: "clean_all_eff cs = cs⦇wl := W, dirties := []⦈" by (simp add: clean_all_eff_def W)
  then show "∃W. clean_all_eff cs = cs⦇wl := W, dirties := []⦈" by blast
  show "dirties (clean_all_eff cs) = []" "α (clean_all_eff cs) = α cs"
    using ca by (simp_all add: α_def rootlen_def clits_def cl_def)
  have nd: "¬ snd (W ! y)" if "y < 2 * nv cs" for y
  proof
    assume "snd (W ! y)"
    then have "snd (wl cs ! y)" "int y ∉ set (dirties cs)" using CF W by auto
    with w(7) that show False by (auto simp: W6_def)
  qed
  show "∀x. ¬ snd (wl (clean_all_eff cs) ! x) ∨ 2 * nv cs ≤ x"
  proof
    fix x show "¬ snd (wl (clean_all_eff cs) ! x) ∨ 2 * nv cs ≤ x"
      using nd[of x] ca by (cases "x < 2 * nv cs") auto
  qed
  have wfW: "solver_wf (cs⦇wl := W⦈)" using CF W by simp
  note ww = solver_wfD[OF wfW]
  let ?c = "cs⦇wl := W, dirties := []⦈"
  have "W6 ?c" using ww(7) nd unfolding W6_def by (simp add: clits_def cl_def db_refs_def)
  moreover have "W0 ?c" using ww(1) by (simp add: W0_def dl_def)
  moreover have "W1 ?c" "W2 ?c" "W3 ?c" "W4 ?c" "W5 ?c" "W7 ?c" "W8 ?c" "W9 ?c" "W10 ?c" "W11 ?c"
    using ww W1_cong[of ?c "cs⦇wl := W⦈"] W2_cong[of ?c "cs⦇wl := W⦈"] W3_cong[of ?c "cs⦇wl := W⦈"]
      W4_cong[of ?c "cs⦇wl := W⦈"] bcp_W5_cong[of ?c "cs⦇wl := W⦈"] W7_cong[of ?c "cs⦇wl := W⦈"]
      W8_cong[of ?c "cs⦇wl := W⦈"] bcp_W9_cong[of ?c "cs⦇wl := W⦈"] bcp_W10_cong[of ?c "cs⦇wl := W⦈"]
      bcp_W11_cong[of ?c "cs⦇wl := W⦈"] by simp_all
  ultimately show "solver_wf (clean_all_eff cs)" using ca by (simp add: solver_wf_def)
qed

section ‹Adding a clause: the abstraction›

text ‹‹ms_solver_add_clause› pushes the new reference to ‹clauses› and
  attaches it; ‹search_conflict› pushes the learnt clause to ‹learnts› and
  attaches it. Attachment leaves ‹α› unchanged (‹attach_alpha›); the pushes
  are ‹inv_add_clause› and ‹inv_learn›.›
lemma alpha_push_cls: "α (cs⦇cls := cls cs @ [r]⦈) = (α cs)⦇orig := orig (α cs) @ [clits cs r]⦈"
  by (simp add: α_def rootlen_def clits_def cl_def)

lemma alpha_push_lrn: "α (cs⦇lrn := lrn cs @ [r]⦈) = (α cs)⦇learnt := learnt (α cs) @ [clits cs r]⦈"
  by (simp add: α_def rootlen_def clits_def cl_def)

theorem add_clause_alpha:
  assumes "solver_inv F0 (α cs)"
    and "∀σ. extends σ (root (α cs)) ⟶ clause_true σ C ⟷ models σ [clits cs r]"
  shows "solver_inv (F0 @ [C]) (α (attach_eff (cs⦇cls := cls cs @ [r]⦈) r))"
  using inv_add_clause[OF assms] by (simp add: alpha_push_cls)

theorem learn_alpha:
  assumes "solver_inv F0 (α cs)" "F0 ⊨c clits cs r"
  shows "solver_inv F0 (α (attach_eff (cs⦇lrn := lrn cs @ [r]⦈) r))"
  using inv_learn[OF assms] by (simp add: alpha_push_lrn)

section ‹Permuting the literals of a clause (propagate, 181 and 197-198)›

definition set_lits :: "cst ⇒ 32 word ⇒ lit list ⇒ cst" where
  "set_lits cs r L' = cs⦇ar := aupd (ar cs) r (λs. s⦇s_cl := (s_cl s)⦇c_lits := L'⦈⦈)⦈"

lemma set_lits_sel [simp]:
  "trail (set_lits cs r L') = trail cs" "tlim (set_lits cs r L') = tlim cs"
  "nv (set_lits cs r L') = nv cs" "ok (set_lits cs r L') = ok cs" "qh (set_lits cs r L') = qh cs"
  "lvl (set_lits cs r L') = lvl cs" "ass (set_lits cs r L') = ass cs" "rsn (set_lits cs r L') = rsn cs"
  "cls (set_lits cs r L') = cls cs" "lrn (set_lits cs r L') = lrn cs" "wl (set_lits cs r L') = wl cs"
  "dec (set_lits cs r L') = dec cs" "failed (set_lits cs r L') = failed cs" "seen (set_lits cs r L') = seen cs"
  "hp (set_lits cs r L') = hp cs" "hix (set_lits cs r L') = hix cs" "hooks (set_lits cs r L') = hooks cs"
  "tcap (set_lits cs r L') = tcap cs" "pol (set_lits cs r L') = pol cs" "act (set_lits cs r L') = act cs"
  "dirties (set_lits cs r L') = dirties cs" "ctr (set_lits cs r L') = ctr cs"
  "db_refs (set_lits cs r L') = db_refs cs"
  by (simp_all add: set_lits_def db_refs_def)

lemma set_lits_props:
  assumes aw: "arena_wf (ar cs)" and arr: "r ∈ arefs (ar cs)"
  shows "arefs (ar (set_lits cs r L')) = arefs (ar cs)"
    "alive (ar (set_lits cs r L')) = alive (ar cs)"
    "r' ∈ arefs (ar cs) ⟹ clits (set_lits cs r L') r' = (if r' = r then L' else clits cs r')"
    "r' ∈ arefs (ar cs) ⟹ c_learnt (cl (set_lits cs r L') r') = c_learnt (cl cs r')"
    "r' ∈ arefs (ar cs) ⟹ c_mark (cl (set_lits cs r L') r') = c_mark (cl cs r')"
proof -
  let ?f = "λs. s⦇s_cl := (s_cl s)⦇c_lits := L'⦈⦈"
  note P = aupd_props[of ?f "ar cs" r, OF _ aw arr, simplified]
  show "arefs (ar (set_lits cs r L')) = arefs (ar cs)" using P(2) by (simp add: set_lits_def)
  show "alive (ar (set_lits cs r L')) = alive (ar cs)"
  proof
    fix r'
    show "alive (ar (set_lits cs r L')) r' = alive (ar cs) r'"
    proof (cases "r' ∈ arefs (ar cs)")
      case True then show ?thesis using P by (cases "r' = r") (simp_all add: alive_def set_lits_def)
    next
      case False then show ?thesis using P(2) by (simp add: alive_def set_lits_def)
    qed
  qed
  assume "r' ∈ arefs (ar cs)"
  then show "clits (set_lits cs r L') r' = (if r' = r then L' else clits cs r')"
    "c_learnt (cl (set_lits cs r L') r') = c_learnt (cl cs r')"
    "c_mark (cl (set_lits cs r L') r') = c_mark (cl cs r')"
    using P by (cases "r' = r"; simp add: set_lits_def clits_def cl_def aclause_def)+
qed

lemma arena_wf_set_lits:
  assumes "arena_wf (ar cs)" "r ∈ arefs (ar cs)" "¬ a_xfield (ar cs)" "length L' = length (clits cs r)"
  shows "arena_wf (ar (set_lits cs r L'))"
proof -
  let ?f = "λs. s⦇s_cl := (s_cl s)⦇c_lits := L'⦈⦈"
  have i: "aidx (ar cs) r < length (a_slots (ar cs))" using aidx_props[OF assms(1,2)] by simp
  define g :: "aslot ⇒ nat" where "g = (λs. if s_freed s then csize (s_cl s) else 0)"
  let ?xs = "a_slots (ar cs)" and ?j = "aidx (ar cs) r"
  have e1: "g (?f (?xs ! ?j)) = g (?xs ! ?j)" using assms(4) by (simp add: g_def csize_def clits_def cl_def aclause_def)
  have "map g (a_slots (aupd (ar cs) r ?f)) = (map g ?xs)[?j := g (?xs ! ?j)]"
    by (simp add: aupd_def map_update e1 del: list_update_id)
  also have "… = map g ?xs" using i by (metis list_update_id nth_map)
  finally have g: "map (λs. if s_freed s then csize (s_cl s) else 0) (a_slots (aupd (ar cs) r ?f)) =
           map (λs. if s_freed s then csize (s_cl s) else 0) (a_slots (ar cs))" by (simp add: g_def)
  have W: "a_wasted (ar cs) = sum_freed (a_slots (aupd (ar cs) r ?f))"
    using assms(1) g by (simp add: arena_wf_def sum_freed_filter sum_freed_def)
  have "arena_wf ((aupd (ar cs) r ?f)⦇a_wasted := a_wasted (ar cs)⦈)"
    by (rule arena_wf_aupd[OF assms(1-3) _ _ _ _ _ W]) (use assms(4) in ‹simp_all add: clits_def cl_def aclause_def›)
  moreover have "(aupd (ar cs) r ?f)⦇a_wasted := a_wasted (ar cs)⦈ = aupd (ar cs) r ?f"
    by (simp add: aupd_def)
  ultimately show ?thesis by (simp add: set_lits_def)
qed

lemma aupd_set: "set (a_slots (aupd A r f)) ⊆ insert (f (a_slots A ! aidx A r)) (set (a_slots A))"
  by (simp add: aupd_def set_update_subset_insert)

lemma aupd_slot_mem: "arena_wf A ⟹ r ∈ arefs A ⟹ a_slots A ! aidx A r ∈ set (a_slots A)"
  using aidx_props by simp

lemma mset_lits:
  assumes "mset L' = mset L"
  shows "length L' = length L" "set L' = set L" "distinct (map lit_var L') ⟷ distinct (map lit_var L)"
proof -
  show "length L' = length L" "set L' = set L" using assms by (auto dest: mset_eq_length mset_eq_setD)
  show "distinct (map lit_var L') ⟷ distinct (map lit_var L)"
    using assms by (intro mset_eq_imp_distinct_iff) simp
qed

text ‹Permuting the literals of a database clause that is not a reason keeps
  every conjunct except W6 and W7, which depend on the watched positions.›
theorem perm_wf:
  assumes wf: "solver_wf_m7 cs" and rdb: "r ∈ db_refs cs" and pm: "mset L' = mset (clits cs r)"
    and nr: "∀i<length (trail cs). rsn cs ! lit_var (trail cs ! i) ≠ r"
  shows "W0 (set_lits cs r L')" "W1 (set_lits cs r L')" "W2 (set_lits cs r L')" "W3 (set_lits cs r L')"
    "W4 (set_lits cs r L')" "W5 (set_lits cs r L')" "W8 (set_lits cs r L')" "W9 (set_lits cs r L')"
    "W10 (set_lits cs r L')" "W11 (set_lits cs r L')"
proof -
  note w = solver_wf_m7D[OF wf]
  let ?c = "set_lits cs r L'"
  have aw: "arena_wf (ar cs)" and nx: "¬ a_xfield (ar cs)" and nrl: "∀s∈set (a_slots (ar cs)). ¬ s_reloced s"
    using w(6) by (auto simp: W5_def)
  have arr: "r ∈ arefs (ar cs)" using W5_alive[OF w(6) rdb] by (simp add: alive_def)
  note SP = set_lits_props[OF aw arr, where L'=L']
  note MLs = mset_lits[OF pm]
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r'
    using W5_alive[OF w(6) that] by (simp add: alive_def)
  show "W0 ?c" "W1 ?c" "W2 ?c" "W3 ?c" "W8 ?c" "W9 ?c" "W11 ?c"
    using w W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W3_cong[of ?c cs] W8_cong[of ?c cs]
      bcp_W9_cong[of ?c cs] bcp_W11_cong[of ?c cs] by simp_all
  show "W4 ?c"
    unfolding W4_def
  proof (intro allI impI)
    fix i assume "i < length (trail ?c)"
    then have i: "i < length (trail cs)" by simp
    have q: "rsn cs ! lit_var (trail cs ! i) ≠ r" using nr i by blast
    have old: "(rsn cs ! lit_var (trail cs ! i) ≠ cref_undef ⟶
              alive (ar cs) (rsn cs ! lit_var (trail cs ! i)) ∧ rsn cs ! lit_var (trail cs ! i) ∈ db_refs cs ∧
              clits cs (rsn cs ! lit_var (trail cs ! i)) ! 0 = trail cs ! i ∧
              (∀l'∈set (tl (clits cs (rsn cs ! lit_var (trail cs ! i)))). lit_neg l' ∈ set (take i (trail cs)))) ∧
            (rsn cs ! lit_var (trail cs ! i) = cref_undef ∧ 0 < lv cs (lit_var (trail cs ! i)) ⟶
              i = nat (tlim cs ! (lv cs (lit_var (trail cs ! i)) - 1)))"
      using w(5) i unfolding W4_def by blast
    have lvc: "lv ?c = lv cs" by (simp add: lv_def fun_eq_iff)
    have "clits ?c (rsn cs ! lit_var (trail cs ! i)) = clits cs (rsn cs ! lit_var (trail cs ! i))"
      if "rsn cs ! lit_var (trail cs ! i) ≠ cref_undef"
      using old that q SP(3) dba by simp
    then show "(rsn ?c ! lit_var (trail ?c ! i) ≠ cref_undef ⟶
              alive (ar ?c) (rsn ?c ! lit_var (trail ?c ! i)) ∧ rsn ?c ! lit_var (trail ?c ! i) ∈ db_refs ?c ∧
              clits ?c (rsn ?c ! lit_var (trail ?c ! i)) ! 0 = trail ?c ! i ∧
              (∀l'∈set (tl (clits ?c (rsn ?c ! lit_var (trail ?c ! i)))). lit_neg l' ∈ set (take i (trail ?c)))) ∧
            (rsn ?c ! lit_var (trail ?c ! i) = cref_undef ∧ 0 < lv ?c (lit_var (trail ?c ! i)) ⟶
              i = nat (tlim ?c ! (lv ?c (lit_var (trail ?c ! i)) - 1)))"
      using old SP(2) lvc by simp
  qed
  show "W5 ?c"
  proof -
    have W5c: "distinct (cls cs @ lrn cs)" "{r. alive (ar cs) r} = db_refs cs"
      "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
      "∀r∈db_refs cs. 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
      "∀s∈set (a_slots (ar cs)). s_freed s ⟷ c_mark (s_cl s) = 1"
      using w(6) by (simp_all add: W5_def)
    have awc: "arena_wf (ar ?c)" by (rule arena_wf_set_lits[OF aw arr nx MLs(1)])
    have st: "set (a_slots (ar ?c)) ⊆ insert ((a_slots (ar cs) ! aidx (ar cs) r)⦇s_cl := (s_cl (a_slots (ar cs) ! aidx (ar cs) r))⦇c_lits := L'⦈⦈) (set (a_slots (ar cs)))"
      unfolding set_lits_def by simp (rule aupd_set)
    have s0: "a_slots (ar cs) ! aidx (ar cs) r ∈ set (a_slots (ar cs))" by (rule aupd_slot_mem[OF aw arr])
    have nrc: "∀s∈set (a_slots (ar ?c)). ¬ s_reloced s"
    proof
      fix s assume "s ∈ set (a_slots (ar ?c))"
      then show "¬ s_reloced s" using st nrl s0 by auto
    qed
    have fmc: "∀s∈set (a_slots (ar ?c)). s_freed s ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume "s ∈ set (a_slots (ar ?c))"
      then show "s_freed s ⟷ c_mark (s_cl s) = 1" using st W5c(6) s0 by auto
    qed
    have cl5: "∀r'∈db_refs cs. 2 ≤ length (clits ?c r') ∧ distinct (map lit_var (clits ?c r')) ∧
                     (∀l∈set (clits ?c r'). valid_lit (nv cs) l) ∧ c_mark (cl ?c r') = 0"
      using W5c(5) SP(3,5) dba MLs by auto
    have lr: "∀r∈set (cls cs). ¬ c_learnt (cl ?c r)" "∀r∈set (lrn cs). c_learnt (cl ?c r)"
      using W5c(3,4) SP(4) dba by (auto simp: db_refs_def)
    have xc: "¬ a_xfield (ar ?c)" using nx by (simp add: set_lits_def)
    show ?thesis unfolding W5_def using awc xc nrc W5c(1,2) SP(2) cl5 lr fmc by simp
  qed
  show "W10 ?c"
  proof -
    have "length (clits ?c r') = length (clits cs r')" if "r' ∈ db_refs cs" for r'
      using SP(3)[OF dba[OF that]] MLs(1) by simp
    then have "(∑r'∈set (cls cs). length (clits ?c r')) = (∑r'∈set (cls cs). length (clits cs r'))"
      "(∑r'∈set (lrn cs). length (clits ?c r')) = (∑r'∈set (lrn cs). length (clits cs r'))"
      by (auto intro!: sum.cong simp: db_refs_def)
    then show ?thesis using w(10) by (simp add: W10_def)
  qed
qed

lemma pair_conj_cong: "{a', b'} = {a, b} ⟹ (Φ a' ∧ Φ b') ⟷ (Φ a ∧ Φ b)"
  by (auto simp: doubleton_eq_iff)

lemma all2_conv: "(∀k<(2::nat). Φ k) ⟷ Φ 0 ∧ Φ 1"
  by (auto simp: less_2_cases_iff)

text ‹A permutation that keeps the pair of watched literals keeps W6 and
  every two-watched-literal statement.›
lemma perm01_eqs:
  assumes "W5 cs" "r ∈ db_refs cs" "mset L' = mset (clits cs r)"
    and p01: "{L' ! 0, L' ! 1} = {clits cs r ! 0, clits cs r ! 1}"
  shows "⋀r'. r' ∈ arefs (ar cs) ⟹ set (clits (set_lits cs r L') r') = set (clits cs r')"
    "⋀r'. r' ∈ arefs (ar cs) ⟹ {lit_neg (clits (set_lits cs r L') r' ! 0), lit_neg (clits (set_lits cs r L') r' ! 1)} =
                               {lit_neg (clits cs r' ! 0), lit_neg (clits cs r' ! 1)}"
    "⋀r' Ψ. r' ∈ arefs (ar cs) ⟹ (∀k<2. Ψ (clits (set_lits cs r L') r' ! k)) ⟷ (∀k<2. Ψ (clits cs r' ! k))"
proof -
  have aw: "arena_wf (ar cs)" using assms(1) by (simp add: W5_def)
  have arr: "r ∈ arefs (ar cs)" using W5_alive[OF assms(1,2)] by (simp add: alive_def)
  note SP = set_lits_props[OF aw arr, where L'=L']
  note MLs = mset_lits[OF assms(3)]
  fix r' assume r': "r' ∈ arefs (ar cs)"
  show "set (clits (set_lits cs r L') r') = set (clits cs r')" using SP(3)[OF r'] MLs by simp
  show "{lit_neg (clits (set_lits cs r L') r' ! 0), lit_neg (clits (set_lits cs r L') r' ! 1)} =
        {lit_neg (clits cs r' ! 0), lit_neg (clits cs r' ! 1)}"
    using SP(3)[OF r'] p01 by (auto simp: doubleton_eq_iff)
  fix Ψ
  show "(∀k<2. Ψ (clits (set_lits cs r L') r' ! k)) ⟷ (∀k<2. Ψ (clits cs r' ! k))"
    unfolding all2_conv using SP(3)[OF r'] pair_conj_cong[OF p01, of Ψ] by simp
qed

section ‹Enqueueing a propagated literal (3.2.10, used by propagate)›

text ‹The effect of ‹ms_solver_unchecked_enqueue(p, l, r)›. (Defined here
  locally; ‹Assign_Steps› has its own copy, to be unified.)›
text ‹‹enq› is ‹Assign_Steps.enq› (same definition).›

lemma enq_sel [simp]:
  "ar (enq cs l r) = ar cs" "tlim (enq cs l r) = tlim cs" "nv (enq cs l r) = nv cs" "ok (enq cs l r) = ok cs"
  "qh (enq cs l r) = qh cs" "cls (enq cs l r) = cls cs" "lrn (enq cs l r) = lrn cs" "wl (enq cs l r) = wl cs"
  "dec (enq cs l r) = dec cs" "failed (enq cs l r) = failed cs" "seen (enq cs l r) = seen cs"
  "hp (enq cs l r) = hp cs" "hix (enq cs l r) = hix cs" "hooks (enq cs l r) = hooks cs"
  "tcap (enq cs l r) = tcap cs" "pol (enq cs l r) = pol cs" "act (enq cs l r) = act cs"
  "dirties (enq cs l r) = dirties cs" "ctr (enq cs l r) = ctr cs" "trail (enq cs l r) = trail cs @ [l]"
  "db_refs (enq cs l r) = db_refs cs" "clits (enq cs l r) = clits cs" "cl (enq cs l r) = cl cs"
  "dl (enq cs l r) = dl cs"
  by (simp_all add: enq_def db_refs_def clits_def cl_def fun_eq_iff dl_def)

lemma unassigned_var:
  assumes "W1 cs" "lit_ok l" "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)"
  shows "lit_var l ∉ lit_var ` set (trail cs)"
proof
  assume "lit_var l ∈ lit_var ` set (trail cs)"
  then obtain m where m: "m ∈ set (trail cs)" "lit_var m = lit_var l" by auto
  with lit_same_var_cases[OF assms(2) W1_lit_ok[OF assms(1) m(1)]] assms(3,4) show False by auto
qed

lemma enq_lv:
  assumes "u ≠ lit_var l"
  shows "lv (enq cs l r) u = lv cs u"
  using assms by (simp add: enq_def lv_def)

lemma level_at_len:
  assumes "W2 cs" "length (trail cs) ≤ i"
  shows "level_at cs i = dl cs"
proof -
  have "{k. k < dl cs ∧ nat (tlim cs ! k) ≤ i} = {..<dl cs}" using assms by (auto simp: W2_def)
  then show ?thesis by (simp add: level_at_def)
qed

theorem bcp_enq_wf:
  assumes wf: "solver_wf_m7 cs" and vl: "valid_lit (nv cs) l"
    and un: "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)"
    and rdb: "r ∈ db_refs cs" and r0: "clits cs r ! 0 = l"
    and rf: "∀l'∈set (tl (clits cs r)). lit_neg l' ∈ set (trail cs)"
  shows "solver_wf_m7 (enq cs l r)"
proof -
  note w = solver_wf_m7D[OF wf]
  let ?c = "enq cs l r" and ?v = "lit_var l" and ?M = "trail cs"
  have v: "?v < nv cs" using vl by (simp add: valid_lit_def)
  have nv: "?v ∉ lit_var ` set ?M" using unassigned_var[OF w(2) valid_lit_ok[OF vl] un] .
  have neq: "lit_var m ≠ ?v" if "m ∈ set ?M" for m using nv that by (metis rev_image_eqI)
  have lens: "length (ass cs) = nv cs" "length (rsn cs) = nv cs" "length (lvl cs) = nv cs"
    using w(1) by (simp_all add: W0_def)
  have ass': "ass ?c ! u = (if u = ?v then (if lit_sign l then 1 else 0) else ass cs ! u)" if "u < nv cs" for u
    using that lens by (simp add: enq_def)
  have rsn': "rsn ?c ! u = (if u = ?v then r else rsn cs ! u)" if "u < nv cs" for u
    using that lens by (simp add: enq_def)
  have lvl': "lvl ?c ! u = (if u = ?v then int (dl cs) else lvl cs ! u)" if "u < nv cs" for u
    using that lens by (simp add: enq_def)
  have mv: "lit_var m < nv cs" if "m ∈ set ?M" for m using W1_valid[OF w(2) that] by (simp add: valid_lit_def)
  have W0c: "W0 ?c"
    using w(1) v unfolding W0_def by (auto simp: enq_def nth_list_update dl_def)
  have W1c: "W1 ?c"
  proof -
    have "trail_consistent (?M @ [l])"
      using W1_trail_consistent[OF w(2)] nv valid_lit_ok[OF vl] by (auto simp: trail_consistent_def)
    moreover have "∀m∈set (?M @ [l]). valid_lit (nv cs) m" using w(2) vl by (auto simp: W1_def)
    moreover have "∀m∈set (?M @ [l]). ass ?c ! lit_var m = (if lit_sign m then 1 else 0)"
      using W1_ass[OF w(2)] ass' neq mv v by auto
    moreover have "∀u<nv cs. ass ?c ! u ≠ 2 ⟶ u ∈ lit_var ` set (?M @ [l])"
      using w(2) ass' unfolding W1_def by auto
    ultimately show ?thesis by (simp add: W1_def)
  qed
  have W2c: "W2 ?c"
  proof -
    have "∀k<dl cs. 0 ≤ tlim cs ! k ∧ nat (tlim cs ! k) ≤ length (?M @ [l])" using w(3) by (auto simp: W2_def)
    moreover have "lvl ?c ! lit_var ((?M @ [l]) ! i) = int (level_at ?c i)" if "i < length (?M @ [l])" for i
    proof (cases "i < length ?M")
      case True
      then have "?M ! i ∈ set ?M" by simp
      then show ?thesis using True lvl' neq mv w(3)
        by (simp add: nth_append W2_def level_at_def dl_def)
    next
      case False
      then have "i = length ?M" using that by simp
      then show ?thesis using lvl' v level_at_len[OF w(3), of i] by (simp add: level_at_def dl_def)
    qed
    ultimately show ?thesis using w(3) by (simp add: W2_def dl_def)
  qed
  have W3c: "W3 ?c" using w(4) by (simp add: W3_def tlast_def split: if_splits)
  have W4c: "W4 ?c"
    unfolding W4_def
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    show "(rsn ?c ! lit_var (trail ?c ! i) ≠ cref_undef ⟶
              alive (ar ?c) (rsn ?c ! lit_var (trail ?c ! i)) ∧ rsn ?c ! lit_var (trail ?c ! i) ∈ db_refs ?c ∧
              clits ?c (rsn ?c ! lit_var (trail ?c ! i)) ! 0 = trail ?c ! i ∧
              (∀l'∈set (tl (clits ?c (rsn ?c ! lit_var (trail ?c ! i)))). lit_neg l' ∈ set (take i (trail ?c)))) ∧
            (rsn ?c ! lit_var (trail ?c ! i) = cref_undef ∧ 0 < lv ?c (lit_var (trail ?c ! i)) ⟶
              i = nat (tlim ?c ! (lv ?c (lit_var (trail ?c ! i)) - 1)))"
    proof (cases "i < length ?M")
      case True
      have m: "?M ! i ∈ set ?M" using True by simp
      have e: "trail ?c ! i = ?M ! i" "take i (trail ?c) = take i ?M" "rsn ?c ! lit_var (?M ! i) = rsn cs ! lit_var (?M ! i)"
        "lv ?c (lit_var (?M ! i)) = lv cs (lit_var (?M ! i))"
        using True rsn' neq[OF m] mv[OF m] enq_lv[OF neq[OF m]] by (simp_all add: nth_append)
      show ?thesis unfolding e(1) unfolding e(2-4) using w(5) True unfolding W4_def by simp
    next
      case False
      then have ii: "i = length ?M" using i by simp
      have e: "trail ?c ! i = l" "take i (trail ?c) = ?M" "rsn ?c ! ?v = r" using ii rsn' v by simp_all
      have "r ≠ cref_undef" using W5_db_ref_ne_undef[OF w(6) rdb] .
      then show ?thesis unfolding e(1) unfolding e(2,3) using W5_alive[OF w(6) rdb] rdb r0 rf by simp
    qed
  qed
  have rest: "W5 ?c" "W6 ?c" "W9 ?c" "W10 ?c" "W11 ?c"
    using w bcp_W5_cong[of ?c cs] bcp_W6_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W10_cong[of ?c cs] bcp_W11_cong[of ?c cs]
    by simp_all
  have W8c: "W8 ?c"
    using w(8) ass' unfolding W8_def by (auto split: if_splits)
  show ?thesis using W0c W1c W2c W3c W4c rest W8c by (simp add: solver_wf_m7_def)
qed

lemma enq_wl_inv:
  assumes "W1 cs" "Q ≤ length (trail cs)" "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)" "lit_ok l"
    and "wl_inv Q cs"
  shows "wl_inv Q (enq cs l r)"
proof -
  have nv: "lit_var l ∉ lit_var ` set (trail cs)" using unassigned_var[OF assms(1,5,3,4)] .
  have tk: "take Q (trail (enq cs l r)) = take Q (trail cs)" using assms(2) by simp
  show ?thesis unfolding wl_inv_def
  proof (intro ballI allI impI)
    fix r' k assume r': "r' ∈ db_refs (enq cs l r)" and k: "k < (2::nat)"
      and pr: "lit_neg (clits (enq cs l r) r' ! k) ∈ set (take Q (trail (enq cs l r)))"
    have pr0: "lit_neg (clits cs r' ! k) ∈ set (take Q (trail cs))" using pr tk by simp
    then obtain K where K: "K ∈ set (clits cs r')" "K ∈ set (trail cs)"
      "lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r' ! k))"
      using assms(6) r' k unfolding wl_inv_def by auto
    have "lit_var (clits cs r' ! k) ≠ lit_var l"
      using pr0 nv by (metis in_set_takeD lit_var_neg rev_image_eqI)
    moreover have "lit_var K ≠ lit_var l" using K(2) nv by (metis rev_image_eqI)
    ultimately show "∃K∈set (clits (enq cs l r) r'). K ∈ set (trail (enq cs l r)) ∧
        lv (enq cs l r) (lit_var K) ≤ lv (enq cs l r) (lit_var (clits (enq cs l r) r' ! k))"
      using K enq_lv by (intro bexI[of _ K]) auto
  qed
qed

section ‹Unit propagation (3.3.11)›

subsection ‹Levels of the propagated part of the trail›

lemma level_at_top:
  assumes "W2 cs" "tlast cs ≤ i"
  shows "level_at cs i = dl cs"
proof -
  have s: "sorted (map nat (tlim cs))" using assms(1) by (simp add: W2_def)
  have "nat (tlim cs ! k) ≤ i" if "k < dl cs" for k
  proof -
    have ne: "tlim cs ≠ []" using that by (auto simp: dl_def)
    then have "tlast cs = nat (tlim cs ! (dl cs - 1))" by (simp add: tlast_def dl_def last_conv_nth)
    moreover have "nat (tlim cs ! k) ≤ nat (tlim cs ! (dl cs - 1))"
      using sorted_nth_mono[OF s, of k "dl cs - 1"] that by (simp add: dl_def)
    ultimately show ?thesis using assms(2) by simp
  qed
  then have "{k. k < dl cs ∧ nat (tlim cs ! k) ≤ i} = {..<dl cs}" by auto
  then show ?thesis by (simp add: level_at_def)
qed

lemma lv_le_dl: "W1 cs ⟹ W2 cs ⟹ l ∈ set (trail cs) ⟹ lv cs (lit_var l) ≤ dl cs"
  using tpos_lit[of cs l] lv_trail[of cs "tpos cs (lit_var l)"] level_at_le_dl by metis

subsection ‹Loop invariants›

text ‹The two-watched-literal invariant while the watchers ‹P› of the
  current literal ‹p› are still pending (INVARIANTS.md 3.3.11, ‹wl_inv'›).›
definition wl_invP :: "nat ⇒ lit ⇒ watcher list ⇒ cst ⇒ bool" where
  "wl_invP Q p P cs ⟷
     (∀r∈db_refs cs. ∀k<2.
        lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧ ¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set P) ⟶
        (∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))))"

lemma wl_invP_Nil [simp]: "wl_invP Q p [] cs ⟷ wl_inv Q cs"
  by (simp add: wl_invP_def wl_inv_def)

text ‹Outer loop (164-220): all lists clean, the queue head ‹qh› propagated.›
definition PO :: "cst ⇒ bool" where
  "PO cs ⟷ solver_wf_m7 cs ∧ ok cs ∧ dirties cs = [] ∧ (∀y<2 * nv cs. ¬ snd (wl cs ! y)) ∧ wl_inv (qh cs) cs"

text ‹Inner loop (171-218) over the watchers of ‹p = trail ! (qh - 1)›: the
  logical list of ‹p› is ‹K @ P› (‹K› = ‹take j E›, the kept watchers; ‹P› =
  ‹drop i E›, the pending ones), see ‹phys_*› below for the physical array.›
definition PI :: "cst ⇒ lit ⇒ watcher list ⇒ watcher list ⇒ bool" where
  "PI cs p K P ⟷
     solver_wf_m7 cs ∧ ok cs ∧ dirties cs = [] ∧ (∀y<2 * nv cs. ¬ snd (wl cs ! y)) ∧
     0 < qh cs ∧ trail cs ! (qh cs - 1) = p ∧ tlast cs ≤ qh cs - 1 ∧
     fst (wl cs ! nat p) = K @ P ∧ wl_invP (qh cs) p P cs"

subsection ‹The physical entries array›

text ‹With ‹j ≤ i < end = length E›, writing ‹entries[j++] = w'› and ‹i++›
  turns the logical list ‹take j E @ drop i E› into ‹take j E @ w' # drop (i+1) E›;
  ‹i++› alone (the watcher moved) drops ‹E ! i›; the tail copy keeps it; at
  exit (‹i = end›) the size is set to ‹j› and the list is ‹take j E›.›
lemma phys_cur: "i < length E ⟹ drop i E = E ! i # drop (Suc i) E"
  by (simp add: Cons_nth_drop_Suc)

lemma phys_keep:
  assumes "j ≤ i" "i < length E"
  shows "take (Suc j) (E[j := w']) @ drop (Suc i) (E[j := w']) = take j E @ w' # drop (Suc i) E"
proof -
  have "take (Suc j) (E[j := w']) = take j E @ [w']" using assms by (simp add: take_Suc_conv_app_nth)
  moreover have "drop (Suc i) (E[j := w']) = drop (Suc i) E" using assms by simp
  ultimately show ?thesis by simp
qed

lemma phys_copy:
  assumes "j ≤ i" "i < length E"
  shows "take (Suc j) (E[j := E ! i]) @ drop (Suc i) (E[j := E ! i]) = take j E @ drop i E"
  using phys_keep[OF assms, of "E ! i"] phys_cur[OF assms(2)] by simp

lemma phys_exit: "take j E @ drop (length E) E = take j E"
  by simp

subsection ‹Entry, outer step and exits›

lemma PO_entry:
  assumes "solver_wf cs" "ok cs"
  shows "PO (clean_all_eff cs)"
proof -
  note C = clean_all_wf[OF assms(1)]
  obtain W where W: "clean_all_eff cs = cs⦇wl := W, dirties := []⦈" using C(5) by blast
  have "W7 (clean_all_eff cs)" using C(1) by (simp add: solver_wf_def)
  then have "wl_inv (qh (clean_all_eff cs)) (clean_all_eff cs)" using assms(2) W by (simp add: W7_def)
  moreover have "∀y<2 * nv (clean_all_eff cs). ¬ snd (wl (clean_all_eff cs) ! y)" using C(2) W by force
  ultimately show ?thesis using C(1,3) assms(2) W by (simp add: PO_def solver_wf_m7_iff)
qed

theorem PO_exit:
  assumes "PO cs" "qh cs = length (trail cs)"
  shows "solver_wf cs" "wl_inv (length (trail cs)) cs"
  using assms by (auto simp: PO_def solver_wf_m7_iff W7_def)

lemma PO_PI:
  assumes po: "PO cs" and q: "qh cs < length (trail cs)"
  shows "PI (cs⦇qh := Suc (qh cs)⦈) (trail cs ! qh cs) [] (fst (wl cs ! nat (trail cs ! qh cs)))"
proof -
  have m: "solver_wf_m7 cs" and wi: "wl_inv (qh cs) cs" using po by (simp_all add: PO_def)
  note w = solver_wf_m7D[OF m]
  let ?c = "cs⦇qh := Suc (qh cs)⦈" and ?p = "trail cs ! qh cs"
  have W3c: "W3 ?c" using w(4) q by (simp add: W3_def tlast_def split: if_splits)
  have mc: "solver_wf_m7 ?c"
    using w W3c W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W4_cong[of ?c cs] bcp_W5_cong[of ?c cs]
      bcp_W6_cong[of ?c cs] W8_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W10_cong[of ?c cs] bcp_W11_cong[of ?c cs]
    by (simp add: solver_wf_m7_def)
  have tl: "tlast ?c ≤ qh ?c - 1" using w(4) by (simp add: W3_def tlast_def split: if_splits)
  have tk: "take (Suc (qh cs)) (trail cs) = take (qh cs) (trail cs) @ [?p]" using q by (simp add: take_Suc_conv_app_nth)
  have "wl_invP (qh ?c) ?p (fst (wl cs ! nat ?p)) ?c"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r k assume r: "r ∈ db_refs ?c" and k: "k < (2::nat)"
      and pr: "lit_neg (clits ?c r ! k) ∈ set (take (qh ?c) (trail ?c)) ∧
               ¬ (clits ?c r ! k = lit_neg ?p ∧ r ∈ wref ` set (fst (wl cs ! nat ?p)))"
    have r': "r ∈ db_refs cs" using r by (simp add: db_refs_def)
    have "lit_neg (clits cs r ! k) ∈ set (take (qh cs) (trail cs))"
    proof (rule ccontr)
      assume "lit_neg (clits cs r ! k) ∉ set (take (qh cs) (trail cs))"
      then have "lit_neg (clits cs r ! k) = ?p" using pr tk by (auto simp: clits_def cl_def)
      then have e: "clits cs r ! k = lit_neg ?p" by (metis lit_neg_neg)
      have "count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
        using w(7) r' k unfolding W6_def by blast
      then have "r ∈ wref ` set (fst (wl cs ! nat ?p))" using e
        by (metis count_list_0_iff lit_neg_neg set_map zero_neq_one)
      with pr e show False by (simp add: clits_def cl_def)
    qed
    then show "∃K∈set (clits ?c r). K ∈ set (trail ?c) ∧ lv ?c (lit_var K) ≤ lv ?c (lit_var (clits ?c r ! k))"
      using wi r' k unfolding wl_inv_def by (simp add: clits_def cl_def lv_def)
  qed
  then show ?thesis using mc po tl q unfolding PI_def PO_def by simp
qed

theorem PI_exit:
  assumes "PI cs p K []"
  shows "PO cs" "fst (wl cs ! nat p) = K"
  using assms by (simp_all add: PI_def PO_def)

subsection ‹Facts about the current watcher›

lemma PI_facts:
  assumes pi: "PI cs p K (w # P)"
  shows "nat p < 2 * nv cs" "int (nat p) = p" "valid_lit (nv cs) p" "p ∈ set (take (qh cs) (trail cs))"
    "p ∈ set (trail cs)" "lv cs (lit_var p) = dl cs" "qh cs ≤ length (trail cs)"
    "wref w ∈ db_refs cs" "clits cs (wref w) ! 0 = lit_neg p ∨ clits cs (wref w) ! 1 = lit_neg p"
    "wblk w ∈ set (clits cs (wref w))" "wref w ∉ wref ` set K" "wref w ∉ wref ` set P"
    "trail cs ! (qh cs - 1) = p" "tlast cs ≤ qh cs - 1"
proof -
  have m: "solver_wf_m7 cs" and nd: "∀y<2 * nv cs. ¬ snd (wl cs ! y)" and q0: "0 < qh cs"
    and tp: "trail cs ! (qh cs - 1) = p" and tl: "tlast cs ≤ qh cs - 1"
    and ls: "fst (wl cs ! nat p) = K @ w # P" using pi by (simp_all add: PI_def)
  show "trail cs ! (qh cs - 1) = p" "tlast cs ≤ qh cs - 1" using tp tl .
  note w = solver_wf_m7D[OF m]
  show q: "qh cs ≤ length (trail cs)" using w(4) by (simp add: W3_def)
  have i: "qh cs - 1 < length (trail cs)" using q q0 by simp
  show pm: "p ∈ set (trail cs)" using i tp by (metis nth_mem)
  show "p ∈ set (take (qh cs) (trail cs))" using i tp q0 by (metis diff_less in_set_conv_nth length_take
      less_numeral_extra(1) min.absorb2 nth_take q)
  show vp: "valid_lit (nv cs) p" using W1_valid[OF w(2) pm] .
  show x: "nat p < 2 * nv cs" "int (nat p) = p" using valid_lit_idx[OF vp] by simp_all
  have "tpos cs (lit_var p) = qh cs - 1" using tpos_unique[OF w(2) i] tp by simp
  then show "lv cs (lit_var p) = dl cs"
    using lv_trail[OF w(3) i] tp level_at_top[OF w(3) tl] by simp
  have wm: "w ∈ set (fst (wl cs ! nat p))" using ls by simp
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    using w(7) unfolding W6_def by blast+
  note ww = W6c(1)[rule_format, OF x(1) wm]
  have al: "alive (ar cs) (wref w)" using ww nd x(1) by blast
  then show rdb: "wref w ∈ db_refs cs" using w(6) by (auto simp: W5_def)
  have "p ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)}" using ww al x(2) by simp
  then show k: "clits cs (wref w) ! 0 = lit_neg p ∨ clits cs (wref w) ! 1 = lit_neg p" by (auto dest: sym)
  show "wblk w ∈ set (clits cs (wref w))" using ww al by simp
  obtain k where kk: "k < (2::nat)" "clits cs (wref w) ! k = lit_neg p"
  proof (cases "clits cs (wref w) ! 0 = lit_neg p")
    case True then show ?thesis using that[of 0] by simp
  next
    case False then show ?thesis using that[of 1] k by simp
  qed
  have "count_list (map wref (fst (wl cs ! nat p))) (wref w) = 1"
    using W6c(2) rdb kk by (metis lit_neg_neg)
  then have "count_list (map wref K) (wref w) = 0" "count_list (map wref P) (wref w) = 0" using ls by simp_all
  then show "wref w ∉ wref ` set K" "wref w ∉ wref ` set P" by (simp_all add: count_list_0_iff)
qed

subsection ‹Case: the blocker is true (175)›

theorem step_blocker_true:
  assumes pi: "PI cs p K (w # P)" and bt: "wblk w ∈ set (trail cs)"
  shows "PI cs p (K @ [w]) P"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" using pi by (simp add: PI_def)
  note wf = solver_wf_m7D[OF m]
  have "wl_invP (qh cs) p P cs"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
      and pr: "lit_neg (clits cs r ! k) ∈ set (take (qh cs) (trail cs)) ∧ ¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set P)"
    show "∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
    proof (cases "clits cs r ! k = lit_neg p ∧ r = wref w")
      case True
      have "lv cs (lit_var (wblk w)) ≤ dl cs" using lv_le_dl[OF wf(2,3) bt] .
      then show ?thesis using True F(6,10) bt by (intro bexI[of _ "wblk w"]) auto
    next
      case False
      then have "¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set (w # P))" using pr by auto
      then show ?thesis using pi r k pr unfolding PI_def wl_invP_def by blast
    qed
  qed
  then show ?thesis using pi by (simp add: PI_def)
qed

subsection ‹Replacing the current watcher in place›

text ‹Shared by the cases ‹first› true (189), unit (217) and conflict (213):
  the watcher is written back with blocker ‹first›.›
definition keep_eff :: "cst ⇒ lit ⇒ watcher list ⇒ watcher ⇒ watcher list ⇒ cst" where
  "keep_eff cs p K w' P = cs⦇wl := (wl cs)[nat p := (K @ w' # P, False)]⦈"

lemma keep_sel [simp]:
  "trail (keep_eff cs p K w' P) = trail cs" "qh (keep_eff cs p K w' P) = qh cs"
  "ok (keep_eff cs p K w' P) = ok cs" "dirties (keep_eff cs p K w' P) = dirties cs"
  "nv (keep_eff cs p K w' P) = nv cs" "clits (keep_eff cs p K w' P) = clits cs"
  "db_refs (keep_eff cs p K w' P) = db_refs cs" "lv (keep_eff cs p K w' P) = lv cs"
  "tlast (keep_eff cs p K w' P) = tlast cs" "tlim (keep_eff cs p K w' P) = tlim cs"
  "ar (keep_eff cs p K w' P) = ar cs" "cls (keep_eff cs p K w' P) = cls cs" "lrn (keep_eff cs p K w' P) = lrn cs"
  "rsn (keep_eff cs p K w' P) = rsn cs" "lvl (keep_eff cs p K w' P) = lvl cs" "ass (keep_eff cs p K w' P) = ass cs"
  "dl (keep_eff cs p K w' P) = dl cs"
  by (simp_all add: keep_eff_def clits_def cl_def db_refs_def lv_def fun_eq_iff tlast_def dl_def)

lemma qh_upd_sel [simp]:
  "clits (cs⦇qh := n⦈) = clits cs" "db_refs (cs⦇qh := n⦈) = db_refs cs" "lv (cs⦇qh := n⦈) = lv cs"
  "tlast (cs⦇qh := n⦈) = tlast cs" "dl (cs⦇qh := n⦈) = dl cs"
  by (simp_all add: clits_def cl_def db_refs_def lv_def fun_eq_iff tlast_def dl_def)

lemma wl_invP_frame:
  "trail cs' = trail cs ⟹ db_refs cs' = db_refs cs ⟹ clits cs' = clits cs ⟹ lv cs' = lv cs ⟹
   wl_invP Q p P cs' = wl_invP Q p P cs"
  by (simp add: wl_invP_def)

lemma keep_wf:
  assumes pi: "PI cs p K (w # P)" and r: "wref w' = wref w" and b: "wblk w' ∈ set (clits cs (wref w))"
  shows "solver_wf_m7 (keep_eff cs p K w' P)" "∀y<2 * nv cs. ¬ snd (wl (keep_eff cs p K w' P) ! y)"
    "fst (wl (keep_eff cs p K w' P) ! nat p) = (K @ [w']) @ P"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" and nd: "∀y<2 * nv cs. ¬ snd (wl cs ! y)"
    and ls: "fst (wl cs ! nat p) = K @ w # P" using pi by (simp_all add: PI_def)
  note wf = solver_wf_m7D[OF m]
  let ?c = "keep_eff cs p K w' P" and ?x = "nat p"
  have lw: "length (wl cs) = 2 * nv cs" using wf(1) by (simp add: W0_def)
  have nth: "wl ?c ! y = (if y = ?x then (K @ w' # P, False) else wl cs ! y)" for y
    using F(1) lw by (simp add: keep_eff_def)
  have lc: "length (wl ?c) = length (wl cs)" by (simp add: keep_eff_def)
  show "fst (wl ?c ! ?x) = (K @ [w']) @ P" using nth by simp
  show nd': "∀y<2 * nv cs. ¬ snd (wl ?c ! y)" using nth nd by simp
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    using wf(7) unfolding W6_def by blast+
  have wm: "w ∈ set (fst (wl cs ! ?x))" using ls by simp
  note ww = W6c(1)[rule_format, OF F(1) wm]
  have vb: "valid_lit (nv cs) (wblk w')" using b W5_clause(3)[OF wf(6) F(8)] by blast
  have C1: "∀x<2 * nv cs. ∀v∈set (fst (wl ?c ! x)).
        wref v ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk v) ∧
        (alive (ar cs) (wref v) ⟶
           int x ∈ {lit_neg (clits cs (wref v) ! 0), lit_neg (clits cs (wref v) ! 1)} ∧
           wblk v ∈ set (clits cs (wref v))) ∧
        (¬ alive (ar cs) (wref v) ⟶ snd (wl ?c ! x))"
  proof (intro allI impI ballI)
    fix x v assume x: "x < 2 * nv cs" and v: "v ∈ set (fst (wl ?c ! x))"
    show "wref v ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk v) ∧
        (alive (ar cs) (wref v) ⟶
           int x ∈ {lit_neg (clits cs (wref v) ! 0), lit_neg (clits cs (wref v) ! 1)} ∧
           wblk v ∈ set (clits cs (wref v))) ∧
        (¬ alive (ar cs) (wref v) ⟶ snd (wl ?c ! x))"
    proof (cases "x = ?x ∧ v = w'")
      case True
      have alw: "alive (ar cs) (wref w)" using W5_alive[OF wf(6) F(8)] .
      then show ?thesis using True ww r vb b by simp
    next
      case False
      then have "v ∈ set (fst (wl cs ! x))" using v nth ls by (auto split: if_splits)
      note vv = W6c(1)[rule_format, OF x this]
      have "alive (ar cs) (wref v)" using vv nd x by blast
      then show ?thesis using vv by simp
    qed
  qed
  have C2: "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl ?c ! nat (lit_neg (clits cs r ! k))))) r = 1"
  proof (intro ballI allI impI)
    fix r k assume "r ∈ db_refs cs" "k < (2::nat)"
    moreover have "map wref (fst (wl ?c ! y)) = map wref (fst (wl cs ! y))" for y
      using nth ls r by simp
    ultimately show "count_list (map wref (fst (wl ?c ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W6c(2) by simp
  qed
  have "W6 ?c" unfolding W6_def using C1 C2 nd' by simp
  then show "solver_wf_m7 ?c"
    using wf lc W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W3_cong[of ?c cs] W4_cong[of ?c cs]
      bcp_W5_cong[of ?c cs] W8_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W10_cong[of ?c cs] bcp_W11_cong[of ?c cs]
    by (simp add: solver_wf_m7_def keep_eff_def)
qed

lemma wl_invP_drop:
  assumes "wl_invP Q p (w # P) cs" "K0 ∈ set (clits cs (wref w))" "K0 ∈ set (trail cs)"
    "lv cs (lit_var K0) ≤ lv cs (lit_var p)"
  shows "wl_invP Q p P cs"
  unfolding wl_invP_def
proof (intro ballI allI impI)
  fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
    and pr: "lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧ ¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set P)"
  show "∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
  proof (cases "clits cs r ! k = lit_neg p ∧ r = wref w")
    case True then show ?thesis using assms(2-4) by (intro bexI[of _ K0]) auto
  next
    case False
    then have "¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set (w # P))" using pr by auto
    then show ?thesis using assms(1) r k pr unfolding wl_invP_def by blast
  qed
qed

lemma enq_wl_invP:
  assumes "W1 cs" "Q ≤ length (trail cs)" "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)" "lit_ok l"
    and "wl_invP Q p P cs"
  shows "wl_invP Q p P (enq cs l r)"
proof -
  have nv: "lit_var l ∉ lit_var ` set (trail cs)" using unassigned_var[OF assms(1,5,3,4)] .
  have tk: "take Q (trail (enq cs l r)) = take Q (trail cs)" using assms(2) by simp
  show ?thesis unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r' k assume r': "r' ∈ db_refs (enq cs l r)" and k: "k < (2::nat)"
      and pr: "lit_neg (clits (enq cs l r) r' ! k) ∈ set (take Q (trail (enq cs l r))) ∧
               ¬ (clits (enq cs l r) r' ! k = lit_neg p ∧ r' ∈ wref ` set P)"
    have pr0: "lit_neg (clits cs r' ! k) ∈ set (take Q (trail cs)) ∧ ¬ (clits cs r' ! k = lit_neg p ∧ r' ∈ wref ` set P)"
      using pr tk by simp
    have "∃K∈set (clits cs r'). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r' ! k))"
      using assms(6) r' k pr0 unfolding wl_invP_def by simp
    then obtain K where K: "K ∈ set (clits cs r')" "K ∈ set (trail cs)"
      "lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r' ! k))" by blast
    have "lit_var (clits cs r' ! k) ≠ lit_var l"
      using pr0 nv by (metis in_set_takeD lit_var_neg rev_image_eqI)
    moreover have "lit_var K ≠ lit_var l" using K(2) nv by (metis rev_image_eqI)
    ultimately show "∃K∈set (clits (enq cs l r) r'). K ∈ set (trail (enq cs l r)) ∧
        lv (enq cs l r) (lit_var K) ≤ lv (enq cs l r) (lit_var (clits (enq cs l r) r' ! k))"
      using K enq_lv by (intro bexI[of _ K]) auto
  qed
qed

lemma enq_lv_self: "lit_var l < length (lvl cs) ⟹ lv (enq cs l r) (lit_var l) = dl cs"
  by (simp add: enq_def lv_def)

lemma distinct_nth_notin_take:
  assumes "distinct xs" "i < length xs"
  shows "xs ! i ∉ set (take i xs)"
proof
  assume "xs ! i ∈ set (take i xs)"
  then obtain j where j: "j < i" "take i xs ! j = xs ! i" by (auto simp: in_set_conv_nth)
  then have "xs ! j = xs ! i" by simp
  with j assms show False using nth_eq_iff_index_eq[OF assms(1), of j i] by simp
qed

lemma tl_nth_cases:
  assumes "l' ∈ set (tl L)"
  shows "∃i. 1 ≤ i ∧ i < length L ∧ l' = L ! i"
proof -
  from assms obtain j where "j < length (tl L)" "tl L ! j = l'" by (auto simp: in_set_conv_nth)
  then show ?thesis by (intro exI[of _ "Suc j"]) (cases L; auto)
qed

lemma lits_cases:
  assumes "l' ∈ set L"
  shows "∃i<length L. l' = L ! i"
  using assms by (auto simp: in_set_conv_nth)

subsection ‹Case: ‹first› is true (189)›

theorem step_first_true:
  assumes pi: "PI cs p K (w # P)" and ft: "clits cs (wref w) ! 0 ∈ set (trail cs)"
  shows "PI (keep_eff cs p K (wref w, clits cs (wref w) ! 0) P) p (K @ [(wref w, clits cs (wref w) ! 0)]) P"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" using pi by (simp add: PI_def)
  note wf = solver_wf_m7D[OF m]
  note l01 = W5_l01[OF wf(6) F(8)]
  note KW = keep_wf[OF pi, of "(wref w, clits cs (wref w) ! 0)", simplified, OF l01(5)]
  have "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PI_def)
  then have "wl_invP (qh cs) p P cs"
    by (rule wl_invP_drop[OF _ l01(5) ft]) (use lv_le_dl[OF wf(2,3) ft] F(6) in simp)
  then show ?thesis using pi KW wl_invP_frame[of "keep_eff cs p K (wref w, clits cs (wref w) ! 0) P" cs]
    by (simp add: PI_def)
qed

subsection ‹Case: conflict (213-216)›

theorem step_conflict:
  assumes pi: "PI cs p K (w # P)" and l1: "clits cs (wref w) ! 1 = lit_neg p"
    and f0: "lit_neg (clits cs (wref w) ! 0) ∈ set (trail cs)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits cs (wref w)) ⟶ lit_neg (clits cs (wref w) ! k) ∈ set (trail cs)"
  shows "CM ((keep_eff cs p K (wref w, clits cs (wref w) ! 0) P)⦇qh := length (trail cs)⦈) (wref w) (qh cs - 1)"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" using pi by (simp add: PI_def)
  note wf = solver_wf_m7D[OF m]
  note l01 = W5_l01[OF wf(6) F(8)]
  let ?c1 = "keep_eff cs p K (wref w, clits cs (wref w) ! 0) P"
  let ?c = "?c1⦇qh := length (trail cs)⦈"
  note KW = keep_wf[OF pi, of "(wref w, clits cs (wref w) ! 0)", simplified, OF l01(5)]
  note w1 = solver_wf_m7D[OF KW(1)]
  have W3c: "W3 ?c" using w1(4) by (simp add: W3_def tlast_def split: if_splits)
  have mc: "solver_wf_m7 ?c"
    using w1 W3c W0_cong[of ?c ?c1] W1_cong[of ?c ?c1] W2_cong[of ?c ?c1] W4_cong[of ?c ?c1] bcp_W5_cong[of ?c ?c1]
      bcp_W6_cong[of ?c ?c1] W8_cong[of ?c ?c1] bcp_W9_cong[of ?c ?c1] bcp_W10_cong[of ?c ?c1] bcp_W11_cong[of ?c ?c1]
    by (simp add: solver_wf_m7_def)
  have af: "∀l∈set (clits cs (wref w)). lit_neg l ∈ set (trail cs)"
  proof
    fix l assume "l ∈ set (clits cs (wref w))"
    then obtain i where i: "i < length (clits cs (wref w))" "l = clits cs (wref w) ! i"
      by (metis in_set_conv_nth)
    show "lit_neg l ∈ set (trail cs)"
    proof (cases "i < 2")
      case True then show ?thesis using i f0 l1 F(5) by (auto simp: less_2_cases_iff)
    next
      case False then show ?thesis using i fk by simp
    qed
  qed
  have q: "0 < qh cs" using pi by (simp add: PI_def)
  have qc: "qh cs - 1 < length (trail cs)" using F(7) q by simp
  have dt: "distinct (trail cs)" using W1_distinct[OF wf(2)] by (simp add: distinct_map)
  have pnot: "p ∉ set (take (qh cs - 1) (trail cs))" using distinct_nth_notin_take[OF dt qc] F(13) by simp
  have tk: "set (take (qh cs - 1) (trail cs)) ⊆ set (take (qh cs) (trail cs))"
    by (simp add: set_take_subset_set_take)
  have wi: "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PI_def)
  have "wl_inv (qh cs - 1) cs"
    unfolding wl_inv_def
  proof (intro ballI allI impI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
      and pr: "lit_neg (clits cs r ! k) ∈ set (take (qh cs - 1) (trail cs))"
    have "clits cs r ! k ≠ lit_neg p" using pr pnot by auto
    then show "∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
      using wi r k pr tk unfolding wl_invP_def by blast
  qed
  then have "wl_inv (qh cs - 1) ?c" by (simp add: wl_inv_def)
  moreover have "ok cs" using pi by (simp add: PI_def)
  ultimately show ?thesis unfolding CM_def using mc F(8,14) af qc F(13) l01(6) l1
    by (simp add: false_lit_def)
qed

subsection ‹Case: unit (217)›

theorem step_unit:
  assumes pi: "PI cs p K (w # P)" and l1: "clits cs (wref w) ! 1 = lit_neg p"
    and nt: "clits cs (wref w) ! 0 ∉ set (trail cs)" and nf: "lit_neg (clits cs (wref w) ! 0) ∉ set (trail cs)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits cs (wref w)) ⟶ lit_neg (clits cs (wref w) ! k) ∈ set (trail cs)"
  shows "PI (enq (keep_eff cs p K (wref w, clits cs (wref w) ! 0) P) (clits cs (wref w) ! 0) (wref w))
            p (K @ [(wref w, clits cs (wref w) ! 0)]) P"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" using pi by (simp add: PI_def)
  note wf = solver_wf_m7D[OF m]
  note l01 = W5_l01[OF wf(6) F(8)]
  let ?r = "wref w" and ?f = "clits cs (wref w) ! 0"
  let ?c1 = "keep_eff cs p K (?r, ?f) P"
  let ?c = "enq ?c1 ?f ?r"
  note KW = keep_wf[OF pi, of "(?r, ?f)", simplified, OF l01(5)]
  note w1 = solver_wf_m7D[OF KW(1)]
  have rf: "∀l'∈set (tl (clits ?c1 ?r)). lit_neg l' ∈ set (trail ?c1)"
  proof
    fix l' assume "l' ∈ set (tl (clits ?c1 ?r))"
    then obtain i where i: "1 ≤ i" "i < length (clits cs ?r)" "l' = clits cs ?r ! i"
      using tl_nth_cases by fastforce
    show "lit_neg l' ∈ set (trail ?c1)"
    proof (cases "i = 1")
      case True then show ?thesis using i l1 F(5) by simp
    next
      case False then show ?thesis using i fk by simp
    qed
  qed
  have mc: "solver_wf_m7 ?c"
    by (rule bcp_enq_wf[OF KW(1)]) (use l01 nt nf F(8) rf in simp_all)
  have vf: "lit_var ?f < length (lvl cs)" using l01(3) wf(1) by (simp add: valid_lit_def W0_def)
  have wi1: "wl_invP (qh cs) p (w # P) ?c1"
    using pi wl_invP_frame[of ?c1 cs] by (simp add: PI_def)
  have wi2: "wl_invP (qh cs) p (w # P) ?c"
    using enq_wl_invP[OF w1(2) _ _ _ valid_lit_ok[OF l01(3)] wi1, of ?r] F(7) nt nf by simp
  have nvp: "lit_var p ≠ lit_var ?f"
    using unassigned_var[OF wf(2) valid_lit_ok[OF l01(3)] nt nf] F(5) by (metis rev_image_eqI)
  have lvp: "lv ?c (lit_var p) = dl cs" using enq_lv[OF nvp, of ?c1 ?r] F(6) by simp
  have lvf: "lv ?c (lit_var ?f) = dl cs" using enq_lv_self[of ?f ?c1 ?r] vf by simp
  have wi: "wl_invP (qh cs) p P ?c"
    by (rule wl_invP_drop[OF wi2, of ?f]) (use l01(5) lvp lvf in simp_all)
  have q: "0 < qh cs" using pi by (simp add: PI_def)
  have qc: "qh cs - 1 < length (trail cs)" using F(7) q by simp
  have tl: "tlast ?c = tlast cs" by (simp add: tlast_def)
  show ?thesis
    unfolding PI_def using mc pi KW(2,3) wi q qc F(13,14) tl by (simp add: PI_def nth_append)
qed

subsection ‹The swap of the two watched literals (181)›

definition swap01 :: "lit list ⇒ lit list" where
  "swap01 L = L[0 := L ! 1, 1 := L ! 0]"

lemma swap01_props:
  assumes "2 ≤ length L"
  shows "mset (swap01 L) = mset L" "swap01 L ! 0 = L ! 1" "swap01 L ! 1 = L ! 0" "set (swap01 L) = set L"
    "length (swap01 L) = length L"
proof -
  have ne: "L ≠ []" "0 < length L" "1 < length L" using assms by auto
  show m: "mset (swap01 L) = mset L" unfolding swap01_def using mset_swap[of 1 L 0] ne by simp
  show "swap01 L ! 0 = L ! 1" "swap01 L ! 1 = L ! 0" "length (swap01 L) = length L"
    using ne by (simp_all add: swap01_def nth_list_update)
  show "set (swap01 L) = set L" using m by (metis set_mset_mset)
qed

text ‹The current watcher's clause is not the reason of any trail literal
  when its first literal is not true.›
lemma not_reason:
  assumes "W4 cs" "W5 cs" "r ∈ db_refs cs" "clits cs r ! 0 ∉ set (trail cs)"
  shows "∀i<length (trail cs). rsn cs ! lit_var (trail cs ! i) ≠ r"
proof (intro allI impI notI)
  fix i assume i: "i < length (trail cs)" and e: "rsn cs ! lit_var (trail cs ! i) = r"
  have "r ≠ cref_undef" using W5_db_ref_ne_undef[OF assms(2,3)] .
  then have "clits cs r ! 0 = trail cs ! i" using assms(1) i e unfolding W4_def by blast
  then show False using assms(4) i by simp
qed

lemma count_list_wref_0: "∀v∈set xs. wref v ≠ r ⟹ count_list (map wref xs) r = 0"
  by (induction xs) auto

theorem step_swap:
  assumes pi: "PI cs p K (w # P)" and l0: "clits cs (wref w) ! 0 = lit_neg p"
  shows "PI (set_lits cs (wref w) (swap01 (clits cs (wref w)))) p K (w # P)"
    "clits (set_lits cs (wref w) (swap01 (clits cs (wref w)))) (wref w) ! 0 = clits cs (wref w) ! 1"
    "clits (set_lits cs (wref w) (swap01 (clits cs (wref w)))) (wref w) ! 1 = lit_neg p"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" and nd: "∀y<2 * nv cs. ¬ snd (wl cs ! y)" using pi by (simp_all add: PI_def)
  note wf = solver_wf_m7D[OF m]
  let ?r = "wref w" and ?L = "clits cs (wref w)"
  let ?L' = "swap01 ?L"
  let ?c = "set_lits cs ?r ?L'"
  have len: "2 ≤ length ?L" using W5_clause(1)[OF wf(6) F(8)] .
  note SW = swap01_props[OF len]
  have aw: "arena_wf (ar cs)" using wf(6) by (simp add: W5_def)
  have arr: "?r ∈ arefs (ar cs)" using W5_alive[OF wf(6) F(8)] by (simp add: alive_def)
  note SP = set_lits_props[OF aw arr, where L'="?L'"]
  have nt: "?L ! 0 ∉ set (trail cs)" using l0 F(5) W1_not_both[OF wf(2)] by metis
  note PW = perm_wf[OF m F(8) SW(1) not_reason[OF wf(5,6) F(8) nt]]
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r'
    using W5_alive[OF wf(6) that] by (simp add: alive_def)
  show c0: "clits ?c ?r ! 0 = ?L ! 1" and c1: "clits ?c ?r ! 1 = lit_neg p"
    using SP(3)[OF arr] SW l0 by simp_all
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using wf(7) unfolding W6_def by blast+
  have cl': "clits ?c r' = (if r' = ?r then ?L' else clits cs r')" if "r' ∈ arefs (ar cs)" for r'
    using SP(3)[OF that] .
  have C1: "∀x<2 * nv cs. ∀v∈set (fst (wl ?c ! x)).
        wref v ∈ arefs (ar ?c) ∧ valid_lit (nv ?c) (wblk v) ∧
        (alive (ar ?c) (wref v) ⟶
           int x ∈ {lit_neg (clits ?c (wref v) ! 0), lit_neg (clits ?c (wref v) ! 1)} ∧
           wblk v ∈ set (clits ?c (wref v))) ∧
        (¬ alive (ar ?c) (wref v) ⟶ snd (wl ?c ! x))"
  proof (intro allI impI ballI)
    fix x v assume x: "x < 2 * nv cs" and v: "v ∈ set (fst (wl ?c ! x))"
    note vv = W6c(1)[rule_format, OF x v[simplified]]
    show "wref v ∈ arefs (ar ?c) ∧ valid_lit (nv ?c) (wblk v) ∧
        (alive (ar ?c) (wref v) ⟶
           int x ∈ {lit_neg (clits ?c (wref v) ! 0), lit_neg (clits ?c (wref v) ! 1)} ∧
           wblk v ∈ set (clits ?c (wref v))) ∧
        (¬ alive (ar ?c) (wref v) ⟶ snd (wl ?c ! x))"
    proof (cases "wref v = ?r")
      case True
      then show ?thesis using vv SP(1,2) cl'[OF arr] SW by (auto simp: insert_commute)
    next
      case False
      then show ?thesis using vv SP(1,2) cl' by simp
    qed
  qed
  have C2: "∀r'∈db_refs ?c. ∀k<2. count_list (map wref (fst (wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
  proof (intro ballI allI impI)
    fix r' k assume r': "r' ∈ db_refs ?c" and k: "k < (2::nat)"
    then have r0: "r' ∈ db_refs cs" by simp
    show "count_list (map wref (fst (wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
    proof (cases "r' = ?r")
      case True
      then show ?thesis using W6c(2) r0 k cl'[OF arr] SW by (auto simp: less_2_cases_iff)
    next
      case False
      then show ?thesis using W6c(2) r0 k cl'[OF dba[OF r0]] by simp
    qed
  qed
  have "W6 ?c" unfolding W6_def using C1 C2 W6c(3) by simp
  then have mc: "solver_wf_m7 ?c" using PW by (simp add: solver_wf_m7_def)
  have lvc: "lv ?c = lv cs" by (simp add: lv_def fun_eq_iff)
  have wi: "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PI_def)
  have "wl_invP (qh cs) p (w # P) ?c"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r' k assume r': "r' ∈ db_refs ?c" and k: "k < (2::nat)"
      and pr: "lit_neg (clits ?c r' ! k) ∈ set (take (qh cs) (trail ?c)) ∧
               ¬ (clits ?c r' ! k = lit_neg p ∧ r' ∈ wref ` set (w # P))"
    then have r0: "r' ∈ db_refs cs" by simp
    show "∃K∈set (clits ?c r'). K ∈ set (trail ?c) ∧ lv ?c (lit_var K) ≤ lv ?c (lit_var (clits ?c r' ! k))"
    proof (cases "r' = ?r")
      case True
      then have e: "clits ?c r' = ?L'" using cl'[OF arr] by simp
      obtain k' where k': "k' < 2" "?L' ! k = ?L ! k'"
        using k SW(2,3) by (cases k) (auto intro: that[of 1] that[of 0])
      have "lit_neg (?L ! k') ∈ set (take (qh cs) (trail cs)) ∧ ¬ (?L ! k' = lit_neg p ∧ ?r ∈ wref ` set (w # P))"
        using pr e k' True by simp
      then have "∃K∈set ?L. K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (?L ! k'))"
        using wi F(8) k'(1) unfolding wl_invP_def by blast
      then show ?thesis using e k' SW(4) lvc True by simp
    next
      case False
      then show ?thesis using wi r0 k pr cl'[OF dba[OF r0]] lvc unfolding wl_invP_def by simp
    qed
  qed
  moreover have "tlast ?c = tlast cs" by (simp add: tlast_def)
  ultimately show "PI ?c p K (w # P)" using pi mc by (simp add: PI_def)
qed

subsection ‹Case: a new watch is found (194-209)›

text ‹‹literals[1] := literals[k]; literals[k] := false_lit›, then the
  watcher ‹(cr, first)› is pushed to the list of the new watch, and the
  current watcher is dropped from the list of ‹p› (‹i++› without a write).›
definition move_eff :: "cst ⇒ lit ⇒ watcher list ⇒ watcher list ⇒ 32 word ⇒ nat ⇒ cst" where
  "move_eff cs p K P r k =
     (let L = clits cs r; L' = L[1 := L ! k, k := L ! 1]; y = nat (lit_neg (L ! k)) in
      (set_lits cs r L')⦇wl := wl_push y (r, L ! 0) ((wl cs)[nat p := (K @ P, False)])⦈)"

theorem step_move:
  assumes pi: "PI cs p K (w # P)" and l1: "clits cs (wref w) ! 1 = lit_neg p"
    and nt: "clits cs (wref w) ! 0 ∉ set (trail cs)"
    and k: "2 ≤ k" "k < length (clits cs (wref w))"
    and nfk: "lit_neg (clits cs (wref w) ! k) ∉ set (trail cs)"
  shows "nat (lit_neg (clits cs (wref w) ! k)) ≠ nat p"
    "nat (lit_neg (clits cs (wref w) ! k)) < 2 * nv cs"
    "PI (move_eff cs p K P (wref w) k) p K P"
proof -
  note F = PI_facts[OF pi]
  have m: "solver_wf_m7 cs" and nd: "∀y<2 * nv cs. ¬ snd (wl cs ! y)"
    and ls: "fst (wl cs ! nat p) = K @ w # P" using pi by (simp_all add: PI_def)
  note wf = solver_wf_m7D[OF m]
  let ?r = "wref w" and ?L = "clits cs (wref w)" and ?x = "nat p"
  define L' where "L' = ?L[1 := ?L ! k, k := ?L ! 1]"
  define y where "y = nat (lit_neg (?L ! k))"
  let ?c1 = "set_lits cs ?r L'"
  let ?W = "wl_push y (?r, ?L ! 0) ((wl cs)[?x := (K @ P, False)])"
  have ce: "move_eff cs p K P ?r k = ?c1⦇wl := ?W⦈" by (simp add: move_eff_def Let_def L'_def y_def)
  note l01 = W5_l01[OF wf(6) F(8)]
  have dv: "distinct (map lit_var ?L)" and vl: "∀l∈set ?L. valid_lit (nv cs) l" using W5_clause[OF wf(6) F(8)] by auto
  have vk: "valid_lit (nv cs) (?L ! k)" using vl k by simp
  have yb: "y < 2 * nv cs" "int y = lit_neg (?L ! k)" using valid_lit_neg_idx[OF vk] by (simp_all add: y_def)
  show "nat (lit_neg (?L ! k)) < 2 * nv cs" using yb y_def by simp
  have yx: "y ≠ ?x"
  proof
    assume "y = ?x"
    then have "lit_neg (?L ! k) = p" using yb(2) F(2) by simp
    then show False using nfk F(5) by simp
  qed
  then show "nat (lit_neg (?L ! k)) ≠ nat p" by (simp add: y_def)
  have kne: "k ≠ 0" "k ≠ 1" using k by auto
  have var_ne: "lit_var (?L ! i) ≠ lit_var (?L ! j)" if "i < length ?L" "j < length ?L" "i ≠ j" for i j
    using nth_eq_iff_index_eq[OF dv, of i j] that by simp
  have L'0: "L' ! 0 = ?L ! 0" and L'1: "L' ! 1 = ?L ! k" and lenL': "length L' = length ?L"
    using k kne by (simp_all add: L'_def nth_list_update)
  have msL': "mset L' = mset ?L" unfolding L'_def using mset_swap[of k ?L 1] k by simp
  have setL': "set L' = set ?L" using msL' by (metis set_mset_mset)
  have aw: "arena_wf (ar cs)" using wf(6) by (simp add: W5_def)
  have arr: "?r ∈ arefs (ar cs)" using W5_alive[OF wf(6) F(8)] by (simp add: alive_def)
  note SP = set_lits_props[OF aw arr, where L'=L']
  note PW = perm_wf[OF m F(8) msL' not_reason[OF wf(5,6) F(8) nt]]
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r'
    using W5_alive[OF wf(6) that] by (simp add: alive_def)
  have cl': "clits ?c1 r' = (if r' = ?r then L' else clits cs r')" if "r' ∈ arefs (ar cs)" for r'
    using SP(3)[OF that] .
  have lw: "length (wl cs) = 2 * nv cs" using wf(1) by (simp add: W0_def)
  have nthW: "?W ! z = (if z = y then (fst (wl cs ! y) @ [(?r, ?L ! 0)], snd (wl cs ! y))
                        else if z = ?x then (K @ P, False) else wl cs ! z)" for z
    using yb(1) F(1) lw yx by (simp add: wl_push_nth)
  have lW: "length ?W = length (wl cs)" by simp
  \<comment> ‹where the watchers of the current clause are›
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    using wf(7) unfolding W6_def by blast+
  have alr: "alive (ar cs) ?r" using W5_alive[OF wf(6) F(8)] .
  have a_idx: "nat (lit_neg (?L ! 0)) < 2 * nv cs" "int (nat (lit_neg (?L ! 0))) = lit_neg (?L ! 0)"
    using valid_lit_neg_idx[OF l01(3)] by simp_all
  have ax: "nat (lit_neg (?L ! 0)) ≠ ?x"
  proof
    assume "nat (lit_neg (?L ! 0)) = ?x"
    then have "lit_neg (?L ! 0) = p" using a_idx(2) F(2) by metis
    then show False using l01(1) l1 by (metis lit_neg_neg)
  qed
  have ay: "nat (lit_neg (?L ! 0)) ≠ y"
  proof
    assume "nat (lit_neg (?L ! 0)) = y"
    then have "lit_neg (?L ! 0) = lit_neg (?L ! k)" using a_idx(2) yb(2) by simp
    then have "?L ! 0 = ?L ! k" by (metis lit_neg_neg)
    moreover have "0 < length ?L" using k(2) by (cases ?L) auto
    ultimately show False using var_ne[of 0 k] k kne by simp
  qed
  have r_only: "z = nat (lit_neg (?L ! 0)) ∨ z = ?x" if "z < 2 * nv cs" "v ∈ set (fst (wl cs ! z))" "wref v = ?r" for z v
  proof -
    have "int z ∈ {lit_neg (?L ! 0), lit_neg (?L ! 1)}" using W6c(1)[rule_format, OF that(1,2)] alr that(3) by simp
    then show ?thesis using a_idx(2) F(2) l1 by auto
  qed
  have ry0: "count_list (map wref (fst (wl cs ! y))) ?r = 0"
    using r_only[of y] yb(1) ax ay yx by (intro count_list_wref_0) auto
  \<comment> ‹W6›
  have C1: "∀z<2 * nv cs. ∀v∈set (fst (?W ! z)).
        wref v ∈ arefs (ar ?c1) ∧ valid_lit (nv cs) (wblk v) ∧
        (alive (ar ?c1) (wref v) ⟶
           int z ∈ {lit_neg (clits ?c1 (wref v) ! 0), lit_neg (clits ?c1 (wref v) ! 1)} ∧
           wblk v ∈ set (clits ?c1 (wref v))) ∧
        (¬ alive (ar ?c1) (wref v) ⟶ snd (?W ! z))"
  proof (intro allI impI ballI)
    fix z v assume z: "z < 2 * nv cs" and v: "v ∈ set (fst (?W ! z))"
    show "wref v ∈ arefs (ar ?c1) ∧ valid_lit (nv cs) (wblk v) ∧
        (alive (ar ?c1) (wref v) ⟶
           int z ∈ {lit_neg (clits ?c1 (wref v) ! 0), lit_neg (clits ?c1 (wref v) ! 1)} ∧
           wblk v ∈ set (clits ?c1 (wref v))) ∧
        (¬ alive (ar ?c1) (wref v) ⟶ snd (?W ! z))"
    proof (cases "z = y ∧ v = (?r, ?L ! 0)")
      case True
      then show ?thesis using arr alr SP(1,2) cl'[OF arr] l01(3,5) L'0 L'1 setL' yb(2) by simp
    next
      case False
      have vo: "v ∈ set (fst (wl cs ! z))"
      proof (cases "z = y")
        case True then show ?thesis using v nthW[of z] False by simp
      next
        case False then show ?thesis using v nthW[of z] ls by (cases "z = ?x") auto
      qed
      have vr: "z = ?x ⟹ wref v ≠ ?r"
      proof -
        assume zx: "z = ?x"
        then have "v ∈ set (K @ P)" using v nthW[of z] yx by simp
        then show "wref v ≠ ?r" using F(11,12) by (metis Un_iff image_eqI set_append)
      qed
      note vv = W6c(1)[rule_format, OF z vo]
      have av: "alive (ar cs) (wref v)" using vv nd z by blast
      show ?thesis
      proof (cases "wref v = ?r")
        case True
        then have "z ≠ ?x" using vr by blast
        then have "z = nat (lit_neg (?L ! 0))" using r_only[OF z vo True] by simp
        then show ?thesis using True vv av SP(1,2) cl'[OF arr] L'0 setL' a_idx(2) by simp
      next
        case False
        have "clits ?c1 (wref v) = clits cs (wref v)" using cl'[of "wref v"] vv False by simp
        then show ?thesis using vv av SP(1,2) by simp
      qed
    qed
  qed
  have C2: "∀r'∈db_refs cs. ∀j<2. count_list (map wref (fst (?W ! nat (lit_neg (clits ?c1 r' ! j))))) r' = 1"
  proof (intro ballI allI impI)
    fix r' j assume r': "r' ∈ db_refs cs" and j: "j < (2::nat)"
    have mw: "count_list (map wref (fst (?W ! z))) r' = count_list (map wref (fst (wl cs ! z))) r'
               + (if z = y ∧ r' = ?r then 1 else 0) - (if z = ?x ∧ r' = ?r then 1 else 0)" for z
      using nthW[of z] ls yx by auto
    show "count_list (map wref (fst (?W ! nat (lit_neg (clits ?c1 r' ! j))))) r' = 1"
    proof (cases "r' = ?r")
      case True
      show ?thesis
      proof (cases "j = 0")
        case True
        have e: "clits ?c1 r' ! j = ?L ! 0" using True ‹r' = ?r› cl'[OF arr] L'0 by simp
        have "count_list (map wref (fst (wl cs ! nat (lit_neg (?L ! 0))))) ?r = 1"
          using bspec[OF W6c(2) F(8), rule_format, of 0] by simp
        then show ?thesis using e mw[of "nat (lit_neg (?L ! 0))"] ax ay ‹r' = ?r› by simp
      next
        case False
        then have "j = 1" using j by simp
        then show ?thesis using ‹r' = ?r› mw[of y] cl'[OF arr] L'1 ry0 yx y_def by simp
      qed
    next
      case False
      then show ?thesis using mw W6c(2) r' j cl'[OF dba[OF r']] by simp
    qed
  qed
  have C3: "∀z<2 * nv cs. ¬ snd (?W ! z)" using nthW nd yb(1) by simp
  have W6': "W6 (?c1⦇wl := ?W⦈)" unfolding W6_def using C1 C2 C3 by (simp add: clits_def cl_def db_refs_def)
  have mc: "solver_wf_m7 (?c1⦇wl := ?W⦈)"
    using PW W6' lW W0_cong[of "?c1⦇wl := ?W⦈" ?c1] W1_cong[of "?c1⦇wl := ?W⦈" ?c1] W2_cong[of "?c1⦇wl := ?W⦈" ?c1]
      W3_cong[of "?c1⦇wl := ?W⦈" ?c1] W4_cong[of "?c1⦇wl := ?W⦈" ?c1] bcp_W5_cong[of "?c1⦇wl := ?W⦈" ?c1]
      W8_cong[of "?c1⦇wl := ?W⦈" ?c1] bcp_W9_cong[of "?c1⦇wl := ?W⦈" ?c1] bcp_W10_cong[of "?c1⦇wl := ?W⦈" ?c1]
      bcp_W11_cong[of "?c1⦇wl := ?W⦈" ?c1]
    by (simp add: solver_wf_m7_def)
  \<comment> ‹the pending two-watched-literal invariant›
  have wi: "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PI_def)
  let ?c = "?c1⦇wl := ?W⦈"
  have lvc: "lv ?c = lv cs" by (simp add: lv_def fun_eq_iff)
  have clc: "clits ?c = clits ?c1" by (simp add: clits_def cl_def fun_eq_iff)
  have "wl_invP (qh cs) p P ?c"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r' j assume r': "r' ∈ db_refs ?c" and j: "j < (2::nat)"
      and pr: "lit_neg (clits ?c r' ! j) ∈ set (take (qh cs) (trail ?c)) ∧
               ¬ (clits ?c r' ! j = lit_neg p ∧ r' ∈ wref ` set P)"
    then have r0: "r' ∈ db_refs cs" by (simp add: db_refs_def)
    show "∃K∈set (clits ?c r'). K ∈ set (trail ?c) ∧ lv ?c (lit_var K) ≤ lv ?c (lit_var (clits ?c r' ! j))"
    proof (cases "r' = ?r")
      case True
      show ?thesis
      proof (cases "j = 0")
        case True
        have "lit_neg (?L ! 0) ∈ set (take (qh cs) (trail cs)) ∧ ¬ (?L ! 0 = lit_neg p ∧ ?r ∈ wref ` set (w # P))"
          using pr True ‹r' = ?r› clc cl'[OF arr] L'0 l01(1) l1 by simp
        then have "∃K∈set ?L. K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (?L ! 0))"
          using bspec[OF wi[unfolded wl_invP_def] F(8), rule_format, of 0] by simp
        then show ?thesis using True ‹r' = ?r› clc cl'[OF arr] L'0 setL' lvc by simp
      next
        case False
        then have "j = 1" using j by simp
        have t1: "lit_neg (clits ?c r' ! j) ∈ set (take (qh cs) (trail ?c))" using pr by blast
        have "clits ?c r' ! j = ?L ! k" using ‹j = 1› ‹r' = ?r› clc cl'[OF arr] L'1 by simp
        then have "lit_neg (?L ! k) ∈ set (trail cs)" using t1 by (auto dest: in_set_takeD)
        with nfk show ?thesis by simp
      qed
    next
      case False
      have e: "clits ?c r' = clits cs r'" using False clc cl'[OF dba[OF r0]] by simp
      have pr0: "lit_neg (clits cs r' ! j) ∈ set (take (qh cs) (trail cs)) ∧
                 ¬ (clits cs r' ! j = lit_neg p ∧ r' ∈ wref ` set (w # P))" using pr e False by simp
      then show ?thesis using bspec[OF wi[unfolded wl_invP_def] r0, rule_format, of j] j e lvc by simp
    qed
  qed
  moreover have "tlast ?c = tlast cs" by (simp add: tlast_def)
  moreover have "fst (?W ! ?x) = K @ P" using nthW yx by simp
  moreover have "∀z<2 * nv cs. ¬ snd (wl ?c ! z)" using C3 by simp
  ultimately show "PI (move_eff cs p K P ?r k) p K P" using pi mc ce by (simp add: PI_def)
qed

subsection ‹The abstraction during propagation›

lemma alpha_wl_upd [simp]: "α (cs⦇wl := W⦈) = α cs"
  by (simp add: α_def rootlen_def clits_def cl_def)

lemma alpha_qh_upd [simp]: "α (cs⦇qh := n⦈) = α cs"
  by (simp add: α_def rootlen_def clits_def cl_def)

lemma keep_alpha [simp]: "α (keep_eff cs p K w' P) = α cs"
  by (simp add: keep_eff_def)

lemma move_alpha: "α (move_eff cs p K P r k) = α (set_lits cs r ((clits cs r)[1 := clits cs r ! k, k := clits cs r ! 1]))"
  by (simp add: move_eff_def Let_def)

text ‹L-PERM for the literal permutations of propagate (swap and move).›
theorem perm_alpha:
  assumes "W5 cs" "r ∈ db_refs cs" "mset L' = mset (clits cs r)" "solver_inv F0 (α cs)"
  shows "solver_inv F0 (α (set_lits cs r L'))"
proof -
  have aw: "arena_wf (ar cs)" using assms(1) by (simp add: W5_def)
  have arr: "r ∈ arefs (ar cs)" using W5_alive[OF assms(1,2)] by (simp add: alive_def)
  note SP = set_lits_props[OF aw arr, where L'=L']
  have st: "set (clits (set_lits cs r L') r') = set (clits cs r')" if "r' ∈ db_refs cs" for r'
  proof -
    have "r' ∈ arefs (ar cs)" using W5_alive[OF assms(1) that] by (simp add: alive_def)
    then show ?thesis using SP(3) mset_lits(2)[OF assms(3)] by simp
  qed
  let ?S = "α cs" and ?S' = "α (set_lits cs r L')"
  have o: "set ` set (orig ?S') = set ` set (orig ?S)"
  proof -
    have "set ` set (orig ?S') = (λr'. set (clits (set_lits cs r L') r')) ` set (cls cs)"
      by (auto simp: α_def)
    also have "… = (λr'. set (clits cs r')) ` set (cls cs)"
      using st by (intro image_cong) (auto simp: db_refs_def)
    also have "… = set ` set (orig ?S)" by (auto simp: α_def)
    finally show ?thesis .
  qed
  have l: "∀C'∈set (learnt ?S'). ∃C∈set (learnt ?S). set C ⊆ set C'"
  proof
    fix C' assume "C' ∈ set (learnt ?S')"
    then obtain r' where r': "r' ∈ set (lrn cs)" "C' = clits (set_lits cs r L') r'" by (auto simp: α_def)
    then have "set (clits cs r') = set C'" using st by (auto simp: db_refs_def)
    moreover have "clits cs r' ∈ set (learnt ?S)" using r' by (simp add: α_def)
    ultimately show "∃C∈set (learnt ?S). set C ⊆ set C'" by auto
  qed
  have "root ?S' = root ?S" "trl ?S' = trl ?S" by (simp_all add: α_def rootlen_def)
  then show ?thesis using solver_inv_cong[OF assms(4) o l] by simp
qed

text ‹The root-unit entailment (level 0): the reason is a database clause
  (entailed by ‹F0›) whose other literals are false on the trail, which is
  the root trail at level 0 (entailed literal by literal).›
lemma root_unit_entailed:
  assumes inv: "solver_inv F0 (α cs)" and t0: "tlim cs = []" and rdb: "r ∈ db_refs cs"
    and len: "2 ≤ length (clits cs r)" and r0: "clits cs r ! 0 = l"
    and rf: "∀l'∈set (tl (clits cs r)). lit_neg l' ∈ set (trail cs)"
  shows "F0 ⊨c [l]"
  unfolding entails_def
proof (intro allI impI)
  fix σ assume m: "models σ F0"
  have "clits cs r ∈ set (db (α cs))" using rdb by (auto simp: db_def α_def db_refs_def)
  then have ct: "clause_true σ (clits cs r)" using inv_db_entailed[OF inv] m by (auto simp: entails_def)
  have rt: "root (α cs) = trail cs" using t0 by (simp add: α_def rootlen_def)
  have nf: "¬ lit_true σ l'" if "l' ∈ set (tl (clits cs r))" for l'
  proof -
    have "F0 ⊨c [lit_neg l']" using inv_root_implied[OF inv] rf that rt by (simp add: root_implied_def)
    then show ?thesis using m by (auto simp: entails_def)
  qed
  have "clits cs r = l # tl (clits cs r)" using len r0 by (cases "clits cs r") auto
  then show "clause_true σ [l]" using ct nf by (metis clause_true_Cons clause_true_def)
qed

text ‹The abstract effect of the unit case: ‹inv_push› above level 0 (only
  needs a fresh literal), ‹inv_root_enqueue› at level 0 (needs
  ‹root_unit_entailed›).›
theorem bcp_enq_alpha:
  assumes inv: "solver_inv F0 (α cs)" and wf: "W1 cs" "W2 cs" "W5 cs"
    and vl: "valid_lit (nv cs) l" and un: "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)"
    and rdb: "r ∈ db_refs cs" and r0: "clits cs r ! 0 = l"
    and rf: "∀l'∈set (tl (clits cs r)). lit_neg l' ∈ set (trail cs)"
  shows "solver_inv F0 (α (enq cs l r))"
proof (cases "tlim cs = []")
  case True
  have e: "α (enq cs l r) = (α cs)⦇root := root (α cs) @ [l], trl := trl (α cs) @ [l]⦈"
    using True by (simp add: α_def rootlen_def)
  have "F0 ⊨c [l]" using root_unit_entailed[OF inv True rdb W5_clause(1)[OF wf(3) rdb] r0 rf] .
  moreover have "trl (α cs) = root (α cs)" using True by (simp add: α_def rootlen_def)
  moreover have "val (trl (α cs)) l = None" using un by (simp add: α_def val_def)
  ultimately show ?thesis using inv_root_enqueue[OF inv _ _ valid_lit_ok[OF vl]] e by simp
next
  case False
  have "rootlen cs ≤ length (trail cs)" using rootlen_le[OF wf(2)] .
  then have e: "α (enq cs l r) = (α cs)⦇trl := trl (α cs) @ [l]⦈"
    using False by (simp add: α_def rootlen_def)
  have "lit_var l ∉ lit_var ` set (trl (α cs))"
    using unassigned_var[OF wf(1) valid_lit_ok[OF vl] un] by (simp add: α_def)
  then show ?thesis using inv_push[OF inv valid_lit_ok[OF vl]] e by simp
qed

end
