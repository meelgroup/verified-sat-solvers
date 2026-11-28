(* SIMP_PLAN WP4 class (c): ms_solver_propagate under the simp-phase
   invariant swf H R X Z (theories/Simp_State.thy).

   The core proof (core/Propagate*.thy, theories/BCP_Steps.thy section 3.3.11)
   carries PO/PI/CM, which contain solver_wf_m7 (W5 with arena_wf and no extra
   field).  Under swf:
     - W4, W6, W7, W10 hold on the view SD R cs (lazily removed clauses R
       dropped from cls); every propagation effect (set_lits, keep/move of a
       watcher, enq, qh) commutes with SD R;
     - the arena satisfies only arena_wf' (slack, extra field), so the
       arena-access lemmas are the _w2 copies of Arena_Wf2, and permuting the
       literals of an original clause must keep its abstraction (the
       abstraction is an OR fold, clause_abstraction_mset);
     - the watch lists may contain refs of clauses in R (lazily detached):
       those clauses are freed (mark 1), so clean_all_watches drops them
       before the loop starts, exactly as in the C (ms_solver_propagate calls
       ms_solver_clean_all_watches first).  Dummy units X and zombies Z are
       never watched (SWX).
   Method.  The pure step lemmas are copied on the view (suffix _v) with
   solver_wf_m7 replaced by m7v: W5 is replaced by W5v (arena_wf', database
   clauses alive with their clause facts) and W11 by WD (an alive watched
   clause is a database clause).  The real-state invariants SPO/SPI/SCM are
   the view invariants of SD R cs plus SW5 R X Z cs and SW11 H cs.  The heap
   proofs are copied with PO/PI/CM replaced by SPO/SPI/SCM. *)
theory SPropagate
  imports SAssign "MiniSat_AC2.Propagate3" "HOL-Library.Multiset"
begin

section ‹Permuting the literals of a clause under ‹arena_wf'››

lemma clause_abstraction_mset:
  assumes "mset L' = mset L"
  shows "clause_abstraction L' = clause_abstraction L"
proof -
  have "fold (λl a. a OR push_bit (nat l div 2 mod 32) 1) L' = fold (λl (a::32 word). a OR push_bit (nat l div 2 mod 32) 1) L"
    by (rule fold_multiset_equiv[OF _ assms]) (auto simp: fun_eq_iff ac_simps)
  then show ?thesis by (simp add: clause_abstraction_def)
qed

lemma set_lits_props_w2:
  assumes aw: "arena_wf' (ar cs)" and arr: "r ∈ arefs (ar cs)"
  shows "arefs (ar (set_lits cs r L')) = arefs (ar cs)"
    "alive (ar (set_lits cs r L')) = alive (ar cs)"
    "r' ∈ arefs (ar cs) ⟹ clits (set_lits cs r L') r' = (if r' = r then L' else clits cs r')"
    "r' ∈ arefs (ar cs) ⟹ c_learnt (cl (set_lits cs r L') r') = c_learnt (cl cs r')"
    "r' ∈ arefs (ar cs) ⟹ c_mark (cl (set_lits cs r L') r') = c_mark (cl cs r')"
proof -
  let ?f = "λs. s⦇s_cl := (s_cl s)⦇c_lits := L'⦈⦈"
  note P = aupd_props_w2[of ?f "ar cs" r, OF _ aw arr, simplified]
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

text ‹As ‹arena_wf_set_lits› (BCP_Steps.thy:1247), under ‹arena_wf'› and
  with the extra field allowed: the new literal list is a permutation, so
  the clause abstraction is unchanged.›
lemma arena_wf'_set_lits:
  assumes wf: "arena_wf' (ar cs)" "r ∈ arefs (ar cs)" and pm: "mset L' = mset (clits cs r)"
  shows "arena_wf' (ar (set_lits cs r L'))"
proof -
  let ?f = "λs. s⦇s_cl := (s_cl s)⦇c_lits := L'⦈⦈"
  let ?A = "aupd (ar cs) r ?f" and ?j = "aidx (ar cs) r" and ?xs = "a_slots (ar cs)"
  have j: "?j < length ?xs" using aidx_props_w2[OF wf(1,2)] by simp
  have L0: "c_lits (s_cl (?xs ! ?j)) = clits cs r" by (simp add: clits_def cl_def aclause_def)
  have ln: "length L' = length (clits cs r)" using pm by (rule mset_eq_length)
  have stL: "set L' = set (clits cs r)" using pm by (metis set_mset_mset)
  have ab: "clause_abstraction L' = clause_abstraction (clits cs r)" by (rule clause_abstraction_mset[OF pm])
  have cs0: "csize (s_cl (?f (?xs ! ?j))) = csize (s_cl (?xs ! ?j))" using ln L0 by (simp add: csize_def)
  have sl: "a_slots ?A = ?xs[?j := ?f (?xs ! ?j)]" by (simp add: aupd_def)
  have maw: "map s_aw (a_slots ?A) = map s_aw ?xs" by (rule aupd_map) simp
  have nth: "a_slots ?A ! k = (if k = ?j then ?f (?xs ! ?j) else ?xs ! k)"
    if "k < length ?xs" for k using that j sl by simp
  have len: "length (a_slots ?A) = length ?xs" by (simp add: sl)
  have set: "set (a_slots ?A) ⊆ insert (?f (?xs ! ?j)) (set ?xs)"
    unfolding sl by (rule set_update_subset_insert)
  have mem: "?xs ! ?j ∈ set ?xs" using j by simp
  have take: "sum_list (map s_aw (take k (a_slots ?A))) = sum_list (map s_aw (take k ?xs))" for k
    by (metis maw take_map)
  have refk: "s_ref (a_slots ?A ! k) = s_ref (?xs ! k)" if "k < length ?xs" for k
    using nth[OF that] by simp
  have awk: "s_aw (a_slots ?A ! k) = s_aw (?xs ! k)" "csize (s_cl (a_slots ?A ! k)) = csize (s_cl (?xs ! k))"
    if "k < length ?xs" for k using nth[OF that] cs0 by simp_all
  have sw: "a_words (ar cs) = sum_list (map s_aw (a_slots ?A))" using wf(1) maw by (simp add: arena_wf'_def)
  define g :: "aslot ⇒ nat" where "g = (λs. if s_freed s then csize (s_cl s) else 0)"
  have e1: "g (?f (?xs ! ?j)) = g (?xs ! ?j)" using cs0 by (simp add: g_def)
  have "map g (a_slots ?A) = (map g ?xs)[?j := g (?xs ! ?j)]"
    by (simp add: aupd_def map_update e1 del: list_update_id)
  also have "… = map g ?xs" using j by (metis list_update_id nth_map)
  finally have g: "map g (a_slots ?A) = map g ?xs" .
  have W: "sum_freed (a_slots ?A) ≤ a_wasted (ar cs)"
    using arena_wf'_wasted(1)[OF wf(1)] g by (simp add: sum_freed_def g_def)
  have W2: "a_wasted (ar cs) ≤ sum_list (map s_aw (filter s_freed (a_slots ?A)))"
    using sum_filter_upd_eq[of ?j ?xs s_freed "?f (?xs ! ?j)" s_aw] j arena_wf'_wasted(2)[OF wf(1)]
    unfolding sl by simp
  have aw_all: "∀s∈set (a_slots ?A). csize (s_cl s) ≤ s_aw s"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    then obtain k where k: "k < length ?xs" "s = a_slots ?A ! k" using len by (auto simp: in_set_conv_nth)
    then show "csize (s_cl s) ≤ s_aw s" using awk[OF k(1)] wf(1) by (simp add: arena_wf'_def)
  qed
  have Wle: "a_wasted (ar cs) ≤ a_words (ar cs)" using wf(1) by (simp add: arena_wf'_def)
  have xt: "∀s∈set (a_slots ?A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield ?A)"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (?xs ! ?j) ∨ s ∈ set ?xs" by blast
    then show "c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield ?A)" using wf(1) mem
      by (auto simp: arena_wf'_def aupd_def)
  qed
  have ml: "∀s∈set (a_slots ?A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (?xs ! ?j) ∨ s ∈ set ?xs" by blast
    then show "length (c_lits (s_cl s)) ≤ ms_clause_max_lits" using wf(1) mem ln L0
      by (auto simp: arena_wf'_def)
  qed
  have A3: "∀s∈set (a_slots ?A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
  proof
    have AB: "∀s∈set ?xs. c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))" using wf(1) unfolding arena_wf'_def by blast
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = ?f (?xs ! ?j) ∨ s ∈ set ?xs" by blast
    then show "c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    proof
      assume s: "s = ?f (?xs ! ?j)"
      have "c_xtra (s_cl (?xs ! ?j)) ∧ ¬ c_learnt (s_cl (?xs ! ?j)) ∧ (∀l∈set (c_lits (s_cl (?xs ! ?j))). 0 ≤ l) ⟶
              c_absw (s_cl (?xs ! ?j)) = clause_abstraction (c_lits (s_cl (?xs ! ?j)))"
        using AB mem by blast
      then show ?thesis using s L0 stL ab by simp
    next
      assume "s ∈ set ?xs"
      then show ?thesis using AB by blast
    qed
  qed
  have A1: "∀k<length (a_slots ?A). unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
               csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
  proof (intro allI impI)
    fix k assume "k < length (a_slots ?A)"
    then have k: "k < length ?xs" using len by simp
    then show "unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
               csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
      using wf(1) refk[OF k] awk[OF k] take[of k] by (simp add: arena_wf'_def)
  qed
  have A2: "a_words (ar cs) ≤ 2^32 - 1" using wf(1) by (simp add: arena_wf'_def)
  have "arena_wf' ?A"
    unfolding arena_wf'_def
    using A1 A2 A3 sw Wle W W2 xt ml by (simp add: sum_freed_filter aupd_def)
  then show ?thesis by (simp add: set_lits_def)
qed

section ‹The view invariants (pure)›

text ‹What the step proofs use of W5, on the view ‹SD R cs›: the arena
  invariant with slack, and the clause facts of the database clauses.›
definition W5v :: "cst ⇒ bool" where
  "W5v cs ⟷ arena_wf' (ar cs) ∧ (∀r∈db_refs cs. alive (ar cs) r) ∧
     (∀r∈db_refs cs. 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0)"

text ‹An alive watched clause is a database clause (under ‹swf› the dummy
  units and the zombies are alive but never watched).›
definition WD :: "cst ⇒ bool" where
  "WD cs ⟷ (∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)). alive (ar cs) (wref w) ⟶ wref w ∈ db_refs cs)"

text ‹‹solver_wf_m7› with W5 replaced by ‹W5v› and W11 by ‹WD›.›
definition m7v :: "cst ⇒ bool" where
  "m7v cs ⟷
     W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 cs ∧ W5v cs ∧ W6 cs ∧ W8 cs ∧ W9 cs ∧ W10 cs ∧ WD cs"

lemma m7vD:
  assumes "m7v cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5v cs" "W6 cs" "W8 cs" "W9 cs" "W10 cs" "WD cs"
  using assms by (simp_all add: m7v_def)

lemma W5v_cong: "ar cs' = ar cs ⟹ cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹ nv cs' = nv cs ⟹ W5v cs' = W5v cs"
  by (simp add: W5v_def db_refs_def clits_def cl_def)

lemma WD_cong:
  "ar cs' = ar cs ⟹ cls cs' = cls cs ⟹ lrn cs' = lrn cs ⟹ nv cs' = nv cs ⟹ cst.wl cs' = cst.wl cs ⟹ WD cs' = WD cs"
  by (simp add: WD_def db_refs_def)

lemma W5v_alive: "W5v cs ⟹ r ∈ db_refs cs ⟹ alive (ar cs) r"
  by (simp add: W5v_def)

lemma W5v_ne_undef: "W5v cs ⟹ r ∈ db_refs cs ⟹ r ≠ cref_undef"
  using W5v_alive[of cs r] arena_ref_ne_undef_w2[of "ar cs" r] by (auto simp: W5v_def alive_def)

lemma W5v_clause:
  assumes "W5v cs" "r ∈ db_refs cs"
  shows "2 ≤ length (clits cs r)" "distinct (map lit_var (clits cs r))"
        "∀l∈set (clits cs r). valid_lit (nv cs) l" "c_mark (cl cs r) = 0"
  using assms by (auto simp: W5v_def)

lemma W5v_l01:
  assumes "W5v cs" "r ∈ db_refs cs"
  shows "clits cs r ! 0 ≠ clits cs r ! 1" "lit_var (clits cs r ! 0) ≠ lit_var (clits cs r ! 1)"
    "valid_lit (nv cs) (clits cs r ! 0)" "valid_lit (nv cs) (clits cs r ! 1)"
    "clits cs r ! 0 ∈ set (clits cs r)" "clits cs r ! 1 ∈ set (clits cs r)"
proof -
  have len: "2 ≤ length (clits cs r)" and d: "distinct (map lit_var (clits cs r))"
    and v: "∀l∈set (clits cs r). valid_lit (nv cs) l"
    using W5v_clause[OF assms] by auto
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

text ‹Conflict mode, outer and inner loop invariants (BCP_Steps.thy:29,
  1587, 1593) with ‹m7v›.›
definition CMv :: "cst ⇒ 32 word ⇒ nat ⇒ bool" where
  "CMv cs cr qc ⟷
     m7v cs ∧ ok cs ∧ cr ∈ db_refs cs ∧ (∀l∈set (clits cs cr). false_lit cs l) ∧
     tlast cs ≤ qc ∧ qc < length (trail cs) ∧ lit_neg (trail cs ! qc) ∈ set (clits cs cr) ∧
     qh cs = length (trail cs) ∧ wl_inv qc cs"

definition POv :: "cst ⇒ bool" where
  "POv cs ⟷ m7v cs ∧ ok cs ∧ dirties cs = [] ∧ (∀y<2 * nv cs. ¬ snd (cst.wl cs ! y)) ∧ wl_inv (qh cs) cs"

definition PIv :: "cst ⇒ lit ⇒ watcher list ⇒ watcher list ⇒ bool" where
  "PIv cs p Kw P ⟷
     m7v cs ∧ ok cs ∧ dirties cs = [] ∧ (∀y<2 * nv cs. ¬ snd (cst.wl cs ! y)) ∧
     0 < qh cs ∧ trail cs ! (qh cs - 1) = p ∧ tlast cs ≤ qh cs - 1 ∧
     fst (cst.wl cs ! nat p) = Kw @ P ∧ wl_invP (qh cs) p P cs"

section ‹Copies of the step lemmas on the view›

text ‹Copy of BCP_Steps.thy:1287.›
theorem perm_wf_v:
  assumes wf: "m7v cs" and rdb: "r ∈ db_refs cs" and pm: "mset L' = mset (clits cs r)"
    and nr: "∀i<length (trail cs). rsn cs ! lit_var (trail cs ! i) ≠ r"
  shows "W0 (set_lits cs r L')" "W1 (set_lits cs r L')" "W2 (set_lits cs r L')" "W3 (set_lits cs r L')"
    "W4 (set_lits cs r L')" "W5v (set_lits cs r L')" "W8 (set_lits cs r L')" "W9 (set_lits cs r L')"
    "W10 (set_lits cs r L')" "WD (set_lits cs r L')"
proof -
  note w = m7vD[OF wf]
  let ?c = "set_lits cs r L'"
  have aw: "arena_wf' (ar cs)" using w(6) by (auto simp: W5v_def)
  have arr: "r ∈ arefs (ar cs)" using W5v_alive[OF w(6) rdb] by (simp add: alive_def)
  note SP = set_lits_props_w2[OF aw arr, where L'=L']
  note MLs = mset_lits[OF pm]
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r'
    using W5v_alive[OF w(6) that] by (simp add: alive_def)
  show "W0 ?c" "W1 ?c" "W2 ?c" "W3 ?c" "W8 ?c" "W9 ?c"
    using w W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W3_cong[of ?c cs] W8_cong[of ?c cs]
      bcp_W9_cong[of ?c cs] by simp_all
  show "WD ?c" using w(11) SP(2) by (simp add: WD_def)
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
  show "W5v ?c"
  proof -
    have W5c: "∀r∈db_refs cs. 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
      using w(6) by (simp_all add: W5v_def)
    have awc: "arena_wf' (ar ?c)" by (rule arena_wf'_set_lits[OF aw arr pm])
    have cl5: "∀r'∈db_refs cs. 2 ≤ length (clits ?c r') ∧ distinct (map lit_var (clits ?c r')) ∧
                     (∀l∈set (clits ?c r'). valid_lit (nv cs) l) ∧ c_mark (cl ?c r') = 0"
      using W5c SP(3,5) dba MLs by auto
    show ?thesis unfolding W5v_def using awc SP(2) cl5 w(6) by (simp add: W5v_def)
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

text ‹Copy of BCP_Steps.thy:1441.›
theorem bcp_enq_wf_v:
  assumes wf: "m7v cs" and vl: "valid_lit (nv cs) l"
    and un: "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)"
    and rdb: "r ∈ db_refs cs" and r0: "clits cs r ! 0 = l"
    and rf: "∀l'∈set (tl (clits cs r)). lit_neg l' ∈ set (trail cs)"
  shows "m7v (enq cs l r)"
proof -
  note w = m7vD[OF wf]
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
      have "r ≠ cref_undef" using W5v_ne_undef[OF w(6) rdb] .
      then show ?thesis unfolding e(1) unfolding e(2,3) using W5v_alive[OF w(6) rdb] rdb r0 rf by simp
    qed
  qed
  have rest: "W5v ?c" "W6 ?c" "W9 ?c" "W10 ?c" "WD ?c"
    using w W5v_cong[of ?c cs] bcp_W6_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W10_cong[of ?c cs] WD_cong[of ?c cs]
    by simp_all
  have W8c: "W8 ?c"
    using w(8) ass' unfolding W8_def by (auto split: if_splits)
  show ?thesis using W0c W1c W2c W3c W4c rest W8c by (simp add: m7v_def)
qed

text ‹Copy of BCP_Steps.thy:1644.›
lemma PO_PI_v:
  assumes po: "POv cs" and q: "qh cs < length (trail cs)"
  shows "PIv (cs⦇qh := Suc (qh cs)⦈) (trail cs ! qh cs) [] (fst (cst.wl cs ! nat (trail cs ! qh cs)))"
proof -
  have m: "m7v cs" and wi: "wl_inv (qh cs) cs" using po by (simp_all add: POv_def)
  note w = m7vD[OF m]
  let ?c = "cs⦇qh := Suc (qh cs)⦈" and ?p = "trail cs ! qh cs"
  have W3c: "W3 ?c" using w(4) q by (simp add: W3_def tlast_def split: if_splits)
  have mc: "m7v ?c"
    using w W3c W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W4_cong[of ?c cs] W5v_cong[of ?c cs]
      bcp_W6_cong[of ?c cs] W8_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W10_cong[of ?c cs] WD_cong[of ?c cs]
    by (simp add: m7v_def)
  have tl: "tlast ?c ≤ qh ?c - 1" using w(4) by (simp add: W3_def tlast_def split: if_splits)
  have tk: "take (Suc (qh cs)) (trail cs) = take (qh cs) (trail cs) @ [?p]" using q by (simp add: take_Suc_conv_app_nth)
  have "wl_invP (qh ?c) ?p (fst (cst.wl cs ! nat ?p)) ?c"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r k assume r: "r ∈ db_refs ?c" and k: "k < (2::nat)"
      and pr: "lit_neg (clits ?c r ! k) ∈ set (take (qh ?c) (trail ?c)) ∧
               ¬ (clits ?c r ! k = lit_neg ?p ∧ r ∈ wref ` set (fst (cst.wl cs ! nat ?p)))"
    have r': "r ∈ db_refs cs" using r by (simp add: db_refs_def)
    have "lit_neg (clits cs r ! k) ∈ set (take (qh cs) (trail cs))"
    proof (rule ccontr)
      assume "lit_neg (clits cs r ! k) ∉ set (take (qh cs) (trail cs))"
      then have "lit_neg (clits cs r ! k) = ?p" using pr tk by (auto simp: clits_def cl_def)
      then have e: "clits cs r ! k = lit_neg ?p" by (metis lit_neg_neg)
      have "count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
        using w(7) r' k unfolding W6_def by blast
      then have "r ∈ wref ` set (fst (cst.wl cs ! nat ?p))" using e
        by (metis count_list_0_iff lit_neg_neg set_map zero_neq_one)
      with pr e show False by (simp add: clits_def cl_def)
    qed
    then show "∃Kw∈set (clits ?c r). Kw ∈ set (trail ?c) ∧ lv ?c (lit_var Kw) ≤ lv ?c (lit_var (clits ?c r ! k))"
      using wi r' k unfolding wl_inv_def by (simp add: clits_def cl_def lv_def)
  qed
  then show ?thesis using mc po tl q unfolding PIv_def POv_def by simp
qed

theorem PI_exit_v:
  assumes "PIv cs p Kw []"
  shows "POv cs" "fst (cst.wl cs ! nat p) = Kw"
  using assms by (simp_all add: PIv_def POv_def)

subsection ‹Facts about the current watcher›

text ‹Copy of BCP_Steps.thy:1689.›
lemma PI_facts_v:
  assumes pi: "PIv cs p Kw (w # P)"
  shows "nat p < 2 * nv cs" "int (nat p) = p" "valid_lit (nv cs) p" "p ∈ set (take (qh cs) (trail cs))"
    "p ∈ set (trail cs)" "lv cs (lit_var p) = dl cs" "qh cs ≤ length (trail cs)"
    "wref w ∈ db_refs cs" "clits cs (wref w) ! 0 = lit_neg p ∨ clits cs (wref w) ! 1 = lit_neg p"
    "wblk w ∈ set (clits cs (wref w))" "wref w ∉ wref ` set Kw" "wref w ∉ wref ` set P"
    "trail cs ! (qh cs - 1) = p" "tlast cs ≤ qh cs - 1"
proof -
  have m: "m7v cs" and nd: "∀y<2 * nv cs. ¬ snd (cst.wl cs ! y)" and q0: "0 < qh cs"
    and tp: "trail cs ! (qh cs - 1) = p" and tl: "tlast cs ≤ qh cs - 1"
    and ls: "fst (cst.wl cs ! nat p) = Kw @ w # P" using pi by (simp_all add: PIv_def)
  show "trail cs ! (qh cs - 1) = p" "tlast cs ≤ qh cs - 1" using tp tl .
  note w = m7vD[OF m]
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
  have wm: "w ∈ set (fst (cst.wl cs ! nat p))" using ls by simp
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    using w(7) unfolding W6_def by blast+
  note ww = W6c(1)[rule_format, OF x(1) wm]
  have al: "alive (ar cs) (wref w)" using ww nd x(1) by blast
  then show rdb: "wref w ∈ db_refs cs" using w(11) x(1) wm unfolding WD_def by blast
  have "p ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)}" using ww al x(2) by simp
  then show k: "clits cs (wref w) ! 0 = lit_neg p ∨ clits cs (wref w) ! 1 = lit_neg p" by (auto dest: sym)
  show "wblk w ∈ set (clits cs (wref w))" using ww al by simp
  obtain k where kk: "k < (2::nat)" "clits cs (wref w) ! k = lit_neg p"
  proof (cases "clits cs (wref w) ! 0 = lit_neg p")
    case True then show ?thesis using that[of 0] by simp
  next
    case False then show ?thesis using that[of 1] k by simp
  qed
  have "count_list (map wref (fst (cst.wl cs ! nat p))) (wref w) = 1"
    using W6c(2) rdb kk by (metis lit_neg_neg)
  then have "count_list (map wref Kw) (wref w) = 0" "count_list (map wref P) (wref w) = 0" using ls by simp_all
  then show "wref w ∉ wref ` set Kw" "wref w ∉ wref ` set P" by (simp_all add: count_list_0_iff)
qed

subsection ‹Case: the blocker is true (175)›

theorem step_blocker_true_v:
  assumes pi: "PIv cs p Kw (w # P)" and bt: "wblk w ∈ set (trail cs)"
  shows "PIv cs p (Kw @ [w]) P"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" using pi by (simp add: PIv_def)
  note wf = m7vD[OF m]
  have "wl_invP (qh cs) p P cs"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
      and pr: "lit_neg (clits cs r ! k) ∈ set (take (qh cs) (trail cs)) ∧ ¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set P)"
    show "∃Kw∈set (clits cs r). Kw ∈ set (trail cs) ∧ lv cs (lit_var Kw) ≤ lv cs (lit_var (clits cs r ! k))"
    proof (cases "clits cs r ! k = lit_neg p ∧ r = wref w")
      case True
      have "lv cs (lit_var (wblk w)) ≤ dl cs" using lv_le_dl[OF wf(2,3) bt] .
      then show ?thesis using True F(6,10) bt by (intro bexI[of _ "wblk w"]) auto
    next
      case False
      then have "¬ (clits cs r ! k = lit_neg p ∧ r ∈ wref ` set (w # P))" using pr by auto
      then show ?thesis using pi r k pr unfolding PIv_def wl_invP_def by blast
    qed
  qed
  then show ?thesis using pi by (simp add: PIv_def)
qed

subsection ‹Replacing the current watcher in place›


text ‹Copy of BCP_Steps.thy:1795.›
lemma keep_wf_v:
  assumes pi: "PIv cs p Kw (w # P)" and r: "wref w' = wref w" and b: "wblk w' ∈ set (clits cs (wref w))"
  shows "m7v (keep_eff cs p Kw w' P)" "∀y<2 * nv cs. ¬ snd (cst.wl (keep_eff cs p Kw w' P) ! y)"
    "fst (cst.wl (keep_eff cs p Kw w' P) ! nat p) = (Kw @ [w']) @ P"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" and nd: "∀y<2 * nv cs. ¬ snd (cst.wl cs ! y)"
    and ls: "fst (cst.wl cs ! nat p) = Kw @ w # P" using pi by (simp_all add: PIv_def)
  note wf = m7vD[OF m]
  let ?c = "keep_eff cs p Kw w' P" and ?x = "nat p"
  have lw: "length (cst.wl cs) = 2 * nv cs" using wf(1) by (simp add: W0_def)
  have nth: "cst.wl ?c ! y = (if y = ?x then (Kw @ w' # P, False) else cst.wl cs ! y)" for y
    using F(1) lw by (simp add: keep_eff_def)
  have lc: "length (cst.wl ?c) = length (cst.wl cs)" by (simp add: keep_eff_def)
  show "fst (cst.wl ?c ! ?x) = (Kw @ [w']) @ P" using nth by simp
  show nd': "∀y<2 * nv cs. ¬ snd (cst.wl ?c ! y)" using nth nd by simp
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    using wf(7) unfolding W6_def by blast+
  have wm: "w ∈ set (fst (cst.wl cs ! ?x))" using ls by simp
  note ww = W6c(1)[rule_format, OF F(1) wm]
  have vb: "valid_lit (nv cs) (wblk w')" using b W5v_clause(3)[OF wf(6) F(8)] by blast
  have C1: "∀x<2 * nv cs. ∀v∈set (fst (cst.wl ?c ! x)).
        wref v ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk v) ∧
        (alive (ar cs) (wref v) ⟶
           int x ∈ {lit_neg (clits cs (wref v) ! 0), lit_neg (clits cs (wref v) ! 1)} ∧
           wblk v ∈ set (clits cs (wref v))) ∧
        (¬ alive (ar cs) (wref v) ⟶ snd (cst.wl ?c ! x))"
  proof (intro allI impI ballI)
    fix x v assume x: "x < 2 * nv cs" and v: "v ∈ set (fst (cst.wl ?c ! x))"
    show "wref v ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk v) ∧
        (alive (ar cs) (wref v) ⟶
           int x ∈ {lit_neg (clits cs (wref v) ! 0), lit_neg (clits cs (wref v) ! 1)} ∧
           wblk v ∈ set (clits cs (wref v))) ∧
        (¬ alive (ar cs) (wref v) ⟶ snd (cst.wl ?c ! x))"
    proof (cases "x = ?x ∧ v = w'")
      case True
      have alw: "alive (ar cs) (wref w)" using W5v_alive[OF wf(6) F(8)] .
      then show ?thesis using True ww r vb b by simp
    next
      case False
      then have "v ∈ set (fst (cst.wl cs ! x))" using v nth ls by (auto split: if_splits)
      note vv = W6c(1)[rule_format, OF x this]
      have "alive (ar cs) (wref v)" using vv nd x by blast
      then show ?thesis using vv by simp
    qed
  qed
  have C2: "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits cs r ! k))))) r = 1"
  proof (intro ballI allI impI)
    fix r k assume "r ∈ db_refs cs" "k < (2::nat)"
    moreover have "map wref (fst (cst.wl ?c ! y)) = map wref (fst (cst.wl cs ! y))" for y
      using nth ls r by simp
    ultimately show "count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W6c(2) by simp
  qed
  have WDc: "WD ?c" unfolding WD_def
  proof (intro allI impI ballI)
    fix x v assume x: "x < 2 * nv ?c" and v: "v ∈ set (fst (cst.wl ?c ! x))" and a: "alive (ar ?c) (wref v)"
    show "wref v ∈ db_refs ?c"
    proof (cases "x = ?x ∧ v = w'")
      case True then show ?thesis using r F(8) by simp
    next
      case False
      then have "v ∈ set (fst (cst.wl cs ! x))" using v nth ls by (auto split: if_splits)
      then show ?thesis using wf(11) x a by (auto simp: WD_def)
    qed
  qed
  have "W6 ?c" unfolding W6_def using C1 C2 nd' by simp
  then show "m7v ?c"
    using WDc wf lc W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W3_cong[of ?c cs] W4_cong[of ?c cs]
      W5v_cong[of ?c cs] W8_cong[of ?c cs] bcp_W9_cong[of ?c cs] bcp_W10_cong[of ?c cs] WD_cong[of ?c cs]
    by (simp add: m7v_def keep_eff_def)
qed

text ‹Copy of BCP_Steps.thy:1935.›
theorem step_first_true_v:
  assumes pi: "PIv cs p Kw (w # P)" and ft: "clits cs (wref w) ! 0 ∈ set (trail cs)"
  shows "PIv (keep_eff cs p Kw (wref w, clits cs (wref w) ! 0) P) p (Kw @ [(wref w, clits cs (wref w) ! 0)]) P"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" using pi by (simp add: PIv_def)
  note wf = m7vD[OF m]
  note l01 = W5v_l01[OF wf(6) F(8)]
  note KW = keep_wf_v[OF pi, of "(wref w, clits cs (wref w) ! 0)", simplified, OF l01(5)]
  have "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PIv_def)
  then have "wl_invP (qh cs) p P cs"
    by (rule wl_invP_drop[OF _ l01(5) ft]) (use lv_le_dl[OF wf(2,3) ft] F(6) in simp)
  then show ?thesis using pi KW wl_invP_frame[of "keep_eff cs p Kw (wref w, clits cs (wref w) ! 0) P" cs]
    by (simp add: PIv_def)
qed

subsection ‹Case: conflict (213-216)›

theorem step_conflict_v:
  assumes pi: "PIv cs p Kw (w # P)" and l1: "clits cs (wref w) ! 1 = lit_neg p"
    and f0: "lit_neg (clits cs (wref w) ! 0) ∈ set (trail cs)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits cs (wref w)) ⟶ lit_neg (clits cs (wref w) ! k) ∈ set (trail cs)"
  shows "CMv ((keep_eff cs p Kw (wref w, clits cs (wref w) ! 0) P)⦇qh := length (trail cs)⦈) (wref w) (qh cs - 1)"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" using pi by (simp add: PIv_def)
  note wf = m7vD[OF m]
  note l01 = W5v_l01[OF wf(6) F(8)]
  let ?c1 = "keep_eff cs p Kw (wref w, clits cs (wref w) ! 0) P"
  let ?c = "?c1⦇qh := length (trail cs)⦈"
  note KW = keep_wf_v[OF pi, of "(wref w, clits cs (wref w) ! 0)", simplified, OF l01(5)]
  note w1 = m7vD[OF KW(1)]
  have W3c: "W3 ?c" using w1(4) by (simp add: W3_def tlast_def split: if_splits)
  have mc: "m7v ?c"
    using w1 W3c W0_cong[of ?c ?c1] W1_cong[of ?c ?c1] W2_cong[of ?c ?c1] W4_cong[of ?c ?c1] W5v_cong[of ?c ?c1]
      bcp_W6_cong[of ?c ?c1] W8_cong[of ?c ?c1] bcp_W9_cong[of ?c ?c1] bcp_W10_cong[of ?c ?c1] WD_cong[of ?c ?c1]
    by (simp add: m7v_def)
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
  have q: "0 < qh cs" using pi by (simp add: PIv_def)
  have qc: "qh cs - 1 < length (trail cs)" using F(7) q by simp
  have dt: "distinct (trail cs)" using W1_distinct[OF wf(2)] by (simp add: distinct_map)
  have pnot: "p ∉ set (take (qh cs - 1) (trail cs))" using distinct_nth_notin_take[OF dt qc] F(13) by simp
  have tk: "set (take (qh cs - 1) (trail cs)) ⊆ set (take (qh cs) (trail cs))"
    by (simp add: set_take_subset_set_take)
  have wi: "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PIv_def)
  have "wl_inv (qh cs - 1) cs"
    unfolding wl_inv_def
  proof (intro ballI allI impI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
      and pr: "lit_neg (clits cs r ! k) ∈ set (take (qh cs - 1) (trail cs))"
    have "clits cs r ! k ≠ lit_neg p" using pr pnot by auto
    then show "∃Kw∈set (clits cs r). Kw ∈ set (trail cs) ∧ lv cs (lit_var Kw) ≤ lv cs (lit_var (clits cs r ! k))"
      using wi r k pr tk unfolding wl_invP_def by blast
  qed
  then have "wl_inv (qh cs - 1) ?c" by (simp add: wl_inv_def)
  moreover have "ok cs" using pi by (simp add: PIv_def)
  ultimately show ?thesis unfolding CMv_def using mc F(8,14) af qc F(13) l01(6) l1
    by (simp add: false_lit_def)
qed

subsection ‹Case: unit (217)›

theorem step_unit_v:
  assumes pi: "PIv cs p Kw (w # P)" and l1: "clits cs (wref w) ! 1 = lit_neg p"
    and nt: "clits cs (wref w) ! 0 ∉ set (trail cs)" and nf: "lit_neg (clits cs (wref w) ! 0) ∉ set (trail cs)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits cs (wref w)) ⟶ lit_neg (clits cs (wref w) ! k) ∈ set (trail cs)"
  shows "PIv (enq (keep_eff cs p Kw (wref w, clits cs (wref w) ! 0) P) (clits cs (wref w) ! 0) (wref w))
            p (Kw @ [(wref w, clits cs (wref w) ! 0)]) P"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" using pi by (simp add: PIv_def)
  note wf = m7vD[OF m]
  note l01 = W5v_l01[OF wf(6) F(8)]
  let ?r = "wref w" and ?f = "clits cs (wref w) ! 0"
  let ?c1 = "keep_eff cs p Kw (?r, ?f) P"
  let ?c = "enq ?c1 ?f ?r"
  note KW = keep_wf_v[OF pi, of "(?r, ?f)", simplified, OF l01(5)]
  note w1 = m7vD[OF KW(1)]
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
  have mc: "m7v ?c"
    by (rule bcp_enq_wf_v[OF KW(1)]) (use l01 nt nf F(8) rf in simp_all)
  have vf: "lit_var ?f < length (lvl cs)" using l01(3) wf(1) by (simp add: valid_lit_def W0_def)
  have wi1: "wl_invP (qh cs) p (w # P) ?c1"
    using pi wl_invP_frame[of ?c1 cs] by (simp add: PIv_def)
  have wi2: "wl_invP (qh cs) p (w # P) ?c"
    using enq_wl_invP[OF w1(2) _ _ _ valid_lit_ok[OF l01(3)] wi1, of ?r] F(7) nt nf by simp
  have nvp: "lit_var p ≠ lit_var ?f"
    using unassigned_var[OF wf(2) valid_lit_ok[OF l01(3)] nt nf] F(5) by (metis rev_image_eqI)
  have lvp: "lv ?c (lit_var p) = dl cs" using enq_lv[OF nvp, of ?c1 ?r] F(6) by simp
  have lvf: "lv ?c (lit_var ?f) = dl cs" using enq_lv_self[of ?f ?c1 ?r] vf by simp
  have wi: "wl_invP (qh cs) p P ?c"
    by (rule wl_invP_drop[OF wi2, of ?f]) (use l01(5) lvp lvf in simp_all)
  have q: "0 < qh cs" using pi by (simp add: PIv_def)
  have qc: "qh cs - 1 < length (trail cs)" using F(7) q by simp
  have tl: "tlast ?c = tlast cs" by (simp add: tlast_def)
  show ?thesis
    unfolding PIv_def using mc pi KW(2,3) wi q qc F(13,14) tl by (simp add: PIv_def nth_append)
qed

subsection ‹The swap of the two watched literals (181)›

text ‹Copy of BCP_Steps.thy:2075.›
lemma not_reason_v:
  assumes "W4 cs" "W5v cs" "r ∈ db_refs cs" "clits cs r ! 0 ∉ set (trail cs)"
  shows "∀i<length (trail cs). rsn cs ! lit_var (trail cs ! i) ≠ r"
proof (intro allI impI notI)
  fix i assume i: "i < length (trail cs)" and e: "rsn cs ! lit_var (trail cs ! i) = r"
  have "r ≠ cref_undef" using W5v_ne_undef[OF assms(2,3)] .
  then have "clits cs r ! 0 = trail cs ! i" using assms(1) i e unfolding W4_def by blast
  then show False using assms(4) i by simp
qed

text ‹Copy of BCP_Steps.thy:2088.›
theorem step_swap_v:
  assumes pi: "PIv cs p Kw (w # P)" and l0: "clits cs (wref w) ! 0 = lit_neg p"
  shows "PIv (set_lits cs (wref w) (swap01 (clits cs (wref w)))) p Kw (w # P)"
    "clits (set_lits cs (wref w) (swap01 (clits cs (wref w)))) (wref w) ! 0 = clits cs (wref w) ! 1"
    "clits (set_lits cs (wref w) (swap01 (clits cs (wref w)))) (wref w) ! 1 = lit_neg p"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" and nd: "∀y<2 * nv cs. ¬ snd (cst.wl cs ! y)" using pi by (simp_all add: PIv_def)
  note wf = m7vD[OF m]
  let ?r = "wref w" and ?L = "clits cs (wref w)"
  let ?L' = "swap01 ?L"
  let ?c = "set_lits cs ?r ?L'"
  have len: "2 ≤ length ?L" using W5v_clause(1)[OF wf(6) F(8)] .
  note SW = swap01_props[OF len]
  have aw: "arena_wf' (ar cs)" using wf(6) by (simp add: W5v_def)
  have arr: "?r ∈ arefs (ar cs)" using W5v_alive[OF wf(6) F(8)] by (simp add: alive_def)
  note SP = set_lits_props_w2[OF aw arr, where L'="?L'"]
  have nt: "?L ! 0 ∉ set (trail cs)" using l0 F(5) W1_not_both[OF wf(2)] by metis
  note PW = perm_wf_v[OF m F(8) SW(1) not_reason_v[OF wf(5,6) F(8) nt]]
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r'
    using W5v_alive[OF wf(6) that] by (simp add: alive_def)
  show c0: "clits ?c ?r ! 0 = ?L ! 1" and c1: "clits ?c ?r ! 1 = lit_neg p"
    using SP(3)[OF arr] SW l0 by simp_all
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (cst.wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using wf(7) unfolding W6_def by blast+
  have cl': "clits ?c r' = (if r' = ?r then ?L' else clits cs r')" if "r' ∈ arefs (ar cs)" for r'
    using SP(3)[OF that] .
  have C1: "∀x<2 * nv cs. ∀v∈set (fst (cst.wl ?c ! x)).
        wref v ∈ arefs (ar ?c) ∧ valid_lit (nv ?c) (wblk v) ∧
        (alive (ar ?c) (wref v) ⟶
           int x ∈ {lit_neg (clits ?c (wref v) ! 0), lit_neg (clits ?c (wref v) ! 1)} ∧
           wblk v ∈ set (clits ?c (wref v))) ∧
        (¬ alive (ar ?c) (wref v) ⟶ snd (cst.wl ?c ! x))"
  proof (intro allI impI ballI)
    fix x v assume x: "x < 2 * nv cs" and v: "v ∈ set (fst (cst.wl ?c ! x))"
    note vv = W6c(1)[rule_format, OF x v[simplified]]
    show "wref v ∈ arefs (ar ?c) ∧ valid_lit (nv ?c) (wblk v) ∧
        (alive (ar ?c) (wref v) ⟶
           int x ∈ {lit_neg (clits ?c (wref v) ! 0), lit_neg (clits ?c (wref v) ! 1)} ∧
           wblk v ∈ set (clits ?c (wref v))) ∧
        (¬ alive (ar ?c) (wref v) ⟶ snd (cst.wl ?c ! x))"
    proof (cases "wref v = ?r")
      case True
      then show ?thesis using vv SP(1,2) cl'[OF arr] SW by (auto simp: insert_commute)
    next
      case False
      then show ?thesis using vv SP(1,2) cl' by simp
    qed
  qed
  have C2: "∀r'∈db_refs ?c. ∀k<2. count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
  proof (intro ballI allI impI)
    fix r' k assume r': "r' ∈ db_refs ?c" and k: "k < (2::nat)"
    then have r0: "r' ∈ db_refs cs" by simp
    show "count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
    proof (cases "r' = ?r")
      case True
      then show ?thesis using W6c(2) r0 k cl'[OF arr] SW by (auto simp: less_2_cases_iff)
    next
      case False
      then show ?thesis using W6c(2) r0 k cl'[OF dba[OF r0]] by simp
    qed
  qed
  have "W6 ?c" unfolding W6_def using C1 C2 W6c(3) by simp
  then have mc: "m7v ?c" using PW by (simp add: m7v_def)
  have lvc: "lv ?c = lv cs" by (simp add: lv_def fun_eq_iff)
  have wi: "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PIv_def)
  have "wl_invP (qh cs) p (w # P) ?c"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r' k assume r': "r' ∈ db_refs ?c" and k: "k < (2::nat)"
      and pr: "lit_neg (clits ?c r' ! k) ∈ set (take (qh cs) (trail ?c)) ∧
               ¬ (clits ?c r' ! k = lit_neg p ∧ r' ∈ wref ` set (w # P))"
    then have r0: "r' ∈ db_refs cs" by simp
    show "∃Kw∈set (clits ?c r'). Kw ∈ set (trail ?c) ∧ lv ?c (lit_var Kw) ≤ lv ?c (lit_var (clits ?c r' ! k))"
    proof (cases "r' = ?r")
      case True
      then have e: "clits ?c r' = ?L'" using cl'[OF arr] by simp
      obtain k' where k': "k' < 2" "?L' ! k = ?L ! k'"
        using k SW(2,3) by (cases k) (auto intro: that[of 1] that[of 0])
      have "lit_neg (?L ! k') ∈ set (take (qh cs) (trail cs)) ∧ ¬ (?L ! k' = lit_neg p ∧ ?r ∈ wref ` set (w # P))"
        using pr e k' True by simp
      then have "∃Kw∈set ?L. Kw ∈ set (trail cs) ∧ lv cs (lit_var Kw) ≤ lv cs (lit_var (?L ! k'))"
        using wi F(8) k'(1) unfolding wl_invP_def by blast
      then show ?thesis using e k' SW(4) lvc True by simp
    next
      case False
      then show ?thesis using wi r0 k pr cl'[OF dba[OF r0]] lvc unfolding wl_invP_def by simp
    qed
  qed
  moreover have "tlast ?c = tlast cs" by (simp add: tlast_def)
  ultimately show "PIv ?c p Kw (w # P)" using pi mc by (simp add: PIv_def)
qed

subsection ‹Case: a new watch is found (194-209)›


text ‹Copy of BCP_Steps.thy:2198.›
theorem step_move_v:
  assumes pi: "PIv cs p Kw (w # P)" and l1: "clits cs (wref w) ! 1 = lit_neg p"
    and nt: "clits cs (wref w) ! 0 ∉ set (trail cs)"
    and k: "2 ≤ k" "k < length (clits cs (wref w))"
    and nfk: "lit_neg (clits cs (wref w) ! k) ∉ set (trail cs)"
  shows "nat (lit_neg (clits cs (wref w) ! k)) ≠ nat p"
    "nat (lit_neg (clits cs (wref w) ! k)) < 2 * nv cs"
    "PIv (move_eff cs p Kw P (wref w) k) p Kw P"
proof -
  note F = PI_facts_v[OF pi]
  have m: "m7v cs" and nd: "∀y<2 * nv cs. ¬ snd (cst.wl cs ! y)"
    and ls: "fst (cst.wl cs ! nat p) = Kw @ w # P" using pi by (simp_all add: PIv_def)
  note wf = m7vD[OF m]
  let ?r = "wref w" and ?L = "clits cs (wref w)" and ?x = "nat p"
  define L' where "L' = ?L[1 := ?L ! k, k := ?L ! 1]"
  define y where "y = nat (lit_neg (?L ! k))"
  let ?c1 = "set_lits cs ?r L'"
  let ?W = "wl_push y (?r, ?L ! 0) ((cst.wl cs)[?x := (Kw @ P, False)])"
  have ce: "move_eff cs p Kw P ?r k = ?c1⦇cst.wl := ?W⦈" by (simp add: move_eff_def Let_def L'_def y_def)
  note l01 = W5v_l01[OF wf(6) F(8)]
  have dv: "distinct (map lit_var ?L)" and vl: "∀l∈set ?L. valid_lit (nv cs) l" using W5v_clause[OF wf(6) F(8)] by auto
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
  have aw: "arena_wf' (ar cs)" using wf(6) by (simp add: W5v_def)
  have arr: "?r ∈ arefs (ar cs)" using W5v_alive[OF wf(6) F(8)] by (simp add: alive_def)
  note SP = set_lits_props_w2[OF aw arr, where L'=L']
  note PW = perm_wf_v[OF m F(8) msL' not_reason_v[OF wf(5,6) F(8) nt]]
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r'
    using W5v_alive[OF wf(6) that] by (simp add: alive_def)
  have cl': "clits ?c1 r' = (if r' = ?r then L' else clits cs r')" if "r' ∈ arefs (ar cs)" for r'
    using SP(3)[OF that] .
  have lw: "length (cst.wl cs) = 2 * nv cs" using wf(1) by (simp add: W0_def)
  have nthW: "?W ! z = (if z = y then (fst (cst.wl cs ! y) @ [(?r, ?L ! 0)], snd (cst.wl cs ! y))
                        else if z = ?x then (Kw @ P, False) else cst.wl cs ! z)" for z
    using yb(1) F(1) lw yx by (simp add: wl_push_nth)
  have lW: "length ?W = length (cst.wl cs)" by simp
  \<comment> ‹where the watchers of the current clause are›
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    using wf(7) unfolding W6_def by blast+
  have alr: "alive (ar cs) ?r" using W5v_alive[OF wf(6) F(8)] .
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
  have r_only: "z = nat (lit_neg (?L ! 0)) ∨ z = ?x" if "z < 2 * nv cs" "v ∈ set (fst (cst.wl cs ! z))" "wref v = ?r" for z v
  proof -
    have "int z ∈ {lit_neg (?L ! 0), lit_neg (?L ! 1)}" using W6c(1)[rule_format, OF that(1,2)] alr that(3) by simp
    then show ?thesis using a_idx(2) F(2) l1 by auto
  qed
  have ry0: "count_list (map wref (fst (cst.wl cs ! y))) ?r = 0"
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
      have vo: "v ∈ set (fst (cst.wl cs ! z))"
      proof (cases "z = y")
        case True then show ?thesis using v nthW[of z] False by simp
      next
        case False then show ?thesis using v nthW[of z] ls by (cases "z = ?x") auto
      qed
      have vr: "z = ?x ⟹ wref v ≠ ?r"
      proof -
        assume zx: "z = ?x"
        then have "v ∈ set (Kw @ P)" using v nthW[of z] yx by simp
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
    have mw: "count_list (map wref (fst (?W ! z))) r' = count_list (map wref (fst (cst.wl cs ! z))) r'
               + (if z = y ∧ r' = ?r then 1 else 0) - (if z = ?x ∧ r' = ?r then 1 else 0)" for z
      using nthW[of z] ls yx by auto
    show "count_list (map wref (fst (?W ! nat (lit_neg (clits ?c1 r' ! j))))) r' = 1"
    proof (cases "r' = ?r")
      case True
      show ?thesis
      proof (cases "j = 0")
        case True
        have e: "clits ?c1 r' ! j = ?L ! 0" using True ‹r' = ?r› cl'[OF arr] L'0 by simp
        have "count_list (map wref (fst (cst.wl cs ! nat (lit_neg (?L ! 0))))) ?r = 1"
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
  have W6': "W6 (?c1⦇cst.wl := ?W⦈)" unfolding W6_def using C1 C2 C3 by (simp add: clits_def cl_def db_refs_def)
  have WDc: "WD (?c1⦇cst.wl := ?W⦈)" unfolding WD_def
  proof (intro allI impI ballI)
    fix z v assume z: "z < 2 * nv (?c1⦇cst.wl := ?W⦈)" and v0: "v ∈ set (fst (cst.wl (?c1⦇cst.wl := ?W⦈) ! z))"
      and a: "alive (ar (?c1⦇cst.wl := ?W⦈)) (wref v)"
    have z': "z < 2 * nv cs" using z by simp
    have v: "v ∈ set (fst (?W ! z))" using v0 by simp
    show "wref v ∈ db_refs (?c1⦇cst.wl := ?W⦈)"
    proof (cases "z = y ∧ v = (?r, ?L ! 0)")
      case True then show ?thesis using F(8) by (simp add: db_refs_def)
    next
      case False
      have vo: "v ∈ set (fst (cst.wl cs ! z))"
      proof (cases "z = y")
        case True then show ?thesis using v nthW[of z] False by simp
      next
        case False then show ?thesis using v nthW[of z] ls by (cases "z = ?x") auto
      qed
      then show ?thesis using wf(11) z' a SP(2) by (auto simp: WD_def db_refs_def)
    qed
  qed
  have mc: "m7v (?c1⦇cst.wl := ?W⦈)"
    using WDc PW W6' lW W0_cong[of "?c1⦇cst.wl := ?W⦈" ?c1] W1_cong[of "?c1⦇cst.wl := ?W⦈" ?c1] W2_cong[of "?c1⦇cst.wl := ?W⦈" ?c1]
      W3_cong[of "?c1⦇cst.wl := ?W⦈" ?c1] W4_cong[of "?c1⦇cst.wl := ?W⦈" ?c1] W5v_cong[of "?c1⦇cst.wl := ?W⦈" ?c1]
      W8_cong[of "?c1⦇cst.wl := ?W⦈" ?c1] bcp_W9_cong[of "?c1⦇cst.wl := ?W⦈" ?c1] bcp_W10_cong[of "?c1⦇cst.wl := ?W⦈" ?c1]
      WD_cong[of "?c1⦇cst.wl := ?W⦈" ?c1]
    by (simp add: m7v_def)
  \<comment> ‹the pending two-watched-literal invariant›
  have wi: "wl_invP (qh cs) p (w # P) cs" using pi by (simp add: PIv_def)
  let ?c = "?c1⦇cst.wl := ?W⦈"
  have lvc: "lv ?c = lv cs" by (simp add: lv_def fun_eq_iff)
  have clc: "clits ?c = clits ?c1" by (simp add: clits_def cl_def fun_eq_iff)
  have "wl_invP (qh cs) p P ?c"
    unfolding wl_invP_def
  proof (intro ballI allI impI)
    fix r' j assume r': "r' ∈ db_refs ?c" and j: "j < (2::nat)"
      and pr: "lit_neg (clits ?c r' ! j) ∈ set (take (qh cs) (trail ?c)) ∧
               ¬ (clits ?c r' ! j = lit_neg p ∧ r' ∈ wref ` set P)"
    then have r0: "r' ∈ db_refs cs" by (simp add: db_refs_def)
    show "∃Kw∈set (clits ?c r'). Kw ∈ set (trail ?c) ∧ lv ?c (lit_var Kw) ≤ lv ?c (lit_var (clits ?c r' ! j))"
    proof (cases "r' = ?r")
      case True
      show ?thesis
      proof (cases "j = 0")
        case True
        have "lit_neg (?L ! 0) ∈ set (take (qh cs) (trail cs)) ∧ ¬ (?L ! 0 = lit_neg p ∧ ?r ∈ wref ` set (w # P))"
          using pr True ‹r' = ?r› clc cl'[OF arr] L'0 l01(1) l1 by simp
        then have "∃Kw∈set ?L. Kw ∈ set (trail cs) ∧ lv cs (lit_var Kw) ≤ lv cs (lit_var (?L ! 0))"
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
  moreover have "fst (?W ! ?x) = Kw @ P" using nthW yx by simp
  moreover have "∀z<2 * nv cs. ¬ snd (cst.wl ?c ! z)" using C3 by simp
  ultimately show "PIv (move_eff cs p Kw P ?r k) p Kw P" using pi mc ce by (simp add: PIv_def)
qed

subsection ‹The abstraction during propagation›


section ‹The relation kept by propagation, without W5›

text ‹Copy of ‹perm_alpha› (BCP_Steps.thy:2422): ‹arena_wf'› and every
  database reference in the arena instead of W5.›
theorem perm_alpha_g:
  assumes aw: "arena_wf' (ar cs)" and dba: "∀r'∈db_refs cs. r' ∈ arefs (ar cs)"
    and "r ∈ db_refs cs" "mset L' = mset (clits cs r)" "solver_inv F0 (α cs)"
  shows "solver_inv F0 (α (set_lits cs r L'))"
proof -
  have arr: "r ∈ arefs (ar cs)" using dba assms(3) by blast
  note SP = set_lits_props_w2[OF aw arr, where L'=L']
  have st: "set (clits (set_lits cs r L') r') = set (clits cs r')" if "r' ∈ db_refs cs" for r'
  proof -
    have "r' ∈ arefs (ar cs)" using dba that by blast
    then show ?thesis using SP(3) mset_lits(2)[OF assms(4)] by simp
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
  then show ?thesis using solver_inv_cong[OF assms(5) o l] by simp
qed

text ‹Copy of ‹bcp_enq_alpha› (BCP_Steps.thy:2482): the length of the reason
  instead of W5.›
theorem bcp_enq_alpha_g:
  assumes inv: "solver_inv F0 (α cs)" and wf: "W1 cs" "W2 cs" "2 ≤ length (clits cs r)"
    and vl: "valid_lit (nv cs) l" and un: "l ∉ set (trail cs)" "lit_neg l ∉ set (trail cs)"
    and rdb: "r ∈ db_refs cs" and r0: "clits cs r ! 0 = l"
    and rf: "∀l'∈set (tl (clits cs r)). lit_neg l' ∈ set (trail cs)"
  shows "solver_inv F0 (α (enq cs l r))"
proof (cases "tlim cs = []")
  case True
  have e: "α (enq cs l r) = (α cs)⦇root := root (α cs) @ [l], trl := trl (α cs) @ [l]⦈"
    using True by (simp add: α_def rootlen_def)
  have "F0 ⊨c [l]" using root_unit_entailed[OF inv True rdb wf(3) r0 rf] .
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

text ‹Copies of ‹prel_perm›/‹prel_enq› (Propagate.thy:363, 387).›
lemma prel_perm_g:
  assumes aw: "arena_wf' (ar c)" and dba: "∀r'∈db_refs c. r' ∈ arefs (ar c)"
    and ok: "ok c" and r: "r ∈ db_refs c" and pm: "mset L' = mset (clits c r)"
  shows "prel c (set_lits c r L')"
proof -
  have arr: "r ∈ arefs (ar c)" using dba r by blast
  have A: "AINV F0 c ⟹ AINV F0 (set_lits c r L')" for F0
    using perm_alpha_g[OF aw dba r pm] ok by (simp add: AINV_def ainv_def)
  have S: "ASM (set_lits c r L') = ASM c" by (simp add: ASM_def lv_def dl_def)
  have D: "DC (set_lits c r L')" if dc: "DC c"
    unfolding DC_def
  proof (intro ballI)
    fix r' l assume r': "r' ∈ set (cls (set_lits c r L'))" and l: "l ∈ set (clits (set_lits c r L') r')"
    have r'db: "r' ∈ db_refs c" using r' by (simp add: db_refs_def)
    have r'a: "r' ∈ arefs (ar c)" using dba r'db by blast
    have "set (clits (set_lits c r L') r') = set (clits c r')"
      using set_lits_props_w2(3)[OF aw arr r'a] mset_lits(2)[OF pm] by simp
    then show "dec (set_lits c r L') ! lit_var l = 1" using dc r' l by (simp add: DC_def)
  qed
  have K: "hooks (set_lits c r L') = hooks c" "cfg (set_lits c r L') = cfg c" "trail (set_lits c r L') = trail c"
    by (simp_all add: set_lits_def)
  show ?thesis using A S D K by (simp add: prel_def)
qed

lemma prel_enq_g:
  assumes w: "W0 c" "W1 c" "W2 c" and ok: "ok c" and len: "2 ≤ length (clits c r)" and nu: "r ≠ cref_undef"
    and vl: "valid_lit (nv c) l" and un: "l ∉ set (trail c)" "lit_neg l ∉ set (trail c)"
    and rdb: "r ∈ db_refs c" and r0: "clits c r ! 0 = l"
    and rf: "∀l'∈set (tl (clits c r)). lit_neg l' ∈ set (trail c)"
  shows "prel c (enq c l r)"
proof -
  have A: "AINV F0 c ⟹ AINV F0 (enq c l r)" for F0
    using bcp_enq_alpha_g[OF _ w(2,3) len vl un rdb r0 rf] ok by (simp add: AINV_def ainv_def)
  have pre: "enq_pre c l"
    using unassigned_var[OF w(2) valid_lit_ok[OF vl] un] W1_assigned_iff[OF w(1,2), of l] vl
    by (auto simp: enq_pre_def valid_lit_def)
  have ao: "asm_ok c l r" using nu by (simp add: asm_ok_def)
  have S: "ASM c ⟹ ASM (enq c l r)" by (rule srch_enq_ASM[OF w(1,2) pre _ ao])
  have K: "hooks (enq c l r) = hooks c" "cfg (enq c l r) = cfg c" "length (trail c) ≤ length (trail (enq c l r))"
    by (simp_all add: enq_def)
  show ?thesis using A S enq_DC[of c l r] K by (simp add: prel_def)
qed

lemma prel2_perm_g:
  assumes "arena_wf' (ar c)" "∀r'∈db_refs c. r' ∈ arefs (ar c)" "ok c" "r ∈ db_refs c" "mset L' = mset (clits c r)"
  shows "prel2 c (set_lits c r L')"
  using prel_perm_g[OF assms] by (simp add: prel2_def set_lits_def)

lemma prel2_enq_g:
  assumes "W0 c" "W1 c" "W2 c" "ok c" "2 ≤ length (clits c r)" "r ≠ cref_undef"
    "valid_lit (nv c) l" "l ∉ set (trail c)" "lit_neg l ∉ set (trail c)"
    "r ∈ db_refs c" "clits c r ! 0 = l" "∀l'∈set (tl (clits c r)). lit_neg l' ∈ set (trail c)"
  shows "prel2 c (enq c l r)"
  using prel_enq_g[OF assms] by (simp add: prel2_def enq_def)

section ‹The view commutes with the propagation effects›

lemma SD_set_lits: "SD R (set_lits c r L) = set_lits (SD R c) r L"
  by (simp add: Simp_State.drop_refs_def set_lits_def)

lemma SD_wl_upd: "SD R (c⦇cst.wl := W⦈) = (SD R c)⦇cst.wl := W⦈"
  by (simp add: Simp_State.drop_refs_def)

lemma SD_qh_upd: "SD R (c⦇qh := n⦈) = (SD R c)⦇qh := n⦈"
  by (simp add: Simp_State.drop_refs_def)

lemma SD_keep: "SD R (keep_eff c p Kw w P) = keep_eff (SD R c) p Kw w P"
  by (simp add: Simp_State.drop_refs_def keep_eff_def)

lemma SD_move: "SD R (move_eff c p Kw P r k) = move_eff (SD R c) p Kw P r k"
  by (simp add: Simp_State.drop_refs_def move_eff_def Let_def set_lits_def clits_def cl_def)

lemma SD_enq: "SD R (enq c l r) = enq (SD R c) l r"
  by (rule SD_comm(1))

lemma SD_pctr: "SD R (pctr n c) = pctr n (SD R c)"
  by (simp add: Simp_State.drop_refs_def pctr_def)

lemma SD_clean_watch: "SD R (clean_watch_eff c x) = clean_watch_eff (SD R c) x"
  by (simp add: Simp_State.drop_refs_def clean_watch_eff_def)

section ‹‹SW5› along the propagation effects›

lemma SW5_cong:
  "ar c' = ar c ⟹ cls c' = cls c ⟹ lrn c' = lrn c ⟹ nv c' = nv c ⟹ SW5 R X Z c' = SW5 R X Z c"
proof -
  assume e: "ar c' = ar c" "cls c' = cls c" "lrn c' = lrn c" "nv c' = nv c"
  have a: "clits c' = clits c" "cl c' = cl c" "db_refs c' = db_refs c" "db_refs (SD R c') = db_refs (SD R c)"
    using e by (simp_all add: clits_def cl_def db_refs_def db_refs_drop fun_eq_iff)
  show ?thesis by (simp only: SW5_def e a)
qed

lemma SW5_db_arefs:
  assumes w: "SW5 R X Z c" and r: "r ∈ db_refs c"
  shows "r ∈ arefs (ar c)"
proof (cases "r ∈ R")
  case True
  have "∀r∈R. r ∈ arefs (ar c) ∧ ¬ alive (ar c) r" using w unfolding SW5_def by (elim conjE)
  then show ?thesis using True by blast
next
  case False
  then show ?thesis using SW5_clause(2)[OF w r] by simp
qed

lemma SW5_set_lits:
  assumes w: "SW5 R X Z c" and r: "r ∈ db_refs (SD R c)" and pm: "mset L' = mset (clits c r)"
  shows "SW5 R X Z (set_lits c r L')"
proof -
  let ?c = "set_lits c r L'"
  let ?f = "λs. s⦇s_cl := (s_cl s)⦇c_lits := L'⦈⦈"
  have aw: "arena_wf' (ar c)" using w by (simp add: SW5_def)
  have rdb: "r ∈ db_refs c" using r by (auto simp: db_refs_drop db_refs_def)
  have arr: "r ∈ arefs (ar c)" by (rule SW5_db_arefs[OF w rdb])
  note SP = set_lits_props_w2[OF aw arr, where L'=L']
  note MLs = mset_lits[OF pm]
  have dba: "r' ∈ arefs (ar c)" if "r' ∈ db_refs c" for r' by (rule SW5_db_arefs[OF w that])
  have st: "set (a_slots (ar ?c)) ⊆ insert (?f (a_slots (ar c) ! aidx (ar c) r)) (set (a_slots (ar c)))"
    unfolding set_lits_def by simp (rule aupd_set)
  have s0: "a_slots (ar c) ! aidx (ar c) r ∈ set (a_slots (ar c))" by (rule aupd_slot_mem_w2[OF aw arr])
  have slots: "∀s∈set (a_slots (ar ?c)). Q s" if "∀s∈set (a_slots (ar c)). Q s" "⋀s. Q s ⟹ Q (?f s)" for Q
    using st s0 that by blast
  have W: "arena_wf' (ar c) ∧ (∀s∈set (a_slots (ar c)). ¬ s_reloced s) ∧
     distinct (cls c @ lrn c) ∧
     R ⊆ set (cls c) ∧ (∀r∈R. r ∈ arefs (ar c) ∧ ¬ alive (ar c) r) ∧
     {r. alive (ar c) r} = db_refs (SD R c) ∪ X ∪ Z ∧
     X ∩ Z = {} ∧ X ∩ db_refs c = {} ∧ Z ∩ db_refs c = {} ∧
     (∀r∈set (cls c). ¬ c_learnt (cl c r)) ∧ (∀r∈set (lrn c). c_learnt (cl c r)) ∧
     (∀r∈db_refs (SD R c). 2 ≤ length (clits c r) ∧ distinct (map lit_var (clits c r)) ∧
                     (∀l∈set (clits c r). valid_lit (nv c) l) ∧ c_mark (cl c r) = 0) ∧
     (∀r∈X. length (clits c r) = 1 ∧ ¬ c_learnt (cl c r) ∧ c_mark (cl c r) = 0) ∧
     (∀s∈set (a_slots (ar c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1)"
    using w by (simp add: SW5_def)
  have dbSD: "db_refs (SD R ?c) = db_refs (SD R c)" by (simp add: db_refs_drop)
  have Xa: "x ∈ arefs (ar c)" "x ≠ r" if "x ∈ X" for x
    using W that rdb by (auto simp: alive_def)
  have dsub: "r' ∈ db_refs c" if "r' ∈ db_refs (SD R c)" for r' using that by (auto simp: db_refs_drop db_refs_def)
  have C1: "arena_wf' (ar ?c)" by (rule arena_wf'_set_lits[OF aw arr pm])
  have C2: "∀s∈set (a_slots (ar ?c)). ¬ s_reloced s" by (rule slots) (use W in simp_all)
  have C3: "∀s∈set (a_slots (ar ?c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    by (rule slots) (use W in simp_all)
  have C4: "∀r∈set (cls c). ¬ c_learnt (cl ?c r)" "∀r∈set (lrn c). c_learnt (cl ?c r)"
    using W SP(4) dba by (auto simp: db_refs_def)
  have C5: "∀r'∈db_refs (SD R c). 2 ≤ length (clits ?c r') ∧ distinct (map lit_var (clits ?c r')) ∧
                     (∀l∈set (clits ?c r'). valid_lit (nv c) l) ∧ c_mark (cl ?c r') = 0"
    using W SP(3,5) dba dsub MLs by auto
  have C6: "∀x∈X. length (clits ?c x) = 1 ∧ ¬ c_learnt (cl ?c x) ∧ c_mark (cl ?c x) = 0"
    using W SP(3,4,5) Xa by auto
  show ?thesis
    unfolding SW5_def using C1 C2 C3 C4 C5 C6 W SP(1,2) dbSD by simp
qed



section ‹Heap lemmas under ‹arena_wf'››

text ‹Copies of ‹solver_cpt_nn›, ‹ms_solver_unchecked_enqueue'_spec›
  (Assign2.thy:246, 251), ‹solver_rep_lit_write› and ‹pg_lits_read›
  (Propagate.thy:291, 748) with ‹arena_wf'› and the ‹_w2› arena lemmas.›
lemma solver_cpt_nn_w2:
  "solver_rep s p cs ⟹ arena_wf' (ar cs) ⟹ r ∈ arefs (ar cs) ⟹ cpt s (sar p) (ar cs) r ≠ NULL"
  using arena_rep_cpt_w2(1)[OF solver_rep_arena] clause_rep_valid core.ptr_valid.ptr_valid_c_guard c_guard_NULL
  by blast

lemma ms_solver_unchecked_enqueue'_spec_w2:
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and aw: "arena_wf' (ar cs)" and d: "dl cs < 2^31"
  shows "ms_solver_unchecked_enqueue' p l r ∙ s ⦃λres t. sstep s p {} t ∧
     (if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r)
      else res = Result 0 ∧ Dead t p)⦄"
proof -
  let ?R = "λres t. if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r)
                     else res = Result 0 ∧ Dead t p"
  have Rst: "?R res t'" if "?R res t" "lframe (ptr_span ptr) t t'" "ptr_span ptr ∩ sfp t p = {}"
    for res :: "(unit, 8 word) exception_or_result" and t t' and ptr :: "MsLbool_C ptr"
    using that solver_rep_frame[of t p _ "ptr_span ptr" t'] Dead_frame[of t p "ptr_span ptr" t']
    by (auto split: if_splits)
  show ?thesis
    unfolding uenq_fold
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal for d ptr vs
      apply (rule runs_to_weaken[OF lbool_stack_wrap[OF rep, where R="?R"]])
         apply assumption
        defer
        apply (erule (2) Rst)
       apply blast
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p cs" by (rule P)
        have v1: "IS_VALID(MsLbool_C) s1 ptr" by (rule P)
        have dj1: "ptr_span ptr ∩ sfp s1 p = {}" by (rule P)
        have lc1: "∀x∈ptr_span ptr. fst (heap_typing s1 x) ∧ x ∉ stack_free (heap_typing s1)" by (rule P)
        have loc: "sloc s1 p (ptr_span ptr)" using dj1 lc1 by (auto simp: sloc_def)
        have out: "¬ failed cs ⟹ 0 ≤ lit_of l ⟹ lit_var (lit_of l) < nv cs ⟹ IS_VALID(MsLbool_C) s1 ptr"
          using v1 by simp
        note val = ms_solver_value'_spec[OF r1 out]
        show ?thesis
        proof (cases "failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l)")
          case True
          have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
            by (rule runs_to_weaken[OF val]) (use True in ‹auto split: if_splits›)
          have nok: "¬ uenq_ok cs l r" using True by (auto simp: uenq_ok_def)
          show ?thesis
            supply runs_to_weaken[OF vs, runs_to_vcg]
            apply runs_to_vcg
            apply simp_all
            apply (rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])
            using nok by simp_all
        next
          case False
          let ?v0 = "lit_value (ass cs) (lit_of l)"
          let ?s2 = "heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) s1"
          have nn: "0 ≤ lit_of l" "¬ failed cs" "lit_var (lit_of l) < nv cs" using False by auto
          have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 1 ∧ t = ?s2⦄"
            by (rule runs_to_weaken[OF val]) (use nn in ‹auto split: if_splits›)
          note w = lbool_cell_write[OF r1 dj1, of "MsLbool_C ?v0"]
          have r2: "solver_rep ?s2 p cs" and st2: "sstep s1 p (ptr_span ptr) ?s2"
            and ty2: "∀x∈ptr_span ptr. heap_typing ?s2 x = heap_typing s1 x" using w by simp_all
          have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s1 (ivp p ITrail))) = length (trail cs)"
            using int.rep_len[OF solver_rep_ivec_rep[OF r1, of ITrail, THEN conjunct1]] by simp
          have tcp: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s1 (ivp p ITrail))) = tcap cs"
            by (rule solver_rep_tcap[OF r1])
          have cap: "(MsIntVec_C.capacity_C (heap_MsIntVec_C s1 (ivp p ITrail)) ≤
                      MsIntVec_C.size_C (heap_MsIntVec_C s1 (ivp p ITrail))) ⟷ tcap cs ≤ length (trail cs)"
            using tl tcp by (simp add: word_le_nat_alt)
          note cap' = cap[unfolded ivname.simps]
          have ag: "ms_arena_get_const' (sar p) r ?s2 =
                      Some (if r ∈ arefs (ar cs) then cpt ?s2 (sar p) (ar cs) r else NULL)"
            by (rule ms_arena_get_const'_spec_w2[OF solver_rep_arena[OF r2] aw])
          have cn: "r ∈ arefs (ar cs) ⟹ cpt ?s2 (sar p) (ar cs) r ≠ NULL" by (rule solver_cpt_nn_w2[OF r2 aw])
          obtain c where ag': "ms_arena_get_const' (sar p) r ?s2 = Some c" and cnl: "(c = NULL) = (r ∉ arefs (ar cs))"
            using ag cn by (cases "r ∈ arefs (ar cs)") auto
          have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 2) = (if lbool_eq ?v0 2 then 1 else 0)"
            by (simp add: ms_lbool_equal'_spec)
          show ?thesis
            supply runs_to_weaken[OF vs, runs_to_vcg]
            apply runs_to_vcg
            using solver_rep_valid[OF r1] apply (simp_all add: cap' ag' cnl eqv)
            apply (all ‹(rule exI[of _ c], simp add: cnl, (intro conjI impI)?)?›)
            apply (all ‹(rule runs_to_weaken[OF fail_local[OF r2 st2 ty2 loc, where R="λr u. r = Result 0 ∧ Dead u p"]])?›)
            apply (all ‹(rule runs_to_weaken[OF uenq_wr_spec[OF r2 nn(1) nn(3) lr ll _ d]])?›)
            using lstep_trans[OF st2 ty2 _ loc] nn by (auto simp: uenq_ok_def cref_undef_def cap')
        qed
      qed
      done
    done
qed



text ‹The write needs only the slot index of ‹r› (so it also applies to the
  intermediate state of lines 197-198, whose abstraction is not yet
  restored).›
lemma solver_rep_lit_write_g:
  assumes rep: "solver_rep s p cs" and aw: "aidx (ar cs) r < length (a_slots (ar cs))" and r: "r ∈ arefs (ar cs)"
    and k: "k < length (clits cs r)" and v: "- 2147483648 ≤ v" "v ≤ 2147483647"
  defines "q ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (cpt s (sar p) (ar cs) r))) +⇩p int k)"
  defines "t ≡ heap_w32_update (λh. h(q := word_of_int v)) s"
  shows "IS_VALID(32 word) s q ∧ solver_rep t p (set_lits cs r ((clits cs r)[k := v])) ∧ sstep s p {} t ∧
         heap_MsWatcherVec_C t = heap_MsWatcherVec_C s ∧ wdata t (swl p) = wdata s (swl p) ∧
         heap_MsIntVec_C t = heap_MsIntVec_C s ∧ heap_MsAllocation_C'ptr t = heap_MsAllocation_C'ptr s ∧
         heap_typing t = heap_typing s ∧ ptr_span q ⊆ sfp s p"
proof -
  let ?j = "aidx (ar cs) r"
  have j: "?j < length (a_slots (ar cs))" by (rule aw)
  have kk: "k < length (c_lits (s_cl (a_slots (ar cs) ! ?j)))" using k by (simp add: clits_def cl_def aclause_def)
  note AR = arena_rep_lit_write[OF solver_rep_arena[OF rep] j kk v]
  have qe: "q = PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (clause_of (acell s (sar p) ?j)))) +⇩p int k)"
    by (simp add: q_def cpt_def)
  let ?S' = "(a_slots (ar cs) ! ?j)⦇s_cl := (s_cl (a_slots (ar cs) ! ?j))⦇c_lits := (c_lits (s_cl (a_slots (ar cs) ! ?j)))[k := v]⦈⦈"
  have cv: "IS_VALID(32 word) s q" and qf: "ptr_span q ⊆ arena_fp s (sar p)" and fr: "lframe (ptr_span q) s t"
    and na: "arena_rep t (sar p) ((ar cs)⦇a_slots := (a_slots (ar cs))[?j := ?S']⦈)"
    and nf: "arena_fp t (sar p) = arena_fp s (sar p)"
    using AR unfolding qe[symmetric] t_def by simp_all
  have ae: "(ar cs)⦇a_slots := (a_slots (ar cs))[?j := ?S']⦈ =
            aupd (ar cs) r (λs. s⦇s_cl := (s_cl s)⦇c_lits := (clits cs r)[k := v]⦈⦈)"
    by (simp add: aupd_def clits_def cl_def aclause_def)
  have ded: "sded p s t" by (rule sdedI) (simp add: t_def)
  have R: "solver_rep t p (cs⦇ar := aupd (ar cs) r (λs. s⦇s_cl := (s_cl s)⦇c_lits := (clits cs r)[k := v]⦈⦈)⦈) ∧
           sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena'[OF rep fr _ _ _ na[unfolded ae] _ ded, where B="{}" and X="{}"])
       (use qf nf in auto)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ _ , where B="{}"]) (use qf solver_arena_fp_sfp[of s p] R in ‹auto simp: sfresh_def›)
  show ?thesis using cv R st qf solver_arena_fp_sfp[of s p] by (auto simp: set_lits_def t_def)
qed


lemma solver_rep_lit_write_w2:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
    and k: "k < length (clits cs r)" and v: "- 2147483648 ≤ v" "v ≤ 2147483647"
  defines "q ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (cpt s (sar p) (ar cs) r))) +⇩p int k)"
  defines "t ≡ heap_w32_update (λh. h(q := word_of_int v)) s"
  shows "IS_VALID(32 word) s q ∧ solver_rep t p (set_lits cs r ((clits cs r)[k := v])) ∧ sstep s p {} t ∧
         heap_MsWatcherVec_C t = heap_MsWatcherVec_C s ∧ wdata t (swl p) = wdata s (swl p) ∧
         heap_MsIntVec_C t = heap_MsIntVec_C s ∧ heap_MsAllocation_C'ptr t = heap_MsAllocation_C'ptr s ∧
         heap_typing t = heap_typing s ∧ ptr_span q ⊆ sfp s p"
  unfolding q_def t_def by (rule solver_rep_lit_write_g[OF rep aidx_props_w2(1)[OF aw r] r k v])


lemma pg_lits_read_w2:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
  defines "cp ≡ cpt s (sar p) (ar cs) r"
  shows "IS_VALID(MsClause_C) s cp" "cp ≠ NULL"
    "literals_C (heap_MsClause_C s cp) = heap_MsIntVec_C s (lits_of cp)"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (lits_of cp))) = length (clits cs r)"
    "⋀k. k < length (clits cs r) ⟹
       IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) ∧
       sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k))) =
         clits cs r ! k"
    "⋀k. k < length (clits cs r) ⟹
       heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) =
         word_of_int (clits cs r ! k)"
    "⋀j k. j < length (clits cs r) ⟹ k < length (clits cs r) ⟹ j ≠ k ⟹
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int j) ≠
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)"
proof -
  note C = clause_ptr_w2[OF rep aw r, folded cp_def]
  show "IS_VALID(MsClause_C) s cp" "cp ≠ NULL" using C by simp_all
  show "literals_C (heap_MsClause_C s cp) = heap_MsIntVec_C s (lits_of cp)" by (rule lits_heap)
  have cr: "clause_rep s cp (cl cs r)" by (rule C(1))
  note ir = clause_rep_lits[OF cr]
  have lo: "lits_ok (clits cs r)" using cr by (simp add: clause_rep_def clits_def)
  show "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (lits_of cp))) = length (clits cs r)"
    using int.rep_len[OF ir] by (simp add: clits_def)
  show "⋀j k. j < length (clits cs r) ⟹ k < length (clits cs r) ⟹ j ≠ k ⟹
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int j) ≠
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)"
    using int.cell_cc_neq[OF ir] int.rep_cap[OF ir] by (fastforce simp: clits_def)
  show "⋀k. k < length (clits cs r) ⟹
       heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) =
         word_of_int (clits cs r ! k)"
    using int.rep_cell_val[OF ir] by (simp add: clits_def)
  fix k assume k: "k < length (clits cs r)"
  have kc: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (lits_of cp)))"
    using int.rep_cap[OF ir] k by (simp add: clits_def)
  have rg: "- 2147483648 ≤ clits cs r ! k" "clits cs r ! k ≤ 2147483647"
    using lo k by (auto simp: lits_ok_def)
  show "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) ∧
       sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k))) =
         clits cs r ! k"
    using int.rep_cell_valid[OF ir kc] int.rep_cell_val[OF ir, of k] k rg
    by (simp add: clits_def sint_word_of_int_32u)
qed


section ‹The search for a new watch (lines 193-210)›

section ‹Cleaning the watch lists under ‹arena_wf'››

text ‹Copies of ‹ms_solver_clean_watch'_spec›, ‹ms_solver_clean_watch'_vcg›
  (BCP.thy:355, 478) and ‹ms_solver_clean_all_watches'_spec› (BCP.thy:570)
  with ‹arena_wf› replaced by ‹arena_wf'› and the clause-access lemmas by
  their ‹_w2› copies (Arena_Wf2).›
lemma ms_solver_clean_watch'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and xb: "x < 2^31"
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
      have wf': "arena_wf' (ar ?cs)" using wf by simp
      note G = clause_get_w2(1)[OF r wf', of "wref ?w", unfolded arc]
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
        note C = clause_ptr_w2[OF r wf', of "wref ?w", unfolded arc, OF True]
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

lemma ms_solver_clean_watch'_vcg_w2:
  assumes "solver_rep s p cs" "arena_wf' (ar cs)" "x < 2^31"
    and "⋀t. cw_ok cs x ⟹ solver_rep t p (clean_watch_eff cs (nat x)) ⟹ sstep s p {} t ⟹
             wdata t (swl p) = wdata s (swl p) ⟹ Q (Result 1) t"
    and "⋀t. ¬ cw_ok cs x ⟹ Dead t p ⟹ sstep s p {} t ⟹ Q (Result 0) t"
  shows "ms_solver_clean_watch' p x ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_solver_clean_watch'_spec_w2[OF assms(1-3)]]) (auto split: if_splits intro: assms(4,5))

lemma ms_solver_clean_all_watches'_spec_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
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
      have wfi: "arena_wf' (ar ?ci)" using wf sel by simp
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
          note CW = ms_solver_clean_watch'_vcg_w2[OF ri wfi mb]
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


section ‹Cleaning on the view (BCP_Steps.thy 3.3.9, 3.3.10, pure)›

text ‹What cleaning needs of W5: a watcher whose clause has mark ≠ 1 is
  alive (under ‹SW5›: mark 1 ⟷ freed or zombie), and database clauses are
  alive with mark 0.›
definition CH :: "cst ⇒ bool" where
  "CH cs ⟷ (∀r∈arefs (ar cs). c_mark (aclause (ar cs) r) ≠ 1 ⟶ alive (ar cs) r) ∧
     (∀r∈db_refs cs. alive (ar cs) r ∧ c_mark (cl cs r) = 0)"

definition CInv :: "cst ⇒ bool" where
  "CInv cs ⟷ wfc cs ∧ WD cs ∧ CH cs"

text ‹Copy of ‹upd_wl_frame› (BCP_Steps.thy:1006) for ‹wfc›.›
lemma upd_wl_frame_c:
  assumes "length W = length (cst.wl cs)" "wfc cs"
  shows "W0 (cs⦇cst.wl := W⦈)" "W1 (cs⦇cst.wl := W⦈)" "W2 (cs⦇cst.wl := W⦈)" "W3 (cs⦇cst.wl := W⦈)" "W4 (cs⦇cst.wl := W⦈)"
    "W7 (cs⦇cst.wl := W⦈)" "W8 (cs⦇cst.wl := W⦈)" "W9 (cs⦇cst.wl := W⦈)" "W10 (cs⦇cst.wl := W⦈)"
  using wfcD[OF assms(2)] assms(1)
    W0_cong[of "cs⦇cst.wl := W⦈" cs] W1_cong[of "cs⦇cst.wl := W⦈" cs] W2_cong[of "cs⦇cst.wl := W⦈" cs]
    W3_cong[of "cs⦇cst.wl := W⦈" cs] W4_cong[of "cs⦇cst.wl := W⦈" cs]
    W7_cong[of "cs⦇cst.wl := W⦈" cs] W8_cong[of "cs⦇cst.wl := W⦈" cs] bcp_W9_cong[of "cs⦇cst.wl := W⦈" cs]
    bcp_W10_cong[of "cs⦇cst.wl := W⦈" cs]
  by simp_all

text ‹Copy of ‹clean_watch_wf› (BCP_Steps.thy:1018).›
theorem clean_watch_v:
  assumes wf: "CInv cs" and x: "x < 2 * nv cs"
  shows "CInv (clean_watch_eff cs x)"
    "¬ snd (cst.wl (clean_watch_eff cs x) ! x)"
    "y ≠ x ⟹ cst.wl (clean_watch_eff cs x) ! y = cst.wl cs ! y"
proof -
  have wfc: "wfc cs" and wd: "WD cs" and ch: "CH cs" using wf by (simp_all add: CInv_def)
  note w = wfcD[OF wfc]
  let ?P = "λw. c_mark (aclause (ar cs) (wref w)) ≠ 1"
  let ?W = "(cst.wl cs)[x := (filter ?P (fst (cst.wl cs ! x)), False)]"
  have ce: "clean_watch_eff cs x = cs⦇cst.wl := ?W⦈" by (simp add: clean_watch_eff_def)
  have lw: "length (cst.wl cs) = 2 * nv cs" using w(1) by (simp add: W0_def)
  have lW: "length ?W = length (cst.wl cs)" by simp
  have nth: "?W ! y = (if y = x then (filter ?P (fst (cst.wl cs ! x)), False) else cst.wl cs ! y)" for y
    using x lw by simp
  show "¬ snd (cst.wl (clean_watch_eff cs x) ! x)" "y ≠ x ⟹ cst.wl (clean_watch_eff cs x) ! y = cst.wl cs ! y"
    using nth ce by simp_all
  note F = upd_wl_frame_c[OF lW wfc]
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (cst.wl cs ! x) ⟶ int x ∈ set (dirties cs)"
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
      then have w0: "w ∈ set (fst (cst.wl cs ! x))" "?P w" using wy nth by auto
      note ww = W6c(1)[rule_format, OF x w0(1)]
      have "alive (ar cs) (wref w)" using ch ww w0(2) by (simp add: CH_def)
      then show ?thesis using ww True by simp
    next
      case False
      then show ?thesis using W6c(1) y wy nth by simp
    qed
  qed
  have C2: "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (?W ! nat (lit_neg (clits cs r ! k))))) r = 1"
  proof (intro allI impI ballI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
    have "∀w∈set (fst (cst.wl cs ! x)). wref w = r ⟶ ?P w"
      using ch r by (auto simp: CH_def cl_def)
    then show "count_list (map wref (fst (?W ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W6c(2) r k nth count_list_filter_wref by (cases "nat (lit_neg (clits cs r ! k)) = x") auto
  qed
  have C3: "∀y<2 * nv cs. snd (?W ! y) ⟶ int y ∈ set (dirties cs)"
    using W6c(3) nth by simp
  have "W6 (cs⦇cst.wl := ?W⦈)" unfolding W6_def using C1 C2 C3 by (simp add: clits_def cl_def db_refs_def)
  then have "wfc (clean_watch_eff cs x)" using F ce by (simp add: wfc_def)
  moreover have "WD (clean_watch_eff cs x)" unfolding WD_def
  proof (intro allI impI ballI)
    fix y v assume y: "y < 2 * nv (clean_watch_eff cs x)" and v: "v ∈ set (fst (cst.wl (clean_watch_eff cs x) ! y))"
      and a: "alive (ar (clean_watch_eff cs x)) (wref v)"
    have "v ∈ set (fst (cst.wl cs ! y))" using v nth ce by (auto split: if_splits)
    then show "wref v ∈ db_refs (clean_watch_eff cs x)" using wd y a ce by (auto simp: WD_def db_refs_def)
  qed
  moreover have "CH (clean_watch_eff cs x)" using ch by (simp add: CH_def clean_watch_eff_def db_refs_def cl_def)
  ultimately show "CInv (clean_watch_eff cs x)" by (simp add: CInv_def)
qed

text ‹Copy of ‹clean_fold› (BCP_Steps.thy:1090).›
lemma clean_fold_v:
  assumes "CInv cs" "∀x∈set ds. 0 ≤ x ∧ x < 2 * int (nv cs)"
  shows "CInv (foldl clean_step cs ds) ∧ (∃W. foldl clean_step cs ds = cs⦇cst.wl := W⦈) ∧
         (∀y. snd (cst.wl (foldl clean_step cs ds) ! y) ⟶ snd (cst.wl cs ! y) ∧ int y ∉ set ds)"
  using assms
proof (induction ds arbitrary: cs)
  case Nil
  show ?case
  proof (intro conjI)
    show "CInv (foldl clean_step cs [])" using Nil by simp
    show "∃W. foldl clean_step cs [] = cs⦇cst.wl := W⦈" by (rule exI[of _ "cst.wl cs"]) simp
  qed simp
next
  case (Cons d ds)
  let ?c = "clean_step cs d"
  have d: "nat d < 2 * nv cs" "int (nat d) = d" using Cons.prems(2) by auto
  have c: "CInv ?c ∧ (∃W. ?c = cs⦇cst.wl := W⦈) ∧ (∀y. snd (cst.wl ?c ! y) ⟶ snd (cst.wl cs ! y) ∧ y ≠ nat d)"
  proof (cases "snd (cst.wl cs ! nat d)")
    case True
    note CW = clean_watch_v[OF Cons.prems(1) d(1)]
    have e: "?c = clean_watch_eff cs (nat d)" using True by (simp add: clean_step_def)
    have A: "∀y. snd (cst.wl ?c ! y) ⟶ snd (cst.wl cs ! y) ∧ y ≠ nat d"
    proof (intro allI impI)
      fix y assume "snd (cst.wl ?c ! y)"
      then show "snd (cst.wl cs ! y) ∧ y ≠ nat d" using e CW(2) CW(3)[of y] by (cases "y = nat d") auto
    qed
    have B: "∃W. ?c = cs⦇cst.wl := W⦈" using e clean_watch_eq by metis
    have C: "CInv ?c" using e CW(1) by simp
    show ?thesis by (rule conjI[OF C conjI[OF B A]])
  next
    case False
    then have e: "?c = cs" by (simp add: clean_step_def)
    have A: "∀y. snd (cst.wl ?c ! y) ⟶ snd (cst.wl cs ! y) ∧ y ≠ nat d" using e False by auto
    have B: "∃W. ?c = cs⦇cst.wl := W⦈" using e by (intro exI[of _ "cst.wl cs"]) simp
    have C: "CInv ?c" using e Cons.prems(1) by simp
    show ?thesis by (rule conjI[OF C conjI[OF B A]])
  qed
  then obtain W where W: "?c = cs⦇cst.wl := W⦈" by blast
  have nvc: "nv ?c = nv cs" using W by simp
  have IH: "CInv (foldl clean_step ?c ds) ∧ (∃W. foldl clean_step ?c ds = ?c⦇cst.wl := W⦈) ∧
         (∀y. snd (cst.wl (foldl clean_step ?c ds) ! y) ⟶ snd (cst.wl ?c ! y) ∧ int y ∉ set ds)"
    using Cons.IH[of ?c] c Cons.prems(2) nvc by simp
  show ?case
  proof (intro conjI)
    show "CInv (foldl clean_step cs (d # ds))" using IH by simp
    show "∃W. foldl clean_step cs (d # ds) = cs⦇cst.wl := W⦈" using IH W by auto
    show "∀y. snd (cst.wl (foldl clean_step cs (d # ds)) ! y) ⟶ snd (cst.wl cs ! y) ∧ int y ∉ set (d # ds)"
      using IH c d(2) by auto
  qed
qed

text ‹Copy of ‹clean_all_wf› (BCP_Steps.thy:1141).›
theorem clean_all_v:
  assumes wf: "CInv cs"
  shows "wfc (clean_all_eff cs)" "WD (clean_all_eff cs)" "∀x. ¬ snd (cst.wl (clean_all_eff cs) ! x) ∨ 2 * nv cs ≤ x"
    "dirties (clean_all_eff cs) = []"
    "∃W. clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈"
proof -
  note w = wfcD[OF conjunct1[OF wf[unfolded CInv_def]]]
  have rng: "∀x∈set (dirties cs). 0 ≤ x ∧ x < 2 * int (nv cs)" using w(1) by (simp add: W0_def)
  note CF = clean_fold_v[OF wf rng]
  obtain W where W: "foldl clean_step cs (dirties cs) = cs⦇cst.wl := W⦈" using CF by blast
  have ca: "clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈" by (simp add: clean_all_eff_def W)
  then show "∃W. clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈" by blast
  show "dirties (clean_all_eff cs) = []" using ca by simp
  have nd: "¬ snd (W ! y)" if "y < 2 * nv cs" for y
  proof
    assume "snd (W ! y)"
    then have "snd (cst.wl cs ! y)" "int y ∉ set (dirties cs)" using CF W by auto
    with w(7) that show False by (auto simp: W6_def)
  qed
  show "∀x. ¬ snd (cst.wl (clean_all_eff cs) ! x) ∨ 2 * nv cs ≤ x"
  proof
    fix x show "¬ snd (cst.wl (clean_all_eff cs) ! x) ∨ 2 * nv cs ≤ x"
      using nd[of x] ca by (cases "x < 2 * nv cs") auto
  qed
  have wfW: "CInv (cs⦇cst.wl := W⦈)" using CF W by simp
  have ww: "W0 (cs⦇cst.wl := W⦈)" "W1 (cs⦇cst.wl := W⦈)" "W2 (cs⦇cst.wl := W⦈)" "W3 (cs⦇cst.wl := W⦈)" "W4 (cs⦇cst.wl := W⦈)"
    "True" "W6 (cs⦇cst.wl := W⦈)" "W7 (cs⦇cst.wl := W⦈)" "W8 (cs⦇cst.wl := W⦈)" "W9 (cs⦇cst.wl := W⦈)" "W10 (cs⦇cst.wl := W⦈)" "True"
    using wfcD[OF conjunct1[OF wfW[unfolded CInv_def]]] by simp_all
  let ?c = "cs⦇cst.wl := W, dirties := []⦈"
  have "W6 ?c" using ww(7) nd unfolding W6_def by (simp add: clits_def cl_def db_refs_def)
  moreover have "W0 ?c" using ww(1) by (simp add: W0_def dl_def)
  moreover have "W1 ?c" "W2 ?c" "W3 ?c" "W4 ?c" "W7 ?c" "W8 ?c" "W9 ?c" "W10 ?c"
    using ww W1_cong[of ?c "cs⦇cst.wl := W⦈"] W2_cong[of ?c "cs⦇cst.wl := W⦈"] W3_cong[of ?c "cs⦇cst.wl := W⦈"]
      W4_cong[of ?c "cs⦇cst.wl := W⦈"] W7_cong[of ?c "cs⦇cst.wl := W⦈"]
      W8_cong[of ?c "cs⦇cst.wl := W⦈"] bcp_W9_cong[of ?c "cs⦇cst.wl := W⦈"] bcp_W10_cong[of ?c "cs⦇cst.wl := W⦈"] by simp_all
  ultimately show "wfc (clean_all_eff cs)" using ca by (simp add: wfc_def)
  have "WD (cs⦇cst.wl := W⦈)" using wfW by (simp add: CInv_def)
  then show "WD (clean_all_eff cs)" using ca by (simp add: WD_def db_refs_def)
qed


section ‹Entry: cleaning under ‹swf››

lemma clean_step_sub:
  "nat d < length (cst.wl cs) ⟹ ∃W. clean_step cs d = cs⦇cst.wl := W⦈ ∧ length W = length (cst.wl cs) ∧
     (∀y. set (fst (W ! y)) ⊆ set (fst (cst.wl cs ! y)))"
proof (cases "snd (cst.wl cs ! nat d)")
  case True
  let ?W = "(cst.wl cs)[nat d := (filter (λw. c_mark (aclause (ar cs) (wref w)) ≠ 1) (fst (cst.wl cs ! nat d)), False)]"
  assume "nat d < length (cst.wl cs)"
  then show ?thesis using True
    by (intro exI[of _ ?W]) (auto simp: clean_step_def clean_watch_eff_def nth_list_update)
next
  case False
  then show ?thesis by (intro exI[of _ "cst.wl cs"]) (simp add: clean_step_def)
qed

lemma clean_fold_shape: "∃W. foldl clean_step cs ds = cs⦇cst.wl := W⦈"
proof (induction ds arbitrary: cs)
  case Nil show ?case by (rule exI[of _ "cst.wl cs"]) simp
next
  case (Cons d ds)
  obtain W where W: "foldl clean_step (clean_step cs d) ds = (clean_step cs d)⦇cst.wl := W⦈" using Cons.IH by blast
  have "∃V. clean_step cs d = cs⦇cst.wl := V⦈"
    by (cases "snd (cst.wl cs ! nat d)") (auto simp: clean_step_def clean_watch_eff_def intro: exI[of _ "cst.wl cs"])
  then show ?case using W by auto
qed

lemma clean_all_shape: "∃W. clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈"
  using clean_fold_shape[of cs "dirties cs"] by (auto simp: clean_all_eff_def)

lemma clean_ok_g:
  assumes "¬ failed cs" "length (cst.wl cs) = 2 * nv cs"
    "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)). wref w ∈ arefs (ar cs)"
    "∀x∈set ds. 0 ≤ x ∧ x < 2 * int (nv cs)"
  shows "clean_ok cs ds"
  using assms
proof (induction ds arbitrary: cs)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have d: "0 ≤ d" "nat d < 2 * nv cs" using Cons.prems(4) by auto
  obtain W where W: "clean_step cs d = cs⦇cst.wl := W⦈" "length W = length (cst.wl cs)"
    "∀y. set (fst (W ! y)) ⊆ set (fst (cst.wl cs ! y))"
    using clean_step_sub[of d cs] d Cons.prems(2) by auto
  have "clean_ok (clean_step cs d) ds"
    by (rule Cons.IH) (use Cons.prems W in auto)
  moreover have "cw_ok cs d" using Cons.prems d by (auto simp: cw_ok_def)
  ultimately show ?case using d Cons.prems(2) by simp
qed

lemma SD_clean_step: "SD R (clean_step c d) = clean_step (SD R c) d"
  by (simp add: clean_step_def SD_clean_watch)

lemma SD_clean_fold: "SD R (foldl clean_step c ds) = foldl clean_step (SD R c) ds"
  by (induction ds arbitrary: c) (simp_all add: SD_clean_step)

lemma SD_dirties_upd: "SD R (c⦇dirties := D⦈) = (SD R c)⦇dirties := D⦈"
  by (simp add: Simp_State.drop_refs_def)

lemma SD_clean_all: "SD R (clean_all_eff c) = clean_all_eff (SD R c)"
  by (simp add: clean_all_eff_def SD_dirties_upd SD_clean_fold)

lemma SW5_W5v: "SW5 R X Z c ⟹ W5v (SD R c)"
proof -
  assume w: "SW5 R X Z c"
  have "∀r∈db_refs (SD R c). alive (ar c) r" using w unfolding SW5_def by blast
  moreover have "∀r∈db_refs (SD R c). 2 ≤ length (clits c r) ∧ distinct (map lit_var (clits c r)) ∧
                     (∀l∈set (clits c r). valid_lit (nv c) l) ∧ c_mark (cl c r) = 0"
    using w unfolding SW5_def by (elim conjE)
  ultimately show ?thesis using w by (simp add: W5v_def SW5_def)
qed

lemma swf_CInv:
  assumes w: "swf H R X Z c"
  shows "CInv (SD R c)"
proof -
  have s5: "SW5 R X Z c" and sx: "SWX (X ∪ Z) c" using swfD[OF w] by simp_all
  have al: "{r. alive (ar c) r} = db_refs (SD R c) ∪ X ∪ Z" using s5 unfolding SW5_def by (elim conjE)
  have aw: "arena_wf' (ar c)" using s5 by (simp add: SW5_def)
  have mk: "∀s∈set (a_slots (ar c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    using s5 unfolding SW5_def by (elim conjE) assumption
  have nr: "∀s∈set (a_slots (ar c)). ¬ s_reloced s" using s5 unfolding SW5_def by (elim conjE) assumption
  have "WD (SD R c)"
    unfolding WD_def
  proof (intro allI impI ballI)
    fix x v assume x: "x < 2 * nv (SD R c)" and v: "v ∈ set (fst (cst.wl (SD R c) ! x))"
      and a: "alive (ar (SD R c)) (wref v)"
    have "wref v ∉ X ∪ Z" using sx x v by (simp add: SWX_def)
    then show "wref v ∈ db_refs (SD R c)" using a al by auto
  qed
  moreover have "CH (SD R c)"
    unfolding CH_def
  proof (intro conjI ballI impI)
    fix r assume r: "r ∈ arefs (ar (SD R c))" and m: "c_mark (aclause (ar (SD R c)) r) ≠ 1"
    have r': "r ∈ arefs (ar c)" using r by simp
    have sm: "a_slots (ar c) ! aidx (ar c) r ∈ set (a_slots (ar c))" by (rule aupd_slot_mem_w2[OF aw r'])
    have "¬ s_freed (a_slots (ar c) ! aidx (ar c) r)" using mk sm m by (auto simp: aclause_def)
    then show "alive (ar (SD R c)) r" using nr sm r' by (simp add: alive_def)
  next
    fix r assume r: "r ∈ db_refs (SD R c)"
    have "r ∈ db_refs c" "r ∉ R" using r SW5_R_lrn[OF s5] by (auto simp: db_refs_drop db_refs_def)
    then show "alive (ar (SD R c)) r" "c_mark (cl (SD R c) r) = 0" using SW5_clause[OF s5] by simp_all
  qed
  ultimately show ?thesis using swf_wfcD[OF w] by (simp add: CInv_def)
qed

section ‹What propagation keeps of the clause database›

text ‹The decision flags, the arena references, aliveness, and for every
  arena reference the literal multiset and the mark.›
definition cframe :: "cst ⇒ cst ⇒ bool" where
  "cframe c0 c ⟷ dec c = dec c0 ∧ arefs (ar c) = arefs (ar c0) ∧ alive (ar c) = alive (ar c0) ∧
     a_xfield (ar c) = a_xfield (ar c0) ∧ (∀r∈arefs (ar c0). mset (clits c r) = mset (clits c0 r) ∧ c_mark (cl c r) = c_mark (cl c0 r))"

lemma cframe_refl [simp]: "cframe c c"
  by (simp add: cframe_def)

lemma cframe_trans: "cframe a b ⟹ cframe b c ⟹ cframe a c"
  by (auto simp: cframe_def)

lemma cframe_cong: "dec c = dec c0 ⟹ ar c = ar c0 ⟹ cframe c0 c"
  by (simp add: cframe_def clits_def cl_def)

lemma set_lits_xfield: "a_xfield (ar (set_lits c r L')) = a_xfield (ar c)"
  by (simp add: set_lits_def)

lemma cframe_set_lits:
  assumes aw: "arena_wf' (ar c)" and arr: "r ∈ arefs (ar c)" and pm: "mset L' = mset (clits c r)"
  shows "cframe c (set_lits c r L')"
  using set_lits_props_w2[OF aw arr, where L'=L'] pm by (auto simp: cframe_def set_lits_xfield)

text ‹What propagation keeps of the trail: the old trail is a prefix, the
  reasons of the old trail variables are unchanged, and every new entry has
  a reason (each enqueue of the loop is by a database clause).›
definition tframe :: "cst ⇒ cst ⇒ bool" where
  "tframe c0 c ⟷ prefix (trail c0) (trail c) ∧
     (∀i<length (trail c0). rsn c ! lit_var (trail c0 ! i) = rsn c0 ! lit_var (trail c0 ! i)) ∧
     (∀i. length (trail c0) ≤ i ∧ i < length (trail c) ⟶ rsn c ! lit_var (trail c ! i) ≠ cref_undef)"

lemma tframe_refl [simp]: "tframe c c"
  by (auto simp: tframe_def)

lemma tframe_trans:
  assumes ab: "tframe a b" and bc: "tframe b c"
  shows "tframe a c"
proof -
  obtain xs where xb: "trail b = trail a @ xs" using ab by (auto simp: tframe_def prefix_def)
  obtain ys where yc: "trail c = trail b @ ys" using bc by (auto simp: tframe_def prefix_def)
  have ta: "trail b ! i = trail a ! i" if "i < length (trail a)" for i using that xb by (simp add: nth_append)
  have tb: "trail c ! i = trail b ! i" if "i < length (trail b)" for i using that yc by (simp add: nth_append)
  have la: "length (trail a) ≤ length (trail b)" using xb by simp
  show ?thesis
    unfolding tframe_def
  proof (intro conjI allI impI)
    show "prefix (trail a) (trail c)" using xb yc by (simp add: prefix_def)
  next
    fix i assume i: "i < length (trail a)"
    have ib: "i < length (trail b)" using i la by simp
    have "rsn c ! lit_var (trail b ! i) = rsn b ! lit_var (trail b ! i)" using bc ib by (simp add: tframe_def)
    moreover have "rsn b ! lit_var (trail a ! i) = rsn a ! lit_var (trail a ! i)" using ab i by (simp add: tframe_def)
    ultimately show "rsn c ! lit_var (trail a ! i) = rsn a ! lit_var (trail a ! i)" using ta[OF i] by simp
  next
    fix i assume i: "length (trail a) ≤ i ∧ i < length (trail c)"
    show "rsn c ! lit_var (trail c ! i) ≠ cref_undef"
    proof (cases "i < length (trail b)")
      case True
      have "rsn c ! lit_var (trail b ! i) = rsn b ! lit_var (trail b ! i)" using bc True by (simp add: tframe_def)
      moreover have "rsn b ! lit_var (trail b ! i) ≠ cref_undef" using ab i True by (simp add: tframe_def)
      ultimately show ?thesis using tb[OF True] by simp
    next
      case False then show ?thesis using bc i by (simp add: tframe_def)
    qed
  qed
qed

lemma tframe_cong: "trail c = trail c0 ⟹ rsn c = rsn c0 ⟹ tframe c0 c"
  by (auto simp: tframe_def)

lemma tframe_enq:
  assumes w0: "W0 c" and w1: "W1 c" and vl: "valid_lit (nv c) l"
    and un: "l ∉ set (trail c)" "lit_neg l ∉ set (trail c)" and nu: "r ≠ cref_undef"
  shows "tframe c (enq c l r)"
proof -
  have ne: "lit_var (trail c ! i) ≠ lit_var l" if i: "i < length (trail c)" for i
  proof
    let ?t = "trail c ! i"
    assume e: "lit_var ?t = lit_var l"
    have tin: "?t ∈ set (trail c)" using i by simp
    have ok: "lit_ok ?t" "lit_ok l" "lit_ok (lit_neg l)"
      using w1 tin vl by (auto simp: W1_def intro: valid_lit_ok)
    show False
    proof (cases "lit_sign ?t = lit_sign l")
      case True then have "?t = l" using lit_eq_iff[OF ok(1,2)] e by simp
      then show False using tin un(1) by simp
    next
      case False then have "?t = lit_neg l" using lit_eq_iff[OF ok(1,3)] e by simp
      then show False using tin un(2) by simp
    qed
  qed
  have lr: "lit_var l < length (rsn c)" using w0 vl by (simp add: W0_def valid_lit_def)
  show ?thesis
    unfolding tframe_def
  proof (intro conjI allI impI)
    show "prefix (trail c) (trail (enq c l r))" by (simp add: enq_def)
  next
    fix i assume "i < length (trail c)"
    then show "rsn (enq c l r) ! lit_var (trail c ! i) = rsn c ! lit_var (trail c ! i)"
      using ne[of i] by (simp add: enq_def nth_list_update_neq[OF not_sym])
  next
    fix i assume i: "length (trail c) ≤ i ∧ i < length (trail (enq c l r))"
    then have "i = length (trail c)" by (simp add: enq_def)
    then show "rsn (enq c l r) ! lit_var (trail (enq c l r) ! i) ≠ cref_undef" using lr nu by (simp add: enq_def)
  qed
qed

section ‹The simp-phase loop invariants›

context
  fixes H :: "64 word" and R X Z :: "32 word set"
begin

definition SPO :: "cst ⇒ bool" where
  "SPO c ⟷ POv (SD R c) ∧ SW5 R X Z c ∧ SW11 H c"

definition SPI :: "cst ⇒ lit ⇒ watcher list ⇒ watcher list ⇒ bool" where
  "SPI c p Kw P ⟷ PIv (SD R c) p Kw P ∧ SW5 R X Z c ∧ SW11 H c"

definition SCM :: "cst ⇒ 32 word ⇒ nat ⇒ bool" where
  "SCM c cr qc ⟷ CMv (SD R c) cr qc ∧ SW5 R X Z c ∧ SW11 H c"

text ‹‹prel2› on the base and on the view; the clause vectors are unchanged.›
definition sprel2 :: "cst ⇒ cst ⇒ bool" where
  "sprel2 c0 c ⟷ prel2 c0 c ∧ prel2 (SD R c0) (SD R c) ∧ cls c = cls c0 ∧ lrn c = lrn c0 ∧ cframe c0 c ∧
     tframe c0 c"

lemma sprel2_refl [simp]: "sprel2 c c"
  by (simp add: sprel2_def)

lemma sprel2_trans: "sprel2 a b ⟹ sprel2 b c ⟹ sprel2 a c"
  by (auto simp: sprel2_def intro: prel2_trans cframe_trans tframe_trans)

lemma sprel2_wl: "sprel2 c (c⦇cst.wl := W⦈)"
  by (simp add: sprel2_def prel2_wl SD_wl_upd cframe_cong tframe_cong)

lemma sprel2_qh: "sprel2 c (c⦇qh := n⦈)"
  by (simp add: sprel2_def prel2_qh SD_qh_upd cframe_cong tframe_cong)

lemma sprel2_prel: "sprel2 c0 c ⟹ prel c0 c"
  by (simp add: sprel2_def prel2_def)

lemma sprel2_prel_SD: "sprel2 c0 c ⟹ prel (SD R c0) (SD R c)"
  by (simp add: sprel2_def prel2_def)

lemma sprel2_perm:
  assumes w: "SW5 R X Z c" and ok: "ok c" and r: "r ∈ db_refs (SD R c)" and pm: "mset L' = mset (clits c r)"
  shows "sprel2 c (set_lits c r L')"
proof -
  have aw: "arena_wf' (ar c)" using w by (simp add: SW5_def)
  have dba: "∀r'∈db_refs c. r' ∈ arefs (ar c)" using SW5_db_arefs[OF w] by blast
  have dba': "∀r'∈db_refs (SD R c). r' ∈ arefs (ar (SD R c))" using dba by (auto simp: db_refs_drop db_refs_def)
  have rdb: "r ∈ db_refs c" using r by (auto simp: db_refs_drop db_refs_def)
  have "prel2 c (set_lits c r L')" by (rule prel2_perm_g[OF aw dba ok rdb pm])
  moreover have "prel2 (SD R c) (set_lits (SD R c) r L')"
    by (rule prel2_perm_g) (use aw dba' ok r pm in simp_all)
  moreover have "cframe c (set_lits c r L')" by (rule cframe_set_lits[OF aw SW5_db_arefs[OF w rdb] pm])
  moreover have "tframe c (set_lits c r L')" by (rule tframe_cong) simp_all
  ultimately show ?thesis by (simp add: sprel2_def SD_set_lits)
qed

lemma sprel2_enq:
  assumes w: "W0 c" "W1 c" "W2 c" and ok: "ok c" and len: "2 ≤ length (clits c r)" and nu: "r ≠ cref_undef"
    and vl: "valid_lit (nv c) l" and un: "l ∉ set (trail c)" "lit_neg l ∉ set (trail c)"
    and rdb: "r ∈ db_refs (SD R c)" and r0: "clits c r ! 0 = l"
    and rf: "∀l'∈set (tl (clits c r)). lit_neg l' ∈ set (trail c)"
  shows "sprel2 c (enq c l r)"
proof -
  have rdb': "r ∈ db_refs c" using rdb by (auto simp: db_refs_drop db_refs_def)
  have "prel2 c (enq c l r)" by (rule prel2_enq_g[OF w ok len nu vl un rdb' r0 rf])
  moreover have "prel2 (SD R c) (enq (SD R c) l r)"
  proof (rule prel2_enq_g)
    show "W0 (SD R c)" "W1 (SD R c)" "W2 (SD R c)"
      using w W0_cong[of "SD R c" c] W1_cong[of "SD R c" c] W2_cong[of "SD R c" c] by simp_all
  qed (use ok len nu vl un rdb r0 rf in simp_all)
  moreover have "cframe c (enq c l r)" by (rule cframe_cong) simp_all
  moreover have "tframe c (enq c l r)" by (rule tframe_enq[OF w(1,2) vl un nu])
  ultimately show ?thesis by (simp add: sprel2_def SD_enq)
qed

subsection ‹Facts›

lemma SPI_v: "SPI c p Kw P ⟹ PIv (SD R c) p Kw P"
  and SPI_SW5: "SPI c p Kw P ⟹ SW5 R X Z c"
  and SPI_m7: "SPI c p Kw P ⟹ m7v (SD R c)"
  and SPI_ok: "SPI c p Kw P ⟹ ok c"
  by (simp_all add: SPI_def PIv_def)

lemma SPO_m7: "SPO c ⟹ m7v (SD R c)"
  and SPO_ok: "SPO c ⟹ ok c"
  and SPO_SW5: "SPO c ⟹ SW5 R X Z c"
  and SPO_clean: "SPO c ⟹ ∀y<2 * nv c. ¬ snd (cst.wl c ! y)"
  by (simp_all add: SPO_def POv_def)

lemma SCM_m7: "SCM c cr qc ⟹ m7v (SD R c)"
  and SCM_ok: "SCM c cr qc ⟹ ok c"
  and SCM_db: "SCM c cr qc ⟹ cr ∈ db_refs (SD R c)"
  and SCM_qh: "SCM c cr qc ⟹ qh c = length (trail c)"
  and SCM_SW5: "SCM c cr qc ⟹ SW5 R X Z c"
  by (simp_all add: SCM_def CMv_def)

lemma SCM_ne_undef: "SCM c cr qc ⟹ cr ≠ cref_undef"
  using W5v_ne_undef[OF m7vD(6)[OF SCM_m7] SCM_db] by simp

text ‹‹m7vD› on the view, with the conjuncts that do not read ‹cls› stated
  on the base.›
lemma m7sD:
  assumes "m7v (SD R c)"
  shows "W0 c" "W1 c" "W2 c" "W3 c" "W4 (SD R c)" "W5v (SD R c)" "W6 (SD R c)" "W8 c" "W9 c"
    "W10 (SD R c)" "WD (SD R c)"
  using m7vD[OF assms] W0_cong[of "SD R c" c] W1_cong[of "SD R c" c] W2_cong[of "SD R c" c]
    W3_cong[of "SD R c" c] W8_cong[of "SD R c" c] bcp_W9_cong[of "SD R c" c]
  by simp_all

lemma sW5_alive: "W5v (SD R c) ⟹ r ∈ db_refs (SD R c) ⟹ alive (ar c) r"
  using W5v_alive[of "SD R c" r] by simp

lemma sW5_arefs: "W5v (SD R c) ⟹ r ∈ db_refs (SD R c) ⟹ r ∈ arefs (ar c)"
  using sW5_alive[of c r] by (simp add: alive_def)

lemma sW5_clause:
  assumes "W5v (SD R c)" "r ∈ db_refs (SD R c)"
  shows "2 ≤ length (clits c r)" "distinct (map lit_var (clits c r))"
        "∀l∈set (clits c r). valid_lit (nv c) l" "c_mark (cl c r) = 0"
  using W5v_clause[OF assms] by simp_all

lemma sW5_arena: "W5v (SD R c) ⟹ arena_wf' (ar c)"
  by (simp add: W5v_def)

lemma SPI_facts:
  assumes pi: "SPI c p Kw (w # P)"
  shows "nat p < 2 * nv c" "int (nat p) = p" "valid_lit (nv c) p" "p ∈ set (take (qh c) (trail c))"
    "p ∈ set (trail c)" "lv c (lit_var p) = dl c" "qh c ≤ length (trail c)"
    "wref w ∈ db_refs (SD R c)" "clits c (wref w) ! 0 = lit_neg p ∨ clits c (wref w) ! 1 = lit_neg p"
    "wblk w ∈ set (clits c (wref w))" "wref w ∉ wref ` set Kw" "wref w ∉ wref ` set P"
    "trail c ! (qh c - 1) = p" "tlast c ≤ qh c - 1"
  using PI_facts_v[OF SPI_v[OF pi]] by simp_all

lemma SPI_parts:
  assumes "SPI c p Kw P"
  shows "dirties c = []" "∀y<2 * nv c. ¬ snd (cst.wl c ! y)" "0 < qh c" "fst (cst.wl c ! nat p) = Kw @ P"
    "wl_invP (qh c) p P (SD R c)"
  using assms by (simp_all add: SPI_def PIv_def)


lemma SPO_entry:
  assumes w: "swf H R X Z c" and okc: "ok c"
  shows "SPO (clean_all_eff c)" "sprel2 c (clean_all_eff c)" "clean_ok c (dirties c)"
proof -
  note C = clean_all_v[OF swf_CInv[OF w]]
  obtain W where W: "clean_all_eff c = c⦇cst.wl := W, dirties := []⦈" using clean_all_shape by blast
  have s5: "SW5 R X Z c" and s11: "SW11 H c" using swfD[OF w] by simp_all
  let ?d = "clean_all_eff (SD R c)"
  have dd: "?d = (SD R c)⦇cst.wl := W, dirties := []⦈" by (simp only: SD_clean_all[of R c, symmetric] W SD_wl_upd SD_dirties_upd)
  have w5: "W5v ?d" using SW5_W5v[OF s5] W5v_cong[of ?d "SD R c"] dd by simp
  note wc = wfcD[OF C(1)]
  have "m7v ?d" using wc w5 C(2) by (simp add: m7v_def)
  moreover have "wl_inv (qh ?d) ?d" using wc(8) okc dd by (simp add: W7_def)
  moreover have "∀y<2 * nv ?d. ¬ snd (cst.wl ?d ! y)" using C(3) dd by auto
  ultimately have "POv ?d" using C(4) okc dd by (simp add: POv_def)
  moreover have "SW5 R X Z (clean_all_eff c)" using s5 W SW5_cong[of "clean_all_eff c" c] by simp
  moreover have "SW11 H (clean_all_eff c)" using s11 W by (simp add: SW11_def)
  ultimately show "SPO (clean_all_eff c)" by (simp add: SPO_def SD_clean_all)
  have "prel2 c (clean_all_eff c)" using W pg_prel_clean by simp
  moreover have "prel2 (SD R c) (SD R (clean_all_eff c))" using dd SD_clean_all[of R c] pg_prel_clean by simp
  moreover have "cframe c (clean_all_eff c)" using W by (simp add: cframe_cong)
  moreover have "tframe c (clean_all_eff c)" using W by (simp add: tframe_cong)
  ultimately show "sprel2 c (clean_all_eff c)" using W by (simp add: sprel2_def)
  have w0: "W0 c" using swfD(1)[OF w] .
  have w6: "W6 (SD R c)" using swfD(7)[OF w] .
  show "clean_ok c (dirties c)"
    by (rule clean_ok_g) (use w0 w6 in ‹auto simp: W0_def W6_def›)
qed

subsection ‹The steps›

lemma SPO_SPI:
  assumes po: "SPO c" and q: "qh c < length (trail c)"
  shows "SPI (c⦇qh := Suc (qh c)⦈) (trail c ! qh c) [] (fst (cst.wl c ! nat (trail c ! qh c)))"
proof -
  have "PIv ((SD R c)⦇qh := Suc (qh (SD R c))⦈) (trail (SD R c) ! qh (SD R c)) []
          (fst (cst.wl (SD R c) ! nat (trail (SD R c) ! qh (SD R c))))"
    by (rule PO_PI_v) (use po q in ‹simp_all add: SPO_def›)
  moreover have "SW5 R X Z (c⦇qh := Suc (qh c)⦈)" using SW5_cong[of "c⦇qh := Suc (qh c)⦈" c] po by (simp add: SPO_def)
  moreover have "SW11 H (c⦇qh := Suc (qh c)⦈)" using po by (simp add: SPO_def SW11_def)
  ultimately show ?thesis by (simp add: SPI_def SD_qh_upd)
qed

lemma SPI_exit:
  assumes "SPI c p Kw []"
  shows "SPO c" "fst (cst.wl c ! nat p) = Kw"
  using PI_exit_v[OF SPI_v[OF assms]] assms by (simp_all add: SPI_def SPO_def)

lemma step_blocker_true_s:
  assumes pi: "SPI c p Kw (w # P)" and bt: "wblk w ∈ set (trail c)"
  shows "SPI c p (Kw @ [w]) P"
  using step_blocker_true_v[OF SPI_v[OF pi]] bt pi by (simp add: SPI_def)

lemma keep_SW: "SW5 R X Z (keep_eff c p Kw w' P) = SW5 R X Z c" "SW11 H (keep_eff c p Kw w' P) = SW11 H c"
  by (rule SW5_cong; simp) (simp add: SW11_def keep_eff_def)

lemma step_first_true_s:
  assumes pi: "SPI c p Kw (w # P)" and ft: "clits c (wref w) ! 0 ∈ set (trail c)"
  shows "SPI (keep_eff c p Kw (wref w, clits c (wref w) ! 0) P) p (Kw @ [(wref w, clits c (wref w) ! 0)]) P"
  using step_first_true_v[OF SPI_v[OF pi]] ft pi keep_SW by (simp add: SPI_def SD_keep)

lemma step_conflict_s:
  assumes pi: "SPI c p Kw (w # P)" and l1: "clits c (wref w) ! 1 = lit_neg p"
    and f0: "lit_neg (clits c (wref w) ! 0) ∈ set (trail c)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits c (wref w)) ⟶ lit_neg (clits c (wref w) ! k) ∈ set (trail c)"
  shows "SCM ((keep_eff c p Kw (wref w, clits c (wref w) ! 0) P)⦇qh := length (trail c)⦈) (wref w) (qh c - 1)"
proof -
  have "CMv ((keep_eff (SD R c) p Kw (wref w, clits (SD R c) (wref w) ! 0) P)⦇qh := length (trail (SD R c))⦈) (wref w) (qh (SD R c) - 1)"
    by (rule step_conflict_v[OF SPI_v[OF pi]]) (use l1 f0 fk in simp_all)
  moreover have "SW5 R X Z ((keep_eff c p Kw (wref w, clits c (wref w) ! 0) P)⦇qh := length (trail c)⦈)"
    using SW5_cong[of "(keep_eff c p Kw (wref w, clits c (wref w) ! 0) P)⦇qh := length (trail c)⦈" c] pi by (simp add: SPI_def)
  moreover have "SW11 H ((keep_eff c p Kw (wref w, clits c (wref w) ! 0) P)⦇qh := length (trail c)⦈)"
    using pi by (simp add: SPI_def SW11_def keep_eff_def)
  ultimately show ?thesis by (simp add: SCM_def SD_qh_upd SD_keep)
qed

lemma step_unit_s:
  assumes pi: "SPI c p Kw (w # P)" and l1: "clits c (wref w) ! 1 = lit_neg p"
    and nt: "clits c (wref w) ! 0 ∉ set (trail c)" and nf: "lit_neg (clits c (wref w) ! 0) ∉ set (trail c)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits c (wref w)) ⟶ lit_neg (clits c (wref w) ! k) ∈ set (trail c)"
  shows "SPI (enq (keep_eff c p Kw (wref w, clits c (wref w) ! 0) P) (clits c (wref w) ! 0) (wref w))
            p (Kw @ [(wref w, clits c (wref w) ! 0)]) P"
proof -
  have "PIv (enq (keep_eff (SD R c) p Kw (wref w, clits (SD R c) (wref w) ! 0) P) (clits (SD R c) (wref w) ! 0) (wref w))
            p (Kw @ [(wref w, clits (SD R c) (wref w) ! 0)]) P"
    by (rule step_unit_v[OF SPI_v[OF pi]]) (use l1 nt nf fk in simp_all)
  moreover have "SW5 R X Z (enq (keep_eff c p Kw (wref w, clits c (wref w) ! 0) P) (clits c (wref w) ! 0) (wref w))"
    using SW5_cong[of "enq (keep_eff c p Kw (wref w, clits c (wref w) ! 0) P) (clits c (wref w) ! 0) (wref w)" c] pi
    by (simp add: SPI_def)
  moreover have "SW11 H (enq (keep_eff c p Kw (wref w, clits c (wref w) ! 0) P) (clits c (wref w) ! 0) (wref w))"
    using pi by (simp add: SPI_def SW11_def keep_eff_def)
  ultimately show ?thesis by (simp add: SPI_def SD_enq SD_keep)
qed

lemma step_swap_s:
  assumes pi: "SPI c p Kw (w # P)" and l0: "clits c (wref w) ! 0 = lit_neg p"
  shows "SPI (set_lits c (wref w) (swap01 (clits c (wref w)))) p Kw (w # P)"
    "clits (set_lits c (wref w) (swap01 (clits c (wref w)))) (wref w) ! 0 = clits c (wref w) ! 1"
    "clits (set_lits c (wref w) (swap01 (clits c (wref w)))) (wref w) ! 1 = lit_neg p"
proof -
  note S = step_swap_v[OF SPI_v[OF pi], unfolded drop_refs_cl drop_refs_simps, OF l0]
  note F = SPI_facts[OF pi]
  have len: "2 ≤ length (clits c (wref w))" by (rule sW5_clause(1)[OF m7vD(6)[OF SPI_m7[OF pi]] F(8)])
  have "SW5 R X Z (set_lits c (wref w) (swap01 (clits c (wref w))))"
    by (rule SW5_set_lits[OF SPI_SW5[OF pi] F(8) swap01_props(1)[OF len]])
  moreover have "SW11 H (set_lits c (wref w) (swap01 (clits c (wref w))))"
    using pi by (simp add: SPI_def SW11_def set_lits_def)
  ultimately show "SPI (set_lits c (wref w) (swap01 (clits c (wref w)))) p Kw (w # P)"
    using S(1) by (simp add: SPI_def SD_set_lits)
  show "clits (set_lits c (wref w) (swap01 (clits c (wref w)))) (wref w) ! 0 = clits c (wref w) ! 1"
    "clits (set_lits c (wref w) (swap01 (clits c (wref w)))) (wref w) ! 1 = lit_neg p"
    using S(2,3) by (simp_all add: SD_set_lits[symmetric])
qed

lemma step_move_s:
  assumes pi: "SPI c p Kw (w # P)" and l1: "clits c (wref w) ! 1 = lit_neg p"
    and nt: "clits c (wref w) ! 0 ∉ set (trail c)"
    and k: "2 ≤ k" "k < length (clits c (wref w))"
    and nfk: "lit_neg (clits c (wref w) ! k) ∉ set (trail c)"
  shows "nat (lit_neg (clits c (wref w) ! k)) ≠ nat p"
    "nat (lit_neg (clits c (wref w) ! k)) < 2 * nv c"
    "SPI (move_eff c p Kw P (wref w) k) p Kw P"
proof -
  note S = step_move_v[OF SPI_v[OF pi], unfolded drop_refs_cl drop_refs_simps, OF l1 nt k nfk]
  note F = SPI_facts[OF pi]
  show "nat (lit_neg (clits c (wref w) ! k)) ≠ nat p" "nat (lit_neg (clits c (wref w) ! k)) < 2 * nv c"
    using S(1,2) .
  let ?L = "clits c (wref w)"
  have ms: "mset (?L[1 := ?L ! k, k := ?L ! 1]) = mset ?L" using mset_swap[of k ?L 1] k by simp
  have "SW5 R X Z (set_lits c (wref w) (?L[1 := ?L ! k, k := ?L ! 1]))"
    by (rule SW5_set_lits[OF SPI_SW5[OF pi] F(8) ms])
  then have "SW5 R X Z (move_eff c p Kw P (wref w) k)"
    by (simp add: move_eff_def Let_def SW5_cong[of "(set_lits c _ _)⦇cst.wl := _⦈" "set_lits c _ _"])
  moreover have "SW11 H (move_eff c p Kw P (wref w) k)"
    using pi by (simp add: SPI_def SW11_def move_eff_def Let_def set_lits_def)
  ultimately show "SPI (move_eff c p Kw P (wref w) k) p Kw P"
    using S(3) by (simp add: SPI_def SD_move)
qed


section ‹The heap layer of ‹ms_solver_propagate› under ‹swf››

text ‹Copies of Propagate2.thy (lines 10-1374 without the parts that do not
  mention the invariant) and of ‹pg_obody_spec› (Propagate3.thy:14) with
  PI/PO/CM replaced by SPI/SPO/SCM, ‹prel2› by ‹sprel2›, ‹solver_wf_m7 c› by
  ‹m7v (SD R c)› and the W5 facts by their ‹sW5_*› versions.›
lemma pg_kloop_spec_s:
  fixes vp :: "MsLbool_C ptr"
  assumes pp: "pphys u2 p lsts E x c2 Ph" and m7: "m7v (SD R c2)" and rdb: "r ∈ db_refs (SD R c2)"
    and l1: "clits c2 r ! 1 = lit_neg l" and lp: "lit_of lp = l" and xl: "x = nat l"
    and cl: "clause = cpt u2 (sar p) (ar c2) r"
    and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u2 (lits_of clause))"
    and fl: "flit = lit_neg l" and wt: "watcher = wenc (r, clits c2 r ! 0)"
    and vv: "IS_VALID(MsLbool_C) u2 vp" and loc: "sloc u2 p (ptr_span vp)"
  shows "pg_kloop p lsts lp literals clause flit watcher vp ∙ u2 ⦃λres t.
     sstep u2 p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs') ∧
     ((res = Result 0 ∧ pphys t p lsts E x c2 Ph ∧ heap_typing t = heap_typing u2 ∧
         (∀k. 2 ≤ k ∧ k < length (clits c2 r) ⟶ lit_neg (clits c2 r ! k) ∈ set (trail c2))) ∨
      (res = Result 1 ∧ (∃k. 2 ≤ k ∧ k < length (clits c2 r) ∧ lit_neg (clits c2 r ! k) ∉ set (trail c2) ∧
          nat (lit_neg (clits c2 r ! k)) ≠ x ∧
          pphys t p lsts E x ((set_lits c2 r ((clits c2 r)[1 := clits c2 r ! k, k := clits c2 r ! 1]))⦇wl :=
             wl_push (nat (lit_neg (clits c2 r ! k))) (r, clits c2 r ! 0) (cst.wl c2)⦈) Ph)) ∨
      (res = Exn 0 ∧ Dead t p))⦄"
proof -
  let ?L = "clits c2 r" and ?c2P = "c2⦇wl := (cst.wl c2)[x := (Ph, False)]⦈"
  have rep2: "solver_rep u2 p ?c2P" and x2: "x < length (cst.wl c2)" and wd: "wdata u2 (swl p) = lsts"
    using pp by (simp_all add: pphys_def)
  note W = m7sD[OF m7]
  have aw: "arena_wf' (ar ?c2P)" using sW5_arena[OF W(6)] by simp
  have arr: "r ∈ arefs (ar ?c2P)" using sW5_alive[OF W(6) rdb] by (simp add: alive_def)
  have len2: "2 ≤ length ?L" by (rule sW5_clause(1)[OF W(6) rdb])
  have vls: "∀l∈set ?L. valid_lit (nv c2) l" by (rule sW5_clause(3)[OF W(6) rdb])
  have nf: "¬ failed ?c2P" using W(1) by (simp add: W0_def)
  have lwl: "length (cst.wl c2) = 2 * nv c2" using W(1) by (simp add: W0_def)
  have clP: "clits ?c2P r = ?L" by (simp add: clits_def cl_def)
  have cl': "cpt u2 (sar p) (ar ?c2P) r = clause" using cl by simp
  note LR = pg_lits_read_w2[OF rep2 aw arr, unfolded cl' clP]
  have dj: "ptr_span vp ∩ sfp u2 p = {}" using loc by (auto simp: sloc_def)
  define St where "St v = heap_MsLbool_C_update (λh. h(vp := v)) u2" for v
  have lfr: "lframe (ptr_span vp) u2 (St v)" for v
    unfolding St_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have stv: "solver_rep (St v) p ?c2P ∧ heap_typing (St v) = heap_typing u2 ∧ sstep u2 p (ptr_span vp) (St v)" for v
    unfolding St_def by (rule lbool_cell_write[OF rep2 dj])
  have ppv: "pphys (St v) p lsts E x c2 Ph" for v by (rule pphys_frame[OF pp lfr dj])
  have St0: "St (heap_MsLbool_C u2 vp) = u2" unfolding St_def by (simp cong: lifted_globals.fold_congs)
  have Stw: "heap_w32 (St v) = heap_w32 u2" "heap_MsIntVec_C (St v) = heap_MsIntVec_C u2"
    "heap_MsLbool_C (St v) vp = v" "heap_MsLbool_C_update (λh. h(vp := v')) (St v) = St v'" for v v'
    by (simp_all add: St_def)
  define I where "I = (λres t.
     (∀k mv. res = Result (k, mv) ⟶ mv = (0::8 word) ∧ 2 ≤ unat (k::64 word) ∧ unat k ≤ length ?L ∧
         (∀k'. 2 ≤ k' ∧ k' < unat k ⟶ lit_neg (?L ! k') ∈ set (trail c2)) ∧ (∃v. t = St v)) ∧
     (∀e. res = Exn (Inl e) ⟶ e = (0::8 word) ∧ Dead t p ∧ sstep u2 p (ptr_span vp) t ∧
         (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs')) ∧
     (∀v. res = Exn (Inr v) ⟶ v = (1::8 word) ∧ sstep u2 p (ptr_span vp) t ∧
         (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs') ∧
         (∃k. 2 ≤ k ∧ k < length ?L ∧ lit_neg (?L ! k) ∉ set (trail c2) ∧ nat (lit_neg (?L ! k)) ≠ x ∧
            pphys t p lsts E x ((set_lits c2 r (?L[1 := ?L ! k, k := ?L ! 1]))⦇wl :=
               wl_push (nat (lit_neg (?L ! k))) (r, ?L ! 0) (cst.wl c2)⦈) Ph)))"
  show ?thesis
    unfolding pg_kloop_def
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ((k, mv), t). length ?L - unat k)"])
    subgoal premises P for a t
    proof -
      obtain k mv where a: "a = (k, mv)" by (cases a)
      obtain v where t: "t = St v" and mv: "mv = 0" and k2: "2 ≤ unat k" and kl: "unat k ≤ length ?L"
        and kf: "∀k'. 2 ≤ k' ∧ k' < unat k ⟶ lit_neg (?L ! k') ∈ set (trail c2)"
        using P(1) a unfolding I_def by auto
      have klt: "unat k < length ?L" using P(2) a t LR(4) Stw by (simp add: lits_heap word_less_nat_alt)
      let ?lk = "?L ! unat k"
      have qk: "IS_VALID(32 word) u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))"
        "sint (heap_w32 u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))) = ?lk"
        using LR(5)[OF klt] li unfolding uint_nat by simp_all
      have vk: "valid_lit (nv c2) ?lk" using vls klt by simp
      have nvb: "nv c2 < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
      have rk: "- 2147483648 ≤ ?lk" "?lk ≤ 2147483647" using valid_lit_idx[OF vk] vk nvb by (auto simp: valid_lit_def)
      have lf: "lit_of (ms_lit_from_int' ?lk) = ?lk" using ms_lit_from_int'_spec[OF rk] .
      let ?v' = "MsLbool_C (lit_value (ass c2) ?lk)"
      have vvs: "IS_VALID(MsLbool_C) (St v) vp" using vv stv[of v] by simp
      have V: "ms_solver_value' p (ms_lit_from_int' ?lk) vp ∙ (St v) ⦃λr t. r = Result 1 ∧ t = St ?v'⦄"
        using pg_value[OF stv[THEN conjunct1] nf _ vvs, of "ms_lit_from_int' ?lk"] vk lf Stw(4) by simp
      have qkw: "heap_w32 u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)) = word_of_int ?lk"
        using LR(6)[OF klt] li unfolding uint_nat by simp
      have k1: "1 < length ?L" using len2 by simp
      have q1v: "IS_VALID(32 word) u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))"
        using LR(5)[OF k1] li by simp
      have qne: "PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) ≠ PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)"
        using LR(7)[OF k1 klt] k2 li unfolding uint_nat by simp
      let ?S1 = "St ?v'"
      have repS1: "solver_rep ?S1 p ?c2P" and tyS1: "heap_typing ?S1 = heap_typing u2" and stS1: "sstep u2 p (ptr_span vp) ?S1"
        using stv[of ?v'] by simp_all
      define L1 where "L1 = ?L[1 := ?lk]"
      define L2 where "L2 = L1[unat k := lit_neg l]"
      define T1 where "T1 = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) := word_of_int ?lk)) ?S1"
      define T2 where "T2 = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k) := word_of_int (lit_neg l))) T1"
      note W1 = solver_rep_lit_write_w2[OF repS1 aw arr, unfolded clP, OF k1 rk]
      have R1: "solver_rep T1 p (set_lits ?c2P r L1) ∧ sstep ?S1 p {} T1 ∧ wdata T1 (swl p) = wdata ?S1 (swl p) ∧
                heap_MsWatcherVec_C T1 = heap_MsWatcherVec_C ?S1 ∧ heap_MsIntVec_C T1 = heap_MsIntVec_C ?S1 ∧
                heap_typing T1 = heap_typing ?S1"
        using W1 cl' li Stw(2) unfolding T1_def L1_def by (simp add: St_def)
      have aw1: "aidx (ar (set_lits ?c2P r L1)) r < length (a_slots (ar (set_lits ?c2P r L1)))"
        unfolding set_lits_aidx using aidx_props_w2(1)[OF aw arr] by (simp add: set_lits_def aupd_def)
      have arr1: "r ∈ arefs (ar (set_lits ?c2P r L1))" using set_lits_props_w2(1)[OF aw arr] arr by simp
      have cl1: "clits (set_lits ?c2P r L1) r = L1" using set_lits_props_w2(3)[OF aw arr arr] by simp
      have kk: "unat k < length L1" using klt by (simp add: L1_def)
      have v1: "valid_lit (nv c2) (?L ! 1)" using vls k1 by simp
      have rl: "- 2147483648 ≤ lit_neg l" "lit_neg l ≤ 2147483647"
        unfolding l1[symmetric] using valid_lit_idx[OF v1] v1 nvb by (auto simp: valid_lit_def)
      have cT1: "cpt T1 (sar p) A r' = cpt u2 (sar p) A r'" for A r' by (simp add: T1_def St_def)
      have hI1: "heap_MsIntVec_C T1 = heap_MsIntVec_C u2" using R1 Stw(2) by simp
      note W2 = solver_rep_lit_write_g[OF R1[THEN conjunct1] aw1 arr1, unfolded cl1, OF kk rl]
      have R2: "solver_rep T2 p (set_lits ?c2P r L2) ∧ sstep T1 p {} T2 ∧ wdata T2 (swl p) = wdata T1 (swl p) ∧
                heap_MsWatcherVec_C T2 = heap_MsWatcherVec_C T1 ∧ heap_MsIntVec_C T2 = heap_MsIntVec_C T1 ∧
                heap_typing T2 = heap_typing T1"
        using W2[unfolded cpt_set_lits cT1 cl' hI1 li[symmetric] uint_nat[symmetric] T2_def[symmetric]
                     set_lits_twice L2_def[symmetric]] R1 Stw(2) by simp
      have hk: "heap_w32 ?S1 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)) = word_of_int ?lk"
        using qkw by (simp add: St_def)
      have Sm: "heap_w32_update ((λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k) :=
                   UCAST(32 signed → 32) (word_of_int flit))) ∘
                (λa. a(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) :=
                   a (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))))) ?S1 = T2"
        using hk unfolding T2_def T1_def by (simp add: ucast_woi fl cong: lifted_globals.fold_congs)
      have tyT2: "heap_typing T2 = heap_typing u2" using R1 R2 tyS1 by simp
      have stT2: "sstep u2 p (ptr_span vp) T2 ∧ (∀a∈ptr_span vp. heap_typing T2 a = heap_typing u2 a)"
        using lstep_trans[OF stS1 _ bcp_sstep_trans[OF R1[THEN conjunct2, THEN conjunct1] R2[THEN conjunct2, THEN conjunct1]] loc]
          tyS1 by simp
      have repT2: "solver_rep T2 p ((set_lits c2 r L2)⦇wl := (cst.wl (set_lits c2 r L2))[x := (Ph, False)]⦈)"
        using R2 by (simp add: set_lits_wl)
      have wdT2: "wdata T2 (swl p) = lsts" using R1 R2 wd by (simp add: St_def wdata_ptr)
      have eT2: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C T2 (entp lsts x)) = E"
        using R1 R2 pp by (simp add: St_def pphys_def)
      have ppT2: "pphys T2 p lsts E x (set_lits c2 r L2) Ph" unfolding pphys_def using repT2 wdT2 eT2 x2 by simp
      let ?y = "lit_neg ?lk"
      have vy: "valid_lit (nv c2) ?y" using vk by simp
      have yidx: "nat ?y < 2 * nv c2" "int (nat ?y) = ?y" using valid_lit_neg_idx[OF vk] by simp_all
      have y0: "0 ≤ ?y" "?y < 2147483648" using yidx nvb by linarith+
      have y0': "?y < 2 ^ 31" using y0(2) by simp
      have lwl2: "length (cst.wl (set_lits c2 r L2)) = 2 * nv c2" using lwl by simp
      have rng: "¬ (MsWatchListVec_C.size_C (watches_C (heap_MsSolver_C T2 p)) ≤ SCAST(32 signed → 64) (word_of_int ?y))"
        using wl_range_test[OF repT2 y0(1) y0'] yidx lwl2 unfolding wlv_solver by simp
      have vT2: "IS_VALID(MsSolver_C) T2 p" by (rule solver_rep_valid[OF repT2])
      have FAIL: "solver_fail' p ∙ T2 ⦃λr u. sstep u2 p (ptr_span vp) u ∧ (∀a∈ptr_span vp. heap_typing u a = heap_typing u2 a) ∧
                    (∃cs'. solver_rep u p cs') ∧ r = Result 0 ∧ Dead u p⦄"
        by (rule fail_local[OF repT2 stT2[THEN conjunct1] stT2[THEN conjunct2] loc]) simp
      have eqv: "ms_lbool_equal' (heap_MsLbool_C (St ?v') vp) (MsLbool_C 1) = (if lit_neg ?lk ∈ set (trail c2) then 1 else 0)"
        using L_VAL(2)[OF W(1) W(2) vk] by (simp add: Stw(3) ms_lbool_equal'_spec false_lit_def)
      have hS: "sint (heap_w32 (St w) (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))) = ?lk" for w
        using qk(2) by (simp add: Stw(1))
      have ks: "unat (k + 1) = Suc (unat k)"
        using pg_unat_suc[of k "MsIntVec_C.size_C (heap_MsIntVec_C u2 (lits_of clause))"] klt LR(4) cl' by simp
      have L2e: "L2 = ?L[Suc 0 := ?lk, unat k := ?L ! Suc 0]" using l1 by (simp add: L2_def L1_def)
      have yxg: "?y ≠ l ⟹ nat ?y ≠ x"
      proof -
        assume ny: "?y ≠ l"
        have vl: "valid_lit (nv c2) l" using v1 l1 by (metis valid_lit_neg)
        show ?thesis using ny yidx(2) valid_lit_idx(2)[OF vl] xl by metis
      qed
      have Pre: "?y ≠ l ⟹
          IS_VALID(MsWatchList_C) T2 (lsts +⇩p ?y) ∧
          (ms_watcher_vec_push' (PTR(MsWatcherVec_C) &(lsts +⇩p ?y→[''entries_C''])) watcher ∙ T2 ⦃λres t.
            (res = Result 1 ∧ pphys t p lsts E x ((set_lits c2 r L2)⦇wl := wl_push (nat ?y) (r, ?L ! 0) (cst.wl (set_lits c2 r L2))⦈) Ph ∧
               sstep u2 p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs')) ∨
            (res = Result 0 ∧ t = T2)⦄)"
      proof -
        assume ny: "?y ≠ l"
        have yx: "nat ?y ≠ x" by (rule yxg[OF ny])
        have yl: "nat ?y < length (cst.wl (set_lits c2 r L2))" using yidx lwl2 by simp
        have v0: "valid_lit (nv c2) (?L ! 0)" using bspec[OF vls nth_mem[of 0 ?L]] len2 by fastforce
        have w0: "wrange [(r, ?L ! 0)]" using valid_lit_idx[OF v0] v0 nvb by (auto simp: valid_lit_def wrange_def)
        note PU = pphys_push[OF ppT2 yl yx w0, unfolded yidx(2) wt[symmetric]]
        have v: "IS_VALID(MsWatchList_C) T2 (lsts +⇩p ?y)"
          using wl_read(1)[OF repT2, of "nat ?y"] yl wdT2 yidx(2) by simp
        show ?thesis
          apply (rule conjI[OF v])
          apply (rule runs_to_weaken[OF PU])
          subgoal for res t
            using lstep_trans[OF stT2[THEN conjunct1] stT2[THEN conjunct2] _ loc, of t] by (auto simp: pphys_def)
          done
      qed
      show ?thesis
        unfolding a t prod.case
        apply runs_to_vcg
        subgoal using qk(1) stv[of v] by simp
        apply (simp only: Stw(1) qk(2))
        apply (rule runs_to_weaken[OF V])
        apply (erule conjE)
        apply hypsubst
        apply simp
        apply runs_to_vcg
        apply (all ‹(solves ‹rule notE[OF qne], assumption›)?›)
        apply (simp_all only: hS xor1_lit_neg Sm eqv)
        subgoal using vv stv[of ?v'] by simp
        subgoal using q1v stv[of ?v'] by simp
        subgoal using q1v stv[of ?v'] by simp
        subgoal by (rule solver_rep_valid[OF repS1])
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule solver_rep_valid[OF repS1])
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal premises H using Pre[OF H(3)[unfolded lp]] tyT2 stv[of ?v'] by simp
        subgoal premises H
          apply (rule runs_to_weaken[OF Pre[THEN conjunct2, OF H(3)[unfolded lp]]])
          apply (elim disjE conjE)
          apply (simp_all add: I_def)
          subgoal
            apply (rule exI[of _ "unat k"])
            using H(1) yxg[OF H(3)[unfolded lp]] k2 klt by (simp add: L2e split: if_splits)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF FAIL])
          apply simp
          done
        subgoal using LR(1) cl' stv[of ?v'] by simp
        subgoal premises H
        proof -
          have tr: "lit_neg ?lk ∈ set (trail c2)" using H(1) by (simp split: if_splits)
          have "∀k'. 2 ≤ k' ∧ k' < Suc (unat k) ⟶ lit_neg (?L ! k') ∈ set (trail c2)"
            using kf tr less_Suc_eq by auto
          then show ?thesis unfolding I_def using mv k2 klt ks by auto
        qed
        subgoal using ks klt by simp
        done
    qed
    subgoal premises P for a t
    proof -
      obtain k mv where a: "a = (k, mv)" by (cases a)
      obtain v where t: "t = St v" and mv: "mv = 0" and kl: "unat k ≤ length ?L"
        and kf: "∀k'. 2 ≤ k' ∧ k' < unat k ⟶ lit_neg (?L ! k') ∈ set (trail c2)"
        using P(1) a unfolding I_def by auto
      have kge: "length ?L ≤ unat k" using P(2) a t LR(4) Stw by (simp add: lits_heap word_less_nat_alt)
      have all: "∀k'. 2 ≤ k' ∧ k' < length ?L ⟶ lit_neg (?L ! k') ∈ set (trail c2)" using kf kge by auto
      show ?thesis using stv[of v] ppv[of v] all unfolding a t mv by auto
    qed
    subgoal premises P for e t
      using P by (cases e) (auto simp: I_def)
    subgoal by simp
    subgoal using len2 St0[symmetric] by (auto simp: I_def)
    done
qed


text ‹‹ms_solver_unchecked_enqueue'_spec_w2› (Assign2.thy) with a frame for a
  watcher vector ‹q› of the solver footprint and the watch-list vector.›
lemma pg_uenq_spec_w2:
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and aw: "arena_wf' (ar cs)" and d: "dl cs < 2^31" and q: "ptr_span q ⊆ sfp s p"
  shows "ms_solver_unchecked_enqueue' p l r ∙ s ⦃λres t. sstep s p {} t ∧
     (if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r) ∧
         heap_MsWatcherVec_C t q = heap_MsWatcherVec_C s q ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)
      else res = Result 0 ∧ Dead t p)⦄"
proof -
  let ?R = "λres t. if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r) ∧
         heap_MsWatcherVec_C t q = heap_MsWatcherVec_C s q ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)
                     else res = Result 0 ∧ Dead t p"
  have sw: "ptr_span (swl p) ⊆ sfp s p" using span_sfp[of p s] pg_swl_span[of p] by blast
  show ?thesis
    unfolding uenq_fold
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises A for d ptr vs
    proof -
      have dj0: "ptr_span ptr ∩ sfp s p = {}"
        using solver_rep_stack_disj[OF rep] stack_alloc_facts(2)[OF A(1)] by blast
      have Rst: "?R res t'" if "?R res t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t t'"
        for res :: "(unit, 8 word) exception_or_result" and t t'
      proof -
        have "heap_MsWatcherVec_C t' q = heap_MsWatcherVec_C t q"
          by (rule heap_MsWatcherVec_C_lframe'[OF that(3)]) (use q dj0 in blast)
        moreover have "heap_MsWatchListVec_C t' (swl p) = heap_MsWatchListVec_C t (swl p)"
          by (rule heap_MsWatchListVec_C_lframe[OF that(3)]) (use sw dj0 in blast)
        ultimately show ?thesis
          using that solver_rep_frame[of t p _ "ptr_span ptr" t'] Dead_frame[of t p "ptr_span ptr" t']
          by (auto split: if_splits)
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF pg_lbool_wrap[OF rep A(1), where R="?R" and Y="{}"]])
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" by (rule P)
          have v1: "IS_VALID(MsLbool_C) s1 ptr" by (rule P)
          have loc: "sloc s1 p (ptr_span ptr)" by (rule P)
          have fr1: "lframe (ptr_span ptr) s s1" by (rule P)
          have dj1: "ptr_span ptr ∩ sfp s1 p = {}" using loc by (auto simp: sloc_def)
          have F1: "heap_MsWatcherVec_C s1 q = heap_MsWatcherVec_C s q"
            by (rule heap_MsWatcherVec_C_lframe'[OF fr1]) (use q dj0 in blast)
          have F2: "heap_MsWatchListVec_C s1 (swl p) = heap_MsWatchListVec_C s (swl p)"
            by (rule heap_MsWatchListVec_C_lframe[OF fr1]) (use sw dj0 in blast)
          have out: "¬ failed cs ⟹ 0 ≤ lit_of l ⟹ lit_var (lit_of l) < nv cs ⟹ IS_VALID(MsLbool_C) s1 ptr"
            using v1 by simp
          note val = ms_solver_value'_spec[OF r1 out]
          show ?thesis
          proof (cases "failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l)")
            case True
            have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
              by (rule runs_to_weaken[OF val]) (use True in ‹auto split: if_splits›)
            have nok: "¬ uenq_ok cs l r" using True by (auto simp: uenq_ok_def)
            show ?thesis
              supply runs_to_weaken[OF vs, runs_to_vcg]
              apply runs_to_vcg
              apply simp_all
              apply (rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])
              using nok by simp_all
          next
            case False
            let ?v0 = "lit_value (ass cs) (lit_of l)"
            let ?s2 = "heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) s1"
            have nn: "0 ≤ lit_of l" "¬ failed cs" "lit_var (lit_of l) < nv cs" using False by auto
            have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 1 ∧ t = ?s2⦄"
              by (rule runs_to_weaken[OF val]) (use nn in ‹auto split: if_splits›)
            note w = lbool_cell_write[OF r1 dj1, of "MsLbool_C ?v0"]
            have r2: "solver_rep ?s2 p cs" and st2: "sstep s1 p (ptr_span ptr) ?s2"
              and ty2: "∀x∈ptr_span ptr. heap_typing ?s2 x = heap_typing s1 x" using w by simp_all
            have F3: "heap_MsWatcherVec_C ?s2 = heap_MsWatcherVec_C s1" "heap_MsWatchListVec_C ?s2 (swl p) = heap_MsWatchListVec_C s1 (swl p)"
              by simp_all
            have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s1 (ivp p ITrail))) = length (trail cs)"
              using int.rep_len[OF solver_rep_ivec_rep[OF r1, of ITrail, THEN conjunct1]] by simp
            have tcp: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s1 (ivp p ITrail))) = tcap cs"
              by (rule solver_rep_tcap[OF r1])
            have cap: "(MsIntVec_C.capacity_C (heap_MsIntVec_C s1 (ivp p ITrail)) ≤
                        MsIntVec_C.size_C (heap_MsIntVec_C s1 (ivp p ITrail))) ⟷ tcap cs ≤ length (trail cs)"
              using tl tcp by (simp add: word_le_nat_alt)
            note cap' = cap[unfolded ivname.simps]
            have ag: "ms_arena_get_const' (sar p) r ?s2 =
                        Some (if r ∈ arefs (ar cs) then cpt ?s2 (sar p) (ar cs) r else NULL)"
              by (rule ms_arena_get_const'_spec_w2[OF solver_rep_arena[OF r2] aw])
            have cn: "r ∈ arefs (ar cs) ⟹ cpt ?s2 (sar p) (ar cs) r ≠ NULL" by (rule solver_cpt_nn_w2[OF r2 aw])
            obtain c where ag': "ms_arena_get_const' (sar p) r ?s2 = Some c" and cnl: "(c = NULL) = (r ∉ arefs (ar cs))"
              using ag cn by (cases "r ∈ arefs (ar cs)") auto
            have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 2) = (if lbool_eq ?v0 2 then 1 else 0)"
              by (simp add: ms_lbool_equal'_spec)
            show ?thesis
              supply runs_to_weaken[OF vs, runs_to_vcg]
              apply runs_to_vcg
              using solver_rep_valid[OF r1] apply (simp_all add: cap' ag' cnl eqv)
              apply (all ‹(rule exI[of _ c], simp add: cnl, (intro conjI impI)?)?›)
              apply (all ‹(rule runs_to_weaken[OF fail_local[OF r2 st2 ty2 loc, where R="λr u. r = Result 0 ∧ Dead u p"]])?›)
              apply (all ‹(rule runs_to_weaken[OF pg_uenq_wr_spec[OF r2 nn(1) nn(3) lr ll _ d]])?›)
              using lstep_trans[OF st2 ty2 _ loc] nn F1 F2 F3 by (auto simp: uenq_ok_def cref_undef_def cap')
          qed
        qed
        subgoal by (erule (2) Rst)
        subgoal by (simp split: if_splits)
        done
    qed
    done
qed



section ‹The inner-loop invariant›

text ‹‹spinv c0 Q pl p lsts E en u (cfl, i, j)›: the heap represents a state ‹c›
  with the watch list of ‹pl› held physically as ‹Ph› (‹entries›, of size
  ‹end›); either no conflict was found (‹cfl› undefined) and ‹SPI› holds for the
  kept prefix ‹Ph[0..j)› and the pending suffix ‹Ph[i..end)›, or the conflict
  clause ‹cfl› was found, ‹i = end›, the state is in conflict mode and the
  logical list is the kept prefix.›
definition spinv :: "cst ⇒ nat ⇒ lit ⇒ MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒
    lifted_globals ⇒ 32 word × 64 word × 64 word ⇒ bool" where
  "spinv c0 Q pl p lsts E en u v ⟷ (case v of (cfl, i, j) ⇒ ∃c Ph.
     pphys u p lsts E (nat pl) c Ph ∧ length Ph = unat en ∧ unat j ≤ unat i ∧ unat i ≤ unat en ∧ sprel2 c0 c ∧
     ((cfl = 0xFFFFFFFF ∧ qh c = Q ∧ SPI c pl (take (unat j) Ph) (drop (unat i) Ph)) ∨
      (i = en ∧ (∃qc. SCM c cfl qc) ∧ cst.wl c ! nat pl = (take (unat j) Ph, False))))"


lemma spinv_frame:
  assumes "spinv c0 Q pl p lsts E en u v" and "lframe A u t" and "A ∩ sfp u p = {}"
  shows "spinv c0 Q pl p lsts E en t v"
proof -
  obtain cfl i j where v: "v = (cfl, i, j)" by (cases v)
  obtain c Ph where pp: "pphys u p lsts E (nat pl) c Ph" and R: "length Ph = unat en ∧ unat j ≤ unat i ∧ unat i ≤ unat en ∧ sprel2 c0 c ∧
     ((cfl = 0xFFFFFFFF ∧ qh c = Q ∧ SPI c pl (take (unat j) Ph) (drop (unat i) Ph)) ∨
      (i = en ∧ (∃qc. SCM c cfl qc) ∧ cst.wl c ! nat pl = (take (unat j) Ph, False)))"
    using assms(1) unfolding spinv_def v by blast
  show ?thesis unfolding spinv_def v prod.case using pphys_frame[OF pp assms(2,3)] R by blast
qed

lemma spinv_moved:
  assumes pp: "pphys t p lsts E x ((set_lits c r ((clits c r)[1 := clits c r ! k, k := clits c r ! 1]))⦇wl :=
                 wl_push (nat (lit_neg (clits c r ! k))) (r, clits c r ! 0) (cst.wl c)⦈) Ph"
    and k: "2 ≤ k" "k < length (clits c r)" "lit_neg (clits c r ! k) ∉ set (trail c)" "nat (lit_neg (clits c r ! k)) ≠ x"
    and pi: "SPI c pl (take (unat j) Ph) (drop i0 Ph)" and i0: "i0 < length Ph" "unat i = Suc i0" "unat j ≤ i0"
    and en: "length Ph = unat en" and w: "wref (Ph ! i0) = r" and l1: "clits c r ! 1 = lit_neg pl"
    and nt: "clits c r ! 0 ∉ set (trail c)" and xl: "x = nat pl"
    and cf: "cfl = 0xFFFFFFFF" and pr: "sprel2 c0 c" and qq: "qh c = Q"
  shows "spinv c0 Q pl p lsts E en t (cfl, i, j)"
proof -
  let ?K = "take (unat j) Ph" and ?P = "drop (Suc i0) Ph" and ?L = "clits c r"
  let ?L' = "?L[1 := ?L ! k, k := ?L ! 1]" and ?y = "nat (lit_neg (?L ! k))"
  have dr: "drop i0 Ph = Ph ! i0 # ?P" using i0 by (simp add: Cons_nth_drop_Suc)
  have pi': "SPI c pl ?K (Ph ! i0 # ?P)" using pi dr by simp
  note SM = step_move_s[OF pi', unfolded w, OF l1 nt k(1) k(2) k(3)]
  note F = SPI_facts[OF pi']
  have m7: "m7v (SD R c)" and okc: "ok c" using pi by (simp_all add: SPI_def PIv_def)
  note W = m7sD[OF m7]
  have x: "x < length (cst.wl c)" using pp by (simp add: pphys_def)
  have yx: "?y ≠ x" by (rule k(4))
  have mv: "move_eff c pl ?K ?P r k = (set_lits c r ?L')⦇wl := wl_push ?y (r, ?L ! 0) ((cst.wl c)[x := (?K @ ?P, False)])⦈"
    unfolding move_eff_def Let_def xl by simp
  have pm: "pphys t p lsts E x (move_eff c pl ?K ?P r k) Ph"
  proof -
    have "pphys t p lsts E x (move_eff c pl ?K ?P r k) Ph =
          pphys t p lsts E x ((set_lits c r ?L')⦇wl := wl_push ?y (r, ?L ! 0) (cst.wl c)⦈) Ph"
      unfolding mv by (rule pphys_cong2) (use wl_push_upd[OF yx] in simp_all)
    then show ?thesis using pp by simp
  qed
  have ms: "mset ?L' = mset ?L" using mset_swap[of k ?L 1] k(2) sW5_clause(1)[OF W(6) F(8)[unfolded w]] by simp
  have pr2: "sprel2 c0 (move_eff c pl ?K ?P r k)"
    unfolding mv by (rule sprel2_trans[OF pr sprel2_trans[OF sprel2_perm[OF SPI_SW5[OF pi'] okc F(8)[unfolded w] ms] sprel2_wl]])
  have qm: "qh (move_eff c pl ?K ?P r k) = Q" using qq by (simp add: move_eff_def Let_def)
  have dP: "drop (unat i) Ph = ?P" using i0 by simp
  have ji: "unat j ≤ unat i" "unat i ≤ unat en" using i0 en by simp_all
  show ?thesis unfolding spinv_def prod.case
    by (intro exI[of _ "move_eff c pl ?K ?P r k"] exI[of _ Ph]) (use pm[unfolded xl] en ji pr2 qm SM(3) dP cf in simp)
qed



lemma pg_atail_spec_s:
  assumes pp: "pphys t1 p lsts E x c Ph" and pi: "SPI c pl (take (unat j) Ph) (drop i0 Ph)"
    and i0: "i0 < length Ph" "unat i = Suc i0" "unat j ≤ i0" and en: "length Ph = unat en"
    and w: "wref (Ph ! i0) = r" and l1: "clits c r ! 1 = lit_neg pl" and nt: "clits c r ! 0 ∉ set (trail c)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits c r) ⟶ lit_neg (clits c r ! k) ∈ set (trail c)"
    and xl: "x = nat pl" and fi: "lit_of first = clits c r ! 0" and wt: "watcher = wenc (r, clits c r ! 0)"
    and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) t1 vp"
    and st: "sstep u0 p (ptr_span vp) t1" "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u0 a"
    and loc: "sloc u0 p (ptr_span vp)" and pr: "sprel2 c0 c" and qq: "qh c = Q"
  shows "pg_atail p E en cfl i j r first watcher vp ∙ t1 ⦃λres t. sstep u0 p (ptr_span vp) t ∧
     (∀a∈ptr_span vp. heap_typing t a = heap_typing u0 a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i ≤ unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  let ?L = "clits c r" and ?K = "take (unat j) Ph" and ?P = "drop (Suc i0) Ph"
  let ?w' = "(r, clits c r ! 0)"
  have dr: "drop i0 Ph = Ph ! i0 # ?P" using i0 by (simp add: Cons_nth_drop_Suc)
  have pi': "SPI c pl ?K (Ph ! i0 # ?P)" using pi dr by simp
  note F = SPI_facts[OF pi', unfolded w]
  have m7: "m7v (SD R c)" and okc: "ok c" using pi by (simp_all add: SPI_def PIv_def)
  note W = m7sD[OF m7]
  have len2: "2 ≤ length ?L" by (rule sW5_clause(1)[OF W(6) F(8)])
  have vls: "∀l∈set ?L. valid_lit (nv c) l" by (rule sW5_clause(3)[OF W(6) F(8)])
  have v0: "valid_lit (nv c) (?L ! 0)" using bspec[OF vls nth_mem[of 0 ?L]] len2 by fastforce
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have wr: "wrange [?w']" using valid_lit_idx[OF v0] v0 nvb by (auto simp: valid_lit_def wrange_def)
  have jl: "unat j < length Ph" using i0 by simp
  have ji: "unat j < unat i" using i0 by simp
  have j1: "unat (j + 1) = Suc (unat j)" by (rule pg_unat_suc[OF ji])
  have xlen: "x < length (cst.wl c)" using pp by (simp add: pphys_def)
  define Ph1 where "Ph1 = Ph[unat j := ?w']"
  define t2 where "t2 = heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. wenc ?w') t1"
  have PW: "IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat j)) ∧ pphys t2 p lsts E x c Ph1 ∧ sstep t1 p {} t2"
    unfolding t2_def Ph1_def by (rule pphys_write[OF pp jl wr])
  have st2: "sstep u0 p (ptr_span vp) t2 ∧ (∀a∈ptr_span vp. heap_typing t2 a = heap_typing u0 a)"
    by (rule lstep_trans[OF st(1) st(2) PW[THEN conjunct2, THEN conjunct2] loc])
  have pp2: "pphys t2 p lsts E x c Ph1" using PW by simp
  have t2u: "heap_MsWatcher_C_map (E +⇩p uint j) (λ_. wenc ?w') t1 = t2" unfolding t2_def uint_nat by simp
  let ?cP = "c⦇wl := (cst.wl c)[x := (Ph1, False)]⦈"
  have rep2: "solver_rep t2 p ?cP" using pp2 by (simp add: pphys_def)
  have nf: "¬ failed ?cP" using W(1) by (simp add: W0_def)
  have ty2: "heap_typing t2 = heap_typing t1" by (simp add: t2_def)
  have vv2: "IS_VALID(MsLbool_C) t2 vp" using vv ty2 by simp
  note V = pg_value[OF rep2 nf _ vv2, of first, unfolded fi]
  define t3 where "t3 = heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (?L ! 0)))) t2"
  have Vv: "ms_solver_value' p first vp ∙ t2 ⦃λr t. r = Result 1 ∧ t = t3⦄"
    using V v0 by (simp add: t3_def)
  have dj2: "ptr_span vp ∩ sfp t2 p = {}" using sstep_out_sfp[OF st2[THEN conjunct1] loc] by blast
  have lf3: "lframe (ptr_span vp) t2 t3"
    unfolding t3_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have rf3: "solver_rep t3 p ?cP ∧ sfp t3 p = sfp t2 p" by (rule solver_rep_frame[OF rep2 lf3 dj2])
  have pp3: "pphys t3 p lsts E x c Ph1" by (rule pphys_frame[OF pp2 lf3 dj2])
  have ty3: "heap_typing t3 = heap_typing t2" by (simp add: t3_def)
  have st3: "sstep u0 p (ptr_span vp) t3 ∧ (∀a∈ptr_span vp. heap_typing t3 a = heap_typing u0 a)"
    using pg_sstep_lframe[OF st2[THEN conjunct1] lf3 rf3[THEN conjunct2]] st2 ty3 by simp
  have vv3: "IS_VALID(MsLbool_C) t3 vp" using vv2 ty3 by simp
  have eqv: "ms_lbool_equal' (heap_MsLbool_C t3 vp) (MsLbool_C 1) = (if lit_neg (?L ! 0) ∈ set (trail c) then 1 else 0)"
    using L_VAL(2)[OF W(1) W(2) v0] by (simp add: t3_def ms_lbool_equal'_spec false_lit_def)
  have tk: "take (Suc (unat j)) Ph1 = ?K @ [?w']" using jl by (simp add: Ph1_def take_Suc_conv_app_nth)
  have dk: "drop (unat i) Ph1 = ?P" using i0 by (simp add: Ph1_def)
  have l1': "clits c (wref (Ph ! i0)) ! 1 = lit_neg pl" using l1 w by simp
  define c1 where "c1 = keep_eff c pl ?K ?w' ?P"
  have c1w: "c1 = c⦇wl := (cst.wl c)[x := (?K @ ?w' # ?P, False)]⦈" by (simp add: c1_def keep_eff_def xl)
  have pp3c: "pphys t3 p lsts E x c1 Ph1" unfolding c1w by (subst pphys_cong) (simp_all add: pp3)
  have ie: "unat i ≤ unat en" using i0 en by simp
  have ji1: "unat (j + 1) ≤ unat i" using j1 ji by simp
  have en1: "unat en = length Ph1" using en by (simp add: Ph1_def)
  have pr1: "sprel2 c0 c1" unfolding c1w by (rule sprel2_trans[OF pr sprel2_wl])
  have pxw: "cst.wl c1 ! nat pl = (?K @ ?w' # ?P, False)" using xlen xl by (simp add: c1w)
  have CP: "spinv c0 Q pl p lsts E en t4 (r, en, j')"
    if C: "lit_neg (?L ! 0) ∈ set (trail c)" and a: "pphys t4 p lsts E x (c1⦇qh := length (trail c1)⦈) Ph'"
      "length Ph' = length Ph1" "unat j' ≤ unat en" "take (unat j') Ph' = take (unat (j + 1)) Ph1 @ drop (unat i) Ph1"
    for t4 j' Ph'
  proof -
    have cm: "SCM (c1⦇qh := length (trail c1)⦈) r (qh c - 1)"
      using step_conflict_s[OF pi' l1', unfolded w, OF C fk] by (simp add: c1_def)
    have pr2: "sprel2 c0 (c1⦇qh := length (trail c1)⦈)" by (rule sprel2_trans[OF pr1 sprel2_qh])
    have tk': "take (unat j') Ph' = ?K @ ?w' # ?P" using a(4) j1 tk dk by simp
    show ?thesis unfolding spinv_def prod.case
      by (intro exI[of _ "c1⦇qh := length (trail c1)⦈"] exI[of _ Ph'])
         (use a xl en1 pr2 cm tk' pxw in ‹auto simp: Ph1_def›)
  qed
  have rf: "∀l'∈set (tl ?L). lit_neg l' ∈ set (trail c)"
  proof
    fix l' assume "l' ∈ set (tl ?L)"
    then obtain m where m: "m < length ?L - 1" "l' = ?L ! Suc m" by (auto simp: in_set_conv_nth nth_tl)
    show "lit_neg l' ∈ set (trail c)"
    proof (cases m)
      case 0 then show ?thesis using m l1 F(5) by (simp add: lit_neg_neg)
    next
      case (Suc n) then show ?thesis using m fk by auto
    qed
  qed
  have UP: "spinv c0 Q pl p lsts E en t4 (cfl, i, j + 1)"
    if C: "lit_neg (?L ! 0) ∉ set (trail c)" and a: "solver_rep t4 p (enq ?cP (?L ! 0) r)"
      "heap_MsWatcherVec_C t4 (entp lsts x) = heap_MsWatcherVec_C t3 (entp lsts x)"
      "heap_MsWatchListVec_C t4 (swl p) = heap_MsWatchListVec_C t3 (swl p)"
    for t4
  proof -
    let ?c' = "enq c1 (?L ! 0) r"
    have ce: "?c' = (enq c (?L ! 0) r)⦇wl := (cst.wl c)[x := (?K @ ?w' # ?P, False)]⦈"
      by (simp add: c1w enq_def dl_def)
    have eqe: "enq ?cP (?L ! 0) r = ?c'⦇wl := (cst.wl ?c')[x := (Ph1, False)]⦈" by (simp add: ce c1w enq_def dl_def)
    have pp4: "pphys t4 p lsts E x ?c' Ph1"
      using a pp3 xlen eqe by (simp add: pphys_def ce)
    have pe: "sprel2 c (enq c (?L ! 0) r)"
      by (rule sprel2_enq[OF W(1) W(2) W(3) okc len2 W5v_ne_undef[OF W(6) F(8)] v0 nt C F(8) refl rf])
    have pr4: "sprel2 c0 ?c'" unfolding ce by (rule sprel2_trans[OF pr sprel2_trans[OF pe sprel2_wl]])
    have pi4: "SPI ?c' pl (take (unat (j + 1)) Ph1) (drop (unat i) Ph1)"
      using step_unit_s[OF pi' l1', unfolded w, OF nt C fk] j1 tk dk by (simp add: c1_def)
    have q4: "qh ?c' = Q" using qq by (simp add: ce c1w enq_def)
    show ?thesis unfolding spinv_def prod.case
      by (intro exI[of _ ?c'] exI[of _ Ph1]) (use pp4 xl en1 ji1 ie pr4 pi4 q4 cf in simp)
  qed
  have ST: "sstep t3 p {} t4 ⟹ sstep u0 p (ptr_span vp) t4 ∧ (∀a∈ptr_span vp. heap_typing t4 a = heap_typing u0 a)" for t4
    by (rule lstep_trans[OF st3[THEN conjunct1] st3[THEN conjunct2] _ loc])
  show ?thesis
    unfolding pg_atail_def wt
    apply runs_to_vcg
    subgoal using PW unfolding uint_nat by simp
    apply (simp only: t2u)
    apply (rule runs_to_weaken[OF Vv])
    apply (elim conjE)
    apply hypsubst
    apply (simp add: eqv)
    apply runs_to_vcg
    subgoal by (rule vv3)
    subgoal premises H
    proof -
      have C: "lit_neg (?L ! 0) ∈ set (trail c)" using H[unfolded eqv] by (simp split: if_splits)
      show ?thesis
        apply (rule runs_to_weaken[OF pg_ctail_spec[OF pp3c ji1 ie en1]])
        apply (elim exE conjE)
        subgoal for res t4 j' Ph'
          using CP[OF C, of t4 Ph' j'] ST[of t4] ie by (auto simp: pphys_def)
        done
    qed
    subgoal premises H
    proof -
      have C: "lit_neg (?L ! 0) ∉ set (trail c)" using H[unfolded eqv] by (simp split: if_splits)
      have lr: "length (rsn ?cP) = nv ?cP" "length (lvl ?cP) = nv ?cP" using W(1) by (simp_all add: W0_def)
      have aw: "arena_wf' (ar ?cP)" using sW5_arena[OF W(6)] by simp
      have d: "dl ?cP < 2^31" using W(1) by (simp add: W0_def ms_int_max_def dl_def)
      have wd3: "wdata t3 (swl p) = lsts" using pp3 by (simp add: pphys_def)
      have q: "ptr_span (entp lsts x) ⊆ sfp t3 p"
        using wl_ent_fp[OF solver_rep_wl[OF rf3[THEN conjunct1]], of x] xlen cfp_sfp[of t3 p CWl] wd3
        by (auto simp: watcher.fp_def)
      show ?thesis
        apply (rule runs_to_weaken[OF pg_uenq_spec_w2[OF rf3[THEN conjunct1] lr aw d q, of first r, unfolded fi]])
        subgoal premises H for res t4
        proof (cases "uenq_ok ?cP first r")
          case True
          then have a: "res = Result 1" "solver_rep t4 p (enq ?cP (?L ! 0) r)"
            "heap_MsWatcherVec_C t4 (entp lsts x) = heap_MsWatcherVec_C t3 (entp lsts x)"
            "heap_MsWatchListVec_C t4 (swl p) = heap_MsWatchListVec_C t3 (swl p)" using H by simp_all
          show ?thesis using UP[OF C a(2-4)] ST[of t4] H a(1,2) by auto
        next
          case False
          then have a: "res = Result 0" "Dead t4 p" using H by simp_all
          show ?thesis using ST[of t4] H a by (auto simp: Dead_def)
        qed
        done
    qed
    done
qed


lemma pg_after_spec_s:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "SPI c pl (take (unat j) Ph) (drop i0 Ph)"
    and i0: "i0 < length Ph" "unat i = Suc i0" "unat j ≤ i0" and en: "length Ph = unat en"
    and w: "wref (Ph ! i0) = r" and l1: "clits c r ! 1 = lit_neg pl" and nt: "clits c r ! 0 ∉ set (trail c)"
    and lp: "lit_of lp = pl" and xl: "x = nat pl"
    and cl: "clause = cpt u (sar p) (ar c) r" and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of clause))"
    and fl: "flit = lit_neg pl" and fi: "lit_of first = clits c r ! 0" and wt: "watcher = wenc (r, clits c r ! 0)"
    and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) u vp" and loc: "sloc u p (ptr_span vp)"
    and pr: "sprel2 c0 c" and qq: "qh c = Q"
  shows "pg_after p lsts E en lp cfl i j r literals clause flit first watcher vp ∙ u ⦃λres t.
     sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i ≤ unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have dr: "drop i0 Ph = Ph ! i0 # drop (Suc i0) Ph" using i0 by (simp add: Cons_nth_drop_Suc)
  have pi': "SPI c pl (take (unat j) Ph) (Ph ! i0 # drop (Suc i0) Ph)" using pi dr by simp
  note F = SPI_facts[OF pi', unfolded w]
  have m7: "m7v (SD R c)" using pi by (simp add: SPI_def PIv_def)
  note KL = pg_kloop_spec_s[OF pp m7 F(8) l1 lp xl cl li fl wt vv loc]
  show ?thesis
    unfolding pg_after_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF KL])
    subgoal premises H for res t1
    proof -
      have st: "sstep u p (ptr_span vp) t1" "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u a"
        and rt: "∃cs'. solver_rep t1 p cs'" using H by simp_all
      consider (A) "res = Result 0" "pphys t1 p lsts E x c Ph" "heap_typing t1 = heap_typing u"
          "∀k. 2 ≤ k ∧ k < length (clits c r) ⟶ lit_neg (clits c r ! k) ∈ set (trail c)"
        | (B) k where "res = Result 1" "2 ≤ k" "k < length (clits c r)" "lit_neg (clits c r ! k) ∉ set (trail c)"
          "nat (lit_neg (clits c r ! k)) ≠ x"
          "pphys t1 p lsts E x ((set_lits c r ((clits c r)[1 := clits c r ! k, k := clits c r ! 1]))⦇wl :=
             wl_push (nat (lit_neg (clits c r ! k))) (r, clits c r ! 0) (cst.wl c)⦈) Ph"
        | (C) "res = Exn 0" "Dead t1 p"
        using H by blast
      then show ?thesis
      proof cases
        case A
        have vv1: "IS_VALID(MsLbool_C) t1 vp" using vv A(3) by simp
        show ?thesis
          using A(1) runs_to_weaken[OF pg_atail_spec_s[OF A(2) pi i0 en w l1 nt A(4) xl fi wt cf vv1 st loc pr qq]]
          by simp
      next
        case B
        have "spinv c0 Q pl p lsts E en t1 (cfl, i, j)"
          by (rule spinv_moved[OF B(6) B(2-5) pi i0 en w l1 nt xl cf pr qq])
        then show ?thesis using B(1) st rt by simp
      next
        case C
        then show ?thesis using st rt by simp
      qed
    qed
    done
qed



lemma pg_bswap_spec_s:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "SPI c pl Kw (w # Pw)" and w: "wref w = r"
    and cl: "clause = cpt u (sar p) (ar c) r" and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of clause))"
    and fl: "flit = lit_neg pl"
  shows "pg_bswap literals flit ∙ u ⦃λres t. res = Result () ∧ sstep u p {} t ∧ heap_typing t = heap_typing u ∧
     heap_MsIntVec_C t = heap_MsIntVec_C u ∧ (∃c'. pphys t p lsts E x c' Ph ∧ SPI c' pl Kw (w # Pw) ∧
       clits c' r ! 1 = lit_neg pl ∧ sprel2 c c' ∧ qh c' = qh c ∧ trail c' = trail c ∧ cpt t (sar p) (ar c') r = clause)⦄"
proof -
  let ?L = "clits c r" and ?cP = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  note F = SPI_facts[OF pi, unfolded w]
  have m7: "m7v (SD R c)" and okc: "ok c" using pi by (simp_all add: SPI_def PIv_def)
  note W = m7sD[OF m7]
  have rep: "solver_rep u p ?cP" and xlen: "x < length (cst.wl c)" and wd: "wdata u (swl p) = lsts"
    and eE: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E" using pp by (simp_all add: pphys_def)
  have aw: "arena_wf' (ar ?cP)" using sW5_arena[OF W(6)] by simp
  have arr: "r ∈ arefs (ar ?cP)" using sW5_alive[OF W(6) F(8)] by (simp add: alive_def)
  have len2: "2 ≤ length ?L" by (rule sW5_clause(1)[OF W(6) F(8)])
  have vls: "∀l∈set ?L. valid_lit (nv c) l" by (rule sW5_clause(3)[OF W(6) F(8)])
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have rng: "- 2147483648 ≤ l ∧ l ≤ 2147483647" if "valid_lit (nv c) l" for l
    using valid_lit_idx[OF that] that nvb by (auto simp: valid_lit_def)
  have k0: "0 < length ?L" and k1: "1 < length ?L" using len2 by linarith+
  have v0: "valid_lit (nv c) (?L ! 0)" and v1: "valid_lit (nv c) (?L ! 1)"
    using bspec[OF vls nth_mem[OF k0]] bspec[OF vls nth_mem[OF k1]] by simp_all
  have vf: "valid_lit (nv c) (lit_neg pl)" using F(3) by simp
  have clP: "clits ?cP r = ?L" by (simp add: clits_def cl_def)
  have cl': "cpt u (sar p) (ar ?cP) r = clause" using cl by simp
  note LR = pg_lits_read_w2[OF rep aw arr, unfolded cl' clP, folded li]
  have h0: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) literals) = word_of_int (?L ! 0)" using LR(6)[OF k0] by simp
  have h1: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)) = word_of_int (?L ! 1)" using LR(6)[OF k1] by simp
  have q1v: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))" using LR(5)[OF k1] by simp
  have cnd: "(heap_w32 u (PTR_COERCE(32 signed word → 32 word) literals) = word_of_int flit) ⟷ ?L ! 0 = lit_neg pl"
    unfolding h0 fl using pg_woi_inj rng[OF v0] rng[OF vf] by blast
  show ?thesis
  proof (cases "?L ! 0 = lit_neg pl")
    case False
    have l1: "?L ! 1 = lit_neg pl" using F(9) False by blast
    show ?thesis unfolding pg_bswap_def
      apply runs_to_vcg
      using cnd False pp pi l1 cl by auto
  next
    case True
    define q0 where "q0 = PTR_COERCE(32 signed word → 32 word) literals"
    define q1 where "q1 = PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)"
    define L1 where "L1 = ?L[0 := ?L ! 1]"
    define L2 where "L2 = L1[1 := lit_neg pl]"
    define T1 where "T1 = heap_w32_update (λh. h(q0 := word_of_int (?L ! 1))) u"
    define T2 where "T2 = heap_w32_update (λh. h(q1 := word_of_int (lit_neg pl))) T1"
    note W1 = solver_rep_lit_write_w2[OF rep aw arr, unfolded clP, OF k0 rng[OF v1, THEN conjunct1] rng[OF v1, THEN conjunct2]]
    have R1: "solver_rep T1 p (set_lits ?cP r L1) ∧ sstep u p {} T1 ∧ wdata T1 (swl p) = wdata u (swl p) ∧
              heap_MsWatcherVec_C T1 = heap_MsWatcherVec_C u ∧ heap_MsIntVec_C T1 = heap_MsIntVec_C u ∧
              heap_typing T1 = heap_typing u"
      using W1 cl' li unfolding T1_def L1_def q0_def by simp
    have aw1: "aidx (ar (set_lits ?cP r L1)) r < length (a_slots (ar (set_lits ?cP r L1)))"
      unfolding set_lits_aidx using aidx_props_w2(1)[OF aw arr] by (simp add: set_lits_def aupd_def)
    have arr1: "r ∈ arefs (ar (set_lits ?cP r L1))" using set_lits_props_w2(1)[OF aw arr] arr by simp
    have cl1: "clits (set_lits ?cP r L1) r = L1" using set_lits_props_w2(3)[OF aw arr arr] by simp
    have kk: "1 < length L1" using k1 by (simp add: L1_def)
    have cT1: "cpt T1 (sar p) A r' = cpt u (sar p) A r'" for A r' by (simp add: T1_def)
    have hI1: "heap_MsIntVec_C T1 = heap_MsIntVec_C u" using R1 by simp
    note W2 = solver_rep_lit_write_g[OF R1[THEN conjunct1] aw1 arr1, unfolded cl1, OF kk rng[OF vf, THEN conjunct1] rng[OF vf, THEN conjunct2]]
    have R2: "solver_rep T2 p (set_lits ?cP r L2) ∧ sstep T1 p {} T2 ∧ wdata T2 (swl p) = wdata T1 (swl p) ∧
              heap_MsWatcherVec_C T2 = heap_MsWatcherVec_C T1 ∧ heap_MsIntVec_C T2 = heap_MsIntVec_C T1 ∧
              heap_typing T2 = heap_typing T1"
      using W2[unfolded cpt_set_lits cT1 cl' hI1 li[symmetric] set_lits_twice] unfolding T2_def q1_def L2_def by simp
    have sw: "L2 = swap01 ?L" using True by (simp add: L2_def L1_def swap01_def)
    note SW = step_swap_s[OF pi, unfolded w, OF True]
    let ?c' = "set_lits c r (swap01 ?L)"
    have Sm: "heap_w32_update ((λh. h(q1 := UCAST(32 signed → 32) (word_of_int flit))) ∘ (λa. a(q0 := a q1))) u = T2"
      using h1 unfolding T2_def T1_def q0_def q1_def by (simp add: ucast_woi fl cong: lifted_globals.fold_congs)
    have ppT: "pphys T2 p lsts E x ?c' Ph"
      using R1 R2 wd eE xlen unfolding pphys_def sw[symmetric] by (simp add: set_lits_wl)
    have prT: "sprel2 c ?c'" by (rule sprel2_perm[OF SPI_SW5[OF pi] okc F(8) swap01_props(1)[OF len2]])
    have stT: "sstep u p {} T2" by (rule bcp_sstep_trans[OF R1[THEN conjunct2, THEN conjunct1] R2[THEN conjunct2, THEN conjunct1]])
    have cT: "cpt T2 (sar p) (ar ?c') r = clause" using cl by (simp add: T2_def T1_def)
    show ?thesis unfolding pg_bswap_def
      apply runs_to_vcg
      subgoal by (rule q1v)
      subgoal using stT Sm unfolding q0_def q1_def by simp
      subgoal
        apply (rule exI[of _ ?c'])
        using ppT Sm SW prT cl unfolding q0_def q1_def by simp
      subgoal using cnd True by simp
      done
  qed
qed



lemma pg_bfin_spec_s:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "SPI c pl (take (unat j) Ph) (drop (unat i) Ph)"
    and il: "unat i < length Ph" and ji: "unat j ≤ unat i" and en: "length Ph = unat en"
    and w: "wref (Ph ! unat i) = r" and l1: "clits c r ! 1 = lit_neg pl"
    and bk: "lit_of blocker = wblk (Ph ! unat i)" and bt: "wblk (Ph ! unat i) ∉ set (trail c)"
    and lp: "lit_of lp = pl" and xl: "x = nat pl"
    and cl: "clause = cpt u (sar p) (ar c) r" and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of clause))"
    and fl: "flit = lit_neg pl" and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) u vp"
    and loc: "sloc u p (ptr_span vp)" and pr: "sprel2 c0 c" and qq: "qh c = Q"
  shows "pg_bfin p lsts E en lp cfl i j r literals clause flit blocker vp ∙ u ⦃λres t.
     sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  let ?L = "clits c r" and ?cP = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈" and ?w = "Ph ! unat i"
  let ?K = "take (unat j) Ph" and ?P = "drop (Suc (unat i)) Ph" and ?w' = "(r, clits c r ! 0)"
  have dr: "drop (unat i) Ph = ?w # ?P" using il by (simp add: Cons_nth_drop_Suc)
  have pi': "SPI c pl ?K (?w # ?P)" using pi dr by simp
  note F = SPI_facts[OF pi', unfolded w]
  have m7: "m7v (SD R c)" and okc: "ok c" using pi by (simp_all add: SPI_def PIv_def)
  note W = m7sD[OF m7]
  have rep: "solver_rep u p ?cP" and xlen: "x < length (cst.wl c)" using pp by (simp_all add: pphys_def)
  have aw: "arena_wf' (ar ?cP)" using sW5_arena[OF W(6)] by simp
  have arr: "r ∈ arefs (ar ?cP)" using sW5_alive[OF W(6) F(8)] by (simp add: alive_def)
  have len2: "2 ≤ length ?L" by (rule sW5_clause(1)[OF W(6) F(8)])
  have vls: "∀l∈set ?L. valid_lit (nv c) l" by (rule sW5_clause(3)[OF W(6) F(8)])
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have rng: "- 2147483648 ≤ l ∧ l ≤ 2147483647" if "valid_lit (nv c) l" for l
    using valid_lit_idx[OF that] that nvb by (auto simp: valid_lit_def)
  have k0: "0 < length ?L" and k1: "1 < length ?L" using len2 by linarith+
  have v0: "valid_lit (nv c) (?L ! 0)" using bspec[OF vls nth_mem[OF k0]] by simp
  have clP: "clits ?cP r = ?L" by (simp add: clits_def cl_def)
  have cl': "cpt u (sar p) (ar ?cP) r = clause" using cl by simp
  note LR = pg_lits_read_w2[OF rep aw arr, unfolded cl' clP, folded li]
  have h1: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)) = word_of_int flit"
    using LR(6)[OF k1] l1 fl by simp
  have q1v: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))" using LR(5)[OF k1] by simp
  have h0: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) literals)) = ?L ! 0" using LR(5)[OF k0] by simp
  have r0: "- 2147483648 ≤ ?L ! 0" "?L ! 0 ≤ 2147483647" using rng[OF v0] by simp_all
  have fi: "lit_of (ms_lit_from_int' (?L ! 0)) = ?L ! 0" by (rule ms_lit_from_int'_spec[OF r0])
  have wt: "MsWatcher_C r (ms_lit_from_int' (?L ! 0)) = wenc ?w'" by (simp add: wenc_def ms_lit_from_int'_def)
  have i1: "unat (i + 1) = Suc (unat i)" using il en by (intro pg_unat_suc) simp
  have xne: "(x_C (ms_lit_from_int' (?L ! 0)) ≠ x_C blocker) ⟷ ?L ! 0 ≠ wblk ?w" using fi bk pg_xC_eq by metis
  have nf: "¬ failed ?cP" using W(1) by (simp add: W0_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using loc by (auto simp: sloc_def)
  define t1 where "t1 = heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (?L ! 0)))) u"
  have V: "ms_solver_value' p (ms_lit_from_int' (?L ! 0)) vp ∙ u ⦃λr t. r = Result 1 ∧ t = t1⦄"
    using pg_value[OF rep nf _ vv, of "ms_lit_from_int' (?L ! 0)"] fi v0 by (simp add: t1_def)
  have lf1: "lframe (ptr_span vp) u t1"
    unfolding t1_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have C1: "solver_rep t1 p ?cP ∧ heap_typing t1 = heap_typing u ∧ sstep u p (ptr_span vp) t1"
    unfolding t1_def by (rule lbool_cell_write[OF rep dj])
  have pp1: "pphys t1 p lsts E x c Ph" by (rule pphys_frame[OF pp lf1 dj])
  have ty1: "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u a" using C1 by simp
  have loc1: "sloc t1 p (ptr_span vp)" using pg_sloc_step[OF C1[THEN conjunct2, THEN conjunct2] ty1 loc] .
  have vv1: "IS_VALID(MsLbool_C) t1 vp" using vv C1 by simp
  have eqT: "ms_lbool_equal' (heap_MsLbool_C t1 vp) (MsLbool_C 0) = (if ?L ! 0 ∈ set (trail c) then 1 else 0)"
    using L_VAL(1)[OF W(1) W(2) v0] by (simp add: t1_def ms_lbool_equal'_spec true_lit_def)
  have jen: "unat j < unat en" using ji il en by simp
  have j1: "unat (j + 1) = Suc (unat j)" by (rule pg_unat_suc[OF jen])
  have jl: "unat j < length Ph" using ji il by simp
  have v0w: "wrange [?w']" using rng[OF v0] by (simp add: wrange_def)
  define Ph1 where "Ph1 = Ph[unat j := ?w']"
  define t2 where "t2 = heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. wenc ?w') t1"
  have t2u: "heap_MsWatcher_C_map (E +⇩p uint j) (λ_. MsWatcher_C r (ms_lit_from_int' (?L ! 0))) t1 = t2"
    unfolding t2_def wt uint_nat by simp
  have PW: "IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat j)) ∧ pphys t2 p lsts E x c Ph1 ∧ sstep t1 p {} t2"
    unfolding t2_def Ph1_def by (rule pphys_write[OF pp1 jl v0w])
  have st2: "sstep u p (ptr_span vp) t2 ∧ (∀a∈ptr_span vp. heap_typing t2 a = heap_typing u a)"
    by (rule lstep_trans[OF C1[THEN conjunct2, THEN conjunct2] ty1 PW[THEN conjunct2, THEN conjunct2] loc])
  have KP: "spinv c0 Q pl p lsts E en t2 (cfl, i + 1, j + 1)" if ft: "?L ! 0 ∈ set (trail c)"
  proof -
    let ?c' = "keep_eff c pl ?K ?w' ?P"
    have cw: "?c' = c⦇wl := (cst.wl c)[x := (?K @ ?w' # ?P, False)]⦈" by (simp add: keep_eff_def xl)
    have pp2: "pphys t2 p lsts E x ?c' Ph1" unfolding cw by (subst pphys_cong) (use PW xlen in simp_all)
    have tk: "take (unat (j + 1)) Ph1 = ?K @ [?w']" using jl j1 by (simp add: Ph1_def take_Suc_conv_app_nth)
    have dk: "drop (unat (i + 1)) Ph1 = ?P" using i1 ji by (simp add: Ph1_def)
    have pi2: "SPI ?c' pl (take (unat (j + 1)) Ph1) (drop (unat (i + 1)) Ph1)"
      using step_first_true_s[OF pi', unfolded w, OF ft] tk dk by simp
    have pr2: "sprel2 c0 ?c'" unfolding cw by (rule sprel2_trans[OF pr sprel2_wl])
    have q2: "qh ?c' = Q" using qq by simp
    show ?thesis unfolding spinv_def prod.case
      by (intro exI[of _ ?c'] exI[of _ Ph1]) (use pp2 xl en ji i1 j1 il pr2 pi2 q2 cf in ‹simp add: Ph1_def›)
  qed
  have AF: "pg_after p lsts E en lp cfl (i + 1) j r literals clause flit (ms_lit_from_int' (?L ! 0))
              (MsWatcher_C r (ms_lit_from_int' (?L ! 0))) vp ∙ t1 ⦃λres t.
              sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
              (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
    if nt: "?L ! 0 ∉ set (trail c)"
  proof -
    have cl1: "clause = cpt t1 (sar p) (ar c) r" using cl by (simp add: t1_def)
    have li1: "literals = MsIntVec_C.data_C (heap_MsIntVec_C t1 (lits_of clause))" using li by (simp add: t1_def)
    show ?thesis
      apply (rule runs_to_weaken[OF pg_after_spec_s[OF pp1 pi il i1 ji en w l1 nt lp xl cl1 li1 fl fi wt cf vv1 loc1 pr qq]])
      using pg_sstep_trans_X[OF C1[THEN conjunct2, THEN conjunct2] ty1 _ loc] ty1 i1 by auto
  qed
  show ?thesis
    unfolding pg_bfin_def
    apply runs_to_vcg
    subgoal by (rule q1v)
    subgoal using h1 by simp
    apply (simp only: h0)
    apply (rule runs_to_weaken[OF V])
    apply (elim conjE)
    apply hypsubst
    apply (simp add: h1)
    apply runs_to_vcg
    subgoal using PW unfolding uint_nat by simp
    subgoal using st2 by (simp add: t2u)
    subgoal using ty1 by simp
    subgoal using PW by (auto simp: t2u pphys_def)
    subgoal premises H using KP H[unfolded xne eqT] i1 by (simp add: t2u split: if_splits)
    subgoal using i1 by simp
    subgoal premises H using AF H[unfolded xne eqT] by (simp split: if_splits)
    subgoal premises H using AF H[unfolded pg_xC_eq fi bk] bt by simp
    done
qed


lemma pg_body_spec_s:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "SPI c pl (take (unat j) Ph) (drop (unat i) Ph)"
    and il: "unat i < length Ph" and ji: "unat j ≤ unat i" and en: "length Ph = unat en"
    and bl: "blocker = blocker_C (wenc (Ph ! unat i))" and lp: "lit_of lp = pl" and xl: "x = nat pl"
    and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) u vp"
    and loc: "sloc u p (ptr_span vp)" and pr: "sprel2 c0 c" and qq: "qh c = Q"
  shows "pg_body p lsts E en lp cfl i j blocker vp ∙ u ⦃λres t.
     sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  let ?cP = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈" and ?w = "Ph ! unat i"
  let ?K = "take (unat j) Ph" and ?P = "drop (Suc (unat i)) Ph"
  let ?r = "wref (Ph ! unat i)" let ?L = "clits c (wref (Ph ! unat i))"
  have dr: "drop (unat i) Ph = ?w # ?P" using il by (simp add: Cons_nth_drop_Suc)
  have pi': "SPI c pl ?K (?w # ?P)" using pi dr by simp
  note F = SPI_facts[OF pi']
  have m7: "m7v (SD R c)" using pi by (simp add: SPI_def PIv_def)
  note W = m7sD[OF m7]
  have rep: "solver_rep u p ?cP" and xlen: "x < length (cst.wl c)" using pp by (simp_all add: pphys_def)
  have aw: "arena_wf' (ar ?cP)" using sW5_arena[OF W(6)] by simp
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have vb: "valid_lit (nv c) (wblk ?w)" using sW5_clause(3)[OF W(6) F(8)] F(10) by blast
  have rb: "- (2^31) ≤ wblk ?w" "wblk ?w < 2^31" using valid_lit_idx[OF vb] vb nvb by (auto simp: valid_lit_def)
  have lb: "lit_of blocker = wblk ?w" using sint_word_of_int_32[OF rb] by (simp add: bl wenc_def)
  have nf: "¬ failed ?cP" using W(1) by (simp add: W0_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using loc by (auto simp: sloc_def)
  define t1 where "t1 = heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (wblk ?w)))) u"
  have V: "ms_solver_value' p blocker vp ∙ u ⦃λr t. r = Result 1 ∧ t = t1⦄"
    using pg_value[OF rep nf _ vv, of blocker] lb vb by (simp add: t1_def)
  have lf1: "lframe (ptr_span vp) u t1"
    unfolding t1_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have C1: "solver_rep t1 p ?cP ∧ heap_typing t1 = heap_typing u ∧ sstep u p (ptr_span vp) t1"
    unfolding t1_def by (rule lbool_cell_write[OF rep dj])
  have rep1: "solver_rep t1 p ?cP" using C1 by simp
  have pp1: "pphys t1 p lsts E x c Ph" by (rule pphys_frame[OF pp lf1 dj])
  have ty1: "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u a" using C1 by simp
  have vv1: "IS_VALID(MsLbool_C) t1 vp" using vv C1 by simp
  have eqB: "ms_lbool_equal' (heap_MsLbool_C t1 vp) (MsLbool_C 0) = (if wblk ?w ∈ set (trail c) then 1 else 0)"
    using L_VAL(1)[OF W(1) W(2) vb] by (simp add: t1_def ms_lbool_equal'_spec true_lit_def)
  have jl: "unat j < length Ph" using ji il by simp
  have jen: "unat j < unat en" and ien: "unat i < unat en" using jl il en by simp_all
  have j1: "unat (j + 1) = Suc (unat j)" by (rule pg_unat_suc[OF jen])
  have i1: "unat (i + 1) = Suc (unat i)" by (rule pg_unat_suc[OF ien])
  define t2 where "t2 = heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. heap_MsWatcher_C t1 (E +⇩p int (unat i))) t1"
  have PC: "IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat j)) ∧ IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat i)) ∧
            pphys t2 p lsts E x c (Ph[unat j := ?w]) ∧ sstep t1 p {} t2"
    unfolding t2_def by (rule pphys_copy[OF pp1 jl il])
  have t2u: "heap_MsWatcher_C_map (E +⇩p uint j) (λ_. heap_MsWatcher_C t1 (E +⇩p uint i)) t1 = t2"
    unfolding t2_def uint_nat by simp
  have st2: "sstep u p (ptr_span vp) t2 ∧ (∀a∈ptr_span vp. heap_typing t2 a = heap_typing u a)"
    by (rule lstep_trans[OF C1[THEN conjunct2, THEN conjunct2] ty1 PC[THEN conjunct2, THEN conjunct2, THEN conjunct2] loc])
  have BP: "spinv c0 Q pl p lsts E en t2 (cfl, i + 1, j + 1)" if bt: "wblk ?w ∈ set (trail c)"
  proof -
    let ?Ph2 = "Ph[unat j := ?w]"
    have tk: "take (unat (j + 1)) ?Ph2 = ?K @ [?w]" using jl j1 by (simp add: take_Suc_conv_app_nth)
    have dk: "drop (unat (i + 1)) ?Ph2 = ?P" using i1 ji by simp
    have pi2: "SPI c pl (take (unat (j + 1)) ?Ph2) (drop (unat (i + 1)) ?Ph2)"
      using step_blocker_true_s[OF pi' bt] tk dk by simp
    show ?thesis unfolding spinv_def prod.case
      by (intro exI[of _ c] exI[of _ ?Ph2]) (use PC xl en ji i1 j1 il pr pi2 qq cf in simp)
  qed
  show ?thesis
    unfolding pg_body_fold
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF V])
    apply (elim conjE)
    apply hypsubst
    apply simp
    apply runs_to_vcg
    subgoal using PC unfolding uint_nat by simp
    subgoal using st2 by (simp add: t2u)
    subgoal using ty1 by simp
    subgoal using PC by (auto simp: t2u pphys_def)
    subgoal premises H using BP H[unfolded eqB] i1 by (simp add: t2u split: if_splits)
    subgoal using i1 by simp
    subgoal premises H
    proof -
      have nb: "wblk ?w ∉ set (trail c)" using H[unfolded eqB] by (simp split: if_splits)
      have arr: "?r ∈ arefs (ar ?cP)" using sW5_alive[OF W(6) F(8)] by (simp add: alive_def)
      have rd: "MsWatcher_C.reference_C (heap_MsWatcher_C t1 (E +⇩p uint i)) = ?r"
        using pphys_read(6)[OF pp1 il] unfolding uint_nat by (simp add: wenc_def)
      have ag: "ms_arena_get' (sar p) ?r t1 = Some (cpt t1 (sar p) (ar c) ?r)"
        using ms_arena_get'_spec_w2[OF solver_rep_arena[OF rep1] aw] arr by simp
      let ?cp = "cpt t1 (sar p) (ar c) ?r"
      have clP: "clits ?cP ?r = ?L" by (simp add: clits_def cl_def)
      have aP: "ar ?cP = ar c" by simp
      note LR = pg_lits_read_w2[OF rep1 aw arr, unfolded clP aP]
      have len2: "2 ≤ length ?L" by (rule sW5_clause(1)[OF W(6) F(8)])
      have k0: "0 < length ?L" using len2 by linarith
      have sz: "¬ MsIntVec_C.size_C (literals_C (heap_MsClause_C t1 ?cp)) < 2"
        using LR(3) LR(4) len2 by (simp add: word_less_nat_alt)
      have fl: "lit_of (ms_lit_neg' lp) = lit_neg pl" using lp by (simp add: ms_lit_neg'_spec)
      let ?lits = "MsIntVec_C.data_C (heap_MsIntVec_C t1 (lits_of ?cp))"
      have BF: "pg_bfin p lsts E en lp cfl i j ?r ?lits ?cp (lit_of (ms_lit_neg' lp)) blocker vp ∙ t1' ⦃λres t.
           sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
           (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
        if a: "sstep t1 p {} t1'" "heap_typing t1' = heap_typing t1" "heap_MsIntVec_C t1' = heap_MsIntVec_C t1"
          "pphys t1' p lsts E x c' Ph" "SPI c' pl ?K (?w # ?P)" "clits c' ?r ! 1 = lit_neg pl" "sprel2 c c'"
          "qh c' = qh c" "trail c' = trail c" "cpt t1' (sar p) (ar c') ?r = ?cp"
        for t1' c'
      proof -
        have st1: "sstep u p (ptr_span vp) t1' ∧ (∀a∈ptr_span vp. heap_typing t1' a = heap_typing u a)"
          by (rule lstep_trans[OF C1[THEN conjunct2, THEN conjunct2] ty1 a(1) loc])
        have loc1: "sloc t1' p (ptr_span vp)" by (rule pg_sloc_step[OF st1[THEN conjunct1] st1[THEN conjunct2] loc])
        have vv2: "IS_VALID(MsLbool_C) t1' vp" using vv1 a(2) by simp
        have pi1: "SPI c' pl (take (unat j) Ph) (drop (unat i) Ph)" using a(5) dr by simp
        have nb': "wblk ?w ∉ set (trail c')" using nb a(9) by simp
        have cl1: "?cp = cpt t1' (sar p) (ar c') ?r" using a(10) by simp
        have li1: "?lits = MsIntVec_C.data_C (heap_MsIntVec_C t1' (lits_of ?cp))" using a(3) by simp
        have pr1: "sprel2 c0 c'" by (rule sprel2_trans[OF pr a(7)])
        have q1: "qh c' = Q" using a(8) qq by simp
        show ?thesis
          apply (rule runs_to_weaken[OF pg_bfin_spec_s[OF a(4) pi1 il ji en refl a(6) lb nb' lp xl cl1 li1 fl cf vv2 loc1 pr1 q1]])
          using pg_sstep_trans_X[OF st1[THEN conjunct1] st1[THEN conjunct2] _ loc] st1 by auto
      qed
      show ?thesis
        apply (rule exI[of _ "cpt t1 (sar p) (ar c) ?r"])
        apply (rule conjI)
        subgoal using ag rd by simp
        apply runs_to_vcg
        subgoal by (rule LR(1))
        subgoal premises H using LR(2) H by simp
        subgoal premises H using sz H by simp
        subgoal by (rule LR(1))
        subgoal using LR(5)[OF k0] LR(3) by simp
        apply (simp only: rd LR(3))
        apply (rule runs_to_weaken[OF pg_bswap_spec_s[OF pp1 pi' refl refl refl fl]])
        apply (elim exE conjE)
        subgoal for res t1' c' using BF[of t1' c'] by simp
        done
    qed
    done
qed


subsection ‹The iteration with its local ‹value››

lemma pg_iter_spec_s:
  assumes inv: "spinv c0 Q pl p lsts E en u (cfl, i, j)" and lt: "i < en" and lp: "lit_of lp = pl"
  shows "pg_iter p lsts E en lp (cfl, i, j) ∙ u ⦃λres t. sstep u p {} t ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧
     (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  obtain c Ph where pp: "pphys u p lsts E (nat pl) c Ph" and en: "length Ph = unat en" and ji: "unat j ≤ unat i"
      and pr: "sprel2 c0 c" and md: "(cfl = 0xFFFFFFFF ∧ qh c = Q ∧ SPI c pl (take (unat j) Ph) (drop (unat i) Ph)) ∨
        (i = en ∧ (∃qc. SCM c cfl qc) ∧ cst.wl c ! nat pl = (take (unat j) Ph, False))"
    using inv unfolding spinv_def by auto
  have cf: "cfl = 0xFFFFFFFF" and qq: "qh c = Q" and pi: "SPI c pl (take (unat j) Ph) (drop (unat i) Ph)"
    using md lt by auto
  have il: "unat i < length Ph" using lt en by (simp add: word_less_nat_alt)
  let ?cP = "c⦇wl := (cst.wl c)[nat pl := (Ph, False)]⦈"
  have rep: "solver_rep u p ?cP" using pp by (simp add: pphys_def)
  note R = pphys_read[OF pp]
  have gv: "IS_VALID(MsWatcher_C) u (E +⇩p uint i)" using R(5)[OF il] unfolding uint_nat by simp
  have bv: "blocker_C (heap_MsWatcher_C u (E +⇩p uint i)) = blocker_C (wenc (Ph ! unat i))"
    using R(6)[OF il] unfolding uint_nat by simp
  let ?R = "λres t. (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧
                    (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)"
  show ?thesis
    unfolding pg_iter_def prod.case
    apply runs_to_vcg
    subgoal by (rule gv)
    apply (simp only: bv)
    apply (simp only: One_nat_def[symmetric])
    subgoal premises P1 for d ptr vs
      apply (rule runs_to_weaken[OF pg_lbool_wrap[OF rep P1(1), where Y="{}" and R="?R"]])
      subgoal premises Q1 for s1
      proof -
        have dj0: "ptr_span ptr ∩ sfp u p = {}" using Q1(2) Q1(5) by (auto simp: sloc_def)
        have pp1: "pphys s1 p lsts E (nat pl) c Ph" by (rule pphys_frame[OF pp Q1(6) dj0])
        show ?thesis
          by (rule runs_to_weaken[OF pg_body_spec_s[OF pp1 pi il ji en refl lp refl cf Q1(3) Q1(5) pr qq]]) simp
      qed
      subgoal premises H for r t
      proof -
        have "spinv c0 Q pl p lsts E en (heap_MsLbool_C.stack_ptr_release 1 ptr t) v"
          if "spinv c0 Q pl p lsts E en t v" for v
          by (rule spinv_frame[OF that H(3)]) (use H(2) in blast)
        moreover have "Dead t p ⟹ Dead (heap_MsLbool_C.stack_ptr_release 1 ptr t) p"
          using Dead_frame[OF _ H(3)] H(2) by (auto simp: Dead_def)
        ultimately show ?thesis using H(1) by auto
      qed
      subgoal by simp
      done
    done
qed


subsection ‹The inner loop›

lemma pg_inner_spec_s:
  assumes inv: "spinv c0 Q pl p lsts E en u (cfl, i, j)" and lp: "lit_of lp = pl"
  shows "whileLoop (λ(cfl, i, j) s. i < en) (pg_iter p lsts E en lp) (cfl, i, j) ∙ u ⦃λres t. sstep u p {} t ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v ∧ fst (snd v) = en) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  define I where "I = (λ(res :: (8 word option, 32 word × 64 word × 64 word) exception_or_result) t. sstep u p {} t ∧
     (∀v. res = Result v ⟶ spinv c0 Q pl p lsts E en t v) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p))"
  have ie: "unat (fst (snd v)) ≤ unat en" if "spinv c0 Q pl p lsts E en t v" for t v
    using that unfolding spinv_def by (auto split: prod.splits)
  show ?thesis
    apply (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ((cfl, i, j), t). unat en - unat i)"])
    subgoal premises P for a t
    proof -
      obtain cf i' j' where a: "a = (cf, i', j')" by (cases a)
      have it: "spinv c0 Q pl p lsts E en t (cf, i', j')" and st: "sstep u p {} t" using P(1) a unfolding I_def by auto
      have lt: "i' < en" using P(2) a by simp
      have le: "unat i' < unat en" using lt by (simp add: word_less_nat_alt)
      show ?thesis unfolding a
        apply (rule runs_to_weaken[OF pg_iter_spec_s[OF it lt lp]])
        using sstep_trans[OF st] ie le unfolding I_def by (fastforce split: prod.splits)
    qed
    subgoal premises P for a t
    proof -
      obtain cf i' j' where a: "a = (cf, i', j')" by (cases a)
      have it: "spinv c0 Q pl p lsts E en t (cf, i', j')" and st: "sstep u p {} t" using P(1) a unfolding I_def by auto
      have "¬ i' < en" using P(2) a by simp
      then have "unat i' = unat en" using ie[OF it] by (simp add: word_less_nat_alt)
      then have "i' = en" by (rule word_unat.Rep_eqD)
      then show ?thesis using it st a by simp
    qed
    subgoal premises P for e t using P unfolding I_def by simp
    subgoal by simp
    subgoal using inv unfolding I_def by simp
    done
qed


lemma pg_obody_spec_s:
  assumes rep: "solver_rep u p c" and wd: "wdata u (swl p) = lsts" and po: "SPO c"
    and q: "qh c < length (trail c)" and pr: "sprel2 c0 c"
  shows "pg_obody p lsts (0xFFFFFFFF, np) ∙ u ⦃λres t. sstep u p {} t ∧
     (∀cfl' np'. res = Result (cfl', np') ⟶ np' = np + 1 ∧ (∃c'. solver_rep t p c' ∧ wdata t (swl p) = lsts ∧
        sprel2 c0 c' ∧ ((cfl' = 0xFFFFFFFF ∧ SPO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. SCM c' cfl' qc)))) ∧
     (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have m7: "m7v (SD R c)" and okc: "ok c" using po by (simp_all add: SPO_def POv_def)
  note W = m7sD[OF m7]
  let ?l = "trail c ! qh c"
  have lt: "?l ∈ set (trail c)" using q by simp
  have vl: "valid_lit (nv c) ?l" by (rule W1_valid[OF W(2) lt])
  have xi: "nat ?l < 2 * nv c" "int (nat ?l) = ?l" using valid_lit_idx[OF vl] by simp_all
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have l0: "0 ≤ ?l" "?l < 2147483648" using xi nvb by linarith+
  have l0': "?l < 2^31" using l0 by simp
  have rl: "- 2147483648 ≤ ?l" "?l ≤ 2147483647" using l0 by simp_all
  have lf: "lit_of (ms_lit_from_int' ?l) = ?l" by (rule ms_lit_from_int'_spec[OF rl])
  have hq: "unat (qhead_C (heap_MsSolver_C u p)) = qh c"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  note TR = bcp_ivec_read[OF rep, of "qh c" ITrail, simplified, OF q]
  have uq: "uint (qhead_C (heap_MsSolver_C u p)) = int (qh c)" using hq by (simp add: uint_nat)
  have hv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (qhead_C (heap_MsSolver_C u p))))"
    using TR uq by simp
  have hx: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (qhead_C (heap_MsSolver_C u p))))) = ?l"
    using TR uq by simp
  let ?x = "nat ?l"
  have nd: "∀y<2 * nv c. ¬ snd (cst.wl c ! y)" using po by (simp add: SPO_def POv_def)
  have lwl: "length (cst.wl c) = 2 * nv c" using W(1) by (simp add: W0_def)
  have xlen: "?x < length (cst.wl c)" using xi lwl by simp
  let ?Ph = "fst (cst.wl c ! ?x)"
  have wx: "cst.wl c ! ?x = (?Ph, False)" using nd xi by (metis (full_types) prod.collapse)
  let ?E = "MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C u (lsts +⇩p ?l)))"
  let ?en = "MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p ?l)))"
  have cid: "c⦇wl := (cst.wl c)[?x := (?Ph, False)]⦈ = c" using wx by simp
  have pp0: "pphys u p lsts ?E ?x c ?Ph"
    unfolding pphys_def using rep cid xlen wd xi(2) by (simp add: wl_entries_heap)
  note R0 = pphys_read[OF pp0, unfolded xi(2)]
  let ?v = "qhead_C (heap_MsSolver_C u p) + 1"
  let ?u1 = "heap_MsSolver_C_map p (λ_. qhead_C_update (λa. a + 1) (heap_MsSolver_C u p)) u"
  have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))) = length (trail c)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
  have v1: "unat ?v = Suc (qh c)" using pg_unat_suc[of "qhead_C (heap_MsSolver_C u p)" "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))"] hq tl q
    by simp
  let ?c1 = "c⦇qh := Suc (qh c)⦈"
  have PQ: "pphys ?u1 p lsts ?E ?x ?c1 ?Ph ∧ sstep u p {} ?u1"
    using pphys_qhead[OF pp0, of ?v] v1 by (simp only: pg_qhead_inc)
  have wlu1: "heap_MsWatchListVec_C ?u1 (swl p) = heap_MsWatchListVec_C u (swl p)"
    by (simp only: wlv_solver heap_MsSolver_C.read_write_same) simp
  have rng: "¬ MsWatchListVec_C.size_C (heap_MsWatchListVec_C ?u1 (swl p)) ≤ SCAST(32 signed → 64) (x_C (ms_lit_from_int' ?l))"
    using wl_range_test[OF rep l0(1) l0'] xlen unfolding wlu1 by (simp add: ms_lit_from_int'_def)
  have pi1: "SPI ?c1 ?l [] ?Ph" using SPO_SPI[OF po q] by simp
  have INV: "spinv c0 (Suc (qh c)) ?l p lsts ?E ?en ?u1 (0xFFFFFFFF, 0, 0)"
    unfolding spinv_def prod.case
    by (intro exI[of _ ?c1] exI[of _ ?Ph]) (use PQ R0(3) pi1 sprel2_trans[OF pr sprel2_qh] in simp)
  show ?thesis
    unfolding pg_obody_def prod.case
    apply runs_to_vcg
    apply (simp_all only: hx lf)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal by (rule hv)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using l0 by simp
    subgoal using rng by simp
    subgoal by (rule R0(1))
    apply (rule runs_to_weaken[OF pg_inner_spec_s[OF INV lf]])
    apply (rule conjI)
     prefer 2
    subgoal for res t using sstep_trans[OF PQ[THEN conjunct2]] by auto
    apply (intro allI impI)
    subgoal premises H for res t v
    proof -
      have st1: "sstep u p {} t" using sstep_trans[OF PQ[THEN conjunct2]] H by blast
      have Res: "res = Result v" by (rule H(4))
      obtain cfl' i' j' where v: "v = (cfl', i', j')" by (cases v)
      have iv0: "spinv c0 (Suc (qh c)) ?l p lsts ?E ?en t v ∧ fst (snd v) = ?en" using H(3) Res by blast
      from iv0 have iv: "spinv c0 (Suc (qh c)) ?l p lsts ?E ?en t (cfl', i', j')" unfolding v by (rule conjunct1)
      from iv0 have ie: "i' = ?en" unfolding v by simp
      obtain c' Ph' where pp': "pphys t p lsts ?E ?x c' Ph'" and lP: "length Ph' = unat ?en"
        and ji: "unat j' ≤ unat i'" and pr': "sprel2 c0 c'"
        and md: "(cfl' = 0xFFFFFFFF ∧ qh c' = Suc (qh c) ∧ SPI c' ?l (take (unat j') Ph') (drop (unat i') Ph')) ∨
                 (i' = ?en ∧ (∃qc. SCM c' cfl' qc) ∧ cst.wl c' ! ?x = (take (unat j') Ph', False))"
        using iv unfolding spinv_def by auto
      have nv': "nv c' = nv c" using pr' pr by (simp add: sprel2_def prel2_def prel_def)
      have dP: "drop (unat i') Ph' = []" using ie lP by simp
      have wlx: "cst.wl c' ! ?x = (take (unat j') Ph', False)"
      proof (cases "cfl' = 0xFFFFFFFF ∧ qh c' = Suc (qh c) ∧ SPI c' ?l (take (unat j') Ph') (drop (unat i') Ph')")
        case True
        then have pi': "SPI c' ?l (take (unat j') Ph') []" using dP by simp
        have "fst (cst.wl c' ! ?x) = take (unat j') Ph'" using SPI_exit(2)[OF pi'] .
        moreover have "¬ snd (cst.wl c' ! ?x)" using SPI_exit(1)[OF pi'] xi nv' by (simp add: SPO_def POv_def)
        ultimately show ?thesis by (metis (full_types) prod.collapse)
      next
        case False then show ?thesis using md by blast
      qed
      let ?cP = "c'⦇wl := (cst.wl c')[?x := (Ph', False)]⦈"
      have rP: "solver_rep t p ?cP" and xl': "?x < length (cst.wl c')" and wdt: "wdata t (swl p) = lsts"
        using pp' by (simp_all add: pphys_def)
      have xlP: "?x < length (cst.wl ?cP)" using xl' by simp
      let ?t2 = "heap_MsWatchList_C_map (lsts +⇩p ?l) (λ_. entries_C_update (MsWatcherVec_C.size_C_update (λ_. j'))
                   (heap_MsWatchList_C t (lsts +⇩p ?l))) t"
      have SW: "solver_rep ?t2 p (?cP⦇wl := (cst.wl ?cP)[?x := (take (unat j') Ph', False)]⦈) ∧
                sstep t p {} ?t2 ∧ wdata ?t2 (swl p) = lsts"
        using solver_rep_wl_size_write[OF rP xlP, of "λ_. j'"] ji ie lP xl' wdt xi(2) by simp
      have wu: "(cst.wl c')[?x := (take (unat j') Ph', False)] = cst.wl c'" using wlx by (metis list_update_id)
      have ce: "?cP⦇wl := (cst.wl ?cP)[?x := (take (unat j') Ph', False)]⦈ = c'"
        using wu by simp
      have r2: "solver_rep ?t2 p c'" and st2: "sstep t p {} ?t2" and wd2: "wdata ?t2 (swl p) = lsts"
        using SW unfolding ce by simp_all
      have post: "(cfl' = 0xFFFFFFFF ∧ SPO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. SCM c' cfl' qc)"
        using md dP SPI_exit(1)[of c' ?l "take (unat j') Ph'"] by auto
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        subgoal using pphys_read(1)[OF pp'] xi(2) by simp
        subgoal by (rule solver_rep_valid[OF rP])
        subgoal using sstep_trans[OF st1 st2] by simp
        subgoal by (rule exI[of _ c']) (use r2 wdt pr' post in simp)
        done
    qed
    done
qed




section ‹The whole function under ‹swf››

lemma pctr_W5v: "W5v (pctr n c) = W5v c"
  by (rule W5v_cong) simp_all

lemma pctr_WD: "WD (pctr n c) = WD c"
  by (rule WD_cong) simp_all

lemma pctr_m7v: "m7v (pctr n c) = m7v c"
proof -
  have "W0 (pctr n c) = W0 c" by (rule W0_cong) simp_all
  moreover have "W1 (pctr n c) = W1 c" by (rule W1_cong) simp_all
  moreover have "W2 (pctr n c) = W2 c" by (rule W2_cong) simp_all
  moreover have "W3 (pctr n c) = W3 c" by (rule W3_cong) simp_all
  moreover have "W4 (pctr n c) = W4 c" by (rule W4_cong) simp_all
  moreover have "W6 (pctr n c) = W6 c" by (rule bcp_W6_cong) simp_all
  moreover have "W8 (pctr n c) = W8 c" by (rule W8_cong) simp_all
  moreover have "W9 (pctr n c) = W9 c" by (rule bcp_W9_cong) simp_all
  moreover have "W10 (pctr n c) = W10 c" by (simp add: W10_def)
  ultimately show ?thesis using pctr_W5v[of n c] pctr_WD[of n c] by (simp add: m7v_def)
qed

lemma pctr_SPO: "SPO (pctr n c) = SPO c"
proof -
  have "SW5 R X Z (pctr n c) = SW5 R X Z c" by (rule SW5_cong) simp_all
  moreover have "POv (pctr n (SD R c)) = POv (SD R c)" using pctr_m7v pctr_wl_inv by (simp add: POv_def)
  ultimately show ?thesis by (simp add: SPO_def SW11_def SD_pctr)
qed

lemma pctr_SCM: "SCM (pctr n c) cr qc = SCM c cr qc"
proof -
  have "SW5 R X Z (pctr n c) = SW5 R X Z c" by (rule SW5_cong) simp_all
  moreover have "CMv (pctr n (SD R c)) cr qc = CMv (SD R c) cr qc"
    using pctr_m7v pctr_wl_inv by (simp add: CMv_def false_lit_def)
  ultimately show ?thesis by (simp add: SCM_def SW11_def SD_pctr)
qed

text ‹The view invariant gives back ‹SWX›: an alive watched clause is a
  database clause (‹WD›), and dummy units and zombies are alive.›
lemma m7v_SWX:
  assumes m: "m7v (SD R c)" and w: "SW5 R X Z c"
  shows "SWX (X ∪ Z) c"
  unfolding SWX_def
proof (intro allI impI ballI)
  fix x v assume x: "x < 2 * nv c" and v: "v ∈ set (fst (cst.wl c ! x))"
  show "wref v ∉ X ∪ Z"
  proof (cases "alive (ar c) (wref v)")
    case True
    then have "wref v ∈ db_refs (SD R c)" using m7vD(11)[OF m] x v by (simp add: WD_def)
    then have "wref v ∈ db_refs c" by (auto simp: db_refs_drop db_refs_def)
    then show ?thesis using w unfolding SW5_def by blast
  next
    case False
    then show ?thesis using SW5_X_alive[OF w] SW5_Z_alive[OF w] by blast
  qed
qed

lemma SPO_swf:
  assumes po: "SPO c" and q: "qh c = length (trail c)"
  shows "swf H R X Z c"
proof -
  have m: "m7v (SD R c)" and okc: "ok c" and w5: "SW5 R X Z c" and wi: "wl_inv (qh c) (SD R c)"
    and s11: "SW11 H c" using po by (simp_all add: SPO_def POv_def)
  have "wfc (SD R c)" using m7vD[OF m] wi okc by (simp add: wfc_def W7_def)
  then show ?thesis using swf_wfc m7v_SWX[OF m w5] w5 s11 by blast
qed

lemma SCM_swf_m7:
  assumes cm: "SCM c cr qc"
  shows "swf_m7 H R X Z c"
proof -
  have m: "m7v (SD R c)" and w5: "SW5 R X Z c" and s11: "SW11 H c" using cm by (simp_all add: SCM_def CMv_def)
  note W = m7sD[OF m]
  show ?thesis using W w5 s11 m7v_SWX[OF m w5] by (simp add: swf_m7_def)
qed

text ‹The result of ‹ms_solver_propagate› under ‹swf›: as ‹pg_post›
  (Propagate3.thy:340), with ‹prel2› on the base and on the view, the clause
  vectors unchanged, and the simp-phase invariants ‹SPO›/‹SCM›.›
definition spg_post :: "cst ⇒ cst ⇒ 32 word ⇒ bool" where
  "spg_post cs cs' cr ⟷ (∃c' n. sprel2 cs c' ∧ pfin_ok n c' ∧ cs' = pctr n c' ∧
     ((cr = cref_undef ∧ SPO c' ∧ qh c' = length (trail c')) ∨ (∃qc. SCM c' cr qc)))"

lemma spg_postD:
  assumes "spg_post cs cs' cr"
  shows "prel cs cs'" "prel (SD R cs) (SD R cs')"
    "(cr = cref_undef ∧ SPO cs' ∧ qh cs' = length (trail cs')) ∨ (∃qc. SCM cs' cr qc)"
    "∃n. ctr cs' = (ctr cs)⦇propagations := propagations (ctr cs) + n,
                             simpDB_props := simpDB_props (ctr cs) - int (unat n)⦈"
    "cls cs' = cls cs" "lrn cs' = lrn cs"
proof -
  obtain c' n where c: "sprel2 cs c'" "cs' = pctr n c'"
    "(cr = cref_undef ∧ SPO c' ∧ qh c' = length (trail c')) ∨ (∃qc. SCM c' cr qc)"
    using assms unfolding spg_post_def by blast
  show "prel cs cs'" using c(1,2) pctr_prel by (simp add: sprel2_def prel2_def)
  show "prel (SD R cs) (SD R cs')" using c(1,2) pctr_prel by (simp add: sprel2_def prel2_def SD_pctr)
  show "(cr = cref_undef ∧ SPO cs' ∧ qh cs' = length (trail cs')) ∨ (∃qc. SCM cs' cr qc)"
    using c(2,3) pctr_SPO pctr_SCM by simp
  show "∃n. ctr cs' = (ctr cs)⦇propagations := propagations (ctr cs) + n,
                             simpDB_props := simpDB_props (ctr cs) - int (unat n)⦈"
    using c(1,2) by (auto simp: sprel2_def prel2_def pctr_def)
  show "cls cs' = cls cs" "lrn cs' = lrn cs" using c(1,2) by (simp_all add: sprel2_def pctr_def)
qed

text ‹On a propagation fixpoint the base satisfies ‹swf› again with the same
  ‹R›, ‹X›, ‹Z›; in conflict mode it satisfies ‹swf› without W7 (as in the
  core, where ‹CM› gives ‹solver_wf_m7›).›
corollary spg_post_swf:
  assumes "spg_post cs cs' cr"
  shows "cr = cref_undef ⟹ swf H R X Z cs' ∧ qh cs' = length (trail cs')"
    "cr ≠ cref_undef ⟹ swf_m7 H R X Z cs' ∧ (∃qc. SCM cs' cr qc)"
proof -
  note D = spg_postD(3)[OF assms]
  have nu: "cr ≠ cref_undef" if "SCM cs' cr qc" for qc using SCM_ne_undef[OF that] .
  show "cr = cref_undef ⟹ swf H R X Z cs' ∧ qh cs' = length (trail cs')"
    using D SPO_swf nu by blast
  show "cr ≠ cref_undef ⟹ swf_m7 H R X Z cs' ∧ (∃qc. SCM cs' cr qc)"
    using D SCM_swf_m7 by blast
qed


text ‹The frame of ‹spg_post›: propagation changes neither the decision
  flags nor the arena references, aliveness, marks and literal multisets.›
lemma spg_post_frame:
  assumes "spg_post cs cs' cr"
  shows "dec cs' = dec cs" "arefs (ar cs') = arefs (ar cs)" "alive (ar cs') = alive (ar cs)"
    "∀r∈arefs (ar cs). mset (clits cs' r) = mset (clits cs r) ∧ c_mark (cl cs' r) = c_mark (cl cs r)"
    "∀r∈arefs (ar cs). set (clits cs' r) = set (clits cs r)"
    "a_xfield (ar cs') = a_xfield (ar cs)"
proof -
  obtain c' n where c: "sprel2 cs c'" "cs' = pctr n c'" using assms unfolding spg_post_def by blast
  have "cframe c' cs'" using c(2) by (simp add: cframe_cong pctr_def)
  then have f: "cframe cs cs'" using c(1) cframe_trans by (auto simp: sprel2_def)
  then show "dec cs' = dec cs" "arefs (ar cs') = arefs (ar cs)" "alive (ar cs') = alive (ar cs)"
    "∀r∈arefs (ar cs). mset (clits cs' r) = mset (clits cs r) ∧ c_mark (cl cs' r) = c_mark (cl cs r)"
    by (simp_all add: cframe_def)
  show "∀r∈arefs (ar cs). set (clits cs' r) = set (clits cs r)"
    using f unfolding cframe_def by (metis set_mset_mset)
  show "a_xfield (ar cs') = a_xfield (ar cs)" using f by (simp add: cframe_def)
qed

text ‹The trail part of the frame: the old trail is a prefix, old reasons
  are kept, and every new trail entry has a reason.›
lemma spg_post_tframe:
  assumes "spg_post cs cs' cr"
  shows "tframe cs cs'"
proof -
  obtain c' n where c: "sprel2 cs c'" "cs' = pctr n c'" using assms unfolding spg_post_def by blast
  have "tframe c' cs'" using c(2) by (simp add: tframe_cong pctr_def)
  then show ?thesis using c(1) tframe_trans by (auto simp: sprel2_def)
qed

text ‹Copy of ‹pg_outer_spec› (Propagate3.thy:367).›
lemma pg_outer_spec_s:
  assumes rep: "solver_rep t0 p c0" and wd: "wdata t0 (swl p) = lsts" and po: "SPO c0" and pr: "sprel2 cs c0"
  shows "whileLoop (λ(cfl, num_props) s. qhead_C (heap_MsSolver_C s p) < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C'']))))
            (pg_obody p lsts) (0xFFFFFFFF, 0) ∙ t0 ⦃λres t. sstep t0 p {} t ∧
     (∀cfl np. res = Result (cfl, np) ⟶ (∃c. solver_rep t p c ∧ sprel2 cs c ∧
         ((cfl = 0xFFFFFFFF ∧ SPO c ∧ qh c = length (trail c)) ∨ (∃qc. SCM c cfl qc)))) ∧
     (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  define I where "I = (λ(res :: (8 word option, 32 word × 64 word) exception_or_result) t. sstep t0 p {} t ∧
      (∀cfl np. res = Result (cfl, np) ⟶ (∃c. solver_rep t p c ∧ wdata t (swl p) = lsts ∧ sprel2 cs c ∧
         ((cfl = 0xFFFFFFFF ∧ SPO c) ∨ (∃qc. SCM c cfl qc)))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p))"
  define f where "f = (λ((cfl :: 32 word, np :: 64 word), t). if cfl = 0xFFFFFFFF
                         then Suc (nv cs - unat (qhead_C (heap_MsSolver_C t p))) else 0)"
  have nvp: "nv c = nv cs" if "sprel2 cs c" for c using that by (simp add: sprel2_def prel2_def prel_def)
  have rd: "unat (qhead_C (heap_MsSolver_C t p)) = qh c ∧
            unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail c)"
    if "solver_rep t p c" for t c
    using solver_rep_scalars_heap[OF that] int.rep_len[OF solver_rep_ivec_rep[OF that, of ITrail, THEN conjunct1]]
    by (simp add: scalars_fields_def)
  have cmq: "qh c = length (trail c)" and cmu: "cr ≠ 0xFFFFFFFF" if "SCM c cr qc" for c cr qc
    using SCM_qh[OF that] SCM_ne_undef[OF that] by (simp_all add: cref_undef_def)
  show ?thesis
    apply (rule runs_to_whileLoop_exn'[where I=I and R="measure f"])
    subgoal premises P for a t
    proof -
      obtain cfl np where a: "a = (cfl, np)" by (cases a)
      obtain c where rt: "solver_rep t p c" and wt: "wdata t (swl p) = lsts" and prc: "sprel2 cs c"
        and md: "(cfl = 0xFFFFFFFF ∧ SPO c) ∨ (∃qc. SCM c cfl qc)" and st: "sstep t0 p {} t"
        using P(1) a unfolding I_def by blast
      have q: "qh c < length (trail c)" using P(2) a rd[OF rt] by (simp add: word_less_nat_alt)
      have cf: "cfl = 0xFFFFFFFF" and poc: "SPO c" using md q cmq by auto
      have W1c: "W1 c" by (rule m7sD(2)[OF SPO_m7[OF poc]])
      have tn: "length (trail c) ≤ nv c" by (rule wf_trail_le_nv[OF W1c])
      have fa: "f (a, t) = Suc (nv cs - qh c)" using a cf rd[OF rt] by (simp add: f_def)
      show ?thesis
        unfolding a cf
        apply (rule runs_to_weaken[OF pg_obody_spec_s[OF rt wt poc q prc]])
        subgoal premises Q for r t'
        proof -
          have st': "sstep t0 p {} t'" by (rule sstep_trans[OF st]) (use Q in simp)
          have Ir: "I r t'" unfolding I_def prod.case
          proof (intro conjI allI impI)
            show "sstep t0 p {} t'" by (rule st')
          next
            fix cfl' np' assume rb: "r = Result (cfl', np')"
            obtain c' where rt': "solver_rep t' p c'" and wt': "wdata t' (swl p) = lsts" and prc': "sprel2 cs c'"
              and md': "(cfl' = 0xFFFFFFFF ∧ SPO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. SCM c' cfl' qc)"
              using Q rb by blast
            show "∃c. solver_rep t' p c ∧ wdata t' (swl p) = lsts ∧ sprel2 cs c ∧
                    (cfl' = 0xFFFFFFFF ∧ SPO c ∨ (∃qc. SCM c cfl' qc))"
              by (rule exI[of _ c']) (use rt' wt' prc' md' in blast)
          next
            fix e assume "r = Exn e" then show "e = 0" "Dead t' p" using Q by simp_all
          qed
          have Rr: "((b, t'), ((0xFFFFFFFF, np), t)) ∈ measure f" if rb: "r = Result b" for b
          proof -
            obtain cfl' np' where b: "b = (cfl', np')" by (cases b)
            obtain c' where rt': "solver_rep t' p c'" and prc': "sprel2 cs c'"
              and md': "(cfl' = 0xFFFFFFFF ∧ SPO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. SCM c' cfl' qc)"
              using Q rb b by blast
            have "f (b, t') < f ((0xFFFFFFFF, np), t)"
            proof (cases "cfl' = 0xFFFFFFFF ∧ SPO c' ∧ qh c' = Suc (qh c)")
              case True
              then show ?thesis using fa rd[OF rt'] b q tn nvp[OF prc] a cf by (simp add: f_def)
            next
              case False
              then obtain qc where "SCM c' cfl' qc" using md' by blast
              then show ?thesis using fa b cmu a cf by (simp add: f_def)
            qed
            then show ?thesis by simp
          qed
          show ?thesis by (intro conjI[OF Ir] allI impI) (erule Rr)
        qed
        done
    qed
    subgoal premises P for a t
    proof -
      obtain cfl np where a: "a = (cfl, np)" by (cases a)
      obtain c where rt: "solver_rep t p c" and prc: "sprel2 cs c"
        and md: "(cfl = 0xFFFFFFFF ∧ SPO c) ∨ (∃qc. SCM c cfl qc)" and st: "sstep t0 p {} t"
        using P(1) a unfolding I_def by blast
      have q: "length (trail c) ≤ qh c" using P(2) a rd[OF rt] by (simp add: word_less_nat_alt)
      have "qh c ≤ length (trail c)" if "SPO c"
        using m7sD(4)[OF SPO_m7[OF that]] by (simp add: W3_def)
      then have "(cfl = 0xFFFFFFFF ∧ SPO c ∧ qh c = length (trail c)) ∨ (∃qc. SCM c cfl qc)" using md q by auto
      then show ?thesis using rt prc st a by auto
    qed
    subgoal premises P for e t using P unfolding I_def by simp
    subgoal by simp
    subgoal unfolding I_def using rep wd pr po by auto
    done
qed

text ‹Copy of ‹ms_solver_propagate'_spec› (Propagate3.thy:461): the whole
  function under ‹swf›.  The C first cleans every dirty watch list
  (‹ms_solver_clean_all_watches›), which drops the watchers of the lazily
  removed clauses ‹R› (freed, mark 1); the loop then sees only database
  clauses.›
theorem ms_solver_propagate'_swf:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ spg_post cs cs' (heap_w32 t cf))) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c0 = "clean_all_eff cs"
  note EN = SPO_entry[OF wf okc]
  have po0: "SPO ?c0" by (rule EN(1))
  have pr0: "sprel2 cs ?c0" by (rule EN(2))
  have aw: "arena_wf' (ar cs)" by (rule swf_arena[OF wf])
  have nf: "¬ failed cs" using swfD(1)[OF wf] by (simp add: W0_def)
  show ?thesis
    unfolding pg_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_spec_w2[OF rep aw]])
    subgoal premises H for r t0
    proof -
      have r1: "r = Result 1" and rt0: "solver_rep t0 p ?c0" and st0: "sstep s p {} t0" using H nf EN(3) by simp_all
      note CF = pg_cf_step[OF st0 loc vc]
      note OUT = pg_outer_spec_s[OF rt0 refl po0 pr0]
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule solver_rep_valid[OF rt0])
        apply (rule runs_to_weaken[OF OUT])
        apply (rule conjI)
         prefer 2
        subgoal for r t using sstep_trans[OF st0, of "{}" t] sstep_mono[of s p "{}" t "ptr_span cf"] by auto
        apply (intro allI impI)
        subgoal premises Q for r t v
        proof -
          obtain cfl np where v: "v = (cfl, np)" by (cases v)
          have st: "sstep s p {} t" by (rule sstep_trans[OF st0]) (use Q in simp)
          obtain c where rt: "solver_rep t p c" and prc: "sprel2 cs c"
            and md: "(cfl = 0xFFFFFFFF ∧ SPO c ∧ qh c = length (trail c)) ∨ (∃qc. SCM c cfl qc)"
            using Q v by blast
          note CF2 = pg_cf_step[OF st loc vc]
          have pp: "pfin_ok np c ⟹ spg_post cs (pctr np c) cfl"
            unfolding spg_post_def by (intro exI[of _ c] exI[of _ np]) (use prc md in ‹simp add: cref_undef_def›)
          show ?thesis
            unfolding v prod.case
            apply (rule runs_to_weaken[OF pg_fin_spec[OF rt CF2[THEN conjunct2] CF2[THEN conjunct1]]])
            subgoal for r' t'
              using sstep_trans[OF st, of "ptr_span cf" t'] pp by (cases "pfin_ok np c") auto
            done
        qed
        done
    qed
    done
qed


end



section ‹Corollaries with the clause-database frame›

lemma spg_post_frame_all:
  "spg_post H R X Z cs cs' cr ⟹ dec cs' = dec cs ∧ arefs (ar cs') = arefs (ar cs) ∧ alive (ar cs') = alive (ar cs) ∧
     (∀r∈arefs (ar cs). mset (clits cs' r) = mset (clits cs r) ∧ c_mark (cl cs' r) = c_mark (cl cs r)) ∧
     a_xfield (ar cs') = a_xfield (ar cs)"
  using spg_post_frame(1-4,6)[of H R X Z cs cs' cr] by simp

text ‹‹ms_solver_propagate'_swf› with the frame of ‹spg_post_frame›.›
corollary ms_solver_propagate'_swf_ms:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ spg_post H R X Z cs cs' (heap_w32 t cf) ∧
         dec cs' = dec cs ∧ arefs (ar cs') = arefs (ar cs) ∧ alive (ar cs') = alive (ar cs) ∧
         (∀r∈arefs (ar cs). mset (clits cs' r) = mset (clits cs r) ∧ c_mark (cl cs' r) = c_mark (cl cs r)))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_propagate'_swf[OF assms]]) (blast dest: spg_post_frame_all)

text ‹The same with the typing of the conflict cell kept (the proof of
  ‹ms_solver_propagate'_swf› with ‹pg_fin_typ›, as in Maintain2.thy:117).›
lemma ms_solver_propagate'_swf_ty0:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ spg_post H R X Z cs cs' (heap_w32 t cf))) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c0 = "clean_all_eff cs"
  note EN = SPO_entry[OF wf okc]
  have aw: "arena_wf' (ar cs)" by (rule swf_arena[OF wf])
  have nf: "¬ failed cs" using swfD(1)[OF wf] by (simp add: W0_def)
  show ?thesis
    unfolding pg_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_spec_w2[OF rep aw]])
    subgoal premises H for r t0
    proof -
      have r1: "r = Result 1" and rt0: "solver_rep t0 p ?c0" and st0: "sstep s p {} t0" using H nf EN(3) by simp_all
      note OUT = pg_outer_spec_s[OF rt0 refl EN(1) EN(2)]
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule solver_rep_valid[OF rt0])
        apply (rule runs_to_weaken[OF OUT])
        apply (rule conjI)
         prefer 2
        subgoal for r t
          using sstep_trans[OF st0, of "{}" t] sstep_mono[of s p "{}" t "ptr_span cf"]
            BCP3.sstep_typing_out[of s p "{}" t "ptr_span cf"] loc by auto
        apply (intro allI impI)
        subgoal premises Q for r t v
        proof -
          obtain cfl np where v: "v = (cfl, np)" by (cases v)
          have st: "sstep s p {} t" by (rule sstep_trans[OF st0]) (use Q in simp)
          have tyt: "∀x∈ptr_span cf. heap_typing t x = heap_typing s x"
            by (rule BCP3.sstep_typing_out[OF st loc]) simp
          obtain c where rt: "solver_rep t p c" and prc: "sprel2 R cs c"
            and md: "(cfl = 0xFFFFFFFF ∧ SPO H R X Z c ∧ qh c = length (trail c)) ∨ (∃qc. SCM H R X Z c cfl qc)"
            using Q v by blast
          note CF2 = pg_cf_step[OF st loc vc]
          have pp: "pfin_ok np c ⟹ spg_post H R X Z cs (pctr np c) cfl"
            unfolding spg_post_def by (intro exI[of _ c] exI[of _ np]) (use prc md in ‹simp add: cref_undef_def›)
          show ?thesis
            unfolding v prod.case
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF pg_fin_typ
                      pg_fin_spec[OF rt CF2[THEN conjunct2] CF2[THEN conjunct1]]]])
            subgoal for r' t'
              using sstep_trans[OF st, of "ptr_span cf" t'] pp tyt by (cases "pfin_ok np c") auto
            done
        qed
        done
    qed
    done
qed

corollary ms_solver_propagate'_swf_ms_ty:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ spg_post H R X Z cs cs' (heap_w32 t cf) ∧
         dec cs' = dec cs ∧ arefs (ar cs') = arefs (ar cs) ∧ alive (ar cs') = alive (ar cs) ∧
         (∀r∈arefs (ar cs). mset (clits cs' r) = mset (clits cs r) ∧ c_mark (cl cs' r) = c_mark (cl cs r)))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_propagate'_swf_ty0[OF assms]]) (blast dest: spg_post_frame_all)

section ‹Pushing an input clause under ‹swf› (for simp-mode ‹add_clause›)›

text ‹‹inp_alloc_ok› (Input_Steps.thy:293) with ‹arena_wf'›.›
definition inp_alloc_ok' :: "arena_abs ⇒ arena_abs ⇒ 32 word ⇒ lit list ⇒ bool" where
  "inp_alloc_ok' A A' r Ks ⟷
     arena_wf' A' ∧ a_xfield A' = a_xfield A ∧ r ∉ arefs A ∧ arefs A' = insert r (arefs A) ∧
     (∀r'∈arefs A. aclause A' r' = aclause A r' ∧ alive A' r' = alive A r') ∧
     alive A' r ∧ c_lits (aclause A' r) = Ks ∧ ¬ c_learnt (aclause A' r) ∧ c_mark (aclause A' r) = 0 ∧
     (∀s∈set (a_slots A'). s ∈ set (a_slots A) ∨ s = a_slots A' ! aidx A' r)"

lemma inp_alloc_ok_w2: "inp_alloc_ok A A' r Ks ⟹ inp_alloc_ok' A A' r Ks"
  by (simp add: inp_alloc_ok_def inp_alloc_ok'_def arena_wf_w2)

text ‹The ‹swf› version of ‹inp_push_attach_pre› (Input_Steps.thy:345): after
  allocating and pushing an original clause ‹r› with literals ‹Ks›, the
  precondition ‹attach_spre› of ‹attach_swf› (SBCP) holds.›
theorem inp_push_attach_spre:
  assumes wf: "swf H R X Z cs" and al: "inp_alloc_ok' (ar cs) A' r Ks"
    and Ks: "2 ≤ length Ks" "distinct (map lit_var Ks)" "∀l∈set Ks. valid_lit (nv cs) l"
  shows "attach_spre H R X Z (inp_push cs A' r) r"
proof -
  note W = swfD[OF wf]
  let ?c = "inp_push cs A' r"
  have aw': "arena_wf' A'" and rn: "r ∉ arefs (ar cs)" and ar': "arefs A' = insert r (arefs (ar cs))"
    and old: "∀r'∈arefs (ar cs). aclause A' r' = aclause (ar cs) r' ∧ alive A' r' = alive (ar cs) r'"
    and ral: "alive A' r" and Kl: "c_lits (aclause A' r) = Ks" and nl: "¬ c_learnt (aclause A' r)"
    and nm: "c_mark (aclause A' r) = 0"
    and sl: "∀s∈set (a_slots A'). s ∈ set (a_slots (ar cs)) ∨ s = a_slots A' ! aidx A' r"
    using al by (simp_all add: inp_alloc_ok'_def)
  have w5: "SW5 R X Z cs" by (rule W(6))
  have aw: "arena_wf' (ar cs)" using w5 unfolding SW5_def by (elim conjE) assumption
  have nrl: "∀s∈set (a_slots (ar cs)). ¬ s_reloced s" using w5 unfolding SW5_def by (elim conjE) assumption
  have dis: "distinct (cls cs @ lrn cs)" using w5 unfolding SW5_def by (elim conjE) assumption
  have Rc: "R ⊆ set (cls cs)" using w5 unfolding SW5_def by (elim conjE) assumption
  have Ra: "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r" using w5 unfolding SW5_def by (elim conjE) assumption
  have alv: "{r. alive (ar cs) r} = db_refs (SD R cs) ∪ X ∪ Z" using w5 unfolding SW5_def by (elim conjE) assumption
  have xz: "X ∩ Z = {}" using w5 unfolding SW5_def by (elim conjE) assumption
  have xd: "X ∩ db_refs cs = {}" using w5 unfolding SW5_def by (elim conjE) assumption
  have zd: "Z ∩ db_refs cs = {}" using w5 unfolding SW5_def by (elim conjE) assumption
  have lc: "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" using w5 unfolding SW5_def by (elim conjE) assumption
  have ll: "∀r∈set (lrn cs). c_learnt (cl cs r)" using w5 unfolding SW5_def by (elim conjE) assumption
  have cc: "∀r∈db_refs (SD R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0" using w5 unfolding SW5_def by (elim conjE) assumption
  have xc: "∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0" using w5 unfolding SW5_def by (elim conjE) assumption
  have fm: "∀s∈set (a_slots (ar cs)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1" using w5 unfolding SW5_def by (elim conjE) assumption
  have dba: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs cs" for r' by (rule SW5_db_arefs[OF w5 that])
  have xa: "r' ∈ arefs (ar cs)" if "r' ∈ X ∪ Z" for r' using that alv by (auto simp: alive_def)
  have rdb: "r ∉ db_refs cs" using rn dba by blast
  have rR: "r ∉ R" using rdb Rc by (auto simp: db_refs_def)
  have rxz: "r ∉ X ∪ Z" using rn xa by blast
  have dSD: "db_refs (SD R ?c) = insert r (db_refs (SD R cs))" using rR by (auto simp: db_refs_drop db_refs_def)
  have o: "cl ?c r' = cl cs r'" "clits ?c r' = clits cs r'" "alive (ar ?c) r' = alive (ar cs) r'"
    if "r' ∈ arefs (ar cs)" for r'
    using old that by (simp_all add: cl_def clits_def)
  have cr: "clits ?c r = Ks" "¬ c_learnt (cl ?c r)" "c_mark (cl ?c r) = 0" using Kl nl nm by (simp_all add: cl_def clits_def)
  have rref: "s_ref (a_slots A' ! aidx A' r) = r" using aidx_props_w2(2)[OF aw'] ar' by simp
  have new: "¬ s_freed (a_slots A' ! aidx A' r)" "¬ s_reloced (a_slots A' ! aidx A' r)"
    "c_mark (s_cl (a_slots A' ! aidx A' r)) = 0"
    using ral nm by (simp_all add: alive_def aclause_def)
  have alv': "alive A' r' ⟷ r' = r ∨ alive (ar cs) r'" for r'
  proof (cases "r' ∈ arefs (ar cs)")
    case True then show ?thesis using old rn by auto
  next
    case False then show ?thesis using ral ar' by (auto simp: alive_def)
  qed
  have S5: "SW5 R X Z ?c" unfolding SW5_def
  proof (intro conjI)
    show "arena_wf' (ar ?c)" using aw' by simp
    show "∀s∈set (a_slots (ar ?c)). ¬ s_reloced s" using sl nrl new by auto
    show "distinct (cls ?c @ lrn ?c)" using dis rdb by (auto simp: db_refs_def)
    show "R ⊆ set (cls ?c)" using Rc by auto
    show "∀r'∈R. r' ∈ arefs (ar ?c) ∧ ¬ alive (ar ?c) r'" using Ra o ar' by auto
    show "{r'. alive (ar ?c) r'} = db_refs (SD R ?c) ∪ X ∪ Z" using alv alv' dSD by auto
    show "X ∩ Z = {}" by (rule xz)
    show "X ∩ db_refs ?c = {}" "Z ∩ db_refs ?c = {}" using xd zd rxz by auto
    show "∀r'∈set (cls ?c). ¬ c_learnt (cl ?c r')" using lc o dba cr by (auto simp: db_refs_def)
    show "∀r'∈set (lrn ?c). c_learnt (cl ?c r')" using ll o dba by (auto simp: db_refs_def)
    have "∀r'∈db_refs (SD R cs). r' ∈ arefs (ar cs)" using dba by (auto simp: db_refs_drop db_refs_def)
    then show "∀r'∈db_refs (SD R ?c). 2 ≤ length (clits ?c r') ∧ distinct (map lit_var (clits ?c r')) ∧
                     (∀l∈set (clits ?c r'). valid_lit (nv ?c) l) ∧ c_mark (cl ?c r') = 0"
      using cc o cr Ks dSD by auto
    show "∀r'∈X. length (clits ?c r') = 1 ∧ ¬ c_learnt (cl ?c r') ∧ c_mark (cl ?c r') = 0"
      using xc o xa by auto
    show "∀s∈set (a_slots (ar ?c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
      using sl fm new rref rxz by auto
  qed
  have sdc: "SD R ?c = inp_push (SD R cs) A' r" using rR by (simp add: Simp_State.drop_refs_def inp_push_def)
  have W4c: "W4 (SD R ?c)"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail (SD R ?c))"
    let ?ρ = "rsn cs ! lit_var (trail cs ! i)"
    have w: "W4_at (SD R cs) i" using W(5) i by (simp add: W4_alt)
    show "W4_at (SD R ?c) i" unfolding W4_at_def
    proof (rule conjI; intro impI)
      assume "rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i) ≠ cref_undef"
      then have a: "alive (ar cs) ?ρ" "?ρ ∈ db_refs (SD R cs)" "clits cs ?ρ ! 0 = trail cs ! i"
        "∀l'∈set (tl (clits cs ?ρ)). lit_neg l' ∈ set (take i (trail cs))"
        using w by (simp_all add: W4_at_def)
      have ra: "?ρ ∈ arefs (ar cs)" using a(1) by (simp add: alive_def)
      show "alive (ar (SD R ?c)) (rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i)) ∧
            rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i) ∈ db_refs (SD R ?c) ∧
            clits (SD R ?c) (rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i)) ! 0 = trail (SD R ?c) ! i ∧
            (∀l'∈set (tl (clits (SD R ?c) (rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i)))).
               lit_neg l' ∈ set (take i (trail (SD R ?c))))"
        using a o[OF ra] dSD by simp
    next
      assume "rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i) = cref_undef ∧ 0 < lv (SD R ?c) (lit_var (trail (SD R ?c) ! i))"
      then show "i = nat (tlim (SD R ?c) ! (lv (SD R ?c) (lit_var (trail (SD R ?c) ! i)) - 1))"
        using w by (simp add: W4_at_def lv_def)
    qed
  qed
  let ?d = "(SD R cs)⦇ar := A'⦈"
  have bd: "BD (insert r R) ?c = ?d"
  proof -
    have "filter (λx. x ∉ insert r R) (cls cs @ [r]) = filter (λx. x ∉ R) (cls cs)"
      using rdb by (auto simp: db_refs_def intro!: filter_cong)
    moreover have "filter (λx. x ∉ insert r R) (lrn cs) = lrn cs"
      using rdb SW5_R_lrn[OF w5] by (auto simp: db_refs_def filter_id_conv)
    ultimately show ?thesis by (simp add: BCP_Steps.drop_refs_def Simp_State.drop_refs_def inp_push_def)
  qed
  have c0: "clits ?d r' = clits cs r' ∧ alive (ar ?d) r' = alive (ar cs) r'" if "r' ∈ arefs (ar cs)" for r'
    using o[OF that] by (simp add: clits_def cl_def)
  have dbd: "db_refs ?d = db_refs (SD R cs)" by (simp add: db_refs_def)
  have dbsa: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs (SD R cs)" for r'
    using that dba by (auto simp: db_refs_drop db_refs_def)
  have P6: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    and Q6: "∀r∈db_refs (SD R cs). ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    and R6: "∀x<2 * nv cs. snd (cst.wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using W(7) by (simp_all add: W6_def)
  have W6c: "W6 (BD (insert r R) ?c)"
    unfolding bd W6_def
  proof (intro conjI)
    show "∀x<2 * nv ?d. ∀w∈set (fst (cst.wl ?d ! x)).
        wref w ∈ arefs (ar ?d) ∧ valid_lit (nv ?d) (wblk w) ∧
        (alive (ar ?d) (wref w) ⟶
           int x ∈ {lit_neg (clits ?d (wref w) ! 0), lit_neg (clits ?d (wref w) ! 1)} ∧
           wblk w ∈ set (clits ?d (wref w))) ∧
        (¬ alive (ar ?d) (wref w) ⟶ snd (cst.wl ?d ! x))"
    proof (intro allI impI ballI)
      fix x w assume x: "x < 2 * nv ?d" and w: "w ∈ set (fst (cst.wl ?d ! x))"
      have p: "wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
          (alive (ar cs) (wref w) ⟶
             int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
             wblk w ∈ set (clits cs (wref w))) ∧
          (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))" using P6 x w by simp
      then have e: "clits ?d (wref w) = clits cs (wref w)" "alive (ar ?d) (wref w) = alive (ar cs) (wref w)"
        using c0 by blast+
      show "wref w ∈ arefs (ar ?d) ∧ valid_lit (nv ?d) (wblk w) ∧
          (alive (ar ?d) (wref w) ⟶
             int x ∈ {lit_neg (clits ?d (wref w) ! 0), lit_neg (clits ?d (wref w) ! 1)} ∧
             wblk w ∈ set (clits ?d (wref w))) ∧
          (¬ alive (ar ?d) (wref w) ⟶ snd (cst.wl ?d ! x))"
        using p e ar' by simp
    qed
    show "∀r'∈db_refs ?d. ∀k<2. count_list (map wref (fst (cst.wl ?d ! nat (lit_neg (clits ?d r' ! k))))) r' = 1"
    proof (intro ballI allI impI)
      fix r' k assume r': "r' ∈ db_refs ?d" and k: "k < (2::nat)"
      then have "clits ?d r' = clits cs r'" using c0 dbsa dbd by blast
      then show "count_list (map wref (fst (cst.wl ?d ! nat (lit_neg (clits ?d r' ! k))))) r' = 1"
        using Q6 r' k dbd by simp
    qed
    show "∀x<2 * nv ?d. snd (cst.wl ?d ! x) ⟶ int x ∈ set (dirties ?d)" using R6 by simp
  qed
  have nw: "∀x<2 * nv ?c. ∀w∈set (fst (cst.wl ?c ! x)). wref w ≠ r" using P6 rn by fastforce
  have W10c: "W10 (BD (insert r R) ?c)"
  proof -
    have "(∑r'∈set (cls (SD R cs)). length (clits ?d r')) = (∑r'∈set (cls (SD R cs)). length (clits cs r'))"
      "(∑r'∈set (lrn (SD R cs)). length (clits ?d r')) = (∑r'∈set (lrn (SD R cs)). length (clits cs r'))"
      using c0 dbsa by (auto simp: db_refs_def intro!: sum.cong)
    then show ?thesis using W(12) unfolding bd by (simp add: W10_def)
  qed
  have "W0 ?c" using W(1) W0_cong[of ?c cs] by (simp add: inp_push_def)
  moreover have "W1 ?c" using W(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using W(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using W(4) W3_cong[of ?c cs] by simp
  moreover have "W8 ?c" using W(10) by (simp add: W8_def inp_push_def)
  moreover have "W9 ?c" using W(11) by (simp add: W9_def inp_push_def)
  moreover have "SW11 H ?c" using W(13) by (simp add: SW11_def inp_push_def)
  moreover have "SWX (X ∪ Z) ?c" using W(8) by (simp add: SWX_def)
  moreover have "r ∈ db_refs ?c" by simp
  ultimately show ?thesis using W4c S5 W6c nw W10c rR by (simp add: attach_spre_def)
qed


section ‹Conflict at the root: ‹ok := False› restores ‹swf››

lemma swf_m7_not_ok:
  assumes "swf_m7 H R X Z c"
  shows "swf H R X Z (c⦇ok := False⦈)"
proof -
  let ?c = "c⦇ok := False⦈"
  have sd: "SD R ?c = (SD R c)⦇ok := False⦈" by (simp add: Simp_State.drop_refs_def)
  have "W0 ?c = W0 c" by (rule W0_cong) simp_all
  moreover have "W1 ?c = W1 c" by (rule W1_cong) simp_all
  moreover have "W2 ?c = W2 c" by (rule W2_cong) simp_all
  moreover have "W3 ?c = W3 c" by (rule W3_cong) simp_all
  moreover have "W4 (SD R ?c) = W4 (SD R c)" unfolding sd by (rule W4_cong) simp_all
  moreover have "SW5 R X Z ?c = SW5 R X Z c" by (rule SW5_cong) simp_all
  moreover have "W6 (SD R ?c) = W6 (SD R c)" unfolding sd by (rule bcp_W6_cong) simp_all
  moreover have "SWX (X ∪ Z) ?c = SWX (X ∪ Z) c" by (simp add: SWX_def)
  moreover have "W8 ?c = W8 c" by (rule W8_cong) simp_all
  moreover have "W9 ?c = W9 c" by (rule bcp_W9_cong) simp_all
  moreover have "W10 (SD R ?c) = W10 (SD R c)" unfolding sd by (rule bcp_W10_cong) simp_all
  moreover have "SW11 H ?c = SW11 H c" by (simp add: SW11_def)
  moreover have "W7 (SD R ?c)" unfolding sd by (simp add: W7_def)
  ultimately show ?thesis using assms by (simp add: swf_m7_iff swf_m7_def)
qed

corollary SCM_not_ok_swf: "SCM H R X Z c cr qc ⟹ swf H R X Z (c⦇ok := False⦈)"
  by (rule swf_m7_not_ok[OF SCM_swf_m7])

end
