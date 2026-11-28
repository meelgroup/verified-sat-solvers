(* SIMP_PLAN finding SR3 (isabelle/SR3_DESIGN.md): the relaxed watch invariant
   used inside ms_simp_backward_subsumption, and its pure step lemmas.

   wl_invB L B Q cs is wl_inv Q cs except for exempt watches: a watch of an
   original clause of size < L (L = subsumption_lim, -1 = no limit) whose
   negation is on the trail at index >= B.  Strengthening (long branch) can
   shift such a literal into a watch position; the dummy-unit pass for
   trail!B removes every exemption with negation trail!B.
   swfB = swf with W7 replaced by W7B; bfree L B R: no small live original
   clause contains a literal falsified by trail[0..B).

   Proof device: swf_m7 H R X Z cs <-> swf H R X Z (cs(ok := False)) (W7 is
   vacuous when ok is false, no other conjunct reads ok), so every pure swf
   preservation lemma also gives swf_m7.

   Checked here: definitions, swf_swfB / swfB_exit (d), swf_m7_okF,
   wl_invB_sub / wl_invB_replace (a), wl_invB_dummy / bfree_dummy (b),
   wl_invB_trail_ext, swfB_remove, swfB_enq, swfB_rewind (interrupt-path
   C change of SR3_DESIGN.md section 3); the long branch (pure):
   swfB_strengthen_long (SR5 reason clear sr5_eff, strict detach, str_eff,
   attach); the size-2 branch: ms_simp_remove_clause'_spec_kB (removal
   under swfB) and swfB_str_freed (strengthening the freed slot, SR4).
   Open (SR3_DESIGN.md section 4): the heap specs of the long/size-2
   branches need the clause pointer to survive detach/attach (heap_MsArena_C
   frame variants of the w2 specs); the unit case and the full spec go in a
   theory importing SPropagateE (which imports this one). *)
theory Simp_Strengthen
  imports Simp_Clause
begin

section ‹Definitions›

definition small :: "int ⇒ cst ⇒ 32 word ⇒ bool" where
  "small L cs r ⟷ L = -1 ∨ int (length (clits cs r)) < L"

definition wl_invB :: "int ⇒ nat ⇒ nat ⇒ cst ⇒ bool" where
  "wl_invB L B Q cs ⟷
     (∀r∈db_refs cs. ∀k<2.
        lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧
        ¬ (r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop B (trail cs))) ⟶
        (∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))))"

definition W7B :: "int ⇒ nat ⇒ cst ⇒ bool" where
  "W7B L B cs ⟷ (ok cs ⟶ wl_invB L B (qh cs) cs)"

definition swfB :: "int ⇒ nat ⇒ 64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ bool" where
  "swfB L B H R X Z cs ⟷ swf_m7 H R X Z cs ∧ W7B L B (SD R cs)"

definition bfree :: "int ⇒ nat ⇒ 32 word set ⇒ cst ⇒ bool" where
  "bfree L B R cs ⟷
     (∀r∈set (cls cs). r ∉ R ⟶ small L cs r ⟶ (∀l∈set (clits cs r). lit_neg l ∉ set (take B (trail cs))))"

section ‹Entry and exit (SR3_DESIGN.md 2(d))›

lemma wl_inv_wl_invB: "wl_inv Q cs ⟹ wl_invB L B Q cs"
  unfolding wl_inv_def wl_invB_def by blast

lemma wl_invB_exit: "length (trail cs) ≤ B ⟹ wl_invB L B Q cs ⟷ wl_inv Q cs"
  unfolding wl_inv_def wl_invB_def by simp

lemma swf_swfB: "swf H R X Z cs ⟹ swfB L B H R X Z cs"
  unfolding swfB_def W7B_def using swf_m7_iff[of H R X Z cs] wl_inv_wl_invB
  by (simp add: W7_def)

lemma swfB_exit:
  assumes "length (trail cs) ≤ B" "swfB L B H R X Z cs"
  shows "swf H R X Z cs"
  using assms wl_invB_exit[of "SD R cs" B L] swf_m7_iff[of H R X Z cs]
  by (simp add: swfB_def W7B_def W7_def)

lemma swfB_W7: "length (trail cs) ≤ B ⟹ swfB L B H R X Z cs ⟷ swf H R X Z cs"
  using swfB_exit swf_swfB by blast

section ‹The ‹ok := False› device›

lemma okF_sel [simp]:
  "lv (cs⦇ok := b⦈) = lv cs" "dl (cs⦇ok := b⦈) = dl cs" "tlast (cs⦇ok := b⦈) = tlast cs"
  "level_at (cs⦇ok := b⦈) = level_at cs" "clits (cs⦇ok := b⦈) = clits cs" "cl (cs⦇ok := b⦈) = cl cs"
  "db_refs (cs⦇ok := b⦈) = db_refs cs" "SD R (cs⦇ok := b⦈) = (SD R cs)⦇ok := b⦈"
  by (simp_all add: lv_def dl_def tlast_def level_at_def clits_def cl_def db_refs_def
      Simp_State.drop_refs_def fun_eq_iff)

lemma okF_W:
  "W0 (cs⦇ok := b⦈) = W0 cs" "W1 (cs⦇ok := b⦈) = W1 cs" "W2 (cs⦇ok := b⦈) = W2 cs"
  "W3 (cs⦇ok := b⦈) = W3 cs" "W4 (cs⦇ok := b⦈) = W4 cs" "W6 (cs⦇ok := b⦈) = W6 cs"
  "W8 (cs⦇ok := b⦈) = W8 cs" "W9 (cs⦇ok := b⦈) = W9 cs" "W10 (cs⦇ok := b⦈) = W10 cs"
  "SW5 R X Z (cs⦇ok := b⦈) = SW5 R X Z cs" "SWX Y (cs⦇ok := b⦈) = SWX Y cs" "SW11 H (cs⦇ok := b⦈) = SW11 H cs"
  "W7 (cs⦇ok := False⦈)"
  by (simp_all add: W0_def W1_def W2_def W3_def W4_def W6_def W8_def W9_def W10_def SW5_def SWX_def SW11_def
      W7_def db_refs_drop alive_def)

lemma swf_m7_okF: "swf_m7 H R X Z cs ⟷ swf H R X Z (cs⦇ok := False⦈)"
  unfolding swf_m7_iff swf_m7_def by (simp add: okF_W)

lemma swf_m7_okF': "swf H R X Z (cs⦇ok := False⦈) ⟹ swf_m7 H R X Z cs"
  using swf_m7_okF by blast

lemma qhU_sel [simp]:
  "lv (cs⦇qh := n⦈) = lv cs" "dl (cs⦇qh := n⦈) = dl cs" "tlast (cs⦇qh := n⦈) = tlast cs"
  "level_at (cs⦇qh := n⦈) = level_at cs" "clits (cs⦇qh := n⦈) = clits cs" "cl (cs⦇qh := n⦈) = cl cs"
  "db_refs (cs⦇qh := n⦈) = db_refs cs" "SD R (cs⦇qh := n⦈) = (SD R cs)⦇qh := n⦈"
  by (simp_all add: lv_def dl_def tlast_def level_at_def clits_def cl_def db_refs_def
      Simp_State.drop_refs_def fun_eq_iff)

lemma qhU_W:
  "W0 (cs⦇qh := n⦈) = W0 cs" "W1 (cs⦇qh := n⦈) = W1 cs" "W2 (cs⦇qh := n⦈) = W2 cs"
  "W4 (cs⦇qh := n⦈) = W4 cs" "W6 (cs⦇qh := n⦈) = W6 cs"
  "W8 (cs⦇qh := n⦈) = W8 cs" "W9 (cs⦇qh := n⦈) = W9 cs" "W10 (cs⦇qh := n⦈) = W10 cs"
  "SW5 R X Z (cs⦇qh := n⦈) = SW5 R X Z cs" "SWX Y (cs⦇qh := n⦈) = SWX Y cs" "SW11 H (cs⦇qh := n⦈) = SW11 H cs"
  by (simp_all add: W0_def W1_def W2_def W4_def W6_def W8_def W9_def W10_def SW5_def SWX_def SW11_def
      db_refs_drop alive_def)

section ‹Monotonicity and frame of ‹wl_invB››

text ‹Fewer exemptions for a larger bound.›
lemma wl_invB_mono: "wl_invB L B' Q cs ⟹ B ≤ B' ⟹ wl_invB L B Q cs"
  unfolding wl_invB_def using set_drop_subset_set_drop[of B B' "trail cs"] by blast

text ‹A step that keeps the trail and the levels and only drops clauses
  from the view or changes clauses outside it.›
lemma wl_invB_sub:
  assumes w: "wl_invB L B Q cs" and t: "trail cs' = trail cs" "lv cs' = lv cs"
    and d: "∀u∈db_refs cs'. u ∈ db_refs cs ∧ clits cs' u = clits cs u ∧ (u ∈ set (cls cs) ⟶ u ∈ set (cls cs'))"
  shows "wl_invB L B Q cs'"
  unfolding wl_invB_def
proof (intro ballI allI impI)
  fix r k assume r: "r ∈ db_refs cs'" and k: "k < (2::nat)"
    and pr: "lit_neg (clits cs' r ! k) ∈ set (take Q (trail cs')) ∧
             ¬ (r ∈ set (cls cs') ∧ small L cs' r ∧ lit_neg (clits cs' r ! k) ∈ set (drop B (trail cs')))"
  have r0: "r ∈ db_refs cs" "clits cs' r = clits cs r" "r ∈ set (cls cs) ⟶ r ∈ set (cls cs')" using d r by auto
  have sm: "small L cs' r = small L cs r" using r0(2) by (simp add: small_def)
  have "lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧
        ¬ (r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop B (trail cs)))"
    using pr r0 sm t by auto
  then show "∃K∈set (clits cs' r). K ∈ set (trail cs') ∧ lv cs' (lit_var K) ≤ lv cs' (lit_var (clits cs' r ! k))"
    using w r0(1) k r0(2) t unfolding wl_invB_def by auto
qed

text ‹SR3_DESIGN.md 2(a): the strengthened clause ‹r› is small and contains
  no literal falsified by ‹trail[0..B)› (‹bfree›), so each of its watches that
  is false is exempt.›
lemma wl_invB_replace:
  assumes w: "wl_invB L B Q cs" and t: "trail cs' = trail cs" "lv cs' = lv cs"
    and d: "∀u∈db_refs cs'. u ≠ r ⟶ u ∈ db_refs cs ∧ clits cs' u = clits cs u ∧ (u ∈ set (cls cs) ⟶ u ∈ set (cls cs'))"
    and rc: "r ∈ set (cls cs')" and sm: "small L cs' r" and len: "2 ≤ length (clits cs' r)"
    and bf: "∀l∈set (clits cs' r). lit_neg l ∉ set (take B (trail cs))"
  shows "wl_invB L B Q cs'"
  unfolding wl_invB_def
proof (intro ballI allI impI)
  fix u k assume u: "u ∈ db_refs cs'" and k: "k < (2::nat)"
    and pr: "lit_neg (clits cs' u ! k) ∈ set (take Q (trail cs')) ∧
             ¬ (u ∈ set (cls cs') ∧ small L cs' u ∧ lit_neg (clits cs' u ! k) ∈ set (drop B (trail cs')))"
  show "∃K∈set (clits cs' u). K ∈ set (trail cs') ∧ lv cs' (lit_var K) ≤ lv cs' (lit_var (clits cs' u ! k))"
  proof (cases "u = r")
    case True
    have m: "clits cs' r ! k ∈ set (clits cs' r)" using len k by (intro nth_mem) simp
    have tr: "lit_neg (clits cs' r ! k) ∈ set (trail cs)" using pr True t by (auto dest: in_set_takeD)
    have "lit_neg (clits cs' r ! k) ∉ set (take B (trail cs))" using bf m by blast
    then have "lit_neg (clits cs' r ! k) ∈ set (drop B (trail cs))"
      using tr by (metis Un_iff append_take_drop_id set_append)
    then show ?thesis using pr True rc sm t by simp
  next
    case False
    note r0 = d[rule_format, OF u False]
    have sm': "small L cs' u = small L cs u" using r0 by (simp add: small_def)
    have "lit_neg (clits cs u ! k) ∈ set (take Q (trail cs)) ∧
          ¬ (u ∈ set (cls cs) ∧ small L cs u ∧ lit_neg (clits cs u ! k) ∈ set (drop B (trail cs)))"
      using pr r0 sm' t by auto
    then show ?thesis using w r0 k t unfolding wl_invB_def by auto
  qed
qed

text ‹The trail grows at the end (enqueue at root, propagation); the
  levels of the old trail variables are kept.›
lemma wl_invB_trail_ext:
  assumes w: "wl_invB L B Q cs" and t: "trail cs' = trail cs @ xs" and q: "Q ≤ length (trail cs)"
    and lv: "∀K∈set (trail cs). lv cs' (lit_var K) = lv cs (lit_var K)"
    and d: "db_refs cs' = db_refs cs" "clits cs' = clits cs" "cls cs' = cls cs"
  shows "wl_invB L B Q cs'"
  unfolding wl_invB_def
proof (intro ballI allI impI)
  fix r k assume r: "r ∈ db_refs cs'" and k: "k < (2::nat)"
    and pr: "lit_neg (clits cs' r ! k) ∈ set (take Q (trail cs')) ∧
             ¬ (r ∈ set (cls cs') ∧ small L cs' r ∧ lit_neg (clits cs' r ! k) ∈ set (drop B (trail cs')))"
  have tk: "take Q (trail cs') = take Q (trail cs)" using t q by simp
  have dr: "set (drop B (trail cs)) ⊆ set (drop B (trail cs'))" using t by auto
  have sm: "small L cs' r = small L cs r" using d by (simp add: small_def)
  have pre: "lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧
        ¬ (r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop B (trail cs)))"
    using pr tk dr d sm by auto
  then obtain K where K: "K ∈ set (clits cs r)" "K ∈ set (trail cs)" "lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
    using w r d k unfolding wl_invB_def by blast
  have ck: "lit_neg (clits cs r ! k) ∈ set (trail cs)" using pre by (auto dest: in_set_takeD)
  have "lv cs' (lit_var (clits cs r ! k)) = lv cs (lit_var (clits cs r ! k))"
    using lv[rule_format, OF ck] by (simp add: lit_var_neg)
  then show "∃K∈set (clits cs' r). K ∈ set (trail cs') ∧ lv cs' (lit_var K) ≤ lv cs' (lit_var (clits cs' r ! k))"
    using K lv t d by (intro bexI[of _ K]) auto
qed

section ‹The dummy-unit step (SR3_DESIGN.md 2(b))›

text ‹After the dummy-unit pass for ‹trail!B›, no small original clause
  contains ‹lit_neg (trail!B)›: the exemptions with negation ‹trail!B› are
  gone.›
lemma wl_invB_dummy:
  assumes w: "wl_invB L B Q cs" and b: "B < length (trail cs)"
    and nx: "∀r∈set (cls cs). small L cs r ⟶ lit_neg (trail cs ! B) ∉ set (clits cs r)"
    and len: "∀r∈db_refs cs. 2 ≤ length (clits cs r)"
  shows "wl_invB L (Suc B) Q cs"
  unfolding wl_invB_def
proof (intro ballI allI impI)
  fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
    and pr: "lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧
             ¬ (r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop (Suc B) (trail cs)))"
  have dB: "drop B (trail cs) = trail cs ! B # drop (Suc B) (trail cs)" using b by (simp add: Cons_nth_drop_Suc)
  have m: "clits cs r ! k ∈ set (clits cs r)" using len r k by (intro nth_mem) fastforce
  have "¬ (r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop B (trail cs)))"
  proof
    assume a: "r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop B (trail cs))"
    then have "lit_neg (clits cs r ! k) = trail cs ! B" using pr dB by auto
    then have "clits cs r ! k = lit_neg (trail cs ! B)" by (metis lit_neg_neg)
    then show False using nx a m by auto
  qed
  then show "∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
    using w r k pr unfolding wl_invB_def by blast
qed

lemma bfree_dummy:
  assumes bf: "bfree L B R cs" and b: "B < length (trail cs)"
    and nx: "∀r∈set (cls cs). r ∉ R ⟶ small L cs r ⟶ lit_neg (trail cs ! B) ∉ set (clits cs r)"
  shows "bfree L (Suc B) R cs"
  unfolding bfree_def
proof (intro ballI impI)
  fix r l assume r: "r ∈ set (cls cs)" "r ∉ R" "small L cs r" and l: "l ∈ set (clits cs r)"
  have tk: "take (Suc B) (trail cs) = take B (trail cs) @ [trail cs ! B]" using b by (simp add: take_Suc_conv_app_nth)
  have "lit_neg l ≠ trail cs ! B" using nx r l by (metis lit_neg_neg)
  then show "lit_neg l ∉ set (take (Suc B) (trail cs))" using bf r l tk unfolding bfree_def by auto
qed

lemma bfree_mono: "bfree L B' R cs ⟹ B ≤ B' ⟹ bfree L B R cs"
  unfolding bfree_def using set_take_subset_set_take[of B B' "trail cs"] by blast

section ‹Steps under ‹swfB››

text ‹Lazy removal of an original clause (‹ms_simp_remove_clause›).›
lemma detach_eff_okF: "detach_eff (cs⦇ok := b⦈) r = (detach_eff cs r)⦇ok := b⦈"
  by (simp add: detach_eff_def Let_def mark_dirty_def)

lemma locked_okF: "locked (cs⦇ok := b⦈) r = locked cs r"
  by (simp add: locked_def true_lit_def)

lemma remove_eff_okF: "remove_eff (cs⦇ok := b⦈) r = (remove_eff cs r)⦇ok := b⦈"
  by (cases "locked (detach_eff cs r) r") (simp_all add: remove_eff_def Let_def detach_eff_okF locked_okF cl_def)

lemma remove_eff_keep [simp]:
  "trail (remove_eff cs r) = trail cs" "lvl (remove_eff cs r) = lvl cs" "qh (remove_eff cs r) = qh cs"
  "ok (remove_eff cs r) = ok cs" "cls (remove_eff cs r) = cls cs" "lrn (remove_eff cs r) = lrn cs"
  "tlim (remove_eff cs r) = tlim cs"
  by (simp_all add: remove_eff_def detach_eff_def Let_def mark_dirty_def)

theorem swfB_remove:
  assumes w: "swfB L B H R X Z cs" and rc: "r ∈ set (cls cs)" and rR: "r ∉ R"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "swfB L B H (insert r R) X Z (remove_eff cs r)"
proof -
  have w0: "swf H R X Z (cs⦇ok := False⦈)" using w by (simp add: swfB_def swf_m7_okF)
  have "swf H (insert r R) X Z (remove_eff (cs⦇ok := False⦈) r)"
    by (rule remove_swf[OF w0]) (use rc rR lk in ‹simp_all add: locked_def true_lit_def›)
  then have m7: "swf_m7 H (insert r R) X Z (remove_eff cs r)"
    by (simp add: remove_eff_okF swf_m7_okF)
  have W5: "SW5 R X Z cs" using w by (simp add: swfB_def swf_m7_def)
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF W5])
  have arr: "r ∈ arefs (ar cs)" using SW5_clause(2)[OF W5 _ rR] rc by (simp add: db_refs_def)
  have lvq: "lv (remove_eff cs r) = lv cs" by (simp add: lv_def fun_eq_iff)
  have W7: "W7B L B (SD (insert r R) (remove_eff cs r))"
    unfolding W7B_def
  proof
    assume okc: "ok (SD (insert r R) (remove_eff cs r))"
    have wi: "wl_invB L B (qh cs) (SD R cs)" using w okc by (simp add: swfB_def W7B_def)
    show "wl_invB L B (qh (SD (insert r R) (remove_eff cs r))) (SD (insert r R) (remove_eff cs r))"
    proof (rule wl_invB_sub[OF _ _ _ ballI])
      show "wl_invB L B (qh (SD (insert r R) (remove_eff cs r))) (SD R cs)" using wi by simp
      show "trail (SD (insert r R) (remove_eff cs r)) = trail (SD R cs)" by simp
      show "lv (SD (insert r R) (remove_eff cs r)) = lv (SD R cs)" using lvq by simp
    next
      fix u assume u: "u ∈ db_refs (SD (insert r R) (remove_eff cs r))"
      have rl: "r ∉ set (lrn cs)" using W5 rc by (auto simp: SW5_def)
      have u0: "u ∈ db_refs (SD R cs)" "u ≠ r" using u rl by (auto simp: db_refs_drop)
      have ua: "u ∈ arefs (ar cs)" using SW5_alive_cases W5 u0(1) unfolding SW5_def alive_def by blast
      have "clits (remove_eff cs r) u = clits cs u"
        using remove_alive_w2(3)[OF aw arr ua u0(2)] by (simp add: clits_def)
      then show "u ∈ db_refs (SD R cs) ∧ clits (SD (insert r R) (remove_eff cs r)) u = clits (SD R cs) u ∧
                 (u ∈ set (cls (SD R cs)) ⟶ u ∈ set (cls (SD (insert r R) (remove_eff cs r))))"
        using u0 by simp
    qed
  qed
  show ?thesis using m7 W7 by (simp add: swfB_def)
qed

text ‹Enqueue (at any level; at root in strengthening).›
lemma enq_okF: "enq (cs⦇ok := b⦈) l r = (enq cs l r)⦇ok := b⦈"
  by (simp add: enq_def)

theorem swfB_enq:
  assumes w: "swfB L B H R X Z cs" and pre: "enq_pre cs l" and rs: "reason_ok (SD R cs) l r"
  shows "swfB L B H R X Z (enq cs l r)"
proof -
  have w0: "swf H R X Z (cs⦇ok := False⦈)" using w by (simp add: swfB_def swf_m7_okF)
  have "swf H R X Z (enq (cs⦇ok := False⦈) l r)"
    by (rule enq_swf[OF w0]) (use pre rs in ‹simp_all add: enq_pre_def assigned_def reason_ok_def›)
  then have m7: "swf_m7 H R X Z (enq cs l r)" by (simp add: enq_okF swf_m7_okF)
  have W1: "W1 cs" and W3: "W3 cs" using w by (simp_all add: swfB_def swf_m7_def)
  have nv: "lit_var l ∉ lit_var ` set (trail cs)"
  proof
    assume "lit_var l ∈ lit_var ` set (trail cs)"
    then obtain K where K: "K ∈ set (trail cs)" "lit_var K = lit_var l" by auto
    have "ass cs ! lit_var K ≠ 2" using W1 K(1) unfolding W1_def by auto
    then show False using pre K(2) by (simp add: enq_pre_def assigned_def)
  qed
  have W7: "W7B L B (SD R (enq cs l r))"
    unfolding W7B_def
  proof
    assume okc: "ok (SD R (enq cs l r))"
    have wi: "wl_invB L B (qh cs) (SD R cs)" using w okc by (simp add: swfB_def W7B_def enq_def)
    show "wl_invB L B (qh (SD R (enq cs l r))) (SD R (enq cs l r))"
    proof (rule wl_invB_trail_ext[OF _ _ _ ballI])
      show "wl_invB L B (qh (SD R (enq cs l r))) (SD R cs)" using wi by (simp add: enq_def)
      show "trail (SD R (enq cs l r)) = trail (SD R cs) @ [l]" by (simp add: enq_def)
      show "qh (SD R (enq cs l r)) ≤ length (trail (SD R cs))" using W3 by (simp add: W3_def enq_def)
      show "db_refs (SD R (enq cs l r)) = db_refs (SD R cs)" "clits (SD R (enq cs l r)) = clits (SD R cs)"
        "cls (SD R (enq cs l r)) = cls (SD R cs)"
        by (simp_all add: enq_def db_refs_def clits_def cl_def fun_eq_iff)
    next
      fix K assume "K ∈ set (trail (SD R cs))"
      then have "lit_var K ≠ lit_var l" using nv by (metis Simp_State.drop_refs_simps(4) image_eqI)
      then show "lv (SD R (enq cs l r)) (lit_var K) = lv (SD R cs) (lit_var K)"
        using enq_lv[of "lit_var K" l cs r] by (simp add: Simp_State.drop_refs_def enq_def lv_def)
    qed
  qed
  show ?thesis using m7 W7 by (simp add: swfB_def)
qed

section ‹The interrupt path (SR3_DESIGN.md section 3)›

text ‹Rewinding the propagation head to ‹B› at root turns ‹swfB› into ‹swf›.›
theorem swfB_rewind:
  assumes w: "swfB L B H R X Z cs" and r0: "tlim cs = []"
  shows "swf H R X Z (cs⦇qh := min (qh cs) B⦈)"
proof -
  let ?c = "cs⦇qh := min (qh cs) B⦈"
  have m: "swf_m7 H R X Z cs" using w by (simp add: swfB_def)
  have W1: "W1 cs" and W3: "W3 cs" using m by (simp_all add: swf_m7_def)
  have dt: "distinct (trail cs)"
    using W1_trail_consistent[OF W1] by (simp add: trail_consistent_def distinct_map)
  have W3c: "W3 ?c" using W3 r0 by (simp add: W3_def tlast_def)
  have m7c: "swf_m7 H R X Z ?c"
    using m W3c unfolding swf_m7_def by (simp add: qhU_W)
  have W7c: "W7 (SD R ?c)"
    unfolding W7_def
  proof
    assume okc: "ok (SD R ?c)"
    have wi: "wl_invB L B (qh cs) (SD R cs)" using w okc by (simp add: swfB_def W7B_def)
    show "wl_inv (qh (SD R ?c)) (SD R ?c)"
      unfolding wl_inv_def
    proof (intro ballI allI impI)
      fix r k assume r: "r ∈ db_refs (SD R ?c)" and k: "k < (2::nat)"
        and pr: "lit_neg (clits (SD R ?c) r ! k) ∈ set (take (qh (SD R ?c)) (trail (SD R ?c)))"
      let ?x = "lit_neg (clits cs r ! k)"
      have r': "r ∈ db_refs (SD R cs)" using r by simp
      have px: "?x ∈ set (take (min (qh cs) B) (trail cs))" using pr by simp
      have a: "?x ∈ set (take (qh cs) (trail cs))" using px set_take_subset_set_take[of "min (qh cs) B" "qh cs" "trail cs"] by auto
      have b: "?x ∉ set (drop B (trail cs))"
      proof
        assume xd: "?x ∈ set (drop B (trail cs))"
        have xt: "?x ∈ set (take B (trail cs))" using px set_take_subset_set_take[of "min (qh cs) B" B "trail cs"] by auto
        have "set (take B (trail cs)) ∩ set (drop B (trail cs)) = {}"
          using dt by (metis append_take_drop_id distinct_append)
        then show False using xd xt by blast
      qed
      have e: "clits (SD R cs) = clits cs" "trail (SD R cs) = trail cs" "lv (SD R cs) = lv cs" by simp_all
      have "∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
        using wi[unfolded wl_invB_def e] r' k a b by blast
      then show "∃K∈set (clits (SD R ?c) r). K ∈ set (trail (SD R ?c)) ∧
                   lv (SD R ?c) (lit_var K) ≤ lv (SD R ?c) (lit_var (clits (SD R ?c) r ! k))"
        by simp
    qed
  qed
  show ?thesis using m7c W7c swf_m7_iff by blast
qed

section ‹The long branch of strengthening (SR3_DESIGN.md 2(a), SR5)›

text ‹Pure effects of lines 274-284 of ‹ms_simp_strengthen_clause›: the SR5
  reason clear (A12), strict detach, ‹ms_clause_strengthen›, attach.›
definition sr5_eff :: "cst ⇒ 32 word ⇒ lit ⇒ cst" where
  "sr5_eff cs r l =
     (if clits cs r ! 0 = l ∧ locked cs r then cs⦇rsn := (rsn cs)[lit_var l := cref_undef]⦈ else cs)"

definition str_eff :: "cst ⇒ 32 word ⇒ lit ⇒ cst" where
  "str_eff cs r l = cs⦇ar := aupd (ar cs) r (λS. S⦇s_cl := str_cl (aclause (ar cs) r) l⦈)⦈"

definition strl_eff :: "cst ⇒ 32 word ⇒ lit ⇒ cst" where
  "strl_eff cs r l = attach_eff (str_eff (detach_strict_eff (sr5_eff cs r l) r) r l) r"

subsection ‹Watch-list removal›

lemma wremove_Nil[simp]: "wremove r [] = []"
  by (simp add: wremove_def wfind_def)

lemma wremove_Cons: "wremove r (w # ws) = (if wref w = r then ws else w # wremove r ws)"
  by (simp add: wremove_def wfind_def)

lemma wremove_map: "map wref (wremove r ws) = remove1 r (map wref ws)"
  by (induction ws) (auto simp: wremove_Cons)

lemma wremove_set: "set (wremove r ws) ⊆ set ws"
  by (induction ws) (auto simp: wremove_Cons)

lemma count_remove1: "count_list (remove1 r xs) u = count_list xs u - (if u = r ∧ r ∈ set xs then 1 else 0)"
  by (induction xs) auto

lemma wl_rm_nth: "x < length W ⟹ wl_rm x r W ! y = (if y = x then (wremove r (fst (W ! y)), snd (W ! y)) else W ! y)"
  by (simp add: wl_rm_def)

subsection ‹Selectors›

lemma sr5_sel[simp]:
  "trail (sr5_eff cs r l) = trail cs" "lvl (sr5_eff cs r l) = lvl cs" "ar (sr5_eff cs r l) = ar cs"
  "cls (sr5_eff cs r l) = cls cs" "lrn (sr5_eff cs r l) = lrn cs" "qh (sr5_eff cs r l) = qh cs"
  "ok (sr5_eff cs r l) = ok cs" "tlim (sr5_eff cs r l) = tlim cs" "cst.wl (sr5_eff cs r l) = cst.wl cs"
  "ctr (sr5_eff cs r l) = ctr cs" "nv (sr5_eff cs r l) = nv cs" "ass (sr5_eff cs r l) = ass cs"
  "dec (sr5_eff cs r l) = dec cs" "hooks (sr5_eff cs r l) = hooks cs" "dirties (sr5_eff cs r l) = dirties cs"
  "length (rsn (sr5_eff cs r l)) = length (rsn cs)"
  "clits (sr5_eff cs r l) = clits cs" "cl (sr5_eff cs r l) = cl cs" "db_refs (sr5_eff cs r l) = db_refs cs"
  by (simp_all add: sr5_eff_def clits_def cl_def db_refs_def fun_eq_iff)

lemma str_sel[simp]:
  "trail (str_eff cs r l) = trail cs" "lvl (str_eff cs r l) = lvl cs" "rsn (str_eff cs r l) = rsn cs"
  "cls (str_eff cs r l) = cls cs" "lrn (str_eff cs r l) = lrn cs" "qh (str_eff cs r l) = qh cs"
  "ok (str_eff cs r l) = ok cs" "tlim (str_eff cs r l) = tlim cs" "cst.wl (str_eff cs r l) = cst.wl cs"
  "ctr (str_eff cs r l) = ctr cs" "nv (str_eff cs r l) = nv cs" "ass (str_eff cs r l) = ass cs"
  "dec (str_eff cs r l) = dec cs" "hooks (str_eff cs r l) = hooks cs" "dirties (str_eff cs r l) = dirties cs"
  "db_refs (str_eff cs r l) = db_refs cs"
  by (simp_all add: str_eff_def db_refs_def)

lemma dse_sel[simp]:
  "trail (detach_strict_eff cs r) = trail cs" "lvl (detach_strict_eff cs r) = lvl cs"
  "rsn (detach_strict_eff cs r) = rsn cs" "ar (detach_strict_eff cs r) = ar cs"
  "cls (detach_strict_eff cs r) = cls cs" "lrn (detach_strict_eff cs r) = lrn cs"
  "qh (detach_strict_eff cs r) = qh cs" "ok (detach_strict_eff cs r) = ok cs"
  "tlim (detach_strict_eff cs r) = tlim cs" "nv (detach_strict_eff cs r) = nv cs"
  "ass (detach_strict_eff cs r) = ass cs" "dec (detach_strict_eff cs r) = dec cs"
  "hooks (detach_strict_eff cs r) = hooks cs" "dirties (detach_strict_eff cs r) = dirties cs"
  "clits (detach_strict_eff cs r) = clits cs" "cl (detach_strict_eff cs r) = cl cs"
  "db_refs (detach_strict_eff cs r) = db_refs cs"
  "length (cst.wl (detach_strict_eff cs r)) = length (cst.wl cs)"
  by (simp_all add: detach_strict_eff_def Let_def clits_def cl_def db_refs_def fun_eq_iff)

lemma str_cl_eff:
  assumes aw: "arena_wf' (ar cs)" and ra: "r ∈ arefs (ar cs)"
  shows "cl (str_eff cs r l) r = str_cl (cl cs r) l"
    and "u ≠ r ⟹ u ∈ arefs (ar cs) ⟹ cl (str_eff cs r l) u = cl cs u"
    and "arefs (ar (str_eff cs r l)) = arefs (ar cs)"
    and "alive (ar (str_eff cs r l)) u = alive (ar cs) u"
    and "u ∈ arefs (ar cs) ⟹ clits (str_eff cs r l) u = (if u = r then remove1 l (clits cs r) else clits cs u)"
proof -
  have sr: "⋀S. s_ref (S⦇s_cl := str_cl (aclause (ar cs) r) l⦈) = s_ref S" by simp
  note P0 = aupd_props_w2[OF sr aw ra]
  note P = P0[unfolded aclause_def]
  show c0: "cl (str_eff cs r l) r = str_cl (cl cs r) l" using P(3) by (simp add: str_eff_def cl_def aclause_def P(1))
  show "arefs (ar (str_eff cs r l)) = arefs (ar cs)" using P0(2) by (simp add: str_eff_def)
  have c: "cl (str_eff cs r l) u = cl cs u" if ne: "u ≠ r" and ua: "u ∈ arefs (ar cs)" for u
    using P(4)[OF ua ne] by (simp add: str_eff_def cl_def aclause_def P(1))
  show "u ≠ r ⟹ u ∈ arefs (ar cs) ⟹ cl (str_eff cs r l) u = cl cs u" by (rule c)
  show "alive (ar (str_eff cs r l)) u = alive (ar cs) u"
  proof (cases "u = r")
    case True then show ?thesis using P(2,3) P0(2,3) by (simp add: str_eff_def alive_def P(1) P0(1))
  next
    case False
    show ?thesis
    proof (cases "u ∈ arefs (ar cs)")
      case True then show ?thesis using P(2) P0(2) P(4)[OF True False] P0(4)[OF True False] by (simp add: str_eff_def alive_def P(1) P0(1))
    next
      case False then show ?thesis using P(2) P0(2) by (simp add: str_eff_def alive_def)
    qed
  qed
  show "u ∈ arefs (ar cs) ⟹ clits (str_eff cs r l) u = (if u = r then remove1 l (clits cs r) else clits cs u)"
    using c c0 by (simp add: clits_def)
qed

subsection ‹W4 (SR5)›

lemma remove1_hd0: "C ≠ [] ⟹ C ! 0 ≠ l ⟹ remove1 l C ! 0 = C ! 0"
  by (cases C) auto

lemma remove1_tl_sub: "C ! 0 ≠ l ⟹ set (tl (remove1 l C)) ⊆ set (tl C)"
  by (cases C) (auto dest: set_mp[OF set_remove1_subset])

text ‹After the SR5 reason clear, strengthening keeps W4: a reason clause
  keeps its first literal (if it were ‹l›, the clause would be locked and its
  reason cleared), and at root every trail variable has level 0.›
lemma W4_sr5_str:
  assumes W4: "W4 (SD R cs)" and W0: "W0 cs" and W1: "W1 cs" and W2: "W2 cs" and r0: "tlim cs = []"
    and aw: "arena_wf' (ar cs)" and ra: "r ∈ arefs (ar cs)" and l2: "2 ≤ length (clits cs r)"
  shows "W4 (SD R (str_eff (sr5_eff cs r l) r l))"
proof -
  let ?a = "sr5_eff cs r l"
  let ?c = "str_eff ?a r l"
  have awa: "arena_wf' (ar ?a)" and raa: "r ∈ arefs (ar ?a)" using aw ra by simp_all
  note E = str_cl_eff[OF awa raa]
  have lr: "length (rsn cs) = nv cs" using W0 by (simp add: W0_def)
  have lv0: "lv cs (lit_var (trail cs ! i)) = 0" if "i < length (trail cs)" for i
    using W2 that r0 by (simp add: W2_def lv_def level_at_def dl_def)
  show ?thesis
    unfolding W4_def
  proof (intro allI impI conjI)
    fix i assume i: "i < length (trail (SD R ?c))"
    let ?v = "lit_var (trail cs ! i)"
    have it: "i < length (trail cs)" using i by simp
    have vn: "?v < length (rsn cs)"
      using W1 it lr by (auto simp: W1_def valid_lit_def lit_var_def dest!: nth_mem)
    have rs: "rsn ?c ! ?v = (if clits cs r ! 0 = l ∧ locked cs r ∧ lit_var l = ?v then cref_undef else rsn cs ! ?v)"
      using vn by (auto simp: sr5_eff_def nth_list_update)
    have old: "rsn cs ! ?v ≠ cref_undef ⟶
           alive (ar cs) (rsn cs ! ?v) ∧ rsn cs ! ?v ∈ db_refs (SD R cs) ∧
           clits cs (rsn cs ! ?v) ! 0 = trail cs ! i ∧
           (∀l'∈set (tl (clits cs (rsn cs ! ?v))). lit_neg l' ∈ set (take i (trail cs)))"
      using W4 it unfolding W4_def by simp
    {
      assume nu: "rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i) ≠ cref_undef"
      have nu': "rsn ?c ! ?v ≠ cref_undef" using nu by simp
      then have ru: "rsn ?c ! ?v = rsn cs ! ?v" and nu0: "rsn cs ! ?v ≠ cref_undef" using rs by (auto split: if_splits)
      define u where "u = rsn cs ! ?v"
      have O: "alive (ar cs) u" "u ∈ db_refs (SD R cs)" "clits cs u ! 0 = trail cs ! i"
        "∀l'∈set (tl (clits cs u)). lit_neg l' ∈ set (take i (trail cs))"
        using old nu0 by (simp_all add: u_def)
      have ua: "u ∈ arefs (ar cs)" using O(1) by (simp add: alive_def)
      have cu: "clits ?c u ! 0 = trail cs ! i ∧ set (tl (clits ?c u)) ⊆ set (tl (clits cs u))"
      proof (cases "u = r")
        case True
        have ne: "clits cs r ! 0 ≠ l"
        proof
          assume e: "clits cs r ! 0 = l"
          have "locked cs r" using O(3) True e it by (simp add: locked_def true_lit_def u_def)
          moreover have "lit_var l = ?v" using O(3) True e by simp
          ultimately show False using nu' e rs by simp
        qed
        have cne: "clits cs r ≠ []" using l2 by auto
        show ?thesis using E(5)[of u] ua True remove1_hd0[OF cne ne] remove1_tl_sub[OF ne] O(3) by simp
      next
        case False then show ?thesis using E(5)[of u] ua O(3) by simp
      qed
      show "alive (ar (SD R ?c)) (rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i))"
        using O(1) E(4) ru by (simp add: u_def)
      show "rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i) ∈ db_refs (SD R ?c)"
        using O(2) ru by (simp add: u_def db_refs_drop)
      show "clits (SD R ?c) (rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i)) ! 0 = trail (SD R ?c) ! i"
        using cu ru by (simp add: u_def)
      show "∀l'∈set (tl (clits (SD R ?c) (rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i)))).
              lit_neg l' ∈ set (take i (trail (SD R ?c)))"
        using cu O(4) ru by (auto simp: u_def)
    }
    assume "rsn (SD R ?c) ! lit_var (trail (SD R ?c) ! i) = cref_undef ∧ 0 < lv (SD R ?c) (lit_var (trail (SD R ?c) ! i))"
    then show "i = nat (tlim (SD R ?c) ! (lv (SD R ?c) (lit_var (trail (SD R ?c) ! i)) - 1))"
      using lv0[OF it] by (simp add: lv_def)
  qed
qed

subsection ‹SW5 after strengthening a live clause›

lemma SW5_cong_ar:
  "ar c' = ar c ⟹ cls c' = cls c ⟹ lrn c' = lrn c ⟹ nv c' = nv c ⟹ SW5 R X Z c' = SW5 R X Z c"
  by (simp add: SW5_def db_refs_def clits_def cl_def Simp_State.drop_refs_def)

lemma distinct_map_remove1: "distinct (map f xs) ⟹ distinct (map f (remove1 x xs))"
  by (induction xs) (auto dest: set_mp[OF set_remove1_subset])

lemma SW5_str:
  assumes W5: "SW5 R X Z cs" and rdb: "r ∈ db_refs cs" and rR: "r ∉ R" and l3: "3 ≤ length (clits cs r)"
  shows "SW5 R X Z (str_eff cs r l)"
proof -
  let ?c = "str_eff cs r l" and ?A = "ar cs"
  let ?f = "λS::aslot. S⦇s_cl := str_cl (aclause ?A r) l⦈"
  note C = SW5_clause[OF W5 rdb rR]
  have aw: "arena_wf' ?A" by (rule SW5_arena[OF W5])
  note E = str_cl_eff[OF aw C(2), where l=l]
  have db_ar: "u ∈ arefs ?A" if "u ∈ db_refs cs" for u
  proof (cases "u ∈ R")
    case True
    have "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r" using W5 by (simp add: SW5_def)
    then show ?thesis using True by blast
  next
    case False then show ?thesis using SW5_clause(2)[OF W5 that] by blast
  qed
  have pos: "∀x∈set (c_lits (aclause ?A r)). 0 ≤ x"
    using C(5) by (auto simp: clits_def cl_def valid_lit_def)
  have aw': "arena_wf' (ar ?c)" using arena_wf'_strengthen_any[OF aw C(2) pos] by (simp add: str_eff_def)
  have sl: "set (a_slots (ar ?c)) ⊆ insert (?f (a_slots ?A ! aidx ?A r)) (set (a_slots ?A))"
    using aupd_set[of ?A r ?f] by (simp add: str_eff_def)
  have mem: "a_slots ?A ! aidx ?A r ∈ set (a_slots ?A)" by (rule aupd_slot_mem_w2[OF aw C(2)])
  have cr: "aclause ?A r = cl cs r" by (simp add: cl_def)
  have P: "arena_wf' ?A ∧ (∀s∈set (a_slots ?A). ¬ s_reloced s) ∧ distinct (cls cs @ lrn cs) ∧
     R ⊆ set (cls cs) ∧ (∀r∈R. r ∈ arefs ?A ∧ ¬ alive ?A r) ∧
     {r. alive ?A r} = db_refs (SD R cs) ∪ X ∪ Z ∧
     X ∩ Z = {} ∧ X ∩ db_refs cs = {} ∧ Z ∩ db_refs cs = {} ∧
     (∀r∈set (cls cs). ¬ c_learnt (cl cs r)) ∧ (∀r∈set (lrn cs). c_learnt (cl cs r)) ∧
     (∀r∈db_refs (SD R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0) ∧
     (∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0) ∧
     (∀s∈set (a_slots ?A). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1)"
    using W5 unfolding SW5_def by blast
  have X_db: "u ∈ X ⟹ u ∈ arefs ?A ∧ u ≠ r" for u
    using P rdb unfolding alive_def by blast
  have cl_eq: "u ∈ db_refs cs ⟹ cl ?c u = (if u = r then str_cl (cl cs r) l else cl cs u)" for u
    using E(1) E(2)[OF _ db_ar] by auto
  have db_eq: "db_refs (SD R ?c) = db_refs (SD R cs)" by (simp add: db_refs_drop)
  have al_eq: "{u. alive (ar ?c) u} = {u. alive ?A u}" using E(4) by simp
  show ?thesis
    unfolding SW5_def
  proof (intro conjI)
    show "arena_wf' (ar ?c)" by (rule aw')
    show "∀s∈set (a_slots (ar ?c)). ¬ s_reloced s" using sl P mem by auto
    show "distinct (cls ?c @ lrn ?c)" using P by simp
    show "R ⊆ set (cls ?c)" using P by simp
    show "∀r∈R. r ∈ arefs (ar ?c) ∧ ¬ alive (ar ?c) r" using P E(3,4) by simp
    show "{r. alive (ar ?c) r} = db_refs (SD R ?c) ∪ X ∪ Z" using P al_eq db_eq by simp
    show "X ∩ Z = {}" "X ∩ db_refs ?c = {}" "Z ∩ db_refs ?c = {}" using P by simp_all
    show "∀u∈set (cls ?c). ¬ c_learnt (cl ?c u)" using P cl_eq by (auto simp: db_refs_def)
    show "∀u∈set (lrn ?c). c_learnt (cl ?c u)" using P cl_eq by (auto simp: db_refs_def)
    show "∀u∈db_refs (SD R ?c). 2 ≤ length (clits ?c u) ∧ distinct (map lit_var (clits ?c u)) ∧
                     (∀l∈set (clits ?c u). valid_lit (nv ?c) l) ∧ c_mark (cl ?c u) = 0"
    proof
      fix u assume u: "u ∈ db_refs (SD R ?c)"
      have u0: "u ∈ db_refs (SD R cs)" "u ∈ db_refs cs" using u db_eq by (auto simp: db_refs_drop db_refs_def)
      show "2 ≤ length (clits ?c u) ∧ distinct (map lit_var (clits ?c u)) ∧
            (∀l∈set (clits ?c u). valid_lit (nv ?c) l) ∧ c_mark (cl ?c u) = 0"
      proof (cases "u = r")
        case True
        have "length (remove1 l (clits cs r)) ≥ 2" using l3 length_remove1[of l "clits cs r"] by (auto split: if_splits)
        then show ?thesis using True cl_eq[OF u0(2)] C(4,5,6) distinct_map_remove1[OF C(4)]
          by (auto simp: clits_def dest: set_mp[OF set_remove1_subset])
      next
        case False then show ?thesis using cl_eq[OF u0(2)] P u0(1) by (simp add: clits_def)
      qed
    qed
    show "∀u∈X. length (clits ?c u) = 1 ∧ ¬ c_learnt (cl ?c u) ∧ c_mark (cl ?c u) = 0"
      using P X_db E(2) by (auto simp: clits_def)
    show "∀s∈set (a_slots (ar ?c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume "s ∈ set (a_slots (ar ?c))"
      then have "s ∈ set (a_slots ?A) ∨ s = ?f (a_slots ?A ! aidx ?A r)" using sl by blast
      then show "(s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
      proof
        assume "s = ?f (a_slots ?A ! aidx ?A r)"
        then show ?thesis using P mem by (simp add: aclause_def)
      qed (use P in blast)
    qed
  qed
qed

subsection ‹The long branch under ‹swfB››

lemma att_sel[simp]:
  "trail (attach_eff cs r) = trail cs" "lvl (attach_eff cs r) = lvl cs" "rsn (attach_eff cs r) = rsn cs"
  "ar (attach_eff cs r) = ar cs" "cls (attach_eff cs r) = cls cs" "lrn (attach_eff cs r) = lrn cs"
  "qh (attach_eff cs r) = qh cs" "ok (attach_eff cs r) = ok cs" "tlim (attach_eff cs r) = tlim cs"
  "clits (attach_eff cs r) = clits cs" "db_refs (attach_eff cs r) = db_refs cs" "nv (attach_eff cs r) = nv cs"
  by (simp_all add: attach_eff_def Let_def clits_def cl_def db_refs_def fun_eq_iff)

text ‹The middle state (after the SR5 clear, the strict detach and the
  strengthening) satisfies the attachment precondition; with ‹attach_swf› and
  ‹wl_invB_replace› the whole long branch maps ‹swfB› to ‹swfB›.  Hypotheses:
  ‹small L cs r› (caller: ‹candidate->literals.size < subsumption_lim›),
  ‹bfree› (bwdsub loop invariant), ‹tlim cs = []› (checked at entry).›
theorem swfB_strengthen_long:
  assumes w: "swfB L B H R X Z cs" and rc: "r ∈ set (cls cs)" and rR: "r ∉ R"
    and l3: "3 ≤ length (clits cs r)" and r0: "tlim cs = []"
    and sm: "small L cs r" and bf: "bfree L B R cs"
  shows "attach_spre H R X Z (str_eff (detach_strict_eff (sr5_eff cs r l) r) r l) r" (is ?P)
    and "swfB L B H R X Z (strl_eff cs r l)" (is ?Q)
    and "bfree L B R (strl_eff cs r l)" (is ?S)
proof -
  let ?a = "sr5_eff cs r l"
  let ?d = "detach_strict_eff ?a r"
  let ?m = "str_eff ?d r l"
  let ?C = "clits cs r"
  have M: "swf_m7 H R X Z cs" using w by (simp add: swfB_def)
  note MD = M[unfolded swf_m7_def]
  have W0: "W0 cs" and W1: "W1 cs" and W2: "W2 cs" and W3: "W3 cs" and W4: "W4 (SD R cs)"
    and W5: "SW5 R X Z cs" and W6: "W6 (SD R cs)" and WX: "SWX (X ∪ Z) cs" and W8: "W8 cs" and W9: "W9 cs"
    and W10: "W10 (SD R cs)" and W11: "SW11 H cs" using MD by simp_all
  have rdb: "r ∈ db_refs cs" using rc by (simp add: db_refs_def)
  have rdb': "r ∈ db_refs (SD R cs)" by (rule SD_db[OF rdb rR])
  note C = SW5_clause[OF W5 rdb rR] and L01 = SW5_l01[OF W5 rdb rR]
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF W5])
  have awd: "arena_wf' (ar ?d)" and rad: "r ∈ arefs (ar ?d)" using aw C(2) by simp_all
  note E = str_cl_eff[OF awd rad, where l=l]
  have db_ar: "u ∈ arefs (ar cs)" if "u ∈ db_refs cs" for u
  proof (cases "u ∈ R")
    case True
    have "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r" using W5 by (simp add: SW5_def)
    then show ?thesis using True by blast
  next
    case False then show ?thesis using SW5_clause(2)[OF W5 that] by blast
  qed
  have cm: "u ∈ db_refs cs ⟹ clits ?m u = (if u = r then remove1 l ?C else clits cs u)" for u
    using E(5)[of u] db_ar by simp
  have lrn_R: "r ∉ set (lrn cs)" "R ∩ set (lrn cs) = {}"
    using W5 rc SW5_R_lrn[OF W5] by (auto simp: SW5_def)
  have nlrn: "¬ c_learnt (cl cs r)" using W5 rc by (simp add: SW5_def)
  text ‹Watch lists of the middle state.›
  define A where "A = nat (lit_neg (?C ! 0))"
  define Bx where "Bx = nat (lit_neg (?C ! 1))"
  let ?W = "cst.wl cs"
  have lw: "length ?W = 2 * nv cs" using W0 by (simp add: W0_def)
  have AB: "A < length ?W" "Bx < length ?W" "A ≠ Bx"
    using valid_lit_neg_idx(1)[OF L01(3)] valid_lit_neg_idx(1)[OF L01(4)] lw nat_lit_neg_inj[OF L01(3,4)] L01(1)
    by (simp_all add: A_def Bx_def)
  have wm: "cst.wl ?d = wl_rm Bx r (wl_rm A r ?W)"
    by (simp add: str_eff_def detach_strict_eff_def Let_def A_def Bx_def)
  have nth2: "cst.wl ?m ! y = (if y = Bx ∨ y = A then (wremove r (fst (?W ! y)), snd (?W ! y)) else ?W ! y)" for y
    using AB by (auto simp: wm wl_rm_nth)
  have snd2: "snd (cst.wl ?m ! y) = snd (?W ! y)" for y using nth2[of y] by (simp split: if_splits)
  have sub2: "set (fst (cst.wl ?m ! y)) ⊆ set (fst (?W ! y))" for y
    using nth2[of y] wremove_set by (simp split: if_splits)
  have cnt2: "count_list (map wref (fst (cst.wl ?m ! y))) u = count_list (map wref (fst (?W ! y))) u" if "u ≠ r" for y u
    using nth2[of y] that by (simp add: wremove_map count_remove1 split: if_splits)
  have W6P: "∀x<2 * nv (SD R cs). ∀w∈set (fst (cst.wl (SD R cs) ! x)).
        wref w ∈ arefs (ar (SD R cs)) ∧ valid_lit (nv (SD R cs)) (wblk w) ∧
        (alive (ar (SD R cs)) (wref w) ⟶
           int x ∈ {lit_neg (clits (SD R cs) (wref w) ! 0), lit_neg (clits (SD R cs) (wref w) ! 1)} ∧
           wblk w ∈ set (clits (SD R cs) (wref w))) ∧
        (¬ alive (ar (SD R cs)) (wref w) ⟶ snd (cst.wl (SD R cs) ! x))"
    "∀u∈db_refs (SD R cs). ∀k<2. count_list (map wref (fst (cst.wl (SD R cs) ! nat (lit_neg (clits (SD R cs) u ! k))))) u = 1"
    "∀x<2 * nv (SD R cs). snd (cst.wl (SD R cs) ! x) ⟶ int x ∈ set (dirties (SD R cs))"
    using W6 unfolding W6_def by blast+
  have c1: "count_list (map wref (fst (?W ! A))) r = 1" "count_list (map wref (fst (?W ! Bx))) r = 1"
    using W6P(2) rdb' by (auto simp: A_def Bx_def dest!: bspec[of _ _ r])
  have c0: "count_list (map wref (fst (cst.wl ?m ! A))) r = 0" "count_list (map wref (fst (cst.wl ?m ! Bx))) r = 0"
    using c1 nth2[of A] nth2[of Bx] by (auto simp: wremove_map count_remove1 count_list_0_iff)
  have fresh: "∀x<2 * nv ?m. ∀w∈set (fst (cst.wl ?m ! x)). wref w ≠ r"
  proof (intro allI impI ballI notI)
    fix x w assume x: "x < 2 * nv ?m" and wm2: "w ∈ set (fst (cst.wl ?m ! x))" and e: "wref w = r"
    have w0: "w ∈ set (fst (?W ! x))" using sub2 wm2 by blast
    have "int x ∈ {lit_neg (?C ! 0), lit_neg (?C ! 1)}" using W6P(1) x w0 e C(1) by fastforce
    then have "x = A ∨ x = Bx" by (auto simp: A_def Bx_def)
    moreover have "r ∈ set (map wref (fst (cst.wl ?m ! x)))" using wm2 e by force
    ultimately show False using c0 by (auto simp: count_list_0_iff)
  qed
  have dbm: "db_refs (BD (insert r R) ?m) = db_refs (SD R cs) - {r}"
    using lrn_R by (auto simp: db_refs_def BCP_Steps.drop_refs_def db_refs_drop)
  have W6m: "W6 (BD (insert r R) ?m)"
    unfolding W6_def
  proof (intro conjI allI impI ballI)
    fix x w assume x: "x < 2 * nv (BD (insert r R) ?m)" and wm2: "w ∈ set (fst (cst.wl (BD (insert r R) ?m) ! x))"
    have x': "x < 2 * nv cs" and wm2': "w ∈ set (fst (cst.wl ?m ! x))" using x wm2 by (simp_all add: BCP_Steps.drop_refs_def)
    have w0: "w ∈ set (fst (?W ! x))" using sub2 wm2' by blast
    have ne: "wref w ≠ r" using fresh x' wm2' by simp
    have O: "wref w ∈ arefs (ar cs)" "valid_lit (nv cs) (wblk w)"
      "alive (ar cs) (wref w) ⟶ int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
         wblk w ∈ set (clits cs (wref w))"
      "¬ alive (ar cs) (wref w) ⟶ snd (?W ! x)"
      using W6P(1) x' w0 by auto
    have cw: "clits ?m (wref w) = clits cs (wref w)" using E(5)[of "wref w"] O(1) ne by simp
    have al: "alive (ar ?m) (wref w) = alive (ar cs) (wref w)" using E(4) by simp
    show "wref w ∈ arefs (ar (BD (insert r R) ?m))" using O(1) E(3) by (simp add: BCP_Steps.drop_refs_def)
    show "valid_lit (nv (BD (insert r R) ?m)) (wblk w)" using O(2) by (simp add: BCP_Steps.drop_refs_def)
    { assume a: "alive (ar (BD (insert r R) ?m)) (wref w)"
      have a': "alive (ar cs) (wref w)" using a al by (simp add: BCP_Steps.drop_refs_def)
      show "int x ∈ {lit_neg (clits (BD (insert r R) ?m) (wref w) ! 0), lit_neg (clits (BD (insert r R) ?m) (wref w) ! 1)}"
        using O(3) a' cw by simp
      show "wblk w ∈ set (clits (BD (insert r R) ?m) (wref w))" using O(3) a' cw by simp }
    assume a: "¬ alive (ar (BD (insert r R) ?m)) (wref w)"
    show "snd (cst.wl (BD (insert r R) ?m) ! x)"
      using O(4) a al snd2[of x] by (simp add: BCP_Steps.drop_refs_def)
  next
    fix u k assume u: "u ∈ db_refs (BD (insert r R) ?m)" and k: "k < (2::nat)"
    have u0: "u ∈ db_refs (SD R cs)" "u ≠ r" using u dbm by auto
    have ud: "u ∈ db_refs cs" using u0(1) by (auto simp: db_refs_drop db_refs_def)
    have cu: "clits ?m u = clits cs u" using cm[OF ud] u0(2) by simp
    show "count_list (map wref (fst (cst.wl (BD (insert r R) ?m) ! nat (lit_neg (clits (BD (insert r R) ?m) u ! k))))) u = 1"
      using W6P(2) u0(1) k cnt2[OF u0(2)] cu by simp
  next
    fix x assume x: "x < 2 * nv (BD (insert r R) ?m)" and sx: "snd (cst.wl (BD (insert r R) ?m) ! x)"
    show "int x ∈ set (dirties (BD (insert r R) ?m))"
      using W6P(3) x sx snd2[of x] by simp
  qed
  have W10m: "W10 (BD (insert r R) ?m)"
  proof -
    have P: "dec_vars (ctr cs) = of_nat (card {v. v < nv cs ∧ dec cs ! v = 1})"
      "clauses_literals (ctr cs) = of_nat (∑u∈set (filter (λu. u ∉ R) (cls cs)). length (clits cs u))"
      "learnts_literals (ctr cs) = of_nat (∑u∈set (lrn cs). length (clits cs u))"
      using W10 by (simp_all add: W10_def)
    let ?S = "set (filter (λu. u ∉ R) (cls cs))"
    have rS: "r ∈ ?S" using rc rR by simp
    have sum0: "(∑u∈?S. length (clits cs u)) = length ?C + (∑u∈?S - {r}. length (clits cs u))"
      using sum.remove[OF finite_set rS] by simp
    have Seq: "set (filter (λu. u ∉ insert r R) (cls cs)) = ?S - {r}" by auto
    have sum1: "(∑u∈?S - {r}. length (clits ?m u)) = (∑u∈?S - {r}. length (clits cs u))"
      by (rule sum.cong) (auto simp: cm db_refs_def)
    have lrn_eq: "filter (λu. u ∉ insert r R) (lrn cs) = lrn cs" using lrn_R by (auto simp: filter_id_conv)
    have sum2: "(∑u∈set (lrn cs). length (clits ?m u)) = (∑u∈set (lrn cs). length (clits cs u))"
      by (rule sum.cong) (use lrn_R in ‹auto simp: cm db_refs_def›)
    have ctr: "ctr ?m = (ctr cs)⦇clauses_literals := clauses_literals (ctr cs) - of_nat (length ?C)⦈"
      using nlrn by (simp add: str_eff_def detach_strict_eff_def Let_def det_ctr_def)
    have e: "clits (BD (insert r R) ?m) = clits ?m" "ctr (BD (insert r R) ?m) = ctr ?m"
      "dec (BD (insert r R) ?m) = dec cs" "nv (BD (insert r R) ?m) = nv cs"
      "cls (BD (insert r R) ?m) = filter (λu. u ∉ insert r R) (cls cs)"
      "lrn (BD (insert r R) ?m) = filter (λu. u ∉ insert r R) (lrn cs)"
      by (simp_all add: BCP_Steps.drop_refs_def clits_def cl_def fun_eq_iff)
    have "clauses_literals (ctr ?m) = clauses_literals (ctr cs) - of_nat (length ?C)" using ctr by simp
    also have "… = of_nat (∑u∈?S - {r}. length (clits cs u))"
      unfolding P(2) sum0 by (simp only: of_nat_add add_diff_cancel_left')
    finally have cl: "clauses_literals (ctr ?m) = of_nat (∑u∈?S - {r}. length (clits cs u))" .
    show ?thesis
      unfolding W10_def e Seq lrn_eq sum1 sum2 using P(1,3) cl ctr by simp
  qed
  have W0m: "W0 ?m" using W0 by (simp add: W0_def str_eff_def detach_strict_eff_def sr5_eff_def Let_def dl_def)
  have W4m: "W4 (SD R ?m)"
  proof -
    have "W4 (SD R (str_eff ?a r l))" by (rule W4_sr5_str[OF W4 W0 W1 W2 r0 aw C(2) C(3)])
    moreover have "ar ?m = ar (str_eff ?a r l)" "rsn ?m = rsn (str_eff ?a r l)"
      by (simp_all add: str_eff_def detach_strict_eff_def Let_def)
    ultimately show ?thesis using W4_cong[of "SD R ?m" "SD R (str_eff ?a r l)"] by simp
  qed
  have W5m: "SW5 R X Z ?m"
  proof -
    have "SW5 R X Z (str_eff cs r l)" by (rule SW5_str[OF W5 rdb rR l3])
    then show ?thesis using SW5_cong_ar[of ?m "str_eff cs r l"]
      by (simp add: str_eff_def detach_strict_eff_def Let_def)
  qed
  have WXm: "SWX (X ∪ Z) ?m" using WX sub2 by (fastforce simp: SWX_def)
  show P: ?P
    unfolding attach_spre_def
  proof (intro conjI)
    show "r ∈ db_refs ?m" "r ∉ R" using rdb rR by simp_all
    show "W0 ?m" "W4 (SD R ?m)" "SW5 R X Z ?m" "W6 (BD (insert r R) ?m)" "SWX (X ∪ Z) ?m"
      "W10 (BD (insert r R) ?m)" by (fact W0m W4m W5m W6m WXm W10m)+
    show "∀x<2 * nv ?m. ∀w∈set (fst (cst.wl ?m ! x)). wref w ≠ r" by (rule fresh)
    show "W1 ?m" using W1 by (simp add: W1_def str_eff_def detach_strict_eff_def sr5_eff_def Let_def)
    show "W2 ?m" using W2 by (simp add: W2_def dl_def level_at_def)
    show "W3 ?m" using W3 W3_cong[of ?m cs] by simp
    show "W8 ?m" using W8 by (simp add: W8_def str_eff_def detach_strict_eff_def sr5_eff_def Let_def)
    show "W9 ?m" using W9 by (simp add: W9_def str_eff_def detach_strict_eff_def sr5_eff_def Let_def)
    show "SW11 H ?m" using W11 by (simp add: SW11_def)
  qed
  have m7: "swf_m7 H R X Z (strl_eff cs r l)" using attach_swf(1)[OF P] by (simp add: strl_eff_def)
  let ?e = "strl_eff cs r l"
  have ce: "u ∈ db_refs cs ⟹ clits ?e u = (if u = r then remove1 l ?C else clits cs u)" for u
    using cm by (simp add: strl_eff_def)
  have se: "trail ?e = trail cs" "lvl ?e = lvl cs" "cls ?e = cls cs" "lrn ?e = lrn cs" "ok ?e = ok cs" "qh ?e = qh cs"
    "db_refs ?e = db_refs cs" by (simp_all add: strl_eff_def)
  have lC': "length (remove1 l ?C) < length ?C ∨ remove1 l ?C = ?C" using l3 by (auto simp: length_remove1 remove1_idem)
  have sub: "set (remove1 l ?C) ⊆ set ?C" by (rule set_remove1_subset)
  have bfr: "∀l'∈set (clits cs r). lit_neg l' ∉ set (take B (trail cs))"
    using bf rc rR sm unfolding bfree_def by blast
  have sme: "small L ?e r" using sm ce[OF rdb] lC' by (auto simp: small_def)
  have W7: "W7B L B (SD R ?e)"
    unfolding W7B_def
  proof
    assume okc: "ok (SD R ?e)"
    have wi: "wl_invB L B (qh cs) (SD R cs)" using w okc se by (simp add: swfB_def W7B_def)
    show "wl_invB L B (qh (SD R ?e)) (SD R ?e)"
    proof (rule wl_invB_replace[OF _ _ _ ballI, where r=r])
      show "wl_invB L B (qh (SD R ?e)) (SD R cs)" using wi se by simp
      show "trail (SD R ?e) = trail (SD R cs)" using se by simp
      show "lv (SD R ?e) = lv (SD R cs)" using se by (simp add: lv_def fun_eq_iff)
      show "r ∈ set (cls (SD R ?e))" using rc rR se by simp
      show "small L (SD R ?e) r" using sme by (simp add: small_def)
      show "2 ≤ length (clits (SD R ?e) r)" using ce[OF rdb] l3 length_remove1[of l ?C] by auto
      show "∀l∈set (clits (SD R ?e) r). lit_neg l ∉ set (take B (trail (SD R cs)))"
        using bfr ce[OF rdb] sub by auto
    next
      fix u assume u: "u ∈ db_refs (SD R ?e)"
      show "u ≠ r ⟶ u ∈ db_refs (SD R cs) ∧ clits (SD R ?e) u = clits (SD R cs) u ∧
              (u ∈ set (cls (SD R cs)) ⟶ u ∈ set (cls (SD R ?e)))"
        using u se ce by (auto simp: db_refs_drop db_refs_def)
    qed
  qed
  show ?Q using m7 W7 by (simp add: swfB_def)
  show ?S
    unfolding bfree_def
  proof (intro ballI impI)
    fix u l' assume u: "u ∈ set (cls ?e)" "u ∉ R" "small L ?e u" and l': "l' ∈ set (clits ?e u)"
    have ud: "u ∈ db_refs cs" using u se by (simp add: db_refs_def)
    show "lit_neg l' ∉ set (take B (trail ?e))"
    proof (cases "u = r")
      case True then show ?thesis using bfr l' ce[OF ud] sub se by auto
    next
      case False
      have "small L cs u" using u(3) ce[OF ud] False by (simp add: small_def)
      then show ?thesis using bf u l' ce[OF ud] False se unfolding bfree_def by auto
    qed
  qed
qed

section ‹Lazy removal under ‹swfB› (size-2 branch, SR3_DESIGN.md 2(a))›

lemma swfBD:
  assumes "swfB L B H R X Z cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 (SD R cs)" "SW5 R X Z cs" "W6 (SD R cs)" "SWX (X ∪ Z) cs"
    "W7B L B (SD R cs)" "W8 cs" "W9 cs" "W10 (SD R cs)" "SW11 H cs"
  using assms by (simp_all add: swfB_def swf_m7_def)

lemma swfB_okF: "swfB L B H R X Z cs ⟹ swf H R X Z (cs⦇ok := False⦈)"
  by (simp add: swfB_def swf_m7_okF)

lemma lk_val_okF: "lk_val (cs⦇ok := b⦈) r = lk_val cs r"
  by (simp add: lk_val_def)

text ‹Copy of ‹ms_solver_remove_clause'_swf› (SBCP) under ‹swfB›.›
corollary ms_solver_remove_clause'_swfB:
  assumes rep: "solver_rep s p cs" and w: "swfB L B H R X Z cs" and rc: "r ∈ set (cls cs)" and rR: "r ∉ R"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (remove_eff cs r) ∧ α (remove_eff cs r) = α cs ∧
       swfB L B H (insert r R) X Z (remove_eff cs r)) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  have w0: "swf H R X Z (cs⦇ok := False⦈)" by (rule swfB_okF[OF w])
  have rdb: "r ∈ db_refs cs" using rc by (simp add: db_refs_def)
  have lr: "length (rsn cs) = nv cs" using swfBD(1)[OF w] by (simp add: W0_def)
  have "lk_val (cs⦇ok := False⦈) r ⟷ locked (cs⦇ok := False⦈) r"
    by (rule swf_lk_val[OF w0]) (use rdb rR in simp_all)
  then have e: "rm_eff cs r (lk_val cs r) = remove_eff cs r" by (simp add: lk_val_okF locked_okF remove_eff_rm)
  have aw: "arena_wf' (ar cs)" using SW5_arena[OF swfBD(6)[OF w]] .
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_remove_clause'_spec_x[OF rep aw lr]])
       (use e swfB_remove[OF w rc rR lk] in ‹auto simp: rm_post_def›)
qed

text ‹Copies of ‹srm_tail› and ‹ms_simp_remove_clause'_spec› (Simp_Clause)
  under ‹swfB›: the proofs use the invariant only through these facts and the
  final base call.›

lemma srm_tailB:
  assumes ru: "sr.simp_rep u q ss1" and sdu: "sdisj q u"
    and w: "swfB L B H R X Z (sb ss1)" and xc: "x ∈ set (cls (sb ss1))" and xR: "x ∉ R"
    and lk: "locked (sb ss1) x ⟹ lv (sb ss1) (lit_var (clits (sb ss1) x ! 0)) = 0"
    and Q1: "⋀t. simp_step q u t ⟹ sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss1) x⦈) ⟹
               swfB L B H (insert x R) X Z (remove_eff (sb ss1) x) ⟹ α (remove_eff (sb ss1) x) = α (sb ss1) ⟹
               Q (Result 1) t"
    and Q0: "⋀t. Dead t (bp q) ⟹ Q (Result 0) t"
  shows "ms_solver_remove_clause' (bp q) x ∙ u ⦃Q⦄"
proof -
  note rb = sr.simp_rep_base[OF ru]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_remove_clause'_sk[OF sskeep_refl[OF sdu]]
                                                                ms_solver_remove_clause'_swfB[OF rb w xc xR lk]]])
    subgoal by assumption
    apply (elim conjE disjE)
    subgoal premises p for res t
    proof -
      have "sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss1) x⦈) ∧ simp_step q u t"
        by (rule simp_rep_sstep[OF ru p(2) p(4) sskeep_ssded[OF p(1)]]) simp
      then show ?thesis using p Q1 by simp
    qed
    subgoal using Q0 by simp
    done
qed


lemma ms_simp_remove_clause'_specB:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "swfB L B H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t.
     (res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. (if s_use_simp ss then rml (clits (sb ss) x) (nv (sb ss)) ss ss1 else ss1 = ss) ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             swfB L B H (insert x R) X Z (remove_eff (sb ss) x) ∧ α (remove_eff (sb ss) x) = α (sb ss))) ∨
     (res = Result 0 ∧ Dead t (bp q))⦄"
proof -
  let ?cs = "sb ss" and ?A = "ar (sb ss)"
  let ?LL = "clits (sb ss) x"
  note W = swfBD[OF w]
  have nf: "¬ failed ?cs" using W(1) by (simp add: W0_def)
  have nv31: "nv ?cs < 2^31" using W(1) by (simp add: W0_def ms_int_max_def)
  have nv30: "nv ?cs < 2^30" using W(1) by (simp add: W0_def ms_int_max_def)
  have xdb: "x ∈ db_refs ?cs" using xc by (simp add: db_refs_def)
  note C = SW5_clause[OF W(6) xdb xR]
  have aw: "arena_wf' ?A" by (rule SW5_arena[OF W(6)])
  note rb = sr.simp_rep_base[OF r]
  define cp where "cp = cpt s (sar (bp q)) ?A x"
  note CP = clause_ptr_w2[OF rb aw C(2), folded cp_def]
  have lv: "∀l∈set ?LL. valid_lit (nv ?cs) l" by (rule C(5))
  have nn: "∀l∈set (c_lits (aclause ?A x)). 0 ≤ l" using lv by (simp add: clits_def cl_def valid_lit_def)
  have cfp: "clause_fp s cp ⊆ sfp s (bp q)"
    using arena_mclause_w2[OF r aw C(2) nn] CP(2) cblk_sfp unfolding mclause_def cp_def by blast
  have fl: "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = False" using simp_rep_failed[OF r] nf by simp
  define RI where "RI i u ⟷ unat i ≤ length ?LL ∧ sdisj q u ∧
     (∃ssi. sr.simp_rep u q ssi ∧ sostep q s u ∧ rml (take (unat i) ?LL) (nv ?cs) ss ssi)"
    for i :: "64 word" and u
  have gc: "ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) x s = Some cp"
    using get_const_w2[OF r aw] C(2) unfolding cp_def base_arena_ptr by simp
  show ?thesis
    unfolding ms_simp_remove_clause'_def
    supply gc[simp] CP(2)[simp] fl[simp]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal by (rule CP(3))
    defer
    subgoal premises P
      apply (rule srm_tailB[OF r sd w xc xR])
      subgoal by (rule lk)
      subgoal for t
        apply runs_to_vcg
        using P simp_rep_use_simp[OF r] by auto
      subgoal by runs_to_vcg simp
      done
    subgoal premises P
      apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length ?LL - unat i)" and
              I="λr u. (∀i. r = Result i ⟶ RI i u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead u (bp q))"])
      subgoal by simp
      subgoal using sd r by (simp add: RI_def)
      subgoal premises E for i u
      proof -
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          using E(2) unfolding RI_def by auto
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ie: "unat i = length ?LL" using E(1) il ls by (simp add: word_less_nat_alt)
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv O[OF us] by (auto simp: valid_lit_def dest: in_set_takeD)
        have bs: "sb ssi = sb ss" using rml_ok[OF rm lvo] by (auto simp: rml_ok_def)
        have rm': "rml ?LL (nv ?cs) ss ssi" using rm ie by simp
        show ?thesis
          apply simp
          apply runs_to_vcg
          apply (rule srm_tailB[OF ru sdu, where L=L and B=B and H=H and R=R and X=X and Z=Z])
          subgoal using w bs by simp
          subgoal using xc bs by simp
          subgoal by (rule xR)
          subgoal using lk bs by simp
          subgoal for t
            apply runs_to_vcg
            using bs rm' us so sostep_simp_step[OF r so] by (auto intro!: exI[of _ ssi] intro: simp_step_trans)
          subgoal by runs_to_vcg simp
          done
      qed
      subgoal for e u by runs_to_vcg auto
      subgoal premises B for i u
      proof -
        have RI: "RI i u" using B(2) by simp
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          using RI unfolding RI_def by blast
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        note Oc = O[OF us]
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ilt: "unat i < length ?LL" using B(1) ls by (simp add: word_less_nat_alt)
        define l where "l = ?LL ! unat i"
        have vl: "valid_lit (nv ?cs) l" using lv ilt by (simp add: l_def)
        note CR = clause_cell_read[OF cr, of i, folded clits_def, OF ilt, folded l_def]
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv Oc by (auto simp: valid_lit_def dest: in_set_takeD)
        obtain N OC D HS IX where ei: "ssi = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
          and lN: "length N = length (s_nocc ss)" and lOC: "length OC = length (s_occ ss)"
          and IXc: "take (unat i) ?LL = [] ⟶ IX = s_eix ss" "take (unat i) ?LL ≠ [] ⟶ length IX ≤ nv ?cs"
          using rml_ok[OF rm lvo] unfolding rml_ok_def by (elim exE conjE) (rule that, assumption+)
        have lIX: "length IX ≤ nv ?cs" using IXc L(2) by (cases "take (unat i) ?LL = []") simp_all
        have l0a: "0 ≤ l" "nat l < 2 * nv ?cs" using valid_lit_idx[OF vl] by linarith+
        have e1: "int (nat l) < int (2 * nv ?cs)" using l0a(2) by (simp only: of_nat_less_iff)
        have e2: "int (nv ?cs) < 2^30" using nv30 by simp
        have l0: "0 ≤ l" "nat l < 2 * nv ?cs" "l < 2^31" using l0a e1 e2 by simp_all
        have rN: "s_nocc ssi = N" using ei by simp
        have NL: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))) = 2 * nv ?cs"
          using simp_rep_sivec_len[OF ru, of SNocc] rN lN L(1) by simp
        have nlN: "nat l < length N" using lN L(1) l0 by simp
        have irN: "irange N" using sr.simp_rep_ivec[OF ru, of SNocc] rN by (simp add: irep_def)
        have NC: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) ∧
                  heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) =
                    word_of_int (N ! nat l)"
          using simp_rep_scell[OF ru l0(1), of SNocc] rN nlN by simp
        have NCs: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l))) =
                    N ! nat l" using NC irange_sint[OF irN nlN] by simp
        have szt: "(MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q)) ≤ SCAST(32 signed → 64) (word_of_int l)) = False"
          using size_le_scast_s[OF l0(1,3), of "MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))"] NL l0(2) by simp
        have sdv: "l sdiv 2 = int (lit_var l)" using l0(1) by (simp add: sdiv2_nonneg lit_var_def)
        show ?thesis
          supply CR[THEN conjunct1, simp] CR[THEN conjunct2, THEN conjunct1, simp] NC[THEN conjunct1, simp]
            NCs[simp] szt[simp] sdv[simp] clause_rep_valid[OF cr, simp] sr.simp_rep_valid[OF ru, simp]
          apply runs_to_vcg
          subgoal by (simp add: INT_MAX_def)
          subgoal using vl nv30 by (simp add: valid_lit_def INT_MAX_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead by (auto simp: sfailed_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead by (auto simp: sfailed_def)
          subgoal using irN nlN by (auto simp: irange_def INT_MAX_def)
          subgoal using irN nth_mem[OF nlN] by (fastforce simp: irange_def INT_MAX_def)
          subgoal premises G
          proof -
            let ?p = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)"
            let ?u1 = "heap_w32_update (λh. h(?p := heap_w32 u ?p - 1)) u"
            let ?v = "lit_var l"
            have pos: "0 < N ! nat l" using G by auto
            have nlN': "nat l < length (s_nocc ssi)" using rN nlN by simp
            note NW = simp_rep_nocc_write_so[OF ru l0(1) nlN', of "heap_w32 u ?p - 1"]
            have sw: "sint (heap_w32 u ?p - 1) = N ! nat l - 1" using sint_minus1[of "heap_w32 u ?p"] NCs pos by simp
            define ss1 where "ss1 = ssi⦇s_nocc := N[nat l := N ! nat l - 1]⦈"
            have r1: "sr.simp_rep ?u1 q ss1" and so1: "sostep q u ?u1" using NW sw rN unfolding ss1_def by auto
            have sd1: "sdisj q ?u1" using sdu by simp
            have vb: "int ?v < 2^31" using vl nv30 by (simp add: valid_lit_def)
            have b1: "sb ss1 = sb ss" using ei by (simp add: ss1_def)
            have L1: "length (s_nocc ss1) = 2 * nv (sb ss1)" using lN L(1) ei b1 by (simp add: ss1_def)
            have L2: "length (s_eix ss1) ≤ nv (sb ss1)" using lIX ei b1 by (simp add: ss1_def)
            have L3: "nv (sb ss1) < 2^31" using nv31 b1 by simp
            have sv1: "svar_ok ss1 (int ?v)" using b1 nf vl Oc ei by (simp add: ss1_def svar_ok_def valid_lit_def)
            have us1: "s_use_simp ss1" using us ei by (simp add: ss1_def)
            have i1: "unat (i + 1) = Suc (unat i)"
              by (rule unat_Suc2) (use B(1) word_order.extremum[of "lsize u cp"] in ‹auto›)
            have tk: "take (Suc (unat i)) ?LL = take (unat i) ?LL @ [l]"
              using ilt by (simp add: take_Suc_conv_app_nth l_def)
            show ?thesis
              unfolding w32_upd_dec
              apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_update_elim_heap'_sk[OF sskeep_refl[OF sd1]]
                                             ms_simp_update_elim_heap'_spec[OF r1 sd1 vb ed L1 L2 L3]]])
              subgoal premises H for res t
              proof -
                have sk: "sskeep q ?u1 t" using H by simp
                obtain HS IX where lx: "length IX ≤ nv (sb ss1)" and
                  C: "(res = Result 1 ∧ sostep q ?u1 t ∧ sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)) ∨
                      (res = Result 0 ∧ sr.SDead t q)"
                  using H sv1 us1 by (auto simp: sfailed_def)
                from C show ?thesis
                proof (elim disjE conjE)
                  assume a: "res = Result 0" "sr.SDead t q"
                  show ?thesis unfolding a(1) apply simp apply runs_to_vcg using SDead_Dead[OF a(2)] by simp
                next
                  assume a: "res = Result 1" "sostep q ?u1 t" "sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)"
                  define ss2 where "ss2 = ss1⦇s_eheap := HS, s_eix := IX⦈"
                  have r2: "sr.simp_rep t q ss2" using a(3) by (simp add: ss2_def)
                  have sd2: "sdisj q t" by (rule sskeep_sdisj[OF sk])
                  have sv2: "svar_ok ss2 (int ?v)" "nat (int ?v) < length (s_occ ss2)"
                    using sv1 Oc lOC ei vl by (simp_all add: ss2_def ss1_def svar_ok_def valid_lit_def)
                  have dd: "snd (s_occ ss2 ! ?v) = snd (s_occ ssi ! ?v)" by (simp add: ss2_def ss1_def)
                  have e2: "ss2 = ssi⦇s_nocc := (s_nocc ssi)[nat l := s_nocc ssi ! nat l - 1], s_eheap := HS, s_eix := IX⦈"
                    using rN by (simp add: ss2_def ss1_def)
                  have so2: "sostep q s t" using sostep_trans[OF sostep_trans[OF so so1] a(2)] .
                  have RIok: "RI (i + 1) t2" if "sdisj q t2" "sr.simp_rep t2 q ss3" "sostep q t t2"
                    "ss3 = (if snd (s_occ ssi ! ?v) then ss2 else smudge_eff ss2 ?v)" for t2 ss3
                  proof -
                    have "rml_step l (nv ?cs) ssi ss3" unfolding that(4) e2 by (rule rml_step_I[OF lx[unfolded b1]])
                    then have "rml (take (unat (i + 1)) ?LL) (nv ?cs) ss ss3" using rm i1 tk rml_snoc by auto
                    then show ?thesis unfolding RI_def using that(1-3) i1 ilt sostep_trans[OF so2 that(3)] by auto
                  qed
                  have ms: "((i + 1, t2), i, u) ∈ measure (λ(i, u). length ?LL - unat i)" for t2
                    using i1 ilt by simp
                  show ?thesis
                    unfolding a(1)
                    apply simp
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_smudge'_sk[OF sskeep_refl[OF sd2]]
                                                   ms_simp_smudge'_so[OF r2 vb]]])
                    subgoal premises S for res2 t2
                    proof -
                      have sd3: "sdisj q t2" using S sskeep_sdisj by blast
                      show ?thesis
                      proof (cases "snd (s_occ ss2 ! ?v)")
                        case True
                        then have "res2 = Result 1" "t2 = t" using S sv2 by auto
                        then show ?thesis apply simp apply runs_to_vcg
                          using RIok[of t ss2] sd2 r2 True dd ms clause_rep_valid[OF sostep_clause[OF r so2 CP(1) cfp]] by auto
                      next
                        case False
                        then have "(res2 = Result 1 ∧ sostep q t t2 ∧ sr.simp_rep t2 q (smudge_eff ss2 ?v)) ∨
                                   (res2 = Result 0 ∧ sr.SDead t2 q)" using S sv2 by auto
                        then show ?thesis
                        proof (elim disjE conjE)
                          assume b: "res2 = Result 1" "sostep q t t2" "sr.simp_rep t2 q (smudge_eff ss2 ?v)"
                          have so3: "sostep q s t2" by (rule sostep_trans[OF so2 b(2)])
                          show ?thesis unfolding b(1) apply simp apply runs_to_vcg
                            using RIok[of t2 "smudge_eff ss2 ?v"] sd3 b False dd ms
                              clause_rep_valid[OF sostep_clause[OF r so3 CP(1) cfp]] by auto
                        next
                          assume b: "res2 = Result 0" "sr.SDead t2 q"
                          show ?thesis unfolding b(1) apply simp apply runs_to_vcg using SDead_Dead[OF b(2)] by simp
                        qed
                      qed
                    qed
                    done
                qed
              qed
              done
          qed
          done
      qed
      done
    done
qed

corollary ms_simp_remove_clause'_spec_kB:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "swfB L B H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. (if s_use_simp ss then rml (clits (sb ss) x) (nv (sb ss)) ss ss1 else ss1 = ss) ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             swfB L B H (insert x R) X Z (remove_eff (sb ss) x) ∧ α (remove_eff (sb ss) x) = α (sb ss))) ∨
     (res = Result 0 ∧ Dead t (bp q)))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_simp_remove_clause'_sk[OF k]
        ms_simp_remove_clause'_specB[OF r sskeep_sdisj[OF k] ed w xc xR lk L O]])


section ‹Strengthening a freed slot (size-2 branch after removal, SR4)›

text ‹After ‹ms_simp_remove_clause› the clause ‹r› is in ‹R› (freed, not
  alive); ‹ms_clause_strengthen› then shrinks its slot.  Only ‹arena_wf'›
  (SR4 relaxation, ‹arena_wf'_strengthen_any›) and the slot marks see the
  change.  Hypothesis ‹pos›: the freed clause still has its original
  literals, which were valid while it was live (removal does not touch
  them).›
theorem swfB_str_freed:
  assumes w: "swfB L B H R X Z cs" and rR: "r ∈ R" and pos: "∀x∈set (clits cs r). 0 ≤ x"
  shows "swfB L B H R X Z (str_eff cs r l)" and "bfree L B' R cs ⟹ bfree L B' R (str_eff cs r l)"
proof -
  let ?c = "str_eff cs r l" and ?A = "ar cs"
  let ?f = "λS::aslot. S⦇s_cl := str_cl (aclause ?A r) l⦈"
  note W = swfBD[OF w]
  have W5: "SW5 R X Z cs" by (rule W(6))
  have aw: "arena_wf' ?A" by (rule SW5_arena[OF W5])
  have P: "arena_wf' ?A ∧ (∀s∈set (a_slots ?A). ¬ s_reloced s) ∧ distinct (cls cs @ lrn cs) ∧
     R ⊆ set (cls cs) ∧ (∀r∈R. r ∈ arefs ?A ∧ ¬ alive ?A r) ∧
     {r. alive ?A r} = db_refs (SD R cs) ∪ X ∪ Z ∧
     X ∩ Z = {} ∧ X ∩ db_refs cs = {} ∧ Z ∩ db_refs cs = {} ∧
     (∀r∈set (cls cs). ¬ c_learnt (cl cs r)) ∧ (∀r∈set (lrn cs). c_learnt (cl cs r)) ∧
     (∀r∈db_refs (SD R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0) ∧
     (∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0) ∧
     (∀s∈set (a_slots ?A). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1)"
    using W5 unfolding SW5_def by blast
  have Rf: "∀r∈R. r ∈ arefs ?A ∧ ¬ alive ?A r" using W5 by (simp add: SW5_def)
  have ra: "r ∈ arefs ?A" and nal: "¬ alive ?A r" using Rf rR by simp_all
  note E = str_cl_eff[OF aw ra, where l=l]
  have rl: "r ∉ set (lrn cs)" using P rR by auto
  have ndb: "r ∉ db_refs (SD R cs)" using rR rl by (simp add: db_refs_drop)
  have al_ar: "alive ?A u ⟹ u ∈ arefs ?A" for u by (simp add: alive_def)
  have cl_al: "alive ?A u ⟹ cl ?c u = cl cs u" "alive ?A u ⟹ clits ?c u = clits cs u" for u
    using E(2)[of u] E(5)[of u] al_ar[of u] nal by (auto simp: clits_def)
  have db_al: "u ∈ db_refs (SD R cs) ⟹ alive ?A u" for u using P by blast
  have cls_ar: "u ∈ set (cls cs) ⟹ u ∈ arefs ?A" for u
    using P al_ar db_al[of u] by (cases "u ∈ R") (auto simp: db_refs_drop)
  have lrn_al: "u ∈ set (lrn cs) ⟹ alive ?A u" for u using db_al by (simp add: db_refs_drop)
  have cl_cls: "u ∈ set (cls cs) ⟹ c_learnt (cl ?c u) = c_learnt (cl cs u)" for u
    using E(1) E(2)[OF _ cls_ar] by (cases "u = r") simp_all
  have Aeq: "{r. alive ?A r} = db_refs (SD R cs) ∪ X ∪ Z" using W5 by (simp add: SW5_def)
  have X_al: "u ∈ X ⟹ alive ?A u" for u using Aeq by blast
  have Xf: "∀u∈X. length (clits cs u) = 1 ∧ ¬ c_learnt (cl cs u) ∧ c_mark (cl cs u) = 0"
    using W5 by (simp add: SW5_def)
  have dbc: "∀u∈set (cls cs) - R ∪ set (lrn cs). clits ?c u = clits cs u"
    using cl_al db_al by (simp add: db_refs_drop)
  have pos': "∀x∈set (c_lits (aclause ?A r)). 0 ≤ x" using pos by (simp add: clits_def cl_def)
  have aw': "arena_wf' (ar ?c)" using arena_wf'_strengthen_any[OF aw ra pos'] by (simp add: str_eff_def)
  have sl: "set (a_slots (ar ?c)) ⊆ insert (?f (a_slots ?A ! aidx ?A r)) (set (a_slots ?A))"
    using aupd_set[of ?A r ?f] by (simp add: str_eff_def)
  have mem: "a_slots ?A ! aidx ?A r ∈ set (a_slots ?A)" by (rule aupd_slot_mem_w2[OF aw ra])
  have W5': "SW5 R X Z ?c"
    unfolding SW5_def
  proof (intro conjI)
    show "arena_wf' (ar ?c)" by (rule aw')
    show "∀s∈set (a_slots (ar ?c)). ¬ s_reloced s" using sl P mem by auto
    show "distinct (cls ?c @ lrn ?c)" "R ⊆ set (cls ?c)" using P by simp_all
    show "∀r∈R. r ∈ arefs (ar ?c) ∧ ¬ alive (ar ?c) r" using P E(3,4) by simp
    show "{r. alive (ar ?c) r} = db_refs (SD R ?c) ∪ X ∪ Z" using P E(4) by (simp add: db_refs_drop)
    show "X ∩ Z = {}" "X ∩ db_refs ?c = {}" "Z ∩ db_refs ?c = {}" using P by simp_all
    show "∀u∈set (cls ?c). ¬ c_learnt (cl ?c u)" using P cl_cls by simp
    show "∀u∈set (lrn ?c). c_learnt (cl ?c u)" using P cl_al lrn_al by simp
    show "∀u∈db_refs (SD R ?c). 2 ≤ length (clits ?c u) ∧ distinct (map lit_var (clits ?c u)) ∧
            (∀l∈set (clits ?c u). valid_lit (nv ?c) l) ∧ c_mark (cl ?c u) = 0"
      using P cl_al db_al by (simp add: db_refs_drop)
    show "∀u∈X. length (clits ?c u) = 1 ∧ ¬ c_learnt (cl ?c u) ∧ c_mark (cl ?c u) = 0"
      using Xf cl_al X_al by simp
    show "∀s∈set (a_slots (ar ?c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume "s ∈ set (a_slots (ar ?c))"
      then have "s ∈ set (a_slots ?A) ∨ s = ?f (a_slots ?A ! aidx ?A r)" using sl by blast
      then show "(s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
      proof
        assume "s = ?f (a_slots ?A ! aidx ?A r)"
        then show ?thesis using P mem by (simp add: aclause_def)
      qed (use P in blast)
    qed
  qed
  have W4': "W4 (SD R ?c)"
    using W(5) E(4) cl_al unfolding W4_def by (simp add: db_refs_drop lv_def)
  have W6': "W6 (SD R ?c)"
    using W(7) E(3,4) cl_al dbc unfolding W6_def by (simp add: db_refs_drop)
  have W10': "W10 (SD R ?c)"
  proof -
    have "(∑u∈set (filter (λu. u ∉ R) (cls cs)). length (clits ?c u)) = (∑u∈set (filter (λu. u ∉ R) (cls cs)). length (clits cs u))"
      by (rule sum.cong) (use cl_al db_al in ‹auto simp: db_refs_drop›)
    moreover have "(∑u∈set (lrn cs). length (clits ?c u)) = (∑u∈set (lrn cs). length (clits cs u))"
      by (rule sum.cong) (use cl_al lrn_al in auto)
    ultimately show ?thesis using W(12) unfolding W10_def by simp
  qed
  have o: "W0 ?c" "W1 ?c" "W2 ?c" "W8 ?c" "W9 ?c" "SWX (X ∪ Z) ?c" "SW11 H ?c"
    using W by (simp_all add: W0_def W1_def W2_def W8_def W9_def SW11_def SWX_def dl_def level_at_def str_eff_def)
  have o3: "W3 ?c" using W(4) W3_cong[of ?c cs] by simp
  have m7: "swf_m7 H R X Z ?c"
    unfolding swf_m7_def using o o3 W5' W4' W6' W10' by simp
  have W7: "W7B L B (SD R ?c)"
    unfolding W7B_def
  proof
    assume "ok (SD R ?c)"
    then have wi: "wl_invB L B (qh cs) (SD R cs)" using W(9) by (simp add: W7B_def)
    have "wl_invB L B (qh cs) (SD R ?c)"
      by (rule wl_invB_sub[of L B "qh cs" "SD R cs" "SD R ?c", OF _ _ _ ballI])
         (use wi cl_al db_al in ‹simp_all add: db_refs_drop lv_def fun_eq_iff›)
    then show "wl_invB L B (qh (SD R ?c)) (SD R ?c)" by simp
  qed
  show "swfB L B H R X Z ?c" using m7 W7 by (simp add: swfB_def)
  assume bf: "bfree L B' R cs"
  show "bfree L B' R ?c"
    unfolding bfree_def
  proof (intro ballI impI)
    fix u l' assume u: "u ∈ set (cls ?c)" "u ∉ R" "small L ?c u" and l': "l' ∈ set (clits ?c u)"
    have ua: "alive ?A u" using db_al u by (simp add: db_refs_drop)
    have sm0: "small L cs u" using u(3) cl_al[OF ua] by (simp add: small_def)
    show "lit_neg l' ∉ set (take B' (trail ?c))"
      using bf u(1,2) sm0 l' cl_al[OF ua] unfolding bfree_def by auto
  qed
qed

end
