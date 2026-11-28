(* SIMP_PLAN WP4 (SBCP): the clause attachment / detachment / removal /
   satisfied / locked specifications of BCP2.thy and BCP3.thy restated under
   the simp-phase invariant swf H R X Z (theories/Simp_State.thy) instead of
   solver_wf (drop_refs R cs).  See isabelle/WP4_AUDIT.md.

   - swf uses arena_wf' (slack csize <= s_aw, finding SR1), so the heap-level
     specs of attach, detach, satisfied and locked are used in their
     arena_wf' copies (<name>_w2, Arena_Wf2.thy); only the side conditions
     (cwt_ok, dstrict_ok, lk_ok, ...) are re-derived from swf.
   - ms_solver_remove_clause'_spec assumes "not a_xfield" (only to show
     arena_wf after the mark write); it is re-proved here without that
     premise and under arena_wf' (arena_wf'_mark1_x, rm_fin_spec_x, rm_tail_spec_x,
     ms_solver_remove_clause'_spec_x), since the simplifier arena has the
     extra field.
   - The pure preservation lemmas attach_wf / remove_wf0 are re-proved for
     swf (attach_swf, remove_swf).  Lazy removal adds the clause to R.

   Two constants named drop_refs exist: BCP_Steps.drop_refs (filters cls and
   lrn) and Simp_State.drop_refs (filters cls only, used by swf).  They agree
   under SW5 (SW5_SD_BD); below SD and BD abbreviate them. *)
theory SBCP
  imports "MiniSat_AC2.BCP3" Arena_Wf2 "../theories/Simp_State"
begin

abbreviation SD :: "32 word set ⇒ cst ⇒ cst" where "SD ≡ Simp_State.drop_refs"
abbreviation BD :: "32 word set ⇒ cst ⇒ cst" where "BD ≡ BCP_Steps.drop_refs"

section ‹Basic consequences of ‹swf››

lemma SW5_SD_BD: "SW5 R X Z cs ⟹ SD R cs = BD R cs"
proof -
  assume w: "SW5 R X Z cs"
  have "filter (λr. r ∉ R) (lrn cs) = lrn cs" using SW5_R_lrn[OF w] by (auto simp: filter_id_conv)
  then show ?thesis by (simp add: Simp_State.drop_refs_def BCP_Steps.drop_refs_def)
qed

lemma SD_db: "r ∈ db_refs cs ⟹ r ∉ R ⟹ r ∈ db_refs (SD R cs)"
  by (auto simp: db_refs_drop db_refs_def)

lemma SW5_arena: "SW5 R X Z cs ⟹ arena_wf' (ar cs)"
  by (simp add: SW5_def)

lemma SW5_clause:
  assumes "SW5 R X Z cs" "r ∈ db_refs cs" "r ∉ R"
  shows "alive (ar cs) r" "r ∈ arefs (ar cs)" "2 ≤ length (clits cs r)" "distinct (map lit_var (clits cs r))"
    "∀l∈set (clits cs r). valid_lit (nv cs) l" "c_mark (cl cs r) = 0"
proof -
  have d: "r ∈ db_refs (SD R cs)" by (rule SD_db[OF assms(2,3)])
  show "alive (ar cs) r" using assms(1) d unfolding SW5_def by blast
  then show "r ∈ arefs (ar cs)" by (simp add: alive_def)
  show "2 ≤ length (clits cs r)" "distinct (map lit_var (clits cs r))"
    "∀l∈set (clits cs r). valid_lit (nv cs) l" "c_mark (cl cs r) = 0"
    using assms(1) d unfolding SW5_def by blast+
qed

lemma SW5_l01:
  assumes "SW5 R X Z cs" "r ∈ db_refs cs" "r ∉ R"
  shows "clits cs r ! 0 ≠ clits cs r ! 1" "lit_var (clits cs r ! 0) ≠ lit_var (clits cs r ! 1)"
    "valid_lit (nv cs) (clits cs r ! 0)" "valid_lit (nv cs) (clits cs r ! 1)"
    "clits cs r ! 0 ∈ set (clits cs r)" "clits cs r ! 1 ∈ set (clits cs r)"
proof -
  note C = SW5_clause[OF assms]
  have len: "2 ≤ length (clits cs r)" and d: "distinct (map lit_var (clits cs r))"
    and v: "∀l∈set (clits cs r). valid_lit (nv cs) l" using C by auto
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

lemma swf_arena: "swf H R X Z cs ⟹ arena_wf' (ar cs)"
  using SW5_arena[OF swfD(6)] .

lemma swf_ref_ne_undef: "swf H R X Z cs ⟹ r ∈ db_refs cs ⟹ r ∉ R ⟹ r ≠ cref_undef"
  using arena_ref_ne_undef_w2[OF swf_arena SW5_clause(2)[OF swfD(6)]] by blast

section ‹Side conditions of the heap-level specs›

lemma swf_cwt_ok:
  assumes w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "cwt_ok cs r"
proof -
  note W0 = swfD(1)[OF w] and W5 = swfD(6)[OF w]
  have lw: "length (cst.wl cs) = 2 * nv cs" and nf: "¬ failed cs" using W0 by (simp_all add: W0_def)
  note C = SW5_clause[OF W5 rdb]
  note V = SW5_l01(3,4)[OF W5 rdb]
  have i0: "0 ≤ clits cs r ! 0" using valid_lit_idx(2)[OF V(1)] by (metis of_nat_0_le_iff)
  have i1: "0 ≤ clits cs r ! 1" using valid_lit_idx(2)[OF V(2)] by (metis of_nat_0_le_iff)
  show "cwt_ok cs r"
    unfolding cwt_ok_def
    using nf C(2,3) i0 i1 valid_lit_idx(1)[OF V(1)] valid_lit_idx(1)[OF V(2)] valid_lit_neg_idx(1)[OF V(1)]
      valid_lit_neg_idx(1)[OF V(2)] lw
    by simp
qed

lemma swf_dstrict_ok:
  assumes w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "dstrict_ok cs r"
proof -
  note W5 = swfD(6)[OF w] and W6 = swfD(7)[OF w]
  have rdb': "r ∈ db_refs (SD R cs)" by (rule SD_db[OF rdb])
  define A where "A = nat (lit_neg (clits cs r ! 0))"
  define B where "B = nat (lit_neg (clits cs r ! 1))"
  note L = SW5_l01[OF W5 rdb]
  have AB: "A ≠ B" using nat_lit_neg_inj[OF L(3,4)] L(1) by (simp add: A_def B_def)
  have cnt: "count_list (map wref (fst (cst.wl cs ! A))) r = 1" "count_list (map wref (fst (cst.wl cs ! B))) r = 1"
    using W6 rdb' by (auto simp: W6_def A_def B_def)
  have inA: "r ∈ set (map wref (fst (cst.wl cs ! A)))" and inB: "r ∈ set (map wref (fst (cst.wl cs ! B)))"
    using cnt by (metis count_list_0_iff zero_neq_one)+
  have "wl_rm A r (cst.wl cs) ! B = cst.wl cs ! B" using AB by (simp add: wl_rm_def)
  then show ?thesis using inA inB unfolding dstrict_ok_def Let_def A_def[symmetric] B_def[symmetric]
    by (simp add: wfind_lt_iff)
qed

lemma swf_lk_val:
  assumes w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "lk_val cs r ⟷ locked cs r"
proof -
  note L = SW5_l01[OF swfD(6)[OF w] rdb]
  have tl: "lbool_eq (lit_value (ass cs) (clits cs r ! 0)) 0 ⟷ true_lit cs (clits cs r ! 0)"
    using L_VAL(1)[OF swfD(1)[OF w] swfD(2)[OF w], of "clits cs r ! 0"] L(3) by (simp add: true_lit_def)
  have nu: "r ≠ cref_undef" by (rule swf_ref_ne_undef[OF w rdb])
  show ?thesis using tl nu by (auto simp: lk_val_def locked_def)
qed

lemma swf_lk_ok:
  assumes w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "lk_ok cs r"
  using swf_cwt_ok[OF w rdb] SW5_l01(3)[OF swfD(6)[OF w] rdb] by (auto simp: lk_ok_def cwt_ok_def valid_lit_def)

section ‹Detachment, ‹locked›, ‹satisfied› (heap specs reused)›

corollary ms_solver_detach_clause'_lazy_swf:
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "ms_solver_detach_clause' p r 0 ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (detach_eff cs r) ∧ α (detach_eff cs r) = α cs) ∨ (res = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_detach_clause'_spec_w2[OF rep swf_arena[OF w]]])
     (use swf_cwt_ok[OF w rdb] in ‹auto simp: det_post_def›)

corollary ms_solver_detach_clause'_strict_swf:
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and st: "st ≠ 0"
  shows "ms_solver_detach_clause' p r st ∙ s ⦃λres t. sstep s p {} t ∧
     res = Result 1 ∧ solver_rep t p (detach_strict_eff cs r)⦄"
  by (rule runs_to_weaken[OF ms_solver_detach_clause'_spec_w2[OF rep swf_arena[OF w]]])
     (use swf_cwt_ok[OF w rdb] swf_dstrict_ok[OF w rdb] st in ‹auto simp: det_post_def›)

corollary ms_solver_locked'_swf:
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_locked' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if locked cs r then 1 else 0)⦄"
proof -
  have lr: "length (rsn cs) = nv cs" using swfD(1)[OF w] by (simp add: W0_def)
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_locked'_spec_w2[OF rep swf_arena[OF w] lr vo lo]])
       (use swf_lk_ok[OF w rdb] swf_lk_val[OF w rdb] in ‹simp add: lk_post_def›)
qed

corollary ms_solver_satisfied'_swf:
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_satisfied' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if sat_root cs r then 1 else 0)⦄"
proof -
  have ok: "¬ failed cs" "r ∈ arefs (ar cs)" using swf_cwt_ok[OF w rdb] by (simp_all add: cwt_ok_def)
  have vl: "∀l∈set (clits cs r). valid_lit (nv cs) l" using SW5_clause(5)[OF swfD(6)[OF w] rdb] .
  have sc: "sat_scan cs (clits cs r) = Some (sat_root cs r)"
  proof -
    have "lbool_eq (lit_value (ass cs) l) 0 ⟷ true_lit cs l" if "l ∈ set (clits cs r)" for l
      using L_VAL(1)[OF swfD(1)[OF w] swfD(2)[OF w], of l] vl that by (simp add: true_lit_def)
    then show ?thesis using sat_scan_valid[of "clits cs r" cs] vl by (auto simp: valid_lit_def sat_root_def)
  qed
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_satisfied'_spec_w2[OF rep swf_arena[OF w] vo lo]])
       (use ok sc in ‹simp add: sat_post_def›)
qed

section ‹Attachment›

text ‹‹swf› without the two-watched-literal conjunct W7.›
definition swf_m7 :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ bool" where
  "swf_m7 H R X Z cs ⟷
     W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 (SD R cs) ∧ SW5 R X Z cs ∧
     W6 (SD R cs) ∧ SWX (X ∪ Z) cs ∧ W8 cs ∧ W9 cs ∧ W10 (SD R cs) ∧ SW11 H cs"

lemma swf_m7_iff: "swf H R X Z cs ⟷ swf_m7 H R X Z cs ∧ W7 (SD R cs)"
  by (auto simp: swf_def swf_m7_def)

text ‹W6 and W10 after attaching ‹r›, from the clause facts of ‹r› and the
  database partition only (the part of ‹attach_wf› that does not need W5).›
lemma attach_W6_W10:
  assumes rdb: "r ∈ db_refs d" and len: "2 ≤ length (clits d r)" and dv: "distinct (map lit_var (clits d r))"
    and vl: "∀l∈set (clits d r). valid_lit (nv d) l" and alr: "alive (ar d) r"
    and dis: "distinct (cls d @ lrn d)" "∀r∈set (cls d). ¬ c_learnt (cl d r)" "∀r∈set (lrn d). c_learnt (cl d r)"
    and W0: "W0 d" and W6d: "W6 (BD {r} d)" and W10d: "W10 (BD {r} d)"
    and fresh: "∀x<2 * nv d. ∀w∈set (fst (cst.wl d ! x)). wref w ≠ r"
  shows "W6 (attach_eff d r)" "W10 (attach_eff d r)"
proof -
  let ?L = "clits d r"
  define a where "a = nat (lit_neg (?L ! 0))"
  define b where "b = nat (lit_neg (?L ! 1))"
  have m: "?L ! 0 ∈ set ?L" "?L ! 1 ∈ set ?L" using len by (auto intro!: nth_mem)
  have l01: "valid_lit (nv d) (?L ! 0)" "valid_lit (nv d) (?L ! 1)" using vl m by auto
  have ne: "?L ! 0 ≠ ?L ! 1"
  proof
    assume e: "?L ! 0 = ?L ! 1"
    have l0: "0 < length ?L" "1 < length ?L" using len by auto
    have "map lit_var ?L ! 0 = map lit_var ?L ! 1" using e l0 by (simp only: nth_map)
    then show False using nth_eq_iff_index_eq[OF dv, of 0 1] l0 by (simp only: length_map)
  qed
  have a: "a < 2 * nv d" "int a = lit_neg (?L ! 0)" using valid_lit_neg_idx[OF l01(1)] by (simp_all add: a_def)
  have b: "b < 2 * nv d" "int b = lit_neg (?L ! 1)" using valid_lit_neg_idx[OF l01(2)] by (simp_all add: b_def)
  have ab: "a ≠ b" using nat_lit_neg_inj[OF l01] ne by (simp add: a_def b_def)
  have lw: "length (cst.wl d) = 2 * nv d" using W0 by (simp add: W0_def)
  let ?W = "wl_push b (r, ?L ! 0) (wl_push a (r, ?L ! 1) (cst.wl d))"
  have wl': "cst.wl (attach_eff d r) = ?W" by (simp add: attach_eff_def Let_def a_def b_def)
  have la: "a < length (cst.wl d)" "b < length (wl_push a (r, ?L ! 1) (cst.wl d))" using a b lw by simp_all
  have setW: "set (fst (?W ! y)) = set (fst (cst.wl d ! y)) ∪ (if y = a then {(r, ?L ! 1)} else {})
                 ∪ (if y = b then {(r, ?L ! 0)} else {})" for y
    using wl_push_set[OF la(2)] wl_push_set[OF la(1)] by simp
  have cntW: "count_list (map wref (fst (?W ! y))) r' = count_list (map wref (fst (cst.wl d ! y))) r'
                + (if y = a ∧ r = r' then 1 else 0) + (if y = b ∧ r = r' then 1 else 0)" for y r'
    using wl_push_count[OF la(2)] wl_push_count[OF la(1)] by simp
  have sndW: "snd (?W ! y) = snd (cst.wl d ! y)" for y using wl_push_snd[OF la(2)] wl_push_snd[OF la(1)] by simp
  have arr: "r ∈ arefs (ar d)" using alr by (simp add: alive_def)
  have C1: "∀x<2 * nv d. ∀w∈set (fst (?W ! x)).
          wref w ∈ arefs (ar d) ∧ valid_lit (nv d) (wblk w) ∧
          (alive (ar d) (wref w) ⟶
             int x ∈ {lit_neg (clits d (wref w) ! 0), lit_neg (clits d (wref w) ! 1)} ∧
             wblk w ∈ set (clits d (wref w))) ∧
          (¬ alive (ar d) (wref w) ⟶ snd (?W ! x))"
  proof (intro allI impI ballI)
    fix x w assume x: "x < 2 * nv d" and w: "w ∈ set (fst (?W ! x))"
    show "wref w ∈ arefs (ar d) ∧ valid_lit (nv d) (wblk w) ∧
          (alive (ar d) (wref w) ⟶
             int x ∈ {lit_neg (clits d (wref w) ! 0), lit_neg (clits d (wref w) ! 1)} ∧
             wblk w ∈ set (clits d (wref w))) ∧
          (¬ alive (ar d) (wref w) ⟶ snd (?W ! x))"
    proof (cases "w ∈ set (fst (cst.wl d ! x))")
      case True
      then show ?thesis using W6d x sndW unfolding W6_def by simp
    next
      case False
      with w setW have "x = a ∧ w = (r, ?L ! 1) ∨ x = b ∧ w = (r, ?L ! 0)" by (simp split: if_splits)
      then show ?thesis using arr alr l01 m a b by auto
    qed
  qed
  have C2: "∀r'∈db_refs d. ∀k<2. count_list (map wref (fst (?W ! nat (lit_neg (clits d r' ! k))))) r' = 1"
  proof (intro allI impI ballI)
    fix r' k assume r': "r' ∈ db_refs d" and k: "k < (2::nat)"
    show "count_list (map wref (fst (?W ! nat (lit_neg (clits d r' ! k))))) r' = 1"
    proof (cases "r' = r")
      case True
      have "count_list (map wref (fst (cst.wl d ! y))) r = 0" if "y < 2 * nv d" for y
        using fresh that by (auto simp: count_list_0_iff)
      then show ?thesis
        using True k a b ab cntW by (auto simp: a_def b_def less_2_cases_iff)
    next
      case False
      have "count_list (map wref (fst (cst.wl d ! nat (lit_neg (clits d r' ! k))))) r' = 1"
        using W6d r' k False unfolding W6_def by simp
      then show ?thesis using cntW False by simp
    qed
  qed
  have C3: "∀x<2 * nv d. snd (?W ! x) ⟶ int x ∈ set (dirties d)"
    using W6d sndW unfolding W6_def by simp
  show "W6 (attach_eff d r)"
    unfolding W6_def wl' attach_eff_sel using C1 C2 C3 by blast
  show "W10 (attach_eff d r)"
  proof -
    have D: "dec_vars (ctr d) = of_nat (card {v. v < nv d ∧ dec d ! v = 1})"
      and C: "clauses_literals (ctr d) = of_nat (∑r'∈set (filter (λr'. r' ∉ {r}) (cls d)). length (clits d r'))"
      and Lr: "learnts_literals (ctr d) = of_nat (∑r'∈set (filter (λr'. r' ∉ {r}) (lrn d)). length (clits d r'))"
      using W10d unfolding W10_def BCP_Steps.drop_refs_sel by blast+
    show ?thesis
    proof (cases "c_learnt (cl d r)")
      case True
      then have "r ∈ set (lrn d)" "r ∉ set (cls d)" using dis rdb by (auto simp: db_refs_def)
      note e = sum_set_filter_remove[OF this(1), of "λr'. length (clits d r')"]
        sum_set_filter_notin[OF this(2), of "λr'. length (clits d r')"]
      show ?thesis using D C Lr True e
        by (simp del: of_nat_sum add: W10_def attach_ctr)
    next
      case False
      then have "r ∈ set (cls d)" "r ∉ set (lrn d)" using dis rdb by (auto simp: db_refs_def)
      note e = sum_set_filter_remove[OF this(1), of "λr'. length (clits d r')"]
        sum_set_filter_notin[OF this(2), of "λr'. length (clits d r')"]
      show ?thesis using D C Lr False e
        by (simp del: of_nat_sum add: W10_def attach_ctr)
    qed
  qed
qed

lemma attach_eff_BD: "attach_eff (BD R cs) r = BD R (attach_eff cs r)"
  by (simp add: attach_eff_def BCP_Steps.drop_refs_def Let_def clits_def cl_def)

text ‹Precondition of attachment under ‹swf›: as ‹attach_pre›, with W4 over
  the clauses without ‹R› and W6/W10 over the clauses without ‹R› and ‹r›.›
definition attach_spre :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ 32 word ⇒ bool" where
  "attach_spre H R X Z cs r ⟷
     r ∈ db_refs cs ∧ r ∉ R ∧ W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 (SD R cs) ∧ SW5 R X Z cs ∧
     W6 (BD (insert r R) cs) ∧ SWX (X ∪ Z) cs ∧ (∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)). wref w ≠ r) ∧
     W8 cs ∧ W9 cs ∧ W10 (BD (insert r R) cs) ∧ SW11 H cs"

lemma SW5_attach: "SW5 R X Z (attach_eff cs r) = SW5 R X Z cs"
  by (simp add: SW5_def db_refs_drop db_refs_def)

lemma SWX_attach:
  assumes "SWX Y cs" "r ∉ Y" "length (cst.wl cs) = 2 * nv cs"
    "nat (lit_neg (clits cs r ! 0)) < length (cst.wl cs)" "nat (lit_neg (clits cs r ! 1)) < length (cst.wl cs)"
  shows "SWX Y (attach_eff cs r)"
proof -
  let ?L = "clits cs r"
  let ?a = "nat (lit_neg (?L ! 0))" and ?b = "nat (lit_neg (?L ! 1))"
  have la: "?a < length (cst.wl cs)" "?b < length (wl_push ?a (r, ?L ! 1) (cst.wl cs))" using assms(4,5) by simp_all
  have wl': "cst.wl (attach_eff cs r) = wl_push ?b (r, ?L ! 0) (wl_push ?a (r, ?L ! 1) (cst.wl cs))"
    by (simp add: attach_eff_def Let_def)
  show ?thesis using assms(1,2) wl_push_set[OF la(2)] wl_push_set[OF la(1)]
    unfolding SWX_def wl' by (auto split: if_splits)
qed

theorem attach_swf:
  assumes pre: "attach_spre H R X Z cs r"
  shows "swf_m7 H R X Z (attach_eff cs r)" "W7 (SD R (attach_eff cs r)) ⟷ W7 (SD R cs)"
proof -
  note P = pre[unfolded attach_spre_def]
  have rdb: "r ∈ db_refs cs" "r ∉ R" and W5: "SW5 R X Z cs" and W0: "W0 cs" using P by simp_all
  have e: "SD R cs = BD R cs" by (rule SW5_SD_BD[OF W5])
  have W5': "SW5 R X Z (attach_eff cs r)" using W5 by (simp add: SW5_attach)
  have e': "SD R (attach_eff cs r) = BD R (attach_eff cs r)" by (rule SW5_SD_BD[OF W5'])
  let ?d = "BD R cs"
  note C = SW5_clause[OF W5 rdb]
  have rd: "r ∈ db_refs ?d" using rdb by simp
  have dis0: "distinct (cls cs @ lrn cs)" "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
    using W5 by (simp_all add: SW5_def)
  have dis: "distinct (cls ?d @ lrn ?d)" "∀r∈set (cls ?d). ¬ c_learnt (cl ?d r)" "∀r∈set (lrn ?d). c_learnt (cl ?d r)"
    using distinct_filter_append[OF dis0(1)] dis0(2,3) by auto
  have W0d: "W0 ?d" using W0 W0_cong[of ?d cs] by simp
  have dd: "BD {r} ?d = BD (insert r R) cs" by (simp add: BCP_Steps.drop_refs_insert[of r R])
  have W6d: "W6 (BD {r} ?d)" and W10d: "W10 (BD {r} ?d)" using P dd by simp_all
  have fresh: "∀x<2 * nv ?d. ∀w∈set (fst (cst.wl ?d ! x)). wref w ≠ r" using P by simp
  note AW = attach_W6_W10[OF rd _ _ _ _ dis W0d W6d W10d fresh, simplified]
  have W6': "W6 (SD R (attach_eff cs r))" and W10': "W10 (SD R (attach_eff cs r))"
    using AW C unfolding e' attach_eff_BD[symmetric] by simp_all
  have cw: "cwt_ok cs r"
  proof -
    note V = SW5_l01(3,4)[OF W5 rdb]
    have lw: "length (cst.wl cs) = 2 * nv cs" and nf: "¬ failed cs" using W0 by (simp_all add: W0_def)
    show ?thesis unfolding cwt_ok_def
      using nf C(2,3) valid_lit_idx[OF V(1)] valid_lit_idx[OF V(2)] valid_lit_neg_idx(1)[OF V(1)]
        valid_lit_neg_idx(1)[OF V(2)] lw by (metis of_nat_0_le_iff)
  qed
  have xz: "r ∉ X ∪ Z" using W5 rdb unfolding SW5_def by blast
  have SWX': "SWX (X ∪ Z) (attach_eff cs r)"
    by (rule SWX_attach) (use P xz W0 cw in ‹simp_all add: W0_def cwt_ok_def›)
  let ?c = "attach_eff cs r"
  have rest: "W0 ?c" "W1 ?c" "W2 ?c" "W3 ?c" "W4 (SD R ?c)" "W8 ?c" "W9 ?c" "SW11 H ?c"
    using P W0_cong[of ?c cs] W1_cong[of ?c cs] W2_cong[of ?c cs] W3_cong[of ?c cs]
      W4_cong[of "SD R ?c" "SD R cs"] W8_cong[of ?c cs] bcp_W9_cong[of ?c cs]
    by (simp_all add: SW11_def)
  show "swf_m7 H R X Z ?c" using rest W5' W6' SWX' W10' by (simp add: swf_m7_def)
  show "W7 (SD R ?c) ⟷ W7 (SD R cs)" using W7_cong[of "SD R ?c" "SD R cs"] by simp
qed

corollary ms_solver_attach_clause'_swf:
  assumes rep: "solver_rep s p cs" and pre: "attach_spre H R X Z cs r"
  shows "ms_solver_attach_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (attach_eff cs r) ∧ swf_m7 H R X Z (attach_eff cs r) ∧
       (W7 (SD R (attach_eff cs r)) ⟷ W7 (SD R cs)) ∧ α (attach_eff cs r) = α cs) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  note P = pre[unfolded attach_spre_def]
  have aw: "arena_wf' (ar cs)" using P by (simp add: SW5_def)
  have cw: "cwt_ok cs r"
  proof -
    have W5: "SW5 R X Z cs" and rdb: "r ∈ db_refs cs" "r ∉ R" and W0: "W0 cs" using P by simp_all
    note C = SW5_clause[OF W5 rdb] and V = SW5_l01(3,4)[OF W5 rdb]
    have lw: "length (cst.wl cs) = 2 * nv cs" and nf: "¬ failed cs" using W0 by (simp_all add: W0_def)
    show ?thesis unfolding cwt_ok_def
      using nf C(2,3) valid_lit_idx[OF V(1)] valid_lit_idx[OF V(2)] valid_lit_neg_idx(1)[OF V(1)]
        valid_lit_neg_idx(1)[OF V(2)] lw by (metis of_nat_0_le_iff)
  qed
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_attach_clause'_spec_w2[OF rep aw]])
       (use cw attach_swf(1)[OF pre] attach_swf(2)[OF pre] in ‹auto simp: att_post_def›)
qed

section ‹Removal: ‹arena_wf'› with the extra clause field›

lemma sum_freed_le':
  "∀s∈set xs. csize (s_cl s) ≤ s_aw s ⟹ sum_freed xs ≤ sum_list (map s_aw xs)"
  by (induction xs) (auto simp: sum_freed_def)

lemma sum_filter_le_nat: "sum_list (map (f :: 'a ⇒ nat) (filter P xs)) ≤ sum_list (map f xs)"
  by (induction xs) auto

text ‹‹arena_wf_aupd› under ‹arena_wf'› and without ‹¬ a_xfield›: the
  updated slot keeps its literals and abstraction, so the abstraction
  conjunct survives.  The new wasted counter ‹W› only has to lie between the
  freed ‹csize› and ‹s_aw› sums (finding SR4).›
lemma arena_wf'_aupd_x:
  assumes wf: "arena_wf' A" "r ∈ arefs A"
    and f: "⋀s. s_ref (f s) = s_ref s" "⋀s. s_aw (f s) = s_aw s"
      "⋀s. c_learnt (s_cl (f s)) = c_learnt (s_cl s)" "⋀s. c_xtra (s_cl (f s)) = c_xtra (s_cl s)"
      "⋀s. c_lits (s_cl (f s)) = c_lits (s_cl s)" "⋀s. c_absw (s_cl (f s)) = c_absw (s_cl s)"
    and W: "sum_freed (a_slots (aupd A r f)) ≤ W" "W ≤ sum_list (map s_aw (filter s_freed (a_slots (aupd A r f))))"
  shows "arena_wf' ((aupd A r f)⦇a_wasted := W⦈)"
proof -
  let ?A = "aupd A r f" and ?j = "aidx A r"
  have cs: "csize (s_cl (f s)) = csize (s_cl s)" for s using f by (simp add: csize_def)
  have j: "?j < length (a_slots A)" using aidx_props_w2[OF wf(1,2)] by simp
  have sl: "a_slots ?A = (a_slots A)[?j := f (a_slots A ! ?j)]" by (simp add: aupd_def)
  have maw: "map s_aw (a_slots ?A) = map s_aw (a_slots A)" by (rule aupd_map) (rule f(2))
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
  have sw: "a_words A = sum_list (map s_aw (a_slots ?A))" using wf(1) maw by (simp add: arena_wf'_def)
  have aw_all: "∀s∈set (a_slots ?A). csize (s_cl s) ≤ s_aw s"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    then obtain k where k: "k < length (a_slots A)" "s = a_slots ?A ! k" using len by (auto simp: in_set_conv_nth)
    then show "csize (s_cl s) ≤ s_aw s" using awk[OF k(1)] wf(1) by (simp add: arena_wf'_def)
  qed
  have Wle: "W ≤ a_words A" using sum_filter_le_nat[of s_aw s_freed "a_slots ?A"] W(2) sw by simp
  have slot: "P (f (a_slots A ! ?j))" if "∀s∈set (a_slots A). P s" "⋀s. P s ⟹ P (f s)" for P
    using that mem by blast
  have xt: "∀s∈set (a_slots ?A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield ?A)"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield ?A)" using wf(1) mem f(3,4) by (auto simp: arena_wf'_def)
  qed
  have ml: "∀s∈set (a_slots ?A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "length (c_lits (s_cl s)) ≤ ms_clause_max_lits" using wf(1) mem f(5) by (auto simp: arena_wf'_def)
  qed
  have A3: "∀s∈set (a_slots ?A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
  proof
    fix s assume "s ∈ set (a_slots ?A)"
    with set have "s = f (a_slots A ! ?j) ∨ s ∈ set (a_slots A)" by blast
    then show "c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
              c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
      using wf(1) mem f(3-6) by (auto simp: arena_wf'_def)
  qed
  have A1: "∀k<length (a_slots ?A). unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
               csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
  proof (intro allI impI)
    fix k assume "k < length (a_slots ?A)"
    then have k: "k < length (a_slots A)" using len by simp
    then show "unat (s_ref (a_slots ?A ! k)) = sum_list (map s_aw (take k (a_slots ?A))) ∧
               csize (s_cl (a_slots ?A ! k)) ≤ s_aw (a_slots ?A ! k)"
      using wf(1) refk[OF k] awk[OF k] take[of k] by (simp add: arena_wf'_def)
  qed
  have A2: "a_words A ≤ 2^32 - 1" using wf(1) by (simp add: arena_wf'_def)
  show ?thesis
    unfolding arena_wf'_def arena_abs.simps
    using A1 A2 A3 sw Wle W xt ml by (simp add: sum_freed_filter)
qed

lemma arena_wf'_mark1_x:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "arena_wf' (aupd A r mark1)"
proof -
  let ?j = "aidx A r" and ?g = "λs. if s_freed s then csize (s_cl s) else 0"
  have j: "?j < length (a_slots A)" using aidx_props_w2(1)[OF wf r] .
  have gm: "?g (mark1 x) = ?g x" for x by (simp add: mark1_def csize_def)
  have "map ?g (a_slots (aupd A r mark1)) = (map ?g (a_slots A))[?j := ?g (mark1 (a_slots A ! ?j))]"
    by (simp add: aupd_def map_update)
  also have "… = (map ?g (a_slots A))[?j := (map ?g (a_slots A)) ! ?j]" using gm j by simp
  also have "… = map ?g (a_slots A)" by (rule list_update_id)
  finally have "map ?g (a_slots (aupd A r mark1)) = map ?g (a_slots A)" .
  then have sf: "sum_freed (a_slots (aupd A r mark1)) ≤ a_wasted A"
    using arena_wf'_wasted(1)[OF wf] by (simp add: sum_freed_def)
  have sw: "a_wasted A ≤ sum_list (map s_aw (filter s_freed (a_slots (aupd A r mark1))))"
    using sum_filter_upd_eq[of ?j "a_slots A" s_freed "mark1 (a_slots A ! ?j)" s_aw] j arena_wf'_wasted(2)[OF wf]
    by (simp add: aupd_def mark1_def)
  have e: "(aupd A r mark1)⦇a_wasted := a_wasted A⦈ = aupd A r mark1"
    by (simp add: aupd_def)
  have "arena_wf' ((aupd A r mark1)⦇a_wasted := a_wasted A⦈)"
    by (rule arena_wf'_aupd_x[OF wf r _ _ _ _ _ _ sf sw]) (simp_all add: mark1_def)
  then show ?thesis unfolding e .
qed


section ‹Removal: heap-level spec without ‹¬ a_xfield››

text ‹Copies of ‹rm_fin_spec›, ‹rm_tail_spec› and ‹ms_solver_remove_clause'_spec›
  (BCP3) whose only use of ‹¬ a_xfield› was ‹arena_wf_mark1›.›

lemma rm_fin_spec_x:
  assumes rep: "solver_rep u p cs" and wf: "arena_wf' (ar cs)" and rin: "r ∈ arefs (ar cs)"
    and c: "c = cpt u (sar p) (ar cs) r"
  defines "A' ≡ aupd (ar cs) r mark1"
  shows "rm_fin p r c ∙ u ⦃λres t. sstep u p {} t ∧
     (if free_ok A' r then res = Result 1 ∧ solver_rep t p (cs⦇ar := afree A' r⦈) else res = Result 0 ∧ Dead t p)⦄"
proof -
  note M = solver_rep_clause_mark_write_w2[OF rep wf rin, folded c]
  define u1 where "u1 = heap_MsClause_C_map c (λ_. mark_C_update (λ_. 1) (heap_MsClause_C u c)) u"
  have R1: "solver_rep u1 p (cs⦇ar := A'⦈)" and st1: "sstep u p {} u1" using M by (simp_all add: u1_def A'_def)
  have wf': "arena_wf' (ar (cs⦇ar := A'⦈))" using arena_wf'_mark1_x[OF wf rin] by (simp add: A'_def)
  note F = ms_arena_free'_solver_w2[OF R1 wf', of r]
  have fl: "solver_fail' p ∙ u1 ⦃λr t. r = Result 0 ∧ Dead t p ∧ sstep u1 p {} t⦄"
    by (rule runs_to_weaken[OF solver_fail'_solver[OF R1, of "{}"]]) simp
  show ?thesis
    unfolding rm_fin_def
    apply runs_to_vcg
     apply (rule clause_ptr_w2(3)[OF rep wf rin, folded c])
    apply (fold u1_def)
    apply (rule runs_to_weaken[OF F])
    apply (simp split: if_splits)
     apply (blast intro: sstep_trans[OF st1])
    apply (rule runs_to_weaken[OF fl])
    using sstep_trans[OF st1] by blast
qed

lemma rm_tail_spec_x:
  fixes lp :: "8 word ptr"
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and rin: "r ∈ arefs (ar cs)"
    and ne: "clits cs r ≠ []" and l0: "0 ≤ clits cs r ! 0" "lit_var (clits cs r ! 0) < length (rsn cs)"
  defines "cs2 ≡ (if heap_w8 s lp ≠ 0 then cs⦇rsn := (rsn cs)[lit_var (clits cs r ! 0) := cref_undef]⦈ else cs)"
  defines "A' ≡ aupd (ar cs) r mark1"
  shows "rm_tail p r lp ∙ s ⦃λres t. sstep s p {} t ∧
     (if free_ok A' r then res = Result 1 ∧ solver_rep t p (cs2⦇ar := afree A' r⦈) else res = Result 0 ∧ Dead t p)⦄"
proof -
  note G = clause_get_w2(2)[OF rep wf, of r]
  note C = clause_ptr_w2[OF rep wf rin] and CC = clause_cells[OF clause_ptr_w2(1)[OF rep wf rin]]
  let ?c = "cpt s (sar p) (ar cs) r"
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  show ?thesis
  proof (cases "heap_w8 s lp ≠ 0")
    case False
    have e: "cs2 = cs" using False by (simp add: cs2_def)
    note F = rm_fin_spec_x[OF rep wf rin refl, folded A'_def]
    show ?thesis
      unfolding rm_tail_alt
      apply runs_to_vcg
      apply (simp_all add: vs G rin False)
      apply runs_to_vcg
      apply (simp_all add: False)
      apply (rule runs_to_weaken[OF F])
      using e by simp
  next
    case True
    let ?L = "clits cs r"
    let ?v = "lit_var (?L ! 0)"
    have l0': "0 < length (c_lits (cl cs r))" using ne by (simp add: clits_def)
    have rg: "- 2147483648 ≤ ?L ! 0" "?L ! 0 ≤ 2147483647" using CC(4)[OF l0'] by (simp_all add: clits_def)
    have x0: "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))) = ?L ! 0"
      using CC(3)[OF l0'] sint_woi[OF rg] by (simp add: clits_def)
    have vx: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))"
      using CC(2)[OF l0'] by simp
    have lf: "lit_of (ms_lit_from_int' (?L ! 0)) = ?L ! 0" by (rule ms_lit_from_int'_spec[OF rg])
    have lv: "ms_lit_var' (ms_lit_from_int' (?L ! 0)) s' = Some (int ?v)" for s'
      using ms_lit_var'_spec[of "ms_lit_from_int' (?L ! 0)" s'] lf l0(1) by simp
    have k0: "0 ≤ int ?v" by simp
    have kv: "nat (int ?v) < length (cget CReasons cs)" using l0(2) by simp
    define cell where "cell = MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p int ?v"
    define s3 where "s3 = heap_w32_update (λh. h(cell := 0xFFFFFFFF)) s"
    note W = solver_rep_cvec_set[OF rep k0 kv, where y="0xFFFFFFFF", folded cell_def s3_def]
    let ?cs' = "rsn_update (λxs. xs[?v := cref_undef]) cs"
    have R3: "solver_rep s3 p ?cs'" and st3: "sstep s p {} s3" and vc: "IS_VALID(32 word) s cell"
      using W by (simp_all add: cref_undef_def s3_def)
    have cr: "cref.rep s (cvp p CReasons) (rsn cs)" using solver_rep_cvec[OF rep, of CReasons] by simp
    have kc: "?v < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p CReasons)))"
      using cref.rep_cap[OF cr] l0(2) by simp
    have csp: "ptr_span cell ⊆ cblk s p (CC CReasons)"
      using cref.rep_cell_span[OF kc] cref_blk_cblk[OF cr] by (simp add: cell_def)
    have dsa: "ptr_span (sar p) ∩ ptr_span cell = {}"
      using csp solver_rep_cblk_span[OF rep, of "CC CReasons"] sar_span[of p] by blast
    have L3: "lframe (ptr_span cell) s s3" unfolding s3_def by (rule lframe_heap_w32_upd0) simp
    have ha3: "heap_MsArena_C s3 (sar p) = heap_MsArena_C s (sar p)" by (rule heap_MsArena_C_lframe[OF L3 dsa])
    have c3: "?c = cpt s3 (sar p) (ar ?cs') r" using ha3 by (simp add: cpt_def)
    have arE: "ar ?cs' = ar cs" by (cases cs) simp
    have wf3: "arena_wf' (ar ?cs')" and rin3: "r ∈ arefs (ar ?cs')"
      using wf rin arE by simp_all
    note F = rm_fin_spec_x[OF R3 wf3 rin3 c3]
    have e: "cs2 = ?cs'" using True by (cases cs) (simp add: cs2_def)
    have s3e: "heap_w32_update (λa. a(MsCRefVec_C.data_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?v := 0xFFFFFFFF)) s = s3"
      by (simp add: s3_def cell_def)
    show ?thesis
      unfolding rm_tail_alt
      apply runs_to_vcg
      apply (simp_all add: vs G rin True)
      apply runs_to_vcg
      apply (simp_all add: C(3) x0 vx lv)
       apply runs_to_vcg
       apply (simp_all add: s3e)
        using vc apply (simp add: cell_def)
       apply (rule runs_to_weaken[OF F[unfolded arE, folded A'_def]])
       using e sstep_trans[OF st3] apply (auto simp: A'_def)[1]
      using True by simp
  qed
qed

lemma ms_solver_remove_clause'_spec_x:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
    and lr: "length (rsn cs) = nv cs"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧ rm_post cs r p res t⦄"
  unfolding rm_unf
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF ms_solver_detach_clause'_spec_w2[OF rep wf, of r 0]])
  subgoal premises D for ra t1
  proof -
    have st1: "sstep s p {} t1" and dp: "det_post cs r 0 p ra t1" using D by simp_all
    show ?thesis
    proof (cases "ra = Result 1 ∧ cwt_ok cs r")
      case False
      have d0: "ra = Result 0 ∧ Dead t1 p"
      proof (cases "cwt_ok cs r")
        case True
        then have "(ra = Result 1 ∧ solver_rep t1 p (detach_eff cs r)) ∨ (ra = Result 0 ∧ Dead t1 p)"
          using dp unfolding det_post_def by simp
        then show ?thesis using False True by blast
      next
        case F2: False
        then show ?thesis using dp unfolding det_post_def by simp
      qed
      show ?thesis
        apply (simp add: d0)
        apply runs_to_vcg
        using d0 st1 by (simp add: rm_post_def)
    next
      case True
      let ?c1 = "detach_eff cs r"
      have R1: "solver_rep t1 p ?c1" using dp True by (simp add: det_post_def)
      have ok: "cwt_ok cs r" using True by simp
      have wf1: "arena_wf' (ar ?c1)" and lr1: "length (rsn ?c1) = nv ?c1"
        and rin1: "r ∈ arefs (ar ?c1)"
        using wf lr ok by (simp_all add: cwt_ok_def)
      show ?thesis
        apply (simp add: True del: One_nat_def)
        apply (rule w8.runs_to_with_fresh_stack_ptr(1))
        subgoal premises A for d ptr vs
          apply (rule runs_to_weaken[OF w8_stack_wrapY[OF R1 A(1), where Y="{}" and R="rm_post cs r p"]])
            defer
            apply (erule (2) rm_post_frame)
           using sstep_trans[OF st1] apply blast
          subgoal premises P for s1
          proof -
            have r1: "solver_rep s1 p ?c1" and v1: "IS_VALID(8 word) s1 ptr" and lo1: "sloc s1 p (ptr_span ptr)"
              using P by simp_all
            note LK = ms_solver_locked'_spec_w2[OF r1 wf1 lr1 v1 lo1, of r]
            show ?thesis
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF LK])
              subgoal premises Q for r2 t2
              proof -
                have st2: "sstep s1 p (ptr_span ptr) t2" and ty2: "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing s1 x"
                  and lp: "lk_post ?c1 r p ptr r2 t2" using Q by simp_all
                show ?thesis
                proof (cases "lk_ok ?c1 r")
                  case False
                  then have "r2 = Result 0 ∧ Dead t2 p" using lp by (simp add: lk_post_def)
                  then show ?thesis
                    apply simp
                    apply runs_to_vcg
                    using st2 ty2 by (auto simp: rm_post_def Dead_def)
                next
                  case lk: True
                  have R2: "solver_rep t2 p ?c1" and r21: "r2 = Result 1"
                    and hw: "heap_w8 t2 ptr = (if lk_val ?c1 r then 1 else 0)" using lp lk by (simp_all add: lk_post_def)
                  have ne: "clits ?c1 r ≠ []" and l0: "0 ≤ clits ?c1 r ! 0" "lit_var (clits ?c1 r ! 0) < length (rsn ?c1)"
                    using lk lr1 by (simp_all add: lk_ok_def)
                  note T = rm_tail_spec_x[OF R2 wf1 rin1 ne l0, of ptr]
                  have rin: "r ∈ arefs (ar cs)" using ok by (simp add: cwt_ok_def)
                  have lkv: "lk_val ?c1 r = lk_val cs r" by (simp add: lk_val_def)
                  have lko: "lk_ok cs r" using lk by (simp add: lk_ok_def)
                  have hb: "(heap_w8 t2 ptr ≠ 0) = lk_val cs r" using hw lkv by simp
                  note E = rm_eff_tail_w2[OF wf rin, of "lk_val cs r"]
                  show ?thesis
                    apply (simp add: r21)
                    apply (rule runs_to_weaken[OF T])
                    subgoal premises U for r3 t3
                    proof -
                      have st3: "sstep t2 p {} t3" using U by simp
                      note L = lstep_trans[OF st2 ty2 st3 lo1]
                      show ?thesis
                        using U L E hb ok lko by (auto simp: rm_post_def rm_ok_def Dead_def split: if_splits)
                    qed
                    done
                qed
              qed
              done
          qed
          done
        done
    qed
  qed
  done


section ‹Removal: preservation of ‹swf››

text ‹The part of ‹remove_wf0› that does not use W5/W11: every conjunct
  except W5 and W11 of the compacted state, from the clause facts of ‹r›,
  the arena shape and the database partition.›
lemma remove_core:
  assumes w0: "W0 cs" and w1: "W1 cs" and w2: "W2 cs" and w3: "W3 cs" and w4: "W4 cs" and w6: "W6 cs"
    and w7: "W7 cs" and w8: "W8 cs" and w9: "W9 cs" and w10: "W10 cs"
    and rdb: "r ∈ db_refs cs" and aw: "arena_wf' (ar cs)" and alr: "alive (ar cs) r"
    and V: "valid_lit (nv cs) (clits cs r ! 0)" "valid_lit (nv cs) (clits cs r ! 1)"
    and dis: "distinct (cls cs @ lrn cs)" "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "W0 (BD {r} (remove_eff cs r)) ∧ W1 (BD {r} (remove_eff cs r)) ∧ W2 (BD {r} (remove_eff cs r)) ∧
         W3 (BD {r} (remove_eff cs r)) ∧ W4 (BD {r} (remove_eff cs r)) ∧ W6 (BD {r} (remove_eff cs r)) ∧
         W7 (BD {r} (remove_eff cs r)) ∧ W8 (BD {r} (remove_eff cs r)) ∧ W9 (BD {r} (remove_eff cs r)) ∧
         W10 (BD {r} (remove_eff cs r))"
proof -
  let ?c = "remove_eff cs r"
  let ?X = "BD {r} ?c"
  let ?L = "clits cs r"
  define a where "a = nat (lit_neg (?L ! 0))"
  define b where "b = nat (lit_neg (?L ! 1))"
  define v where "v = lit_var (?L ! 0)"
  note l01 = V
  have a: "a < 2 * nv cs" "int a = lit_neg (?L ! 0)" using valid_lit_neg_idx[OF l01(1)] by (simp_all add: a_def)
  have b: "b < 2 * nv cs" "int b = lit_neg (?L ! 1)" using valid_lit_neg_idx[OF l01(2)] by (simp_all add: b_def)
  have lw: "length (cst.wl cs) = 2 * nv cs" using w0 by (simp add: W0_def)
  have arr: "r ∈ arefs (ar cs)" using alr by (simp add: alive_def)
  note RA = remove_alive_w2[OF aw arr]
  note DW = detach_wl[of cs r, folded a_def b_def, OF a(1)[unfolded lw[symmetric]] b(1)[unfolded lw[symmetric]]]
  have lvX: "lv ?X = lv cs" by (simp add: lv_def fun_eq_iff)
  have dbX: "db_refs ?X = db_refs cs - {r}" by simp
  have clX: "clits ?X = clits cs" by simp
  ― ‹W0›
  have W0X: "W0 ?X"
  proof -
    have d0: "∀x∈set (dirties cs). 0 ≤ x ∧ x < 2 * int (nv cs)" using w0 unfolding W0_def by blast
    have "∀x∈set (dirties ?X). 0 ≤ x ∧ x < 2 * int (nv cs)"
    proof
      fix x assume "x ∈ set (dirties ?X)"
      then have "x ∈ set (dirties cs) ∨ x = int a ∨ x = int b" using DW(4) by auto
      then show "0 ≤ x ∧ x < 2 * int (nv cs)" using d0 a(1) b(1) by auto
    qed
    then show ?thesis using w0 lw unfolding W0_def dl_def by simp
  qed
  have rest: "W1 ?X" "W2 ?X" "W3 ?X" "W8 ?X" "W9 ?X"
    using w1 w2 w3 w8 w9 W1_cong[of ?X cs] W2_cong[of ?X cs] W3_cong[of ?X cs] W8_cong[of ?X cs] bcp_W9_cong[of ?X cs]
    by simp_all
  ― ‹W4›
  have W4X: "W4 ?X"
    unfolding W4_def
  proof (intro allI impI)
    fix i assume "i < length (trail ?X)"
    then have i: "i < length (trail cs)" by simp
    define u where "u = lit_var (trail cs ! i)"
    have u: "u < nv cs" using W1_valid[OF w1, of "trail cs ! i"] i by (simp add: u_def valid_lit_def)
    have old: "(rsn cs ! u ≠ cref_undef ⟶ alive (ar cs) (rsn cs ! u) ∧ rsn cs ! u ∈ db_refs cs ∧
                 clits cs (rsn cs ! u) ! 0 = trail cs ! i ∧
                 (∀l'∈set (tl (clits cs (rsn cs ! u))). lit_neg l' ∈ set (take i (trail cs)))) ∧
               (rsn cs ! u = cref_undef ∧ 0 < lv cs u ⟶ i = nat (tlim cs ! (lv cs u - 1)))"
      using w4 i unfolding W4_def u_def by blast
    show "(rsn ?X ! lit_var (trail ?X ! i) ≠ cref_undef ⟶
            alive (ar ?X) (rsn ?X ! lit_var (trail ?X ! i)) ∧ rsn ?X ! lit_var (trail ?X ! i) ∈ db_refs ?X ∧
            clits ?X (rsn ?X ! lit_var (trail ?X ! i)) ! 0 = trail ?X ! i ∧
            (∀l'∈set (tl (clits ?X (rsn ?X ! lit_var (trail ?X ! i)))). lit_neg l' ∈ set (take i (trail ?X)))) ∧
          (rsn ?X ! lit_var (trail ?X ! i) = cref_undef ∧ 0 < lv ?X (lit_var (trail ?X ! i)) ⟶
            i = nat (tlim ?X ! (lv ?X (lit_var (trail ?X ! i)) - 1)))"
    proof (cases "locked cs r ∧ u = v")
      case True
      then have "rsn ?X ! u = cref_undef" "lv cs u = 0" using lk u w0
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
  ― ‹W6›
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (cst.wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using w6 unfolding W6_def by blast+
  have W6X: "W6 ?X"
  proof -
    have C1: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl ?X ! x)).
        wref w ∈ arefs (ar ?X) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar ?X) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar ?X) (wref w) ⟶ snd (cst.wl ?X ! x))"
    proof (intro allI impI ballI)
      fix x w assume x: "x < 2 * nv cs" and "w ∈ set (fst (cst.wl ?X ! x))"
      then have wx: "w ∈ set (fst (cst.wl cs ! x))" using DW(1) by simp
      note ww = W6c(1)[rule_format, OF x wx]
      have dX: "snd (cst.wl ?X ! x) ⟷ snd (cst.wl cs ! x) ∨ x = a ∨ x = b" using DW(2) by simp
      have "¬ alive (ar ?X) (wref w) ⟶ snd (cst.wl ?X ! x)"
      proof
        assume na: "¬ alive (ar ?X) (wref w)"
        show "snd (cst.wl ?X ! x)"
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
        (¬ alive (ar ?X) (wref w) ⟶ snd (cst.wl ?X ! x))"
        using ww RA(1,2) by simp
    qed
    have C2: "∀r'∈db_refs ?X. ∀k<2. count_list (map wref (fst (cst.wl ?X ! nat (lit_neg (clits cs r' ! k))))) r' = 1"
      using W6c(2) DW(1) by simp
    have C3: "∀x<2 * nv cs. snd (cst.wl ?X ! x) ⟶ int x ∈ set (dirties ?X)"
    proof (intro allI impI)
      fix x assume "x < 2 * nv cs" "snd (cst.wl ?X ! x)"
      then show "int x ∈ set (dirties ?X)"
        using W6c(3) DW(3,5) by (cases "snd (cst.wl cs ! x)") auto
    qed
    show ?thesis unfolding W6_def using C1 C2 C3 by simp
  qed
  ― ‹W7›
  have W7X: "W7 ?X"
    using w7 unfolding W7_def wl_inv_def lvX clX dbX by simp
  ― ‹W10›
  have W10X: "W10 ?X"
  proof -
    have D: "dec_vars (ctr cs) = of_nat (card {v. v < nv cs ∧ dec cs ! v = 1})"
      and C: "clauses_literals (ctr cs) = of_nat (∑r'∈set (cls cs). length (clits cs r'))"
      and Lr: "learnts_literals (ctr cs) = of_nat (∑r'∈set (lrn cs). length (clits cs r'))"
      using w10 unfolding W10_def by blast+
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
  show ?thesis using W0X rest W4X W6X W7X W10X by simp
qed


text ‹Lazy removal of an original clause under ‹swf›: the clause is freed
  and joins ‹R› (it stays in ‹cls› until ‹ms_simp_cleanup_clauses›).›
theorem remove_swf:
  assumes w: "swf H R X Z cs" and rc: "r ∈ set (cls cs)" and rR: "r ∉ R"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "swf H (insert r R) X Z (remove_eff cs r)"
proof -
  note W = swfD[OF w]
  have W5: "SW5 R X Z cs" by (rule W(6))
  have rdb: "r ∈ db_refs cs" using rc by (simp add: db_refs_def)
  let ?d = "BD R cs" and ?c = "remove_eff cs r"
  have e: "SD R cs = ?d" by (rule SW5_SD_BD[OF W5])
  note C = SW5_clause[OF W5 rdb rR] and V = SW5_l01(3,4)[OF W5 rdb rR]
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF W5])
  have dis0: "distinct (cls cs @ lrn cs)" "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
    using W5 by (simp_all add: SW5_def)
  have dis: "distinct (cls ?d @ lrn ?d)" "∀r∈set (cls ?d). ¬ c_learnt (cl ?d r)" "∀r∈set (lrn ?d). c_learnt (cl ?d r)"
    using distinct_filter_append[OF dis0(1)] dis0(2,3) by auto
  have rl: "r ∉ set (lrn cs)" using dis0(1) rc by auto
  have Rl: "insert r R ∩ set (lrn cs) = {}" using SW5_R_lrn[OF W5] rl by blast
  ― ‹the compacted view›
  have e2: "SD (insert r R) ?c = BD (insert r R) ?c"
  proof -
    have "filter (λx. x ∉ insert r R) (lrn cs) = lrn cs" using Rl by (auto simp: filter_id_conv)
    then show ?thesis by (simp add: Simp_State.drop_refs_def BCP_Steps.drop_refs_def)
  qed
  have eX: "SD (insert r R) ?c = BD {r} (remove_eff ?d r)"
    using e2 by (simp add: remove_eff_drop BCP_Steps.drop_refs_insert[of r R])
  have lkd: "locked ?d r ⟹ lv ?d (lit_var (clits ?d r ! 0)) = 0"
    using lk by (simp add: locked_def true_lit_def lv_def)
  have W0d: "W0 ?d" using W(1) W0_cong[of ?d cs] by simp
  have W1d: "W1 ?d" "W2 ?d" "W3 ?d" "W8 ?d" "W9 ?d"
    using W W1_cong[of ?d cs] W2_cong[of ?d cs] W3_cong[of ?d cs] W8_cong[of ?d cs] bcp_W9_cong[of ?d cs]
    by simp_all
  note RC = remove_core[OF W0d W1d(1,2,3) W(5)[unfolded e] W(7)[unfolded e] W(9)[unfolded e] W1d(4,5)
      W(12)[unfolded e] _ _ _ _ _ dis lkd, simplified]
  have core: "W0 (SD (insert r R) ?c)" "W1 (SD (insert r R) ?c)" "W2 (SD (insert r R) ?c)"
    "W3 (SD (insert r R) ?c)" "W4 (SD (insert r R) ?c)" "W6 (SD (insert r R) ?c)" "W7 (SD (insert r R) ?c)"
    "W8 (SD (insert r R) ?c)" "W9 (SD (insert r R) ?c)" "W10 (SD (insert r R) ?c)"
    unfolding eX using RC rdb rR aw C V by simp_all
  have bk: "W0 ?c" "W1 ?c" "W2 ?c" "W3 ?c" "W8 ?c" "W9 ?c"
    using core[unfolded e2] W0_cong[of "BD (insert r R) ?c" ?c] W1_cong[of "BD (insert r R) ?c" ?c]
      W2_cong[of "BD (insert r R) ?c" ?c] W3_cong[of "BD (insert r R) ?c" ?c]
      W8_cong[of "BD (insert r R) ?c" ?c] bcp_W9_cong[of "BD (insert r R) ?c" ?c]
    by simp_all
  ― ‹SW5›
  have arr: "r ∈ arefs (ar cs)" and alr: "alive (ar cs) r" using C by simp_all
  note RA = remove_alive_w2[OF aw arr]
  note P = aupd_props_w2[of free_slot "ar cs" r, OF _ aw arr, simplified]
  have nf: "¬ s_freed (a_slots (ar cs) ! aidx (ar cs) r)" using alr by (simp add: alive_def)
  have arc: "ar ?c = (aupd (ar cs) r free_slot)⦇a_wasted := a_wasted (ar cs) + csize (cl cs r)⦈" by simp
  have awc: "arena_wf' (ar ?c)"
    unfolding arc
    by (rule arena_wf'_aupd_x[OF aw arr]) (simp_all add: sum_freed_free_w2[OF aw arr nf] cl_def free_slot_def)
  have s0: "a_slots (ar cs) ! aidx (ar cs) r ∈ set (a_slots (ar cs))" by (rule aupd_slot_mem_w2[OF aw arr])
  have setc: "set (a_slots (ar ?c)) ⊆ insert (free_slot (a_slots (ar cs) ! aidx (ar cs) r)) (set (a_slots (ar cs)))"
    using aupd_set[of "ar cs" r free_slot] by simp
  have clr: "cl ?c r' = cl cs r'" if "r' ∈ arefs (ar cs)" "r' ≠ r" for r' using RA(3) that .
  have cl0: "c_learnt (cl ?c r) = c_learnt (cl cs r)"
    using P(1,3) by (simp add: cl_def aclause_def free_slot_def)
  have alive_iff: "alive (ar ?c) r' ⟷ alive (ar cs) r' ∧ r' ≠ r" for r' by (rule RA(2))
  have S: "arena_wf' (ar cs)" "∀s∈set (a_slots (ar cs)). ¬ s_reloced s"
    "R ⊆ set (cls cs)" "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r"
    "{r. alive (ar cs) r} = db_refs (SD R cs) ∪ X ∪ Z"
    "X ∩ Z = {}" "X ∩ db_refs cs = {}" "Z ∩ db_refs cs = {}"
    "∀r∈db_refs (SD R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
    "∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0"
    "∀s∈set (a_slots (ar cs)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    using W5 unfolding SW5_def by (simp_all only:) (elim conjE, assumption)+
  have xz: "r ∉ X" "r ∉ Z" using S(7,8) rdb by blast+
  have dbc: "db_refs (SD (insert r R) ?c) = db_refs (SD R cs) - {r}"
    using rl by (auto simp: db_refs_drop)
  have aref_db: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs (SD R cs) ∪ X ∪ Z" for r'
    using S(5) that by (auto simp: alive_def)
  have aref_cls: "r' ∈ arefs (ar cs)" if "r' ∈ set (cls cs) ∪ set (lrn cs)" for r'
    using that S(4) aref_db[of r'] by (cases "r' ∈ R") (auto simp: db_refs_drop db_refs_def)
  have SW5c: "SW5 (insert r R) X Z ?c"
    unfolding SW5_def
  proof (intro conjI)
    show "arena_wf' (ar ?c)" by (rule awc)
    show "∀s∈set (a_slots (ar ?c)). ¬ s_reloced s" using setc S(2) s0 by auto
    show "distinct (cls ?c @ lrn ?c)" using dis0(1) by simp
    show "insert r R ⊆ set (cls ?c)" using rc S(3) by simp
    show "∀r'∈insert r R. r' ∈ arefs (ar ?c) ∧ ¬ alive (ar ?c) r'" using RA(1) alive_iff S(4) arr by auto
    show "{r'. alive (ar ?c) r'} = db_refs (SD (insert r R) ?c) ∪ X ∪ Z"
      unfolding dbc using alive_iff S(5) xz by auto
    show "X ∩ Z = {}" "X ∩ db_refs ?c = {}" "Z ∩ db_refs ?c = {}" using S(6,7,8) by simp_all
    show "∀r'∈set (cls ?c). ¬ c_learnt (cl ?c r')"
      using dis0(2) clr aref_cls cl0 by (metis UnI1 remove_eff_sel(8))
    show "∀r'∈set (lrn ?c). c_learnt (cl ?c r')"
      using dis0(3) clr aref_cls rl by (metis UnI2 remove_eff_sel(9))
    show "∀r'∈db_refs (SD (insert r R) ?c). 2 ≤ length (clits ?c r') ∧ distinct (map lit_var (clits ?c r')) ∧
                     (∀l∈set (clits ?c r'). valid_lit (nv ?c) l) ∧ c_mark (cl ?c r') = 0"
      unfolding dbc using S(9) clr aref_db by auto
    show "∀r'∈X. length (clits ?c r') = 1 ∧ ¬ c_learnt (cl ?c r') ∧ c_mark (cl ?c r') = 0"
    proof
      fix r' assume x: "r' ∈ X"
      then have "cl ?c r' = cl cs r'" using clr aref_db xz by blast
      then show "length (clits ?c r') = 1 ∧ ¬ c_learnt (cl ?c r') ∧ c_mark (cl ?c r') = 0" using S(10) x by simp
    qed
    show "∀s∈set (a_slots (ar ?c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume "s ∈ set (a_slots (ar ?c))"
      with setc have "s = free_slot (a_slots (ar cs) ! aidx (ar cs) r) ∨ s ∈ set (a_slots (ar cs))" by blast
      then show "(s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1" using S(11) by auto
    qed
  qed
  ― ‹SWX, SW11›
  have lw: "length (cst.wl cs) = 2 * nv cs" using W(1) by (simp add: W0_def)
  have ab: "nat (lit_neg (clits cs r ! 0)) < length (cst.wl cs)" "nat (lit_neg (clits cs r ! 1)) < length (cst.wl cs)"
    using valid_lit_neg_idx(1)[OF V(1)] valid_lit_neg_idx(1)[OF V(2)] lw by simp_all
  have SWXc: "SWX (X ∪ Z) ?c" using W(8) detach_wl(1)[OF ab] by (simp add: SWX_def)
  have SW11c: "SW11 H ?c" using W(13) by (simp add: SW11_def)
  show ?thesis using bk core(5,6,7,10) SW5c SWXc SW11c by (simp add: swf_def)
qed


corollary ms_solver_remove_clause'_swf:
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and rc: "r ∈ set (cls cs)" and rR: "r ∉ R"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (remove_eff cs r) ∧ α (remove_eff cs r) = α cs ∧
       swf H (insert r R) X Z (remove_eff cs r)) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  have rdb: "r ∈ db_refs cs" using rc by (simp add: db_refs_def)
  have lr: "length (rsn cs) = nv cs" using swfD(1)[OF w] by (simp add: W0_def)
  have e: "rm_eff cs r (lk_val cs r) = remove_eff cs r" using swf_lk_val[OF w rdb rR] by (simp add: remove_eff_rm)
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_remove_clause'_spec_x[OF rep swf_arena[OF w] lr]])
       (use e remove_swf[OF w rc rR lk] in ‹auto simp: rm_post_def›)
qed

end
