(* SIMP_PLAN WP4 class (c), SInput: the simplifier's input functions.
   Part A (pure): the base new_var step preserves swf (new_var_swf; copy of
   Assign_Steps.new_var_raw_wf without W5/W11, through SAssign's wfc view). *)
theory SInput
  imports Simp_Wf SAssign Simp_Ssded
begin

section ‹‹new_var› under ‹swf››

text ‹Copy of ‹new_var_raw_wf› (Assign_Steps.thy:1304) with ‹solver_wf›
  replaced by ‹wfc›; the W5 facts used for W6 come from the premise ‹c5›.›
lemma new_var_raw_wfc:
  assumes wf: "wfc cs"
    and c5: "∀r∈db_refs cs. 2 ≤ length (clits cs r) ∧ (∀l∈set (clits cs r). valid_lit (nv cs) l)" and b: "Suc (nv cs) < (ms_int_max - 1) div 2"
    and tc: "Suc (nv cs) ≤ tc"
  shows "wfc (new_var_raw cs s a tc seed)"
proof -
  note W = wfcD[OF wf]
  let ?c = "new_var_raw cs s a tc seed" and ?n = "nv cs" and ?M = "trail cs"
  have lens: "length (ass cs) = ?n" "length (pol cs) = ?n" "length (dec cs) = ?n"
    "length (seen cs) = ?n" "length (lvl cs) = ?n" "length (rsn cs) = ?n" "length (act cs) = ?n"
    "length (hix cs) = ?n" "length (cst.wl cs) = 2 * ?n"
    using W(1) by (simp_all add: W0_def)
  have f: "trail ?c = ?M" "tlim ?c = tlim cs" "qh ?c = qh cs" "ar ?c = ar cs" "cls ?c = cls cs"
    "lrn ?c = lrn cs" "ok ?c = ok cs" "nv ?c = Suc ?n" "hp ?c = hp cs" "dirties ?c = dirties cs"
    "hooks ?c = hooks cs" "ctr ?c = ctr cs"
    by (simp_all add: new_var_raw_def)
  have a: "dl ?c = dl cs" "level_at ?c = level_at cs" "tlast ?c = tlast cs"
    "clits ?c = clits cs" "db_refs ?c = db_refs cs" "cl ?c = cl cs"
    by (simp_all add: new_var_raw_def dl_def level_at_def tlast_def clits_def cl_def db_refs_def fun_eq_iff)
  have nth_old: "ass ?c ! u = ass cs ! u" "dec ?c ! u = dec cs ! u" "lvl ?c ! u = lvl cs ! u"
    "rsn ?c ! u = rsn cs ! u" "cst.wl ?c ! u = cst.wl cs ! (u :: nat)" if "u < ?n" for u
    using that lens by (simp_all add: new_var_raw_def nth_append)
  have nth_new: "ass ?c ! ?n = 2" "dec ?c ! ?n = 0"
    using lens by (simp_all add: new_var_raw_def nth_append)
  have tv: "lit_var x < ?n" if "x ∈ set ?M" for x using W1_valid[OF W(2) that] by (simp add: valid_lit_def)
  have lv_old: "lv ?c (lit_var x) = lv cs (lit_var x)" if "lit_var x < ?n" for x
    using nth_old(3)[OF that] by (simp add: lv_def)
  have w0: "W0 ?c" using W(1) b tc lens nth_old nth_new
    by (auto simp: W0_def new_var_raw_def dl_def nth_append less_Suc_eq)
  have w1: "W1 ?c"
    unfolding W1_def f
  proof (intro conjI ballI allI impI)
    show "trail_consistent ?M" by (rule W1_trail_consistent[OF W(2)])
  next
    fix l assume "l ∈ set ?M" then show "valid_lit (Suc ?n) l"
      using W1_valid[OF W(2)] valid_lit_mono by fastforce
  next
    fix l assume l: "l ∈ set ?M"
    then show "ass ?c ! lit_var l = (if lit_sign l then 1 else 0)"
      using nth_old(1)[OF tv[OF l]] W1_ass[OF W(2) l] by simp
  next
    fix v assume v: "v < Suc ?n" "ass ?c ! v ≠ 2"
    then have "v < ?n" using nth_new by (metis less_Suc_eq)
    then show "v ∈ lit_var ` set ?M" using v nth_old(1) W(2) by (auto simp: W1_def)
  qed
  have w2: "W2 ?c" using W(3) nth_old(3) tv by (simp add: W2_def a f)
  have w3: "W3 ?c" using W(4) by (simp add: W3_def a f)
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have m: "?M ! i ∈ set ?M" by (simp add: f)
    have "W4_at cs i" using W(5) i by (simp add: W4_alt f)
    then show "W4_at ?c i"
      using nth_old(4)[OF tv[OF m]] lv_old[OF tv[OF m]] by (simp add: W4_at_def a f)
  qed
  have w6: "W6 ?c"
    unfolding W6_def a f
  proof (rule conjI; (rule conjI)?; intro allI impI ballI)
    fix x w assume x: "x < 2 * Suc ?n" and w: "w ∈ set (fst (cst.wl ?c ! x))"
    have "x < 2 * ?n" using x w lens
      by (auto simp: new_var_raw_def nth_append less_Suc_eq numeral_2_eq_2 split: if_splits)
    then show "wref w ∈ arefs (ar cs) ∧ valid_lit (Suc ?n) (wblk w) ∧
         (alive (ar cs) (wref w) ⟶
            int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
            wblk w ∈ set (clits cs (wref w))) ∧
         (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl ?c ! x))"
      using W(7) w lens valid_lit_mono[of ?n "wblk w" "Suc ?n"]
      by (auto simp: W6_def new_var_raw_def nth_append)
  next
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2 :: nat)"
    have "2 ≤ length (clits cs r)" "∀l∈set (clits cs r). valid_lit ?n l" using c5 r by simp_all
    then have "nat (lit_neg (clits cs r ! k)) < 2 * ?n" using k lit_neg_index_lt by simp
    then show "count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W(7) r k lens by (simp add: W6_def new_var_raw_def nth_append)
  next
    fix x assume x: "x < 2 * Suc ?n" and d: "snd (cst.wl ?c ! x)"
    have "x < 2 * ?n" using x d lens
      by (auto simp: new_var_raw_def nth_append less_Suc_eq numeral_2_eq_2 split: if_splits)
    then show "int x ∈ set (dirties cs)" using W(7) d lens by (auto simp: W6_def new_var_raw_def nth_append)
  qed
  have w7: "W7 ?c"
    unfolding W7_def wl_inv_def a f
  proof (intro impI ballI allI)
    fix r k assume okc: "ok cs" and r: "r ∈ db_refs cs" and k: "k < 2"
      and p: "lit_neg (clits cs r ! k) ∈ set (take (qh cs) ?M)"
    obtain K where K: "K ∈ set (clits cs r)" "K ∈ set ?M"
      "lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
      using W(8) okc r k p unfolding W7_def wl_inv_def by blast
    have "lit_neg (clits cs r ! k) ∈ set ?M" using p by (meson in_set_takeD)
    then have "lv ?c (lit_var (clits cs r ! k)) = lv cs (lit_var (clits cs r ! k))"
      using lv_old tv by (metis lit_var_neg)
    then show "∃K∈set (clits cs r). K ∈ set ?M ∧ lv ?c (lit_var K) ≤ lv ?c (lit_var (clits cs r ! k))"
      using K lv_old[OF tv[OF K(2)]] by auto
  qed
  have w8: "W8 ?c"
  proof -
    have hk: "heap_keys_ok (hp cs) (hix cs)" and cov: "∀v<?n. ass cs ! v = 2 ∧ dec cs ! v = 1 ⟶ int v ∈ set (hp cs)"
      using W(9) by (simp_all add: W8_def)
    have nin: "int ?n ∉ set (hp cs)" using hk lens by (auto simp: heap_keys_ok_def)
    have "heap_keys_ok (hp cs) (hix cs @ [-1])"
      using hk nin lens
      by (auto simp: heap_keys_ok_def nth_append less_Suc_eq)
    then show ?thesis using cov nth_old nth_new lens
      by (auto simp: W8_def new_var_raw_def less_Suc_eq)
  qed
  have w9: "W9 ?c" using W(10) by (simp add: W9_def new_var_raw_def replicate_append_same)
  have w10: "W10 ?c"
  proof -
    have "{v. v < Suc ?n ∧ dec ?c ! v = 1} = {v. v < ?n ∧ dec cs ! v = 1}"
      using nth_old(2) nth_new by (auto simp: less_Suc_eq)
    then show ?thesis using W(11) by (simp add: W10_def a f)
  qed
  show ?thesis using w0 w1 w2 w3 w4 w6 w7 w8 w9 w10 by (simp add: wfc_def)
qed

lemma SD_new_var_raw: "SD R (new_var_raw cs s a tc seed) = new_var_raw (SD R cs) s a tc seed"
  by (simp add: Simp_State.drop_refs_def new_var_raw_def)

theorem new_var_raw_swf:
  assumes w: "swf H0 R X Z cs" and b: "Suc (nv cs) < (ms_int_max - 1) div 2" and tc: "Suc (nv cs) ≤ tc"
  shows "swf H0 R X Z (new_var_raw cs s a tc seed)"
proof -
  let ?c = "new_var_raw cs s a tc seed"
  note S = swfD(6)[OF w]
  have c5: "∀r∈db_refs (SD R cs). 2 ≤ length (clits (SD R cs) r) ∧
              (∀l∈set (clits (SD R cs) r). valid_lit (nv (SD R cs)) l)"
    using S by (simp add: SW5_def)
  have c: "wfc (SD R ?c)"
    unfolding SD_new_var_raw by (rule new_var_raw_wfc[OF swf_wfcD[OF w] c5]) (use b tc in simp_all)
  have e: "ar ?c = ar cs" "cls ?c = cls cs" "lrn ?c = lrn cs" "hooks ?c = hooks cs" "nv ?c = Suc (nv cs)"
    by (simp_all add: new_var_raw_def)
  have a: "clits ?c = clits cs" "cl ?c = cl cs" "db_refs ?c = db_refs cs"
    "db_refs (SD R ?c) = db_refs (SD R cs)"
    using e by (simp_all add: clits_def cl_def db_refs_def Simp_State.db_refs_drop fun_eq_iff)
  have s5: "SW5 R X Z ?c"
    using S valid_lit_mono[of "nv cs" _ "Suc (nv cs)"] unfolding SW5_def e a by fastforce
  have sx: "SWX (X ∪ Z) ?c"
  proof -
    have l: "length (cst.wl cs) = 2 * nv cs" using swfD(1)[OF w] by (simp add: W0_def)
    show ?thesis
      using swfD(8)[OF w] l unfolding SWX_def
      by (auto simp: new_var_raw_def nth_append less_Suc_eq numeral_2_eq_2 split: if_splits)
  qed
  have s11: "SW11 H0 ?c" using swfD(13)[OF w] by (simp add: SW11_def e)
  show ?thesis using c s5 sx s11 by (simp add: swf_wfc)
qed

theorem new_var_swf:
  assumes "swf H0 R X Z cs" "Suc (nv cs) < (ms_int_max - 1) div 2" "new_var_ok cs e tc H IX"
  shows "swf H0 R X Z (new_var cs s e a tc seed H IX)"
  unfolding new_var_def
proof (rule set_dec_swf)
  show "swf H0 R X Z (new_var_raw cs s a tc seed)"
    using new_var_raw_swf assms by (simp add: new_var_ok_def)
  show "set_dec_heap (new_var_raw cs s a tc seed) (nv cs) e H IX"
    using assms(3) by (simp add: new_var_ok_def set_dec_heap_def new_var_raw_def)
qed (simp add: new_var_raw_def)

section ‹The simplifier's new-variable step›

text ‹‹ms_simp_new_var›: the base gains a variable (‹cs'›), ‹frozen›,
  ‹eliminated› gain a 0; while simplification is on, ‹n_occ› gains two 0s,
  the occurrence table an empty clean list, ‹touched› a 0, and the
  elimination heap becomes ‹HS›/‹IX›.›
definition simp_new_var_eff :: "sst ⇒ cst ⇒ int list ⇒ int list ⇒ sst" where
  "simp_new_var_eff S cs' HS IX =
     (if s_use_simp S
      then S⦇sb := cs', s_frozen := s_frozen S @ [0], s_elim := s_elim S @ [0],
             s_nocc := s_nocc S @ [0, 0], s_occ := s_occ S @ [([], False)],
             s_touched := s_touched S @ [0], s_eheap := HS, s_eix := IX⦈
      else S⦇sb := cs', s_frozen := s_frozen S @ [0], s_elim := s_elim S @ [0]⦈)"

lemma new_var_sel:
  "ar (new_var cs s e a tc seed H IX) = ar cs" "cls (new_var cs s e a tc seed H IX) = cls cs"
  "lrn (new_var cs s e a tc seed H IX) = lrn cs" "ok (new_var cs s e a tc seed H IX) = ok cs"
  "nv (new_var cs s e a tc seed H IX) = Suc (nv cs)"
  "trail (new_var cs s e a tc seed H IX) = trail cs" "tlim (new_var cs s e a tc seed H IX) = tlim cs"
  by (simp_all add: new_var_def set_dec_def new_var_raw_def)

lemma new_var_cl: "cl (new_var cs s e a tc seed H IX) = cl cs" "clits (new_var cs s e a tc seed H IX) = clits cs"
  by (simp_all add: cl_def clits_def new_var_sel fun_eq_iff)

lemma new_var_dec_old:
  "u < nv cs ⟹ length (dec cs) = nv cs ⟹ dec (new_var cs s e a tc seed H IX) ! u = dec cs ! u"
  by (simp add: new_var_def set_dec_def new_var_raw_def nth_append)

theorem simp_wf_occ_new_var:
  fixes s :: bool and a seed :: "64 word"
  assumes w: "simp_wf_occ H0 F R X Z S"
    and b: "Suc (nv (sb S)) < (ms_int_max - 1) div 2" and nok: "new_var_ok (sb S) e tc H IX"
  defines "cs' ≡ new_var (sb S) s e a tc seed H IX"
  shows "simp_wf_occ H0 F R X Z (simp_new_var_eff S cs' HS IX')"
proof -
  let ?S = "simp_new_var_eff S cs' HS IX'"
  let ?n = "nv (sb S)"
  have sw: "simp_wf H0 F R X Z S" and ws: "swf H0 R X Z (sb S)" and sl: "slen_ok S"
    using simp_wf_occD[OF w] by simp_all
  have si: "simp_inv F S" by (rule simp_wfD(2)[OF sw])
  have b30: "Suc ?n < 1073741823" using b by (simp add: ms_int_max_def)
  have lens: "length (dec (sb S)) = ?n" using swfD(1)[OF ws] by (simp add: W0_def)
  have sb': "sb ?S = cs'" by (simp add: simp_new_var_eff_def)
  have e: "ar cs' = ar (sb S)" "cls cs' = cls (sb S)" "lrn cs' = lrn (sb S)" "ok cs' = ok (sb S)"
    "nv cs' = Suc ?n" "cl cs' = cl (sb S)" "clits cs' = clits (sb S)" "α cs' = α (sb S)"
    by (simp_all add: cs'_def new_var_sel new_var_cl new_var_alpha)
  have sws: "swf H0 R X Z cs'" unfolding cs'_def by (rule new_var_swf[OF ws b nok])
  have fld: "s_ecl ?S = s_ecl S" "s_use_simp ?S = s_use_simp S" "s_queue ?S = s_queue S"
    "s_dirty_occ ?S = s_dirty_occ S" "s_tmpunit ?S = s_tmpunit S"
    "s_use_simp S ⟹ s_occ ?S = s_occ S @ [([], False)]"
    by (simp_all add: simp_new_var_eff_def)
  have dec': "dec cs' ! u = dec (sb S) ! u" if "u < ?n" for u
    using new_var_dec_old[OF that lens, of s e a tc seed H IX] by (simp add: cs'_def)
  have slive': "slive ?S = slive S" by (simp add: sb' e slive_def[abs_def])
  have scur': "scur ?S = scur S" by (simp add: scur_def slive' sb' e)
  have fr: "s_frozen ?S = s_frozen S @ [0]" "s_elim ?S = s_elim S @ [0]"
    by (simp_all add: simp_new_var_eff_def)
  have selim': "selim ?S = selim S" using sl fr by (auto simp: selim_def slen_ok_def sb' e nth_append less_Suc_eq)
  have sfroz': "sfroz ?S = sfroz S" using sl fr by (auto simp: sfroz_def slen_ok_def sb' e nth_append less_Suc_eq)
  have sdec': "sdec S ⊆ sdec ?S ∧ sdec ?S ⊆ insert ?n (sdec S)"
    using dec' by (auto simp: sdec_def sb' e less_Suc_eq)
  have lin: "linv F (sv ?S)" if okS: "ok (sb S)"
  proof -
    have L: "linv F (sv S)" using si okS by (simp add: simp_inv_def)
    have ev: "∀v∈velim (sv S). v < ?n" using linvD(6)[OF L] by (simp add: sv_def)
    have ed: "velim (sv S) ∩ vdec (sv S) = {}" using linvD(6)[OF L] by auto
    have ef: "velim (sv S) ∩ vfroz (sv S) = {}" using linvD(6)[OF L] by auto
    show ?thesis
    proof (rule linv_new_var[OF L])
      show "velim (sv S) ∩ vdec (sv ?S) = {}" using sdec' ed ev by (auto simp: sv_def)
      show "velim (sv S) ∩ vfroz (sv ?S) = {}" using ef by (simp add: sv_def sfroz')
    qed (use b30 in ‹simp_all add: sv_def scur' selim' sb' e fld›)
  qed
  have qo: "queue_ok S ⟹ queue_ok ?S" by (simp add: queue_ok_def fld sb' e)
  have oi: "occ_inv ?S" if u: "s_use_simp S"
  proof -
    have "occ_inv S" using si u by (simp add: simp_inv_def)
    then have "occ_ok (Suc ?n) (s_occ S @ [([], False)]) (slive S) (clits (sb S)) (arefs (ar (sb S))) (s_dirty_occ S)"
      unfolding occ_inv_def by (rule occ_new_var)
    then show ?thesis using u by (simp add: occ_inv_def fld slive' e sb')
  qed
  have us: "s_use_simp ?S = s_use_simp S" by (rule fld(2))
  have si': "simp_inv F ?S"
    using si lin qo oi us by (auto simp: simp_inv_def sb' e)
  have sw': "simp_wf H0 F R X Z ?S"
    using sw sws si' by (auto simp: simp_wf_def sb' e simp_new_var_eff_def)
  have sl': "slen_ok ?S" using sl by (simp add: slen_ok_def fr sb' e)
  have oe: "occ_ext X ?S" if u: "s_use_simp S"
  proof -
    have oe0: "occ_ext X S" using simp_wf_occD(3)[OF w u] .
    show ?thesis
      using oe0 u sl occ_refs_ok_new_var[of X "set (lrn (sb S))" "s_occ S"]
            dirty_ok_mono[of ?n "s_dirty_occ S" "Suc ?n" "s_dirty_occ S"]
      by (auto simp: occ_ext_def simp_new_var_eff_def e slen_ok_def)
  qed
  show ?thesis using sw' sl' oe us by (simp add: simp_wf_occ_def)
qed

section ‹The simplifier scalars survive the base ‹new_var››

lemma ms_solver_set_decision_var'_sk: "sskeep q inz s ⟹ ms_solver_set_decision_var' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q inz t⦄"
  unfolding ms_solver_set_decision_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=inz, runs_to_vcg] skv[where q=q and ini=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_set_decision_var'_skv: "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ ms_solver_set_decision_var' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_set_decision_var'_sk]) auto

text ‹The remaining float-unit operations only frame memory.›
lemma float_mul_skv:
  "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ ms_real_mul' x y ∙ s ?⦃Q⦄"
  "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ ms_real_div' x y ∙ s ?⦃Q⦄"
  "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ ms_real_sub_mul' x y z ∙ s ?⦃Q⦄"
  "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ ms_real_from_int' i ∙ s ?⦃Q⦄"
  "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q' r t) ⟹ ms_real_to_int' x ∙ s ?⦃Q'⦄"
  by (all ‹rule runs_to_partial_of_runs_to,
      simp add: ms_real_mul'_spec ms_real_div'_spec ms_real_sub_mul'_spec ms_real_from_int'_spec ms_real_to_int'_spec›)

lemma solver_random'_sk: "sskeep q inz s ⟹ solver_random' x1 x2 ∙ s ?⦃λ_ t. sskeep q inz t⦄"
  unfolding solver_random'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=inz, runs_to_vcg] skv[where q=q and ini=inz, runs_to_vcg]
    float_mul_skv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma solver_random'_skv: "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ solver_random' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_random'_sk]) auto

lemma ms_solver_new_var'_sk: "sskeep q inz s ⟹ ms_solver_new_var' x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q inz t⦄"
  unfolding ms_solver_new_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=inz, runs_to_vcg] skv[where q=q and ini=inz, runs_to_vcg]
    float_mul_skv[where q=q and inz=inz, runs_to_vcg] solver_random'_skv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_set_decision_var'_skv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_new_var'_skv: "sskeep q inz s ⟹ (⋀r t. sskeep q inz t ⟹ Q r t) ⟹ ms_solver_new_var' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_new_var'_sk]) auto

section ‹The base hooks survive the base ‹new_var››

text ‹‹ms_solver_new_var'_spec› gives only ‹Dead› after a failure, so the
  hook fields of the failed base state are not determined by the spec.
  They are kept by the code: ‹hkeep q ini t› extends ‹sskeep› with the hook
  fields of the base struct at ‹bp q›.  The allocator calls keep the whole
  span of ‹q› (blocks avoid it, ‹sdisj›); the only writes of the base
  dedicated heap are field updates through ‹heap_MsSolver_C_map (bp q)›.›

definition bhk :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ unit ptr × unit ptr" where
  "bhk q s ≡ (MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s (bp q)),
              MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C s (bp q)))"

definition hkeep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "hkeep q inz t ≡ sskeep q inz t ∧ bhk q t = bhk q inz"

lemma hkeep_sskeep: "hkeep q inz t ⟹ sskeep q inz t"
  by (simp add: hkeep_def)

lemma hkeep_bhk: "hkeep q inz t ⟹ bhk q t = bhk q inz"
  by (simp add: hkeep_def)

lemma hkeep_refl: "sdisj q s ⟹ hkeep q s s"
  by (simp add: hkeep_def sskeep_refl)

lemma hkeep_trans: "hkeep q s t ⟹ hkeep q t u ⟹ hkeep q s u"
  by (auto simp: hkeep_def intro: sskeep_trans)

lemma hook_heap_ded[simp]:
  "MsSolver_C.collect_hook_C (heap_MsSolver_C s p) = MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s p)"
  "MsSolver_C.collect_context_C (heap_MsSolver_C s p) = MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C s p)"
  by (simp_all add: heap_MsSolver_C_def)

lemma bhk_map_same[simp]:
  "MsSolver_C.collect_hook_C (f (heap_MsSolver_C t (bp q))) = MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q)) ⟹
   MsSolver_C.collect_context_C (f (heap_MsSolver_C t (bp q))) = MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C t (bp q)) ⟹
   bhk q (heap_MsSolver_C_map (bp q) f t) = bhk q t"
proof -
  have e: "bhk q u = (MsSolver_C.collect_hook_C (heap_MsSolver_C u (bp q)), MsSolver_C.collect_context_C (heap_MsSolver_C u (bp q)))" for u
    by (simp add: bhk_def)
  show "MsSolver_C.collect_hook_C (f (heap_MsSolver_C t (bp q))) = MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q)) ⟹
   MsSolver_C.collect_context_C (f (heap_MsSolver_C t (bp q))) = MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C t (bp q)) ⟹
   bhk q (heap_MsSolver_C_map (bp q) f t) = bhk q t"
    unfolding e by (simp only: heap_MsSolver_C.read_write_same hook_heap_ded)
qed

lemma bhk_maps[simp]:
  "bhk q (heap_MsIntSlot_C_map p0 g0 h) = bhk q h"
  "bhk q (heap_MsOccurrenceVec_C_map p1 g1 h) = bhk q h"
  "bhk q (heap_MsOccurrence_C_map p2 g2 h) = bhk q h"
  "bhk q (heap_MsWatchListVec_C_map p3 g3 h) = bhk q h"
  "bhk q (heap_MsArena_C_map p4 g4 h) = bhk q h"
  "bhk q (heap_MsClause_C_map p5 g5 h) = bhk q h"
  "bhk q (heap_MsAllocation_C_map p6 g6 h) = bhk q h"
  "bhk q (heap_MsRefQueue_C_map p7 g7 h) = bhk q h"
  "bhk q (heap_MsWatchList_C_map p8 g8 h) = bhk q h"
  "bhk q (heap_MsWatcher_C_map p9 g9 h) = bhk q h"
  "bhk q (heap_MsHeap_C_map p10 g10 h) = bhk q h"
  by (simp_all add: bhk_def heap_MsIntSlot_C_map_def heap_MsOccurrenceVec_C_map_def heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def)

lemma bhk_upd[simp]:
  "bhk q (heap_w64_update g0 t) = bhk q t"
  "bhk q (heap_w32_update g1 t) = bhk q t"
  "bhk q (heap_w8_update g2 t) = bhk q t"
  "bhk q (heap_w32'ptr_update g3 t) = bhk q t"
  "bhk q (heap_MsReal_C'ptr_update g4 t) = bhk q t"
  "bhk q (heap_unit'ptr_update g5 t) = bhk q t"
  "bhk q (heap_MsArena_C'ptr_update g6 t) = bhk q t"
  "bhk q (heap_MsWatcher_C'ptr_update g7 t) = bhk q t"
  "bhk q (heap_MsWatchList_C'ptr_update g8 t) = bhk q t"
  "bhk q (heap_MsAllocation_C'ptr_update g9 t) = bhk q t"
  "bhk q (heap_MsLit_C_update g10 t) = bhk q t"
  "bhk q (heap_MsReal_C_update g11 t) = bhk q t"
  "bhk q (heap_MsLbool_C_update g12 t) = bhk q t"
  "bhk q (heap_MsRealF_C_update g13 t) = bhk q t"
  "bhk q (heap_MsIntVec_C_update g14 t) = bhk q t"
  "bhk q (heap_MsCRefVec_C_update g15 t) = bhk q t"
  "bhk q (heap_MsRealVec_C_update g16 t) = bhk q t"
  "bhk q (heap_MsWatcherVec_C_update g17 t) = bhk q t"
  "bhk q (heap_MsClause_C'extra_C'struct_update g18 t) = bhk q t"
  "bhk q (heap_MsOccurrence_C'ptr_update g19 t) = bhk q t"
  "bhk q (dedicated_heap_MsClause_C_update g20 t) = bhk q t"
  "bhk q (dedicated_heap_MsAllocation_C_update g21 t) = bhk q t"
  "bhk q (dedicated_heap_MsWatchList_C_update g22 t) = bhk q t"
  "bhk q (dedicated_heap_MsRefQueue_C_update g23 t) = bhk q t"
  "bhk q (dedicated_heap_MsWatcher_C_update g24 t) = bhk q t"
  "bhk q (dedicated_heap_MsWatchListVec_C_update g25 t) = bhk q t"
  "bhk q (dedicated_heap_MsArena_C_update g26 t) = bhk q t"
  "bhk q (dedicated_heap_MsHeap_C_update g27 t) = bhk q t"
  "bhk q (dedicated_heap_MsOccurrenceVec_C_update g29 t) = bhk q t"
  "bhk q (dedicated_heap_MsOccurrence_C_update g30 t) = bhk q t"
  "bhk q (t⦇heap_typing := d⦈) = bhk q t"
  by (simp_all add: bhk_def)

subsection ‹The allocator calls›

lemma lift_bhk:
  assumes sd: "sdisj q (lift_global_heap g)"
  assumes ty: "∀a ∈ ptr_span q. hrs_htd h' a = hrs_htd (t_hrs_' g) a"
  assumes mem: "∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem (t_hrs_' g) a"
  shows "bhk q (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈)) = bhk q (lift_global_heap g)"
proof -
  let ?g' = "g⦇t_hrs_' := h', ghost'state_' := tbl'⦈"
  have rv: "root_ptr_valid (hrs_htd (t_hrs_' g)) q"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have rv': "root_ptr_valid (hrs_htd h') q"
    using rv root_ptr_valid_frame[of q "hrs_htd h'" "hrs_htd (t_hrs_' g)"] ty by simp
  have v: "IS_VALID(MsSolver_C) (lift_global_heap g) (bp q)"
    by (rule simp_bp_valid) (use core.root_ptr_valid_ptr_valid[OF rv] in ‹simp add: lift_global_heap_def›)
  have v': "IS_VALID(MsSolver_C) (lift_global_heap ?g') (bp q)"
    by (rule simp_bp_valid) (use core.root_ptr_valid_ptr_valid[OF rv'] in ‹simp add: lift_global_heap_def›)
  have mem': "∀a ∈ ptr_span (bp q). hrs_mem h' a = hrs_mem (t_hrs_' g) a"
    using mem bp_span_sub[of q] by blast
  have "read_dedicated_heap h' (bp q) = read_dedicated_heap (t_hrs_' g) (bp q)"
    by (rule read_ded_eq[OF _ _ mem']) (use v v' in ‹simp_all add: lift_global_heap_def›)
  then show ?thesis by (simp add: bhk_def lift_global_heap_def)
qed

text ‹The memory facts inside the proofs of ‹realloc_rel_sskeep› and
  ‹free_rel_sskeep› (Simp_Ssded), stated on their own.›
lemma realloc_rel_qmem:
  assumes rel: "(v, h', tbl') ∈ realloc_rel (p :: 'e::mem_type ptr) n (t_hrs_' g, ghost'state_' g)"
    and pre: "realloc_pre (ghost'state_' g) p"
    and sd: "sdisj q (lift_global_heap g)"
  shows "(∀a ∈ ptr_span q. hrs_htd h' a = hrs_htd (t_hrs_' g) a) ∧ (∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem (t_hrs_' g) a)"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?m = "hrs_mem ?h" let ?tbl = "ghost'state_' g"
  let ?z = "size_of TYPE('e)"
  let ?osz = "old_size ?tbl p"
  let ?OB = "{ptr_val p ..+ ?osz}"
  have tblq: "∀a sz. ?tbl a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have tyq: "∀x ∈ ptr_span q. fst (?d x)"
    using sdisj_typed[OF sd] by (simp add: lift_global_heap_def)
  have obq: "?OB ∩ ptr_span q = {}"
  proof (cases "p = NULL")
    case True then show ?thesis by (simp add: old_size_def)
  next
    case False
    then obtain sz where "?tbl (ptr_val p) = Some sz" using pre by (auto simp: realloc_pre_def)
    then show ?thesis using tblq False by (simp add: old_size_def)
  qed
  from rel consider
      (fail) "hrs_htd h' = ?d" "tbl' = ?tbl" "mem_agree ?d ?m (hrs_mem h')"
    | (ok) "fresh_block TYPE('e) (if p = NULL then ?tbl else ?tbl(ptr_val p := None))
             (release ?OB ?d) (ptr_val v) (n * ?z)"
        "hrs_htd h' = alloc_typing v n (release ?OB ?d)"
        "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))(ptr_val v ↦ n * ?z)"
        "mem_agree (release ?OB ?d) ?m (hrs_mem h')"
    by (auto simp: realloc_rel_def Let_def)
  then show ?thesis
  proof cases
    case fail
    then show ?thesis using tyq by (auto simp: mem_agree_def)
  next
    case ok
    let ?NB = "{ptr_val v ..+ n * ?z}"
    have d0q: "∀x ∈ ptr_span q. release ?OB ?d x = ?d x"
    proof
      fix x assume "x ∈ ptr_span q"
      then have "x ∉ ?OB" using obq by blast
      then show "release ?OB ?d x = ?d x" by (simp add: release_def)
    qed
    have nbq: "?NB ∩ ptr_span q = {}"
      using ok(1) d0q tyq by (fastforce simp: fresh_block_def)
    have tyeq: "∀x ∈ ptr_span q. hrs_htd h' x = ?d x"
    proof
      fix x assume x: "x ∈ ptr_span q"
      then have nx: "x ∉ ?NB" using nbq by blast
      show "hrs_htd h' x = ?d x" using ok(2) alloc_typing_other[OF nx] d0q x by simp
    qed
    moreover have "∀a ∈ ptr_span q. hrs_mem h' a = ?m a"
      using ok(4) d0q tyq by (simp add: mem_agree_def)
    ultimately show ?thesis by simp
  qed
qed

lemma free_rel_qmem:
  assumes rel: "((), h', tbl') ∈ free_rel (p :: 'e::c_type ptr) (t_hrs_' g, ghost'state_' g)"
    and pre: "free_pre (ghost'state_' g) p"
    and sd: "sdisj q (lift_global_heap g)"
  shows "(∀a ∈ ptr_span q. hrs_htd h' a = hrs_htd (t_hrs_' g) a) ∧ (∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem (t_hrs_' g) a)"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?m = "hrs_mem ?h" let ?tbl = "ghost'state_' g"
  let ?OB = "{ptr_val p ..+ old_size ?tbl p}"
  have tblq: "∀a sz. ?tbl a = Some sz ⟶ {a ..+ sz} ∩ ptr_span q = {}"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have tyq: "∀x ∈ ptr_span q. fst (?d x)"
    using sdisj_typed[OF sd] by (simp add: lift_global_heap_def)
  have obq: "?OB ∩ ptr_span q = {}"
  proof (cases "p = NULL")
    case True then show ?thesis by (simp add: old_size_def)
  next
    case False
    then obtain sz where "?tbl (ptr_val p) = Some sz" using pre by (auto simp: free_pre_def)
    then show ?thesis using tblq False by (simp add: old_size_def)
  qed
  from rel have r: "hrs_htd h' = release ?OB ?d" "mem_agree (release ?OB ?d) ?m (hrs_mem h')"
    by (auto simp: free_rel_def Let_def)
  have d0q: "∀x ∈ ptr_span q. release ?OB ?d x = ?d x"
  proof
    fix x assume "x ∈ ptr_span q"
    then have "x ∉ ?OB" using obq by blast
    then show "release ?OB ?d x = ?d x" by (simp add: release_def)
  qed
  show ?thesis using r d0q tyq by (simp add: mem_agree_def)
qed

lemma exec_realloc_hk:
  fixes p :: "'e::mem_type ptr"
  assumes sd: "sdisj q s" and Q: "⋀r t. hkeep q s t ⟹ Q (Result r) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. realloc_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     (ra, (a, b), tbl') ∈ realloc_rel p (unat n) (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal premises P for g v a b tbl'
  proof -
    have sd': "sdisj q (lift_global_heap g)" using sd P(1) by simp
    show ?thesis
      apply (rule Q)
      unfolding hkeep_def P(1)
      using realloc_rel_sskeep[OF P(3) P(2) sd'] realloc_rel_qmem[OF P(3) P(2) sd'] lift_bhk[OF sd'] by simp
  qed
  done

lemma exec_free_hk:
  fixes p :: "'e::c_type ptr"
  assumes sd: "sdisj q s" and Q: "⋀t. hkeep q s t ⟹ Q (Result ()) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. free_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     ((), (a, b), tbl') ∈ free_rel p (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal premises P for g a b tbl'
  proof -
    have sd': "sdisj q (lift_global_heap g)" using sd P(1) by simp
    show ?thesis
      apply (rule Q)
      unfolding hkeep_def P(1)
      using free_rel_sskeep[OF P(3) P(2) sd'] free_rel_qmem[OF P(3) P(2) sd'] lift_bhk[OF sd'] by simp
  qed
  done

lemma hk_anchor:
  "(sdisj q s ⟹ (⋀r t. hkeep q s t ⟹ Q r t) ⟹ P) ⟹ hkeep q inz s ⟹
   (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ P"
  by (meson hkeep_sskeep sskeep_sdisj hkeep_trans)

lemma realloc_ints_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_ints_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_ints_L_def ms_realloc_ints'_def, rule exec_realloc_hk)

lemma free_ints_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_ints_L_def ms_free_ints'_def, rule exec_free_hk)

lemma realloc_crefs_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_crefs_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_crefs_L_def ms_realloc_crefs'_def, rule exec_realloc_hk)

lemma free_crefs_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_crefs_L_def ms_free_crefs'_def, rule exec_free_hk)

lemma realloc_reals_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_reals_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_reals_L_def ms_realloc_reals'_def, rule exec_realloc_hk)

lemma free_reals_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_reals_L_def ms_free_reals'_def, rule exec_free_hk)

lemma realloc_watchers_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_watchers_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_watchers_L_def ms_realloc_watchers'_def, rule exec_realloc_hk)

lemma free_watchers_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_watchers_L_def ms_free_watchers'_def, rule exec_free_hk)

lemma realloc_watch_lists_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_watch_lists_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_watch_lists_L_def ms_realloc_watch_lists'_def, rule exec_realloc_hk)

lemma free_watch_lists_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_watch_lists_L_def ms_free_watch_lists'_def, rule exec_free_hk)

lemma realloc_allocations_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_allocations_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_allocations_L_def ms_realloc_allocations'_def, rule exec_realloc_hk)

lemma free_allocations_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_allocations_L_def ms_free_allocations'_def, rule exec_free_hk)

lemma realloc_occurrences_L_hka:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q (Result r) t) ⟹ realloc_occurrences_L p n ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result r)"]) (unfold realloc_occurrences_L_def ms_realloc_occurrences'_def, rule exec_realloc_hk)

lemma free_occurrences_L_hka:
  "hkeep q inz s ⟹ (⋀t. hkeep q inz t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ?⦃Q⦄"
  by (rule hk_anchor[where Q="λr. Q (Result ())"]) (unfold free_occurrences_L_def ms_free_occurrences'_def, rule exec_free_hk)

lemmas hk_alloc = realloc_ints_L_hka free_ints_L_hka realloc_crefs_L_hka free_crefs_L_hka realloc_reals_L_hka free_reals_L_hka realloc_watchers_L_hka free_watchers_L_hka realloc_watch_lists_L_hka free_watch_lists_L_hka realloc_allocations_L_hka free_allocations_L_hka realloc_occurrences_L_hka free_occurrences_L_hka

lemma hk_upd:
  "hkeep q inz (heap_w64_update g0 t) = hkeep q inz t"
  "hkeep q inz (heap_w32_update g1 t) = hkeep q inz t"
  "hkeep q inz (heap_w8_update g2 t) = hkeep q inz t"
  "hkeep q inz (heap_w32'ptr_update g3 t) = hkeep q inz t"
  "hkeep q inz (heap_MsReal_C'ptr_update g4 t) = hkeep q inz t"
  "hkeep q inz (heap_unit'ptr_update g5 t) = hkeep q inz t"
  "hkeep q inz (heap_MsArena_C'ptr_update g6 t) = hkeep q inz t"
  "hkeep q inz (heap_MsWatcher_C'ptr_update g7 t) = hkeep q inz t"
  "hkeep q inz (heap_MsWatchList_C'ptr_update g8 t) = hkeep q inz t"
  "hkeep q inz (heap_MsAllocation_C'ptr_update g9 t) = hkeep q inz t"
  "hkeep q inz (heap_MsLit_C_update g10 t) = hkeep q inz t"
  "hkeep q inz (heap_MsReal_C_update g11 t) = hkeep q inz t"
  "hkeep q inz (heap_MsLbool_C_update g12 t) = hkeep q inz t"
  "hkeep q inz (heap_MsRealF_C_update g13 t) = hkeep q inz t"
  "hkeep q inz (heap_MsIntVec_C_update g14 t) = hkeep q inz t"
  "hkeep q inz (heap_MsCRefVec_C_update g15 t) = hkeep q inz t"
  "hkeep q inz (heap_MsRealVec_C_update g16 t) = hkeep q inz t"
  "hkeep q inz (heap_MsWatcherVec_C_update g17 t) = hkeep q inz t"
  "hkeep q inz (heap_MsClause_C'extra_C'struct_update g18 t) = hkeep q inz t"
  "hkeep q inz (heap_MsOccurrence_C'ptr_update g19 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsClause_C_update g20 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsAllocation_C_update g21 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsWatchList_C_update g22 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsRefQueue_C_update g23 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsWatcher_C_update g24 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsWatchListVec_C_update g25 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsArena_C_update g26 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsHeap_C_update g27 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsOccurrenceVec_C_update g29 t) = hkeep q inz t"
  "hkeep q inz (dedicated_heap_MsOccurrence_C_update g30 t) = hkeep q inz t"
  "hkeep q inz (heap_MsIntSlot_C_map p0 h0 t) = hkeep q inz t"
  "hkeep q inz (heap_MsOccurrenceVec_C_map p1 h1 t) = hkeep q inz t"
  "hkeep q inz (heap_MsOccurrence_C_map p2 h2 t) = hkeep q inz t"
  "hkeep q inz (heap_MsWatchListVec_C_map p3 h3 t) = hkeep q inz t"
  "hkeep q inz (heap_MsArena_C_map p4 h4 t) = hkeep q inz t"
  "hkeep q inz (heap_MsClause_C_map p5 h5 t) = hkeep q inz t"
  "hkeep q inz (heap_MsAllocation_C_map p6 h6 t) = hkeep q inz t"
  "hkeep q inz (heap_MsRefQueue_C_map p7 h7 t) = hkeep q inz t"
  "hkeep q inz (heap_MsWatchList_C_map p8 h8 t) = hkeep q inz t"
  "hkeep q inz (heap_MsWatcher_C_map p9 h9 t) = hkeep q inz t"
  "hkeep q inz (heap_MsHeap_C_map p10 h10 t) = hkeep q inz t"
  by (simp_all add: hkeep_def sk_upd)

lemma hk_solver_map:
  "hkeep q inz t ⟹
   MsSolver_C.collect_hook_C (f (heap_MsSolver_C t (bp q))) = MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q)) ⟹
   MsSolver_C.collect_context_C (f (heap_MsSolver_C t (bp q))) = MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C t (bp q)) ⟹
   hkeep q inz (heap_MsSolver_C_map (bp q) f t)"
  by (simp add: hkeep_def sk_upd)

lemma hkeep_cong:
  "hkeep q inz t ⟹ dedicated_heap_MsSimpSolver_C u = dedicated_heap_MsSimpSolver_C t ⟹
   heap_typing u = heap_typing t ⟹ ghost'state_'' u = ghost'state_'' t ⟹
   dedicated_heap_MsSolver_C u = dedicated_heap_MsSolver_C t ⟹ hkeep q inz u"
  unfolding hkeep_def by (auto intro: sskeep_cong simp: bhk_def)

lemma hk_acq_MsReal_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsReal_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsReal_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsReal_C.stack_ptr_acquire_def bhk_def by (simp add: fold_keep[where g=dedicated_heap_MsSolver_C])
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsReal_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsReal_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsReal_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsReal_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsReal_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsReal_C.stack_ptr_release_def bhk_def by (simp add: fold_keep[where g=dedicated_heap_MsSolver_C])
  then show ?thesis
    using sk_rel_MsReal_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemmas hk_acq = hk_acq_MsReal_C
lemmas hk_rel = hk_rel_MsReal_C

method hk = (assumption | (rule hk_acq, (hk)[1], (assumption | (simp; fail))) | (rule hk_rel, assumption, (hk)[1], (hk)[1]) |
  (simp (no_asm) only: hk_upd, ((hk)[1])?) | (rule hk_solver_map, (hk)[1], (simp; fail), (simp; fail)) |
  (erule hkeep_cong; simp (no_asm); fail))

named_theorems hkv "runs_to_vcg rules keeping hkeep (instantiate q and inz)"

lemma whileLoop_hkv[hkv]:
  "hkeep q inz s ⟹ (⋀a u. C a u ⟹ hkeep q inz u ⟹ B a ∙ u ?⦃λ_ u'. hkeep q inz u'⦄) ⟹
   (⋀r u. hkeep q inz u ⟹ P r u) ⟹ whileLoop C B a ∙ s ?⦃P⦄"
  by (rule runs_to_partial_whileLoop[where I="λ_ u. hkeep q inz u"]) auto

lemma float_hkv:
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_real_mul' x y ∙ s ?⦃Q⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_real_div' x y ∙ s ?⦃Q⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_real_sub_mul' x y z ∙ s ?⦃Q⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_real_from_int' i ∙ s ?⦃Q⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q' r t) ⟹ ms_real_to_int' x ∙ s ?⦃Q'⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q'' r t) ⟹ ms_real_gt' x y ∙ s ?⦃Q''⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q'' r t) ⟹ ms_real_lt' x y ∙ s ?⦃Q''⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q'' r t) ⟹ ms_real_le' x y ∙ s ?⦃Q''⦄"
  "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q'' r t) ⟹ ms_real_ge' x y ∙ s ?⦃Q''⦄"
  by (all ‹rule runs_to_partial_of_runs_to,
      simp add: ms_real_mul'_spec ms_real_div'_spec ms_real_sub_mul'_spec ms_real_from_int'_spec ms_real_to_int'_spec
                ms_real_gt'_spec ms_real_lt'_spec ms_real_le'_spec ms_real_ge'_spec›)

lemma ms_vec_reserve'_hk: "hkeep q inz s ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_vec_reserve'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_hk]) auto

lemma ms_vec_push'_hk: "hkeep q inz s ⟹ ms_vec_push' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_vec_push'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_push'_hk]) auto

lemma ms_vec_grow_to'_hk: "hkeep q inz s ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_grow_to'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_vec_grow_to'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_grow_to'_hk]) auto

lemma ms_cref_vec_reserve'_hk: "hkeep q inz s ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_cref_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_cref_vec_reserve'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_hk]) auto

lemma ms_real_vec_reserve'_hk: "hkeep q inz s ⟹ ms_real_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_real_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_real_vec_reserve'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_real_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_reserve'_hk]) auto

lemma ms_watch_list_vec_reserve'_hk: "hkeep q inz s ⟹ ms_watch_list_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_watch_list_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_watch_list_vec_reserve'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_watch_list_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_reserve'_hk]) auto

lemma ms_watcher_vec_init'_hk: "hkeep q inz s ⟹ ms_watcher_vec_init' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_watcher_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_watcher_vec_init'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_init'_hk]) auto

lemma solver_var_order'_hk: "hkeep q inz s ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding solver_var_order'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma solver_var_order'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_var_order'_hk]) auto

lemma heap_percolate_up'_hk: "hkeep q inz s ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding heap_percolate_up'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma heap_percolate_up'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_up'_hk]) auto

lemma ms_heap_insert'_hk: "hkeep q inz s ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_heap_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_heap_insert'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_insert'_hk]) auto

lemma solver_fail'_hk: "hkeep q inz s ⟹ solver_fail' (bp q) ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding solver_fail'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma solver_fail'_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ solver_fail' (bp q) ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_hk]) auto

lemma solver_random'_hk: "hkeep q inz s ⟹ solver_random' (bp q) x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding solver_random'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma solver_random'_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ solver_random' (bp q) x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_random'_hk]) auto

lemma ms_solver_set_decision_var'_hk: "hkeep q inz s ⟹ ms_solver_set_decision_var' (bp q) x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_set_decision_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_solver_set_decision_var'_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_set_decision_var' (bp q) x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_set_decision_var'_hk]) auto

lemma hook_ded_map[simp]:
  "MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C (heap_MsSolver_C_map p f t) p) = MsSolver_C.collect_hook_C (f (heap_MsSolver_C t p))"
  "MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C (heap_MsSolver_C_map p f t) p) = MsSolver_C.collect_context_C (f (heap_MsSolver_C t p))"
  by (simp_all only: hook_heap_ded[symmetric] heap_MsSolver_C.read_write_same)

lemma nv_res5_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_res5 (bp q) v n ∙ s ?⦃Q⦄"
  unfolding nv_res5_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma nv_rest_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_rest (bp q) n ∙ s ?⦃Q⦄"
  unfolding nv_rest_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma nv_rnd_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_rnd (bp q) a ∙ s ?⦃Q⦄"
  unfolding nv_rnd_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma nv_winit_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_winit (bp q) n ∙ s ?⦃Q⦄"
  unfolding nv_winit_def nv_wloop_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma nv_elems_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_elems (bp q) sg n a ∙ s ?⦃Q⦄"
  unfolding nv_elems_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma nv_sizes_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_sizes (bp q) v n ∙ s ?⦃Q⦄"
  unfolding nv_sizes_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma nv_fin_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ nv_fin (bp q) e out n ∙ s ?⦃Q⦄"
  unfolding nv_fin_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_random'_hkv[where q=q and inz=inz, runs_to_vcg] ms_solver_set_decision_var'_hkv[where q=q and inz=inz, runs_to_vcg]
  apply (rule runs_to_partial_weaken[where Q="λ_ t. hkeep q inz t"])
   apply runs_to_vcg
   apply (all ‹hk?›)
  done

lemma ms_solver_new_var'_hk: "hkeep q inz s ⟹ ms_solver_new_var' (bp q) x2 x3 x4 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding nv_fold
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    solver_fail'_hkv[where q=q and inz=inz, runs_to_vcg]
    nv_res5_hkv[where q=q and inz=inz, runs_to_vcg] nv_rest_hkv[where q=q and inz=inz, runs_to_vcg] nv_rnd_hkv[where q=q and inz=inz, runs_to_vcg] nv_winit_hkv[where q=q and inz=inz, runs_to_vcg] nv_elems_hkv[where q=q and inz=inz, runs_to_vcg] nv_sizes_hkv[where q=q and inz=inz, runs_to_vcg] nv_fin_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk?›)
  done

lemma ms_solver_new_var'_hkv: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_new_var' (bp q) x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_new_var'_hk]) auto

section ‹Out cells whose validity depends only on their own span›

text ‹‹ms_solver_new_var'_spec› asks for ‹root_ptr_valid› of the out cell,
  which fails for ‹&slot.value› of a stack ‹MsIntSlot›; the proof only needs
  that the cell stays valid while the typing of its span is unchanged.›
definition vstab :: "lifted_globals ⇒ 32 word ptr ⇒ bool" where
  "vstab s w ≡ ∀t :: lifted_globals. (∀x∈ptr_span w. heap_typing t x = heap_typing s x) ⟶ IS_VALID(32 word) t w"

lemma vstab_valid: fixes t :: lifted_globals shows "vstab s w ⟹ ∀x∈ptr_span w. heap_typing t x = heap_typing s x ⟹ IS_VALID(32 word) t w"
  unfolding vstab_def by blast

lemma vstab_cong: fixes t :: lifted_globals shows "vstab s w ⟹ ∀x∈ptr_span w. heap_typing t x = heap_typing s x ⟹ vstab t w"
  by (simp add: vstab_def)

lemma vstab_root: "root_ptr_valid (heap_typing s) w ⟹ vstab s w"
  unfolding vstab_def using core.root_ptr_valid_ptr_valid root_ptr_valid_cong by blast

lemma vstab_slot: "root_ptr_valid (heap_typing s) slot ⟹ vstab s (outp (nxp slot))"
  unfolding vstab_def
proof (intro allI impI)
  fix t assume rv: "root_ptr_valid (heap_typing s) slot"
    and ty: "∀x∈ptr_span (outp (nxp slot)). heap_typing t x = heap_typing s x"
  have "root_ptr_valid (heap_typing t) slot"
    by (rule root_ptr_valid_cong[OF rv]) (use ty slot_val_span[of slot] in simp)
  then show "IS_VALID(32 word) t (outp (nxp slot))"
    by (rule slot_val_valid[OF core.root_ptr_valid_ptr_valid])
qed


lemma nv_fin_spec_v:
  fixes n :: "64 word" and out :: "32 signed word ptr"
  assumes rep: "solver_rep s p c" and nf: "¬ failed c" and eb: "e ≤ 1" and n: "unat n = N" and Nb: "N < 1073741823"
    and nvc: "nv c = Suc N"
    and ld: "length (dec c) = nv c" "nv c ≤ length (act c)" "length (hix c) = nv c"
    and ro: "vstab s (outp out)" and xo: "xloc s p (ptr_span (outp out))"
  shows "nv_fin p e out n ∙ s ⦃λr t. sstep s p (ptr_span (outp out)) t ∧
      (∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x) ∧
      ((r = Exn 1 ∧ heap_w32 t (outp out) = UCAST(64 → 32) n ∧
        (∃H IX. set_dec_heap c N (e ≠ 0) H IX ∧ solver_rep t p (set_dec c N (e ≠ 0) H IX))) ∨
       (r = Exn 0 ∧ Dead t p))⦄"
proof -
  have v: "sint (UCAST(64 → 32 signed) n) = int N" using sint_ucast_64_s32[of n] n Nb by simp
  have vb: "int N < 2^31" using Nb by simp
  show ?thesis
    unfolding nv_fin_def v
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_solver_set_decision_var'_spec[OF rep eb vb ld]])
    using nf nvc apply simp
    apply (elim disjE conjE exE)
    subgoal premises P for r t H IX
    proof -
      have rt: "solver_rep t p (set_dec c N (e ≠ 0) H IX)" and st: "sstep s p {} t" using P by simp_all
      have ty: "∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x" by (rule sstep_xloc_typing[OF st xo])
      have xt: "xloc t p (ptr_span (outp out))" by (rule xloc_step[OF st xo ty])
      have vt: "IS_VALID(32 word) t (outp out)" by (rule vstab_valid[OF ro ty])
      note w = Assign4.out_write[OF rt xt, of "UCAST(64 → 32) n"]
      show ?thesis
        apply (simp add: P(3))
        apply runs_to_vcg
        using vt w sstep_trans[OF st] ty P by auto
    qed
    subgoal premises P for r t
    proof -
      have st: "sstep s p {} t" and d: "Dead t p" and r0: "r = 0" using P by simp_all
      have st': "sstep s p (ptr_span (outp out)) t" by (rule sstep_mono[OF st]) simp
      have ty: "∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x" by (rule sstep_xloc_typing[OF st xo])
      show ?thesis
        apply (simp add: r0)
        apply runs_to_vcg
        using st' ty d by simp
    qed
    done
qed


lemma nv_body_spec_v:
  fixes n :: "64 word" and out :: "32 signed word ptr"
  assumes rep: "solver_rep s1 p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)" and rc: "rcaps s1 p (Suc (nv cs))"
    and nf: "¬ failed cs" and ln: "nv_lens cs" and n: "unat n = nv cs" and nb: "nv cs < 1073741823"
    and sg: "sg ≤ 1" and eb: "e ≤ 1" and tc: "Suc (nv cs) ≤ tc"
    and va: "IS_VALID(MsReal_C) s1 a" and xz: "xloc s1 p (ptr_span a ∪ ptr_span (outp out))"
    and ro: "vstab s1 (outp out)"
  shows "do { nv_rnd p a; nv_winit p n; nv_elems p sg n a; nv_sizes p (nv_vecs p) n; nv_fin p e out n } ∙ s1
           ⦃λr t. zf s1 p (ptr_span a ∪ ptr_span (outp out)) t ∧ (∃c. solver_rep t p c) ∧ nvR cs p sg e out n r t⦄"
proof -
  let ?Z = "ptr_span a ∪ ptr_span (outp out)" and ?N = "nv cs"
  let ?c2 = "cs⦇tcap := tc, hix := hix cs @ [-1]⦈"
  have L: "length (pol cs) = ?N" "length (dec cs) = ?N" "length (seen cs) = ?N" "length (lvl cs) = ?N"
    "length (rsn cs) = ?N" "length (act cs) = ?N" "length (hix cs) = ?N" "length (cst.wl cs) = 2 * ?N"
    using ln by (simp_all add: nv_lens_def)
  have xa: "xloc s1 p (ptr_span a)" using xz by (auto simp: xloc_def)
  have dead_ok: "zf s1 p ?Z t ∧ (∃c. solver_rep t p c) ∧ nvR cs p sg e out n (Exn 0) t" if "zf s1 p ?Z t" "Dead t p" for t
    using that by (auto simp: nvR_def Dead_def)
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF nv_rnd_spec[OF rep va xa rc]])
    subgoal premises P1 for r t1
    proof -
      have z1: "zf s1 p ?Z t1" by (rule zf_step[OF xz zf_refl]) (use P1 in auto)
      show ?thesis
      proof (cases r)
        case (Exception x)
        then show ?thesis using P1 z1 dead_ok by auto
      next
        case (Result u)
        obtain sd where r1: "solver_rep t1 p (?c2⦇cfg := (cfg ?c2)⦇random_seed := sd⦈⦈)" and rc1: "rcaps t1 p (Suc ?N)"
          using P1 Result by auto
        let ?c3 = "?c2⦇cfg := (cfg ?c2)⦇random_seed := sd⦈⦈"
        have lw: "length (cst.wl ?c3) = 2 * ?N" using L by simp
        have cap1: "2 * Suc ?N ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t1 (swl p)))"
          using rc1 by (simp add: rcaps_def)
        show ?thesis
          apply (simp add: Result)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF nv_winit_spec[OF r1 lw n nb cap1]])
          subgoal premises P2 for r2 t2
          proof -
            let ?c4 = "?c3⦇cst.wl := cst.wl ?c3 @ [([], False), ([], False)]⦈"
            have r2: "solver_rep t2 p ?c4" and st2: "sstep t1 p {} t2"
              and vh2: "heap_MsIntVec_C t2 = heap_MsIntVec_C t1" "heap_MsCRefVec_C t2 = heap_MsCRefVec_C t1"
                "heap_MsRealVec_C t2 = heap_MsRealVec_C t1"
              using P2 by simp_all
            have z2: "zf s1 p ?Z t2" by (rule zf_step0[OF xz z1 st2])
            have n4: "unat n = nv ?c4" using n by simp
            have l4: "length (pol ?c4) = nv ?c4" "length (dec ?c4) = nv ?c4" "length (lvl ?c4) = nv ?c4"
              "length (seen ?c4) = nv ?c4" "length (rsn ?c4) = nv ?c4" "length (act ?c4) = nv ?c4" using L by simp_all
            have cc: "∀k<5. Suc (nv ?c4) ≤ icapv t2 p (vfs ! k)"
              "Suc (nv ?c4) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t2 (cvp p CReasons)))"
              "Suc (nv ?c4) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t2 (sact p)))"
              using rc1 vh2 by (simp_all add: rcaps_def)
            show ?thesis
              apply (simp add: P2)
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF nv_elems_spec[OF r2 n4 l4 cc, of sg a]])
              subgoal premises P3 for r3 t3
              proof -
                have r3: "solver_rep t3 p ?c4" and st3: "sstep t2 p {} t3"
                  and vh3: "heap_MsIntVec_C t3 = heap_MsIntVec_C t2" "heap_MsCRefVec_C t3 = heap_MsCRefVec_C t2"
                    "heap_MsRealVec_C t3 = heap_MsRealVec_C t2"
                  using P3 by simp_all
                have z3: "zf s1 p ?Z t3" by (rule zf_step0[OF xz z2 st3])
                have cc3: "∀k<5. Suc (nv ?c4) ≤ icapv t3 p (vfs ! k)"
                  "Suc (nv ?c4) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t3 (cvp p CReasons)))"
                  "Suc (nv ?c4) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t3 (sact p)))"
                  using cc vh3 by simp_all
                have hw: "∀k<5. heap_w32 t3 (ivcell t3 p (vfs ! k) (uint n)) = nvval sg k"
                proof (intro allI impI)
                  fix k :: nat assume k: "k < 5"
                  then have "k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4" by linarith
                  then show "heap_w32 t3 (ivcell t3 p (vfs ! k) (uint n)) = nvval sg k"
                    using P3 vh3 by (elim disjE) (simp_all add: nvval_def)
                qed
                have hr: "heap_w32 t3 (MsCRefVec_C.data_C (heap_MsCRefVec_C t3 (cvp p CReasons)) +⇩p uint n) = 0xFFFFFFFF"
                  using P3 vh3 by simp
                have ha: "heap_MsReal_C t3 (MsRealVec_C.data_C (heap_MsRealVec_C t3 (sact p)) +⇩p uint n) = heap_MsReal_C t2 a"
                  using P3 vh3 by simp
                have nb4: "nv ?c4 < 1073741823" using nb by simp
                show ?thesis
                  apply (simp add: P3)
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF nv_sizes_spec[OF r3 n4 nb4 l4 cc3 hw hr ha]])
                  subgoal premises P4 for r4 t4
                  proof -
                    let ?av = "MsReal_C.bits_C (heap_MsReal_C t2 a)"
                    let ?raw = "new_var_raw cs (sg ≠ 0) ?av tc sd"
                    have e5: "(nvx 5 ?c4 (sint (UCAST(8 → 32) sg)))⦇rsn := rsn ?c4 @ [0xFFFFFFFF], act := act ?c4 @ [?av]⦈ = ?raw"
                      using new_var_raw_eq[OF sg ln, where tc=tc and sd=sd and a="?av"] by simp
                    have r4: "solver_rep t4 p ?raw" and st4: "sstep t3 p {} t4" using P4 e5 by simp_all
                    have z4: "zf s1 p ?Z t4" by (rule zf_step0[OF xz z3 st4])
                    have ty4: "∀x∈?Z. heap_typing t4 x = heap_typing s1 x" using z4 by (simp add: zf_def)
                    have ro4: "vstab t4 (outp out)" by (rule vstab_cong[OF ro]) (use ty4 in auto)
                    have xo4: "xloc t4 p (ptr_span (outp out))" using zf_xloc[OF xz z4] by (auto simp: xloc_def)
                    have f4: "¬ failed ?raw" "nv ?raw = Suc ?N" "length (dec ?raw) = nv ?raw" "nv ?raw ≤ length (act ?raw)"
                      "length (hix ?raw) = nv ?raw"
                      using nf L by (simp_all add: new_var_raw_def)
                    show ?thesis
                      apply (simp add: P4)
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF nv_fin_spec_v[OF r4 f4(1) eb n nb f4(2-5) ro4 xo4]])
                      subgoal premises P5 for r5 t5
                      proof -
                        have z5: "zf s1 p ?Z t5" by (rule zf_step[OF xz z4]) (use P5 in auto)
                        have ok: "new_var_ok cs (e ≠ 0) tc H IX" if "set_dec_heap ?raw ?N (e ≠ 0) H IX" for H IX
                          using that tc by (simp add: new_var_ok_def set_dec_heap_def new_var_raw_def)
                        show ?thesis
                        proof (cases "r5 = Exn 0")
                          case True then show ?thesis using P5 z5 by (auto simp: nvR_def Dead_def)
                        next
                          case False
                          then obtain H IX where o: "r5 = Exn 1" "heap_w32 t5 (outp out) = UCAST(64 → 32) n"
                            "set_dec_heap ?raw ?N (e ≠ 0) H IX" "solver_rep t5 p (set_dec ?raw ?N (e ≠ 0) H IX)"
                            using P5 by auto
                          have "nvR cs p sg e out n r5 t5" unfolding nvR_def new_var_def using o ok[OF o(3)] by blast
                          then show ?thesis using z5 o(4) by auto
                        qed
                      qed
                      done
                  qed
                  done
              qed
              done
          qed
          done
      qed
    qed
    done
qed


section ‹‹ms_solver_new_var› keeps the typing of the out cell›

text ‹Copy of ‹ms_solver_new_var'_spec› (Assign4.thy) whose post also keeps
  the typing of the out cell (needed when the out cell is a stack slot of
  the caller that is read and released afterwards).›
lemma ms_solver_new_var'_spec_ty:
  fixes out :: "32 signed word ptr"
  assumes rep: "solver_rep s p cs" and ln: "nv_lens cs" and sg: "sg ≤ 1" and eb: "e ≤ 1"
    and ro: "vstab s (outp out)" and xo: "xloc s p (ptr_span (outp out))"
  shows "ms_solver_new_var' p sg e out ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else sstep s p (ptr_span (outp out)) t ∧ (∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x) ∧
       ((r = Result 1 ∧ nv cs < 1073741823 ∧ heap_w32 t (outp out) = of_nat (nv cs) ∧
         (∃a tc sd H IX. new_var_ok cs (e ≠ 0) tc H IX ∧ solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX))) ∨
        (r = Result 0 ∧ Dead t p))⦄"
proof (cases "failed cs")
  case True
  show ?thesis unfolding nv_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] True by simp_all
next
  case False
  have nsz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))) = nv cs" by (rule solver_nv_size[OF rep])
  let ?O = "ptr_span (outp out)"
  have tyO: "∀x∈?O. heap_typing t x = heap_typing s x" if "sstep s p {} t" for t
    by (rule sstep_xloc_typing[OF that xo])
  show ?thesis unfolding nv_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] False apply simp_all
    subgoal
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"]])
      subgoal for r t using tyO[of t] sstep_mono[of s p "{}" t ?O] by auto
      done
    subgoal premises P
    proof -
      let ?n = "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C''])))"
      let ?N = "nv cs"
      have n: "unat ?n = ?N" using nsz by simp
      have nb: "?N < 1073741823" using P(2) n by (simp add: word_le_nat_alt)
      have n1: "unat (?n + 1) = Suc ?N" by (subst unat_Suc2) (use n nb in ‹auto simp: unat_minus_one_word›)
      have L: "nv cs ≤ length (act cs)" "length (hix cs) = nv cs" using ln by (simp_all add: nv_lens_def)
      show ?thesis
        apply (rule runs_to_weaken[OF nv_res5_spec[OF rep, of ?n]])
        subgoal premises Q for r t1
        proof (cases r)
          case (Exception x)
          then show ?thesis using Q sstep_mono[OF _ empty_subsetI] tyO[OF conjunct1[OF Q]] by (cases x) auto
        next
          case (Result i)
          have r1: "solver_rep t1 p cs" and st1: "sstep s p {} t1" and c51: "∀k<5. Suc ?N ≤ icapv t1 p (vfs ! k)"
            using Q Result n1 by auto
          show ?thesis
            apply (simp add: Result)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF nv_rest_spec[OF r1 L nb n c51]])
            subgoal premises R for r t2
            proof (cases r)
              case (Exception x)
              then show ?thesis using R sstep_trans[OF st1] sstep_mono[OF _ empty_subsetI] tyO[OF sstep_trans[OF st1 conjunct1[OF R]]] by (cases x) auto
            next
              case (Result u)
              obtain tc where tc: "Suc ?N ≤ tc" and r2: "solver_rep t2 p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)"
                using R Result by auto
              have rc2: "rcaps t2 p (Suc ?N)" and st2: "sstep s p {} t2" using R Result sstep_trans[OF st1] by auto
              show ?thesis
                apply (simp add: Result)
                apply (rule MsReal_C.runs_to_guard_with_fresh_stack_ptr)
                subgoal premises P0 for d a vs
                proof -
                  have al: "(a, d) ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing t2)" using P0 by (simp add: One_nat_def)
                  have ty2: "∀x∈?O. heap_typing t2 x = heap_typing s x" by (rule sstep_xloc_typing[OF st2 xo])
                  have xo2: "xloc t2 p ?O" by (rule xloc_step[OF st2 xo ty2])
                  have dor: "?O ∩ ptr_span a = {}"
                    by (rule disj_stack_free[OF xloc_not_sf[OF xo2]]) (use stack_alloc_facts(2)[OF al] in simp)
                  have ro2: "vstab t2 (outp out)" by (rule vstab_cong[OF ro]) (use ty2 in auto)
                  have uc: "UCAST(64 → 32) ?n = of_nat ?N" by (rule ucast_64_32_nat[OF n])
                  let ?R = "λr t. nvR cs p sg e out ?n r t ∧ (∀x∈?O. heap_typing t x = heap_typing s x)"
                  show ?thesis
                    apply (rule runs_to_weaken[OF real_stack_wrapV[OF r2 al, where Y="?O" and R="?R", unfolded One_nat_def]])
                    defer
                    subgoal premises Q for r t
                    proof -
                      have "nvR cs p sg e out ?n r (heap_MsReal_C.stack_ptr_release (Suc 0) a t)"
                        by (rule nvR_frame[OF conjunct1[OF Q(1)] Q(3) Q(2) dor])
                      moreover have "∀x∈?O. heap_typing (heap_MsReal_C.stack_ptr_release (Suc 0) a t) x = heap_typing s x"
                      proof
                        fix x assume x: "x ∈ ?O"
                        then have "x ∉ ptr_span a" using dor by blast
                        then show "heap_typing (heap_MsReal_C.stack_ptr_release (Suc 0) a t) x = heap_typing s x"
                          using lframe_typing_out[OF Q(3)] conjunct2[OF Q(1)] x by simp
                      qed
                      ultimately show ?thesis by (rule conjI)
                    qed
                    subgoal premises I for r t
                    proof -
                      let ?t = "heap_MsReal_C.stack_ptr_release (Suc 0) a t"
                      have rv: "root_ptr_valid (heap_typing t) a" and st': "sstep t2 p ?O ?t" and R: "nvR cs p sg e out ?n r ?t"
                        and tyt: "∀x∈?O. heap_typing ?t x = heap_typing s x"
                        using I by simp_all
                      have s': "sstep s p ?O ?t" by (rule sstep_trans[OF st2 st'])
                      consider (ok) "r = Exn 1" "heap_w32 ?t (outp out) = UCAST(64 → 32) ?n"
                          "∃a tc sd H IX. new_var_ok cs (e ≠ 0) tc H IX ∧ solver_rep ?t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX)"
                        | (bad) "r = Exn 0" "Dead ?t p"
                        using R unfolding nvR_def by blast
                      then show ?thesis
                      proof cases
                        case ok then show ?thesis using rv s' nb uc tyt by simp
                      next
                        case bad then show ?thesis using rv s' tyt by simp
                      qed
                    qed
                    subgoal premises B for s1
                    proof -
                      have r1: "solver_rep s1 p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)" and sf1: "sfp s1 p = sfp t2 p"
                        and va: "IS_VALID(MsReal_C) s1 a" and xa: "xloc s1 p (ptr_span a)" and fr1: "lframe (ptr_span a) t2 s1"
                        using B by simp_all
                      have da: "ptr_span a ∩ ptr_span p = {}" using xa solver_rep_valid[OF r1] by (auto simp: xloc_def sfp_def)
                      have rc1: "rcaps s1 p (Suc ?N)" by (rule rcaps_lframe[OF rc2 fr1 da])
                      have xo1: "xloc s1 p ?O ∧ (∀x∈?O. heap_typing s1 x = heap_typing t2 x)"
                        by (rule xloc_frame[OF xo2 fr1 dor sf1])
                      have xz: "xloc s1 p (ptr_span a ∪ ?O)" using xa xo1 by (auto simp: xloc_def)
                      have ro1: "vstab s1 (outp out)" by (rule vstab_cong[OF ro2]) (use xo1 in auto)
                      show ?thesis
                        apply (rule runs_to_weaken[OF nv_body_spec_v[OF r1 rc1 False ln n nb sg eb tc va xz ro1]])
                        using xo1 ty2 by (auto simp: zf_def Un_commute)
                    qed
                    done
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed

section ‹The base ‹new_var› on the embedded solver›

text ‹Like ‹simp_step›, plus caller cells ‹X› (as ‹xstep› of Simp_Merge,
  which is not imported here).›
definition nstep :: "MsSimpSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "nstep q X s t ≡ ∃B. sfresh s (sr.ssfp s q) B ∧ lframe (sr.ssfp s q ∪ B ∪ X) s t ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"

lemma nstep_refl[simp]: "nstep q X s s"
  unfolding nstep_def by (rule exI[of _ "{}"]) (simp add: sfresh_def lframe_refl)

lemma nstep_simp: "simp_step q s t ⟹ nstep q X s t"
  unfolding simp_step_def nstep_def by (blast intro: lframe_mono)

lemma nstep_mono: "nstep q X s t ⟹ X ⊆ Y ⟹ nstep q Y s t"
  unfolding nstep_def by (blast intro: lframe_mono)

text ‹A later simplifier step (or a frame inside the footprint and ‹X›).›
lemma nstep_simp_trans:
  assumes 1: "nstep q X s t" and 2: "simp_step q t u"
    and xl: "∀x∈X. x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  shows "nstep q X s u"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1 ∪ X) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: nstep_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q) B2" "lframe (sr.ssfp t q ∪ B2) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ B2"
    using 2 by (auto simp: simp_step_def)
  have x2: "X ∩ B2 = {}" using b2(1) xl by (auto simp: sfresh_def)
  have fr: "lframe (sr.ssfp s q ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sr.ssfp s q) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sr.ssfp s q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" using x by blast
      then have xX: "x ∉ X" using x2 by blast
      have ty: "heap_typing t x = heap_typing s x" using False xX lframe_typing_out[OF b1(2)] by blast
      have "x ∉ sr.ssfp t q" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding nstep_def using fr sf b2(3) b1(3) by blast
qed

lemma nstep_lframe:
  assumes x: "nstep q X s t" and fr: "lframe A t u" and A: "A ⊆ sr.ssfp t q ∪ X" and e: "sr.ssfp u q = sr.ssfp t q"
  shows "nstep q X s u"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using x by (auto simp: nstep_def)
  have "lframe (sr.ssfp s q ∪ B ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use A b(3) in blast)
  then show ?thesis unfolding nstep_def using b e by blast
qed

lemma new_var_hooks: "hooks (new_var cs s e a tc seed H IX) = hooks cs"
  by (simp add: new_var_def set_dec_def new_var_raw_def)

text ‹The hooks of a represented base are those of the struct.›
lemma bhk_hooks:
  assumes "solver_rep s (bp q) c" "solver_rep t (bp q) c'" "bhk q t = bhk q s"
  shows "coll_hook (hooks c') = coll_hook (hooks c) ∧ coll_ctx (hooks c') = coll_ctx (hooks c)"
  using solver_rep_scalars_heap[OF assms(1)] solver_rep_scalars_heap[OF assms(2)] assms(3)
  by (simp add: scalars_fields_def bhk_def)

text ‹A core step on the base, lifted (with the caller cells ‹X›).›
lemma simp_rep_sstepX:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) X t" and b: "solver_rep t (bp q) cs'"
    and dX: "X ∩ sr.sofp s q = {}" and sd: "ssded q s t"
    and hk: "coll_hook (hooks cs') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks cs') = coll_ctx (hooks (sb ss))"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ nstep q X s t"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ X) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  have hk': "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
    using sr.simp_rep_ctx[OF r] hk by simp
  note k = sr.simp_rep_core_step[OF r st b dX sd hk']
  have "nstep q X s t"
    unfolding nstep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF fresh sr.sfp_ssfp order_refl])
    show "lframe (sr.ssfp s q ∪ B ∪ X) s t" by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of s q] in blast)
    show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using k sub by blast
  qed
  then show ?thesis using k by blast
qed

lemma simp_base_new_var:
  fixes ou :: "32 signed word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ln: "nv_lens (sb ss)" and sg: "sg ≤ 1" and eb: "e ≤ 1"
    and ro: "vstab s (outp ou)" and xo: "xloc s (bp q) (ptr_span (outp ou))"
    and od: "ptr_span (outp ou) ∩ sr.sofp s q = {}"
  shows "ms_solver_new_var' (bp q) sg e ou ∙ s ⦃λr t. hkeep q s t ∧
     (if failed (sb ss) then r = Result 0 ∧ t = s
      else nstep q (ptr_span (outp ou)) s t ∧ (∀x∈ptr_span (outp ou). heap_typing t x = heap_typing s x) ∧
        ((r = Result 1 ∧ nv (sb ss) < 1073741823 ∧ heap_w32 t (outp ou) = of_nat (nv (sb ss)) ∧
          (∃a tc sd H IX. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
             sr.simp_rep t q (ss⦇sb := new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX⦈))) ∨
         (r = Result 0 ∧ sr.SDead t q)))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_new_var'_hk[OF hkeep_refl[OF sd]]
                                                                 ms_solver_new_var'_spec_ty[OF rb ln sg eb ro xo]]])
    subgoal premises P for res t
    proof (cases "failed (sb ss)")
      case True then show ?thesis using P by auto
    next
      case False
      have hk: "hkeep q s t" and st: "sstep s (bp q) (ptr_span (outp ou)) t"
        and ty: "∀x∈ptr_span (outp ou). heap_typing t x = heap_typing s x"
        and D: "(res = Result 1 ∧ nv (sb ss) < 1073741823 ∧ heap_w32 t (outp ou) = of_nat (nv (sb ss)) ∧
                 (∃a tc sd H IX. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧ solver_rep t (bp q) (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX))) ∨
                (res = Result 0 ∧ Dead t (bp q))"
        using P False by simp_all
      have sdt: "ssded q s t" using hkeep_sskeep[OF hk] by (rule sskeep_ssded)
      have hkeq: "coll_hook (hooks c') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks c') = coll_ctx (hooks (sb ss))"
        if "solver_rep t (bp q) c'" for c'
        by (rule bhk_hooks[OF rb that hkeep_bhk[OF hk]])
      from D show ?thesis
      proof (elim disjE conjE exE)
        fix a tc sd' H IX
        assume r1: "res = Result 1" and nb: "nv (sb ss) < 1073741823" and w: "heap_w32 t (outp ou) = of_nat (nv (sb ss))"
          and ok: "new_var_ok (sb ss) (e ≠ 0) tc H IX" and rt: "solver_rep t (bp q) (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX)"
        note K = simp_rep_sstepX[OF r st rt od sdt hkeq[OF rt]]
        have E: "∃a tc sd H IX. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
                   sr.simp_rep t q (ss⦇sb := new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX⦈)"
          using ok K by blast
        show ?thesis using E K hk ty r1 nb w False by simp
      next
        assume r0: "res = Result 0" and d: "Dead t (bp q)"
        obtain c' where rt: "solver_rep t (bp q) c'" and fc: "failed c'" using d by (auto simp: Dead_def)
        note K = simp_rep_sstepX[OF r st rt od sdt hkeq[OF rt]]
        have "sr.SDead t q" by (rule sr.SDeadI[OF conjunct1[OF K]]) (simp add: fc)
        then show ?thesis using K hk ty r0 False by simp
      qed
    qed
    done
qed

section ‹Pushes onto the simplifier's integer vectors›

fun sipush :: "sivf ⇒ int ⇒ sst ⇒ sst" where
  "sipush SFrozen x ss = ss⦇s_frozen := s_frozen ss @ [x]⦈"
| "sipush SElim x ss = ss⦇s_elim := s_elim ss @ [x]⦈"
| "sipush STouched x ss = ss⦇s_touched := s_touched ss @ [x]⦈"
| "sipush SNocc x ss = ss⦇s_nocc := s_nocc ss @ [x]⦈"
| "sipush SDirty x ss = ss⦇s_dirty_occ := s_dirty_occ ss @ [x]⦈"

lemma sipush_sel[simp]:
  "sb (sipush f x ss) = sb ss" "s_occ (sipush f x ss) = s_occ ss" "s_ecl (sipush f x ss) = s_ecl ss"
  "s_queue (sipush f x ss) = s_queue ss" "s_eheap (sipush f x ss) = s_eheap ss" "s_eix (sipush f x ss) = s_eix ss"
  "s_tmpunit (sipush f x ss) = s_tmpunit ss" "s_use_simp (sipush f x ss) = s_use_simp ss"
  by (cases f; simp)+

lemma siget_sipush: "siget g (sipush f x ss) = (if g = f then siget f ss @ [x] else siget g ss)"
  by (cases f; cases g) simp_all

lemma simp_scalars_sipush[simp]: "simp_scalars y (sipush f x ss) = simp_scalars y ss"
  by (cases f) (simp_all add: simp_scalars_def)

lemma simp_push:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and x: "- (2^31) ≤ x" "x < 2^31"
  shows "ms_vec_push' (sivp q f) x ∙ s ⦃λres t. sskeep q inz t ∧
           ((res = Result 1 ∧ sr.simp_rep t q (sipush f x ss) ∧ simp_step q s t ∧
             heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q)) ∨ (res = Result 0 ∧ t = s))⦄"
proof -
  have ir: "irep s (sivp q f) (siget f ss)" by (rule sr.simp_rep_ivec[OF r])
  note rep = irep_rep[OF ir]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_push'_sk[OF k] ms_vec_push'_spec[OF rep]]])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "sskeep q inz t ∧
      ((res = Result 1 ∧ int.rep t (sivp q f) (map word_of_int (siget f ss) @ [UCAST(32 signed → 32) (word_of_int x)]) ∧
        lframe (int.fp s (sivp q f) ∪ int.blk t (sivp q f)) s t ∧
        fresh_in s (int.fp s (sivp q f)) (int.blk t (sivp q f))) ∨
       (res = Result 0 ∧ t = s))"
    show "sskeep q inz t ∧ ((res = Result 1 ∧ sr.simp_rep t q (sipush f x ss) ∧ simp_step q s t ∧
             heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q)) ∨ (res = Result 0 ∧ t = s))"
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      let ?B = "int.blk t (sivp q f)"
      have kt: "sskeep q inz t" and nr: "int.rep t (sivp q f) (map word_of_int (siget f ss @ [x]))"
        and fr0: "lframe (int.fp s (sivp q f) ∪ ?B) s t"
        and fi: "fresh_in s (int.fp s (sivp q f)) ?B"
        using P True ucast_s32_wi[of x] by auto
      have sd: "ssded q s t"
        using sskeep_ssded[OF kt] sskeep_ssded[OF k] sskeep_sdisj[OF k] by (simp add: ssded_def)
      have ra: "irange (siget f ss @ [x])"
        by (rule irange_append1[OF conjunct2[OF ir[unfolded irep_def]]]) (use x in simp_all)
      have fr: "lframe (sr.scfp s q (SV f) ∪ ?B ∪ {}) s t" using fr0 by simp
      have fs: "sfresh s (sr.scfp s q (SV f)) ?B" using fresh_in_sfresh[OF fi] by simp
      have K: "sr.simp_rep t q (sipush f x ss) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ ?B"
      proof (rule sr.simp_rep_comp_step[where c="SV f" and X="{}", OF r fr fs])
        show "sr.screp t q (SV f) (sipush f x ss)" using nr ra by (simp add: irep_def siget_sipush)
        show "sr.scfp t q (SV f) ⊆ sr.scfp s q (SV f) ∪ ?B" by (auto simp: int.fp_def)
        show "sr.screp u q c' (sipush f x ss) = sr.screp u q c' ss" if "c' ≠ SV f" for c' u
          using that by (cases c') (auto simp: siget_sipush)
      qed (use sd in simp_all)
      have st: "simp_step q s t" using comp_simp_step[OF r _ fs, of t] fr K by simp
      have dsp: "ptr_span (socc q) ∩ (int.fp s (sivp q f) ∪ ?B) = {}"
      proof -
        have o1: "ptr_span (socc q) ⊆ sr.scfp s q SOcc" using occ_fp_span[of "socc q" s] by simp
        have o2: "sr.scfp s q SOcc ∩ sr.scfp s q (SV f) = {}" by (rule sr.scfp_other_disj[OF r]) simp
        have o3: "sr.scfp s q SOcc ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r, of SOcc] sr.sofp_ssfp[of s q] by blast
        have ty: "∀y∈ptr_span (socc q). fst (heap_typing s y)" using o1 o3 sr.simp_rep_typed[OF r] by blast
        show ?thesis using o1 o2 ty fi by (auto simp: fresh_in_def)
      qed
      have hv: "heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q)"
        by (rule heap_MsOccurrenceVec_C_lframe[OF fr0 dsp])
      show ?thesis using True K st kt hv by simp
    qed
  qed
qed

section ‹The occurrence table gains an entry›

lemma simp_occ_reserve:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s"
  shows "ms_occurrence_vec_reserve' (socc q) mc ∙ s ⦃λres t. sskeep q inz t ∧
           ((res = Result 1 ∧ sr.simp_rep t q ss ∧ simp_step q s t ∧ unat mc ≤ ocap t (socc q)) ∨
            (res = Result 0 ∧ t = s))⦄"
proof -
  note o = sr_simp_rep_occ[OF r]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_occurrence_vec_reserve'_sk[OF k]
                                                                 ms_occurrence_vec_reserve'_occ[OF o]]])
    fix res :: "(unit, 8 word) exception_or_result" and t
    let ?w = "socc q"
    assume P: "sskeep q inz t ∧
      ((res = Result 1 ∧ occ_rep t ?w (s_occ ss) ∧ unat mc ≤ ocap t ?w ∧
        lframe (occv.fp s ?w ∪ occv.blk t ?w) s t ∧ fresh_in s (occv.fp s ?w) (occv.blk t ?w) ∧
        occ_fp t ?w ⊆ occ_fp s ?w ∪ occv.blk t ?w ∧ (unat mc ≤ ocap s ?w ⟶ t = s)) ∨
       (res = Result 0 ∧ t = s))"
    show "sskeep q inz t ∧ ((res = Result 1 ∧ sr.simp_rep t q ss ∧ simp_step q s t ∧ unat mc ≤ ocap t ?w) ∨
            (res = Result 0 ∧ t = s))"
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      let ?B = "occv.blk t ?w"
      have kt: "sskeep q inz t" and nr: "occ_rep t ?w (s_occ ss)" and cap: "unat mc ≤ ocap t ?w"
        and fr0: "lframe (occv.fp s ?w ∪ ?B) s t" and fi: "fresh_in s (occv.fp s ?w) ?B"
        and nfp: "occ_fp t ?w ⊆ occ_fp s ?w ∪ ?B"
        using P True by auto
      have sd: "ssded q s t"
        using sskeep_ssded[OF kt] sskeep_ssded[OF k] by (simp add: ssded_def)
      have fr: "lframe (sr.scfp s q SOcc ∪ ?B ∪ {}) s t"
        by (rule lframe_mono[OF fr0]) (use occ_fp_occv[of s ?w] in auto)
      have fs: "sfresh s (sr.scfp s q SOcc) ?B"
        using sfresh_mono[OF fresh_in_sfresh[OF fi] occ_fp_occv[of s ?w] order_refl] by simp
      have K: "sr.simp_rep t q ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ ?B"
      proof (rule sr.simp_rep_comp_step[where c=SOcc and X="{}", OF r fr fs])
        show "sr.screp t q SOcc ss" using nr by simp
        show "sr.scfp t q SOcc ⊆ sr.scfp s q SOcc ∪ ?B" using nfp by simp
      qed (use sd in simp_all)
      have st: "simp_step q s t" using comp_simp_step[OF r _ fs, of t] fr K by simp
      show ?thesis using True K st kt cap by simp
    qed
  qed
qed

text ‹‹ms_cref_vec_init(&occurs[k].refs)› for a spare cell.›
lemma simp_occ_init:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s"
    and kl: "length (s_occ ss) ≤ n" "n < ocap s (socc q)"
  shows "ms_cref_vec_init' (oref s (socc q) n) ∙ s ⦃λres t. sskeep q inz t ∧ sr.simp_rep t q ss ∧ simp_step q s t ∧
     heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q) ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s (socc q) n)) = NULL ∧
     MsCRefVec_C.size_C (heap_MsCRefVec_C t (oref s (socc q) n)) = 0 ∧
     MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (oref s (socc q) n)) = 0⦄"
proof -
  note o = sr_simp_rep_occ[OF r]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_init'_sk[OF k]
                                                                 ms_cref_vec_init'_occ_spare[OF o kl]]])
    fix res :: "(unit, unit) exception_or_result" and t
    let ?w = "socc q"
    assume P: "sskeep q inz t ∧ occ_rep t ?w (s_occ ss) ∧ occ_fp t ?w = occ_fp s ?w ∧
     heap_MsOccurrenceVec_C t ?w = heap_MsOccurrenceVec_C s ?w ∧ lframe (ptr_span (oref s ?w n)) s t ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s ?w n)) = NULL ∧
     MsCRefVec_C.size_C (heap_MsCRefVec_C t (oref s ?w n)) = 0 ∧
     MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (oref s ?w n)) = 0 ∧
     MsOccurrence_C.dirty_C (heap_MsOccurrence_C t (odata s ?w +⇩p int n)) =
       MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s ?w +⇩p int n))"
    have kt: "sskeep q inz t" using P by simp
    have sd: "ssded q s t" using sskeep_ssded[OF kt] sskeep_ssded[OF k] by (simp add: ssded_def)
    have A: "ptr_span (oref s ?w n) ⊆ occ_fp s ?w"
      using oref_span_blk[OF kl(2)] by (auto simp: occ_fp_def occv.fp_def)
    have "sr.simp_rep t q (ss⦇s_occ := s_occ ss⦈) ∧ simp_step q s t"
      by (rule simp_rep_occ_step[OF r _ A _ _ sd]) (use P in auto)
    then show "sskeep q inz t ∧ sr.simp_rep t q ss ∧ simp_step q s t ∧
     heap_MsOccurrenceVec_C t ?w = heap_MsOccurrenceVec_C s ?w ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s ?w n)) = NULL ∧
     MsCRefVec_C.size_C (heap_MsCRefVec_C t (oref s ?w n)) = 0 ∧
     MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (oref s ?w n)) = 0" using P by simp
  qed
qed

text ‹‹occurs[k].dirty = 0› for a spare cell.›
lemma simp_occ_dirty0:
  fixes v :: "8 word"
  assumes r: "sr.simp_rep s q ss" and kl: "length (s_occ ss) ≤ n" "n < ocap s (socc q)"
  defines "c ≡ odata s (socc q) +⇩p int n"
  defines "t ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. v) (heap_MsOccurrence_C s c)) s"
  shows "sr.simp_rep t q ss ∧ simp_step q s t ∧ heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q) ∧
         heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧ MsOccurrence_C.dirty_C (heap_MsOccurrence_C t c) = v ∧
         sskeep q inz t = sskeep q inz s"
proof -
  note D = occ_rep_spare_dirty_write[OF sr_simp_rep_occ[OF r] kl, of v, folded c_def t_def]
  have sd: "ssded q s t" by (rule ssdedI) (simp add: t_def)
  have A: "ptr_span (oref s (socc q) n) ⊆ occ_fp s (socc q)"
    using oref_span_blk[OF kl(2)] by (auto simp: occ_fp_def occv.fp_def)
  have "sr.simp_rep t q (ss⦇s_occ := s_occ ss⦈) ∧ simp_step q s t"
    by (rule simp_rep_occ_step[OF r _ A _ _ sd]) (use D in ‹auto simp: c_def›)
  moreover have "sskeep q inz t = sskeep q inz s" by (simp add: t_def sk_upd)
  ultimately show ?thesis using D by simp
qed

lemma occvec_reads_map[simp]:
  "heap_MsHeap_C (heap_MsOccurrenceVec_C_map p f h) = heap_MsHeap_C h"
  "heap_MsRefQueue_C (heap_MsOccurrenceVec_C_map p f h) = heap_MsRefQueue_C h"
  "heap_MsCRefVec_C (heap_MsOccurrenceVec_C_map p f h) = heap_MsCRefVec_C h"
  "heap_w32 (heap_MsOccurrenceVec_C_map p f h) = heap_w32 h"
  by (simp_all add: heap_MsOccurrenceVec_C_map_def heap_MsHeap_C_def heap_MsRefQueue_C_def fun_eq_iff)

text ‹‹solver->occurs.size = M› through the simplifier struct.›
lemma simp_map_occ_size:
  fixes q :: "MsSimpSolver_C ptr" and g :: "64 word ⇒ 64 word"
  defines "X ≡ λs. occurs_C_update (MsOccurrenceVec_C.size_C_update g) (heap_MsSimpSolver_C s q)"
  shows "heap_MsSimpSolver_C_map q (λ_. X s) s =
         heap_MsOccurrenceVec_C_map (socc q) (λ_. MsOccurrenceVec_C.size_C_update g (heap_MsOccurrenceVec_C s (socc q)))
           (dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old (X s))) s)"
  unfolding heap_MsSimpSolver_C_map_def X_def
  by (simp add: upd_triv upd_triv_w32 heap_MsSolver_C.write_same heap_MsHeap_C.write_same
                heap_MsRefQueue_C.write_same)

lemma ded_simp_occ_reads[simp]:
  "heap_MsOccurrence_C (dedicated_heap_MsSimpSolver_C_update f s) = heap_MsOccurrence_C s"
  by (simp add: heap_MsOccurrence_C_def fun_eq_iff)

text ‹The size write of ‹ms_simp_new_var›: the spare cell ‹n› (initialised
  and clean) becomes the last entry.›
lemma simp_occ_size:
  fixes M :: "64 word"
  assumes r: "sr.simp_rep s q ss" and kl: "length (s_occ ss) = n" "n < ocap s (socc q)" and m: "unat M = Suc n"
    and sp: "MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) n)) = NULL"
            "MsCRefVec_C.size_C (heap_MsCRefVec_C s (oref s (socc q) n)) = 0"
            "MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (oref s (socc q) n)) = 0"
            "MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n)) = 0"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. occurs_C_update (MsOccurrenceVec_C.size_C_update (λ_. M)) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_occ := s_occ ss @ [([], False)]⦈) ∧ simp_step q s t ∧ sskeep q inz t = sskeep q inz s"
proof -
  let ?X = "occurs_C_update (MsOccurrenceVec_C.size_C_update (λ_. M)) (heap_MsSimpSolver_C s q)"
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old ?X)) s"
  let ?w = "socc q"
  let ?t = "heap_MsOccurrenceVec_C_map ?w (λ_. MsOccurrenceVec_C.size_C_update (λ_. M) (heap_MsOccurrenceVec_C ?s0 ?w)) ?s0"
  have eq: "t = ?t" unfolding t_def by (simp add: simp_map_occ_size)
  have sc0: "simp_scalars (dedicated_heap_MsSimpSolver_C ?s0 q) ss"
  proof -
    have "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) s) q = ?X"
      by (rule heap_MsSimpSolver_C.read_write_same)
    then have "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) s) q) ss =
               simp_scalars ?X ss"
      using simp_scalars_heap by metis
    also have "… = simp_scalars (heap_MsSimpSolver_C s q) ss" by (simp add: simp_scalars_def)
    finally have "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss"
      using sr.simp_rep_scalars_heap[OF r] by (simp add: t_def)
    moreover have "dedicated_heap_MsSimpSolver_C t q = dedicated_heap_MsSimpSolver_C ?s0 q"
      unfolding eq by simp
    ultimately show ?thesis by simp
  qed
  have r0: "sr.simp_rep ?s0 q ss ∧ sr.ssfp ?s0 q = sr.ssfp s q"
    by (rule sr.simp_rep_ded_upd[OF r refl sc0 refl _ refl]) simp
  have st0: "simp_step q s ?s0"
    by (rule simp_stepI[OF lframe_ded_simp0]) (use r0 sr.span_ssfp[of q s] ptr_span_self[of q] in auto)
  have r0': "sr.simp_rep ?s0 q ss" using r0 by simp
  note o0 = sr_simp_rep_occ[OF r0']
  have kl0: "length (s_occ ss) ≤ unat M" "unat M ≤ ocap ?s0 ?w" using kl m by simp_all
  have sp0: "MsCRefVec_C.data_C (heap_MsCRefVec_C ?s0 (oref ?s0 ?w k)) = NULL ∧
      MsCRefVec_C.size_C (heap_MsCRefVec_C ?s0 (oref ?s0 ?w k)) = 0 ∧
      MsCRefVec_C.capacity_C (heap_MsCRefVec_C ?s0 (oref ?s0 ?w k)) = 0 ∧
      MsOccurrence_C.dirty_C (heap_MsOccurrence_C ?s0 (odata ?s0 ?w +⇩p int k)) = 0"
    if "length (s_occ ss) ≤ k" "k < unat M" for k
  proof -
    have "k = n" using that kl m by simp
    then show ?thesis using sp by simp
  qed
  note E = occ_rep_extend[OF o0 kl0 sp0]
  have ex: "s_occ ss @ replicate (unat M - length (s_occ ss)) ([], False) = s_occ ss @ [([], False)]"
    using kl m by simp
  have sd: "ssded q ?s0 ?t" by (rule ssdedI) simp
  have fr: "lframe (ptr_span ?w) ?s0 ?t" by (rule lframe_heap_MsOccurrenceVec_C_map0)
  have "sr.simp_rep ?t q (ss⦇s_occ := s_occ ss @ [([], False)]⦈) ∧ simp_step q ?s0 ?t"
    by (rule simp_rep_occ_step[OF r0' fr occ_fp_span _ _ sd]) (use E ex in simp_all)
  moreover have "sskeep q inz t = sskeep q inz s"
  proof -
    have scg: "simp_scalars (dedicated_heap_MsSimpSolver_C t q) x = simp_scalars (dedicated_heap_MsSimpSolver_C s q) x" for x
    proof -
      have "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) s) q = ?X"
        by (rule heap_MsSimpSolver_C.read_write_same)
      then have "simp_scalars (dedicated_heap_MsSimpSolver_C t q) x = simp_scalars ?X x"
        using simp_scalars_heap unfolding t_def by metis
      also have "… = simp_scalars (heap_MsSimpSolver_C s q) x" by (simp add: simp_scalars_def)
      finally show ?thesis using simp_scalars_heap by metis
    qed
    have "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s" unfolding eq
      by (simp_all add: heap_MsOccurrenceVec_C_map_def)
    then show ?thesis using scg by (simp add: sskeep_def ssded_def sdisj_def)
  qed
  ultimately show ?thesis using simp_step_trans[OF st0] eq by auto
qed

section ‹‹ms_heap_insert› on the elimination heap›

lemma simp_heap_insert:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and kr: "key < 2^31" and ed: "elim_fn_distinct"
    and n: "N < 2^31" "2 * N ≤ length (s_nocc ss)" "length (s_eix ss) ≤ N" "key < int N"
  shows "ms_heap_insert' (seh q) key ∙ s ⦃λres t. sskeep q inz t ∧ simp_step q s t ∧ (∃HS' IX'.
           sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧
           length IX' ≤ max (length (s_eix ss)) (nat key + 1) ∧
           (res = Result 1 ⟶ mset HS' = mset (s_eheap ss) + {#key#}) ∧
           (res ≠ Result 1 ⟶ res = Result 0 ∧ HS' = s_eheap ss))⦄"
proof -
  let ?HS = "s_eheap ss" and ?IX = "s_eix ss"
  note hr = sr.simp_rep_eheap[OF r]
  note cmp = simp_rep_ecmp_ok[OF r ed n(1,2)]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_heap_insert'_sk[OF k] ms_heap_insert'_espec[OF hr kr cmp n(3,4)]]])
    apply (elim conjE)
    subgoal premises p for res t
    proof -
      have sdt: "ssded q s t" using sskeep_ssded[OF p(1)] sskeep_ssded[OF k] by (simp add: ssded_def)
      show ?thesis
      proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set ?HS ∨ 2147483646 ≤ length ?HS ∨ fst (hfields s (seh q)) = NULL")
        case True
        then have "res = Result 0" "t = s" using p(2) by simp_all
        then show ?thesis using r p(1)
          by (intro conjI exI[of _ ?HS] exI[of _ ?IX]) simp_all
      next
        case nf: False
        then have Q: "hfields t (seh q) = hfields s (seh q)" "lframe (heap_fp s (seh q) ∪ heap_fp t (seh q)) s t"
            "fresh_in s (heap_fp s (seh q)) (heap_fp t (seh q))"
            "(res = Result 1 ∧ (∃HS' IX'. heap_rep t (seh q) (HS', IX') ∧ mset HS' = mset ?HS + {#key#} ∧
                                      length IX' = max (length ?IX) (nat key + 1))) ∨
             (res = Result 0 ∧ (∃IX'. heap_rep t (seh q) (?HS, IX') ∧ length ?IX ≤ length IX' ∧
                                  length IX' ≤ max (length ?IX) (nat key + 1)))"
          using p(2) by (simp_all only: if_False if_not_P not_False_eq_True)
        have st: "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ simp_step q s t"
          if "heap_rep t (seh q) (HS', IX')" for HS' IX'
          by (rule simp_rep_eheap_step[OF r that Q(2) fresh_in_sfresh[OF Q(3)] _ Q(1) sdt]) simp
        from Q(4) show ?thesis
        proof (elim disjE conjE exE)
          fix HS' IX' assume a: "res = Result 1" "heap_rep t (seh q) (HS', IX')" "mset HS' = mset ?HS + {#key#}"
            "length IX' = max (length ?IX) (nat key + 1)"
          show ?thesis
            apply (rule conjI[OF p(1)], rule conjI[OF conjunct2[OF st[OF a(2)]]])
            apply (rule exI[of _ HS'], rule exI[of _ IX'])
            using st[OF a(2)] a by simp
        next
          fix IX' assume a: "res = Result 0" "heap_rep t (seh q) (?HS, IX')" "length ?IX ≤ length IX'"
            "length IX' ≤ max (length ?IX) (nat key + 1)"
          show ?thesis
            apply (rule conjI[OF p(1)], rule conjI[OF conjunct2[OF st[OF a(2)]]])
            apply (rule exI[of _ ?HS], rule exI[of _ IX'])
            using st[OF a(2)] a by simp
        qed
      qed
    qed
    done
qed

section ‹Steps around the stack slot of ‹ms_simp_new_var››

lemma nstep_avoid:
  assumes st: "nstep q X s t" and y: "∀x∈Y. x ∉ sr.ssfp s q ∧ fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
  shows "Y ∩ sr.ssfp t q = {} ∧ (∀x∈Y - X. heap_typing t x = heap_typing s x)"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: nstep_def)
  have yb: "Y ∩ B = {}" using b(1) y by (auto simp: sfresh_def)
  have "Y ∩ sr.ssfp t q = {}" using b(3) yb y by blast
  moreover have "∀x∈Y - X. heap_typing t x = heap_typing s x"
    using lframe_typing_out[OF b(2)] yb y by blast
  ultimately show ?thesis by blast
qed

lemma slot_wrap:
  assumes r0: "sr.simp_rep s q ss0"
    and al: "(ptr, d) ∈ stack_allocs (Suc 0) 𝒮 TYPE(MsIntSlot_C) (heap_typing s)"
    and st: "nstep q (ptr_span ptr ∪ OX) (heap_MsIntSlot_C.stack_ptr_acquire (Suc 0) vs ptr d s) u"
    and tyu: "∀x∈ptr_span ptr. heap_typing u x = d x"
    and ru: "sr.simp_rep u q ssu"
  shows "root_ptr_valid (heap_typing u) ptr ∧ nstep q OX s (heap_MsIntSlot_C.stack_ptr_release 1 ptr u) ∧
         sr.simp_rep (heap_MsIntSlot_C.stack_ptr_release 1 ptr u) q ssu ∧
         (∀v. ptr_span v ∩ ptr_span ptr = {} ⟶ heap_w32 (heap_MsIntSlot_C.stack_ptr_release 1 ptr u) v = heap_w32 u v)"
proof -
  let ?s1 = "heap_MsIntSlot_C.stack_ptr_acquire (Suc 0) vs ptr d s"
  let ?u = "heap_MsIntSlot_C.stack_ptr_release 1 ptr u"
  have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing s)" using al by simp
  note sfa = stack_alloc_facts[OF al1]
  note AQ = slot_stack_acquire[OF al1, of vs]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
  have dss: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r0] sfa(2) by blast
  have e1: "sr.ssfp ?s1 q = sr.ssfp s q" using sr.simp_rep_frame[OF r0 fr1] dss by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  have nsb: "typ_uinfo_t TYPE(MsIntSlot_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have y1: "∀x∈ptr_span ptr. x ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
    using e1 dss root_ptr_valid_typed[OF rv1] root_valid_not_stack_free[OF rv1 nsb] by blast
  have du: "ptr_span ptr ∩ sr.ssfp u q = {}" using nstep_avoid[OF st y1] by blast
  have rvu: "root_ptr_valid (heap_typing u) ptr" by (rule root_ptr_valid_cong[OF sfa(3)]) (use tyu in simp)
  have lr: "lframe (ptr_span ptr) u ?u" using slot_stack_release_local[OF al1, of u] tyu by simp
  have ru': "sr.simp_rep ?u q ssu ∧ sr.ssfp ?u q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF ru lr]) (use du in blast)
  obtain B where b: "sfresh ?s1 (sr.ssfp ?s1 q) B" "lframe (sr.ssfp ?s1 q ∪ B ∪ (ptr_span ptr ∪ OX)) ?s1 u"
      "sr.ssfp u q ⊆ sr.ssfp ?s1 q ∪ B"
    using st by (auto simp: nstep_def)
  have sf: "sfresh s (sr.ssfp s q) (B ∪ ptr_span ptr)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ ptr_span ptr"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span ptr")
      case True then show ?thesis using sfa(2) by blast
    next
      case False
      then have xB: "x ∈ B" and ty: "heap_typing ?s1 x = heap_typing s x" using x lframe_typing_out[OF fr1] by auto
      have "x ∈ sr.ssfp ?s1 q ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) xB by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "x ∈ sr.ssfp ?s1 q" then show ?thesis using e1 by simp
      next
        assume "¬ fst (heap_typing ?s1 x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing ?s1)"
        then show ?thesis using stack_free_pt[of x "heap_typing ?s1" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have fr: "lframe (sr.ssfp s q ∪ (B ∪ ptr_span ptr) ∪ OX) s ?u"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 b(2)] lr]]) (use e1 in blast)
  have "nstep q OX s ?u" unfolding nstep_def using sf fr b(3) e1 ru' by blast
  moreover have "∀v. ptr_span v ∩ ptr_span ptr = {} ⟶ heap_w32 ?u v = heap_w32 u v"
    using sr.heap_w32_frame[OF lr] by blast
  ultimately show ?thesis using rvu ru' by blast
qed

section ‹‹ms_simp_new_var›: the heap-level total specification›

theorem ms_simp_new_var'_spec:
  fixes out :: "32 signed word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ln: "nv_lens (sb ss)" and sg: "sg ≤ 1" and eb: "e ≤ 1"
    and ed: "elim_fn_distinct"
    and lens: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ length (s_nocc ss) = 2 * nv (sb ss) ∧
                               length (s_eix ss) ≤ nv (sb ss)"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and od: "ptr_span (outp out) ∩ sr.ssfp s q = {}"
  shows "ms_simp_new_var' q sg e out ∙ s ⦃λr t. sskeep q s t ∧ nstep q (ptr_span (outp out)) s t ∧
     ((r = Result 1 ∧ ¬ failed (sb ss) ∧ nv (sb ss) < 1073741823 ∧ heap_w32 t (outp out) = of_nat (nv (sb ss)) ∧
       (∃a tc sd H IX HS IX'. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
          (s_use_simp ss ⟶ mset HS = mset (s_eheap ss) + {#int (nv (sb ss))#} ∧ length IX' ≤ Suc (nv (sb ss))) ∧
          sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX) HS IX'))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  let ?N = "nv (sb ss)" and ?O = "ptr_span (outp out)"
  have nsb32: "typ_uinfo_t TYPE(32 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have nsbS: "typ_uinfo_t TYPE(MsIntSlot_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have osf: "?O ∩ stack_free (heap_typing s) = {}" by (rule root_valid_not_stack_free[OF ro nsb32])
  have k0: "sskeep q s s" by (rule sskeep_refl[OF sd])
  show ?thesis
    unfolding ms_simp_new_var'_def
    apply runs_to_vcg
    subgoal for d ptr vs
      using sskeep_sdisj[OF sk_acq_MsIntSlot_C[OF k0, of ptr d "Suc 0" 𝒮 vs]] sdisj_valid by blast
    subgoal premises PA for d ptr vs
    proof -
      let ?s1 = "heap_MsIntSlot_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      let ?S = "ptr_span ptr"
      have al: "(ptr, d) ∈ stack_allocs (Suc 0) 𝒮 TYPE(MsIntSlot_C) (heap_typing s)" by (rule PA(1))
      have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing s)" using al by simp
      note sfa = stack_alloc_facts[OF al1]
      note AQ = slot_stack_acquire[OF al1, of vs]
      have fr1: "lframe ?S s ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
      have dss: "?S ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
      have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF r fr1]) (use dss in blast)
      have r1: "sr.simp_rep ?s1 q ss" and e1: "sr.ssfp ?s1 q = sr.ssfp s q" using R1 by simp_all
      have k1: "sskeep q s ?s1" by (rule sk_acq_MsIntSlot_C[OF k0 al])
      have sd1: "sdisj q ?s1" by (rule sskeep_sdisj[OF k1])
      have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
      have sp: "ptr_span (outp (nxp ptr)) = ?S" by (rule slot_val_span)
      have dOS: "?O ∩ ?S = {}" using osf sfa(2) by blast
      have tyO1: "∀x∈?O. heap_typing ?s1 x = heap_typing s x" using lframe_typing_out[OF fr1] dOS by blast
      have xo1: "xloc ?s1 (bp q) (ptr_span (outp (nxp ptr)))"
        unfolding sp xloc_def
        using e1 dss sr.sfp_ssfp[of ?s1 q] root_ptr_valid_typed[OF rv1] root_valid_not_stack_free[OF rv1 nsbS] by blast
      have od1: "ptr_span (outp (nxp ptr)) ∩ sr.sofp ?s1 q = {}"
        unfolding sp using e1 dss sr.sofp_ssfp[of ?s1 q] by blast
      note fin = slot_wrap[OF r al]
      have tyS: "∀x∈?S. fst (d x) ∧ x ∉ stack_free d"
        using root_ptr_valid_typed[OF sfa(3)] root_valid_not_stack_free[OF sfa(3) nsbS] by blast
      have tyO: "∀x∈?O. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
        using root_ptr_valid_typed[OF ro] osf by blast
      define NVI where "NVI u ⟷ sskeep q s u ∧ nstep q (?S ∪ ?O) ?s1 u ∧ (∀x∈?S. heap_typing u x = d x) ∧
          (∀x∈?O. heap_typing u x = heap_typing s x) ∧ ?S ∩ sr.ssfp u q = {} ∧ ?O ∩ sr.ssfp u q = {}" for u
      have NVI_y: "∀x∈?S ∪ ?O. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
        if "NVI u" for u
      proof
        fix x assume x: "x ∈ ?S ∪ ?O"
        have i: "?S ∩ sr.ssfp u q = {}" "?O ∩ sr.ssfp u q = {}"
          "∀x∈?S. heap_typing u x = d x" "∀x∈?O. heap_typing u x = heap_typing s x"
          using that by (simp_all add: NVI_def)
        show "x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
        proof (cases "x ∈ ?S")
          case True
          have "x ∉ stack_free (heap_typing u)"
            using stack_free_pt[of x "heap_typing u" d] i(3) True tyS by auto
          then show ?thesis using i(1,3) True tyS by auto
        next
          case False
          then have xO: "x ∈ ?O" using x by blast
          have "x ∉ stack_free (heap_typing u)"
            using stack_free_pt[of x "heap_typing u" "heap_typing s"] i(4) xO tyO by auto
          then show ?thesis using i(2,4) xO tyO by auto
        qed
      qed
      have NVI_step: "NVI v" if i: "NVI u" and stp: "simp_step q u v" and kv: "sskeep q s v" for u v
      proof -
        note y = NVI_y[OF i]
        have n: "nstep q (?S ∪ ?O) ?s1 v"
          by (rule nstep_simp_trans[OF _ stp y]) (use i in ‹simp add: NVI_def›)
        have a: "(?S ∪ ?O) ∩ sr.ssfp v q = {} ∧ (∀x∈(?S ∪ ?O) - {}. heap_typing v x = heap_typing u x)"
          by (rule nstep_avoid[OF nstep_simp[OF stp] y])
        show ?thesis using i n a kv unfolding NVI_def by auto
      qed
      have FIN: "root_ptr_valid (heap_typing u) ptr ∧ sskeep q s (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) ∧
          nstep q ?O s (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) ∧
          sr.simp_rep (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) q ssu ∧
          heap_w32 (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) (outp out) = heap_w32 u (outp out)"
        if i: "NVI u" and ru: "sr.simp_rep u q ssu" for u ssu
      proof -
        have n: "nstep q (?S ∪ ?O) ?s1 u" and tyu: "∀x∈?S. heap_typing u x = d x" and ku: "sskeep q s u"
          using i by (simp_all add: NVI_def)
        note W = fin[OF n tyu ru]
        have "ptr_span (outp out) ∩ ?S = {}" by (rule dOS)
        then show ?thesis using W sk_rel_MsIntSlot_C[OF al1 ku k0] by simp
      qed
      have FAIL: "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ NVI t ∧ sr.simp_rep t q (sfail ssu)⦄"
        if i: "NVI u" and ru: "sr.simp_rep u q ssu" for u ssu
      proof -
        have ku: "sskeep q s u" using i by (simp add: NVI_def)
        show ?thesis
          apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF ku] solver_fail'_sfailed[OF ru]]])
          using NVI_step[OF i] by (auto simp: sfailed_def)
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF simp_base_new_var[OF r1 sd1 ln sg eb vstab_slot[OF rv1] xo1 od1]])
        subgoal premises B for res t1
        proof -
          have hk1: "hkeep q ?s1 t1" using B by simp
          have k1t: "sskeep q s t1" by (rule sskeep_trans[OF k1 hkeep_sskeep[OF hk1]])
          have kr: "sskeep q s (heap_MsIntSlot_C.stack_ptr_release 1 ptr u)" if "sskeep q s u" for u
            by (rule sk_rel_MsIntSlot_C[OF al1 that k0])
          show ?thesis
          proof (cases "failed (sb ss)")
            case True
            then have res0: "res = Result 0" and t1e: "t1 = ?s1" using B by simp_all
            have tyu: "∀x∈?S. heap_typing ?s1 x = d x" using ty1 by simp
            note W = fin[OF nstep_refl tyu r1]
            have SD: "sr.SDead (heap_MsIntSlot_C.stack_ptr_release 1 ptr ?s1) q"
              by (rule sr.SDeadI[OF conjunct1[OF conjunct2[OF conjunct2[OF W]]]]) (simp add: True)
            show ?thesis
              unfolding res0 t1e
              apply simp
              apply runs_to_vcg
              using W SD kr[OF k1] by simp_all
          next
            case False
            have st1: "nstep q ?S ?s1 t1" and tyS1: "∀x∈?S. heap_typing t1 x = heap_typing ?s1 x"
              and D: "(res = Result 1 ∧ ?N < 1073741823 ∧ heap_w32 t1 (outp (nxp ptr)) = of_nat ?N ∧
                (∃a tc sd H IX. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
                   sr.simp_rep t1 q (ss⦇sb := new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX⦈))) ∨
                (res = Result 0 ∧ sr.SDead t1 q)"
              using B False sp by simp_all
            have tyu1: "∀x∈?S. heap_typing t1 x = d x" using tyS1 ty1 by simp
            have st1': "nstep q (?S ∪ ?O) ?s1 t1" by (rule nstep_mono[OF st1]) blast
            from D show ?thesis
            proof (elim disjE conjE exE)
              assume res0: "res = Result 0" and sdd: "sr.SDead t1 q"
              obtain ssd where rd: "sr.simp_rep t1 q ssd" and fd: "failed (sb ssd)" using sdd by (auto simp: sr.SDead_def)
              note W = fin[OF st1' tyu1 rd]
              have SD: "sr.SDead (heap_MsIntSlot_C.stack_ptr_release 1 ptr t1) q"
                by (rule sr.SDeadI[OF conjunct1[OF conjunct2[OF conjunct2[OF W]]] fd])
              show ?thesis
                unfolding res0
                apply simp
                apply runs_to_vcg
                using W SD kr[OF k1t] by simp_all
            next
              fix a tc sd' H IX
              assume res1: "res = Result 1" and nb: "?N < 1073741823" and w1: "heap_w32 t1 (outp (nxp ptr)) = of_nat ?N"
                and nok: "new_var_ok (sb ss) (e ≠ 0) tc H IX"
                and rt1: "sr.simp_rep t1 q (ss⦇sb := new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX⦈)"
              let ?cs' = "new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX"
              have nx: "nxv t1 ptr = int ?N"
              proof -
                have "sint (word_of_int (int ?N) :: 32 word) = int ?N" by (rule sint_of_int_eq) (use nb in simp_all)
                then show ?thesis unfolding nxv_heap w1 by simp
              qed
              have yS1: "∀x∈?S. x ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
                using ty1 tyS e1 dss by auto
              have yO1: "∀x∈?O. x ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
              proof
                fix x assume x: "x ∈ ?O"
                have "x ∉ stack_free (heap_typing ?s1)"
                  using stack_free_pt[of x "heap_typing ?s1" "heap_typing s"] tyO1 x tyO by auto
                then show "x ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
                  using e1 od x tyO1 tyO by auto
              qed
              have aS: "?S ∩ sr.ssfp t1 q = {}" using nstep_avoid[OF st1 yS1] by blast
              have aO: "?O ∩ sr.ssfp t1 q = {} ∧ (∀x∈?O - ?S. heap_typing t1 x = heap_typing ?s1 x)"
                by (rule nstep_avoid[OF st1 yO1])
              have OUT: "IS_VALID(32 word) u (outp out) ∧ NVI (heap_w32_update (λh. h(outp out := w)) u) ∧
                  sr.simp_rep (heap_w32_update (λh. h(outp out := w)) u) q X ∧
                  heap_w32 (heap_w32_update (λh. h(outp out := w)) u) (outp out) = w"
                if i: "NVI u" and ru: "sr.simp_rep u q X" for u X w
              proof -
                let ?u = "heap_w32_update (λh. h(outp out := w)) u"
                have tyu: "∀x∈?O. heap_typing u x = heap_typing s x" and dO: "?O ∩ sr.ssfp u q = {}"
                  and nu: "nstep q (?S ∪ ?O) ?s1 u" using i by (simp_all add: NVI_def)
                have v: "IS_VALID(32 word) u (outp out)"
                  by (rule core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF ro]]) (use tyu in simp)
                have fr: "lframe ?O u ?u" by (rule lframe_heap_w32_upd0) simp
                have R: "sr.simp_rep ?u q X ∧ sr.ssfp ?u q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF ru fr]) (use dO in blast)
                have n: "nstep q (?S ∪ ?O) ?s1 ?u" by (rule nstep_lframe[OF nu fr _ conjunct2[OF R]]) blast
                have "NVI ?u" using i n R unfolding NVI_def by (simp add: sk_upd)
                then show ?thesis using v R by simp
              qed
              have I1: "NVI t1"
                unfolding NVI_def using k1t st1' tyu1 aS aO tyO1 dOS by auto
              have FINF: "root_ptr_valid (heap_typing u) ptr ∧ sskeep q s (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) ∧
                  nstep q ?O s (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) ∧
                  sr.SDead (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr u) q"
                if "NVI u" "sr.simp_rep u q ssu" "failed (sb ssu)" for u ssu
                using FIN[OF that(1,2)] sr.SDeadI[of _ q ssu] that(3) by blast
              have z0: "- (2^31) ≤ (0::int)" "(0::int) < 2^31" by simp_all
              have vI: "MsIntSlot_C.value_C (heap_MsIntSlot_C t1 ptr) = (word_of_int (int ?N) :: 32 signed word)"
              proof -
                have a: "sint (word_of_int (int ?N) :: 32 signed word) = int ?N" by (rule sint_of_int_eq) (use nb in simp_all)
                have "sint (MsIntSlot_C.value_C (heap_MsIntSlot_C t1 ptr)) = int ?N" using nx by simp
                then show ?thesis using a word_sint.Rep_inject by metis
              qed
              have vU: "UCAST(32 signed → 32) (word_of_int (int ?N) :: 32 signed word) = word_of_nat ?N"
                using ucast_s32_wi[of "int ?N"] by simp
              have vS: "SCAST(32 signed → 64) (word_of_int (int ?N) :: 32 signed word) + 1 = word_of_int (int (Suc ?N))"
                using scast_wi[of "int ?N"] nb by simp
              have vS': "unat (word_of_int (int (Suc ?N)) :: 64 word) = Suc ?N"
                using wi64_unat[of "int (Suc ?N)"] nb by simp
              have vM: "unat (SCAST(32 signed → 64) (MsIntSlot_C.value_C (heap_MsIntSlot_C t1 ptr)) + 1) = Suc ?N"
                using vI vS vS' by (simp add: add.commute)
              let ?ss1 = "ss⦇sb := ?cs'⦈"
              show ?thesis
                unfolding res1 nx
                apply (simp add: vI)
                apply runs_to_vcg
                subgoal using root_ptr_valid_cong[OF sfa(3)] tyu1 core.root_ptr_valid_ptr_valid by blast
                apply (rule runs_to_weaken[OF simp_push[where f=SFrozen and x=0, OF rt1 k1t z0, unfolded sivname.simps]])
                subgoal premises P2 for res2 t2
                proof -
                  have k2: "sskeep q s t2" using P2 by simp
                  consider (ok) "res2 = Result 1" "sr.simp_rep t2 q (sipush SFrozen 0 ?ss1)" "simp_step q t1 t2"
                    | (no) "res2 = Result 0" "t2 = t1" using P2 by blast
                  then show ?thesis
                  proof cases
                    case no
                    show ?thesis
                      unfolding no
                      apply simp
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF FAIL[OF I1 rt1]])
                      using FINF by auto
                  next
                    case ok
                    have I2: "NVI t2" by (rule NVI_step[OF I1 ok(3) k2])
                    show ?thesis
                      unfolding ok(1)
                      apply simp
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF simp_push[where f=SElim and x=0, OF ok(2) k2 z0, unfolded sivname.simps]])
                      subgoal premises P3 for res3 t3
                      proof -
                        let ?ss3 = "sipush SElim 0 (sipush SFrozen 0 ?ss1)"
                        have k3: "sskeep q s t3" using P3 by simp
                        consider (ok3) "res3 = Result 1" "sr.simp_rep t3 q ?ss3" "simp_step q t2 t3"
                          | (no3) "res3 = Result 0" "t3 = t2" using P3 by blast
                        then show ?thesis
                        proof cases
                          case no3
                          show ?thesis
                            unfolding no3
                            apply simp
                            apply runs_to_vcg
                            apply (rule runs_to_weaken[OF FAIL[OF I2 ok(2)]])
                            using FINF by auto
                        next
                          case ok3
                          have I3: "NVI t3" by (rule NVI_step[OF I2 ok3(3) k3])
                          have us: "(use_simplification_C (heap_MsSimpSolver_C t3 q) ≠ 0) = s_use_simp ss"
                            using sr.simp_rep_scalars_heap[OF ok3(2)] by (simp add: simp_scalars_def)
                          let ?u3 = "heap_w32_update (λh. h(outp out := word_of_nat ?N)) t3"
                          note W3 = OUT[OF I3 ok3(2), of "word_of_nat ?N"]
                          note F3 = FIN[OF conjunct1[OF conjunct2[OF W3]] conjunct1[OF conjunct2[OF conjunct2[OF W3]]]]
                          have E3: "∃a tc sd H IX. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧ (∃HS IX'.
                              (s_use_simp ss ⟶ mset HS = add_mset (int ?N) (mset (s_eheap ss)) ∧ length IX' ≤ Suc ?N) ∧
                              sr.simp_rep (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr ?u3) q
                                (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX) HS IX'))"
                            if "¬ s_use_simp ss"
                          proof -
                            have eq: "simp_new_var_eff ss ?cs' (s_eheap ss) (s_eix ss) = ?ss3"
                              using that by (simp add: simp_new_var_eff_def)
                            have rr: "sr.simp_rep (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr ?u3) q
                                (simp_new_var_eff ss ?cs' (s_eheap ss) (s_eix ss))"
                              unfolding eq by (rule F3[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
                            show ?thesis
                              apply (rule exI[of _ a], rule exI[of _ tc], rule exI[of _ sd'], rule exI[of _ H], rule exI[of _ IX])
                              apply (rule conjI[OF nok])
                              apply (rule exI[of _ "s_eheap ss"], rule exI[of _ "s_eix ss"])
                              using rr that by blast
                          qed
                          show ?thesis
                            unfolding ok3(1)
                            apply simp
                            apply runs_to_vcg
                            subgoal by (rule sr.simp_rep_valid[OF ok3(2)])
                            subgoal premises U
                            proof -
                              have usS: "s_use_simp ss" using U us by simp
                              have L: "length (s_occ ss) = ?N" "length (s_nocc ss) = 2 * ?N" "length (s_eix ss) ≤ ?N"
                                using lens[OF usS] by simp_all
                              show ?thesis
                                apply (rule runs_to_weaken[OF simp_push[where f=SNocc and x=0, OF ok3(2) k3 z0, unfolded sivname.simps]])
                                subgoal premises P4 for res4 t4
                                proof -
                                  let ?ss4 = "sipush SNocc 0 ?ss3"
                                  have k4: "sskeep q s t4" using P4 by simp
                                  consider (ok4) "res4 = Result 1" "sr.simp_rep t4 q ?ss4" "simp_step q t3 t4"
                                    | (no4) "res4 = Result 0" "t4 = t3" using P4 by blast
                                  then show ?thesis
                                  proof cases
                                    case no4
                                    show ?thesis
                                      unfolding no4
                                      apply simp
                                      apply runs_to_vcg
                                      apply (rule runs_to_weaken[OF FAIL[OF I3 ok3(2)]])
                                      using FINF by auto
                                  next
                                    case ok4
                                    have I4: "NVI t4" by (rule NVI_step[OF I3 ok4(3) k4])
                                    show ?thesis
                                      unfolding ok4(1)
                                      apply simp
                                      apply runs_to_vcg
                                      apply (rule runs_to_weaken[OF simp_push[where f=SNocc and x=0, OF ok4(2) k4 z0, unfolded sivname.simps]])
                                      subgoal premises P5 for res5 t5
                                      proof -
                                        let ?ss5 = "sipush SNocc 0 ?ss4"
                                        have k5: "sskeep q s t5" using P5 by simp
                                        consider (ok5) "res5 = Result 1" "sr.simp_rep t5 q ?ss5" "simp_step q t4 t5"
                                          | (no5) "res5 = Result 0" "t5 = t4" using P5 by blast
                                        then show ?thesis
                                        proof cases
                                          case no5
                                          show ?thesis
                                            unfolding no5
                                            apply simp
                                            apply runs_to_vcg
                                            apply (rule runs_to_weaken[OF FAIL[OF I4 ok4(2)]])
                                            using FINF by auto
                                        next
                                          case ok5
                                          have I5: "NVI t5" by (rule NVI_step[OF I4 ok5(3) k5])
                                          show ?thesis
                                            unfolding ok5(1)
                                            apply simp
                                            apply runs_to_vcg
                                            apply (rule runs_to_weaken[OF simp_occ_reserve[OF ok5(2) k5]])
                                            subgoal premises P6 for res6 t6
                                            proof -
                                              have k6: "sskeep q s t6" using P6 by simp
                                              consider (ok6) "res6 = Result 1" "sr.simp_rep t6 q ?ss5" "simp_step q t5 t6"
                                                  "Suc ?N ≤ ocap t6 (socc q)"
                                                | (no6) "res6 = Result 0" "t6 = t5" using P6 vM by auto
                                              then show ?thesis
                                              proof cases
                                                case no6
                                                show ?thesis
                                                  unfolding no6
                                                  apply simp
                                                  apply runs_to_vcg
                                                  apply (rule runs_to_weaken[OF FAIL[OF I5 ok5(2)]])
                                                  using FINF by auto
                                              next
                                                case ok6
                                                have I6: "NVI t6" by (rule NVI_step[OF I5 ok6(3) k6])
                                                show ?thesis
                                                  unfolding ok6(1)
                                                  apply simp
                                                  apply runs_to_vcg
                                                  apply (rule runs_to_weaken[OF simp_push[where f=STouched and x=0, OF ok6(2) k6 z0, unfolded sivname.simps]])
                                                  subgoal premises P7 for res7 t7
                                                  proof -
                                                    let ?ss7 = "sipush STouched 0 ?ss5"
                                                    have k7: "sskeep q s t7" using P7 by simp
                                                    consider (ok7) "res7 = Result 1" "sr.simp_rep t7 q ?ss7" "simp_step q t6 t7"
                                                        "heap_MsOccurrenceVec_C t7 (socc q) = heap_MsOccurrenceVec_C t6 (socc q)"
                                                      | (no7) "res7 = Result 0" "t7 = t6" using P7 by blast
                                                    then show ?thesis
                                                    proof cases
                                                      case no7
                                                      show ?thesis
                                                        unfolding no7
                                                        apply simp
                                                        apply runs_to_vcg
                                                        apply (rule runs_to_weaken[OF FAIL[OF I6 ok6(2)]])
                                                        using FINF by auto
                                                    next
                                                      case ok7
                                                      have I7: "NVI t7" by (rule NVI_step[OF I6 ok7(3) k7])
                                                      have cap7: "?N < ocap t7 (socc q)" using ok6(4) ok7(4) by simp
                                                      have kl7: "length (s_occ ?ss7) ≤ ?N" "?N < ocap t7 (socc q)" using L cap7 by simp_all
                                                      show ?thesis
                                                        unfolding ok7(1)
                                                        apply (simp add: nx)
                                                        apply runs_to_vcg
                                                        subgoal by (rule sr.simp_rep_valid[OF ok7(2)])
                                                        subgoal by (rule occ_cell_valid[OF sr_simp_rep_occ[OF ok7(2)] cap7])
                                                        apply (rule runs_to_weaken[OF simp_occ_init[OF ok7(2) k7 kl7]])
                                                        subgoal premises P8 for res8 t8
                                                        proof -
                                                          have k8: "sskeep q s t8" and r8: "sr.simp_rep t8 q ?ss7" and st8: "simp_step q t7 t8"
                                                            and hdr8: "heap_MsOccurrenceVec_C t8 (socc q) = heap_MsOccurrenceVec_C t7 (socc q)"
                                                            and sp8: "MsCRefVec_C.data_C (heap_MsCRefVec_C t8 (oref t7 (socc q) ?N)) = NULL"
                                                              "MsCRefVec_C.size_C (heap_MsCRefVec_C t8 (oref t7 (socc q) ?N)) = 0"
                                                              "MsCRefVec_C.capacity_C (heap_MsCRefVec_C t8 (oref t7 (socc q) ?N)) = 0"
                                                            using P8 by simp_all
                                                          have I8: "NVI t8" by (rule NVI_step[OF I7 st8 k8])
                                                          have od8: "odata t7 (socc q) = odata t8 (socc q)" using hdr8 by simp
                                                          have kl8: "length (s_occ ?ss7) ≤ ?N" "?N < ocap t8 (socc q)" using kl7 hdr8 by simp_all
                                                          let ?c = "odata t8 (socc q) +⇩p int ?N"
                                                          let ?t9 = "heap_MsOccurrence_C_map ?c (λ_. MsOccurrence_C.dirty_C_update (λ_. 0) (heap_MsOccurrence_C t8 ?c)) t8"
                                                          note D9 = simp_occ_dirty0[OF r8 kl8, of 0, where inz=s]
                                                          have r9: "sr.simp_rep ?t9 q ?ss7" and st9: "simp_step q t8 ?t9"
                                                            and hdr9: "heap_MsOccurrenceVec_C ?t9 (socc q) = heap_MsOccurrenceVec_C t8 (socc q)"
                                                            and cr9: "heap_MsCRefVec_C ?t9 = heap_MsCRefVec_C t8"
                                                            and dz9: "MsOccurrence_C.dirty_C (heap_MsOccurrence_C ?t9 ?c) = 0"
                                                            and k9: "sskeep q s ?t9"
                                                            using D9 k8 by simp_all
                                                          have I9: "NVI ?t9" by (rule NVI_step[OF I8 st9 k9])
                                                          have kl9: "length (s_occ ?ss7) = ?N" "?N < ocap ?t9 (socc q)" using L kl8 hdr9 by simp_all
                                                          have sp9: "MsCRefVec_C.data_C (heap_MsCRefVec_C ?t9 (oref ?t9 (socc q) ?N)) = NULL"
                                                            "MsCRefVec_C.size_C (heap_MsCRefVec_C ?t9 (oref ?t9 (socc q) ?N)) = 0"
                                                            "MsCRefVec_C.capacity_C (heap_MsCRefVec_C ?t9 (oref ?t9 (socc q) ?N)) = 0"
                                                            "MsOccurrence_C.dirty_C (heap_MsOccurrence_C ?t9 (odata ?t9 (socc q) +⇩p int ?N)) = 0"
                                                            using sp8 cr9 hdr9 hdr8 dz9 by simp_all
                                                          note S10 = simp_occ_size[OF r9 kl9 vM sp9, where inz=s]
                                                          let ?M = "SCAST(32 signed → 64) (MsIntSlot_C.value_C (heap_MsIntSlot_C t1 ptr)) + 1"
                                                          let ?t10 = "heap_MsSimpSolver_C_map q (λ_. occurs_C_update (MsOccurrenceVec_C.size_C_update (λ_. ?M)) (heap_MsSimpSolver_C ?t9 q)) ?t9"
                                                          let ?ss10 = "?ss7⦇s_occ := s_occ ?ss7 @ [([], False)]⦈"
                                                          have r10: "sr.simp_rep ?t10 q ?ss10" and st10: "simp_step q ?t9 ?t10" and k10: "sskeep q s ?t10"
                                                            using S10 k9 by simp_all
                                                          have I10: "NVI ?t10" by (rule NVI_step[OF I9 st10 k10])
                                                          have kr: "int ?N < 2^31" using nb by simp
                                                          have nn: "Suc ?N < 2^31" "2 * Suc ?N ≤ length (s_nocc ?ss10)" "length (s_eix ?ss10) ≤ Suc ?N"
                                                            "int ?N < int (Suc ?N)" using nb L by simp_all
                                                          show ?thesis
                                                            unfolding od8
                                                            apply simp
                                                            apply runs_to_vcg
                                                            apply (rule runs_to_weaken[OF simp_heap_insert[OF r10 k10 kr ed nn]])
                                                            subgoal premises P11 for res11 t11
                                                            proof -
                                                              have k11: "sskeep q s t11" and st11: "simp_step q ?t10 t11" using P11 by simp_all
                                                              obtain HS' IX' where r11: "sr.simp_rep t11 q (?ss10⦇s_eheap := HS', s_eix := IX'⦈)"
                                                                and lix: "length IX' ≤ max (length (s_eix ?ss10)) (nat (int ?N) + 1)"
                                                                and h1: "res11 = Result 1 ⟶ mset HS' = mset (s_eheap ?ss10) + {#int ?N#}"
                                                                and h0: "res11 ≠ Result 1 ⟶ res11 = Result 0 ∧ HS' = s_eheap ?ss10"
                                                                using P11 by blast
                                                              have I11: "NVI t11" by (rule NVI_step[OF I10 st11 k11])
                                                              have eff: "?ss10⦇s_eheap := HS', s_eix := IX'⦈ = simp_new_var_eff ss ?cs' HS' IX'"
                                                                using usS by (simp add: simp_new_var_eff_def)
                                                              show ?thesis
                                                              proof (cases "res11 = Result 1")
                                                                case True
                                                                let ?u = "heap_w32_update (λh. h(outp out := word_of_nat ?N)) t11"
                                                                note W = OUT[OF I11 r11, of "word_of_nat ?N"]
                                                                note F = FIN[OF conjunct1[OF conjunct2[OF W]] conjunct1[OF conjunct2[OF conjunct2[OF W]]]]
                                                                have lix': "length IX' ≤ Suc ?N" using lix L by simp
                                                                have E: "∃a tc sd H IX. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧ (∃HS IX'.
                                                                    (s_use_simp ss ⟶ mset HS = add_mset (int ?N) (mset (s_eheap ss)) ∧ length IX' ≤ Suc ?N) ∧
                                                                    sr.simp_rep (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr ?u) q
                                                                      (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX) HS IX'))"
                                                                proof -
                                                                  have rr: "sr.simp_rep (heap_MsIntSlot_C.stack_ptr_release (Suc 0) ptr ?u) q
                                                                      (simp_new_var_eff ss ?cs' HS' IX')"
                                                                    unfolding eff[symmetric] by (rule F[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
                                                                  have hm: "mset HS' = add_mset (int ?N) (mset (s_eheap ss))" using h1 True by simp
                                                                  show ?thesis
                                                                    apply (rule exI[of _ a], rule exI[of _ tc], rule exI[of _ sd'], rule exI[of _ H], rule exI[of _ IX])
                                                                    apply (rule conjI[OF nok])
                                                                    apply (rule exI[of _ HS'], rule exI[of _ IX'])
                                                                    using rr hm lix' by blast
                                                                qed
                                                                show ?thesis
                                                                  unfolding True
                                                                  apply simp
                                                                  apply runs_to_vcg
                                                                  using W F E False nb vU vI by simp_all
                                                              next
                                                                case False
                                                                then have r0: "res11 = Result 0" using h0 by simp
                                                                show ?thesis
                                                                  unfolding r0
                                                                  apply simp
                                                                  apply runs_to_vcg
                                                                  apply (rule runs_to_weaken[OF FAIL[OF I11 r11]])
                                                                  using FINF by auto
                                                              qed
                                                            qed
                                                            done
                                                        qed
                                                        done
                                                    qed
                                                  qed
                                                  done
                                              qed
                                            qed
                                            done
                                        qed
                                      qed
                                      done
                                  qed
                                qed
                                done
                            qed
                            subgoal using W3 by simp
                            subgoal using F3 by simp
                            subgoal using F3 vU vI by simp
                            subgoal using F3 vU vI by simp
                            subgoal using False by simp
                            subgoal using nb by simp
                            subgoal using F3 W3 vU vI by simp
                            subgoal premises U using E3 us U vU vI by simp
                            done
                        qed
                      qed
                      done
                  qed
                qed
                done
            qed
          qed
        qed
        done
    qed
    done
qed

text ‹With the simplifier invariant: the result keeps ‹simp_wf_occ›
  (under the bound of ‹new_var_wf›, erratum E1).›
corollary ms_simp_new_var'_wf:
  fixes out :: "32 signed word ptr"
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H0 F R X Z ss" and b: "Suc (nv (sb ss)) < (ms_int_max - 1) div 2"
    and sd: "sdisj q s" and sg: "sg ≤ 1" and eb: "e ≤ 1" and ed: "elim_fn_distinct"
    and lens: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss)"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and od: "ptr_span (outp out) ∩ sr.ssfp s q = {}"
  shows "ms_simp_new_var' q sg e out ∙ s ⦃λr t. sskeep q s t ∧ nstep q (ptr_span (outp out)) s t ∧
     ((r = Result 1 ∧ heap_w32 t (outp out) = of_nat (nv (sb ss)) ∧
       (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H0 F R X Z ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧
              α (sb ss') = α (sb ss))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have ws: "swf H0 R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w])
  have ln: "nv_lens (sb ss)" using swfD(1)[OF ws] by (simp add: W0_def nv_lens_def)
  have lens': "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ length (s_nocc ss) = 2 * nv (sb ss) ∧
                               length (s_eix ss) ≤ nv (sb ss)"
    using simp_wf_occD(4)[OF w] lens by (auto simp: occ_inv_def occ_ok_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_new_var'_spec[OF r sd ln sg eb ed lens' ro od]])
     apply simp
    subgoal premises P for res t
    proof -
      have k: "sskeep q s t" and n: "nstep q (ptr_span (outp out)) s t" using P by simp_all
      have succ: "∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H0 F R X Z ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧
              α (sb ss') = α (sb ss)"
        if ex: "∃a tc sd H IX HS IX'. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
              sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX) HS IX')"
      proof -
        obtain a tc sd' H IX HS IX' where nok: "new_var_ok (sb ss) (e ≠ 0) tc H IX"
          and rt: "sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX) HS IX')"
          using ex by blast
        let ?S = "simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX) HS IX'"
        have wf: "simp_wf_occ H0 F R X Z ?S" by (rule simp_wf_occ_new_var[OF w b nok])
        have nvS: "nv (sb ?S) = Suc (nv (sb ss))" "α (sb ?S) = α (sb ss)"
          by (simp_all add: simp_new_var_eff_def new_var_sel new_var_alpha)
        show ?thesis using rt wf nvS by blast
      qed
      have "(res = Result 1 ∧ heap_w32 t (outp out) = of_nat (nv (sb ss)) ∧
              (∃a tc sd H IX HS IX'. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
                 sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX) HS IX'))) ∨
            (res = Result 0 ∧ sr.SDead t q)"
        using P by blast
      then show ?thesis using k n succ by blast
    qed
    done
qed

end
