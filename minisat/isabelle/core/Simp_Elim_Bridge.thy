(* WP5: from the elimination proofs of Simp_Elim4 to Simp_Eliminate's
   loop invariant (einv, ebase, ekeep) and, eventually, its parametric
   hypothesis elim_hyp. *)
theory Simp_Elim_Bridge
  imports Simp_Elim4 Simp_BsubW
begin

lemma elfree_ebfree: "elfree L B S = ebfree L B S"
  by (simp add: elfree_def ebfree_def slcl_def bfC_def)

text ‹The eliminated branch before backward subsumption: the loop invariant
  holds again (its precondition, with ‹ok›).›
theorem ev_einv:
  assumes E: "einv H F ss"
    and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and ssa: "ssa = ssx⦇s_merges := m⦈" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and nd: "¬ snd (s_occ ssa ! v)"
    and ssc: "ssc = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh, s_elim_vars := ev,
                 s_ecl := s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))⦈"
    and rm: "rmls L ssc ss2" and w2: "swf H (R ∪ set L) X Z (sb ss2)" and sl2: "simp_lens ss2"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and S0: "S0 = (if length N < length P then N else P)"
    and A: "rok H (R ∪ set L) X Z (scur ss2) v ss2 (set P × set N) ss3" and ok3: "ok (sb ss3)"
    and ss4: "ss4 = ss3⦇s_occ := (s_occ ss3)[v := ([], snd (s_occ ss3 ! v))]⦈"
  shows "einv H F ss4 ∧ ok (sb ss4) ∧ ekeep ss ss4 ∧ selim ss4 = insert v (selim ss)"
proof -
  have b: "ebase H F ss" and sd: "sdc ss" and b0: "0 ≤ s_bwd_assigns ss"
    and bw: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    and qh0: "ok (sb ss) ∧ ¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))"
    and bf: "ebfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss"
    using E by (simp_all add: einv_def)
  have us: "s_use_simp ss" and tl0: "tlim (sb ss) = []" using b by (simp_all add: ebase_def)
  have qn: "qnt ss" using b by (auto simp: ebase_def simp_wf_full2_def)
  have qh: "¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))" using qh0 okk by simp
  note V = ev_view[OF wx xx ssa us okk qn v nd bw tl0 qh bf[folded elfree_ebfree] ssc rm w2 sl2 L_def P_def N_def S0
                   A ok3 ss4]
  have w4: "swf H (R ∪ set L) X Z (sb ss4)"
    by (rule simp_wf_fullD(3)[OF simp_wf_full2D(1)[OF V(1)]])
  have qle: "qh (sb ss4) ≤ length (trail (sb ss4))" using swfD(4)[OF w4] by (simp add: W3_def)
  have pl: "length (trail (sb ss)) ≤ length (trail (sb ss4))" using V(16) by (metis prefix_def length_append le_add1)
  have eb: "ebase H F ss4"
    using b V(1-10) unfolding ebase_def by auto
  have sdc4: "sdc ss4"
    unfolding sdc_def
  proof (intro allI impI)
    fix w assume w: "w < nv (sb ss4)" "w ∉ selim ss4"
    have wv: "w ≠ v" "w ∉ selim ss" using w(2) V(12) by auto
    then show "dec (sb ss4) ! w = 1" using sd w(1) V(11,13) by (simp add: sdc_def)
  qed
  have "einv H F ss4"
    unfolding einv_def
    using eb sdc4 b0 bw pl qle V(2,5,15,17,18,19) elfree_ebfree by auto
  moreover have "ekeep ss ss4" unfolding ekeep_def using V(4,5,8,12,13,14,20) by auto
  ultimately show ?thesis using V(2,12) by blast
qed

text ‹The inconsistent exit of the resolvent loop (‹goto done› with
  ‹consistent = false›).›
theorem ev_einv_unsat:
  assumes E: "einv H F ss"
    and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and ssa: "ssa = ssx⦇s_merges := m⦈" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and nd: "¬ snd (s_occ ssa ! v)"
    and ssc: "ssc = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh, s_elim_vars := ev,
                 s_ecl := s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))⦈"
    and rm: "rmls L ssc ss2" and w2: "swf H (R ∪ set L) X Z (sb ss2)" and sl2: "simp_lens ss2"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and S0: "S0 = (if length N < length P then N else P)"
    and D: "D ⊆ set P × set N" and A: "rok H (R ∪ set L) X Z (scur ss2) v ss2 D ss3" and ok3: "¬ ok (sb ss3)"
  shows "ebase H F (ss3⦇sb := (sb ss3)⦇ok := False⦈⦈) ∧ ¬ satisfiable F ∧ ekeep ss ss3 ∧
         selim ss3 = insert v (selim ss)"
proof -
  have b: "ebase H F ss" and b0: "0 ≤ s_bwd_assigns ss"
    and bw: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    and qh0: "ok (sb ss) ∧ ¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))"
    and bf: "ebfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss"
    using E by (simp_all add: einv_def)
  have us: "s_use_simp ss" and tl0: "tlim (sb ss) = []" using b by (simp_all add: ebase_def)
  have qn: "qnt ss" using b by (auto simp: ebase_def simp_wf_full2_def)
  have qh: "¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))" using qh0 okk by simp
  note V = ev_view_unsat[OF wx xx ssa us okk qn v nd bw tl0 qh bf[folded elfree_ebfree] ssc rm w2 sl2 L_def P_def N_def
                   S0 D A ok3]
  have eq: "ss3⦇sb := (sb ss3)⦇ok := False⦈⦈ = ss3" using ok3 by simp
  have "ebase H F ss3" using b V(1,3-10) unfolding ebase_def by auto
  moreover have "ekeep ss ss3" unfolding ekeep_def using V(4,5,8,11,12,13,14) by auto
  ultimately show ?thesis using V(2,11) eq by simp
qed

text ‹The not-eliminated branch (limit exceeded in the counting loop): the
  state differs from the call state only by the clean of the list of ‹v› and
  the merge counter.›
theorem ev_einv_stay:
  assumes E: "einv H F ss" and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and ssa: "ssa = ssx⦇s_merges := m⦈"
  shows "einv H F ssa ∧ ekeep ss ssa ∧ estay ss ssa ∧ s_eheap ssa = s_eheap ss ∧ selim ssa = selim ss ∧
         sb ssa = sb ss"
proof -
  have fa: "sb ssa = sb ss" "s_elim ssa = s_elim ss" "s_frozen ssa = s_frozen ss" "s_queue ssa = s_queue ss"
    "s_tmpunit ssa = s_tmpunit ss" "s_use_simp ssa = s_use_simp ss" "s_use_elim ssa = s_use_elim ss"
    "s_use_asymm ssa = s_use_asymm ss" "s_use_rcheck ssa = s_use_rcheck ss" "s_bwd_assigns ssa = s_bwd_assigns ss"
    "s_subsumption_lim ssa = s_subsumption_lim ss" "slive ssa = slive ss" "selim ssa = selim ss"
    "s_eheap ssa = s_eheap ss" "s_ntouched ssa = s_ntouched ss" "slits ssa = slits ss" "slcl ssa = slcl ss"
    using xx by (auto simp: ssa clean_occ_eff_def slive_def[abs_def] selim_def slits_def slcl_def)
  have b: "ebase H F ss" using E by (simp add: einv_def)
  have qn: "qnt ssa" using b fa by (auto simp: ebase_def simp_wf_full2_def qnt_def)
  have wa: "simp_wf_full2 H F R X Z ssa" using wx qn by (simp add: ssa simp_wf_full2_def)
  have "ebase H F ssa" using b wa fa unfolding ebase_def by auto
  then have "einv H F ssa" using E fa unfolding einv_def sdc_def ebfree_def by auto
  moreover have "ekeep ss ssa" "estay ss ssa" using fa by (simp_all add: ekeep_def estay_def)
  ultimately show ?thesis using fa by blast
qed

end
