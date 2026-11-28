(* WP5 Simp_Elim2: ms_simp_eliminate_var', continued from Simp_Elim.

   The state right after the removal loop: the occurrence invariant across a
   sequence of removals (rmls), and simp_wf_full for the intermediate formula
   Gs = scur of that state (linv_elim_mid). *)
theory Simp_Elim2
  imports Simp_Elim SAddClause5 Simp_Merge2 SAddClause_Full2
begin

section ‹Removals with distinct arena references›

text ‹‹aupd_props_w2›/‹remove_alive_w2› need only distinct slot references,
  which (unlike ‹arena_wf'›) every removal keeps.›

lemma aidx_d:
  assumes d: "distinct (map s_ref (a_slots A))" and r: "r ∈ arefs A"
  shows "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
proof -
  have ex: "∃!j. j < length (a_slots A) ∧ s_ref (a_slots A ! j) = r"
  proof -
    from r obtain j where j: "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
      by (auto simp: arefs_def in_set_conv_nth)
    moreover have "j' = j" if "j' < length (a_slots A)" "s_ref (a_slots A ! j') = r" for j'
      using distinct_map_nth_inj[OF d that(1) j(1)] that j by simp
    ultimately show ?thesis by blast
  qed
  from theI'[OF ex] show "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
    by (simp_all add: aidx_def)
qed

lemma remove_alive_d:
  assumes d: "distinct (map s_ref (a_slots (ar cs)))" and r: "r ∈ arefs (ar cs)"
  shows "distinct (map s_ref (a_slots (ar (remove_eff cs r))))"
    "arefs (ar (remove_eff cs r)) = arefs (ar cs)"
    "alive (ar (remove_eff cs r)) r' ⟷ alive (ar cs) r' ∧ r' ≠ r"
    "r' ∈ arefs (ar cs) ⟹ r' ≠ r ⟹ cl (remove_eff cs r) r' = cl cs r'"
proof -
  let ?A = "ar cs" and ?A' = "aupd (ar cs) r free_slot"
  have m: "map s_ref (a_slots ?A') = map s_ref (a_slots ?A)" by (rule map_s_ref_aupd) simp
  have e: "ar (remove_eff cs r) = ?A'⦇a_wasted := a_wasted ?A + csize (cl cs r)⦈" by simp
  have ai: "aidx ?A' r'' = aidx ?A r''" for r''
    by (rule aidx_cong[OF m])
  have sl: "a_slots ?A' = (a_slots ?A)[aidx ?A r := free_slot (a_slots ?A ! aidx ?A r)]"
    by (simp add: aupd_def)
  note I = aidx_d[OF d r]
  show "distinct (map s_ref (a_slots (ar (remove_eff cs r))))" using d m unfolding e by simp
  show ar: "arefs (ar (remove_eff cs r)) = arefs (ar cs)" by simp
  have ne: "r' ∈ arefs ?A ⟹ r' ≠ r ⟹ aidx ?A r' ≠ aidx ?A r" using aidx_d[OF d] I by metis
  show "r' ∈ arefs (ar cs) ⟹ r' ≠ r ⟹ cl (remove_eff cs r) r' = cl cs r'"
    using ne by (simp add: cl_def aclause_def ai sl)
  show "alive (ar (remove_eff cs r)) r' ⟷ alive (ar cs) r' ∧ r' ≠ r"
  proof (cases "r' ∈ arefs ?A")
    case True
    then show ?thesis using ne I(1)
      by (cases "r' = r") (simp_all add: alive_def ar ai sl free_slot_def)
  next
    case False
    then show ?thesis using ar by (auto simp: alive_def)
  qed
qed

lemma rml_shape:
  "rml L n ss ss' ⟹ ∃N OC D HS IX. ss' = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
proof (induct L arbitrary: ss)
  case Nil
  then have "ss' = ss⦇s_nocc := s_nocc ss, s_occ := s_occ ss, s_dirty_occ := s_dirty_occ ss, s_eheap := s_eheap ss,
      s_eix := s_eix ss⦈" by simp
  then show ?case by blast
next
  case (Cons l L)
  obtain s1 where st: "rml_step l n ss s1" and rs: "rml L n s1 ss'" using Cons.prems by auto
  obtain N OC D HS IX where e: "ss' = s1⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    using Cons.hyps[OF rs] by blast
  have "∃N1 OC1 D1 HS1 IX1. s1 = ss⦇s_nocc := N1, s_occ := OC1, s_dirty_occ := D1, s_eheap := HS1, s_eix := IX1⦈"
  proof -
    obtain HS IX where s1: "s1 = (if snd (s_occ ss ! lit_var l)
        then ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈
        else smudge_eff (ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈) (lit_var l))"
      using st by (auto simp: rml_step_def Let_def)
    show ?thesis
    proof (cases "snd (s_occ ss ! lit_var l)")
      case True then show ?thesis using s1
        by (intro exI[of _ "(s_nocc ss)[nat l := s_nocc ss ! nat l - 1]"] exI[of _ "s_occ ss"] exI[of _ "s_dirty_occ ss"]
              exI[of _ HS] exI[of _ IX]) simp
    next
      case False then show ?thesis using s1
        by (intro exI[of _ "(s_nocc ss)[nat l := s_nocc ss ! nat l - 1]"]
              exI[of _ "(s_occ ss)[lit_var l := (fst (s_occ ss ! lit_var l), True)]"]
              exI[of _ "s_dirty_occ ss @ [int (lit_var l)]"] exI[of _ HS] exI[of _ IX]) (simp add: smudge_eff_def)
    qed
  qed
  then obtain N1 OC1 D1 HS1 IX1 where e1: "s1 = ss⦇s_nocc := N1, s_occ := OC1, s_dirty_occ := D1, s_eheap := HS1, s_eix := IX1⦈"
    by blast
  show ?case unfolding e e1 by simp blast
qed

lemma rmls_shape:
  "rmls xs ss ss' ⟹ ∃N OC D HS IX. ss' = ss⦇sb := foldl remove_eff (sb ss) xs, s_nocc := N, s_occ := OC,
      s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
proof (induct xs arbitrary: ss)
  case Nil
  then have "ss' = ss⦇sb := foldl remove_eff (sb ss) [], s_nocc := s_nocc ss, s_occ := s_occ ss,
      s_dirty_occ := s_dirty_occ ss, s_eheap := s_eheap ss, s_eix := s_eix ss⦈" by simp
  then show ?case by blast
next
  case (Cons x xs)
  obtain s1 where st: "rml (clits (sb ss) x) (nv (sb ss)) ss s1" and rs: "rmls xs (s1⦇sb := remove_eff (sb ss) x⦈) ss'"
    using Cons.prems by auto
  obtain N OC D HS IX where e: "ss' = s1⦇sb := remove_eff (sb ss) x⦈⦇sb := foldl remove_eff (sb (s1⦇sb := remove_eff (sb ss) x⦈)) xs,
      s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    using Cons.hyps[OF rs] by blast
  obtain N1 OC1 D1 HS1 IX1 where e1: "s1 = ss⦇s_nocc := N1, s_occ := OC1, s_dirty_occ := D1, s_eheap := HS1, s_eix := IX1⦈"
    using rml_shape[OF st] by blast
  show ?case unfolding e e1 by simp blast
qed

lemma rmls_occ:
  assumes "rmls xs ss ss'" "distinct (map s_ref (a_slots (ar (sb ss))))" "distinct xs" "∀x∈set xs. slive ss x"
    "occ_ok (nv (sb ss)) (s_occ ss) (slive ss) (clits (sb ss)) (arefs (ar (sb ss))) (s_dirty_occ ss)"
  shows "occ_ok (nv (sb ss)) (s_occ ss') (slive ss') (clits (sb ss)) (arefs (ar (sb ss))) (s_dirty_occ ss') ∧
     (∀u. slive ss' u ⟷ slive ss u ∧ u ∉ set xs) ∧ distinct (map s_ref (a_slots (ar (sb ss')))) ∧
     set (s_dirty_occ ss) ⊆ set (s_dirty_occ ss') ∧
     (∀y∈set (s_dirty_occ ss'). y ∈ set (s_dirty_occ ss) ∨ (0 ≤ y ∧ nat y < nv (sb ss)))"
  using assms
proof (induct xs arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  let ?cs = "sb ss"
  obtain s1 where st: "rml (clits ?cs x) (nv ?cs) ss s1" and rs: "rmls xs (s1⦇sb := remove_eff ?cs x⦈) ss'"
    using Cons.prems(1) by auto
  let ?S = "s1⦇sb := remove_eff ?cs x⦈"
  have d: "distinct (map s_ref (a_slots (ar ?cs)))" and dx: "x ∉ set xs" "distinct xs"
    and lx: "slive ss x" "∀y∈set xs. slive ss y" using Cons.prems(2-4) by simp_all
  note o = Cons.prems(5)
  note O = occ_okD[OF o]
  have xa: "x ∈ arefs (ar ?cs)" using lx(1) by (simp add: slive_def alive_def)
  have lo: "length (s_occ ss) = nv ?cs" by (rule O(1))
  have lvo: "∀l∈set (clits ?cs x). lit_var l < length (s_occ ss)" using O(3)[OF lx(1)] lo by simp
  obtain N OC D HS IX where e1: "s1 = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    and P: "length N = length (s_nocc ss)" "length OC = length (s_occ ss)"
      "∀v<length OC. fst (OC ! v) = fst (s_occ ss ! v) ∧ snd (OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set (clits ?cs x))"
      "set (s_dirty_occ ss) ⊆ set D" "set D ⊆ set (s_dirty_occ ss) ∪ int ` lit_var ` set (clits ?cs x)"
      "(∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
       (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)"
    using rml_ok[OF st lvo] unfolding rml_ok_def by (elim exE conjE) (rule that, assumption+)
  have eS: "?S = ss⦇sb := remove_eff ?cs x, s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    using e1 by simp
  note RA = remove_alive_d[OF d xa]
  have SL: "slive ?S u ⟷ slive ss u ∧ u ≠ x" for u
  proof -
    have "alive (ar ?cs) u ⟹ u ∈ arefs (ar ?cs)" by (simp add: alive_def)
    then show ?thesis using RA(3)[of u] RA(4)[of u] by (auto simp: slive_def eS)
  qed
  have oo: "occ_ok (nv ?cs) OC (slive ?S) (clits ?cs) (arefs (ar ?cs)) D"
  proof (rule occ_remove[OF o, where r=x])
    show "length OC = nv ?cs" using P(2) lo by simp
    show "∀v<nv ?cs. fst (OC ! v) = fst (s_occ ss ! v) ∧ (snd (s_occ ss ! v) ⟶ snd (OC ! v)) ∧
            (v ∈ lit_var ` set (clits ?cs x) ⟶ snd (OC ! v)) ∧ (snd (OC ! v) ⟶ int v ∈ set D)"
      using P(2,3) P(6) O(9) lo by auto
    show "∀u. slive ?S u ⟶ slive ss u ∧ clits ?cs u = clits ?cs u" using SL by simp
    show "∀u. slive ss u ∧ ¬ slive ?S u ⟶ u = x" using SL by simp
  qed simp
  have o1: "occ_ok (nv (sb ?S)) (s_occ ?S) (slive ?S) (clits (sb ?S)) (arefs (ar (sb ?S))) (s_dirty_occ ?S)"
    using oo eS RA(2) by simp
  have lx1: "∀y∈set xs. slive ?S y" using lx(2) dx(1) SL by auto
  have d1: "distinct (map s_ref (a_slots (ar (sb ?S))))" using RA(1) by simp
  note IH = Cons.hyps[OF rs d1 dx(2) lx1 o1]
  have nv1: "nv (sb ?S) = nv ?cs" "clits (sb ?S) = clits ?cs" "arefs (ar (sb ?S)) = arefs (ar ?cs)" using RA(2) by simp_all
  have dS: "s_dirty_occ ?S = D" using eS by simp
  have dD: "∀y∈set D. y ∈ set (s_dirty_occ ss) ∨ (0 ≤ y ∧ nat y < nv ?cs)"
    using P(5) O(3)[OF lx(1)] by fastforce
  show ?case
    using IH unfolding nv1 dS using SL P(4) dD by auto
qed

lemma foldl_remove_sel[simp]:
  "cls (foldl remove_eff cs rs) = cls cs" "lrn (foldl remove_eff cs rs) = lrn cs"
  "trail (foldl remove_eff cs rs) = trail cs" "tlim (foldl remove_eff cs rs) = tlim cs"
  "nv (foldl remove_eff cs rs) = nv cs" "ok (foldl remove_eff cs rs) = ok cs" "dec (foldl remove_eff cs rs) = dec cs"
  "ass (foldl remove_eff cs rs) = ass cs" "failed (foldl remove_eff cs rs) = failed cs"
  "clits (foldl remove_eff cs rs) = clits cs" "α (foldl remove_eff cs rs) = α cs"
  by (induct rs arbitrary: cs) simp_all

lemma set_dec_sel[simp]:
  "cls (set_dec cs v e H IX) = cls cs" "lrn (set_dec cs v e H IX) = lrn cs"
  "trail (set_dec cs v e H IX) = trail cs" "tlim (set_dec cs v e H IX) = tlim cs"
  "nv (set_dec cs v e H IX) = nv cs" "ok (set_dec cs v e H IX) = ok cs"
  "dec (set_dec cs v e H IX) = (dec cs)[v := (if e then 1 else 0)]"
  "ass (set_dec cs v e H IX) = ass cs" "failed (set_dec cs v e H IX) = failed cs"
  "ar (set_dec cs v e H IX) = ar cs" "cl (set_dec cs v e H IX) = cl cs"
  "clits (set_dec cs v e H IX) = clits cs" "α (set_dec cs v e H IX) = α cs"
  by (simp_all add: set_dec_def cl_def[abs_def] clits_def[abs_def] α_def rootlen_def)


section ‹The occurrence list of the eliminated variable›

lemma lit_var_cases:
  assumes "lit_var l = v" "0 ≤ l"
  shows "l = mk_lit v False ∨ l = mk_lit v True"
proof -
  have "0 ≤ l div 2" using assms(2) by simp
  then have d: "l div 2 = int v" using assms(1) unfolding lit_var_def by (simp add: nat_eq_iff)
  show ?thesis using d unfolding mk_lit_def by simp presburger
qed

lemma ev_pn:
  assumes w: "simp_wf_full H F R X Z ssa" and us: "s_use_simp ssa" and okk: "ok (sb ssa)"
    and v: "v < nv (sb ssa)" "ass (sb ssa) ! v = 2" and nd: "¬ snd (s_occ ssa ! v)"
  defines "L ≡ fst (s_occ ssa ! v)"
  defines "P ≡ filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
      and "N ≡ filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
  shows "set L = {r. slive ssa r ∧ v ∈ lit_var ` set (clits (sb ssa) r)}" "distinct L"
    "∀C∈set (map (clits (sb ssa)) P). C ∈ set (scur ssa) ∧ mk_lit v False ∈ set C"
    "∀D∈set (map (clits (sb ssa)) N). D ∈ set (scur ssa) ∧ mk_lit v True ∈ set D"
    "∀C∈set (units (root (α (sb ssa)))). v ∉ lit_var ` set C"
    "∀C∈set (scur ssa). v ∈ lit_var ` set C ⟶ C ∈ set (map (clits (sb ssa)) P) ∪ set (map (clits (sb ssa)) N)"
proof -
  let ?cs = "sb ssa"
  note D = simp_wf_fullD[OF w]
  have oi: "occ_inv ssa" using simp_wf_occD(4)[OF D(1) us] .
  note O = occ_okD[OF oi[unfolded occ_inv_def]]
  have li: "linv F (sv ssa)" using simp_wfD(2)[OF simp_wf_occD(1)[OF D(1)]] okk by (simp add: simp_inv_def)
  note LD = linvD[OF li]
  show sL: "set L = {r. slive ssa r ∧ v ∈ lit_var ` set (clits ?cs r)}"
    unfolding L_def by (rule occ_exact[OF oi[unfolded occ_inv_def] v(1) nd])
  show "distinct L" unfolding L_def by (rule O(8)[OF v(1)])
  have sc: "slive ssa r ⟹ clits ?cs r ∈ set (scur ssa)" for r
    by (auto simp: scur_def slive_def)
  have nn: "slive ssa r ⟹ l ∈ set (clits ?cs r) ⟹ 0 ≤ l" for r l
    using LD(3) sc[of r] by (auto simp: sv_def clause_ok_def valid_lit_def)
  show "∀C∈set (map (clits ?cs) P). C ∈ set (scur ssa) ∧ mk_lit v False ∈ set C"
    using sL sc by (auto simp: P_def mk_lit_def)
  show "∀D∈set (map (clits ?cs) N). D ∈ set (scur ssa) ∧ mk_lit v True ∈ set D"
  proof
    fix C assume "C ∈ set (map (clits ?cs) N)"
    then obtain r where r: "r ∈ set L" "2 * int v ∉ set (clits ?cs r)" and C: "C = clits ?cs r"
      by (auto simp: N_def)
    have lr: "slive ssa r" and "v ∈ lit_var ` set (clits ?cs r)" using r(1) sL by auto
    then obtain l where l: "l ∈ set (clits ?cs r)" "lit_var l = v" by auto
    have "l = mk_lit v False ∨ l = mk_lit v True" by (rule lit_var_cases[OF l(2) nn[OF lr l(1)]])
    then have "l = mk_lit v True" using r(2) l(1) by (auto simp: mk_lit_def)
    then show "C ∈ set (scur ssa) ∧ mk_lit v True ∈ set C" using sc[OF lr] l(1) C by simp
  qed
  have W1: "W1 ?cs" by (rule swfD(2)[OF D(3)])
  show un: "∀C∈set (units (root (α ?cs))). v ∉ lit_var ` set C"
  proof
    fix C assume "C ∈ set (units (root (α ?cs)))"
    then obtain l where l: "l ∈ set (take (rootlen ?cs) (trail ?cs))" "C = [l]" by (auto simp: units_def α_def)
    have "l ∈ set (trail ?cs)" using l(1) by (meson in_set_takeD)
    then have "ass ?cs ! lit_var l ≠ 2" using W1 by (auto simp: W1_def)
    then show "v ∉ lit_var ` set C" using l(2) v(2) by auto
  qed
  show "∀C∈set (scur ssa). v ∈ lit_var ` set C ⟶ C ∈ set (map (clits ?cs) P) ∪ set (map (clits ?cs) N)"
  proof (intro ballI impI)
    fix C assume C: "C ∈ set (scur ssa)" and vC: "v ∈ lit_var ` set C"
    have "C ∉ set (units (root (α ?cs)))" using un vC by blast
    then obtain r where r: "slive ssa r" "C = clits ?cs r" using C by (auto simp: scur_def)
    then have "r ∈ set L" using sL vC by simp
    then show "C ∈ set (map (clits ?cs) P) ∪ set (map (clits ?cs) N)" using r(2) by (auto simp: P_def N_def)
  qed
qed


section ‹The state after the removal loop›

text ‹‹ssc›: the state before the removal loop (entry: ‹eliminated[v] := 1›,
  ‹set_decision_var v false›, counter; records; unit record).  After the
  removals of every clause of the (clean) occurrence list of ‹v›, the state
  satisfies ‹simp_wf_full› for its own current clauses, which are the clauses
  of ‹ssa› without ‹v›.›
theorem ev_mid:
  assumes w: "simp_wf_full H F R X Z ssa" and us: "s_use_simp ssa" and okk: "ok (sb ssa)"
    and v: "v < nv (sb ssa)" "v ∉ selim ssa" "v ∉ sfroz ssa" "ass (sb ssa) ! v = 2"
    and nd: "¬ snd (s_occ ssa ! v)"
    and ssc: "ssc = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh, s_elim_vars := ev,
                 s_ecl := s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))⦈"
    and rm: "rmls L ssc ss2" and w2: "swf H (R ∪ set L) X Z (sb ss2)" and sl2: "simp_lens ss2"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and S0: "S0 = (if length N < length P then N else P)"
  shows "simp_wf_full H (scur ss2) (R ∪ set L) X Z ss2"
    "set (scur ss2) = {C ∈ set (scur ssa). v ∉ lit_var ` set C}"
    "selim ss2 = insert v (selim ssa)" "nv (sb ss2) = nv (sb ssa)" "s_ecl ss2 = s_ecl ssc"
    "sfroz ss2 = sfroz ssa" "sdec ss2 = sdec ssa - {v}"
proof -
  let ?cs = "sb ssa"
  note D = simp_wf_fullD[OF w]
  note PN = ev_pn[OF w us okk v(1,4) nd, folded L_def, folded P_def N_def]  have oi: "occ_inv ssa" using simp_wf_occD(4)[OF D(1) us] .
  have si: "simp_inv F ssa" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF D(1)]])
  have li: "linv F (sv ssa)" using si okk by (simp add: simp_inv_def)
  note LD = linvD[OF li]
  have aw: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF swfD(6)[OF D(3)]])
  have W0: "W0 ?cs" by (rule swfD(1)[OF D(3)])
  obtain N2 OC D2 HS IX where e2: "ss2 = ssc⦇sb := foldl remove_eff (sb ssc) L, s_nocc := N2, s_occ := OC,
      s_dirty_occ := D2, s_eheap := HS, s_eix := IX⦈"
    using rmls_shape[OF rm] by blast
  have slc: "slive ssc = slive ssa" by (simp add: ssc slive_def[abs_def])
  have dc: "distinct (map s_ref (a_slots (ar (sb ssc))))" using arena_refs_distinct_w2[OF aw] by (simp add: ssc)
  have lc: "∀x∈set L. slive ssc x" using PN(1) slc by simp
  have oc: "occ_ok (nv (sb ssc)) (s_occ ssc) (slive ssc) (clits (sb ssc)) (arefs (ar (sb ssc))) (s_dirty_occ ssc)"
    using oi slc by (simp add: occ_inv_def ssc)
  note RO = rmls_occ[OF rm dc PN(2) lc oc]
  note K = rmls_keep[OF rm]
  have sl: "slive ss2 u ⟷ slive ssa u ∧ u ∉ set L" for u using RO slc by simp
  have b2: "clits (sb ss2) = clits ?cs" "cls (sb ss2) = cls ?cs" "α (sb ss2) = α ?cs" "nv (sb ss2) = nv ?cs"
    "ok (sb ss2) = ok ?cs" "dec (sb ss2) = (dec ?cs)[v := 0]" "arefs (ar (sb ss2)) = arefs (ar ?cs)"
    "a_xfield (ar (sb ss2)) = a_xfield (ar ?cs)" "lrn (sb ss2) = lrn ?cs"
    by (simp_all add: e2 ssc)
  have f2: "s_elim ss2 = (s_elim ssa)[v := 1]" "s_frozen ss2 = s_frozen ssa" "s_ecl ss2 = s_ecl ssc"
    "s_queue ss2 = s_queue ssa" "s_tmpunit ss2 = s_tmpunit ssa" "s_use_simp ss2 = s_use_simp ssa"
    "map fst (s_occ ss2) = map fst (s_occ ssa)"
    using K by (simp_all add: e2 ssc)
  have sce: "set (scur ss2) = {C ∈ set (scur ssa). v ∉ lit_var ` set C}"
  proof (intro equalityI subsetI)
    fix C assume C: "C ∈ set (scur ss2)"
    show "C ∈ {C ∈ set (scur ssa). v ∉ lit_var ` set C}"
    proof (cases "C ∈ set (units (root (α ?cs)))")
      case True then show ?thesis using PN(5) by (auto simp: scur_def)
    next
      case False
      then obtain r where r: "slive ssa r" "r ∉ set L" "C = clits ?cs r"
        using C sl by (auto simp: scur_def b2)
      then show ?thesis using PN(1) by (auto simp: scur_def slive_def)
    qed
  next
    fix C assume C: "C ∈ {C ∈ set (scur ssa). v ∉ lit_var ` set C}"
    show "C ∈ set (scur ss2)"
    proof (cases "C ∈ set (units (root (α ?cs)))")
      case True then show ?thesis by (auto simp: scur_def b2)
    next
      case False
      then obtain r where r: "slive ssa r" "C = clits ?cs r" "v ∉ lit_var ` set C"
        using C by (auto simp: scur_def)
      then have "r ∉ set L" using PN(1) by auto
      then show ?thesis using r sl by (auto simp: scur_def slive_def b2)
    qed
  qed
  show "set (scur ss2) = {C ∈ set (scur ssa). v ∉ lit_var ` set C}" by (rule sce)
  have le: "length (s_elim ssa) = nv ?cs" "length (s_frozen ssa) = nv ?cs" using D(6,7) by simp_all
  have ld: "length (dec ?cs) = nv ?cs" using W0 by (simp add: W0_def)
  show se: "selim ss2 = insert v (selim ssa)"
    using v(1) le by (auto simp: selim_def f2 b2 nth_list_update)
  show "nv (sb ss2) = nv (sb ssa)" by (rule b2(4))
  show "s_ecl ss2 = s_ecl ssc" by (rule f2(3))
  show sf: "sfroz ss2 = sfroz ssa" by (simp add: sfroz_def f2 b2)
  show sd: "sdec ss2 = sdec ssa - {v}"
    using v(1) ld by (auto simp: sdec_def b2 nth_list_update)
  have linv2: "linv (scur ss2) (sv ss2)"
  proof -
    define p where "p = (if length N < length P then mk_lit v True else mk_lit v False)"
    have pv: "lit_var p = v" "lit_ok p" by (simp add: p_def) (simp add: p_def lit_ok_def mk_lit_def)
    have Sok: "∀C∈set (map (clits ?cs) S0). C ∈ set (vcur (sv ssa)) ∧ p ∈ set C"
      using PN(3,4) by (simp add: S0 p_def sv_def)
    have sub: "∀C∈set (vcur (sv ss2)). C ∈ set (vcur (sv ssa)) ∧ v ∉ lit_var ` set C"
      using sce by (simp add: sv_def)
    have np: "lit_neg p = 2 * int v + (if length N < length P then 0 else 1)"
      by (simp add: p_def lit_neg_def mk_lit_def)
    have E': "vE (sv ss2) = vE (sv ssa) @ concat (map (rec_clause v) (map (clits ?cs) S0)) @ rec_unit (lit_neg p)"
      unfolding np by (simp add: sv_def f2 ssc clits_def o_def)
    have fr: "velim (sv ss2) = insert v (velim (sv ssa))" "vn (sv ss2) = vn (sv ssa)"
      "insert v (velim (sv ssa)) ∩ vdec (sv ss2) = {}" "insert v (velim (sv ssa)) ∩ vfroz (sv ss2) = {}"
      using se b2(4) sd sf LD(6) v(3) by (auto simp: sv_def)
    have "linv (vcur (sv ss2)) (sv ss2)"
      by (rule linv_elim_mid[OF li _ pv Sok sub E' fr]) (use v(1) in ‹simp add: sv_def›)
    moreover have "vcur (sv ss2) = scur ss2" by (simp add: sv_def)
    ultimately show ?thesis by simp
  qed
  have oi2: "occ_inv ss2" using RO by (simp add: occ_inv_def b2 ssc)
  have qo2: "queue_ok ss2" using si us by (simp add: simp_inv_def queue_ok_def f2 b2)
  have sw: "simp_wf H (scur ss2) (R ∪ set L) X Z ss2"
    using simp_wfD[OF simp_wf_occD(1)[OF D(1)]] w2 linv2 oi2 qo2 okk
    by (simp add: simp_wf_def simp_inv_def f2 b2)
  have sln: "slen_ok ss2" using le by (simp add: slen_ok_def f2 b2)
  have oe: "occ_ext X ssa" using simp_wf_occD(3)[OF D(1) us] .
  have oe2: "occ_ext X ss2"
  proof -
    have lo: "length (s_occ ss2) = length (s_occ ssa)" by (metis f2(7) length_map)
    have fo: "∀u<length (s_occ ssa). set (fst (s_occ ss2 ! u)) ⊆ set (fst (s_occ ssa ! u))"
      using f2(7) lo by (metis nth_map order_refl)
    have r: "occ_refs_ok X (set (lrn (sb ss2))) (s_occ ss2)"
      by (rule occ_refs_ok_sub[of X "set (lrn (sb ssa))" "s_occ ssa" "s_occ ss2" "set (lrn (sb ss2))", OF _ lo fo])
         (use oe b2 in ‹simp_all add: occ_ext_def›)
    have d: "dirty_ok (nv (sb ss2)) (s_dirty_occ ss2)"
      using oe RO by (fastforce simp: occ_ext_def dirty_ok_def b2 ssc)
    show ?thesis using r d le by (simp add: occ_ext_def f2 b2)
  qed
  show "simp_wf_full H (scur ss2) (R ∪ set L) X Z ss2"
    using sw sln oe2 sl2 us by (simp add: simp_wf_full_def simp_wf_occ_def f2)
qed


section ‹After the resolvent loop›

text ‹A resolvent (up to set equality) of a positive and a negative clause of
  the current formula is entailed by the input formula.›
lemma ev_res_ent:
  assumes inv: "linv F V" and C: "C ∈ set (vcur V)" "mk_lit v False ∈ set C"
    and D: "D ∈ set (vcur V)" "mk_lit v True ∈ set D"
    and mr: "merge v C D = Some r" and e: "set C' = set r"
  shows "F ⊨c C'"
proof -
  note Dn = linvD[OF inv]
  let ?p = "mk_lit v False"
  have okc: "E ∈ set (vcur V) ⟹ distinct (map lit_var E) ∧ (∀x∈set E. lit_ok x)" for E
    using Dn(3) by (auto simp: clause_ok_def valid_lit_def lit_ok_def)
  have np: "lit_neg ?p = mk_lit v True" by simp
  have e1: "set r = set (resolve ?p C D)"
    using merge_props(2)[OF conjunct1[OF okc[OF C(1)]] conjunct1[OF okc[OF D(1)]]
            conjunct2[OF okc[OF C(1)]] conjunct2[OF okc[OF D(1)]] mr]
          rset_resolve[OF C(2) _ conjunct1[OF okc[OF C(1)]] conjunct1[OF okc[OF D(1)]]] D(2) np by simp
  have "vcur V ⊨c resolve ?p C D"
    by (rule resolve_sound[OF _ _ C(2)]) (use C(1) D in ‹auto simp: entails_def models_def›)
  then have "vcur V ⊨c C'" using e e1 clause_true_set_cong by (metis entails_def)
  then show ?thesis using Dn(4) by (auto simp: entails_def models_def)
qed

lemma unsat_entailed:
  assumes "¬ satisfiable Gs" "∀C∈set Gs. F ⊨c C"
  shows "¬ satisfiable F"
  using assms unfolding satisfiable_def entails_def models_def by blast

text ‹The intermediate formula (surviving clauses and resolvents) is entailed
  by the input formula: used when an add makes the state inconsistent.›
lemma ev_gs_ent:
  assumes w: "simp_wf_full H F R X Z ssa" and us: "s_use_simp ssa" and okk: "ok (sb ssa)"
    and v: "v < nv (sb ssa)" "ass (sb ssa) ! v = 2" and nd: "¬ snd (s_occ ssa ! v)"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and G0: "set G0 ⊆ set (scur ssa)"
    and G1: "∀C∈set Cs. ∃a∈set P. ∃b∈set N. ∃r. merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r ∧ set C = set r"
  shows "∀C∈set (G0 @ Cs). F ⊨c C"
proof -
  note D = simp_wf_fullD[OF w]
  have li: "linv F (sv ssa)" using simp_wfD(2)[OF simp_wf_occD(1)[OF D(1)]] okk by (simp add: simp_inv_def)
  note PN = ev_pn[OF w us okk v nd, folded L_def, folded P_def N_def]
  have a: "F ⊨c C" if "C ∈ set G0" for C using that G0 linvD(4)[OF li] by (auto simp: sv_def)
  have b: "F ⊨c C" if c: "C ∈ set Cs" for C
  proof -
    obtain a b r where ab: "a ∈ set P" "b ∈ set N" "merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r" "set C = set r"
      using G1 c by blast
    have ca: "clits (sb ssa) a ∈ set (vcur (sv ssa))" "mk_lit v False ∈ set (clits (sb ssa) a)"
      using PN(3) ab(1) by (auto simp: sv_def)
    have cb: "clits (sb ssa) b ∈ set (vcur (sv ssa))" "mk_lit v True ∈ set (clits (sb ssa) b)"
      using PN(4) ab(2) by (auto simp: sv_def)
    show ?thesis by (rule ev_res_ent[OF li ca cb ab(3,4)])
  qed
  show ?thesis using a b by auto
qed

text ‹All resolvents added: back to ‹simp_wf_full› for the input formula.›
theorem ev_fin:
  assumes w: "simp_wf_full H F R X Z ssa" and us: "s_use_simp ssa" and okk: "ok (sb ssa)"
    and v: "v < nv (sb ssa)" "v ∉ selim ssa" "v ∉ sfroz ssa" "ass (sb ssa) ! v = 2"
    and nd: "¬ snd (s_occ ssa ! v)"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and S0: "S0 = (if length N < length P then N else P)"
    and sc2: "set (scur ss2) = {C ∈ set (scur ssa). v ∉ lit_var ` set C}"
    and ecl: "s_ecl sse = s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))"
    and el: "selim sse = insert v (selim ssa)" and nve: "nv (sb sse) = nv (sb ssa)"
    and we: "simp_wf_full H (scur ss2 @ Cs) R' X Z sse" and oke: "ok (sb sse)"
    and G1: "∀C∈set Cs. ∃a∈set P. ∃b∈set N. ∃r. merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r ∧ set C = set r"
    and G3: "∀a∈set P. ∀b∈set N. ∀r. merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r ⟶ (∃C∈set Cs. set C = set r)"
  shows "simp_wf_full H F R' X Z sse"
proof -
  note D = simp_wf_fullD[OF w]
  have li: "linv F (sv ssa)" using simp_wfD(2)[OF simp_wf_occD(1)[OF D(1)]] okk by (simp add: simp_inv_def)
  note PN = ev_pn[OF w us okk v(1,4) nd, folded L_def, folded P_def N_def]
  have le: "linv (scur ss2 @ Cs) (sv sse)"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF we]]] oke by (simp add: simp_inv_def)
  let ?Pos = "map (clits (sb ssa)) P" and ?Neg = "map (clits (sb ssa)) N"
  have vv: "v < vn (sv ssa)" "v ∉ velim (sv ssa)" "v ∉ vfroz (sv ssa)" using v by (simp_all add: sv_def)
  have Pc: "∀C∈set ?Pos. C ∈ set (vcur (sv ssa)) ∧ mk_lit v False ∈ set C" using PN(3) by (simp add: sv_def)
  have Nc: "∀D∈set ?Neg. D ∈ set (vcur (sv ssa)) ∧ mk_lit v True ∈ set D" using PN(4) by (simp add: sv_def)
  have oc: "∀C∈set (vcur (sv ssa)). v ∈ lit_var ` set C ⟶ C ∈ set ?Pos ∪ set ?Neg" using PN(6) by (simp add: sv_def)
  have E': "vE (sv sse) = vE (sv ssa) @ concat (map (rec_clause v) (if length ?Neg < length ?Pos then ?Neg else ?Pos)) @
                     rec_unit (mk_lit v (¬ length ?Neg < length ?Pos))"
    by (simp add: sv_def ecl S0 clits_def[abs_def] o_def mk_lit_def)
  have fr: "velim (sv sse) = insert v (velim (sv ssa))" "vn (sv sse) = vn (sv ssa)" using el nve by (simp_all add: sv_def)
  have g1: "∀C∈set (scur ss2 @ Cs). (C ∈ set (vcur (sv ssa)) ∧ v ∉ lit_var ` set C) ∨
                (∃C'∈set ?Pos. ∃D∈set ?Neg. ∃r. merge v C' D = Some r ∧ set C = set r)"
    using sc2 G1 by (fastforce simp: sv_def)
  have g2: "∀C∈set (vcur (sv ssa)). v ∉ lit_var ` set C ⟶ C ∈ set (scur ss2 @ Cs)" using sc2 by (simp add: sv_def)
  have g3: "∀C∈set ?Pos. ∀D∈set ?Neg. ∀r. merge v C D = Some r ⟶ (∃C''∈set (scur ss2 @ Cs). set C'' = set r)"
  proof (intro ballI allI impI)
    fix C D r assume C: "C ∈ set ?Pos" and D: "D ∈ set ?Neg" and m: "merge v C D = Some r"
    obtain a b where ab: "a ∈ set P" "b ∈ set N" "C = clits (sb ssa) a" "D = clits (sb ssa) b" using C D by auto
    obtain C'' where "C'' ∈ set Cs" "set C'' = set r" using G3 ab m by blast
    then show "∃C''∈set (scur ss2 @ Cs). set C'' = set r" by auto
  qed
  have lf: "linv F (sv sse)" by (rule linv_elim_fin[OF li vv Pc Nc oc E' fr le g1 g2 g3])
  show ?thesis by (rule simp_wf_full_reform[OF we]) (use lf oke in simp_all)
qed


section ‹The ‹add_tmp› vector is not part of the invariant›

lemma addtmp_sel[simp]:
  "dl (addtmp_update f cs) = dl cs" "lv (addtmp_update f cs) = lv cs" "tlast (addtmp_update f cs) = tlast cs"
  "level_at (addtmp_update f cs) = level_at cs" "cl (addtmp_update f cs) = cl cs" "clits (addtmp_update f cs) = clits cs"
  "db_refs (addtmp_update f cs) = db_refs cs"
  "Simp_State.drop_refs R (addtmp_update f cs) = addtmp_update f (Simp_State.drop_refs R cs)"
  "wl_inv Q (addtmp_update f cs) = wl_inv Q cs"
  by (simp_all add: dl_def lv_def[abs_def] tlast_def level_at_def[abs_def] cl_def[abs_def] clits_def[abs_def]
        db_refs_def Simp_State.drop_refs_def wl_inv_def)

lemma swf_addtmp[simp]: "swf H R X Z (addtmp_update f cs) = swf H R X Z cs"
  unfolding swf_def
  by (simp add: W0_def W1_def W2_def W3_def W4_def SW5_def W6_def SWX_def W7_def W8_def W9_def W10_def SW11_def)

lemma alpha_addtmp[simp]: "α (addtmp_update f cs) = α cs"
  by (simp add: α_def rootlen_def)

lemma simp_wf_full_addtmp[simp]:
  "simp_wf_full H F R X Z (ss⦇sb := addtmp_update f (sb ss)⦈) = simp_wf_full H F R X Z ss"
  by (simp add: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def sv_def scur_def selim_def sfroz_def
      sdec_def occ_inv_def slive_def[abs_def] queue_ok_def slen_ok_def occ_ext_def simp_lens_def)

section ‹Frame of the resolvent's stack vector (A13)›

text ‹‹afr q s0 p X t›: from ‹s0› (before the stack vector ‹p› is acquired),
  the steps so far wrote the simplifier footprint, fresh bytes ‹B› and the
  cells ‹X›; the current footprint of ‹p› lies in ‹ssfp s0 ∪ B›.  Like
  SInit's ‹dfr› with the write set ‹X› (the ‹consistent› cell).›
definition afr :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "afr q s0 p X t ≡ ∃B. sfresh s0 (sr.ssfp s0 q) B ∧ lframe (sr.ssfp s0 q ∪ B ∪ X) s0 t ∧
                       sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ B"

lemma afr_step:
  assumes D: "afr q s0 p X t" and fr': "sfresh t (sr.ssfp t q ∪ int.fp t p) B'"
    and lf: "lframe (sr.ssfp t q ∪ int.fp t p ∪ B' ∪ X') t u"
    and sub: "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ B'"
    and X': "X' ⊆ X" and xl: "∀x∈X. x ∉ sr.ssfp t q ∪ int.fp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  shows "afr q s0 p X u"
proof -
  obtain B where b: "sfresh s0 (sr.ssfp s0 q) B" "lframe (sr.ssfp s0 q ∪ B ∪ X) s0 t"
      "sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ B"
    using D by (auto simp: afr_def)
  have xB: "X ∩ B' = {}" using fr' xl by (auto simp: sfresh_def)
  have sf: "sfresh s0 (sr.ssfp s0 q) (B ∪ B')"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ B'"
    show "x ∈ sr.ssfp s0 q ∨ ¬ fst (heap_typing s0 x) ∨ x ∈ stack_free (heap_typing s0)"
    proof (cases "x ∈ sr.ssfp s0 q ∪ B")
      case True then show ?thesis using b(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B'" using x by blast
      then have xX: "x ∉ X" using xB by blast
      have ty: "heap_typing t x = heap_typing s0 x" using False xX lframe_typing_out[OF b(2)] by blast
      have "x ∉ sr.ssfp t q ∪ int.fp t p" using False b(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using fr' xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s0"] ty by simp
      qed
    qed
  qed
  have "lframe (sr.ssfp s0 q ∪ (B ∪ B') ∪ X) s0 u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) lf]]) (use b(3) X' in blast)
  then show ?thesis unfolding afr_def using sf sub b(3) by blast
qed

lemma afr_same:
  assumes "afr q s0 p X t" "lframe A t u" "A ⊆ sr.ssfp t q ∪ int.fp t p"
    "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p"
  shows "afr q s0 p X u"
proof -
  obtain B where b: "sfresh s0 (sr.ssfp s0 q) B" "lframe (sr.ssfp s0 q ∪ B ∪ X) s0 t"
      "sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ B"
    using assms(1) by (auto simp: afr_def)
  have "lframe (sr.ssfp s0 q ∪ B ∪ X) s0 u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) assms(2)]]) (use b(3) assms(3) in blast)
  then show ?thesis unfolding afr_def using b(1,3) assms(4) by blast
qed

lemma afr_nstep:
  assumes D: "afr q s0 p X t" and fr: "lframe (ptr_span p) t u" and sp: "ptr_span p ⊆ int.fp t p"
    and e: "sr.ssfp u q = sr.ssfp t q"
  shows "nstep q X s0 u"
proof -
  obtain B where b: "sfresh s0 (sr.ssfp s0 q) B" "lframe (sr.ssfp s0 q ∪ B ∪ X) s0 t"
      "sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ B"
    using D by (auto simp: afr_def)
  have "lframe (sr.ssfp s0 q ∪ B ∪ X) s0 u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use b(3) sp in blast)
  then show ?thesis unfolding nstep_def using b(1,3) e by blast
qed

text ‹The A13 copies keep the occurrence vector header (‹okeep›'s ‹odata›).›
lemma ev_copy_back_od:
  assumes r: "sr.simp_rep s q ss" and il: "irep s lp W" and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
  shows "ms_vec_copy' lp (ivp (bp q) IAddTmp) ∙ s ⦃λ_ t. odata t (socc q) = odata s (socc q)⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  let ?a = "ivp (bp q) IAddTmp"
  have ra: "int.rep s ?a (map word_of_int (iget IAddTmp (sb ss)))"
    using solver_rep_ivec_rep[OF rb, of IAddTmp] by simp_all
  have fa: "int.fp s ?a ⊆ sfp s (bp q)" using cfp_sfp[of s "bp q" "CI IAddTmp"] by simp
  have dis: "int.fp s lp ∩ int.fp s ?a = {}" using fa sr.sfp_ssfp[of s q] dl by blast
  have so: "ptr_span (socc q) ⊆ sr.sofp s q" using occ_fp_span[of "socc q" s] occ_fp_sofp[OF r] by blast
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_copy'_spec[OF irep_rep[OF il] ra dis]])
    fix res t
    assume P: "if lp = ?a then res = Result 1 ∧ t = s
      else (res = Result 1 ∧ int.rep t ?a (map word_of_int W) ∧
              int.rep t lp (map word_of_int W) ∧ int.fp t lp = int.fp s lp ∧
              lframe (int.fp s ?a ∪ int.blk t ?a) s t ∧ fresh_in s (int.fp s ?a) (int.blk t ?a)) ∨
           (res = Result 0 ∧ t = s)"
    show "odata t (socc q) = odata s (socc q)"
    proof (cases "lp = ?a ∨ t = s")
      case True then show ?thesis using P by auto
    next
      case False
      then have fr: "lframe (int.fp s ?a ∪ int.blk t ?a) s t" and fi: "fresh_in s (int.fp s ?a) (int.blk t ?a)"
        using P by auto
      have sf: "sfresh s (sfp s (bp q)) (int.blk t ?a)" by (rule sfresh_mono[OF fresh_in_sfresh[OF fi] fa subset_refl])
      have dB: "(sfp s (bp q) ∪ int.blk t ?a) ∩ sr.sofp s q = {}"
        by (rule frame_sfresh_disj[OF sf])
           (use sr.simp_rep_sofp_sfp[OF r] sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in auto)
      have "ptr_span (socc q) ∩ (int.fp s ?a ∪ int.blk t ?a) = {}" using dB so fa by blast
      then show ?thesis using heap_MsOccurrenceVec_C_lframe[OF fr] by simp
    qed
  qed
qed

section ‹The add of one resolvent (A13)›

lemma ev_lframe_w8: "lframe A s t ⟹ ptr_span p ∩ A = {} ⟹ heap_w8 t p = heap_w8 s p"
  by (simp add: lframe_def heaps_agree_def)

text ‹Invariant inside the stack frame of ‹resolvent› (‹p›): ‹s0› is the
  state before the acquire, ‹d› the typing right after it; ‹cp› is the
  ‹consistent› cell, with value ‹cv›.›
definition ainv :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ heap_typ_desc ⇒
    8 word ptr ⇒ sst ⇒ int list ⇒ 8 word ⇒ lifted_globals ⇒ bool" where
  "ainv q inz s0 p d cp ss W cv t ≡ sr.simp_rep t q ss ∧ okeep q inz t ∧ irep t p W ∧
     int.fp t p ∩ sr.ssfp t q = {} ∧ (∀x∈ptr_span p. heap_typing t x = d x) ∧
     (∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y) ∧ ptr_span cp ∩ (sr.ssfp t q ∪ int.fp t p) = {} ∧
     heap_w8 t cp = cv ∧ afr q s0 p (ptr_span cp) t"

lemma ainv_cell:
  assumes A: "ainv q inz s0 p d cp ss W cv t" and rc: "root_ptr_valid (heap_typing s0) cp"
  shows "root_ptr_valid (heap_typing t) cp"
    "∀y∈ptr_span cp. y ∉ sr.ssfp t q ∪ int.fp t p ∧ fst (heap_typing t y) ∧ y ∉ stack_free (heap_typing t)"
proof -
  have ty: "∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y"
    and dj: "ptr_span cp ∩ (sr.ssfp t q ∪ int.fp t p) = {}" using A by (simp_all add: ainv_def)
  show rv: "root_ptr_valid (heap_typing t) cp" by (rule root_ptr_valid_cong[OF rc]) (use ty in simp)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  show "∀y∈ptr_span cp. y ∉ sr.ssfp t q ∪ int.fp t p ∧ fst (heap_typing t y) ∧ y ∉ stack_free (heap_typing t)"
    using ev_root_cell_ok[OF rv nsb] dj by blast
qed

lemma a_init:
  assumes r: "sr.simp_rep s1 q ss" and k: "okeep q inz s1" and dj: "ptr_span p ∩ sr.ssfp s1 q = {}"
    and v: "IS_VALID(MsIntVec_C) s1 p" and ty: "heap_typing s1 = d"
    and st: "ptr_span p ⊆ stack_free (heap_typing s0)" and f0: "lframe (ptr_span p) s0 s1"
    and e0: "sr.ssfp s1 q = sr.ssfp s0 q"
    and tyc: "∀y∈ptr_span cp. heap_typing s1 y = heap_typing s0 y"
    and dc: "ptr_span cp ∩ (sr.ssfp s1 q ∪ ptr_span p) = {}"
  shows "ms_vec_init' p ∙ s1 ⦃λr t. ainv q inz s0 p d cp ss [] (heap_w8 s1 cp) t⦄"
proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_init'_sk[OF sskeep_refl[OF okeep_sdisj[OF k]]]
          ms_vec_init'_spec_ty[OF v]]])
  fix r t assume P: "sskeep q s1 t ∧ heap_typing t = heap_typing s1 ∧ int.rep t p [] ∧ int.blk t p = {} ∧
                     lframe (ptr_span p) s1 t"
  have kt: "sdisj q t" using P sskeep_sdisj by blast
  have tt: "heap_typing t = heap_typing s1" and rp: "int.rep t p []" and bt: "int.blk t p = {}"
    and fr: "lframe (ptr_span p) s1 t" using P by simp_all
  have rt: "sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s1 q"
    by (rule sr.simp_rep_frame[OF r fr]) (use dj in ‹simp add: Int_commute›)
  have ok: "okeep q inz t" by (rule okeep_frame[OF k kt fr]) (use dj socc_ssfp[OF r] in blast)
  have fp: "int.fp t p = ptr_span p" using bt by (simp add: int.fp_def)
  have "afr q s0 p (ptr_span cp) t" unfolding afr_def
  proof (intro exI conjI)
    show "sfresh s0 (sr.ssfp s0 q) (ptr_span p)" using st by (auto simp: sfresh_def)
    show "lframe (sr.ssfp s0 q ∪ ptr_span p ∪ ptr_span cp) s0 t"
      by (rule lframe_mono[OF lframe_trans[OF f0 fr]]) auto
    show "sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ ptr_span p" using rt e0 fp by auto
  qed
  moreover have "heap_w8 t cp = heap_w8 s1 cp" by (rule ev_lframe_w8[OF fr]) (use dc in blast)
  ultimately show "ainv q inz s0 p d cp ss [] (heap_w8 s1 cp) t"
    unfolding ainv_def using rt ok rp fp dj tt ty tyc dc by (simp add: irep_def irange_def)
qed

lemma a_copy_in:
  assumes A: "ainv q inz s0 p d cp ss W cv t" and rc: "root_ptr_valid (heap_typing s0) cp"
  shows "ms_vec_copy' (ivp (bp q) IAddTmp) p ∙ t ⦃λr u.
     (r = Result 1 ∧ ainv q inz s0 p d cp ss (iget IAddTmp (sb ss)) cv u) ∨ (r = Result 0 ∧ u = t)⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "okeep q inz t" and il: "irep t p W" and dl: "int.fp t p ∩ sr.ssfp t q = {}"
    and ty: "∀x∈ptr_span p. heap_typing t x = d x" and tyc: "∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y"
    and cv: "heap_w8 t cp = cv" and D: "afr q s0 p (ptr_span cp) t"
    using A by (simp_all add: ainv_def)
  note C = ainv_cell[OF A rc]
  have X: "∀x∈ptr_span p. fst (heap_typing t x)" using int.rep_typed[OF irep_rep[OF il]] by (auto simp: int.fp_def)
  have dX: "ptr_span p ∩ int.blk t p = {}" by (rule int.rep_disj[OF irep_rep[OF il]])
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF
             ms_vec_copy'_sk[OF sskeep_refl[OF okeep_sdisj[OF k]], of "ivp (bp q) IAddTmp" p]
             ms_vec_copy'_ty[OF irep_rep[OF il] X dX]] ev_copy_in[OF r il dl]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res u)
    note P = 1
    show ?case
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      then have ru: "sr.simp_rep u q ss" and e: "sr.ssfp u q = sr.ssfp t q" and iu: "irep u p (iget IAddTmp (sb ss))"
        and du: "int.fp u p ∩ sr.ssfp u q = {}" and fr: "lframe (int.fp t p ∪ int.blk u p) t u"
        and fi: "fresh_in t (int.fp t p) (int.blk u p)" and te: "tyeq (ptr_span p) t u"
        using P by auto
      have kt: "sdisj q u" using P sskeep_sdisj by blast
      have dA: "(int.fp t p ∪ int.blk u p) ∩ sr.ssfp t q = {}"
        using dl fi sr.simp_rep_typed[OF r] by (fastforce simp: fresh_in_def)
      have ok: "okeep q inz u" by (rule okeep_frame[OF k kt fr]) (use dA socc_ssfp[OF r] in blast)
      have cB: "ptr_span cp ∩ (int.fp t p ∪ int.blk u p) = {}" using C(2) fi by (fastforce simp: fresh_in_def)
      have fpu: "int.fp u p ⊆ int.fp t p ∪ int.blk u p" by (auto simp: int.fp_def)
      have tyu: "∀x∈ptr_span p. heap_typing u x = d x" using te ty by (simp add: tyeq_def)
      have tycu: "∀y∈ptr_span cp. heap_typing u y = heap_typing s0 y"
      proof
        fix y assume y: "y ∈ ptr_span cp"
        then have "y ∉ int.fp t p ∪ int.blk u p" using cB by blast
        then show "heap_typing u y = heap_typing s0 y" using lframe_typing_out[OF fr] tyc y by simp
      qed
      have cvu: "heap_w8 u cp = cv" using cv ev_lframe_w8[OF fr] cB by simp
      have dcu: "ptr_span cp ∩ (sr.ssfp u q ∪ int.fp u p) = {}" using C(2) cB e fpu by blast
      have sf: "sfresh t (sr.ssfp t q ∪ int.fp t p) (int.blk u p)"
        by (rule sfresh_mono[OF fresh_in_sfresh[OF fi]]) auto
      have Du: "afr q s0 p (ptr_span cp) u"
        by (rule afr_step[OF D sf _ _ _ C(2), where X'="{}"]) (use fr e fpu in ‹auto elim: lframe_mono›)
      show ?thesis unfolding ainv_def using True ru ok iu du tyu tycu dcu cvu Du by simp
    qed
  qed
qed

lemma a_add:
  fixes inz :: lifted_globals
  assumes A: "ainv q inz s0 p d cp ss C cv t" and rc: "root_ptr_valid (heap_typing s0) cp"
    and OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and w: "simp_wf_full H Gs R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and l0: "lrn (sb ss) = []" and rp: "root_ptr_valid d p"
  shows "ms_simp_add_clause' q p cp ∙ t ⦃λr u. ∃ss' W cv'. ainv q inz s0 p d cp ss' W cv' u ∧
     ((r = Result 1 ∧ simp_wf_full H (Gs @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (cv' ≠ 0 ⟷ ok (sb ss'))) ∨ r = Result 0)⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "okeep q inz t" and il: "irep t p C" and dl: "int.fp t p ∩ sr.ssfp t q = {}"
    and ty: "∀x∈ptr_span p. heap_typing t x = d x" and tyc: "∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y"
    and D: "afr q s0 p (ptr_span cp) t" and dcp: "ptr_span cp ∩ (sr.ssfp t q ∪ int.fp t p) = {}"
    using A by (simp_all add: ainv_def)
  note C = ainv_cell[OF A rc]
  have sd: "sdisj q t" by (rule okeep_sdisj[OF k])
  have ls: "lsep t (bp q) p" using dl int_blk_not_stack[OF irep_rep[OF il]] sr.sfp_ssfp[of t q] by (auto simp: lsep_def)
  have dlo: "int.fp t p ∩ sr.sofp t q = {}" using dl sr.sofp_ssfp[of t q] by blast
  have rpt: "root_ptr_valid (heap_typing t) p" by (rule root_ptr_valid_cong[OF rp]) (use ty in simp)
  have so: "ptr_span (socc q) ⊆ sr.ssfp t q" by (rule socc_ssfp[OF r])
  have lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r" and
    lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)" by (simp_all add: l0)
  note ADD = ms_simp_add_clause'_full_lpk[OF r sd ed w d0 nrc lent lel il ls dlo C(1) dcp]
  note KH = OH[unfolded ocp_hyp_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
               THEN conjunct2, rule_format, OF k, of cp p]
  have KH': "ms_simp_add_clause' q p cp ∙ t ?⦃λ_ u. okeep q inz u⦄" by (rule KH) (use dcp dl so in blast)+
  note F = runs_to_partial_runs_to_fuse[OF KH' ADD]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res u)
    have ku: "okeep q inz u" and tyP: "∀x∈ptr_span p. heap_typing u x = heap_typing t x"
      and du: "int.fp u p ∩ sr.ssfp u q = {}" and st: "sastep q p (ptr_span cp) t u"
      and tycu0: "∀y∈ptr_span cp. heap_typing u y = heap_typing t y" using 1 by (simp_all add: lpk_def)
    obtain W where iu: "irep u p W" using 1 by blast
    obtain B where b: "sfresh t (sr.ssfp t q ∪ int.fp t p) B" "lframe (sr.ssfp t q ∪ int.fp t p ∪ B ∪ ptr_span cp) t u"
        "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ B"
      using st by (auto simp: sastep_def)
    have Du: "afr q s0 p (ptr_span cp) u" by (rule afr_step[OF D b(1) b(2) b(3) subset_refl C(2)])
    have dcu: "ptr_span cp ∩ (sr.ssfp u q ∪ int.fp u p) = {}" by (rule sastep_avoid[OF st C(2)])
    have tyu: "∀x∈ptr_span p. heap_typing u x = d x" using tyP ty by simp
    have tycu: "∀y∈ptr_span cp. heap_typing u y = heap_typing s0 y" using tycu0 tyc by simp
    have AI: "ainv q inz s0 p d cp ss' W (heap_w8 u cp) u" if "sr.simp_rep u q ss'" for ss'
      unfolding ainv_def using that ku iu du tyu tycu dcu Du by simp
    show ?case
    proof (cases "res = Result 1")
      case True
      then obtain ss' where s': "sr.simp_rep u q ss'" "simp_wf_full H (Gs @ [C]) R X Z ss'" "tlim (sb ss') = []"
          "s_use_rcheck ss' = s_use_rcheck ss" "sacfr ss ss'" "s_bwd_assigns ss' = s_bwd_assigns ss" "sacoc C ss ss'" "s_use_simp ss' = s_use_simp ss"
          "heap_w8 u cp ≠ 0 ⟷ ok (sb ss')" "sakeep ss ss'"
        using 1 by auto
      show ?thesis using AI[OF s'(1)] s' True by blast
    next
      case False
      then have "sr.SDead u q" using 1 by auto
      then obtain ss' where "sr.simp_rep u q ss'" by (auto simp: sr.SDead_def)
      then show ?thesis using AI 1 False by blast
    qed
  qed
qed

lemma a_copy_back:
  assumes A: "ainv q inz s0 p d cp ss W cv t" and rc: "root_ptr_valid (heap_typing s0) cp"
  shows "ms_vec_copy' p (ivp (bp q) IAddTmp) ∙ t ⦃λr u.
     (r = Result 1 ∧ ainv q inz s0 p d cp (ss⦇sb := iupd IAddTmp (λ_. W) (sb ss)⦈) W cv u) ∨ (r = Result 0 ∧ u = t)⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "okeep q inz t" and il: "irep t p W" and dl: "int.fp t p ∩ sr.ssfp t q = {}"
    and ty: "∀x∈ptr_span p. heap_typing t x = d x" and tyc: "∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y"
    and cv: "heap_w8 t cp = cv" and D: "afr q s0 p (ptr_span cp) t"
    using A by (simp_all add: ainv_def)
  note C = ainv_cell[OF A rc]
  have X: "∀x∈ptr_span p. fst (heap_typing t x)" using int.rep_typed[OF irep_rep[OF il]] by (auto simp: int.fp_def)
  have dX: "ptr_span p ∩ int.blk t p = {}" by (rule int.rep_disj[OF irep_rep[OF il]])
  have sd: "sdisj q t" by (rule okeep_sdisj[OF k])
  have ds: "int.fp t p ∩ stack_free (heap_typing t) = {}" by (rule int_blk_not_stack[OF irep_rep[OF il]])
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_of_runs_to[OF ev_copy_back_od[OF r il dl]]
             ev_copy_back[OF r sskeep_refl[OF sd] il dl]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res u)
    show ?case
    proof (cases "res = Result 1")
      case False then show ?thesis using 1 by auto
    next
      case True
      then have ru: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. W) (sb ss)⦈)" and ss: "simp_step q t u"
        and iu: "irep u p W" and fe: "int.fp u p = int.fp t p" and du: "int.fp u p ∩ sr.ssfp u q = {}"
        and od: "odata u (socc q) = odata t (socc q)" and kk: "sskeep q t u"
        using 1 by auto
      have ok: "okeep q inz u" using k od sskeep_sdisj[OF kk] by (simp add: okeep_def)
      obtain B where b: "sfresh t (sr.ssfp t q) B" "lframe (sr.ssfp t q ∪ B) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ B"
        using ss by (auto simp: simp_step_def)
      have cB: "ptr_span cp ∩ (sr.ssfp t q ∪ B) = {}" using C(2) b(1) by (fastforce simp: sfresh_def)
      have pB: "ptr_span p ∩ (sr.ssfp t q ∪ B) = {}" using X dl ds b(1) by (fastforce simp: sfresh_def int.fp_def)
      have tyu: "∀x∈ptr_span p. heap_typing u x = d x"
      proof
        fix x assume x: "x ∈ ptr_span p"
        then have "x ∉ sr.ssfp t q ∪ B" using pB by blast
        then show "heap_typing u x = d x" using lframe_typing_out[OF b(2)] ty x by simp
      qed
      have tycu: "∀y∈ptr_span cp. heap_typing u y = heap_typing s0 y"
      proof
        fix y assume y: "y ∈ ptr_span cp"
        then have "y ∉ sr.ssfp t q ∪ B" using cB by blast
        then show "heap_typing u y = heap_typing s0 y" using lframe_typing_out[OF b(2)] tyc y by simp
      qed
      have cvu: "heap_w8 u cp = cv" using cv ev_lframe_w8[OF b(2)] cB by simp
      have dcu: "ptr_span cp ∩ (sr.ssfp u q ∪ int.fp u p) = {}" using C(2) cB b(3) fe by blast
      have sf: "sfresh t (sr.ssfp t q ∪ int.fp t p) B" by (rule sfresh_mono[OF b(1)]) auto
      have Du: "afr q s0 p (ptr_span cp) u"
        by (rule afr_step[OF D sf _ _ _ C(2), where X'="{}"]) (use b fe in ‹auto elim: lframe_mono›)
      show ?thesis unfolding ainv_def using True ru ok iu du tyu tycu dcu cvu Du by simp
    qed
  qed
qed

lemma a_clear:
  assumes A: "ainv q inz s0 p d cp ss W cv t"
  shows "ms_vec_clear' p 1 ∙ t ⦃λr u. ainv q inz s0 p d cp ss [] cv u⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "okeep q inz t" and il: "irep t p W" and dl: "int.fp t p ∩ sr.ssfp t q = {}"
    and ty: "∀x∈ptr_span p. heap_typing t x = d x" and tyc: "∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y"
    and cv: "heap_w8 t cp = cv" and D: "afr q s0 p (ptr_span cp) t"
    and dcp: "ptr_span cp ∩ (sr.ssfp t q ∪ int.fp t p) = {}"
    using A by (simp_all add: ainv_def)
  have rep: "int.rep t p (map word_of_int W)" by (rule irep_rep[OF il])
  have dX: "ptr_span p ∩ int.blk t p = {}" by (rule int.rep_disj[OF rep])
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_clear'_sk[OF sskeep_refl[OF okeep_sdisj[OF k]]] ms_vec_clear'_spec_ty[OF rep dX]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res u)
    have ru: "int.rep u p []" and bu: "int.blk u p = {}" and fr: "lframe (int.fp t p) t u"
      and te: "tyeq (ptr_span p) t u" and kk: "sskeep q t u" using 1 by simp_all
    have rt: "sr.simp_rep u q ss ∧ sr.ssfp u q = sr.ssfp t q"
      by (rule sr.simp_rep_frame[OF r fr]) (use dl in ‹simp add: Int_commute›)
    have ok: "okeep q inz u" by (rule okeep_frame[OF k sskeep_sdisj[OF kk] fr]) (use dl socc_ssfp[OF r] in blast)
    have fu: "int.fp u p = ptr_span p" using bu by (simp add: int.fp_def)
    have pt: "ptr_span p ⊆ int.fp t p" by (simp add: int.fp_def)
    have tyu: "∀x∈ptr_span p. heap_typing u x = d x" using te ty by (simp add: tyeq_def)
    have tycu: "∀y∈ptr_span cp. heap_typing u y = heap_typing s0 y"
    proof
      fix y assume y: "y ∈ ptr_span cp"
      then have "y ∉ int.fp t p" using dcp by blast
      then show "heap_typing u y = heap_typing s0 y" using lframe_typing_out[OF fr] tyc y by simp
    qed
    have cvu: "heap_w8 u cp = cv" using cv ev_lframe_w8[OF fr] dcp by blast
    have Du: "afr q s0 p (ptr_span cp) u" by (rule afr_same[OF D fr]) (use rt fu pt in auto)
    show ?case unfolding ainv_def using rt ok ru fu dl tyu tycu dcp cvu Du pt
      by (auto simp: irep_def irange_def)
  qed
qed

lemma a_release:
  assumes A: "ainv q inz s p d cp ss W cv u"
    and al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)" and sd: "sdisj q s"
  defines "u' ≡ heap_MsIntVec_C.stack_ptr_release 1 p u"
  shows "root_ptr_valid (heap_typing u) p ∧ okeep q inz u' ∧ sr.simp_rep u' q ss ∧ nstep q (ptr_span cp) s u' ∧
         (∀y∈ptr_span cp. heap_typing u' y = heap_typing s y) ∧ heap_w8 u' cp = cv"
proof -
  have r: "sr.simp_rep u q ss" and k: "okeep q inz u" and dj: "int.fp u p ∩ sr.ssfp u q = {}"
    and ty: "∀x∈ptr_span p. heap_typing u x = d x" and tyc: "∀y∈ptr_span cp. heap_typing u y = heap_typing s y"
    and cv: "heap_w8 u cp = cv" and D: "afr q s p (ptr_span cp) u"
    and dcp: "ptr_span cp ∩ (sr.ssfp u q ∪ int.fp u p) = {}"
    using A by (simp_all add: ainv_def)
  note f = hb_stack_alloc_facts[OF al]
  have rv: "root_ptr_valid (heap_typing u) p" by (rule hb_root_ptr_valid_cong[OF f(3)]) (use ty in simp)
  have stk: "stk s p" using f(2,4) by (simp add: stk_def)
  have fr: "lframe (ptr_span p) u u'" unfolding u'_def by (rule ivec_stack_release_local[OF stk rv])
  have dp: "ptr_span p ∩ sr.ssfp u q = {}" using dj by (auto simp: int.fp_def)
  have rt: "sr.simp_rep u' q ss ∧ sr.ssfp u' q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr dp])
  have kt: "sdisj q u'" unfolding u'_def
    by (rule sdisj_release[OF okeep_sdisj[OF k] sd al]) (simp_all add: heap_MsIntVec_C.stack_ptr_release_def fold_keep)
  have ok: "okeep q inz u'" by (rule okeep_frame[OF k kt fr]) (use dp socc_ssfp[OF r] in blast)
  have ns: "nstep q (ptr_span cp) s u'" by (rule afr_nstep[OF D fr _ conjunct2[OF rt]]) (simp add: int.fp_def)
  have cp: "ptr_span cp ∩ ptr_span p = {}" using dcp by (auto simp: int.fp_def)
  have tycu: "∀y∈ptr_span cp. heap_typing u' y = heap_typing s y"
  proof
    fix y assume y: "y ∈ ptr_span cp"
    then have "y ∉ ptr_span p" using cp by blast
    then show "heap_typing u' y = heap_typing s y" using lframe_typing_out[OF fr] tyc y by simp
  qed
  have cvu: "heap_w8 u' cp = cv" using cv ev_lframe_w8[OF fr] cp by blast
  show ?thesis using rv ok rt ns tycu cvu by simp
qed

lemma iupd_addtmp_post[simp]:
  "simp_wf_full H F R X Z (ss⦇sb := iupd IAddTmp f (sb ss)⦈) = simp_wf_full H F R X Z ss"
  "sacfr ss0 (ss⦇sb := iupd IAddTmp f (sb ss)⦈) = sacfr ss0 ss"
  "sacoc C ss0 (ss⦇sb := iupd IAddTmp f (sb ss)⦈) = sacoc C ss0 ss"
  "tlim (iupd IAddTmp f cs) = tlim cs" "ok (iupd IAddTmp f cs) = ok cs"
  "sacfr ss0 (ss⦇sb := addtmp_update g (sb ss)⦈) = sacfr ss0 ss"
  "sacoc C ss0 (ss⦇sb := addtmp_update g (sb ss)⦈) = sacoc C ss0 ss"
  "sakeep ss0 (ss⦇sb := iupd IAddTmp f (sb ss)⦈) = sakeep ss0 ss"
  "sakeep ss0 (ss⦇sb := addtmp_update g (sb ss)⦈) = sakeep ss0 ss"
  by (simp_all add: sacfr_def sacoc_def sakeep_def sabf_def slive_def clits_def cl_def)

text ‹The add of one resolvent (‹ev_add›, C lines 712-719): the merge result
  in ‹add_tmp› is copied to the stack vector ‹resolvent›, added, and copied
  back.  Outcomes: the add happened (‹Result ()› if the state stays
  consistent, ‹Exn (Inr ())› if it became inconsistent; ‹*consistent› reports
  which), or a failure (‹Exn (Inl (Inr ()))›, some simplifier state).›
theorem ev_add_spec:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and k: "okeep q inz s"
    and w: "simp_wf_full H Gs R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and l0: "lrn (sb ss) = []"
    and rc: "root_ptr_valid (heap_typing s) cp" and dc: "ptr_span cp ∩ sr.ssfp s q = {}"
  shows "ev_add q (bp q) cp ∙ s ⦃λres t. okeep q inz t ∧ nstep q (ptr_span cp) s t ∧
     (∀y∈ptr_span cp. heap_typing t y = heap_typing s y) ∧ (∃ss'. sr.simp_rep t q ss' ∧
       (res = Exn (Inl (Inr ())) ∨
        ((res = Result () ∨ res = Exn (Inr ())) ∧ simp_wf_full H (Gs @ [iget IAddTmp (sb ss)]) R X Z ss' ∧
         tlim (sb ss') = [] ∧ s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc (iget IAddTmp (sb ss)) ss ss' ∧
         s_use_simp ss' = s_use_simp ss ∧ (heap_w8 t cp ≠ 0 ⟷ ok (sb ss')) ∧ (res = Result () ⟷ ok (sb ss')))))⦄"
  unfolding ev_add_def
  apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d p vs
  proof -
    have al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)" using PA by simp
    let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs p d s"
    let ?C = "iget IAddTmp (sb ss)"
    note f = hb_stack_alloc_facts[OF al]
    note a = ivec_stack_acquire[OF al, of vs]
    have v1: "IS_VALID(MsIntVec_C) ?s1 p" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
    have dps: "ptr_span p ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] f(2) by blast
    have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
      by (rule sr.simp_rep_frame[OF r conjunct1[OF a]]) (use dps in ‹simp add: Int_commute›)
    have sd: "sdisj q s" by (rule okeep_sdisj[OF k])
    have k1: "okeep q inz ?s1"
      by (rule okeep_frame[OF k sskeep_sdisj[OF sk_acq_MsIntVec_C[OF sskeep_refl[OF sd] al]] conjunct1[OF a]])
         (use dps socc_ssfp[OF r] in blast)
    have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have cpp: "ptr_span cp ∩ ptr_span p = {}" using root_valid_not_stack_free[OF rc nsb] f(2) by blast
    have tyc1: "∀y∈ptr_span cp. heap_typing ?s1 y = heap_typing s y"
    proof
      fix y assume y: "y ∈ ptr_span cp"
      then have "y ∉ ptr_span p" using cpp by blast
      then show "heap_typing ?s1 y = heap_typing s y" using lframe_typing_out[OF conjunct1[OF a]] by simp
    qed
    have dc1: "ptr_span cp ∩ (sr.ssfp ?s1 q ∪ ptr_span p) = {}" using dc cpp r1 by blast
    have D0: "ms_vec_init' p ∙ ?s1 ⦃λr t. ainv q inz s p d cp ss [] (heap_w8 ?s1 cp) t⦄"
      by (rule a_init[OF conjunct1[OF r1] k1 _ v1]) (use dps r1 a f(2) tyc1 dc1 in simp_all)
    have rp: "root_ptr_valid d p" by (rule f(3))
    have eq: "ivp (bp q) IAddTmp = PTR(MsIntVec_C) &(bp q→[''add_tmp_C''])" by simp
    have CI: "ms_vec_copy' (PTR(MsIntVec_C) &(bp q→[''add_tmp_C''])) p ∙ t ⦃Q⦄"
      if "ainv q inz s p d cp ss0 W cv t" "⋀u. ainv q inz s p d cp ss0 (iget IAddTmp (sb ss0)) cv u ⟹ Q (Result 1) u"
         "Q (Result 0) t" for t ss0 W cv Q
      by (rule runs_to_weaken[OF a_copy_in[OF that(1) rc, unfolded eq]]) (use that(2,3) in blast)
    have CB: "ms_vec_copy' p (PTR(MsIntVec_C) &(bp q→[''add_tmp_C''])) ∙ t ⦃Q⦄"
      if "ainv q inz s p d cp ss0 W cv t"
         "⋀u. ainv q inz s p d cp (ss0⦇sb := iupd IAddTmp (λ_. W) (sb ss0)⦈) W cv u ⟹ Q (Result 1) u"
         "Q (Result 0) t" for t ss0 W cv Q
      by (rule runs_to_weaken[OF a_copy_back[OF that(1) rc, unfolded eq]]) (use that(2,3) in blast)
    have CL: "ms_vec_clear' p 1 ∙ t ⦃Q⦄"
      if "ainv q inz s p d cp ss0 W cv t" "⋀r u. ainv q inz s p d cp ss0 [] cv u ⟹ Q r u" for t ss0 W cv Q
      by (rule runs_to_weaken[OF a_clear[OF that(1)]]) (use that(2) in blast)
    have AD: "ms_simp_add_clause' q p cp ∙ t ⦃Q⦄"
      if "ainv q inz s p d cp ss ?C cv t"
        "⋀u ss' W cv'. ainv q inz s p d cp ss' W cv' u ⟹ simp_wf_full H (Gs @ [?C]) R X Z ss' ⟹
            tlim (sb ss') = [] ⟹ s_use_rcheck ss' = s_use_rcheck ss ⟹ sacfr ss ss' ⟹ sakeep ss ss' ⟹ s_bwd_assigns ss' = s_bwd_assigns ss ⟹ sacoc ?C ss ss' ⟹
            s_use_simp ss' = s_use_simp ss ⟹ (cv' ≠ 0 ⟷ ok (sb ss')) ⟹ Q (Result 1) u"
        "⋀u ss' W cv'. ainv q inz s p d cp ss' W cv' u ⟹ Q (Result 0) u" for t cv Q
      by (rule runs_to_weaken[OF a_add[OF that(1) rc OH ed w d0 nrc l0 rp]]) (use that(2,3) in blast)
    have REL: "root_ptr_valid (heap_typing u) p ∧ okeep q inz (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
        sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 p u) q ss0 ∧
        nstep q (ptr_span cp) s (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
        (∀y∈ptr_span cp. heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p u) y = heap_typing s y) ∧
        heap_w8 (heap_MsIntVec_C.stack_ptr_release 1 p u) cp = cv"
      if "ainv q inz s p d cp ss0 W cv u" for u ss0 W cv by (rule a_release[OF that al sd])
    have VC: "IS_VALID(8 word) u cp" if "ainv q inz s p d cp ss0 W cv u" for u ss0 W cv
      using core.root_ptr_valid_ptr_valid[OF ainv_cell(1)[OF that rc]] .
    have HV: "heap_w8 u cp = cv" if "ainv q inz s p d cp ss0 W cv u" for u ss0 W cv
      using that by (simp add: ainv_def)
    have FIN: "∃ss'. sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 p u) q ss' ∧
       (res = Exn (Inl (Inr ())) ∨
        ((res = Result () ∨ res = Exn (Inr ())) ∧ simp_wf_full H (Gs @ [?C]) R X Z ss' ∧
         tlim (sb ss') = [] ∧ s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc ?C ss ss' ∧
         s_use_simp ss' = s_use_simp ss ∧ (heap_w8 (heap_MsIntVec_C.stack_ptr_release 1 p u) cp ≠ 0 ⟷ ok (sb ss')) ∧
         (res = Result () ⟷ ok (sb ss'))))"
      if A: "ainv q inz s p d cp (ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈) W' cv u"
        and P: "simp_wf_full H (Gs @ [?C]) R X Z ss1" "tlim (sb ss1) = []" "s_use_rcheck ss1 = s_use_rcheck ss"
          "sacfr ss ss1" "s_bwd_assigns ss1 = s_bwd_assigns ss" "sacoc ?C ss ss1" "s_use_simp ss1 = s_use_simp ss" "(cv ≠ 0) = ok (sb ss1)" "sakeep ss ss1"
        and B: "(res = Result () ∧ heap_w8 u cp ≠ 0) ∨ (res = Exn (Inr ()) ∧ heap_w8 u cp = 0)"
      for u ss1 W W' cv res
    proof -
      note R = REL[OF A]
      have h: "heap_w8 (heap_MsIntVec_C.stack_ptr_release 1 p u) cp = heap_w8 u cp" using R HV[OF A] by simp
      show ?thesis
        apply (rule exI[of _ "ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈"])
        using R P B h HV[OF A] by auto
    qed
    note FIN' = FIN[unfolded One_nat_def]
    note REL' = REL[unfolded One_nat_def]
    have FIN4: "∃ss'. sr.simp_rep (heap_MsIntVec_C.stack_ptr_release (Suc 0) p u) q ss' ∧
         simp_wf_full H (Gs @ [addtmp (sb ss)]) R X Z ss' ∧ tlim (sb ss') = [] ∧ s_use_rcheck ss' = s_use_rcheck ss ∧
         sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc (addtmp (sb ss)) ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (heap_w8 (heap_MsIntVec_C.stack_ptr_release (Suc 0) p u) cp ≠ 0) = ok (sb ss') ∧ Qb (ok (sb ss'))"
      if A: "ainv q inz s p d cp (ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈) W' cv u"
        and P: "simp_wf_full H (Gs @ [addtmp (sb ss)]) R X Z ss1" "tlim (sb ss1) = []" "s_use_rcheck ss1 = s_use_rcheck ss"
          "sacfr ss ss1" "s_bwd_assigns ss1 = s_bwd_assigns ss" "sacoc (addtmp (sb ss)) ss ss1" "s_use_simp ss1 = s_use_simp ss" "(cv ≠ 0) = ok (sb ss1)" "sakeep ss ss1"
        and B: "Qb (heap_w8 u cp ≠ 0)"
      for u ss1 W W' cv Qb
    proof -
      note R = REL'[OF A]
      have h: "heap_w8 (heap_MsIntVec_C.stack_ptr_release (Suc 0) p u) cp = heap_w8 u cp" using R HV[OF A] by simp
      have o: "ok (sb (ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈)) = (heap_w8 u cp ≠ 0)" using P(8) HV[OF A] by simp
      show ?thesis
        apply (rule exI[of _ "ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈"])
        apply (intro conjI)
        using R P h o B by simp_all
    qed
    show ?thesis
      supply D0[unfolded One_nat_def, THEN runs_to_weaken, runs_to_vcg] CI[runs_to_vcg] CB[runs_to_vcg]
             CL[runs_to_vcg] AD[runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹assumption?›)
      apply (all ‹(rule VC, assumption)?›)
      apply (all ‹(rule REL'[THEN conjunct1], assumption)?›)
      apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct1], assumption)?›)
      apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1], assumption)?›)
      apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, THEN bspec], assumption, assumption)?›)
      apply (all ‹(frule REL', simp; fail)?›)
      apply (all ‹(rule FIN'; (assumption | simp))?›)
      apply (all ‹(frule REL', elim conjE, rule exI, assumption)?›)
      apply (all ‹(rule FIN4; (assumption | simp))?›)
      done
  qed
  done


section ‹Merge results up to literal multisets›

text ‹The merge of two clauses depends on their literal sets only (up to set
  equality of the result): the arena slots of the positive/negative clauses
  keep their literal multisets across the resolvent adds (‹sacoc›).›
lemma merge_mset_cong:
  assumes d: "distinct (map lit_var ps)" "distinct (map lit_var qs)"
    and ok: "∀x∈set ps. lit_ok x" "∀x∈set qs. lit_ok x"
    and mp: "mset ps' = mset ps" and mq: "mset qs' = mset qs"
  shows "(merge v ps' qs' = None) = (merge v ps qs = None)"
    "merge v ps' qs' = Some r' ⟹ merge v ps qs = Some r ⟹ set r' = set r"
    "merge v ps' qs' = Some r' ⟹ ∃r. merge v ps qs = Some r ∧ set r' = set r"
proof -
  have sp: "set ps' = set ps" and sq: "set qs' = set qs" using mp mq by (metis set_mset_mset)+
  have d': "distinct (map lit_var ps')" "distinct (map lit_var qs')"
    using d mp mq by (metis mset_eq_imp_distinct_iff mset_map)+
  have ok': "∀x∈set ps'. lit_ok x" "∀x∈set qs'. lit_ok x" using ok sp sq by simp_all
  have rs: "Simp_Model.rset v ps' qs' = Simp_Model.rset v ps qs" by (simp add: Simp_Model.rset_def sp sq)
  note M = merge_props[OF d ok] and M' = merge_props[OF d' ok']
  show N: "(merge v ps' qs' = None) = (merge v ps qs = None)" using M(1) M'(1) rs by simp
  show "merge v ps' qs' = Some r' ⟹ merge v ps qs = Some r ⟹ set r' = set r" using M(2) M'(2) rs by simp
  show "merge v ps' qs' = Some r' ⟹ ∃r. merge v ps qs = Some r ∧ set r' = set r"
    using N M(2) M'(2) rs by (cases "merge v ps qs") auto
qed


section ‹Backward subsumption with the queue precondition›

text ‹Like ‹bsub_hyp› (Simp_Elim0), with Simp_Subsume's precondition that the
  dummy unit is not queued (‹qnt› of Simp_Inv2, spelled out here because
  Simp_Inv2 is not an ancestor), kept in the result.  The elimination carries
  it from its own precondition: removals and records leave ‹s_queue› and
  ‹s_tmpunit› unchanged, and an add appends at most a fresh reference
  (‹sacfr›), which is not ‹s_tmpunit› (an arena reference while
  simplification is on, SAddClause_Full2.tmpunit_aref).›
definition bsub_hyp2 :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "bsub_hyp2 q H F X Z ⟷ (∀s ss (inz::lifted_globals) R outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wf_full H F R X Z ss ⟶ s_use_simp ss ⟶
     s_tmpunit ss ∉ set (s_queue ss) ⟶
     lrn (sb ss) = [] ⟶ tlim (sb ss) = [] ⟶ 0 ≤ s_bwd_assigns ss ⟶ nat (s_bwd_assigns ss) ≤ length (trail (sb ss)) ⟶
     IS_VALID(8 word) s outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_backward_subsumption' q outp ∙ s ⦃λres t. sdisj q t ∧ nstep q (ptr_span outp) s t ∧
       (∀y∈ptr_span outp. heap_typing t y = heap_typing s y) ∧
       ((res = Result 1 ∧ IS_VALID(8 word) t outp ∧
          (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z ss' ∧ lrn (sb ss') = [] ∧
             s_tmpunit ss' ∉ set (s_queue ss') ∧
             s_ecl ss' = s_ecl ss ∧ s_elim ss' = s_elim ss ∧ s_frozen ss' = s_frozen ss ∧
             (heap_w8 t outp = 0 ⟶ ¬ satisfiable F))) ∨
        (res = Result 0 ∧ Dead t (bp q)))⦄)"

text ‹The queue facts across one add (‹sacfr›).›
lemma sacfr_tmpunit:
  assumes "sacfr ss ss'" "s_tmpunit ss ∉ set (s_queue ss)" "s_use_simp ss ⟹ s_tmpunit ss ∈ arefs (ar (sb ss))"
  shows "s_tmpunit ss' ∉ set (s_queue ss')"
  using assms by (auto simp: sacfr_def)

end
