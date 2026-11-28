(* SIMP_PLAN WP4 class (c), SMaintain2: ms_solver_simplify in the simp phase
   with simplification on, from simp_wf_occ to simp_wf_occ.

   - the collection hypothesis cg_hyp of SMaintain is discharged by SGC4's
     ms_solver_check_garbage'_wf;
   - propagation at the root keeps simp_wf_occ (same formula F): the new
     root units are entailed by the current formula scur (the AINV route of
     SAddClause, with scur as the formula), the clause part of scur is
     unchanged up to literal order;
   - removing satisfied learnts keeps simp_wf_occ (the view is unchanged);
   - a root conflict makes F unsatisfiable (unsat_level0_conflict);
   - rebuild_order_heap and the simpDB updates keep simp_wf_occ.

   Hypotheses: lent (learnt clauses entailed by scur and free of eliminated
   variables; lent_nil: holds when there are no learnts, the simp phase of
   F-S3), the simp-phase configuration remove_satisfied = false, the root
   level, and spg_xf: propagation keeps the arena's extra-field flag (true of
   the C code, not recorded by SPropagate's cframe; see the open items). *)
theory SMaintain2
  imports SMaintain SGC4
begin

section ‹Hypotheses›

text ‹Learnt clauses are entailed by the current formula and avoid
  eliminated variables (the hypotheses ‹lent›/‹lel› of SAddClause's
  ‹simp_add_base_step›).›
definition lent :: "sst ⇒ bool" where
  "lent S ⟷ (∀r∈set (lrn (sb S)). scur S ⊨c clits (sb S) r) ∧
             (∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S))"

lemma lent_nil: "lrn (sb S) = [] ⟹ lent S"
  by (simp add: lent_def)

text ‹Propagation keeps the arena's extra-field flag.›
definition spg_xf :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "spg_xf H R X Z ⟷ (∀cs c1 cr. spg_post H R X Z cs c1 cr ⟶ a_xfield (ar c1) = a_xfield (ar cs))"

lemma spg_xf_holds: "spg_xf H R X Z"
  unfolding spg_xf_def using spg_post_frame(6) by blast

section ‹The view under ‹SW5› (copies of SAddClause's ‹swf_live_SD›/‹scur_SD›)›

lemma slive_SW5:
  assumes "SW5 R X Z (sb S)"
  shows "slive S r ⟷ r ∈ set (cls (sb S)) ∧ r ∉ R"
proof -
  have Ra0: "∀r∈R. r ∈ arefs (ar (sb S)) ∧ ¬ alive (ar (sb S)) r" using assms unfolding SW5_def by (elim conjE) assumption
  show ?thesis using Ra0 SW5_alive_cls[OF assms, of r] by (auto simp: slive_def)
qed

lemma scur_SD_m2:
  assumes "SW5 R X Z (sb S)"
  shows "scur S = orig (α (SD R (sb S))) @ units (root (α (SD R (sb S))))"
proof -
  have "filter (slive S) (cls (sb S)) = cls (SD R (sb S))"
    unfolding drop_refs_simps by (rule filter_cong[OF refl]) (simp add: slive_SW5[OF assms])
  then show ?thesis by (simp add: scur_def α_def rootlen_def)
qed

lemma AINV_scur:
  assumes wf: "swf H R X Z (sb S)" and okS: "ok (sb S)"
    and le: "∀r∈set (lrn (sb S)). scur S ⊨c clits (sb S) r"
  shows "AINV (scur S) (SD R (sb S))"
proof -
  note V = wfcD[OF swf_wfcD[OF wf]]
  have "solver_inv (scur S) (α (SD R (sb S)))"
    unfolding solver_inv_def
  proof (intro conjI allI)
    show "models σ (scur S) ⟷ models σ (orig (α (SD R (sb S)))) ∧ extends σ (root (α (SD R (sb S))))" for σ
      by (simp add: scur_SD_m2[OF swfD(6)[OF wf]])
    show "∀C∈set (learnt (α (SD R (sb S)))). scur S ⊨c C" using le by (auto simp: α_def)
    show "prefix (root (α (SD R (sb S)))) (trl (α (SD R (sb S))))" by (simp add: α_def take_is_prefix)
    show "trail_consistent (trl (α (SD R (sb S))))" by (rule alpha_trail_consistent[OF V(2)])
  qed
  then show ?thesis using okS by (simp add: AINV_def ainv_def)
qed

lemma clause_ok_mset_m2:
  assumes "mset D' = mset D" "clause_ok n D"
  shows "clause_ok n D'"
proof -
  have "mset (map lit_var D') = mset (map lit_var D)" using assms(1) by simp
  then have "distinct (map lit_var D') = distinct (map lit_var D)"
    by (metis distinct_count_atmost_1 set_mset_mset)
  moreover have "set D' = set D" using assms(1) by (metis set_mset_mset)
  ultimately show ?thesis using assms(2) by (simp add: clause_ok_def)
qed

section ‹Propagation at the root: the view›

text ‹Copy of SAddClause's ‹sinp_add_unit_fr_cur› for propagation from the
  state itself: the clause part of the new view is the old one up to literal
  order, the new root units are first literals of their reason clauses
  (database clauses of the view; ‹lel› for learnt reasons).›
theorem spg_fr_cur:
  assumes pp: "spg_post H R X Z (sb S) c1 cr" and wf: "swf H R X Z (sb S)" and d0: "tlim (sb S) = []"
    and li: "linv F (sv S)"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
  shows "vframe (sv S) (sv (S⦇sb := c1⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := c1⦈)))"
proof -
  let ?cs = "sb S" and ?S1 = "S⦇sb := c1⦈"
  note FR = spg_post_frame[OF pp] and D = spg_postD[OF pp]
  have tf: "tframe ?cs c1" by (rule spg_post_tframe[OF pp])
  have nv: "nv c1 = nv ?cs" and tl: "tlim c1 = []" using D(1) d0 by (simp_all add: prel_def)
  have dc: "dec c1 = dec ?cs" using FR(1) .
  have arf: "arefs (ar c1) = arefs (ar ?cs)" "alive (ar c1) = alive (ar ?cs)" using FR(2,3) by simp_all
  have msf: "∀r∈arefs (ar ?cs). mset (clits c1 r) = mset (clits ?cs r) ∧ c_mark (cl c1 r) = c_mark (cl ?cs r)"
    using FR(4) .
  have clq: "cls c1 = cls ?cs" "lrn c1 = lrn ?cs" using D(5,6) by simp_all
  have m7: "m7v (SD R c1)" using D(3) SPO_m7 SCM_m7 by blast
  note M = m7sD[OF m7]
  have fr0: "vframe (sv S) (sv S)" using linvD(6)[OF li] by (auto simp: vframe_def)
  show "vframe (sv S) (sv ?S1)"
    using fr0 nv dc by (simp add: vframe_def sv_def selim_def sfroz_def sdec_def)
  have vnS: "vn (sv S) = nv ?cs" by (simp add: sv_def)
  have old: "clause_ok (nv ?cs) D ∧ (∀l∈set D. lit_var l ∉ velim (sv S))" if "D ∈ set (vcur (sv S))" for D
    using cur_ok_old[OF li subset_refl] that by (simp add: cur_ok_def sv_def)
  have sl: "slive ?S1 r ⟹ slive S r" for r
  proof -
    assume a: "slive ?S1 r"
    then have r: "r ∈ arefs (ar ?cs)" using arf by (auto simp: slive_def alive_def)
    show "slive S r" using a arf(2) msf r clq by (simp add: slive_def)
  qed
  have rt: "root (α c1) = trail c1" using tl by (simp add: α_def rootlen_def)
  have rt0: "root (α ?cs) = trail ?cs" using d0 by (simp add: α_def rootlen_def)
  have unit_ok: "valid_lit (nv ?cs) x ∧ lit_var x ∉ velim (sv S)" if x: "x ∈ set (trail c1)" for x
  proof -
    have vx: "valid_lit (nv ?cs) x" using M(2) x nv by (simp add: W1_def)
    obtain ys where tr: "trail c1 = trail ?cs @ ys" using tf by (auto simp: tframe_def prefix_def)
    obtain i where i: "i < length (trail c1)" "x = trail c1 ! i" using x by (auto simp: in_set_conv_nth)
    consider (a) "x ∈ set (trail ?cs)" | (c) "length (trail ?cs) ≤ i"
      using i tr by (cases "i < length (trail ?cs)") (auto simp: nth_append)
    then show ?thesis
    proof cases
      case a
      have "[x] ∈ set (vcur (sv S))" using a rt0 by (simp add: sv_def scur_def units_def)
      then show ?thesis using old vx by simp
    next
      case c
      let ?r = "rsn c1 ! lit_var x"
      have nu: "?r ≠ cref_undef" using tf c i by (simp add: tframe_def)
      have w4: "W4 (SD R c1)" by (rule M(5))
      have rdb: "?r ∈ db_refs (SD R c1)" and r0: "clits c1 ?r ! 0 = x"
        using w4 i nu unfolding W4_def by (auto simp: clits_def cl_def)
      have l2: "2 ≤ length (clits c1 ?r)" using sW5_clause(1)[OF M(6) rdb] .
      have xin: "x ∈ set (clits c1 ?r)"
      proof -
        have "0 < length (clits c1 ?r)" using l2 by linarith
        then show ?thesis using r0 nth_mem by metis
      qed
      have ra: "?r ∈ arefs (ar ?cs)" using sW5_arefs[OF M(6) rdb] arf(1) by simp
      have xin0: "x ∈ set (clits ?cs ?r)" using xin msf ra by (metis set_mset_mset)
      have "?r ∈ set (cls ?cs) - R ∨ ?r ∈ set (lrn ?cs)" using rdb clq by (simp add: db_refs_drop)
      then show ?thesis
      proof
        assume rc: "?r ∈ set (cls ?cs) - R"
        then have "slive S ?r" using slive_SW5[OF swfD(6)[OF wf]] by simp
        then have "clits ?cs ?r ∈ set (vcur (sv S))" using rc by (simp add: sv_def scur_def)
        then show ?thesis using old xin0 vx by blast
      next
        assume "?r ∈ set (lrn ?cs)"
        then show ?thesis using lel xin0 vx by blast
      qed
    qed
  qed
  show "cur_ok (sv S) (vcur (sv ?S1))"
    unfolding cur_ok_def
  proof
    fix D assume "D ∈ set (vcur (sv ?S1))"
    then consider (cl) r where "r ∈ set (cls c1)" "slive ?S1 r" "D = clits c1 r"
      | (u) x where "x ∈ set (trail c1)" "D = [x]"
      using rt by (auto simp: sv_def scur_def units_def)
    then show "clause_ok (vn (sv S)) D ∧ (∀l∈set D. lit_var l ∉ velim (sv S))"
    proof cases
      case (cl r)
      have s: "slive S r" by (rule sl[OF cl(2)])
      have ra: "r ∈ arefs (ar ?cs)" using cl(2) arf by (auto simp: slive_def alive_def)
      have "clits ?cs r ∈ set (vcur (sv S))" using s cl(1) clq(1) by (simp add: sv_def scur_def)
      then have o: "clause_ok (nv ?cs) (clits ?cs r) ∧ (∀l∈set (clits ?cs r). lit_var l ∉ velim (sv S))" by (rule old)
      have m: "mset (clits c1 r) = mset (clits ?cs r)" using msf ra by blast
      have "set (clits c1 r) = set (clits ?cs r)" using m by (metis set_mset_mset)
      then show ?thesis using clause_ok_mset_m2[OF m] o cl(3) vnS by simp
    next
      case (u x)
      then show ?thesis using unit_ok[OF u(1)] vnS by (simp add: clause_ok_def)
    qed
  qed
qed

text ‹Propagation at the root from a state satisfying ‹linv F› and ‹lent›:
  without conflict the new view satisfies ‹linv F›; a conflict makes ‹F›
  unsatisfiable.›
theorem spg_linv:
  assumes pp: "spg_post H R X Z (sb S) c1 cr" and wf: "swf H R X Z (sb S)" and d0: "tlim (sb S) = []"
    and okS: "ok (sb S)" and li: "linv F (sv S)" and le: "lent S"
  shows "cr = cref_undef ⟹ linv F (sv (S⦇sb := c1⦈))" "cr ≠ cref_undef ⟹ ¬ satisfiable F"
proof -
  let ?S1 = "S⦇sb := c1⦈"
  have le1: "∀r∈set (lrn (sb S)). scur S ⊨c clits (sb S) r"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
    using le by (simp_all add: lent_def)
  note D = spg_postD[OF pp]
  have a1: "AINV (scur S) (SD R c1)" using D(2) AINV_scur[OF wf okS le1] by (simp add: prel_def)
  have ent0: "models σ (scur S)" if "models σ F" for σ
    using linvD(4)[OF li] that by (auto simp: sv_def entails_def models_def)
  show "cr ≠ cref_undef ⟹ ¬ satisfiable F"
  proof -
    assume "cr ≠ cref_undef"
    then obtain qc where cm: "SCM H R X Z c1 cr qc" using D(3) by blast
    have C: "ok c1" "cr ∈ db_refs (SD R c1)" "∀l∈set (clits (SD R c1) cr). false_lit (SD R c1) l"
      using cm by (simp_all add: SCM_def CMv_def)
    have tl: "tlim (SD R c1) = []" using D(1) d0 by (simp add: prel_def)
    have u: "¬ satisfiable (scur S)"
      by (rule unsat_level0_conflict[OF a1 _ C(2) tl C(3)]) (use C(1) in simp)
    show "¬ satisfiable F" using u ent0 by (auto simp: satisfiable_def)
  qed
  show "cr = cref_undef ⟹ linv F (sv ?S1)"
  proof -
    assume cu: "cr = cref_undef"
    then have po: "SPO H R X Z c1" using D(3) SCM_ne_undef by blast
    have ok1: "ok c1" and w5: "SW5 R X Z c1" using SPO_ok[OF po] SPO_SW5[OF po] by simp_all
    have si1: "solver_inv (scur S) (α (SD R c1))" using a1 ok1 by (simp add: AINV_def ainv_def)
    have w5': "SW5 R X Z (sb ?S1)" using w5 by simp
    have eq: "models σ (scur S) ⟷ models σ (scur ?S1)" for σ
      using si1 scur_SD_m2[OF w5'] by (simp add: solver_inv_def)
    note FC = spg_fr_cur[OF pp wf d0 li lel]
    show "linv F (sv ?S1)"
    proof (rule linv_replace[OF li FC(1) _ _ FC(2)])
      show "∀D∈set (vcur (sv ?S1)). vcur (sv S) ⊨c D"
        using eq by (auto simp: sv_def entails_def models_def)
      show "∀σ. models σ (vcur (sv ?S1)) ⟶ models σ (vcur (sv S))"
        using eq by (simp add: sv_def)
    qed
  qed
qed

section ‹‹simp_wf_occ› across a change of the base›

lemma occ_ok_cong_set:
  assumes "∀r. L r ⟶ set (Kg r) = set (Kf r)"
  shows "occ_ok n Oc L Kg P D = occ_ok n Oc L Kf P D"
proof -
  have e: "⋀r. L r ⟹ set (Kg r) = set (Kf r)" using assms by blast
  show ?thesis unfolding occ_ok_def by (simp add: e imp_conjL cong: conj_cong)
qed

text ‹A new base ‹c'› that is ‹swf›, has the same live clauses (up to
  literal order), arena references, extra-field flag, variable count and no
  new learnt clauses, and satisfies the formula part of ‹simp_inv›.›
lemma simp_wf_occ_base:
  assumes w: "simp_wf_occ H F R X Z S" and sw: "swf H R X Z c'"
    and sl: "slive (S⦇sb := c'⦈) = slive S"
    and ck: "∀r. slive S r ⟶ set (clits c' r) = set (clits (sb S) r)"
    and af: "arefs (ar c') = arefs (ar (sb S))" and xf: "a_xfield (ar c') = a_xfield (ar (sb S))"
    and nv: "nv c' = nv (sb S)" and lr: "set (lrn c') ⊆ set (lrn (sb S))"
    and li: "ok c' ⟹ linv F (sv (S⦇sb := c'⦈))" and nok: "¬ ok c' ⟹ ¬ satisfiable F"
  shows "simp_wf_occ H F R X Z (S⦇sb := c'⦈)"
proof -
  let ?S = "S⦇sb := c'⦈"
  note SW = simp_wf_occD[OF w] and SD0 = simp_wfD[OF simp_wf_occD(1)[OF w]]
  have oi: "occ_inv ?S" if u: "s_use_simp S"
  proof -
    have "occ_inv S" using SW(4)[OF u] .
    then show ?thesis
      unfolding occ_inv_def using occ_ok_cong_set[of "slive S" "clits c'" "clits (sb S)"] ck sl af nv by simp
  qed
  have qo: "queue_ok ?S" if u: "s_use_simp S"
    using SD0(2) u af by (simp add: simp_inv_def queue_ok_def)
  have si: "simp_inv F ?S" using li nok oi qo by (simp add: simp_inv_def)
  have oe: "occ_ext X ?S" if u: "s_use_simp S"
  proof -
    have e: "occ_ext X S" using SW(3)[OF u] .
    have "occ_refs_ok X (set (lrn c')) (s_occ S)"
      by (rule occ_refs_ok_sub[of X "set (lrn (sb S))" "s_occ S"]) (use e lr in ‹simp_all add: occ_ext_def›)
    then show ?thesis using e nv by (simp add: occ_ext_def)
  qed
  have "simp_wf H F R X Z ?S" using sw si SD0(3-5) xf by (simp add: simp_wf_def)
  then show ?thesis using oe SW(5) nv by (simp add: simp_wf_occ_def slen_ok_def)
qed

text ‹Changes of the base that keep the arena, the clause vectors, the trail
  and the variable data (rebuild_order_heap, the ‹simpDB› counters).›
lemma simp_wf_occ_same:
  assumes w: "simp_wf_occ H F R X Z S" and sw: "swf H R X Z c'"
    and e: "ar c' = ar (sb S)" "cls c' = cls (sb S)" "lrn c' = lrn (sb S)" "trail c' = trail (sb S)"
      "tlim c' = tlim (sb S)" "nv c' = nv (sb S)" "dec c' = dec (sb S)" "ok c' = ok (sb S)"
  shows "simp_wf_occ H F R X Z (S⦇sb := c'⦈)"
proof -
  have sl: "slive (S⦇sb := c'⦈) = slive S" using e by (simp add: fun_eq_iff slive_def cl_def)
  have cl: "clits c' = clits (sb S)" using e by (simp add: fun_eq_iff clits_def cl_def)
  have sv: "sv (S⦇sb := c'⦈) = sv S"
    using e sl cl by (simp add: sv_def scur_def selim_def sfroz_def sdec_def α_def rootlen_def)
  have si: "simp_inv F S" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF w]])
  show ?thesis
    by (rule simp_wf_occ_base[OF w sw sl]) (use e cl sv si in ‹simp_all add: simp_inv_def›)
qed

lemma simp_wf_occ_tail:
  assumes w: "simp_wf_occ H F R X Z S" and rb: "rebuild_ok (sb S) HH IX"
  shows "simp_wf_occ H F R X Z (S⦇sb := simpdb_upd (rebuild_eff (sb S) HH IX) n⦈)"
proof (rule simp_wf_occ_same[OF w])
  show "swf H R X Z (simpdb_upd (rebuild_eff (sb S) HH IX) n)"
    by (rule swf_simpdb[OF rebuild_swf[OF simp_wf_occD(2)[OF w] rb]])
qed (simp_all add: simpdb_upd_def rebuild_eff_def)

section ‹Removing satisfied learnts›

lemma arefs_aupd_free[simp]: "arefs (aupd A r free_slot) = arefs A"
proof -
  have "map s_ref (a_slots (aupd A r free_slot)) = map s_ref (a_slots A)"
    by (rule map_s_ref_aupd) simp
  then show ?thesis by (simp add: arefs_def) (metis set_map)
qed

lemma arefs_remove_eff[simp]: "arefs (ar (remove_eff cs r)) = arefs (ar cs)"
  by simp

lemma xfield_remove_eff[simp]: "a_xfield (ar (remove_eff cs r)) = a_xfield (ar cs)"
  by simp

lemma remove_foldl_ar[simp]:
  "arefs (ar (foldl remove_eff cs rs)) = arefs (ar cs)" "a_xfield (ar (foldl remove_eff cs rs)) = a_xfield (ar cs)"
  by (induction rs arbitrary: cs) simp_all

lemma remove_all_ar[simp]:
  "arefs (ar (remove_all cs rs)) = arefs (ar cs)" "a_xfield (ar (remove_all cs rs)) = a_xfield (ar cs)"
  by (simp_all add: remove_all_def)

lemma rse_learnts_cls:
  assumes "set (cls cs) ∩ set (lrn cs) = {}"
  shows "cls (remove_satisfied_eff cs True) = cls cs" "set (lrn (remove_satisfied_eff cs True)) ⊆ set (lrn cs)"
proof -
  have "∀r∈set (cls cs). r ∉ set (rs_removed cs True)" using assms by (auto simp: rs_removed_def roots_of_def)
  then show "cls (remove_satisfied_eff cs True) = cls cs" by (simp add: remove_satisfied_eff_def)
  show "set (lrn (remove_satisfied_eff cs True)) ⊆ set (lrn cs)" by (auto simp: remove_satisfied_eff_def)
qed

text ‹The removal of satisfied learnts at the root keeps ‹simp_wf_occ› with
  the same view.›
lemma simp_wf_occ_rm_learnts:
  assumes w: "simp_wf_occ H F R X Z S" and d0: "tlim (sb S) = []"
  shows "simp_wf_occ H F R X Z (S⦇sb := remove_satisfied_eff (sb S) True⦈)"
    "sv (S⦇sb := remove_satisfied_eff (sb S) True⦈) = sv S"
proof -
  let ?c = "sb S" let ?c' = "remove_satisfied_eff (sb S) True" let ?S = "S⦇sb := ?c'⦈"
  have sw0: "swf H R X Z ?c" by (rule simp_wf_occD(2)[OF w])
  have dl0: "dl ?c = 0" using d0 by (simp add: dl_def)
  have sw: "swf H R X Z ?c'" by (rule remove_satisfied_swf[OF sw0 dl0]) simp
  have dis: "set (cls ?c) ∩ set (lrn ?c) = {}" using swfD(6)[OF sw0] by (simp add: SW5_def)
  note RC = rse_learnts_cls[OF dis]
  have sl: "slive ?S = slive S"
    using slive_SW5[OF swfD(6)[OF sw0]] slive_SW5[of R X Z ?S] swfD(6)[OF sw] RC(1) by (simp add: fun_eq_iff)
  have cl: "clits ?c' = clits ?c" by (simp add: remove_satisfied_eff_def)
  have sv: "sv ?S = sv S"
    using sl cl RC(1) by (simp add: sv_def scur_def selim_def sfroz_def sdec_def α_def rootlen_def remove_satisfied_eff_def)
  show "sv ?S = sv S" by (rule sv)
  have si: "simp_inv F S" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF w]])
  show "simp_wf_occ H F R X Z ?S"
    by (rule simp_wf_occ_base[OF w sw sl]) (use cl RC(2) sv si in ‹simp_all add: simp_inv_def remove_satisfied_eff_def›)
qed

section ‹Propagation and removal keep ‹simp_wf_occ››

theorem spg_simp_wf:
  assumes w: "simp_wf_occ H F R X Z ss" and d0: "tlim (sb ss) = []" and okS: "ok (sb ss)"
    and le: "lent ss" and xf: "spg_xf H R X Z" and pp: "spg_post H R X Z (sb ss) c1 cref_undef"
  shows "simp_wf_occ H F R X Z (ss⦇sb := c1⦈)"
proof -
  let ?S = "ss⦇sb := c1⦈"
  note FR = spg_post_frame[OF pp] and D = spg_postD[OF pp]
  have sw0: "swf H R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w])
  have sw: "swf H R X Z c1" using spg_post_swf(1)[OF pp refl] by simp
  have sl: "slive ?S = slive ss"
    using slive_SW5[OF swfD(6)[OF sw0]] slive_SW5[of R X Z ?S] swfD(6)[OF sw] D(5) by (simp add: fun_eq_iff)
  have ck: "∀r. slive ss r ⟶ set (clits c1 r) = set (clits (sb ss) r)"
    using FR(5) by (auto simp: slive_def alive_def)
  have nv: "nv c1 = nv (sb ss)" using D(1) by (simp add: prel_def)
  have xf1: "a_xfield (ar c1) = a_xfield (ar (sb ss))" using xf pp unfolding spg_xf_def by blast
  have li0: "linv F (sv ss)" using simp_wfD(2)[OF simp_wf_occD(1)[OF w]] okS by (simp add: simp_inv_def)
  have li: "linv F (sv ?S)" by (rule spg_linv(1)[OF pp sw0 d0 okS li0 le refl])
  have ok1: "ok c1" using D(3) SCM_ne_undef SPO_ok by blast
  show ?thesis
    by (rule simp_wf_occ_base[OF w sw sl ck FR(2) xf1 nv]) (use D(6) li ok1 in simp_all)
qed

theorem spg_removed_simp_wf:
  assumes w: "simp_wf_occ H F R X Z ss" and d0: "tlim (sb ss) = []" and okS: "ok (sb ss)"
    and le: "lent ss" and xf: "spg_xf H R X Z" and nrs: "¬ remove_satisfied (cfg (sb ss))"
    and pp: "spg_post H R X Z (sb ss) c1 cref_undef"
  shows "simp_wf_occ H F R X Z (ss⦇sb := simp_removed c1⦈)"
proof -
  note D = spg_postD[OF pp]
  have w1: "simp_wf_occ H F R X Z (ss⦇sb := c1⦈)" by (rule spg_simp_wf[OF w d0 okS le xf pp])
  have t1: "tlim (sb (ss⦇sb := c1⦈)) = []" using D(1) d0 by (simp add: prel_def)
  have cf: "¬ remove_satisfied (cfg c1)" using D(1) nrs by (simp add: prel_def)
  have e: "simp_removed c1 = remove_satisfied_eff c1 True" using cf by (simp add: simp_removed_def Let_def)
  show ?thesis using simp_wf_occ_rm_learnts(1)[OF w1 t1] e by simp
qed

section ‹The collection hypothesis›

definition GPw :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "GPw H F R X Z ss1 ⟷ simp_wf_occ H F R X Z ss1 ∧ s_use_simp ss1 ∧ ¬ failed (sb ss1) ∧
     coll_hook (hooks (sb ss1)) = ptr_val core.simp_collect_hook ∧ coll_hook (hooks (sb ss1)) ≠ 0"

definition GQw :: "64 word ⇒ formula ⇒ sst ⇒ sst ⇒ bool" where
  "GQw H F ss1 ss2 ⟷ (∃R' X' Z'. simp_wf_occ H F R' X' Z' ss2) ∧ s_use_simp ss2 ∧ sv ss2 = sv ss1"

lemma GQw_W0: "GQw H F ss1 ss2 ⟹ W0 (sb ss2)"
  unfolding GQw_def using simp_wf_occD(2) swfD(1) by blast

lemma cg_hyp_wf: "cg_hyp q (GPw H F R X Z) (GQw H F)"
  unfolding cg_hyp_def
proof (intro allI impI)
  fix u ss1 fr assume r: "sr.simp_rep u q ss1" and sd: "sdisj q u" and g: "GPw H F R X Z ss1"
  have G: "simp_wf_occ H F R X Z ss1" "s_use_simp ss1" "¬ failed (sb ss1)"
    "coll_hook (hooks (sb ss1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ss1)) ≠ 0"
    using g unfolding GPw_def by blast+
  show "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQw H F ss1 ss2)))⦄"
  proof (rule runs_to_weaken[OF ms_solver_check_garbage'_wf[OF r G(1) G(2) G(3) sd G(4) G(5)]])
    fix res t
    assume a: "sskeep q u t ∧ simp_step q u t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss1 u t)) ∨
      (res = Result 1 ∧ (t = u ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss1 ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T) ∧ sv (sgc_res ss1 ρ T) = sv ss1))))"
    have dd: "Dead t (bp q)" if "sfailed q ss1 u t"
    proof -
      have "sr.simp_rep t q (sfail ss1)" using that by (simp add: sfailed_def)
      then show ?thesis using DeadI[OF sr.simp_rep_base] by simp
    qed
    have g1: "GQw H F ss1 ss1" using G(1,2) by (auto simp: GQw_def)
    have g2: "GQw H F ss1 (sgc_res ss1 ρ T)"
      if "simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T)" "sv (sgc_res ss1 ρ T) = sv ss1" for ρ T Z'
      using that G(2) by (auto simp: GQw_def sgc_res_def)
    show "sskeep q u t ∧ simp_step q u t ∧
         ((res = Result 0 ∧ Dead t (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep t q ss2 ∧ GQw H F ss1 ss2)))"
      using a dd g1 g2 r by blast
  qed
qed

section ‹ms_solver_simplify with the entry facts›

text ‹The entry facts of the propagation branches (C: ‹failed› or
  ‹trail_lim.size != 0› fail, ‹!ok› returns false at once).›
definition sentry :: "sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sentry ss q out r t ≡ (ok (sb ss) ∧ tlim (sb ss) = []) ∨ (r = Result 0 ∧ Dead t (bp q)) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ sr.simp_rep t q ss ∧ ¬ ok (sb ss))"

text ‹Copy of SMaintain's ‹ms_solver_simplify'_simp› whose hypothesis
  ‹GPI› may use the entry facts ‹ok› and level 0, and whose result records
  them (‹sentry›).›
theorem ms_solver_simplify'_simp2:
  assumes CG: "cg_hyp q GP GQ" and GQW: "⋀ss1 ss2. GQ ss1 ss2 ⟹ W0 (sb ss2)"
    and r: "sr.simp_rep s q ss" and w: "swf H R X Z (sb ss)"
    and rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" and sd: "sdisj q s"
    and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and GPI: "⋀c1. ok (sb ss) ⟹ tlim (sb ss) = [] ⟹ spg_post H R X Z (sb ss) c1 cref_undef ⟹ GP (ss⦇sb := simp_removed c1⦈)"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_post H R X Z GQ ss q out r t ∧
           sentry ss q out r t⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have SC: "(MsSolver_C.ok_C (heap_MsSolver_C s (bp q)) ≠ 0) = ok (sb ss)"
    "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = failed (sb ss)"
    using solver_rep_scalars_heap[OF rb] by (simp_all add: scalars_fields_def)
  have TLs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(bp q→[''trail_lim_C''])))) = length (tlim (sb ss))"
    using irep_len[OF solver_rep_ivec[OF rb, of ITrailLim]] by simp
  have FA: "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
            ssimp_post H R X Z GQ ss q out (Result 0) t ∧ sentry ss q out (Result 0) t" if "sskeep q s t" "sfailed q ss s t" for t
  proof -
    have st: "smstep q s {} t" and rt: "sr.simp_rep t q (sfail ss)" using that(2) simp_step_smstep by (auto simp: sfailed_def)
    have "Dead t (bp q)" using DeadI[OF sr.simp_rep_base[OF rt]] by simp
    then show ?thesis using that(1) smstep_mono[OF st] smstep_cell[OF st lo] by (simp add: ssimp_post_def sentry_def)
  qed
  note W0 = out_write_step[OF rb ssloc_sloc[OF lo], of 0]
  let ?t0 = "heap_w8_update (λh. h(out := 0)) s"
  have N: "smstep q s (ptr_span out) ?t0 ∧ sskeep q s ?t0 ∧ (∀x∈ptr_span out. heap_typing ?t0 x = heap_typing s x) ∧
           sr.simp_rep ?t0 q ss ∧ heap_w8 ?t0 out = 0"
  proof -
    have k: "sskeep q s ?t0" by (rule sskeep_w8[OF sskeep_refl[OF sd]])
    have "sr.simp_rep ?t0 q (ss⦇sb := sb ss⦈)"
      by (rule rep_after[OF r W0[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo] sskeep_ssded[OF k] W0[THEN conjunct1] refl])
    then show ?thesis using sstep_smstep[OF r W0[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo]] k W0 by simp
  qed
  have qnst: "ptr_span q ∩ stack_free (heap_typing s) = {}"
    using sr.simp_rep_stack_disj[OF r] sr.span_ssfp[of q s] by blast
  show ?thesis
    unfolding simp_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal
      by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sd]] solver_fail'_sfailed[OF r]]])
         (use FA in blast)
    subgoal by (rule vo)
    subgoal using N by simp
    apply (all ‹(use N SC in ‹simp add: ssimp_post_def sentry_def›; fail)?›)
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using A(4) by simp
      have okc: "ok (sb ss)" using A(3) SC by simp
      have d0: "tlim (sb ss) = []" using A(2) TLs by (simp add: unat_eq_zero)
      note sfa = stack_alloc_facts[OF al]
      have dco: "ptr_span ptr ∩ ptr_span out = {}" using sfa(2) lo by (auto simp: ssloc_def)
      have dpq: "ptr_span ptr ∩ ptr_span q = {}" using sfa(2) qnst by blast
      define Rr where "Rr = (λr u. ssimp_post H R X Z GQ ss q out r u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing s x) ∧
                                  sskeep q s u)"
      have W: "simp_body (bp q) out ptr ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
                 smstep q s (ptr_span out) (heap_w32.stack_ptr_release 1 ptr t) ∧ Rr r (heap_w32.stack_ptr_release 1 ptr t)⦄"
      proof (rule w32_stack_wrapS[OF r al])
        fix s1 assume e1: "s1 = heap_w32.stack_ptr_acquire 1 vs ptr d s" and r1: "sr.simp_rep s1 q ss"
          and sf1: "sr.ssfp s1 q = sr.ssfp s q" and "IS_VALID(32 word) s1 ptr"
          and rv1: "root_ptr_valid (heap_typing s1) ptr" and lc1: "ssloc q s1 (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1"
        have k1: "sskeep q s s1" by (rule sskeep_frame[OF sskeep_refl[OF sd] f1 dpq]) (simp add: e1)
        have sd1: "sdisj q s1" using k1 by (simp add: sskeep_def)
        have ty: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x" using lframe_typing_out[OF f1] dco by blast
        have lo1: "ssloc q s1 (ptr_span out)" using lo ty sf1 stack_free_pt[of _ "heap_typing s1" "heap_typing s"]
          by (auto simp: ssloc_def)
        have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1, of out] dco vo by (simp add: Int_commute)
        show "simp_body (bp q) out ptr ∙ s1 ⦃λr t. smstep q s1 (ptr_span ptr ∪ ptr_span out) t ∧
                (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ Rr r t⦄"
          unfolding Rr_def
          by (rule runs_to_weaken[OF simp_body_spec_s[OF CG GQW r1 w okc d0 rsR sd1 lc1 rv1 lo1 vo1 dco GPI[OF okc d0]]])
             (use ty sskeep_trans[OF k1] in auto)
      next
        fix r t assume a: "Rr r t" "ptr_span ptr ∩ sr.ssfp t q = {}" "lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t)"
        have "∀x∈ptr_span out. heap_typing (heap_w32.stack_ptr_release 1 ptr t) x = heap_typing t x"
          using lframe_typing_out[OF a(3)] dco by blast
        moreover have "sskeep q s (heap_w32.stack_ptr_release 1 ptr t)"
          by (rule sskeep_frame[OF _ a(3) dpq]) (use a(1) in ‹simp_all add: Rr_def›)
        ultimately show "Rr r (heap_w32.stack_ptr_release 1 ptr t)"
          using ssimp_post_frame[OF conjunct1[OF a(1)[unfolded Rr_def]] a(3) a(2) dco] a(1) unfolding Rr_def by simp
      qed
      show ?thesis
        using W okc d0 by (simp add: Rr_def sentry_def conj_comms)
    qed
    done
qed

section ‹The simp-phase simplify theorem›

text ‹Outcomes: failure (‹Dead›); ‹out = false› with ‹F› unsatisfiable and
  ‹ok› cleared (not ‹ok› at entry, or a root conflict), the simplifier fields
  unchanged; ‹out = true› with a simplifier state satisfying ‹simp_wf_occ›
  for the same formula ‹F› (so ‹linv F› of its view) and simplification
  still on.›
definition ssimp_res :: "64 word ⇒ formula ⇒ sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ssimp_res H F ss q out r t ≡
     (r = Result 0 ∧ Dead t (bp q)) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧ (∃c. sr.simp_rep t q (ss⦇sb := c⦈) ∧ ¬ ok c)) ∨
     (r = Result 1 ∧ heap_w8 t out = 1 ∧
        (∃ss' R' X' Z'. sr.simp_rep t q ss' ∧ simp_wf_occ H F R' X' Z' ss' ∧ s_use_simp ss'))"

theorem ms_solver_simplify'_simp_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
    and nrs: "¬ remove_satisfied (cfg (sb ss))" and le: "lent ss" and xf: "spg_xf H R X Z"
    and sd: "sdisj q s" and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_res H F ss q out r t⦄"
proof -
  have sw: "swf H R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w])
  have si: "simp_inv F ss" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF w]])
  have rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" using nrs by simp
  have GPI: "GPw H F R X Z (ss⦇sb := simp_removed c1⦈)"
    if okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" and pp: "spg_post H R X Z (sb ss) c1 cref_undef" for c1
  proof -
    have w1: "simp_wf_occ H F R X Z (ss⦇sb := simp_removed c1⦈)" by (rule spg_removed_simp_wf[OF w d0 okS le xf nrs pp])
    have nf: "¬ failed (simp_removed c1)"
      using swfD(1)[OF simp_wf_occD(2)[OF w1]] by (simp add: W0_def)
    have hk: "hooks (simp_removed c1) = hooks (sb ss)" using spg_postD(1)[OF pp] by (simp add: prel_def)
    show ?thesis using w1 u nf hk h hn by (simp add: GPw_def)
  qed
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_simplify'_simp2[OF cg_hyp_wf GQw_W0 r sw rsR sd lo vo GPI]])
    fix res t
    assume a: "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_post H R X Z (GQw H F) ss q out res t ∧ sentry ss q out res t"
    have P: "ssimp_post H R X Z (GQw H F) ss q out res t" and E: "sentry ss q out res t" using a by simp_all
    have nok: "¬ satisfiable F" if "¬ ok (sb ss)" using si that by (simp add: simp_inv_def)
    have "ssimp_res H F ss q out res t"
      using P unfolding ssimp_post_def
    proof (elim disjE conjE exE)
      assume "res = Result 0" "Dead t (bp q)"
      then show ?thesis by (simp add: ssimp_res_def)
    next
      assume a2: "res = Result 1" "¬ ok (sb ss)" "sr.simp_rep t q ss" "heap_w8 t out = 0"
      have "sr.simp_rep t q (ss⦇sb := sb ss⦈)" using a2(3) by simp
      then show ?thesis using a2 nok unfolding ssimp_res_def by blast
    next
      fix c1 cr qc
      assume a3: "res = Result 1" "heap_w8 t out = 0" "spg_post H R X Z (sb ss) c1 cr" "SCM H R X Z c1 cr qc"
        "sr.simp_rep t q (ss⦇sb := c1⦇ok := False⦈⦈)"
      have "¬ satisfiable F"
      proof (cases "ok (sb ss)")
        case True
        then have d0: "tlim (sb ss) = []" using E a3(1) by (auto simp: sentry_def)
        have li0: "linv F (sv ss)" using si True by (simp add: simp_inv_def)
        show ?thesis by (rule spg_linv(2)[OF a3(3) sw d0 True li0 le SCM_ne_undef[OF a3(4)]])
      next
        case False then show ?thesis by (rule nok)
      qed
      then show ?thesis using a3 unfolding ssimp_res_def by fastforce
    next
      fix c1
      assume a4: "res = Result 1" "heap_w8 t out = 1" "spg_post H R X Z (sb ss) c1 cref_undef"
        "sr.simp_rep t q (ss⦇sb := c1⦈)"
      have okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" using E a4(1,2) by (auto simp: sentry_def)
      have "simp_wf_occ H F R X Z (ss⦇sb := c1⦈)" by (rule spg_simp_wf[OF w d0 okS le xf a4(3)])
      then show ?thesis using a4 u unfolding ssimp_res_def by fastforce
    next
      fix c1
      assume a5: "spg_post H R X Z (sb ss) c1 cref_undef" "stail_post (GQw H F) (ss⦇sb := simp_removed c1⦈) q out res t"
      show ?thesis using a5(2) unfolding stail_post_def
      proof (elim disjE conjE exE)
        assume "res = Result 0" "Dead t (bp q)"
        then show ?thesis by (simp add: ssimp_res_def)
      next
        fix ss2 HH IX
        assume b: "res = Result 1" "heap_w8 t out = 1" "GQw H F (ss⦇sb := simp_removed c1⦈) ss2" "rebuild_ok (sb ss2) HH IX"
          "sr.simp_rep t q (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)"
        obtain R' X' Z' where w2: "simp_wf_occ H F R' X' Z' ss2" and u2: "s_use_simp ss2"
          using b(3) by (auto simp: GQw_def)
        have "simp_wf_occ H F R' X' Z' (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)"
          by (rule simp_wf_occ_tail[OF w2 b(4)])
        then show ?thesis using b u2 unfolding ssimp_res_def by fastforce
      qed
    qed
    then show "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_res H F ss q out res t" using a by simp
  qed
qed

text ‹Without the ‹spg_xf› hypothesis (discharged by ‹spg_xf_holds›).›
corollary ms_solver_simplify'_simp_wf':
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
    and nrs: "¬ remove_satisfied (cfg (sb ss))" and le: "lent ss"
    and sd: "sdisj q s" and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_res H F ss q out r t⦄"
  by (rule ms_solver_simplify'_simp_wf[OF r w u h hn nrs le spg_xf_holds sd lo vo])

end
