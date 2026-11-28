(* SR3_DESIGN.md section 4 item 3, step c: the logical part of
   ms_simp_strengthen_clause' (no heap reasoning).  From the abstract effect
   of each outcome of the C function on the simplifier state to the
   post-condition of Simp_Subsume's str_hyp: simp_wfB and strk.

   - propagation at the root under the relaxed watch invariant
     (SPropagateE.spg_post): copies of SMaintain2's spg_fr_cur and spg_linv;
   - the long branch: strl_eff, occ_remove_eff, the n_occ/heap bookkeeping;
   - the size-2 branch: removal, strengthening of the freed slot, the unit
     enqueue and root propagation. *)
theory Simp_StrLogic
  imports SPropagateE Simp_Subsume
begin

section ‹Root propagation under an exemption: the view›

lemma AINV_qh[simp]: "AINV F (cs⦇qh := n⦈) = AINV F cs"
  by (simp add: AINV_def α_def rootlen_def)

text ‹Copy of SMaintain2's ‹spg_fr_cur› for ‹SPropagateE.spg_post›.›
theorem spg_fr_curE:
  assumes pp: "SPropagateE.spg_post ex H R X Z (sb S) c1 cr" and w5: "SW5 R X Z (sb S)" and d0: "tlim (sb S) = []"
    and li: "linv F (sv S)"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
  shows "vframe (sv S) (sv (S⦇sb := c1⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := c1⦈)))"
proof -
  let ?cs = "sb S" and ?S1 = "S⦇sb := c1⦈"
  note FR = SPropagateE.spg_post_frame[OF pp] and D = SPropagateE.spg_postD[OF pp]
  have tf: "tframe ?cs c1" by (rule SPropagateE.spg_post_tframe[OF pp])
  have nv: "nv c1 = nv ?cs" and tl: "tlim c1 = []" using D(1) d0 by (simp_all add: prel_def)
  have dc: "dec c1 = dec ?cs" using FR(1) .
  have arf: "arefs (ar c1) = arefs (ar ?cs)" "alive (ar c1) = alive (ar ?cs)" using FR(2,3) by simp_all
  have msf: "∀r∈arefs (ar ?cs). mset (clits c1 r) = mset (clits ?cs r) ∧ c_mark (cl c1 r) = c_mark (cl ?cs r)"
    using FR(4) .
  have clq: "cls c1 = cls ?cs" "lrn c1 = lrn ?cs" using D(5,6) by simp_all
  have m7: "m7v (SD R c1)" using D(3) SPropagateE.SPO_m7 SPropagateE.SCM_m7 by blast
  note M = SPropagateE.m7sD[OF m7]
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
        then have "slive S ?r" using slive_SW5[OF w5] by simp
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

text ‹Copy of SMaintain2's ‹spg_linv› for ‹SPropagateE.spg_post›; the
  assertion invariant of the start state is a hypothesis (from ‹AINV_scur›
  on the ‹qh := 0› copy).›
theorem spg_linvE:
  assumes pp: "SPropagateE.spg_post ex H R X Z (sb S) c1 cr" and w5: "SW5 R X Z (sb S)" and d0: "tlim (sb S) = []"
    and a0: "AINV (scur S) (SD R (sb S))" and li: "linv F (sv S)"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
  shows "cr = cref_undef ⟹ linv F (sv (S⦇sb := c1⦈))" "cr ≠ cref_undef ⟹ ¬ satisfiable F"
proof -
  let ?S1 = "S⦇sb := c1⦈"
  note D = SPropagateE.spg_postD[OF pp]
  have a1: "AINV (scur S) (SD R c1)" using D(2) a0 by (simp add: prel_def)
  have ent0: "models σ (scur S)" if "models σ F" for σ
    using linvD(4)[OF li] that by (auto simp: sv_def entails_def models_def)
  show "cr ≠ cref_undef ⟹ ¬ satisfiable F"
  proof -
    assume "cr ≠ cref_undef"
    then obtain qc where cm: "SPropagateE.SCM ex H R X Z c1 cr qc" using D(3) by blast
    have C: "ok c1" "cr ∈ db_refs (SD R c1)" "∀l∈set (clits (SD R c1) cr). false_lit (SD R c1) l"
      using cm by (simp_all add: SPropagateE.SCM_def SPropagateE.CMv_def)
    have tl: "tlim (SD R c1) = []" using D(1) d0 by (simp add: prel_def)
    have u: "¬ satisfiable (scur S)"
      by (rule unsat_level0_conflict[OF a1 _ C(2) tl C(3)]) (use C(1) in simp)
    show "¬ satisfiable F" using u ent0 by (auto simp: satisfiable_def)
  qed
  show "cr = cref_undef ⟹ linv F (sv ?S1)"
  proof -
    assume cu: "cr = cref_undef"
    then have po: "SPropagateE.SPO ex H R X Z c1" using D(3) SPropagateE.SCM_ne_undef by blast
    have ok1: "ok c1" and w5': "SW5 R X Z c1" using SPropagateE.SPO_ok[OF po] SPropagateE.SPO_SW5[OF po] by simp_all
    have si1: "solver_inv (scur S) (α (SD R c1))" using a1 ok1 by (simp add: AINV_def ainv_def)
    have w5'': "SW5 R X Z (sb ?S1)" using w5' by simp
    have eq: "models σ (scur S) ⟷ models σ (scur ?S1)" for σ
      using si1 scur_SD_m2[OF w5''] by (simp add: solver_inv_def)
    note FC = spg_fr_curE[OF pp w5 d0 li lel]
    show "linv F (sv ?S1)"
    proof (rule linv_replace[OF li FC(1) _ _ FC(2)])
      show "∀D∈set (vcur (sv ?S1)). vcur (sv S) ⊨c D"
        using eq by (auto simp: sv_def entails_def models_def)
      show "∀σ. models σ (vcur (sv ?S1)) ⟶ models σ (vcur (sv S))"
        using eq by (simp add: sv_def)
    qed
  qed
qed


section ‹Selectors of the strengthening effects›

lemma sr5_sel[simp]:
  "ar (sr5_eff cs r l) = ar cs" "cls (sr5_eff cs r l) = cls cs" "lrn (sr5_eff cs r l) = lrn cs"
  "trail (sr5_eff cs r l) = trail cs" "lvl (sr5_eff cs r l) = lvl cs" "tlim (sr5_eff cs r l) = tlim cs"
  "ok (sr5_eff cs r l) = ok cs" "dec (sr5_eff cs r l) = dec cs" "nv (sr5_eff cs r l) = nv cs"
  "qh (sr5_eff cs r l) = qh cs"
  by (simp_all add: sr5_eff_def split: if_split)

lemma strl_sel[simp]:
  "ar (strl_eff cs r l) = ar (str_eff cs r l)" "cls (strl_eff cs r l) = cls cs" "lrn (strl_eff cs r l) = lrn cs"
  "trail (strl_eff cs r l) = trail cs" "lvl (strl_eff cs r l) = lvl cs" "tlim (strl_eff cs r l) = tlim cs"
  "ok (strl_eff cs r l) = ok cs" "dec (strl_eff cs r l) = dec cs" "nv (strl_eff cs r l) = nv cs"
  "qh (strl_eff cs r l) = qh cs"
  by (simp_all add: strl_eff_def attach_eff_def Let_def str_eff_def detach_strict_eff_def)

lemma str_sel[simp]:
  "cls (str_eff cs r l) = cls cs" "lrn (str_eff cs r l) = lrn cs"
  "trail (str_eff cs r l) = trail cs" "lvl (str_eff cs r l) = lvl cs" "tlim (str_eff cs r l) = tlim cs"
  "ok (str_eff cs r l) = ok cs" "dec (str_eff cs r l) = dec cs" "nv (str_eff cs r l) = nv cs"
  "qh (str_eff cs r l) = qh cs" "a_xfield (ar (str_eff cs r l)) = a_xfield (ar cs)"
  by (simp_all add: str_eff_def aupd_def)

text ‹Hooks and configuration (not simp: Simp_Strengthen4 has ‹hooks_strl›, ‹hooks_str›).›
lemma str_hc: "hooks (str_eff cs r l) = hooks cs" "cfg (str_eff cs r l) = cfg cs"
  by (simp_all add: str_eff_def aupd_def)

lemma strl_hc: "hooks (strl_eff cs r l) = hooks cs" "cfg (strl_eff cs r l) = cfg cs"
proof -
  have a: "hooks (attach_eff c r) = hooks c" "cfg (attach_eff c r) = cfg c" for c
    by (simp_all add: attach_eff_def Let_def)
  show "hooks (strl_eff cs r l) = hooks cs" "cfg (strl_eff cs r l) = cfg cs"
    by (simp_all add: strl_eff_def a str_eff_def detach_strict_eff_def sr5_eff_def Let_def)
qed

lemma remove_cfg: "cfg (remove_eff cs r) = cfg cs"
  by (simp add: remove_eff_def detach_eff_def Let_def)

lemma asm_str: "asm (str_eff cs r l) = asm cs" "asm (strl_eff cs r l) = asm cs" "asm (remove_eff cs r) = asm cs"
  by (simp_all add: str_eff_def strl_eff_def attach_eff_def detach_strict_eff_def sr5_eff_def remove_eff_def
      detach_eff_def Let_def)

lemma strl_cl: "cl (strl_eff cs r l) = cl (str_eff cs r l)" "clits (strl_eff cs r l) = clits (str_eff cs r l)"
  by (simp_all add: fun_eq_iff cl_def clits_def)

lemma sref_str: "map s_ref (a_slots (ar (str_eff cs r l))) = map s_ref (a_slots (ar cs))"
  by (simp add: str_eff_def map_s_ref_aupd)

lemma occ_inv_qh[simp]: "occ_inv (S⦇sb := (sb S)⦇qh := n⦈⦈) = occ_inv S"
  by (simp add: occ_inv_def clits_def cl_def)

lemma queue_ok_qh[simp]: "queue_ok (S⦇sb := (sb S)⦇qh := n⦈⦈) = queue_ok S"
  by (simp add: queue_ok_def)

lemma occ_ext_qh[simp]: "occ_ext X (S⦇sb := (sb S)⦇qh := n⦈⦈) = occ_ext X S"
  by (simp add: occ_ext_def)

lemma simp_lens_qh[simp]: "simp_lens (S⦇sb := (sb S)⦇qh := n⦈⦈) = simp_lens S"
  by (simp add: simp_lens_def)

lemma slen_ok_qh[simp]: "slen_ok (S⦇sb := (sb S)⦇qh := n⦈⦈) = slen_ok S"
  by (simp add: slen_ok_def)

text ‹The facts of ‹simp_wfB› on the state itself (not its ‹qh := 0› copy).›
lemma simp_wfB_facts:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
  shows "occ_inv ss" "queue_ok ss" "occ_ext X ss" "slen_ok ss" "simp_lens ss"
    "X = {s_tmpunit ss}" "a_xfield (ar (sb ss))" "ok (sb ss) ⟹ linv F (sv ss)" "¬ ok (sb ss) ⟹ ¬ satisfiable F"
proof -
  have f: "simp_wf_full H F R X Z (qh0 ss)" using w by (simp add: simp_wfB_def)
  have o: "simp_wf_occ H F R X Z (qh0 ss)" and l: "simp_lens (qh0 ss)" using f by (simp_all add: simp_wf_full_def)
  have sw: "simp_wf H F R X Z (qh0 ss)" and sl: "slen_ok (qh0 ss)" and oe: "occ_ext X (qh0 ss)"
    using o us by (simp_all add: simp_wf_occ_def qh0_def)
  have si: "simp_inv F (qh0 ss)" and xx: "X = {s_tmpunit ss}" "a_xfield (ar (sb ss))"
    using sw us by (simp_all add: simp_wf_def qh0_def)
  show "occ_inv ss" "queue_ok ss" using si us by (simp_all add: simp_inv_def qh0_def)
  show "occ_ext X ss" "slen_ok ss" "simp_lens ss" using oe sl l by (simp_all add: qh0_def)
  show "X = {s_tmpunit ss}" "a_xfield (ar (sb ss))" by (fact xx)+
  show "ok (sb ss) ⟹ linv F (sv ss)" "¬ ok (sb ss) ⟹ ¬ satisfiable F" using si by (simp_all add: simp_inv_def qh0_def)
qed

text ‹Building ‹simp_wfB› from its parts.›
lemma simp_wfB_intro:
  assumes sB: "swfB L B H R X Z (sb S)" and t0: "tlim (sb S) = []" and bf: "bfree L B R (sb S)"
    and us: "s_use_simp S"
    and oi: "occ_inv S" and qo: "queue_ok S" and oe: "occ_ext X S" and sl: "slen_ok S" and ln: "simp_lens S"
    and xx: "X = {s_tmpunit S}" "a_xfield (ar (sb S))"
    and li: "ok (sb S) ⟹ linv F (sv S)" and nk: "¬ ok (sb S) ⟹ ¬ satisfiable F"
  shows "simp_wfB L B H F R X Z S"
proof -
  have sw: "swf H R X Z (sb (qh0 S))" using swfB_qh0[OF sB t0] by (simp add: qh0_def)
  have si: "simp_inv F (qh0 S)" using li nk oi qo us by (simp add: simp_inv_def qh0_def)
  have "simp_wf H F R X Z (qh0 S)" using sw si xx by (simp add: simp_wf_def qh0_def)
  then have "simp_wf_occ H F R X Z (qh0 S)" using sl oe by (simp add: simp_wf_occ_def qh0_def)
  then have "simp_wf_full H F R X Z (qh0 S)" using ln by (simp add: simp_wf_full_def qh0_def)
  then show ?thesis using sB t0 bf by (simp add: simp_wfB_def)
qed


section ‹The long branch›

lemma distinct_clits_swfB:
  assumes w: "swfB L B H R X Z cs" and u: "u ∈ set (cls cs)" "u ∉ R"
  shows "distinct (clits cs u)"
  using swfB_live(6)[OF w u] distinct_map by blast

theorem str_long_logic:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and okc: "ok (sb ss)"
    and xl: "slive ss x" and sm: "small L (sb ss) x" and l3: "3 ≤ length (clits (sb ss) x)"
    and Dc: "D ∈ set (scur ss)" "y ∈ set D" "lit_neg y ∈ set (clits (sb ss) x)" "set D - {y} ⊆ set (clits (sb ss) x)"
    and IX: "length IX ≤ nv (sb ss)"
    and S2: "S2 = (occ_remove_eff ((ss⦇s_queue := s_queue ss @ [x]⦈)⦇sb := strl_eff (sb ss) x (lit_neg y)⦈) (lit_var (lit_neg y)) x)
                 ⦇s_nocc := (s_nocc ss)[nat (lit_neg y) := s_nocc ss ! nat (lit_neg y) - 1], s_eheap := HS, s_eix := IX⦈"
  shows "simp_wfB L B H F R X Z S2 ∧ ok (sb S2) ∧ strk ss S2 x y"
proof -
  let ?l = "lit_neg y" and ?cs = "sb ss"
  let ?c = "strl_eff ?cs x ?l" and ?C = "clits (sb ss) x"
  note W = simp_wfBD[OF w]
  note WF = simp_wfB_facts[OF w us]
  have xR: "x ∈ set (cls ?cs)" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note SL = swfB_strengthen_long[OF W(1) xR l3 W(3) sm W(4), of ?l]
  have aw: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have xa: "x ∈ arefs (ar ?cs)" by (rule swfB_live(3)[OF W(1) xR])
  note CE = str_cl_eff[OF aw xa, where l="?l"]
  have dC: "distinct ?C" by (rule distinct_clits_swfB[OF W(1) xR])
  have sbS: "sb S2 = ?c" using S2 by (simp add: occ_remove_eff_def)
  have clx: "clits ?c x = remove1 ?l ?C" using CE(5)[OF xa] by (simp add: strl_cl)
  have clu: "u ≠ x ⟹ u ∈ arefs (ar ?cs) ⟹ clits ?c u = clits ?cs u ∧ cl ?c u = cl ?cs u" for u
    using CE(2,5) by (simp add: strl_cl)
  have alv: "alive (ar ?c) u = alive (ar ?cs) u" for u using CE(4) by simp
  have arf: "arefs (ar ?c) = arefs (ar ?cs)" using CE(3) by simp
  have mk: "c_mark (cl ?c u) = c_mark (cl ?cs u)" if "alive (ar ?cs) u" for u
  proof (cases "u = x")
    case True then show ?thesis using CE(1) by (simp add: strl_cl str_cl_props)
  next
    case False then show ?thesis using clu that by (simp add: alive_def)
  qed
  have sl: "slive S2 u ⟷ slive ss u" for u using sbS alv mk by (auto simp: slive_def)
  have slf: "slive S2 = slive ss" using sl by blast
  have rm: "remove1 ?l ?C = removeAll ?l ?C" using dC by (simp add: distinct_remove1_removeAll)
  have scur_eq: "scur S2 = map (clits ?c) (filter (slive ss) (cls ?cs)) @ units (root (α ?cs))"
    using sbS slf by (simp add: scur_def α_def rootlen_def)
  have scur0: "scur ss = map (clits ?cs) (filter (slive ss) (cls ?cs)) @ units (root (α ?cs))"
    by (simp add: scur_def)
  have lv_arefs: "slive ss u ⟹ u ∈ arefs (ar ?cs)" for u by (simp add: slive_def alive_def)
  have cur1: "set (scur ss) - {?C} ⊆ set (scur S2)"
  proof
    fix E assume E: "E ∈ set (scur ss) - {?C}"
    then consider (a) u where "u ∈ set (cls ?cs)" "slive ss u" "E = clits ?cs u" | (b) "E ∈ set (units (root (α ?cs)))"
      unfolding scur0 by auto
    then show "E ∈ set (scur S2)"
    proof cases
      case (a u)
      have "u ≠ x" using a E by auto
      then have "clits ?c u = E" using clu[OF _ lv_arefs[OF a(2)]] a by simp
      then show ?thesis using a unfolding scur_eq by force
    qed (auto simp: scur_eq)
  qed
  have cur2: "set (scur S2) ⊆ insert (removeAll ?l ?C) (set (scur ss))"
  proof
    fix E assume "E ∈ set (scur S2)"
    then consider (a) u where "u ∈ set (cls ?cs)" "slive ss u" "E = clits ?c u" | (b) "E ∈ set (units (root (α ?cs)))"
      unfolding scur_eq by auto
    then show "E ∈ insert (removeAll ?l ?C) (set (scur ss))"
    proof cases
      case (a u)
      show ?thesis
      proof (cases "u = x")
        case True then show ?thesis using a clx rm by simp
      next
        case False then show ?thesis using a clu[OF _ lv_arefs[OF a(2)]] unfolding scur0 by auto
      qed
    qed (auto simp: scur0)
  qed
  have cur3: "removeAll ?l ?C ∈ set (scur S2)" using xl xR clx rm unfolding scur_eq by force
  have li0: "linv F (sv ss)" using WF(8) okc .
  have svS: "vE (sv S2) = vE (sv ss)" "velim (sv S2) = velim (sv ss)" "vn (sv S2) = vn (sv ss)"
    "vdec (sv S2) = vdec (sv ss)" "vfroz (sv S2) = vfroz (sv ss)" "vcur (sv S2) = scur S2" "vcur (sv ss) = scur ss"
    using sbS S2 by (simp_all add: sv_def selim_def sfroz_def sdec_def occ_remove_eff_def)
  have fr: "vframe (sv ss) (sv S2)" using svS linvD(6)[OF li0] by (auto simp: vframe_def)
  have Cc: "?C ∈ set (scur ss)" using xl xR unfolding scur0 by auto
  have li: "linv F (sv S2)"
    by (rule linv_strengthen[OF li0 fr, of D ?C y]) (use Dc Cc cur1 cur2 cur3 svS in simp_all)
  have lC: "?l ∈ set ?C" by (rule Dc(3))
  have dvC: "distinct (map lit_var ?C)" by (rule swfB_live(6)[OF W(1) xR])
  have oi0: "occ_ok (nv ?cs) (s_occ ss) (slive ss) (clits ?cs) (arefs (ar ?cs)) (s_dirty_occ ss)"
    using WF(1) by (simp add: occ_inv_def)
  have oo: "occ_ok (nv ?cs) (s_occ (occ_remove_eff ss (lit_var ?l) x)) (slive ss)
                   (λu. if u = x then removeAll ?l (clits ?cs u) else clits ?cs u) (arefs (ar ?cs)) (s_dirty_occ ss)"
    by (rule occ_remove_eff_occ_ok[OF oi0 xl lC dvC]) simp_all
  have oi: "occ_inv S2"
  proof -
    have "occ_ok (nv ?cs) (s_occ (occ_remove_eff ss (lit_var ?l) x)) (slive ss) (clits ?c) (arefs (ar ?cs)) (s_dirty_occ ss)"
      using oo occ_ok_cong_set[of "slive ss" "λu. if u = x then removeAll ?l (clits ?cs u) else clits ?cs u" "clits ?c"]
        clx rm clu lv_arefs by auto
    moreover have "slive S2 = slive ss" using sl by blast
    moreover have "s_occ S2 = s_occ (occ_remove_eff ss (lit_var ?l) x)" "s_dirty_occ S2 = s_dirty_occ ss"
      using S2 by (simp_all add: occ_remove_eff_def)
    ultimately show ?thesis using sbS arf by (simp add: occ_inv_def)
  qed
  have qo: "queue_ok S2" using WF(2) xa arf sbS S2 by (simp add: queue_ok_def occ_remove_eff_def)
  have oe: "occ_ext X S2"
  proof -
    have e: "occ_ext X ss" by (rule WF(3))
    have r: "occ_refs_ok X (set (lrn (sb S2))) (s_occ S2)"
    proof (rule occ_refs_ok_sub[of X "set (lrn ?cs)" "s_occ ss"])
      show "occ_refs_ok X (set (lrn ?cs)) (s_occ ss)" using e by (simp add: occ_ext_def)
      show "length (s_occ S2) = length (s_occ ss)" using S2 by (simp add: occ_remove_eff_def)
      show "∀v<length (s_occ ss). set (fst (s_occ S2 ! v)) ⊆ set (fst (s_occ ss ! v))"
      proof (intro allI impI)
        fix v assume vl: "v < length (s_occ ss)"
        show "set (fst (s_occ S2 ! v)) ⊆ set (fst (s_occ ss ! v))"
          using S2 set_remove1_subset[of x "fst (s_occ ss ! v)"] vl
          by (cases "v = lit_var y") (simp_all add: occ_remove_eff_def nth_list_update_neq)
      qed
      show "set (lrn (sb S2)) ⊆ set (lrn ?cs)" using sbS by simp
    qed
    show ?thesis using r e sbS S2 by (simp add: occ_ext_def occ_remove_eff_def)
  qed
  have sle: "slen_ok S2" using WF(4) sbS S2 by (simp add: slen_ok_def occ_remove_eff_def)
  have lns: "simp_lens S2" using WF(5) sbS S2 IX us by (simp add: simp_lens_def occ_remove_eff_def)
  have xx: "X = {s_tmpunit S2}" "a_xfield (ar (sb S2))" using WF(6,7) sbS S2 by (simp_all add: occ_remove_eff_def)
  have us2: "s_use_simp S2" using us S2 by (simp add: occ_remove_eff_def)
  have wB: "simp_wfB L B H F R X Z S2"
    by (rule simp_wfB_intro[OF _ _ _ us2 oi qo oe sle lns xx]) (use SL W(3) sbS li okc in simp_all)
  have slt: "slits S2 < slits ss"
  proof -
    have "sum_list (map (λr. length (clits ?c r)) (filter (slive ss) (cls ?cs))) <
          sum_list (map (λr. length (clits ?cs r)) (filter (slive ss) (cls ?cs)))"
    proof (rule sum_list_filter_less[where P'="slive ss" and P="slive ss", OF _ xR(1) xl])
      show "∀u∈set (cls ?cs). slive ss u ⟶ slive ss u ∧ length (clits ?c u) ≤ length (clits ?cs u)"
      proof (intro ballI impI conjI)
        fix u assume u: "u ∈ set (cls ?cs)" "slive ss u"
        show "slive ss u" by (rule u(2))
        show "length (clits ?c u) ≤ length (clits ?cs u)"
        proof (cases "u = x")
          case True then show ?thesis using clx by (simp add: length_remove1)
        next
          case False then show ?thesis using clu[OF False lv_arefs[OF u(2)]] by simp
        qed
      qed
      have "length (clits ?c x) < length ?C" using clx lC length_pos_if_in_set[OF lC] by (simp add: length_remove1)
      then show "(¬ slive ss x ∧ 0 < length (clits ?cs x)) ∨ (slive ss x ∧ length (clits ?c x) < length (clits ?cs x))"
        using xl by simp
    qed
    then show ?thesis using sbS slf by (simp add: slits_def)
  qed
  have sk: "strk ss S2 x y"
    unfolding strk_def
  proof (intro conjI allI impI)
    show "s_queue S2 = s_queue ss @ [x]" "s_bwd_assigns S2 = s_bwd_assigns ss" "s_tmpunit S2 = s_tmpunit ss"
      "s_subsumption_lim S2 = s_subsumption_lim ss" "s_use_simp S2 = s_use_simp ss"
      "length (s_occ S2) = length (s_occ ss)" using S2 by (simp_all add: occ_remove_eff_def)
    show "map s_ref (a_slots (ar (sb S2))) = map s_ref (a_slots (ar ?cs))" using sbS by (simp add: sref_str)
    show "nv (sb S2) = nv ?cs" "lrn (sb S2) = lrn ?cs" "prefix (trail ?cs) (trail (sb S2))" using sbS by simp_all
    show "slits S2 < slits ss" by (rule slt)
    show "skeep ss S2" using S2 by (simp add: skeep_def occ_remove_eff_def strl_hc asm_str)
    show "qh (sb S2) = length (trail (sb S2))" if "qh ?cs = length (trail ?cs)" using that sbS by simp
    show "alive (ar ?cs) u" if "alive (ar (sb S2)) u" for u using that alv sbS by simp
    fix u assume u: "u ≠ x" "alive (ar ?cs) u"
    have ua: "u ∈ arefs (ar ?cs)" using u(2) by (simp add: alive_def)
    show "alive (ar (sb S2)) u" using u alv sbS by simp
    show "slive S2 u = slive ss u" by (rule sl)
    show "c_mark (cl (sb S2) u) = c_mark (cl ?cs u)" "mset (clits (sb S2) u) = mset (clits ?cs u)"
      using clu[OF u(1) ua] sbS by simp_all
  next
    assume "slive S2 x"
    show "set (clits (sb S2) x) = set ?C - {lit_neg y}" using clx sbS dC by (simp add: set_remove1_eq)
  next
    fix v
    show "fst (s_occ S2 ! v) = fst (s_occ ss ! v) ∨
          (v = lit_var y ∧ fst (s_occ S2 ! v) = remove1 x (fst (s_occ ss ! v)))"
    proof (cases "v = lit_var y")
      case True
      then show ?thesis using S2
        by (cases "v < length (s_occ ss)") (simp_all add: occ_remove_eff_def list_update_beyond)
    next
      case False
      then show ?thesis using S2 by (simp add: occ_remove_eff_def nth_list_update_neq)
    qed
  qed
  show ?thesis using wB okc sbS sk by simp
qed

section ‹Arena references are sorted›

text ‹Under ‹arena_wf'› the references of the slots are strictly increasing
  (each slot has at least one word), so the reference list is determined by
  the set of references.›
lemma sum_take_less:
  fixes xs :: "nat list"
  assumes "i < j" "j ≤ length xs" "0 < xs ! i"
  shows "sum_list (take i xs) < sum_list (take j xs)"
proof -
  have e: "take j xs = take i xs @ take (j - i) (drop i xs)" using assms(1)
    by (metis le_add_diff_inverse less_imp_le take_add)
  have d: "drop i xs = xs ! i # drop (Suc i) xs" using assms(1,2) by (simp add: Cons_nth_drop_Suc)
  have "take (j - i) (drop i xs) = xs ! i # take (j - i - 1) (drop (Suc i) xs)"
    using assms(1) d by (cases "j - i") simp_all
  then show ?thesis using e assms(3) by simp
qed

lemma sref_sorted:
  assumes aw: "arena_wf' A"
  shows "sorted_wrt (<) (map s_ref (a_slots A))"
  unfolding sorted_wrt_iff_nth_less
proof (intro allI impI)
  fix i j assume ij: "i < j" "j < length (map s_ref (a_slots A))"
  let ?S = "a_slots A"
  have j: "j < length ?S" and i: "i < length ?S" using ij by simp_all
  have u: "k < length ?S ⟹ unat (s_ref (?S ! k)) = sum_list (map s_aw (take k ?S))" for k
    using aw by (simp add: arena_wf'_def)
  have pos: "0 < s_aw (?S ! i)" using aw i by (fastforce simp: arena_wf'_def csize_def)
  have "sum_list (take i (map s_aw ?S)) < sum_list (take j (map s_aw ?S))"
    by (rule sum_take_less) (use ij pos i in simp_all)
  then have "unat (s_ref (?S ! i)) < unat (s_ref (?S ! j))" using u[OF i] u[OF j] by (simp add: take_map)
  then show "map s_ref ?S ! i < map s_ref ?S ! j" using i j by (simp add: word_less_nat_alt)
qed

lemma sref_eq_wf:
  assumes "arena_wf' A" "arena_wf' A'" "arefs A' = arefs A"
  shows "map s_ref (a_slots A') = map s_ref (a_slots A)"
  by (rule strict_sorted_equal[OF sref_sorted[OF assms(1)] sref_sorted[OF assms(2)]])
     (use assms(3) in ‹simp add: arefs_def›)


section ‹The size-2 branch and the unit case›

lemma rml_fst: "rml L n ss ss' ⟹ fst (s_occ ss' ! v) = fst (s_occ ss ! v)"
proof (induct L arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons l L)
  obtain s1 where a: "rml_step l n ss s1" "rml L n s1 ss'" using Cons.prems by auto
  have "fst (s_occ s1 ! v) = fst (s_occ ss ! v)"
    using a(1) unfolding rml_step_def Let_def smudge_eff_def
    by (cases "v = lit_var l"; cases "lit_var l < length (s_occ ss)")
       (auto simp: nth_list_update_neq list_update_beyond)
  then show ?case using Cons.hyps[OF a(2)] by simp
qed

lemma rml_sel:
  "rml L n ss ss' ⟹ s_queue ss' = s_queue ss ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ s_tmpunit ss' = s_tmpunit ss ∧
     s_subsumption_lim ss' = s_subsumption_lim ss ∧ s_use_simp ss' = s_use_simp ss ∧ s_ecl ss' = s_ecl ss ∧
     s_elim ss' = s_elim ss ∧ s_frozen ss' = s_frozen ss ∧ sb ss' = sb ss ∧ length (s_occ ss') = length (s_occ ss)"
proof (induct L arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons l L)
  obtain s1 where a: "rml_step l n ss s1" "rml L n s1 ss'" using Cons.prems by auto
  have "s_queue s1 = s_queue ss ∧ s_bwd_assigns s1 = s_bwd_assigns ss ∧ s_tmpunit s1 = s_tmpunit ss ∧
     s_subsumption_lim s1 = s_subsumption_lim ss ∧ s_use_simp s1 = s_use_simp ss ∧ s_ecl s1 = s_ecl ss ∧
     s_elim s1 = s_elim ss ∧ s_frozen s1 = s_frozen ss ∧ sb s1 = sb ss ∧ length (s_occ s1) = length (s_occ ss)"
    using a(1) unfolding rml_step_def Let_def smudge_eff_def by (auto split: if_splits)
  then show ?case using Cons.hyps[OF a(2)] by simp
qed

text ‹The simplifier parts of the state after the size-2 branch (removal by
  ‹rml›, then any base ‹c› that has the removed clause dead and the other
  clauses unchanged up to literal order).›
lemma str_two_parts:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) (ss⦇s_queue := s_queue ss @ [x]⦈) ss1"
    and cl: "cls c = cls (sb ss)" and lr: "lrn c = lrn (sb ss)" and nvc: "nv c = nv (sb ss)" and dc: "dec c = dec (sb ss)"
    and af: "arefs (ar c) = arefs (ar (sb ss))" and xf: "a_xfield (ar c) = a_xfield (ar (sb ss))"
    and al: "⋀u. alive (ar c) u ⟷ alive (ar (sb ss)) u ∧ u ≠ x"
    and mk: "⋀u. u ≠ x ⟹ u ∈ arefs (ar (sb ss)) ⟹
               c_mark (cl c u) = c_mark (cl (sb ss) u) ∧ mset (clits c u) = mset (clits (sb ss) u)"
  defines "S ≡ ss1⦇sb := c⦈"
  shows "occ_inv S" "queue_ok S" "occ_ext X S" "slen_ok S" "simp_lens S" "X = {s_tmpunit S}" "a_xfield (ar (sb S))"
    "s_use_simp S" "⋀u. slive S u ⟷ slive ss u ∧ u ≠ x"
    "vE (sv S) = vE (sv ss)" "velim (sv S) = velim (sv ss)" "vn (sv S) = vn (sv ss)"
    "vdec (sv S) = vdec (sv ss)" "vfroz (sv S) = vfroz (sv ss)"
    "s_queue S = s_queue ss @ [x]" "s_bwd_assigns S = s_bwd_assigns ss" "s_tmpunit S = s_tmpunit ss"
    "s_subsumption_lim S = s_subsumption_lim ss" "length (s_occ S) = length (s_occ ss)"
    "⋀v. fst (s_occ S ! v) = fst (s_occ ss ! v)"
    "s_frozen S = s_frozen ss" "s_elim S = s_elim ss" "s_use_elim S = s_use_elim ss"
    "s_use_asymm S = s_use_asymm ss" "s_use_rcheck S = s_use_rcheck ss"
proof -
  let ?cs = "sb ss" and ?sq = "ss⦇s_queue := s_queue ss @ [x]⦈"
  note W = simp_wfBD[OF w]
  note WF = simp_wfB_facts[OF w us]
  have xR: "x ∈ set (cls ?cs)" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  have xa: "x ∈ arefs (ar ?cs)" by (rule swfB_live(3)[OF W(1) xR])
  have oi0: "occ_ok (nv ?cs) (s_occ ss) (slive ss) (clits ?cs) (arefs (ar ?cs)) (s_dirty_occ ss)"
    using WF(1) by (simp add: occ_inv_def)
  note O = occ_okD[OF oi0]
  have lo: "length (s_occ ss) = nv ?cs" by (rule O(1))
  have vx: "∀l∈set (clits ?cs x). valid_lit (nv ?cs) l" by (rule swfB_live(5)[OF W(1) xR])
  have lvo: "∀l∈set (clits (sb ?sq) x). lit_var l < length (s_occ ?sq)" using vx lo by (simp add: valid_lit_def)
  have rmq: "rml (clits (sb ?sq) x) (nv (sb ?sq)) ?sq ss1" using rm by simp
  have RO: "rml_ok (clits ?cs x) (nv ?cs) ?sq ss1" using rml_ok[OF rmq lvo] by simp
  obtain N OC D HS IX where e1: "ss1 = ?sq⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    and P0: "length N = length (s_nocc ?sq)" "length OC = length (s_occ ?sq)"
      "∀v<length OC. fst (OC ! v) = fst (s_occ ?sq ! v) ∧ snd (OC ! v) = (snd (s_occ ?sq ! v) ∨ v ∈ lit_var ` set (clits ?cs x))"
      "set (s_dirty_occ ?sq) ⊆ set D" "set D ⊆ set (s_dirty_occ ?sq) ∪ int ` lit_var ` set (clits ?cs x)"
      "(∀v<length (s_occ ?sq). snd (s_occ ?sq ! v) ⟶ int v ∈ set (s_dirty_occ ?sq)) ⟶
       (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)"
      "clits ?cs x = [] ⟶ IX = s_eix ?sq" "clits ?cs x ≠ [] ⟶ length IX ≤ nv ?cs"
    using RO unfolding rml_ok_def by blast
  have P: "length N = length (s_nocc ss)" "length OC = length (s_occ ss)"
      "∀v<length OC. fst (OC ! v) = fst (s_occ ss ! v) ∧ snd (OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set (clits ?cs x))"
      "set (s_dirty_occ ss) ⊆ set D" "set D ⊆ set (s_dirty_occ ss) ∪ int ` lit_var ` set (clits ?cs x)"
      "(∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
       (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)"
      "clits ?cs x = [] ⟶ IX = s_eix ss" "clits ?cs x ≠ [] ⟶ length IX ≤ nv ?cs"
    using P0 by simp_all
  have P7: "length IX ≤ nv ?cs" using P(8) swfB_live(4)[OF W(1) xR] by auto
  have eS: "S = ss⦇s_queue := s_queue ss @ [x], sb := c, s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    using e1 by (simp add: S_def)
  have mka: "⋀u. alive (ar ?cs) u ⟹ u ≠ x ⟹ c_mark (cl c u) = c_mark (cl ?cs u) ∧ set (clits c u) = set (clits ?cs u)"
    using mk by (metis alive_def set_mset_mset)
  show SL: "slive S u ⟷ slive ss u ∧ u ≠ x" for u
    using al mka eS cl by (auto simp: slive_def)
  have oo: "occ_ok (nv ?cs) OC (slive S) (clits ?cs) (arefs (ar ?cs)) D"
  proof (rule occ_remove[OF oi0, where r=x])
    show "length OC = nv ?cs" using P(2) lo by simp
    show "∀v<nv ?cs. fst (OC ! v) = fst (s_occ ss ! v) ∧ (snd (s_occ ss ! v) ⟶ snd (OC ! v)) ∧
            (v ∈ lit_var ` set (clits ?cs x) ⟶ snd (OC ! v)) ∧ (snd (OC ! v) ⟶ int v ∈ set D)"
      using P(2,3) P(6) O(9) lo by auto
    show "∀u. slive S u ⟶ slive ss u ∧ clits ?cs u = clits ?cs u" using SL by simp
    show "∀u. slive ss u ∧ ¬ slive S u ⟶ u = x" using SL by simp
  qed simp
  have ck: "∀u. slive S u ⟶ set (clits c u) = set (clits ?cs u)"
    using SL mka by (auto simp: slive_def)
  show "occ_inv S" using oo occ_ok_cong_set[of "slive S" "clits c" "clits ?cs"] ck eS af nvc
    by (simp add: occ_inv_def)
  show "queue_ok S" using WF(2) xa af eS by (simp add: queue_ok_def)
  show "occ_ext X S"
  proof -
    have e: "occ_ext X ss" by (rule WF(3))
    have r: "occ_refs_ok X (set (lrn (sb S))) (s_occ S)"
      by (rule occ_refs_ok_sub[of X "set (lrn ?cs)" "s_occ ss"]) (use e P(2,3) eS lr in ‹auto simp: occ_ext_def›)
    have d: "dirty_ok (nv (sb S)) (s_dirty_occ S)"
      using e P(5) eS vx nvc by (fastforce simp: occ_ext_def dirty_ok_def valid_lit_def)
    show ?thesis using r d e eS nvc by (simp add: occ_ext_def)
  qed
  show "slen_ok S" using WF(4) eS nvc by (simp add: slen_ok_def)
  show "simp_lens S" using WF(5) eS nvc P(1) P7 us by (simp add: simp_lens_def)
  show "X = {s_tmpunit S}" "a_xfield (ar (sb S))" "s_use_simp S" using WF(6,7) eS xf us by simp_all
  show "vE (sv S) = vE (sv ss)" "velim (sv S) = velim (sv ss)" "vn (sv S) = vn (sv ss)"
    "vdec (sv S) = vdec (sv ss)" "vfroz (sv S) = vfroz (sv ss)"
    using eS nvc dc by (simp_all add: sv_def selim_def sfroz_def sdec_def)
  show "s_queue S = s_queue ss @ [x]" "s_bwd_assigns S = s_bwd_assigns ss" "s_tmpunit S = s_tmpunit ss"
    "s_subsumption_lim S = s_subsumption_lim ss" "length (s_occ S) = length (s_occ ss)"
    using eS P(2) by simp_all
  show "fst (s_occ S ! v) = fst (s_occ ss ! v)" for v
    using rml_fst[OF rmq, of v] by (simp add: S_def)
  show "s_frozen S = s_frozen ss" "s_elim S = s_elim ss" "s_use_elim S = s_use_elim ss"
    "s_use_asymm S = s_use_asymm ss" "s_use_rcheck S = s_use_rcheck ss"
    using eS by simp_all
qed

lemma remove_sel2[simp]: "nv (remove_eff cs r) = nv cs" "dec (remove_eff cs r) = dec cs"
  by (cases "locked (detach_eff cs r) r"; simp add: remove_eff_def detach_eff_def Let_def)+

text ‹The state after the size-2 branch: removal of ‹x›, then strengthening of
  its freed slot by ‹l = lit_neg y›, leaving the unit literal ‹u›.›
lemma str_unit_c1:
  assumes w: "simp_wfB L B H F R X Z ss" and xl: "slive ss x" and l2: "length (clits (sb ss) x) = 2"
    and lC: "lit_neg y ∈ set (clits (sb ss) x)"
  defines "c1 ≡ str_eff (remove_eff (sb ss) x) x (lit_neg y)"
  assumes u_def: "u = clits c1 x ! 0"
  shows "clits c1 x = [u]" "removeAll (lit_neg y) (clits (sb ss) x) = [u]" "set (clits (sb ss) x) = {lit_neg y, u}" "u ≠ lit_neg y" "lit_var u ≠ lit_var y"
    "valid_lit (nv (sb ss)) u"
    "swfB L B H (insert x R) X Z c1" "bfree L B (insert x R) c1"
    "cls c1 = cls (sb ss)" "lrn c1 = lrn (sb ss)" "nv c1 = nv (sb ss)" "dec c1 = dec (sb ss)"
    "trail c1 = trail (sb ss)" "tlim c1 = []" "ok c1 = ok (sb ss)" "lvl c1 = lvl (sb ss)"
    "arefs (ar c1) = arefs (ar (sb ss))" "a_xfield (ar c1) = a_xfield (ar (sb ss))"
    "⋀v. alive (ar c1) v ⟷ alive (ar (sb ss)) v ∧ v ≠ x"
    "⋀v. v ≠ x ⟹ v ∈ arefs (ar (sb ss)) ⟹ cl c1 v = cl (sb ss) v ∧ clits c1 v = clits (sb ss) v"
proof -
  let ?cs = "sb ss" and ?l = "lit_neg y" and ?C = "clits (sb ss) x" and ?d = "remove_eff (sb ss) x"
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls ?cs)" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  have aw: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have xa: "x ∈ arefs (ar ?cs)" by (rule swfB_live(3)[OF W(1) xR])
  note RA = remove_alive_w2[OF aw xa]
  have lk: "locked ?cs x ⟹ lv ?cs (lit_var (clits ?cs x ! 0)) = 0" by (rule lk_root[OF swfBD(3)[OF W(1)] W(3)])
  have wr: "swfB L B H (insert x R) X Z ?d" by (rule swfB_remove[OF W(1) xR lk])
  have aw1: "arena_wf' (ar ?d)" by (rule SW5_arena[OF swfBD(6)[OF wr]])
  have xa1: "x ∈ arefs (ar ?d)" using xa RA(1) by simp
  note CE = str_cl_eff[OF aw1 xa1, where l="?l"]
  have vC: "∀z∈set ?C. valid_lit (nv ?cs) z" by (rule swfB_live(5)[OF W(1) xR])
  have dvC: "distinct (map lit_var ?C)" by (rule swfB_live(6)[OF W(1) xR])
  have dC: "distinct ?C" using dvC distinct_map by blast
  have cx: "clits c1 x = remove1 ?l ?C" using CE(5)[OF xa1] by (simp add: c1_def)
  obtain a b where ab: "?C = [a, b]" using l2 by (metis length_0_conv length_Suc_conv numeral_2_eq_2)
  have r1: "length (remove1 ?l ?C) = 1" using l2 lC by (simp add: length_remove1)
  show cu: "clits c1 x = [u]" using cx r1 unfolding u_def by (cases "remove1 ?l ?C"; simp)
  show "removeAll ?l ?C = [u]" using cu cx dC by (simp add: distinct_remove1_removeAll)
  have uin: "u ∈ set ?C" "u ≠ ?l" using cu cx dC by (simp_all add: set_remove1_eq) (metis list.set_intros(1) set_remove1_eq dC Diff_iff singletonI)+
  show "set ?C = {?l, u}" using ab lC uin by auto
  show "u ≠ ?l" by (rule uin(2))
  show "lit_var u ≠ lit_var y"
  proof
    assume "lit_var u = lit_var y"
    then have "lit_var u = lit_var ?l" by simp
    then have "u = ?l" using distinct_var_eq[OF dvC uin(1) lC] by blast
    then show False using uin(2) by simp
  qed
  show "valid_lit (nv ?cs) u" using vC uin(1) by blast
  have pos: "∀z∈set (clits ?d x). 0 ≤ z" using vC by (auto simp: valid_lit_def lit_ok_def)
  show "swfB L B H (insert x R) X Z c1" unfolding c1_def by (rule swfB_str_freed(1)[OF wr _ pos]) simp
  show "bfree L B (insert x R) c1" unfolding c1_def
    by (rule swfB_str_freed(2)[OF wr _ pos bfree_remove[OF W(1) W(4) xR]]) simp
  show "cls c1 = cls ?cs" "lrn c1 = lrn ?cs" "nv c1 = nv ?cs" "dec c1 = dec ?cs" "trail c1 = trail ?cs"
    "tlim c1 = []" "ok c1 = ok ?cs" "lvl c1 = lvl ?cs" "a_xfield (ar c1) = a_xfield (ar ?cs)"
    using W(3) by (simp_all add: c1_def)
  show "arefs (ar c1) = arefs (ar ?cs)" using CE(3) RA(1) by (simp add: c1_def)
  show "alive (ar c1) v ⟷ alive (ar ?cs) v ∧ v ≠ x" for v using CE(4) RA(2) by (simp add: c1_def)
  show "cl c1 v = cl ?cs v ∧ clits c1 v = clits ?cs v" if "v ≠ x" "v ∈ arefs (ar ?cs)" for v
    using CE(2)[OF that(1)] RA(3)[OF that(2,1)] RA(1) that by (simp add: c1_def clits_def)
qed

lemma bfree_frame:
  assumes bf: "bfree L B R c" and cl: "cls c' = cls c" and pf: "prefix (trail c) (trail c')"
    and b: "B ≤ length (trail c)"
    and ms: "∀r∈set (cls c). r ∉ R ⟶ mset (clits c' r) = mset (clits c r)"
  shows "bfree L B R c'"
  unfolding bfree_def
proof (intro ballI impI)
  fix r l assume r: "r ∈ set (cls c')" "r ∉ R" "small L c' r" and l: "l ∈ set (clits c' r)"
  have rc: "r ∈ set (cls c)" using r cl by simp
  have m: "mset (clits c' r) = mset (clits c r)" using ms rc r(2) by blast
  have "small L c r" using r(3) m by (simp add: small_def) (metis size_mset)
  moreover have "l ∈ set (clits c r)" using l m by (metis set_mset_mset)
  moreover have "take B (trail c') = take B (trail c)" using pf b by (auto simp: prefix_def)
  ultimately show "lit_neg l ∉ set (take B (trail c'))" using bf rc r(2) unfolding bfree_def by simp
qed

lemma slive_okb[simp]: "slive (S⦇sb := (sb S)⦇ok := b⦈⦈) = slive S"
  by (simp add: slive_def fun_eq_iff cl_def alive_def)

lemma occ_inv_okb[simp]: "occ_inv (S⦇sb := (sb S)⦇ok := b⦈⦈) = occ_inv S"
  by (simp add: occ_inv_def clits_def cl_def)

lemma queue_ok_okb[simp]: "queue_ok (S⦇sb := (sb S)⦇ok := b⦈⦈) = queue_ok S"
  by (simp add: queue_ok_def)

text ‹From the parts of the simplifier invariant, a base satisfying ‹swf_m7›
  and an unsatisfiable formula: ‹simp_wf_full› after the caller's
  ‹ok := false›.›
lemma simp_wf_full_okF_intro:
  assumes m7: "swf_m7 H R X Z (sb S)" and us: "s_use_simp S" and ns: "¬ satisfiable F"
    and oi: "occ_inv S" and qo: "queue_ok S" and oe: "occ_ext X S" and sl: "slen_ok S" and ln: "simp_lens S"
    and xx: "X = {s_tmpunit S}" "a_xfield (ar (sb S))"
  shows "simp_wf_full H F R X Z (okF S)"
proof -
  have sw: "swf H R X Z (sb (okF S))" using m7 by (simp add: okF_def swf_m7_okF)
  have si: "simp_inv F (okF S)" using ns oi qo us by (simp add: simp_inv_def okF_def)
  have "simp_wf H F R X Z (okF S)" using sw si xx by (simp add: simp_wf_def okF_def)
  then have "simp_wf_occ H F R X Z (okF S)" using sl oe
    by (simp add: simp_wf_occ_def okF_def slen_ok_def occ_ext_def)
  then show ?thesis using ln by (simp add: simp_wf_full_def okF_def simp_lens_def)
qed

text ‹The unit literal is false at root: ‹F› is unsatisfiable (‹F› entails
  the strengthened clause ‹[u]› and the root unit ‹[lit_neg u]›).›
lemma str_unit_false:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and okc: "ok (sb ss)"
    and xl: "slive ss x" and l2: "length (clits (sb ss) x) = 2"
    and Dc: "D ∈ set (scur ss)" "y ∈ set D" "lit_neg y ∈ set (clits (sb ss) x)" "set D - {y} ⊆ set (clits (sb ss) x)"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) (ss⦇s_queue := s_queue ss @ [x]⦈) ss1"
    and u_def: "u = clits (str_eff (remove_eff (sb ss) x) x (lit_neg y)) x ! 0"
    and nf: "lit_neg u ∈ set (trail (sb ss))"
  shows "¬ satisfiable F ∧ simp_wf_full H F (insert x R) X Z (okF (ss1⦇sb := str_eff (remove_eff (sb ss) x) x (lit_neg y)⦈)) ∧
    ukeep ss (ss1⦇sb := str_eff (remove_eff (sb ss) x) x (lit_neg y)⦈)"
proof -
  let ?cs = "sb ss" and ?C = "clits (sb ss) x" and ?c1 = "str_eff (remove_eff (sb ss) x) x (lit_neg y)"
  note W = simp_wfBD[OF w]
  note U = str_unit_c1[OF w xl l2 Dc(3) u_def]
  have li0: "linv F (sv ss)" using simp_wfB_facts(8)[OF w us okc] .
  define V' where "V' = (sv ss)⦇vcur := [u] # scur ss⦈"
  have fr: "vframe (sv ss) V'" using linvD(6)[OF li0] by (auto simp: vframe_def V'_def)
  have Cc: "?C ∈ set (scur ss)" using xl by (simp add: scur_def slive_def)
  have L': "linv F V'"
    by (rule linv_strengthen[OF li0 fr, of D ?C y]) (use Dc Cc U(2) in ‹auto simp: V'_def sv_def›)
  have e1: "F ⊨c [u]" using linvD(4)[OF L'] by (simp add: V'_def)
  have "[lit_neg u] ∈ set (scur ss)" using nf W(3) by (simp add: scur_def α_def rootlen_def units_def)
  then have e2: "F ⊨c [lit_neg u]" using linvD(4)[OF li0] by (simp add: sv_def)
  have ns: "¬ satisfiable F"
  proof
    assume "satisfiable F"
    then obtain σ where "models σ F" by (auto simp: satisfiable_def)
    then have "clause_true σ [u]" "clause_true σ [lit_neg u]" using e1 e2 by (auto simp: entails_def)
    then show False by (simp add: clause_true_def)
  qed
  let ?c = "?c1"
  note P = str_two_parts[OF w us xl rm, of ?c]
  have P': "occ_inv (ss1⦇sb := ?c⦈)" "queue_ok (ss1⦇sb := ?c⦈)" "occ_ext X (ss1⦇sb := ?c⦈)" "slen_ok (ss1⦇sb := ?c⦈)"
    "simp_lens (ss1⦇sb := ?c⦈)" "X = {s_tmpunit (ss1⦇sb := ?c⦈)}" "a_xfield (ar (sb (ss1⦇sb := ?c⦈)))"
    "s_use_simp (ss1⦇sb := ?c⦈)"
    using P(1-8) U by (simp_all add: clits_def)
  have m7: "swf_m7 H (insert x R) X Z ?c1" using U(7) by (simp add: swfB_def)
  have "simp_wf_full H F (insert x R) X Z (okF (ss1⦇sb := ?c1⦈))"
    by (rule simp_wf_full_okF_intro[OF _ _ ns]) (use m7 P' in simp_all)
  moreover have P'': "s_queue (ss1⦇sb := ?c⦈) = s_queue ss @ [x]" "s_tmpunit (ss1⦇sb := ?c⦈) = s_tmpunit ss"
    "s_frozen (ss1⦇sb := ?c⦈) = s_frozen ss" "s_elim (ss1⦇sb := ?c⦈) = s_elim ss"
    "s_use_elim (ss1⦇sb := ?c⦈) = s_use_elim ss" "s_use_asymm (ss1⦇sb := ?c⦈) = s_use_asymm ss"
    "s_use_rcheck (ss1⦇sb := ?c⦈) = s_use_rcheck ss"
    using P(15,17,21-25) U by (simp_all add: clits_def)
  moreover have "ukeep ss (ss1⦇sb := ?c1⦈)"
    using P'' P'(8) us U(10-14) W(3) xl
    by (simp add: ukeep_def skeep_def str_hc remove_cfg asm_str)
  ultimately show ?thesis using ns by simp
qed

text ‹The unit literal is not false: it is already true (no enqueue) or it is
  enqueued at root.›
lemma str_unit_c2:
  assumes w: "simp_wfB L B H F R X Z ss" and okc: "ok (sb ss)"
    and xl: "slive ss x" and l2: "length (clits (sb ss) x) = 2" and lC: "lit_neg y ∈ set (clits (sb ss) x)"
    and Bt: "B ≤ length (trail (sb ss))"
    and u_def: "u = clits (str_eff (remove_eff (sb ss) x) x (lit_neg y)) x ! 0"
    and nf: "lit_neg u ∉ set (trail (sb ss))"
    and c2: "c2 = (if u ∈ set (trail (sb ss)) then str_eff (remove_eff (sb ss) x) x (lit_neg y)
                   else enq (str_eff (remove_eff (sb ss) x) x (lit_neg y)) u cref_undef)"
  shows "u ∉ set (trail (sb ss)) ⟹ enq_pre (str_eff (remove_eff (sb ss) x) x (lit_neg y)) u"
    "swfB L B H (insert x R) X Z c2" "bfree L B (insert x R) c2" "ok c2" "tlim c2 = []"
    "u ∈ set (trail c2)" "prefix (trail (sb ss)) (trail c2)" "B ≤ length (trail c2)"
    "cls c2 = cls (sb ss)" "lrn c2 = lrn (sb ss)" "nv c2 = nv (sb ss)" "dec c2 = dec (sb ss)"
    "arefs (ar c2) = arefs (ar (sb ss))" "a_xfield (ar c2) = a_xfield (ar (sb ss))"
    "⋀v. alive (ar c2) v ⟷ alive (ar (sb ss)) v ∧ v ≠ x"
    "⋀v. v ≠ x ⟹ v ∈ arefs (ar (sb ss)) ⟹ cl c2 v = cl (sb ss) v ∧ clits c2 v = clits (sb ss) v"
    "trail c2 = trail (sb ss) ∨ trail c2 = trail (sb ss) @ [u]"
    "hooks c2 = hooks (sb ss)" "cfg c2 = cfg (sb ss)"
proof -
  let ?c1 = "str_eff (remove_eff (sb ss) x) x (lit_neg y)"
  note U = str_unit_c1[OF w xl l2 lC u_def]
  have W01: "W0 ?c1" "W1 ?c1" using swfBD(1,2)[OF U(7)] by simp_all
  have vu: "valid_lit (nv ?c1) u" using U(6,11) by simp
  show pre: "enq_pre ?c1 u" if "u ∉ set (trail (sb ss))"
    using assigned_lit_cases[OF W01 vu] that nf U(13) U(6) by (simp add: enq_pre_def true_lit_def false_lit_def)
  have ro: "reason_ok (SD (insert x R) ?c1) u cref_undef" using U(14) by (simp add: reason_ok_def dl_def)
  have bx: "bfree L B (insert x R) (enq ?c1 u cref_undef)"
    by (rule bfree_frame[OF U(8)]) (use Bt U(13) in ‹simp_all add: enq_def clits_def cl_def›)
  show "swfB L B H (insert x R) X Z c2" using U(7) swfB_enq[OF U(7) pre ro] c2 by simp
  show "bfree L B (insert x R) c2" using U(8) bx c2 by simp
  show "ok c2" "tlim c2 = []" "u ∈ set (trail c2)" "prefix (trail (sb ss)) (trail c2)" "B ≤ length (trail c2)"
    "cls c2 = cls (sb ss)" "lrn c2 = lrn (sb ss)" "nv c2 = nv (sb ss)" "dec c2 = dec (sb ss)"
    "arefs (ar c2) = arefs (ar (sb ss))" "a_xfield (ar c2) = a_xfield (ar (sb ss))"
    "trail c2 = trail (sb ss) ∨ trail c2 = trail (sb ss) @ [u]"
    using c2 U(9-18) okc Bt by (simp_all add: enq_def)
  show "alive (ar c2) v ⟷ alive (ar (sb ss)) v ∧ v ≠ x" for v using c2 U(19) by (simp add: enq_def)
  show "cl c2 v = cl (sb ss) v ∧ clits c2 v = clits (sb ss) v" if "v ≠ x" "v ∈ arefs (ar (sb ss))" for v
    using c2 U(20)[OF that] by (simp add: enq_def cl_def clits_def)
  show "hooks c2 = hooks (sb ss)" "cfg c2 = cfg (sb ss)" using c2 by (simp_all add: enq_def str_hc remove_cfg)
qed

text ‹After the unit enqueue (or with the unit already true), root propagation
  (under the exemption of ‹wl_invB›): on a fixpoint the post-condition of
  ‹str_hyp› (‹simp_wfB›, ‹ok›, ‹strk›); on a conflict ‹F› is unsatisfiable.›
lemma str_unit_prop:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and okc: "ok (sb ss)" and ln: "lrn (sb ss) = []"
    and xl: "slive ss x" and l2: "length (clits (sb ss) x) = 2"
    and Dc: "D ∈ set (scur ss)" "y ∈ set D" "lit_neg y ∈ set (clits (sb ss) x)" "set D - {y} ⊆ set (clits (sb ss) x)"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) (ss⦇s_queue := s_queue ss @ [x]⦈) ss1"
    and Bt: "B ≤ length (trail (sb ss))"
    and u_def: "u = clits (str_eff (remove_eff (sb ss) x) x (lit_neg y)) x ! 0"
    and nf: "lit_neg u ∉ set (trail (sb ss))"
    and c2: "c2 = (if u ∈ set (trail (sb ss)) then str_eff (remove_eff (sb ss) x) x (lit_neg y)
                   else enq (str_eff (remove_eff (sb ss) x) x (lit_neg y)) u cref_undef)"
    and pp: "SPropagateE.spg_post ex H (insert x R) X Z c2 c3 cr"
    and pu: "cr = cref_undef ⟹ swfB L B H (insert x R) X Z c3"
    and pc: "cr ≠ cref_undef ⟹ swf_m7 H (insert x R) X Z c3"
    and pq: "cr = cref_undef ⟹ qh c3 = length (trail c3)"
  shows "cr = cref_undef ⟹ simp_wfB L B H F (insert x R) X Z (ss1⦇sb := c3⦈) ∧ ok c3 ∧ strk ss (ss1⦇sb := c3⦈) x y"
    "cr ≠ cref_undef ⟹ ¬ satisfiable F ∧ simp_wf_full H F (insert x R) X Z (okF (ss1⦇sb := c3⦈)) ∧ ukeep ss (ss1⦇sb := c3⦈)"
proof -
  let ?cs = "sb ss" and ?C = "clits (sb ss) x" and ?R' = "insert x R"
  let ?Sa = "ss1⦇sb := c2⦈" and ?S = "ss1⦇sb := c3⦈"
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls ?cs)" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note U = str_unit_c1[OF w xl l2 Dc(3) u_def]
  note V = str_unit_c2[OF w okc xl l2 Dc(3) Bt u_def nf c2]
  have mk2: "c_mark (cl c2 v) = c_mark (cl ?cs v) ∧ mset (clits c2 v) = mset (clits ?cs v)"
    if "v ≠ x" "v ∈ arefs (ar ?cs)" for v using V(16)[OF that] by simp
  note P2 = str_two_parts[OF w us xl rm V(9-14) V(15) mk2]
  have li0: "linv F (sv ss)" using simp_wfB_facts(8)[OF w us okc] .
  have fra: "vframe (sv ss) (sv ?Sa)" using P2(10-14) linvD(6)[OF li0] by (auto simp: vframe_def)
  have rt2: "root (α c2) = trail c2" using V(5) by (simp add: α_def rootlen_def)
  have rt0: "root (α ?cs) = trail ?cs" using W(3) by (simp add: α_def rootlen_def)
  have scA: "scur ?Sa = map (clits c2) (filter (slive ?Sa) (cls ?cs)) @ units (trail c2)"
    using V(9) rt2 by (simp add: scur_def)
  have sc0: "scur ss = map (clits ?cs) (filter (slive ss) (cls ?cs)) @ units (trail ?cs)"
    using rt0 by (simp add: scur_def)
  have lva: "slive ss v ⟹ v ∈ arefs (ar ?cs)" for v by (simp add: slive_def alive_def)
  have ptr: "set (trail ?cs) ⊆ set (trail c2)" using V(7) by (metis prefix_def set_append Un_upper1)
  have cur1: "set (scur ss) - {?C} ⊆ set (scur ?Sa)"
  proof
    fix E assume E: "E ∈ set (scur ss) - {?C}"
    then consider (a) v where "v ∈ set (cls ?cs)" "slive ss v" "E = clits ?cs v" | (b) z where "z ∈ set (trail ?cs)" "E = [z]"
      unfolding sc0 by (auto simp: units_def)
    then show "E ∈ set (scur ?Sa)"
    proof cases
      case (a v)
      have vx: "v ≠ x" using a E by auto
      have "clits c2 v = E" using V(16)[OF vx lva[OF a(2)]] a by simp
      moreover have "slive ?Sa v" using P2(9) a vx by simp
      ultimately show ?thesis using a unfolding scA by force
    next
      case (b z) then show ?thesis using ptr unfolding scA by (auto simp: units_def)
    qed
  qed
  have cur2: "set (scur ?Sa) ⊆ insert (removeAll (lit_neg y) ?C) (set (scur ss))"
  proof
    fix E assume "E ∈ set (scur ?Sa)"
    then consider (a) v where "v ∈ set (cls ?cs)" "slive ?Sa v" "E = clits c2 v" | (b) z where "z ∈ set (trail c2)" "E = [z]"
      unfolding scA by (auto simp: units_def)
    then show "E ∈ insert (removeAll (lit_neg y) ?C) (set (scur ss))"
    proof cases
      case (a v)
      have sv: "slive ss v" "v ≠ x" using P2(9) a(2) by simp_all
      have "clits c2 v = clits ?cs v" using V(16)[OF sv(2) lva[OF sv(1)]] by simp
      then show ?thesis using a sv unfolding sc0 by force
    next
      case (b z)
      then have "z ∈ set (trail ?cs) ∨ z = u" using V(17) by auto
      then show ?thesis using b U(2) unfolding sc0 by (auto simp: units_def)
    qed
  qed
  have cur3: "removeAll (lit_neg y) ?C ∈ set (scur ?Sa)" using U(2) V(6) unfolding scA by (simp add: units_def)
  have Cc: "?C ∈ set (scur ss)" using xl xR unfolding sc0 by auto
  have lia: "linv F (sv ?Sa)"
    by (rule linv_strengthen[OF li0 fra, of D ?C y]) (use Dc Cc cur1 cur2 cur3 in ‹simp_all add: sv_def›)
  have sw0: "swf H ?R' X Z (c2⦇qh := 0⦈)" by (rule swfB_qh0[OF V(2) V(5)])
  have ok20: "ok (sb (?Sa⦇sb := c2⦇qh := 0⦈⦈))" using V(4) by simp
  have le0: "∀r∈set (lrn (sb (?Sa⦇sb := c2⦇qh := 0⦈⦈))). scur (?Sa⦇sb := c2⦇qh := 0⦈⦈) ⊨c clits (sb (?Sa⦇sb := c2⦇qh := 0⦈⦈)) r"
    using ln V(10) by simp
  have A0: "AINV (scur (?Sa⦇sb := c2⦇qh := 0⦈⦈)) (SD ?R' (sb (?Sa⦇sb := c2⦇qh := 0⦈⦈)))"
    by (rule AINV_scur[OF _ ok20 le0]) (use sw0 in simp)
  have scq: "scur (?Sa⦇sb := c2⦇qh := 0⦈⦈) = scur ?Sa"
    using scur_qh[where S="?Sa" and n=0] by simp
  have a0: "AINV (scur ?Sa) (SD ?R' (sb ?Sa))" using A0 scq by (simp add: SD_qh_upd)
  have pp': "SPropagateE.spg_post ex H ?R' X Z (sb ?Sa) c3 cr" using pp by simp
  have w5: "SW5 ?R' X Z (sb ?Sa)" using swfBD(6)[OF V(2)] by simp
  have d0: "tlim (sb ?Sa) = []" using V(5) by simp
  have lel: "∀r∈set (lrn (sb ?Sa)). ∀l∈set (clits (sb ?Sa) r). lit_var l ∉ velim (sv ?Sa)" using ln V(10) by simp
  note SP = spg_linvE[OF pp' w5 d0 a0 lia lel]
  note FR = SPropagateE.spg_post_frame[OF pp] and DD = SPropagateE.spg_postD[OF pp]
  have tf: "prefix (trail c2) (trail c3)" using SPropagateE.spg_post_tframe[OF pp] by (simp add: tframe_def)
  have cl3: "cls c3 = cls ?cs" "lrn c3 = lrn ?cs" using DD(5,6) V(9,10) by simp_all
  have nv3: "nv c3 = nv ?cs" and t3: "tlim c3 = []" using DD(1) V(11) V(5) by (simp_all add: prel_def)
  have dc3: "dec c3 = dec ?cs" using FR(1) V(12) by simp
  have af3: "arefs (ar c3) = arefs (ar ?cs)" using FR(2) V(13) by simp
  have xf3: "a_xfield (ar c3) = a_xfield (ar ?cs)" using FR(6) V(14) by simp
  have al3: "alive (ar c3) v ⟷ alive (ar ?cs) v ∧ v ≠ x" for v using FR(3) V(15) by simp
  have mk3: "c_mark (cl c3 v) = c_mark (cl ?cs v) ∧ mset (clits c3 v) = mset (clits ?cs v)"
    if "v ≠ x" "v ∈ arefs (ar ?cs)" for v using FR(4) V(13) V(16)[OF that] that by auto
  note P3 = str_two_parts[OF w us xl rm cl3 nv3 dc3 af3 xf3 al3 mk3]
  have ptr3: "prefix (trail ?cs) (trail c3)" using V(7) tf by (rule prefix_order.trans)
  have hc3: "hooks c3 = hooks ?cs" "cfg c3 = cfg ?cs" using DD(1) V(18,19) by (simp_all add: prel_def)
  have as3: "asm c3 = asm ?cs" using DD(1) c2 by (simp add: prel_def asm_str enq_def)
  have sk0: "skeep ss ?S"
    using P3(21-25) P3(8) us nv3 hc3 dc3 cl3 t3 W(3) as3 by (simp add: skeep_def)
  have uk0: "ukeep ss ?S" using sk0 P3(15,17) xl by (auto simp: ukeep_def)
  show "cr = cref_undef ⟹ simp_wfB L B H F ?R' X Z ?S ∧ ok c3 ∧ strk ss ?S x y"
  proof -
    assume cu: "cr = cref_undef"
    have li3: "linv F (sv ?S)" using SP(1)[OF cu] by simp
    have sB: "swfB L B H ?R' X Z c3" by (rule pu[OF cu])
    have ok3: "ok c3" using DD(3) cu SPropagateE.SPO_ok SPropagateE.SCM_ne_undef by blast
    have bf3: "bfree L B ?R' c3"
    proof (rule bfree_frame[OF V(3) _ tf V(8)])
      show "cls c3 = cls c2" using DD(5) .
      show "∀r∈set (cls c2). r ∉ ?R' ⟶ mset (clits c3 r) = mset (clits c2 r)"
        using FR(4) swfB_live(3)[OF V(2)] by blast
    qed
    have wB: "simp_wfB L B H F ?R' X Z ?S"
      by (rule simp_wfB_intro[OF _ _ _ P3(8) P3(1-5) P3(6,7)]) (use sB t3 bf3 li3 ok3 in simp_all)
    have aw0: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
    have aw3: "arena_wf' (ar c3)" by (rule SW5_arena[OF swfBD(6)[OF sB]])
    have slt: "slits ?S < slits ss"
    proof -
      have "sum_list (map (λr. length (clits c3 r)) (filter (slive ?S) (cls ?cs))) <
            sum_list (map (λr. length (clits ?cs r)) (filter (slive ss) (cls ?cs)))"
      proof (rule sum_list_filter_less[where P'="slive ?S" and P="slive ss", OF _ xR(1) xl])
        show "∀v∈set (cls ?cs). slive ?S v ⟶ slive ss v ∧ length (clits c3 v) ≤ length (clits ?cs v)"
        proof (intro ballI impI conjI)
          fix v assume v: "v ∈ set (cls ?cs)" "slive ?S v"
          have sv: "slive ss v" "v ≠ x" using P3(9) v(2) by simp_all
          show "slive ss v" by (rule sv(1))
          show "length (clits c3 v) ≤ length (clits ?cs v)"
            using mk3[OF sv(2) lva[OF sv(1)]] by (metis order_refl size_mset)
        qed
        show "(¬ slive ?S x ∧ 0 < length (clits ?cs x)) ∨ (slive ?S x ∧ length (clits c3 x) < length (clits ?cs x))"
          using P3(9) l2 by simp
      qed
      then show ?thesis using cl3 by (simp add: slits_def)
    qed
    have sk: "strk ss ?S x y"
      unfolding strk_def
    proof (intro conjI allI impI)
      show "s_queue ?S = s_queue ss @ [x]" "s_bwd_assigns ?S = s_bwd_assigns ss" "s_tmpunit ?S = s_tmpunit ss"
        "s_subsumption_lim ?S = s_subsumption_lim ss" "length (s_occ ?S) = length (s_occ ss)"
        using P3(15-19) by simp_all
      show "s_use_simp ?S = s_use_simp ss" using P3(8) us by simp
      show "map s_ref (a_slots (ar (sb ?S))) = map s_ref (a_slots (ar ?cs))"
        using sref_eq_wf[OF aw0 aw3 af3] by simp
      show "nv (sb ?S) = nv ?cs" "lrn (sb ?S) = lrn ?cs" "prefix (trail ?cs) (trail (sb ?S))"
        using nv3 cl3 ptr3 by simp_all
      show "slits ?S < slits ss" by (rule slt)
      show "skeep ss ?S" by (rule sk0)
      show "qh (sb ?S) = length (trail (sb ?S))" if "qh ?cs = length (trail ?cs)" using pq[OF cu] by simp
      show "alive (ar ?cs) v" if "alive (ar (sb ?S)) v" for v using that al3 by simp
      fix v assume v: "v ≠ x" "alive (ar ?cs) v"
      have va: "v ∈ arefs (ar ?cs)" using v(2) by (simp add: alive_def)
      show "alive (ar (sb ?S)) v" using v al3 by simp
      show "slive ?S v = slive ss v" using P3(9) v(1) by simp
      show "c_mark (cl (sb ?S) v) = c_mark (cl ?cs v)" "mset (clits (sb ?S) v) = mset (clits ?cs v)"
        using mk3[OF v(1) va] by simp_all
    next
      assume "slive ?S x" then show "set (clits (sb ?S) x) = set ?C - {lit_neg y}" using P3(9) by simp
    next
      fix v show "fst (s_occ ?S ! v) = fst (s_occ ss ! v) ∨ (v = lit_var y ∧ fst (s_occ ?S ! v) = remove1 x (fst (s_occ ss ! v)))"
        using P3(20) by simp
    qed
    show ?thesis using wB ok3 sk by simp
  qed
  show "cr ≠ cref_undef ⟹ ¬ satisfiable F ∧ simp_wf_full H F ?R' X Z (okF ?S) ∧ ukeep ss ?S"
  proof -
    assume cn: "cr ≠ cref_undef"
    have ns: "¬ satisfiable F" by (rule SP(2)[OF cn])
    have "simp_wf_full H F ?R' X Z (okF ?S)"
      by (rule simp_wf_full_okF_intro[OF _ P3(8) ns P3(1-7)]) (use pc[OF cn] in simp)
    then show ?thesis using ns uk0 by simp
  qed
qed

end