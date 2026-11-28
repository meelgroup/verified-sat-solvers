(* WP5 Simp_Eliminate, part 2 (isabelle/SIMP_PLAN.md): the entry
   simplification of ms_simp_eliminate' with the loop invariant (finding
   F-E4: ms_solver_simplify'_full2 forgets the facts einv needs), and the
   main theorem of ms_simp_eliminate' (c/minisat_simp.c:876-934),
   parametric in the hypotheses elim_hyp and bsubv_hyp of Simp_Eliminate
   (the former gco_hyp is proved there: gco_hyp_holds). *)
theory Simp_Eliminate2
  imports Simp_Eliminate
begin

section ‹The entry simplification keeps the loop invariant (F-E4)›

text ‹The check-garbage hypothesis of ‹ms_solver_simplify'_simp2› with the
  shape of its result: unchanged, or the collection result ‹sgc_res›.›
definition GQf3 :: "64 word ⇒ formula ⇒ sst ⇒ sst ⇒ bool" where
  "GQf3 H F ss1 ss2 ⟷ GQf2 H F ss1 ss2 ∧ (ss2 = ss1 ∨ (∃ρ T. ss2 = sgc_res ss1 ρ T))"

lemma GQf3_W0: "GQf3 H F ss1 ss2 ⟹ W0 (sb ss2)"
  unfolding GQf3_def using GQf2_W0 by blast

lemma cg_hyp_full3: "cg_hyp q (GPf2 H F R X Z) (GQf3 H F)"
  unfolding cg_hyp_def
proof (intro allI impI)
  fix u ss1 fr assume r: "sr.simp_rep u q ss1" and sd: "sdisj q u" and g: "GPf2 H F R X Z ss1"
  have G: "simp_wf_occ H F R X Z ss1" "s_use_simp ss1" "¬ failed (sb ss1)"
    "coll_hook (hooks (sb ss1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ss1)) ≠ 0"
    "simp_lens ss1" "qnt ss1"
    using g unfolding GPf2_def GPf_def GPw_def by blast+
  show "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQf3 H F ss1 ss2)))⦄"
  proof (rule runs_to_weaken[OF ms_solver_check_garbage'_wf2[OF r G(1) G(2) G(3) sd G(7) G(4) G(5)]])
    fix res t
    assume a: "sskeep q u t ∧ simp_step q u t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss1 u t)) ∨
      (res = Result 1 ∧ (t = u ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss1 ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T) ∧ sv (sgc_res ss1 ρ T) = sv ss1 ∧
        qnt (sgc_res ss1 ρ T)))))"
    have dd: "Dead t (bp q)" if "sfailed q ss1 u t"
    proof -
      have "sr.simp_rep t q (sfail ss1)" using that by (simp add: sfailed_def)
      then show ?thesis using DeadI[OF sr.simp_rep_base] by simp
    qed
    have g1: "GQf3 H F ss1 ss1" using G(1,2) by (auto simp: GQf3_def GQf2_def GQf_def GQw_def)
    have g2: "GQf3 H F ss1 (sgc_res ss1 ρ T)"
      if "simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T)" "sv (sgc_res ss1 ρ T) = sv ss1"
        "qnt (sgc_res ss1 ρ T)" for ρ T Z'
      using that G(2) sgc_res_lens[OF _ that(2)] by (auto simp: GQf3_def GQf2_def GQf_def GQw_def sgc_res_def)
    show "sskeep q u t ∧ simp_step q u t ∧
         ((res = Result 0 ∧ Dead t (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep t q ss2 ∧ GQf3 H F ss1 ss2)))"
      using a dd g1 g2 r by blast
  qed
qed

lemma simp_removed_id: "lrn cs = [] ⟹ ¬ remove_satisfied (cfg cs) ⟹ simp_removed cs = cs"
  by (simp add: simp_removed_def Let_def remove_satisfied_eff_def rs_removed_def roots_of_def remove_all_def)

lemma spg_undef_facts:
  assumes p: "spg_post H R X Z cs c1 cref_undef"
  shows "ok c1" "qh c1 = length (trail c1)" "prefix (trail cs) (trail c1)" "dec c1 = dec cs"
    "cls c1 = cls cs" "lrn c1 = lrn cs" "hooks c1 = hooks cs" "cfg c1 = cfg cs" "tlim c1 = tlim cs" "nv c1 = nv cs"
    "alive (ar c1) = alive (ar cs)"
    "∀r∈arefs (ar cs). mset (clits c1 r) = mset (clits cs r) ∧ c_mark (cl c1 r) = c_mark (cl cs r)"
    "asm c1 = asm cs"
proof -
  obtain c' n where c: "cframe cs c'" "tframe cs c'" "c1 = pctr n c'"
    using p unfolding spg_post_def sprel2_def by blast
  have P: "prel cs c1" by (rule spg_postD(1)[OF p])
  have D3: "SPO H R X Z c1 ∧ qh c1 = length (trail c1)"
    using spg_postD(3)[OF p] SCM_ne_undef by blast
  show "ok c1" using D3 by (simp add: SPO_def POv_def)
  show "qh c1 = length (trail c1)" using D3 by simp
  show "prefix (trail cs) (trail c1)" using c by (simp add: tframe_def pctr_def)
  show "dec c1 = dec cs" using c by (simp add: cframe_def pctr_def)
  show "cls c1 = cls cs" "lrn c1 = lrn cs" by (rule spg_postD(5)[OF p], rule spg_postD(6)[OF p])
  show "hooks c1 = hooks cs" "cfg c1 = cfg cs" "tlim c1 = tlim cs" "nv c1 = nv cs" using P by (simp_all add: prel_def)
  show "alive (ar c1) = alive (ar cs)" using c by (simp add: cframe_def pctr_def)
  show "∀r∈arefs (ar cs). mset (clits c1 r) = mset (clits cs r) ∧ c_mark (cl c1 r) = c_mark (cl cs r)"
    using c by (simp add: cframe_def pctr_def clits_def cl_def)
  show "asm c1 = asm cs" using P by (simp add: prel_def)
qed

text ‹Clause literal lists kept up to order, clause set and liveness kept,
  trail extended: ‹ebfree› is kept for a bound inside the old trail.›
lemma ebfree_frame:
  assumes cl: "cls (sb S') = cls (sb S)" and al: "alive (ar (sb S')) = alive (ar (sb S))"
    and cf: "∀r∈arefs (ar (sb S)). mset (clits (sb S') r) = mset (clits (sb S) r) ∧ c_mark (cl (sb S') r) = c_mark (cl (sb S) r)"
    and tp: "prefix (trail (sb S)) (trail (sb S'))" and B: "B ≤ length (trail (sb S))"
    and e: "ebfree L B S"
  shows "ebfree L B S'"
  unfolding ebfree_def
proof (intro ballI impI)
  fix C l assume C: "C ∈ set (slcl S')" and sm: "L = -1 ∨ int (length C) < L" and l: "l ∈ set C"
  obtain r where r: "r ∈ set (cls (sb S'))" "slive S' r" and Cr: "C = clits (sb S') r"
    using C by (auto simp: slcl_def)
  have ra: "r ∈ arefs (ar (sb S))" using r(2) al by (auto simp: slive_def alive_def)
  have m: "mset (clits (sb S') r) = mset (clits (sb S) r)" and mk: "c_mark (cl (sb S') r) = c_mark (cl (sb S) r)"
    using cf ra by auto
  have sl: "slive S r" using r(2) al cl mk by (simp add: slive_def)
  have C0: "clits (sb S) r ∈ set (slcl S)" using sl cl r(1) by (auto simp: slcl_def)
  have len: "length (clits (sb S) r) = length C" using m Cr by (metis size_mset)
  have st: "set (clits (sb S) r) = set C" using m Cr by (metis set_mset_mset)
  have tk: "take B (trail (sb S')) = take B (trail (sb S))"
    using tp B by (auto simp: prefix_def)
  show "lit_neg l ∉ set (take B (trail (sb S')))"
    using e C0 sm len st l tk unfolding ebfree_def by auto
qed


text ‹Fields of the check-garbage result that ‹einv› needs.›
lemma gqf3_keep:
  assumes g: "GQf3 H F ss1 ss2" and lr: "lrn (sb ss1) = []"
  shows "hooks (sb ss2) = hooks (sb ss1) ∧ cfg (sb ss2) = cfg (sb ss1) ∧ lrn (sb ss2) = [] ∧
         tlim (sb ss2) = tlim (sb ss1) ∧ nv (sb ss2) = nv (sb ss1) ∧ dec (sb ss2) = dec (sb ss1) ∧
         trail (sb ss2) = trail (sb ss1) ∧ qh (sb ss2) = qh (sb ss1) ∧ ok (sb ss2) = ok (sb ss1) ∧
         s_use_asymm ss2 = s_use_asymm ss1 ∧ s_use_rcheck ss2 = s_use_rcheck ss1 ∧
         s_bwd_assigns ss2 = s_bwd_assigns ss1 ∧ s_subsumption_lim ss2 = s_subsumption_lim ss1 ∧
         s_elim ss2 = s_elim ss1 ∧ s_frozen ss2 = s_frozen ss1 ∧ s_use_elim ss2 = s_use_elim ss1 ∧
         slcl ss2 = slcl ss1"
  using g unfolding GQf3_def
proof (elim conjE disjE exE)
  assume "ss2 = ss1" then show ?thesis using lr by simp
next
  fix ρ T assume g2: "GQf2 H F ss1 ss2" and e: "ss2 = sgc_res ss1 ρ T"
  have sv: "sv ss2 = sv ss1" using g2 by (simp add: GQf2_def GQf_def GQw_def)
  have sc: "scur ss2 = scur ss1" using sv by (simp add: sv_def)
  obtain W where eb: "sb (sgc_res ss1 ρ T) =
      gc_reloc ((sb ss1)⦇cls := filter (cu_keep (sb ss1)) (cls (sb ss1)), cst.wl := W, dirties := []⦈) ρ T"
    using sgc_res_sb by blast
  have f: "hooks (sb ss2) = hooks (sb ss1) ∧ cfg (sb ss2) = cfg (sb ss1) ∧ lrn (sb ss2) = [] ∧
         tlim (sb ss2) = tlim (sb ss1) ∧ nv (sb ss2) = nv (sb ss1) ∧ dec (sb ss2) = dec (sb ss1) ∧
         trail (sb ss2) = trail (sb ss1) ∧ qh (sb ss2) = qh (sb ss1) ∧ ok (sb ss2) = ok (sb ss1)"
    using lr by (simp add: e eb gc_reloc_def)
  have sl: "slcl ss2 = slcl ss1" by (rule slcl_scur[OF sc root_alpha_eq]) (use f in simp_all)
  show ?thesis using f sl by (simp add: e sgc_res_def)
qed

lemma gqf3_asm: "GQf3 H F ss1 ss2 ⟹ asm (sb ss2) = asm (sb ss1)"
  unfolding GQf3_def by auto

lemma einv_transfer:
  assumes I: "einv H F ss" and w: "simp_wf_full2 H F R' X' Z' S" and u: "s_use_simp S"
    and e: "hooks (sb S) = hooks (sb ss)" "cfg (sb S) = cfg (sb ss)" "lrn (sb S) = []" "tlim (sb S) = []"
      "s_use_asymm S = s_use_asymm ss" "s_use_rcheck S = s_use_rcheck ss" "s_bwd_assigns S = s_bwd_assigns ss"
      "s_subsumption_lim S = s_subsumption_lim ss" "s_elim S = s_elim ss" "nv (sb S) = nv (sb ss)"
      "dec (sb S) = dec (sb ss)" "length (trail (sb ss)) ≤ length (trail (sb S))"
      "qh (sb S) = length (trail (sb S))" "s_frozen S = s_frozen ss" "s_use_elim S = s_use_elim ss"
      "asm (sb S) = asm (sb ss)"
    and bf: "ebfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) S"
  shows "einv H F S" "ekeep ss S"
proof -
  have se: "selim S = selim ss" using e by (simp add: selim_def)
  have "ebase H F S" using I w u e unfolding einv_def ebase_def by auto
  moreover have "sdc S = sdc ss" by (rule sdc_cong) (use e se in simp_all)
  ultimately show "einv H F S" using I e bf unfolding einv_def by auto
  show "ekeep ss S" using e se by (simp add: ekeep_def)
qed

definition ssimp_res_e :: "64 word ⇒ formula ⇒ sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ssimp_res_e H F ss q out r t ≡
     (r = Result 0 ∧ Dead t (bp q)) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
        (∃c. sr.simp_rep t q (ss⦇sb := c⦈) ∧ ¬ ok c ∧ ¬ failed c ∧ nv c = nv (sb ss))) ∨
     (r = Result 1 ∧ heap_w8 t out = 1 ∧
        (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ok (sb ss') ∧ ekeep ss ss'))"

theorem ms_solver_simplify'_einv:
  assumes r: "sr.simp_rep s q ss" and I: "einv H F ss"
    and sd: "sdisj q s" and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_res_e H F ss q out r t⦄"
proof -
  obtain R X Z where wF: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have u: "s_use_simp ss" and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook"
    and hn: "coll_hook (hooks (sb ss)) ≠ 0" and nrs: "¬ remove_satisfied (cfg (sb ss))"
    and lr: "lrn (sb ss) = []" and tl: "tlim (sb ss) = []"
    and b0: "0 ≤ s_bwd_assigns ss" and bt: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    and ebf: "ebfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss"
    using I by (auto simp: einv_def ebase_def)
  have le: "lent ss" by (rule lent_nil[OF lr])
  have w: "simp_wf_occ H F R X Z ss" and ls: "simp_lens ss" and qn: "qnt ss"
    using wF by (simp_all add: simp_wf_full2_def simp_wf_full_def)
  note xf = spg_xf_holds[of H R X Z]
  have sw: "swf H R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w])
  have si: "simp_inv F ss" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF w]])
  have rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" using nrs by simp
  have pnv: "nv c1 = nv (sb ss)" if "spg_post H R X Z (sb ss) c1 cr" for c1 cr
    using spg_postD(1)[OF that] by (simp add: prel_def)
  have GPI: "GPf2 H F R X Z (ss⦇sb := simp_removed c1⦈)"
    if okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" and pp: "spg_post H R X Z (sb ss) c1 cref_undef" for c1
  proof -
    have w1: "simp_wf_occ H F R X Z (ss⦇sb := simp_removed c1⦈)" by (rule spg_removed_simp_wf[OF w d0 okS le xf nrs pp])
    have nf: "¬ failed (simp_removed c1)"
      using swfD(1)[OF simp_wf_occD(2)[OF w1]] by (simp add: W0_def)
    have hk: "hooks (simp_removed c1) = hooks (sb ss)" using spg_postD(1)[OF pp] by (simp add: prel_def)
    have l1: "simp_lens (ss⦇sb := simp_removed c1⦈)" using ls pnv[OF pp] by (simp add: simp_lens_sb)
    show ?thesis using w1 u nf hk h hn l1 qn by (simp add: GPf2_def GPf_def GPw_def)
  qed
  text ‹The state after the propagation of the success paths.›
  have EP: "einv H F (ss⦇sb := c1⦈) ∧ ekeep ss (ss⦇sb := c1⦈) ∧ ok c1 ∧ simp_removed c1 = c1"
    if pp: "spg_post H R X Z (sb ss) c1 cref_undef" and w1: "simp_wf_full2 H F R1 X1 Z1 (ss⦇sb := c1⦈)" for c1 R1 X1 Z1
  proof -
    note U = spg_undef_facts[OF pp]
    have bf: "ebfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) (ss⦇sb := c1⦈)"
      by (rule ebfree_frame[OF _ _ _ _ bt ebf]) (use U in simp_all)
    have tle: "length (trail (sb ss)) ≤ length (trail c1)" using U(3) by (simp add: prefix_def) (metis le_add1 length_append)
    have "einv H F (ss⦇sb := c1⦈) ∧ ekeep ss (ss⦇sb := c1⦈)"
      using einv_transfer[OF I w1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bf] U u lr tl tle by simp
    moreover have "simp_removed c1 = c1" by (rule simp_removed_id) (use U lr nrs in simp_all)
    ultimately show ?thesis using U by simp
  qed
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_simplify'_simp2[OF cg_hyp_full3 GQf3_W0 r sw rsR sd lo vo GPI]])
    fix res t
    assume a: "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_post H R X Z (GQf3 H F) ss q out res t ∧ sentry ss q out res t"
    have P: "ssimp_post H R X Z (GQf3 H F) ss q out res t" and E: "sentry ss q out res t" using a by simp_all
    have nok: "¬ satisfiable F" if "¬ ok (sb ss)" using si that by (simp add: simp_inv_def)
    have "ssimp_res_e H F ss q out res t"
      using P unfolding ssimp_post_def
    proof (elim disjE conjE exE)
      assume "res = Result 0" "Dead t (bp q)"
      then show ?thesis by (simp add: ssimp_res_e_def)
    next
      assume a2: "res = Result 1" "¬ ok (sb ss)" "sr.simp_rep t q ss" "heap_w8 t out = 0"
      have "sr.simp_rep t q (ss⦇sb := sb ss⦈)" using a2(3) by simp
      moreover have "¬ failed (sb ss)" using swfD(1)[OF sw] by (simp add: W0_def)
      ultimately show ?thesis using a2 nok unfolding ssimp_res_e_def by blast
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
      moreover have "¬ failed c1" using a3(4) by (simp add: SCM_def CMv_def m7v_def W0_def)
      ultimately show ?thesis using a3 pnv[OF a3(3)] unfolding ssimp_res_e_def by fastforce
    next
      fix c1
      assume a4: "res = Result 1" "heap_w8 t out = 1" "spg_post H R X Z (sb ss) c1 cref_undef"
        "sr.simp_rep t q (ss⦇sb := c1⦈)"
      have okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" using E a4(1,2) by (auto simp: sentry_def)
      have "simp_wf_occ H F R X Z (ss⦇sb := c1⦈)" by (rule spg_simp_wf[OF w d0 okS le xf a4(3)])
      moreover have "simp_lens (ss⦇sb := c1⦈)" using ls pnv[OF a4(3)] by (simp add: simp_lens_sb)
      moreover have "qnt (ss⦇sb := c1⦈)" using qn by simp
      ultimately have w1: "simp_wf_full2 H F R X Z (ss⦇sb := c1⦈)" by (blast intro: simp_wf_fullI simp_wf_full2I)
      note EE = EP[OF a4(3) w1]
      show ?thesis using a4(1,2,4) EE unfolding ssimp_res_e_def by auto
    next
      fix c1
      assume a5: "spg_post H R X Z (sb ss) c1 cref_undef" "stail_post (GQf3 H F) (ss⦇sb := simp_removed c1⦈) q out res t"
      show ?thesis using a5(2) unfolding stail_post_def
      proof (elim disjE conjE exE)
        assume "res = Result 0" "Dead t (bp q)"
        then show ?thesis by (simp add: ssimp_res_e_def)
      next
        fix ss2 HH IX
        assume b: "res = Result 1" "heap_w8 t out = 1" "GQf3 H F (ss⦇sb := simp_removed c1⦈) ss2" "rebuild_ok (sb ss2) HH IX"
          "sr.simp_rep t q (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)"
        let ?S1 = "ss⦇sb := c1⦈"
        let ?S = "ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈"
        have okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" using E b(1,2) by (auto simp: sentry_def)
        note U = spg_undef_facts[OF a5(1)]
        have sr: "simp_removed c1 = c1" by (rule simp_removed_id) (use U lr nrs in simp_all)
        have g1: "GPf2 H F R X Z ?S1" using GPI[OF okS d0 a5(1)] sr by simp
        have w1: "simp_wf_full2 H F R X Z ?S1"
          using g1 unfolding GPf2_def GPf_def GPw_def by (blast intro: simp_wf_fullI simp_wf_full2I)
        note EE = EP[OF a5(1) w1]
        have g3: "GQf3 H F ?S1 ss2" using b(3) sr by simp
        have K: "hooks (sb ss2) = hooks (sb ?S1) ∧ cfg (sb ss2) = cfg (sb ?S1) ∧ lrn (sb ss2) = [] ∧
         tlim (sb ss2) = tlim (sb ?S1) ∧ nv (sb ss2) = nv (sb ?S1) ∧ dec (sb ss2) = dec (sb ?S1) ∧
         trail (sb ss2) = trail (sb ?S1) ∧ qh (sb ss2) = qh (sb ?S1) ∧ ok (sb ss2) = ok (sb ?S1) ∧
         s_use_asymm ss2 = s_use_asymm ?S1 ∧ s_use_rcheck ss2 = s_use_rcheck ?S1 ∧
         s_bwd_assigns ss2 = s_bwd_assigns ?S1 ∧ s_subsumption_lim ss2 = s_subsumption_lim ?S1 ∧
         s_elim ss2 = s_elim ?S1 ∧ s_frozen ss2 = s_frozen ?S1 ∧ s_use_elim ss2 = s_use_elim ?S1 ∧
         slcl ss2 = slcl ?S1"
          by (rule gqf3_keep[OF g3]) (use U lr in simp)
        obtain R' X' Z' where w2: "simp_wf_occ H F R' X' Z' ss2" and u2: "s_use_simp ss2"
          and l2: "simp_lens ss2" and q2: "qnt ss2"
          using g3 w1 unfolding GQf3_def GQf2_def GQf_def GQw_def simp_wf_full2_def simp_wf_full_def by blast
        have nS: "nv (sb ?S) = nv (sb ss2)" by (simp add: simpdb_upd_def)
        have "simp_wf_occ H F R' X' Z' ?S" by (rule simp_wf_occ_tail[OF w2 b(4)])
        moreover have "simp_lens ?S" using l2 nS by (simp add: simp_lens_sb)
        moreover have "qnt ?S" using q2 by simp
        ultimately have wS: "simp_wf_full2 H F R' X' Z' ?S" by (blast intro: simp_wf_fullI simp_wf_full2I)
        have I1: "einv H F ?S1" and k1: "ekeep ss ?S1" using EE by simp_all
        have slS: "slcl ?S = slcl ss2" by (simp add: slcl_def slive_def[abs_def] clits_def cl_def simpdb_upd_def rebuild_eff_def)
        have bf1: "ebfree (s_subsumption_lim ?S1) (nat (s_bwd_assigns ?S1)) ?S1" using I1 by (simp add: einv_def)
        have bfS: "ebfree (s_subsumption_lim ?S1) (nat (s_bwd_assigns ?S1)) ?S"
          using bf1 ebfree_cong[of ?S ?S1] slS K by (simp add: simpdb_upd_def rebuild_eff_def)
        have qS: "qh (sb ?S) = length (trail (sb ?S))" using K U by (simp add: simpdb_upd_def rebuild_eff_def)
        have T: "einv H F ?S ∧ ekeep ?S1 ?S"
          using einv_transfer[OF I1 wS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bfS] u2 K qS U(9) tl gqf3_asm[OF g3]
          by (simp add: simpdb_upd_def rebuild_eff_def)
        have okF: "ok (sb ?S)" using K EE by (simp add: simpdb_upd_def rebuild_eff_def)
        show ?thesis using b(1,2,5) T okF ekeep_trans[OF k1] unfolding ssimp_res_e_def by blast
      qed
    qed
    then show "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_res_e H F ss q out res t" using a by simp
  qed
qed


section ‹The main function (‹ms_simp_eliminate'›)›

text ‹Folded blocks (equation ‹me_unfold›): ‹me_cond0› (the loop
  condition), ‹me_round› (the loop body), ‹me_tail› (the ‹finally› block:
  turn-off or cleanup, report, result), ‹me_body› (after the cell
  acquisition).›
definition me_cond0 :: "MsSimpSolver_C ptr ⇒ (unit, int, lifted_globals) spec_monad" where
  "me_cond0 solver ≡ do {
     ret ← gets (λs. 0 < sint (n_touched_C (heap_MsSimpSolver_C s solver)));
     x ← guard (λs. ¬ ret ⟶ IS_VALID(MsSolver_C) s (bp solver));
     ret ← gets (λs. ret ∨ SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp solver))));
     condition (λs. ¬ (¬ ret ∨ False))
       (return (if ret then 1 else 0))
       (gets (λs. if 0 < MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s solver))) then 1 else 0))
   }"

definition me_round :: "MsSimpSolver_C ptr ⇒ int × int ⇒ (unit, int × int, lifted_globals) spec_monad" where
  "me_round solver ≡ λ(ret, status). do {
     status ← simp_eliminate_round' solver;
     ret ← condition (λs. status = sint SIMP_STEP_NEXT)
       (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver); me_cond0 solver })
       (return 0);
     return (ret, status)
   }"

definition me_tl :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ (8 word, 8 word, lifted_globals) exn_monad" where
  "me_tl solver out ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     ret ← gets (λs. 1 ≤ sint (verbosity_C (heap_MsSolver_C s (bp solver))));
     ret ← liftE (do {
       guard (λs. ret ⟶ IS_VALID(MsSimpSolver_C) s solver);
       gets (λs. if ret ∧ 0 < MsCRefVec_C.size_C (elimclauses_C (heap_MsSimpSolver_C s solver)) then (1::int) else 0)
     });
     ret ← liftE (unless (ret = 0) (do {
       guard (λs. IS_VALID(MsSimpSolver_C) s solver);
       gets (λs. MsCRefVec_C.size_C (elimclauses_C (heap_MsSimpSolver_C s solver)) * word_of_nat (size_of TYPE(32 word))) >>= ms_report_eliminated_clauses'
     }));
     guard (λs. IS_VALID(8 word) s out);
     modify (λs. heap_w8_update (λh. h(out := MsSolver_C.ok_C (heap_MsSolver_C s (bp solver)))) s);
     throw 1
   }"

definition me_off :: "MsSimpSolver_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "me_off solver ≡ do { eo_rel solver; eo_fin solver }"

definition me_tail :: "MsSimpSolver_C ptr ⇒ 8 word ⇒ 8 word ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "me_tail solver turn_off out ≡ finally (do {
     condition (λs. turn_off ≠ 0) (me_off solver) (eo_on solver);
     me_tl solver out
   })"

definition me_body :: "MsSimpSolver_C ptr ⇒ 8 word ⇒ 8 word ptr ⇒ 8 word ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "me_body solver turn_off out consistent ≡ do {
     ret'_Bool'1 ← ms_solver_simplify' (bp solver) consistent;
     condition (λs. ret'_Bool'1 = 0)
       (return 0)
       (do {
         guard (λs. IS_VALID(8 word) s consistent);
         condition (λs. heap_w8 s consistent = 0)
           (do { guard (λs. IS_VALID(8 word) s out); modify (heap_w8_update (λh. h(out := 0))); return 1 })
           (do {
             guard (λs. IS_VALID(MsSimpSolver_C) s solver);
             condition (λs. use_simplification_C (heap_MsSimpSolver_C s solver) = 0)
               (do { guard (λs. IS_VALID(8 word) s out); modify (heap_w8_update (λh. h(out := 1))); return 1 })
               (do {
                 ret ← me_cond0 solver;
                 (ret, status) ← whileLoop (λ(ret, status) s. ret ≠ 0) (me_round solver) (ret, sint SIMP_STEP_NEXT);
                 condition (λs. status = sint SIMP_STEP_ERROR)
                   (return 0)
                   (condition (λs. status = sint SIMP_STEP_FAIL)
                     (solver_fail' (bp solver))
                     (me_tail solver turn_off out))
               })
           })
       })
   }"

lemma me_unfold: "ms_simp_eliminate' solver turn_off out = do {
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV) (λconsistent. me_body solver turn_off out consistent)
   }"
  unfolding ms_simp_eliminate'_def me_body_def me_tail_def me_tl_def me_off_def me_round_def me_cond0_def eo_rel_def eo_fin_def eo_on_def
  by (simp add: bind_assoc)


lemma me_cond0_spec:
  assumes r: "sr.simp_rep s q ss" and b0: "0 ≤ s_bwd_assigns ss"
  shows "me_cond0 q ∙ s ⦃λres t. t = s ∧ res = Result (if emc ss then 1 else 0)⦄"
proof -
  have nt: "(0 < sint (n_touched_C (heap_MsSimpSolver_C s q))) = (0 < s_ntouched ss)"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF sr.simp_rep_valid[OF r]])
  note BT = es_bwd_test[OF r b0] and HS = es_heap_size[OF r] es_heap_size2[OF r]
  show ?thesis
    unfolding me_cond0_def
    apply runs_to_vcg
    using nt bv BT HS by (auto simp: emc_def)
qed


text ‹Invariant of the outer loop, with the ghost ‹(k, ss)›: ‹k = 1› while
  the loop may continue (then ‹ss› is the abstract state), ‹k = 0› after an
  exit outcome.›
definition mi_inv :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ int × int ⇒
                      lifted_globals ⇒ nat × sst ⇒ bool" where
  "mi_inv H F q s1 ss0 x u c ⟷ (case x of (r, st) ⇒ case c of (k, ss) ⇒ sdisj q u ∧ ofr q {} s1 u ∧
     ((st = sint SIMP_STEP_NEXT ∧ k = 1 ∧ otyk q s1 u ∧ sr.simp_rep u q ss ∧ einv H F ss ∧ ok (sb ss) ∧
         ekeep ss0 ss ∧ (r ≠ 0 ⟷ emc ss)) ∨
      (st = sint SIMP_STEP_CLEANUP ∧ r = 0 ∧ k = 0 ∧ otyk q s1 u ∧ sr.simp_rep u q ss ∧ ekeep ss0 ss ∧
         ((ebase H F ss ∧ ¬ ok (sb ss) ∧ ¬ satisfiable F) ∨ (einv H F ss ∧ ok (sb ss)))) ∨
      (st = sint SIMP_STEP_FAIL ∧ r = 0 ∧ k = 0 ∧ otyk q s1 u ∧ sr.simp_rep u q ss) ∨
      (st = sint SIMP_STEP_ERROR ∧ r = 0 ∧ k = 0 ∧ otykD q s1 u ∧ Dead u (bp q))))"

abbreviation mi_rel :: "((nat × sst) × (nat × sst)) set" where
  "mi_rel ≡ less_than <*lex*> inv_image elim_lex elim_meas"

lemma wf_mi_rel: "wf mi_rel"
  by (intro wf_lex_prod wf_less_than wf_inv_image) 

lemma me_loop_spec:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s1 q ss" and sd: "sdisj q s1" and I: "einv H F ss" and ok: "ok (sb ss)"
    and K: "ekeep ss0 ss" and r0: "r0 = (if emc ss then 1 else 0)"
  shows "whileLoop (λ(ret, status) s. ret ≠ 0) (me_round q) (r0, sint SIMP_STEP_NEXT) ∙ s1
           ⦃λres t. ∃st c. res = Result (0, st) ∧ mi_inv H F q s1 ss0 (0, st) t c⦄"
proof -
  have I0: "mi_inv H F q s1 ss0 (r0, sint SIMP_STEP_NEXT) s1 (1, ss)"
    using sd r I ok K r0 by (simp add: mi_inv_def)
  have L: "whileLoop (λ(ret, status) s. ret ≠ 0) (me_round q) (r0, sint SIMP_STEP_NEXT) ∙ s1
           ⦃λRes x t. fst x = 0 ∧ (∃c. mi_inv H F q s1 ss0 x t c)⦄"
    apply (rule runs_to_whileLoop_variant_res[where I="mi_inv H F q s1 ss0" and R=mi_rel, OF _ _ wf_mi_rel I0])
    subgoal premises P for x u c
    proof -
      obtain rt st where x: "x = (rt, st)" by (cases x)
      obtain k ss1 where c: "c = (k, ss1)" by (cases c)
      have rt: "rt ≠ 0" using P(2) x by simp
      have su: "sdisj q u" and st: "st = sint SIMP_STEP_NEXT" and k: "k = 1" and ou: "otyk q s1 u"
        and ru: "sr.simp_rep u q ss1" and Iu: "einv H F ss1" and oku: "ok (sb ss1)" and ku: "ekeep ss0 ss1"
        and em: "emc ss1" and ofu: "ofr q {} s1 u"
        using P(1) rt unfolding x c mi_inv_def prod.case by (auto simp: ss_codes)
      note RS = er_spec[OF EH BH ed ru su Iu oku]
      show ?thesis
        unfolding x me_round_def prod.case
        apply (rule runs_to_bind_iff[THEN iffD2])
        apply (rule runs_to_weaken[OF RS])
        subgoal premises Q for res t
        proof -
          have st1: "sdisj q t" using Q by (simp add: er_post_def)
          have oft: "ofr q {} s1 t" by (rule ofr_trans0[OF ou ofu]) (use Q in ‹simp add: er_post_def›)
          from Q[unfolded er_post_def] consider
              (n) ss' where "res = Result (sint SIMP_STEP_NEXT)" "otyk q u t" "sr.simp_rep t q ss'" "einv H F ss'"
                "ok (sb ss')" "ekeep ss1 ss'" "emc ss1 ⟶ (elim_meas ss', elim_meas ss1) ∈ elim_lex"
            | (cl) ss' where "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q u t" "sr.simp_rep t q ss'" "ekeep ss1 ss'"
                "(ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F) ∨ (einv H F ss' ∧ ok (sb ss'))"
            | (f) ss' where "res = Result (sint SIMP_STEP_FAIL)" "otyk q u t" "sr.simp_rep t q ss'"
            | (e) "res = Result (sint SIMP_STEP_ERROR)" "otykD q u t" "Dead t (bp q)"
            by blast
          then show ?thesis
          proof cases
            case (n ss')
            have b0: "0 ≤ s_bwd_assigns ss'" using n(4) by (simp add: einv_def)
            have J: "mi_inv H F q s1 ss0 (if emc ss' then 1 else 0, sint SIMP_STEP_NEXT) t (1, ss')"
              using st1 oft otyk_trans[OF ou n(2)] n(3-5) ekeep_trans[OF ku n(6)] by (simp add: mi_inv_def)
            have Rl: "((1, ss'), c) ∈ mi_rel" using n(7) em c k by simp
            have qt: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF n(3)])
            show ?thesis unfolding n(1)
              supply runs_to_weaken[OF me_cond0_spec[OF n(3) b0], runs_to_vcg]
              apply (simp add: bind_assoc)
              apply runs_to_vcg
              using J Rl qt by auto
          next
            case (cl ss')
            have J: "mi_inv H F q s1 ss0 (0, sint SIMP_STEP_CLEANUP) t (0, ss')"
              using st1 oft otyk_trans[OF ou cl(2)] cl(3,5) ekeep_trans[OF ku cl(4)] by (simp add: mi_inv_def)
            have Rl: "((0, ss'), c) ∈ mi_rel" using c k by simp
            show ?thesis unfolding cl(1) apply runs_to_vcg using J Rl by (auto simp: ss_codes)
          next
            case (f ss')
            have J: "mi_inv H F q s1 ss0 (0, sint SIMP_STEP_FAIL) t (0, ss')"
              using st1 oft otyk_trans[OF ou f(2)] f(3) by (simp add: mi_inv_def)
            have Rl: "((0, ss'), c) ∈ mi_rel" using c k by simp
            show ?thesis unfolding f(1) apply runs_to_vcg using J Rl by (auto simp: ss_codes)
          next
            case e
            have J: "mi_inv H F q s1 ss0 (0, sint SIMP_STEP_ERROR) t (0, ss1)"
              using st1 oft otyk_otykD_trans[OF ou e(2)] e(3) by (simp add: mi_inv_def)
            have Rl: "((0, ss1), c) ∈ mi_rel" using c k by simp
            show ?thesis unfolding e(1) apply runs_to_vcg using J Rl by (auto simp: ss_codes)
          qed
        qed
        done
    qed
    subgoal for x u c by (cases x; cases c) auto
    done
  show ?thesis
    apply (rule runs_to_weaken[OF L])
    apply (auto split: exception_or_result_splits)
    by blast
qed


lemma me_write_out:
  fixes v :: "8 word"
  assumes r: "sr.simp_rep t q S" and sd: "sdisj q t" and d: "ptr_span out ∩ sr.ssfp t q = {}"
  defines "t' ≡ heap_w8_update (λh. h(out := v)) t"
  shows "sr.simp_rep t' q S ∧ sdisj q t' ∧ otyk q t t' ∧ heap_w8 t' out = v ∧ heap_typing t' = heap_typing t"
proof -
  have R: "sr.simp_rep t' q S ∧ sr.ssfp t' q = sr.ssfp t q"
    unfolding t'_def by (rule sr.simp_rep_frame[OF r lframe_w8_upd d])
  have ty: "heap_typing t' = heap_typing t" by (simp add: t'_def)
  have "sdisj q t'" using sd by (simp add: sdisj_def t'_def)
  moreover have "otyk q t t'" using R ty by (simp add: otyk_def)
  ultimately show ?thesis using R ty by (simp add: t'_def)
qed

text ‹Outcomes of the ‹finally› block (from the state ‹ss› of a NEXT or
  CLEANUP exit of the loop).›
definition me_tpost :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ 8 word ⇒ 8 word ptr ⇒
                        (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "me_tpost H F q u ss turn_off out res t ⟷ sdisj q t ∧
     (((∃e. res = Result e) ∧ otykD q u t ∧ Dead t (bp q)) ∨
      (res = Result 1 ∧ otyk q u t ∧
         (∃S. sr.simp_rep t q S ∧ (heap_w8 t out ≠ 0 ⟷ ok (sb S)) ∧ ok (sb S) = ok (sb ss) ∧
            ((turn_off = 0 ∧ eo_on_post H F ss S) ∨ (turn_off ≠ 0 ∧ eo_off_post ss S)))))"

text ‹G-FR: a result that is 0 or comes with a live (not failed) simplifier
  state, so a dead base implies result 0 (‹mres_Dead›).›
definition mres :: "MsSimpSolver_C ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "mres q res t ⟷ res = Result 0 ∨ (∃S. sr.simp_rep t q S ∧ ¬ failed (sb S))"

lemma Dead_simp_failed:
  assumes d: "Dead t (bp q)" and r: "sr.simp_rep t q S"
  shows "failed (sb S)"
proof -
  obtain cs where c: "solver_rep t (bp q) cs" "failed cs" using d by (auto simp: Dead_def)
  show ?thesis using c(2) solver_rep_scalars_heap[OF c(1)] solver_rep_scalars_heap[OF sr.simp_rep_base[OF r]]
    by (simp add: scalars_fields_def)
qed

lemma mres_Dead: "mres q res t ⟹ Dead t (bp q) ⟹ res = Result 0"
  unfolding mres_def using Dead_simp_failed by blast

lemma mres_0[simp]: "mres q (Result 0) t"
  by (simp add: mres_def)

lemma eo_post_nf:
  "(turn_off = 0 ∧ eo_on_post H F ss S) ∨ (turn_off ≠ 0 ∧ eo_off_post ss S) ⟹ ¬ failed (sb S)"
proof (elim disjE conjE)
  assume "eo_on_post H F ss S"
  then obtain X Z where "simp_wf_full2 H F {} X Z S" by (auto simp: eo_on_post_def)
  then show ?thesis using simp_wf_fullD(4)[OF simp_wf_full2D(1)] by blast
next
  assume "eo_off_post ss S"
  then show ?thesis by (simp add: eo_off_post_def solver_wf_def W0_def)
qed

lemma me_tail_spec:
  assumes r: "sr.simp_rep u q ss" and sd: "sdisj q u" and b: "ebase H F ss"
    and oc: "∀a∈ptr_span out. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    and ro: "root_ptr_valid (heap_typing u) out"
  shows "me_tail q turn_off out ∙ u ⦃λres t. me_tpost H F q u ss turn_off out res t ∧ ofr q (ptr_span out) u t ∧
           mres q res t⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using b unfolding ebase_def by blast
  have w1: "simp_wf_full H F R X Z ss" using w by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have us: "s_use_simp ss" and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook"
    and hn: "coll_hook (hooks (sb ss)) ≠ 0" using b by (auto simp: ebase_def)
  have nf: "¬ failed (sb ss)" by (rule D(4))
  text ‹The tail after the turn-off / cleanup block, from its result state.›
  have TL: "me_tl q out ∙ t ⦃λres t'. res = Exn 1 ∧ me_tpost H F q u ss turn_off out (Result 1) t' ∧
              ofr q (ptr_span out) u t' ∧ mres q (Result 1) t'⦄"
    if rt: "sr.simp_rep t q S" and st: "sdisj q t" and ot: "otyk q u t" and ok: "ok (sb S) = ok (sb ss)"
      and P: "(turn_off = 0 ∧ eo_on_post H F ss S) ∨ (turn_off ≠ 0 ∧ eo_off_post ss S)"
      and oft: "ofr q {} u t" for t S
  proof -
    have ct: "∀a∈ptr_span out. heap_typing t a = heap_typing u a ∧ a ∉ sr.ssfp t q"
      using ot oc by (auto simp: otyk_def)
    have rot: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF ro]) (use ct in simp)
    have ovt: "IS_VALID(8 word) t out" by (rule core.root_ptr_valid_ptr_valid[OF rot])
    have dt: "ptr_span out ∩ sr.ssfp t q = {}" using ct by blast
    have qv: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
    have bv: "IS_VALID(MsSolver_C) t (bp q)" by (rule simp_bp_valid[OF qv])
    let ?v = "MsSolver_C.ok_C (heap_MsSolver_C t (bp q))"
    note WO = me_write_out[OF rt st dt, of ?v]
    have okv: "(?v ≠ 0) = ok (sb S)"
      using solver_rep_scalars_heap[OF sr.simp_rep_base[OF rt]] by (simp add: scalars_fields_def)
    have post: "me_tpost H F q u ss turn_off out (Result 1) (heap_w8_update (λh. h(out := ?v)) t) ∧
                ofr q (ptr_span out) u (heap_w8_update (λh. h(out := ?v)) t) ∧
                mres q (Result 1) (heap_w8_update (λh. h(out := ?v)) t)"
    proof -
      let ?t' = "heap_w8_update (λh. h(out := ?v)) t"
      have a1: "sdisj q ?t'" and a3: "sr.simp_rep ?t' q S" and a4: "heap_w8 ?t' out = ?v" and o1: "otyk q t ?t'"
        using WO by blast+
      have a2: "otyk q u ?t'" by (rule otyk_trans[OF ot o1])
      have T: "me_tpost H F q u ss turn_off out (Result 1) ?t'" unfolding me_tpost_def
        apply (rule conjI[OF a1], rule disjI2, intro conjI)
        subgoal by simp
        subgoal by (rule a2)
        subgoal apply (rule exI[of _ S]) using a3 a4 okv ok P by simp
        done
      have O: "ofr q (ptr_span out) u ?t'" by (rule ofr_lframe[OF ofr_mono[OF oft] lframe_w8_upd]) blast+
      have M: "mres q (Result 1) ?t'" unfolding mres_def using a3 eo_post_nf[OF P] by blast
      show ?thesis using T O M by blast
    qed
    show ?thesis
      unfolding me_tl_def
      supply ms_report_eliminated_clauses'_spec[simp]
      apply runs_to_vcg
      using qv bv ovt post by auto
  qed
  have DD: "me_tpost H F q u ss turn_off out (Result 0) t ∧ ofr q (ptr_span out) u t ∧ mres q (Result 0) t"
    if "sdisj q t" "otyk q u t" "Dead t (bp q)" "simp_step q u t" for t
    using that otyk_otykD simp_step_ofr by (simp add: me_tpost_def)
  show ?thesis
  proof (cases "turn_off = 0")
    case True
    have ce: "(λs::lifted_globals. turn_off ≠ 0) = (λ_. False)" using True by simp
    show ?thesis
      unfolding me_tail_def ce condition_False
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF eo_on_spec[OF r sd w us h hn]])
      apply (elim conjE disjE exE)
      subgoal for res t using DD by auto
      subgoal premises Q for res t S
      proof -
        have P: "(turn_off = 0 ∧ eo_on_post H F ss S) ∨ (turn_off ≠ 0 ∧ eo_off_post ss S)" using Q True by simp
        have ok: "ok (sb S) = ok (sb ss)" using Q by (simp add: eo_on_post_def)
        have rs: "res = Result ()" using Q by blast
        have of: "ofr q {} u t" using Q simp_step_ofr by blast
        show ?thesis unfolding rs apply simp
          apply (rule runs_to_weaken[OF TL[of t S]])
          using Q ok P of by auto
      qed
      done
  next
    case False
    have ce: "(λs::lifted_globals. turn_off ≠ 0) = (λ_. True)" using False by simp
    show ?thesis
      unfolding me_tail_def ce condition_True
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF eo_off_spec[OF r sd simp_wf_fullD(1)[OF w1] us nf h hn, folded me_off_def]])
      apply (elim conjE disjE exE)
      subgoal for res t using DD by auto
      subgoal premises Q for res t S
      proof -
        have P: "(turn_off = 0 ∧ eo_on_post H F ss S) ∨ (turn_off ≠ 0 ∧ eo_off_post ss S)" using Q False by simp
        have ok: "ok (sb S) = ok (sb ss)" using Q by (simp add: eo_off_post_def)
        have rs: "res = Result ()" using Q by blast
        have of: "ofr q {} u t" using Q simp_step_ofr by blast
        show ?thesis unfolding rs apply simp
          apply (rule runs_to_weaken[OF TL[of t S]])
          using Q ok P of by auto
      qed
      done
  qed
qed


lemma lframe_w8': "lframe A s t ⟹ ptr_span p ∩ A = {} ⟹ heap_w8 t p = heap_w8 s p"
  by (simp add: lframe_def heaps_agree_def)

text ‹The length facts ‹ms_simp_set_frozen'_spec› needs (they hold on every
  exit, also the unsatisfiable ones, so a caller can still restore frozen
  flags there).›
definition slen :: "sst ⇒ bool" where
  "slen S ⟷ (s_use_simp S ⟶ length (s_nocc S) = 2 * nv (sb S) ∧ length (s_eix S) ≤ nv (sb S) ∧
                               nv (sb S) < 2^31)"

lemma slen_full: "simp_wf_full H F R X Z S ⟹ slen S"
  using simp_wf_fullD(5,8,9) by (simp add: slen_def)

lemma slen_full2: "simp_wf_full2 H F R X Z S ⟹ slen S"
  using slen_full simp_wf_full2D by blast

lemma slen_ebase: "ebase H F S ⟹ slen S"
  unfolding ebase_def using slen_full2 by blast

lemma slen_off: "¬ s_use_simp S ⟹ slen S"
  by (simp add: slen_def)

text ‹Result of ‹ms_simp_eliminate'› relative to the entry state ‹s› with
  the abstract state ‹ss›: failure; unsatisfiable (‹*out = 0›); or
  ‹*out ≠ 0› with a loop-invariant state ‹S0› (with ‹ok›) and the final state
  after the cleanup (‹turn_off = 0›) or the turn-off.›
definition me_post :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ 8 word ⇒ 8 word ptr ⇒
                       (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "me_post H F q s ss turn_off out res t ⟷ sdisj q t ∧
     (((∃e. res = Result e) ∧ otykD q s t ∧ Dead t (bp q)) ∨
      (res = Result 1 ∧ otyk q s t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧ (∃S. sr.simp_rep t q S ∧ slen S)) ∨
      (res = Result 1 ∧ otyk q s t ∧ heap_w8 t out ≠ 0 ∧
         (∃S0 S. sr.simp_rep t q S ∧ einv H F S0 ∧ ok (sb S0) ∧ ekeep ss S0 ∧
            ((turn_off = 0 ∧ eo_on_post H F S0 S) ∨ (turn_off ≠ 0 ∧ eo_off_post S0 S)))))"

definition ocell :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ 8 word ptr ⇒ bool" where
  "ocell q s out ⟷ root_ptr_valid (heap_typing s) out ∧
     (∀a∈ptr_span out. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s))"

lemma ocell_otyk: "ocell q s out ⟹ otyk q s t ⟹ ocell q t out"
proof -
  assume o: "ocell q s out" and y: "otyk q s t"
  have c: "∀a∈ptr_span out. heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q"
    using o y by (auto simp: ocell_def otyk_def)
  have rv: "root_ptr_valid (heap_typing s) out" using o by (simp add: ocell_def)
  have "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rv]) (use c in simp)
  moreover have "∀a∈ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    using o c ec_nsf_keep by (fastforce simp: ocell_def)
  ultimately show ?thesis by (simp add: ocell_def)
qed

lemma me_post_otyk: "otyk q s s1 ⟹ me_post H F q s1 ss turn_off out res t ⟹ me_post H F q s ss turn_off out res t"
  unfolding me_post_def using otyk_trans otyk_otykD_trans by blast

lemma tpost_post:
  assumes ot: "otyk q s u" and K: "ekeep ss ss2"
    and B: "(ebase H F ss2 ∧ ¬ ok (sb ss2) ∧ ¬ satisfiable F) ∨ (einv H F ss2 ∧ ok (sb ss2))"
    and P: "me_tpost H F q u ss2 turn_off out res t"
  shows "me_post H F q s ss turn_off out res t"
proof -
  from P[unfolded me_tpost_def] consider
      (d) e where "sdisj q t" "res = Result e" "otykD q u t" "Dead t (bp q)"
    | (r) S where "sdisj q t" "res = Result 1" "otyk q u t" "sr.simp_rep t q S" "(heap_w8 t out ≠ 0) = ok (sb S)"
        "ok (sb S) = ok (sb ss2)" "(turn_off = 0 ∧ eo_on_post H F ss2 S) ∨ (turn_off ≠ 0 ∧ eo_off_post ss2 S)"
    by blast
  then show ?thesis
  proof cases
    case (d e)
    then show ?thesis unfolding me_post_def using otyk_otykD_trans[OF ot d(3)] by blast
  next
    case (r S)
    have o2: "otyk q s t" by (rule otyk_trans[OF ot r(3)])
    show ?thesis
    proof (cases "heap_w8 t out = 0")
      case True
      then have "¬ satisfiable F" using r(5,6) B by auto
      moreover have "slen S"
        using r(7) slen_off[of S] slen_full2[of H F _ _ _ S] by (auto simp: eo_off_post_def eo_on_post_def)
      ultimately show ?thesis unfolding me_post_def using r(1,2,4) o2 True by blast
    next
      case False
      then have "einv H F ss2 ∧ ok (sb ss2)" using r(5,6) B by auto
      then show ?thesis unfolding me_post_def using r(1,2,4,7) o2 False K by blast
    qed
  qed
qed

lemma me_body_spec:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss"
    and rc: "root_ptr_valid (heap_typing s) c"
    and cm: "∀a∈ptr_span c. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
    and oc: "ocell q s out"
  shows "me_body q turn_off out c ∙ s ⦃λres t. me_post H F q s ss turn_off out res t ∧
           ofr q (ptr_span c ∪ ptr_span out) s t ∧ mres q res t⦄"
proof -
  have cv: "IS_VALID(8 word) s c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  have lo: "ssloc q s (ptr_span c)" using cm by (simp add: ssloc_def)
  note SM = ms_solver_simplify'_einv[OF r I sd lo cv]
  show ?thesis
    unfolding me_body_def
    apply (rule runs_to_bind_iff[THEN iffD2])
    apply (rule runs_to_weaken[OF SM])
    apply (elim conjE)
    subgoal premises P for res t
    proof -
      have st: "smstep q s (ptr_span c) t" and sk: "sskeep q s t"
        and ty: "∀x∈ptr_span c. heap_typing t x = heap_typing s x" and R: "ssimp_res_e H F ss q c res t"
        using P by blast+
      have ot: "otyk q s t" by (rule smstep_otyk[OF st ty])
      have of: "ofr q (ptr_span c ∪ ptr_span out) s t" by (rule ofr_mono[OF smstep_ofr[OF st]]) blast
      have sdt: "sdisj q t" by (rule sskeep_sdisj[OF sk])
      have rct: "root_ptr_valid (heap_typing t) c" by (rule root_ptr_valid_cong[OF rc]) (use ty in simp)
      have cvt: "IS_VALID(8 word) t c" by (rule core.root_ptr_valid_ptr_valid[OF rct])
      have oct: "ocell q t out" by (rule ocell_otyk[OF oc ot])
      have ovt: "IS_VALID(8 word) t out" using oct core.root_ptr_valid_ptr_valid by (auto simp: ocell_def)
      have dot: "ptr_span out ∩ sr.ssfp t q = {}" using oct by (auto simp: ocell_def)
      from R[unfolded ssimp_res_e_def] consider
          (d) "res = Result 0" "Dead t (bp q)"
        | (u) c' where "res = Result 1" "heap_w8 t c = 0" "¬ satisfiable F" "sr.simp_rep t q (ss⦇sb := c'⦈)"
            "¬ failed c'" "nv c' = nv (sb ss)"
        | (n) ss' where "res = Result 1" "heap_w8 t c = 1" "sr.simp_rep t q ss'" "einv H F ss'" "ok (sb ss')" "ekeep ss ss'"
        by blast
      then show ?thesis
      proof cases
        case d
        have "me_post H F q s ss turn_off out (Result 0) t"
          unfolding me_post_def using sdt otyk_otykD[OF ot] d(2) by blast
        then show ?thesis unfolding d(1) apply runs_to_vcg using of by simp
      next
        case (u c')
        note WO = me_write_out[OF u(4) sdt dot, of 0]
        have sl: "slen (ss⦇sb := c'⦈)" using slen_ebase[of H F ss] I u(6) by (simp add: einv_def slen_def)
        let ?t' = "heap_w8_update (λh. h(out := 0)) t"
        have post: "me_post H F q s ss turn_off out (Result 1) ?t'"
          unfolding me_post_def using WO otyk_trans[OF ot] u(3) sl by blast
        have of': "ofr q (ptr_span c ∪ ptr_span out) s ?t'" by (rule ofr_lframe[OF of lframe_w8_upd]) blast
        have mr: "mres q (Result 1) ?t'" unfolding mres_def using WO u(5) by auto
        show ?thesis unfolding u(1)
          apply simp
          apply runs_to_vcg
          using cvt ovt u(2) post of' mr by auto
      next
        case (n ss')
        have b0: "0 ≤ s_bwd_assigns ss'" using n(4) by (simp add: einv_def)
        have us: "use_simplification_C (heap_MsSimpSolver_C t q) ≠ 0"
          using sr.simp_rep_scalars_heap[OF n(3)] n(4) by (simp add: simp_scalars_def einv_def ebase_def)
        have qv: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF n(3)])
        note LP = me_loop_spec[OF EH BH ed n(3) sdt n(4) n(5) n(6)]
        have KONT: "condition (λs. st = sint SIMP_STEP_ERROR) (return 0)
            (condition (λs. st = sint SIMP_STEP_FAIL) (solver_fail' (bp q)) (me_tail q turn_off out))
            ∙ t2 ⦃λres t. me_post H F q s ss turn_off out res t ∧ ofr q (ptr_span c ∪ ptr_span out) s t ∧ mres q res t⦄"
          if J: "mi_inv H F q t ss (0, st) t2 cc" for st t2 cc
        proof -
          obtain k ss2 where cc: "cc = (k, ss2)" by (cases cc)
          have of2: "ofr q (ptr_span c ∪ ptr_span out) s t2"
            using ofr_trans[OF ot of, of "{}" t2] J by (simp add: cc mi_inv_def)
          from J[unfolded cc mi_inv_def prod.case] consider
              (n) "st = sint SIMP_STEP_NEXT" "sdisj q t2" "otyk q t t2" "sr.simp_rep t2 q ss2" "einv H F ss2" "ok (sb ss2)" "ekeep ss ss2"
            | (cl) "st = sint SIMP_STEP_CLEANUP" "sdisj q t2" "otyk q t t2" "sr.simp_rep t2 q ss2" "ekeep ss ss2"
                "(ebase H F ss2 ∧ ¬ ok (sb ss2) ∧ ¬ satisfiable F) ∨ (einv H F ss2 ∧ ok (sb ss2))"
            | (f) "st = sint SIMP_STEP_FAIL" "sdisj q t2" "otyk q t t2" "sr.simp_rep t2 q ss2"
            | (e) "st = sint SIMP_STEP_ERROR" "sdisj q t2" "otykD q t t2" "Dead t2 (bp q)"
            by blast
          then show ?thesis
          proof cases
            case n
            have o2: "otyk q s t2" by (rule otyk_trans[OF ot n(3)])
            have B: "(ebase H F ss2 ∧ ¬ ok (sb ss2) ∧ ¬ satisfiable F) ∨ (einv H F ss2 ∧ ok (sb ss2))" using n by blast
            have eb: "ebase H F ss2" using n(5) by (simp add: einv_def)
            note T = me_tail_spec[OF n(4) n(2) eb ocell_otyk[OF oct n(3), unfolded ocell_def, THEN conjunct2]
                ocell_otyk[OF oct n(3), unfolded ocell_def, THEN conjunct1]]
            show ?thesis unfolding n(1) apply (simp add: ss_codes)
              apply (rule runs_to_weaken[OF T[folded ss_codes]])
              apply (elim conjE, intro conjI)
                apply (erule tpost_post[OF o2 n(7) B])
               apply (drule ofr_trans[OF o2 of2], erule ofr_mono, simp)
              by assumption
          next
            case cl
            have o2: "otyk q s t2" by (rule otyk_trans[OF ot cl(3)])
            have eb: "ebase H F ss2" using cl(6) by (auto simp: einv_def)
            note T = me_tail_spec[OF cl(4) cl(2) eb ocell_otyk[OF oct cl(3), unfolded ocell_def, THEN conjunct2]
                ocell_otyk[OF oct cl(3), unfolded ocell_def, THEN conjunct1]]
            show ?thesis unfolding cl(1) apply (simp add: ss_codes)
              apply (rule runs_to_weaken[OF T])
              apply (elim conjE, intro conjI)
                apply (erule tpost_post[OF o2 cl(5) cl(6)])
               apply (drule ofr_trans[OF o2 of2], erule ofr_mono, simp)
              by assumption
          next
            case f
            have o2: "otyk q s t2" by (rule otyk_trans[OF ot f(3)])
            note SF = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF f(2)]] solver_fail'_sfailed[OF f(4)]]
            show ?thesis unfolding f(1) apply (simp add: ss_codes)
              apply (rule runs_to_weaken[OF SF])
              subgoal premises Q for res3 t3
              proof -
                have sf: "sfailed q ss2 t2 t3" and sk3: "sskeep q t2 t3" and r3: "res3 = Result 0" using Q by blast+
                have st3: "simp_step q t2 t3" using sf by (simp add: sfailed_def)
                have o3: "otyk q t2 t3" by (rule simp_step_otyk[OF st3])
                have d3: "Dead t3 (bp q)" using sf DeadI[OF sr.simp_rep_base] by (auto simp: sfailed_def)
                have of3: "ofr q (ptr_span c ∪ ptr_span out) s t3" by (rule ofr_trans0[OF o2 of2 simp_step_ofr[OF st3]])
                have "me_post H F q s ss turn_off out res3 t3" unfolding me_post_def
                  using Q sskeep_sdisj[OF sk3] otyk_otykD[OF otyk_trans[OF o2 o3]] d3 by blast
                then show ?thesis using of3 r3 by simp
              qed
              done
          next
            case e
            have "me_post H F q s ss turn_off out (Result 0) t2"
              unfolding me_post_def using e(2,4) otyk_otykD_trans[OF ot e(3)] by blast
            then show ?thesis unfolding e(1) using of2 by (simp add: ss_codes)
          qed
        qed
        show ?thesis unfolding n(1)
          apply simp
          supply runs_to_weaken[OF me_cond0_spec[OF n(3) b0], runs_to_vcg]
          apply runs_to_vcg
          using cvt n(2) qv us apply simp_all
          subgoal
            apply (rule runs_to_weaken[OF LP[of 1]])
            apply simp
            apply (elim exE conjE)
            apply simp
            by (rule KONT[unfolded ptr_span_w8_eq])
          subgoal
            apply (rule runs_to_weaken[OF LP[of 0]])
            apply simp
            apply (elim exE conjE)
            apply simp
            by (rule KONT[unfolded ptr_span_w8_eq])
          done
      qed
    qed
    done
qed


section ‹The main theorem›

text ‹‹ms_simp_eliminate' q turn_off out› from the loop invariant (no
  ‹ok› needed: an unsatisfiable entry state ends with ‹*out = 0›), with an
  output cell outside the simplifier.  Parametric in the hypotheses
  ‹elim_hyp› (variable elimination) and ‹bsubv_hyp› (backward subsumption);
  the frame of the final collection on the turn-off path is
  ‹Simp_Eliminate.gco_hyp_holds›.›
theorem ms_simp_eliminate'_spec_fr:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and oc: "ocell q s out"
  shows "ms_simp_eliminate' q turn_off out ∙ s ⦃λres t. me_post H F q s ss turn_off out res t ∧
           ofr q (ptr_span out) s t ∧ mres q res t⦄"
  unfolding me_unfold
  apply runs_to_vcg
  apply (rule sr.simp_rep_valid[OF r])
  subgoal premises PA for d1 mp vs1
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 s"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
    note C = er_cell[OF al1 r sd]
    have r1: "sr.simp_rep ?S1 q ss" and sd1: "sdisj q ?S1" and rv1: "root_ptr_valid (heap_typing ?S1) mp"
      and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    have oc1: "ocell q ?S1 out" by (rule ocell_otyk[OF oc C(7)])
    have dmo: "ptr_span out ∩ ptr_span mp = {}"
      using stack_alloc_facts(2)[OF al1] oc by (auto simp: ocell_def)
    note B = me_body_spec[OF EH BH ed r1 sd1 I rv1 cm oc1]
    have X: "me_body q turn_off out mp ∙ ?S1 ⦃λr u. (∀i<1. root_ptr_valid (heap_typing u) (mp +⇩p int i)) ∧
              me_post H F q s ss turn_off out r (heap_w8.stack_ptr_release 1 mp u) ∧
              ofr q (ptr_span out) s (heap_w8.stack_ptr_release 1 mp u) ∧
              mres q r (heap_w8.stack_ptr_release 1 mp u)⦄"
    proof (rule runs_to_weaken[OF B])
      fix res u assume P0: "me_post H F q ?S1 ss turn_off out res u ∧ ofr q (ptr_span mp ∪ ptr_span out) ?S1 u ∧
                            mres q res u"
      have P: "me_post H F q ?S1 ss turn_off out res u" using P0 by blast
      let ?T = "heap_w8.stack_ptr_release 1 mp u"
      have su: "sdisj q u" using P by (simp add: me_post_def)
      have oD: "otykD q ?S1 u" using P otyk_otykD by (auto simp: me_post_def)
      have rmp: "root_ptr_valid (heap_typing u) mp" by (rule C(2)[OF oD])
      have sT: "sdisj q ?T" by (rule C(3)[OF su oD])
      have hw: "heap_w8 ?T out = heap_w8 u out" by (rule lframe_w8'[OF C(6)[OF su oD] dmo])
      have Q: "me_post H F q s ss turn_off out res ?T"
      proof -
        from P[unfolded me_post_def] consider
            (d) "(∃e. res = Result e)" "otykD q ?S1 u" "Dead u (bp q)"
          | (z) S where "res = Result 1" "otyk q ?S1 u" "heap_w8 u out = 0" "¬ satisfiable F" "sr.simp_rep u q S" "slen S"
          | (o) S0 S where "res = Result 1" "otyk q ?S1 u" "heap_w8 u out ≠ 0" "sr.simp_rep u q S"
              "einv H F S0" "ok (sb S0)" "ekeep ss S0"
              "(turn_off = 0 ∧ eo_on_post H F S0 S) ∨ (turn_off ≠ 0 ∧ eo_off_post S0 S)"
          by blast
        then show ?thesis
        proof cases
          case d
          then show ?thesis unfolding me_post_def using C(5)[OF su d(2,3)] sT by blast
        next
          case (z S)
          note c = C(4)[OF su z(2,5)]
          show ?thesis unfolding me_post_def using c z sT hw by auto
        next
          case (o S0 S)
          note c = C(4)[OF su o(2,4)]
          show ?thesis unfolding me_post_def using c o(1,3,5-8) sT hw by auto
        qed
      qed
      have ofT: "ofr q (ptr_span out) s ?T" by (rule C(8)[OF su oD]) (use P0 in blast)
      have mT: "mres q res ?T"
      proof (cases "res = Result 0")
        case True then show ?thesis by simp
      next
        case False
        then obtain S where rS: "sr.simp_rep u q S" and nS: "¬ failed (sb S)" using P0 by (auto simp: mres_def)
        have nd: "¬ Dead u (bp q)" using Dead_simp_failed[OF _ rS] nS by blast
        have ou: "otyk q ?S1 u" using P nd by (auto simp: me_post_def)
        show ?thesis unfolding mres_def using C(4)[OF su ou rS] nS by blast
      qed
      show "(∀i<1. root_ptr_valid (heap_typing u) (mp +⇩p int i)) ∧ me_post H F q s ss turn_off out res ?T ∧
            ofr q (ptr_span out) s ?T ∧ mres q res ?T"
        using rmp Q ofT mT by simp
    qed
    show ?thesis apply (simp only: One_nat_def) using X[unfolded One_nat_def] by simp
  qed
  done

theorem ms_simp_eliminate'_spec:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and oc: "ocell q s out"
  shows "ms_simp_eliminate' q turn_off out ∙ s ⦃me_post H F q s ss turn_off out⦄"
  by (rule runs_to_weaken[OF ms_simp_eliminate'_spec_fr[OF EH BH ed r sd I oc]]) blast

text ‹G-FR: the value frame of ‹ms_simp_eliminate'›.  Every outcome leaves
  everything outside the simplifier footprint of the entry state, blocks
  fresh at entry and the cell ‹out› unchanged (‹ofr›); a non-failed outcome
  is an ‹nstep› (its footprint grows only into fresh blocks); a failed
  (‹Dead›) outcome returns 0.  The footprint of a failed end state is not
  represented, so there only ‹ofr› holds (it gives the frame of every caller
  object outside the footprint, e.g. by ‹int.rep_frame›).›
theorem ms_simp_eliminate'_fr:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and oc: "ocell q s out"
  shows "ms_simp_eliminate' q turn_off out ∙ s ⦃λres t. ofr q (ptr_span out) s t ∧
           (¬ Dead t (bp q) ⟶ nstep q (ptr_span out) s t) ∧ (Dead t (bp q) ⟶ res = Result 0)⦄"
proof (rule runs_to_weaken[OF ms_simp_eliminate'_spec_fr[OF EH BH ed r sd I oc]])
  fix res t
  assume P: "me_post H F q s ss turn_off out res t ∧ ofr q (ptr_span out) s t ∧ mres q res t"
  have "¬ Dead t (bp q) ⟹ otyk q s t" using P by (auto simp: me_post_def)
  then show "ofr q (ptr_span out) s t ∧ (¬ Dead t (bp q) ⟶ nstep q (ptr_span out) s t) ∧
             (Dead t (bp q) ⟶ res = Result 0)"
    using P ofr_nstep mres_Dead by blast
qed


text ‹After the turn-off path without a recorded interrupt (finding F-E1),
  the core API invariant holds for the current formula of the loop state,
  which the turned-off solver represents unchanged (eo_off_API).›
corollary me_off_API:
  assumes I: "einv H F S0" and ok: "ok (sb S0)" and p: "eo_off_post S0 S"
    and na: "¬ asynch_interrupt (cfg (sb S))"
  shows "API (scur S0) (sb S)" "scur S = scur S0" "sv S = sv S0" "linv F (sv S)"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z S0" using I unfolding einv_def ebase_def by blast
  have si: "simp_inv F S0"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF simp_wf_full2D(1)[OF w]]]] .
  have li: "linv F (sv S0)" using si ok by (simp add: simp_inv_def)
  have na0: "¬ asynch_interrupt (cfg (sb S0))" using na p by (simp add: eo_off_post_def)
  have dc: "sdc S0" and lr: "lrn (sb S0) = []" and tl: "tlim (sb S0) = []"
    and qh: "qh (sb S0) = length (trail (sb S0))" using I ok na0 by (auto simp: einv_def ebase_def)
  note A = eo_off_API[OF p li ok dc lr tl qh]
  show "API (scur S0) (sb S)" "scur S = scur S0" "sv S = sv S0" "linv F (sv S)" by (rule A(1), rule A(2), rule A(3), rule A(4))
qed

text ‹G-ASM: the base assumptions after the elimination (success exit of
  ‹me_post›) are those of its entry state.›
lemma me_post_asm:
  assumes "ekeep ss S0" "(turn_off = 0 ∧ eo_on_post H F S0 S) ∨ (turn_off ≠ 0 ∧ eo_off_post S0 S)"
  shows "asm (sb S) = asm (sb ss)"
  using assms by (auto simp: ekeep_def eo_on_post_def eo_off_post_def)

lemma me_post_ok_asm:
  assumes P: "me_post H F q s ss turn_off out res t" and h: "heap_w8 t out ≠ 0" and nd: "¬ Dead t (bp q)"
  shows "res = Result 1 ∧ otyk q s t ∧ (∃S0 S. sr.simp_rep t q S ∧ einv H F S0 ∧ ok (sb S0) ∧ ekeep ss S0 ∧
           asm (sb S) = asm (sb ss) ∧ ((turn_off = 0 ∧ eo_on_post H F S0 S) ∨ (turn_off ≠ 0 ∧ eo_off_post S0 S)))"
  using P h nd me_post_asm unfolding me_post_def by blast

end
