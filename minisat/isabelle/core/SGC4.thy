(* SIMP_PLAN WP4 class (c), SGC part 4: the simp-phase collection with
   simplification on, from simp_wf_occ to simp_wf_occ.

   - the cleanup step (ms_simp_cleanup_clauses: lazily removed clauses
     dropped, dirty occurrence lists cleaned) keeps simp_wf_occ (with R = {})
     and the formula view sv;
   - the reference hypothesis of SGC3's ms_simp_garbage_collect'_on is
     discharged from simp_wf_occ;
   - the relocation (gc_reloc of the base, renaming of the occurrence lists,
     of the subsumption queue and of bwdsub_tmpunit) re-establishes
     simp_wf_occ with the renamed dummy unit and the relocated zombies
     (finding K2: queue entries that are freed or zombies become zombies of
     the target), and keeps the formula view sv;
   - the collection through the collect hook (ms_solver_garbage_collect) and
     ms_solver_check_garbage in simplifier mode. *)
theory SGC4
  imports SGC3
begin

section ‹The cleanup step keeps ‹simp_wf_occ› and the view›

lemma cu_keep_slive: "slive S r ⟹ cu_keep (sb S) r"
  by (simp add: slive_def cu_keep_def)

lemma clits_cls_upd[simp]: "clits (c⦇cls := x⦈) = clits c" and cl_cls_upd[simp]: "cl (c⦇cls := x⦈) = cl c"
  by (simp_all add: clits_def cl_def fun_eq_iff)

lemma slive_cls_filter:
  "slive (S⦇sb := (sb S)⦇cls := filter (cu_keep (sb S)) (cls (sb S))⦈⦈) = slive S"
  by (auto simp: fun_eq_iff slive_def cu_keep_def cl_def)

lemma sv_cls_filter:
  "sv (S⦇sb := (sb S)⦇cls := filter (cu_keep (sb S)) (cls (sb S))⦈⦈) = sv S"
proof -
  have f: "filter (λx. cu_keep (sb S) x ∧ slive S x) (cls (sb S)) = filter (slive S) (cls (sb S))"
    by (rule filter_cong) (auto dest: cu_keep_slive)
  show ?thesis
    by (simp add: sv_def scur_def selim_def sfroz_def sdec_def slive_cls_filter filter_filter f α_def rootlen_def)
qed

lemma simp_wf_occ_cls_filter:
  assumes w: "simp_wf_occ H F R X Z S"
  shows "simp_wf_occ H F {} X Z (S⦇sb := (sb S)⦇cls := filter (cu_keep (sb S)) (cls (sb S))⦈⦈)"
proof -
  let ?S = "S⦇sb := (sb S)⦇cls := filter (cu_keep (sb S)) (cls (sb S))⦈⦈"
  note D = simp_wf_occD[OF w] simp_wfD[OF simp_wf_occD(1)[OF w]]
  have sw: "swf H {} X Z (sb ?S)" using swf_cleanup[OF D(2)] by simp
  have si: "simp_inv F ?S"
    using D(7) by (simp add: simp_inv_def sv_cls_filter occ_inv_def queue_ok_def slive_cls_filter clits_def cl_def)
  have oe: "s_use_simp ?S ⟹ occ_ext X ?S" using D(3) by (simp add: occ_ext_def)
  show ?thesis using sw si oe D(5,8,9,10) by (simp add: simp_wf_occ_def simp_wf_def slen_ok_def)
qed

lemma cleanup_eff_eq:
  "cleanup_eff ss = (occ_clean_all_eff ss)⦇sb := (sb (occ_clean_all_eff ss))⦇cls :=
     filter (cu_keep (sb (occ_clean_all_eff ss))) (cls (sb (occ_clean_all_eff ss)))⦈⦈"
  by (simp add: cleanup_eff_def occ_clean_all_eff_def)

theorem simp_wf_occ_cleanup:
  assumes w: "simp_wf_occ H F R X Z ss"
  shows "simp_wf_occ H F {} X Z (cleanup_eff ss)" "sv (cleanup_eff ss) = sv ss"
    "s_dirty_occ (cleanup_eff ss) = []"
proof -
  show "simp_wf_occ H F {} X Z (cleanup_eff ss)"
    unfolding cleanup_eff_eq by (rule simp_wf_occ_cls_filter[OF simp_wf_occ_clean_all[OF w]])
  have "sv (occ_clean_all_eff ss) = sv ss"
    by (simp add: occ_clean_all_eff_def)
  then show "sv (cleanup_eff ss) = sv ss" unfolding cleanup_eff_eq sv_cls_filter .
  show "s_dirty_occ (cleanup_eff ss) = []" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
qed

section ‹The simplifier references are present (hypothesis ‹sa› of SGC3)›

lemma simp_wf_occ_srefs:
  assumes w: "simp_wf_occ H F R X Z S" and u: "s_use_simp S"
  shows "srefs S ⊆ arefs (ar (sb S))"
proof -
  note D = simp_wf_occD[OF w] simp_wfD[OF simp_wf_occD(1)[OF w]]
  have o: "occ_all (s_occ S) ⊆ arefs (ar (sb S))"
    using simp_wf_occ_refs[OF w u] by (auto simp: occ_all_def)
  have q: "set (s_queue S) ⊆ arefs (ar (sb S))"
    using D(7) u by (auto simp: simp_inv_def queue_ok_def)
  have t: "s_tmpunit S ∈ arefs (ar (sb S))"
    using SW5_X_alive[OF swfD(6)[OF D(2)], of "s_tmpunit S"] D(9)[OF u] by (simp add: alive_def)
  show ?thesis using o q t by (simp add: srefs_def)
qed

corollary simp_wf_occ_srefs_cleanup:
  assumes w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss"
  shows "srefs (cleanup_eff ss) ⊆ arefs (ar (sb ss))"
  using simp_wf_occ_srefs[OF simp_wf_occ_cleanup(1)[OF w]] u
  by (simp add: cleanup_eff_def occ_clean_all_eff_def)

section ‹The relocation re-establishes ‹simp_wf_occ› (pure)›

lemma occ_ok_P_shrink:
  assumes "occ_ok n Oc L Kc P D" "∀r. L r ⟶ r ∈ P'" "∀v<n. set (fst (Oc ! v)) ⊆ P'"
  shows "occ_ok n Oc L Kc P' D"
proof -
  note O = occ_okD[OF assms(1)]
  show ?thesis
  proof (rule occ_okI)
    show "⋀r. L r ⟹ r ∈ P'" using assms(2) by blast
    show "⋀v r. v < n ⟹ r ∈ set (fst (Oc ! v)) ⟹ r ∈ P'" using assms(3) by blast
  qed (fact O(1,3,4,6,7,8,9))+
qed

lemma occ_ok_P_mono: "occ_ok n Oc L Kc P D ⟹ P ⊆ P' ⟹ occ_ok n Oc L Kc P' D"
  unfolding occ_ok_def by blast

text ‹A present reference outside the database and the dummy units has
  mark 1: it is freed or a zombie (SW5).›
lemma swf_mark1:
  assumes w: "swf H {} X Z cs" and r: "r ∈ arefs (ar cs)" and nd: "r ∉ db_refs cs" and nX: "r ∉ X"
  shows "c_mark (aclause (ar cs) r) = 1"
proof -
  let ?A = "ar cs"
  note S = swfD(6)[OF w]
  have wf: "arena_wf' ?A" using S by (simp add: SW5_def)
  note ix = aidx_props_w2[OF wf r]
  let ?sl = "a_slots ?A ! aidx ?A r"
  have sl: "?sl ∈ set (a_slots ?A)" using ix(1) by simp
  have all: "∀s∈set (a_slots ?A). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    using S by (simp add: SW5_def)
  have mk: "(s_freed ?sl ∨ r ∈ Z) ⟷ c_mark (aclause ?A r) = 1"
    using all[rule_format, OF sl] ix(2) by (simp add: aclause_def)
  have nr: "¬ s_reloced ?sl" using S sl by (simp add: SW5_def)
  have al: "alive ?A r ⟷ ¬ s_freed ?sl" using r nr by (simp add: alive_def)
  show ?thesis
  proof (cases "s_freed ?sl")
    case False
    then have "alive ?A r" using al by simp
    then have "r ∈ Z" using SW5_alive_cases[OF S] nd nX by fastforce
    then show ?thesis using mk by simp
  qed (use mk in simp)
qed

lemma srn_sel[simp]:
  "sb ((srn S ρ)⦇sb := c⦈) = c" "s_occ ((srn S ρ)⦇sb := c⦈) = occ_ren ρ (s_occ S)"
  "s_queue ((srn S ρ)⦇sb := c⦈) = map ρ (s_queue S)" "s_tmpunit ((srn S ρ)⦇sb := c⦈) = ρ (s_tmpunit S)"
  "s_dirty_occ ((srn S ρ)⦇sb := c⦈) = s_dirty_occ S" "s_use_simp ((srn S ρ)⦇sb := c⦈) = s_use_simp S"
  "s_frozen ((srn S ρ)⦇sb := c⦈) = s_frozen S" "s_elim ((srn S ρ)⦇sb := c⦈) = s_elim S"
  "s_ecl ((srn S ρ)⦇sb := c⦈) = s_ecl S"
  by (simp_all add: srn_def)

text ‹The relocated simplifier state: base relocated into ‹T› (database,
  dummy unit, and the remaining simplifier references ‹Y›, which become
  zombies), occurrence lists, queue and dummy unit renamed.  The formula view
  is unchanged.›
theorem simp_wf_occ_gc_reloc:
  assumes w: "simp_wf_occ H F {} X Z S" and u: "s_use_simp S" and nd: "s_dirty_occ S = []"
    and I: "relinvX (ar (sb S)) (srefs S ∪ db_refs (sb S)) ρ T"
    and xT: "a_xfield T = a_xfield (ar (sb S))"
  defines "Y ≡ srefs S - db_refs (sb S) - {s_tmpunit S}"
  shows "simp_wf_occ H F {} {ρ (s_tmpunit S)} (ρ ` Y) ((srn S ρ)⦇sb := gc_reloc (clean_all_eff (sb S)) ρ T⦈)"
    "sv ((srn S ρ)⦇sb := gc_reloc (clean_all_eff (sb S)) ρ T⦈) = sv S"
proof -
  let ?cs = "sb S" let ?c = "clean_all_eff (sb S)" let ?c' = "gc_reloc ?c ρ T"
  let ?S = "(srn S ρ)⦇sb := ?c'⦈" let ?tu = "s_tmpunit S" let ?OC = "s_occ S"
  let ?Rr = "srefs S ∪ db_refs (sb S)"
  note D = simp_wf_occD[OF w] simp_wfD[OF simp_wf_occD(1)[OF w]]
  have Xe: "X = {?tu}" using D(9)[OF u] .
  note CA = clean_all_swf[OF D(2)]
  obtain W where cW: "?c = ?cs⦇cst.wl := W, dirties := []⦈" using CA(3) by blast
  have sa: "srefs S ⊆ arefs (ar ?cs)" by (rule simp_wf_occ_srefs[OF w u])
  have tuR: "?tu ∈ srefs S" by (simp add: srefs_def)
  have Rr: "?Rr = db_refs ?c ∪ {?tu} ∪ Y" using cW tuR by (auto simp: Y_def db_refs_def)
  have Yp: "∀r∈Y. r ∈ arefs (ar ?c) ∧ c_mark (aclause (ar ?c) r) = 1"
    using sa swf_mark1[OF D(2)] Xe cW by (auto simp: Y_def)
  have I': "relinvX (ar ?c) (db_refs ?c ∪ {?tu} ∪ Y) ρ T" using I Rr cW by simp
  have ndw: "∀x<2 * nv ?c. ¬ snd (cst.wl ?c ! x)" using CA(2) cW by simp
  have G: "swf H {} (ρ ` {?tu}) (ρ ` Y) ?c'"
    by (rule gc_reloc_swf(1)[OF CA(1) ndw I' refl]) (use Xe Yp in auto)
  have gB: "inj_on ρ ?Rr" "ρ ` ?Rr = arefs T" "∀r∈?Rr. aclause T (ρ r) = reloc_cl T (aclause (ar ?cs) r)"
    using I by (simp_all add: relinvX_def)
  have CL: "clits ?c' (ρ r) = clits ?cs r" if "r ∈ ?Rr" for r
    using gB(3) that cW by (simp add: cl_def clits_def reloc_cl_def new_clause_def)
  have dbR: "db_refs ?cs ⊆ ?Rr" "srefs S ⊆ ?Rr" by auto
  have clsR: "set (cls ?cs) ⊆ ?Rr" "set (lrn ?cs) ⊆ ?Rr" using dbR(1) by (auto simp: db_refs_def)
  have sl0: "slive S r ⟷ r ∈ set (cls ?cs)" for r
    using swf_slive[OF D(2)] by (auto simp: slive_def)
  have G': "swf H {} (ρ ` {?tu}) (ρ ` Y) (sb ?S)" using G by simp
  have sl1: "slive ?S u ⟷ u ∈ set (cls ?c')" for u
    using swf_slive[OF G'] by (auto simp: slive_def)
  have cls': "cls ?c' = map ρ (cls ?cs)" "lrn ?c' = map ρ (lrn ?cs)" using cW by simp_all
  have clsc: "cls ?c = cls ?cs" using cW by simp
  have sl1r: "slive ?S (ρ r) ⟷ slive S r" if "r ∈ ?Rr" for r
    using sl1 sl0 cls'(1) inj_on_image_mem_iff[OF gB(1) that clsR(1)] by (simp only: set_map)
  ― ‹the formula view›
  have sc0: "scur S = map (clits ?cs) (cls ?cs) @ units (root (α ?cs))" by (rule swf_scur[OF D(2)])
  have sc1: "scur ?S = map (clits ?c') (cls ?c') @ units (root (α ?c'))" using swf_scur[OF G'] by simp
  have mc: "map (clits ?c') (cls ?c') = map (clits ?cs) (cls ?cs)"
    using CL clsR(1) cls'(1) by auto
  have rt: "root (α ?c') = root (α ?cs)" using cW by (simp add: α_def rootlen_def)
  have sc: "scur ?S = scur S" using sc0 sc1 mc rt by simp
  have nv': "nv ?c' = nv ?cs" "dec ?c' = dec ?cs" "ok ?c' = ok ?cs" using cW by simp_all
  show sv: "sv ?S = sv S" using sc nv' by (simp add: sv_def selim_def sfroz_def sdec_def)
  ― ‹occurrence lists›
  have oi0: "occ_inv S" using D(4)[OF u] .
  have o0: "occ_ok (nv ?cs) ?OC (slive S) (clits ?cs) ?Rr []"
  proof (rule occ_ok_P_shrink[of _ _ _ _ "arefs (ar ?cs)"])
    show "occ_ok (nv ?cs) ?OC (slive S) (clits ?cs) (arefs (ar ?cs)) []" using oi0 nd by (simp add: occ_inv_def)
    show "∀r. slive S r ⟶ r ∈ ?Rr" using sl0 clsR(1) by blast
    have "length ?OC = nv ?cs" using occ_okD(1)[OF oi0[unfolded occ_inv_def]] .
    then show "∀v<nv ?cs. set (fst (?OC ! v)) ⊆ ?Rr" using dbR(2) by (auto simp: srefs_def occ_all_def)
  qed
  have o1: "occ_ok (nv ?cs) (map (λ(rs, d). (map ρ rs, d)) ?OC) (slive ?S) (clits ?c') (ρ ` ?Rr) []"
  proof (rule occ_rename[OF o0 gB(1)])
    show "∀r∈?Rr. slive ?S (ρ r) = slive S r ∧ (slive S r ⟶ clits ?c' (ρ r) = clits ?cs r)"
      using sl1r CL by blast
    show "∀u. slive ?S u ⟶ u ∈ ρ ` ?Rr" using sl1 clsc clsR(1) by auto
  qed
  have oi: "occ_inv ?S" using o1 gB(2) nv' nd by (simp add: occ_inv_def occ_ren_def)
  have qo: "queue_ok ?S" using gB(2) dbR(2) by (auto simp: queue_ok_def srefs_def)
  have si: "simp_inv F ?S"
    using D(7) sv nv' oi qo u by (simp add: simp_inv_def)
  ― ‹the extension›
  have e0: "occ_ext X S" using D(3)[OF u] .
  have orr: "occ_refs_ok {ρ ?tu} (set (lrn ?c')) (occ_ren ρ ?OC)"
    unfolding occ_ren_def cls'(2)
  proof (rule occ_refs_ok_rename, intro allI impI ballI)
    fix v r assume v: "v < length ?OC" and r: "r ∈ set (fst (?OC ! v))"
    have rR: "r ∈ ?Rr" using v r dbR(2) by (auto simp: srefs_def occ_all_def)
    have "r ≠ ?tu" "r ∉ set (lrn ?cs)" using e0 v r Xe by (auto simp: occ_ext_def occ_refs_ok_def)
    then show "ρ r ∉ {ρ ?tu} ∧ ρ r ∉ set (map ρ (lrn ?cs))"
      using inj_on_image_mem_iff[OF gB(1) rR clsR(2)] inj_onD[OF gB(1) _ rR] tuR by auto
  qed
  have oe: "occ_ext {ρ ?tu} ?S" using orr e0 nv' nd by (simp add: occ_ext_def)
  have sl: "slen_ok ?S" using D(5) nv' by (simp add: slen_ok_def)
  show "simp_wf_occ H F {} {ρ ?tu} (ρ ` Y) ?S"
    using G' si oe sl u D(10)[OF u] xT cW by (simp add: simp_wf_occ_def simp_wf_def)
qed

section ‹The frame of the whole collection›

lemma sfresh_mono_fp: "sfresh s F B ⟹ F ⊆ F' ⟹ sfresh s F' B"
  by (auto simp: sfresh_def)

lemma sofp_lframe:
  assumes r: "sr.simp_rep s q ss" and fr: "lframe A s t" and dA: "A ∩ sr.sofp s q = {}"
  shows "sr.sofp t q = sr.sofp s q"
proof -
  have dc: "A ∩ sr.scfp s q c = {}" for c using dA sr.scfp_sofp[OF r, of c] by blast
  note cf = sr.screp_frame[OF sr.simp_rep_screp[OF r] fr dc]
  have scb: "sr.scblk t q c = sr.scblk s q c" for c using cf[of c] by (simp add: sr.scblk_def)
  show ?thesis by (simp add: sr.sofp_def scb)
qed

text ‹Assembling the frame of ‹ms_simp_garbage_collect›: stack allocation
  and initialisation of the target ‹p›, steps over the simplifier footprint
  and the target, and a final step (relocation of the base, move, release)
  whose result footprint is covered.›
lemma sgc_frame:
  assumes L1: "lframe (ptr_span p) s s2" and e2: "sr.ssfp s2 q = sr.ssfp s q"
    and af2: "arena_fp s2 p = ptr_span p" and sf: "ptr_span p ⊆ stack_free (heap_typing s)"
    and F: "fstep (λu. sr.ssfp u q ∪ arena_fp u p) s2 {} s4"
    and b4: "sfresh s4 (sr.ssfp s4 q ∪ arena_fp s4 p) B4" "lframe (sr.ssfp s4 q ∪ arena_fp s4 p ∪ B4) s4 t"
      "sr.ssfp t q ⊆ sr.ssfp s4 q ∪ arena_fp s4 p ∪ B4"
  shows "simp_step q s t"
proof -
  let ?G = "λu. sr.ssfp u q ∪ arena_fp u p"
  obtain B where b: "sfresh s2 (?G s2) B" "lframe (?G s2 ∪ B ∪ {}) s2 s4" "?G s4 ⊆ ?G s2 ∪ B"
    using F by (auto simp: fstep_def)
  have G2: "?G s2 = sr.ssfp s q ∪ ptr_span p" using e2 af2 by simp
  let ?B = "ptr_span p ∪ B ∪ B4"
  have fr: "lframe (sr.ssfp s q ∪ ?B) s t"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF L1 b(2)] b4(2)]]) (use b(3) G2 in blast)
  have ty2: "x ∉ ptr_span p ⟹ heap_typing s2 x = heap_typing s x" for x using lframe_typing_out[OF L1] .
  have ty4: "x ∉ ?G s2 ∪ B ⟹ heap_typing s4 x = heap_typing s2 x" for x using lframe_typing_out[OF b(2)] by simp
  have fs: "sfresh s (sr.ssfp s q) ?B"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ ?B"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span p")
      case True then show ?thesis using sf by blast
    next
      case np: False
      have e: "heap_typing s x = heap_typing s2 x" using ty2[OF np] by simp
      have back2: "¬ fst (heap_typing s2 x) ∨ x ∈ stack_free (heap_typing s2) ⟹ ?thesis"
      proof (elim disjE)
        assume "¬ fst (heap_typing s2 x)" then show ?thesis using e by simp
      next
        assume "x ∈ stack_free (heap_typing s2)" then show ?thesis using stack_free_pt[of x "heap_typing s2" "heap_typing s", OF _ e] by blast
      qed
      show ?thesis
      proof (cases "x ∈ ?G s2 ∪ B")
        case True
        then show ?thesis
        proof
          assume "x ∈ ?G s2" then show ?thesis using G2 np by blast
        next
          assume "x ∈ B"
          then have "x ∈ ?G s2 ∨ ¬ fst (heap_typing s2 x) ∨ x ∈ stack_free (heap_typing s2)"
            using b(1) by (auto simp: sfresh_def)
          then show ?thesis using G2 np back2 by blast
        qed
      next
        case False
        then have xB4: "x ∈ B4" and nG4: "x ∉ ?G s4" using x np b(3) by auto
        have "¬ fst (heap_typing s4 x) ∨ x ∈ stack_free (heap_typing s4)"
          using b4(1) xB4 nG4 by (auto simp: sfresh_def)
        then show ?thesis
        proof (elim disjE)
          assume "¬ fst (heap_typing s4 x)" then show ?thesis using ty4[OF False] back2 by simp
        next
          assume "x ∈ stack_free (heap_typing s4)"
          then show ?thesis using stack_free_pt[of x "heap_typing s4" "heap_typing s2", OF _ ty4[OF False, symmetric]] back2 by blast
        qed
      qed
    qed
  qed
  have ft: "sr.ssfp t q ⊆ sr.ssfp s q ∪ ?B" using b4(3) b(3) G2 by blast
  show ?thesis unfolding simp_step_def using fs fr ft by blast
qed

lemma simp_step_fstep_tgt:
  assumes st: "simp_step q s t" and a: "arena_fp t p = arena_fp s p"
  shows "fstep (λu. sr.ssfp u q ∪ arena_fp u p) s {} t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: simp_step_def)
  show ?thesis
    by (rule fstepI[OF b(2), of _ B]) (use b(1,3) a in ‹auto elim: sfresh_mono_fp›)
qed

text ‹SGC3's ‹ms_simp_garbage_collect'_on› (same proof) with the frame of
  every outcome added: the whole collection, including the stack-allocated
  target arena and its blocks, is a simplifier step (‹simp_step›).›
theorem ms_simp_garbage_collect'_on_fr:
  assumes r: "sr.simp_rep s q ss" and on: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and sa: "srefs (cleanup_eff ss) ⊆ arefs (ar (sb ss))"
  defines "c0 ≡ (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T. sr.simp_rep t q ((srn (cleanup_eff ss) ρ)⦇sb := gc_reloc (clean_all_eff c0) ρ T⦈) ∧
         relinvX ((ar c0)⦇a_xfield := a_xfield (ar (sb ss))⦈) (srefs (cleanup_eff ss) ∪ db_refs c0) ρ T ∧
         a_xfield T = a_xfield (ar (sb ss)))))⦄"
proof -
  let ?c = "sb ss" let ?ss1 = "cleanup_eff ss" let ?c1 = "sb (cleanup_eff ss)"
  let ?S = "ar ?c" let ?xf = "a_xfield (ar ?c)"
  note sw0 = swfD[OF sw]
  have "arena_wf' ((ar ?c)⦇a_xfield := x⦈)" using sw0(6) unfolding SW5_def by simp
  then have aw: "arena_wfx (ar ?c)" unfolding arena_wfx_def by blast
  have ca: "set (cls ?c) ⊆ arefs (ar ?c)"
  proof -
    have "set (cls ?c) ⊆ db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ∪ R"
      by (auto simp: db_refs_drop)
    moreover have "db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ⊆ arefs (ar ?c)"
      using swf_reloc_hyps(11,12)[OF sw refl, of x "{}" id 0] by (auto simp: db_refs_def)
    moreover have "R ⊆ arefs (ar ?c)"
      using sw0(6) unfolding SW5_def by auto
    ultimately show ?thesis by blast
  qed
  have c1: "?c1 = ?c⦇cls := filter (cu_keep ?c) (cls ?c)⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c0_def c1)
  have sw1: "swf H {} X Z c0"
    using swf_cleanup[OF sw] unfolding e0 by simp
  have arc1: "ar ?c1 = ?S" using c1 by simp
  have Sc0: "(ar c0)⦇a_xfield := ?xf⦈ = ?S" by (simp add: c0_def arc1)
  have c0c1: "c0⦇ar := ?S⦈ = ?c1" by (simp add: c0_def c1)
  note CU = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk ms_simp_cleanup_clauses'_spec]
  have fl: "(extra_clause_field_C (arena_C (base_C (heap_MsSimpSolver_C s q))) ≠ 0) = ?xf"
    using solver_rep_arena[OF sr.simp_rep_base[OF r]]
    by (simp add: arena_rep_def heap_MsSolver_C_comp_reads)
  show ?thesis
    unfolding ms_simp_garbage_collect'_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal premises P for d ptr vs
    proof -
      let ?s1 = "heap_MsArena_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      let ?own = "ptr_val ptr"
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)" using P(2) by simp
      note sfa = stack_alloc_facts[OF al]
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using arena_stack_acquire[OF al, of vs] by simp_all
      have dps: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
      have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
        by (rule sr.simp_rep_frame[OF r A1(1)]) (use dps in blast)
      have v1: "IS_VALID(MsArena_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have sk1: "sskeep q s ?s1" by (rule sk_acq_MsArena_C[OF sskeep_refl[OF sd] P(2)])
      have fl1: "(extra_clause_field_C (heap_MsArena_C ?s1 (PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']))) ≠ 0) = ?xf"
      proof -
        have AR1: "arena_rep ?s1 (sar (bp q)) (ar ?c)" using solver_rep_arena[OF sr.simp_rep_base[OF conjunct1[OF r1]]] .
        show ?thesis unfolding base_arena_ptr using AR1 unfolding arena_rep_def by blast
      qed
      note INIT = runs_to_partial_runs_to_fuse[OF ms_arena_init'_sk[OF sk1]
                    runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF v1]]]
      show ?thesis
        apply (rule runs_to_weaken[OF INIT])
        subgoal premises Q for r2 s2
        proof -
          have rv: "r2 = Result ()" by (cases r2) (simp_all add: default_unit_def)
          have sk2: "sskeep q s s2" and i2: "arena_rep s2 ptr (empty_arena ?xf)" and af2: "arena_fp s2 ptr = ptr_span ptr"
            and f12: "lframe (ptr_span ptr) ?s1 s2" using Q fl1 by simp_all
          have ty2: "heap_typing s2 = d" using Q A1(2) by (auto simp: unchanged_typing_on_def equal_on_def fun_eq_iff)
          have L02: "lframe (ptr_span ptr) s s2" using lframe_trans[OF A1(1) f12] by simp
          have r2: "sr.simp_rep s2 q ss ∧ sr.ssfp s2 q = sr.ssfp s q"
            using sr.simp_rep_frame[OF conjunct1[OF r1] f12] dps r1 by auto
          note CU2 = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sk2]
                       ms_simp_cleanup_clauses'_spec[OF conjunct1[OF r2] _ aw ca]]
          show ?thesis
            unfolding rv
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF CU2])
            subgoal using ok .
            subgoal premises Q3 for r3 s3
            proof -
              have e3: "r3 = Result 1" and r3: "sr.simp_rep s3 q ?ss1" and st3: "simp_step q s2 s3" and sk3: "sskeep q s s3"
                using Q3 nf by simp_all
              obtain B3 where b3: "sfresh s2 (sr.ssfp s2 q) B3" "lframe (sr.ssfp s2 q ∪ B3) s2 s3"
                  "sr.ssfp s3 q ⊆ sr.ssfp s2 q ∪ B3"
                using st3 by (auto simp: simp_step_def)
              have a3: "arena_rep s3 ptr (empty_arena ?xf) ∧ arena_fp s3 ptr = arena_fp s2 ptr ∧ B3 ∩ arena_fp s3 ptr = {}"
                by (rule arena_rep_frame_sfresh[OF i2 b3(2) b3(1)]) (use dps r2 af2 in auto)
              have F23: "fstep (λu. sr.ssfp u q ∪ arena_fp u ptr) s2 {} s3"
                by (rule simp_step_fstep_tgt[OF st3]) (use a3 in simp)
              have e2: "sr.ssfp s2 q = sr.ssfp s q" using r2 by simp
              have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by simp
              have dps3: "ptr_span ptr ∩ sr.ssfp s3 q = {}" using b3(3) a3 af2 dps r2 by blast
              have ty3: "∀x∈ptr_span ptr. heap_typing s3 x = d x"
                using lframe_typing_out[OF b3(2)] dps r2 a3 af2 ty2 by blast
              have rb3: "solver_rep s3 (bp q) ?c1" by (rule sr.simp_rep_base[OF r3])
              have dt3: "arena_fp s3 ptr ∩ sfp s3 (bp q) = {}"
                using dps3 a3 af2 sr.sfp_ssfp[of s3 q] by blast
              have G3: "gstX (bp q) ptr ((ar c0)⦇a_xfield := ?xf⦈) {} id (empty_arena ?xf)
                          (c0⦇ar := gc_mark ((ar c0)⦇a_xfield := ?xf⦈) {} id ?own⦈) s3"
                unfolding gstX_def gc_mark_empty Sc0 c0c1
                using rb3 a3 dt3 relinvX_init[of ?S id ?xf] arc1 by (simp add: empty_arena_def)
              have G3': "gstX (bp q) ptr ?S {} id (empty_arena ?xf) ?c1 s3"
                using G3 unfolding gc_mark_empty Sc0 c0c1 .
              have dts3: "arena_fp s3 ptr ∩ sr.ssfp s3 q = {}" using dps3 a3 af2 by simp
              have G3s: "sgstX q ptr ?S {} id (empty_arena ?xf) ?ss1 s3"
                unfolding sgstX_def using r3 G3' dts3 sskeep_sdisj[OF sk3] by simp
              have nrS: "∀s∈set (a_slots ?S). ¬ s_reloced s"
                using swf_reloc_hyps(2)[OF sw1 refl] by (simp add: c0_def c1)
              have u1: "s_use_simp ?ss1" using on by (simp add: cleanup_eff_def occ_clean_all_eff_def)
              have nf1: "¬ failed (sb ?ss1)" using nf c1 by simp
              note SRon = runs_to_partial_runs_to_fuse[OF ms_simp_reloc_all'_sk[OF sk3]
                            ms_simp_reloc_all'_on[OF G3s aw nrS u1 nf1 sa]]
              show ?thesis
                unfolding e3
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF SRon])
                subgoal premises S4 for r4 s4
                proof -
                  have sk4: "sskeep q s s4" using S4 by blast
                  consider (sfail) "r4 = Result 0" "sgdead q ptr s3 s4"
                    | (sok) R1 ρ1 T1 where "r4 = Result 1" "sgstX q ptr ?S R1 ρ1 T1 (sren ?ss1 ?S R1 ρ1 ?own) s4"
                        "R1 = srefs ?ss1" "sgstep q ptr s3 {} s4"
                    using S4 by auto
                  then show ?thesis
                    proof cases
                      case sfail
                      have g4: "sr.SDead s4 q" "∃T'. arena_rep s4 ptr T'" "arena_fp s4 ptr ∩ sr.ssfp s4 q = {}"
                          "sgstep q ptr s3 {} s4"
                        using sfail(2) by (auto simp: sgdead_def)
                      obtain T' where g: "Dead s4 (bp q)" "arena_rep s4 ptr T'" "arena_fp s4 ptr ∩ sfp s4 (bp q) = {}"
                          "GC.tkeep ptr s3 s4"
                      proof
                        obtain ssd where "sr.simp_rep s4 q ssd" "failed (sb ssd)" using g4(1) by (auto simp: sr.SDead_def)
                        then show "Dead s4 (bp q)" by (auto intro: DeadI dest: sr.simp_rep_base)
                        show "arena_rep s4 ptr (SOME T'. arena_rep s4 ptr T')" using g4(2) by (rule someI_ex)
                        show "arena_fp s4 ptr ∩ sfp s4 (bp q) = {}" using g4(3) sr.sfp_ssfp[of s4 q] by blast
                        show "GC.tkeep ptr s3 s4" using g4(4) by (simp add: sgstep_def)
                      qed
                      obtain c' where cu: "solver_rep s4 (bp q) c'" "failed c'" using g(1) by (auto simp: Dead_def)
                      note REL = runs_to_partial_runs_to_fuse[OF ms_arena_release'_sk[OF sk4] ms_arena_release'_spec_tk[OF g(2)]]
                      show ?thesis
                        using sfail(1)
                        apply simp
                        apply runs_to_vcg
                        apply (rule runs_to_weaken[OF REL])
                        subgoal premises Q6 for r6 t6
                        proof -
                          have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                          have sk6: "sskeep q s t6" and fr6: "lframe (arena_fp s4 ptr) s4 t6" and k6: "GC.tkeep ptr s4 t6"
                            using Q6 by simp_all
                          have rt6: "solver_rep t6 (bp q) c' ∧ sfp t6 (bp q) = sfp s4 (bp q)"
                            by (rule solver_rep_frame[OF cu(1) fr6]) (use g(3) in blast)
                          have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                            using ty3 g(4) k6 by (auto simp: GC.tkeep_def)
                          have spu: "ptr_span ptr ⊆ arena_fp s4 ptr" by (rule arena_span_sub)
                          have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using rt6 g(3) spu by blast
                          have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule arena_stack_release_local[OF al tyt])
                          have rt7: "solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) c'"
                            using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 by blast
                          have sk7: "sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule sk_rel_MsArena_C[OF al sk6 sskeep_refl[OF sd]])
                          have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                          have fr7: "simp_step q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                          proof -
                            let ?t7 = "heap_MsArena_C.stack_ptr_release 1 ptr t6"
                            have F34: "fstep (λu. sr.ssfp u q ∪ arena_fp u ptr) s3 {} s4" using g4(4) by (simp add: sgstep_def)
                            have LL: "lframe (arena_fp s4 ptr) s4 ?t7"
                              by (rule lframe_mono[OF lframe_trans[OF fr6 lr]]) (use arena_span_sub[of ptr s4] in blast)
                            obtain ssd where sd4: "sr.simp_rep s4 q ssd" using g4(1) by (auto simp: sr.SDead_def)
                            have e7: "sr.ssfp ?t7 q = sr.ssfp s4 q"
                              using sr.simp_rep_frame[OF sd4 LL] g4(3) by blast
                            show ?thesis
                              by (rule sgc_frame[OF L02 e2 af2 sfs fstep_trans[OF F23 F34], of "{}"])
                                 (use LL e7 in ‹auto simp: sfresh_def elim: lframe_mono›)
                          qed
                          show ?thesis unfolding rv6
                            apply (simp only: case_exception_or_result_Result)
                            apply runs_to_vcg
                            using rvt sk7 rt7 cu(2) fr7 by (auto intro: DeadI)
                        qed
                        done
                  next
                    case sok
                    let ?ss4 = "sren ?ss1 ?S R1 ρ1 ?own"
                    have r4: "sr.simp_rep s4 q ?ss4" and da4: "arena_fp s4 ptr ∩ sr.ssfp s4 q = {}"
                      using sok(2) by (simp_all add: sgstX_def)
                    have ty4: "∀x∈ptr_span ptr. heap_typing s4 x = d x"
                      using ty3 sok(4) by (auto simp: sgstep_def GC.tkeep_def)
                    have sbe: "sb ?ss4 = c0⦇ar := gc_mark ?S R1 ρ1 ?own⦈" by (simp add: c0_def sren_def)
                    have G4: "gstX (bp q) ptr ?S R1 ρ1 T1 (c0⦇ar := gc_mark ?S R1 ρ1 ?own⦈) s4"
                      using sok(2) sbe by (simp add: sgstX_def)
                    note RA = runs_to_partial_runs_to_fuse[OF ms_solver_reloc_all'_sk[OF sk4]
                                ms_solver_reloc_all'_swf[OF sw1 Sc0[symmetric] G4]]
                    show ?thesis
                      unfolding sok(1)
                      apply (simp only: case_exception_or_result_Result)
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF RA])
                      subgoal premises Q5 for r5 t
                      proof -
                        consider (fail) "r5 = Result 0" "sskeep q s t" "gdead (bp q) ptr s4 t"
                          | (ok) R ρ T where "r5 = Result 1" "sskeep q s t"
                              "gstX (bp q) ptr ?S R ρ T
                                 ((gc_reloc (clean_all_eff c0) ρ T)⦇ar := gc_mark ?S R ρ ?own⦈) t"
                              "R = R1 ∪ db_refs c0" "gstep (bp q) ptr s4 {} t" "∀x∈R1. ρ x = ρ1 x"
                          using Q5 by auto
                        then show ?thesis
                    proof cases
                      case fail
                      obtain T' where g: "Dead t (bp q)" "arena_rep t ptr T'" "arena_fp t ptr ∩ sfp t (bp q) = {}"
                          "gstep (bp q) ptr s4 {} t"
                        using fail(3) by (auto simp: gdead_def)
                      obtain c' where cu: "solver_rep t (bp q) c'" "failed c'" using g(1) by (auto simp: Dead_def)
                      note REL = runs_to_partial_runs_to_fuse[OF ms_arena_release'_sk[OF fail(2)] ms_arena_release'_spec_tk[OF g(2)]]
                      show ?thesis
                        using fail(1)
                        apply simp
                        apply runs_to_vcg
                        apply (rule runs_to_weaken[OF REL])
                        subgoal premises Q6 for r6 t6
                        proof -
                          have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                          have sk6: "sskeep q s t6" and fr6: "lframe (arena_fp t ptr) t t6" and k6: "GC.tkeep ptr t t6"
                            using Q6 by simp_all
                          have rt6: "solver_rep t6 (bp q) c' ∧ sfp t6 (bp q) = sfp t (bp q)"
                            by (rule solver_rep_frame[OF cu(1) fr6]) (use g(3) in blast)
                          have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                            using ty4 g(4) k6 by (auto simp: gstep_def GC.tkeep_def)
                          have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                          have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using rt6 g(3) spu by blast
                          have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule arena_stack_release_local[OF al tyt])
                          have rt7: "solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) c'"
                            using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 by blast
                          have sk7: "sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule sk_rel_MsArena_C[OF al sk6 sskeep_refl[OF sd]])
                          have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                          have fr7: "simp_step q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                          proof -
                            let ?t7 = "heap_MsArena_C.stack_ptr_release 1 ptr t6"
                            have F34: "fstep (λu. sr.ssfp u q ∪ arena_fp u ptr) s3 {} s4" using sok(4) by (simp add: sgstep_def)
                            obtain B4 where b4: "sfresh s4 (sfp s4 (bp q) ∪ arena_fp s4 ptr) B4"
                                "lframe (sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4 ∪ {}) s4 t"
                                "sfp t (bp q) ∪ arena_fp t ptr ⊆ sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4"
                              using g(4) by (auto simp: gstep_def)
                            have LL: "lframe (sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4) s4 ?t7"
                              by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF b4(2) fr6] lr]])
                                 (use b4(3) arena_span_sub[of ptr t] in blast)
                            have dA: "(sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4) ∩ sr.sofp s4 q = {}"
                              by (rule frame_sfresh_disj[OF b4(1)])
                                 (use sr.simp_rep_sofp_sfp[OF r4] da4 sr.sofp_ssfp[of s4 q] sr.simp_rep_typed[OF r4] sr.simp_rep_stack_disj[OF r4] in auto)
                            have so: "sr.sofp ?t7 q = sr.sofp s4 q" by (rule sofp_lframe[OF r4 LL dA])
                            have sf7: "sfp ?t7 (bp q) = sfp t (bp q)"
                              using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 rt6 by auto
                            have e7: "sr.ssfp ?t7 q ⊆ sr.ssfp s4 q ∪ arena_fp s4 ptr ∪ B4"
                              using so sf7 b4(3) sr.sfp_ssfp[of s4 q] by (auto simp: sr.ssfp_def)
                            show ?thesis
                              by (rule sgc_frame[OF L02 e2 af2 sfs fstep_trans[OF F23 F34] _ _ e7])
                                 (use b4(1) LL sr.sfp_ssfp[of s4 q] in ‹auto elim: sfresh_mono_fp lframe_mono›)
                          qed
                          show ?thesis unfolding rv6
                            apply (simp only: case_exception_or_result_Result)
                            apply runs_to_vcg
                            using rvt sk7 rt7 cu(2) fr7 by (auto intro: DeadI)
                        qed
                        done
                        next
                      case ok
                      let ?cR = "gc_reloc (clean_all_eff c0) ρ T"
                      let ?cu = "?cR⦇ar := gc_mark (?S) R ρ ?own⦈"
                      have g: "solver_rep t (bp q) ?cu" "arena_rep t ptr T" "relinvX (?S) R ρ T"
                        "arena_fp t ptr ∩ sfp t (bp q) = {}" "a_xfield T = a_xfield (?S)"
                        using ok(3) by (simp_all add: gstX_def)
                      have au: "arena_rep t (sar (bp q)) (ar ?cu)" by (rule solver_rep_arena[OF g(1)])
                      have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                      have dmv: "ptr_span ptr ∩ arena_fp t (sar (bp q)) = {}"
                        using g(4) spu solver_arena_fp_sfp[of t "bp q"] by blast
                      note MV = runs_to_partial_runs_to_fuse[OF ms_arena_move'_sk[OF ok(2)]
                                  runs_to_partial_runs_to_fuse[OF ms_arena_move'_tk[OF au dmv] ms_arena_move'_solver[OF g(1) g(2) g(4)]]]
                      have hkR: "hooks ?cR = hooks ?c"
                      proof -
                        obtain W where W: "clean_all_eff c0 = c0⦇cst.wl := W, dirties := []⦈" using clean_all_swf(3)[OF sw1] by blast
                        show ?thesis using W c1 by (simp add: c0_def)
                      qed
                      have fin: "root_ptr_valid (heap_typing t6) ptr ∧
                          sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6) ∧
                          sr.simp_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) q (?ss4⦇sb := ?cR⦈) ∧
                          simp_step q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                        if mv: "sskeep q s t6 ∧ GC.tkeep ptr t t6 ∧ solver_rep t6 (bp q) (?cu⦇ar := T⦈) ∧
                          arena_rep t6 ptr (empty_arena (a_xfield T)) ∧
                          arena_fp t6 ptr = ptr_span ptr ∧ lframe (sfp t (bp q) ∪ arena_fp t ptr) t t6 ∧
                          sfp t6 (bp q) ⊆ sfp t (bp q) ∪ (arena_fp t ptr - ptr_span ptr)" for t6
                      proof -
                        let ?t7 = "heap_MsArena_C.stack_ptr_release 1 ptr t6"
                        have e: "?cu⦇ar := T⦈ = ?cR" by (simp add: gc_reloc_def)
                        have rt6: "solver_rep t6 (bp q) ?cR" using mv e by simp
                        have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                          using ty4 ok(5) mv by (auto simp: gstep_def GC.tkeep_def)
                        have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using mv g(4) spu by blast
                        have lr: "lframe (ptr_span ptr) t6 ?t7" by (rule arena_stack_release_local[OF al tyt])
                        have rt7: "solver_rep ?t7 (bp q) ?cR ∧ sfp ?t7 (bp q) = sfp t6 (bp q)"
                          using solver_rep_frame[OF rt6 lr] dt6 by blast
                        have sk7: "sskeep q s ?t7" by (rule sk_rel_MsArena_C[OF al conjunct1[OF mv] sskeep_refl[OF sd]])
                        obtain B4 where b4: "sfresh s4 (sfp s4 (bp q) ∪ arena_fp s4 ptr) B4"
                            "lframe (sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4 ∪ {}) s4 t"
                            "sfp t (bp q) ∪ arena_fp t ptr ⊆ sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4"
                          using ok(5) by (auto simp: gstep_def)
                        have dA: "(sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4) ∩ sr.sofp s4 q = {}"
                          by (rule frame_sfresh_disj[OF b4(1)])
                             (use sr.simp_rep_sofp_sfp[OF r4] da4 sr.sofp_ssfp[of s4 q] sr.simp_rep_typed[OF r4] sr.simp_rep_stack_disj[OF r4] in auto)
                        have L: "lframe (sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4) s4 ?t7"
                          by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF b4(2) conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF mv]]]]]]] lr]])
                             (use b4(3) arena_span_sub[of ptr s4] spu in auto)
                        have bd: "sfp ?t7 (bp q) ∩ sr.sofp s4 q = {}" using rt7 mv b4(3) dA by blast
                        have sd7: "ssded q s4 ?t7" by (rule ssded_sym_trans[OF sskeep_ssded[OF sk4] sskeep_ssded[OF sk7]])
                        have hk: "coll_hook (hooks ?cR) ≠ 0 ⟶ coll_ctx (hooks ?cR) = ptr_val q"
                          using sr.simp_rep_ctx[OF r] hkR by simp
                        note K = sr.simp_rep_keep[OF r4 L dA conjunct1[OF rt7] bd sd7 hk]
                        have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                        have F34: "fstep (λu. sr.ssfp u q ∪ arena_fp u ptr) s3 {} s4" using sok(4) by (simp add: sgstep_def)
                        have sf7: "sfp ?t7 (bp q) = sfp t6 (bp q)"
                          using solver_rep_frame[OF rt6 lr] dt6 by auto
                        have e7: "sr.ssfp ?t7 q ⊆ sr.ssfp s4 q ∪ arena_fp s4 ptr ∪ B4"
                          using K sf7 mv b4(3) sr.sfp_ssfp[of s4 q] by (auto simp: sr.ssfp_def)
                        have fr7: "simp_step q s ?t7"
                          by (rule sgc_frame[OF L02 e2 af2 sfs fstep_trans[OF F23 F34] _ _ e7])
                             (use b4(1) L sr.sfp_ssfp[of s4 q] in ‹auto elim: sfresh_mono_fp lframe_mono›)
                        show ?thesis using K rvt sk7 fr7 by simp
                      qed
                      have ag: "∀y∈srefs ?ss1. ρ y = ρ1 y" using ok(6) sok(3) by simp
                      have rel: "relinvX ((ar c0)⦇a_xfield := ?xf⦈) (srefs ?ss1 ∪ db_refs c0) ρ T ∧ a_xfield T = ?xf"
                        using g(3,5) ok(4) sok(3) by (simp add: Sc0)
                      have fin': "(?ss4⦇sb := ?cR⦈) = (srn ?ss1 ρ)⦇sb := ?cR⦈" by (rule sren_srn[OF ag])
                      show ?thesis
                        using ok(1)
                        supply ms_report_garbage_collection'_spec[THEN iffD2, runs_to_vcg] ms_wrap_int'_Some[simp]
                        apply (simp only: base_arena_ptr)
                        apply simp
                        apply runs_to_vcg
                        subgoal using sdisj_valid[OF sskeep_sdisj[OF ok(2)]] by simp
                        subgoal by (rule arena_rep_valid[OF g(2)])
                        subgoal by (rule runs_to_weaken[OF MV[folded base_arena_ptr]]) (use fin rel fin' in ‹auto simp: default_unit_def›)
                        subgoal by (rule runs_to_weaken[OF MV[folded base_arena_ptr]]) (use fin rel fin' in ‹auto simp: default_unit_def›)
                        done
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
    qed
    done
qed

section ‹The collection through the collect hook, from ‹simp_wf_occ››

text ‹The simplifier state after the collection: base cleaned and relocated
  into ‹T›, occurrence lists (cleaned), queue and dummy unit renamed by ‹ρ›.›
definition sgc_res :: "sst ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ sst" where
  "sgc_res ss ρ T = ss⦇sb := gc_reloc (clean_all_eff (sb (cleanup_eff ss))) ρ T,
     s_occ := occ_ren ρ (s_occ (cleanup_eff ss)), s_dirty_occ := [],
     s_queue := map ρ (s_queue ss), s_tmpunit := ρ (s_tmpunit ss)⦈"

lemma sgc_res_eq:
  "(srn (cleanup_eff ss) ρ)⦇sb := gc_reloc (clean_all_eff (sb (cleanup_eff ss))) ρ T⦈ = sgc_res ss ρ T"
  by (simp add: srn_def sgc_res_def cleanup_eff_def occ_clean_all_eff_def)

lemma sgc4_clean_fold_shape: "∃W. foldl clean_step cs ds = cs⦇cst.wl := W⦈"
proof (induction ds arbitrary: cs)
  case Nil show ?case by (rule exI[of _ "cst.wl cs"]) simp
next
  case (Cons d ds)
  obtain W where W: "foldl clean_step (clean_step cs d) ds = (clean_step cs d)⦇cst.wl := W⦈" using Cons.IH by blast
  have "∃V. clean_step cs d = cs⦇cst.wl := V⦈"
    by (cases "snd (cst.wl cs ! nat d)") (auto simp: clean_step_def clean_watch_eff_def intro: exI[of _ "cst.wl cs"])
  then show ?case using W by auto
qed

lemma sgc4_clean_all_shape: "∃W. clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈"
  using sgc4_clean_fold_shape[of cs "dirties cs"] by (auto simp: clean_all_eff_def)

lemma sgc_res_sb:
  "∃W. sb (sgc_res ss ρ T) = gc_reloc ((sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss)), cst.wl := W, dirties := []⦈) ρ T"
proof -
  obtain W where "clean_all_eff (sb (cleanup_eff ss)) = (sb (cleanup_eff ss))⦇cst.wl := W, dirties := []⦈"
    using sgc4_clean_all_shape by blast
  then show ?thesis by (auto simp: sgc_res_def cleanup_eff_def occ_clean_all_eff_def)
qed

lemma sgc_res_sb_sel[simp]:
  "nv (sb (sgc_res ss ρ T)) = nv (sb ss)" "trail (sb (sgc_res ss ρ T)) = trail (sb ss)"
  "tlim (sb (sgc_res ss ρ T)) = tlim (sb ss)" "ass (sb (sgc_res ss ρ T)) = ass (sb ss)"
  "lvl (sb (sgc_res ss ρ T)) = lvl (sb ss)" "dec (sb (sgc_res ss ρ T)) = dec (sb ss)"
  "ok (sb (sgc_res ss ρ T)) = ok (sb ss)" "failed (sb (sgc_res ss ρ T)) = failed (sb ss)"
  "hooks (sb (sgc_res ss ρ T)) = hooks (sb ss)" "qh (sb (sgc_res ss ρ T)) = qh (sb ss)"
  "ar (sb (sgc_res ss ρ T)) = T" "dirties (sb (sgc_res ss ρ T)) = []"
proof -
  obtain W where e: "sb (sgc_res ss ρ T) =
      gc_reloc ((sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss)), cst.wl := W, dirties := []⦈) ρ T"
    using sgc_res_sb by blast
  show "nv (sb (sgc_res ss ρ T)) = nv (sb ss)" "trail (sb (sgc_res ss ρ T)) = trail (sb ss)"
    "tlim (sb (sgc_res ss ρ T)) = tlim (sb ss)" "ass (sb (sgc_res ss ρ T)) = ass (sb ss)"
    "lvl (sb (sgc_res ss ρ T)) = lvl (sb ss)" "dec (sb (sgc_res ss ρ T)) = dec (sb ss)"
    "ok (sb (sgc_res ss ρ T)) = ok (sb ss)" "failed (sb (sgc_res ss ρ T)) = failed (sb ss)"
    "hooks (sb (sgc_res ss ρ T)) = hooks (sb ss)" "qh (sb (sgc_res ss ρ T)) = qh (sb ss)"
    "ar (sb (sgc_res ss ρ T)) = T" "dirties (sb (sgc_res ss ρ T)) = []"
    by (simp_all add: e)
qed

lemma sgc_res_sel[simp]:
  "length (s_occ (sgc_res ss ρ T)) = length (s_occ ss)" "s_queue (sgc_res ss ρ T) = map ρ (s_queue ss)"
  "s_tmpunit (sgc_res ss ρ T) = ρ (s_tmpunit ss)" "s_dirty_occ (sgc_res ss ρ T) = []"
  "s_use_simp (sgc_res ss ρ T) = s_use_simp ss" "s_frozen (sgc_res ss ρ T) = s_frozen ss"
  "s_elim (sgc_res ss ρ T) = s_elim ss" "s_ecl (sgc_res ss ρ T) = s_ecl ss"
  by (simp_all add: sgc_res_def cleanup_eff_def occ_clean_all_eff_def occ_ren_def)

text ‹The simp-phase collection as the C calls it (‹ms_solver_garbage_collect›
  on the embedded base, dispatching through the collect hook to
  ‹ms_simp_garbage_collect›), from ‹simp_wf_occ› with simplification on: on
  success the result satisfies ‹simp_wf_occ› with no lazily removed clause,
  the renamed dummy unit and some zombies, and the formula view ‹sv› is
  unchanged; the frame is a simplifier step.›
theorem ms_simp_garbage_collect'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss)))⦄"
proof -
  let ?ss1 = "cleanup_eff ss" let ?x = "a_xfield (ar (sb ss))"
  note D = simp_wf_occD[OF w]
  have sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := ?x⦈⦈)" using D(2) by simp
  have ok: "ca_ok ss" by (rule simp_wf_occ_ca_ok[OF w on nf])
  note sa = simp_wf_occ_srefs_cleanup[OF w on]
  note C = simp_wf_occ_cleanup[OF w]
  have ar1: "ar (sb ?ss1) = ar (sb ss)" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have c0: "(sb ?ss1)⦇ar := (ar (sb ss))⦇a_xfield := ?x⦈⦈ = sb ?ss1" using ar1 by simp
  have on1: "s_use_simp ?ss1" using on by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have tu1: "s_tmpunit ?ss1 = s_tmpunit ss" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  note GC = ms_simp_garbage_collect'_on_fr[OF r on nf sd ok sw sa, unfolded c0]
  have post: "∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
      simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss"
    if rt: "sr.simp_rep t q ((srn ?ss1 ρ)⦇sb := gc_reloc (clean_all_eff (sb ?ss1)) ρ T⦈)"
      and I: "relinvX ((ar (sb ?ss1))⦇a_xfield := ?x⦈) (srefs ?ss1 ∪ db_refs (sb ?ss1)) ρ T"
      and xT: "a_xfield T = ?x" for t ρ T
  proof -
    have I': "relinvX (ar (sb ?ss1)) (srefs ?ss1 ∪ db_refs (sb ?ss1)) ρ T" using I ar1 by simp
    have xT': "a_xfield T = a_xfield (ar (sb ?ss1))" using xT ar1 by simp
    note G = simp_wf_occ_gc_reloc[OF C(1) on1 C(3) I' xT', unfolded sgc_res_eq tu1]
    have sv: "sv (sgc_res ss ρ T) = sv ss" using G(2) C(2) by simp
    have st: "s_tmpunit (sgc_res ss ρ T) = ρ (s_tmpunit ss)" by (simp add: sgc_res_def)
    show ?thesis using rt[unfolded sgc_res_eq] G(1) sv st by metis
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF GC])
    apply (elim conjE disjE exE)
    subgoal by blast
    subgoal for res t ρ T using post[of t ρ T] by blast
    done
qed

corollary ms_solver_garbage_collect'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss)))⦄"
  by (rule ms_solver_garbage_collect'_hook[OF r nf h hn ms_simp_garbage_collect'_wf[OF r w on nf sd]])

text ‹‹ms_solver_check_garbage› in simplifier mode, from ‹simp_wf_occ›: no
  collection (state unchanged), a failure (negative fraction, ‹sfailed›), a
  failed collection (‹Dead›), or the collection above.›
theorem ms_solver_check_garbage'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss))))⦄"
proof (rule ms_solver_check_garbage'_hook[OF r nf h hn])
  show "ms_simp_garbage_collect' q ∙ s ⦃λres t. (res = Result 0 ∨ res = Result 1) ∧ sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss))))⦄"
    by (rule runs_to_weaken[OF ms_simp_garbage_collect'_wf[OF r w on nf sd]]) auto
  show "solver_fail' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss))))⦄"
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sd]] solver_fail'_sfailed[OF r]]]) (auto simp: sfailed_def)
qed (use sskeep_refl[OF sd] in simp)

end
