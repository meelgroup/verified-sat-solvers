(* SIMP_PLAN WP4 class (c), SAddClause3: towards the total spec of the
   simp-mode ms_simp_add_clause (c/minisat_simp.c) on the simplifier state
   (sr.simp_rep), for a caller-owned literal vector outside the simplifier
   footprint.

   Contents:
   - occ_app: the occurrence lists after the loop of lines 205-217 (the new
     reference appended to the list of each of its variables);
   - simp_wf_occ_gen: simp_wf_occ for a new state from the old one, with a
     new formula;
   - sinp_add_cls_cases: the base step either keeps the clause vector or is
     the long case (the C test clauses.size == old_size + 1);
   - simp_wf_occ_short / simp_wf_occ_long: simp_wf_occ H (F @ [C]) after the
     base step, with the occurrence lists and the subsumption queue extended
     in the long case while simplification is on.

   Open (see the plan file): the use_rcheck branch (ms_simp_implied) puts
   several decisions with reason CREF_UNDEF on decision level 1; W4 of swf
   requires each such decision to open its level, so swf does not hold
   between the enqueues and the swf specs of propagate do not apply. *)
theory SAddClause3
  imports SAddClause2 Simp_Clause
begin

section ‹The occurrence lists after the add loop›

definition occ_app :: "32 word ⇒ lit list ⇒ (32 word list × bool) list ⇒ (32 word list × bool) list" where
  "occ_app r Ks OC = map (λv. if v ∈ lit_var ` set Ks then (fst (OC ! v) @ [r], snd (OC ! v)) else OC ! v)
                         [0..<length OC]"

lemma occ_app_len[simp]: "length (occ_app r Ks OC) = length OC"
  by (simp add: occ_app_def)

lemma occ_app_nth:
  "v < length OC ⟹ occ_app r Ks OC ! v = (if v ∈ lit_var ` set Ks then (fst (OC ! v) @ [r], snd (OC ! v)) else OC ! v)"
  by (simp add: occ_app_def)

lemma occ_app_nil[simp]: "occ_app r [] OC = OC"
  by (rule nth_equalityI) (simp_all add: occ_app_nth)

lemma occ_app_snoc:
  assumes "lit_var l ∉ lit_var ` set Ks"
  shows "occ_app r (Ks @ [l]) OC =
         (occ_app r Ks OC)[lit_var l := (fst (occ_app r Ks OC ! lit_var l) @ [r], snd (occ_app r Ks OC ! lit_var l))]"
proof (rule nth_equalityI)
  fix i assume i: "i < length (occ_app r (Ks @ [l]) OC)"
  show "occ_app r (Ks @ [l]) OC ! i =
        (occ_app r Ks OC)[lit_var l := (fst (occ_app r Ks OC ! lit_var l) @ [r], snd (occ_app r Ks OC ! lit_var l))] ! i"
  proof (cases "i = lit_var l")
    case True then show ?thesis using i assms by (simp add: occ_app_nth)
  next
    case False then show ?thesis using i by (simp add: occ_app_nth)
  qed
qed simp

section ‹‹simp_wf_occ› for a new state›

lemma slive_cong: "sb S' = sb S ⟹ slive S' = slive S"
  by (simp add: fun_eq_iff slive_def)

lemma slive_scratch[simp]:
  "slive (S⦇s_nocc := N, s_touched := T, s_ntouched := nt, s_eheap := HS, s_eix := IX⦈) = slive S"
  "slive (S⦇s_occ := OC, s_queue := Q⦈) = slive S"
  by (simp_all add: fun_eq_iff slive_def)

lemma sv_cong:
  "sb S' = sb S ⟹ s_ecl S' = s_ecl S ⟹ s_elim S' = s_elim S ⟹ s_frozen S' = s_frozen S ⟹ sv S' = sv S"
  using slive_cong[of S' S] by (simp add: sv_def scur_def selim_def sfroz_def sdec_def)

lemma simp_wf_occ_gen:
  assumes w: "simp_wf_occ H F R X Z S" and sw: "swf H R X Z (sb S')"
    and li: "ok (sb S') ⟹ linv F' (sv S')" and nok: "¬ ok (sb S') ⟹ ¬ satisfiable F'"
    and e: "s_tmpunit S' = s_tmpunit S" "s_use_simp S' = s_use_simp S" "nv (sb S') = nv (sb S)"
      "s_frozen S' = s_frozen S" "s_elim S' = s_elim S" "s_dirty_occ S' = s_dirty_occ S"
    and xf: "s_use_simp S ⟹ a_xfield (ar (sb S')) = a_xfield (ar (sb S))"
    and oi: "s_use_simp S ⟹ occ_inv S' ∧ queue_ok S' ∧ occ_refs_ok X (set (lrn (sb S'))) (s_occ S')"
  shows "simp_wf_occ H F' R X Z S'"
proof -
  note SW = simp_wf_occD[OF w] and SD0 = simp_wfD[OF simp_wf_occD(1)[OF w]]
  have si: "simp_inv F' S'" using li nok oi e(2) by (simp add: simp_inv_def)
  have oe: "occ_ext X S'" if u: "s_use_simp S'"
    using SW(3) u oi e by (simp add: occ_ext_def)
  have "simp_wf H F' R X Z S'" using sw si SD0(3-5) xf e by (simp add: simp_wf_def)
  then show ?thesis using oe SW(5) e by (simp add: simp_wf_occ_def slen_ok_def)
qed

text ‹The fields the loop writes besides the occurrence lists do not occur
  in ‹simp_wf_occ›.›
lemma simp_wf_occ_scratch:
  "simp_wf_occ H F R X Z S ⟹
   simp_wf_occ H F R X Z (S⦇s_nocc := N, s_touched := T, s_ntouched := nt, s_eheap := HS, s_eix := IX⦈)"
  by (simp add: simp_wf_occ_def simp_wf_def simp_inv_def occ_inv_def queue_ok_def occ_ext_def slen_ok_def
                sv_def scur_def selim_def sfroz_def sdec_def) blast

section ‹The base step and the clause vector›

text ‹Copies of SMaintain2's ‹occ_ok_cong_set› and ‹slive_SW5›.›
lemma occ_ok_cong_set3:
  assumes "∀r. L r ⟶ set (Kg r) = set (Kf r)"
  shows "occ_ok n Oc L Kg P D = occ_ok n Oc L Kf P D"
proof -
  have e: "⋀r. L r ⟹ set (Kg r) = set (Kf r)" using assms by blast
  show ?thesis unfolding occ_ok_def by (simp add: e imp_conjL cong: conj_cong)
qed

lemma slive_SW5_3:
  assumes "SW5 R X Z (sb S)"
  shows "slive S r ⟷ r ∈ set (cls (sb S)) ∧ r ∉ R"
proof -
  have Ra0: "∀r∈R. r ∈ arefs (ar (sb S)) ∧ ¬ alive (ar (sb S)) r" using assms unfolding SW5_def by (elim conjE) assumption
  show ?thesis using Ra0 SW5_alive_cls[OF assms, of r] by (auto simp: slive_def)
qed

lemma sinp_add_cls_cases:
  assumes "sinp_add H R X Z cs C cs'"
  shows "cls cs' = cls cs ∨
         (∃Ks A' r. ok cs ∧ 2 ≤ length Ks ∧ inp_alloc_ok' (ar cs) A' r Ks ∧ cs' = attach_eff (inp_push cs A' r) r)"
  using assms
proof cases
  case (unit Cs l)
  then obtain c'' cr where "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  then show ?thesis using spg_postD(5) by fastforce
qed auto

lemma long_cls_ne: "inp_alloc_ok' (ar cs) A' r Ks ⟹ cls (attach_eff (inp_push cs A' r) r) ≠ cls cs"
  by simp

section ‹The invariant after the base step›

lemma swf_slive:
  assumes "swf H R X Z (sb S)"
  shows "slive S r ⟷ r ∈ set (cls (sb S)) ∧ r ∉ R"
  by (rule slive_SW5_3[OF swfD(6)[OF assms]])

text ‹Every case but the long one keeps the clause vector, the arena
  references, liveness and the literal sets.›
lemma sinp_add_short_frame:
  assumes st: "sinp_add H R X Z cs C cs'" and c: "cls cs' = cls cs"
  shows "arefs (ar cs') = arefs (ar cs) ∧ (∀r∈arefs (ar cs). set (clits cs' r) = set (clits cs r)) ∧
         a_xfield (ar cs') = a_xfield (ar cs) ∧ nv cs' = nv cs ∧ lrn cs' = lrn cs"
  using st
proof cases
  case (unit Cs l)
  then obtain c'' cr where pp: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      and e: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  note FR = spg_post_frame[OF pp] and D = spg_postD[OF pp]
  have "nv c'' = nv cs" using D(1) by (simp add: prel_def enq_def)
  moreover have "set (clits c'' r) = set (clits cs r)" if "r ∈ arefs (ar cs)" for r
    using FR(5) that by (simp add: enq_def clits_def cl_def)
  ultimately show ?thesis using e FR(2,6) D(6) by (simp add: enq_def clits_def cl_def)
next
  case (long Cs Ks A' r)
  then show ?thesis using c by simp
qed simp_all

theorem simp_wf_occ_short:
  assumes w: "simp_wf_occ H F R X Z ss" and st: "sinp_add H R X Z (sb ss) C cs'"
    and c: "cls cs' = cls (sb ss)" and d0: "tlim (sb ss) = []"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and C: "∀l∈set C. valid_lit (vn (sv ss)) l ∧ lit_var l ∉ velim (sv ss)"
  shows "simp_wf_occ H (F @ [C]) R X Z (ss⦇sb := cs'⦈)"
proof -
  let ?S = "ss⦇sb := cs'⦈"
  note SW = simp_wf_occD[OF w]
  note B = simp_add_base_step[OF st SW(2) d0 simp_wfD(2)[OF SW(1)] lent lel C]
  note FR = sinp_add_short_frame[OF st c]
  have sl: "slive ?S = slive ss"
    using swf_slive[OF SW(2)] swf_slive[of H R X Z ?S] B(1) c by (simp add: fun_eq_iff)
  have ck: "∀r. slive ss r ⟶ set (clits cs' r) = set (clits (sb ss) r)"
    using FR by (auto simp: slive_def alive_def)
  have oi: "occ_inv ?S ∧ queue_ok ?S ∧ occ_refs_ok X (set (lrn (sb ?S))) (s_occ ?S)" if u: "s_use_simp ss"
  proof -
    have "occ_inv ss" "occ_ext X ss" using SW(3,4) u by simp_all
    moreover have "queue_ok ss" using simp_wfD(2)[OF SW(1)] u by (simp add: simp_inv_def)
    ultimately show ?thesis
      unfolding occ_inv_def queue_ok_def occ_ext_def
      using occ_ok_cong_set3[of "slive ss" "clits cs'" "clits (sb ss)"] ck sl FR by simp
  qed
  show ?thesis
    by (rule simp_wf_occ_gen[OF w]) (use B FR oi in simp_all)
qed

theorem simp_wf_occ_long:
  assumes w: "simp_wf_occ H F R X Z ss" and st: "sinp_add H R X Z (sb ss) C cs'"
    and lg: "inp_alloc_ok' (ar (sb ss)) A' r Ks" "cs' = attach_eff (inp_push (sb ss) A' r) r"
    and d0: "tlim (sb ss) = []"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and C: "∀l∈set C. valid_lit (vn (sv ss)) l ∧ lit_var l ∉ velim (sv ss)"
  shows "simp_wf_occ H (F @ [C]) R X Z
           (ss⦇sb := cs', s_occ := if s_use_simp ss then occ_app r Ks (s_occ ss) else s_occ ss,
               s_queue := if s_use_simp ss then s_queue ss @ [r] else s_queue ss⦈)"
proof -
  let ?S1 = "ss⦇sb := cs'⦈"
  let ?S = "ss⦇sb := cs', s_occ := if s_use_simp ss then occ_app r Ks (s_occ ss) else s_occ ss,
               s_queue := if s_use_simp ss then s_queue ss @ [r] else s_queue ss⦈"
  note SW = simp_wf_occD[OF w]
  note B = simp_add_base_step[OF st SW(2) d0 simp_wfD(2)[OF SW(1)] lent lel C]
  note W5 = swfD(6)[OF SW(2)]
  have al: "arena_wf' A'" "a_xfield A' = a_xfield (ar (sb ss))" "r ∉ arefs (ar (sb ss))"
      "arefs A' = insert r (arefs (ar (sb ss)))"
      "∀r'∈arefs (ar (sb ss)). aclause A' r' = aclause (ar (sb ss)) r' ∧ alive A' r' = alive (ar (sb ss)) r'"
      "alive A' r" "c_lits (aclause A' r) = Ks" "c_mark (aclause A' r) = 0"
    using lg(1) by (simp_all add: inp_alloc_ok'_def)
  have Ra0: "∀x∈R. x ∈ arefs (ar (sb ss)) ∧ ¬ alive (ar (sb ss)) x" using W5 unfolding SW5_def by (elim conjE) assumption
  have Ra: "∀x∈R. x ∈ arefs (ar (sb ss))" using Ra0 by blast
  have sv: "sv ?S = sv ?S1" by (rule sv_cong) simp_all
  have li: "ok cs' ⟹ linv (F @ [C]) (sv ?S)" using B(2) sv by simp
  have sl: "slive ?S1 u ⟷ slive ss u ∨ u = r" for u
    using swf_slive[OF SW(2), of u] swf_slive[of H R X Z ?S1 u] B(1) lg(2) Ra al(3) by auto
  have ckr: "clits cs' r = Ks" using lg(2) al(7) by (simp add: clits_def cl_def)
  have cko: "clits cs' u = clits (sb ss) u" if "slive ss u" for u
    using that al(5) lg(2) by (auto simp: slive_def alive_def clits_def cl_def)
  have oi: "occ_inv ?S ∧ queue_ok ?S ∧ occ_refs_ok X (set (lrn (sb ?S))) (s_occ ?S)" if u: "s_use_simp ss"
  proof -
    have o: "occ_inv ss" and e: "occ_ext X ss" using SW(3,4) u by simp_all
    have qo: "queue_ok ss" using simp_wfD(2)[OF SW(1)] u by (simp add: simp_inv_def)
    note O = occ_okD[OF o[unfolded occ_inv_def]]
    have Kv: "∀l∈set Ks. lit_var l < nv (sb ss)"
    proof -
      have "r ∈ db_refs cs'" "r ∉ R" using lg(2) al(3) Ra by (auto simp: db_refs_def)
      then show ?thesis using SW5_clause(5)[OF swfD(6)[OF B(1)]] ckr lg(2) by (auto simp: valid_lit_def)
    qed
    have "occ_ok (nv (sb ss)) (occ_app r Ks (s_occ ss)) (slive ?S1) (clits cs') (arefs (ar cs')) (s_dirty_occ ss)"
    proof (rule occ_add[OF o[unfolded occ_inv_def] al(3) Kv])
      show "length (occ_app r Ks (s_occ ss)) = nv (sb ss)" using O(1) by simp
      show "∀v<nv (sb ss). occ_app r Ks (s_occ ss) ! v =
              (if v ∈ lit_var ` set Ks then (fst (s_occ ss ! v) @ [r], snd (s_occ ss ! v)) else s_occ ss ! v)"
        using O(1) by (simp add: occ_app_nth)
      show "∀u. slive ?S1 u ⟷ slive ss u ∨ u = r" using sl by blast
      show "clits cs' r = Ks" by (rule ckr)
      show "∀u. slive ss u ⟶ clits cs' u = clits (sb ss) u" using cko by blast
      show "insert r (arefs (ar (sb ss))) ⊆ arefs (ar cs')" using al(4) lg(2) by simp
    qed
    then have oi: "occ_inv ?S" using u lg(2) by (simp add: occ_inv_def slive_def)
    have q: "queue_ok ?S" using qo u al(4) lg(2) by (auto simp: queue_ok_def)
    have Xa: "X ⊆ arefs (ar (sb ss))" using SW5_X_alive[OF W5] by (auto simp: alive_def)
    have La: "set (lrn (sb ss)) ⊆ arefs (ar (sb ss))"
      using W5 SW5_alive_lrn[OF W5] by (auto simp: alive_def)
    have "occ_refs_ok X (set (lrn (sb ss))) (occ_app r Ks (s_occ ss))"
      by (rule occ_refs_ok_add[of X "set (lrn (sb ss))" "s_occ ss" _ r])
         (use e Xa La al(3) in ‹auto simp: occ_ext_def occ_app_nth›)
    then show ?thesis using oi q u lg(2) by simp
  qed
  show ?thesis
    by (rule simp_wf_occ_gen[OF w]) (use B li oi lg al(2) in ‹simp_all›)
qed

section ‹Joint steps of the simplifier and the caller vector›

lemma sastep_trans:
  assumes 1: "sastep q lp X s t" and 2: "sastep q lp Y t u"
    and xl: "∀x∈X. x ∉ sr.ssfp t q ∪ int.fp t lp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  shows "sastep q lp (X ∪ Y) s u"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q ∪ int.fp s lp) B1" "lframe (sr.ssfp s q ∪ int.fp s lp ∪ B1 ∪ X) s t"
      "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B1"
    using 1 by (auto simp: sastep_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q ∪ int.fp t lp) B2" "lframe (sr.ssfp t q ∪ int.fp t lp ∪ B2 ∪ Y) t u"
      "sr.ssfp u q ∪ int.fp u lp ⊆ sr.ssfp t q ∪ int.fp t lp ∪ B2"
    using 2 by (auto simp: sastep_def)
  have x2: "X ∩ B2 = {}" using b2(1) xl by (auto simp: sfresh_def)
  have sf: "sfresh s (sr.ssfp s q ∪ int.fp s lp) (B1 ∪ B2)" by (rule sfresh_trans_step[OF b1 b2(1) x2])
  have fr: "lframe (sr.ssfp s q ∪ int.fp s lp ∪ (B1 ∪ B2) ∪ (X ∪ Y)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  show ?thesis unfolding sastep_def using sf fr b1(3) b2(3) by blast
qed

lemma sastep_mono: "sastep q lp X s t ⟹ X ⊆ Y ⟹ sastep q lp Y s t"
  unfolding sastep_def by (blast intro: lframe_mono)

text ‹A fresh block (a stack slot acquired and released inside the call)
  leaves the frame set.›
lemma sastep_absorb:
  assumes st: "sastep q lp (X ∪ A) s t" and f: "sfresh s (sr.ssfp s q ∪ int.fp s lp) A"
  shows "sastep q lp X s t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q ∪ int.fp s lp) B" "lframe (sr.ssfp s q ∪ int.fp s lp ∪ B ∪ (X ∪ A)) s t"
      "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B"
    using st by (auto simp: sastep_def)
  show ?thesis
    unfolding sastep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q ∪ int.fp s lp) (B ∪ A)" by (rule sfresh_Un[OF b(1) f])
    show "lframe (sr.ssfp s q ∪ int.fp s lp ∪ (B ∪ A) ∪ X) s t" by (rule lframe_mono[OF b(2)]) blast
    show "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ (B ∪ A)" using b(3) by blast
  qed
qed

lemma sastep_simp_step:
  assumes st: "simp_step q s t" and ir: "irep s lp W" and d: "int.fp s lp ∩ sr.ssfp s q = {}"
    and ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}"
  shows "sastep q lp {} s t ∧ irep t lp W ∧ int.fp t lp = int.fp s lp"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: simp_step_def)
  have dB: "(sr.ssfp s q ∪ B) ∩ int.fp s lp = {}"
    by (rule frame_sfresh_disj[OF b(1)]) (use d ds int.rep_typed[OF irep_rep[OF ir]] in auto)
  have I: "irep t lp W ∧ int.fp t lp = int.fp s lp" by (rule irep_frame[OF ir b(2) dB])
  have "sastep q lp {} s t"
    unfolding sastep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q ∪ int.fp s lp) B" by (rule sfresh_mono[OF b(1)]) auto
    show "lframe (sr.ssfp s q ∪ int.fp s lp ∪ B ∪ {}) s t" by (rule lframe_mono[OF b(2)]) auto
    show "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B" using b(3) I by blast
  qed
  then show ?thesis using I by blast
qed

lemma sastep_lframe:
  assumes r: "sr.simp_rep s q ss" and ir: "irep s lp W" and fr: "lframe A s t"
    and dA: "A ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "sastep q lp A s t ∧ sr.simp_rep t q ss ∧ irep t lp W ∧ int.fp t lp = int.fp s lp ∧ sr.ssfp t q = sr.ssfp s q"
proof -
  have R: "sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF r fr]) (use dA in blast)
  have I: "irep t lp W ∧ int.fp t lp = int.fp s lp" by (rule irep_frame[OF ir fr]) (use dA in blast)
  have "sastep q lp A s t"
    unfolding sastep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q ∪ int.fp s lp) {}" by simp
    show "lframe (sr.ssfp s q ∪ int.fp s lp ∪ {} ∪ A) s t" by (rule lframe_mono[OF fr]) blast
    show "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ {}" using R I by blast
  qed
  then show ?thesis using R I by blast
qed

text ‹The release-only outcome as a joint step.›
lemma solver_fail'_sastep:
  assumes r: "sr.simp_rep s q ss" and ir: "irep s lp W" and d: "int.fp s lp ∩ sr.ssfp s q = {}"
    and ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}"
  shows "solver_fail' (bp q) ∙ s ⦃λr t. r = Result 0 ∧ sastep q lp {} s t ∧ sr.SDead t q ∧ irep t lp W⦄"
  by (rule runs_to_weaken[OF solver_fail'_sfailed[OF r]])
     (use sastep_simp_step[OF _ ir d ds] in ‹auto simp: sfailed_def›)

section ‹Steps of the occurrence loop (lines 205-217)›

subsection ‹‹ms_heap_increase› on the elimination heap›

lemma ms_heap_increase'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_increase' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_increase'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_increase'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_increase' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_increase'_sk]) auto

lemma ms_heap_increase'_so:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and kr: "key < 2^31" and ed: "elim_fn_distinct"
    and n: "n < 2^31" "2 * n ≤ length (s_nocc ss)" "length (s_eix ss) ≤ n"
  shows "ms_heap_increase' (seh q) key ∙ s ⦃λres t. sskeep q s0 t ∧ sostep q s t ∧
           (∃HS' IX'. sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ length IX' = length (s_eix ss)) ∧
           (res = Result 1 ⟷ key ∈ set (s_eheap ss))⦄"
proof -
  note hr = sr.simp_rep_eheap[OF r]
  note cmp = simp_rep_ecmp_ok[OF r ed n(1,2)]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_heap_increase'_sk[OF k]
                                     elim.ms_heap_increase'_spec_c[OF hr kr cmp n(3)]]])
    apply (elim conjE)
    subgoal premises p for res t
    proof (cases "key ∈ set (s_eheap ss)")
      case True
      then have P: "res = Result 1" "heap_moved s (seh q) (s_eheap ss) (s_eix ss) t" using p(2) by simp_all
      then obtain HS' IX' f where m: "heap_rep t (seh q) (HS', IX')" "length IX' = length (s_eix ss)"
          "t = heap_w32_update f s" "lframe (int.blk s (hh (seh q)) ∪ int.blk s (hi (seh q))) s t"
        unfolding heap_moved_def by blast
      have fp: "heap_fp t (seh q) = heap_fp s (seh q)" using m(3) by (simp add: heap_fp_def int.blk_def)
      have fr: "lframe (heap_fp s (seh q) ∪ {}) s t"
        by (rule lframe_mono[OF m(4)]) (auto simp: heap_fp_def)
      have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF p(1)]])
      have "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sostep q s t"
        by (rule simp_rep_eheap_so[OF r m(1) fr]) (use fp m(3) sd in ‹simp_all add: hfields_def sfresh_def›)
      then show ?thesis using m P True p(1) by blast
    next
      case False
      then have "res = Result 0" "t = s" using p(2) by simp_all
      then show ?thesis using False r p(1) by (intro conjI exI[of _ "s_eheap ss"] exI[of _ "s_eix ss"]) simp_all
    qed
    done
qed

subsection ‹‹ms_cref_vec_push(&occurs[var].refs, reference)››

lemma occ_push_so:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and v: "v < length (s_occ ss)"
  shows "ms_cref_vec_push' (oref s (socc q) v) x ∙ s ⦃λres t. sskeep q s0 t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_occ := (s_occ ss)[v := (fst (s_occ ss ! v) @ [x], snd (s_occ ss ! v))]⦈) ∧
       sostep q s t) ∨ (res = Result 0 ∧ t = s))⦄"
proof -
  let ?w = "socc q" and ?OC = "s_occ ss"
  let ?OC' = "?OC[v := (fst (?OC ! v) @ [x], snd (?OC ! v))]"
  note o = sr_simp_rep_occ[OF r]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_push'_sk[OF k]
                                     ms_cref_vec_push'_occ[OF o v]]])
    apply (elim conjE)
    subgoal premises p for res t
    proof -
      from p(2) show ?thesis
      proof (elim disjE conjE)
        let ?B = "cref.blk t (oref s ?w v)"
        assume a: "res = Result 1" "occ_rep t ?w ?OC'" "lframe (cref.fp s (oref s ?w v) ∪ ?B) s t"
          "fresh_in s (cref.fp s (oref s ?w v)) ?B" "occ_fp t ?w ⊆ occ_fp s ?w ∪ ?B"
        have efp: "cref.fp s (oref s ?w v) ⊆ occ_fp s ?w" by (rule occ_ent_fp[OF o v])
        have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF p(1)]])
        have fr: "lframe (sr.scfp s q SOcc ∪ ?B ∪ {}) s t" by (rule lframe_mono[OF a(3)]) (use efp in ‹simp; blast›)
        have fs0: "sfresh s (cref.fp s (oref s ?w v)) ?B" by (rule fresh_in_sfresh[OF a(4)])
        have fs: "sfresh s (sr.scfp s q SOcc) ?B" by (rule sfresh_mono[OF fs0]) (use efp in simp_all)
        have K: "sr.simp_rep t q (ss⦇s_occ := ?OC'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ ?B"
        proof (rule sr.simp_rep_comp_step[where c=SOcc and X="{}", OF r fr fs _ _ _ _ _ _ _ sd])
          show "sr.screp t q SOcc (ss⦇s_occ := ?OC'⦈)" using a(2) by simp
          show "sr.scfp t q SOcc ⊆ sr.scfp s q SOcc ∪ ?B" using a(5) by simp
          show "sr.screp u q c' (ss⦇s_occ := ?OC'⦈) = sr.screp u q c' ss" if "c' ≠ SOcc" for c' u
            using that by (cases c') simp_all
          show "simp_scalars y (ss⦇s_occ := ?OC'⦈) = simp_scalars y ss" for y
            by (simp add: simp_scalars_def)
        qed simp_all
        have "sostep q s t" using comp_sostep[OF r conjunct1[OF K] _ fs] fr K by simp
        then show ?thesis using K a(1) p(1) by auto
      next
        assume "res = Result 0" "t = s"
        then show ?thesis using p(1) by simp
      qed
    qed
    done
qed

subsection ‹The ‹touched› and ‹n_touched› writes›

lemma siget_touched_other3: "f ≠ STouched ⟹ siget f (ss⦇s_touched := xs⦈) = siget f ss"
  by (cases f) simp_all

lemma simp_rep_touched_write_so:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (s_touched ss)"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q STouched)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "IS_VALID(32 word) s p ∧ sr.simp_rep t q (ss⦇s_touched := (s_touched ss)[nat k := sint y]⦈) ∧
         sostep q s t"
proof -
  let ?ss = "ss⦇s_touched := (s_touched ss)[nat k := sint y]⦈"
  have ir: "irep s (sivp q STouched) (s_touched ss)" using sr.simp_rep_ivec[OF r, of STouched] by simp
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  have fr: "lframe (sr.scfp s q (SV STouched) ∪ {} ∪ {}) s t"
    using lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF W]]]]] W
    by (simp add: int.fp_def) blast
  have f: "sfresh s (sr.scfp s q (SV STouched)) {}" by (simp add: sfresh_def)
  have k1: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV STouched" and X="{}", OF r fr f])
    show "sr.screp t q (SV STouched) ?ss" using W by simp
    show "sr.scfp t q (SV STouched) ⊆ sr.scfp s q (SV STouched) ∪ {}" using W by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SV STouched" for c' u
      using that by (cases c') (auto simp: siget_touched_other3)
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "sostep q s t" using comp_sostep[OF r conjunct1[OF k1] _ f] fr k1 by simp
  show ?thesis using W k1 st by simp
qed

lemma screp_ntouched: "sr.screp u q c (ss⦇s_ntouched := m⦈) = sr.screp u q c ss"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) simp_all
qed simp_all

text ‹The state after ‹++solver->n_touched› (a write of the dedicated
  simplifier heap; copy of ‹merges_state›).›
lemma ntouched_state:
  assumes r: "sr.simp_rep s q ss" and lt: "s_ntouched ss < 2147483647"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_ntouched := s_ntouched ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe {ptr_val q} s t"
    "heap_w32 t = heap_w32 s" "heap_w8 t = heap_w8 s" "heap_MsClause_C t = heap_MsClause_C s"
    "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s" "simp_step q s t"
    "heap_MsOccurrenceVec_C t = heap_MsOccurrenceVec_C s" "heap_MsHeap_C t = heap_MsHeap_C s"
proof -
  have ae: "saddr_eq (n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "heap_w32 t = heap_w32 s" "heap_w8 t = heap_w8 s" "heap_MsClause_C t = heap_MsClause_C s"
    "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    "heap_MsOccurrenceVec_C t = heap_MsOccurrenceVec_C s" "heap_MsHeap_C t = heap_MsHeap_C s"
    unfolding t_def k by (simp_all add: heap_MsClause_C_def[abs_def])
  have mg: "sint (n_touched_C (heap_MsSimpSolver_C s q)) = s_ntouched ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have sc: "simp_scalars (n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (ss⦇s_ntouched := s_ntouched ss + 1⦈)"
    using sr.simp_rep_scalars_heap[OF r] sint_plus1[of "n_touched_C (heap_MsSimpSolver_C s q)"] mg lt
    by (simp add: simp_scalars_def)
  have R: "sr.simp_rep t q (ss⦇s_ntouched := s_ntouched ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q"
    unfolding t_def by (rule sr.simp_rep_scalar_write[OF r ae sc _ screp_ntouched]) simp_all
  moreover have L: "lframe {ptr_val q} s t" unfolding t_def k by (rule lframe_ded_simp0)
  ultimately show "sr.simp_rep t q (ss⦇s_ntouched := s_ntouched ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧
      lframe {ptr_val q} s t" by simp
  show "simp_step q s t"
    by (rule simp_stepI[OF L]) (use R sr.span_ssfp[of q s] ptr_span_self[of q] in auto)
qed

end
