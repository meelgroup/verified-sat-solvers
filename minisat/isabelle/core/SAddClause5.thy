(* SIMP_PLAN WP5 helper, SAddClause5: the caller-vector facts of the simp-mode
   ms_simp_add_clause that SAddClause4.ms_simp_add_clause'_spec does not
   export (lpk): the typing of the header ptr_span lp is kept, and lp stays
   separated from the simplifier footprint.  Copies of sac_vloop,
   sac_abody_spec and ms_simp_add_clause'_spec with that conjunct (names
   suffixed _lpk), kept in a separate theory so that SAddClause4 and its many
   descendants need not be re-checked; the SAddClause4 statements follow from
   these by weakening.  Used by the resolvent adds of ms_simp_eliminate_var'
   (Simp_Elim2: the stack vector resolvent is released after the add).  The
   posts also state s_bwd_assigns ss' = s_bwd_assigns ss (the elimination's
   backward subsumption needs its bound against the trail, which the adds
   only extend). *)
theory SAddClause5
  imports SAddClause_Full
begin

definition lpk :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "lpk q lp s t ≡ (∀x∈ptr_span lp. heap_typing t x = heap_typing s x) ∧ int.fp t lp ∩ sr.ssfp t q = {}"

text ‹Base scalars and simplifier flags an add keeps (for the elimination
  loop invariant ‹einv›/‹ekeep› of Simp_Eliminate): hooks, configuration,
  decision flags, ‹use_elim›/‹use_asymm›, and the propagation fixpoint
  (‹qh› at the trail end) whenever the add ends ‹ok›.›
text ‹Backward-subsumption freedom of a new live clause: every clause live
  after the add was live before, or none of its literals is false on the trail
  before the add (the add normalises root-false literals away); the
  subsumption limit is kept.›
definition sabf :: "sst ⇒ sst ⇒ bool" where
  "sabf ss ss' ⟷ s_subsumption_lim ss' = s_subsumption_lim ss ∧
     (∀r. slive ss' r ⟶ slive ss r ∨ (∀l∈set (clits (sb ss') r). lit_neg l ∉ set (trail (sb ss))))"

lemma sabf_refl[simp]: "sabf ss ss"
  by (simp add: sabf_def)

definition sakeep :: "sst ⇒ sst ⇒ bool" where
  "sakeep ss ss' ⟷ hooks (sb ss') = hooks (sb ss) ∧ cfg (sb ss') = cfg (sb ss) ∧ dec (sb ss') = dec (sb ss) ∧
     asm (sb ss') = asm (sb ss) ∧ s_use_elim ss' = s_use_elim ss ∧ s_use_asymm ss' = s_use_asymm ss ∧
     (ok (sb ss') ⟶ qh (sb ss) = length (trail (sb ss)) ⟶ qh (sb ss') = length (trail (sb ss'))) ∧
     sabf ss ss'"

lemma sinp_add_bf:
  assumes st: "sinp_add H R X Z cs C cs'" and wf: "swf H R X Z cs"
  shows "(r ∈ set (cls cs') ∧ alive (ar cs') r ∧ c_mark (cl cs' r) = 0) ⟶
         (r ∈ set (cls cs) ∧ alive (ar cs) r ∧ c_mark (cl cs r) = 0) ∨
         (∀l∈set (clits cs' r). lit_neg l ∉ set (trail cs))"
  using st
proof cases
  case (unit Cs l)
  then obtain c'' cr where p: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      and c: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  have cl: "cls c'' = cls cs" using spg_postD(5)[OF p] by (simp add: enq_def)
  have al: "alive (ar c'') = alive (ar cs)" using spg_post_frame(3)[OF p] by (simp add: enq_def)
  have mk: "alive (ar cs) r ⟹ c_mark (cl c'' r) = c_mark (cl cs r)"
    using spg_post_frame(4)[OF p] by (auto simp: enq_def alive_def cl_def)
  show ?thesis using c cl al mk by (auto simp: cl_def)
next
  case (long Cs Ks A' rr)
  note W = swfD[OF wf]
  note NF = norm_facts_s[OF W(1,2) long(3,4)]
  have Kf: "∀l∈set Ks. lit_neg l ∉ set (trail cs)"
    using NF(4) by (simp add: false_lit_def)
  have A: "inp_alloc_ok' (ar cs) A' rr Ks" by (rule long(6))
  have e: "cs' = attach_eff (inp_push cs A' rr) rr" by (rule long(1))
  show ?thesis
  proof (cases "r = rr")
    case True
    then have "clits cs' r = Ks" using A e by (simp add: inp_alloc_ok'_def attach_eff_def Let_def clits_def cl_def)
    then show ?thesis using Kf by simp
  next
    case False
    have "alive A' r ⟹ r ∈ arefs (ar cs)" using A False by (auto simp: inp_alloc_ok'_def alive_def)
    then show ?thesis using A e False by (auto simp: inp_alloc_ok'_def attach_eff_def Let_def cl_def)
  qed
qed (auto simp: attach_eff_def Let_def inp_push_def cl_def clits_def)

lemma sinp_add_sakeep:
  assumes st: "sinp_add H R X Z cs C cs'"
  shows "hooks cs' = hooks cs ∧ cfg cs' = cfg cs ∧ dec cs' = dec cs ∧ asm cs' = asm cs ∧
         (ok cs' ⟶ qh cs = length (trail cs) ⟶ qh cs' = length (trail cs'))"
  using st
proof cases
  case (unit Cs l)
  then obtain c'' cr where p: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      and c: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  have pr: "prel (enq cs l cref_undef) c''" by (rule spg_postD(1)[OF p])
  have dc: "dec c'' = dec (enq cs l cref_undef)" by (rule spg_post_frame(1)[OF p])
  have qq: "cr = cref_undef ⟹ qh c'' = length (trail c'')"
    using spg_postD(3)[OF p] SCM_ne_undef by blast
  show ?thesis using pr dc qq c by (auto simp: prel_def enq_def)
qed (auto simp: attach_eff_def Let_def inp_push_def cl_def clits_def)

lemma sakeep_sb: "sinp_add H R X Z (sb ss) C cs' ⟹ swf H R X Z (sb ss) ⟹ s_use_elim ss' = s_use_elim ss ⟹
    s_use_asymm ss' = s_use_asymm ss ⟹ s_subsumption_lim ss' = s_subsumption_lim ss ⟹
    sb ss' = cs' ⟹ sakeep ss ss'"
  using sinp_add_sakeep[of H R X Z "sb ss" C cs'] sinp_add_bf[of H R X Z "sb ss" C cs']
  by (simp add: sakeep_def sabf_def slive_def)

lemma lpk_refl: "int.fp s lp ∩ sr.ssfp s q = {} ⟹ lpk q lp s s"
  by (simp add: lpk_def)

lemma lpk_trans: "lpk q lp s t ⟹ lpk q lp t u ⟹ lpk q lp s u"
  by (simp add: lpk_def)

lemma simp_step_lpk:
  assumes st: "simp_step q s t" and ir: "irep s lp W" and d: "int.fp s lp ∩ sr.ssfp s q = {}"
    and ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}"
  shows "lpk q lp s t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: simp_step_def)
  have dB: "(sr.ssfp s q ∪ B) ∩ int.fp s lp = {}"
    by (rule frame_sfresh_disj[OF b(1)]) (use d ds int.rep_typed[OF irep_rep[OF ir]] in auto)
  have e: "int.fp t lp = int.fp s lp" using sastep_simp_step[OF st ir d ds] by blast
  have "∀x∈ptr_span lp. heap_typing t x = heap_typing s x"
  proof
    fix x assume "x ∈ ptr_span lp"
    then have "x ∉ sr.ssfp s q ∪ B" using dB by (auto simp: int.fp_def)
    then show "heap_typing t x = heap_typing s x" by (rule lframe_typing_out[OF b(2)])
  qed
  then show ?thesis using e b(3) dB by (auto simp: lpk_def)
qed

lemma lpk_lframe:
  assumes k: "lpk q lp s t" and fr: "lframe A t u" and dA: "A ∩ (sr.ssfp t q ∪ int.fp t lp) = {}"
    and r: "sr.simp_rep t q ss" and ir: "irep t lp W"
  shows "lpk q lp s u"
proof -
  have e1: "sr.ssfp u q = sr.ssfp t q" using sr.simp_rep_frame[OF r fr] dA by blast
  have e2: "int.fp u lp = int.fp t lp" using irep_frame[OF ir fr] dA by blast
  have "∀x∈ptr_span lp. heap_typing u x = heap_typing t x"
  proof
    fix x assume "x ∈ ptr_span lp"
    then have "x ∉ A" using dA by (auto simp: int.fp_def)
    then show "heap_typing u x = heap_typing t x" by (rule lframe_typing_out[OF fr])
  qed
  then show ?thesis using k e1 e2 by (auto simp: lpk_def)
qed

lemma lpk_out:
  assumes k: "lpk q lp s u" and ru: "sr.simp_rep u q ssx" and iu: "irep u lp Wx"
    and XO: "∀y∈ptr_span out. y ∉ sr.ssfp u q ∪ int.fp u lp ∧ fst (heap_typing u y) ∧ y ∉ stack_free (heap_typing u)"
  shows "lpk q lp s (heap_w8_update (λh. h(out := v)) u)"
proof -
  have fr: "lframe (ptr_span out) u (heap_w8_update (λh. h(out := v)) u)" by (rule lframe_heap_w8_upd0) simp
  show ?thesis by (rule lpk_lframe[OF k fr _ ru iu]) (use XO in blast)
qed

lemma solver_fail'_sastep_lpk:
  assumes r: "sr.simp_rep s q ss" and ir: "irep s lp W" and d: "int.fp s lp ∩ sr.ssfp s q = {}"
    and ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}"
  shows "solver_fail' (bp q) ∙ s ⦃λr t. r = Result 0 ∧ sastep q lp {} s t ∧ sr.SDead t q ∧ irep t lp W ∧ lpk q lp s t⦄"
  by (rule runs_to_weaken[OF solver_fail'_sfailed[OF r]])
     (use sastep_simp_step[OF _ ir d ds] simp_step_lpk[OF _ ir d ds] in ‹auto simp: sfailed_def›)

text ‹The base add (an ‹astep›) keeps the typing of ‹ptr_span lp›, and the
  vector stays outside the base footprint (‹lvok›) and the simplifier-only
  footprint (‹simp_rep_astep_sofp›).›
lemma astep_lpk:
  assumes r: "sr.simp_rep s q ss" and st: "astep s (bp q) lp X t" and r1: "sr.simp_rep t q ss1"
    and dl: "int.fp s lp ∩ sr.sofp s q = {}" and dX: "X ∩ sr.sofp s q = {}" and hk: "hkeep q s t"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp"
  shows "lpk q lp s t"
proof -
  note rb = sr.simp_rep_base[OF r] and rb1 = sr.simp_rep_base[OF r1]
  have hkeq: "coll_hook (hooks (sb ss1)) = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks (sb ss1)) = coll_ctx (hooks (sb ss))"
    by (rule bhk_hooks[OF rb rb1 hkeep_bhk[OF hk]])
  note SO = simp_rep_astep_sofp[OF r st rb1 dl dX sskeep_ssded[OF hkeep_sskeep[OF hk]] hkeq]
  have lv: "lvok t (bp q) lp" by (rule astep_lvok[OF st lvokI[OF ir ls]])
  have ty: "∀x∈ptr_span lp. heap_typing t x = heap_typing s x" using st by (simp add: astep_def)
  show ?thesis using SO lv ty by (auto simp: lpk_def lvok_def lsep_def sr.ssfp_def)
qed

lemma sac_vloop_lpk:
  assumes r: "sr.simp_rep s q ss" and ir: "irep s lp C" and ls: "lsep s (bp q) lp"
    and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
  shows "whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) (sac_vbody q lp (bp q)) 0 ∙ s
     ⦃λr t. (∀i. r = Result i ⟶ t = s ∧ (∀l∈set C. lit_okS ss l)) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ sastep q lp {} s t ∧ sr.SDead t q ∧ irep t lp C ∧ lpk q lp s t)⦄"
proof -
  have jr: "jrep s (bp q) lp (sb ss) C" using sr.simp_rep_base[OF r] ir ls by (simp add: jrep_def)
  have ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}" by (rule int_blk_not_stack[OF irep_rep[OF ir]])
  have szC: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)) = length C" using irep_len[OF ir] by simp
  have FAIL: "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ sastep q lp {} s t ∧ sr.SDead t q ∧ irep t lp C ∧ lpk q lp s t⦄"
    if "sr.simp_rep u q ssu" "sastep q lp {} s u" "irep u lp C" "int.fp u lp = int.fp s lp" "sr.ssfp u q = sr.ssfp s q"
      "lpk q lp s u" for u ssu
    apply (rule runs_to_weaken[OF solver_fail'_sastep_lpk[OF that(1,3)]])
    subgoal using dl that by simp
    subgoal by (rule int_blk_not_stack[OF irep_rep[OF that(3)]])
    using sastep_trans[OF that(2)] lpk_trans[OF that(6)] by fastforce
  have FAILV: "solver_fail' (bp q) ∙ u ⦃Q⦄"
    if "sr.simp_rep u q ssu" "sastep q lp {} s u" "irep u lp C" "int.fp u lp = int.fp s lp" "sr.ssfp u q = sr.ssfp s q"
      "lpk q lp s u" "⋀t. sastep q lp {} s t ⟹ sr.SDead t q ⟹ irep t lp C ⟹ lpk q lp s t ⟹ Q (Result 0) t" for u ssu Q
    by (rule runs_to_weaken[OF FAIL[OF that(1-6)]]) (use that(7) in blast)
  have EC: "IS_VALID(32 word) s (cell (Input.ldata s (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) k) ∧
            (heap_w32 s (cell (Input.ldata s (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) k) = 0 ⟷ s_elim ss ! nat k = 0)"
    if "0 ≤ k" "nat k < length (s_elim ss)" for k
  proof -
    have k: "nat k < length (siget SElim ss)" using that(2) by simp
    note E = simp_rep_scell[OF r that(1) k]
    show ?thesis using conjunct1[OF E] conjunct2[OF conjunct2[OF E]] by simp
  qed
  have SF: "sastep q lp {} s t ∧ irep t lp C ∧ int.fp t lp = int.fp s lp ∧ sr.ssfp t q = sr.ssfp s q ∧
            sr.simp_rep t q (sfail ss) ∧ lpk q lp s t" if "sfailed q ss s t" for t
    using sastep_simp_step[OF _ ir dl ds, of t] simp_step_lpk[OF _ ir dl ds, of t] that by (auto simp: sfailed_def)
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length C - unat i)" and
            I="λr u. (∀i. r = Result i ⟶ u = s ∧ unat i ≤ length C ∧ (∀l∈set (take (unat i) C). lit_okS ss l)) ∧
                     (∀e. r = Exn e ⟶ e = 0 ∧ sastep q lp {} s u ∧ sr.SDead u q ∧ irep u lp C ∧ lpk q lp s u)"])
    subgoal by simp
    subgoal by simp
    subgoal for i u using szC by (auto simp: word_less_nat_alt)
    subgoal by simp
    subgoal premises B for i u
    proof -
      have us: "u = s" and il: "unat i ≤ length C" and pre: "∀l∈set (take (unat i) C). lit_okS ss l"
        using B(2) by simp_all
      have ilt: "unat i < length C" using B(1) us szC by (simp add: word_less_nat_alt)
      define l where "l = C ! unat i"
      note RD = jrep_cell_rd[OF jr ilt, folded l_def]
      have sr0: "sastep q lp {} s s" unfolding sastep_def by (rule exI[of _ "{}"]) (simp add: sfresh_def lframe_refl)
      have lb: "- (2^31) ≤ l" "l < 2^31" using RD by simp_all
      have lit_ok: "lit_okS ss l" if "0 ≤ l" "svar_ok ss (l sdiv 2)" "s_elim ss ! nat (l sdiv 2) = 0"
        using that by (auto simp: lit_okS_def valid_lit_def selim_def lit_var_def svar_ok_def sdiv2_nonneg)
      have sd: "0 ≤ l ⟹ l sdiv 2 = l div 2" by (rule sdiv2_nonneg)
      have i1: "unat (i + 1) = Suc (unat i)"
        by (rule unat_Suc2) (use B(1) word_order.extremum[of "MsIntVec_C.size_C (heap_MsIntVec_C u lp)"] in auto)
      have tk: "take (Suc (unat i)) C = take (unat i) C @ [l]"
        using ilt by (simp add: take_Suc_conv_app_nth l_def)
      show ?thesis
        unfolding us sac_vbody_def
        supply simp_var'_vcg[OF r, runs_to_vcg] FAILV[OF r sr0 ir refl refl lpk_refl[OF dl], runs_to_vcg]
          RD[THEN conjunct1, simp] RD[THEN conjunct2, THEN conjunct2, THEN conjunct1, simp]
        apply runs_to_vcg
        subgoal using lb sd by (simp add: INT_MAX_def)
        subgoal using lb sd by (simp add: INT_MAX_def)
        subgoal using lb sd by simp
        subgoal using EC by (simp add: svar_ok_def)
        subgoal using lb sd by (simp add: INT_MAX_def)
        subgoal using lb sd by (simp add: INT_MAX_def)
        subgoal using i1 ilt by simp
        subgoal for x using i1 tk pre lit_ok EC[of "l sdiv 2"] by (auto simp: svar_ok_def)
        subgoal using i1 ilt by simp
        subgoal premises G for t
        proof -
          note S = SF[OF G(3)]
          show ?thesis
            apply (rule FAILV[of t "sfail ss"])
            using S by simp_all
        qed
        done
    qed
    done
qed

lemma sac_abody_spec_lpk:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "simp_wf_occ H F R X Z ss" and d0: "tlim (sb ss) = []"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and ir: "irep s lp C" and dl: "int.fp s lp ∩ sr.ssfp s q = {}" and vC: "∀l∈set C. lit_okS ss l"
    and LN: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                             length (s_touched ss) = nv (sb ss)"
    and XA: "∀y∈ptr_span acc. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and XO: "∀y∈ptr_span out. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and ra: "root_ptr_valid (heap_typing s) acc" and ro: "root_ptr_valid (heap_typing s) out"
    and dao: "ptr_span acc ∩ ptr_span out = {}"
    and osz: "osz = MsCRefVec_C.size_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))"
  shows "sac_abody q lp out (bp q) osz acc ∙ s ⦃λres t. sastep q lp (ptr_span acc ∪ ptr_span out) s t ∧
     (∀y∈ptr_span acc ∪ ptr_span out. heap_typing t y = heap_typing s y) ∧ (∃ss' W'. sr.simp_rep t q ss' ∧ irep t lp W') ∧
     lpk q lp s t ∧
     ((res = Exn 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                           length (s_touched ss') = nv (sb ss')) ∧
         (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨
      (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  note SW = simp_wf_occD[OF w]
  have ls: "lsep s (bp q) lp" using dl int_blk_not_stack[OF irep_rep[OF ir]] sr.sfp_ssfp[of s q] by (auto simp: lsep_def)
  have dl0: "int.fp s lp ∩ sr.sofp s q = {}" using dl sr.sofp_ssfp[of s q] by blast
  have xa: "xsep s (bp q) lp (ptr_span acc)" using XA sr.sfp_ssfp[of s q] by (auto simp: xsep_def afp_def)
  have da: "ptr_span acc ∩ sr.sofp s q = {}" using XA sr.sofp_ssfp[of s q] by blast
  have C': "∀l∈set C. valid_lit (vn (sv ss)) l ∧ lit_var l ∉ velim (sv ss)"
    using vC by (simp add: lit_okS_def sv_def)
  have va: "IS_VALID(8 word) s acc" by (rule core.root_ptr_valid_ptr_valid[OF ra])
  have VT: "IS_VALID(8 word) t p ∧ root_ptr_valid (heap_typing t) p"
    if "root_ptr_valid (heap_typing s) p" "∀y∈ptr_span p. heap_typing t y = heap_typing s y" for t and p :: "8 word ptr"
  proof -
    have "root_ptr_valid (heap_typing t) p" by (rule root_ptr_valid_cong[OF that(1)]) (use that(2) in simp)
    then show ?thesis using core.root_ptr_valid_ptr_valid by blast
  qed
  note BASE = simp_base_add_clause_ty[OF r sd SW(2) ir ls dl0 xa va da]
  show ?thesis
    unfolding sac_abody_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF BASE])
    apply (elim conjE)
    subgoal premises P for res t1
    proof -
      have st1: "sastep q lp (ptr_span acc) s t1" and ast1: "astep s (bp q) lp (ptr_span acc) t1"
        and tyA1: "∀y∈ptr_span acc. heap_typing t1 y = heap_typing s y" and hk1: "hkeep q s t1" using P by simp_all
      have tyO1: "∀y∈ptr_span out. heap_typing t1 y = heap_typing s y" by (rule sastep_typing_out[OF st1 XO dao])
      note XA1 = XO_step[OF st1 XA tyA1] and XO1 = XO_step[OF st1 XO tyO1]
      obtain W1 where it1: "irep t1 lp W1" using astep_lvok[OF ast1 lvokI[OF ir ls]] by (auto simp: lvok_def)
      have st1': "sastep q lp (ptr_span acc ∪ ptr_span out) s t1" by (rule sastep_mono[OF st1]) blast
      have ty1: "∀y∈ptr_span acc ∪ ptr_span out. heap_typing t1 y = heap_typing s y" using tyA1 tyO1 by blast
      consider (ok) cs' W where "res = Result 1" "sinp_add H R X Z (sb ss) C cs'" "sr.simp_rep t1 q (ss⦇sb := cs'⦈)"
          "jrep t1 (bp q) lp cs' W" "(heap_w8 t1 acc ≠ 0) = ok cs'"
        | (dead) "res = Result 0" "sr.SDead t1 q" using P by blast
      then show ?thesis
      proof cases
        case dead
        obtain ssd where rd: "sr.simp_rep t1 q ssd" using dead(2) by (auto simp: sr.SDead_def)
        have K1: "lpk q lp s t1" by (rule astep_lpk[OF r ast1 rd dl0 da hk1 ir ls])
        show ?thesis unfolding dead(1) apply simp apply runs_to_vcg using rd st1' ty1 it1 dead(2) K1 by auto
      next
        case ok
        have r1: "sr.simp_rep t1 q (ss⦇sb := cs'⦈)" by (rule ok(3))
        note OW = out_write_sa[OF st1 r1 it1 XA tyA1 XO tyO1 ro]
        have K1: "lpk q lp s t1" by (rule astep_lpk[OF r ast1 r1 dl0 da hk1 ir ls])
        have KO: "lpk q lp s (heap_w8_update (λh. h(out := v)) t1)" for v by (rule lpk_out[OF K1 r1 it1 XO1])
        have va1: "IS_VALID(8 word) t1 acc" using VT[OF ra tyA1] by blast
        have tl: "tlim cs' = []" using sinp_add_tlim[OF ok(2)] d0 by simp
        have nvE: "nv cs' = nv (sb ss)"
          using sinp_add_cls_cases[OF ok(2)] sinp_add_short_frame[OF ok(2)] by (auto simp: attach_eff_def Let_def)
        have lrnE: "lrn cs' = lrn (sb ss)"
          using sinp_add_cls_cases[OF ok(2)] sinp_add_short_frame[OF ok(2)]
          by (auto simp: attach_eff_def inp_push_def Let_def)
        have okl: "ok cs'" if "cls cs' ≠ cls (sb ss)"
          using sinp_add_cls_cases[OF ok(2)] that by (auto simp: attach_eff_def Let_def)
        have WF1: "simp_wf_occ H (F @ [C]) R X Z (ss⦇sb := cs'⦈)" if "cls cs' = cls (sb ss) ∨ ¬ s_use_simp ss"
        proof (cases "cls cs' = cls (sb ss)")
          case True then show ?thesis by (rule simp_wf_occ_short[OF w ok(2) _ d0 lent lel C'])
        next
          case False
          then obtain Ks A' rr where lg: "inp_alloc_ok' (ar (sb ss)) A' rr Ks" "cs' = attach_eff (inp_push (sb ss) A' rr) rr"
            using sinp_add_cls_cases[OF ok(2)] by blast
          have nu: "¬ s_use_simp ss" using that False by blast
          show ?thesis using simp_wf_occ_long[OF w ok(2) lg d0 lent lel C'] nu by simp
        qed
        have POST: "∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
            s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
            (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                              length (s_touched ss') = nv (sb ss')) ∧ (heap_w8 t out ≠ 0 ⟷ ok (sb ss'))"
          if "sr.simp_rep t q (ss⦇sb := cs'⦈)" "cls cs' = cls (sb ss) ∨ ¬ s_use_simp ss"
            "heap_w8 t out ≠ 0 ⟷ ok cs'" for t
          using that WF1[OF that(2)] tl nvE lrnE LN sinp_add_aframe[OF ok(2)] sinp_add_trail[OF ok(2)]
            sakeep_sb[OF ok(2) simp_wf_occD(2)[OF w], of "ss⦇sb := cs'⦈"]
          by (intro exI[of _ "ss⦇sb := cs'⦈"]) (auto simp: sacfr_def sacoc_def)
        show ?thesis
        proof (cases "ok cs'")
          case False
          have h0: "heap_w8 t1 acc = 0" using ok(5) False by simp
          have cl: "cls cs' = cls (sb ss)" using okl False by blast
          note OW0 = OW[of 0]
          show ?thesis
            unfolding ok(1)
            supply h0[simp]
            apply simp
            apply runs_to_vcg
            using OW0 ty1 va1 POST[of "heap_w8_update (λh. h(out := 0)) t1"] cl False KO by auto
        next
          case True
          have hA: "(heap_w8 t1 acc = 0) = False" using ok(5) True by simp
          have us: "(use_simplification_C (heap_MsSimpSolver_C t1 q) ≠ 0) = s_use_simp ss"
            using simp_rep_use_simp[OF r1] by simp
          have L1: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))) =
                    length (cls cs')"
            using cref.rep_len[OF solver_rep_cvec[OF sr.simp_rep_base[OF r1], of CClauses]] unfolding base_clauses_ptr by simp
          have L0: "unat osz = length (cls (sb ss))"
            using cref.rep_len[OF solver_rep_cvec[OF rb, of CClauses]] osz unfolding base_clauses_ptr by simp
          have lcases: "cls cs' = cls (sb ss) ∨ length (cls cs') = Suc (length (cls (sb ss)))"
            using sinp_add_cls_cases[OF ok(2)] by (auto simp: attach_eff_def Let_def)
          have sz: "(MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']))) = osz + 1) =
                    (cls cs' ≠ cls (sb ss))"
          proof (cases "cls cs' = cls (sb ss)")
            case True
            then have "MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']))) = osz"
              using L1 L0 by (simp add: word_unat_eq_iff)
            then show ?thesis using True by simp
          next
            case False
            then have e: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))) =
                          Suc (unat osz)" using lcases L1 L0 by simp
            have "MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']))) = osz + 1"
              using arg_cong[OF e, of "of_nat :: nat ⇒ 64 word"] by simp
            then show ?thesis using False by simp
          qed
          show ?thesis
          proof (cases "s_use_simp ss ∧ cls cs' ≠ cls (sb ss)")
            case False
            note OW1 = OW[of 1]
            show ?thesis
              unfolding ok(1)
              supply hA[simp] us[simp] sz[simp]
              apply simp
              apply runs_to_vcg
              using OW1 ty1 va1 POST[of "heap_w8_update (λh. h(out := 1)) t1"] False True sr.simp_rep_valid[OF r1]
                solver_rep_valid[OF sr.simp_rep_base[OF r1]] KO by auto
          next
            case occ: True
            obtain Ks A' rr where KC: "set Ks ⊆ set C" and lg: "inp_alloc_ok' (ar (sb ss)) A' rr Ks" "cs' = attach_eff (inp_push (sb ss) A' rr) rr"
              using sinp_add_long_sub[OF ok(2) SW(2)] occ by blast
            have clsE: "cls cs' = cls (sb ss) @ [rr]" and arE: "ar cs' = A'" using lg(2) by (simp_all add: attach_eff_def Let_def)
            have rb1: "solver_rep t1 (bp q) cs'" using sr.simp_rep_base[OF r1] by simp
            have sdt: "ssded q s t1" by (rule sskeep_ssded[OF hkeep_sskeep[OF hk1]])
            have hkeq: "coll_hook (hooks cs') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks cs') = coll_ctx (hooks (sb ss))"
              by (rule bhk_hooks[OF rb rb1 hkeep_bhk[OF hk1]])
            note SO = simp_rep_astep_sofp[OF r ast1 rb1 dl0 da sdt hkeq]
            have dl1: "int.fp t1 lp ∩ sr.ssfp t1 q = {}" using ok(4) SO by (auto simp: jrep_def lsep_def sr.ssfp_def)
            have ds1: "int.fp t1 lp ∩ stack_free (heap_typing t1) = {}" by (rule int_blk_not_stack[OF irep_rep[OF it1]])
            have sdt1: "sdisj q t1" by (rule sskeep_sdisj[OF hkeep_sskeep[OF hk1]])
            have XAO: "∀y∈ptr_span acc ∪ ptr_span out. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
              using XA XO by blast
            have EXT: "sastep q lp (ptr_span acc ∪ ptr_span out) s u ∧ sastep q lp (ptr_span acc) s u ∧
                       (∀y∈ptr_span acc ∪ ptr_span out. heap_typing u y = heap_typing s y)"
              if "sastep q lp {} t1 u" for u
              using sastep_ext0[OF st1' that XAO ty1 order_refl] sastep_ext0[OF st1 that XAO ty1] by blast
            have SD0: "sastep q lp (ptr_span acc ∪ ptr_span out) s u ∧
                       (∀y∈ptr_span acc ∪ ptr_span out. heap_typing u y = heap_typing s y) ∧
                       (∃ss' W'. sr.simp_rep u q ss' ∧ irep u lp W') ∧ sr.SDead u q"
              if "sastep q lp {} t1 u" "irep u lp Wu" "sr.SDead u q" for u Wu
              using EXT[OF that(1)] that(2,3) by (auto simp: sr.SDead_def)
            have CR: "IS_VALID(32 word) t1 (MsCRefVec_C.data_C (heap_MsCRefVec_C t1 (cvp (bp q) CClauses)) +⇩p int (length (cls (sb ss)))) ∧
                      heap_w32 t1 (MsCRefVec_C.data_C (heap_MsCRefVec_C t1 (cvp (bp q) CClauses)) +⇩p int (length (cls (sb ss)))) = rr ∧
                      unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (cvp (bp q) CClauses))) = Suc (length (cls (sb ss)))"
              using cvec_read[OF rb1, of "length (cls (sb ss))" CClauses] clsE by simp
            let ?SZ = "MsCRefVec_C.size_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))"
            let ?DT = "MsCRefVec_C.data_C (heap_MsCRefVec_C t1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))"
            have CR2: "IS_VALID(32 word) t1 (?DT +⇩p int (length (cls (sb ss)))) ∧ heap_w32 t1 (?DT +⇩p int (length (cls (sb ss)))) = rr ∧
                       unat ?SZ = Suc (length (cls (sb ss)))"
              using CR unfolding base_clauses_ptr by simp
            have u1: "uint (?SZ - 1) = int (length (cls (sb ss)))"
            proof -
              have "unat (?SZ - 1) = length (cls (sb ss))" using CR2 by (simp add: unat_minus_one unat_gt_0[symmetric])
              then show ?thesis unfolding uint_nat by simp
            qed
            have rrA: "rr ∈ arefs A'" using lg(1) by (simp add: inp_alloc_ok'_def)
            have rrN: "rr ∉ arefs (ar (sb ss))" using lg(1) by (auto simp: inp_alloc_ok'_def)
            have aw1: "arena_wf' (ar (sb (ss⦇sb := cs'⦈)))" using lg(1) arE by (simp add: inp_alloc_ok'_def)
            have GC: "ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) rr t1 = Some (cpt t1 (sar (bp q)) A' rr)"
              using get_const_w2[OF r1 aw1] rrA arE unfolding base_arena_ptr by simp
            have aw1': "arena_wf' A'" using lg(1) by (simp add: inp_alloc_ok'_def)
            note CP = clause_ptr_w2[OF rb1, unfolded arE, OF aw1' rrA]
            show ?thesis
              unfolding ok(1)
              supply hA[simp] us[simp] sz[simp] u1[simp] CR2[simp] GC[simp] CP(2)[simp] CP(2)[unfolded base_arena_ptr[symmetric], simp] occ[simp]
              apply simp
              apply runs_to_vcg
              prefer 5
              subgoal
                apply (rule runs_to_weaken[OF simp_queue_insert[OF r1 sskeep_refl[OF sdt1]]])
                apply (elim conjE disjE exE)
                subgoal premises Q for res t2 A
                proof -
                  have k2: "sskeep q t1 t2" and ss12: "simp_step q t1 t2" and r1': "res = Result 1"
                    and rt2': "sr.simp_rep t2 q (ss⦇sb := cs', s_queue := s_queue ss @ [rr]⦈)"
                    and fA: "lframe A t1 t2" and dA2: "A ∩ sfp t1 (bp q) = {}" using Q by simp_all
                  have occ1: "s_use_simp ss" using occ by blast
                  define cp where "cp = cpt t1 (sar (bp q)) A' rr"
                  define ss0 where "ss0 = ss⦇sb := cs', s_queue := s_queue ss @ [rr]⦈"
                  have cp': "cpt t1 (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) A' rr = cp"
                    unfolding cp_def base_arena_ptr ..
                  have rt2: "sr.simp_rep t2 q ss0" using rt2' unfolding ss0_def .
                  have Kc: "c_lits (aclause A' rr) = Ks" using lg(1) by (simp add: inp_alloc_ok'_def)
                  note WFL0 = simp_wf_occ_long[OF w ok(2) lg d0 lent lel C']
                  have WFL: "simp_wf_occ H (F @ [C]) R X Z (ss0⦇s_occ := occ_app rr Ks (s_occ ss0)⦈)"
                  proof -
                    have e: "ss⦇sb := cs', s_occ := occ_app rr Ks (s_occ ss), s_queue := s_queue ss @ [rr]⦈ =
                             ss⦇sb := cs', s_queue := s_queue ss @ [rr], s_occ := occ_app rr Ks (s_occ ss)⦈" by (cases ss) simp
                    show ?thesis using WFL0 occ1 e unfolding ss0_def by simp
                  qed
                  have swf': "swf H R X Z cs'" using simp_wf_occD(2)[OF WFL] unfolding ss0_def by simp
                  have nR: "rr ∉ R"
                  proof -
                    have "∀r∈R. r ∈ arefs (ar (sb ss)) ∧ ¬ alive (ar (sb ss)) r"
                      using swfD(6)[OF SW(2)] unfolding SW5_def by (elim conjE) assumption
                    then show ?thesis using lg(1) by (auto simp: inp_alloc_ok'_def)
                  qed
                  have dbr: "rr ∈ db_refs cs'" by (simp add: db_refs_def clsE)
                  note S5 = SW5_clause[OF swfD(6)[OF swf'] dbr nR]
                  have KV: "∀l∈set Ks. valid_lit (nv (sb ss0)) l" using S5(5) Kc arE unfolding ss0_def by (simp add: clits_def cl_def)
                  have KD: "distinct (map lit_var Ks)" using S5(4) Kc arE by (simp add: clits_def cl_def)
                  have nn: "∀l∈set (c_lits (aclause (ar (sb (ss⦇sb := cs'⦈))) rr)). 0 ≤ l"
                    using KV Kc arE unfolding ss0_def by (auto simp: valid_lit_def)
                  have rrA': "rr ∈ arefs (ar (sb (ss⦇sb := cs'⦈)))" using rrA arE by simp
                  have MC: "mclause t1 q cp (aclause A' rr)"
                    using arena_mclause_w2[OF r1 aw1 rrA' nn] arE unfolding cp_def by simp
                  have cpn: "cp ≠ NULL" using CP(2) unfolding cp_def .
                  have M2: "clause_rep t1 cp (aclause A' rr) ∧ clause_fp t1 cp ⊆ cblk t1 (bp q) CAr"
                    using MC cpn unfolding mclause_def by simp
                  have cr1: "clause_rep t1 cp (aclause A' rr)" using M2 by (rule conjunct1)
                  have cfp1: "clause_fp t1 cp ⊆ sfp t1 (bp q)" using conjunct2[OF M2] cblk_sfp[of t1 "bp q" CAr] by (rule subset_trans)
                  have dAc: "A ∩ clause_fp t1 cp = {}" using dA2 cfp1 by auto
                  note CF = clause_rep_frame[OF cr1 fA dAc]
                  have sfp2: "sfp t2 (bp q) = sfp t1 (bp q)" using solver_rep_frame[OF rb1 fA dA2] by blast
                  have nvE0: "nv (sb ss0) = nv (sb ss)" unfolding ss0_def using nvE by simp
                  have LNs: "length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                             length (s_touched ss) = nv (sb ss)" by (rule LN[OF occ1])
                  have Locc: "length (s_occ ss) = nv (sb ss)"
                    by (rule occ_ext_lenD[OF simp_wf_occD(3)[OF w occ1] simp_wf_occD(4)[OF w occ1]])
                  have n30: "nv (sb ss) < 2^30" using swfD(1)[OF SW(2)] by (fastforce simp: W0_def ms_int_max_def)
                  have L1: "length (s_nocc ss0) = 2 * nv (sb ss0)" and L2: "length (s_eix ss0) ≤ nv (sb ss0)"
                    and L3: "length (s_touched ss0) = nv (sb ss0)" and L4: "length (s_occ ss0) = nv (sb ss0)"
                    and L5: "nv (sb ss0) < 2^30"
                    using LNs Locc n30 nvE0 unfolding ss0_def by simp_all
                  have I0: "oinv q t2 rr Ks cp (aclause A' rr) ss0 0 t2"
                    unfolding oinv_def
                    apply (intro conjI)
                    subgoal by (rule sskeep_sdisj[OF k2])
                    subgoal by simp
                    subgoal using CF by blast
                    subgoal using CF cfp1 sfp2 by simp
                    apply (rule exI[of _ "s_nocc ss0"], rule exI[of _ "s_touched ss0"], rule exI[of _ "s_ntouched ss0"],
                           rule exI[of _ "s_eheap ss0"], rule exI[of _ "s_eix ss0"])
                    using rt2 by simp
                  note LOOP = sac_oloop[OF I0 Kc KV KD L1 L2 L3 L4 L5 ed]
                  have vc2: "IS_VALID(MsClause_C) t2 cp" using clause_rep_valid CF by blast
                  show ?thesis
                    unfolding r1'
                    supply cp'[simp]
                    apply simp
                    apply runs_to_vcg
                    subgoal by (rule vc2)
                    apply (rule runs_to_weaken[OF LOOP])
                    subgoal premises LP for r t3
                    proof (cases r rule: exr_cases)
                      case (Exn e)
                      then have e0: "e = 0" and ss23: "simp_step q t2 t3" and dd: "sr.SDead t3 q" using LP by simp_all
                      note SP3 = simp_step_sep[OF simp_step_trans[OF ss12 ss23] it1 dl1 ds1]
                      have K3: "lpk q lp s t3" by (rule lpk_trans[OF K1 simp_step_lpk[OF simp_step_trans[OF ss12 ss23] it1 dl1 ds1]])
                      show ?thesis using Exn e0 SD0[of t3 W1] SP3 dd K3 by simp
                    next
                      case (Result i)
                      then have I3: "oinv q t2 rr Ks cp (aclause A' rr) ss0 (length Ks) t3" using LP by simp
                      then obtain N T nt HS IX where ss23: "simp_step q t2 t3"
                          and r3: "sr.simp_rep t3 q (ss0⦇s_occ := occ_app rr Ks (s_occ ss0), s_nocc := N, s_touched := T,
                                                    s_ntouched := nt, s_eheap := HS, s_eix := IX⦈)"
                          and lN: "length N = length (s_nocc ss0)" and lT: "length T = length (s_touched ss0)"
                          and lX: "length IX = length (s_eix ss0)"
                        unfolding oinv_def by auto
                      let ?ssF = "ss0⦇s_occ := occ_app rr Ks (s_occ ss0), s_nocc := N, s_touched := T,
                                      s_ntouched := nt, s_eheap := HS, s_eix := IX⦈"
                      note SP3 = simp_step_sep[OF simp_step_trans[OF ss12 ss23] it1 dl1 ds1]
                      have it3: "irep t3 lp W1" using SP3 by blast
                      note E3 = EXT[OF conjunct1[OF SP3]]
                      have stA3: "sastep q lp (ptr_span acc) s t3" using E3 by blast
                      have tyA3: "∀y∈ptr_span acc. heap_typing t3 y = heap_typing s y" using E3 by blast
                      have tyO3: "∀y∈ptr_span out. heap_typing t3 y = heap_typing s y" using E3 by blast
                      note OW3 = out_write_sa[OF stA3 r3 it3 XA tyA3 XO tyO3 ro, of 1]
                      have K3: "lpk q lp s t3" by (rule lpk_trans[OF K1 simp_step_lpk[OF simp_step_trans[OF ss12 ss23] it1 dl1 ds1]])
                      have KO3: "lpk q lp s (heap_w8_update (λh. h(out := 1)) t3)"
                        by (rule lpk_out[OF K3 r3 it3 XO_step[OF stA3 XO tyO3]])
                      have WF3: "simp_wf_occ H (F @ [C]) R X Z ?ssF" using simp_wf_occ_scratch[OF WFL, of IX HS nt T N] by simp
                      have OC: "sacoc C ss ?ssF"
                        using sinp_add_aframe[OF ok(2)] KC occ_app_nth[of _ "s_occ ss" rr Ks] unfolding ss0_def sacoc_def
                        by auto
                      have F3: "tlim (sb ?ssF) = [] ∧ s_use_rcheck ?ssF = s_use_rcheck ss ∧ sacfr ss ?ssF ∧ sakeep ss ?ssF ∧ s_bwd_assigns ?ssF = s_bwd_assigns ss ∧ sacoc C ss ?ssF ∧ s_use_simp ?ssF = s_use_simp ss ∧
                                (s_use_simp ?ssF ⟶ length (s_nocc ?ssF) = 2 * nv (sb ?ssF) ∧ length (s_eix ?ssF) ≤ nv (sb ?ssF) ∧
                                                  length (s_touched ?ssF) = nv (sb ?ssF)) ∧ ok (sb ?ssF)"
                        using tl lN lT lX L1 L2 L3 True nvE lrnE OC sinp_add_trail[OF ok(2)] rrN occ1 sakeep_sb[OF ok(2) simp_wf_occD(2)[OF w], of ?ssF] unfolding ss0_def by (simp add: sacfr_def)
                      show ?thesis
                        unfolding Result
                        apply simp
                        apply runs_to_vcg
                        subgoal using OW3 by blast
                        using OW3 WF3 F3 tyA3 tyO3 KO3 by auto
                    qed
                    done
                qed
                subgoal premises Q for res t2
                proof -
                  have ss12: "simp_step q t1 t2" and r0: "res = Result 0" and rt2: "sr.simp_rep t2 q (ss⦇sb := cs'⦈)"
                    using Q by simp_all
                  note SP = simp_step_sep[OF ss12 it1 dl1 ds1]
                  show ?thesis
                    unfolding r0
                    apply simp
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF solver_fail'_sastep_lpk[OF rt2, of lp W1]])
                    subgoal using SP by blast
                    subgoal using SP by blast
                    subgoal using SP by blast
                    subgoal premises F for r t3
                    proof -
                      have "sastep q lp {} t1 t3" using sastep_trans[OF conjunct1[OF SP], of "{}" t3] F by simp
                      moreover have "lpk q lp s t3" using lpk_trans[OF lpk_trans[OF K1 simp_step_lpk[OF ss12 it1 dl1 ds1]]] F by blast
                      ultimately show ?thesis using SD0[of t3 W1] F by simp
                    qed
                    done
                qed
                done
              using va1 sr.simp_rep_valid[OF r1] solver_rep_valid[OF rb1] by auto
          qed
        qed
      qed
    qed
    done
qed

theorem ms_simp_add_clause'_spec_lpk:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "simp_wf_occ H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and LN: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                             length (s_touched ss) = nv (sb ss)"
    and ro: "root_ptr_valid (heap_typing s) out" and od: "ptr_span out ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "ms_simp_add_clause' q lp out ∙ s ⦃λres t. sastep q lp (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧ (∃W. irep t lp W) ∧ lpk q lp s t ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                           length (s_touched ss') = nv (sb ss')) ∧
         (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  note SW = simp_wf_occD[OF w]
  have nf: "¬ failed (sb ss)" using swfD(1)[OF SW(2)] by (simp add: W0_def)
  have fl: "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = False" using simp_rep_failed[OF r] nf by simp
  have rc: "(use_rcheck_C (heap_MsSimpSolver_C s q) ≠ 0) = False"
    using sr.simp_rep_scalars_heap[OF r] nrc by (simp add: simp_scalars_def)
  have dl': "int.fp s lp ∩ sr.ssfp s q = {}"
    using ls dl unfolding lsep_def sr.ssfp_def by blast
  have nsb8: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have XO: "∀y∈ptr_span out. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    using od root_ptr_valid_typed[OF ro] root_valid_not_stack_free[OF ro nsb8] by blast
  show ?thesis
    unfolding sac_fold
    supply sr.simp_rep_valid[OF r, simp] solver_rep_valid[OF rb, simp] fl[simp] rc[simp]
      int.rep_valid[OF irep_rep[OF ir], simp]
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF sac_vloop_lpk[OF r ir ls dl']])
    subgoal premises V for res t
    proof (cases res rule: exr_cases)
      case (Exn e)
      then have e0: "e = 0" and st: "sastep q lp {} s t" and dd: "sr.SDead t q" and it: "irep t lp C"
        and lk: "lpk q lp s t" using V by simp_all
      have "∀y∈ptr_span out. heap_typing t y = heap_typing s y"
        by (rule sastep_typing_out[OF st]) (use XO in simp_all)
      then show ?thesis using Exn e0 st dd it lk sastep_mono[OF st, of "ptr_span out"] by auto
    next
      case (Result i)
      then have ts: "t = s" and vC: "∀l∈set C. lit_okS ss l" using V by simp_all
      show ?thesis
        unfolding Result ts
        apply simp
        apply runs_to_vcg
        subgoal premises A for d ptr vs
        proof -
          have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using A(1) by simp
          note sfa = stack_alloc_facts[OF al]
          have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
          have dao: "ptr_span ptr ∩ ptr_span out = {}" using sfs XO by blast
          show ?thesis
            apply (rule runs_to_weaken[OF sacc_wrap[where Y="ptr_span out" and
                     P="λr t. (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧ lpk q lp s t ∧
                        (∃ss' W'. sr.simp_rep t q ss' ∧ irep t lp W') ∧
                        ((r = Exn 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨ (r = Exn 0 ∧ sr.SDead t q))",
                     OF r ir dl' al sd, unfolded One_nat_def]])
            subgoal premises B for s1
            proof -
              have dA: "ptr_span ptr ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
                using sfs sr.simp_rep_stack_disj[OF r] int_blk_not_stack[OF irep_rep[OF ir]] by blast
              have st1: "sastep q lp (ptr_span ptr) s s1" using sastep_lframe[OF r ir B(6) dA] by blast
              have tyo: "∀y∈ptr_span out. heap_typing s1 y = heap_typing s y"
                using lframe_typing_out[OF B(6)] dao by blast
              note XO1 = XO_step[OF st1 XO tyo]
              have XA1: "∀y∈ptr_span ptr. y ∉ sr.ssfp s1 q ∪ int.fp s1 lp ∧ fst (heap_typing s1 y) ∧ y ∉ stack_free (heap_typing s1)"
                using dA B(3,4) root_ptr_valid_typed[OF B(5)] root_valid_not_stack_free[OF B(5) nsb8] by blast
              have ro1: "root_ptr_valid (heap_typing s1) out" by (rule root_ptr_valid_cong[OF ro]) (use tyo in simp)
              have dl1: "int.fp s1 lp ∩ sr.ssfp s1 q = {}" using dl' B(3,4) by simp
              have z1: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))) =
                        length (cls (sb ss))"
                using cref.rep_len[OF solver_rep_cvec[OF sr.simp_rep_base[OF B(1)], of CClauses]] unfolding base_clauses_ptr by simp
              have z0: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))) =
                        length (cls (sb ss))"
                using cref.rep_len[OF solver_rep_cvec[OF rb, of CClauses]] unfolding base_clauses_ptr by simp
              have osz: "MsCRefVec_C.size_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']))) =
                         MsCRefVec_C.size_C (heap_MsCRefVec_C s1 (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])))"
                using z0 z1 by (simp add: word_unat_eq_iff)
              have K01: "lpk q lp s s1" by (rule lpk_lframe[OF lpk_refl[OF dl'] B(6) dA r ir])
              show ?thesis
                by (rule runs_to_weaken[OF sac_abody_spec_lpk[OF B(1) B(8) ed w d0 lent lel B(2) dl1 vC LN XA1 XO1 B(5) ro1 dao osz]])
                   (use tyo in ‹auto intro: lpk_trans[OF K01]›)
            qed
            subgoal premises W for res u
            proof -
              let ?v = "heap_w8.stack_ptr_release (Suc 0) ptr u"
              have lr: "lframe (ptr_span ptr) u ?v" and st: "sastep q lp (ptr_span out) s ?v"
                and dsu: "ptr_span ptr ∩ (sr.ssfp u q ∪ int.fp u lp) = {}"
                and TR: "∀ss' W'. sr.simp_rep u q ss' ⟶ irep u lp W' ⟶ sr.simp_rep ?v q ss' ∧ irep ?v lp W'"
                and tyu: "∀y∈ptr_span out. heap_typing u y = heap_typing s y"
                and ex: "∃ss' W'. sr.simp_rep u q ss' ∧ irep u lp W'"
                and D: "(res = Exn 1 ∧ (∃ss'. sr.simp_rep u q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 u out ≠ 0 ⟷ ok (sb ss')))) ∨ (res = Exn 0 ∧ sr.SDead u q)"
                and rv: "∀i<Suc 0. root_ptr_valid (heap_typing u) (ptr +⇩p int i)"
                and kw: "lpk q lp s u"
                using W by simp_all
              have tyv: "∀y∈ptr_span out. heap_typing ?v y = heap_typing s y"
              proof
                fix y assume y: "y ∈ ptr_span out"
                have "y ∉ ptr_span ptr" using dao y by blast
                then have "heap_typing ?v y = heap_typing u y" by (rule lframe_typing_out[OF lr])
                then show "heap_typing ?v y = heap_typing s y" using tyu y by simp
              qed
              have hv: "heap_w8 ?v out = heap_w8 u out"
                using lr dao by (simp add: lframe_def heaps_agree_def Int_commute)
              obtain ssx Wx where rx: "sr.simp_rep u q ssx" and ix: "irep u lp Wx" using ex by blast
              have iv: "∃W. irep ?v lp W" using TR rx ix by blast
              have kv: "lpk q lp s ?v" by (rule lpk_lframe[OF kw lr dsu rx ix])
              have sdv: "sr.SDead ?v q" if "sr.SDead u q" using sr.SDead_frame[OF that lr] dsu by blast
              have R1: "∃ss'. sr.simp_rep ?v q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 ?v out ≠ 0 ⟷ ok (sb ss'))"
                if "∃ss'. sr.simp_rep u q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 u out ≠ 0 ⟷ ok (sb ss'))"
                apply (rule exE[OF that])
                subgoal for ss'
                  apply (rule exI[of _ ss'])
                  using TR[rule_format, OF _ ix, of ss'] hv by simp
                done
              show ?thesis using rv st tyv iv D R1 sdv kv by auto
            qed
            done
        qed
        done
    qed
    done
qed

corollary ms_simp_add_clause'_full_lpk:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "simp_wf_full H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and ro: "root_ptr_valid (heap_typing s) out" and od: "ptr_span out ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "ms_simp_add_clause' q lp out ∙ s ⦃λres t. sastep q lp (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧ (∃W. irep t lp W) ∧ lpk q lp s t ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have LN: "length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧ length (s_touched ss) = nv (sb ss)"
    if "s_use_simp ss" using simp_wf_fullD(8-10)[OF w that] by simp
  show ?thesis
    by (rule runs_to_weaken[OF ms_simp_add_clause'_spec_lpk[OF r sd ed simp_wf_fullD(1)[OF w] d0 nrc lent lel ir ls dl LN ro od]])
       (auto simp: simp_wf_full_def simp_lens_def)
qed

end
