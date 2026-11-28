(* SIMP_PLAN WP6: the simplifier client theorem, mirroring Top2.client_safe_and_sound_full.

   Client (a HOL composition of the abstracted C entry points, as in Top.thy):
     ms_simp_init; ms_simp_new_var(q, true, true, &vars[i]) per variable;
     ms_simp_add_clause(q, clause_i, &accepted_i) per caller-owned clause
     vector, stopping at the first rejected clause (the formula is then
     unsatisfiable; later adds would be no-ops); ms_simp_solve_limited(q,
     av, true, true, out); ms_simp_release.  A 0 return ends the run with 0.

   Main theorem simp_client_safe_and_sound: total runs_to (memory safety in
   the AutoCorres2 semantics, termination); release deallocates every block
   of the simplifier footprint except the struct; result 0 = error, result 1
   with TRUE: total model (all entries 0/1) of the clauses and assumptions,
   FALSE: unsatisfiable under the assumptions, UNDEF: no claim.

   Caller hypotheses as in Top2 (sdisj q s replaces IS_VALID; the result
   cells of the adds must be root pointers, spok).  No rng hypothesis: an
   out-of-range literal makes the add fail (result 0).  Configuration: the
   defaults of ms_simp_init (no asymm, no rcheck, no remove_satisfied, the
   simplifier's collect hook, interrupt hook NULL) are established, not
   assumed (cinv_init); no ms_simp_substitute (F-S1); assumptions are frozen
   by the solve wrapper itself (F-S2).

   Explicit open hypotheses (shyps): elim_hyp (discharged unconditionally by
   Simp_Elim7.elim_hyp_full), bsubv_hyp (Simp_Subsume_Bridge.bsubv_hyp_holds),
   elim_fn_distinct and simp_collect_hook ≠ NULL (both discharged in locale
   core_global_addresses: shyps_open), elim_fr_hyp (G-FR), solve_nd_hyp
   (G-NV), sfail_hyp (G-FAIL, new: the failure branches of the simp solve do
   not keep sr.simp_rep, needed by ms_simp_release). *)
theory Simp_Top
  imports Simp_Solve SAddClause5 SAddClause_Full2 Simp_Occ Simp_Elim_Frames "MiniSat_AC2.Top"
begin

section ‹The assumption vector does not affect the loop invariant›

lemma swf_asm: "swf H R X Z (cs⦇asm := A⦈) = swf H R X Z cs"
proof -
  have e: "drop_refs R (cs⦇asm := A⦈) = (drop_refs R cs)⦇asm := A⦈" by (simp add: drop_refs_def)
  show ?thesis
    unfolding swf_def e
    by (simp add: W0_def W1_def W2_def W3_def W4_def SW5_def W6_def SWX_def W7_def W8_def W9_def W10_def SW11_def
                  drop_refs_def dl_def level_at_def tlast_def lv_def clits_def cl_def db_refs_def wl_inv_def)
qed

theorem einv_asm:
  assumes I: "einv H F S"
  shows "einv H F (S⦇sb := (sb S)⦇asm := A⦈⦈)"
proof -
  let ?S = "S⦇sb := (sb S)⦇asm := A⦈⦈"
  have sl: "slive ?S = slive S" by (simp add: slive_def fun_eq_iff cl_def)
  have a: "α ((sb S)⦇asm := A⦈) = α (sb S)" by (rule alpha_cong) simp_all
  have ck: "clits ((sb S)⦇asm := A⦈) = clits (sb S)" by (simp add: clits_def cl_def fun_eq_iff)
  have sc: "scur ?S = scur S" by (simp add: scur_def sl ck a)
  have sv: "sv ?S = sv S" by (simp add: sv_def sc selim_def sfroz_def sdec_def)
  have W: "simp_wf_full2 H F R X Z ?S = simp_wf_full2 H F R X Z S" for R X Z
    by (simp add: simp_wf_full2_def simp_wf_full_def simp_wf_occ_def simp_wf_def swf_asm simp_inv_def sv
                  occ_inv_def sl ck queue_ok_def slen_ok_def occ_ext_def simp_lens_def qnt_def)
  have e: "ebfree L B ?S = ebfree L B S" for L B by (simp add: ebfree_def slcl_def sl ck)
  show ?thesis using I W e unfolding einv_def ebase_def sdc_def selim_def by simp (metis (no_types))
qed

section ‹The client invariant between API calls›

text ‹The facts the loop invariant ‹einv› of the simplifier needs, in the
  form the creation and addition steps keep: the simp invariant for the
  formula added so far, the default configuration of ‹ms_simp_init› (no
  asymmetric branching, no implied-clause check, no removal of satisfied
  clauses), the simplifier's collect hook, no learnt clause, root level,
  every variable a decision variable (created by ‹ms_simp_new_var q 1 1›),
  the backward-subsumption cursor at 0 and the propagation fixpoint.›
definition cinv :: "formula ⇒ sst ⇒ bool" where
  "cinv F S ⟷ (∃R X Z. simp_wf_full2 (ptr_val core.simp_collect_hook) F R X Z S) ∧ s_use_simp S ∧
     coll_hook (hooks (sb S)) = ptr_val core.simp_collect_hook ∧ ¬ s_use_asymm S ∧ ¬ s_use_rcheck S ∧
     ¬ remove_satisfied (cfg (sb S)) ∧ lrn (sb S) = [] ∧ tlim (sb S) = [] ∧ alldec (sb S) ∧
     s_bwd_assigns S = 0 ∧ (ok (sb S) ⟶ qh (sb S) = length (trail (sb S)))"

lemma ptr_val_nonnull: "p ≠ NULL ⟹ ptr_val p ≠ 0"
  by (cases p) auto

theorem cinv_einv:
  assumes c: "cinv F S" and hn: "core.simp_collect_hook ≠ NULL"
  shows "einv (ptr_val core.simp_collect_hook) F S"
proof -
  obtain R X Z where w: "simp_wf_full2 (ptr_val core.simp_collect_hook) F R X Z S" using c by (auto simp: cinv_def)
  have sw: "swf (ptr_val core.simp_collect_hook) R X Z (sb S)"
    by (rule simp_wf_occD(2)[OF simp_wf_fullD(1)[OF simp_wf_full2D(1)[OF w]]])
  have q: "qh (sb S) ≤ length (trail (sb S))" using swfD(4)[OF sw] by (simp add: W3_def)
  have e: "ebfree L 0 S" for L by (simp add: ebfree_def)
  show ?thesis
    using c w q e ptr_val_nonnull[OF hn]
    unfolding einv_def ebase_def sdc_def cinv_def alldec_def by auto
qed

lemma cinv_init: "simp_wf_full2 (ptr_val core.simp_collect_hook) [] R X Z (ssi q) ⟹ cinv [] (ssi q)"
  unfolding cinv_def alldec_def
  by (auto simp: ssi_def csi_def csw_def cs_init_def aalloc_def)

lemma new_var_flds:
  "hooks (new_var cs sg e a tc sd H IX) = hooks cs"
  "remove_satisfied (cfg (new_var cs sg e a tc sd H IX)) = remove_satisfied (cfg cs)"
  "qh (new_var cs sg e a tc sd H IX) = qh cs"
  by (simp_all add: new_var_def set_dec_def new_var_raw_def)

lemma snew_var_step:
  fixes out :: "32 signed word ptr"
  assumes r: "sr.simp_rep s q ss" and I: "cinv F ss" and b: "Suc (nv (sb ss)) < (ms_int_max - 1) div 2"
    and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and od: "ptr_span (outp out) ∩ sr.ssfp s q = {}"
  shows "ms_simp_new_var' q 1 1 out ∙ s ⦃λr t. sskeep q s t ∧ nstep q (ptr_span (outp out)) s t ∧
     ((r = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ cinv F ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧ ok (sb ss') = ok (sb ss))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 (ptr_val core.simp_collect_hook) F R X Z ss" using I by (auto simp: cinv_def)
  have w1: "simp_wf_full (ptr_val core.simp_collect_hook) F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have ln: "nv_lens (sb ss)" using swfD(1)[OF D(3)] by (simp add: W0_def nv_lens_def)
  have dl: "length (dec (sb ss)) = nv (sb ss)" using swfD(1)[OF D(3)] by (simp add: W0_def)
  have lens': "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ length (s_nocc ss) = 2 * nv (sb ss) ∧
                               length (s_eix ss) ≤ nv (sb ss)"
    using D(8,9,12) by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_new_var'_spec[OF r sd ln _ _ ed lens' ro od]])
       apply simp_all
    subgoal premises P for res t
    proof -
      have succ: "∃ss'. sr.simp_rep t q ss' ∧ cinv F ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧ ok (sb ss') = ok (sb ss)"
        if nok: "new_var_ok (sb ss) True tc H IX"
          and ix: "s_use_simp ss ⟶ length IX' ≤ Suc (nv (sb ss))"
          and rt: "sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) True True a tc sd' H IX) HS IX')"
        for a tc sd' H IX HS IX'
      proof -
        let ?c = "new_var (sb ss) True True a tc sd' H IX"
        let ?S = "simp_new_var_eff ss ?c HS IX'"
        have wf: "simp_wf_occ (ptr_val core.simp_collect_hook) F R X Z ?S" by (rule simp_wf_occ_new_var[OF D(1) b nok])
        have ls: "simp_lens ?S"
          using D(8,10) ix by (auto simp: simp_lens_def simp_new_var_eff_def new_var_sel)
        have qS: "qnt ?S" using qn by (simp add: qnt_def simp_new_var_eff_def)
        have w2: "simp_wf_full2 (ptr_val core.simp_collect_hook) F R X Z ?S" using wf ls qS by (blast intro: simp_wf_fullI simp_wf_full2I)
        have ad: "alldec ?c" by (rule new_var_alldec[OF _ dl]) (use I in ‹simp add: cinv_def›)
        have us: "s_use_simp ss" using I by (simp add: cinv_def)
        have sb: "sb ?S = ?c" and sc: "s_use_simp ?S = s_use_simp ss" "s_use_asymm ?S = s_use_asymm ss"
          "s_use_rcheck ?S = s_use_rcheck ss" "s_bwd_assigns ?S = s_bwd_assigns ss"
          by (simp_all add: simp_new_var_eff_def)
        have "cinv F ?S"
          using I w2 ad unfolding cinv_def sb sc by (auto simp: new_var_sel new_var_flds)
        then show ?thesis using rt sb by (auto simp: new_var_sel)
      qed
      show ?thesis using P by (elim conjE disjE exE; (blast dest: succ)?)
    qed
    done
qed

lemma sadd_step:
  assumes r: "sr.simp_rep s q ss" and I: "cinv F ss" and okk: "ok (sb ss)" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and ro: "root_ptr_valid (heap_typing s) out" and od: "ptr_span out ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "ms_simp_add_clause' q lp out ∙ s ⦃λres t. sastep q lp (ptr_span out) s t ∧ sdisj q t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ cinv (F @ [C]) ss' ∧ nv (sb ss') = nv (sb ss) ∧
         (heap_w8 t out ≠ 0 ⟷ ok (sb ss')) ∧ (¬ ok (sb ss') ⟶ ¬ satisfiable (F @ [C])))) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 (ptr_val core.simp_collect_hook) F R X Z ss" using I by (auto simp: cinv_def)
  have w1: "simp_wf_full (ptr_val core.simp_collect_hook) F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  have tu: "s_use_simp ss ⟹ s_tmpunit ss ∈ arefs (ar (sb ss))" by (rule tmpunit_aref[OF w1])
  have d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss" and lr: "lrn (sb ss) = []" using I by (simp_all add: cinv_def)
  have lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)" by (simp_all add: lr)
  note ADD = ms_simp_add_clause'_full_lpk[OF r sd ed w1 d0 nrc lent lel ir ls dl ro od]
  have OK: "ms_simp_add_clause' q lp out ∙ s ?⦃λ_ t. okeep q s t⦄"
    by (rule ms_simp_add_clause'_ok) (use sd in ‹simp add: okeep_def›)
  note F = runs_to_partial_runs_to_fuse[OF OK ADD]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res t)
    have sdt: "sdisj q t" using 1 by (simp add: okeep_def)
    have succ: "cinv (F @ [C]) ss' ∧ nv (sb ss') = nv (sb ss) ∧ (¬ ok (sb ss') ⟶ ¬ satisfiable (F @ [C]))"
      if w': "simp_wf_full (ptr_val core.simp_collect_hook) (F @ [C]) R X Z ss'" and tl: "tlim (sb ss') = []"
        and rc: "s_use_rcheck ss' = s_use_rcheck ss" and fr: "sacfr ss ss'" and kp: "sakeep ss ss'"
        and bw: "s_bwd_assigns ss' = s_bwd_assigns ss" and us: "s_use_simp ss' = s_use_simp ss" for ss'
    proof -
      have q2: "qnt ss'" by (rule sacfr_qnt[OF fr qn tu])
      have w2: "simp_wf_full2 (ptr_val core.simp_collect_hook) (F @ [C]) R X Z ss'" using w' q2 by (rule simp_wf_full2I)
      have K: "hooks (sb ss') = hooks (sb ss)" "cfg (sb ss') = cfg (sb ss)" "dec (sb ss') = dec (sb ss)"
        "s_use_asymm ss' = s_use_asymm ss" "ok (sb ss') ⟶ qh (sb ss) = length (trail (sb ss)) ⟶ qh (sb ss') = length (trail (sb ss'))"
        using kp by (simp_all add: sakeep_def)
      have N: "nv (sb ss') = nv (sb ss)" "lrn (sb ss') = lrn (sb ss)" using fr by (simp_all add: sacfr_def)
      have si: "simp_inv (F @ [C]) ss'" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF w']]])
      have "cinv (F @ [C]) ss'"
        using I w2 tl rc K N bw us okk unfolding cinv_def alldec_def by auto
      then show ?thesis using N si by (simp add: simp_inv_def)
    qed
    show ?case using 1 sdt by (elim conjE disjE exE; (blast dest: succ)?)
  qed
qed

section ‹The client frame›

text ‹As ‹Top.cstep›, over the simplifier footprint ‹sr.ssfp›.›
definition scstep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "scstep q s X t ≡ ∃B. sfresh s (sr.ssfp s q ∪ X) B ∧ lframe (sr.ssfp s q ∪ X ∪ B) s t ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ X ∪ B"

lemma scstep_refl [simp]: "scstep q s X s"
  unfolding scstep_def by (rule exI[of _ "{}"]) simp

lemma scstep_mono: "scstep q s X t ⟹ X ⊆ Y ⟹ scstep q s Y t"
  unfolding scstep_def
  apply (elim exE conjE)
  subgoal for B
    apply (rule exI[of _ B])
    apply (intro conjI)
      apply (erule sfresh_mono; blast)
     apply (erule lframe_mono; blast)
    by blast
  done

lemma nstep_scstep: "nstep q X s t ⟹ scstep q s X t"
  unfolding nstep_def scstep_def
  apply (elim exE conjE)
  subgoal for B
    apply (rule exI[of _ B])
    apply (intro conjI)
      apply (erule sfresh_mono; blast)
     apply (erule lframe_mono; blast)
    by blast
  done

lemma sastep_scstep: "sastep q lp X s t ⟹ scstep q s (int.fp s lp ∪ X) t"
  unfolding sastep_def scstep_def
  apply (elim exE conjE)
  subgoal for B
    apply (rule exI[of _ B])
    apply (intro conjI)
      apply (erule sfresh_mono; blast)
     apply (erule lframe_mono; blast)
    by blast
  done

lemma scstep_trans:
  assumes 1: "scstep q s X t" and 2: "scstep q t X u"
  shows "scstep q s X u"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q ∪ X) B1" "lframe (sr.ssfp s q ∪ X ∪ B1) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ X ∪ B1"
    using 1 by (auto simp: scstep_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q ∪ X) B2" "lframe (sr.ssfp t q ∪ X ∪ B2) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ X ∪ B2"
    using 2 by (auto simp: scstep_def)
  have f: "sfresh s (sr.ssfp s q ∪ X) (B1 ∪ B2)"
    by (rule sfresh_trans_step[where X="{}" and F'="sr.ssfp t q ∪ X", OF b1(1) _ _ b2(1)]) (use b1 in auto)
  have l: "lframe (sr.ssfp s q ∪ X ∪ (B1 ∪ B2)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  show ?thesis unfolding scstep_def using f l b1(3) b2(3) by blast
qed

lemma scstep_trans_mono: "scstep q s X t ⟹ scstep q t Y u ⟹ Y ⊆ X ⟹ scstep q s X u"
  by (blast intro: scstep_trans scstep_mono)

lemma scstep_keep:
  assumes st: "scstep q s X t" and l: "ssloc q s Z" and d: "X ∩ Z = {}"
  shows "ssloc q t Z ∧ (∃A. lframe A s t ∧ A ∩ Z = {})"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q ∪ X) B" "lframe (sr.ssfp s q ∪ X ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ X ∪ B"
    using st by (auto simp: scstep_def)
  have dj: "(sr.ssfp s q ∪ X ∪ B) ∩ Z = {}" using b(1) l d by (auto simp: sfresh_def ssloc_def)
  have ty: "∀x∈Z. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "ssloc q t Z"
    unfolding ssloc_def
  proof
    fix x assume x: "x ∈ Z"
    have l1: "x ∉ sr.ssfp s q" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: ssloc_def)
    have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    then show "x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) dj l1 ty x by auto
  qed
  then show ?thesis using b(2) dj by blast
qed

lemma ssloc_mono: "ssloc q s Y ⟹ X ⊆ Y ⟹ ssloc q s X"
  by (auto simp: ssloc_def)

lemma ssloc_Un: "ssloc q s (X ∪ Y) ⟷ ssloc q s X ∧ ssloc q s Y"
  by (auto simp: ssloc_def)

section ‹Creating the variables›

text ‹One ‹ms_simp_new_var(solver, true, true, &vars[i])› per output cell
  (as ‹Top.new_vars›); the client stops at the first failure.›
primrec snew_vars :: "MsSimpSolver_C ptr ⇒ 32 signed word ptr list ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "snew_vars q [] = return 1"
| "snew_vars q (c # cs) = do { r ← ms_simp_new_var' q 1 1 c; if r = 0 then return 0 else snew_vars q cs }"

lemma snew_vars_spec:
  assumes "sr.simp_rep s q ss" "cinv F ss" "sdisj q s" "elim_fn_distinct" "nv (sb ss) + length qs < (ms_int_max - 1) div 2"
    "∀c∈set qs. root_ptr_valid (heap_typing s) (outp c)" "pdisj (map (λc. ptr_span (outp c)) qs)"
    "ssloc q s (ospan qs)"
  shows "snew_vars q qs ∙ s ⦃λr t. scstep q s (ospan qs) t ∧ sdisj q t ∧
     ((r = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ cinv F ss' ∧ nv (sb ss') = nv (sb ss) + length qs ∧ ok (sb ss') = ok (sb ss))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
  using assms
proof (induction qs arbitrary: s ss)
  case Nil
  show ?case using Nil by simp (runs_to_vcg; auto)
next
  case (Cons c qs)
  let ?Z = "ospan qs" and ?O = "ptr_span (outp c)"
  have ro: "root_ptr_valid (heap_typing s) (outp c)" using Cons.prems(6) by simp
  have xo: "ssloc q s ?O" and xz: "ssloc q s ?Z" using Cons.prems(8) by (auto simp: ssloc_def)
  have od: "?O ∩ sr.ssfp s q = {}" using xo by (auto simp: ssloc_def)
  have dz: "?O ∩ ?Z = {}" using Cons.prems(7) by simp
  have nb: "Suc (nv (sb ss)) < (ms_int_max - 1) div 2" using Cons.prems(5) by simp
  note S = snew_var_step[OF Cons.prems(1,2) nb Cons.prems(3,4) ro od]
  show ?case
    unfolding snew_vars.simps
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF S])
    subgoal premises P for r t
    proof -
      have st: "scstep q s ?O t" using P nstep_scstep by blast
      have sdt: "sdisj q t" using P sskeep_sdisj by blast
      obtain A where xz': "ssloc q t ?Z" and fA: "lframe A s t" and dA: "A ∩ ?Z = {}"
        using scstep_keep[OF st xz dz] by blast
      have ro': "∀c'∈set qs. root_ptr_valid (heap_typing t) (outp c')"
      proof
        fix c' assume c': "c' ∈ set qs"
        have "∀x∈ptr_span (outp c'). heap_typing t x = heap_typing s x"
          using lframe_typing_out[OF fA] dA c' by blast
        then show "root_ptr_valid (heap_typing t) (outp c')"
          by (rule root_ptr_valid_ty[OF Cons.prems(6)[rule_format, OF list.set_intros(2)[OF c']]])
      qed
      have c1: "scstep q s (ospan (c # qs)) t" by (rule scstep_mono[OF st]) auto
      consider (ok) ss' where "r = Result 1" "sr.simp_rep t q ss'" "cinv F ss'" "nv (sb ss') = Suc (nv (sb ss))"
          "ok (sb ss') = ok (sb ss)"
        | (dead) "r = Result 0" "sr.SDead t q"
        using P by auto
      then show ?thesis
      proof cases
        case (ok ss')
        have IH: "snew_vars q qs ∙ t ⦃λr u. scstep q t ?Z u ∧ sdisj q u ∧
            ((r = Result 1 ∧ (∃ss''. sr.simp_rep u q ss'' ∧ cinv F ss'' ∧ nv (sb ss'') = nv (sb ss') + length qs ∧ ok (sb ss'') = ok (sb ss'))) ∨
             (r = Result 0 ∧ sr.SDead u q))⦄"
          by (rule Cons.IH[OF ok(2,3) sdt Cons.prems(4) _ ro' _ xz']) (use Cons.prems(5,7) ok(4) in simp_all)
        show ?thesis
          using ok(1)
          apply simp
          apply (rule runs_to_weaken[OF IH])
          using scstep_trans_mono[OF c1, where Y="?Z"] ok(4,5) by auto
      next
        case dead
        then show ?thesis using c1 sdt by simp
      qed
    qed
    done
qed

section ‹Adding the clauses›

text ‹Clause ‹i› is a caller-owned ‹MsIntVec› with its own ‹bool› result
  cell, as in ‹Top.add_clauses›; the simplifier's add needs the cell to be a
  root pointer.›
definition spok :: "lifted_globals ⇒ MsIntVec_C ptr × 8 word ptr ⇒ int list ⇒ bool" where
  "spok s x C ⟷ pok s x C ∧ root_ptr_valid (heap_typing s) (snd x)"

lemma spieces_frame:
  assumes "lframe A s t" "A ∩ ⋃ (pc s ` set xs) = {}" "list_all2 (spok s) xs Cs"
  shows "list_all2 (spok t) xs Cs ∧ map (pc t) xs = map (pc s) xs"
  using assms
proof (induction xs arbitrary: Cs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain C Cs' where Cs: "Cs = C # Cs'" and px: "spok s x C" and r: "list_all2 (spok s) xs Cs'"
    using Cons.prems(3) by (cases Cs) auto
  have dx: "A ∩ int.fp s (fst x) = {}" "ptr_span (snd x) ∩ A = {}" using Cons.prems(2) by (auto simp: pc_def)
  have i: "irep t (fst x) C ∧ int.fp t (fst x) = int.fp s (fst x)"
    by (rule irep_frame[OF _ Cons.prems(1) dx(1)]) (use px in ‹simp add: spok_def pok_def›)
  have v: "IS_VALID(8 word) t (snd x)" using lframe_valid[OF Cons.prems(1) dx(2)] px by (simp add: spok_def pok_def)
  have rv: "root_ptr_valid (heap_typing t) (snd x)"
    by (rule root_ptr_valid_ty[of "heap_typing s"]) (use px lframe_typing_out[OF Cons.prems(1)] dx(2) in ‹auto simp: spok_def›)
  have IH: "list_all2 (spok t) xs Cs' ∧ map (pc t) xs = map (pc s) xs"
    by (rule Cons.IH[OF Cons.prems(1) _ r]) (use Cons.prems(2) in auto)
  have hx: "spok t x C" using i v rv px by (simp add: spok_def pok_def)
  have hpc: "pc t x = pc s x" using i by (simp add: pc_def)
  show ?case using hx hpc IH Cs by simp
qed

text ‹The client stops adding at the first rejected clause (‹*accepted =
  false›): the formula is then unsatisfiable, the solver is no longer ‹ok›,
  and later adds would be no-ops (‹ms_solver_add_clause›, ‹!solver->ok›).
  Reading the result cell is a guarded heap access.›
primrec sadd_clauses :: "MsSimpSolver_C ptr ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "sadd_clauses q [] = return 1"
| "sadd_clauses q (x # xs) = do {
     r ← ms_simp_add_clause' q (fst x) (snd x);
     if r = 0 then return 0 else do {
       guard (λs. IS_VALID(8 word) s (snd x));
       a ← gets (λs. heap_w8 s (snd x));
       if a = 0 then return 1 else sadd_clauses q xs } }"

lemma sadd_clauses_spec:
  assumes "sr.simp_rep s q ss" "cinv F ss" "ok (sb ss)" "sdisj q s" "elim_fn_distinct" "list_all2 (spok s) xs Cs"
    "pdisj (map (pc s) xs)" "ssloc q s (⋃ (pc s ` set xs))"
  shows "sadd_clauses q xs ∙ s ⦃λr t. scstep q s (⋃ (pc s ` set xs)) t ∧ sdisj q t ∧
     ((r = Result 1 ∧ (∃ss' F'. sr.simp_rep t q ss' ∧ cinv F' ss' ∧ nv (sb ss') = nv (sb ss) ∧
          set F' ⊆ set (F @ Cs) ∧ (F' = F @ Cs ∨ ¬ satisfiable F'))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
  using assms
proof (induction xs arbitrary: s ss F Cs)
  case Nil
  then show ?case by simp (runs_to_vcg; auto)
next
  case (Cons x xs)
  obtain C Cs' where Cs: "Cs = C # Cs'" and px: "spok s x C" and r: "list_all2 (spok s) xs Cs'"
    using Cons.prems(6) by (cases Cs) auto
  let ?lp = "fst x" and ?acc = "snd x" and ?Z = "⋃ (pc s ` set xs)"
  have xl: "ssloc q s (pc s x)" "ssloc q s ?Z" using Cons.prems(8) by (auto simp: ssloc_def)
  have dZ: "pc s x ∩ ?Z = {}" "pdisj (map (pc s) xs)" using Cons.prems(7) by simp_all
  have ir: "irep s ?lp C" and rva: "root_ptr_valid (heap_typing s) ?acc" and dla: "int.fp s ?lp ∩ ptr_span ?acc = {}"
    using px by (simp_all add: spok_def pok_def)
  have ls: "lsep s (bp q) ?lp" using xl(1) sr.sfp_ssfp[of s q] by (auto simp: lsep_def ssloc_def pc_def)
  have dl: "int.fp s ?lp ∩ sr.sofp s q = {}" using xl(1) sr.sofp_ssfp[of s q] by (auto simp: ssloc_def pc_def)
  have od: "ptr_span ?acc ∩ (sr.ssfp s q ∪ int.fp s ?lp) = {}" using xl(1) dla by (auto simp: ssloc_def pc_def)
  have daz: "(int.fp s ?lp ∪ ptr_span ?acc) ∩ ?Z = {}" using dZ(1) by (auto simp: pc_def)
  note S = sadd_step[OF Cons.prems(1,2,3,4,5) ir ls dl rva od]
  show ?case
    unfolding sadd_clauses.simps
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF S])
    subgoal premises P for r t
    proof -
      have st: "scstep q s (int.fp s ?lp ∪ ptr_span ?acc) t" using P sastep_scstep by blast
      have sdt: "sdisj q t" using P by blast
      have tya: "∀y∈ptr_span ?acc. heap_typing t y = heap_typing s y" using P by blast
      obtain A where xz': "ssloc q t ?Z" and fA: "lframe A s t" and dA: "A ∩ ?Z = {}"
        using scstep_keep[OF st xl(2) daz] by blast
      note PF = spieces_frame[OF fA dA r]
      have Zeq: "⋃ (pc t ` set xs) = ?Z" using PF arg_cong[OF PF[THEN conjunct2], of set] by simp
      have c1: "scstep q s (⋃ (pc s ` set (x # xs))) t"
        by (rule scstep_mono[OF st]) (auto simp: pc_def)
      have rvt: "root_ptr_valid (heap_typing t) ?acc" by (rule root_ptr_valid_ty[OF rva]) (use tya in simp)
      have vt: "IS_VALID(8 word) t ?acc" using core.root_ptr_valid_ptr_valid[OF rvt] by simp
      consider (ok) ss' where "r = Result 1" "sr.simp_rep t q ss'" "cinv (F @ [C]) ss'" "nv (sb ss') = nv (sb ss)"
          "heap_w8 t ?acc ≠ 0 ⟷ ok (sb ss')" "¬ ok (sb ss') ⟶ ¬ satisfiable (F @ [C])"
        | (dead) "r = Result 0" "sr.SDead t q"
        using P by blast
      then show ?thesis
      proof cases
        case (ok ss')
        show ?thesis
        proof (cases "heap_w8 t ?acc = 0")
          case True
          have sF: "set (F @ [C]) ⊆ set (F @ Cs)" using Cs by auto
          have E: "∃ss'' F'. sr.simp_rep t q ss'' ∧ cinv F' ss'' ∧ nv (sb ss'') = nv (sb ss) ∧
              set F' ⊆ set (F @ Cs) ∧ (F' = F @ Cs ∨ ¬ satisfiable F')"
            using ok(2,3,4,5,6) True sF by blast
          show ?thesis
            using ok(1) True
            apply simp
            apply runs_to_vcg
            subgoal using vt by simp
            subgoal using c1 by simp
            subgoal using sdt by simp
            subgoal using E by (simp only: set_append) (elim exE conjE, intro exI conjI, assumption+)
            subgoal by simp
            done
        next
          case False
          have okt: "ok (sb ss')" using ok(5) False by simp
          have pdt: "pdisj (map (pc t) xs)" using dZ(2) PF[THEN conjunct2] by (simp only:)
          have IH: "sadd_clauses q xs ∙ t ⦃λr u. scstep q t (⋃ (pc t ` set xs)) u ∧ sdisj q u ∧
              ((r = Result 1 ∧ (∃ss'' F'. sr.simp_rep u q ss'' ∧ cinv F' ss'' ∧ nv (sb ss'') = nv (sb ss') ∧
                   set F' ⊆ set ((F @ [C]) @ Cs') ∧ (F' = (F @ [C]) @ Cs' ∨ ¬ satisfiable F'))) ∨
               (r = Result 0 ∧ sr.SDead u q))⦄"
            by (rule Cons.IH[OF ok(2,3) okt sdt Cons.prems(5) PF[THEN conjunct1] pdt]) (use xz' Zeq in simp)
          show ?thesis
            using ok(1) False vt
            apply simp
            apply (runs_to_vcg; (simp; fail)?)
            apply (rule runs_to_weaken[OF IH])
            using scstep_trans_mono[OF c1, where Y="?Z"] ok(4) Cs Zeq by auto
        qed
      next
        case dead
        then show ?thesis using c1 sdt by simp
      qed
    qed
    done
qed

section ‹Solving›

text ‹The meaning of the result cell ‹v› with model vector ‹M› for the
  input clauses ‹Cs›, the assumptions ‹A› and ‹n› variables: TRUE (0) — ‹M›
  is a total model (every entry 0/1) of the clauses and the assumptions;
  FALSE (1) — no assignment satisfies the clauses together with the
  assumptions; UNDEF (2) — no claim.›
definition cres :: "formula ⇒ lit list ⇒ nat ⇒ MsLbool_C ⇒ int list ⇒ bool" where
  "cres Cs A n v M ⟷ MsLbool_C.value_C v ∈ {0, 1, 2} ∧
     (MsLbool_C.value_C v = 0 ⟶ total_sat Cs A n M) ∧ (MsLbool_C.value_C v = 1 ⟶ ¬ sat_under Cs A)"

lemma resok_cres:
  assumes r: "resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) v S" and sub: "set F ⊆ set Cs" and e: "F = Cs ∨ ¬ satisfiable F"
  shows "cres Cs A (nv (sb ss)) v (model (sb S))"
proof -
  have R: "MsLbool_C.value_C v ∈ {0, 1, 2}"
    "MsLbool_C.value_C v = 0 ⟹ total_sat F A (nv (sb ss)) (model (sb S))"
    "MsLbool_C.value_C v = 1 ⟹ ¬ sat_under F A" using r by (simp_all add: resok_def)
  have T: "total_sat Cs A (nv (sb ss)) (model (sb S))" if v0: "MsLbool_C.value_C v = 0"
  proof (cases "F = Cs")
    case True then show ?thesis using R(2)[OF v0] by simp
  next
    case False
    then have "¬ satisfiable F" using e by simp
    moreover have "satisfiable F" using R(2)[OF v0] by (auto simp: total_sat_def satisfiable_def)
    ultimately show ?thesis by simp
  qed
  have U: "¬ sat_under Cs A" if v1: "MsLbool_C.value_C v = 1"
    using R(3)[OF v1] sub unfolding sat_under_def models_def by blast
  show ?thesis using R(1) T U by (simp add: cres_def)
qed

text ‹Open hypothesis (G-FAIL, new): on a failure (result 0) of
  ‹ms_simp_solve_limited› the simplifier is still represented (so that
  ‹ms_simp_release› applies) and memory outside the old footprint keeps its
  typing and stays outside the new one.  ‹ms_simp_solve_limited'_spec› only
  gives ‹otykD› and a dead base on that path: the failure posts of the
  elimination (‹me_post›, ‹elim_hyp›, ‹bsubv_hyp›) and of the core solve do
  not carry ‹sr.simp_rep›.  Partial correctness only (fused with the total
  spec); to be discharged by threading ‹sr.simp_rep› through those failure
  branches.›
definition sfail_hyp :: "MsSimpSolver_C ptr ⇒ bool" where
  "sfail_hyp q ⟷ (∀s ss H F A av (out::MsLbool_C ptr). sr.simp_rep s q ss ⟶ sdisj q s ⟶
     einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) ⟶
     irep s av A ⟶ length A < 2^30 ⟶ ssloc q s (int.fp s av ∪ ptr_span out) ⟶
     root_ptr_valid (heap_typing s) out ⟶
     ms_simp_solve_limited' q av 1 1 out ∙ s ?⦃λr t. r = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄)"

lemma ssolve_stage:
  fixes out :: "MsLbool_C ptr"
  assumes EH: "∀F. elim_hyp q (ptr_val core.simp_collect_hook) F" and BH: "∀F. bsubv_hyp q (ptr_val core.simp_collect_hook) F"
    and ed: "elim_fn_distinct" and EF: "∀F. elim_fr_hyp q (ptr_val core.simp_collect_hook) F" and ND: "solve_nd_hyp q"
    and FH: "sfail_hyp q" and hn: "core.simp_collect_hook ≠ NULL"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "cinv F ss"
    and sub: "set F ⊆ set Cs" and e: "F = Cs ∨ ¬ satisfiable F"
    and av: "irep s av A" and la: "length A < 2^30"
    and xl: "ssloc q s (int.fp s av ∪ ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_simp_solve_limited' q av 1 1 out ∙ s ⦃λr t. sdisj q t ∧ ssloc q t (ptr_span out) ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (∃S. sr.simp_rep t q S ∧ (r = Result 1 ⟶ cres Cs A (nv (sb ss)) (heap_MsLbool_C t out) (model (sb S))))⦄"
proof -
  let ?H = "ptr_val core.simp_collect_hook"
  have I2: "einv ?H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)" by (rule einv_asm[OF cinv_einv[OF I hn]])
  have sub2: "int.fp s (ivp (bp q) IAssumptions) ⊆ sr.ssfp s q"
    using cfp_sfp[of s "bp q" "CI IAssumptions"] sr.sfp_ssfp[of s q] by simp
  have dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}" using xl sub2 by (auto simp: ssloc_def)
  have ol: "ssloc q s (ptr_span out)" using xl by (auto simp: ssloc_def)
  have av2: "int.rep s av (map word_of_int A)" "irange A" using av by (simp_all add: irep_def)
  note T = ms_simp_solve_limited'_spec[OF EH[rule_format] BH[rule_format] ed EF[rule_format] ND r sd I2 _ _ la av2 dis rvo ol]
  note P = FH[unfolded sfail_hyp_def, rule_format, OF r sd I2 av la xl rvo]
  note C = runs_to_partial_runs_to_fuse[OF P T[of 1 1, simplified]]
  show ?thesis
  proof (rule runs_to_weaken[OF C], goal_cases)
    case (1 res t)
    have ok1: "ssloc q t (ptr_span out)" if y: "otyk q s t"
      using ol y ec_nsf_keep by (fastforce simp: ssloc_def otyk_def)
    show ?case
    proof (cases "res = Result 0")
      case True
      then show ?thesis using 1 ok1 by auto
    next
      case False
      then obtain S where "res = Result 1" "otyk q s t" "sr.simp_rep t q S"
          "resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) (heap_MsLbool_C t out) S" "sdisj q t"
        using 1 by auto
      then show ?thesis using ok1 resok_cres[OF _ sub e] by blast
    qed
  qed
qed

section ‹Composition›

text ‹The hypotheses of the simplifier's solve that are still open or
  discharged in other theories (Simp_Elim7.elim_hyp_full,
  Simp_Subsume_Bridge.bsubv_hyp_holds, Elim_Heap.elim_fn_distinct and the
  non-NULL collect hook in locale ‹core_global_addresses›; elim_fr_hyp,
  solve_nd_hyp and sfail_hyp open).›
definition shyps :: "MsSimpSolver_C ptr ⇒ bool" where
  "shyps q ⟷ (∀F. elim_hyp q (ptr_val core.simp_collect_hook) F) ∧ (∀F. bsubv_hyp q (ptr_val core.simp_collect_hook) F) ∧
     elim_fn_distinct ∧ (∀F. elim_fr_hyp q (ptr_val core.simp_collect_hook) F) ∧ solve_nd_hyp q ∧ sfail_hyp q ∧
     core.simp_collect_hook ≠ NULL"

abbreviation scpost :: "formula ⇒ lit list ⇒ nat ⇒ MsSimpSolver_C ptr ⇒ MsLbool_C ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "scpost Cs A n q out r t ≡ sdisj q t ∧ ssloc q t (ptr_span out) ∧ (r = Result 0 ∨ r = Result 1) ∧
     (∃S. sr.simp_rep t q S ∧ (r = Result 1 ⟶ cres Cs A n (heap_MsLbool_C t out) (model (sb S))))"

lemma sadd_solve_stage:
  fixes out :: "MsLbool_C ptr"
  assumes HY: "shyps q" and rep: "sr.simp_rep t1 q c1" and ci: "cinv [] c1" and ok: "ok (sb c1)" and sd: "sdisj q t1"
    and cl: "list_all2 (spok t1) xs Cs"
    and pd: "pdisj (map (pc t1) xs @ [int.fp t1 av, ptr_span out])"
    and xl: "ssloc q t1 (⋃ (pc t1 ` set xs) ∪ (int.fp t1 av ∪ ptr_span out))"
    and av: "irep t1 av A" and rvo: "root_ptr_valid (heap_typing t1) out" and la: "length A < 2 ^ 30"
  shows "(do { r ← sadd_clauses q xs; if r = 0 then return 0 else ms_simp_solve_limited' q av 1 1 out }) ∙ t1
     ⦃scpost Cs A (nv (sb c1)) q out⦄"
proof -
  let ?V = "⋃ (pc t1 ` set xs)" and ?W = "int.fp t1 av ∪ ptr_span out"
  have H: "∀F. elim_hyp q (ptr_val core.simp_collect_hook) F" "∀F. bsubv_hyp q (ptr_val core.simp_collect_hook) F"
    "elim_fn_distinct" "∀F. elim_fr_hyp q (ptr_val core.simp_collect_hook) F" "solve_nd_hyp q" "sfail_hyp q"
    "core.simp_collect_hook ≠ NULL" using HY by (simp_all add: shyps_def)
  have pdV: "pdisj (map (pc t1) xs)" and dVW: "?V ∩ ?W = {}" using pd by (auto simp: pdisj_append)
  have xlV: "ssloc q t1 ?V" and xlW: "ssloc q t1 ?W" using xl by (auto simp: ssloc_def)
  note S = sadd_clauses_spec[OF rep ci ok sd H(3) cl pdV xlV]
  show ?thesis
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF S])
    subgoal premises P for r t
    proof -
      have cs: "scstep q t1 ?V t" and sdt: "sdisj q t" using P by simp_all
      obtain A' where xW: "ssloc q t ?W" and fA: "lframe A' t1 t" and dA: "A' ∩ ?W = {}"
        using scstep_keep[OF cs xlW dVW] by blast
      have av': "irep t av A ∧ int.fp t av = int.fp t1 av" by (rule irep_frame[OF av fA]) (use dA in blast)
      have rvo': "root_ptr_valid (heap_typing t) out"
        by (rule root_ptr_valid_ty[OF rvo]) (use lframe_typing_out[OF fA] dA in blast)
      have xW': "ssloc q t (int.fp t av ∪ ptr_span out)" using xW av' by simp
      consider (ok) c2 F' where "r = Result 1" "sr.simp_rep t q c2" "cinv F' c2" "nv (sb c2) = nv (sb c1)"
          "set F' ⊆ set Cs" "F' = Cs ∨ ¬ satisfiable F'"
        | (dead) "r = Result 0" "sr.SDead t q"
        using P by auto
      then show ?thesis
      proof cases
        case (ok c2 F')
        note S3 = ssolve_stage[OF H(1-7) ok(2) sdt ok(3,5,6) av'[THEN conjunct1] la xW' rvo']
        show ?thesis
          using ok(1)
          apply simp
          apply (rule runs_to_weaken[OF S3])
          using ok(4) by auto
      next
        case dead
        have "∃S. sr.simp_rep t q S" using dead(2) by (auto simp: sr.SDead_def)
        then show ?thesis using dead(1) sdt xW by (simp add: ssloc_def)
      qed
    qed
    done
qed

lemma istep_keep:
  assumes st: "istep q s t" and l: "∀x∈R. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and d: "R ∩ ptr_span q = {}"
  shows "ssloc q t R ∧ (∃A. lframe A s t ∧ A ∩ R = {})"
proof -
  obtain B where b: "sfresh s (ptr_span q) B" "lframe (ptr_span q ∪ B) s t" "sr.ssfp t q ⊆ ptr_span q ∪ B"
    using st by (auto simp: istep_def)
  have dj: "(ptr_span q ∪ B) ∩ R = {}" using b(1) l d by (auto simp: sfresh_def)
  have ty: "∀x∈R. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "ssloc q t R"
    unfolding ssloc_def
  proof
    fix x assume x: "x ∈ R"
    have "x ∉ stack_free (heap_typing t)"
      using l x stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by auto
    then show "x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) dj l ty x by auto
  qed
  then show ?thesis using b(2) dj by blast
qed

text ‹The client: initialise the caller-allocated simplifier struct, create
  one variable per output cell, add the clauses (stopping at the first
  rejected one), solve under the assumptions with simplification and
  turn-off (‹ms_simp_solve_limited(q, av, true, true, out)›, the CLI flow);
  a 0 return of any call ends the run with 0.  Release follows in
  ‹simp_client›.›
definition simp_client_solve :: "MsSimpSolver_C ptr ⇒ 32 signed word ptr list ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒
    MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "simp_client_solve q qs xs av out = do {
     r ← ms_simp_init' q;
     if r = 0 then return 0 else do {
       r ← snew_vars q qs;
       if r = 0 then return 0 else do {
         r ← sadd_clauses q xs;
         if r = 0 then return 0 else ms_simp_solve_limited' q av 1 1 out } } }"

definition simp_client :: "MsSimpSolver_C ptr ⇒ 32 signed word ptr list ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒
    MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "simp_client q qs xs av out = do { r ← simp_client_solve q qs xs av out; ms_simp_release' q; return r }"

theorem simp_client_solve_spec:
  assumes HY: "shyps q" and sd: "sdisj q s"
    and ro: "∀c∈set qs. root_ptr_valid (heap_typing s) (outp c)"
    and cl: "list_all2 (spok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span q # map (λc. ptr_span (outp c)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and la: "length A < 2 ^ 30"
  shows "simp_client_solve q qs xs av out ∙ s ⦃scpost Cs A (length qs) q out⦄"
proof -
  let ?Q = "ospan qs" and ?V = "⋃ (pc s ` set xs)" and ?W = "int.fp s av ∪ ptr_span out"
  let ?R = "creg s qs xs av out"
  have ed: "elim_fn_distinct" using HY by (simp add: shyps_def)
  have R: "?R = ?Q ∪ (?V ∪ ?W)" by (auto simp: creg_def)
  have dp: "?R ∩ ptr_span q = {}" using dj by (auto simp: R pdisj_append)
  have pdQ: "pdisj (map (λc. ptr_span (outp c)) qs)" and dQ: "?Q ∩ (?V ∪ ?W) = {}"
    and pdVW: "pdisj (map (pc s) xs @ [int.fp s av, ptr_span out])"
    using dj by (auto simp: pdisj_append)
  show ?thesis
    unfolding simp_client_solve_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_simp_init'_full2[OF sd]])
    subgoal premises P0 for r0 t0
    proof -
      have sd0: "sdisj q t0" and is0: "istep q s t0" using P0 by simp_all
      obtain A0 where xl0: "ssloc q t0 ?R" and f0: "lframe A0 s t0" and dA0: "A0 ∩ ?R = {}"
        using istep_keep[OF is0 loc dp] by blast
      have ty0: "∀x∈?R. heap_typing t0 x = heap_typing s x" using lframe_typing_out[OF f0] dA0 by blast
      have xlQ: "ssloc q t0 ?Q" and xlVW: "ssloc q t0 (?V ∪ ?W)" using xl0 R by (auto simp: ssloc_def)
      have ro0: "∀c∈set qs. root_ptr_valid (heap_typing t0) (outp c)"
      proof
        fix c assume c: "c ∈ set qs"
        show "root_ptr_valid (heap_typing t0) (outp c)"
          by (rule root_ptr_valid_ty[OF ro[rule_format, OF c]]) (use ty0 c R in blast)
      qed
      have PF0': "list_all2 (spok t0) xs Cs ∧ map (pc t0) xs = map (pc s) xs"
        by (rule spieces_frame[OF f0 _ cl]) (use dA0 R in blast)
      have av0: "irep t0 av A ∧ int.fp t0 av = int.fp s av" by (rule irep_frame[OF av f0]) (use dA0 R in blast)
      have rvo0: "root_ptr_valid (heap_typing t0) out" by (rule root_ptr_valid_ty[OF rvo]) (use ty0 R in blast)
      show ?thesis
      proof (cases "r0 = Result 1")
        case False
        then have r0: "r0 = Result 0" and dd: "sr.SDead t0 q" using P0 by auto
        have "∃S. sr.simp_rep t0 q S" using dd by (auto simp: sr.SDead_def)
        then show ?thesis using r0 sd0 xl0 by (simp add: ssloc_def creg_def)
      next
        case True
        have rep0: "sr.simp_rep t0 q (ssi q)"
          and w0: "simp_wf_full2 (ptr_val core.simp_collect_hook) [] {} {s_tmpunit (ssi q)} {} (ssi q)"
          using P0 True by auto
        have ci0: "cinv [] (ssi q)" by (rule cinv_init[OF w0])
        have ok0: "ok (sb (ssi q))" and nv0: "nv (sb (ssi q)) = 0" by (simp_all add: ssi_def csi_def csw_def cs_init_def)
        have S1: "snew_vars q qs ∙ t0 ⦃λr t. scstep q t0 ?Q t ∧ sdisj q t ∧
            ((r = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ cinv [] ss' ∧ nv (sb ss') = nv (sb (ssi q)) + length qs ∧
                ok (sb ss') = ok (sb (ssi q)))) ∨ (r = Result 0 ∧ sr.SDead t q))⦄"
          by (rule snew_vars_spec[OF rep0 ci0 sd0 ed _ ro0 pdQ xlQ]) (use nb nv0 in simp)
        show ?thesis
          using True
          apply simp
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF S1])
          subgoal premises P1 for r1 t1
          proof -
            have cs1: "scstep q t0 ?Q t1" and sd1: "sdisj q t1" using P1 by simp_all
            obtain A1 where xl1: "ssloc q t1 (?V ∪ ?W)" and fA1: "lframe A1 t0 t1" and dA1: "A1 ∩ (?V ∪ ?W) = {}"
              using scstep_keep[OF cs1 xlVW dQ] by blast
            have im0: "pc t0 ` set xs = pc s ` set xs" using arg_cong[OF PF0'[THEN conjunct2], of set] by simp
            have PF1: "list_all2 (spok t1) xs Cs ∧ map (pc t1) xs = map (pc t0) xs"
              by (rule spieces_frame[OF fA1 _ PF0'[THEN conjunct1]]) (unfold im0, use dA1 in blast)
            have im1: "pc t1 ` set xs = pc s ` set xs" using arg_cong[OF PF1[THEN conjunct2], of set] im0 by simp
            have mp1: "map (pc t1) xs = map (pc s) xs" using PF1 PF0' by simp
            have av1: "irep t1 av A ∧ int.fp t1 av = int.fp t0 av"
              by (rule irep_frame[OF av0[THEN conjunct1] fA1]) (use dA1 av0 in blast)
            have rvo1: "root_ptr_valid (heap_typing t1) out"
              by (rule root_ptr_valid_ty[OF rvo0]) (use lframe_typing_out[OF fA1] dA1 in blast)
            consider (ok) c1 where "r1 = Result 1" "sr.simp_rep t1 q c1" "cinv [] c1" "nv (sb c1) = length qs" "ok (sb c1)"
              | (dead) "r1 = Result 0" "sr.SDead t1 q"
              using P1 nv0 ok0 by auto
            then show ?thesis
            proof cases
              case (ok c1)
              have S2: "(do { r ← sadd_clauses q xs; if r = 0 then return 0 else ms_simp_solve_limited' q av 1 1 out }) ∙ t1
                  ⦃scpost Cs A (nv (sb c1)) q out⦄"
                apply (rule sadd_solve_stage[OF HY ok(2,3,5) sd1 PF1[THEN conjunct1] _ _ av1[THEN conjunct1] rvo1 la])
                subgoal by (simp only: mp1 av1[THEN conjunct2] av0[THEN conjunct2] pdVW)
                subgoal using xl1 im1 av1 av0 by simp
                done
              show ?thesis
                using ok(1)
                apply simp
                apply (rule runs_to_weaken[OF S2])
                using ok(4) by simp
            next
              case dead
              have "∃S. sr.simp_rep t1 q S" using dead(2) by (auto simp: sr.SDead_def)
              then show ?thesis using dead(1) sd1 xl1 by (simp add: ssloc_def)
            qed
          qed
          done
      qed
    qed
    done
qed

text ‹The whole client including ‹ms_simp_release›.  Total ‹runs_to›: every
  guard of the composed AutoCorres2 program holds (memory safety in the
  AutoCorres2/Simpl semantics) and the run terminates.  The release changes
  only the footprint of the simplifier at that point and leaves every block
  of it except the struct itself deallocated; the caller's result cell stays
  typed and keeps its value.  Result 0: allocation/error, no claim.  Result
  1: the result cell is TRUE, FALSE or UNDEF; TRUE comes with a total model
  of the clauses and the assumptions (after model extension, read from the
  model vector before release), FALSE means unsatisfiable under the
  assumptions.›
theorem simp_client_safe_and_sound:
  assumes HY: "shyps q" and sd: "sdisj q s"
    and ro: "∀c∈set qs. root_ptr_valid (heap_typing s) (outp c)"
    and cl: "list_all2 (spok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span q # map (λc. ptr_span (outp c)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and la: "length A < 2 ^ 30"
  shows "simp_client q qs xs av out ∙ s ⦃λr u. (r = Result 0 ∨ r = Result 1) ∧ (∀x∈ptr_span out. fst (heap_typing u x)) ∧
     (∃t S. sr.simp_rep t q S ∧ lframe (sr.ssfp t q) t u ∧ (∀x∈sr.ssfp t q - ptr_span q. ¬ fst (heap_typing u x)) ∧
        heap_MsLbool_C u out = heap_MsLbool_C t out ∧
        (r = Result 1 ⟶ cres Cs A (length qs) (heap_MsLbool_C u out) (model (sb S))))⦄"
  unfolding simp_client_def
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF simp_client_solve_spec[OF HY sd ro cl av rvo dj loc nb la]])
  subgoal premises P for r t
  proof -
    obtain S where rep: "sr.simp_rep t q S" and R: "r = Result 1 ⟹ cres Cs A (length qs) (heap_MsLbool_C t out) (model (sb S))"
      using P by blast
    have xo: "ssloc q t (ptr_span out)" and rr: "r = Result 0 ∨ r = Result 1" using P by simp_all
    show ?thesis
      apply (intro conjI allI impI)
      subgoal for w
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF ms_simp_release'_spec[OF rep]])
        subgoal premises Q for r' u
        proof -
          have fr: "lframe (sr.ssfp t q) t u" using Q by simp
          have d: "ptr_span out ∩ sr.ssfp t q = {}" using xo by (auto simp: ssloc_def)
          have ov: "heap_MsLbool_C u out = heap_MsLbool_C t out"
            using fr d by (simp add: lframe_def heaps_agree_def)
          have ty: "∀x∈ptr_span out. fst (heap_typing u x)"
            using lframe_typing_out[OF fr] d xo by (auto simp: ssloc_def)
          show ?thesis
            apply (intro conjI allI impI)
            subgoal for w'
              apply simp
              apply runs_to_vcg
              using rr ty rep fr Q ov R P by auto
            apply (simp_all add: default_unit_def unit_eq)
            done
        qed
        done
      apply (simp_all add: default_unit_def unit_eq)
      done
  qed
  done

section ‹Discharged parts of ‹shyps› and the CLI shape›

text ‹The comparator distinctness and the non-NULL collect hook are facts of
  the C parser's function-pointer locale; inside it only the open
  hypotheses remain (‹elim_hyp›: Simp_Elim7.elim_hyp_full, ‹bsubv_hyp›:
  Simp_Subsume_Bridge.bsubv_hyp_holds, both unconditional, are not imported
  here to keep the PIDE session small; ‹elim_fr_hyp›, ‹solve_nd_hyp›,
  ‹sfail_hyp› open).›
definition shyps_open :: "MsSimpSolver_C ptr ⇒ bool" where
  "shyps_open q ⟷ (∀F. elim_hyp q (ptr_val core.simp_collect_hook) F) ∧ (∀F. bsubv_hyp q (ptr_val core.simp_collect_hook) F) ∧
     (∀F. elim_fr_hyp q (ptr_val core.simp_collect_hook) F) ∧ solve_nd_hyp q ∧ sfail_hyp q"

lemma (in core_global_addresses) simp_collect_hook_nonnull: "core.simp_collect_hook ≠ NULL"
  by (simp add: c_fnptr_not_NULL)

lemma (in core_global_addresses) shyps_open: "shyps_open q ⟹ shyps q"
  using elim_fn_distinct simp_collect_hook_nonnull by (simp add: shyps_open_def shyps_def)

text ‹CLI shape (‹A = []›, ‹simp/Main.cc›: eliminate with turn-off, then
  solve): FALSE means the clause set is unsatisfiable; TRUE gives a total
  model of the clauses.›
lemma cres_no_assumptions:
  "cres Cs [] n v M ⟷ MsLbool_C.value_C v ∈ {0, 1, 2} ∧
     (MsLbool_C.value_C v = 0 ⟶ length M = n ∧ (∀u<n. M ! u ∈ {0, 1}) ∧ models (asg M) Cs) ∧
     (MsLbool_C.value_C v = 1 ⟶ ¬ satisfiable Cs)"
  by (simp add: cres_def total_sat_def sat_under_def satisfiable_def)

end
