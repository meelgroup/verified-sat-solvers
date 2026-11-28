(* Layer 3 (continued): C-level specification of ms_solver_propagate
   (c/minisat_bcp.c), part 3: the outer loop (pg_obody), the counters and the
   result (pg_fin), and the whole function ms_solver_propagate'_spec with its
   corollaries for Search_Steps and Input_Steps (inp_prop_ok). *)
theory Propagate3
  imports Propagate2
begin

section ‹One iteration of the outer loop (lines 165-219)›

lemma pg_qhead_inc: "qhead_C_update (λa. a + 1) x = qhead_C_update (λ_. qhead_C x + 1) x"
  by (cases x) simp

lemma pg_obody_spec:
  assumes rep: "solver_rep u p c" and wd: "wdata u (swl p) = lsts" and po: "PO c"
    and q: "qh c < length (trail c)" and pr: "prel2 c0 c"
  shows "pg_obody p lsts (0xFFFFFFFF, np) ∙ u ⦃λres t. sstep u p {} t ∧
     (∀cfl' np'. res = Result (cfl', np') ⟶ np' = np + 1 ∧ (∃c'. solver_rep t p c' ∧ wdata t (swl p) = lsts ∧
        prel2 c0 c' ∧ ((cfl' = 0xFFFFFFFF ∧ PO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. CM c' cfl' qc)))) ∧
     (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have m7: "solver_wf_m7 c" and okc: "ok c" using po by (simp_all add: PO_def)
  note W = solver_wf_m7D[OF m7]
  let ?l = "trail c ! qh c"
  have lt: "?l ∈ set (trail c)" using q by simp
  have vl: "valid_lit (nv c) ?l" by (rule W1_valid[OF W(2) lt])
  have xi: "nat ?l < 2 * nv c" "int (nat ?l) = ?l" using valid_lit_idx[OF vl] by simp_all
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have l0: "0 ≤ ?l" "?l < 2147483648" using xi nvb by linarith+
  have l0': "?l < 2^31" using l0 by simp
  have rl: "- 2147483648 ≤ ?l" "?l ≤ 2147483647" using l0 by simp_all
  have lf: "lit_of (ms_lit_from_int' ?l) = ?l" by (rule ms_lit_from_int'_spec[OF rl])
  have hq: "unat (qhead_C (heap_MsSolver_C u p)) = qh c"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  note TR = bcp_ivec_read[OF rep, of "qh c" ITrail, simplified, OF q]
  have uq: "uint (qhead_C (heap_MsSolver_C u p)) = int (qh c)" using hq by (simp add: uint_nat)
  have hv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (qhead_C (heap_MsSolver_C u p))))"
    using TR uq by simp
  have hx: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (qhead_C (heap_MsSolver_C u p))))) = ?l"
    using TR uq by simp
  let ?x = "nat ?l"
  have nd: "∀y<2 * nv c. ¬ snd (cst.wl c ! y)" using po by (simp add: PO_def)
  have lwl: "length (cst.wl c) = 2 * nv c" using W(1) by (simp add: W0_def)
  have xlen: "?x < length (cst.wl c)" using xi lwl by simp
  let ?Ph = "fst (cst.wl c ! ?x)"
  have wx: "cst.wl c ! ?x = (?Ph, False)" using nd xi by (metis (full_types) prod.collapse)
  let ?E = "MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C u (lsts +⇩p ?l)))"
  let ?en = "MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p ?l)))"
  have cid: "c⦇wl := (cst.wl c)[?x := (?Ph, False)]⦈ = c" using wx by simp
  have pp0: "pphys u p lsts ?E ?x c ?Ph"
    unfolding pphys_def using rep cid xlen wd xi(2) by (simp add: wl_entries_heap)
  note R0 = pphys_read[OF pp0, unfolded xi(2)]
  let ?v = "qhead_C (heap_MsSolver_C u p) + 1"
  let ?u1 = "heap_MsSolver_C_map p (λ_. qhead_C_update (λa. a + 1) (heap_MsSolver_C u p)) u"
  have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))) = length (trail c)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
  have v1: "unat ?v = Suc (qh c)" using pg_unat_suc[of "qhead_C (heap_MsSolver_C u p)" "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))"] hq tl q
    by simp
  let ?c1 = "c⦇qh := Suc (qh c)⦈"
  have PQ: "pphys ?u1 p lsts ?E ?x ?c1 ?Ph ∧ sstep u p {} ?u1"
    using pphys_qhead[OF pp0, of ?v] v1 by (simp only: pg_qhead_inc)
  have wlu1: "heap_MsWatchListVec_C ?u1 (swl p) = heap_MsWatchListVec_C u (swl p)"
    by (simp only: wlv_solver heap_MsSolver_C.read_write_same) simp
  have rng: "¬ MsWatchListVec_C.size_C (heap_MsWatchListVec_C ?u1 (swl p)) ≤ SCAST(32 signed → 64) (x_C (ms_lit_from_int' ?l))"
    using wl_range_test[OF rep l0(1) l0'] xlen unfolding wlu1 by (simp add: ms_lit_from_int'_def)
  have pi1: "PI ?c1 ?l [] ?Ph" using PO_PI[OF po q] by simp
  have INV: "pinv c0 (Suc (qh c)) ?l p lsts ?E ?en ?u1 (0xFFFFFFFF, 0, 0)"
    unfolding pinv_def prod.case
    by (intro exI[of _ ?c1] exI[of _ ?Ph]) (use PQ R0(3) pi1 prel2_trans[OF pr prel2_qh] in simp)
  show ?thesis
    unfolding pg_obody_def prod.case
    apply runs_to_vcg
    apply (simp_all only: hx lf)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal by (rule hv)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using l0 by simp
    subgoal using rng by simp
    subgoal by (rule R0(1))
    apply (rule runs_to_weaken[OF pg_inner_spec[OF INV lf]])
    apply (rule conjI)
     prefer 2
    subgoal for res t using sstep_trans[OF PQ[THEN conjunct2]] by auto
    apply (intro allI impI)
    subgoal premises H for res t v
    proof -
      have st1: "sstep u p {} t" using sstep_trans[OF PQ[THEN conjunct2]] H by blast
      have Res: "res = Result v" by (rule H(4))
      obtain cfl' i' j' where v: "v = (cfl', i', j')" by (cases v)
      have iv0: "pinv c0 (Suc (qh c)) ?l p lsts ?E ?en t v ∧ fst (snd v) = ?en" using H(3) Res by blast
      from iv0 have iv: "pinv c0 (Suc (qh c)) ?l p lsts ?E ?en t (cfl', i', j')" unfolding v by (rule conjunct1)
      from iv0 have ie: "i' = ?en" unfolding v by simp
      obtain c' Ph' where pp': "pphys t p lsts ?E ?x c' Ph'" and lP: "length Ph' = unat ?en"
        and ji: "unat j' ≤ unat i'" and pr': "prel2 c0 c'"
        and md: "(cfl' = 0xFFFFFFFF ∧ qh c' = Suc (qh c) ∧ PI c' ?l (take (unat j') Ph') (drop (unat i') Ph')) ∨
                 (i' = ?en ∧ (∃qc. CM c' cfl' qc) ∧ cst.wl c' ! ?x = (take (unat j') Ph', False))"
        using iv unfolding pinv_def by auto
      have nv': "nv c' = nv c" using pr' pr by (simp add: prel2_def prel_def)
      have dP: "drop (unat i') Ph' = []" using ie lP by simp
      have wlx: "cst.wl c' ! ?x = (take (unat j') Ph', False)"
      proof (cases "cfl' = 0xFFFFFFFF ∧ qh c' = Suc (qh c) ∧ PI c' ?l (take (unat j') Ph') (drop (unat i') Ph')")
        case True
        then have pi': "PI c' ?l (take (unat j') Ph') []" using dP by simp
        have "fst (cst.wl c' ! ?x) = take (unat j') Ph'" using PI_exit(2)[OF pi'] .
        moreover have "¬ snd (cst.wl c' ! ?x)" using PI_exit(1)[OF pi'] xi nv' by (simp add: PO_def)
        ultimately show ?thesis by (metis (full_types) prod.collapse)
      next
        case False then show ?thesis using md by blast
      qed
      let ?cP = "c'⦇wl := (cst.wl c')[?x := (Ph', False)]⦈"
      have rP: "solver_rep t p ?cP" and xl': "?x < length (cst.wl c')" and wdt: "wdata t (swl p) = lsts"
        using pp' by (simp_all add: pphys_def)
      have xlP: "?x < length (cst.wl ?cP)" using xl' by simp
      let ?t2 = "heap_MsWatchList_C_map (lsts +⇩p ?l) (λ_. entries_C_update (MsWatcherVec_C.size_C_update (λ_. j'))
                   (heap_MsWatchList_C t (lsts +⇩p ?l))) t"
      have SW: "solver_rep ?t2 p (?cP⦇wl := (cst.wl ?cP)[?x := (take (unat j') Ph', False)]⦈) ∧
                sstep t p {} ?t2 ∧ wdata ?t2 (swl p) = lsts"
        using solver_rep_wl_size_write[OF rP xlP, of "λ_. j'"] ji ie lP xl' wdt xi(2) by simp
      have wu: "(cst.wl c')[?x := (take (unat j') Ph', False)] = cst.wl c'" using wlx by (metis list_update_id)
      have ce: "?cP⦇wl := (cst.wl ?cP)[?x := (take (unat j') Ph', False)]⦈ = c'"
        using wu by simp
      have r2: "solver_rep ?t2 p c'" and st2: "sstep t p {} ?t2" and wd2: "wdata ?t2 (swl p) = lsts"
        using SW unfolding ce by simp_all
      have post: "(cfl' = 0xFFFFFFFF ∧ PO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. CM c' cfl' qc)"
        using md dP PI_exit(1)[of c' ?l "take (unat j') Ph'"] by auto
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        subgoal using pphys_read(1)[OF pp'] xi(2) by simp
        subgoal by (rule solver_rep_valid[OF rP])
        subgoal using sstep_trans[OF st1 st2] by simp
        subgoal by (rule exI[of _ c']) (use r2 wdt pr' post in simp)
        done
    qed
    done
qed


section ‹The counters and the result (lines 221-226)›

text ‹The counter update of lines 224-225 and its exact C success condition
  (no ‹int64_t› overflow, line 221).›
definition pctr :: "64 word ⇒ cst ⇒ cst" where
  "pctr n c = c⦇ctr := (ctr c)⦇propagations := propagations (ctr c) + n,
                                simpDB_props := simpDB_props (ctr c) - int (unat n)⦈⦈"

definition pfin_ok :: "64 word ⇒ cst ⇒ bool" where
  "pfin_ok n c ⟷ unat n ≤ 9223372036854775807 ∧ - 9223372036854775808 + int (unat n) ≤ simpDB_props (ctr c)"

lemma pg_ctr_write:
  assumes rep: "solver_rep s p cs" and ae: "addr_eq x (heap_MsSolver_C s p)"
    and sc: "scalars_fields x (heap_MsReal_C s (spe p)) (cs⦇ctr := Kc⦈)"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. x) s) p (cs⦇ctr := Kc⦈) ∧ sstep s p X (heap_MsSolver_C_map p (λ_. x) s)"
proof -
  have r: "solver_rep (heap_MsSolver_C_map p (λ_. x) s) p (cs⦇ctr := Kc⦈) ∧ sfp (heap_MsSolver_C_map p (λ_. x) s) p = sfp s p"
    by (rule solver_rep_scalar_write[OF rep ae sc]) (use solver_rep_nv[OF rep] in simp_all)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by simp
qed

lemma pg_out_write:
  fixes out :: "32 word ptr" and b :: "32 word"
  assumes rep: "solver_rep u p cs'" and st: "sstep s p {} u" and l: "sloc s p (ptr_span out)"
    and v: "IS_VALID(32 word) s out"
  defines "t ≡ heap_w32_update (λh. h(out := b)) u"
  shows "IS_VALID(32 word) u out ∧ solver_rep t p cs' ∧ sstep s p (ptr_span out) t ∧ heap_w32 t out = b"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ {}) s u" using st by (auto simp: sstep_def)
  have dj: "ptr_span out ∩ (sfp s p ∪ B ∪ {}) = {}" using l b(1) by (auto simp: sloc_def sfresh_def)
  have vu: "IS_VALID(32 word) u out" using lframe_valid[OF b(2) dj] v by simp
  have ty: "∀x∈ptr_span out. heap_typing u x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have lu: "sloc u p (ptr_span out)" by (rule pg_sloc_step[OF sstep_mono[OF st] ty l]) simp
  have dju: "ptr_span out ∩ sfp u p = {}" using lu by (auto simp: sloc_def)
  have fr: "lframe (ptr_span out) u t" unfolding t_def by (rule lframe_heap_w32_upd0) simp
  have r: "solver_rep t p cs' ∧ sfp t p = sfp u p" by (rule solver_rep_frame[OF rep fr dju])
  have st2: "sstep u p (ptr_span out) t" by (rule sstepI[OF fr, where B="{}"]) (use r in ‹auto simp: sfresh_def›)
  show ?thesis using vu r sstep_trans[OF st st2] by (simp add: t_def)
qed

lemma pg_sint_np:
  fixes n :: "64 word"
  assumes "¬ 0x7FFFFFFFFFFFFFFF < n"
  shows "sint n = int (unat n)" "unat n ≤ 9223372036854775807"
proof -
  have u: "unat n ≤ 9223372036854775807" using assms by (simp add: word_less_nat_alt not_less)
  show "unat n ≤ 9223372036854775807" by (rule u)
  have m: "¬ msb n" using assms unfolding msb_big by (simp add: word_le_nat_alt word_less_nat_alt)
  have "sint n = uint n" by (rule sint_eq_uint[OF m])
  then show "sint n = int (unat n)" by (simp only: uint_nat)
qed

lemma pg_sint_ucast: "sint (UCAST(64 → 64 signed) n) = sint n"
  by (simp add: sint_uint uint_up_ucast)

lemma pg_sint_sub:
  fixes a b :: "64 signed word"
  assumes "- 9223372036854775808 ≤ sint a - sint b" "sint a - sint b ≤ 9223372036854775807"
  shows "sint (a - b) = sint a - sint b"
  using assms by (simp add: sint_word_ariths signed_take_bit_int_eq_self)

lemma pg_long_max: "LONG_MAX = 9223372036854775807"
  by (simp add: LONG_MAX_def)

lemma pg_fin_spec:
  assumes rep: "solver_rep t p c" and vc: "IS_VALID(32 word) t cf" and loc: "sloc t p (ptr_span cf)"
  shows "pg_fin p cf cfl np ∙ t ⦃λres t'. sstep t p (ptr_span cf) t' ∧
     (if pfin_ok np c then res = Exn 1 ∧ solver_rep t' p (pctr np c) ∧ heap_w32 t' cf = cfl
      else res = Exn 0 ∧ Dead t' p)⦄"
proof -
  have hs: "sint (simpDB_props_C (heap_MsSolver_C t p)) = simpDB_props (ctr c)"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  define x2 where "x2 = simpDB_props_C_update (λa. a - UCAST(64 → 64 signed) np)
                          (propagations_C_update (λa. a + np) (heap_MsSolver_C t p))"
  have eqs: "heap_MsSolver_C_map p (λ_. simpDB_props_C_update (λa. a - UCAST(64 → 64 signed) np)
                (heap_MsSolver_C (heap_MsSolver_C_map p (λ_. propagations_C_update (λa. a + np) (heap_MsSolver_C t p)) t) p)) t
            = heap_MsSolver_C_map p (λ_. x2) t"
    by (simp only: heap_MsSolver_C.read_write_same x2_def)
  have okc: "pfin_ok np c ⟷ ¬ 0x7FFFFFFFFFFFFFFF < np ∧
               ¬ sint (simpDB_props_C (heap_MsSolver_C t p)) < sint np - (LONG_MAX + 1)"
  proof (cases "0x7FFFFFFFFFFFFFFF < np")
    case True
    then have "¬ unat np ≤ 9223372036854775807" by (simp add: word_less_nat_alt)
    then show ?thesis using True by (simp add: pfin_ok_def)
  next
    case False
    note N = pg_sint_np[OF False]
    show ?thesis using False N hs by (simp add: pfin_ok_def pg_long_max not_less)
  qed
  have sd: "sint (simpDB_props_C x2) = simpDB_props (ctr c) - int (unat np)" if ok: "pfin_ok np c"
  proof -
    have F: "¬ 0x7FFFFFFFFFFFFFFF < np" using ok okc by simp
    note N = pg_sint_np[OF F]
    have r: "- 9223372036854775808 ≤ sint (simpDB_props_C (heap_MsSolver_C t p)) - sint (UCAST(64 → 64 signed) np)"
      "sint (simpDB_props_C (heap_MsSolver_C t p)) - sint (UCAST(64 → 64 signed) np) ≤ 9223372036854775807"
      using ok hs N sint_range_size[of "simpDB_props_C (heap_MsSolver_C t p)"]
      by (simp_all add: pfin_ok_def pg_sint_ucast word_size) (insert uint_ge_0[of np], linarith)
    show ?thesis using pg_sint_sub[OF r] hs N by (simp add: x2_def pg_sint_ucast)
  qed
  have W2: "solver_rep (heap_MsSolver_C_map p (λ_. x2) t) p (pctr np c) ∧ sstep t p {} (heap_MsSolver_C_map p (λ_. x2) t)"
    if ok: "pfin_ok np c"
    unfolding pctr_def
    by (rule pg_ctr_write[OF rep])
       (use solver_rep_scalars_heap[OF rep] sd[OF ok] in ‹simp_all add: addr_eq_def scalars_fields_def x2_def›)
  show ?thesis
    unfolding pg_fin_def
    supply bcp_solver_fail'_vcg[OF rep sstep_refl[of t p "ptr_span cf"], runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all only: eqs)
    subgoal using okc by simp
    subgoal using pg_sint_np[of np] by simp
    subgoal using sint_range_size[of np] by (simp add: word_size)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using okc by simp
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using hs pg_sint_np[of np] by (simp add: pg_long_max heap_MsSolver_C.read_write_same)
    subgoal using hs pg_sint_np[of np] sint_range_size[of "simpDB_props_C (heap_MsSolver_C t p)"]
      by (simp add: pg_long_max word_size heap_MsSolver_C.read_write_same) (insert uint_ge_0[of np], linarith)
    subgoal by (rule vc)
    using pg_out_write[OF W2[THEN conjunct1] W2[THEN conjunct2] loc vc, of cfl] okc by simp_all
qed


section ‹Abstract facts for the whole function›

lemma pg_prel_clean: "prel2 c (c⦇wl := W, dirties := D⦈)"
proof -
  have "AINV F0 (c⦇wl := W, dirties := D⦈) = AINV F0 c" for F0
    by (simp add: AINV_def α_def rootlen_def dl_def lv_def)
  moreover have "ASM (c⦇wl := W, dirties := D⦈) = ASM c" by (simp add: ASM_def lv_def dl_def)
  moreover have "DC (c⦇wl := W, dirties := D⦈) = DC c" by (rule DC_cong) simp_all
  ultimately show ?thesis by (simp add: prel2_def prel_def)
qed

lemma pg_prel2_clean_all: "solver_wf c ⟹ prel2 c (clean_all_eff c)"
  using clean_all_wf(5)[of c] pg_prel_clean by metis

lemma pctr_sel [simp]:
  "ok (pctr n c) = ok c" "failed (pctr n c) = failed c" "nv (pctr n c) = nv c" "ass (pctr n c) = ass c"
  "pol (pctr n c) = pol c" "dec (pctr n c) = dec c" "seen (pctr n c) = seen c" "lvl (pctr n c) = lvl c"
  "rsn (pctr n c) = rsn c" "act (pctr n c) = act c" "trail (pctr n c) = trail c" "tlim (pctr n c) = tlim c"
  "qh (pctr n c) = qh c" "tcap (pctr n c) = tcap c" "dirties (pctr n c) = dirties c" "cst.wl (pctr n c) = cst.wl c"
  "ar (pctr n c) = ar c" "cls (pctr n c) = cls c" "lrn (pctr n c) = lrn c" "hix (pctr n c) = hix c"
  "hp (pctr n c) = hp c" "hooks (pctr n c) = hooks c" "cfg (pctr n c) = cfg c" "asm (pctr n c) = asm c" "confl (pctr n c) = confl c"
  "dec_vars (ctr (pctr n c)) = dec_vars (ctr c)" "clauses_literals (ctr (pctr n c)) = clauses_literals (ctr c)"
  "learnts_literals (ctr (pctr n c)) = learnts_literals (ctr c)"
  by (simp_all add: pctr_def)

lemma pctr_db_refs [simp]: "db_refs (pctr n c) = db_refs c"
  by (simp add: db_refs_def)

lemma pctr_clits [simp]: "clits (pctr n c) r = clits c r"
  by (simp add: clits_def cl_def)

lemma pctr_clits_fun [simp]: "clits (pctr n c) = clits c"
  by (rule ext) simp

lemma pctr_m7: "solver_wf_m7 (pctr n c) = solver_wf_m7 c"
proof -
  have "W0 (pctr n c) = W0 c" by (rule W0_cong) simp_all
  moreover have "W1 (pctr n c) = W1 c" by (rule W1_cong) simp_all
  moreover have "W2 (pctr n c) = W2 c" by (rule W2_cong) simp_all
  moreover have "W3 (pctr n c) = W3 c" by (rule W3_cong) simp_all
  moreover have "W4 (pctr n c) = W4 c" by (rule W4_cong) simp_all
  moreover have "W5 (pctr n c) = W5 c" by (rule bcp_W5_cong) simp_all
  moreover have "W6 (pctr n c) = W6 c" by (rule bcp_W6_cong) simp_all
  moreover have "W8 (pctr n c) = W8 c" by (rule W8_cong) simp_all
  moreover have "W9 (pctr n c) = W9 c" by (rule bcp_W9_cong) simp_all
  moreover have "W10 (pctr n c) = W10 c" by (simp add: W10_def)
  moreover have "W11 (pctr n c) = W11 c" by (rule bcp_W11_cong) simp_all
  ultimately show ?thesis by (simp add: solver_wf_m7_def)
qed

lemma pctr_wl_inv: "wl_inv Q (pctr n c) = wl_inv Q c"
  by (rule wl_inv_cong) simp_all

lemma pctr_PO: "PO (pctr n c) = PO c"
  using pctr_m7 pctr_wl_inv by (simp add: PO_def)

lemma pctr_tlast [simp]: "tlast (pctr n c) = tlast c"
  by (simp add: tlast_def)

lemma pctr_CM: "CM (pctr n c) cr qc = CM c cr qc"
  using pctr_m7 pctr_wl_inv by (simp add: CM_def false_lit_def)

lemma pctr_prel: "prel c0 (pctr n c) = prel c0 c"
proof -
  have "AINV F0 (pctr n c) = AINV F0 c" for F0 by (simp add: AINV_def α_def rootlen_def dl_def lv_def)
  moreover have "ASM (pctr n c) = ASM c" by (simp add: ASM_def lv_def dl_def)
  moreover have "DC (pctr n c) = DC c" by (rule DC_cong) simp_all
  ultimately show ?thesis by (simp add: prel_def)
qed

text ‹The abstract result of ‹ms_solver_propagate› on success, for the
  start state ‹cs›, the end state ‹cs'› and the returned conflict ‹cr›: the
  loop ends in a state ‹c'› related to ‹cs› by ‹prel› (AINV, ASM, DC kept;
  ‹tlim›, ‹asm›, ‹confl›, ‹nv› and the counters unchanged) that is either
  a propagation fixpoint (‹PO›, ‹qh = |trail|›, ‹cr› undefined) or in conflict
  mode for ‹cr›; ‹cs'› is ‹c'› with the counter update of lines 224-225.›
definition pg_post :: "cst ⇒ cst ⇒ 32 word ⇒ bool" where
  "pg_post cs cs' cr ⟷ (∃c' n. prel2 cs c' ∧ pfin_ok n c' ∧ cs' = pctr n c' ∧
     ((cr = cref_undef ∧ PO c' ∧ qh c' = length (trail c')) ∨ (∃qc. CM c' cr qc)))"

lemma pg_postD:
  assumes "pg_post cs cs' cr"
  shows "prel cs cs'" "(cr = cref_undef ∧ PO cs' ∧ qh cs' = length (trail cs')) ∨ (∃qc. CM cs' cr qc)"
    "∃n. ctr cs' = (ctr cs)⦇propagations := propagations (ctr cs) + n,
                             simpDB_props := simpDB_props (ctr cs) - int (unat n)⦈"
  using assms unfolding pg_post_def prel2_def
  by (auto simp: pctr_prel pctr_PO pctr_CM) (auto simp: pctr_def)


section ‹The whole function›

lemma pg_cf_step:
  assumes st: "sstep s p {} t" and l: "sloc s p (ptr_span cf)" and v: "IS_VALID(32 word) s cf"
  shows "sloc t p (ptr_span cf) ∧ IS_VALID(32 word) t cf"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ {}) s t" using st by (auto simp: sstep_def)
  have dj: "ptr_span cf ∩ (sfp s p ∪ B ∪ {}) = {}" using l b(1) by (auto simp: sloc_def sfresh_def)
  have vu: "IS_VALID(32 word) t cf" using lframe_valid[OF b(2) dj] v by simp
  have ty: "∀x∈ptr_span cf. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "sloc t p (ptr_span cf)" by (rule pg_sloc_step[OF sstep_mono[OF st] ty l]) simp
  then show ?thesis using vu by simp
qed

lemma pg_outer_spec:
  assumes rep: "solver_rep t0 p c0" and wd: "wdata t0 (swl p) = lsts" and po: "PO c0" and pr: "prel2 cs c0"
  shows "whileLoop (λ(cfl, num_props) s. qhead_C (heap_MsSolver_C s p) < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C'']))))
            (pg_obody p lsts) (0xFFFFFFFF, 0) ∙ t0 ⦃λres t. sstep t0 p {} t ∧
     (∀cfl np. res = Result (cfl, np) ⟶ (∃c. solver_rep t p c ∧ prel2 cs c ∧
         ((cfl = 0xFFFFFFFF ∧ PO c ∧ qh c = length (trail c)) ∨ (∃qc. CM c cfl qc)))) ∧
     (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  define I where "I = (λ(res :: (8 word option, 32 word × 64 word) exception_or_result) t. sstep t0 p {} t ∧
      (∀cfl np. res = Result (cfl, np) ⟶ (∃c. solver_rep t p c ∧ wdata t (swl p) = lsts ∧ prel2 cs c ∧
         ((cfl = 0xFFFFFFFF ∧ PO c) ∨ (∃qc. CM c cfl qc)))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p))"
  define f where "f = (λ((cfl :: 32 word, np :: 64 word), t). if cfl = 0xFFFFFFFF
                         then Suc (nv cs - unat (qhead_C (heap_MsSolver_C t p))) else 0)"
  have nvp: "nv c = nv cs" if "prel2 cs c" for c using that by (simp add: prel2_def prel_def)
  have rd: "unat (qhead_C (heap_MsSolver_C t p)) = qh c ∧
            unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail c)"
    if "solver_rep t p c" for t c
    using solver_rep_scalars_heap[OF that] int.rep_len[OF solver_rep_ivec_rep[OF that, of ITrail, THEN conjunct1]]
    by (simp add: scalars_fields_def)
  have cmq: "qh c = length (trail c)" and cmu: "cr ≠ 0xFFFFFFFF" if "CM c cr qc" for c cr qc
    using CMD[OF that] W5_db_ref_ne_undef[OF solver_wf_m7D(6)[OF CMD(1)[OF that]] CMD(4)[OF that]]
    by (simp_all add: cref_undef_def)
  show ?thesis
    apply (rule runs_to_whileLoop_exn'[where I=I and R="measure f"])
    subgoal premises P for a t
    proof -
      obtain cfl np where a: "a = (cfl, np)" by (cases a)
      obtain c where rt: "solver_rep t p c" and wt: "wdata t (swl p) = lsts" and prc: "prel2 cs c"
        and md: "(cfl = 0xFFFFFFFF ∧ PO c) ∨ (∃qc. CM c cfl qc)" and st: "sstep t0 p {} t"
        using P(1) a unfolding I_def by blast
      have q: "qh c < length (trail c)" using P(2) a rd[OF rt] by (simp add: word_less_nat_alt)
      have cf: "cfl = 0xFFFFFFFF" and poc: "PO c" using md q cmq by auto
      have W1c: "W1 c" using poc by (simp add: PO_def solver_wf_m7_def)
      have tn: "length (trail c) ≤ nv c" by (rule wf_trail_le_nv[OF W1c])
      have fa: "f (a, t) = Suc (nv cs - qh c)" using a cf rd[OF rt] by (simp add: f_def)
      show ?thesis
        unfolding a cf
        apply (rule runs_to_weaken[OF pg_obody_spec[OF rt wt poc q prc]])
        subgoal premises Q for r t'
        proof -
          have st': "sstep t0 p {} t'" by (rule sstep_trans[OF st]) (use Q in simp)
          have Ir: "I r t'" unfolding I_def prod.case
          proof (intro conjI allI impI)
            show "sstep t0 p {} t'" by (rule st')
          next
            fix cfl' np' assume rb: "r = Result (cfl', np')"
            obtain c' where rt': "solver_rep t' p c'" and wt': "wdata t' (swl p) = lsts" and prc': "prel2 cs c'"
              and md': "(cfl' = 0xFFFFFFFF ∧ PO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. CM c' cfl' qc)"
              using Q rb by blast
            show "∃c. solver_rep t' p c ∧ wdata t' (swl p) = lsts ∧ prel2 cs c ∧
                    (cfl' = 0xFFFFFFFF ∧ PO c ∨ (∃qc. CM c cfl' qc))"
              by (rule exI[of _ c']) (use rt' wt' prc' md' in blast)
          next
            fix e assume "r = Exn e" then show "e = 0" "Dead t' p" using Q by simp_all
          qed
          have Rr: "((b, t'), ((0xFFFFFFFF, np), t)) ∈ measure f" if rb: "r = Result b" for b
          proof -
            obtain cfl' np' where b: "b = (cfl', np')" by (cases b)
            obtain c' where rt': "solver_rep t' p c'" and prc': "prel2 cs c'"
              and md': "(cfl' = 0xFFFFFFFF ∧ PO c' ∧ qh c' = Suc (qh c)) ∨ (∃qc. CM c' cfl' qc)"
              using Q rb b by blast
            have "f (b, t') < f ((0xFFFFFFFF, np), t)"
            proof (cases "cfl' = 0xFFFFFFFF ∧ PO c' ∧ qh c' = Suc (qh c)")
              case True
              then show ?thesis using fa rd[OF rt'] b q tn nvp[OF prc] a cf by (simp add: f_def)
            next
              case False
              then obtain qc where "CM c' cfl' qc" using md' by blast
              then show ?thesis using fa b cmu a cf by (simp add: f_def)
            qed
            then show ?thesis by simp
          qed
          show ?thesis by (intro conjI[OF Ir] allI impI) (erule Rr)
        qed
        done
    qed
    subgoal premises P for a t
    proof -
      obtain cfl np where a: "a = (cfl, np)" by (cases a)
      obtain c where rt: "solver_rep t p c" and prc: "prel2 cs c"
        and md: "(cfl = 0xFFFFFFFF ∧ PO c) ∨ (∃qc. CM c cfl qc)" and st: "sstep t0 p {} t"
        using P(1) a unfolding I_def by blast
      have q: "length (trail c) ≤ qh c" using P(2) a rd[OF rt] by (simp add: word_less_nat_alt)
      have "qh c ≤ length (trail c)" if "PO c"
        using that by (simp add: PO_def solver_wf_m7_def W3_def)
      then have "(cfl = 0xFFFFFFFF ∧ PO c ∧ qh c = length (trail c)) ∨ (∃qc. CM c cfl qc)" using md q by auto
      then show ?thesis using rt prc st a by auto
    qed
    subgoal premises P for e t using P unfolding I_def by simp
    subgoal by simp
    subgoal unfolding I_def using rep wd pr po by auto
    done
qed

lemma ms_solver_propagate'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ pg_post cs cs' (heap_w32 t cf))) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c0 = "clean_all_eff cs"
  have po0: "PO ?c0" by (rule PO_entry[OF wf okc])
  have pr0: "prel2 cs ?c0" by (rule pg_prel2_clean_all[OF wf])
  show ?thesis
    unfolding pg_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_wf[OF rep wf]])
    subgoal premises H for r t0
    proof -
      have r1: "r = Result 1" and rt0: "solver_rep t0 p ?c0" and st0: "sstep s p {} t0" using H by simp_all
      note CF = pg_cf_step[OF st0 loc vc]
      note OUT = pg_outer_spec[OF rt0 refl po0 pr0]
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule solver_rep_valid[OF rt0])
        apply (rule runs_to_weaken[OF OUT])
        apply (rule conjI)
         prefer 2
        subgoal for r t using sstep_trans[OF st0, of "{}" t] sstep_mono[of s p "{}" t "ptr_span cf"] by auto
        apply (intro allI impI)
        subgoal premises Q for r t v
        proof -
          obtain cfl np where v: "v = (cfl, np)" by (cases v)
          have st: "sstep s p {} t" by (rule sstep_trans[OF st0]) (use Q in simp)
          obtain c where rt: "solver_rep t p c" and prc: "prel2 cs c"
            and md: "(cfl = 0xFFFFFFFF ∧ PO c ∧ qh c = length (trail c)) ∨ (∃qc. CM c cfl qc)"
            using Q v by blast
          note CF2 = pg_cf_step[OF st loc vc]
          have pp: "pfin_ok np c ⟹ pg_post cs (pctr np c) cfl"
            unfolding pg_post_def by (intro exI[of _ c] exI[of _ np]) (use prc md in ‹simp add: cref_undef_def›)
          show ?thesis
            unfolding v prod.case
            apply (rule runs_to_weaken[OF pg_fin_spec[OF rt CF2[THEN conjunct2] CF2[THEN conjunct1]]])
            subgoal for r' t'
              using sstep_trans[OF st, of "ptr_span cf" t'] pp by (cases "pfin_ok np c") auto
            done
        qed
        done
    qed
    done
qed


section ‹Corollaries for Search_Steps and Input_Steps›

text ‹In the search loop (‹SL› of Search_Steps): either a propagation
  fixpoint satisfying ‹SL› again with the full watch invariant
  (‹srch_prop_exit›), or conflict mode with ‹PF› for the returned clause (the
  premises of ‹srch_conflict_root›/‹_unit›/‹_long›); failure is ‹Dead›.›
corollary ms_solver_propagate'_wf:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ tlim cs' = tlim cs ∧ nv cs' = nv cs ∧
         ((heap_w32 t cf = cref_undef ∧ SL F0 A cs' ∧ qh cs' = length (trail cs') ∧
           wl_inv (length (trail cs')) cs') ∨
          (∃qc. CM cs' (heap_w32 t cf) qc ∧ PF F0 A cs')))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have wf: "solver_wf cs" and okc: "ok cs" and pf: "PF F0 A cs" using sl by (simp_all add: SL_def PF_def)
  have PFk: "PF F0 A cs'" if "prel cs cs'" "ok cs'" for cs'
    using that pf by (simp add: PF_def prel_def)
  have K: "tlim cs' = tlim cs ∧ nv cs' = nv cs ∧
           ((cr = cref_undef ∧ SL F0 A cs' ∧ qh cs' = length (trail cs') ∧ wl_inv (length (trail cs')) cs') ∨
            (∃qc. CM cs' cr qc ∧ PF F0 A cs'))" if pp: "pg_post cs cs' cr" for cs' cr
  proof -
    note D = pg_postD[OF pp]
    have tn: "tlim cs' = tlim cs ∧ nv cs' = nv cs" using D(1) by (simp add: prel_def)
    show ?thesis
    proof (cases "cr = cref_undef ∧ PO cs' ∧ qh cs' = length (trail cs')")
      case True
      then have po: "PO cs'" and q: "qh cs' = length (trail cs')" by simp_all
      have pf': "PF F0 A cs'" using PFk[OF D(1)] po by (simp add: PO_def)
      show ?thesis using srch_prop_exit[OF po q pf'] True tn by simp
    next
      case False
      then obtain qc where cm: "CM cs' cr qc" using D(2) by blast
      show ?thesis using cm PFk[OF D(1) CMD(3)[OF cm]] tn by blast
    qed
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_propagate'_spec[OF rep wf okc loc vc]])
    using K by blast
qed

text ‹The same with the frame facts the search loop carries across
  propagation: hooks, configuration and trail limits unchanged, the trail
  only grows, and the counters change only in ‹propagations› and
  ‹simpDB_props›.›
corollary ms_solver_propagate'_srch:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ tlim cs' = tlim cs ∧ nv cs' = nv cs ∧
         hooks cs' = hooks cs ∧ cfg cs' = cfg cs ∧ length (trail cs) ≤ length (trail cs') ∧
         (∃n. ctr cs' = (ctr cs)⦇propagations := propagations (ctr cs) + n,
                                 simpDB_props := simpDB_props (ctr cs) - int (unat n)⦈) ∧
         ((heap_w32 t cf = cref_undef ∧ SL F0 A cs' ∧ qh cs' = length (trail cs') ∧
           wl_inv (length (trail cs')) cs') ∨
          (∃qc. CM cs' (heap_w32 t cf) qc ∧ PF F0 A cs')))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have wf: "solver_wf cs" and okc: "ok cs" and pf: "PF F0 A cs" using sl by (simp_all add: SL_def PF_def)
  have PFk: "PF F0 A cs'" if "prel cs cs'" "ok cs'" for cs'
    using that pf by (simp add: PF_def prel_def)
  have K: "tlim cs' = tlim cs ∧ nv cs' = nv cs ∧
           hooks cs' = hooks cs ∧ cfg cs' = cfg cs ∧ length (trail cs) ≤ length (trail cs') ∧
           (∃n. ctr cs' = (ctr cs)⦇propagations := propagations (ctr cs) + n,
                                   simpDB_props := simpDB_props (ctr cs) - int (unat n)⦈) ∧
           ((cr = cref_undef ∧ SL F0 A cs' ∧ qh cs' = length (trail cs') ∧ wl_inv (length (trail cs')) cs') ∨
            (∃qc. CM cs' cr qc ∧ PF F0 A cs'))" if pp: "pg_post cs cs' cr" for cs' cr
  proof -
    note D = pg_postD[OF pp]
    have tn: "tlim cs' = tlim cs ∧ nv cs' = nv cs ∧ hooks cs' = hooks cs ∧ cfg cs' = cfg cs ∧
              length (trail cs) ≤ length (trail cs')" using D(1) by (simp add: prel_def)
    show ?thesis
    proof (cases "cr = cref_undef ∧ PO cs' ∧ qh cs' = length (trail cs')")
      case True
      then have po: "PO cs'" and q: "qh cs' = length (trail cs')" by simp_all
      have pf': "PF F0 A cs'" using PFk[OF D(1)] po by (simp add: PO_def)
      show ?thesis using srch_prop_exit[OF po q pf'] True tn D(3) by simp
    next
      case False
      then obtain qc where cm: "CM cs' cr qc" using D(2) by blast
      show ?thesis using cm PFk[OF D(1) CMD(3)[OF cm]] tn D(3) by blast
    qed
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_propagate'_spec[OF rep wf okc loc vc]])
    using K by blast
qed

text ‹The relation discharging the hypothesis ‹inp_prop_ok› of Input_Steps.›
definition pg_rel :: "cst ⇒ cst ⇒ bool" where
  "pg_rel c c' ⟷ (∃cr. pg_post c c' cr)"

theorem pg_rel_inp_prop_ok: "inp_prop_ok pg_rel"
  unfolding inp_prop_ok_def
proof (intro allI impI)
  fix c c' assume "pg_rel c c'"
  then obtain cr where pp: "pg_post c c' cr" by (auto simp: pg_rel_def)
  note D = pg_postD[OF pp]
  show "(∀F0. AINV F0 c ⟶ AINV F0 c') ∧ (ASM c ⟶ ASM c') ∧ (DC c ⟶ DC c') ∧
        tlim c' = tlim c ∧ asm c' = asm c ∧ confl c' = confl c ∧
        ((PO c' ∧ qh c' = length (trail c')) ∨ (∃cr qc. CM c' cr qc))"
    using D(1,2) by (auto simp: prel_def)
qed

corollary ms_solver_propagate'_inp:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ pg_rel cs cs')) ∨ (r = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_propagate'_spec[OF assms]]) (auto simp: pg_rel_def)

end
