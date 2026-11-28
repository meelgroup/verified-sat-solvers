(* Layer 3 (continued): C-level specification of ms_solver_propagate
   (c/minisat_bcp.c), part 2: the search for a new watch (pg_kloop), the
   tail after it (pg_after), one inner-loop body (pg_body) and iteration (pg_iter). *)
theory Propagate2
  imports Propagate
begin

section ‹The search for a new watch (lines 193-210)›

lemma pg_kloop_spec:
  fixes vp :: "MsLbool_C ptr"
  assumes pp: "pphys u2 p lsts E x c2 Ph" and m7: "solver_wf_m7 c2" and rdb: "r ∈ db_refs c2"
    and l1: "clits c2 r ! 1 = lit_neg l" and lp: "lit_of lp = l" and xl: "x = nat l"
    and cl: "clause = cpt u2 (sar p) (ar c2) r"
    and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u2 (lits_of clause))"
    and fl: "flit = lit_neg l" and wt: "watcher = wenc (r, clits c2 r ! 0)"
    and vv: "IS_VALID(MsLbool_C) u2 vp" and loc: "sloc u2 p (ptr_span vp)"
  shows "pg_kloop p lsts lp literals clause flit watcher vp ∙ u2 ⦃λres t.
     sstep u2 p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs') ∧
     ((res = Result 0 ∧ pphys t p lsts E x c2 Ph ∧ heap_typing t = heap_typing u2 ∧
         (∀k. 2 ≤ k ∧ k < length (clits c2 r) ⟶ lit_neg (clits c2 r ! k) ∈ set (trail c2))) ∨
      (res = Result 1 ∧ (∃k. 2 ≤ k ∧ k < length (clits c2 r) ∧ lit_neg (clits c2 r ! k) ∉ set (trail c2) ∧
          nat (lit_neg (clits c2 r ! k)) ≠ x ∧
          pphys t p lsts E x ((set_lits c2 r ((clits c2 r)[1 := clits c2 r ! k, k := clits c2 r ! 1]))⦇wl :=
             wl_push (nat (lit_neg (clits c2 r ! k))) (r, clits c2 r ! 0) (cst.wl c2)⦈) Ph)) ∨
      (res = Exn 0 ∧ Dead t p))⦄"
proof -
  let ?L = "clits c2 r" and ?c2P = "c2⦇wl := (cst.wl c2)[x := (Ph, False)]⦈"
  have rep2: "solver_rep u2 p ?c2P" and x2: "x < length (cst.wl c2)" and wd: "wdata u2 (swl p) = lsts"
    using pp by (simp_all add: pphys_def)
  note W = solver_wf_m7D[OF m7]
  have aw: "arena_wf (ar ?c2P)" using W(6) by (simp add: W5_def)
  have arr: "r ∈ arefs (ar ?c2P)" using W5_alive[OF W(6) rdb] by (simp add: alive_def)
  have len2: "2 ≤ length ?L" by (rule W5_clause(1)[OF W(6) rdb])
  have vls: "∀l∈set ?L. valid_lit (nv c2) l" by (rule W5_clause(3)[OF W(6) rdb])
  have nf: "¬ failed ?c2P" using W(1) by (simp add: W0_def)
  have lwl: "length (cst.wl c2) = 2 * nv c2" using W(1) by (simp add: W0_def)
  have clP: "clits ?c2P r = ?L" by (simp add: clits_def cl_def)
  have cl': "cpt u2 (sar p) (ar ?c2P) r = clause" using cl by simp
  note LR = pg_lits_read[OF rep2 aw arr, unfolded cl' clP]
  have dj: "ptr_span vp ∩ sfp u2 p = {}" using loc by (auto simp: sloc_def)
  define St where "St v = heap_MsLbool_C_update (λh. h(vp := v)) u2" for v
  have lfr: "lframe (ptr_span vp) u2 (St v)" for v
    unfolding St_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have stv: "solver_rep (St v) p ?c2P ∧ heap_typing (St v) = heap_typing u2 ∧ sstep u2 p (ptr_span vp) (St v)" for v
    unfolding St_def by (rule lbool_cell_write[OF rep2 dj])
  have ppv: "pphys (St v) p lsts E x c2 Ph" for v by (rule pphys_frame[OF pp lfr dj])
  have St0: "St (heap_MsLbool_C u2 vp) = u2" unfolding St_def by (simp cong: lifted_globals.fold_congs)
  have Stw: "heap_w32 (St v) = heap_w32 u2" "heap_MsIntVec_C (St v) = heap_MsIntVec_C u2"
    "heap_MsLbool_C (St v) vp = v" "heap_MsLbool_C_update (λh. h(vp := v')) (St v) = St v'" for v v'
    by (simp_all add: St_def)
  define I where "I = (λres t.
     (∀k mv. res = Result (k, mv) ⟶ mv = (0::8 word) ∧ 2 ≤ unat (k::64 word) ∧ unat k ≤ length ?L ∧
         (∀k'. 2 ≤ k' ∧ k' < unat k ⟶ lit_neg (?L ! k') ∈ set (trail c2)) ∧ (∃v. t = St v)) ∧
     (∀e. res = Exn (Inl e) ⟶ e = (0::8 word) ∧ Dead t p ∧ sstep u2 p (ptr_span vp) t ∧
         (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs')) ∧
     (∀v. res = Exn (Inr v) ⟶ v = (1::8 word) ∧ sstep u2 p (ptr_span vp) t ∧
         (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs') ∧
         (∃k. 2 ≤ k ∧ k < length ?L ∧ lit_neg (?L ! k) ∉ set (trail c2) ∧ nat (lit_neg (?L ! k)) ≠ x ∧
            pphys t p lsts E x ((set_lits c2 r (?L[1 := ?L ! k, k := ?L ! 1]))⦇wl :=
               wl_push (nat (lit_neg (?L ! k))) (r, ?L ! 0) (cst.wl c2)⦈) Ph)))"
  show ?thesis
    unfolding pg_kloop_def
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ((k, mv), t). length ?L - unat k)"])
    subgoal premises P for a t
    proof -
      obtain k mv where a: "a = (k, mv)" by (cases a)
      obtain v where t: "t = St v" and mv: "mv = 0" and k2: "2 ≤ unat k" and kl: "unat k ≤ length ?L"
        and kf: "∀k'. 2 ≤ k' ∧ k' < unat k ⟶ lit_neg (?L ! k') ∈ set (trail c2)"
        using P(1) a unfolding I_def by auto
      have klt: "unat k < length ?L" using P(2) a t LR(4) Stw by (simp add: lits_heap word_less_nat_alt)
      let ?lk = "?L ! unat k"
      have qk: "IS_VALID(32 word) u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))"
        "sint (heap_w32 u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))) = ?lk"
        using LR(5)[OF klt] li unfolding uint_nat by simp_all
      have vk: "valid_lit (nv c2) ?lk" using vls klt by simp
      have nvb: "nv c2 < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
      have rk: "- 2147483648 ≤ ?lk" "?lk ≤ 2147483647" using valid_lit_idx[OF vk] vk nvb by (auto simp: valid_lit_def)
      have lf: "lit_of (ms_lit_from_int' ?lk) = ?lk" using ms_lit_from_int'_spec[OF rk] .
      let ?v' = "MsLbool_C (lit_value (ass c2) ?lk)"
      have vvs: "IS_VALID(MsLbool_C) (St v) vp" using vv stv[of v] by simp
      have V: "ms_solver_value' p (ms_lit_from_int' ?lk) vp ∙ (St v) ⦃λr t. r = Result 1 ∧ t = St ?v'⦄"
        using pg_value[OF stv[THEN conjunct1] nf _ vvs, of "ms_lit_from_int' ?lk"] vk lf Stw(4) by simp
      have qkw: "heap_w32 u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)) = word_of_int ?lk"
        using LR(6)[OF klt] li unfolding uint_nat by simp
      have k1: "1 < length ?L" using len2 by simp
      have q1v: "IS_VALID(32 word) u2 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))"
        using LR(5)[OF k1] li by simp
      have qne: "PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) ≠ PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)"
        using LR(7)[OF k1 klt] k2 li unfolding uint_nat by simp
      let ?S1 = "St ?v'"
      have repS1: "solver_rep ?S1 p ?c2P" and tyS1: "heap_typing ?S1 = heap_typing u2" and stS1: "sstep u2 p (ptr_span vp) ?S1"
        using stv[of ?v'] by simp_all
      define L1 where "L1 = ?L[1 := ?lk]"
      define L2 where "L2 = L1[unat k := lit_neg l]"
      define T1 where "T1 = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) := word_of_int ?lk)) ?S1"
      define T2 where "T2 = heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k) := word_of_int (lit_neg l))) T1"
      note W1 = solver_rep_lit_write[OF repS1 aw arr, unfolded clP, OF k1 rk]
      have R1: "solver_rep T1 p (set_lits ?c2P r L1) ∧ sstep ?S1 p {} T1 ∧ wdata T1 (swl p) = wdata ?S1 (swl p) ∧
                heap_MsWatcherVec_C T1 = heap_MsWatcherVec_C ?S1 ∧ heap_MsIntVec_C T1 = heap_MsIntVec_C ?S1 ∧
                heap_typing T1 = heap_typing ?S1"
        using W1 cl' li Stw(2) unfolding T1_def L1_def by (simp add: St_def)
      have aw1: "arena_wf (ar (set_lits ?c2P r L1))"
        by (rule arena_wf_set_lits[OF aw arr]) (use W(6) in ‹simp_all add: W5_def L1_def clP›)
      have arr1: "r ∈ arefs (ar (set_lits ?c2P r L1))" using set_lits_props(1)[OF aw arr] arr by simp
      have cl1: "clits (set_lits ?c2P r L1) r = L1" using set_lits_props(3)[OF aw arr arr] by simp
      have kk: "unat k < length L1" using klt by (simp add: L1_def)
      have v1: "valid_lit (nv c2) (?L ! 1)" using vls k1 by simp
      have rl: "- 2147483648 ≤ lit_neg l" "lit_neg l ≤ 2147483647"
        unfolding l1[symmetric] using valid_lit_idx[OF v1] v1 nvb by (auto simp: valid_lit_def)
      have cT1: "cpt T1 (sar p) A r' = cpt u2 (sar p) A r'" for A r' by (simp add: T1_def St_def)
      have hI1: "heap_MsIntVec_C T1 = heap_MsIntVec_C u2" using R1 Stw(2) by simp
      note W2 = solver_rep_lit_write[OF R1[THEN conjunct1] aw1 arr1, unfolded cl1, OF kk rl]
      have R2: "solver_rep T2 p (set_lits ?c2P r L2) ∧ sstep T1 p {} T2 ∧ wdata T2 (swl p) = wdata T1 (swl p) ∧
                heap_MsWatcherVec_C T2 = heap_MsWatcherVec_C T1 ∧ heap_MsIntVec_C T2 = heap_MsIntVec_C T1 ∧
                heap_typing T2 = heap_typing T1"
        using W2[unfolded cpt_set_lits cT1 cl' hI1 li[symmetric] uint_nat[symmetric] T2_def[symmetric]
                     set_lits_twice L2_def[symmetric]] R1 Stw(2) by simp
      have hk: "heap_w32 ?S1 (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)) = word_of_int ?lk"
        using qkw by (simp add: St_def)
      have Sm: "heap_w32_update ((λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k) :=
                   UCAST(32 signed → 32) (word_of_int flit))) ∘
                (λa. a(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) :=
                   a (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))))) ?S1 = T2"
        using hk unfolding T2_def T1_def by (simp add: ucast_woi fl cong: lifted_globals.fold_congs)
      have tyT2: "heap_typing T2 = heap_typing u2" using R1 R2 tyS1 by simp
      have stT2: "sstep u2 p (ptr_span vp) T2 ∧ (∀a∈ptr_span vp. heap_typing T2 a = heap_typing u2 a)"
        using lstep_trans[OF stS1 _ bcp_sstep_trans[OF R1[THEN conjunct2, THEN conjunct1] R2[THEN conjunct2, THEN conjunct1]] loc]
          tyS1 by simp
      have repT2: "solver_rep T2 p ((set_lits c2 r L2)⦇wl := (cst.wl (set_lits c2 r L2))[x := (Ph, False)]⦈)"
        using R2 by (simp add: set_lits_wl)
      have wdT2: "wdata T2 (swl p) = lsts" using R1 R2 wd by (simp add: St_def wdata_ptr)
      have eT2: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C T2 (entp lsts x)) = E"
        using R1 R2 pp by (simp add: St_def pphys_def)
      have ppT2: "pphys T2 p lsts E x (set_lits c2 r L2) Ph" unfolding pphys_def using repT2 wdT2 eT2 x2 by simp
      let ?y = "lit_neg ?lk"
      have vy: "valid_lit (nv c2) ?y" using vk by simp
      have yidx: "nat ?y < 2 * nv c2" "int (nat ?y) = ?y" using valid_lit_neg_idx[OF vk] by simp_all
      have y0: "0 ≤ ?y" "?y < 2147483648" using yidx nvb by linarith+
      have y0': "?y < 2 ^ 31" using y0(2) by simp
      have lwl2: "length (cst.wl (set_lits c2 r L2)) = 2 * nv c2" using lwl by simp
      have rng: "¬ (MsWatchListVec_C.size_C (watches_C (heap_MsSolver_C T2 p)) ≤ SCAST(32 signed → 64) (word_of_int ?y))"
        using wl_range_test[OF repT2 y0(1) y0'] yidx lwl2 unfolding wlv_solver by simp
      have vT2: "IS_VALID(MsSolver_C) T2 p" by (rule solver_rep_valid[OF repT2])
      have FAIL: "solver_fail' p ∙ T2 ⦃λr u. sstep u2 p (ptr_span vp) u ∧ (∀a∈ptr_span vp. heap_typing u a = heap_typing u2 a) ∧
                    (∃cs'. solver_rep u p cs') ∧ r = Result 0 ∧ Dead u p⦄"
        by (rule fail_local[OF repT2 stT2[THEN conjunct1] stT2[THEN conjunct2] loc]) simp
      have eqv: "ms_lbool_equal' (heap_MsLbool_C (St ?v') vp) (MsLbool_C 1) = (if lit_neg ?lk ∈ set (trail c2) then 1 else 0)"
        using L_VAL(2)[OF W(1) W(2) vk] by (simp add: Stw(3) ms_lbool_equal'_spec false_lit_def)
      have hS: "sint (heap_w32 (St w) (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))) = ?lk" for w
        using qk(2) by (simp add: Stw(1))
      have ks: "unat (k + 1) = Suc (unat k)"
        using pg_unat_suc[of k "MsIntVec_C.size_C (heap_MsIntVec_C u2 (lits_of clause))"] klt LR(4) cl' by simp
      have L2e: "L2 = ?L[Suc 0 := ?lk, unat k := ?L ! Suc 0]" using l1 by (simp add: L2_def L1_def)
      have yxg: "?y ≠ l ⟹ nat ?y ≠ x"
      proof -
        assume ny: "?y ≠ l"
        have vl: "valid_lit (nv c2) l" using v1 l1 by (metis valid_lit_neg)
        show ?thesis using ny yidx(2) valid_lit_idx(2)[OF vl] xl by metis
      qed
      have Pre: "?y ≠ l ⟹
          IS_VALID(MsWatchList_C) T2 (lsts +⇩p ?y) ∧
          (ms_watcher_vec_push' (PTR(MsWatcherVec_C) &(lsts +⇩p ?y→[''entries_C''])) watcher ∙ T2 ⦃λres t.
            (res = Result 1 ∧ pphys t p lsts E x ((set_lits c2 r L2)⦇wl := wl_push (nat ?y) (r, ?L ! 0) (cst.wl (set_lits c2 r L2))⦈) Ph ∧
               sstep u2 p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u2 a) ∧ (∃cs'. solver_rep t p cs')) ∨
            (res = Result 0 ∧ t = T2)⦄)"
      proof -
        assume ny: "?y ≠ l"
        have yx: "nat ?y ≠ x" by (rule yxg[OF ny])
        have yl: "nat ?y < length (cst.wl (set_lits c2 r L2))" using yidx lwl2 by simp
        have v0: "valid_lit (nv c2) (?L ! 0)" using bspec[OF vls nth_mem[of 0 ?L]] len2 by fastforce
        have w0: "wrange [(r, ?L ! 0)]" using valid_lit_idx[OF v0] v0 nvb by (auto simp: valid_lit_def wrange_def)
        note PU = pphys_push[OF ppT2 yl yx w0, unfolded yidx(2) wt[symmetric]]
        have v: "IS_VALID(MsWatchList_C) T2 (lsts +⇩p ?y)"
          using wl_read(1)[OF repT2, of "nat ?y"] yl wdT2 yidx(2) by simp
        show ?thesis
          apply (rule conjI[OF v])
          apply (rule runs_to_weaken[OF PU])
          subgoal for res t
            using lstep_trans[OF stT2[THEN conjunct1] stT2[THEN conjunct2] _ loc, of t] by (auto simp: pphys_def)
          done
      qed
      show ?thesis
        unfolding a t prod.case
        apply runs_to_vcg
        subgoal using qk(1) stv[of v] by simp
        apply (simp only: Stw(1) qk(2))
        apply (rule runs_to_weaken[OF V])
        apply (erule conjE)
        apply hypsubst
        apply simp
        apply runs_to_vcg
        apply (all ‹(solves ‹rule notE[OF qne], assumption›)?›)
        apply (simp_all only: hS xor1_lit_neg Sm eqv)
        subgoal using vv stv[of ?v'] by simp
        subgoal using q1v stv[of ?v'] by simp
        subgoal using q1v stv[of ?v'] by simp
        subgoal by (rule solver_rep_valid[OF repS1])
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule solver_rep_valid[OF repS1])
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal by (rule runs_to_weaken[OF FAIL]) (simp add: I_def)
        subgoal premises H using Pre[OF H(3)[unfolded lp]] tyT2 stv[of ?v'] by simp
        subgoal premises H
          apply (rule runs_to_weaken[OF Pre[THEN conjunct2, OF H(3)[unfolded lp]]])
          apply (elim disjE conjE)
          apply (simp_all add: I_def)
          subgoal
            apply (rule exI[of _ "unat k"])
            using H(1) yxg[OF H(3)[unfolded lp]] k2 klt by (simp add: L2e split: if_splits)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF FAIL])
          apply simp
          done
        subgoal using LR(1) cl' stv[of ?v'] by simp
        subgoal premises H
        proof -
          have tr: "lit_neg ?lk ∈ set (trail c2)" using H(1) by (simp split: if_splits)
          have "∀k'. 2 ≤ k' ∧ k' < Suc (unat k) ⟶ lit_neg (?L ! k') ∈ set (trail c2)"
            using kf tr less_Suc_eq by auto
          then show ?thesis unfolding I_def using mv k2 klt ks by auto
        qed
        subgoal using ks klt by simp
        done
    qed
    subgoal premises P for a t
    proof -
      obtain k mv where a: "a = (k, mv)" by (cases a)
      obtain v where t: "t = St v" and mv: "mv = 0" and kl: "unat k ≤ length ?L"
        and kf: "∀k'. 2 ≤ k' ∧ k' < unat k ⟶ lit_neg (?L ! k') ∈ set (trail c2)"
        using P(1) a unfolding I_def by auto
      have kge: "length ?L ≤ unat k" using P(2) a t LR(4) Stw by (simp add: lits_heap word_less_nat_alt)
      have all: "∀k'. 2 ≤ k' ∧ k' < length ?L ⟶ lit_neg (?L ! k') ∈ set (trail c2)" using kf kge by auto
      show ?thesis using stv[of v] ppv[of v] all unfolding a t mv by auto
    qed
    subgoal premises P for e t
      using P by (cases e) (auto simp: I_def)
    subgoal by simp
    subgoal using len2 St0[symmetric] by (auto simp: I_def)
    done
qed

section ‹‹ms_solver_unchecked_enqueue› keeps the cached watch-list pointers›

text ‹A copy of ‹lbool_stack_wrapY› (BCP3.thy, not imported here) with the
  root validity needed by ‹guard_with_fresh_stack_ptr› (as ‹w64_stack_wrapY› of BCP2.thy).›
lemma pg_lbool_wrap:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLbool_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_MsLbool_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using lbool_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule lbool_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    moreover have "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
    ultimately show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ sstep s p Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

lemma pg_uenq_wr_frame:
  "uenq_wr p l r ∙ t ?⦃λres u. heap_MsWatcherVec_C u = heap_MsWatcherVec_C t ∧
      heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C t (swl p)⦄"
  unfolding uenq_wr_def
  apply runs_to_vcg
  apply (simp only: wlv_solver heap_MsSolver_C.read_write_same)
  apply simp
  done


lemma pg_uenq_wr_spec:
  assumes rep: "solver_rep t p cs" and nn: "0 ≤ lit_of l" and vl: "lit_var (lit_of l) < nv cs"
    and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and tc: "length (trail cs) < tcap cs" and d: "dl cs < 2^31"
  shows "uenq_wr p l r ∙ t ⦃λres u. (res = Result 1 ∧ solver_rep u p (enq cs (lit_of l) r) ∧ sstep t p {} u) ∧
           (heap_MsWatcherVec_C u = heap_MsWatcherVec_C t ∧ heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C t (swl p))⦄"
  by (rule runs_to_of_runs_to_partial_runs_to'[OF uenq_wr_spec[OF assms]
        runs_to_partial_conj[OF runs_to_partial_of_runs_to[OF uenq_wr_spec[OF assms]] pg_uenq_wr_frame]])

text ‹‹ms_solver_unchecked_enqueue'_spec› (Assign2.thy) with a frame for a
  watcher vector ‹q› of the solver footprint and the watch-list vector.›
lemma pg_uenq_spec:
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and aw: "arena_wf (ar cs)" and d: "dl cs < 2^31" and q: "ptr_span q ⊆ sfp s p"
  shows "ms_solver_unchecked_enqueue' p l r ∙ s ⦃λres t. sstep s p {} t ∧
     (if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r) ∧
         heap_MsWatcherVec_C t q = heap_MsWatcherVec_C s q ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)
      else res = Result 0 ∧ Dead t p)⦄"
proof -
  let ?R = "λres t. if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r) ∧
         heap_MsWatcherVec_C t q = heap_MsWatcherVec_C s q ∧ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)
                     else res = Result 0 ∧ Dead t p"
  have sw: "ptr_span (swl p) ⊆ sfp s p" using span_sfp[of p s] pg_swl_span[of p] by blast
  show ?thesis
    unfolding uenq_fold
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises A for d ptr vs
    proof -
      have dj0: "ptr_span ptr ∩ sfp s p = {}"
        using solver_rep_stack_disj[OF rep] stack_alloc_facts(2)[OF A(1)] by blast
      have Rst: "?R res t'" if "?R res t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t t'"
        for res :: "(unit, 8 word) exception_or_result" and t t'
      proof -
        have "heap_MsWatcherVec_C t' q = heap_MsWatcherVec_C t q"
          by (rule heap_MsWatcherVec_C_lframe'[OF that(3)]) (use q dj0 in blast)
        moreover have "heap_MsWatchListVec_C t' (swl p) = heap_MsWatchListVec_C t (swl p)"
          by (rule heap_MsWatchListVec_C_lframe[OF that(3)]) (use sw dj0 in blast)
        ultimately show ?thesis
          using that solver_rep_frame[of t p _ "ptr_span ptr" t'] Dead_frame[of t p "ptr_span ptr" t']
          by (auto split: if_splits)
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF pg_lbool_wrap[OF rep A(1), where R="?R" and Y="{}"]])
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" by (rule P)
          have v1: "IS_VALID(MsLbool_C) s1 ptr" by (rule P)
          have loc: "sloc s1 p (ptr_span ptr)" by (rule P)
          have fr1: "lframe (ptr_span ptr) s s1" by (rule P)
          have dj1: "ptr_span ptr ∩ sfp s1 p = {}" using loc by (auto simp: sloc_def)
          have F1: "heap_MsWatcherVec_C s1 q = heap_MsWatcherVec_C s q"
            by (rule heap_MsWatcherVec_C_lframe'[OF fr1]) (use q dj0 in blast)
          have F2: "heap_MsWatchListVec_C s1 (swl p) = heap_MsWatchListVec_C s (swl p)"
            by (rule heap_MsWatchListVec_C_lframe[OF fr1]) (use sw dj0 in blast)
          have out: "¬ failed cs ⟹ 0 ≤ lit_of l ⟹ lit_var (lit_of l) < nv cs ⟹ IS_VALID(MsLbool_C) s1 ptr"
            using v1 by simp
          note val = ms_solver_value'_spec[OF r1 out]
          show ?thesis
          proof (cases "failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l)")
            case True
            have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
              by (rule runs_to_weaken[OF val]) (use True in ‹auto split: if_splits›)
            have nok: "¬ uenq_ok cs l r" using True by (auto simp: uenq_ok_def)
            show ?thesis
              supply runs_to_weaken[OF vs, runs_to_vcg]
              apply runs_to_vcg
              apply simp_all
              apply (rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])
              using nok by simp_all
          next
            case False
            let ?v0 = "lit_value (ass cs) (lit_of l)"
            let ?s2 = "heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) s1"
            have nn: "0 ≤ lit_of l" "¬ failed cs" "lit_var (lit_of l) < nv cs" using False by auto
            have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 1 ∧ t = ?s2⦄"
              by (rule runs_to_weaken[OF val]) (use nn in ‹auto split: if_splits›)
            note w = lbool_cell_write[OF r1 dj1, of "MsLbool_C ?v0"]
            have r2: "solver_rep ?s2 p cs" and st2: "sstep s1 p (ptr_span ptr) ?s2"
              and ty2: "∀x∈ptr_span ptr. heap_typing ?s2 x = heap_typing s1 x" using w by simp_all
            have F3: "heap_MsWatcherVec_C ?s2 = heap_MsWatcherVec_C s1" "heap_MsWatchListVec_C ?s2 (swl p) = heap_MsWatchListVec_C s1 (swl p)"
              by simp_all
            have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s1 (ivp p ITrail))) = length (trail cs)"
              using int.rep_len[OF solver_rep_ivec_rep[OF r1, of ITrail, THEN conjunct1]] by simp
            have tcp: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s1 (ivp p ITrail))) = tcap cs"
              by (rule solver_rep_tcap[OF r1])
            have cap: "(MsIntVec_C.capacity_C (heap_MsIntVec_C s1 (ivp p ITrail)) ≤
                        MsIntVec_C.size_C (heap_MsIntVec_C s1 (ivp p ITrail))) ⟷ tcap cs ≤ length (trail cs)"
              using tl tcp by (simp add: word_le_nat_alt)
            note cap' = cap[unfolded ivname.simps]
            have ag: "ms_arena_get_const' (sar p) r ?s2 =
                        Some (if r ∈ arefs (ar cs) then cpt ?s2 (sar p) (ar cs) r else NULL)"
              by (rule ms_arena_get_const'_spec[OF solver_rep_arena[OF r2] aw])
            have cn: "r ∈ arefs (ar cs) ⟹ cpt ?s2 (sar p) (ar cs) r ≠ NULL" by (rule solver_cpt_nn[OF r2 aw])
            obtain c where ag': "ms_arena_get_const' (sar p) r ?s2 = Some c" and cnl: "(c = NULL) = (r ∉ arefs (ar cs))"
              using ag cn by (cases "r ∈ arefs (ar cs)") auto
            have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 2) = (if lbool_eq ?v0 2 then 1 else 0)"
              by (simp add: ms_lbool_equal'_spec)
            show ?thesis
              supply runs_to_weaken[OF vs, runs_to_vcg]
              apply runs_to_vcg
              using solver_rep_valid[OF r1] apply (simp_all add: cap' ag' cnl eqv)
              apply (all ‹(rule exI[of _ c], simp add: cnl, (intro conjI impI)?)?›)
              apply (all ‹(rule runs_to_weaken[OF fail_local[OF r2 st2 ty2 loc, where R="λr u. r = Result 0 ∧ Dead u p"]])?›)
              apply (all ‹(rule runs_to_weaken[OF pg_uenq_wr_spec[OF r2 nn(1) nn(3) lr ll _ d]])?›)
              using lstep_trans[OF st2 ty2 _ loc] nn F1 F2 F3 by (auto simp: uenq_ok_def cref_undef_def cap')
          qed
        qed
        subgoal by (erule (2) Rst)
        subgoal by (simp split: if_splits)
        done
    qed
    done
qed


section ‹The relation kept by propagation, with the counters›

text ‹‹prel› with the counter record unchanged (only the final lines 221-226
  of the C function change the counters).›
definition prel2 :: "cst ⇒ cst ⇒ bool" where
  "prel2 c0 c ⟷ prel c0 c ∧ ctr c = ctr c0"

lemma prel2_refl [simp]: "prel2 c c"
  by (simp add: prel2_def)

lemma prel2_trans: "prel2 a b ⟹ prel2 b c ⟹ prel2 a c"
  by (auto simp: prel2_def intro: prel_trans)

lemma prel2_wl: "prel2 c (c⦇wl := W⦈)"
  by (simp add: prel2_def prel_wl)

lemma prel2_qh: "prel2 c (c⦇qh := n⦈)"
  by (simp add: prel2_def prel_qh)

lemma prel2_perm:
  assumes "W5 c" "ok c" "r ∈ db_refs c" "mset L' = mset (clits c r)"
  shows "prel2 c (set_lits c r L')"
  using prel_perm[OF assms] by (simp add: prel2_def set_lits_def)

lemma prel2_enq:
  assumes "W0 c" "W1 c" "W2 c" "W5 c" "ok c" "valid_lit (nv c) l" "l ∉ set (trail c)" "lit_neg l ∉ set (trail c)"
    "r ∈ db_refs c" "clits c r ! 0 = l" "∀l'∈set (tl (clits c r)). lit_neg l' ∈ set (trail c)"
  shows "prel2 c (enq c l r)"
  using prel_enq[OF assms] by (simp add: prel2_def enq_def)

lemma prel2_prel: "prel2 c0 c ⟹ prel c0 c"
  by (simp add: prel2_def)


section ‹The inner-loop invariant›

text ‹‹pinv c0 Q pl p lsts E en u (cfl, i, j)›: the heap represents a state ‹c›
  with the watch list of ‹pl› held physically as ‹Ph› (‹entries›, of size
  ‹end›); either no conflict was found (‹cfl› undefined) and ‹PI› holds for the
  kept prefix ‹Ph[0..j)› and the pending suffix ‹Ph[i..end)›, or the conflict
  clause ‹cfl› was found, ‹i = end›, the state is in conflict mode and the
  logical list is the kept prefix.›
definition pinv :: "cst ⇒ nat ⇒ lit ⇒ MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒
    lifted_globals ⇒ 32 word × 64 word × 64 word ⇒ bool" where
  "pinv c0 Q pl p lsts E en u v ⟷ (case v of (cfl, i, j) ⇒ ∃c Ph.
     pphys u p lsts E (nat pl) c Ph ∧ length Ph = unat en ∧ unat j ≤ unat i ∧ unat i ≤ unat en ∧ prel2 c0 c ∧
     ((cfl = 0xFFFFFFFF ∧ qh c = Q ∧ PI c pl (take (unat j) Ph) (drop (unat i) Ph)) ∨
      (i = en ∧ (∃qc. CM c cfl qc) ∧ cst.wl c ! nat pl = (take (unat j) Ph, False))))"

lemma pphys_cong:
  assumes "length W = length (cst.wl c)" "W[x := (Ph, False)] = (cst.wl c)[x := (Ph, False)]"
  shows "pphys u p lsts E x (c⦇wl := W⦈) Ph = pphys u p lsts E x c Ph"
  using assms by (simp add: pphys_def)

lemma pphys_cong2:
  assumes "length Wa = length Wb" "Wa[x := (Ph, False)] = Wb[x := (Ph, False)]"
  shows "pphys u p lsts E x (c⦇wl := Wa⦈) Ph = pphys u p lsts E x (c⦇wl := Wb⦈) Ph"
  using assms by (simp add: pphys_def)

lemma pinv_frame:
  assumes "pinv c0 Q pl p lsts E en u v" and "lframe A u t" and "A ∩ sfp u p = {}"
  shows "pinv c0 Q pl p lsts E en t v"
proof -
  obtain cfl i j where v: "v = (cfl, i, j)" by (cases v)
  obtain c Ph where pp: "pphys u p lsts E (nat pl) c Ph" and R: "length Ph = unat en ∧ unat j ≤ unat i ∧ unat i ≤ unat en ∧ prel2 c0 c ∧
     ((cfl = 0xFFFFFFFF ∧ qh c = Q ∧ PI c pl (take (unat j) Ph) (drop (unat i) Ph)) ∨
      (i = en ∧ (∃qc. CM c cfl qc) ∧ cst.wl c ! nat pl = (take (unat j) Ph, False)))"
    using assms(1) unfolding pinv_def v by blast
  show ?thesis unfolding pinv_def v prod.case using pphys_frame[OF pp assms(2,3)] R by blast
qed

lemma pg_sstep_lframe:
  assumes st: "sstep s p X t" and fr: "lframe X t t'" and sf: "sfp t' p = sfp t p"
  shows "sstep s p X t'"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B"
    using st by (auto simp: sstep_def)
  have "lframe (sfp s p ∪ B ∪ X ∪ X) s t'" by (rule lframe_trans[OF b(2) fr])
  then have "lframe (sfp s p ∪ B ∪ X) s t'" by (rule lframe_mono) blast
  then show ?thesis unfolding sstep_def using b sf by auto
qed

lemma wl_push_upd: "y ≠ x ⟹ (wl_push y w (W[x := a]))[x := b] = (wl_push y w W)[x := b]"
  by (simp add: wl_push_def list_update_swap)

lemma pinv_moved:
  assumes pp: "pphys t p lsts E x ((set_lits c r ((clits c r)[1 := clits c r ! k, k := clits c r ! 1]))⦇wl :=
                 wl_push (nat (lit_neg (clits c r ! k))) (r, clits c r ! 0) (cst.wl c)⦈) Ph"
    and k: "2 ≤ k" "k < length (clits c r)" "lit_neg (clits c r ! k) ∉ set (trail c)" "nat (lit_neg (clits c r ! k)) ≠ x"
    and pi: "PI c pl (take (unat j) Ph) (drop i0 Ph)" and i0: "i0 < length Ph" "unat i = Suc i0" "unat j ≤ i0"
    and en: "length Ph = unat en" and w: "wref (Ph ! i0) = r" and l1: "clits c r ! 1 = lit_neg pl"
    and nt: "clits c r ! 0 ∉ set (trail c)" and xl: "x = nat pl"
    and cf: "cfl = 0xFFFFFFFF" and pr: "prel2 c0 c" and qq: "qh c = Q"
  shows "pinv c0 Q pl p lsts E en t (cfl, i, j)"
proof -
  let ?K = "take (unat j) Ph" and ?P = "drop (Suc i0) Ph" and ?L = "clits c r"
  let ?L' = "?L[1 := ?L ! k, k := ?L ! 1]" and ?y = "nat (lit_neg (?L ! k))"
  have dr: "drop i0 Ph = Ph ! i0 # ?P" using i0 by (simp add: Cons_nth_drop_Suc)
  have pi': "PI c pl ?K (Ph ! i0 # ?P)" using pi dr by simp
  note SM = step_move[OF pi', unfolded w, OF l1 nt k(1) k(2) k(3)]
  note F = PI_facts[OF pi']
  have m7: "solver_wf_m7 c" and okc: "ok c" using pi by (simp_all add: PI_def)
  note W = solver_wf_m7D[OF m7]
  have x: "x < length (cst.wl c)" using pp by (simp add: pphys_def)
  have yx: "?y ≠ x" by (rule k(4))
  have mv: "move_eff c pl ?K ?P r k = (set_lits c r ?L')⦇wl := wl_push ?y (r, ?L ! 0) ((cst.wl c)[x := (?K @ ?P, False)])⦈"
    unfolding move_eff_def Let_def xl by simp
  have pm: "pphys t p lsts E x (move_eff c pl ?K ?P r k) Ph"
  proof -
    have "pphys t p lsts E x (move_eff c pl ?K ?P r k) Ph =
          pphys t p lsts E x ((set_lits c r ?L')⦇wl := wl_push ?y (r, ?L ! 0) (cst.wl c)⦈) Ph"
      unfolding mv by (rule pphys_cong2) (use wl_push_upd[OF yx] in simp_all)
    then show ?thesis using pp by simp
  qed
  have ms: "mset ?L' = mset ?L" using mset_swap[of k ?L 1] k(2) W5_clause(1)[OF W(6) F(8)[unfolded w]] by simp
  have pr2: "prel2 c0 (move_eff c pl ?K ?P r k)"
    unfolding mv by (rule prel2_trans[OF pr prel2_trans[OF prel2_perm[OF W(6) okc F(8)[unfolded w] ms] prel2_wl]])
  have qm: "qh (move_eff c pl ?K ?P r k) = Q" using qq by (simp add: move_eff_def Let_def)
  have dP: "drop (unat i) Ph = ?P" using i0 by simp
  have ji: "unat j ≤ unat i" "unat i ≤ unat en" using i0 en by simp_all
  show ?thesis unfolding pinv_def prod.case
    by (intro exI[of _ "move_eff c pl ?K ?P r k"] exI[of _ Ph]) (use pm[unfolded xl] en ji pr2 qm SM(3) dP cf in simp)
qed


section ‹After the search (lines 211-218)›

text ‹The branch of ‹pg_after› taken when no new watch was found.›
definition pg_atail :: "MsSolver_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ 32 word ⇒ 64 word ⇒ 64 word ⇒ 32 word ⇒
    MsLit_C ⇒ MsWatcher_C ⇒ MsLbool_C ptr ⇒ (8 word option, 32 word × 64 word × 64 word, lifted_globals) spec_monad" where
  "pg_atail p entries end cfl i j cr first watcher vp ≡ do {
          guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
          modify (heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. watcher));
          j ← return (j + 1);
          ret'_Bool'1 ← liftE (ms_solver_value' p first vp);
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          guard (λs. IS_VALID(MsLbool_C) s vp);
          a ← gets (λs. heap_MsLbool_C s vp);
          ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 1));
          condition (λs. ret'_Bool'1 ≠ 0)
            (pg_ctail p entries end cr i j)
            (do {
               ret'_Bool'1 ← liftE (ms_solver_unchecked_enqueue' p first cr);
               when (ret'_Bool'1 = 0) (throw 0);
               return (cfl, i, j) }) }"

lemma pg_after_fold: "pg_after p lsts entries end lp cfl i j cr literals clause flit first watcher vp = do {
     moved ← pg_kloop p lsts lp literals clause flit watcher vp;
     condition (λs. moved ≠ 0) (return (cfl, i, j)) (pg_atail p entries end cfl i j cr first watcher vp) }"
  unfolding pg_after_def pg_atail_def by simp

lemma pg_atail_spec:
  assumes pp: "pphys t1 p lsts E x c Ph" and pi: "PI c pl (take (unat j) Ph) (drop i0 Ph)"
    and i0: "i0 < length Ph" "unat i = Suc i0" "unat j ≤ i0" and en: "length Ph = unat en"
    and w: "wref (Ph ! i0) = r" and l1: "clits c r ! 1 = lit_neg pl" and nt: "clits c r ! 0 ∉ set (trail c)"
    and fk: "∀k. 2 ≤ k ∧ k < length (clits c r) ⟶ lit_neg (clits c r ! k) ∈ set (trail c)"
    and xl: "x = nat pl" and fi: "lit_of first = clits c r ! 0" and wt: "watcher = wenc (r, clits c r ! 0)"
    and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) t1 vp"
    and st: "sstep u0 p (ptr_span vp) t1" "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u0 a"
    and loc: "sloc u0 p (ptr_span vp)" and pr: "prel2 c0 c" and qq: "qh c = Q"
  shows "pg_atail p E en cfl i j r first watcher vp ∙ t1 ⦃λres t. sstep u0 p (ptr_span vp) t ∧
     (∀a∈ptr_span vp. heap_typing t a = heap_typing u0 a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i ≤ unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  let ?L = "clits c r" and ?K = "take (unat j) Ph" and ?P = "drop (Suc i0) Ph"
  let ?w' = "(r, clits c r ! 0)"
  have dr: "drop i0 Ph = Ph ! i0 # ?P" using i0 by (simp add: Cons_nth_drop_Suc)
  have pi': "PI c pl ?K (Ph ! i0 # ?P)" using pi dr by simp
  note F = PI_facts[OF pi', unfolded w]
  have m7: "solver_wf_m7 c" and okc: "ok c" using pi by (simp_all add: PI_def)
  note W = solver_wf_m7D[OF m7]
  have len2: "2 ≤ length ?L" by (rule W5_clause(1)[OF W(6) F(8)])
  have vls: "∀l∈set ?L. valid_lit (nv c) l" by (rule W5_clause(3)[OF W(6) F(8)])
  have v0: "valid_lit (nv c) (?L ! 0)" using bspec[OF vls nth_mem[of 0 ?L]] len2 by fastforce
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have wr: "wrange [?w']" using valid_lit_idx[OF v0] v0 nvb by (auto simp: valid_lit_def wrange_def)
  have jl: "unat j < length Ph" using i0 by simp
  have ji: "unat j < unat i" using i0 by simp
  have j1: "unat (j + 1) = Suc (unat j)" by (rule pg_unat_suc[OF ji])
  have xlen: "x < length (cst.wl c)" using pp by (simp add: pphys_def)
  define Ph1 where "Ph1 = Ph[unat j := ?w']"
  define t2 where "t2 = heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. wenc ?w') t1"
  have PW: "IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat j)) ∧ pphys t2 p lsts E x c Ph1 ∧ sstep t1 p {} t2"
    unfolding t2_def Ph1_def by (rule pphys_write[OF pp jl wr])
  have st2: "sstep u0 p (ptr_span vp) t2 ∧ (∀a∈ptr_span vp. heap_typing t2 a = heap_typing u0 a)"
    by (rule lstep_trans[OF st(1) st(2) PW[THEN conjunct2, THEN conjunct2] loc])
  have pp2: "pphys t2 p lsts E x c Ph1" using PW by simp
  have t2u: "heap_MsWatcher_C_map (E +⇩p uint j) (λ_. wenc ?w') t1 = t2" unfolding t2_def uint_nat by simp
  let ?cP = "c⦇wl := (cst.wl c)[x := (Ph1, False)]⦈"
  have rep2: "solver_rep t2 p ?cP" using pp2 by (simp add: pphys_def)
  have nf: "¬ failed ?cP" using W(1) by (simp add: W0_def)
  have ty2: "heap_typing t2 = heap_typing t1" by (simp add: t2_def)
  have vv2: "IS_VALID(MsLbool_C) t2 vp" using vv ty2 by simp
  note V = pg_value[OF rep2 nf _ vv2, of first, unfolded fi]
  define t3 where "t3 = heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (?L ! 0)))) t2"
  have Vv: "ms_solver_value' p first vp ∙ t2 ⦃λr t. r = Result 1 ∧ t = t3⦄"
    using V v0 by (simp add: t3_def)
  have dj2: "ptr_span vp ∩ sfp t2 p = {}" using sstep_out_sfp[OF st2[THEN conjunct1] loc] by blast
  have lf3: "lframe (ptr_span vp) t2 t3"
    unfolding t3_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have rf3: "solver_rep t3 p ?cP ∧ sfp t3 p = sfp t2 p" by (rule solver_rep_frame[OF rep2 lf3 dj2])
  have pp3: "pphys t3 p lsts E x c Ph1" by (rule pphys_frame[OF pp2 lf3 dj2])
  have ty3: "heap_typing t3 = heap_typing t2" by (simp add: t3_def)
  have st3: "sstep u0 p (ptr_span vp) t3 ∧ (∀a∈ptr_span vp. heap_typing t3 a = heap_typing u0 a)"
    using pg_sstep_lframe[OF st2[THEN conjunct1] lf3 rf3[THEN conjunct2]] st2 ty3 by simp
  have vv3: "IS_VALID(MsLbool_C) t3 vp" using vv2 ty3 by simp
  have eqv: "ms_lbool_equal' (heap_MsLbool_C t3 vp) (MsLbool_C 1) = (if lit_neg (?L ! 0) ∈ set (trail c) then 1 else 0)"
    using L_VAL(2)[OF W(1) W(2) v0] by (simp add: t3_def ms_lbool_equal'_spec false_lit_def)
  have tk: "take (Suc (unat j)) Ph1 = ?K @ [?w']" using jl by (simp add: Ph1_def take_Suc_conv_app_nth)
  have dk: "drop (unat i) Ph1 = ?P" using i0 by (simp add: Ph1_def)
  have l1': "clits c (wref (Ph ! i0)) ! 1 = lit_neg pl" using l1 w by simp
  define c1 where "c1 = keep_eff c pl ?K ?w' ?P"
  have c1w: "c1 = c⦇wl := (cst.wl c)[x := (?K @ ?w' # ?P, False)]⦈" by (simp add: c1_def keep_eff_def xl)
  have pp3c: "pphys t3 p lsts E x c1 Ph1" unfolding c1w by (subst pphys_cong) (simp_all add: pp3)
  have ie: "unat i ≤ unat en" using i0 en by simp
  have ji1: "unat (j + 1) ≤ unat i" using j1 ji by simp
  have en1: "unat en = length Ph1" using en by (simp add: Ph1_def)
  have pr1: "prel2 c0 c1" unfolding c1w by (rule prel2_trans[OF pr prel2_wl])
  have pxw: "cst.wl c1 ! nat pl = (?K @ ?w' # ?P, False)" using xlen xl by (simp add: c1w)
  have CP: "pinv c0 Q pl p lsts E en t4 (r, en, j')"
    if C: "lit_neg (?L ! 0) ∈ set (trail c)" and a: "pphys t4 p lsts E x (c1⦇qh := length (trail c1)⦈) Ph'"
      "length Ph' = length Ph1" "unat j' ≤ unat en" "take (unat j') Ph' = take (unat (j + 1)) Ph1 @ drop (unat i) Ph1"
    for t4 j' Ph'
  proof -
    have cm: "CM (c1⦇qh := length (trail c1)⦈) r (qh c - 1)"
      using step_conflict[OF pi' l1', unfolded w, OF C fk] by (simp add: c1_def)
    have pr2: "prel2 c0 (c1⦇qh := length (trail c1)⦈)" by (rule prel2_trans[OF pr1 prel2_qh])
    have tk': "take (unat j') Ph' = ?K @ ?w' # ?P" using a(4) j1 tk dk by simp
    show ?thesis unfolding pinv_def prod.case
      by (intro exI[of _ "c1⦇qh := length (trail c1)⦈"] exI[of _ Ph'])
         (use a xl en1 pr2 cm tk' pxw in ‹auto simp: Ph1_def›)
  qed
  have rf: "∀l'∈set (tl ?L). lit_neg l' ∈ set (trail c)"
  proof
    fix l' assume "l' ∈ set (tl ?L)"
    then obtain m where m: "m < length ?L - 1" "l' = ?L ! Suc m" by (auto simp: in_set_conv_nth nth_tl)
    show "lit_neg l' ∈ set (trail c)"
    proof (cases m)
      case 0 then show ?thesis using m l1 F(5) by (simp add: lit_neg_neg)
    next
      case (Suc n) then show ?thesis using m fk by auto
    qed
  qed
  have UP: "pinv c0 Q pl p lsts E en t4 (cfl, i, j + 1)"
    if C: "lit_neg (?L ! 0) ∉ set (trail c)" and a: "solver_rep t4 p (enq ?cP (?L ! 0) r)"
      "heap_MsWatcherVec_C t4 (entp lsts x) = heap_MsWatcherVec_C t3 (entp lsts x)"
      "heap_MsWatchListVec_C t4 (swl p) = heap_MsWatchListVec_C t3 (swl p)"
    for t4
  proof -
    let ?c' = "enq c1 (?L ! 0) r"
    have ce: "?c' = (enq c (?L ! 0) r)⦇wl := (cst.wl c)[x := (?K @ ?w' # ?P, False)]⦈"
      by (simp add: c1w enq_def dl_def)
    have eqe: "enq ?cP (?L ! 0) r = ?c'⦇wl := (cst.wl ?c')[x := (Ph1, False)]⦈" by (simp add: ce c1w enq_def dl_def)
    have pp4: "pphys t4 p lsts E x ?c' Ph1"
      using a pp3 xlen eqe by (simp add: pphys_def ce)
    have pe: "prel2 c (enq c (?L ! 0) r)"
      by (rule prel2_enq[OF W(1) W(2) W(3) W(6) okc v0 nt C F(8) refl rf])
    have pr4: "prel2 c0 ?c'" unfolding ce by (rule prel2_trans[OF pr prel2_trans[OF pe prel2_wl]])
    have pi4: "PI ?c' pl (take (unat (j + 1)) Ph1) (drop (unat i) Ph1)"
      using step_unit[OF pi' l1', unfolded w, OF nt C fk] j1 tk dk by (simp add: c1_def)
    have q4: "qh ?c' = Q" using qq by (simp add: ce c1w enq_def)
    show ?thesis unfolding pinv_def prod.case
      by (intro exI[of _ ?c'] exI[of _ Ph1]) (use pp4 xl en1 ji1 ie pr4 pi4 q4 cf in simp)
  qed
  have ST: "sstep t3 p {} t4 ⟹ sstep u0 p (ptr_span vp) t4 ∧ (∀a∈ptr_span vp. heap_typing t4 a = heap_typing u0 a)" for t4
    by (rule lstep_trans[OF st3[THEN conjunct1] st3[THEN conjunct2] _ loc])
  show ?thesis
    unfolding pg_atail_def wt
    apply runs_to_vcg
    subgoal using PW unfolding uint_nat by simp
    apply (simp only: t2u)
    apply (rule runs_to_weaken[OF Vv])
    apply (elim conjE)
    apply hypsubst
    apply (simp add: eqv)
    apply runs_to_vcg
    subgoal by (rule vv3)
    subgoal premises H
    proof -
      have C: "lit_neg (?L ! 0) ∈ set (trail c)" using H[unfolded eqv] by (simp split: if_splits)
      show ?thesis
        apply (rule runs_to_weaken[OF pg_ctail_spec[OF pp3c ji1 ie en1]])
        apply (elim exE conjE)
        subgoal for res t4 j' Ph'
          using CP[OF C, of t4 Ph' j'] ST[of t4] ie by (auto simp: pphys_def)
        done
    qed
    subgoal premises H
    proof -
      have C: "lit_neg (?L ! 0) ∉ set (trail c)" using H[unfolded eqv] by (simp split: if_splits)
      have lr: "length (rsn ?cP) = nv ?cP" "length (lvl ?cP) = nv ?cP" using W(1) by (simp_all add: W0_def)
      have aw: "arena_wf (ar ?cP)" using W(6) by (simp add: W5_def)
      have d: "dl ?cP < 2^31" using W(1) by (simp add: W0_def ms_int_max_def dl_def)
      have wd3: "wdata t3 (swl p) = lsts" using pp3 by (simp add: pphys_def)
      have q: "ptr_span (entp lsts x) ⊆ sfp t3 p"
        using wl_ent_fp[OF solver_rep_wl[OF rf3[THEN conjunct1]], of x] xlen cfp_sfp[of t3 p CWl] wd3
        by (auto simp: watcher.fp_def)
      show ?thesis
        apply (rule runs_to_weaken[OF pg_uenq_spec[OF rf3[THEN conjunct1] lr aw d q, of first r, unfolded fi]])
        subgoal premises H for res t4
        proof (cases "uenq_ok ?cP first r")
          case True
          then have a: "res = Result 1" "solver_rep t4 p (enq ?cP (?L ! 0) r)"
            "heap_MsWatcherVec_C t4 (entp lsts x) = heap_MsWatcherVec_C t3 (entp lsts x)"
            "heap_MsWatchListVec_C t4 (swl p) = heap_MsWatchListVec_C t3 (swl p)" using H by simp_all
          show ?thesis using UP[OF C a(2-4)] ST[of t4] H a(1,2) by auto
        next
          case False
          then have a: "res = Result 0" "Dead t4 p" using H by simp_all
          show ?thesis using ST[of t4] H a by (auto simp: Dead_def)
        qed
        done
    qed
    done
qed


lemma pg_after_spec:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "PI c pl (take (unat j) Ph) (drop i0 Ph)"
    and i0: "i0 < length Ph" "unat i = Suc i0" "unat j ≤ i0" and en: "length Ph = unat en"
    and w: "wref (Ph ! i0) = r" and l1: "clits c r ! 1 = lit_neg pl" and nt: "clits c r ! 0 ∉ set (trail c)"
    and lp: "lit_of lp = pl" and xl: "x = nat pl"
    and cl: "clause = cpt u (sar p) (ar c) r" and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of clause))"
    and fl: "flit = lit_neg pl" and fi: "lit_of first = clits c r ! 0" and wt: "watcher = wenc (r, clits c r ! 0)"
    and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) u vp" and loc: "sloc u p (ptr_span vp)"
    and pr: "prel2 c0 c" and qq: "qh c = Q"
  shows "pg_after p lsts E en lp cfl i j r literals clause flit first watcher vp ∙ u ⦃λres t.
     sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i ≤ unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have dr: "drop i0 Ph = Ph ! i0 # drop (Suc i0) Ph" using i0 by (simp add: Cons_nth_drop_Suc)
  have pi': "PI c pl (take (unat j) Ph) (Ph ! i0 # drop (Suc i0) Ph)" using pi dr by simp
  note F = PI_facts[OF pi', unfolded w]
  have m7: "solver_wf_m7 c" using pi by (simp add: PI_def)
  note KL = pg_kloop_spec[OF pp m7 F(8) l1 lp xl cl li fl wt vv loc]
  show ?thesis
    unfolding pg_after_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF KL])
    subgoal premises H for res t1
    proof -
      have st: "sstep u p (ptr_span vp) t1" "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u a"
        and rt: "∃cs'. solver_rep t1 p cs'" using H by simp_all
      consider (A) "res = Result 0" "pphys t1 p lsts E x c Ph" "heap_typing t1 = heap_typing u"
          "∀k. 2 ≤ k ∧ k < length (clits c r) ⟶ lit_neg (clits c r ! k) ∈ set (trail c)"
        | (B) k where "res = Result 1" "2 ≤ k" "k < length (clits c r)" "lit_neg (clits c r ! k) ∉ set (trail c)"
          "nat (lit_neg (clits c r ! k)) ≠ x"
          "pphys t1 p lsts E x ((set_lits c r ((clits c r)[1 := clits c r ! k, k := clits c r ! 1]))⦇wl :=
             wl_push (nat (lit_neg (clits c r ! k))) (r, clits c r ! 0) (cst.wl c)⦈) Ph"
        | (C) "res = Exn 0" "Dead t1 p"
        using H by blast
      then show ?thesis
      proof cases
        case A
        have vv1: "IS_VALID(MsLbool_C) t1 vp" using vv A(3) by simp
        show ?thesis
          using A(1) runs_to_weaken[OF pg_atail_spec[OF A(2) pi i0 en w l1 nt A(4) xl fi wt cf vv1 st loc pr qq]]
          by simp
      next
        case B
        have "pinv c0 Q pl p lsts E en t1 (cfl, i, j)"
          by (rule pinv_moved[OF B(6) B(2-5) pi i0 en w l1 nt xl cf pr qq])
        then show ?thesis using B(1) st rt by simp
      next
        case C
        then show ?thesis using st rt by simp
      qed
    qed
    done
qed


section ‹One iteration of the inner loop (lines 172-218)›

subsection ‹Local steps›

lemma pg_sloc_step:
  assumes st: "sstep s p X t" and ty: "∀x∈X. heap_typing t x = heap_typing s x" and loc: "sloc s p X"
  shows "sloc t p X"
  unfolding sloc_def
proof
  fix x assume x: "x ∈ X"
  have nf: "x ∉ stack_free (heap_typing s)" and fs: "fst (heap_typing s x)" using loc x by (auto simp: sloc_def)
  have "x ∉ stack_free (heap_typing t)"
    using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x nf by auto
  then show "x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
    using sstep_out_sfp[OF st loc] x ty fs by auto
qed

lemma pg_sstep_trans_X:
  assumes 1: "sstep s p X t" and ty: "∀x∈X. heap_typing t x = heap_typing s x"
    and 2: "sstep t p X u" and loc: "sloc s p X"
  shows "sstep s p X u"
proof -
  obtain B1 where b1: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1 ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B1"
    using 1 by (auto simp: sstep_def)
  obtain B2 where b2: "sfresh t (sfp t p) B2" "lframe (sfp t p ∪ B2 ∪ X) t u" "sfp u p ⊆ sfp t p ∪ B2"
    using 2 by (auto simp: sstep_def)
  have lt: "sloc t p X" by (rule pg_sloc_step[OF 1 ty loc])
  have nX: "B2 ∩ X = {}" using b2(1) lt by (auto simp: sfresh_def sloc_def)
  have fr: "lframe (sfp s p ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sfp s p) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sfp s p ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sfp s p ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" using x by blast
      then have xX: "x ∉ X" using nX by blast
      have ty': "heap_typing t x = heap_typing s x" using False xX lframe_typing_out[OF b1(2)] by blast
      have "x ∉ sfp t p" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty' by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty' by simp
      qed
    qed
  qed
  show ?thesis unfolding sstep_def using fr sf b2(3) b1(3) by blast
qed

lemma pg_woi_inj:
  assumes "- 2147483648 ≤ a" "a ≤ 2147483647" "- 2147483648 ≤ b" "b ≤ 2147483647"
  shows "(word_of_int a = (word_of_int b :: 32 word)) ⟷ a = b"
proof
  assume e: "word_of_int a = (word_of_int b :: 32 word)"
  have "sint (word_of_int a :: 32 word) = a" "sint (word_of_int b :: 32 word) = b"
    using assms by (simp_all add: sint_of_int_eq)
  then show "a = b" using e by metis
qed simp

subsection ‹The pieces›

definition pg_bswap :: "32 signed word ptr ⇒ int ⇒ (8 word option, unit, lifted_globals) spec_monad" where
  "pg_bswap literals flit ≡ liftE (condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) literals) = word_of_int flit)
             (do {
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)));
                modify (heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) literals :=
                          a (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)))));
                modify (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) :=
                          UCAST(32 signed → 32) (word_of_int flit)))) })
             skip)"

definition pg_bfin :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ MsLit_C ⇒ 32 word ⇒
    64 word ⇒ 64 word ⇒ 32 word ⇒ 32 signed word ptr ⇒ MsClause_C ptr ⇒ int ⇒ MsLit_C ⇒ MsLbool_C ptr ⇒
    (8 word option, 32 word × 64 word × 64 word, lifted_globals) spec_monad" where
  "pg_bfin p lsts entries end lp cfl i j cr literals clause flit blocker vp ≡ do {
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)));
          condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)) ≠ word_of_int flit)
            (liftE (solver_fail' p) >>= throw) skip;
          i ← return (i + 1);
          x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) literals)));
          first ← return (ms_lit_from_int' x);
          watcher ← return (MsWatcher_C cr first);
          ret'_Bool'1 ← liftE (ms_solver_value' p first vp);
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          ret ← liftE (condition (λs. x_C first ≠ x_C blocker)
             (do {
                a ← gets (λs. heap_MsLbool_C s vp);
                ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
                return (if ret'_Bool'1 ≠ 0 then (1::int) else 0) })
             (return 0));
          condition (λs. ret ≠ 0)
            (do {
               guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
               modify (heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. watcher));
               return (cfl, i, j + 1) })
            (pg_after p lsts entries end lp cfl i j cr literals clause flit first watcher vp) }"

lemma pg_body_fold: "pg_body p lsts entries end lp cfl i j blocker vp = do {
     ret'_Bool'1 ← liftE (ms_solver_value' p blocker vp);
     when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
     a ← gets (λs. heap_MsLbool_C s vp);
     ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
     condition (λs. ret'_Bool'1 ≠ 0)
       (do {
          guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
          modify (λs. heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. heap_MsWatcher_C s (entries +⇩p uint i)) s);
          return (cfl, i + 1, j + 1) })
       (do {
          cr ← gets (λs. MsWatcher_C.reference_C (heap_MsWatcher_C s (entries +⇩p uint i)));
          clause ← gets_the (ms_arena_get' (sar p) cr);
          ret ← liftE (do {
             guard (λs. clause ≠ NULL ⟶ IS_VALID(MsClause_C) s clause);
             gets (λs. if clause = NULL ∨ MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)) < 2
                       then (1::int) else 0) });
          unless (ret = 0) (liftE (solver_fail' p) >>= throw);
          guard (λs. IS_VALID(MsClause_C) s clause);
          literals ← gets (λs. MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)));
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) literals));
          pg_bswap literals (lit_of (ms_lit_neg' lp));
          pg_bfin p lsts entries end lp cfl i j cr literals clause (lit_of (ms_lit_neg' lp)) blocker vp }) }"
  unfolding pg_body_def pg_bswap_def pg_bfin_def by (simp add: bind_assoc)


lemma pg_bswap_spec:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "PI c pl Kw (w # Pw)" and w: "wref w = r"
    and cl: "clause = cpt u (sar p) (ar c) r" and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of clause))"
    and fl: "flit = lit_neg pl"
  shows "pg_bswap literals flit ∙ u ⦃λres t. res = Result () ∧ sstep u p {} t ∧ heap_typing t = heap_typing u ∧
     heap_MsIntVec_C t = heap_MsIntVec_C u ∧ (∃c'. pphys t p lsts E x c' Ph ∧ PI c' pl Kw (w # Pw) ∧
       clits c' r ! 1 = lit_neg pl ∧ prel2 c c' ∧ qh c' = qh c ∧ trail c' = trail c ∧ cpt t (sar p) (ar c') r = clause)⦄"
proof -
  let ?L = "clits c r" and ?cP = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  note F = PI_facts[OF pi, unfolded w]
  have m7: "solver_wf_m7 c" and okc: "ok c" using pi by (simp_all add: PI_def)
  note W = solver_wf_m7D[OF m7]
  have rep: "solver_rep u p ?cP" and xlen: "x < length (cst.wl c)" and wd: "wdata u (swl p) = lsts"
    and eE: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E" using pp by (simp_all add: pphys_def)
  have aw: "arena_wf (ar ?cP)" using W(6) by (simp add: W5_def)
  have arr: "r ∈ arefs (ar ?cP)" using W5_alive[OF W(6) F(8)] by (simp add: alive_def)
  have len2: "2 ≤ length ?L" by (rule W5_clause(1)[OF W(6) F(8)])
  have vls: "∀l∈set ?L. valid_lit (nv c) l" by (rule W5_clause(3)[OF W(6) F(8)])
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have rng: "- 2147483648 ≤ l ∧ l ≤ 2147483647" if "valid_lit (nv c) l" for l
    using valid_lit_idx[OF that] that nvb by (auto simp: valid_lit_def)
  have k0: "0 < length ?L" and k1: "1 < length ?L" using len2 by linarith+
  have v0: "valid_lit (nv c) (?L ! 0)" and v1: "valid_lit (nv c) (?L ! 1)"
    using bspec[OF vls nth_mem[OF k0]] bspec[OF vls nth_mem[OF k1]] by simp_all
  have vf: "valid_lit (nv c) (lit_neg pl)" using F(3) by simp
  have clP: "clits ?cP r = ?L" by (simp add: clits_def cl_def)
  have cl': "cpt u (sar p) (ar ?cP) r = clause" using cl by simp
  note LR = pg_lits_read[OF rep aw arr, unfolded cl' clP, folded li]
  have h0: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) literals) = word_of_int (?L ! 0)" using LR(6)[OF k0] by simp
  have h1: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)) = word_of_int (?L ! 1)" using LR(6)[OF k1] by simp
  have q1v: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))" using LR(5)[OF k1] by simp
  have cnd: "(heap_w32 u (PTR_COERCE(32 signed word → 32 word) literals) = word_of_int flit) ⟷ ?L ! 0 = lit_neg pl"
    unfolding h0 fl using pg_woi_inj rng[OF v0] rng[OF vf] by blast
  show ?thesis
  proof (cases "?L ! 0 = lit_neg pl")
    case False
    have l1: "?L ! 1 = lit_neg pl" using F(9) False by blast
    show ?thesis unfolding pg_bswap_def
      apply runs_to_vcg
      using cnd False pp pi l1 cl by auto
  next
    case True
    define q0 where "q0 = PTR_COERCE(32 signed word → 32 word) literals"
    define q1 where "q1 = PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)"
    define L1 where "L1 = ?L[0 := ?L ! 1]"
    define L2 where "L2 = L1[1 := lit_neg pl]"
    define T1 where "T1 = heap_w32_update (λh. h(q0 := word_of_int (?L ! 1))) u"
    define T2 where "T2 = heap_w32_update (λh. h(q1 := word_of_int (lit_neg pl))) T1"
    note W1 = solver_rep_lit_write[OF rep aw arr, unfolded clP, OF k0 rng[OF v1, THEN conjunct1] rng[OF v1, THEN conjunct2]]
    have R1: "solver_rep T1 p (set_lits ?cP r L1) ∧ sstep u p {} T1 ∧ wdata T1 (swl p) = wdata u (swl p) ∧
              heap_MsWatcherVec_C T1 = heap_MsWatcherVec_C u ∧ heap_MsIntVec_C T1 = heap_MsIntVec_C u ∧
              heap_typing T1 = heap_typing u"
      using W1 cl' li unfolding T1_def L1_def q0_def by simp
    have aw1: "arena_wf (ar (set_lits ?cP r L1))"
      by (rule arena_wf_set_lits[OF aw arr]) (use W(6) in ‹simp_all add: W5_def L1_def clP›)
    have arr1: "r ∈ arefs (ar (set_lits ?cP r L1))" using set_lits_props(1)[OF aw arr] arr by simp
    have cl1: "clits (set_lits ?cP r L1) r = L1" using set_lits_props(3)[OF aw arr arr] by simp
    have kk: "1 < length L1" using k1 by (simp add: L1_def)
    have cT1: "cpt T1 (sar p) A r' = cpt u (sar p) A r'" for A r' by (simp add: T1_def)
    have hI1: "heap_MsIntVec_C T1 = heap_MsIntVec_C u" using R1 by simp
    note W2 = solver_rep_lit_write[OF R1[THEN conjunct1] aw1 arr1, unfolded cl1, OF kk rng[OF vf, THEN conjunct1] rng[OF vf, THEN conjunct2]]
    have R2: "solver_rep T2 p (set_lits ?cP r L2) ∧ sstep T1 p {} T2 ∧ wdata T2 (swl p) = wdata T1 (swl p) ∧
              heap_MsWatcherVec_C T2 = heap_MsWatcherVec_C T1 ∧ heap_MsIntVec_C T2 = heap_MsIntVec_C T1 ∧
              heap_typing T2 = heap_typing T1"
      using W2[unfolded cpt_set_lits cT1 cl' hI1 li[symmetric] set_lits_twice] unfolding T2_def q1_def L2_def by simp
    have sw: "L2 = swap01 ?L" using True by (simp add: L2_def L1_def swap01_def)
    note SW = step_swap[OF pi, unfolded w, OF True]
    let ?c' = "set_lits c r (swap01 ?L)"
    have Sm: "heap_w32_update ((λh. h(q1 := UCAST(32 signed → 32) (word_of_int flit))) ∘ (λa. a(q0 := a q1))) u = T2"
      using h1 unfolding T2_def T1_def q0_def q1_def by (simp add: ucast_woi fl cong: lifted_globals.fold_congs)
    have ppT: "pphys T2 p lsts E x ?c' Ph"
      using R1 R2 wd eE xlen unfolding pphys_def sw[symmetric] by (simp add: set_lits_wl)
    have prT: "prel2 c ?c'" by (rule prel2_perm[OF W(6) okc F(8) swap01_props(1)[OF len2]])
    have stT: "sstep u p {} T2" by (rule bcp_sstep_trans[OF R1[THEN conjunct2, THEN conjunct1] R2[THEN conjunct2, THEN conjunct1]])
    have cT: "cpt T2 (sar p) (ar ?c') r = clause" using cl by (simp add: T2_def T1_def)
    show ?thesis unfolding pg_bswap_def
      apply runs_to_vcg
      subgoal by (rule q1v)
      subgoal using stT Sm unfolding q0_def q1_def by simp
      subgoal
        apply (rule exI[of _ ?c'])
        using ppT Sm SW prT cl unfolding q0_def q1_def by simp
      subgoal using cnd True by simp
      done
  qed
qed


lemma pg_xC_eq: "(x_C a = x_C b) ⟷ lit_of a = lit_of b"
  by (metis word_sint.Rep_inverse)

lemma pg_bfin_spec:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "PI c pl (take (unat j) Ph) (drop (unat i) Ph)"
    and il: "unat i < length Ph" and ji: "unat j ≤ unat i" and en: "length Ph = unat en"
    and w: "wref (Ph ! unat i) = r" and l1: "clits c r ! 1 = lit_neg pl"
    and bk: "lit_of blocker = wblk (Ph ! unat i)" and bt: "wblk (Ph ! unat i) ∉ set (trail c)"
    and lp: "lit_of lp = pl" and xl: "x = nat pl"
    and cl: "clause = cpt u (sar p) (ar c) r" and li: "literals = MsIntVec_C.data_C (heap_MsIntVec_C u (lits_of clause))"
    and fl: "flit = lit_neg pl" and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) u vp"
    and loc: "sloc u p (ptr_span vp)" and pr: "prel2 c0 c" and qq: "qh c = Q"
  shows "pg_bfin p lsts E en lp cfl i j r literals clause flit blocker vp ∙ u ⦃λres t.
     sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  let ?L = "clits c r" and ?cP = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈" and ?w = "Ph ! unat i"
  let ?K = "take (unat j) Ph" and ?P = "drop (Suc (unat i)) Ph" and ?w' = "(r, clits c r ! 0)"
  have dr: "drop (unat i) Ph = ?w # ?P" using il by (simp add: Cons_nth_drop_Suc)
  have pi': "PI c pl ?K (?w # ?P)" using pi dr by simp
  note F = PI_facts[OF pi', unfolded w]
  have m7: "solver_wf_m7 c" and okc: "ok c" using pi by (simp_all add: PI_def)
  note W = solver_wf_m7D[OF m7]
  have rep: "solver_rep u p ?cP" and xlen: "x < length (cst.wl c)" using pp by (simp_all add: pphys_def)
  have aw: "arena_wf (ar ?cP)" using W(6) by (simp add: W5_def)
  have arr: "r ∈ arefs (ar ?cP)" using W5_alive[OF W(6) F(8)] by (simp add: alive_def)
  have len2: "2 ≤ length ?L" by (rule W5_clause(1)[OF W(6) F(8)])
  have vls: "∀l∈set ?L. valid_lit (nv c) l" by (rule W5_clause(3)[OF W(6) F(8)])
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have rng: "- 2147483648 ≤ l ∧ l ≤ 2147483647" if "valid_lit (nv c) l" for l
    using valid_lit_idx[OF that] that nvb by (auto simp: valid_lit_def)
  have k0: "0 < length ?L" and k1: "1 < length ?L" using len2 by linarith+
  have v0: "valid_lit (nv c) (?L ! 0)" using bspec[OF vls nth_mem[OF k0]] by simp
  have clP: "clits ?cP r = ?L" by (simp add: clits_def cl_def)
  have cl': "cpt u (sar p) (ar ?cP) r = clause" using cl by simp
  note LR = pg_lits_read[OF rep aw arr, unfolded cl' clP, folded li]
  have h1: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)) = word_of_int flit"
    using LR(6)[OF k1] l1 fl by simp
  have q1v: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))" using LR(5)[OF k1] by simp
  have h0: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) literals)) = ?L ! 0" using LR(5)[OF k0] by simp
  have r0: "- 2147483648 ≤ ?L ! 0" "?L ! 0 ≤ 2147483647" using rng[OF v0] by simp_all
  have fi: "lit_of (ms_lit_from_int' (?L ! 0)) = ?L ! 0" by (rule ms_lit_from_int'_spec[OF r0])
  have wt: "MsWatcher_C r (ms_lit_from_int' (?L ! 0)) = wenc ?w'" by (simp add: wenc_def ms_lit_from_int'_def)
  have i1: "unat (i + 1) = Suc (unat i)" using il en by (intro pg_unat_suc) simp
  have xne: "(x_C (ms_lit_from_int' (?L ! 0)) ≠ x_C blocker) ⟷ ?L ! 0 ≠ wblk ?w" using fi bk pg_xC_eq by metis
  have nf: "¬ failed ?cP" using W(1) by (simp add: W0_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using loc by (auto simp: sloc_def)
  define t1 where "t1 = heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (?L ! 0)))) u"
  have V: "ms_solver_value' p (ms_lit_from_int' (?L ! 0)) vp ∙ u ⦃λr t. r = Result 1 ∧ t = t1⦄"
    using pg_value[OF rep nf _ vv, of "ms_lit_from_int' (?L ! 0)"] fi v0 by (simp add: t1_def)
  have lf1: "lframe (ptr_span vp) u t1"
    unfolding t1_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have C1: "solver_rep t1 p ?cP ∧ heap_typing t1 = heap_typing u ∧ sstep u p (ptr_span vp) t1"
    unfolding t1_def by (rule lbool_cell_write[OF rep dj])
  have pp1: "pphys t1 p lsts E x c Ph" by (rule pphys_frame[OF pp lf1 dj])
  have ty1: "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u a" using C1 by simp
  have loc1: "sloc t1 p (ptr_span vp)" using pg_sloc_step[OF C1[THEN conjunct2, THEN conjunct2] ty1 loc] .
  have vv1: "IS_VALID(MsLbool_C) t1 vp" using vv C1 by simp
  have eqT: "ms_lbool_equal' (heap_MsLbool_C t1 vp) (MsLbool_C 0) = (if ?L ! 0 ∈ set (trail c) then 1 else 0)"
    using L_VAL(1)[OF W(1) W(2) v0] by (simp add: t1_def ms_lbool_equal'_spec true_lit_def)
  have jen: "unat j < unat en" using ji il en by simp
  have j1: "unat (j + 1) = Suc (unat j)" by (rule pg_unat_suc[OF jen])
  have jl: "unat j < length Ph" using ji il by simp
  have v0w: "wrange [?w']" using rng[OF v0] by (simp add: wrange_def)
  define Ph1 where "Ph1 = Ph[unat j := ?w']"
  define t2 where "t2 = heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. wenc ?w') t1"
  have t2u: "heap_MsWatcher_C_map (E +⇩p uint j) (λ_. MsWatcher_C r (ms_lit_from_int' (?L ! 0))) t1 = t2"
    unfolding t2_def wt uint_nat by simp
  have PW: "IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat j)) ∧ pphys t2 p lsts E x c Ph1 ∧ sstep t1 p {} t2"
    unfolding t2_def Ph1_def by (rule pphys_write[OF pp1 jl v0w])
  have st2: "sstep u p (ptr_span vp) t2 ∧ (∀a∈ptr_span vp. heap_typing t2 a = heap_typing u a)"
    by (rule lstep_trans[OF C1[THEN conjunct2, THEN conjunct2] ty1 PW[THEN conjunct2, THEN conjunct2] loc])
  have KP: "pinv c0 Q pl p lsts E en t2 (cfl, i + 1, j + 1)" if ft: "?L ! 0 ∈ set (trail c)"
  proof -
    let ?c' = "keep_eff c pl ?K ?w' ?P"
    have cw: "?c' = c⦇wl := (cst.wl c)[x := (?K @ ?w' # ?P, False)]⦈" by (simp add: keep_eff_def xl)
    have pp2: "pphys t2 p lsts E x ?c' Ph1" unfolding cw by (subst pphys_cong) (use PW xlen in simp_all)
    have tk: "take (unat (j + 1)) Ph1 = ?K @ [?w']" using jl j1 by (simp add: Ph1_def take_Suc_conv_app_nth)
    have dk: "drop (unat (i + 1)) Ph1 = ?P" using i1 ji by (simp add: Ph1_def)
    have pi2: "PI ?c' pl (take (unat (j + 1)) Ph1) (drop (unat (i + 1)) Ph1)"
      using step_first_true[OF pi', unfolded w, OF ft] tk dk by simp
    have pr2: "prel2 c0 ?c'" unfolding cw by (rule prel2_trans[OF pr prel2_wl])
    have q2: "qh ?c' = Q" using qq by simp
    show ?thesis unfolding pinv_def prod.case
      by (intro exI[of _ ?c'] exI[of _ Ph1]) (use pp2 xl en ji i1 j1 il pr2 pi2 q2 cf in ‹simp add: Ph1_def›)
  qed
  have AF: "pg_after p lsts E en lp cfl (i + 1) j r literals clause flit (ms_lit_from_int' (?L ! 0))
              (MsWatcher_C r (ms_lit_from_int' (?L ! 0))) vp ∙ t1 ⦃λres t.
              sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
              (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
    if nt: "?L ! 0 ∉ set (trail c)"
  proof -
    have cl1: "clause = cpt t1 (sar p) (ar c) r" using cl by (simp add: t1_def)
    have li1: "literals = MsIntVec_C.data_C (heap_MsIntVec_C t1 (lits_of clause))" using li by (simp add: t1_def)
    show ?thesis
      apply (rule runs_to_weaken[OF pg_after_spec[OF pp1 pi il i1 ji en w l1 nt lp xl cl1 li1 fl fi wt cf vv1 loc1 pr qq]])
      using pg_sstep_trans_X[OF C1[THEN conjunct2, THEN conjunct2] ty1 _ loc] ty1 i1 by auto
  qed
  show ?thesis
    unfolding pg_bfin_def
    apply runs_to_vcg
    subgoal by (rule q1v)
    subgoal using h1 by simp
    apply (simp only: h0)
    apply (rule runs_to_weaken[OF V])
    apply (elim conjE)
    apply hypsubst
    apply (simp add: h1)
    apply runs_to_vcg
    subgoal using PW unfolding uint_nat by simp
    subgoal using st2 by (simp add: t2u)
    subgoal using ty1 by simp
    subgoal using PW by (auto simp: t2u pphys_def)
    subgoal premises H using KP H[unfolded xne eqT] i1 by (simp add: t2u split: if_splits)
    subgoal using i1 by simp
    subgoal premises H using AF H[unfolded xne eqT] by (simp split: if_splits)
    subgoal premises H using AF H[unfolded pg_xC_eq fi bk] bt by simp
    done
qed


lemma pg_body_spec:
  assumes pp: "pphys u p lsts E x c Ph" and pi: "PI c pl (take (unat j) Ph) (drop (unat i) Ph)"
    and il: "unat i < length Ph" and ji: "unat j ≤ unat i" and en: "length Ph = unat en"
    and bl: "blocker = blocker_C (wenc (Ph ! unat i))" and lp: "lit_of lp = pl" and xl: "x = nat pl"
    and cf: "cfl = 0xFFFFFFFF" and vv: "IS_VALID(MsLbool_C) u vp"
    and loc: "sloc u p (ptr_span vp)" and pr: "prel2 c0 c" and qq: "qh c = Q"
  shows "pg_body p lsts E en lp cfl i j blocker vp ∙ u ⦃λres t.
     sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  let ?cP = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈" and ?w = "Ph ! unat i"
  let ?K = "take (unat j) Ph" and ?P = "drop (Suc (unat i)) Ph"
  let ?r = "wref (Ph ! unat i)" let ?L = "clits c (wref (Ph ! unat i))"
  have dr: "drop (unat i) Ph = ?w # ?P" using il by (simp add: Cons_nth_drop_Suc)
  have pi': "PI c pl ?K (?w # ?P)" using pi dr by simp
  note F = PI_facts[OF pi']
  have m7: "solver_wf_m7 c" using pi by (simp add: PI_def)
  note W = solver_wf_m7D[OF m7]
  have rep: "solver_rep u p ?cP" and xlen: "x < length (cst.wl c)" using pp by (simp_all add: pphys_def)
  have aw: "arena_wf (ar ?cP)" using W(6) by (simp add: W5_def)
  have nvb: "nv c < 1073741823" using W(1) by (simp add: W0_def ms_int_max_def)
  have vb: "valid_lit (nv c) (wblk ?w)" using W5_clause(3)[OF W(6) F(8)] F(10) by blast
  have rb: "- (2^31) ≤ wblk ?w" "wblk ?w < 2^31" using valid_lit_idx[OF vb] vb nvb by (auto simp: valid_lit_def)
  have lb: "lit_of blocker = wblk ?w" using sint_word_of_int_32[OF rb] by (simp add: bl wenc_def)
  have nf: "¬ failed ?cP" using W(1) by (simp add: W0_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using loc by (auto simp: sloc_def)
  define t1 where "t1 = heap_MsLbool_C_update (λh. h(vp := MsLbool_C (lit_value (ass c) (wblk ?w)))) u"
  have V: "ms_solver_value' p blocker vp ∙ u ⦃λr t. r = Result 1 ∧ t = t1⦄"
    using pg_value[OF rep nf _ vv, of blocker] lb vb by (simp add: t1_def)
  have lf1: "lframe (ptr_span vp) u t1"
    unfolding t1_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ vp] by auto
  have C1: "solver_rep t1 p ?cP ∧ heap_typing t1 = heap_typing u ∧ sstep u p (ptr_span vp) t1"
    unfolding t1_def by (rule lbool_cell_write[OF rep dj])
  have rep1: "solver_rep t1 p ?cP" using C1 by simp
  have pp1: "pphys t1 p lsts E x c Ph" by (rule pphys_frame[OF pp lf1 dj])
  have ty1: "∀a∈ptr_span vp. heap_typing t1 a = heap_typing u a" using C1 by simp
  have vv1: "IS_VALID(MsLbool_C) t1 vp" using vv C1 by simp
  have eqB: "ms_lbool_equal' (heap_MsLbool_C t1 vp) (MsLbool_C 0) = (if wblk ?w ∈ set (trail c) then 1 else 0)"
    using L_VAL(1)[OF W(1) W(2) vb] by (simp add: t1_def ms_lbool_equal'_spec true_lit_def)
  have jl: "unat j < length Ph" using ji il by simp
  have jen: "unat j < unat en" and ien: "unat i < unat en" using jl il en by simp_all
  have j1: "unat (j + 1) = Suc (unat j)" by (rule pg_unat_suc[OF jen])
  have i1: "unat (i + 1) = Suc (unat i)" by (rule pg_unat_suc[OF ien])
  define t2 where "t2 = heap_MsWatcher_C_map (E +⇩p int (unat j)) (λ_. heap_MsWatcher_C t1 (E +⇩p int (unat i))) t1"
  have PC: "IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat j)) ∧ IS_VALID(MsWatcher_C) t1 (E +⇩p int (unat i)) ∧
            pphys t2 p lsts E x c (Ph[unat j := ?w]) ∧ sstep t1 p {} t2"
    unfolding t2_def by (rule pphys_copy[OF pp1 jl il])
  have t2u: "heap_MsWatcher_C_map (E +⇩p uint j) (λ_. heap_MsWatcher_C t1 (E +⇩p uint i)) t1 = t2"
    unfolding t2_def uint_nat by simp
  have st2: "sstep u p (ptr_span vp) t2 ∧ (∀a∈ptr_span vp. heap_typing t2 a = heap_typing u a)"
    by (rule lstep_trans[OF C1[THEN conjunct2, THEN conjunct2] ty1 PC[THEN conjunct2, THEN conjunct2, THEN conjunct2] loc])
  have BP: "pinv c0 Q pl p lsts E en t2 (cfl, i + 1, j + 1)" if bt: "wblk ?w ∈ set (trail c)"
  proof -
    let ?Ph2 = "Ph[unat j := ?w]"
    have tk: "take (unat (j + 1)) ?Ph2 = ?K @ [?w]" using jl j1 by (simp add: take_Suc_conv_app_nth)
    have dk: "drop (unat (i + 1)) ?Ph2 = ?P" using i1 ji by simp
    have pi2: "PI c pl (take (unat (j + 1)) ?Ph2) (drop (unat (i + 1)) ?Ph2)"
      using step_blocker_true[OF pi' bt] tk dk by simp
    show ?thesis unfolding pinv_def prod.case
      by (intro exI[of _ c] exI[of _ ?Ph2]) (use PC xl en ji i1 j1 il pr pi2 qq cf in simp)
  qed
  show ?thesis
    unfolding pg_body_fold
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF V])
    apply (elim conjE)
    apply hypsubst
    apply simp
    apply runs_to_vcg
    subgoal using PC unfolding uint_nat by simp
    subgoal using st2 by (simp add: t2u)
    subgoal using ty1 by simp
    subgoal using PC by (auto simp: t2u pphys_def)
    subgoal premises H using BP H[unfolded eqB] i1 by (simp add: t2u split: if_splits)
    subgoal using i1 by simp
    subgoal premises H
    proof -
      have nb: "wblk ?w ∉ set (trail c)" using H[unfolded eqB] by (simp split: if_splits)
      have arr: "?r ∈ arefs (ar ?cP)" using W5_alive[OF W(6) F(8)] by (simp add: alive_def)
      have rd: "MsWatcher_C.reference_C (heap_MsWatcher_C t1 (E +⇩p uint i)) = ?r"
        using pphys_read(6)[OF pp1 il] unfolding uint_nat by (simp add: wenc_def)
      have ag: "ms_arena_get' (sar p) ?r t1 = Some (cpt t1 (sar p) (ar c) ?r)"
        using ms_arena_get'_spec[OF solver_rep_arena[OF rep1] aw] arr by simp
      let ?cp = "cpt t1 (sar p) (ar c) ?r"
      have clP: "clits ?cP ?r = ?L" by (simp add: clits_def cl_def)
      have aP: "ar ?cP = ar c" by simp
      note LR = pg_lits_read[OF rep1 aw arr, unfolded clP aP]
      have len2: "2 ≤ length ?L" by (rule W5_clause(1)[OF W(6) F(8)])
      have k0: "0 < length ?L" using len2 by linarith
      have sz: "¬ MsIntVec_C.size_C (literals_C (heap_MsClause_C t1 ?cp)) < 2"
        using LR(3) LR(4) len2 by (simp add: word_less_nat_alt)
      have fl: "lit_of (ms_lit_neg' lp) = lit_neg pl" using lp by (simp add: ms_lit_neg'_spec)
      let ?lits = "MsIntVec_C.data_C (heap_MsIntVec_C t1 (lits_of ?cp))"
      have BF: "pg_bfin p lsts E en lp cfl i j ?r ?lits ?cp (lit_of (ms_lit_neg' lp)) blocker vp ∙ t1' ⦃λres t.
           sstep u p (ptr_span vp) t ∧ (∀a∈ptr_span vp. heap_typing t a = heap_typing u a) ∧ (∃cs'. solver_rep t p cs') ∧
           (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
        if a: "sstep t1 p {} t1'" "heap_typing t1' = heap_typing t1" "heap_MsIntVec_C t1' = heap_MsIntVec_C t1"
          "pphys t1' p lsts E x c' Ph" "PI c' pl ?K (?w # ?P)" "clits c' ?r ! 1 = lit_neg pl" "prel2 c c'"
          "qh c' = qh c" "trail c' = trail c" "cpt t1' (sar p) (ar c') ?r = ?cp"
        for t1' c'
      proof -
        have st1: "sstep u p (ptr_span vp) t1' ∧ (∀a∈ptr_span vp. heap_typing t1' a = heap_typing u a)"
          by (rule lstep_trans[OF C1[THEN conjunct2, THEN conjunct2] ty1 a(1) loc])
        have loc1: "sloc t1' p (ptr_span vp)" by (rule pg_sloc_step[OF st1[THEN conjunct1] st1[THEN conjunct2] loc])
        have vv2: "IS_VALID(MsLbool_C) t1' vp" using vv1 a(2) by simp
        have pi1: "PI c' pl (take (unat j) Ph) (drop (unat i) Ph)" using a(5) dr by simp
        have nb': "wblk ?w ∉ set (trail c')" using nb a(9) by simp
        have cl1: "?cp = cpt t1' (sar p) (ar c') ?r" using a(10) by simp
        have li1: "?lits = MsIntVec_C.data_C (heap_MsIntVec_C t1' (lits_of ?cp))" using a(3) by simp
        have pr1: "prel2 c0 c'" by (rule prel2_trans[OF pr a(7)])
        have q1: "qh c' = Q" using a(8) qq by simp
        show ?thesis
          apply (rule runs_to_weaken[OF pg_bfin_spec[OF a(4) pi1 il ji en refl a(6) lb nb' lp xl cl1 li1 fl cf vv2 loc1 pr1 q1]])
          using pg_sstep_trans_X[OF st1[THEN conjunct1] st1[THEN conjunct2] _ loc] st1 by auto
      qed
      show ?thesis
        apply (rule exI[of _ "cpt t1 (sar p) (ar c) ?r"])
        apply (rule conjI)
        subgoal using ag rd by simp
        apply runs_to_vcg
        subgoal by (rule LR(1))
        subgoal premises H using LR(2) H by simp
        subgoal premises H using sz H by simp
        subgoal by (rule LR(1))
        subgoal using LR(5)[OF k0] LR(3) by simp
        apply (simp only: rd LR(3))
        apply (rule runs_to_weaken[OF pg_bswap_spec[OF pp1 pi' refl refl refl fl]])
        apply (elim exE conjE)
        subgoal for res t1' c' using BF[of t1' c'] by simp
        done
    qed
    done
qed


subsection ‹The iteration with its local ‹value››

lemma pg_iter_spec:
  assumes inv: "pinv c0 Q pl p lsts E en u (cfl, i, j)" and lt: "i < en" and lp: "lit_of lp = pl"
  shows "pg_iter p lsts E en lp (cfl, i, j) ∙ u ⦃λres t. sstep u p {} t ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧
     (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  obtain c Ph where pp: "pphys u p lsts E (nat pl) c Ph" and en: "length Ph = unat en" and ji: "unat j ≤ unat i"
      and pr: "prel2 c0 c" and md: "(cfl = 0xFFFFFFFF ∧ qh c = Q ∧ PI c pl (take (unat j) Ph) (drop (unat i) Ph)) ∨
        (i = en ∧ (∃qc. CM c cfl qc) ∧ cst.wl c ! nat pl = (take (unat j) Ph, False))"
    using inv unfolding pinv_def by auto
  have cf: "cfl = 0xFFFFFFFF" and qq: "qh c = Q" and pi: "PI c pl (take (unat j) Ph) (drop (unat i) Ph)"
    using md lt by auto
  have il: "unat i < length Ph" using lt en by (simp add: word_less_nat_alt)
  let ?cP = "c⦇wl := (cst.wl c)[nat pl := (Ph, False)]⦈"
  have rep: "solver_rep u p ?cP" using pp by (simp add: pphys_def)
  note R = pphys_read[OF pp]
  have gv: "IS_VALID(MsWatcher_C) u (E +⇩p uint i)" using R(5)[OF il] unfolding uint_nat by simp
  have bv: "blocker_C (heap_MsWatcher_C u (E +⇩p uint i)) = blocker_C (wenc (Ph ! unat i))"
    using R(6)[OF il] unfolding uint_nat by simp
  let ?R = "λres t. (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ unat i < unat (fst (snd v))) ∧
                    (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)"
  show ?thesis
    unfolding pg_iter_def prod.case
    apply runs_to_vcg
    subgoal by (rule gv)
    apply (simp only: bv)
    apply (simp only: One_nat_def[symmetric])
    subgoal premises P1 for d ptr vs
      apply (rule runs_to_weaken[OF pg_lbool_wrap[OF rep P1(1), where Y="{}" and R="?R"]])
      subgoal premises Q1 for s1
      proof -
        have dj0: "ptr_span ptr ∩ sfp u p = {}" using Q1(2) Q1(5) by (auto simp: sloc_def)
        have pp1: "pphys s1 p lsts E (nat pl) c Ph" by (rule pphys_frame[OF pp Q1(6) dj0])
        show ?thesis
          by (rule runs_to_weaken[OF pg_body_spec[OF pp1 pi il ji en refl lp refl cf Q1(3) Q1(5) pr qq]]) simp
      qed
      subgoal premises H for r t
      proof -
        have "pinv c0 Q pl p lsts E en (heap_MsLbool_C.stack_ptr_release 1 ptr t) v"
          if "pinv c0 Q pl p lsts E en t v" for v
          by (rule pinv_frame[OF that H(3)]) (use H(2) in blast)
        moreover have "Dead t p ⟹ Dead (heap_MsLbool_C.stack_ptr_release 1 ptr t) p"
          using Dead_frame[OF _ H(3)] H(2) by (auto simp: Dead_def)
        ultimately show ?thesis using H(1) by auto
      qed
      subgoal by simp
      done
    done
qed


subsection ‹The inner loop›

lemma pg_inner_spec:
  assumes inv: "pinv c0 Q pl p lsts E en u (cfl, i, j)" and lp: "lit_of lp = pl"
  shows "whileLoop (λ(cfl, i, j) s. i < en) (pg_iter p lsts E en lp) (cfl, i, j) ∙ u ⦃λres t. sstep u p {} t ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v ∧ fst (snd v) = en) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  define I where "I = (λ(res :: (8 word option, 32 word × 64 word × 64 word) exception_or_result) t. sstep u p {} t ∧
     (∀v. res = Result v ⟶ pinv c0 Q pl p lsts E en t v) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ Dead t p))"
  have ie: "unat (fst (snd v)) ≤ unat en" if "pinv c0 Q pl p lsts E en t v" for t v
    using that unfolding pinv_def by (auto split: prod.splits)
  show ?thesis
    apply (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ((cfl, i, j), t). unat en - unat i)"])
    subgoal premises P for a t
    proof -
      obtain cf i' j' where a: "a = (cf, i', j')" by (cases a)
      have it: "pinv c0 Q pl p lsts E en t (cf, i', j')" and st: "sstep u p {} t" using P(1) a unfolding I_def by auto
      have lt: "i' < en" using P(2) a by simp
      have le: "unat i' < unat en" using lt by (simp add: word_less_nat_alt)
      show ?thesis unfolding a
        apply (rule runs_to_weaken[OF pg_iter_spec[OF it lt lp]])
        using sstep_trans[OF st] ie le unfolding I_def by (fastforce split: prod.splits)
    qed
    subgoal premises P for a t
    proof -
      obtain cf i' j' where a: "a = (cf, i', j')" by (cases a)
      have it: "pinv c0 Q pl p lsts E en t (cf, i', j')" and st: "sstep u p {} t" using P(1) a unfolding I_def by auto
      have "¬ i' < en" using P(2) a by simp
      then have "unat i' = unat en" using ie[OF it] by (simp add: word_less_nat_alt)
      then have "i' = en" by (rule word_unat.Rep_eqD)
      then show ?thesis using it st a by simp
    qed
    subgoal premises P for e t using P unfolding I_def by simp
    subgoal by simp
    subgoal using inv unfolding I_def by simp
    done
qed

end
