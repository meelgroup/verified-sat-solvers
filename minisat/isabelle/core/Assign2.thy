(* Layer 2 (continued): C-level specifications of ms_solver_unchecked_enqueue,
   ms_solver_enqueue and ms_solver_cancel_until (c/minisat_assign.c,
   isabelle/INVARIANTS.md 3.2.10-3.2.12) over the AutoCorres2 abstraction.
   Success post-states represent the pure steps enq / cancel of
   Assign_Steps.thy; failure paths end in Dead (solver_fail). *)
theory Assign2
  imports Assign
begin

section ‹3.2.10 ‹ms_solver_unchecked_enqueue››

text ‹The write part (lines 220-223) as a constant.›
definition uenq_wr :: "MsSolver_C ptr ⇒ MsLit_C ⇒ 32 word ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "uenq_wr p l r ≡
         do {
            var ← gets_the (ms_lit_var' l);
            ret'_Bool'1 ← return (ms_lit_sign' l);
            guard (λs. IS_VALID(MsSolver_C) s p);
            guard
             (λs.
                 IS_VALID(32 word) s
                  (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C
                      (assigns_C (heap_MsSolver_C s p)) +⇩p
                     var)));
            modify
             (λs.
                 heap_w32_update
                  (λa.
                      a(PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C
                           (assigns_C (heap_MsSolver_C s p)) +⇩p
                          var) :=
                          UCAST(8 → 32) ret'_Bool'1))
                  s);
            guard
             (λs.
                 IS_VALID(32 word) s
                  (MsCRefVec_C.data_C
                    (reasons_C (heap_MsSolver_C s p)) +⇩p
                   var));
            modify
             (λs.
                 heap_w32_update
                  (λa.
                      a(MsCRefVec_C.data_C
                         (reasons_C (heap_MsSolver_C s p)) +⇩p
                        var :=
                          r))
                  s);
            guard
             (λs.
                 IS_VALID(32 word) s
                  (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C
                      (levels_C (heap_MsSolver_C s p)) +⇩p
                     var)));
            modify
             (λs.
                 heap_w32_update
                  (λa.
                      a(PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C
                           (levels_C (heap_MsSolver_C s p)) +⇩p
                          var) :=
                          UCAST(64 → 32)
                           (MsIntVec_C.size_C
                             (trail_lim_C (heap_MsSolver_C s p)))))
                  s);
            guard
             (λs.
                 IS_VALID(32 word) s
                  (PTR_COERCE(32 signed word → 32 word)
                    (MsIntVec_C.data_C
                      (trail_C (heap_MsSolver_C s p)) +⇩p
                     uint
                      (MsIntVec_C.size_C
                        (trail_C (heap_MsSolver_C s p))))));
            modify
             (λs.
                 heap_w32_update
                  (λa.
                      a(PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C
                           (trail_C (heap_MsSolver_C s p)) +⇩p
                          uint
                           (MsIntVec_C.size_C
                             (trail_C (heap_MsSolver_C s p)))) :=
                          UCAST(32 signed → 32) (x_C l)))
                  s);
            modify
             (λs.
                 heap_MsSolver_C_map p
                  (λ_.
                      trail_C_update
                       (MsIntVec_C.size_C_update (λa. a + 1))
                       (heap_MsSolver_C s p))
                  s);
            return 1
          }"

lemmas uenq_fold = ms_solver_unchecked_enqueue'_def[folded uenq_wr_def]

lemma rep_sstep_eq: "solver_rep u p a ⟹ sstep t p X u ⟹ a = b ⟹ solver_rep u p b ∧ sstep t p X u"
  by simp

text ‹A write into the first spare cell followed by a size increment (a push).›
lemma solver_rep_ivec_push_cell:
  fixes y :: "32 word"
  assumes rep: "solver_rep s p cs" and f: "f ≠ IAssigns"
      and lt: "length (iget f cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)))"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int (length (iget f cs)))"
  defines "t1 ≡ heap_w32_update (λh. h(c := y)) s"
  defines "t ≡ heap_MsSolver_C_map p (λ_. isfld f (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C t1 p)) t1"
  shows "IS_VALID(32 word) s c ∧ solver_rep t p (iupd f (λxs. xs @ [sint y]) cs) ∧ sstep s p {} t"
proof -
  have k0: "0 ≤ int (length (iget f cs))" by simp
  have k1: "length (iget f cs) ≤ nat (int (length (iget f cs)))" by simp
  have k2: "nat (int (length (iget f cs))) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)))"
    using lt by simp
  have s4: "IS_VALID(32 word) s c ∧ heap_w32 t1 c = y ∧ solver_rep t1 p cs ∧ sstep s p {} t1"
    unfolding t1_def c_def by (rule solver_rep_ivec_spare[OF rep k0 k1 k2])
  have hv: "heap_MsIntVec_C t1 (ivp p f) = heap_MsIntVec_C s (ivp p f)" by (simp add: t1_def)
  have lt1: "length (iget f cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 (ivp p f)))"
    using lt hv by simp
  have s5: "solver_rep t p (iupd f (λxs. xs @ [sint (heap_w32 t1 c)]) cs) ∧ sstep t1 p {} t"
    using solver_rep_ivec_size_inc[OF s4[THEN conjunct2, THEN conjunct2, THEN conjunct1] f lt1]
    unfolding t_def hv c_def by simp
  show ?thesis using s4 s5 sstep_trans[of s p t1 "{}" t] by simp
qed

lemma uenq_wr_spec:
  assumes rep: "solver_rep t p cs" and nn: "0 ≤ lit_of l" and vl: "lit_var (lit_of l) < nv cs"
    and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and tc: "length (trail cs) < tcap cs" and d: "dl cs < 2^31"
  shows "uenq_wr p l r ∙ t ⦃λres u. res = Result 1 ∧ solver_rep u p (enq cs (lit_of l) r) ∧ sstep t p {} u⦄"
proof -
  let ?v = "lit_var (lit_of l)"
  have lv: "ms_lit_var' l s' = Some (int ?v)" for s' by (rule ms_lit_var'_spec[OF nn])
  have k0: "0 ≤ int ?v" by simp
  have nv: "nv cs = length (ass cs)" by (rule solver_rep_nv[OF rep])
  have ka: "nat (int ?v) < length (iget IAssigns cs)" using vl nv by simp
  have kr: "⋀g. nat (int ?v) < length (cget CReasons (iupd IAssigns g cs))" using vl lr by simp
  have kl: "⋀g h. nat (int ?v) < length (iget ILevels (cupd CReasons h (iupd IAssigns g cs)))"
    using vl ll by simp
  have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrail))) = length (trail cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
  have tu: "uint (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrail))) = int (length (trail cs))"
    using tl by (simp add: uint_nat)
  have tcp: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs"
    by (rule solver_rep_tcap[OF rep])
  have dlu: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrailLim))) = dl cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct1]] by (simp add: dl_def)
  have dls: "sint (UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrailLim)))) = int (dl cs)"
  proof -
    have "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrailLim))) < 2^31" using dlu d by simp
    from sint_ucast_64_32[OF this] show ?thesis unfolding dlu .
  qed
  have sg: "sint (UCAST(8 → 32) (ms_lit_sign' l)) = (if lit_sign (lit_of l) then 1 else 0)"
    by (simp add: ms_lit_sign'_spec)
  note s1 = solver_rep_ivec_set[OF rep k0 ka, of "UCAST(8 → 32) (ms_lit_sign' l)"]
  note s2 = solver_rep_cvec_set[OF s1[THEN conjunct2, THEN conjunct1] k0 kr, of r]
  note s3 = solver_rep_ivec_set[OF s2[THEN conjunct2, THEN conjunct1] k0 kl,
              of "UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrailLim)))"]
  have kt: "⋀g h g2 f1 f2 f3. length (iget ITrail (iupd ILevels g2 (cupd CReasons h (iupd IAssigns g cs)))) <
      unat (MsIntVec_C.capacity_C (heap_MsIntVec_C (heap_w32_update f3 (heap_w32_update f2 (heap_w32_update f1 t))) (ivp p ITrail)))"
    using tcp tc by simp
  have ft: "ITrail ≠ IAssigns" by simp
  note s4 = solver_rep_ivec_push_cell[OF s3[THEN conjunct2, THEN conjunct1] ft kt, of "UCAST(32 signed → 32) (x_C l)"]
  have eq: "iupd ITrail (λxs. xs @ [sint (UCAST(32 signed → 32) (x_C l))])
              (iupd ILevels (λxs. xs[nat (int ?v) := sint (UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp p ITrailLim))))])
                (cupd CReasons (λxs. xs[nat (int ?v) := r])
                  (iupd IAssigns (λxs. xs[nat (int ?v) := sint (UCAST(8 → 32) (ms_lit_sign' l))]) cs))) =
            enq cs (lit_of l) r"
    unfolding dls sg by (simp add: enq_def sint_ucast_s32_32 dl_def)
  note st = sstep_trans[OF s1[THEN conjunct2, THEN conjunct2] sstep_trans[OF s2[THEN conjunct2, THEN conjunct2]
              sstep_trans[OF s3[THEN conjunct2, THEN conjunct2] s4[THEN conjunct2, THEN conjunct2]]]]
  note fin = rep_sstep_eq[OF s4[THEN conjunct2, THEN conjunct1] st eq]
  show ?thesis
    unfolding uenq_wr_def
    apply runs_to_vcg
    using lv solver_rep_valid[OF rep] apply simp_all
    apply runs_to_vcg
    using s1 s2 s3 s4 tu fin apply simp_all
    done
qed


subsection ‹Steps that keep a local stack cell›

definition sloc :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ bool" where
  "sloc s p X ≡ ∀x∈X. x ∉ sfp s p ∧ fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"

lemma sstep_out_sfp:
  assumes st: "sstep s1 p X t" and loc: "sloc s1 p X"
  shows "∀x∈X. x ∉ sfp t p"
proof -
  obtain B where b: "sfresh s1 (sfp s1 p) B" "sfp t p ⊆ sfp s1 p ∪ B" using st by (auto simp: sstep_def)
  show ?thesis using b loc by (auto simp: sfresh_def sloc_def)
qed

lemma lstep_trans:
  assumes 1: "sstep s1 p X t" and ty: "∀x∈X. heap_typing t x = heap_typing s1 x"
    and 2: "sstep t p {} u" and loc: "sloc s1 p X"
  shows "sstep s1 p X u ∧ (∀x∈X. heap_typing u x = heap_typing s1 x)"
proof -
  have "∀x∈X. x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  proof
    fix x assume x: "x ∈ X"
    have nf: "x ∉ stack_free (heap_typing s1)" and fs: "fst (heap_typing s1 x)" using loc x by (auto simp: sloc_def)
    have "x ∉ stack_free (heap_typing t)"
      using stack_free_pt[of x "heap_typing t" "heap_typing s1"] ty x nf by auto
    then show "x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using sstep_out_sfp[OF 1 loc] x ty fs by auto
  qed
  from sstep_trans_local[OF 1 2 this] show ?thesis using ty by simp
qed

lemma lbool_cell_write:
  fixes v :: MsLbool_C
  assumes rep: "solver_rep s p cs" and dj: "ptr_span ptr ∩ sfp s p = {}"
  defines "t ≡ heap_MsLbool_C_update (λh. h(ptr := v)) s"
  shows "solver_rep t p cs ∧ heap_typing t = heap_typing s ∧ sstep s p (ptr_span ptr) t"
proof -
  have fr: "lframe (ptr_span ptr) s t"
    unfolding t_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ ptr] by auto
  have r: "solver_rep t p cs ∧ sfp t p = sfp s p" by (rule solver_rep_frame[OF rep fr dj])
  have st: "sstep s p (ptr_span ptr) t" by (rule sstepI[OF fr, where B="{}"]) (use r in ‹auto simp: sfresh_def›)
  show ?thesis using r st by (simp add: t_def)
qed

lemma fail_local:
  assumes rep: "solver_rep t p cs" and st: "sstep s1 p X t" and ty: "∀x∈X. heap_typing t x = heap_typing s1 x"
    and loc: "sloc s1 p X" and R: "⋀u. Dead u p ⟹ R (Result 0) u"
  shows "solver_fail' p ∙ t ⦃λr u. sstep s1 p X u ∧ (∀x∈X. heap_typing u x = heap_typing s1 x) ∧
                                  (∃cs'. solver_rep u p cs') ∧ R r u⦄"
  apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
  using lstep_trans[OF st ty _ loc] R by blast

definition uenq_ok :: "cst ⇒ MsLit_C ⇒ 32 word ⇒ bool" where
  "uenq_ok cs l r ⟷ ¬ failed cs ∧ 0 ≤ lit_of l ∧ lit_var (lit_of l) < nv cs ∧
     lbool_eq (lit_value (ass cs) (lit_of l)) 2 ∧ length (trail cs) < tcap cs ∧
     (r = cref_undef ∨ r ∈ arefs (ar cs))"

lemma solver_cpt_nn:
  "solver_rep s p cs ⟹ arena_wf (ar cs) ⟹ r ∈ arefs (ar cs) ⟹ cpt s (sar p) (ar cs) r ≠ NULL"
  using arena_rep_cpt(1)[OF solver_rep_arena] clause_rep_valid core.ptr_valid.ptr_valid_c_guard c_guard_NULL
  by blast

lemma ms_solver_unchecked_enqueue'_spec:
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and aw: "arena_wf (ar cs)" and d: "dl cs < 2^31"
  shows "ms_solver_unchecked_enqueue' p l r ∙ s ⦃λres t. sstep s p {} t ∧
     (if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r)
      else res = Result 0 ∧ Dead t p)⦄"
proof -
  let ?R = "λres t. if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r)
                     else res = Result 0 ∧ Dead t p"
  have Rst: "?R res t'" if "?R res t" "lframe (ptr_span ptr) t t'" "ptr_span ptr ∩ sfp t p = {}"
    for res :: "(unit, 8 word) exception_or_result" and t t' and ptr :: "MsLbool_C ptr"
    using that solver_rep_frame[of t p _ "ptr_span ptr" t'] Dead_frame[of t p "ptr_span ptr" t']
    by (auto split: if_splits)
  show ?thesis
    unfolding uenq_fold
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal for d ptr vs
      apply (rule runs_to_weaken[OF lbool_stack_wrap[OF rep, where R="?R"]])
         apply assumption
        defer
        apply (erule (2) Rst)
       apply blast
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p cs" by (rule P)
        have v1: "IS_VALID(MsLbool_C) s1 ptr" by (rule P)
        have dj1: "ptr_span ptr ∩ sfp s1 p = {}" by (rule P)
        have lc1: "∀x∈ptr_span ptr. fst (heap_typing s1 x) ∧ x ∉ stack_free (heap_typing s1)" by (rule P)
        have loc: "sloc s1 p (ptr_span ptr)" using dj1 lc1 by (auto simp: sloc_def)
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
            apply (all ‹(rule runs_to_weaken[OF uenq_wr_spec[OF r2 nn(1) nn(3) lr ll _ d]])?›)
            using lstep_trans[OF st2 ty2 _ loc] nn by (auto simp: uenq_ok_def cref_undef_def cap')
        qed
      qed
      done
    done
qed


lemma wf_dl_small:
  assumes "solver_wf cs" shows "dl cs < 2^31"
  using solver_wfD(1)[OF assms] by (simp add: W0_def ms_int_max_def)

lemma wf_uenq_ok:
  assumes wf: "solver_wf cs" and pre: "enq_pre cs (lit_of l)" and rs: "reason_ok cs (lit_of l) r"
  shows "uenq_ok cs l r"
proof -
  note W = solver_wfD[OF wf]
  have "r ≠ cref_undef ⟹ r ∈ arefs (ar cs)" by (rule enq_reason_in_arena[OF W(6) rs])
  then show ?thesis
    using wf_not_failed[OF wf] pre enq_value_undef[OF W(1,2) pre] enq_trail_room[OF W(1,2) pre]
    by (auto simp: uenq_ok_def enq_pre_def valid_lit_def)
qed

text ‹With the invariant and the caller's obligations (‹enq_pre›, ‹reason_ok›,
  root entailment) the call succeeds and gives the invariant and the
  abstraction of the new state (‹enq_wf›, ‹enq_AINV›, ‹enq_alpha›).›
corollary ms_solver_unchecked_enqueue'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and pre: "enq_pre cs (lit_of l)"
    and rs: "reason_ok cs (lit_of l) r" and ai: "AINV F0 cs"
    and root: "ok cs ⟹ dl cs = 0 ⟹ F0 ⊨c [lit_of l]"
  shows "ms_solver_unchecked_enqueue' p l r ∙ s ⦃λres t.
     res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r) ∧ solver_wf (enq cs (lit_of l) r) ∧
     AINV F0 (enq cs (lit_of l) r) ∧
     α (enq cs (lit_of l) r) =
       (if dl cs = 0 then (α cs)⦇root := root (α cs) @ [lit_of l], trl := trl (α cs) @ [lit_of l]⦈
        else (α cs)⦇trl := trl (α cs) @ [lit_of l]⦈) ∧
     sstep s p {} t⦄"
proof -
  note W = solver_wfD[OF wf]
  have w0: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs" using W(1) by (simp_all add: W0_def)
  have aw: "arena_wf (ar cs)" using W(6) by (simp add: W5_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_unchecked_enqueue'_spec[OF rep w0 aw wf_dl_small[OF wf]]])
    using wf_uenq_ok[OF wf pre rs] enq_wf[OF wf pre rs] enq_AINV[OF wf pre ai root] enq_alpha[OF W(3)]
    by simp
qed

section ‹3.2.11 ‹ms_solver_enqueue››

lemma ms_solver_enqueue'_spec:
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and aw: "arena_wf (ar cs)" and d: "dl cs < 2^31"
  shows "ms_solver_enqueue' p l r ∙ s ⦃λres t. sstep s p {} t ∧
     (if failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l) then res = Result 0 ∧ Dead t p
      else if ¬ lbool_eq (lit_value (ass cs) (lit_of l)) 2
      then res = (if lbool_eq (lit_value (ass cs) (lit_of l)) 1 then Result 0 else Result 1) ∧
           solver_rep t p cs
      else if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r)
      else res = Result 0 ∧ Dead t p)⦄"
proof -
  let ?R = "λres t. if failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l) then res = Result 0 ∧ Dead t p
      else if ¬ lbool_eq (lit_value (ass cs) (lit_of l)) 2
      then res = (if lbool_eq (lit_value (ass cs) (lit_of l)) 1 then Result 0 else Result 1) ∧
           solver_rep t p cs
      else if uenq_ok cs l r then res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r)
      else res = Result 0 ∧ Dead t p"
  have Rst: "?R res t'" if "?R res t" "lframe (ptr_span ptr) t t'" "ptr_span ptr ∩ sfp t p = {}"
    for res :: "(unit, 8 word) exception_or_result" and t t' and ptr :: "MsLbool_C ptr"
    using that solver_rep_frame[of t p _ "ptr_span ptr" t'] Dead_frame[of t p "ptr_span ptr" t']
    by (auto split: if_splits)
  show ?thesis
    unfolding ms_solver_enqueue'_def
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal for d ptr vs
      apply (rule runs_to_weaken[OF lbool_stack_wrap[OF rep, where R="?R"]])
         apply assumption
        defer
        apply (erule (2) Rst)
       apply blast
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p cs" by (rule P)
        have v1: "IS_VALID(MsLbool_C) s1 ptr" by (rule P)
        have dj1: "ptr_span ptr ∩ sfp s1 p = {}" by (rule P)
        have lc1: "∀x∈ptr_span ptr. fst (heap_typing s1 x) ∧ x ∉ stack_free (heap_typing s1)" by (rule P)
        have loc: "sloc s1 p (ptr_span ptr)" using dj1 lc1 by (auto simp: sloc_def)
        have out: "¬ failed cs ⟹ 0 ≤ lit_of l ⟹ lit_var (lit_of l) < nv cs ⟹ IS_VALID(MsLbool_C) s1 ptr"
          using v1 by simp
        note val = ms_solver_value'_spec[OF r1 out]
        show ?thesis
        proof (cases "failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l)")
          case True
          have vs: "ms_solver_value' p l ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
            by (rule runs_to_weaken[OF val]) (use True in ‹auto split: if_splits›)
          show ?thesis
            supply runs_to_weaken[OF vs, runs_to_vcg]
            apply runs_to_vcg
            apply simp_all
            apply (all ‹(rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])?›)
            using True by (auto simp: Dead_def)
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
          have eqv: "⋀k. ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C k) = (if lbool_eq ?v0 k then 1 else 0)"
            by (simp add: ms_lbool_equal'_spec)
          note ue = ms_solver_unchecked_enqueue'_spec[OF r2 lr ll aw d, of l r]
          show ?thesis
            supply runs_to_weaken[OF vs, runs_to_vcg]
            apply runs_to_vcg
            using solver_rep_valid[OF r1] apply (simp_all add: eqv)
            apply (all ‹(rule runs_to_weaken[OF ue])?›)
            using lstep_trans[OF st2 ty2 _ loc] st2 ty2 r2 nn False
            by (auto simp: Dead_def split: if_splits)
        qed
      qed
      done
    done
qed


text ‹On a well-formed state the value lookup cannot fail; an assigned literal
  gives its truth value without a state change (‹failed› is not set for a
  false literal, INVARIANTS 3.2.11), an unassigned one is enqueued.›
corollary ms_solver_enqueue'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and vl: "valid_lit (nv cs) (lit_of l)"
    and rs: "¬ assigned cs (lit_var (lit_of l)) ⟹ reason_ok cs (lit_of l) r" and ai: "AINV F0 cs"
    and root: "¬ assigned cs (lit_var (lit_of l)) ⟹ ok cs ⟹ dl cs = 0 ⟹ F0 ⊨c [lit_of l]"
  shows "ms_solver_enqueue' p l r ∙ s ⦃λres t. sstep s p {} t ∧
     (if assigned cs (lit_var (lit_of l))
      then res = (if false_lit cs (lit_of l) then Result 0 else Result 1) ∧ solver_rep t p cs
      else res = Result 1 ∧ solver_rep t p (enq cs (lit_of l) r) ∧ solver_wf (enq cs (lit_of l) r) ∧
           AINV F0 (enq cs (lit_of l) r))⦄"
proof -
  note W = solver_wfD[OF wf]
  have w0: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs" using W(1) by (simp_all add: W0_def)
  have aw: "arena_wf (ar cs)" using W(6) by (simp add: W5_def)
  have pre: "¬ assigned cs (lit_var (lit_of l)) ⟹ enq_pre cs (lit_of l)" using vl by (simp add: enq_pre_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_enqueue'_spec[OF rep w0 aw wf_dl_small[OF wf]]])
    subgoal premises P for res t
    proof (cases "assigned cs (lit_var (lit_of l))")
      case True
      then show ?thesis using P wf_not_failed[OF wf] vl L_VAL(2,3)[OF W(1,2) vl] by (simp add: valid_lit_def)
    next
      case False
      then show ?thesis
        using P wf_not_failed[OF wf] vl L_VAL(3)[OF W(1,2) vl] wf_uenq_ok[OF wf pre[OF False] rs[OF False]]
              enq_wf[OF wf pre[OF False] rs[OF False]] enq_AINV[OF wf pre[OF False] ai root[OF False]]
        by (simp add: valid_lit_def)
    qed
    done
qed


section ‹3.2.12 ‹ms_solver_cancel_until››

subsection ‹Word facts›

lemma bd_conv:
  assumes "0 ≤ k" "k < 2^31"
  shows "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int k :: 32 word))) = nat k"
proof -
  have u: "UCAST(32 → 32 signed) (word_of_int k :: 32 word) = word_of_int k"
    by (rule word_eqI) (simp add: bit_simps)
  have "SCAST(32 signed → 64) (word_of_int k :: 32 signed word) = (word_of_int k :: 64 word)"
    by (rule scast_wi) (use assms in simp_all)
  then show ?thesis unfolding u using wi64_unat[of k] assms by simp
qed

lemma lev_conv:
  assumes "0 ≤ k" "k < 2^31"
  shows "unat (SCAST(32 signed → 64) (word_of_int k :: 32 signed word)) = nat k"
  using scast_wi[of k] wi64_unat[of k] assms by simp

subsection ‹The loop as partial folds›

lemma cancel_ass_full [simp]: "cancel_ass cs (length (trail cs)) = ass cs"
  by (simp add: cancel_ass_def)

lemma cancel_pol_full [simp]: "cancel_pol cs (length (trail cs)) = pol cs"
  by (simp add: cancel_pol_def)

lemma rev_upt_Suc: "i < n ⟹ rev [i..<n] = rev [Suc i..<n] @ [i]"
  by (simp add: upt_conv_Cons)

lemma cancel_ass_step:
  "i < length (trail cs) ⟹ cancel_ass cs i = (cancel_ass cs (Suc i))[lit_var (trail cs ! i) := 2]"
  by (simp add: cancel_ass_def rev_upt_Suc)

lemma cancel_pol_step:
  "i < length (trail cs) ⟹ cancel_pol cs i =
     (if phase_rule (phase_saving (cfg cs)) (nat (last (tlim cs))) i
      then (cancel_pol cs (Suc i))[lit_var (trail cs ! i) := (if lit_sign (trail cs ! i) then 1 else 0)]
      else cancel_pol cs (Suc i))"
  by (simp add: cancel_pol_def rev_upt_Suc)

text ‹Loop invariant (INVARIANTS 3.2.12): positions ‹[c, |M|)› are processed.›
definition cu_keys :: "cst ⇒ nat ⇒ int set" where
  "cu_keys cs c = {int (lit_var (trail cs ! i)) |i. c ≤ i ∧ i < length (trail cs) ∧ dec cs ! lit_var (trail cs ! i) ≠ 0}"

definition cu_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ nat ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "cu_inv s p cs b c u ⟷ b ≤ unat c ∧ unat c ≤ length (trail cs) ∧ sstep s p {} u ∧
     (∃H IX. solver_rep u p (cs⦇ass := cancel_ass cs (unat c), pol := cancel_pol cs (unat c), hp := H, hix := IX⦈) ∧
        heap_keys_ok H IX ∧ length IX = length (hix cs) ∧ set H = set (hp cs) ∪ cu_keys cs (unat c))"

lemma cu_keys_full [simp]: "cu_keys cs (length (trail cs)) = {}"
  by (auto simp: cu_keys_def)

lemma cu_keys_step:
  "i < length (trail cs) ⟹ cu_keys cs i =
     (if dec cs ! lit_var (trail cs ! i) ≠ 0 then insert (int (lit_var (trail cs ! i))) (cu_keys cs (Suc i))
      else cu_keys cs (Suc i))"
  unfolding cu_keys_def by (auto simp: le_eq_less_or_eq Suc_le_eq)

lemma cancel_heap_cu: "cancel_heap cs lev H IX ⟷
    heap_keys_ok H IX ∧ length IX = length (hix cs) ∧ set H = set (hp cs) ∪ cu_keys cs (nat (tlim cs ! lev))"
  by (simp add: cancel_heap_def cu_keys_def)

lemma cu_init:
  assumes rep: "solver_rep s p cs" and b: "b ≤ length (trail cs)"
    and c: "unat c = length (trail cs)"
  shows "cu_inv s p cs b c s"
  unfolding cu_inv_def using rep b c solver_keys_ok[OF rep]
  by (intro conjI exI[of _ "hp cs"] exI[of _ "hix cs"]) simp_all

lemma cu_final:
  assumes r: "solver_rep u p cs'" and bd: "unat bd ≤ length (trail cs')" and lv: "unat lw ≤ length (tlim cs')"
  defines "T1 ≡ heap_MsSolver_C_map p (λ_. qhead_C_update (λ_. bd) (heap_MsSolver_C u p)) u"
  defines "T2 ≡ heap_MsSolver_C_map p (λ_. trail_C_update (MsIntVec_C.size_C_update (λa. bd)) (heap_MsSolver_C T1 p)) T1"
  defines "T3 ≡ heap_MsSolver_C_map p (λ_. trail_lim_C_update (MsIntVec_C.size_C_update (λa. lw)) (heap_MsSolver_C T2 p)) T2"
  shows "solver_rep T3 p (tlim_update (take (unat lw)) (trail_update (take (unat bd)) (cs'⦇qh := unat bd⦈))) ∧
         sstep u p {} T3"
proof -
  have ae: "addr_eq (qhead_C_update (λ_. bd) (heap_MsSolver_C u p)) (heap_MsSolver_C u p)"
    by (simp add: addr_eq_def)
  note q = solver_rep_qhead_write[OF r, of bd]
  have r1: "solver_rep T1 p (cs'⦇qh := unat bd⦈)" and st1: "sstep u p {} T1"
    using q sstep_scalar_write[OF ae, of "{}"] by (simp_all add: T1_def)
  have k2: "unat bd ≤ length (iget ITrail (cs'⦇qh := unat bd⦈))" using bd by simp
  note w2 = solver_rep_ivec_size_write[OF r1 _ k2]
  have r2: "solver_rep T2 p (trail_update (take (unat bd)) (cs'⦇qh := unat bd⦈))" and st2: "sstep T1 p {} T2"
    using w2 by (simp_all add: T2_def)
  have k3: "unat lw ≤ length (iget ITrailLim (trail_update (take (unat bd)) (cs'⦇qh := unat bd⦈)))" using lv by simp
  note w3 = solver_rep_ivec_size_write[OF r2 _ k3]
  have r3: "solver_rep T3 p (tlim_update (take (unat lw)) (trail_update (take (unat bd)) (cs'⦇qh := unat bd⦈)))"
    and st3: "sstep T2 p {} T3"
    using w3 by (simp_all add: T3_def)
  show ?thesis using r3 sstep_trans[OF st1 sstep_trans[OF st2 st3]] by simp
qed

text ‹The tail of the loop body (lines 251-253: decision test, heap
  membership, insertion) as a constant.›
definition cu_tail :: "MsSolver_C ptr ⇒ int ⇒ 64 word ⇒ (8 word option, 64 word, lifted_globals) spec_monad" where
  "cu_tail p var c ≡ do {
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p var)));
     ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p var)) ≠ 0);
     ret ← liftE (condition (λs. ret)
              (do { ret'_Bool'1 ← gets_the (ms_heap_contains' (shp p) var);
                    return (if ret'_Bool'1 = 0 then (1::int) else 0) })
              (return 0));
     ret ← liftE (condition (λs. ret ≠ 0)
              (do { ret'_Bool'2 ← ms_heap_insert' (shp p) var;
                    return (if ret'_Bool'2 = 0 then (1::int) else 0) })
              (return 0));
     unless (ret = 0) (liftE (solver_fail' p) >>= throw);
     return (c - 1) }"

lemmas cu_fold = ms_solver_cancel_until'_def[folded cu_tail_def]

lemma cu_tail_spec:
  assumes rep: "solver_rep t p cs" and k: "0 ≤ v" "v < int (nv cs)" "v < 2^31"
    and ld: "length (dec cs) = nv cs" and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) = nv cs"
  shows "cu_tail p v c ∙ t ⦃λr u. sstep t p {} u ∧
     ((r = Result (c - 1) ∧ (∃H IX. solver_rep u p (cs⦇hp := H, hix := IX⦈) ∧ heap_keys_ok H IX ∧
          length IX = length (hix cs) ∧
          set H = (if dec cs ! nat v ≠ 0 then insert v (set (hp cs)) else set (hp cs)))) ∨
      (r = Exn 0 ∧ Dead u p))⦄"
proof -
  have k': "nat v < length (iget IDecision cs)" using k ld by simp
  note rd = solver_ivec_read[OF rep k(1) k', unfolded ivname.simps iget.simps]
  have dz: "(word_of_int (dec cs ! nat v) = (0 :: 32 word)) ⟷ dec cs ! nat v = 0"
    using rd by (metis word_sint.Rep_inject sint_0)
  have keys: "heap_keys_ok (hp cs) (hix cs)" by (rule solver_keys_ok[OF rep])
  have r0: "IS_VALID(MsSolver_C) t p" by (rule solver_rep_valid[OF rep])
  have wit: "∃H IX. solver_rep t p (cs⦇hp := H, hix := IX⦈) ∧ heap_keys_ok H IX ∧ length IX = length (hix cs) ∧
                    set H = set (hp cs)"
    using rep keys by (intro exI[of _ "hp cs"] exI[of _ "hix cs"]) simp
  show ?thesis
  proof (cases "dec cs ! nat v = 0")
    case D: True
    show ?thesis unfolding cu_tail_def
      apply runs_to_vcg
      using rd dz D wit by auto
  next
    case D: False
    show ?thesis
    proof (cases "v ∈ set (hp cs)")
      case M: True
      show ?thesis unfolding cu_tail_def
        supply contains_vcg[OF rep k(3), runs_to_vcg]
        apply runs_to_vcg
        using rd dz D wit M by (auto simp: insert_absorb)
    next
      case M: False
      show ?thesis unfolding cu_tail_def
        supply contains_vcg[OF rep k(3), runs_to_vcg] ins_vcg[OF rep k na lh, runs_to_vcg]
        apply runs_to_vcg
        using rd dz D M apply simp_all
        subgoal for ta
          apply (clarsimp simp: ins_post_def)
          subgoal for cs' by (rule runs_to_weaken[OF solver_fail'_after]) auto
          done
        subgoal by (auto simp: ins_post_def)
        subgoal by (auto simp: ins_post_def)
        done
    qed
  qed
qed

lemma solver_phase_read:
  "solver_rep s p cs ⟹ sint (phase_saving_C (heap_MsSolver_C s p)) = phase_saving (cfg cs)"
  using solver_rep_scalars_heap by (simp add: scalars_fields_def)

lemma cu_post:
  assumes P: "sstep U p {} t' ∧
     ((r = Result (c - 1) ∧ (∃H' IX'. solver_rep t' p (X⦇hp := H', hix := IX'⦈) ∧ heap_keys_ok H' IX' ∧
          length IX' = length (hix X) ∧
          set H' = (if dec X ! nat v ≠ 0 then insert v (set (hp X)) else set (hp X)))) ∨
      (r = Exn 0 ∧ Dead t' p))"
    and stU: "sstep s p {} U"
    and X: "⋀H' IX'. X⦇hp := H', hix := IX'⦈ = cs⦇ass := cancel_ass cs i, pol := cancel_pol cs i, hp := H', hix := IX'⦈"
    and hX: "hp X = H" "hix X = IX" "dec X = dec cs"
    and ko: "length IX = length (hix cs)" "set H = set (hp cs) ∪ cu_keys cs (Suc i)"
    and v: "v = int (lit_var (trail cs ! i))"
    and bi: "b ≤ i" and iM: "i < length (trail cs)" and ci: "unat c = Suc i"
  shows "(∀c'. r = Result c' ⟶ cu_inv s p cs b c' t') ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead t' p ∧ sstep s p {} t') ∧
         (∀b'. r = Result b' ⟶ unat b' < unat c)"
proof -
  have st: "sstep s p {} t'" using sstep_trans[OF stU] P by blast
  have c0: "c ≠ 0" using ci by auto
  have c1: "unat (c - 1) = i" using unat_minus_one[OF c0] ci by simp
  from P consider (ok) H' IX' where "r = Result (c - 1)" "solver_rep t' p (X⦇hp := H', hix := IX'⦈)"
      "heap_keys_ok H' IX'" "length IX' = length (hix X)"
      "set H' = (if dec X ! nat v ≠ 0 then insert v (set (hp X)) else set (hp X))"
    | (ex) "r = Exn 0" "Dead t' p" by blast
  then show ?thesis
  proof cases
    case ok
    have "set H' = set (hp cs) ∪ cu_keys cs i"
      using ok(5) hX ko(2) cu_keys_step[OF iM] v by auto
    then have "cu_inv s p cs b (c - 1) t'"
      unfolding cu_inv_def using ok(2-4) X hX ko(1) st bi iM c1
      by (intro conjI exI[of _ H'] exI[of _ IX']) simp_all
    then show ?thesis using ok(1) c1 ci by simp
  next
    case ex then show ?thesis using st by simp
  qed
qed

lemma ms_solver_cancel_until'_spec:
  assumes rep: "solver_rep s p cs" and lb: "lev < 2^31" and tl: "length (trail cs) < 2^31"
    and tb: "∀i<dl cs. 0 ≤ tlim cs ! i ∧ nat (tlim cs ! i) ≤ length (trail cs)"
    and vt: "∀x∈set (trail cs). valid_lit (nv cs) x"
    and lp: "length (pol cs) = nv cs" and ld: "length (dec cs) = nv cs"
    and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) = nv cs"
  shows "ms_solver_cancel_until' p lev ∙ s ⦃λr t. sstep s p {} t ∧
     (if failed cs ∨ lev < 0 then r = Result 0 ∧ Dead t p
      else if dl cs ≤ nat lev then r = Result 1 ∧ t = s
      else (r = Result 1 ∧ (∃H IX. cancel_heap cs (nat lev) H IX ∧ solver_rep t p (cancel cs (nat lev) H IX))) ∨
           (r = Result 0 ∧ Dead t p))⦄"
proof (cases "failed cs ∨ lev < 0")
  case True
  show ?thesis unfolding cu_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] apply simp
    using True solver_failed_read[OF rep]
    by (auto intro!: runs_to_weaken[OF solver_fail'_solver[OF rep]])
next
  case False
  have l0: "0 ≤ lev" and nf: "failed_C (heap_MsSolver_C s p) = 0"
    using False solver_failed_read[OF rep] by auto
  have dls: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))) = dl cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct1]] by (simp add: dl_def)
  have lc: "(MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim)) ≤ SCAST(32 signed → 64) (word_of_int lev))
            ⟷ dl cs ≤ nat lev"
    using size_le_scast[OF l0 lb, of "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))"] dls by simp
  note lc' = lc[unfolded ivname.simps]
  show ?thesis
  proof (cases "dl cs ≤ nat lev")
    case True
    show ?thesis unfolding cu_fold
      apply runs_to_vcg
      using solver_rep_valid[OF rep] nf l0 lc' True False by simp_all
  next
    case dlt: False
    have ll: "nat lev < length (iget ITrailLim cs)" using dlt by (simp add: dl_def)
    let ?b = "nat (tlim cs ! nat lev)"
    have tbl: "0 ≤ tlim cs ! nat lev" "nat (tlim cs ! nat lev) ≤ length (trail cs)" using tb dlt by auto
    note rd1 = solver_ivec_read[OF rep l0 ll, unfolded ivname.simps iget.simps]
    have dl0: "0 < dl cs" using dlt by simp
    have ui: "uint (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim)) - 1) = int (dl cs - 1)"
    proof -
      have nz: "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim)) ≠ 0" using dls dl0 by auto
      have "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim)) - 1) = dl cs - 1"
        using unat_minus_one[OF nz] dls by simp
      then show ?thesis by (simp add: uint_nat)
    qed
    have ll2: "nat (int (dl cs - 1)) < length (iget ITrailLim cs)" using dl0 by (simp add: dl_def)
    note rd2 = solver_ivec_read[OF rep _ ll2, unfolded ivname.simps iget.simps, simplified]
    have bdv: "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int (tlim cs ! nat lev) :: 32 word))) = ?b"
      by (rule bd_conv) (use tbl tl in simp_all)
    have lastv: "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int (tlim cs ! (dl cs - 1)) :: 32 word))) =
                 nat (last (tlim cs))"
    proof -
      have e: "tlim cs ! (dl cs - 1) = last (tlim cs)" using dl0 by (simp add: dl_def last_conv_nth)
      have "0 ≤ tlim cs ! (dl cs - 1)" "nat (tlim cs ! (dl cs - 1)) ≤ length (trail cs)" using tb dl0 by auto
      then show ?thesis unfolding e[symmetric] by (intro bd_conv) (use tl in simp_all)
    qed
    show ?thesis unfolding cu_fold
      apply runs_to_vcg
      using solver_rep_valid[OF rep] nf l0 lc' dlt False apply simp_all
      using rd1 rd2 apply (simp_all add: ui[unfolded ivname.simps])
      apply (rule runs_to_whileLoop_exn'[where
             I="λr u. (∀c. r = Result c ⟶ cu_inv s p cs ?b c u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s p {} u)" and
             R="measure (λ(c, u). unat c)"])
      subgoal premises P for c u
      proof -
        have inv: "cu_inv s p cs ?b c u" using P by simp
        have lt: "?b < unat c" using P bdv by (simp add: word_less_nat_alt)
        obtain H IX where ru: "solver_rep u p (cs⦇ass := cancel_ass cs (unat c), pol := cancel_pol cs (unat c), hp := H, hix := IX⦈)"
          and ko: "heap_keys_ok H IX" "length IX = length (hix cs)" "set H = set (hp cs) ∪ cu_keys cs (unat c)"
          and st: "sstep s p {} u" and nM: "unat c ≤ length (trail cs)"
          using inv unfolding cu_inv_def by auto
        define i where "i = unat c - 1"
        have ci: "unat c = Suc i" and iM: "i < length (trail cs)" using lt nM by (simp_all add: i_def)
        have c0: "c ≠ 0" using ci by auto
        have c1: "unat (c - 1) = i" using unat_minus_one[OF c0] ci by simp
        have c1u: "uint (c - 1) = int i" using c1 by (simp add: uint_nat)
        let ?l = "trail cs ! i"
        let ?v = "lit_var ?l"
        have vl: "0 ≤ ?l" "?v < nv cs" using vt iM by (auto simp: valid_lit_def)
        have kt: "nat (int i) < length (iget ITrail (cs⦇ass := cancel_ass cs (unat c), pol := cancel_pol cs (unat c), hp := H, hix := IX⦈))"
          using iM by simp
        note rdT = solver_ivec_read[OF ru _ kt, unfolded ivname.simps, simplified]
        obtain w :: "32 word" where wd: "sint w = ?l" using rdT by blast
        have lb2: "?l ≤ 2147483647" using sint_lt[of w] wd by simp
        have lf: "lit_of (ms_lit_from_int' ?l) = ?l" by (rule ms_lit_from_int'_spec) (use vl lb2 in simp_all)
        have lv: "⋀s'. ms_lit_var' (ms_lit_from_int' ?l) s' = Some (int ?v)"
          using ms_lit_var'_spec[of "ms_lit_from_int' ?l"] lf vl by simp
        have sw: "sint (word_of_int ?l :: 32 word) = ?l" by (rule sint_word_of_int_32u) (use vl lb2 in simp_all)
        let ?cu = "cs⦇ass := cancel_ass cs (Suc i), pol := cancel_pol cs (Suc i), hp := H, hix := IX⦈"
        note ru' = ru[unfolded ci]
        have k0: "0 ≤ int ?v" by simp
        have ka: "nat (int ?v) < length (iget IAssigns ?cu)" using vl solver_rep_nv[OF rep] by simp
        note s1 = solver_rep_ivec_set[OF ru' k0 ka, of 2, unfolded ivname.simps]
        note r1 = s1[THEN conjunct2, THEN conjunct1] and st1 = s1[THEN conjunct2, THEN conjunct2]
        let ?X1 = "iupd IAssigns (λxs. xs[nat (int ?v) := sint (2::32 word)]) ?cu"
        have kp: "nat (int ?v) < length (iget IPolarity ?X1)" using vl lp by simp
        note s2 = solver_rep_ivec_set[OF r1 k0 kp, of "UCAST(8 → 32) (ms_lit_sign' (ms_lit_from_int' ?l))",
                    unfolded ivname.simps]
        note r2 = s2[THEN conjunct2, THEN conjunct1] and st2 = s2[THEN conjunct2, THEN conjunct2]
        let ?X2 = "iupd IPolarity (λxs. xs[nat (int ?v) := sint (UCAST(8 → 32) (ms_lit_sign' (ms_lit_from_int' ?l)))]) ?X1"
        have v31: "int ?v < 2^31" using lb2 vl by (simp add: lit_var_def)
        have kk1: "int ?v < int (nv ?X1)" "length (dec ?X1) = nv ?X1" "nv ?X1 ≤ length (act ?X1)" "length (hix ?X1) = nv ?X1"
          using vl ld na lh ko(2) by simp_all
        have kk2: "int ?v < int (nv ?X2)" "length (dec ?X2) = nv ?X2" "nv ?X2 ≤ length (act ?X2)" "length (hix ?X2) = nv ?X2"
          using vl ld na lh ko(2) by simp_all
        note T1 = cu_tail_spec[OF r1 k0 kk1(1) v31 kk1(2-4), of c]
        note T2 = cu_tail_spec[OF r2 k0 kk2(1) v31 kk2(2-4), of c]
        note stU1 = sstep_trans[OF st st1] and stU2 = sstep_trans[OF st sstep_trans[OF st1 st2]]
        have hX1: "hp ?X1 = H" "hix ?X1 = IX" "dec ?X1 = dec cs" by simp_all
        have hX2: "hp ?X2 = H" "hix ?X2 = IX" "dec ?X2 = dec cs" by simp_all
        have bi: "?b ≤ i" using lt ci by simp
        note sc1 = solver_phase_read[OF r1]
        have lc: "(SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int (tlim cs ! (dl cs - 1)) :: 32 word)) < c - 1)
                  ⟷ nat (last (tlim cs)) < i"
          using lastv c1 by (simp add: word_less_nat_alt)
        have sg: "sint (UCAST(8 → 32) (ms_lit_sign' (ms_lit_from_int' ?l))) = (if lit_sign ?l then 1 else 0)"
          by (simp add: ms_lit_sign'_spec lf)
        show ?thesis
        proof (cases "phase_rule (phase_saving (cfg cs)) (nat (last (tlim cs))) i")
          case PR: True
          note PR' = PR[unfolded phase_rule_def]
          show ?thesis
            apply runs_to_vcg
            using solver_rep_valid[OF ru] rdT c1u lv sw apply simp_all
            apply runs_to_vcg
            using s1[THEN conjunct1] s2[THEN conjunct1] r1 r2 sc1 lc PR' apply simp_all
            apply (all ‹(rule runs_to_weaken[OF cu_tail_spec], assumption)?›)
            apply (all ‹(erule cu_post)?›)
            using stU1 stU2 ko bi iM ci vl ld na lh v31 sg lc PR' cancel_ass_step[OF iM] cancel_pol_step[OF iM]
            apply (simp_all add: phase_rule_def)
            done
        next
          case NPR: False
          note NPR' = NPR[unfolded phase_rule_def]
          show ?thesis
            apply runs_to_vcg
            using solver_rep_valid[OF ru] rdT c1u lv sw apply simp_all
            apply runs_to_vcg
            using s1[THEN conjunct1] s2[THEN conjunct1] r1 r2 sc1 lc NPR' apply simp_all
            apply (all ‹(rule runs_to_weaken[OF cu_tail_spec], assumption)?›)
            apply (all ‹(erule cu_post)?›)
            using stU1 stU2 ko bi iM ci vl ld na lh v31 sg lc NPR' cancel_ass_step[OF iM] cancel_pol_step[OF iM]
            apply (simp_all add: phase_rule_def)
            apply (all ‹blast›)
            done
        qed
      qed
      subgoal premises P for c u
      proof -
        have inv: "cu_inv s p cs ?b c u" using P by simp
        have cb: "unat c = ?b"
          using inv P bdv by (auto simp: cu_inv_def word_less_nat_alt)
        obtain H IX where r: "solver_rep u p (cs⦇ass := cancel_ass cs ?b, pol := cancel_pol cs ?b, hp := H, hix := IX⦈)"
          and ko: "heap_keys_ok H IX" "length IX = length (hix cs)" "set H = set (hp cs) ∪ cu_keys cs ?b"
          and st: "sstep s p {} u"
          using inv cb unfolding cu_inv_def by auto
        have lvv: "unat (SCAST(32 signed → 64) (word_of_int lev :: 32 signed word)) = nat lev"
          by (rule lev_conv[OF l0 lb])
        let ?cu = "cs⦇ass := cancel_ass cs ?b, pol := cancel_pol cs ?b, hp := H, hix := IX⦈"
        have b1: "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (word_of_int (tlim cs ! nat lev) :: 32 word)))
                    ≤ length (trail ?cu)" using bdv tbl by simp
        have b2: "unat (SCAST(32 signed → 64) (word_of_int lev :: 32 signed word)) ≤ length (tlim ?cu)"
          using lvv dlt by (simp add: dl_def)
        note F = cu_final[OF r b1 b2, unfolded bdv lvv]
        have eqc: "tlim_update (take (nat lev)) (trail_update (take ?b) (?cu⦇qh := ?b⦈)) = cancel cs (nat lev) H IX"
          using dlt by (simp add: cancel_def)
        note fin = rep_sstep_eq[OF F[THEN conjunct1] F[THEN conjunct2] eqc]
        have ch: "cancel_heap cs (nat lev) H IX" using ko by (simp add: cancel_heap_cu)
        show ?thesis
          apply simp
          apply runs_to_vcg
          using fin solver_rep_valid[OF r] sstep_trans[OF st] ch False dlt by auto
      qed
      subgoal by simp
      subgoal by simp
      subgoal using cu_init[OF rep tbl(2)] int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
      done
  qed
qed


lemma cu_pre_W012:
  assumes "W0 cs" "W1 cs" "W2 cs"
  shows "∀i<dl cs. 0 ≤ tlim cs ! i ∧ nat (tlim cs ! i) ≤ length (trail cs)"
    "∀x∈set (trail cs). valid_lit (nv cs) x"
    "length (pol cs) = nv cs" "length (dec cs) = nv cs" "nv cs ≤ length (act cs)" "length (hix cs) = nv cs"
    "length (trail cs) < 2^31" "¬ failed cs"
proof -
  show "∀i<dl cs. 0 ≤ tlim cs ! i ∧ nat (tlim cs ! i) ≤ length (trail cs)" using assms(3) by (simp add: W2_def)
  show "∀x∈set (trail cs). valid_lit (nv cs) x" using assms(2) by (simp add: W1_def)
  show "length (pol cs) = nv cs" "length (dec cs) = nv cs" "nv cs ≤ length (act cs)" "length (hix cs) = nv cs"
    "¬ failed cs" using assms(1) by (simp_all add: W0_def)
  have "nv cs < 1073741823" using assms(1) by (simp add: W0_def ms_int_max_def)
  then show "length (trail cs) < 2^31" using wf_trail_le_nv[OF assms(2)] by simp
qed

text ‹With the invariant (INVARIANTS 3.2.12): the new state is ‹cancel› for the
  heap the C code builds, satisfies ‹solver_wf› (‹cancel_wf›), ‹AINV›
  (‹cancel_AINV›), and refines ‹inv_backtrack› (‹cancel_alpha›).›
corollary ms_solver_cancel_until'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and lb: "lev < 2^31" and ai: "AINV F0 cs"
  shows "ms_solver_cancel_until' p lev ∙ s ⦃λr t. sstep s p {} t ∧
     (if lev < 0 then r = Result 0 ∧ Dead t p
      else (r = Result 1 ∧ (∃H IX. solver_rep t p (cancel cs (nat lev) H IX) ∧
                                  solver_wf (cancel cs (nat lev) H IX) ∧ AINV F0 (cancel cs (nat lev) H IX) ∧
                                  α (cancel cs (nat lev) H IX) =
                                    (if nat lev < dl cs then (α cs)⦇trl := take (nat (tlim cs ! nat lev)) (trail cs)⦈
                                     else α cs))) ∨
           (r = Result 0 ∧ Dead t p))⦄"
proof -
  note W = solver_wfD[OF wf]
  note P = cu_pre_W012[OF W(1-3)]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_cancel_until'_spec[OF rep lb P(7,1-6)]])
    subgoal premises Q for r t
    proof (cases "lev < 0")
      case False
      show ?thesis
      proof (cases "dl cs ≤ nat lev")
        case True
        then show ?thesis using Q False P(8) wf ai rep
          by (auto simp: cancel_noop intro!: exI[of _ "hp cs"] exI[of _ "hix cs"])
      next
        case dlt: False
        from Q False P(8) dlt have "sstep s p {} t ∧
            ((r = Result 1 ∧ (∃H IX. cancel_heap cs (nat lev) H IX ∧ solver_rep t p (cancel cs (nat lev) H IX))) ∨
             (r = Result 0 ∧ Dead t p))" by simp
        then show ?thesis using False dlt cancel_wf[OF wf] cancel_AINV[OF W(3) ai] cancel_alpha[OF W(3)]
          by (simp; blast)
      qed
    qed (use Q P(8) in simp)
    done
qed

text ‹From conflict mode (‹CM›: ‹wf_except_W7›, ‹tlast ≤ qc›, ‹wl_inv qc›)
  backtracking below the current level restores ‹solver_wf› (‹cancel_wf_CM›).›
corollary ms_solver_cancel_until'_wf_CM:
  assumes rep: "solver_rep s p cs" and cm: "wf_except_W7 cs" "tlast cs ≤ qc" "wl_inv qc cs"
    and l0: "0 ≤ lev" and lt: "nat lev < dl cs" and lb: "lev < 2^31" and ai: "AINV F0 cs"
  shows "ms_solver_cancel_until' p lev ∙ s ⦃λr t. sstep s p {} t ∧
     ((r = Result 1 ∧ (∃H IX. solver_rep t p (cancel cs (nat lev) H IX) ∧
                             solver_wf (cancel cs (nat lev) H IX) ∧ AINV F0 (cancel cs (nat lev) H IX) ∧
                             α (cancel cs (nat lev) H IX) = (α cs)⦇trl := take (nat (tlim cs ! nat lev)) (trail cs)⦈)) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have W: "W0 cs" "W1 cs" "W2 cs" using cm(1) by (simp_all add: wf_except_W7_def)
  note P = cu_pre_W012[OF W]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_cancel_until'_spec[OF rep lb P(7,1-6)]])
    using l0 lt P(8) cancel_wf_CM[OF cm lt] cancel_AINV[OF W(3) ai] cancel_alpha[OF W(3) lt]
    by (auto split: if_splits)
qed

end
