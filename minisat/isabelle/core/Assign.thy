(* Layer 2: C-level specifications of the assignment functions of
   c/minisat_assign.c (isabelle/INVARIANTS.md 3.2) over the AutoCorres2
   abstraction (Core_Abs.thy).  Each success post-state represents exactly the
   pure step of Assign_Steps.thy (enq, new_level, cancel, set_pol, set_dec,
   bump, decay, pick); failure paths end in Dead (solver_fail). *)
theory Assign
  imports Solver_Field_Ops Arena Prims "../theories/Assign_Steps"
begin

section ‹Float-unit calls in the VCG›

lemmas float_vcg[runs_to_vcg] =
  ms_real_add'_spec[THEN iffD2, OF allI]
  ms_real_sub'_spec[THEN iffD2, OF allI]
  ms_real_mul'_spec[THEN iffD2, OF allI]
  ms_real_div'_spec[THEN iffD2, OF allI]
  ms_real_sub_mul'_spec[THEN iffD2, OF allI]
  ms_real_lt'_spec[THEN iffD2, OF allI]
  ms_real_gt'_spec[THEN iffD2, OF allI]
  ms_real_le'_spec[THEN iffD2, OF allI]
  ms_real_ge'_spec[THEN iffD2, OF allI]
  ms_real_from_int'_spec[THEN iffD2, OF allI]
  ms_real_from_size'_spec[THEN iffD2, OF allI]
  ms_real_to_int'_spec[THEN iffD2, OF allI]
  ms_real_to_size'_spec[THEN iffD2, OF allI]

section ‹Reading solver vectors›

lemma solver_ivec_read:
  assumes rep: "solver_rep s p cs" and k: "0 ≤ k" "nat k < length (iget f cs)"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p k)) ∧
         heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p k)) =
           word_of_int (iget f cs ! nat k) ∧
         sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p k))) =
           iget f cs ! nat k"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have kk: "k = int (nat k)" using k by simp
  have cap: "nat k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)))"
    using int.rep_cap[OF ir[THEN conjunct1]] k by simp
  have v: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int (nat k)))"
    using int.rep_cell_valid[OF ir[THEN conjunct1] cap] by simp
  have r: "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int (nat k))) =
           word_of_int (iget f cs ! nat k)"
    using int.rep_cell_val[OF ir[THEN conjunct1], of "nat k"] k by simp
  have "sint (word_of_int (iget f cs ! nat k) :: 32 word) = iget f cs ! nat k"
    by (rule irange_sint[OF ir[THEN conjunct2] k(2)])
  then show ?thesis using v r kk by metis
qed

section ‹Word facts›

lemma size_le_scast:
  "0 ≤ k ⟹ k < 2^31 ⟹ ((n::64 word) ≤ SCAST(32 signed → 64) (word_of_int k)) ⟷ unat n ≤ nat k"
  by (simp add: scast_wi word_le_nat_alt wi64_unat)

lemma ucast_wi_32_8: "UCAST(32 → 8) (word_of_int k) = (word_of_int k :: 8 word)"
  by (rule bit_word_eqI) (simp add: bit_simps)

lemma lit_var_lt: "0 ≤ lit_of l ⟹ int (lit_var (lit_of l)) < 2^30"
  using sint_lt[of "x_C l"] by (simp add: lit_var_def)

lemma lbool_xor_val:
  "ms_lbool_xor' (MsLbool_C (UCAST(32 → 8) (word_of_int (A ! lit_var (lit_of l))))) (ms_lit_sign' l) =
   MsLbool_C (lit_value A (lit_of l))"
  using ms_lbool_xor'_lit_value[of A l] by (cases "ms_lbool_xor' (MsLbool_C (word_of_int (A ! lit_var (lit_of l)))) (ms_lit_sign' l)")
     (simp add: ucast_wi_32_8)

section ‹3.2.8 ‹ms_solver_value››

lemma ms_solver_value'_spec:
  assumes rep: "solver_rep s p cs"
    and out: "¬ failed cs ⟹ 0 ≤ lit_of l ⟹ lit_var (lit_of l) < nv cs ⟹ IS_VALID(MsLbool_C) s out"
  shows "ms_solver_value' p l out ∙ s ⦃λr t.
     if failed cs ∨ lit_of l < 0 ∨ nv cs ≤ lit_var (lit_of l) then r = Result 0 ∧ t = s
     else r = Result 1 ∧
          t = heap_MsLbool_C_update (λh. h(out := MsLbool_C (lit_value (ass cs) (lit_of l)))) s⦄"
proof -
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  show ?thesis
  proof (cases "failed cs ∨ lit_of l < 0")
    case True
    then show ?thesis unfolding ms_solver_value'_def
      by runs_to_vcg (use fl solver_rep_valid[OF rep] in auto)
  next
    case False
    let ?v = "lit_var (lit_of l)"
    have nn: "0 ≤ lit_of l" and nf: "¬ failed cs" using False by auto
    have lv: "ms_lit_var' l s' = Some (int ?v)" for s' by (rule ms_lit_var'_spec[OF nn])
    have vb: "int ?v < 2^31" using lit_var_lt[OF nn] by simp
    have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))) = nv cs"
      using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] solver_rep_nv[OF rep] by simp
    have cmp: "(MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns)) ≤ SCAST(32 signed → 64) (word_of_int (int ?v)))
               ⟷ nv cs ≤ ?v"
      using size_le_scast[of "int ?v" "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))"] vb sz by simp
    show ?thesis
    proof (cases "nv cs ≤ ?v")
      case True
      then show ?thesis unfolding ms_solver_value'_def
        apply runs_to_vcg
        using fl nf nn lv solver_rep_valid[OF rep] apply simp_all
        apply runs_to_vcg
        using cmp True by simp_all
    next
      case F2: False
      note rd = solver_ivec_read[OF rep, of "int ?v" IAssigns]
      have rd': "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p IAssigns)) +⇩p int ?v)) ∧
         heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p IAssigns)) +⇩p int ?v)) =
           word_of_int (ass cs ! ?v)"
        using rd F2 solver_rep_nv[OF rep] by simp
      show ?thesis unfolding ms_solver_value'_def
        apply runs_to_vcg
        using fl nf nn lv solver_rep_valid[OF rep] apply simp_all
        apply runs_to_vcg
        using cmp F2 apply (simp_all add: lv)
        apply runs_to_vcg
        using rd' out lbool_xor_val[of "ass cs" l] by simp_all
    qed
  qed
qed

section ‹Composing solver steps›

lemma stack_free_pt:
  assumes x: "x ∈ stack_free d" and e: "d' x = d x"
  shows "x ∈ stack_free d'"
proof -
  have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
  have "valid_root_footprint d x (typ_uinfo_t TYPE(stack_byte))"
    using x by (auto simp: stack_free_def root_ptr_valid_def)
  then have "valid_root_footprint d' x (typ_uinfo_t TYPE(stack_byte))"
    by (rule valid_root_footprint_cong) (use e sz1 in ‹simp add: intvl_def›)
  then show ?thesis using x by (auto simp: stack_free_def root_ptr_valid_def)
qed

lemma sstep_trans:
  assumes 1: "sstep s p {} t" and 2: "sstep t p Y u"
  shows "sstep s p Y u"
proof -
  obtain B1 where b1: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1) s t" "sfp t p ⊆ sfp s p ∪ B1"
    using 1 by (auto simp: sstep_def)
  obtain B2 where b2: "sfresh t (sfp t p) B2" "lframe (sfp t p ∪ B2 ∪ Y) t u" "sfp u p ⊆ sfp t p ∪ B2"
    using 2 by (auto simp: sstep_def)
  have fr: "lframe (sfp s p ∪ (B1 ∪ B2) ∪ Y) s u"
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
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sfp t p" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding sstep_def using fr sf b2(3) b1(3) by blast
qed

lemma sstep_fail_after:
  assumes 1: "sstep s p X t" and fr: "lframe (ptr_span p) t u" and e: "sfp u p = sfp t p"
  shows "sstep s p X u"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B"
    using 1 by (auto simp: sstep_def)
  have "ptr_span p ⊆ sfp s p ∪ B" using span_sfp[of p t] b(3) by blast
  then have "lframe (sfp s p ∪ B ∪ X) s u" using lframe_trans[OF b(2) fr] lframe_mono by (metis Un_absorb2 sup.coboundedI1)
  then show ?thesis unfolding sstep_def using b e by blast
qed

text ‹A failure from the initial state.›
lemma solver_fail'_solver:
  assumes rep: "solver_rep s p cs"
  shows "solver_fail' p ∙ s ⦃λr t. r = Result 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p X t⦄"
  apply (rule runs_to_weaken[OF solver_fail'_spec[OF rep]])
  using sstep_fail_after[OF sstep_refl[of s p X]] by blast

lemma solver_fail'_after:
  assumes rep: "solver_rep t p cs" and st: "sstep s p X t"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ solver_rep u p (cs⦇failed := True⦈) ∧ Dead u p ∧ sstep s p X u⦄"
  apply (rule runs_to_weaken[OF solver_fail'_spec[OF rep]])
  using sstep_fail_after[OF st] by blast

section ‹Address-taken ‹MsLbool› locals›

lemma lbool_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsLbool_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsLbool_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsLbool_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_MsLbool_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_MsLbool_C.stack_ptr_acquire_def)
qed

lemma lbool_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsLbool_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsLbool_C_update (λh. h(p := ZERO(MsLbool_C))) u"
  have f1: "lframe (ptr_span p) u ?u'"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  have rv: "root_ptr_valid (heap_typing u) p" using root_ptr_valid_cong[OF f(3)] ty by simp
  let ?f = "stack_releases 1 p (heap_typing u)"
  have fx: "⋀x. ?f x = (if x ∈ ptr_span p then heap_typing s x else heap_typing u x)"
    using f(4) by (simp add: stack_releases_def override_on_def)
  have tf: "typing_frame (ptr_span p) (heap_typing u) ?f"
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ ptr_span p" then show "?f x = heap_typing u x" using fx by simp
  next
    fix r a
    assume v: "valid_root_footprint (heap_typing u) a r ∨ valid_root_footprint ?f a r"
       and c: "∃x ∈ {a ..+ size_td r}. ?f x ≠ heap_typing u x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "?f x ≠ heap_typing u x" by blast
    have xp: "x ∈ ptr_span p" using x(2) fx by (auto split: if_splits)
    from v show "{a ..+ size_td r} ⊆ ptr_span p"
    proof
      assume v1: "valid_root_footprint (heap_typing u) a r"
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsLbool_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsLbool_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsLbool_C)"
        using valid_root_footprint_disjnt_or_eq[OF v1 pr] by blast
      then show ?thesis by (simp add: size_of_tag)
    next
      assume v2: "valid_root_footprint ?f a r"
      have sb: "valid_root_footprint (heap_typing s) x (typ_uinfo_t TYPE(stack_byte))"
        using f(2) xp by (auto simp: stack_free_def root_ptr_valid_def)
      have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
      have "valid_root_footprint ?f x (typ_uinfo_t TYPE(stack_byte))"
        using valid_root_footprint_cong[OF sb, of ?f] fx xp sz1 by (simp add: intvl_def)
      moreover have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
        using x(1) sz1 by (auto simp: disjnt_def intvl_def)
      ultimately have "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)"
        using valid_root_footprint_disjnt_or_eq[OF v2] by blast
      then show ?thesis using xp sz1 by (simp add: intvl_def)
    qed
  qed
  have "lframe (ptr_span p) ?u' (?u'⦇heap_typing := ?f⦈)"
    by (rule lframe_typing_upd) (use tf in simp)
  then have L: "lframe (ptr_span p) u (?u'⦇heap_typing := ?f⦈)" using lframe_trans[OF f1] by fastforce
  have e1: "heap_typing_update (stack_releases 1 p) ?u' = ?u'⦇heap_typing := ?f⦈"
  proof -
    have "heap_typing_update g X = X⦇heap_typing := g (heap_typing X)⦈" for g X by (cases X) simp
    from this[of "stack_releases 1 p" ?u'] show ?thesis by simp
  qed
  have e2: "heap_MsLbool_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsLbool_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma root_valid_not_stack_free:
  fixes q :: "'a::mem_type ptr"
  assumes rv: "root_ptr_valid d q" and ne: "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
  shows "ptr_span q ∩ stack_free d = {}"
proof (rule ccontr)
  assume "ptr_span q ∩ stack_free d ≠ {}"
  then obtain x where x: "x ∈ ptr_span q" "x ∈ stack_free d" by blast
  have sb: "valid_root_footprint d x (typ_uinfo_t TYPE(stack_byte))"
    using x(2) by (auto simp: stack_free_def root_ptr_valid_def)
  have pr: "valid_root_footprint d (ptr_val q) (typ_uinfo_t TYPE('a))" using rv by (simp add: root_ptr_valid_def)
  have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
  have "¬ disjnt {ptr_val q ..+ size_td (typ_uinfo_t TYPE('a))} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
    using x(1) sz1 by (auto simp: disjnt_def size_of_tag intvl_def)
  then have "typ_uinfo_t TYPE('a) = typ_uinfo_t TYPE(stack_byte)"
    using valid_root_footprint_disjnt_or_eq[OF pr sb] by blast
  then show False using ne by simp
qed

text ‹A body run on a fresh ‹MsLbool› stack cell, as a solver step from the
  state before the allocation.›
lemma lbool_stack_wrap:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLbool_C) s1 ptr ⟹
                ptr_span ptr ∩ sfp s1 p = {} ⟹
                (∀x∈ptr_span ptr. fst (heap_typing s1 x) ∧ x ∉ stack_free (heap_typing s1)) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t t'. R r t ⟹ lframe (ptr_span ptr) t t' ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ R r t'"
  shows "f ∙ (heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           sstep s p {} (heap_MsLbool_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)⦄"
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
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1]])
    show "ptr_span ptr ∩ sfp ?s1 p = {}" using dj0 r1 by simp
    show "∀x∈ptr_span ptr. fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
      unfolding ty1 using tyd nsf by (simp add: disjoint_iff)
  next
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ ptr_span ptr) ?s1 t"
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
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ {}) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ ptr_span ptr) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p {} ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    then show "sstep s p {} ?t3 ∧ R r ?t3" using Rst[OF _ lr djt] P by blast
  qed
qed

section ‹Scalar writes as solver steps›

lemma sstep_scalar_write:
  assumes ae: "addr_eq x (heap_MsSolver_C s p)"
    and e: "sfp (heap_MsSolver_C_map p (λ_. x) s) p = sfp s p"
  shows "sstep s p X (heap_MsSolver_C_map p (λ_. x) s)"
proof (rule sstepI)
  show "lframe {ptr_val p} s (heap_MsSolver_C_map p (λ_. x) s)"
    unfolding heap_MsSolver_C_map_keep[OF ae] by (rule lframe_ded_solver0)
  show "{ptr_val p} ⊆ sfp s p ∪ {} ∪ X" using ptr_span_self[of p] span_sfp[of p s] by blast
  show "sfresh s (sfp s p) {}" by (simp add: sfresh_def)
  show "sfp (heap_MsSolver_C_map p (λ_. x) s) p ⊆ sfp s p ∪ {}" using e by simp
qed

lemma solver_rep_var_inc_write:
  fixes v :: MsReal_C
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. var_inc_C_update (λ_. v) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇cfg := (cfg cs)⦇var_inc := MsReal_C.bits_C v⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (var_inc_C_update (λ_. v) (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇cfg := (cfg cs)⦇var_inc := MsReal_C.bits_C v⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

lemma solver_rep_random_seed_write:
  fixes v :: MsReal_C
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. random_seed_C_update (λ_. v) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇cfg := (cfg cs)⦇random_seed := MsReal_C.bits_C v⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (random_seed_C_update (λ_. v) (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇cfg := (cfg cs)⦇random_seed := MsReal_C.bits_C v⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

lemma solver_rep_dec_vars_write:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. dec_vars_C_update g (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇dec_vars := g (dec_vars (ctr cs))⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (dec_vars_C_update g (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇ctr := (ctr cs)⦇dec_vars := g (dec_vars (ctr cs))⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

lemma solver_rep_rnd_decisions_write:
  fixes g :: "64 word ⇒ 64 word"
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. rnd_decisions_C_update g (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇rnd_decisions := g (rnd_decisions (ctr cs))⦈⦈) ∧ sstep s p X t"
proof -
  have ae: "addr_eq (rnd_decisions_C_update g (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇ctr := (ctr cs)⦇rnd_decisions := g (rnd_decisions (ctr cs))⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of X] by (simp add: t_def)
qed

section ‹3.2.9 ‹ms_solver_new_decision_level››

lemma sint_ucast_64_s32:
  assumes "unat j < 2^31" shows "sint (UCAST(64 → 32 signed) j) = int (unat j)"
proof -
  have b1: "- (2^31) ≤ int (unat j)" by (rule order_trans[of _ 0]) simp_all
  have b0: "int (unat j) < int 2147483648" unfolding of_nat_less_iff using assms by simp
  have b2: "int (unat j) < 2^31" using b0 by simp
  have "sint (word_of_int (int (unat j)) :: 32 signed word) = int (unat j)"
    by (rule sint_word_of_int_32[OF b1 b2])
  then show ?thesis by (simp only: ucast_64_s32_wi)
qed

lemma ms_solver_new_decision_level'_spec:
  assumes rep: "solver_rep s p cs" and tl: "length (trail cs) < 2^31"
  shows "ms_solver_new_decision_level' p ∙ s ⦃λr t.
     (r = Result 1 ∧ ¬ failed cs ∧ solver_rep t p (new_level cs) ∧ sstep s p {} t) ∨
     (r = Result 0 ∧ Dead t p ∧ solver_rep t p (cs⦇failed := True⦈) ∧ sstep s p {} t)⦄"
proof -
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrail))) = length (trail cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
  have x: "sint (UCAST(64 → 32 signed) (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrail)))) = int (length (trail cs))"
    using sint_ucast_64_s32[of "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrail))"] sz tl by (simp only: of_nat_less_iff)
  have xr: "- (2^31) ≤ int (length (trail cs))" "int (length (trail cs)) < 2^31" using tl by simp_all
  have nl: "iupd ITrailLim (λxs. xs @ [int (length (trail cs))]) cs = new_level cs"
    by (simp add: new_level_def)
  have push: "ms_vec_push' (ivp p ITrailLim) (int (length (trail cs))) ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (new_level cs) ∧ sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
    using ms_vec_push'_solver[OF rep _ _ xr, of ITrailLim] nl by simp
  show ?thesis
    unfolding ms_solver_new_decision_level'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] apply simp
    subgoal by (rule runs_to_weaken[OF solver_fail'_solver[OF rep]]) (use fl in auto)
    subgoal
      apply (subst x[unfolded ivname.simps])
      apply (rule runs_to_weaken[OF push[unfolded ivname.simps]])
      apply (elim disjE conjE)
       apply simp
       apply runs_to_vcg
       using fl apply simp
      apply simp
      apply runs_to_vcg
      by (rule runs_to_weaken[OF solver_fail'_solver[OF rep]]) auto
    done
qed

lemma wf_trail_le_nv:
  assumes "W1 cs" shows "length (trail cs) ≤ nv cs"
proof -
  have "lit_var ` set (trail cs) ⊆ {..<nv cs}" using assms by (auto simp: W1_def valid_lit_def)
  then have "card (lit_var ` set (trail cs)) ≤ nv cs" using card_mono[of "{..<nv cs}"] by fastforce
  moreover have "card (lit_var ` set (trail cs)) = length (trail cs)"
    using W1_distinct[OF assms] by (metis distinct_card length_map set_map)
  ultimately show ?thesis by simp
qed

lemma wf_nv_small: "solver_wf cs ⟹ nv cs < 1073741823"
  using solver_wfD(1) by (simp add: W0_def ms_int_max_def)

lemma wf_trail_small: "solver_wf cs ⟹ length (trail cs) < 2^31"
proof -
  assume w: "solver_wf cs"
  show ?thesis using wf_trail_le_nv[OF solver_wfD(2)[OF w]] wf_nv_small[OF w] by simp
qed

lemma wf_not_failed: "solver_wf cs ⟹ ¬ failed cs"
  using solver_wfD(1) by (simp add: W0_def)

text ‹With the invariant: the caller obligations of ‹new_level_wf› (E2) give
  the invariant and the abstraction of the new state.›
corollary ms_solver_new_decision_level'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1" and ai: "AINV F0 cs"
  shows "ms_solver_new_decision_level' p ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (new_level cs) ∧ solver_wf (new_level cs) ∧
      AINV F0 (new_level cs) ∧ α (new_level cs) = α cs ∧ sstep s p {} t) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p {} t)⦄"
  apply (rule runs_to_weaken[OF ms_solver_new_decision_level'_spec[OF rep wf_trail_small[OF wf]]])
  using new_level_wf[OF wf q d] new_level_AINV[of F0 cs] new_level_alpha[of cs] ai by blast

section ‹3.2.6 ‹ms_solver_set_polarity››

lemma solver_failed_read:
  "solver_rep s p cs ⟹ (failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
  using solver_rep_scalars_heap by (simp add: scalars_fields_def)

lemma solver_var_check:
  assumes rep: "solver_rep s p cs" and v: "0 ≤ v" "v < 2^31"
  shows "(MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C'']))) ≤ SCAST(32 signed → 64) (word_of_int v))
         ⟷ nv cs ≤ nat v"
proof -
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))) = nv cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] solver_rep_nv[OF rep] by simp
  show ?thesis using size_le_scast[OF v, of "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))"] sz by simp
qed

lemma sint_ucast_bool: "(b::8 word) ≤ 1 ⟹ sint (UCAST(8 → 32) b) = (if b ≠ 0 then 1 else 0)"
  by (auto simp: word_le_1)

lemma ms_solver_set_polarity'_spec:
  assumes rep: "solver_rep s p cs" and sg: "sign ≤ 1" and vb: "v < 2^31"
    and lp: "length (pol cs) = nv cs"
  shows "ms_solver_set_polarity' p v sign ∙ s ⦃λr t.
     if failed cs ∨ v < 0 ∨ nv cs ≤ nat v
     then r = Result 0 ∧ Dead t p ∧ solver_rep t p (cs⦇failed := True⦈) ∧ sstep s p {} t
     else r = Result 1 ∧ solver_rep t p (set_pol cs (nat v) (sign ≠ 0)) ∧ sstep s p {} t⦄"
proof (cases "failed cs ∨ v < 0 ∨ nv cs ≤ nat v")
  case True
  show ?thesis unfolding ms_solver_set_polarity'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] apply simp
    using True solver_failed_read[OF rep] solver_var_check[OF rep _ vb]
    by (auto intro!: runs_to_weaken[OF solver_fail'_solver[OF rep]])
next
  case False
  have k: "0 ≤ v" "nat v < length (iget IPolarity cs)" using False lp by auto
  note st = solver_rep_ivec_set[OF rep k, of "UCAST(8 → 32) sign"]
  have eq: "iupd IPolarity (λxs. xs[nat v := sint (UCAST(8 → 32) sign)]) cs = set_pol cs (nat v) (sign ≠ 0)"
    using sint_ucast_bool[OF sg] by (simp add: set_pol_def)
  show ?thesis unfolding ms_solver_set_polarity'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] apply simp
    using False solver_failed_read[OF rep] solver_var_check[OF rep _ vb] st eq
    by auto
qed

corollary ms_solver_set_polarity'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and sg: "sign ≤ 1" and vb: "v < 2^31"
    and ai: "AINV F0 cs"
  shows "ms_solver_set_polarity' p v sign ∙ s ⦃λr t.
     if v < 0 ∨ nv cs ≤ nat v then r = Result 0 ∧ Dead t p ∧ sstep s p {} t
     else r = Result 1 ∧ solver_rep t p (set_pol cs (nat v) (sign ≠ 0)) ∧
          solver_wf (set_pol cs (nat v) (sign ≠ 0)) ∧ AINV F0 (set_pol cs (nat v) (sign ≠ 0)) ∧
          α (set_pol cs (nat v) (sign ≠ 0)) = α cs ∧ sstep s p {} t⦄"
  apply (rule runs_to_weaken[OF ms_solver_set_polarity'_spec[OF rep sg vb]])
  using solver_wfD(1)[OF wf] apply (simp add: W0_def)
  using wf_not_failed[OF wf] set_pol_wf[OF wf] set_pol_AINV[of F0 cs] set_pol_alpha[of cs] ai
  by (auto split: if_splits)

section ‹3.2.14 ‹ms_solver_var_decay››

lemma ms_solver_var_decay'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_var_decay' p ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else r = Result 1 ∧ (∃vi. solver_rep t p (decay cs vi)) ∧ sstep s p {} t⦄"
  unfolding ms_solver_var_decay'_def
  apply runs_to_vcg
  using solver_rep_valid[OF rep] apply simp
  using solver_failed_read[OF rep] apply simp
  using solver_failed_read[OF rep] solver_rep_var_inc_write[OF rep] by (auto simp: decay_def)

corollary ms_solver_var_decay'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ai: "AINV F0 cs"
  shows "ms_solver_var_decay' p ∙ s ⦃λr t. r = Result 1 ∧
     (∃vi. solver_rep t p (decay cs vi) ∧ solver_wf (decay cs vi) ∧ AINV F0 (decay cs vi) ∧
           α (decay cs vi) = α cs) ∧ sstep s p {} t⦄"
  apply (rule runs_to_weaken[OF ms_solver_var_decay'_spec[OF rep]])
  using wf_not_failed[OF wf] decay_wf[OF wf] decay_AINV[of F0 cs] decay_alpha[of cs] ai by auto

section ‹Order-heap calls in the VCG›

lemma solver_keys_ok: "solver_rep s p cs ⟹ heap_keys_ok (hp cs) (hix cs)"
  using solver_rep_heap[of s p cs] by (simp add: heap_rep_pair)

lemma contains_vcg:
  assumes rep: "solver_rep s p cs" and k: "key < 2^31"
    and Q: "Q (Result (if key ∈ set (hp cs) then 1 else 0)) s"
  shows "gets_the (ms_heap_contains' (shp p) key) ∙ s ⦃Q⦄"
  using ms_heap_contains'_solver[OF rep k] Q by runs_to_vcg simp

text ‹The outcome of ‹ms_heap_insert'› on a key that is absent.›
definition ins_post :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ int ⇒ (unit, 8 word) exception_or_result ⇒
                        lifted_globals ⇒ bool" where
  "ins_post s p cs key r t ≡ sstep s p {} t ∧
     ((r = Result 1 ∧ (∃H IX. solver_rep t p (cs⦇hp := H, hix := IX⦈) ∧ heap_keys_ok H IX ∧
                               set H = insert key (set (hp cs)) ∧ length IX = length (hix cs))) ∨
      (r = Result 0 ∧ (∃cs'. solver_rep t p cs')))"

lemma ins_vcg:
  fixes Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes rep: "solver_rep s p cs" and k: "0 ≤ key" "key < int (nv cs)" "key < 2^31"
    and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) = nv cs"
    and Q: "⋀r t. ins_post s p cs key r t ⟹ Q r t"
  shows "ms_heap_insert' (shp p) key ∙ s ⦃Q⦄"
proof (rule runs_to_weaken[OF ms_heap_insert'_solver[OF rep k(3) k(2) na]])
  show "length (hix cs) ≤ nv cs" using lh by simp
next
  fix r :: "(unit, 8 word) exception_or_result" and t
  assume P: "if key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set (hp cs) ∨ 2147483646 ≤ length (hp cs) ∨ fst (hfields s (shp p)) = NULL
     then r = Result 0 ∧ t = s
     else sstep s p {} t ∧
          ((r = Result 1 ∧ (∃HS IX. solver_rep t p (cs⦇hp := HS, hix := IX⦈) ∧ mset HS = mset (hp cs) + {#key#} ∧
                                    length IX = max (length (hix cs)) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX. solver_rep t p (cs⦇hix := IX⦈) ∧ length (hix cs) ≤ length IX ∧
                                 length IX ≤ max (length (hix cs)) (nat key + 1))))"
  have mx: "max (length (hix cs)) (nat key + 1) = length (hix cs)" using k lh by auto
  have "ins_post s p cs key r t"
  proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set (hp cs) ∨ 2147483646 ≤ length (hp cs) ∨ fst (hfields s (shp p)) = NULL")
    case True then show ?thesis using P rep by (auto simp: ins_post_def)
  next
    case False
    then have st: "sstep s p {} t" using P by simp
    from False P consider
        (a) HS IX where "r = Result 1" "solver_rep t p (cs⦇hp := HS, hix := IX⦈)" "mset HS = mset (hp cs) + {#key#}"
          "length IX = max (length (hix cs)) (nat key + 1)"
      | (b) IX where "r = Result 0" "solver_rep t p (cs⦇hix := IX⦈)"
      by auto
    then show ?thesis
    proof cases
      case a
      have "set HS = insert key (set (hp cs))" using arg_cong[OF a(3), of set_mset] by simp
      moreover have "heap_keys_ok HS IX" using solver_keys_ok[OF a(2)] by simp
      ultimately show ?thesis using a st mx by (auto simp: ins_post_def)
    next
      case b then show ?thesis using st by (auto simp: ins_post_def)
    qed
  qed
  then show "Q r t" by (rule Q)
qed

section ‹3.2.7 ‹ms_solver_set_decision_var››

definition sd_tail :: "MsSolver_C ptr ⇒ int ⇒ 8 word ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "sd_tail p v e ≡
         do {
            ret ←
              condition (λs. e ≠ 0)
                (do {
                   x ← guard (λs. IS_VALID(MsSolver_C) s p);
                   guard
                    (λs. IS_VALID(32 word) s
                          (PTR_COERCE(32 signed word → 32 word)
                            (MsIntVec_C.data_C
                              (decision_C (heap_MsSolver_C s p)) +⇩p
                             v)));
                   gets
                    (λs. if heap_w32 s
                             (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C
                                 (decision_C
                                   (heap_MsSolver_C s p)) +⇩p
                                v)) =
                            0
                         then 1 else 0)
                 })
                (return (0::int));
            unless (ret = 0)
             (do {
                guard (λs. IS_VALID(MsSolver_C) s p);
                modify
                 (λs. heap_MsSolver_C_map p
                       (λ_. dec_vars_C_update (λa. a + 1)
                             (heap_MsSolver_C s p))
                       s)
              });
            ret ←
              condition (λs. e = 0)
                (do {
                   x ← guard (λs. IS_VALID(MsSolver_C) s p);
                   guard
                    (λs. IS_VALID(32 word) s
                          (PTR_COERCE(32 signed word → 32 word)
                            (MsIntVec_C.data_C
                              (decision_C (heap_MsSolver_C s p)) +⇩p
                             v)));
                   gets
                    (λs. if heap_w32 s
                             (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C
                                 (decision_C
                                   (heap_MsSolver_C s p)) +⇩p
                                v)) ≠
                            0
                         then 1 else 0)
                 })
                (return (0::int));
            unless (ret = 0)
             (do {
                guard (λs. IS_VALID(MsSolver_C) s p);
                modify
                 (λs. heap_MsSolver_C_map p
                       (λ_. dec_vars_C_update (λa. a - 1)
                             (heap_MsSolver_C s p))
                       s)
              });
            x ← guard (λs. IS_VALID(MsSolver_C) s p);
            guard
             (λs. IS_VALID(32 word) s
                   (PTR_COERCE(32 signed word → 32 word)
                     (MsIntVec_C.data_C
                       (decision_C (heap_MsSolver_C s p)) +⇩p
                      v)));
            modify
             (λs. heap_w32_update
                   (λh. h(PTR_COERCE(32 signed word → 32 word)
                           (MsIntVec_C.data_C
                             (decision_C (heap_MsSolver_C s p)) +⇩p
                            v) :=
                            UCAST(8 → 32) e))
                   s);
            return 1
          }"

lemma sd_fold: "ms_solver_set_decision_var' p v e =
  do {
  guard (λs. IS_VALID(MsSolver_C) s p);
  ret ← gets (λs. failed_C (heap_MsSolver_C s p) ≠ 0);
  ret ← return (ret ∨ v < 0);
  ret ←
    condition (λs. ret)
      (return (1::int))
      (gets
        (λs. if MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p))
                ≤ SCAST(32 signed → 64) (word_of_int v)
             then (1::int) else 0));
  condition (λs. ret ≠ 0)
    (solver_fail' p)
    (do {
       ret ←
         condition (λs. e ≠ 0)
           (do {
              ret'_Bool'1 ← gets_the (ms_heap_contains' (shp p) v);
              return (if ret'_Bool'1 = 0 then (1::int) else 0)
            })
           (return (0::int));
       ret ← condition (λs. ret ≠ 0)
               (do {
                  ret'_Bool'2 ← ms_heap_insert' (shp p) v;
                  return (if ret'_Bool'2 = 0 then (1::int) else 0)
                })
               (return (0::int));
       condition (λs. ret ≠ 0)
         (solver_fail' p)
         (sd_tail p v e)
     })
  }"
  unfolding ms_solver_set_decision_var'_def sd_tail_def by (rule refl)


definition sd_upd :: "cst ⇒ nat ⇒ bool ⇒ cst" where
  "sd_upd cs v e = cs⦇dec := (dec cs)[v := (if e then 1 else 0)],
        ctr := (ctr cs)⦇dec_vars :=
                 (if e ∧ dec cs ! v = 0 then dec_vars (ctr cs) + 1
                  else if ¬ e ∧ dec cs ! v ≠ 0 then dec_vars (ctr cs) - 1
                  else dec_vars (ctr cs))⦈⦈"

lemma set_dec_sd_upd: "set_dec cs v e H IX = sd_upd (cs⦇hp := H, hix := IX⦈) v e"
  by (simp add: set_dec_def sd_upd_def)

lemma sd_tail_spec:
  assumes rep: "solver_rep t p cs" and k: "0 ≤ v" "nat v < length (dec cs)" and eb: "e ≤ 1"
  shows "sd_tail p v e ∙ t ⦃λr u. r = Result 1 ∧ solver_rep u p (sd_upd cs (nat v) (e ≠ 0)) ∧ sstep t p {} u⦄"
proof -
  have k': "nat v < length (iget IDecision cs)" using k by simp
  note rd = solver_ivec_read[OF rep k(1) k', simplified]
  have ue: "sint (UCAST(8 → 32) e) = (if e ≠ 0 then 1 else 0)" by (rule sint_ucast_bool[OF eb])
  have dz: "(word_of_int (dec cs ! nat v) = (0 :: 32 word)) ⟷ dec cs ! nat v = 0"
    using rd by (metis word_sint.Rep_inject sint_0)
  have r0: "IS_VALID(MsSolver_C) t p" by (rule solver_rep_valid[OF rep])
  show ?thesis
  proof (cases "e ≠ 0")
    case E: True
    have E': "(e ≠ 0) = True" "(e = 0) = False" using E by simp_all
    show ?thesis
    proof (cases "dec cs ! nat v = 0")
      case D: True
      let ?t2 = "heap_MsSolver_C_map p (λ_. dec_vars_C_update (λa. a + 1) (heap_MsSolver_C t p)) t"
      have w: "solver_rep ?t2 p (cs⦇ctr := (ctr cs)⦇dec_vars := dec_vars (ctr cs) + 1⦈⦈) ∧ sstep t p {} ?t2"
        by (rule solver_rep_dec_vars_write[OF rep])
      note st = solver_rep_ivec_set[OF w[THEN conjunct1] k(1), of IDecision "UCAST(8 → 32) e", simplified]
      have eq: "dec_update (λxs. xs[nat v := 1]) (cs⦇ctr := (ctr cs)⦇dec_vars := dec_vars (ctr cs) + 1⦈⦈) =
                sd_upd cs (nat v) (e ≠ 0)"
        using E D by (simp add: sd_upd_def)
      show ?thesis
        unfolding sd_tail_def E' condition_True condition_False
        apply runs_to_vcg
        using r0 rd dz D k' apply simp_all
        using st w ue eq E apply simp_all
        apply (all ‹(blast intro: sstep_trans)?›)
        done
    next
      case D: False
      note st = solver_rep_ivec_set[OF rep k(1) k', of "UCAST(8 → 32) e", simplified]
      have eq: "dec_update (λxs. xs[nat v := 1]) cs = sd_upd cs (nat v) (e ≠ 0)"
        using E D by (simp add: sd_upd_def)
      show ?thesis
        unfolding sd_tail_def E' condition_True condition_False
        apply runs_to_vcg
        using r0 rd dz D k' apply simp_all
        using st ue eq E by simp_all
    qed
  next
    case E: False
    have E': "(e ≠ 0) = False" "(e = 0) = True" using E by simp_all
    show ?thesis
    proof (cases "dec cs ! nat v = 0")
      case D: False
      let ?t2 = "heap_MsSolver_C_map p (λ_. dec_vars_C_update (λa. a - 1) (heap_MsSolver_C t p)) t"
      have w: "solver_rep ?t2 p (cs⦇ctr := (ctr cs)⦇dec_vars := dec_vars (ctr cs) - 1⦈⦈) ∧ sstep t p {} ?t2"
        by (rule solver_rep_dec_vars_write[OF rep])
      note st = solver_rep_ivec_set[OF w[THEN conjunct1] k(1), of IDecision "UCAST(8 → 32) e", simplified]
      have eq: "dec_update (λxs. xs[nat v := 0]) (cs⦇ctr := (ctr cs)⦇dec_vars := dec_vars (ctr cs) - 1⦈⦈) =
                sd_upd cs (nat v) (e ≠ 0)"
        using E D by (simp add: sd_upd_def)
      show ?thesis
        unfolding sd_tail_def E' condition_True condition_False
        apply runs_to_vcg
        using r0 rd dz D k' apply simp_all
        using st w ue eq E apply simp_all
        apply (all ‹(blast intro: sstep_trans)?›)
        done
    next
      case D: True
      note st = solver_rep_ivec_set[OF rep k(1) k', of "UCAST(8 → 32) e", simplified]
      have eq: "dec_update (λxs. xs[nat v := 0]) cs = sd_upd cs (nat v) (e ≠ 0)"
        using E D by (simp add: sd_upd_def)
      show ?thesis
        unfolding sd_tail_def E' condition_True condition_False
        apply runs_to_vcg
        using r0 rd dz D k' apply simp_all
        using st ue eq E by simp_all
    qed
  qed
qed

lemma ms_solver_set_decision_var'_spec:
  assumes rep: "solver_rep s p cs" and eb: "e ≤ 1" and vb: "v < 2^31"
    and ld: "length (dec cs) = nv cs" and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) = nv cs"
  shows "ms_solver_set_decision_var' p v e ∙ s ⦃λr t.
     if failed cs ∨ v < 0 ∨ nv cs ≤ nat v
     then r = Result 0 ∧ Dead t p ∧ sstep s p {} t
     else (r = Result 1 ∧ (∃H IX. set_dec_heap cs (nat v) (e ≠ 0) H IX ∧
                                  solver_rep t p (set_dec cs (nat v) (e ≠ 0) H IX)) ∧ sstep s p {} t) ∨
          (r = Result 0 ∧ Dead t p ∧ sstep s p {} t)⦄"
proof (cases "failed cs ∨ v < 0 ∨ nv cs ≤ nat v")
  case True
  show ?thesis unfolding ms_solver_set_decision_var'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] apply simp
    using True solver_failed_read[OF rep] solver_var_check[OF rep _ vb]
    by (auto intro!: runs_to_weaken[OF solver_fail'_solver[OF rep]])
next
  case False
  have k: "0 ≤ v" "v < int (nv cs)" using False by auto
  have nf: "failed_C (heap_MsSolver_C s p) = 0" using False solver_failed_read[OF rep] by auto
  have nc: "¬ MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C'']))) ≤ SCAST(32 signed → 64) (word_of_int v)"
    using False solver_var_check[OF rep k(1) vb] by simp
  have kd: "nat v < length (dec cs)" using k ld by simp
  have r0: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have nv0: "¬ v < 0" using k by simp
  note tl = sd_tail_spec[OF rep k(1) kd eb]
  have keys: "heap_keys_ok (hp cs) (hix cs)" by (rule solver_keys_ok[OF rep])
  show ?thesis
  proof (cases "e ≠ 0")
    case E: False
    have E': "(e ≠ 0) = False" using E by simp
    have sh: "set_dec_heap cs (nat v) False (hp cs) (hix cs)" using keys by (simp add: set_dec_heap_def)
    have eq: "sd_upd cs (nat v) False = set_dec cs (nat v) False (hp cs) (hix cs)"
      by (simp add: set_dec_sd_upd)
    show ?thesis unfolding sd_fold E' condition_False
      supply runs_to_weaken[OF tl, runs_to_vcg]
      apply runs_to_vcg
      using r0 nf nc nv0 False sh eq E by (auto simp del: sd_upd_def)
  next
    case E: True
    have E': "(e ≠ 0) = True" using E by simp
    show ?thesis
    proof (cases "v ∈ set (hp cs)")
      case M: True
      have sh: "set_dec_heap cs (nat v) True (hp cs) (hix cs)" using keys M k
        by (auto simp: set_dec_heap_def)
      have eq: "sd_upd cs (nat v) True = set_dec cs (nat v) True (hp cs) (hix cs)"
        by (simp add: set_dec_sd_upd)
      show ?thesis unfolding sd_fold E' condition_True
        supply runs_to_weaken[OF tl, runs_to_vcg] contains_vcg[OF rep vb, runs_to_vcg]
        apply runs_to_vcg
        using r0 nf nc nv0 False sh eq M E by (auto simp del: sd_upd_def)
    next
      case M: False
      show ?thesis unfolding sd_fold E' condition_True
        supply contains_vcg[OF rep vb, runs_to_vcg] ins_vcg[OF rep k vb na lh, runs_to_vcg]
        apply runs_to_vcg
        using r0 nf nc nv0 M apply simp_all
        subgoal for t
          apply (clarsimp simp: ins_post_def)
          subgoal for cs' by (rule runs_to_weaken[OF solver_fail'_after]) (use False in auto)
          done
        subgoal for va t
        proof -
          assume P: "ins_post s p cs v (Result va) t" "va ≠ 0"
          then obtain H IX where h: "solver_rep t p (cs⦇hp := H, hix := IX⦈)" "heap_keys_ok H IX"
              "set H = insert v (set (hp cs))" "length IX = length (hix cs)" and st: "sstep s p {} t"
            by (auto simp: ins_post_def)
          have kd': "nat v < length (dec (cs⦇hp := H, hix := IX⦈))" using kd by simp
          have sh: "set_dec_heap cs (nat v) True H IX" using h k by (simp add: set_dec_heap_def)
          show ?thesis
            apply (rule runs_to_weaken[OF sd_tail_spec[OF h(1) k(1) kd' eb]])
            using sh st E False sstep_trans[OF st] by (auto simp: set_dec_sd_upd simp del: sd_upd_def)
        qed
        done
    qed
  qed
qed

corollary ms_solver_set_decision_var'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and eb: "e ≤ 1" and vb: "v < 2^31"
    and ai: "AINV F0 cs"
  shows "ms_solver_set_decision_var' p v e ∙ s ⦃λr t.
     if v < 0 ∨ nv cs ≤ nat v then r = Result 0 ∧ Dead t p ∧ sstep s p {} t
     else (r = Result 1 ∧ (∃H IX. solver_rep t p (set_dec cs (nat v) (e ≠ 0) H IX) ∧
                                  solver_wf (set_dec cs (nat v) (e ≠ 0) H IX) ∧
                                  AINV F0 (set_dec cs (nat v) (e ≠ 0) H IX) ∧
                                  α (set_dec cs (nat v) (e ≠ 0) H IX) = α cs) ∧ sstep s p {} t) ∨
          (r = Result 0 ∧ Dead t p ∧ sstep s p {} t)⦄"
proof -
  have w0: "length (dec cs) = nv cs" "nv cs ≤ length (act cs)" "length (hix cs) = nv cs"
    using solver_wfD(1)[OF wf] by (simp_all add: W0_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_set_decision_var'_spec[OF rep eb vb w0]])
    using wf_not_failed[OF wf] set_dec_wf[OF wf] set_dec_AINV[of F0 cs] set_dec_alpha[of cs] ai
    apply (auto split: if_splits)
    by (meson not_le)+
qed

section ‹3.2.10 ‹ms_solver_unchecked_enqueue››

lemma sint_ucast_64_32:
  assumes "unat j < 2^31" shows "sint (UCAST(64 → 32) j) = int (unat j)"
proof -
  have u: "UCAST(64 → 32) j = (word_of_int (int (unat j)) :: 32 word)" by (rule word_eqI) (simp add: bit_simps)
  have b1: "- (2^31) ≤ int (unat j)" by (rule order_trans[of _ 0]) simp_all
  have b0: "int (unat j) < int 2147483648" unfolding of_nat_less_iff using assms by simp
  have b2: "int (unat j) < 2^31" using b0 by simp
  show ?thesis unfolding u by (rule sint_word_of_int_32u[OF b1 b2])
qed

lemma sint_ucast_s32_32: "sint (UCAST(32 signed → 32) x) = sint x"
proof -
  have n31: "⋀n::nat. n < 32 ⟹ 31 ≤ n ⟹ n = 31" by simp
  have u: "UCAST(32 signed → 32) x = (word_of_int (sint x) :: 32 word)"
    by (rule word_eqI) (auto simp: bit_simps min_def dest: n31)
  show ?thesis unfolding u by (rule sint_word_of_int_32u) (use sint_ge[of x] sint_lt[of x] in simp_all)
qed

lemma sstep_trans_local:
  assumes 1: "sstep s p X t" and 2: "sstep t p {} u"
    and loc: "∀x∈X. x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  shows "sstep s p X u ∧ (∀x∈X. heap_typing u x = heap_typing t x)"
proof -
  obtain B1 where b1: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1 ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B1"
    using 1 by (auto simp: sstep_def)
  obtain B2 where b2: "sfresh t (sfp t p) B2" "lframe (sfp t p ∪ B2 ∪ {}) t u" "sfp u p ⊆ sfp t p ∪ B2"
    using 2 by (auto simp: sstep_def)
  have dX: "X ∩ (sfp t p ∪ B2) = {}" using b2(1) loc by (auto simp: sfresh_def)
  have fr: "lframe (sfp s p ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sfp s p) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sfp s p ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sfp s p ∪ B1 ∪ X")
      case True
      moreover have "x ∉ X ∨ x ∈ B1" using x dX by blast
      ultimately show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sfp t p" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have "sstep s p X u" unfolding sstep_def using fr sf b2(3) b1(3) by blast
  moreover have "∀x∈X. heap_typing u x = heap_typing t x" using lframe_typing_out[OF b2(2)] dX by blast
  ultimately show ?thesis by blast
qed

end
