(* Layer 3 (continued): minimisation, backjump swap and the whole
   ms_solver_analyze (core.c) over the AutoCorres2 abstraction. *)
theory Analyze3
  imports Analyze2
begin

section ‹Folding the top level›

text ‹The tail after the resolution loop (lines 128-198) and the remainder
  of the inlined first iteration (lines 116-127 and the loop).›
definition an_tail :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr ⇒ int ⇒ (8 word, 'a, lifted_globals) exn_monad" where
  "an_tail p lvp bj pl = do {
     liftE (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp)))) });
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp)) :=
                                        UCAST(32 signed → 32) (word_of_int pl xor 1))) s);
     ret'_Bool'1 ← liftE (ms_vec_copy' lvp (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])));
     when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
     guard (λs. IS_VALID(MsSolver_C) s p);
     kept ← an_kept p lvp;
     liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); guard (λs. IS_VALID(MsIntVec_C) s lvp) });
     modify (λs. heap_MsSolver_C_map p (λ_. max_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (heap_MsSolver_C s p)) s);
     guard (λs. IS_VALID(MsIntVec_C) s lvp);
     modify (heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kept) (h lvp))));
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. tot_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (heap_MsSolver_C s p)) s);
     an_bjset p lvp bj;
     guard (λs. IS_VALID(MsSolver_C) s p);
     j ← whileLoop (λj s. j < MsIntVec_C.size_C (analyze_toclear_C (heap_MsSolver_C s p))) (lr_rbody p) 0;
     throw 1
   }"

definition an_first :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr ⇒ 64 word ⇒ 64 word ⇒ (8 word, 'a, lifted_globals) exn_monad" where
  "an_first p lvp bj ix0 pc0 = do {
     (found, index, pl, var) ← try (whileLoop (λ(found, index, pl, var) s. 0 < index) (an_sbody p) (0, ix0, - 2, 0));
     when (found = 0 ∨ pc0 = 0) (liftE (solver_fail' p) >>= throw);
     liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                 guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var))) });
     conflict ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var) := 0)) s);
     (conflict, index, pl, path_count) ← whileLoop (λ(conflict, index, pl, path_count) s. 0 < path_count) (an_obody p lvp) (conflict, index, pl, pc0 - 1);
     an_tail p lvp bj pl
   }"

lemmas an_top = an_fold[folded an_tail_def, folded an_first_def]

section ‹Frame facts›

lemma min_inv_afr:
  assumes "afr cs c" "wf_except_W7 cs"
  shows "min_inv c Lc0 sn tc i kept ln = min_inv cs Lc0 sn tc i kept ln"
  using lc_ok_afr[OF assms] afr_reads[OF assms(1)] by (simp add: min_inv_def)

lemma arep_frame:
  assumes ar: "arep cs p lvp t sn tc L" and fr: "lframe A t t'" and d: "A ∩ afp t p lvp = {}"
  shows "arep cs p lvp t' sn tc L ∧ afp t' p lvp = afp t p lvp"
proof -
  obtain c st where fc: "afr cs c" and rep: "solver_rep t p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep t lvp L" and ls: "lsep t p lvp" using ar by (rule arepE)
  have d1: "A ∩ sfp t p = {}" "A ∩ int.fp t lvp = {}" using d by (auto simp: afp_def)
  note R = solver_rep_frame[OF rep fr d1(1)]
  note I = irep_frame[OF ir fr d1(2)]
  have ty: "∀x∈int.fp t lvp. heap_typing t' x = heap_typing t x" using lframe_typing_out[OF fr] d1(2) by blast
  have "x ∉ stack_free (heap_typing t')" if x: "x ∈ int.fp t' lvp" for x
  proof
    assume "x ∈ stack_free (heap_typing t')"
    then have "x ∈ stack_free (heap_typing t)" using stack_free_pt[of x "heap_typing t'" "heap_typing t"] ty x I by simp
    then show False using ls x I by (auto simp: lsep_def)
  qed
  then have "lsep t' p lvp" using ls R I by (auto simp: lsep_def)
  then show ?thesis using R I fc by (auto simp: afp_def intro: arepI)
qed

text ‹Some solver and vector representation (also after a failure).›
definition aok :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ bool" where
  "aok t p lvp ⟷ (∃c. solver_rep t p c) ∧ (∃L. irep t lvp L) ∧ lsep t p lvp"

lemma arep_aok: "arep cs p lvp t sn tc L ⟹ aok t p lvp"
  by (auto simp: aok_def arep_def)

lemma aok_frame:
  assumes ar: "aok t p lvp" and fr: "lframe A t t'" and d: "A ∩ afp t p lvp = {}"
  shows "aok t' p lvp ∧ afp t' p lvp = afp t p lvp"
proof -
  obtain c L where rep: "solver_rep t p c" and ir: "irep t lvp L" and ls: "lsep t p lvp" using ar by (auto simp: aok_def)
  have d1: "A ∩ sfp t p = {}" "A ∩ int.fp t lvp = {}" using d by (auto simp: afp_def)
  note R = solver_rep_frame[OF rep fr d1(1)]
  note I = irep_frame[OF ir fr d1(2)]
  have ty: "∀x∈int.fp t lvp. heap_typing t' x = heap_typing t x" using lframe_typing_out[OF fr] d1(2) by blast
  have "x ∉ stack_free (heap_typing t')" if x: "x ∈ int.fp t' lvp" for x
  proof
    assume "x ∈ stack_free (heap_typing t')"
    then have "x ∈ stack_free (heap_typing t)" using stack_free_pt[of x "heap_typing t'" "heap_typing t"] ty x I by simp
    then show False using ls x I by (auto simp: lsep_def)
  qed
  then have "lsep t' p lvp" using ls R I by (auto simp: lsep_def)
  then show ?thesis using R I by (auto simp: afp_def aok_def)
qed

section ‹An address-taken ‹bool› local in the joint frame›

lemma w8_stack_acquireA:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_w8.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_w8.stack_ptr_acquire 1 vs p d s) = d ∧ heap_w8 (heap_w8.stack_ptr_acquire 1 vs p d s) p = vs ! 0"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_w8_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_w8_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_w8.stack_ptr_acquire_def)
qed

lemma w8_stack_release_localA:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_w8.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_w8_update (λh. h(p := ZERO(8 word))) u"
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(8 word))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(8 word))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(8 word)"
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
  have e2: "heap_w8.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_w8.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma w8_stack_wrapA:
  assumes ar: "arep cs p lvp s sn tc L"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
    and body: "⋀s1. arep cs p lvp s1 sn tc L ⟹ afp s1 p lvp = afp s p lvp ⟹ IS_VALID(8 word) s1 ptr ⟹
                xsep s1 p lvp (ptr_span ptr) ⟹ heap_w8 s1 ptr = vs ! 0 ⟹ heap_typing s1 = d ⟹
        f ∙ s1 ⦃λr t. astep s1 p lvp (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     aok t p lvp ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ afp t p lvp = {} ⟹ lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_w8.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           astep s p lvp Y (heap_w8.stack_ptr_release 1 ptr t) ∧ R r (heap_w8.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w8.stack_ptr_acquire 1 vs ptr d s"
  obtain c0 st0 where rep: "solver_rep s p (c0⦇seen := sn, stk := st0, tocl := tc⦈)" and ls: "lsep s p lvp"
    using ar by (rule arepE)
  note sfa = stack_alloc_facts[OF al]
  note AQ = w8_stack_acquireA[OF al, of vs]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d" and v0: "heap_w8 ?s1 ptr = vs ! 0"
    using AQ by simp_all
  have dj0: "ptr_span ptr ∩ afp s p lvp = {}"
    using solver_rep_stack_disj[OF rep] sfa(2) ls by (auto simp: afp_def lsep_def)
  note A1 = arep_frame[OF ar fr1 dj0]
  have v1: "IS_VALID(8 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (afp s p lvp) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "xsep ?s1 p lvp (ptr_span ptr)" unfolding xsep_def ty1 using tyd nsf dj0 A1 by (auto simp: disjoint_iff)
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF A1[THEN conjunct1] A1[THEN conjunct2] v1 xl1 v0 ty1]])
    fix r t
    assume P: "astep ?s1 p lvp (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               aok t p lvp ∧ R r t"
    obtain B where b: "sfresh ?s1 (afp ?s1 p lvp) B" "lframe (afp ?s1 p lvp ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "afp t p lvp ⊆ afp ?s1 p lvp ∪ B"
      using P by (auto simp: astep_def)
    have art: "aok t p lvp" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ afp ?s1 p lvp ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 A1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_w8.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w8_stack_release_localA[OF al tyt])
    have djt: "ptr_span ptr ∩ afp t p lvp = {}" using b(3) Bdj dj0 A1 by blast
    have sfB: "sfresh s (afp s p lvp) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) A1 in simp)
    note A3 = aok_frame[OF art lr djt]
    have L: "lframe (afp s p lvp ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (afp ?s1 p lvp ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use A1 in auto)
    qed
    have rvt: "root_ptr_valid (heap_typing t) ptr" using rv1 P by (simp add: root_ptr_valid_cong)
    obtain ct where rt: "solver_rep t p ct" using art by (auto simp: aok_def)
    have "astep s p lvp Y ?t3" unfolding astep_def
      using L sfB A3 b(3) A1 astep_cell_extra[OF rep fr1 dj0 P[THEN conjunct1] rt lr djt] by blast
    then show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ astep s p lvp Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P rvt by simp
  qed
qed

section ‹‹ms_solver_lit_redundant› keeps the typing of its out-cell›

text ‹The specification of Analyze.thy states the effect on ‹out› only
  through ‹sstep … (ptr_span out)›, which allows a retyping of ‹out›; the
  stack cell ‹redundant› of ‹ms_solver_analyze› must keep its type to be
  released.  The proofs of Analyze.thy are repeated here (‹lr_innerT›,
  ‹lr_outerT›) with this fact added to the paths that write ‹out›.›

lemma sstep_xloc_ty:
  assumes st: "sstep s p {} u" and l: "xloc s p X"
  shows "∀x∈X. heap_typing u x = heap_typing s x"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ {}) s u" using st by (auto simp: sstep_def)
  have dj: "X ∩ (sfp s p ∪ B ∪ {}) = {}" using l b(1) by (auto simp: xloc_def sfresh_def)
  show ?thesis using lframe_typing_out[OF b(2)] dj by blast
qed

definition li_postT where
  "li_postT cs q sn0 tc0 snE stE s0 p out r u ⟷
     ((∃i::64 word. r = Result i) ∧
      (∃sn st tc. red_inv cs q sn0 tc0 {} sn st tc ∧ solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ∧
        (∀l∈set (drop (length tc0) tc). 0 ≤ l) ∧
        (∃ns. st = stE @ ns ∧ card (seen_set sn) = card (seen_set snE) + length ns)) ∧
      sstep s0 p {} u ∧ heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)) ∨
     (r = Exn (0::8 word) ∧ Dead u p ∧ sstep s0 p {} u) ∨
     (r = Exn 1 ∧ (∃st. solver_rep u p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)) ∧
      sstep s0 p (ptr_span (out::8 word ptr)) u ∧ heap_w8 u out = 0 ∧
      (∀x∈ptr_span out. heap_typing u x = heap_typing s0 x))"

lemma lr_innerT:
  assumes rep0: "solver_rep s0 p (cs⦇seen := snE, stk := stE, tocl := tcE⦈)"
    and inn0: "red_inner cs q sn0 tc0 v 1 snE stE tcE" and nn0: "∀l∈set (drop (length tc0) tcE). 0 ≤ l"
    and cdef: "c = cpt s0 (sar p) (ar cs) (rsn cs ! v)" and tp: "unat tp = length tc0"
    and ol: "xloc s0 p (ptr_span out)" and vo: "IS_VALID(8 word) s0 out"
  shows "whileLoop (λi s. i < MsIntVec_C.size_C (literals_C (heap_MsClause_C s c)))
           (lr_ibody p c al out tp) 1 ∙ s0 ⦃li_postT cs q sn0 tc0 snE stE s0 p out⦄"
proof -
  have wf7: "wf_except_W7 cs" using red_invD(1)[OF red_innerD(1)[OF inn0]] .
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7] and wfa = wf7_arena[OF wf7]
  let ?r = "rsn cs ! v"
  note N0 = red_innerD[OF inn0]
  have rdb: "?r ∈ db_refs cs"
  proof -
    note W = wf7D[OF wf7]
    let ?t = "trail cs ! tpos cs v"
    have t: "?t ∈ set (trail cs)" "lit_var ?t = v" using tpos_props[OF W(2) N0(3)] by auto
    have "rsn cs ! lit_var ?t ≠ cref_undef" using N0(4) t(2) by simp
    from W4_reason(1)[OF W(2,5,6) t(1) this] show ?thesis using t(2) by simp
  qed
  have CR: "⋀u sn st tc. solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ⟹
              heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p) ⟹ clause_rep u c (cl cs ?r)"
  proof -
    fix u sn st tc
    assume ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"
    have cu: "cpt u (sar p) (ar cs) ?r = c" using ae cdef by (simp add: cpt_def)
    have rin: "?r ∈ arefs (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using db_arefs[OF wf7 rdb] by simp
    have wfa': "arena_wf (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using wfa by simp
    show "clause_rep u c (cl cs ?r)" using clause_ptr(1)[OF ru wfa' rin] cu by (simp add: cl_def)
  qed
  have SZ: "⋀u sn st tc. solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈) ⟹
              heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p) ⟹
              unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))) = length (clits cs ?r)"
    using clause_size_read[OF CR] by (simp add: clits_def)
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (∀i. r = Result i ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i u) ∧
                  (∀e. r = Exn e ⟶ li_postT cs q sn0 tc0 snE stE s0 p out r u)" and
         R="measure (λ(i, u). length (clits cs ?r) - unat i)"])
    fix i u
    assume I: "(∀i'. Result i = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' u) ∧
               (∀e. Result i = Exn e ⟶ li_postT cs q sn0 tc0 snE stE s0 p out (Result i) u)"
      and C: "i < MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
    obtain sn st tc ns where inn: "red_inner cs q sn0 tc0 v (unat i) sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l" and sts: "st = stE @ ns"
      and cd: "card (seen_set sn) = card (seen_set snE) + length ns"
      and st: "sstep s0 p {} u" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"
      using I by (auto simp: li_inv_def)
    note N = red_innerD[OF inn]
    note IV = red_invD[OF N(1)]
    have cu: "cpt u (sar p) (ar cs) ?r = c" using ae cdef by (simp add: cpt_def)
    have i1: "1 ≤ unat i" using N(5) .
    have wfa': "arena_wf (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using wfa by simp
    show "lr_ibody p c al out tp i ∙ u ⦃λr t. ((∀i'. r = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' t) ∧
            (∀e. r = Exn e ⟶ li_postT cs q sn0 tc0 snE stE s0 p out r t)) ∧
            (∀b. r = Result b ⟶ ((b, t), i, u) ∈ measure (λ(i, u). length (clits cs ?r) - unat i))⦄"
    proof (cases "unat i < length (clits cs ?r)")
      case False
      have "False" using C SZ[OF ru ae] False by (simp add: word_less_nat_alt)
      then show ?thesis ..
    next
      case jl: True
      note L = red_lit[OF inn jl]
      have rin: "?r ∈ arefs (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using db_arefs[OF wf7 L(3)] by simp
      have cr: "clause_rep u c (cl cs ?r)" by (rule CR[OF ru ae])
      let ?l = "clits cs ?r ! unat i"
      let ?w = "lit_var ?l"
      have l0: "0 ≤ ?l" using false_valid[OF wf7D(2)[OF wf7] L(1)] by simp
      have lb: "?l < 2147483648" by (rule valid_lit_small[OF l0 L(2) nvb])
      have kw: "?l div 2 = int ?w" by (rule lit_div2[OF l0])
      have AV: "⋀Q. Q (Result (?l div 2)) u ⟹ analysis_var' p ?l ∙ u ⦃Q⦄"
        by (rule analysis_var_vcg[OF ru]) (use nf L(2) l0 lb in simp_all)
      note CL = clause_lit_read[OF cr, of "unat i"]
      have rl: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint i))"
        "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c)) +⇩p uint i))) = ?l"
        unfolding uint_nat using CL jl by (simp_all add: clits_def)
      have wl: "?w < length sn" "?w < length (lvl cs)" "?w < length (rsn cs)"
        using IV(3) L(2) wf7D(1)[OF wf7] by (simp_all add: W0_def)
      note SR = bcp_ivec_read[OF ru, of ?w ISeen] and LR = bcp_ivec_read[OF ru, of ?w ILevels]
        and RR = cvec_read[OF ru, of ?w CReasons]
      have rd: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)))"
        "(heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2))) = 0) = (sn ! ?w = 0)"
        "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))"
        "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p (?l div 2)))) = lvl cs ! ?w"
        "IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (?l div 2))"
        "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (?l div 2)) = rsn cs ! ?w"
        using SR LR RR wl unfolding kw by (simp_all add: w32_eq0)
      have k0: "0 ≤ ?l div 2" "nat (?l div 2) < length (lvl cs)" "nat (?l div 2) < length (seen (cs⦇seen := sn, stk := st, tocl := tc⦈))"
        using kw wl by simp_all
      have AL: "⋀Q. ∀x. Q (Result x) u ⟹ gets_the (analysis_abstract_level' p (?l div 2)) ∙ u ⦃Q⦄"
        by (rule abs_level_vcg[OF ru k0(1)]) (use k0 in simp_all)
      note W1 = seen_set_ar[OF ru k0(1) k0(3), of 1]
      have nw: "nat (?l div 2) = ?w" using kw by simp
      have r1: "solver_rep (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u) p
                  (cs⦇seen := sn[?w := 1], stk := st, tocl := tc⦈)"
        using W1 nw by simp
      have st1: "sstep s0 p {} (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u)"
        using sstep_trans[OF st W1[THEN conjunct2, THEN conjunct2, THEN conjunct1]] by simp
      have ae1: "heap_MsArena_C (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p (?l div 2)) := 1)) u) (sar p) =
                 heap_MsArena_C s0 (sar p)" using W1 ae by simp
      have lr: "- 2147483648 ≤ ?l" "?l < 2147483648" using l0 lb by simp_all
      note P1 = push_ar[OF r1, of IStack, simplified, OF lr]
      have szl: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))) = length (clits cs ?r)"
        using clause_size_read[OF cr] by (simp add: clits_def)
      have i1: "unat (i + 1) = Suc (unat i)" using unat_suc_64[OF jl, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"] szl by simp
      have M: "length (clits cs ?r) - unat (i + 1) < length (clits cs ?r) - unat i" using i1 jl by simp
      have skip: "¬ (sn ! ?w = 0 ∧ 0 < lvl cs ! ?w) ⟹ li_inv cs q sn0 tc0 v snE stE s0 p (i + 1) u"
        using red_skip[OF inn jl] ru nn sts cd st ae i1 unfolding li_inv_def by auto
      have tpl: "unat tp ≤ length tc" using tp IV(7) by simp
      have vl: "∀l∈set (drop (unat tp) tc). 0 ≤ l ∧ lit_var l < nv cs" using nn IV(9) tp by simp
      note LRS = lr_restore[OF ru nf nvb IV(3) tpl vl, folded heap_MsSolver_C_comp_reads(10)]
      show ?thesis
        unfolding lr_ibody_def
        supply AV[runs_to_vcg] AL[runs_to_vcg] runs_to_weaken[OF P1, runs_to_vcg]
          solver_fail'_after[OF r1 st1, runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all only: rl)
        subgoal using cr by (simp add: clause_rep_def)
        apply runs_to_vcg
        subgoal using l0 by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal using rd by simp
        subgoal premises P for x t
        proof -
          have c1: "sn ! ?w = 0" "0 < lvl cs ! ?w" "rsn cs ! ?w ≠ cref_undef"
            using P(2,3,4) rd by (simp_all add: cref_undef_def)
          have rt: "solver_rep t p (cs⦇seen := sn[?w := 1], stk := st @ [?l], tocl := tc⦈)"
            using P(6) by (simp add: comp_def)
          have st2: "sstep s0 p {} t" by (rule sstep_trans[OF st1 P(7)])
          have ae2: "heap_MsArena_C t (sar p) = heap_MsArena_C s0 (sar p)" using P(8) ae1 by simp
          note P2 = push_ar[OF rt, of IToclear, simplified, OF lr]
          have RP: "red_inner cs q sn0 tc0 v (Suc (unat i)) (sn[?w := 1]) (st @ [?l]) (tc @ [?l])"
            by (rule red_push[OF inn jl c1])
          have ns: "?w ∉ seen_set sn" using c1(1) seen_set_iff[OF wl(1)] by simp
          have cd': "card (seen_set (sn[?w := 1])) = card (seen_set snE) + length (ns @ [?l])"
            using cd ns seen_set_upd1[OF wl(1)] finite_subset[OF _ finite_lessThan, of "seen_set sn" "length sn"]
              seen_set_lt[of _ sn] by (auto simp: subset_iff)
          have nn': "∀l∈set (drop (length tc0) (tc @ [?l])). 0 ≤ l" using nn l0 IV(7) by simp
          show ?thesis
            supply runs_to_weaken[OF P2, runs_to_vcg] solver_fail'_after[OF rt st2, runs_to_vcg]
            apply runs_to_vcg
            subgoal premises Q for t2
            proof -
              have rt2: "solver_rep t2 p (cs⦇seen := sn[?w := 1], stk := st @ [?l], tocl := tc @ [?l]⦈)"
                using Q(1) by (simp add: comp_def)
              have "cpt t2 (sar p) (ar cs) ?r = c" using Q(3) ae2 cdef by (simp add: cpt_def)
              then show ?thesis using clause_ptr(3)[OF rt2, of ?r] wfa rin by simp
            qed
            subgoal premises Q for t2
            proof -
              have rt2: "solver_rep t2 p (cs⦇seen := sn[?w := 1], stk := st @ [?l], tocl := tc @ [?l]⦈)"
                using Q(1) by (simp add: comp_def)
              have e: "∃ns'. st @ [?l] = stE @ ns' ∧ card (seen_set (sn[?w := 1])) = card (seen_set snE) + length ns'"
                using sts cd' by (intro exI[of _ "ns @ [?l]"]) simp
              have A: "∃sn' st' tc'. red_inner cs q sn0 tc0 v (Suc (unat i)) sn' st' tc' ∧
                  solver_rep t2 p (cs⦇seen := sn', stk := st', tocl := tc'⦈) ∧
                  (∀l∈set (drop (length tc0) tc'). 0 ≤ l) ∧
                  (∃ns. st' = stE @ ns ∧ card (seen_set sn') = card (seen_set snE) + length ns)"
                by (rule exI[of _ "sn[?w := 1]"], rule exI[of _ "st @ [?l]"], rule exI[of _ "tc @ [?l]"])
                   (use RP rt2 nn' e in blast)
              have B: "sstep s0 p {} t2" using sstep_trans[OF st2] Q by blast
              have C: "heap_MsArena_C t2 (sar p) = heap_MsArena_C s0 (sar p)" using Q ae2 by simp
              show ?thesis unfolding li_inv_def i1 using A B C by blast
            qed
            subgoal using M by simp
            subgoal by (auto simp: li_postT_def)
            done
        qed
        subgoal by (simp add: li_postT_def)
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal
          apply (rule runs_to_weaken[OF LRS])
          subgoal premises R for r t
          proof -
            obtain j where rj: "r = Result j" using R by blast
            have rr: "solver_rep t p (cs⦇seen := sn0, stk := st, tocl := tc⦈)"
              using R red_restore(1)[OF N(1)] tp by simp
            have stt: "sstep s0 p {} t" using sstep_trans[OF st] R by blast
            note SW = solver_rep_ivec_size_write[OF rr, of IToclear tp, simplified, OF tpl]
            have tk: "take (unat tp) tc = tc0" using red_restore(2)[OF N(1)] tp by simp
            let ?t1 = "heap_MsSolver_C_map p (λ_. analyze_toclear_C_update (MsIntVec_C.size_C_update (λa. tp)) (heap_MsSolver_C t p)) t"
            have r1': "solver_rep ?t1 p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)" using SW tk by (simp add: comp_def)
            have st1': "sstep s0 p {} ?t1" using sstep_trans[OF stt] SW by blast
            note OW = out_write[OF r1' st1' ol vo, of 0]
            note TY = sstep_xloc_ty[OF st1' ol]
            show ?thesis
              apply (simp add: rj)
              apply runs_to_vcg
              using solver_rep_valid[OF rr] OW TY by (auto simp: li_postT_def)
          qed
          done
        subgoal using solver_rep_valid[OF ru] by simp
        subgoal
          apply (rule runs_to_weaken[OF LRS])
          subgoal premises R for r t
          proof -
            obtain j where rj: "r = Result j" using R by blast
            have rr: "solver_rep t p (cs⦇seen := sn0, stk := st, tocl := tc⦈)"
              using R red_restore(1)[OF N(1)] tp by simp
            have stt: "sstep s0 p {} t" using sstep_trans[OF st] R by blast
            note SW = solver_rep_ivec_size_write[OF rr, of IToclear tp, simplified, OF tpl]
            have tk: "take (unat tp) tc = tc0" using red_restore(2)[OF N(1)] tp by simp
            let ?t1 = "heap_MsSolver_C_map p (λ_. analyze_toclear_C_update (MsIntVec_C.size_C_update (λa. tp)) (heap_MsSolver_C t p)) t"
            have r1': "solver_rep ?t1 p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)" using SW tk by (simp add: comp_def)
            have st1': "sstep s0 p {} ?t1" using sstep_trans[OF stt] SW by blast
            note OW = out_write[OF r1' st1' ol vo, of 0]
            note TY = sstep_xloc_ty[OF st1' ol]
            show ?thesis
              apply (simp add: rj)
              apply runs_to_vcg
              using solver_rep_valid[OF rr] OW TY by (auto simp: li_postT_def)
          qed
          done
        subgoal using cr by (simp add: clause_rep_def)
        subgoal using skip rd by simp
        subgoal using M by simp
        subgoal using cr by (simp add: clause_rep_def)
        subgoal using skip rd by simp
        subgoal using M by simp
        done
    qed
  next
    fix i u
    assume I: "(∀i'. Result i = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' u) ∧
               (∀e. Result i = Exn e ⟶ li_postT cs q sn0 tc0 snE stE s0 p out (Result i) u)"
      and C: "¬ i < MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
    obtain sn st tc ns where inn: "red_inner cs q sn0 tc0 v (unat i) sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l" and sts: "st = stE @ ns"
      and cd: "card (seen_set sn) = card (seen_set snE) + length ns"
      and st: "sstep s0 p {} u" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C s0 (sar p)"
      using I by (auto simp: li_inv_def)
    have "unat i = length (clits cs ?r)"
      using C SZ[OF ru ae] red_innerD(6)[OF inn] by (simp add: word_less_nat_alt)
    then have RD: "red_inv cs q sn0 tc0 {} sn st tc" using red_done inn by simp
    show "li_postT cs q sn0 tc0 snE stE s0 p out (Result i) u"
      unfolding li_postT_def using RD ru nn sts cd st ae by blast
  next
    fix e u
    show "(∀i'. Exn e = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' u) ∧
          (∀ea. Exn e = Exn ea ⟶ li_postT cs q sn0 tc0 snE stE s0 p out (Exn e) u) ⟹
          li_postT cs q sn0 tc0 snE stE s0 p out (Exn e) u" by simp
  next
    show "wf (measure (λ(i, u). length (clits cs ?r) - unat i))" by simp
  next
    have "li_inv cs q sn0 tc0 v snE stE s0 p 1 s0"
      unfolding li_inv_def
      apply (intro conjI)
       apply (rule exI[of _ snE], rule exI[of _ stE], rule exI[of _ tcE])
      using inn0 rep0 nn0 by simp_all
    then show "(∀i'. Result (1::64 word) = Result i' ⟶ li_inv cs q sn0 tc0 v snE stE s0 p i' s0) ∧
          (∀e. Result (1::64 word) = Exn e ⟶ li_postT cs q sn0 tc0 snE stE s0 p out (Result 1) s0)" by simp
  qed
qed

subsection ‹The stack loop (lines 57-87)›

definition lo_postT where
  "lo_postT cs q sn0 tc0 s1 p out r u ⟷
     (r = Result () ∧ (∃sn tc. red_inv cs q sn0 tc0 {} sn [] tc ∧ solver_rep u p (cs⦇seen := sn, stk := [], tocl := tc⦈) ∧
        (∀l∈set (drop (length tc0) tc). 0 ≤ l)) ∧
      sstep s1 p {} u) ∨
     (r = Exn (0::8 word) ∧ Dead u p ∧ sstep s1 p {} u) ∨
     (r = Exn 1 ∧ (∃st. solver_rep u p (cs⦇seen := sn0, stk := st, tocl := tc0⦈)) ∧
      sstep s1 p (ptr_span (out::8 word ptr)) u ∧ heap_w8 u out = 0 ∧
      (∀x∈ptr_span out. heap_typing u x = heap_typing s1 x))"

lemma lr_outerT:
  assumes rep1: "solver_rep s1 p (cs⦇seen := sn1, stk := st1, tocl := tc1⦈)"
    and inv1: "red_inv cs q sn0 tc0 {} sn1 st1 tc1" and nn1: "∀l∈set (drop (length tc0) tc1). 0 ≤ l"
    and tp: "unat tp = length tc0" and ol: "xloc s1 p (ptr_span out)" and vo: "IS_VALID(8 word) s1 out"
  shows "whileLoop (λret s. 0 < MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C s p)))
           (lr_obody p al out tp) () ∙ s1 ⦃lo_postT cs q sn0 tc0 s1 p out⦄"
proof -
  have wf7: "wf_except_W7 cs" using red_invD(1)[OF inv1] .
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7] and wfa = wf7_arena[OF wf7]
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (r = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧ (∀e. r = Exn e ⟶ lo_postT cs q sn0 tc0 s1 p out r u)" and
         R="measure (λ(_, u). lo_mu (nv cs) p u)"])
    fix a u
    assume I: "(Result a = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧
               (∀e. Result a = Exn e ⟶ lo_postT cs q sn0 tc0 s1 p out (Result a) u)"
      and C: "0 < MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C u p))"
    obtain sn st tc where inv: "red_inv cs q sn0 tc0 {} sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l" and st: "sstep s1 p {} u"
      using I by (auto simp: lo_inv_def)
    note IV = red_invD[OF inv]
    have szs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack))) = length st"
      using int.rep_len[OF solver_rep_ivec_rep[OF ru, of IStack, THEN conjunct1]] by simp
    have z: "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) ≠ 0" using C by (simp add: word_gt_0)
    have ne: "st ≠ []" using z szs by (cases st) (auto simp: unat_eq_zero)
    obtain st0 e where se: "st = st0 @ [e]" using ne by (metis append_butlast_last_id)
    note RP = red_pop[OF inv[unfolded se]]
    have ef: "false_lit cs e" "0 < lv cs (lit_var e)" "rsn cs ! lit_var e ≠ cref_undef"
      using IV(11) se by auto
    have e0: "0 ≤ e" "lit_var e < nv cs" using false_valid[OF wf7D(2)[OF wf7] ef(1)] by simp_all
    have eb: "e < 2147483648" by (rule valid_lit_small[OF e0 nvb])
    have AV: "⋀Q. Q (Result (e div 2)) u ⟹ analysis_var' p e ∙ u ⦃Q⦄"
      by (rule analysis_var_vcg[OF ru]) (use nf e0 eb in simp_all)
    let ?w = "lit_var e" let ?r = "rsn cs ! lit_var e"
    have kw: "e div 2 = int ?w" by (rule lit_div2[OF e0(1)])
    have wl: "?w < length (rsn cs)" using e0 wf7D(1)[OF wf7] by (simp add: W0_def)
    note RR = cvec_read[OF ru, of ?w CReasons]
    have rr: "IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (e div 2))"
      "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p (e div 2)) = ?r"
      using RR wl unfolding kw by simp_all
    have wfa': "arena_wf (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using wfa by simp
    have rin: "?r ∈ arefs (ar (cs⦇seen := sn, stk := st, tocl := tc⦈))" using db_arefs[OF wf7 RP(3)] by simp
    note cp = clause_ptr[OF ru wfa' rin]
    have k1: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) - 1) = length st0"
      using szs se ne C by (simp add: unat_minus_one)
    note TR = bcp_ivec_read[OF ru, of "length st0" IStack]
    have tr: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) +⇩p
               uint (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) - 1)))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) +⇩p
               uint (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_stack_C'']))) - 1)))) = e"
      unfolding uint_nat using TR k1 se by simp_all
    show "lr_obody p al out tp a ∙ u ⦃λr t. ((r = Result () ⟶ lo_inv cs q sn0 tc0 s1 p t) ∧
            (∀e. r = Exn e ⟶ lo_postT cs q sn0 tc0 s1 p out r t)) ∧
            (∀b. r = Result b ⟶ ((b, t), a, u) ∈ measure (λ(_, u). lo_mu (nv cs) p u))⦄"
      unfolding lr_obody_def
      supply AV[runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: tr)
      subgoal using solver_rep_valid[OF ru] by simp
      supply arena_get_const_vcg[OF ru wfa', runs_to_vcg]
      apply runs_to_vcg
      using rr rin cp(2) ef(3) solver_rep_valid[OF ru] apply (simp_all add: cref_undef_def)
      subgoal using e0 by simp
      subgoal using cp(3) by simp
      subgoal
      proof -
        let ?k = "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) - 1"
        let ?u2 = "heap_MsSolver_C_map p (λ_. analyze_stack_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsSolver_C u p)) u"
        have e1: "MsIntVec_C.size_C_update (λa. a - 1) (heap_MsIntVec_C u (ivp p IStack)) =
                  MsIntVec_C.size_C_update (λ_. ?k) (heap_MsIntVec_C u (ivp p IStack))"
          by (cases "heap_MsIntVec_C u (ivp p IStack)") simp
        have u2: "?u2 = heap_MsSolver_C_map p (λ_. isfld IStack (MsIntVec_C.size_C_update (λ_. ?k)) (heap_MsSolver_C u p)) u"
          using solver_map_ivec[of p IStack "MsIntVec_C.size_C_update (λa. a - 1)" u]
                solver_map_ivec[of p IStack "MsIntVec_C.size_C_update (λ_. ?k)" u] e1 by simp
        have kl: "unat ?k ≤ length st" using k1 se by simp
        have SW: "solver_rep (heap_MsSolver_C_map p (λ_. isfld IStack (MsIntVec_C.size_C_update (λ_. ?k)) (heap_MsSolver_C u p)) u) p
                    (iupd IStack (take (unat ?k)) (cs⦇seen := sn, stk := st, tocl := tc⦈)) ∧
                  sstep u p {} (heap_MsSolver_C_map p (λ_. isfld IStack (MsIntVec_C.size_C_update (λ_. ?k)) (heap_MsSolver_C u p)) u)"
          by (rule solver_rep_ivec_size_write[OF ru]) (use kl in simp_all)
        have r2: "solver_rep ?u2 p (cs⦇seen := sn, stk := st0, tocl := tc⦈)"
          using SW k1 se unfolding u2 by (simp add: comp_def)
        have st2: "sstep s1 p {} ?u2" unfolding u2 by (rule sstep_trans[OF st SW[THEN conjunct2]])
        have ae2: "heap_MsArena_C ?u2 (sar p) = heap_MsArena_C u (sar p)"
          unfolding u2 solver_map_ivec by (simp add: heap_MsArena_C_def)
        have cd: "cpt u (sar p) (ar cs) ?r = cpt ?u2 (sar p) (ar cs) ?r" using ae2 by (simp add: cpt_def)
        note OW = out_write[OF r2 st2 ol vo, of 0]
        note LI = lr_innerT[OF r2 RP(1) nn cd tp OW[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] OW[THEN conjunct1], of al]
        show ?thesis
          apply (rule runs_to_weaken[OF LI])
          subgoal premises P for r t
            using P unfolding li_postT_def
          proof (elim disjE conjE exE)
            fix i sn' st' tc' ns
            assume rr: "r = Result i" and inv': "red_inv cs q sn0 tc0 {} sn' st' tc'"
              and rt: "solver_rep t p (cs⦇seen := sn', stk := st', tocl := tc'⦈)"
              and nn': "∀l∈set (drop (length tc0) tc'). 0 ≤ l" and sts: "st' = st0 @ ns"
              and cd': "card (seen_set sn') = card (seen_set sn) + length ns"
              and stt: "sstep ?u2 p {} t"
            have l': "length sn' = nv cs" using red_invD(3)[OF inv'] .
            have cle: "card (seen_set sn') ≤ nv cs" using card_seen_le[of sn'] l' by simp
            have mu: "lo_mu (nv cs) p t < lo_mu (nv cs) p u"
              using lo_mu_rep[OF rt, of "nv cs"] lo_mu_rep[OF ru, of "nv cs"] cd' cle sts se by simp
            have li: "lo_inv cs q sn0 tc0 s1 p t"
              unfolding lo_inv_def using inv' rt nn' sstep_trans[OF st2 stt] by blast
            show ?thesis
              apply (simp add: rr)
              apply runs_to_vcg
              using solver_rep_valid[OF rt] li mu by simp_all
          next
            assume "r = Exn 0" "Dead t p" "sstep ?u2 p {} t"
            then show ?thesis using sstep_trans[OF st2] by (simp add: lo_postT_def)
          next
            fix st'
            assume "r = Exn 1" "solver_rep t p (cs⦇seen := sn0, stk := st', tocl := tc0⦈)"
              "sstep ?u2 p (ptr_span out) t" "heap_w8 t out = 0" "∀x∈ptr_span out. heap_typing t x = heap_typing ?u2 x"
            then show ?thesis using sstep_trans[OF st2] sstep_xloc_ty[OF st2 ol] by (auto simp: lo_postT_def)
          qed
          done
      qed
      done
  next
    fix a u
    assume I: "(Result a = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧
               (∀e. Result a = Exn e ⟶ lo_postT cs q sn0 tc0 s1 p out (Result a) u)"
      and C: "¬ 0 < MsIntVec_C.size_C (analyze_stack_C (heap_MsSolver_C u p))"
    obtain sn st tc where inv: "red_inv cs q sn0 tc0 {} sn st tc"
      and ru: "solver_rep u p (cs⦇seen := sn, stk := st, tocl := tc⦈)" and st: "sstep s1 p {} u"
      and nn: "∀l∈set (drop (length tc0) tc). 0 ≤ l"
      using I by (auto simp: lo_inv_def)
    have z: "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IStack)) = 0" using C by (simp add: word_gt_0)
    have "st = []"
      using z int.rep_len[OF solver_rep_ivec_rep[OF ru, of IStack, THEN conjunct1]] by simp
    then show "lo_postT cs q sn0 tc0 s1 p out (Result a) u"
      using inv ru st nn by (auto simp: lo_postT_def)
  next
    fix e u
    show "(Exn e = Result () ⟶ lo_inv cs q sn0 tc0 s1 p u) ∧ (∀ea. Exn e = Exn ea ⟶ lo_postT cs q sn0 tc0 s1 p out (Exn e) u) ⟹
          lo_postT cs q sn0 tc0 s1 p out (Exn e) u" by simp
  qed (use rep1 inv1 nn1 in ‹auto simp: lo_inv_def›)
qed

subsection ‹The whole function, keeping the typing of ‹out››

text ‹Stated for a logical state ‹cs› (Analyze_Steps) and the current marks
  ‹sn›, toclear ‹tc› and stack ‹st›; the precondition is ‹red_inv› at entry
  (‹red_init›, ‹min_red_pre›).›
lemma ms_solver_lit_redundant'_specT:
  assumes rep: "solver_rep s p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
    and red: "red_inv cs (lit_of l) sn tc {} sn [lit_of l] tc"
    and ol: "xloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_lit_redundant' p l al out ∙ s ⦃λr t. (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ (
     (r = Result 1 ∧ heap_w8 t out = 1 ∧ sstep s p (ptr_span out) t ∧
       (∃sn' tc'. red_inv cs (lit_of l) sn tc {} sn' [] tc' ∧
                  solver_rep t p (cs⦇seen := sn', stk := [], tocl := tc'⦈) ∧
                  (∀l∈set (drop (length tc) tc'). 0 ≤ l))) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ sstep s p (ptr_span out) t ∧
       (∃st'. solver_rep t p (cs⦇seen := sn, stk := st', tocl := tc⦈))) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p (ptr_span out) t))⦄"
proof -
  let ?q = "lit_of l"
  note IV = red_invD[OF red]
  have wf7: "wf_except_W7 cs" by (rule IV(1))
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7]
  have q: "false_lit cs ?q" using IV(11) by simp
  have q0: "0 ≤ ?q" "lit_var ?q < nv cs" using false_valid[OF wf7D(2)[OF wf7] q] by simp_all
  have qb: "?q < 2147483648" by (rule valid_lit_small[OF q0 nvb])
  have AV: "⋀Q. Q (Result (?q div 2)) s ⟹ analysis_var' p ?q ∙ s ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use nf q0 qb in simp_all)
  have inv1: "red_inv cs ?q sn tc {} sn [?q] tc" by (rule red)
  let ?s0 = "heap_MsSolver_C_map p (λ_. analyze_stack_C_update (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C s p)) s"
  have SW: "solver_rep ?s0 p (cs⦇seen := sn, stk := [], tocl := tc⦈) ∧ sstep s p {} ?s0"
    using solver_rep_ivec_size_write[OF rep, of IStack 0] by (simp add: comp_def)
  have r0: "solver_rep ?s0 p (cs⦇seen := sn, stk := [], tocl := tc⦈)" using SW by simp
  have st0: "sstep s p {} ?s0" using SW by simp
  have qr: "- (2^31) ≤ ?q" "?q < 2^31" using q0 qb by simp_all
  note PU = ms_vec_push'_solver[OF r0, of IStack, simplified, OF qr[simplified]]
  show ?thesis
    unfolding lr_fold
    supply AV[runs_to_vcg] runs_to_weaken[OF PU, runs_to_vcg] solver_fail'_after[OF r0 st0, runs_to_vcg]
    apply runs_to_vcg
    subgoal using q0 by simp
    subgoal using solver_rep_valid[OF rep] by simp
    subgoal premises P for t1
      using P sstep_xloc_ty[OF _ ol] by (auto dest: solver_rep_valid)
    subgoal premises P for t1
    proof -
      have r1: "solver_rep t1 p (cs⦇seen := sn, stk := [?q], tocl := tc⦈)" using P by (simp add: comp_def)
      have st1: "sstep s p {} t1" using P sstep_trans[OF st0] by blast
      have tp: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t1 (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])))) = length tc"
        using int.rep_len[OF solver_rep_ivec_rep[OF r1, of IToclear, THEN conjunct1]] by simp
      note OW0 = out_write[OF r1 st1 ol vo, of 0]
      have nn1: "∀l∈set (drop (length tc) tc). 0 ≤ l" by simp
      note LO = lr_outerT[OF r1 inv1 nn1 tp OW0[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] OW0[THEN conjunct1]]
      show ?thesis
        apply (rule runs_to_weaken[OF LO])
        subgoal premises Q for r t
          using Q unfolding lo_postT_def
        proof (elim disjE conjE exE)
          fix sn' tc'
          assume rr: "r = Result ()" and inv: "red_inv cs ?q sn tc {} sn' [] tc'"
            and rt: "solver_rep t p (cs⦇seen := sn', stk := [], tocl := tc'⦈)"
            and nn': "∀l∈set (drop (length tc) tc'). 0 ≤ l" and stt: "sstep t1 p {} t"
          have st2: "sstep s p {} t" by (rule sstep_trans[OF st1 stt])
          note OW = out_write[OF rt st2 ol vo, of 1]
          show ?thesis
            apply (simp add: rr)
            apply runs_to_vcg
            using OW inv nn' sstep_xloc_ty[OF st2 ol] by auto
        next
          assume "r = Exn 0" "Dead t p" "sstep t1 p {} t"
          then show ?thesis using sstep_mono[OF sstep_trans[OF st1], of "{}" t "ptr_span out"] sstep_xloc_ty[OF sstep_trans[OF st1] ol] by simp
        next
          fix st'
          assume "r = Exn 1" "solver_rep t p (cs⦇seen := sn, stk := st', tocl := tc⦈)"
            "sstep t1 p (ptr_span out) t" "heap_w8 t out = 0" "∀x∈ptr_span out. heap_typing t x = heap_typing t1 x"
          then show ?thesis using sstep_trans[OF st1] sstep_xloc_ty[OF st1 ol] by auto
        qed
        done
    qed
    apply (auto dest: sstep_xloc_ty[OF _ ol] intro: sstep_mono)
    done
qed

text ‹At the call of line 145 (‹ccmin_mode = 2›): success advances the
  minimisation invariant (‹min_redundant›), the restore path leaves marks and
  toclear unchanged.›
lemma red_inv_nn:
  assumes "red_inv cs q sn0 tc0 X sn st tc" "∀l∈set tc0. 0 ≤ (l::int)" "∀l∈set (drop (length tc0) tc). 0 ≤ l"
  shows "∀l∈set tc. 0 ≤ l"
proof -
  have "tc = tc0 @ drop (length tc0) tc" using red_invD(6)[OF assms(1)] by (metis append_take_drop_id)
  then show ?thesis using assms(2,3) by (metis Un_iff set_append)
qed

corollary ms_solver_lit_redundant'_minT:
  assumes rep: "solver_rep s p (cs⦇seen := sn, stk := st, tocl := tc⦈)"
    and inv: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and r: "rsn cs ! lit_var (Lc0 ! i) ≠ cref_undef" and lq: "lit_of l = Lc0 ! i"
    and ol: "xloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out" and nn: "∀l∈set tc. 0 ≤ l"
  shows "ms_solver_lit_redundant' p l al out ∙ s ⦃λr t. (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ (
     (r = Result 1 ∧ heap_w8 t out = 1 ∧ sstep s p (ptr_span out) t ∧
       (∃sn' tc'. min_inv cs Lc0 sn' tc' (Suc i) kept ln ∧ (∀l∈set tc'. 0 ≤ l) ∧
                  solver_rep t p (cs⦇seen := sn', stk := [], tocl := tc'⦈))) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ sstep s p (ptr_span out) t ∧
       (∃st'. solver_rep t p (cs⦇seen := sn, stk := st', tocl := tc⦈))) ∨
     (r = Result 0 ∧ Dead t p ∧ sstep s p (ptr_span out) t))⦄"
proof -
  have red: "red_inv cs (lit_of l) sn tc {} sn [lit_of l] tc" using min_red_pre[OF inv i r] lq by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_lit_redundant'_specT[OF rep red ol vo]])
    subgoal for r t
      apply (elim conjE disjE exE)
        apply (rule conjI, assumption, rule disjI1)
      subgoal for sn' tc'
        using min_redundant[OF inv i, of sn' tc'] lq red_inv_nn[OF _ nn, of cs "lit_of l" sn "{}" sn' "[]" tc'] by auto
       apply blast
      apply blast
      done
    done
qed

section ‹Minimisation, ‹ccmin_mode = 2› (lines 139-152)›

lemma xsep_xloc: "xsep u p lvp X ⟹ xloc u p X"
  by (auto simp: xsep_def xloc_def afp_def)

lemma arep_lit_redundant:
  assumes ar: "arep cs p lvp u sn tc ln" and wf: "wf_except_W7 cs"
    and mi: "min_inv cs Lc0 sn tc i kept ln" and i: "i < length Lc0"
    and r: "rsn cs ! lit_var (Lc0 ! i) ≠ cref_undef" and lq: "lit_of l = Lc0 ! i"
    and xs: "xsep u p lvp (ptr_span out)" and vo: "IS_VALID(8 word) u out" and nn: "∀l∈set tc. 0 ≤ l"
  shows "ms_solver_lit_redundant' p l al out ∙ u ⦃λr t. (∀x∈ptr_span out. heap_typing t x = heap_typing u x) ∧
     aok t p lvp ∧ astep u p lvp (ptr_span out) t ∧
     ((r = Result 1 ∧ heap_w8 t out = 1 ∧ (∃sn' tc'. min_inv cs Lc0 sn' tc' (Suc i) kept ln ∧ (∀l∈set tc'. 0 ≤ l) ∧
        arep cs p lvp t sn' tc' ln)) ∨
      (r = Result 1 ∧ heap_w8 t out = 0 ∧ arep cs p lvp t sn tc ln) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp ln" and ls: "lsep u p lvp" using ar by (rule arepE)
  have mi': "min_inv c Lc0 sn tc i kept ln" using mi min_inv_afr[OF fr wf] by simp
  have r': "rsn c ! lit_var (Lc0 ! i) ≠ cref_undef" using r afr_reads(3)[OF fr] by simp
  have dY: "ptr_span out ∩ int.fp u lvp = {}" using xs by (auto simp: xsep_def afp_def)
  note S = sstep_astep[OF rep ir ls _ dY]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_lit_redundant'_minT[OF rep mi' i r' lq xsep_xloc[OF xs] vo nn]])
    subgoal for r t
    proof (elim conjE disjE exE)
      fix sn' tc'
      assume ty: "∀x∈ptr_span out. heap_typing t x = heap_typing u x" and r1: "r = Result 1" and w: "heap_w8 t out = 1"
        and st1: "sstep u p (ptr_span out) t" and m: "min_inv c Lc0 sn' tc' (Suc i) kept ln"
        and nn': "∀l∈set tc'. 0 ≤ l"
        and rt: "solver_rep t p (c⦇seen := sn', stk := [], tocl := tc'⦈)"
      note S1 = S[OF st1]
      have "arep cs p lvp t sn' tc' ln" using fr rt S1 by (auto intro: arepI)
      then show ?thesis using ty r1 w S1 m nn' min_inv_afr[OF fr wf] arep_aok by blast
    next
      fix st'
      assume ty: "∀x∈ptr_span out. heap_typing t x = heap_typing u x" and r1: "r = Result 1" and w: "heap_w8 t out = 0"
        and st1: "sstep u p (ptr_span out) t" and rt: "solver_rep t p (c⦇seen := sn, stk := st', tocl := tc⦈)"
      note S1 = S[OF st1]
      have "arep cs p lvp t sn tc ln" using fr rt S1 by (auto intro: arepI)
      then show ?thesis using ty r1 w S1 arep_aok by blast
    next
      assume ty: "∀x∈ptr_span out. heap_typing t x = heap_typing u x" and r0: "r = Result 0" and d: "Dead t p"
        and st1: "sstep u p (ptr_span out) t"
      note S1 = S[OF st1]
      have "aok t p lvp" using d S1 by (auto simp: aok_def Dead_def)
      then show ?thesis using ty r0 d S1 by blast
    qed
    done
qed

section ‹Backjump level for ‹|K| ≥ 2› (lines 176-190)›

lemma an_bjset_long:
  assumes lc: "lc_ok cs Kc" and ar: "arep cs p lvp u sn tc Kc" and xs: "xsep u p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) bj)" and l2: "2 ≤ length Kc"
  shows "an_bjset p lvp bj ∙ u ⦃λr t. r = Result () ∧ (∃Kc' bjl. learn_ok cs Kc' bjl ∧ arep cs p lvp t sn tc Kc' ∧
            sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl) ∧ astep u p lvp (ptr_span bj) t ∧
            heap_typing t = heap_typing u⦄"
proof -
  note C = lc_okD[OF lc]
  have wf7: "wf_except_W7 cs" by (rule C(1))
  note RD = arep_reads[OF ar wf7]
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)" using ar by (rule arepE)
  have AV: "⋀Q k. k < length Kc ⟹ Q (Result (Kc ! k div 2)) u ⟹ analysis_var' p (Kc ! k) ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use wf7_nf[OF wf7] lc_lit[OF lc] afr_reads[OF fr] in simp_all)
  have sz: "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) ≠ 1"
  proof
    assume "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) = 1"
    then show False using RD(7) l2 by simp
  qed
  show ?thesis
    unfolding an_bjset_def
    supply runs_to_weaken[OF an_bjloop[OF lc l2 ar], runs_to_vcg]
    apply runs_to_vcg
    subgoal using sz by simp
    subgoal using sz by simp
    subgoal using sz by simp
    subgoal premises P for mw
    proof -
      have ml: "unat mw < length Kc" using P(2) by (simp add: bj_inv_def)
      show ?thesis unfolding uint_nat by (rule conjunct1[OF RD(13)[OF ml]])
    qed
    subgoal premises P for mw
    proof -
      have ml: "unat mw < length Kc" and m1: "1 ≤ unat mw" using P(2) by (simp_all add: bj_inv_def)
      have l1: "1 < length Kc" using l2 by simp
      note Lm = lc_lit[OF lc ml]
      let ?cm = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p uint mw)"
      let ?c1 = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p 1)"
      let ?y = "UCAST(32 signed → 32) (word_of_int (Kc ! unat mw))"
      let ?v = "lit_var (Kc ! unat mw)"
      let ?lc = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int ?v)"
      let ?bc = "PTR_COERCE(32 signed word → 32 word) bj"
      let ?t1 = "heap_w32_update (λh. h(?cm := heap_w32 u ?c1)) u"
      let ?t2 = "heap_w32_update (λh. h(?c1 := ?y)) ?t1"
      let ?t3 = "heap_w32_update (λh. h(?bc := heap_w32 ?t2 ?lc)) ?t2"
      have e3: "heap_w32_update ((λa. a(?bc := a ?lc)) ∘ ((λa. a(?c1 := ?y)) ∘ (λa. a(?cm := a ?c1)))) u = ?t3"
        by (simp add: comp_def)
      note A1 = arep_learned_write[OF ar ml, of "heap_w32 u ?c1", unfolded int_unat]
      have s1: "sint (heap_w32 u ?c1) = Kc ! 1" using conjunct2[OF RD(13)[OF l1]] by simp
      have ar1: "arep cs p lvp ?t1 sn tc (Kc[unat mw := Kc ! 1])" using A1 s1 by simp
      have l1': "1 < length (Kc[unat mw := Kc ! 1])" using l1 by simp
      note A2 = arep_learned_write[OF ar1 l1', of ?y]
      have sy: "sint ?y = Kc ! unat mw" using Lm(1,3) sint_wi[of "Kc ! unat mw"] by (simp add: ucast_s32_wi)
      have t2e: "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C ?t1 lvp) +⇩p int 1) := ?y)) ?t1 = ?t2"
        by simp
      let ?K2 = "Kc[unat mw := Kc ! 1, 1 := Kc ! unat mw]"
      have ar2: "arep cs p lvp ?t2 sn tc ?K2" using A2 sy t2e by simp
      have st2: "astep u p lvp {} ?t2" using astep_trans[OF A1[THEN conjunct2, THEN conjunct1]] A2 t2e by simp
      have xs2: "xsep ?t2 p lvp (ptr_span bj)" using xsep_step[OF st2 xs] by blast
      note A3 = arep_bj_write[OF ar2 xs2, of "heap_w32 ?t2 ?lc"]
      note RD2 = arep_reads[OF ar2 wf7]
      have lv2: "sint (heap_w32 ?t2 ?lc) = lvl cs ! ?v" using conjunct2[OF RD2(9)[OF Lm(2)]] by simp
      note BX = bj_exit[OF lc P(2)]
      show ?thesis
        unfolding uint_nat
        apply (simp only: conjunct2[OF RD(13)[OF ml]])
        apply (rule AV[OF ml])
        apply (simp only: Lm(4))
        apply simp
        supply fun_upd_apply[simp del]
        apply runs_to_vcg
        subgoal using conjunct1[OF RD(13)[OF ml]] by simp
        subgoal using conjunct1[OF RD(13)[OF l1]] by simp
        subgoal by (rule bv)
        subgoal by (rule RD(1))
        subgoal by (rule conjunct1[OF RD(9)[OF Lm(2)]])
        subgoal
          apply (simp only: e3)
          apply (rule exI[of _ ?K2], rule exI[of _ "lv cs ?v"])
          using BX A3 lv2 by simp
        subgoal
          apply (simp only: e3)
          using astep_trans[OF st2] A3 by simp
        done
    qed
    done
qed

lemma an_bjset_spec:
  assumes lc: "lc_ok cs Kc" and ar: "arep cs p lvp u sn tc Kc" and xs: "xsep u p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_bjset p lvp bj ∙ u ⦃λr t. r = Result () ∧ (∃Kc' bjl. learn_ok cs Kc' bjl ∧ arep cs p lvp t sn tc Kc' ∧
            sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl) ∧ astep u p lvp (ptr_span bj) t ∧
            heap_typing t = heap_typing u⦄"
proof (cases "length Kc = 1")
  case True
  note RD = arep_reads[OF ar lc_okD(1)[OF lc]]
  have sz: "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) = 1" using RD(7) True by (simp add: unat_eq_1)
  note BW = arep_bj_write[OF ar xs, of 0]
  show ?thesis
    unfolding an_bjset_def
    apply runs_to_vcg
    using sz bv BW bj_unit[OF lc True] by auto
next
  case False
  then have "2 ≤ length Kc" using lc_okD(3)[OF lc] by (cases Kc) (auto simp: Suc_le_eq)
  then show ?thesis by (rule an_bjset_long[OF lc ar xs bv])
qed

section ‹Minimisation (lines 130-170)›

lemma lc_len_bound: "lc_ok cs Kc ⟹ length Kc < 2^63"
proof -
  assume lc: "lc_ok cs Kc"
  note C = lc_okD[OF lc]
  have "length Kc = card (set (map lit_var Kc))" using distinct_card[OF C(8)] by simp
  also have "… ≤ card {..<nv cs}" by (rule card_mono) (use lc_lit(2)[OF lc] in ‹auto simp: in_set_conv_nth›)
  finally show ?thesis using wf7_nv[OF C(1)] by simp
qed

lemma min_inv_nth: "min_inv cs Lc0 sn tc i kept ln ⟹ i < length Lc0 ⟹ ln ! i = Lc0 ! i"
  using hd_drop_conv_nth[of i ln] hd_drop_conv_nth[of i Lc0] min_invD(6,7)[of cs Lc0 sn tc i kept ln] by simp

lemma min_inv_lit:
  assumes "min_inv cs Lc0 sn tc i kept ln" "i < length Lc0"
  shows "false_lit cs (Lc0 ! i)" "0 < lv cs (lit_var (Lc0 ! i))" "lv cs (lit_var (Lc0 ! i)) < dl cs"
    "0 ≤ Lc0 ! i" "lit_var (Lc0 ! i) < nv cs" "Lc0 ! i < 2147483648" "Lc0 ! i div 2 = int (lit_var (Lc0 ! i))"
proof -
  note M = min_invD[OF assms(1)]
  have "1 ≤ i" using M(3,4) by simp
  then have "Lc0 ! i ∈ set (tl Lc0)" by (rule nth_in_tl[OF _ assms(2)])
  then show "false_lit cs (Lc0 ! i)" "0 < lv cs (lit_var (Lc0 ! i))" "lv cs (lit_var (Lc0 ! i)) < dl cs"
    using lc_okD(7)[OF M(1)] by blast+
  show "0 ≤ Lc0 ! i" "lit_var (Lc0 ! i) < nv cs" "Lc0 ! i < 2147483648" "Lc0 ! i div 2 = int (lit_var (Lc0 ! i))"
    using lc_lit[OF M(1) assms(2)] by simp_all
qed

text ‹Without minimisation (‹ccmin_mode ∉ {1, 2}›) everything is kept.›
lemma min_keep_all:
  assumes "min_inv cs Lc0 sn tc i i ln"
  shows "min_inv cs Lc0 sn tc (length Lc0) (length Lc0) ln"
proof -
  have "i ≤ length Lc0" using min_invD(5)[OF assms] .
  then show ?thesis using assms
  proof (induction "length Lc0 - i" arbitrary: i ln)
    case 0
    then show ?case by simp
  next
    case (Suc n)
    have il: "i < length Lc0" using Suc(2) by simp
    have e: "ln[i := ln ! i] = ln" by simp
    note K = min_keep[OF Suc(4) il, unfolded e]
    show ?case by (rule Suc(1)) (use Suc(2) il K in simp_all)
  qed
qed

lemma xsep_keep:
  assumes st: "astep s p lvp X t" and l: "xsep s p lvp X" and ty: "∀x∈X. heap_typing t x = heap_typing s x"
  shows "xsep t p lvp X"
proof -
  obtain B where b: "sfresh s (afp s p lvp) B" "afp t p lvp ⊆ afp s p lvp ∪ B"
    using st by (auto simp: astep_def)
  show ?thesis
    unfolding xsep_def
  proof
    fix x assume x: "x ∈ X"
    have l1: "x ∉ afp s p lvp" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xsep_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ afp t p lvp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(2) l1 ty x by auto
  qed
qed

lemma xsep_step_ty:
  assumes "astep s p lvp {} t" "xsep s p lvp X"
  shows "∀x∈X. heap_typing t x = heap_typing s x"
proof -
  obtain A where "lframe A s t" "A ∩ X = {}" using xsep_step[OF assms] by blast
  then show ?thesis using lframe_typing_out by blast
qed

subsection ‹The abstract-level loop (lines 133-138)›

lemma an_alloop:
  assumes ar: "arep cs p lvp u sn tc Kc" and lc: "lc_ok cs Kc"
  shows "whileLoop (λ(abstract_levels, i) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_albody p lvp) (al0, iw0) ∙ u
     ⦃λr t. t = u ∧ (∃al i. r = Result (al, i))⦄"
proof -
  note C = lc_okD[OF lc]
  have wf7: "wf_except_W7 cs" by (rule C(1))
  note RD = arep_reads[OF ar wf7]
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)" using ar by (rule arepE)
  have AV: "⋀Q k. k < length Kc ⟹ Q (Result (Kc ! k div 2)) u ⟹ analysis_var' p (Kc ! k) ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use wf7_nf[OF wf7] lc_lit[OF lc] afr_reads[OF fr] in simp_all)
  have AL: "⋀Q k. k < length Kc ⟹ ∀x. Q (Result x) u ⟹ gets_the (analysis_abstract_level' p (Kc ! k div 2)) ∙ u ⦃Q⦄"
    by (rule abs_level_vcg[OF rep]) (use lc_lit[OF lc] afr_reads[OF fr] wf7D(1)[OF wf7] in ‹simp_all add: W0_def›)
  have kb: "length Kc < 2^63" by (rule lc_len_bound[OF lc])
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr t. t = u ∧ (∀e. r = Exn e ⟶ False)" and
         R="measure (λ((al, iw), t). length Kc - unat iw)"])
    fix a :: "32 word × 64 word" and t
    obtain al iw where a: "a = (al, iw)" by (cases a)
    assume I: "t = u ∧ (∀e. Result a = Exn e ⟶ False)"
      and Cd: "(case a of (abstract_levels, i) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
    have tu: "t = u" using I by simp
    have il: "unat iw < length Kc" using Cd RD(7) tu by (simp add: a word_less_nat_alt)
    note Li = lc_lit[OF lc il]
    have i1: "unat (iw + 1) = Suc (unat iw)" using unat_inc64[of iw] il kb by simp
    show "an_albody p lvp a ∙ t ⦃λr ta. (ta = u ∧ (∀e. r = Exn e ⟶ False)) ∧
            (∀b. r = Result b ⟶ ((b, ta), a, t) ∈ measure (λ((al, iw), t). length Kc - unat iw))⦄"
      unfolding an_albody_def a prod.case tu
      supply AV[OF il, runs_to_vcg] AL[OF il, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: uint_nat conjunct2[OF RD(13)[OF il]])
      subgoal by (rule conjunct1[OF RD(13)[OF il]])
      apply runs_to_vcg
      using Li(1) i1 il by simp_all
  next
    fix a :: "32 word × 64 word" and t
    assume I: "t = u ∧ (∀e. Result a = Exn e ⟶ False)"
    then show "t = u ∧ (∃al i. Result a = Result (al, i))" by (cases a) simp
  next
    fix e :: "8 word" and t
    show "t = u ∧ (∀ea. Exn e = Exn ea ⟶ False) ⟹ t = u ∧ (∃al i. Exn e = Result (al, i))" by simp
  qed simp_all
qed

subsection ‹One step of the ‹ccmin_mode = 2› loop (lines 140-148)›

definition m2_R where
  "m2_R cs Lc0 p lvp i r t ⟷
     (∃k. r = Result k ∧ (∃sn tc ln. min_inv cs Lc0 sn tc (Suc i) (unat k) ln ∧ (∀l∈set tc. 0 ≤ l) ∧
                                     arep cs p lvp t sn tc ln)) ∨
     (r = Exn 0 ∧ Dead t p)"

definition m2_tail :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 64 word ⇒ 64 word ⇒ 8 word ptr ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "m2_tail p lvp i kept redp = liftE (do {
        guard (λs. IS_VALID(8 word) s redp);
        condition (λs. heap_w8 s redp = 0)
          (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept)));
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)));
                modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept) :=
                                                   a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)))) s);
                return (kept + 1) })
          (return kept) })"

lemma an_m2in_fold: "an_m2in p lvp al i kept var redp = do {
      liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                  guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var)) });
      condition (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var) ≠ 0xFFFFFFFF)
        (do { liftE (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))) });
              x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))));
              ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
              ret'_Bool'1 ← liftE (ms_solver_lit_redundant' p ret'struct_MsLit_C'1 al redp);
              when (ret'_Bool'1 = 0) (throw 0) })
        skip;
      m2_tail p lvp i kept redp }"
  unfolding an_m2in_def m2_tail_def by simp

lemma m2_tail_spec:
  assumes ar: "arep cs p lvp t sn tc ln" and st: "astep s1 p lvp (ptr_span ptr) t"
    and ty: "∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x"
    and xs: "xsep s1 p lvp (ptr_span ptr)" and rv: "root_ptr_valid (heap_typing s1) ptr"
    and nn: "∀l∈set tc. 0 ≤ l" and il: "unat iw < length Lc0"
    and cs: "(heap_w8 t ptr = 0 ∧ min_inv cs Lc0 sn tc (unat iw) (unat kw) ln) ∨
             (heap_w8 t ptr ≠ 0 ∧ min_inv cs Lc0 sn tc (Suc (unat iw)) (unat kw) ln)"
  shows "m2_tail p lvp iw kw ptr ∙ t ⦃λr t'. astep s1 p lvp (ptr_span ptr ∪ {}) t' ∧
     (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧ aok t' p lvp ∧ m2_R cs Lc0 p lvp (unat iw) r t'⦄"
proof -
  have mi0: "min_inv cs Lc0 sn tc (if heap_w8 t ptr = 0 then unat iw else Suc (unat iw)) (unat kw) ln"
    using cs by auto
  note M = min_invD[OF mi0]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note RD = arep_reads[OF ar wf7]
  have vt: "IS_VALID(8 word) t ptr"
    using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv]] ty by simp
  have xst: "xsep t p lvp (ptr_span ptr)" by (rule xsep_keep[OF st xs ty])
  have lnl: "length ln = length Lc0" by (rule M(6))
  have il': "unat iw < length ln" using il lnl by simp
  have kl: "heap_w8 t ptr = 0 ⟹ unat kw < length ln" using cs il lnl by (auto dest: min_invD(4))
  have kb: "length Lc0 < 2^63" by (rule lc_len_bound[OF M(1)])
  have k1: "heap_w8 t ptr = 0 ⟹ unat (kw + 1) = Suc (unat kw)" using unat_inc64[of kw] kl lnl kb by simp
  let ?ck = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t lvp) +⇩p uint kw)"
  let ?ci = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t lvp) +⇩p uint iw)"
  let ?t' = "heap_w32_update (λh. h(?ck := heap_w32 t ?ci)) t"
  have K: "heap_w8 t ptr = 0 ⟹ astep s1 p lvp (ptr_span ptr) ?t' ∧ (∀x∈ptr_span ptr. heap_typing ?t' x = heap_typing s1 x) ∧
             aok ?t' p lvp ∧ m2_R cs Lc0 p lvp (unat iw) (Result (kw + 1)) ?t'"
  proof -
    assume z: "heap_w8 t ptr = 0"
    have mz: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln" using cs z by simp
    note A = arep_learned_write[OF ar kl[OF z], of "heap_w32 t ?ci", unfolded int_unat]
    have sv: "sint (heap_w32 t ?ci) = ln ! unat iw" using conjunct2[OF RD(13)[OF il']] by simp
    have ar': "arep cs p lvp ?t' sn tc (ln[unat kw := ln ! unat iw])" using A sv by simp
    note MK = min_keep[OF mz il]
    have st': "astep s1 p lvp (ptr_span ptr) ?t'"
      by (rule astep_trans_x[OF st A[THEN conjunct2, THEN conjunct1] _ xst]) simp
    have ty': "∀x∈ptr_span ptr. heap_typing ?t' x = heap_typing s1 x"
      using xsep_step_ty[OF A[THEN conjunct2, THEN conjunct1] xst] ty by simp
    show ?thesis using st' ty' arep_aok[OF ar'] ar' MK nn k1[OF z] by (auto simp: m2_R_def)
  qed
  show ?thesis
    unfolding m2_tail_def
    supply fun_upd_apply[simp del]
    apply runs_to_vcg
    subgoal by (rule vt)
    subgoal by (rule RD(14))
    subgoal premises P using conjunct1[OF RD(13)[OF kl[OF P]]] by simp
    subgoal using conjunct1[OF RD(13)[OF il']] by simp
    subgoal premises P apply (simp only: w32_upd_read') using conjunct1[OF K[OF P]] by simp
    subgoal premises P for x using ty P(2) by simp
    subgoal premises P apply (simp only: w32_upd_read') using K[OF P] by blast
    subgoal premises P apply (simp only: w32_upd_read') using K[OF P] by blast
    subgoal using st by simp
    subgoal using ty by simp
    subgoal by (rule arep_aok[OF ar])
    subgoal premises P using cs P ar nn by (auto simp: m2_R_def)
    done
qed

lemma an_m2in_spec:
  assumes ar: "arep cs p lvp s1 sn tc ln" and mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln"
    and nn: "∀l∈set tc. 0 ≤ l" and il: "unat iw < length Lc0"
    and xs: "xsep s1 p lvp (ptr_span ptr)" and rv: "root_ptr_valid (heap_typing s1) ptr" and h0: "heap_w8 s1 ptr = 0"
  shows "an_m2in p lvp al iw kw (int (lit_var (Lc0 ! unat iw))) ptr ∙ s1 ⦃λr t. astep s1 p lvp (ptr_span ptr ∪ {}) t ∧
     (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ aok t p lvp ∧ m2_R cs Lc0 p lvp (unat iw) r t⦄"
proof -
  note M = min_invD[OF mi]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note RD = arep_reads[OF ar wf7]
  note L = min_inv_lit[OF mi il]
  let ?i = "unat iw" let ?v = "lit_var (Lc0 ! unat iw)"
  have vo: "IS_VALID(8 word) s1 ptr" by (rule core.root_ptr_valid_ptr_valid[OF rv])
  have lnl: "length ln = length Lc0" by (rule M(6))
  have il': "?i < length ln" using il lnl by simp
  have lni: "ln ! ?i = Lc0 ! ?i" by (rule min_inv_nth[OF mi il])
  have rd: "sint (heap_w32 s1 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s1 lvp) +⇩p uint iw))) = Lc0 ! ?i"
    using conjunct2[OF RD(13)[OF il']] lni by simp
  have lq: "lit_of (ms_lit_from_int' (Lc0 ! ?i)) = Lc0 ! ?i" by (rule ms_lit_from_int'_spec) (use L(4,6) in simp_all)
  have rr: "heap_w32 s1 (MsCRefVec_C.data_C (heap_MsCRefVec_C s1 (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?v) = rsn cs ! ?v"
    using conjunct2[OF RD(10)[OF L(5)]] .
  have TL: "⋀t sn' tc' i'. arep cs p lvp t sn' tc' ln ⟹ astep s1 p lvp (ptr_span ptr) t ⟹
              ∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x ⟹ ∀l∈set tc'. 0 ≤ l ⟹
              (heap_w8 t ptr = 0 ∧ min_inv cs Lc0 sn' tc' (unat iw) (unat kw) ln) ∨
              (heap_w8 t ptr ≠ 0 ∧ min_inv cs Lc0 sn' tc' (Suc (unat iw)) (unat kw) ln) ⟹
              m2_tail p lvp iw kw ptr ∙ t ⦃λr t'. astep s1 p lvp (ptr_span ptr ∪ {}) t' ∧
                (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧ aok t' p lvp ∧ m2_R cs Lc0 p lvp (unat iw) r t'⦄"
    by (rule m2_tail_spec[OF _ _ _ xs rv _ il]) simp_all
  show ?thesis
    unfolding an_m2in_fold
    apply runs_to_vcg
    subgoal by (rule RD(1))
    subgoal using conjunct1[OF RD(10)[OF L(5)]] by simp
    subgoal by (rule RD(14))
    subgoal using conjunct1[OF RD(13)[OF il']] by simp
    subgoal premises P
    proof -
      have r: "rsn cs ! ?v ≠ cref_undef" using P rr by (simp add: cref_undef_def)
      note LR = arep_lit_redundant[OF ar wf7 mi il r lq xs vo nn, of al]
      show ?thesis
        unfolding rd
        apply (rule runs_to_weaken[OF LR])
        subgoal premises Q for r t
          using Q
        proof (elim conjE disjE exE)
          fix sn' tc'
          assume ty: "∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x" and st: "astep s1 p lvp (ptr_span ptr) t"
            and r1: "r = Result 1" and w: "heap_w8 t ptr = 1" and m: "min_inv cs Lc0 sn' tc' (Suc ?i) (unat kw) ln"
            and nn': "∀l∈set tc'. 0 ≤ l" and art: "arep cs p lvp t sn' tc' ln"
          have T: "m2_tail p lvp iw kw ptr ∙ t ⦃λr t'. astep s1 p lvp (ptr_span ptr ∪ {}) t' ∧
                (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧ aok t' p lvp ∧ m2_R cs Lc0 p lvp (unat iw) r t'⦄"
            by (rule TL[OF art st ty nn']) (use m w in simp)
          show ?thesis
            apply (simp add: r1)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF T])
            by simp
        next
          assume ty: "∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x" and st: "astep s1 p lvp (ptr_span ptr) t"
            and r1: "r = Result 1" and w: "heap_w8 t ptr = 0" and art: "arep cs p lvp t sn tc ln"
          have T: "m2_tail p lvp iw kw ptr ∙ t ⦃λr t'. astep s1 p lvp (ptr_span ptr ∪ {}) t' ∧
                (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧ aok t' p lvp ∧ m2_R cs Lc0 p lvp (unat iw) r t'⦄"
            by (rule TL[OF art st ty nn]) (use mi w in simp)
          show ?thesis
            apply (simp add: r1)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF T])
            by simp
        next
          assume ty: "∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x" and st: "astep s1 p lvp (ptr_span ptr) t"
            and ok: "aok t p lvp" and r0: "r = Result 0" and d: "Dead t p"
          show ?thesis
            apply (simp add: r0)
            apply runs_to_vcg
            using ty st ok d by (simp_all add: m2_R_def)
        qed
        done
    qed
    subgoal
      apply (rule TL[OF ar astep_refl _ nn])
      using mi h0 by simp_all
    done
qed

lemma m2_R_frame:
  assumes "m2_R cs Lc0 p lvp i r t" "A ∩ afp t p lvp = {}" "lframe A t t'"
  shows "m2_R cs Lc0 p lvp i r t'"
  using assms arep_frame[OF _ assms(3,2)] Dead_frame[of t p A t'] unfolding m2_R_def afp_def by blast

subsection ‹The ‹ccmin_mode = 2› loop (lines 139-149)›

definition m2_I where
  "m2_I cs Lc0 p lvp u0 r t ⟷ astep u0 p lvp {} t ∧
     ((∃iw kw. r = Result (iw, kw) ∧ (∃sn tc ln. min_inv cs Lc0 sn tc (unat iw) (unat kw) ln ∧ (∀l∈set tc. 0 ≤ l) ∧
                                     arep cs p lvp t sn tc ln)) ∨
      (r = Exn 0 ∧ Dead t p))"

lemma an_m2body_spec:
  assumes ar: "arep cs p lvp u sn tc ln" and mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln"
    and nn: "∀l∈set tc. 0 ≤ l" and il: "unat iw < length Lc0" and st: "astep u0 p lvp {} u"
  shows "an_m2body p lvp al (iw, kw) ∙ u ⦃λr t. m2_I cs Lc0 p lvp u0 r t ∧
            (∀b. r = Result b ⟶ ((b, t), (iw, kw), u) ∈ measure (λ((iw, kw), t). length Lc0 - unat iw))⦄"
proof -
  note M = min_invD[OF mi]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note RD = arep_reads[OF ar wf7]
  note L = min_inv_lit[OF mi il]
  obtain c st0 where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st0, tocl := tc⦈)" using ar by (rule arepE)
  have lnl: "length ln = length Lc0" by (rule M(6))
  have il': "unat iw < length ln" using il lnl by simp
  have lni: "ln ! unat iw = Lc0 ! unat iw" by (rule min_inv_nth[OF mi il])
  have AV: "⋀Q. Q (Result (Lc0 ! unat iw div 2)) u ⟹ analysis_var' p (Lc0 ! unat iw) ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use wf7_nf[OF wf7] L afr_reads[OF fr] in simp_all)
  have kb: "length Lc0 < 2^63" by (rule lc_len_bound[OF M(1)])
  have i1: "unat (iw + 1) = Suc (unat iw)" using unat_inc64[of iw] il kb by simp
  show ?thesis
    unfolding an_m2body_def prod.case
    supply AV[runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all only: uint_nat conjunct2[OF RD(13)[OF il']] lni)
    subgoal by (rule RD(14))
    subgoal by (rule conjunct1[OF RD(13)[OF il']])
    apply runs_to_vcg
    subgoal using L(4) by simp
    subgoal premises P for d ptr
    proof -
      have alc: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using P(2) by simp
      have W: "an_m2in p lvp al iw kw (int (lit_var (Lc0 ! unat iw))) ptr ∙ (heap_w8.stack_ptr_acquire 1 [0] ptr d u)
                ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
                  astep u p lvp {} (heap_w8.stack_ptr_release 1 ptr t) ∧
                  m2_R cs Lc0 p lvp (unat iw) r (heap_w8.stack_ptr_release 1 ptr t)⦄"
      proof (rule w8_stack_wrapA[OF ar alc])
        fix s1 assume a1: "arep cs p lvp s1 sn tc ln" and "afp s1 p lvp = afp u p lvp" and "IS_VALID(8 word) s1 ptr"
          and x1: "xsep s1 p lvp (ptr_span ptr)" and h1: "heap_w8 s1 ptr = [0] ! 0" and t1: "heap_typing s1 = d"
        have rv1: "root_ptr_valid (heap_typing s1) ptr" using P(4) t1 by simp
        show "an_m2in p lvp al iw kw (int (lit_var (Lc0 ! unat iw))) ptr ∙ s1 ⦃λr t. astep s1 p lvp (ptr_span ptr ∪ {}) t ∧
                (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ aok t p lvp ∧ m2_R cs Lc0 p lvp (unat iw) r t⦄"
          by (rule an_m2in_spec[OF a1 mi nn il x1 rv1]) (use h1 in simp)
      next
        fix r t assume "m2_R cs Lc0 p lvp (unat iw) r t" "ptr_span ptr ∩ afp t p lvp = {}"
          "lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t)"
        then show "m2_R cs Lc0 p lvp (unat iw) r (heap_w8.stack_ptr_release 1 ptr t)" by (rule m2_R_frame)
      qed
      show ?thesis
        apply (simp only: One_nat_def[symmetric] L(7))
        apply (rule runs_to_weaken[OF W])
        subgoal premises Q for r t
        proof -
          let ?t = "heap_w8.stack_ptr_release 1 ptr t"
          have st': "astep u0 p lvp {} ?t" using astep_trans[OF st] Q by blast
          have R: "m2_R cs Lc0 p lvp (unat iw) r ?t" using Q by blast
          show ?thesis
            using R unfolding m2_R_def
          proof (elim disjE exE conjE)
            fix k sn' tc' ln' assume r: "r = Result k" and m: "min_inv cs Lc0 sn' tc' (Suc (unat iw)) (unat k) ln'"
              and nn': "∀l∈set tc'. 0 ≤ l" and ar': "arep cs p lvp ?t sn' tc' ln'"
            show ?thesis
              apply (simp add: r)
              apply (rule conjI)
              subgoal using Q by simp
              apply runs_to_vcg
              using Q arep_reads(14)[OF ar' wf7] st' m nn' ar' i1 il unfolding m2_I_def by auto
          next
            assume r: "r = Exn 0" and d: "Dead ?t p"
            show ?thesis using Q st' d r unfolding m2_I_def by simp
          qed
        qed
        done
    qed
    done
qed

definition kept_post where
  "kept_post cs Lc0 p lvp u0 r t ⟷ astep u0 p lvp {} t ∧
     ((∃kw. r = Result kw ∧ (∃sn tc ln. min_inv cs Lc0 sn tc (length Lc0) (unat kw) ln ∧ (∀l∈set tc. 0 ≤ l) ∧
                                         arep cs p lvp t sn tc ln)) ∨
      (r = Exn (0::8 word) ∧ Dead t p))"

lemma an_m2loop:
  assumes ar0: "arep cs p lvp u0 sn0 tc0 ln0" and mi0: "min_inv cs Lc0 sn0 tc0 (unat iw0) (unat kw0) ln0"
    and nn0: "∀l∈set tc0. 0 ≤ l"
  shows "whileLoop (λ(i, kept) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_m2body p lvp al) (iw0, kw0) ∙ u0
     ⦃λr t. kept_post cs Lc0 p lvp u0 (case r of Exn e ⇒ Exn e | Result (iw, kw) ⇒ Result kw) t⦄"
proof (rule runs_to_whileLoop_exn'[where I="m2_I cs Lc0 p lvp u0" and R="measure (λ((iw, kw), t). length Lc0 - unat iw)"])
  fix a :: "64 word × 64 word" and t
  obtain iw kw where a: "a = (iw, kw)" by (cases a)
  assume I: "m2_I cs Lc0 p lvp u0 (Result a) t"
    and C: "(case a of (i, kept) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
  obtain sn tc ln where mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln" and nn: "∀l∈set tc. 0 ≤ l"
    and ar: "arep cs p lvp t sn tc ln" and st: "astep u0 p lvp {} t" using I by (auto simp: m2_I_def a)
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF min_invD(1)[OF mi]])
  have il: "unat iw < length Lc0"
    using C arep_reads(7)[OF ar wf7] min_invD(6)[OF mi] by (simp add: a word_less_nat_alt)
  show "an_m2body p lvp al a ∙ t ⦃λr t'. m2_I cs Lc0 p lvp u0 r t' ∧
          (∀b. r = Result b ⟶ ((b, t'), a, t) ∈ measure (λ((iw, kw), t). length Lc0 - unat iw))⦄"
    unfolding a by (rule an_m2body_spec[OF ar mi nn il st])
next
  fix a :: "64 word × 64 word" and t
  obtain iw kw where a: "a = (iw, kw)" by (cases a)
  assume I: "m2_I cs Lc0 p lvp u0 (Result a) t"
    and C: "¬ (case a of (i, kept) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
  obtain sn tc ln where mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln" and nn: "∀l∈set tc. 0 ≤ l"
    and ar: "arep cs p lvp t sn tc ln" and st: "astep u0 p lvp {} t" using I by (auto simp: m2_I_def a)
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF min_invD(1)[OF mi]])
  have "unat iw = length Lc0"
    using C arep_reads(7)[OF ar wf7] min_invD(5,6)[OF mi] by (simp add: a word_less_nat_alt)
  then show "kept_post cs Lc0 p lvp u0 (case Result a of Exn e ⇒ Exn e | Result (iw, kw) ⇒ Result kw) t"
    using mi nn ar st by (auto simp: a kept_post_def)
next
  fix e :: "8 word" and t
  assume "m2_I cs Lc0 p lvp u0 (Exn e) t"
  then show "kept_post cs Lc0 p lvp u0 (case Exn e of Exn e ⇒ Exn e | Result (iw, kw) ⇒ Result kw) t"
    by (auto simp: m2_I_def kept_post_def)
qed (use ar0 mi0 nn0 in ‹auto simp: m2_I_def›)

subsection ‹The ‹ccmin_mode = 1› loop (lines 151-169)›

lemma an_m1kloop:
  assumes ar: "arep cs p lvp u sn tc ln" and mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln"
    and il: "unat iw < length Lc0" and r: "rsn cs ! lit_var (Lc0 ! unat iw) ≠ cref_undef"
    and cdef: "clause = cpt u (sar p) (ar cs) (rsn cs ! lit_var (Lc0 ! unat iw))"
  shows "whileLoop (λ(k, kept) s. k < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause))) (an_m1k p lvp clause iw) (1, kw) ∙ u
    ⦃λr t. (∃k. r = Result (k, kw) ∧ t = u ∧ closed cs (seen_set sn) (lit_var (Lc0 ! unat iw))) ∨
           (r = Exn (Inr (kw + 1)) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)⦄"
proof -
  note M = min_invD[OF mi]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note W = wf7D[OF wf7]
  note RD = arep_reads[OF ar wf7]
  note L = min_inv_lit[OF mi il]
  obtain c st0 where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st0, tocl := tc⦈)" using ar by (rule arepE)
  let ?r = "rsn cs ! lit_var (Lc0 ! unat iw)"
  let ?c = "clits cs ?r"
  have rdb: "?r ∈ db_refs cs" and fl: "∀l∈set (tl ?c). false_lit cs l"
    using reason_of_false[OF W(2,5,6) L(1) r] by simp_all
  obtain cv where cr: "clause_rep u clause cv" and cvl: "c_lits cv = ?c"
    using arep_clause(1)[OF ar wf7 rdb] cdef by blast
  have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u clause))) = length ?c"
    using clause_size_read[OF cr] cvl by simp
  have lnl: "length ln = length Lc0" by (rule M(6))
  have kl: "unat kw < length ln" using M(4) il lnl by simp
  have il': "unat iw < length ln" using il lnl by simp
  have kb: "length Lc0 < 2^63" by (rule lc_len_bound[OF M(1)])
  have k1: "unat (kw + 1) = Suc (unat kw)" using unat_inc64[of kw] kl lnl kb by simp
  have AV: "⋀Q l. 0 ≤ l ⟹ lit_var l < nv cs ⟹ Q (Result (l div 2)) u ⟹ analysis_var' p l ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use wf7_nf[OF wf7] wf7_nv[OF wf7] afr_reads[OF fr] valid_lit_small in auto)
  let ?ck = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p uint kw)"
  let ?ci = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p uint iw)"
  let ?t' = "heap_w32_update (λh. h(?ck := heap_w32 u ?ci)) u"
  have KP: "arep cs p lvp ?t' sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} ?t'"
  proof -
    note A = arep_learned_write[OF ar kl, of "heap_w32 u ?ci", unfolded int_unat]
    have sv: "sint (heap_w32 u ?ci) = ln ! unat iw" using conjunct2[OF RD(13)[OF il']] by simp
    show ?thesis using A sv by simp
  qed
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr t. (∀k kp. r = Result (k, kp) ⟶ t = u ∧ kp = kw ∧ 1 ≤ unat k ∧
                      (∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k')))) ∧
                  (∀e. r = Exn e ⟶ e = Inr (kw + 1) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)" and
         R="measure (λ((k, kp), t). length ?c - unat k)"])
    fix a :: "64 word × 64 word" and t
    obtain k kp where a: "a = (k, kp)" by (cases a)
    assume I: "(∀k kp. Result a = Result (k, kp) ⟶ t = u ∧ kp = kw ∧ 1 ≤ unat k ∧
                      (∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k')))) ∧
               (∀e. Result a = Exn e ⟶ e = Inr (kw + 1) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)"
      and C: "(case a of (k, kept) ⇒ λs. k < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause))) t"
    have tu: "t = u" and kpe: "kp = kw" and k1': "1 ≤ unat k"
      and sc: "∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k'))"
      using I by (auto simp: a)
    have kc: "unat k < length ?c" using C sz tu by (simp add: a word_less_nat_alt)
    have ft: "false_lit cs (?c ! unat k)" using fl nth_in_tl[OF k1' kc] by blast
    have l0: "0 ≤ ?c ! unat k" "lit_var (?c ! unat k) < nv cs" using false_valid[OF W(2) ft] by simp_all
    have kw2: "?c ! unat k div 2 = int (lit_var (?c ! unat k))" by (rule lit_div2[OF l0(1)])
    note CL = clause_lit_read[OF cr, of "unat k"]
    have rl: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u clause)) +⇩p uint k))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u clause)) +⇩p uint k))) = ?c ! unat k"
      unfolding uint_nat using CL kc cvl by simp_all
    have i1: "unat (k + 1) = Suc (unat k)"
      using unat_suc_64[OF kc, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u clause))"] sz by simp
    have wsn: "lit_var (?c ! unat k) < length sn" using l0(2) M(2) by simp
    have seq: "(heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int (lit_var (?c ! unat k)))) = 0) =
               (sn ! lit_var (?c ! unat k) = 0)"
      using conjunct2[OF RD(8)[OF wsn]] w32_eq0 by metis
    have leq: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int (lit_var (?c ! unat k))))) =
               lvl cs ! lit_var (?c ! unat k)"
      using conjunct2[OF RD(9)[OF l0(2)]] .
    show "an_m1k p lvp clause iw a ∙ t ⦃λr ta. ((∀k kp. r = Result (k, kp) ⟶ ta = u ∧ kp = kw ∧ 1 ≤ unat k ∧
                      (∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k')))) ∧
               (∀e. r = Exn e ⟶ e = Inr (kw + 1) ∧ arep cs p lvp ta sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} ta)) ∧
            (∀b. r = Result b ⟶ ((b, ta), a, t) ∈ measure (λ((k, kp), t). length ?c - unat k))⦄"
      unfolding an_m1k_def a prod.case tu kpe
      supply AV[OF l0, runs_to_vcg] fun_upd_apply[simp del]
      apply runs_to_vcg
      apply (simp_all only: rl kw2)
      apply runs_to_vcg
      apply (simp_all only: kw2 seq leq)
      subgoal using l0 by simp
      subgoal using conjunct1[OF RD(8)[OF wsn]] by simp
      subgoal using conjunct1[OF RD(9)[OF l0(2)]] by simp
      subgoal using conjunct1[OF RD(13)[OF kl]] by simp
      subgoal using conjunct1[OF RD(13)[OF il']] by simp
      subgoal apply (simp only: w32_upd_read') using KP by blast
      subgoal apply (simp only: w32_upd_read') using KP by blast
      subgoal using i1 by simp
      subgoal premises P for k'
      proof (cases "k' = unat k")
        case True then show ?thesis using P by simp
      next
        case False then show ?thesis using P sc i1 by auto
      qed
      subgoal using i1 kc by simp
      done
  next
    fix a :: "64 word × 64 word" and t
    obtain k kp where a: "a = (k, kp)" by (cases a)
    assume I: "(∀k kp. Result a = Result (k, kp) ⟶ t = u ∧ kp = kw ∧ 1 ≤ unat k ∧
                      (∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k')))) ∧
               (∀e. Result a = Exn e ⟶ e = Inr (kw + 1) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)"
      and C: "¬ (case a of (k, kept) ⇒ λs. k < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause))) t"
    have tu: "t = u" and kpe: "kp = kw"
      and sc: "∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k'))"
      using I by (auto simp: a)
    have kc: "length ?c ≤ unat k" using C sz tu by (simp add: a word_less_nat_alt)
    have "closed cs (seen_set sn) (lit_var (Lc0 ! unat iw))"
      by (rule min1_closed[OF mi il r]) (use sc kc in auto)
    then show "(∃k. Result a = Result (k, kw) ∧ t = u ∧ closed cs (seen_set sn) (lit_var (Lc0 ! unat iw))) ∨
           (Result a = Exn (Inr (kw + 1)) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)"
      using tu kpe a by simp
  next
    fix e :: "8 word + 64 word" and t
    assume "(∀k kp. Exn e = Result (k, kp) ⟶ t = u ∧ kp = kw ∧ 1 ≤ unat k ∧
                      (∀k'∈{1..<unat k}. ¬ (sn ! lit_var (?c ! k') = 0 ∧ 0 < lvl cs ! lit_var (?c ! k')))) ∧
               (∀ea. Exn e = Exn ea ⟶ ea = Inr (kw + 1) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)"
    then show "(∃k. Exn e = Result (k, kw) ∧ t = u ∧ closed cs (seen_set sn) (lit_var (Lc0 ! unat iw))) ∨
           (Exn e = Exn (Inr (kw + 1)) ∧ arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} t)"
      by simp
  qed simp_all
qed

definition m1_I where
  "m1_I cs Lc0 sn tc p lvp u0 r t ⟷ astep u0 p lvp {} t ∧
     ((∃iw kw. r = Result (iw, kw) ∧ (∃ln. min_inv cs Lc0 sn tc (unat iw) (unat kw) ln ∧ arep cs p lvp t sn tc ln)) ∨
      (r = Exn 0 ∧ Dead t p))"

lemma an_m1body_spec:
  assumes ar: "arep cs p lvp u sn tc ln" and mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln"
    and il: "unat iw < length Lc0" and st: "astep u0 p lvp {} u"
  shows "an_m1body p lvp (iw, kw) ∙ u ⦃λr t. m1_I cs Lc0 sn tc p lvp u0 r t ∧
            (∀b. r = Result b ⟶ ((b, t), (iw, kw), u) ∈ measure (λ((iw, kw), t). length Lc0 - unat iw))⦄"
proof -
  note M = min_invD[OF mi]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note W = wf7D[OF wf7]
  note RD = arep_reads[OF ar wf7]
  note L = min_inv_lit[OF mi il]
  obtain c st0 where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st0, tocl := tc⦈)" using ar by (rule arepE)
  let ?v = "lit_var (Lc0 ! unat iw)"
  have lnl: "length ln = length Lc0" by (rule M(6))
  have il': "unat iw < length ln" using il lnl by simp
  have kl: "unat kw < length ln" using M(4) il lnl by simp
  have lni: "ln ! unat iw = Lc0 ! unat iw" by (rule min_inv_nth[OF mi il])
  have kb: "length Lc0 < 2^63" by (rule lc_len_bound[OF M(1)])
  have k1: "unat (kw + 1) = Suc (unat kw)" using unat_inc64[of kw] kl lnl kb by simp
  have i1: "unat (iw + 1) = Suc (unat iw)" using unat_inc64[of iw] il kb by simp
  have AV: "⋀Q. Q (Result (Lc0 ! unat iw div 2)) u ⟹ analysis_var' p (Lc0 ! unat iw) ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use wf7_nf[OF wf7] L afr_reads[OF fr] in simp_all)
  have rr: "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?v) = rsn cs ! ?v"
    using conjunct2[OF RD(10)[OF L(5)]] .
  let ?ck = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p uint kw)"
  let ?ci = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p uint iw)"
  let ?t' = "heap_w32_update (λh. h(?ck := heap_w32 u ?ci)) u"
  have KP: "arep cs p lvp ?t' sn tc (ln[unat kw := ln ! unat iw]) ∧ astep u p lvp {} ?t'"
  proof -
    note A = arep_learned_write[OF ar kl, of "heap_w32 u ?ci", unfolded int_unat]
    have sv: "sint (heap_w32 u ?ci) = ln ! unat iw" using conjunct2[OF RD(13)[OF il']] by simp
    show ?thesis using A sv by simp
  qed
  have KEEP: "⋀t. arep cs p lvp t sn tc (ln[unat kw := ln ! unat iw]) ⟹ astep u p lvp {} t ⟹
     m1_I cs Lc0 sn tc p lvp u0 (Result (iw + 1, kw + 1)) t"
    using min_keep[OF mi il] astep_trans[OF st] i1 k1 by (auto simp: m1_I_def)
  show ?thesis
    unfolding an_m1body_def prod.case
    supply AV[runs_to_vcg] fun_upd_apply[simp del]
    apply runs_to_vcg
    apply (simp_all only: uint_nat conjunct2[OF RD(13)[OF il']] lni)
    subgoal by (rule conjunct1[OF RD(13)[OF il']])
    apply runs_to_vcg
    apply (simp_all only: L(7) rr)
    subgoal using L(4) by simp
    subgoal using conjunct1[OF RD(10)[OF L(5)]] by simp
    subgoal using conjunct1[OF RD(13)[OF kl]] by simp
    subgoal using conjunct1[OF RD(13)[OF il']] by simp
    subgoal apply (simp only: w32_upd_read') using KEEP KP by blast
    subgoal using i1 il by simp
    subgoal premises P
    proof -
      let ?r = "rsn cs ! ?v"
      have r: "?r ≠ cref_undef" using P(2) by (simp add: cref_undef_def)
      have rdb: "?r ∈ db_refs cs" using reason_of_false(1)[OF W(2,5,6) L(1) r] .
      note CL = arep_clause[OF ar wf7 rdb]
      have GC: "ms_arena_get_const' (sar p) ?r u = Some (cpt u (sar p) (ar cs) ?r)"
        using CL(4)[of "λx s. x = Result (cpt u (sar p) (ar cs) ?r) ∧ s = u"] by (simp add: runs_to_gets_the_iff)
      show ?thesis
        unfolding GC
        supply runs_to_weaken[OF an_m1kloop[OF ar mi il r refl], runs_to_vcg]
        apply (rule exI, rule conjI, rule refl)
        apply runs_to_vcg
        subgoal using CL(3) by simp
        subgoal by (rule CL(2))
        subgoal premises Q
          using min_drop[OF mi il Q(2)] ar astep_trans[OF st astep_refl] i1 by (auto simp: m1_I_def)
        subgoal using i1 il by simp
        subgoal for t by (rule KEEP)
        subgoal using i1 il by simp
        done
    qed
    done
qed

lemma an_m1loop:
  assumes ar0: "arep cs p lvp u0 sn tc ln0" and mi0: "min_inv cs Lc0 sn tc (unat iw0) (unat kw0) ln0"
    and nn: "∀l∈set tc. 0 ≤ l"
  shows "whileLoop (λ(i, kept) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_m1body p lvp) (iw0, kw0) ∙ u0
     ⦃λr t. kept_post cs Lc0 p lvp u0 (case r of Exn e ⇒ Exn e | Result (iw, kw) ⇒ Result kw) t⦄"
proof (rule runs_to_whileLoop_exn'[where I="m1_I cs Lc0 sn tc p lvp u0" and R="measure (λ((iw, kw), t). length Lc0 - unat iw)"])
  fix a :: "64 word × 64 word" and t
  obtain iw kw where a: "a = (iw, kw)" by (cases a)
  assume I: "m1_I cs Lc0 sn tc p lvp u0 (Result a) t"
    and C: "(case a of (i, kept) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
  obtain ln where mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln"
    and ar: "arep cs p lvp t sn tc ln" and st: "astep u0 p lvp {} t" using I by (auto simp: m1_I_def a)
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF min_invD(1)[OF mi]])
  have il: "unat iw < length Lc0"
    using C arep_reads(7)[OF ar wf7] min_invD(6)[OF mi] by (simp add: a word_less_nat_alt)
  show "an_m1body p lvp a ∙ t ⦃λr t'. m1_I cs Lc0 sn tc p lvp u0 r t' ∧
          (∀b. r = Result b ⟶ ((b, t'), a, t) ∈ measure (λ((iw, kw), t). length Lc0 - unat iw))⦄"
    unfolding a by (rule an_m1body_spec[OF ar mi il st])
next
  fix a :: "64 word × 64 word" and t
  obtain iw kw where a: "a = (iw, kw)" by (cases a)
  assume I: "m1_I cs Lc0 sn tc p lvp u0 (Result a) t"
    and C: "¬ (case a of (i, kept) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
  obtain ln where mi: "min_inv cs Lc0 sn tc (unat iw) (unat kw) ln"
    and ar: "arep cs p lvp t sn tc ln" and st: "astep u0 p lvp {} t" using I by (auto simp: m1_I_def a)
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF min_invD(1)[OF mi]])
  have "unat iw = length Lc0"
    using C arep_reads(7)[OF ar wf7] min_invD(5,6)[OF mi] by (simp add: a word_less_nat_alt)
  then show "kept_post cs Lc0 p lvp u0 (case Result a of Exn e ⇒ Exn e | Result (iw, kw) ⇒ Result kw) t"
    using mi nn ar st by (auto simp: a kept_post_def)
next
  fix e :: "8 word" and t
  assume "m1_I cs Lc0 sn tc p lvp u0 (Exn e) t"
  then show "kept_post cs Lc0 p lvp u0 (case Exn e of Exn e ⇒ Exn e | Result (iw, kw) ⇒ Result kw) t"
    by (auto simp: m1_I_def kept_post_def)
qed (use ar0 mi0 in ‹auto simp: m1_I_def›)

subsection ‹The whole minimisation (lines 130-170)›

lemma an_kept_spec:
  assumes ar: "arep cs p lvp u sn Lc0 Lc0" and ex: "ana_exit cs sn Lc0" and nn: "∀l∈set Lc0. 0 ≤ l"
  shows "an_kept p lvp ∙ u ⦃kept_post cs Lc0 p lvp u⦄"
proof -
  have mi: "min_inv cs Lc0 sn Lc0 1 1 Lc0" by (rule min_init[OF ex])
  have mi1: "min_inv cs Lc0 sn Lc0 (unat (1::64 word)) (unat (1::64 word)) Lc0" using mi by simp
  have lc: "lc_ok cs Lc0" by (rule min_invD(1)[OF mi])
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF lc])
  note RD = arep_reads[OF ar wf7]
  note ALL = min_keep_all[OF mi]
  show ?thesis
    unfolding an_kept_def
    supply runs_to_weaken[OF an_alloop[OF ar lc], runs_to_vcg]
      runs_to_weaken[OF an_m2loop[OF ar mi1 nn], runs_to_vcg]
      runs_to_weaken[OF an_m1loop[OF ar mi1 nn], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule RD(14))
    subgoal by (rule RD(14))
    subgoal by (rule RD(14))
    subgoal using ALL RD(7) ar nn by (auto simp: kept_post_def)
    done
qed

section ‹The tail of ‹ms_solver_analyze› (lines 128-198)›

lemma sint_xor1_lit:
  assumes "0 ≤ l" "l < 2^31"
  shows "sint (UCAST(32 signed → 32) (word_of_int l XOR 1)) = lit_neg l"
proof -
  have s: "sint (word_of_int l XOR 1 :: 32 signed word) = lit_neg l"
    using sint_xor_1[of "word_of_int l"] sint_word_of_int_32[of l] assms by simp
  have e: "(word_of_int l XOR 1 :: 32 signed word) = word_of_int (lit_neg l)" by (metis s word_sint.Rep_inverse)
  show ?thesis unfolding e ucast_s32_wi using lit_neg_range[OF assms] by (simp add: sint_wi)
qed

lemma ana_frame_sst: "ana_frame cs c ⟹ ana_frame cs (c⦇seen := a, stk := b, tocl := d⦈)"
  by (simp add: ana_frame_def)

definition an_tail2 :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr ⇒ 64 word ⇒ (8 word, 'a, lifted_globals) exn_monad" where
  "an_tail2 p lvp bj kept = do {
     liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); guard (λs. IS_VALID(MsIntVec_C) s lvp) });
     modify (λs. heap_MsSolver_C_map p (λ_. max_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (heap_MsSolver_C s p)) s);
     guard (λs. IS_VALID(MsIntVec_C) s lvp);
     modify (heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kept) (h lvp))));
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. tot_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (heap_MsSolver_C s p)) s);
     an_bjset p lvp bj;
     guard (λs. IS_VALID(MsSolver_C) s p);
     j ← whileLoop (λj s. j < MsIntVec_C.size_C (analyze_toclear_C (heap_MsSolver_C s p))) (lr_rbody p) 0;
     throw 1
   }"

lemma an_tail_eq: "an_tail p lvp bj pl = do {
     liftE (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp)))) });
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp)) :=
                                        UCAST(32 signed → 32) (word_of_int pl xor 1))) s);
     ret'_Bool'1 ← liftE (ms_vec_copy' lvp (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])));
     when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
     guard (λs. IS_VALID(MsSolver_C) s p);
     kept ← an_kept p lvp;
     an_tail2 p lvp bj kept
   }"
  unfolding an_tail_def an_tail2_def by simp

definition tail_post where
  "tail_post cs p lvp bj s0 r t ⟷ astep s0 p lvp (ptr_span bj) t ∧
     ((r = Exn (1::8 word) ∧ (∃K bjl sn tc. learn_ok cs K bjl ∧ arep cs p lvp t sn tc K ∧ sn = replicate (nv cs) 0 ∧
                              sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl)) ∨
      (r = Exn 0 ∧ Dead t p))"

lemma an_tail2_spec:
  assumes ar: "arep cs p lvp u sn tc ln" and mi: "min_inv cs Lc0 sn tc (length Lc0) (unat kw) ln"
    and nn: "∀l∈set tc. 0 ≤ l" and st: "astep s0 p lvp {} u" and xs: "xsep s0 p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_tail2 p lvp bj kw ∙ u ⦃tail_post cs p lvp bj s0⦄"
proof -
  note M = min_invD[OF mi]
  note X = min_exit[OF mi]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note RD = arep_reads[OF ar wf7]
  have kle: "unat kw ≤ length ln" using M(4,5,6) by simp
  note A1 = arep_ctr_write[OF ar ctr_write_cases(1)[of "λa. a + MsIntVec_C.size_C (heap_MsIntVec_C u lvp)"] ctr_write_cases(2)]
  note A2 = arep_size_write[OF A1[THEN conjunct1] kle]
  note A3 = arep_ctr_write[OF A2[THEN conjunct1] ctr_write_cases(3)[of "λa. a + kw"] ctr_write_cases(4)]
  have st3: "astep s0 p lvp {} (heap_MsSolver_C_map p
        (λ_. tot_literals_C_update (λa. a + kw)
              (heap_MsSolver_C
                (heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kw) (h lvp)))
                  (heap_MsSolver_C_map p (λ_. max_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) (heap_MsSolver_C u p)) u))
                p))
        (heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kw) (h lvp)))
          (heap_MsSolver_C_map p (λ_. max_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) (heap_MsSolver_C u p)) u)))"
    using astep_trans[OF st astep_trans[OF A1[THEN conjunct2] astep_trans[OF A2[THEN conjunct2, THEN conjunct1] A3[THEN conjunct2]]]] .
  note xs3 = xsep_step[OF st3 xs, THEN conjunct1]
  note bv3 = xsep_valid[OF st3 xs _ bv]
  have vl: "∀l∈set tc. 0 ≤ l ∧ lit_var l < nv cs" using nn X(6) by blast
  note CLR = analyze_clear(1)[OF mi]
  show ?thesis
    unfolding an_tail2_def
    apply runs_to_vcg
    subgoal by (rule RD(1))
    subgoal by (rule RD(14))
    subgoal by (rule RD(14))
    subgoal by (rule RD(1))
    apply (rule runs_to_weaken[OF an_bjset_spec[OF X(1) A3[THEN conjunct1] xs3 bv3]])
    subgoal by assumption
    subgoal by assumption
    subgoal by simp
    subgoal premises Q for r t4
    proof -
      obtain K bjl where lo: "learn_ok cs K bjl" and ar4: "arep cs p lvp t4 sn tc K"
        and bjv: "sint (heap_w32 t4 (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl" using Q by blast
      have r: "r = Result ()" using Q by blast
      have "∃t3. astep s0 p lvp {} t3 ∧ xsep t3 p lvp (ptr_span bj) ∧ astep t3 p lvp (ptr_span bj) t4 ∧
                 heap_typing t4 = heap_typing t3"
        using st3 xs3 Q by blast
      then obtain t3 where st3': "astep s0 p lvp {} t3" and xs3': "xsep t3 p lvp (ptr_span bj)"
        and a34: "astep t3 p lvp (ptr_span bj) t4" and ty4: "heap_typing t4 = heap_typing t3" by blast
      have xs4: "xsep t4 p lvp (ptr_span bj)" by (rule xsep_keep[OF a34 xs3']) (use ty4 in simp)
      note CL = arep_clear[OF ar4 wf7 M(2) vl]
      show ?thesis
        apply (simp add: r)
        apply runs_to_vcg
        subgoal by (rule arep_reads(1)[OF ar4 wf7])
        apply (rule runs_to_weaken[OF CL])
        subgoal premises R for r5 t5
        proof -
          have ar5: "arep cs p lvp t5 (clear_marks tc sn) tc K" and a45: "astep t4 p lvp {} t5" using R by blast+
          obtain A where fA: "lframe A t4 t5" "A ∩ ptr_span bj = {}" using xsep_step[OF a45 xs4] by blast
          have bj5: "heap_w32 t5 (PTR_COERCE(32 signed word → 32 word) bj) = heap_w32 t4 (PTR_COERCE(32 signed word → 32 word) bj)"
            using fA unfolding lframe_def heaps_agree_def by (auto simp: Int_commute)
          have a05: "astep s0 p lvp (ptr_span bj) t5" by (rule astep_trans[OF st3' astep_trans_x[OF a34 a45 _ xs4]]) simp
          have tp: "tail_post cs p lvp bj s0 (Exn 1) t5"
            unfolding tail_post_def using a05 lo ar5 CLR bj5 bjv by auto
          show ?thesis
            apply (intro conjI allI impI)
            subgoal apply runs_to_vcg using tp by simp
            subgoal using R by simp
            done
        qed
        done
    qed
    done
qed

lemma an_tail_spec:
  assumes ar: "arep cs p lvp u sn tc (0 # Lt)" and ex: "ana_exit cs sn (lit_neg pl # Lt)"
    and st: "astep s0 p lvp {} u" and xs: "xsep s0 p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_tail p lvp bj pl ∙ u ⦃tail_post cs p lvp bj s0⦄"
proof -
  let ?Lc = "lit_neg pl # Lt"
  have lc: "lc_ok cs ?Lc" using ex by (simp add: ana_exit_def)
  note C = lc_okD[OF lc]
  have wf7: "wf_except_W7 cs" by (rule C(1))
  note RD = arep_reads[OF ar wf7]
  have plt: "pl ∈ set (trail cs)" using C(5) by simp
  have pl0: "0 ≤ pl" "pl < 2^31"
    using lc_lit[OF lc, of 0] lit_neg_range[of "lit_neg pl"] by (auto simp: lit_neg_def split: if_splits)
  have nn: "∀l∈set ?Lc. 0 ≤ l" using lc_lit(1)[OF lc] by (metis in_set_conv_nth)
  let ?y = "UCAST(32 signed → 32) (word_of_int pl xor 1)"
  let ?c0 = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp))"
  let ?t1 = "heap_w32_update (λa. a(?c0 := ?y)) u"
  have A1: "arep cs p lvp ?t1 sn tc ?Lc ∧ astep u p lvp {} ?t1"
  proof -
    note A = arep_learned_write[OF ar, of 0 ?y]
    have sy: "sint ?y = lit_neg pl" by (rule sint_xor1_lit[OF pl0])
    show ?thesis using A sy by simp
  qed
  have st1: "astep s0 p lvp {} ?t1" using astep_trans[OF st] A1 by blast
  show ?thesis
    unfolding an_tail_eq
    supply fun_upd_apply[simp del]
    apply runs_to_vcg
    subgoal by (rule RD(14))
    subgoal using conjunct1[OF RD(13)[of 0]] by simp
    apply (rule runs_to_weaken[OF arep_copy_toclear[OF A1[THEN conjunct1]]])
    subgoal premises Q for r t2
      using Q
    proof (elim disjE conjE)
      assume r1: "r = Result 1" and ar2: "arep cs p lvp t2 sn ?Lc ?Lc" and a12: "astep ?t1 p lvp {} t2"
      have st2: "astep s0 p lvp {} t2" by (rule astep_trans[OF st1 a12])
      show ?thesis
        apply (simp add: r1)
        supply runs_to_weaken[OF an_kept_spec[OF ar2 ex nn], runs_to_vcg]
        apply runs_to_vcg
        subgoal by (rule arep_reads(1)[OF ar2 wf7])
        subgoal premises K for t3 kv
          using K unfolding kept_post_def
        proof (elim conjE disjE exE)
          fix kw sn' tc' ln'
          assume a23: "astep t2 p lvp {} t3" and rk: "Result kv = Result kw"
            and mi: "min_inv cs ?Lc sn' tc' (length ?Lc) (unat kw) ln'" and nn': "∀l∈set tc'. 0 ≤ l"
            and ar3: "arep cs p lvp t3 sn' tc' ln'"
          show ?thesis
            using an_tail2_spec[OF ar3 mi nn' astep_trans[OF st2 a23] xs bv] rk by simp
        qed simp
        subgoal premises K for t3 e
          using K unfolding kept_post_def
        proof (elim conjE disjE exE)
          assume a23: "astep t2 p lvp {} t3" and rk: "Exn e = Exn 0" and d: "Dead t3 p"
          show ?thesis
            using rk d astep_mono[OF astep_trans[OF st2 a23], where Y="ptr_span bj"] by (simp add: tail_post_def)
        qed simp
        done
    next
      assume r0: "r = Result 0" and tt: "t2 = ?t1"
      show ?thesis
        apply (simp add: r0 tt)
        supply runs_to_weaken[OF arep_fail[OF A1[THEN conjunct1]], runs_to_vcg]
        apply runs_to_vcg
        using astep_mono[OF astep_trans[OF st1], where Y="ptr_span bj"] by (auto simp: tail_post_def)
    qed
    done
qed

section ‹The resolution loop with its inlined first iteration›

lemma an_oloop_tail:
  assumes ol: "ol_inv cs cr p lvp tc s0 cfw0 idxw0 pl0 pcw0 u0"
    and xs: "xsep s0 p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "whileLoop (λ(conflict, index, pl, path_count) s. 0 < path_count) (an_obody p lvp) (cfw0, idxw0, pl0, pcw0) ∙ u0
     ⦃λr t. (∀v. r = Result v ⟶ (case v of (cf, ix, pl, pc) ⇒ an_tail p lvp bj pl) ∙ t ⦃tail_post cs p lvp bj s0⦄) ∧
            (∀e. r = Exn e ⟶ tail_post cs p lvp bj s0 (Exn e) t)⦄"
  apply (rule runs_to_weaken[OF an_oloop[OF ol]])
  subgoal for r t
  proof (elim disjE exE conjE)
    fix cfw idxw pl
    assume r: "r = Result (cfw, idxw, pl, 0)" and o: "ol_inv cs cr p lvp tc s0 cfw idxw pl 0 t"
    obtain sn Lt where ar: "arep cs p lvp t sn tc (0 # Lt)" and ex: "ana_exit cs sn (lit_neg pl # Lt)"
      and st: "astep s0 p lvp {} t" using o by (auto simp: ol_inv_def)
    show ?thesis using an_tail_spec[OF ar ex st xs bv] r by simp
  next
    assume "r = Exn 0" "Dead t p" "astep s0 p lvp {} t"
    then show ?thesis using astep_mono[where Y="ptr_span bj"] by (auto simp: tail_post_def)
  qed
  done

lemma an_first_spec:
  assumes mid: "ana_mid cs cr sn pc idx Lt" and ar: "arep cs p lvp u sn tc (0 # Lt)"
    and iw: "unat idxw = idx" and pw: "unat pcw = pc" and st: "astep s0 p lvp {} u"
    and xs: "xsep s0 p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_first p lvp bj idxw pcw ∙ u ⦃tail_post cs p lvp bj s0⦄"
proof -
  have b: "ana_book cs cr sn pc idx Lt" and pc0: "0 < pc" using mid by (simp_all add: ana_mid_def)
  note B = ana_bookD[OF b]
  note W = ana_preD[OF B(1)]
  have wf7: "wf_except_W7 cs" using B(1) by (simp add: ana_pre_def)
  note RD = arep_reads[OF ar wf7]
  have pw1: "unat (pcw - 1) = pc - 1" using pw pc0 by (simp add: unat_minus_one unat_gt_0[symmetric])
  have FAIL: "⋀Q. (⋀t. Dead t p ⟹ astep u p lvp {} t ⟹ Q (Result 0) t) ⟹ solver_fail' p ∙ u ⦃Q⦄"
    by (rule runs_to_weaken[OF arep_fail[OF ar]]) blast
  have DT: "⋀t. Dead t p ⟹ astep u p lvp {} t ⟹ tail_post cs p lvp bj s0 (Exn 0) t"
    using astep_trans[OF st] astep_mono[where Y="ptr_span bj"] by (auto simp: tail_post_def)
  show ?thesis
    unfolding an_first_def
    supply runs_to_weaken[OF an_scan[OF mid ar iw], runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for r t a kw pl v
    proof -
      have tu: "t = u" using sc_postD(1)[OF P(1) P(2)] by simp
      show ?thesis unfolding tu apply (rule FAIL) apply runs_to_vcg using DT by auto
    qed
    subgoal premises P for r t a kw pl v
    proof -
      have tu: "t = u" using sc_postD(1)[OF P(1) P(2)] by simp
      show ?thesis unfolding tu apply (rule FAIL) apply runs_to_vcg using DT by auto
    qed
    subgoal for r t a kw pl v using sc_postD(1)[of cs sn idx u r t a kw pl v] RD(1) by auto
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      have x: "lit_var (trail cs ! unat kw) < nv cs" using trail_var_lt[OF W(2)] S B(7) by simp
      show ?thesis using S RD(10)[OF x] by simp
    qed
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      have x: "lit_var (trail cs ! unat kw) < length sn" using trail_var_lt[OF W(2)] S B(7) B(2) by simp
      show ?thesis using S RD(8)[OF x] by simp
    qed
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      let ?k = "unat kw" let ?x = "lit_var (trail cs ! unat kw)"
      have xn: "?x < nv cs" using trail_var_lt[OF W(2)] S B(7) by simp
      have xs': "?x < length sn" using xn B(2) by simp
      note SW = arep_seen_write[OF ar xs', of 0]
      have rd: "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?x) = rsn cs ! ?x"
        using RD(10)[OF xn] by simp
      have kk: "?k < idx" "sn ! lit_var (trail cs ! ?k) ≠ 0"
        "∀i'. ?k < i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0" using S by auto
      note F = ana_found[OF mid kk]
      let ?u' = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int ?x) := 0)) u"
      have ol: "ol_inv cs cr p lvp tc s0 (rsn cs ! ?x) kw (trail cs ! ?k) (pcw - 1) ?u'"
        unfolding ol_inv_def
        apply (rule conjI)
         apply (rule exI[of _ "sn[?x := 0]"], rule exI[of _ Lt])
        using S SW F(2) F(3) rd pw1 apply auto[1]
        using astep_trans[OF st SW[THEN conjunct2, THEN conjunct1]] S by simp
      show ?thesis using an_oloop_tail[OF ol xs bv] S rd by simp
    qed
    subgoal for r t e using sc_postD(2) by blast
    done
qed

section ‹‹ms_solver_analyze› (lines 92-199)›

text ‹On success the solver holds a state ‹c› in the analysis frame of the
  entry state with all seen marks cleared (W9), ‹learned› holds the learnt
  clause ‹K› and ‹*backjump› its backjump level (‹learn_ok›); on failure the
  solver is ‹Dead›.  The joint footprint of solver and ‹learned› changes only
  by fresh blocks, plus the cell ‹*backjump›.›
definition ana_post where
  "ana_post cs p lvp bj s r t ⟷ astep s p lvp (ptr_span bj) t ∧
     ((r = Result (1::8 word) ∧ (∃K bjl c. learn_ok cs K bjl ∧ ana_frame cs c ∧ W9 c ∧ solver_rep t p c ∧
          irep t lvp K ∧ lsep t p lvp ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl)) ∨
      (r = Result 0 ∧ Dead t p))"

lemma tail_post_ana:
  assumes "tail_post cs p lvp bj s (Exn e) t"
  shows "ana_post cs p lvp bj s (Result e) t"
  using assms unfolding tail_post_def
proof (elim conjE disjE exE)
  fix K bjl sn tc
  assume st: "astep s p lvp (ptr_span bj) t" and e: "Exn e = Exn 1" and lo: "learn_ok cs K bjl"
    and ar: "arep cs p lvp t sn tc K" and sn: "sn = replicate (nv cs) 0"
    and bv: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl"
  obtain c st where fr: "afr cs c" and rep: "solver_rep t p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep t lvp K" and ls: "lsep t p lvp" using ar by (rule arepE)
  have af: "ana_frame cs (c⦇seen := sn, stk := st, tocl := tc⦈)" using fr ana_frame_sst by (simp add: afr_def)
  have w9: "W9 (c⦇seen := sn, stk := st, tocl := tc⦈)" using sn afr_reads(6)[OF fr] by (simp add: W9_def)
  have e1: "e = 1" using e by simp
  show ?thesis unfolding ana_post_def e1 using st lo af w9 rep ir ls bv by blast
next
  assume "astep s p lvp (ptr_span bj) t" "Exn e = Exn 0" "Dead t p"
  then show ?thesis by (simp add: ana_post_def)
qed

theorem ms_solver_analyze'_spec:
  assumes rep: "solver_rep s p cs" and pre: "ana_pre cs cr" and ir: "irep s lvp []" and ls: "lsep s p lvp"
    and xs: "xsep s p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "ms_solver_analyze' p cr lvp bj ∙ s ⦃ana_post cs p lvp bj s⦄"
proof -
  note W = ana_preD[OF pre]
  have wf7: "wf_except_W7 cs" using pre by (simp add: ana_pre_def)
  have rep': "solver_rep s p (cs⦇seen := seen cs, stk := stk cs, tocl := tocl cs⦈)" using rep by simp
  have ar0: "arep cs p lvp s (seen cs) (tocl cs) []" by (rule arepI[OF afr_refl[OF W(8)] rep' ir ls])
  note RD = arep_reads[OF ar0 wf7]
  have nf: "¬ failed cs" by (rule wf7_nf[OF wf7])
  have tl0: "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) ≠ 0"
    using RD(4) W(10) by (auto simp: dl_def)
  have lz: "MsIntVec_C.size_C (heap_MsIntVec_C s lvp) = 0" using RD(7) by (simp add: unat_eq_zero)
  note inv0 = ana_init[OF pre]
  have crn: "cr ≠ cref_undef" using ana_confl_db(2)[OF inv0] .
  show ?thesis
    unfolding an_top
    supply runs_to_weaken[OF arep_push[OF ar0, of 0], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule RD(1))
    subgoal by (rule RD(14))
    subgoal using RD(2) nf tl0 lz by simp
    subgoal premises P for t
    proof -
      have ar1: "arep cs p lvp t (seen cs) (tocl cs) [0]" and st1: "astep s p lvp {} t"
        and ae1: "heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)" using P by simp_all
      note CL = arep_clause[OF ar1 wf7 W(11)]
      have GC: "ms_arena_get_const' (sar p) cr t = Some (cpt t (sar p) (ar cs) cr)"
        using CL(4)[of "λx s. x = Result (cpt t (sar p) (ar cs) cr) ∧ s = t"] by (simp add: runs_to_gets_the_iff)
      have iw: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail cs)"
        by (rule RD(5))
      have FIN: "⋀t2. arep cs p lvp t2 (seen cs) (tocl cs) [0] ⟹ astep s p lvp {} t2 ⟹
          heap_MsArena_C t2 (sar p) = heap_MsArena_C t (sar p) ⟹
          whileLoop (λ(j, path_count) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s (cpt t (sar p) (ar cs) cr))))
            (an_cbody p lvp (cpt t (sar p) (ar cs) cr)) (0, 0)
          ∙ t2 ⦃λr t'. (∀v. r = Result v ⟶
                  (case v of (j, x) ⇒ an_first p lvp bj (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C''])))) x)
                  ∙ t' ⦃λr t'. (∀v. r = Result v ⟶ ana_post cs p lvp bj s (Result v) t') ∧
                               (∀v. r = Exn v ⟶ ana_post cs p lvp bj s (Result v) t')⦄) ∧
             (∀e. r = Exn e ⟶ (∀v. Exn e = Result v ⟶ ana_post cs p lvp bj s (Result v) t') ∧
                              (∀v. Exn e = Exn v ⟶ ana_post cs p lvp bj s (Result v) t'))⦄"
      proof -
        fix t2 assume ar2: "arep cs p lvp t2 (seen cs) (tocl cs) [0]" and st2: "astep s p lvp {} t2"
          and ae2: "heap_MsArena_C t2 (sar p) = heap_MsArena_C t (sar p)"
        have cd: "cpt t (sar p) (ar cs) cr = cpt t2 (sar p) (ar cs) cr" using ae2 by (simp add: cpt_def)
        have ar2': "arep cs p lvp t2 (seen cs) (tocl cs) (0 # [])" using ar2 by simp
        have j0: "unat (0::64 word) = ana_j0 lit_undef" by (simp add: ana_j0_def)
        show "?thesis t2"
          apply (rule runs_to_weaken[OF an_cloop[OF inv0 ar2' cd j0]])
           apply simp
          subgoal for r u3
          proof (elim disjE exE conjE)
            fix jw pcw sn Lt
            assume r: "r = Result (jw, pcw)" and mid: "ana_mid cs cr sn (unat pcw) (length (trail cs)) Lt"
              and ar3: "arep cs p lvp u3 sn (tocl cs) (0 # Lt)" and st3: "astep t2 p lvp {} u3"
            note AF = an_first_spec[OF mid ar3 iw refl astep_trans[OF st2 st3] xs bv]
            show ?thesis
              apply (simp add: r)
              apply (rule runs_to_weaken[OF AF])
              subgoal premises T for r' t'
              proof -
                have "∃e. r' = Exn e" using T by (auto simp: tail_post_def)
                then obtain e where e: "r' = Exn e" by blast
                show ?thesis using tail_post_ana[of cs p lvp bj s e t'] T e by simp
              qed
              done
          next
            assume "r = Exn 0" "Dead u3 p" "astep t2 p lvp {} u3"
            then show ?thesis
              using astep_mono[OF astep_trans[OF st2], where Y="ptr_span bj"] by (auto simp: ana_post_def)
          qed
          done
      qed
      show ?thesis
        apply (rule exI, rule conjI, rule GC)
        apply runs_to_vcg
        subgoal using crn by (simp add: cref_undef_def)
        subgoal using CL(3) by simp
        subgoal by (rule CL(2))
        subgoal premises Q
        proof -
          obtain cv where cr: "clause_rep t (cpt t (sar p) (ar cs) cr) cv" and cvl: "c_learnt cv = c_learnt (cl cs cr)"
            using CL(1) by blast
          have lt: "c_learnt (cl cs cr)" using Q(3) clause_fields_read(1)[OF cr] cvl by simp
          show ?thesis
            apply (rule runs_to_weaken[OF arep_clause_bump[OF ar1 wf7 W(11) lt]])
            subgoal for r t2
              apply (elim conjE)
              apply simp
              apply runs_to_vcg
              apply (rule FIN)
              using astep_trans[OF st1] by simp_all
            done
        qed
        subgoal by (rule FIN[OF ar1 st1 refl])
        done
    qed
    subgoal
      apply (rule runs_to_weaken[OF arep_fail[OF ar0]])
      using astep_mono[where Y="ptr_span bj"] by (auto simp: ana_post_def)
    done
qed

text ‹In conflict mode (the call of line 119 of ‹ms_solver_search›): the
  precondition comes from ‹CM› (‹ana_pre_CM›), and the post state carries
  the facts used by ‹srch_conflict_unit› / ‹srch_conflict_long› of
  Search_Steps (‹analyze_post_frame›, ‹learn_ok_frame›).›
corollary ms_solver_analyze'_CM:
  assumes rep: "solver_rep s p cs" and cm: "CM cs cr qc" and d: "0 < dl cs"
    and ir: "irep s lvp []" and ls: "lsep s p lvp"
    and xs: "xsep s p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "ms_solver_analyze' p cr lvp bj ∙ s ⦃λr t. astep s p lvp (ptr_span bj) t ∧
     ((r = Result 1 ∧ (∃K bjl ca. learn_ok cs K bjl ∧ ana_frame cs ca ∧ W9 ca ∧ solver_rep t p ca ∧
          irep t lvp K ∧ lsep t p lvp ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl ∧
          learn_ok ca K bjl ∧ wf_except_W7 ca ∧ tlast ca ≤ qc ∧ wl_inv qc ca ∧ G ca = G cs ∧ α ca = α cs ∧
          ASM ca = ASM cs ∧ ok ca = ok cs)) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have C: "wf_except_W7 cs" "cr ∈ db_refs cs" "∀l∈set (clits cs cr). false_lit cs l" "tlast cs ≤ qc"
    "qc < length (trail cs)" "lit_neg (trail cs ! qc) ∈ set (clits cs cr)" "wl_inv qc cs"
    using cm by (simp_all add: CM_def wf_except_W7_def solver_wf_m7_def)
  have pre: "ana_pre cs cr" by (rule ana_pre_CM[OF C(1) d C(2,3,4,5,6)])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_analyze'_spec[OF rep pre ir ls xs bv]])
    subgoal for r t
      unfolding ana_post_def
    proof (elim conjE disjE exE)
      fix K bjl ca
      assume st: "astep s p lvp (ptr_span bj) t" and r: "r = Result 1" and lo: "learn_ok cs K bjl"
        and fr: "ana_frame cs ca" and w9: "W9 ca" and rt: "solver_rep t p ca" and irt: "irep t lvp K"
        and lst: "lsep t p lvp" and bjv: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl"
      note T = analyze_post_frame[OF fr w9]
      have "learn_ok ca K bjl" by (rule learn_ok_frame[OF lo fr w9])
      then show ?thesis
        apply (intro conjI disjI1 exI[of _ K] exI[of _ bjl] exI[of _ ca])
        using st r lo fr w9 rt irt lst bjv T(1)[OF C(1)] T(2)[of qc] T(3,4,5,7,8) C(4,7) by simp_all
    next
      assume "astep s p lvp (ptr_span bj) t" "r = Result 0" "Dead t p"
      then show ?thesis by simp
    qed
    done
qed

end
