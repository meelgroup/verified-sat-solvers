(* MsIntVec copy and move (isabelle/INVARIANTS.md 3.0.2), in the style of
   Vectors.thy.  The copy loop is the proof of ../alloc/Vec_Alloc.thy, ported
   to the int instance of the vec_inst locale over the core TU. *)
theory Vectors_Extra
  imports Vectors
begin

abbreviation (input) idata :: "lifted_globals ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr" where
  "idata s v ≡ MsIntVec_C.data_C (heap_MsIntVec_C s v)"
abbreviation (input) isize :: "lifted_globals ⇒ MsIntVec_C ptr ⇒ 64 word" where
  "isize s v ≡ MsIntVec_C.size_C (heap_MsIntVec_C s v)"
abbreviation (input) icap :: "lifted_globals ⇒ MsIntVec_C ptr ⇒ 64 word" where
  "icap s v ≡ MsIntVec_C.capacity_C (heap_MsIntVec_C s v)"

section ‹‹ms_vec_copy››

lemma heap_w32_upd_read:
  "heap_w32_update (λa. a(x := a y)) s = heap_w32_update (λa. a(x := heap_w32 s y)) s"
  by simp

lemma copy_after_reserve:
  assumes rs: "int.rep s src xs" and dis: "int.fp s src ∩ int.fp s dst = {}"
  assumes fr: "lframe (int.fp s dst ∪ int.blk ta dst) s ta" and fresh: "fresh_in s (int.fp s dst) (int.blk ta dst)"
  shows "int.rep ta src xs ∧ int.fp ta src = int.fp s src ∧ int.blk ta dst ∩ int.fp ta src = {} ∧
         ptr_span dst ∩ int.fp ta src = {}"
proof -
  have A: "(int.fp s dst ∪ int.blk ta dst) ∩ int.fp s src = {}"
    using dis fresh int.rep_typed[OF rs] by (auto simp: fresh_in_def)
  note f = int.rep_frame[OF rs fr A]
  then show ?thesis using A by (auto simp: int.fp_def)
qed

text ‹Loop invariant (lines 99-100): cells ‹[0, i)› of ‹dst› hold the first
  ‹i› source words; only the int heap changed, inside ‹dst›'s block.›
definition copy_inv ::
  "lifted_globals ⇒ MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "copy_inv ta src dst xs i u ≡
     unat i ≤ length xs ∧ (∃h. u = heap_w32_update (λ_. h) ta) ∧ int.rep u src xs ∧
     (∀j < unat i. heap_w32 u (icell (idata ta dst) j) = xs ! j) ∧
     lframe (int.blk ta dst) ta u"

lemma copy_loop:
  assumes rd: "int.rep ta dst ys" and rs: "int.rep ta src xs" and cap: "length xs ≤ unat (icap ta dst)"
  assumes D: "int.blk ta dst ∩ int.fp ta src = {}"
  shows "(whileLoop (λi s. i < isize s src)
          (λi. do {
                guard (λs. IS_VALID(MsIntVec_C) s dst);
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s dst +⇩p uint i)));
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s src +⇩p uint i)));
                modify (λs. heap_w32_update
                      (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s dst +⇩p uint i) :=
                              a (PTR_COERCE(32 signed word → 32 word) (idata s src +⇩p uint i)))) s);
                return (i + 1)
              }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ ta
         ⦃λr u. ∃i. r = Result i ∧ unat i = length xs ∧ copy_inv ta src dst xs i u⦄"
proof (rule runs_to_whileLoop_res'[where I="copy_inv ta src dst xs" and R="measure (λ(i, s). length xs - unat i)"])
  show "wf (measure (λ(i, s). length xs - unat i))" by simp
next
  show "copy_inv ta src dst xs 0 ta"
    using rs by (auto simp: copy_inv_def intro!: exI[of _ "heap_w32 ta"])
next
  fix i u assume c: "¬ i < isize u src" and inv: "copy_inv ta src dst xs i u"
  have "length xs = unat (isize u src)" using inv int.rep_len by (auto simp: copy_inv_def)
  then have "unat i = length xs" using c inv by (simp add: copy_inv_def word_less_nat_alt)
  then show "∃j. Result i = Result j ∧ unat j = length xs ∧ copy_inv ta src dst xs j u" using inv by simp
next
  fix i u assume c: "i < isize u src" and inv: "copy_inv ta src dst xs i u"
  obtain h where u: "u = heap_w32_update (λ_. h) ta" using inv by (auto simp: copy_inv_def)
  have rsu: "int.rep u src xs" using inv by (simp add: copy_inv_def)
  have il: "unat i < length xs"
    using c int.rep_len[OF rsu] by (simp add: word_less_nat_alt)
  have ic: "unat i < unat (icap ta dst)" using il cap by simp
  have vd: "IS_VALID(32 word) u (icell (idata ta dst) (unat i))"
    using int.rep_cell_valid[OF rd ic] u by simp
  have vs: "IS_VALID(32 word) u (icell (idata u src) (unat i))"
    using int.rep_cell_valid[OF rsu, of "unat i"] il int.rep_cap[OF rsu] by simp
  have val: "heap_w32 u (icell (idata u src) (unat i)) = xs ! unat i"
    using int.rep_cell_val[OF rsu il] by simp
  have i1: "unat (i + 1) = Suc (unat i)"
    using il unat_lt2p[of "isize u src"] int.rep_len[OF rsu]
    by (subst unat_add_lem[THEN iffD1]) simp_all
  let ?c = "icell (idata ta dst) (unat i)"
  let ?u' = "heap_w32_update (λh. h(?c := xs ! unat i)) u"
  have csub: "ptr_span ?c ⊆ int.blk ta dst"
    using int.rep_cell_span[OF ic] by simp
  have fr: "lframe (ptr_span ?c) u ?u'"
    by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have fpu: "int.fp u src = int.fp ta src" by (simp add: u int.fp_def int.blk_def)
  have inv': "copy_inv ta src dst xs (i + 1) ?u'"
    unfolding copy_inv_def
  proof (intro conjI)
    show "unat (i + 1) ≤ length xs" using i1 il by simp
    show "∃h. ?u' = heap_w32_update (λ_. h) ta"
      by (rule exI[of _ "(heap_w32 u)(?c := xs ! unat i)"]) (simp add: u)
    show "int.rep ?u' src xs"
      using int.rep_frame[OF rsu fr] D csub fpu by blast
    have "lframe (int.blk ta dst) ta u" using inv by (simp add: copy_inv_def)
    from lframe_trans[OF this lframe_mono[OF fr csub]] show "lframe (int.blk ta dst) ta ?u'" by simp
    show "∀j < unat (i + 1). heap_w32 ?u' (icell (idata ta dst) j) = xs ! j"
    proof (intro allI impI)
      fix j assume j: "j < unat (i + 1)"
      show "heap_w32 ?u' (icell (idata ta dst) j) = xs ! j"
      proof (cases "j = unat i")
        case True then show ?thesis by simp
      next
        case False
        then have "icell (idata ta dst) j ≠ ?c"
          using int.cell_cc_neq[OF rd, of j "unat i"] j i1 ic by auto
        then show ?thesis using inv j i1 False by (auto simp: copy_inv_def fun_upd_apply u)
      qed
    qed
  qed
  show "(do {
          guard (λs. IS_VALID(MsIntVec_C) s dst);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s dst +⇩p uint i)));
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s src +⇩p uint i)));
          modify (λs. heap_w32_update
                (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s dst +⇩p uint i) :=
                        a (PTR_COERCE(32 signed word → 32 word) (idata s src +⇩p uint i)))) s);
          return (i + 1)
        }) ∙ u ⦃λr s'. ∀b. r = Result b ⟶ copy_inv ta src dst xs b s' ∧
                ((b, s'), (i, u)) ∈ measure (λ(i, s). length xs - unat i)⦄"
    apply runs_to_vcg
    subgoal using int.rep_valid[OF rd] u by simp
    subgoal using vd u by simp
    subgoal using vs by simp
    subgoal
    proof -
      have vdu: "idata u dst = idata ta dst" by (simp add: u)
      show ?thesis
        apply (simp only: heap_w32_upd_read)
        using inv' val by (simp add: vdu)
    qed
    subgoal using i1 il by simp
    done
qed

lemma copy_done:
  assumes rd: "int.rep ta dst ys" and inv: "copy_inv ta src dst xs i u" and len: "unat i = length xs"
  assumes cap: "length xs ≤ unat (icap ta dst)" and ne: "src ≠ dst"
  assumes sd: "ptr_span dst ∩ int.fp ta src = {}"
  assumes fr0: "lframe (int.fp s dst ∪ int.blk ta dst) s ta" and fresh0: "fresh_in s (int.fp s dst) (int.blk ta dst)"
  defines "u' ≡ heap_MsIntVec_C_update (λa. a(dst := MsIntVec_C.size_C_update (λb. MsIntVec_C.size_C (a src)) (a dst))) u"
  shows "IS_VALID(MsIntVec_C) u dst ∧ int.rep u' dst xs ∧ int.rep u' src xs ∧ int.fp u' src = int.fp ta src ∧
         lframe (int.fp s dst ∪ int.blk u' dst) s u' ∧ fresh_in s (int.fp s dst) (int.blk u' dst)"
proof -
  obtain h where u: "u = heap_w32_update (λ_. h) ta" using inv by (auto simp: copy_inv_def)
  have rsu: "int.rep u src xs" using inv by (simp add: copy_inv_def)
  have szs: "unat (isize u src) = length xs" using int.rep_len[OF rsu] by simp
  have cells: "∀j < length xs. h (icell (idata ta dst) j) = xs ! j"
    using inv len u by (auto simp: copy_inv_def)
  have valid: "IS_VALID(MsIntVec_C) u dst" using int.rep_valid[OF rd] u by simp
  have rdu: "int.rep u' dst xs ∧ int.blk u' dst = int.blk ta dst ∧ int.fp u' dst = int.fp ta dst"
    by (rule int.rep_update[OF rd]) (use cap cells szs ne in ‹auto simp: u'_def u fun_upd_apply›)
  have f3: "lframe (ptr_span dst) u u'"
    unfolding u'_def by (rule lframe_heap_MsIntVec_C_upd0) (simp add: fun_upd_apply)
  have fpu: "int.fp u src = int.fp ta src" by (simp add: u int.fp_def int.blk_def)
  have rsu': "int.rep u' src xs ∧ int.fp u' src = int.fp u src"
    using int.rep_frame[OF rsu f3] sd fpu by (auto simp: Int_commute)
  have f2: "lframe (int.blk ta dst) ta u" using inv by (simp add: copy_inv_def)
  have "lframe (int.fp s dst ∪ int.blk ta dst) s u'"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr0 f2] f3]]) (auto simp: int.fp_def)
  then show ?thesis using valid rdu rsu' fpu fresh0 by simp
qed

lemma ms_vec_copy'_spec:
  assumes rs: "int.rep s src xs" and rd: "int.rep s dst ys"
  assumes dis: "src ≠ dst ⟹ int.fp s src ∩ int.fp s dst = {}"
  shows "ms_vec_copy' src dst ∙ s ⦃λr t.
     if src = dst then r = Result 1 ∧ t = s
     else (r = Result 1 ∧ int.rep t dst xs ∧ int.rep t src xs ∧ int.fp t src = int.fp s src ∧
             lframe (int.fp s dst ∪ int.blk t dst) s t ∧ fresh_in s (int.fp s dst) (int.blk t dst)) ∨
          (r = Result 0 ∧ t = s)⦄"
  unfolding ms_vec_copy'_def
  supply ms_vec_reserve'_vcg[where xs=ys, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rs])
  subgoal by (rule rd)
  subgoal premises p for _ _ ta
    using copy_after_reserve[OF rs dis[OF p(1)] p(6) p(7)] int.rep_valid by blast
  subgoal premises p for _ _ ta
  proof -
    note ar = copy_after_reserve[OF rs dis[OF p(1)] p(6) p(7)]
    have cap: "length xs ≤ unat (icap ta dst)" using p(5) int.rep_len[OF rs] by simp
    show ?thesis
      apply (rule runs_to_weaken[OF copy_loop[OF p(4) ar[THEN conjunct1] cap ar[THEN conjunct2, THEN conjunct2, THEN conjunct1]]])
      apply clarsimp
      apply runs_to_vcg
      apply (all ‹(drule (1) copy_done[OF p(4) _ _ cap p(1) ar[THEN conjunct2, THEN conjunct2, THEN conjunct2] p(6) p(7)])›)
      using ar by auto
  qed
  done

section ‹‹ms_vec_move››

text ‹‹dst› takes over ‹src›'s block (its own block is freed first); ‹src› is
  left empty and NULL.  Composed from the ‹clear› and ‹init› specifications.›
lemma ms_vec_move'_spec:
  assumes rs: "int.rep s src xs" and rd: "int.rep s dst ys"
  assumes dis: "src ≠ dst ⟹ int.fp s src ∩ int.fp s dst = {}"
  shows "ms_vec_move' src dst ∙ s ⦃λr t.
     if src = dst then t = s
     else int.rep t dst xs ∧ int.rep t src [] ∧ int.blk t src = {} ∧ int.blk t dst = int.blk s src ∧
          lframe (int.fp s src ∪ int.fp s dst) s t ∧
          (∀x ∈ int.blk s dst. ¬ fst (heap_typing t x)) ∧
          (idata s dst ≠ NULL ⟶ ghost'state_'' t (ptr_val (idata s dst)) = None)⦄"
proof (cases "src = dst")
  case True then show ?thesis by (simp add: ms_vec_move'_def)
next
  case ne: False
  have D: "int.fp s src ∩ int.fp s dst = {}" using dis[OF ne] .
  have sps: "ptr_span src ∩ ptr_span dst = {}" using D by (auto simp: int.fp_def)
  show ?thesis
    unfolding ms_vec_move'_def
    apply (simp add: ne)
    apply (rule runs_to_bind[OF runs_to_weaken[OF ms_vec_clear'_spec[OF rd, of 1]]])
    apply (simp only: simp_thms one_neq_zero if_False)
    apply (elim conjE)
    subgoal premises c for _ t1
    proof -
      have r1: "int.rep t1 src xs ∧ int.fp t1 src = int.fp s src ∧ int.blk t1 src = int.blk s src ∧
                idata t1 src = idata s src ∧ isize t1 src = isize s src ∧ icap t1 src = icap s src"
        using int.rep_frame[OF rs c(3)] D by (auto simp: Int_commute)
      let ?t2 = "heap_MsIntVec_C_update (λa. a(dst := a src)) t1"
      have v1: "IS_VALID(MsIntVec_C) t1 dst" by (rule int.rep_valid[OF c(1)])
      have v1s: "IS_VALID(MsIntVec_C) t1 src" using r1 int.rep_valid by blast
      have h2: "heap_MsIntVec_C ?t2 dst = heap_MsIntVec_C t1 src"
               "heap_MsIntVec_C ?t2 src = heap_MsIntVec_C t1 src"
        using ne by (simp_all add: fun_upd_apply)
      have blk2: "int.blk ?t2 dst = int.blk s src" using r1 h2 by (simp add: int.blk_def)
      have dsb: "ptr_span dst ∩ int.blk s src = {}" using D by (auto simp: int.fp_def)
      have r2: "int.rep ?t2 dst xs"
        using r1 v1 h2 dsb int.rep_cap[of t1 src xs] int.rep_bound[of t1 src xs] int.rep_len[of t1 src xs]
        unfolding int.rep_def int.blk_def by (auto split: if_splits)
      have f2: "lframe (ptr_span dst) t1 ?t2"
        by (rule lframe_heap_MsIntVec_C_upd0) (simp add: fun_upd_apply)
      have v2s: "IS_VALID(MsIntVec_C) ?t2 src" using v1s by simp
      show ?thesis
        apply (rule conjI)
         prefer 2 subgoal by (auto simp: default_unit_def)
        apply (intro allI impI)
        apply runs_to_vcg
        subgoal by (rule v1)
        subgoal by (rule v1s)
        apply (rule runs_to_weaken[OF ms_vec_init'_spec[OF v2s]])
        apply (elim conjE)
        subgoal premises i for _ t3
        proof -
          have fp2: "int.fp ?t2 dst = ptr_span dst ∪ int.blk s src" using blk2 by (simp add: int.fp_def)
          have A: "ptr_span src ∩ int.fp ?t2 dst = {}"
            using fp2 sps int.rep_disj[OF rs] by (auto simp: int.fp_def)
          have r3: "int.rep t3 dst xs ∧ int.blk t3 dst = int.blk ?t2 dst"
            using int.rep_frame[OF r2 i(3) A] by simp
          have fall: "lframe (int.fp s src ∪ int.fp s dst) s t3"
            by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF c(3) f2] i(3)]]) (auto simp: int.fp_def)
          have ty: "∀x ∈ int.blk s dst. ¬ fst (heap_typing t3 x)"
          proof
            fix x assume x: "x ∈ int.blk s dst"
            have "x ∉ ptr_span dst ∪ ptr_span src" using x int.rep_disj[OF rd] D by (auto simp: int.fp_def)
            then show "¬ fst (heap_typing t3 x)"
              using c(4) x lframe_typing_out[OF f2] lframe_typing_out[OF i(3)] by auto
          qed
          have gh: "idata s dst ≠ NULL ⟶ ghost'state_'' t3 (ptr_val (idata s dst)) = None"
          proof
            assume nn: "idata s dst ≠ NULL"
            have "ptr_val (idata s dst) ∉ ptr_span dst ∪ ptr_span src"
              using int.rep_data_in_blk[OF rd nn] int.rep_disj[OF rd] D by (auto simp: int.fp_def)
            then show "ghost'state_'' t3 (ptr_val (idata s dst)) = None"
              using c(5) nn f2 i(3) by (auto simp: lframe_def)
          qed
          show ?thesis using r3 blk2 i(1,2) fall ty gh ne by simp
        qed
        done
    qed
    done
qed

end
