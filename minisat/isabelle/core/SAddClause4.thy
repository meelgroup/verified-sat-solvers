(* SIMP_PLAN WP4 class (c), SAddClause4: the total spec of the simp-mode
   ms_simp_add_clause (c/minisat_simp.c) without the redundancy check.

   Contents:
   - ms_solver_add_clause'_swf_ty: ms_solver_add_clause'_swf (SAddClause)
     with the typing of the out cell *accepted kept (copies of the
     normalisation loop and tail lemmas of Input2/SAddClause with that
     conjunct), lifted as simp_base_add_clause_ty.
   - sac_vloop / sac_oloop / sacc_wrap / sac_abody_spec: the validation loop,
     the occurrence loop, the stack cell *accepted and the body after it.
   - ms_simp_add_clause'_spec: the whole function for ¬ use_rcheck. A normal
     return 1 keeps simp_wf_occ H (F @ [C]) and the nocc/eix/touched lengths,
     out reports ok; return 0 is the release-only state SDead. Both are a
     joint step sastep with the caller vector (only out changes outside the
     footprints). *)
theory SAddClause4
  imports SAddClause3 Simp_Gather
begin

section ‹Typing of the out cell through ‹ms_solver_add_clause››

lemma astep_typing_out:
  assumes st: "astep s p lp X t" and xs: "xsep s p lp Y" and d: "X ∩ Y = {}"
  shows "∀y∈Y. heap_typing t y = heap_typing s y"
proof
  fix y assume y: "y ∈ Y"
  obtain B where b: "sfresh s (afp s p lp) B" "lframe (afp s p lp ∪ B ∪ X) s t"
    using st by (auto simp: astep_def)
  have "y ∉ afp s p lp" "fst (heap_typing s y)" "y ∉ stack_free (heap_typing s)" using xs y by (auto simp: xsep_def)
  then have "y ∉ B" using b(1) by (auto simp: sfresh_def)
  then have "y ∉ afp s p lp ∪ B ∪ X" using ‹y ∉ afp s p lp› d y by blast
  then show "heap_typing t y = heap_typing s y" by (rule lframe_typing_out[OF b(2)])
qed

lemma ac_vbody_typ: "ac_vbody p lp acc x j prev vp ∙ s ?⦃λ_ t. heap_typing t = heap_typing s⦄"
  unfolding ac_vbody_def ms_solver_value'_def solver_fail'_def
  by runs_to_vcg

lemma ac_nbody_spec_ty:
  assumes N: "ninv cs p lp a Cs s0 (i, j, prev) u" and lt: "unat i < length Cs" and nf: "¬ failed cs"
    and vC: "∀l∈set Cs. valid_lit (nv cs) l" and xa0: "xsep s0 p lp (ptr_span acc)" and va0: "IS_VALID(8 word) s0 acc"
  shows "ac_nbody p lp acc (i, j, prev) ∙ u ⦃λr t.
     (∀b. r = Result b ⟶ ninv cs p lp a Cs s0 b t ∧ unat (fst b) = Suc (unat i)) ∧
     (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing s0 y))⦄"
proof -
  obtain W K where jr: "jrep u p lp cs W" and ld: "ldata u lp = a" and lW: "length W = length Cs"
    and jk: "unat j = length K" and ki: "length K ≤ unat i" and tk: "take (length K) W = K"
    and dr: "drop (unat i) W = drop (unat i) Cs"
    and nm: "inp_norm (aT cs) (aF cs) (-2) [] Cs = inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs)"
    and st0: "astep s0 p lp {} u"
    using N by (auto simp: ninv_def)
  let ?x = "Cs ! unat i"
  have lt': "unat i < length W" using lt lW by simp
  have wx: "W ! unat i = ?x" using dr lt' lt by (metis Cons_nth_drop_Suc nth_Cons_0)
  note RD = jrep_cell_rd[OF jr lt']
  have xr: "?x < 2^31" using RD wx by simp
  have vx: "valid_lit (nv cs) ?x" using vC lt by simp
  have xau: "xsep u p lp (ptr_span acc)" using xsep_step[OF st0 xa0] by blast
  have vau: "IS_VALID(8 word) u acc" by (rule xsep_valid[OF st0 xa0 subset_refl va0])
  have jW: "unat j < length W" using jk ki lt' by simp
  have bnd: "length W ≤ 2^62" by (rule jrep_len_bound[OF jr])
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_inc64) (use lt' bnd in simp)
  have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_inc64) (use jW bnd in simp)
  have dC: "drop (unat i) Cs = ?x # drop (Suc (unat i)) Cs" using lt by (simp add: Cons_nth_drop_Suc)
  have nsf: "ptr_span acc ∩ stack_free (heap_typing u) = {}" using xau by (auto simp: xsep_def)
  let ?Q = "λr t. (∀b. r = Result b ⟶ ninv cs p lp a Cs s0 b t ∧ unat (fst b) = Suc (unat i)) ∧
     (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing s0 y))"
  have tyu: "∀y∈ptr_span acc. heap_typing u y = heap_typing s0 y" by (rule astep_typing_out[OF st0 xa0]) simp
  show ?thesis
    unfolding ac_nbody_def prod.case
    apply runs_to_vcg
    subgoal using RD by simp
    subgoal premises A for d vp vs
    proof -
      have al: "(vp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)" using A by simp
      note sfa = stack_alloc_facts[OF al]
      have dva: "ptr_span vp ∩ ptr_span acc = {}" using sfa(2) nsf by blast
      have lit: "sint (heap_w32 u (cell (ldata u lp) (uint i))) = ?x" using RD wx by simp
      show ?thesis
        unfolding lit One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF lbool_stack_wrapJ[OF jr al, where Y="yacc acc" and
                 R="λr t. vb_post cs p lp acc (ldata u lp) ?x j prev W r t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing u y)"]])
        subgoal premises B for s1
        proof -
          have jr1: "jrep s1 p lp cs W" and af1: "afp s1 p lp = afp u p lp" and ld1: "ldata s1 lp = ldata u lp"
            and v1: "IS_VALID(MsLbool_C) s1 vp" and xv1: "xsep s1 p lp (ptr_span vp)"
            and f1: "lframe (ptr_span vp) u s1" using B by simp_all
          have ty: "∀y∈ptr_span acc. heap_typing s1 y = heap_typing u y" using lframe_typing_out[OF f1] dva by blast
          have xa1: "xsep s1 p lp (ptr_span acc)"
            unfolding xsep_def using xau ty af1 stack_free_cong[of "heap_typing s1" _ "heap_typing u"]
            by (auto simp: xsep_def)
          have va1: "IS_VALID(8 word) s1 acc" using lframe_valid[OF f1, where p=acc] dva vau by (simp add: Int_commute)
          show ?thesis
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ac_vbody_typ ac_vbody_spec[OF jr1 nf vx xr v1 xv1 va1 xa1 dva jW]]])
            using ld1 ty by simp
        qed
        subgoal premises P for r t
        proof -
          have nv: "y ∉ ptr_span vp" if "y ∈ ptr_span acc" for y using dva that by blast
          show ?thesis
            using vb_post_frame[OF P(1)[THEN conjunct1] P(3) P(2)] P(1) lframe_typing_out[OF P(3) nv] dva
            by (auto simp: Int_commute)
        qed
        subgoal premises Q for r t
        proof -
          let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 vp t"
          have st3: "astep u p lp (yacc acc r) ?t3" and vb: "vb_post cs p lp acc (ldata u lp) ?x j prev W r ?t3"
            and ty3: "∀y∈ptr_span acc. heap_typing ?t3 y = heap_typing u y"
            using Q by simp_all
          have ld3: "ldata ?t3 lp = a" using vb ld by (simp add: vb_post_def)
          have nmx: "inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs) =
              (if aT cs ?x ∨ ?x = lit_neg prev then None
               else if ¬ aF cs ?x ∧ ?x ≠ prev then inp_norm (aT cs) (aF cs) ?x (K @ [?x]) (drop (Suc (unat i)) Cs)
               else inp_norm (aT cs) (aF cs) prev K (drop (Suc (unat i)) Cs))"
            unfolding dC by simp
          have dW: "drop (Suc (unat i)) W = drop (Suc (unat i)) Cs"
          proof -
            have "drop 1 (drop (unat i) W) = drop 1 (drop (unat i) Cs)" using dr by simp
            then show ?thesis by simp
          qed
          show ?thesis
          proof (cases "aT cs ?x ∨ ?x = lit_neg prev")
            case True
            then have r: "r = Exn 1" and j3: "jrep ?t3 p lp cs W" and h: "heap_w8 ?t3 acc = 1"
              using vb by (simp_all add: vb_post_def)
            have "astep s0 p lp (ptr_span acc) ?t3" using astep_trans[OF st0] st3 r by (simp add: yacc_def)
            then show ?thesis using r j3 h nm nmx True ty3 tyu by auto
          next
            case F: False
            show ?thesis
            proof (cases "¬ aF cs ?x ∧ ?x ≠ prev")
              case True
              then have r: "r = Result (j + 1, ?x)" and j3: "jrep ?t3 p lp cs (W[unat j := ?x])"
                using vb F by (simp_all add: vb_post_def)
              have st: "astep s0 p lp {} ?t3" using astep_trans[OF st0] st3 r by (simp add: yacc_def)
              have tk3: "take (Suc (length K)) (W[unat j := ?x]) = K @ [?x]"
                using tk jW jk by (simp add: take_Suc_conv_app_nth)
              have dr3: "drop (Suc (unat i)) (W[unat j := ?x]) = drop (Suc (unat i)) Cs"
                using dW jk ki by simp
              have N3: "ninv cs p lp a Cs s0 (i + 1, j + 1, ?x) ?t3"
                unfolding ninv_def prod.case
                by (intro exI[of _ "W[unat j := ?x]"] exI[of _ "K @ [?x]"])
                   (use j3 ld3 lW i1 lt j1 jk ki tk3 dr3 nm nmx F True st in simp)
              show ?thesis using r N3 i1 by simp
            next
              case F2: False
              then have r: "r = Result (j, prev)" and j3: "jrep ?t3 p lp cs W"
                using vb F by (simp_all add: vb_post_def)
              have st: "astep s0 p lp {} ?t3" using astep_trans[OF st0] st3 r by (simp add: yacc_def)
              have N3: "ninv cs p lp a Cs s0 (i + 1, j, prev) ?t3"
                unfolding ninv_def prod.case
                by (intro exI[of _ W] exI[of _ K])
                   (use j3 ld3 lW i1 lt jk ki tk dW nm nmx F F2 st in simp)
              show ?thesis using r N3 i1 by simp
            qed
          qed
        qed
        done
    qed
    done
qed

definition nl_res_ty :: "cst ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ int list ⇒ lifted_globals ⇒
    (8 word option, 64 word × 64 word × int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "nl_res_ty cs p lp acc Cs s0 r t ⟷
     (∀i j prev. r = Result (i, j, prev) ⟶ (∃K W. inp_norm (aT cs) (aF cs) (-2) [] Cs = Some K ∧ unat j = length K ∧
        jrep t p lp cs W ∧ ldata t lp = ldata s0 lp ∧ length W = length Cs ∧ take (length K) W = K ∧
        astep s0 p lp {} t)) ∧
     (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing s0 y))"

lemma ac_nloop_spec_ty:
  assumes jr: "jrep s0 p lp cs Cs" and nf: "¬ failed cs" and vC: "∀l∈set Cs. valid_lit (nv cs) l"
    and xa0: "xsep s0 p lp (ptr_span acc)" and va0: "IS_VALID(8 word) s0 acc"
  shows "whileLoop (λ(i, j, previous) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) (ac_nbody p lp acc) (0, 0, - 2) ∙ s0
     ⦃nl_res_ty cs p lp acc Cs s0⦄"
proof -
  define I where "I = (λ(r :: (8 word option, 64 word × 64 word × int) exception_or_result) t.
      (∀b. r = Result b ⟶ ninv cs p lp (ldata s0 lp) Cs s0 b t) ∧
      (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing s0 y)))"
  have szW: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t lp)) = length W" if "jrep t p lp c W" for t c W
    using irep_len[of t lp W] that by (simp add: jrep_def)
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ(b, t). length Cs - unat (fst b))"])
    show "wf (measure (λ(b, t). length Cs - unat (fst b)))" by simp
  next
    show "I (Result (0, 0, - 2)) s0"
    proof -
      have "ninv cs p lp (ldata s0 lp) Cs s0 (0, 0, - 2) s0"
        unfolding ninv_def prod.case by (intro exI[of _ Cs] exI[of _ "[]"]) (use jr in simp)
      then show ?thesis by (simp add: I_def)
    qed
  next
    fix e t assume "I (Exn e) t" then show "nl_res_ty cs p lp acc Cs s0 (Exn e) t" by (simp add: I_def nl_res_ty_def)
  next
    fix b t assume P: "I (Result b) t" "¬ (case b of (i, j, previous) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) t"
    obtain i j prev where b: "b = (i, j, prev)" by (cases b)
    obtain W K where jt: "jrep t p lp cs W" and ld: "ldata t lp = ldata s0 lp" and lW: "length W = length Cs"
      and il: "unat i ≤ length Cs" and jk: "unat j = length K" and tk: "take (length K) W = K"
      and nm: "inp_norm (aT cs) (aF cs) (-2) [] Cs = inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs)"
      and st: "astep s0 p lp {} t"
      using P(1) b by (auto simp: I_def ninv_def)
    have "length Cs ≤ unat i" using P(2) b szW[OF jt] lW by (simp add: word_less_nat_alt)
    then have "drop (unat i) Cs = []" by simp
    then have "inp_norm (aT cs) (aF cs) (-2) [] Cs = Some K" using nm by simp
    then show "nl_res_ty cs p lp acc Cs s0 (Result b) t"
      unfolding nl_res_ty_def using b jk jt ld lW tk st by simp blast
  next
    fix b t assume P: "I (Result b) t" "(case b of (i, j, previous) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) t"
    obtain i j prev where b: "b = (i, j, prev)" by (cases b)
    have N: "ninv cs p lp (ldata s0 lp) Cs s0 (i, j, prev) t" using P(1) b by (simp add: I_def)
    obtain W where jt: "jrep t p lp cs W" and lW: "length W = length Cs" using N by (auto simp: ninv_def)
    have lt: "unat i < length Cs" using P(2) b szW[OF jt] lW by (simp add: word_less_nat_alt)
    show "ac_nbody p lp acc b ∙ t ⦃λr u. I r u ∧ (∀b'. r = Result b' ⟶ ((b', u), (b, t)) ∈ measure (λ(b, t). length Cs - unat (fst b)))⦄"
      unfolding b
      apply (rule runs_to_weaken[OF ac_nbody_spec_ty[OF N lt nf vC xa0 va0]])
      using lt by (auto simp: I_def)
  qed
qed


lemma ac_tail_spec_s_ty:
  assumes jr: "jrep u p lp cs W" and wf: "swf H R X Z cs" and okc: "ok cs" and d0: "tlim cs = []"
    and inp: "inp_in cs C Cs" and nK: "inp_normC cs Cs = Some Ks" and jk: "unat j = length Ks"
    and kw: "length Ks ≤ length W" and tk: "take (length Ks) W = Ks"
    and xa: "xsep u p lp (ptr_span acc)" and va: "IS_VALID(8 word) u acc"
  shows "ac_tail p lp acc j ∙ u ⦃λr t. astep u p lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing u y) ∧
     ((r = Exn 1 ∧ (∃cs' W'. jrep t p lp cs' W' ∧ sinp_add H R X Z cs C cs' ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Exn 0 ∧ Dead t p))⦄"
proof -
  let ?t1 = "heap_MsIntVec_C_update (λh. h(lp := MsIntVec_C.size_C_update (λ_. j) (h lp))) u"
  note SW = jrep_size_write[OF jr, of j]
  have SW': "jrep ?t1 p lp cs Ks ∧ astep u p lp {} ?t1" using SW jk kw tk by simp
  note CS = ac_case_spec_s[OF SW'[THEN conjunct1] wf okc d0 inp nK jk]
  have st1: "astep u p lp {} ?t1" using SW' by simp
  show ?thesis
    unfolding ac_tail_fold
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF CS])
    subgoal premises P for r t2
    proof -
      have st2: "astep u p lp {} t2" using P st1 astep_trans[OF st1, of "{}" t2] by (simp add: scase_post_def)
      have xa2: "xsep t2 p lp (ptr_span acc)" using xsep_step[OF st2 xa] by blast
      have ty2: "∀y∈ptr_span acc. heap_typing t2 y = heap_typing u y" by (rule astep_typing_out[OF st2 xa]) simp
      have va2: "IS_VALID(8 word) t2 acc" by (rule xsep_valid[OF st2 xa subset_refl va])
      consider (ok) cs' W' where "r = Result ()" "jrep t2 p lp cs' W'" "sinp_add H R X Z cs C cs'"
        | (dead) "r = Exn 0" "Dead t2 p" using P by (auto simp: scase_post_def)
      then show ?thesis
      proof cases
        case ok
        have rep2: "solver_rep t2 p cs'" using ok(2) by (simp add: jrep_def)
        let ?v = "MsSolver_C.ok_C (heap_MsSolver_C t2 p)"
        let ?t3 = "heap_w8_update (λh. h(acc := ?v)) t2"
        have f3: "lframe (ptr_span acc) t2 ?t3" by (rule lframe_heap_w8_upd0) simp
        have d3: "ptr_span acc ∩ afp t2 p lp = {}" using xa2 by (auto simp: xsep_def)
        note J3 = jrep_frame[OF ok(2) f3 d3]
        have st3: "astep t2 p lp (ptr_span acc) ?t3" by (rule astep_lframe[OF f3 _ _ d3 J3[THEN conjunct1]]) (use J3 in auto)
        have st: "astep u p lp (ptr_span acc) ?t3" by (rule astep_trans[OF st2 st3])
        have okv: "(?v ≠ 0) = ok cs'" using solver_rep_scalars_heap[OF rep2] by (simp add: scalars_fields_def)
        show ?thesis
          unfolding ok(1)
          apply simp
          apply runs_to_vcg
          using va2 solver_rep_valid[OF rep2] st J3 ok(3) okv ty2 by auto
      next
        case dead
        then show ?thesis using astep_mono[OF st2, of "ptr_span acc"] ty2 by simp
      qed
    qed
    done
qed

text ‹‹ms_solver_add_clause› on a well-formed solver and a caller vector
  ‹literals› (holding ‹C›) separated from the solver; ‹*accepted› is a caller
  cell outside both.  A normal return (1) is a step ‹sinp_add H R X Z› of
  Input_Steps (not ok / satisfied / empty / unit / unit conflict / long) and
  ‹*accepted› is the resulting ‹ok›; the vector then holds some list (the
  normalised clause, except on the early accept).  Every other outcome is a
  release-only state (‹Dead›): a failed or non-root entry, a bad literal, a
  sort failure (impossible but checked), allocation failure, or a failure
  inside enqueue/propagate/attach.›
theorem ms_solver_add_clause'_swf_ty:
  assumes jr: "jrep s p lp cs C" and wf: "swf H R X Z cs"
    and xa: "xsep s p lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc"
  shows "ms_solver_add_clause' p lp acc ∙ s ⦃λr t. astep s p lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing s y) ∧
     ((r = Result 1 ∧ (∃cs' W. jrep t p lp cs' W ∧ sinp_add H R X Z cs C cs' ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have rep: "solver_rep s p cs" and ir: "irep s lp C" and ls: "lsep s p lp" using jr by (simp_all add: jrep_def)
  have SC: "(MsSolver_C.ok_C (heap_MsSolver_C s p) ≠ 0) = ok cs" "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp_all add: scalars_fields_def)
  have TLs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = length (tlim cs)"
    using irep_len[OF solver_rep_ivec[OF rep, of ITrailLim]] by simp
  show ?thesis
    unfolding ac_fold2
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
      subgoal premises F for r t
      proof -
        have a: "astep s p lp {} t" using sstep_astep[OF rep ir ls, of "{}" t] F by simp
        show ?thesis using F astep_mono[OF a, of "ptr_span acc"] astep_typing_out[OF a xa] by simp
      qed
      done
    subgoal by (rule va)
    subgoal
    proof -
      have f: "lframe (ptr_span acc) s (heap_w8_update (λh. h(acc := 0)) s)" by (rule lframe_heap_w8_upd0) simp
      have d: "ptr_span acc ∩ afp s p lp = {}" using xa by (auto simp: xsep_def)
      show ?thesis by (rule astep_lframe[OF f _ _ d jrep_frame[OF jr f d, THEN conjunct1]]) (use jrep_frame[OF jr f d] in auto)
    qed
    subgoal premises P
    proof -
      have f: "lframe (ptr_span acc) s (heap_w8_update (λh. h(acc := 0)) s)" by (rule lframe_heap_w8_upd0) simp
      have d: "ptr_span acc ∩ afp s p lp = {}" using xa by (auto simp: xsep_def)
      have nok: "¬ ok cs" using P(3) SC by simp
      show ?thesis using jrep_frame[OF jr f d] sinp_add.not_ok[where H=H and R=R and X=X and Z=Z, OF nok] nok by blast
    qed
    subgoal by (rule int.rep_valid[OF irep_rep[OF ir]])
    subgoal premises P
    proof -
      have nf: "¬ failed cs" using P(1) SC by simp
      have d0: "tlim cs = []" using P(2) TLs by (simp add: unat_eq_zero)
      have okc: "ok cs" using P(3) SC by simp
      have lenC: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)) = length C" using irep_len[OF ir] by simp
      have aok0: "aok s (ldata s lp) (unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)))"
        using irep_aok[OF ir] lenC by simp
      show ?thesis
        apply (rule runs_to_weaken[OF ac_range_spec[OF jr nf]])
        subgoal premises Q for r t
        proof (cases r rule: exr_cases)
          case (Exn e)
          then have e0: "e = 0" and dd: "Dead t p" and st: "sstep s p {} t" using Q by simp_all
          have a: "astep s p lp {} t" using sstep_astep[OF rep ir ls st] by simp
          note tyt = astep_typing_out[OF a xa]
          have "astep s p lp (ptr_span acc) t" using a by (rule astep_mono) simp
          then show ?thesis using tyt
            apply (intro conjI allI impI)
            subgoal for v by (rule Exn_Result_False[of e v]) (use Exn in simp)
            using Exn e0 dd by simp_all
        next
          case (Result i)
          then have ts: "t = s" and vC: "∀l∈set C. valid_lit (nv cs) l" using Q by simp_all
          show ?thesis
            unfolding Result ts
            apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF literal_sort'_spec[OF aok0]])
            unfolding lenC
            subgoal premises S for r1 t1
            proof -
              let ?a = "ldata s lp"
              let ?Cs = "map sint (arr t1 ?a (length C))"
              have wu: "Input.wupd ?a (length C) s t1" and ms: "mset (arr t1 ?a (length C)) = mset (arr s ?a (length C))"
                and rr: "r1 = Result 0 ∨ (r1 = Result 1 ∧ asorted (arr t1 ?a (length C)))"
                using S by (simp_all add: sort_post_def)
              note JW = jrep_wupd[OF jr wu ms]
              have jt: "jrep t1 p lp cs ?Cs" and st1: "astep s p lp {} t1" and ld1: "ldata t1 lp = ?a"
                and msC: "mset ?Cs = mset C" using JW by simp_all
              have rep1: "solver_rep t1 p cs" and ir1: "irep t1 lp ?Cs" and ls1: "lsep t1 p lp"
                using jt by (simp_all add: jrep_def)
              have xa1: "xsep t1 p lp (ptr_span acc)" using xsep_step[OF st1 xa] by blast
              have va1: "IS_VALID(8 word) t1 acc" by (rule xsep_valid[OF st1 xa subset_refl va])
              show ?thesis
              proof (cases "r1 = Result 0")
                case True
                show ?thesis
                  unfolding True
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep1, of "{}"]])
                  subgoal premises F for r u
                  proof -
                    have "astep t1 p lp {} u" using sstep_astep[OF rep1 ir1 ls1, of "{}" u] F by simp
                    then have a: "astep s p lp {} u" by (rule astep_trans[OF st1])
                    have "astep s p lp (ptr_span acc) u" by (rule astep_mono[OF a]) simp
                    then show ?thesis using F astep_typing_out[OF a xa] by simp
                  qed
                  done
              next
                case False
                then have r1: "r1 = Result 1" and srt: "asorted (arr t1 ?a (length C))" using rr by simp_all
                have setC: "set ?Cs = set C" using msC by (metis set_mset_mset)
                have inp: "inp_in cs C ?Cs" using vC msC srt by (simp add: inp_in_def asorted_def)
                have vCs: "∀l∈set ?Cs. valid_lit (nv cs) l" using vC setC by simp
                show ?thesis
                  unfolding r1
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF ac_nloop_spec_ty[OF jt nf vCs xa1 va1]])
                  subgoal premises N for r2 t2
                  proof (cases r2 rule: exr_cases)
                    case (Exn e)
                    then obtain W where e1: "e = 1" and j2: "jrep t2 p lp cs W" and nn: "inp_normC cs ?Cs = None"
                      and h2: "heap_w8 t2 acc = 1" and st2: "astep t1 p lp (ptr_span acc) t2"
                      and ty2: "∀y∈ptr_span acc. heap_typing t2 y = heap_typing t1 y"
                      using N by (auto simp: nl_res_ty_def inp_normC_def)
                    have st: "astep s p lp (ptr_span acc) t2" by (rule astep_trans[OF st1 st2])
                    show ?thesis using ty2 astep_typing_out[OF st1 xa] Exn e1 j2 h2 st sinp_add.sat[where H=H and R=R and X=X and Z=Z, OF okc inp nn] okc by auto
                  next
                    case (Result b)
                    obtain i j prev where b: "b = (i, j, prev)" by (cases b)
                    obtain Ks W where nK: "inp_normC cs ?Cs = Some Ks" and jk: "unat j = length Ks"
                      and j2: "jrep t2 p lp cs W" and lW: "length W = length ?Cs" and tk: "take (length Ks) W = Ks"
                      and st2: "astep t1 p lp {} t2"
                      using N Result b by (auto simp: nl_res_ty_def inp_normC_def)
                    have kw: "length Ks ≤ length W" using tk by (metis length_take min.absorb_iff2 min.commute)
                    have xa2: "xsep t2 p lp (ptr_span acc)" using xsep_step[OF st2 xa1] by blast
                    have va2: "IS_VALID(8 word) t2 acc" by (rule xsep_valid[OF st2 xa1 subset_refl va1])
                    have st12: "astep s p lp {} t2" by (rule astep_trans[OF st1 st2])
                    show ?thesis
                      unfolding Result b
                      apply simp
                      apply (rule runs_to_weaken[OF ac_tail_spec_s_ty[OF j2 wf okc d0 inp nK jk kw tk xa2 va2]])
                      using astep_trans[OF st12] astep_typing_out[OF st12 xa] by auto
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

text ‹‹simp_base_add_clause› (SAddClause2) with the typing of ‹*accepted›.›
lemma simp_base_add_clause_ty:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and wf: "swf H R X Z (sb ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and xa: "xsep s (bp q) lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc" and da: "ptr_span acc ∩ sr.sofp s q = {}"
  shows "ms_solver_add_clause' (bp q) lp acc ∙ s ⦃λr t. hkeep q s t ∧ sastep q lp (ptr_span acc) s t ∧
     astep s (bp q) lp (ptr_span acc) t ∧ (∀y∈ptr_span acc. heap_typing t y = heap_typing s y) ∧
     ((r = Result 1 ∧ (∃cs' W. sinp_add H R X Z (sb ss) C cs' ∧ sr.simp_rep t q (ss⦇sb := cs'⦈) ∧
         jrep t (bp q) lp cs' W ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have jr: "jrep s (bp q) lp (sb ss) C" using sr.simp_rep_base[OF r] ir ls by (simp add: jrep_def)
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF
          runs_to_partial_of_runs_to[OF ms_solver_add_clause'_swf_ty[OF jr wf xa va]]
          simp_base_add_clause[OF r sd wf ir ls dl xa va da]]]) blast
qed

ML ‹
fun short_goals ctxt st n =
  let val gs = Thm.prems_of st
  in writeln (cat_lines (map_index (fn (i, g) =>
       let val s = Protocol_Message.clean_output (Syntax.string_of_term ctxt (Logic.strip_assums_concl g))
       in string_of_int (i + 1) ^ ": " ^ (if size s > n then String.substring (s, 0, n) ^ " ..." else s) end) gs))
  end
›
ML ‹
fun short_prems ctxt st n =
  case Thm.prems_of st of [] => writeln "no goals" | g :: _ =>
  let val ps = Logic.strip_assums_hyp g
      val vs = map fst (Logic.strip_params g)
  in writeln (cat_lines (("params: " ^ commas vs) :: map_index (fn (i, p) =>
       let val s = Protocol_Message.clean_output (Syntax.string_of_term ctxt p)
       in "P" ^ string_of_int (i + 1) ^ ": " ^ (if size s > n then String.substring (s, 0, n) ^ " ..." else s) end) ps))
  end
›
method_setup sgp = ‹Scan.lift (Scan.optional Parse.nat 150) >> (fn n => fn ctxt =>
  SIMPLE_METHOD (fn st => (short_prems ctxt st n; Seq.single st)))›

method_setup sg = ‹Scan.lift (Scan.optional Parse.nat 200) >> (fn n => fn ctxt =>
  SIMPLE_METHOD (fn st => (short_goals ctxt st n; Seq.single st)))›

section ‹The loop bodies of ‹ms_simp_add_clause››

definition sac_vbody :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsSolver_C ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "sac_vbody solver literals bs i ≡ do {
     guard (λs. IS_VALID(32 word) s (cell (Input.ldata s literals) (uint i)));
     literal ← gets (λs. sint (heap_w32 s (cell (Input.ldata s literals) (uint i))));
     ret ← liftE (condition (λs. literal < 0) (return (1::int))
             (do { guard (λs. - INT_MAX - 1 ≤ literal sdiv 2); guard (λ_. literal sdiv 2 ≤ INT_MAX);
                   ret'_Bool'1 ← simp_var' solver (literal sdiv 2);
                   return (if ret'_Bool'1 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
             (do { guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s solver))) (literal sdiv 2)));
                   guard (λs. - INT_MAX - 1 ≤ literal sdiv 2); guard (λs. literal sdiv 2 ≤ INT_MAX);
                   gets (λs. if heap_w32 s (cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s solver))) (literal sdiv 2)) ≠ 0
                             then 1 else 0) }));
     unless (ret = 0) (liftE (solver_fail' bs) >>= throw);
     return (i + 1) }"

definition sac_obody :: "MsSimpSolver_C ptr ⇒ MsSolver_C ptr ⇒ MsClause_C ptr ⇒ 32 word ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "sac_obody solver bs clause reference i ≡ do {
     liftE (do { guard (λs. IS_VALID(MsClause_C) s clause);
                 guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))) (uint i))) });
     literal ← gets (λs. sint (heap_w32 s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))) (uint i))));
     liftE (do { guard (λs. - INT_MAX - 1 ≤ literal sdiv 2); guard (λs. literal sdiv 2 ≤ INT_MAX);
                 guard (λs. IS_VALID(MsSimpSolver_C) s solver) });
     var ← return (literal sdiv 2);
     occurs ← gets (λs. MsOccurrenceVec_C.data_C (occurs_C (heap_MsSimpSolver_C s solver)));
     when (literal < 0) (liftE (solver_fail' bs) >>= throw);
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     condition (λs. MsIntVec_C.size_C (n_occ_C (heap_MsSimpSolver_C s solver)) ≤ SCAST(32 signed → 64) (word_of_int literal))
       (liftE (solver_fail' bs) >>= throw) skip;
     condition (λs. MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s solver)) ≤ SCAST(32 signed → 64) (word_of_int var))
       (liftE (solver_fail' bs) >>= throw) skip;
     guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal));
     condition (λs. heap_w32 s (cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal) = 0x7FFFFFFF)
       (liftE (solver_fail' bs) >>= throw) skip;
     condition (λs. sint (n_touched_C (heap_MsSimpSolver_C s solver)) = INT_MAX)
       (liftE (solver_fail' bs) >>= throw) skip;
     guard (λs. IS_VALID(MsOccurrence_C) s (occurs +⇩p var));
     ret'_Bool'1 ← liftE (ms_cref_vec_push' (PTR(MsCRefVec_C) &(occurs +⇩p var→[''refs_C''])) reference);
     when (ret'_Bool'1 = 0) (liftE (solver_fail' bs) >>= throw);
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal));
                 guard (λs. 0 ≤ 2147483649 + sint (heap_w32 s (cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal)));
                 guard (λs. sint (heap_w32 s (cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal)) < INT_MAX) });
     modify (λs. heap_w32_update (λa. a(cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal :=
                   a (cell (MsIntVec_C.data_C (n_occ_C (heap_MsSimpSolver_C s solver))) literal) + 1)) s);
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (touched_C (heap_MsSimpSolver_C s solver))) var)) });
     modify (λs. heap_w32_update (λa. a(cell (MsIntVec_C.data_C (touched_C (heap_MsSimpSolver_C s solver))) var := 1)) s);
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. 0 ≤ 2147483649 + sint (n_touched_C (heap_MsSimpSolver_C s solver)));
                 guard (λs. sint (n_touched_C (heap_MsSimpSolver_C s solver)) < INT_MAX) });
     modify (λs. heap_MsSimpSolver_C_map solver (λ_. n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C s solver)) s);
     ret'_Bool'1 ← gets_the (ms_heap_contains' (seh solver) var);
     ret ← liftE (condition (λs. ret'_Bool'1 ≠ 0)
             (do { ret'_Bool'2 ← ms_heap_increase' (seh solver) var; return (if ret'_Bool'2 = 0 then (1::int) else 0) })
             (return 0));
     unless (ret = 0) (liftE (solver_fail' bs) >>= throw);
     liftE (do { guard (λs. IS_VALID(MsClause_C) s clause); return (i + 1) }) }"

definition sac_abody :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ MsSolver_C ptr ⇒ 64 word ⇒ 8 word ptr ⇒
    (8 word, 'a, lifted_globals) exn_monad" where
  "sac_abody solver literals out bs osz acc ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_add_clause' bs literals acc);
     when (ret'_Bool'1 = 0) (throw 0);
     guard (λs. IS_VALID(8 word) s acc);
     condition (λs. heap_w8 s acc = 0)
       (do { guard (λs. IS_VALID(8 word) s out); modify (heap_w8_update (λh. h(out := 0))); throw 1 })
       skip;
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     ret ← gets (λs. use_simplification_C (heap_MsSimpSolver_C s solver) ≠ 0);
     ret ← liftE (do { guard (λs. ret ⟶ IS_VALID(MsSolver_C) s bs);
                       gets (λs. if ret ∧ MsCRefVec_C.size_C (clauses_C (heap_MsSolver_C s bs)) = osz + 1
                                 then (1::int) else 0) });
     unless (ret = 0)
      (do {
         liftE (do { guard (λs. IS_VALID(MsSolver_C) s bs);
                     guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (clauses_C (heap_MsSolver_C s bs)) +⇩p
                                   uint (MsCRefVec_C.size_C (clauses_C (heap_MsSolver_C s bs)) - 1))) });
         reference ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (clauses_C (heap_MsSolver_C s bs)) +⇩p
                                   uint (MsCRefVec_C.size_C (clauses_C (heap_MsSolver_C s bs)) - 1)));
         clause ← gets_the (ms_arena_get_const' (sar bs) reference);
         ret ← liftE (condition (λs. clause = NULL) (return (1::int))
                  (do { ret'_Bool'1 ← ms_queue_insert' (sque solver) reference;
                        return (if ret'_Bool'1 = 0 then 1 else 0) }));
         unless (ret = 0) (liftE (solver_fail' bs) >>= throw);
         guard (λs. IS_VALID(MsClause_C) s clause);
         i ← whileLoop (λi s. i < lsize s clause) (sac_obody solver bs clause reference) 0;
         skip
       });
     guard (λs. IS_VALID(8 word) s out);
     modify (heap_w8_update (λh. h(out := 1)));
     throw 1 }"

lemmas sac_fold = ms_simp_add_clause'_def[folded sac_vbody_def sac_obody_def, folded sac_abody_def]


section ‹The validation loop (lines 187-191)›

definition lit_okS :: "sst ⇒ int ⇒ bool" where
  "lit_okS ss l ⟷ valid_lit (nv (sb ss)) l ∧ lit_var l ∉ selim ss"

lemma sac_vloop:
  assumes r: "sr.simp_rep s q ss" and ir: "irep s lp C" and ls: "lsep s (bp q) lp"
    and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
  shows "whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) (sac_vbody q lp (bp q)) 0 ∙ s
     ⦃λr t. (∀i. r = Result i ⟶ t = s ∧ (∀l∈set C. lit_okS ss l)) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ sastep q lp {} s t ∧ sr.SDead t q ∧ irep t lp C)⦄"
proof -
  have jr: "jrep s (bp q) lp (sb ss) C" using sr.simp_rep_base[OF r] ir ls by (simp add: jrep_def)
  have ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}" by (rule int_blk_not_stack[OF irep_rep[OF ir]])
  have szC: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)) = length C" using irep_len[OF ir] by simp
  have FAIL: "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ sastep q lp {} s t ∧ sr.SDead t q ∧ irep t lp C⦄"
    if "sr.simp_rep u q ssu" "sastep q lp {} s u" "irep u lp C" "int.fp u lp = int.fp s lp" "sr.ssfp u q = sr.ssfp s q" for u ssu
    apply (rule runs_to_weaken[OF solver_fail'_sastep[OF that(1,3)]])
    subgoal using dl that by simp
    subgoal by (rule int_blk_not_stack[OF irep_rep[OF that(3)]])
    using sastep_trans[OF that(2)] by fastforce
  have FAILV: "solver_fail' (bp q) ∙ u ⦃Q⦄"
    if "sr.simp_rep u q ssu" "sastep q lp {} s u" "irep u lp C" "int.fp u lp = int.fp s lp" "sr.ssfp u q = sr.ssfp s q"
      "⋀t. sastep q lp {} s t ⟹ sr.SDead t q ⟹ irep t lp C ⟹ Q (Result 0) t" for u ssu Q
    by (rule runs_to_weaken[OF FAIL[OF that(1-5)]]) (use that(6) in blast)
  have EC: "IS_VALID(32 word) s (cell (Input.ldata s (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) k) ∧
            (heap_w32 s (cell (Input.ldata s (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) k) = 0 ⟷ s_elim ss ! nat k = 0)"
    if "0 ≤ k" "nat k < length (s_elim ss)" for k
  proof -
    have k: "nat k < length (siget SElim ss)" using that(2) by simp
    note E = simp_rep_scell[OF r that(1) k]
    show ?thesis using conjunct1[OF E] conjunct2[OF conjunct2[OF E]] by simp
  qed
  have SF: "sastep q lp {} s t ∧ irep t lp C ∧ int.fp t lp = int.fp s lp ∧ sr.ssfp t q = sr.ssfp s q ∧
            sr.simp_rep t q (sfail ss)" if "sfailed q ss s t" for t
    using sastep_simp_step[OF _ ir dl ds, of t] that by (auto simp: sfailed_def)
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length C - unat i)" and
            I="λr u. (∀i. r = Result i ⟶ u = s ∧ unat i ≤ length C ∧ (∀l∈set (take (unat i) C). lit_okS ss l)) ∧
                     (∀e. r = Exn e ⟶ e = 0 ∧ sastep q lp {} s u ∧ sr.SDead u q ∧ irep u lp C)"])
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
        supply simp_var'_vcg[OF r, runs_to_vcg] FAILV[OF r sr0 ir refl refl, runs_to_vcg]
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

section ‹The occurrence loop (lines 205-217)›

lemma clause_rep_ded:
  assumes c: "clause_rep u c cv" and e: "heap_typing t = heap_typing u" "heap_w32 t = heap_w32 u"
    "heap_MsClause_C t = heap_MsClause_C u" "ghost'state_'' t = ghost'state_'' u"
  shows "clause_rep t c cv ∧ clause_fp t c = clause_fp u c"
  using c e unfolding clause_rep_def clause_fp_def
  by (simp add: int.rep_def int.blk_def lits_heap[symmetric] split: if_splits)

lemma ntouched_sfp:
  fixes q :: "MsSimpSolver_C ptr" and u :: lifted_globals
  assumes rep: "solver_rep u (bp q) cs"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C u q)) u"
  shows "sfp t (bp q) = sfp u (bp q)" "sdisj q t = sdisj q u"
proof -
  have ae: "saddr_eq (n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C u q)) (heap_MsSimpSolver_C u q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "sfp t (bp q) = sfp u (bp q)"
    using solver_rep_ded_simp[OF rep] unfolding t_def k by blast
  show "sdisj q t = sdisj q u"
    unfolding t_def k by (simp add: sdisj_def)
qed

lemma sostep_clause2:
  assumes r: "sr.simp_rep s q ss" and st: "sostep q s t"
    and c: "clause_rep s c cv" "clause_fp s c ⊆ sfp s (bp q)"
  shows "clause_rep t c cv ∧ clause_fp t c ⊆ sfp t (bp q)"
proof -
  obtain B where b: "lframe (sr.sofp s q ∪ B) s t" "B ∩ sfp t (bp q) = {}"
    and e: "sfp t (bp q) = sfp s (bp q)"
    using sostep_base[OF r st] by blast
  have "(sr.sofp s q ∪ B) ∩ clause_fp s c = {}" using sr.simp_rep_sofp_sfp[OF r] b(2) e c(2) by blast
  then show ?thesis using clause_rep_frame[OF c(1) b(1)] e c(2) by auto
qed

text ‹The loop invariant after ‹k› literals.›
definition oinv :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ 32 word ⇒ lit list ⇒ MsClause_C ptr ⇒ cval ⇒ sst ⇒ nat ⇒
    lifted_globals ⇒ bool" where
  "oinv q u0 x Ks cp cv ss0 k u ⟷ sdisj q u ∧ simp_step q u0 u ∧ clause_rep u cp cv ∧ clause_fp u cp ⊆ sfp u (bp q) ∧
     (∃N T nt HS IX. sr.simp_rep u q (ss0⦇s_occ := occ_app x (take k Ks) (s_occ ss0), s_nocc := N, s_touched := T,
                                         s_ntouched := nt, s_eheap := HS, s_eix := IX⦈) ∧
        length N = length (s_nocc ss0) ∧ length T = length (s_touched ss0) ∧ length IX = length (s_eix ss0))"

lemma sint_plus1_u: "sint (w::32 word) < 2147483647 ⟹ sint (w + 1) = sint w + 1"
  using sint_ge[of w] by (simp add: sint_word_ariths(1) signed_take_bit_int_eq_self)

lemma sac_obody_spec:
  assumes I: "oinv q u0 x Ks cp cv ss0 (unat i) u" and ilt: "unat i < length Ks" and Kc: "c_lits cv = Ks"
    and Kv: "∀l∈set Ks. valid_lit (nv (sb ss0)) l" and Kd: "distinct (map lit_var Ks)"
    and L: "length (s_nocc ss0) = 2 * nv (sb ss0)" "length (s_eix ss0) ≤ nv (sb ss0)"
      "length (s_touched ss0) = nv (sb ss0)" "length (s_occ ss0) = nv (sb ss0)" "nv (sb ss0) < 2^30"
    and ed: "elim_fn_distinct"
  shows "sac_obody q (bp q) cp x i ∙ u ⦃λr t. (∀b. r = Result b ⟶ unat b = Suc (unat i) ∧ oinv q u0 x Ks cp cv ss0 (unat b) t) ∧
                                         (∀e. r = Exn e ⟶ e = 0 ∧ simp_step q u0 t ∧ sr.SDead t q)⦄"
proof -
  obtain N T nt HS IX where sdu: "sdisj q u" and stu: "simp_step q u0 u" and cr: "clause_rep u cp cv"
    and cfp: "clause_fp u cp ⊆ sfp u (bp q)"
    and ru: "sr.simp_rep u q (ss0⦇s_occ := occ_app x (take (unat i) Ks) (s_occ ss0), s_nocc := N, s_touched := T,
                                 s_ntouched := nt, s_eheap := HS, s_eix := IX⦈)"
    and lN: "length N = length (s_nocc ss0)" and lT: "length T = length (s_touched ss0)" and lIX: "length IX = length (s_eix ss0)"
    using I unfolding oinv_def by blast
  define ssu where "ssu = ss0⦇s_occ := occ_app x (take (unat i) Ks) (s_occ ss0), s_nocc := N, s_touched := T,
                                 s_ntouched := nt, s_eheap := HS, s_eix := IX⦈"
  have ru': "sr.simp_rep u q ssu" using ru by (simp add: ssu_def)
  define l where "l = Ks ! unat i"
  define v where "v = lit_var l"
  have vl: "valid_lit (nv (sb ss0)) l" using Kv ilt by (simp add: l_def)
  have l0: "0 ≤ l" "nat l < 2 * nv (sb ss0)" "l < 2^31" "v < nv (sb ss0)"
    using vl L(5) by (auto simp: valid_lit_def lit_var_def v_def)
  have sdv: "l sdiv 2 = int v" using l0(1) by (simp add: sdiv2_nonneg lit_var_def v_def)
  note CR = clause_cell_read[OF cr, of i, unfolded Kc, OF ilt, folded l_def]
  have i1: "unat (i + 1) = Suc (unat i)"
  proof (rule unat_Suc2)
    have "unat i < unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u cp)))" using clause_cells(1)[OF cr] Kc ilt by simp
    then have "i < MsIntVec_C.size_C (literals_C (heap_MsClause_C u cp))" by (simp add: word_less_nat_alt)
    then show "i ≠ -1" using word_order.extremum[of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u cp))"] by auto
  qed
  have nl: "lit_var l ∉ lit_var ` set (take (unat i) Ks)"
  proof
    assume "lit_var l ∈ lit_var ` set (take (unat i) Ks)"
    then obtain j where j: "j < unat i" "lit_var (Ks ! j) = lit_var l" using ilt by (auto simp: in_set_conv_nth)
    have "map lit_var Ks ! j ≠ map lit_var Ks ! unat i" using Kd j(1) ilt by (simp add: distinct_conv_nth)
    then show False using j ilt by (simp add: l_def)
  qed
  have tk: "take (Suc (unat i)) Ks = take (unat i) Ks @ [l]" using ilt by (simp add: take_Suc_conv_app_nth l_def)
  have lN': "length (s_nocc ssu) = 2 * nv (sb ss0)" using lN L(1) by (simp add: ssu_def)
  have NL: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))) = 2 * nv (sb ss0)"
    using simp_rep_sivec_len[OF ru', of SNocc] lN' by simp
  have szt: "(MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q)) ≤ SCAST(32 signed → 64) (word_of_int l)) = False"
    using size_le_scast_s[OF l0(1,3), of "MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))"] NL l0(2) by simp
  note orep = sr_simp_rep_occ[OF ru']
  have OL: "osize u (socc q) = nv (sb ss0)" using occ_rep_len[OF orep] L(4) by (simp add: ssu_def)
  have v31: "int v < 2^31" using l0(4) L(5) by simp
  have szo: "(MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C u (socc q)) ≤ SCAST(32 signed → 64) (word_of_int (int v))) = False"
    using size_le_scast_s[OF _ v31, of "MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C u (socc q))"] OL l0(4) by simp
  have ocv: "IS_VALID(MsOccurrence_C) u (odata u (socc q) +⇩p int v)"
    using occ_cell_valid[OF orep, of v] occ_rep_cap[OF orep] occ_rep_len[OF orep] OL l0(4) by simp
  have nlN: "nat l < length N" using lN L(1) l0 by simp
  have irN: "irange N" using sr.simp_rep_ivec[OF ru', of SNocc] by (simp add: irep_def ssu_def)
  have NC: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) ∧
            heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) =
              word_of_int (N ! nat l)"
    using simp_rep_scell[OF ru' l0(1), of SNocc] nlN by (simp add: ssu_def)
  have FAILU: "solver_fail' (bp q) ∙ w ⦃Q⦄"
    if "sr.simp_rep w q ssw" "simp_step q u0 w" "⋀t. simp_step q u0 t ⟹ sr.SDead t q ⟹ Q (Result 0) t" for w ssw Q
    by (rule runs_to_weaken[OF solver_fail'_sfailed[OF that(1)]])
       (use that(3) simp_step_trans[OF that(2)] in ‹auto simp: sfailed_def›)
  show ?thesis
    unfolding sac_obody_def
    supply CR[THEN conjunct1, simp] CR[THEN conjunct2, THEN conjunct1, simp] sdv[simp]
      clause_rep_valid[OF cr, simp] sr.simp_rep_valid[OF ru', simp] szt[simp] szo[simp] ocv[simp]
      NC[THEN conjunct1, simp] FAILU[OF ru' stu, runs_to_vcg]
    apply runs_to_vcg
    subgoal using v31 by (simp add: INT_MAX_def)
    subgoal using v31 by (simp add: INT_MAX_def)
    apply (rule runs_to_weaken[OF occ_push_so[OF ru' sskeep_refl[OF sdu], of v x]])
    subgoal using l0(4) L(4) by (simp add: ssu_def)
    apply (elim conjE disjE)
    subgoal premises P for res t
    proof -
      define OC1 where "OC1 = (s_occ ssu)[v := (fst (s_occ ssu ! v) @ [x], snd (s_occ ssu ! v))]"
      have r1: "sr.simp_rep t q (ssu⦇s_occ := OC1⦈)" and so1: "sostep q u t" and res: "res = Result 1"
        using P by (simp_all add: OC1_def)
      define ss1 where "ss1 = ssu⦇s_occ := OC1⦈"
      have r1': "sr.simp_rep t q ss1" using r1 by (simp add: ss1_def)
      have sd1: "sdisj q t" using P sskeep_sdisj by blast
      have hc: "heap_w32 u (cell (Input.ldata u (enocc q)) l) ≠ 0x7FFFFFFF"
        and hn: "sint (n_touched_C (heap_MsSimpSolver_C u q)) ≠ INT_MAX" using P by simp_all
      have nt0: "sint (n_touched_C (heap_MsSimpSolver_C u q)) = nt"
        using sr.simp_rep_scalars_heap[OF ru'] by (simp add: simp_scalars_def ssu_def)
      have ntr: "nt < 2147483647" using hn nt0 sint_lt[of "n_touched_C (heap_MsSimpSolver_C u q)"]
        sint_ge[of "n_touched_C (heap_MsSimpSolver_C u q)"] by (simp add: INT_MAX_def)
      have nNl: "N ! nat l < 2147483647"
      proof -
        have "N ! nat l ≠ 2147483647" using hc NC by auto
        moreover have "N ! nat l < 2^31" using irN nlN by (auto simp: irange_def)
        ultimately show ?thesis by simp
      qed
      have sk1: "sskeep q u t" using P by blast
      let ?p1 = "cell (Input.ldata t (enocc q)) l"
      define t1 where "t1 = heap_w32_update (λf. f(?p1 := heap_w32 t ?p1 + 1)) t"
      have nlN1: "nat l < length (s_nocc ss1)" using nlN by (simp add: ss1_def ssu_def)
      have h1: "IS_VALID(32 word) t ?p1 ∧ heap_w32 t ?p1 = word_of_int (N ! nat l)"
        using simp_rep_scell[OF r1' l0(1), of SNocc] nlN1 by (simp add: ss1_def ssu_def)
      have sN: "sint (heap_w32 t ?p1) = N ! nat l" using h1 irange_sint[OF irN nlN] by simp
      note W1 = simp_rep_nocc_write_so[OF r1' l0(1) nlN1, of "heap_w32 t ?p1 + 1", folded t1_def]
      have sw: "sint (heap_w32 t ?p1 + 1) = N ! nat l + 1" using sint_plus1_u[of "heap_w32 t ?p1"] sN nNl by simp
      define ss2 where "ss2 = ss1⦇s_nocc := N[nat l := N ! nat l + 1]⦈"
      have r2: "sr.simp_rep t1 q ss2" and so2: "sostep q t t1"
        using W1 sw by (simp_all add: ss2_def ss1_def ssu_def)
      have vT: "nat (int v) < length (s_touched ss2)" using lT L(3) l0(4) by (simp add: ss2_def ss1_def ssu_def)
      let ?p2 = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t1 (sivp q STouched)) +⇩p int v)"
      define t2 where "t2 = heap_w32_update (λf. f(?p2 := 1)) t1"
      note W2 = simp_rep_touched_write_so[OF r2 _ vT, of 1, folded t2_def]
      define ss3 where "ss3 = ss2⦇s_touched := (s_touched ss2)[v := 1]⦈"
      have r3: "sr.simp_rep t2 q ss3" and so3: "sostep q t1 t2" and v2: "IS_VALID(32 word) t1 ?p2"
        using W2 by (simp_all add: ss3_def)
      have nt3: "s_ntouched ss3 = nt" by (simp add: ss3_def ss2_def ss1_def ssu_def)
      define t3 where "t3 = heap_MsSimpSolver_C_map q (λ_. n_touched_C_update (λa. a + 1) (heap_MsSimpSolver_C t2 q)) t2"
      note NT = ntouched_state[OF r3, unfolded nt3, OF ntr, folded t3_def]
      define ss4 where "ss4 = ss3⦇s_ntouched := nt + 1⦈"
      have r4: "sr.simp_rep t3 q ss4" using NT(1) nt3 by (simp add: ss4_def)
      have e44: "ss4⦇s_eheap := HS, s_eix := IX⦈ = ss4" by (simp add: ss4_def ss3_def ss2_def ss1_def ssu_def)
      have t2eq: "heap_w32_update ((λa. a(cell (Input.ldata t (PTR(MsIntVec_C) &(q→[''touched_C'']))) (int v) := 1)) ∘
                    (λa. a(?p1 := a ?p1 + 1))) t = t2"
        by (simp add: t2_def t1_def comp_def)
      have vt: "IS_VALID(32 word) t (cell (Input.ldata t (PTR(MsIntVec_C) &(q→[''touched_C'']))) (int v))"
        using simp_rep_scell[OF r1', of "int v" STouched] vT by (simp add: ss2_def)
      have nt2: "sint (n_touched_C (heap_MsSimpSolver_C t2 q)) = nt"
        using sr.simp_rep_scalars_heap[OF r3] nt3 by (simp add: simp_scalars_def)
      have hr4: "heap_rep t3 (seh q) (HS, IX)" using sr.simp_rep_eheap[OF r4]
        by (simp add: ss4_def ss3_def ss2_def ss1_def ssu_def)
      have cr1: "clause_rep t cp cv ∧ clause_fp t cp ⊆ sfp t (bp q)" by (rule sostep_clause2[OF ru' so1 cr cfp])
      have cr2: "clause_rep t1 cp cv ∧ clause_fp t1 cp ⊆ sfp t1 (bp q)"
        by (rule sostep_clause2[OF r1' so2 cr1[THEN conjunct1] cr1[THEN conjunct2]])
      have cr3: "clause_rep t2 cp cv ∧ clause_fp t2 cp ⊆ sfp t2 (bp q)"
        by (rule sostep_clause2[OF r2 so3 cr2[THEN conjunct1] cr2[THEN conjunct2]])
      have cr4: "clause_rep t3 cp cv ∧ clause_fp t3 cp ⊆ sfp t3 (bp q)"
        using clause_rep_ded[OF cr3[THEN conjunct1] NT(5) NT(2) NT(4) NT(6)] cr3
          ntouched_sfp(1)[OF sr.simp_rep_base[OF r3], folded t3_def] by simp
      have st3: "simp_step q u0 t3"
        using simp_step_trans[OF simp_step_trans[OF simp_step_trans[OF simp_step_trans[OF stu sostep_simp_step[OF ru' so1]]
                sostep_simp_step[OF r1' so2]] sostep_simp_step[OF r2 so3]] NT(7)] .
      have sd3: "sdisj q t3" using ntouched_sfp(2)[OF sr.simp_rep_base[OF r3], folded t3_def] sd1 by (simp add: t2_def t1_def)
      have occ: "OC1 = occ_app x (take (Suc (unat i)) Ks) (s_occ ss0)"
        unfolding OC1_def tk occ_app_snoc[OF nl] by (simp add: ssu_def v_def)
      have OIg: "oinv q u0 x Ks cp cv ss0 (Suc (unat i)) w"
        if "sdisj q w" "simp_step q u0 w" "clause_rep w cp cv" "clause_fp w cp ⊆ sfp w (bp q)"
          "sr.simp_rep w q (ss4⦇s_eheap := HS', s_eix := IX'⦈)" "length IX' = length IX" for w HS' IX'
        unfolding oinv_def using that lN lT lIX occ
        by (intro conjI exI[of _ "N[nat l := N ! nat l + 1]"] exI[of _ "T[v := 1]"] exI[of _ "nt + 1"] exI[of _ HS']
                   exI[of _ IX']) (simp_all add: ss4_def ss3_def ss2_def ss1_def ssu_def)
      show ?thesis
        unfolding res
        supply sr.simp_rep_valid[OF r1', simp] h1[THEN conjunct1, simp] sN[simp] vt[simp]
          ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
        apply simp
        apply runs_to_vcg
        apply (all ‹(simp only: t2eq t3_def[symmetric])?›)
        subgoal using irN nth_mem[OF nlN] by (fastforce simp: irange_def)
        subgoal using nNl by (simp add: INT_MAX_def)
        subgoal using nt2 sint_ge[of "n_touched_C (heap_MsSimpSolver_C t2 q)"] by simp
        subgoal using nt2 ntr by (simp add: INT_MAX_def)
        subgoal by (rule hr4)
        subgoal using v31 by simp
        subgoal premises G
        proof -
          have inH: "int v ∈ set HS" using G by (simp split: if_splits)
          have e4: "s_eheap ss4 = HS" "s_eix ss4 = IX" "length (s_nocc ss4) = 2 * nv (sb ss0)"
            using lN L(1) by (simp_all add: ss4_def ss3_def ss2_def ss1_def ssu_def)
          have n31: "nv (sb ss0) < 2^31" using L(5) by simp
          have nx: "length (s_eix ss4) ≤ nv (sb ss0)" using e4(2) lIX L(2) by simp
          show ?thesis
            apply (rule runs_to_weaken[OF ms_heap_increase'_so[OF r4 sskeep_refl[OF sd3] v31 ed n31 _ nx]])
            subgoal using e4(3) by simp
            apply (elim conjE exE)
            subgoal premises H for res t4 HS' IX'
            proof -
              have res1: "res = Result 1" using H inH e4(1) by simp
              show ?thesis
                unfolding res1
                apply simp
                apply runs_to_vcg
                subgoal using clause_rep_valid sostep_clause2[OF r4 _ cr4[THEN conjunct1] cr4[THEN conjunct2], of t4] H by blast
                subgoal by (rule i1)
                subgoal
                  unfolding i1
                  apply (rule OIg[where w=t4 and HS'=HS' and IX'=IX'])
                  subgoal using H sskeep_sdisj by blast
                  subgoal using simp_step_trans[OF st3 sostep_simp_step[OF r4]] H by blast
                  subgoal using sostep_clause2[OF r4 _ cr4[THEN conjunct1] cr4[THEN conjunct2], of t4] H by blast
                  subgoal using sostep_clause2[OF r4 _ cr4[THEN conjunct1] cr4[THEN conjunct2], of t4] H by blast
                  subgoal using H by blast
                  subgoal using H e4(2) by simp
                  done
                done
            qed
            done
        qed
        subgoal using clause_rep_valid cr1 by blast
        subgoal by (rule i1)
        subgoal
          unfolding i1
          apply (rule OIg[where w=t3 and HS'=HS and IX'=IX])
          using sd3 st3 cr4 r4 e44 by simp_all
        done
    qed
    subgoal premises P for res t
    proof -
      have "res = Result 0" "t = u" using P by simp_all
      then show ?thesis
        apply simp
        by runs_to_vcg
    qed
    done
qed

lemma sac_oloop:
  assumes I0: "oinv q u0 x Ks cp cv ss0 0 u0" and Kc: "c_lits cv = Ks"
    and Kv: "∀l∈set Ks. valid_lit (nv (sb ss0)) l" and Kd: "distinct (map lit_var Ks)"
    and L: "length (s_nocc ss0) = 2 * nv (sb ss0)" "length (s_eix ss0) ≤ nv (sb ss0)"
      "length (s_touched ss0) = nv (sb ss0)" "length (s_occ ss0) = nv (sb ss0)" "nv (sb ss0) < 2^30"
    and ed: "elim_fn_distinct"
  shows "whileLoop (λi s. i < lsize s cp) (sac_obody q (bp q) cp x) 0 ∙ u0
     ⦃λr t. (∀i. r = Result i ⟶ oinv q u0 x Ks cp cv ss0 (length Ks) t) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ simp_step q u0 t ∧ sr.SDead t q)⦄"
proof -
  have szK: "unat (lsize u cp) = length Ks" if "oinv q u0 x Ks cp cv ss0 k u" for k u
    using that clause_cells(1)[of u cp cv] Kc by (auto simp: oinv_def)
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length Ks - unat i)" and
            I="λr u. (∀i. r = Result i ⟶ unat i ≤ length Ks ∧ oinv q u0 x Ks cp cv ss0 (unat i) u) ∧
                     (∀e. r = Exn e ⟶ e = 0 ∧ simp_step q u0 u ∧ sr.SDead u q)"])
    subgoal by simp
    subgoal using I0 by simp
    subgoal for i u using szK[of "unat i" u] by (auto simp: word_less_nat_alt)
    subgoal by simp
    subgoal premises B for i u
    proof -
      have il: "oinv q u0 x Ks cp cv ss0 (unat i) u" using B(2) by simp
      have ilt: "unat i < length Ks" using B(1) szK[OF il] by (simp add: word_less_nat_alt)
      show ?thesis
        by (rule runs_to_weaken[OF sac_obody_spec[OF il ilt Kc Kv Kd L ed]]) (use ilt in auto)
    qed
    done
qed

section ‹The stack cell ‹accepted››

lemma sacc_wrap:
  assumes r: "sr.simp_rep s q ss" and ir: "irep s lp W" and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)" and sd: "sdisj q s"
    and body: "⋀s1. sr.simp_rep s1 q ss ⟹ irep s1 lp W ⟹ int.fp s1 lp = int.fp s lp ⟹ sr.ssfp s1 q = sr.ssfp s q ⟹
        root_ptr_valid (heap_typing s1) ptr ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        sdisj q s1 ⟹
        f ∙ s1 ⦃λr t. sastep q lp (ptr_span ptr ∪ Y) s1 t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃ss' W'. sr.simp_rep t q ss' ∧ irep t lp W') ∧ P r t⦄"
  shows "f ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sastep q lp Y s (heap_w8.stack_ptr_release 1 ptr t) ∧ lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t) ∧
           ptr_span ptr ∩ (sr.ssfp t q ∪ int.fp t lp) = {} ∧
           (∀ss' W'. sr.simp_rep t q ss' ⟶ irep t lp W' ⟶
              sr.simp_rep (heap_w8.stack_ptr_release 1 ptr t) q ss' ∧ irep (heap_w8.stack_ptr_release 1 ptr t) lp W') ∧
           P r t⦄"
proof -
  let ?s1 = "heap_w8.stack_ptr_acquire 1 vs ptr d s"
  let ?S = "ptr_span ptr"
  note sfa = stack_alloc_facts[OF al]
  note AQ = w8_stack_acquire[OF al, of vs]
  have fr1: "lframe ?S s ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
  have dss: "?S ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
  have dls: "?S ∩ int.fp s lp = {}" using int_blk_not_stack[OF irep_rep[OF ir]] sfa(2) by blast
  have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF r fr1 dss])
  have I1: "irep ?s1 lp W ∧ int.fp ?s1 lp = int.fp s lp" by (rule irep_frame[OF ir fr1 dls])
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  have sfs: "?S ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have tyS: "∀x∈?S. fst (d x) ∧ x ∉ stack_free d"
    using root_ptr_valid_typed[OF sfa(3)] root_valid_not_stack_free[OF sfa(3) nsb] by blast
  have sd1: "sdisj q ?s1" by (rule sskeep_sdisj[OF sk_acq_w8[OF sskeep_refl[OF sd] al]])
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF R1[THEN conjunct1] I1[THEN conjunct1] I1[THEN conjunct2] R1[THEN conjunct2] rv1 fr1 sfs sd1]])
    fix res t
    assume P0: "sastep q lp (?S ∪ Y) ?s1 t ∧ (∀x∈?S. heap_typing t x = heap_typing ?s1 x) ∧
                (∃ss' W'. sr.simp_rep t q ss' ∧ irep t lp W') ∧ P res t"
    let ?u = "heap_w8.stack_ptr_release 1 ptr t"
    obtain B where b: "sfresh ?s1 (sr.ssfp ?s1 q ∪ int.fp ?s1 lp) B"
        "lframe (sr.ssfp ?s1 q ∪ int.fp ?s1 lp ∪ B ∪ (?S ∪ Y)) ?s1 t"
        "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp ?s1 q ∪ int.fp ?s1 lp ∪ B"
      using P0 by (auto simp: sastep_def)
    obtain ss' W' where rt: "sr.simp_rep t q ss'" and it: "irep t lp W'" using P0 by blast
    have tyu: "∀x∈?S. heap_typing t x = d x" using P0 ty1 by simp
    have rvu: "root_ptr_valid (heap_typing t) ptr" by (rule root_ptr_valid_cong[OF sfa(3)]) (use tyu in simp)
    have lr: "lframe ?S t ?u" by (rule w8_stack_release_local[OF al tyu])
    have SB: "?S ∩ B = {}"
    proof -
      have "x ∉ B" if x: "x ∈ ?S" for x
      proof
        assume "x ∈ B"
        then have "x ∈ sr.ssfp ?s1 q ∪ int.fp ?s1 lp ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
          using b(1) by (auto simp: sfresh_def)
        then show False using x tyS ty1 dss dls R1 I1 by auto
      qed
      then show ?thesis by blast
    qed
    have dsu: "?S ∩ (sr.ssfp t q ∪ int.fp t lp) = {}" using b(3) SB dss dls R1 I1 by blast
    have TR: "sr.simp_rep ?u q ss'' ∧ irep ?u lp W''" if "sr.simp_rep t q ss''" "irep t lp W''" for ss'' W''
      using sr.simp_rep_frame[OF that(1) lr] irep_frame[OF that(2) lr] dsu by blast
    have eu: "sr.ssfp ?u q = sr.ssfp t q" "int.fp ?u lp = int.fp t lp"
      using sr.simp_rep_frame[OF rt lr] irep_frame[OF it lr] dsu by blast+
    have sf: "sfresh s (sr.ssfp s q ∪ int.fp s lp) (B ∪ ?S)"
      unfolding sfresh_def
    proof
      fix x assume x: "x ∈ B ∪ ?S"
      show "x ∈ sr.ssfp s q ∪ int.fp s lp ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
      proof (cases "x ∈ ?S")
        case True then show ?thesis using sfs by blast
      next
        case False
        then have xB: "x ∈ B" and ty: "heap_typing ?s1 x = heap_typing s x" using x lframe_typing_out[OF fr1] by auto
        have "x ∈ sr.ssfp ?s1 q ∪ int.fp ?s1 lp ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
          using b(1) xB by (auto simp: sfresh_def)
        then show ?thesis
        proof (elim disjE)
          assume "x ∈ sr.ssfp ?s1 q ∪ int.fp ?s1 lp" then show ?thesis using R1 I1 by simp
        next
          assume "¬ fst (heap_typing ?s1 x)" then show ?thesis using ty by simp
        next
          assume "x ∈ stack_free (heap_typing ?s1)"
          then show ?thesis using stack_free_pt[of x "heap_typing ?s1" "heap_typing s"] ty by simp
        qed
      qed
    qed
    have fr: "lframe (sr.ssfp s q ∪ int.fp s lp ∪ (B ∪ ?S) ∪ Y) s ?u"
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 b(2)] lr]]) (use R1 I1 in blast)
    have "sastep q lp Y s ?u" unfolding sastep_def using sf fr b(3) eu R1 I1 by blast
    then show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ sastep q lp Y s ?u ∧ lframe ?S t ?u ∧
           ?S ∩ (sr.ssfp t q ∪ int.fp t lp) = {} ∧
           (∀ss' W'. sr.simp_rep t q ss' ⟶ irep t lp W' ⟶ sr.simp_rep ?u q ss' ∧ irep ?u lp W') ∧ P res t"
      using rvu lr dsu TR P0 by auto
  qed
qed

section ‹The whole function›

lemma sastep_typing_out:
  assumes st: "sastep q lp X s t"
    and xs: "∀y∈Y. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and d: "X ∩ Y = {}"
  shows "∀y∈Y. heap_typing t y = heap_typing s y"
proof
  fix y assume y: "y ∈ Y"
  obtain B where b: "sfresh s (sr.ssfp s q ∪ int.fp s lp) B" "lframe (sr.ssfp s q ∪ int.fp s lp ∪ B ∪ X) s t"
    using st by (auto simp: sastep_def)
  have "y ∉ B" using b(1) xs y by (auto simp: sfresh_def)
  then have "y ∉ sr.ssfp s q ∪ int.fp s lp ∪ B ∪ X" using xs d y by blast
  then show "heap_typing t y = heap_typing s y" by (rule lframe_typing_out[OF b(2)])
qed

lemma sinp_add_tlim:
  assumes "sinp_add H R X Z cs C cs'"
  shows "tlim cs' = tlim cs"
  using assms
proof cases
  case (unit Cs l)
  then obtain c'' cr where pp: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      and e: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  then show ?thesis using spg_postD(1)[OF pp] by (simp add: prel_def enq_def)
qed (auto simp: attach_eff_def Let_def)

lemma sastep_avoid:
  assumes st: "sastep q lp X s t"
    and xs: "∀y∈Y. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
  shows "Y ∩ (sr.ssfp t q ∪ int.fp t lp) = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q ∪ int.fp s lp) B" "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B"
    using st by (auto simp: sastep_def)
  have "Y ∩ B = {}" using b(1) xs by (auto simp: sfresh_def)
  then show ?thesis using b(2) xs by blast
qed

lemma XO_step:
  assumes st: "sastep q lp X s t"
    and xs: "∀y∈Y. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and ty: "∀y∈Y. heap_typing t y = heap_typing s y"
  shows "∀y∈Y. y ∉ sr.ssfp t q ∪ int.fp t lp ∧ fst (heap_typing t y) ∧ y ∉ stack_free (heap_typing t)"
proof
  fix y assume y: "y ∈ Y"
  have "y ∉ sr.ssfp t q ∪ int.fp t lp" using sastep_avoid[OF st xs] y by blast
  moreover have "fst (heap_typing t y)" using xs ty y by simp
  moreover have "y ∉ stack_free (heap_typing t)"
    using stack_free_pt[of y "heap_typing t" "heap_typing s"] xs ty y by auto
  ultimately show "y ∉ sr.ssfp t q ∪ int.fp t lp ∧ fst (heap_typing t y) ∧ y ∉ stack_free (heap_typing t)" by blast
qed

lemma out_write_sa:
  assumes st: "sastep q lp A s u" and ru: "sr.simp_rep u q ssx" and iu: "irep u lp Wx"
    and XA: "∀y∈A. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and tyA: "∀y∈A. heap_typing u y = heap_typing s y"
    and XO: "∀y∈ptr_span out. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and tyO: "∀y∈ptr_span out. heap_typing u y = heap_typing s y"
    and ro: "root_ptr_valid (heap_typing s) (out :: 8 word ptr)"
  shows "IS_VALID(8 word) u out ∧ sastep q lp (A ∪ ptr_span out) s (heap_w8_update (λh. h(out := v)) u) ∧
         sr.simp_rep (heap_w8_update (λh. h(out := v)) u) q ssx ∧ irep (heap_w8_update (λh. h(out := v)) u) lp Wx ∧
         heap_w8 (heap_w8_update (λh. h(out := v)) u) out = v"
proof -
  note XA' = XO_step[OF st XA tyA] and XO' = XO_step[OF st XO tyO]
  have fr: "lframe (ptr_span out) u (heap_w8_update (λh. h(out := v)) u)" by (rule lframe_heap_w8_upd0) simp
  have dA: "ptr_span out ∩ (sr.ssfp u q ∪ int.fp u lp) = {}" using XO' by blast
  note L = sastep_lframe[OF ru iu fr dA]
  have rv: "root_ptr_valid (heap_typing u) out" by (rule root_ptr_valid_cong[OF ro]) (use tyO in simp)
  show ?thesis using sastep_trans[OF st conjunct1[OF L] XA'] L core.root_ptr_valid_ptr_valid[OF rv] by simp
qed

lemma simp_step_sep:
  assumes st: "simp_step q s t" and ir: "irep s lp W" and d: "int.fp s lp ∩ sr.ssfp s q = {}"
    and ds: "int.fp s lp ∩ stack_free (heap_typing s) = {}"
  shows "sastep q lp {} s t ∧ irep t lp W ∧ int.fp t lp = int.fp s lp ∧ int.fp t lp ∩ sr.ssfp t q = {} ∧
         int.fp t lp ∩ stack_free (heap_typing t) = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: simp_step_def)
  have dB: "(sr.ssfp s q ∪ B) ∩ int.fp s lp = {}"
    by (rule frame_sfresh_disj[OF b(1)]) (use d ds int.rep_typed[OF irep_rep[OF ir]] in auto)
  note S = sastep_simp_step[OF st ir d ds]
  have "int.fp t lp ∩ stack_free (heap_typing t) = {}" by (rule int_blk_not_stack[OF irep_rep]) (use S in blast)
  then show ?thesis using S b(3) dB by blast
qed

lemma sastep_ext0:
  assumes st: "sastep q lp X s t" and st2: "sastep q lp {} t u"
    and xs: "∀y∈Y. y ∉ sr.ssfp s q ∪ int.fp s lp ∧ fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and ty: "∀y∈Y. heap_typing t y = heap_typing s y" and XY: "X ⊆ Y"
  shows "sastep q lp X s u ∧ (∀y∈Y. heap_typing u y = heap_typing s y)"
proof -
  note xt = XO_step[OF st xs ty]
  have tu: "∀y∈Y. heap_typing u y = heap_typing t y" by (rule sastep_typing_out[OF st2 xt]) simp
  have "sastep q lp (X ∪ {}) s u" by (rule sastep_trans[OF st st2]) (use xt XY in blast)
  then show ?thesis using tu ty by simp
qed

text ‹The simplifier-only footprint after the base call (the part of
  ‹simp_rep_astep› that ‹simp_base_add_clause› does not export).›
lemma simp_rep_astep_sofp:
  assumes r: "sr.simp_rep s q ss" and st: "astep s (bp q) lp X t" and b: "solver_rep t (bp q) cs'"
    and dl: "int.fp s lp ∩ sr.sofp s q = {}" and dX: "X ∩ sr.sofp s q = {}" and sd: "ssded q s t"
    and hk: "coll_hook (hooks cs') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks cs') = coll_ctx (hooks (sb ss))"
  shows "sr.sofp t q = sr.sofp s q ∧ int.fp t lp ∩ sr.sofp s q = {}"
proof -
  obtain B where fresh: "sfresh s (afp s (bp q) lp) B" and fr: "lframe (afp s (bp q) lp ∪ B ∪ X) s t"
    and sub: "afp t (bp q) lp ⊆ afp s (bp q) lp ∪ B" using st by (auto simp: astep_def)
  have hk': "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q" using sr.simp_rep_ctx[OF r] hk by simp
  have dsf: "sr.sofp s q ∩ sfp s (bp q) = {}" by (rule sr.simp_rep_sofp_sfp[OF r])
  have dB: "(afp s (bp q) lp ∪ B) ∩ sr.sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use dsf dl sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in ‹auto simp: afp_def›)
  have dA: "(afp s (bp q) lp ∪ B ∪ X) ∩ sr.sofp s q = {}" using dB dX by blast
  have bd: "sfp t (bp q) ∩ sr.sofp s q = {}" using sub dB by (auto simp: afp_def)
  note k = sr.simp_rep_keep[OF r fr dA b bd sd hk']
  show ?thesis using k sub dB by (auto simp: afp_def)
qed

text ‹What the add leaves unchanged (for callers that compose several adds,
  e.g. the resolvent loop of ‹ms_simp_eliminate_var'›).›
definition sacfr :: "sst ⇒ sst ⇒ bool" where
  "sacfr ss ss' ⟷ s_ecl ss' = s_ecl ss ∧ s_elim ss' = s_elim ss ∧ s_frozen ss' = s_frozen ss ∧
     nv (sb ss') = nv (sb ss) ∧ lrn (sb ss') = lrn (sb ss) ∧ prefix (trail (sb ss)) (trail (sb ss')) ∧
     s_tmpunit ss' = s_tmpunit ss ∧
     (s_queue ss' = s_queue ss ∨ (∃r. s_queue ss' = s_queue ss @ [r] ∧ r ∉ arefs (ar (sb ss)) ∧ s_use_simp ss))"

text ‹The add only extends the trail (unit case: enqueue and propagation).›
lemma sinp_add_trail:
  assumes st: "sinp_add H R X Z cs C cs'"
  shows "prefix (trail cs) (trail cs')"
  using st
proof cases
  case (unit Cs l)
  then obtain c'' cr where pp: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      and e: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  have p2: "prefix (trail (enq cs l cref_undef)) (trail c'')" using spg_post_tframe[OF pp] by (simp add: tframe_def)
  have p1: "prefix (trail cs) (trail (enq cs l cref_undef))" by (simp add: enq_def)
  show ?thesis using e prefix_order.trans[OF p1 p2] by simp
next
  case (long Cs Ks A' r)
  then show ?thesis by (simp add: attach_eff_def inp_push_def Let_def)
qed simp_all

text ‹The occurrence lists of the variables not in the added clause ‹C›, and
  the literal multisets of all existing arena slots (live or freed), are
  unchanged by the add.›
definition sacoc :: "lit list ⇒ sst ⇒ sst ⇒ bool" where
  "sacoc C ss ss' ⟷ length (s_occ ss') = length (s_occ ss) ∧
     (∀w<length (s_occ ss). w ∉ lit_var ` set C ⟶ s_occ ss' ! w = s_occ ss ! w) ∧
     (∀r∈arefs (ar (sb ss)). r ∈ arefs (ar (sb ss')) ∧ mset (clits (sb ss') r) = mset (clits (sb ss) r))"

lemma sinp_add_aframe:
  assumes st: "sinp_add H R X Z cs C cs'"
  shows "∀r∈arefs (ar cs). r ∈ arefs (ar cs') ∧ mset (clits cs' r) = mset (clits cs r)"
  using st
proof cases
  case (unit Cs l)
  then obtain c'' cr where pp: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      and e: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  note FR = spg_post_frame_all[OF pp]
  show ?thesis using FR e by (auto simp: enq_def clits_def cl_def)
next
  case (long Cs Ks A' r)
  then show ?thesis by (auto simp: inp_alloc_ok'_def attach_eff_def Let_def clits_def cl_def)
qed simp_all

lemma sinp_add_long_sub:
  assumes st: "sinp_add H R X Z cs C cs'" and w: "swf H R X Z cs" and c: "cls cs' ≠ cls cs"
  shows "∃Ks A' r. set Ks ⊆ set C ∧ inp_alloc_ok' (ar cs) A' r Ks ∧ cs' = attach_eff (inp_push cs A' r) r"
  using st
proof cases
  case (long Cs Ks A' r)
  then show ?thesis using norm_facts_s(3)[OF swfD(1,2)[OF w] long(3,4)] by blast
next
  case (unit Cs l)
  then obtain c'' cr where "spg_post H R X Z (enq cs l cref_undef) c'' cr"
      "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    by (auto simp: unit_res_s_def)
  then have "cls cs' = cls cs" using spg_postD(5) by fastforce
  then show ?thesis using c by simp
qed (use c in simp_all)

lemma sac_abody_spec:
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
     ((res = Exn 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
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
        obtain ssd where "sr.simp_rep t1 q ssd" using dead(2) by (auto simp: sr.SDead_def)
        then show ?thesis unfolding dead(1) apply simp apply runs_to_vcg using st1' ty1 it1 dead(2) by auto
      next
        case ok
        have r1: "sr.simp_rep t1 q (ss⦇sb := cs'⦈)" by (rule ok(3))
        note OW = out_write_sa[OF st1 r1 it1 XA tyA1 XO tyO1 ro]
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
            s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
            (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                              length (s_touched ss') = nv (sb ss')) ∧ (heap_w8 t out ≠ 0 ⟷ ok (sb ss'))"
          if "sr.simp_rep t q (ss⦇sb := cs'⦈)" "cls cs' = cls (sb ss) ∨ ¬ s_use_simp ss"
            "heap_w8 t out ≠ 0 ⟷ ok cs'" for t
          using that WF1[OF that(2)] tl nvE lrnE LN sinp_add_aframe[OF ok(2)] sinp_add_trail[OF ok(2)]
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
            using OW0 ty1 va1 POST[of "heap_w8_update (λh. h(out := 0)) t1"] cl False by auto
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
                solver_rep_valid[OF sr.simp_rep_base[OF r1]] by auto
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
                      show ?thesis using Exn e0 SD0[of t3 W1] SP3 dd by simp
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
                      have WF3: "simp_wf_occ H (F @ [C]) R X Z ?ssF" using simp_wf_occ_scratch[OF WFL, of IX HS nt T N] by simp
                      have OC: "sacoc C ss ?ssF"
                        using sinp_add_aframe[OF ok(2)] KC occ_app_nth[of _ "s_occ ss" rr Ks] unfolding ss0_def sacoc_def
                        by auto
                      have F3: "tlim (sb ?ssF) = [] ∧ s_use_rcheck ?ssF = s_use_rcheck ss ∧ sacfr ss ?ssF ∧ sacoc C ss ?ssF ∧ s_use_simp ?ssF = s_use_simp ss ∧
                                (s_use_simp ?ssF ⟶ length (s_nocc ?ssF) = 2 * nv (sb ?ssF) ∧ length (s_eix ?ssF) ≤ nv (sb ?ssF) ∧
                                                  length (s_touched ?ssF) = nv (sb ?ssF)) ∧ ok (sb ?ssF)"
                        using tl lN lT lX L1 L2 L3 True nvE lrnE OC sinp_add_trail[OF ok(2)] rrN occ1 unfolding ss0_def by (simp add: sacfr_def)
                      show ?thesis
                        unfolding Result
                        apply simp
                        apply runs_to_vcg
                        subgoal using OW3 by blast
                        using OW3 WF3 F3 tyA3 tyO3 by auto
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
                    apply (rule runs_to_weaken[OF solver_fail'_sastep[OF rt2, of lp W1]])
                    subgoal using SP by blast
                    subgoal using SP by blast
                    subgoal using SP by blast
                    subgoal premises F for r t3
                    proof -
                      have "sastep q lp {} t1 t3" using sastep_trans[OF conjunct1[OF SP], of "{}" t3] F by simp
                      then show ?thesis using SD0[of t3 W1] F by simp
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

theorem ms_simp_add_clause'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "simp_wf_occ H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and LN: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                             length (s_touched ss) = nv (sb ss)"
    and ro: "root_ptr_valid (heap_typing s) out" and od: "ptr_span out ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "ms_simp_add_clause' q lp out ∙ s ⦃λres t. sastep q lp (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧ (∃W. irep t lp W) ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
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
    apply (rule runs_to_weaken[OF sac_vloop[OF r ir ls dl']])
    subgoal premises V for res t
    proof (cases res rule: exr_cases)
      case (Exn e)
      then have e0: "e = 0" and st: "sastep q lp {} s t" and dd: "sr.SDead t q" and it: "irep t lp C" using V by simp_all
      have "∀y∈ptr_span out. heap_typing t y = heap_typing s y"
        by (rule sastep_typing_out[OF st]) (use XO in simp_all)
      then show ?thesis using Exn e0 st dd it sastep_mono[OF st, of "ptr_span out"] by auto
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
                     P="λr t. (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧
                        (∃ss' W'. sr.simp_rep t q ss' ∧ irep t lp W') ∧
                        ((r = Exn 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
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
              show ?thesis
                by (rule runs_to_weaken[OF sac_abody_spec[OF B(1) B(8) ed w d0 lent lel B(2) dl1 vC LN XA1 XO1 B(5) ro1 dao osz]])
                   (use tyo in auto)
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
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 u out ≠ 0 ⟷ ok (sb ss')))) ∨ (res = Exn 0 ∧ sr.SDead u q)"
                and rv: "∀i<Suc 0. root_ptr_valid (heap_typing u) (ptr +⇩p int i)"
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
              have sdv: "sr.SDead ?v q" if "sr.SDead u q" using sr.SDead_frame[OF that lr] dsu by blast
              have R1: "∃ss'. sr.simp_rep ?v q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 ?v out ≠ 0 ⟷ ok (sb ss'))"
                if "∃ss'. sr.simp_rep u q ss' ∧ simp_wf_occ H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
                          s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
                          (s_use_simp ss' ⟶ length (s_nocc ss') = 2 * nv (sb ss') ∧ length (s_eix ss') ≤ nv (sb ss') ∧
                                            length (s_touched ss') = nv (sb ss')) ∧
                          (heap_w8 u out ≠ 0 ⟷ ok (sb ss'))"
                apply (rule exE[OF that])
                subgoal for ss'
                  apply (rule exI[of _ ss'])
                  using TR[rule_format, OF _ ix, of ss'] hv by simp
                done
              show ?thesis using rv st tyv iv D R1 sdv by auto
            qed
            done
        qed
        done
    qed
    done
qed

end
