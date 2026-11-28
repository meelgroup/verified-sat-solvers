(* SR3_DESIGN.md section 4 item 3, continued: the long-branch core sc_lcore
   of ms_simp_strengthen_clause' at the solver level, and the next blocks.
   Kept apart from Simp_Strengthen2 (about 25 min to re-check). *)
theory Simp_Strengthen4
  imports Simp_Strengthen2 Simp_PFrame
begin

section ‹‹ms_clause_strengthen'› at the solver level›

text ‹The arena struct (inside the solver struct) and the solver struct are
  outside the clause footprint, so an in-place strengthening keeps them;
  the solver state changes by ‹str_eff›.›
lemma ms_clause_strengthen'_solver:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
    and cp: "c = cpt s (sar p) (ar cs) r"
  shows "ms_clause_strengthen' c lt ∙ s ⦃λres t.
    if lit_of lt ∉ set (clits cs r) ∨ ¬ c_xtra (cl cs r) ∨ c_learnt (cl cs r)
    then res = Result 0 ∧ t = s
    else res = Result (if calc_ok (remove1 (lit_of lt) (clits cs r)) then 1 else 0) ∧
         solver_rep t p (str_eff cs r (lit_of lt)) ∧ sstep s p {} t ∧
         heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
proof -
  let ?A = "ar cs" let ?a = "sar p" let ?j = "aidx (ar cs) r"
  note ar = solver_rep_arena[OF rep]
  note cr = arena_rep_cpt_w2[OF ar wf r]
  have j: "?j < length (a_slots ?A)" by (rule aidx_props_w2(1)[OF wf r])
  have cdef: "cpt s ?a ?A r = clause_of (acell s ?a ?j)" by (simp add: cpt_def)
  obtain c0 where c0: "alloc.rep s ?a c0" using arena_rep_alloc[OF ar] by blast
  have cap: "length (a_slots ?A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s ?a))" by (rule arena_rep_cap[OF ar])
  have lbj: "lblk s ?a ?j ∩ alloc.fp s ?a = {}" using ar j by (simp add: arena_rep_def)
  have Xs: "clause_fp s (cpt s ?a ?A r) = ptr_span (clause_of (acell s ?a ?j)) ∪ lblk s ?a ?j"
    by (simp add: cdef clause_fp_def lblk_def)
  have cq: "ptr_span (clause_of (acell s ?a ?j)) ⊆ ptr_span (acell s ?a ?j)" by (rule alloc_clause_span)
  have aX: "ptr_span ?a ∩ clause_fp s (cpt s ?a ?A r) = {}"
    using alloc.rep_disj[OF c0] arena_cell_span[of ?j s ?a] cap j cq lbj by (auto simp: Xs alloc.fp_def)
  have pin: "ptr_span p ∩ (arena_fp s ?a - ptr_span ?a) = {}" by (rule solver_arena_inner[OF rep])
  have pX: "ptr_span p ∩ clause_fp s (cpt s ?a ?A r) = {}" using pin aX cr(2) by blast
  have e1: "clits cs r = c_lits (aclause ?A r)" "cl cs r = aclause ?A r" by (simp_all add: clits_def cl_def)
  show ?thesis
    unfolding cp e1
    apply (rule runs_to_weaken[OF ms_clause_strengthen'_spec'[OF cr(1)]])
    subgoal premises P for res t
    proof (cases "lit_of lt ∉ set (c_lits (aclause ?A r)) ∨ ¬ c_xtra (aclause ?A r) ∨ c_learnt (aclause ?A r)")
      case True then show ?thesis using P by simp
    next
      case False
      let ?cv = "str_cl (aclause ?A r) (lit_of lt)"
      have Q: "res = Result (if calc_ok (remove1 (lit_of lt) (c_lits (aclause ?A r))) then 1 else 0)"
        "clause_rep t (cpt s ?a ?A r) ?cv" "cl_frame s t (cpt s ?a ?A r)" using P False by simp_all
      have lf: "lframe (clause_fp s (cpt s ?a ?A r)) s t" using Q(3) by (simp add: cl_frame_def)
      have AR: "arena_rep t ?a (?A⦇a_slots := (a_slots ?A)[?j := (a_slots ?A ! ?j)⦇s_cl := ?cv⦈]⦈) ∧
                arena_fp t ?a = arena_fp s ?a"
        by (rule arena_rep_clause_change[OF ar j]) (use Q in ‹simp_all add: cdef›)
      have up: "?A⦇a_slots := (a_slots ?A)[?j := (a_slots ?A ! ?j)⦇s_cl := ?cv⦈]⦈ = aupd ?A r (λS. S⦇s_cl := ?cv⦈)"
        by (simp add: aupd_def)
      have ha: "heap_MsArena_C t ?a = heap_MsArena_C s ?a" by (rule heap_MsArena_C_lframe[OF lf aX])
      have ded: "sded p s t" by (rule sd_eq_sded[OF lframe_sd_eq[OF lf pX]])
      have R: "solver_rep t p (cs⦇ar := aupd ?A r (λS. S⦇s_cl := ?cv⦈)⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
        by (rule solver_rep_upd_arena[OF rep lf _ _ _ _ _ ded, where B="{}" and X="{}"])
           (use cr(2) AR up in ‹auto simp: sfresh_def›)
      have st: "sstep s p {} t"
        by (rule sstepI[OF lf, of p "{}"]) (use cr(2) solver_arena_fp_sfp[of s p] R in ‹auto simp: sfresh_def›)
      show ?thesis using False Q(1) R st ha by (simp add: str_eff_def)
    qed
    done
qed


section ‹The base prefix of the long branch (‹sc_lcore›)›

text ‹After the SR5 block: strict detach, strengthen, attach.›
definition sc_lrest :: "MsSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ MsClause_C ptr ⇒ (8 word, int, lifted_globals) exn_monad" where
  "sc_lrest bs reference literal clause ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_detach_clause' bs reference 1);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
                (do { ret'_Bool'2 ← ms_clause_strengthen' clause literal; return (if ret'_Bool'2 = 0 then 1 else 0) }));
     liftE (condition (λs. ret ≠ 0) (return ret)
                (do { ret'_Bool'3 ← ms_solver_attach_clause' bs reference; return (if ret'_Bool'3 = 0 then 1 else 0) }))
   }"

lemma sc_lcore_eq:
  fixes b :: "MsSolver_C ptr" and c :: "MsClause_C ptr"
  shows "sc_lcore b r lt c = do {
     guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)))));
     condition (λs. heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)))) = SCAST(32 signed → 32) (x_C lt))
       (sc_sr5 b r lt)
       skip;
     sc_lrest b r lt c }"
  unfolding sc_lcore_def sc_lrest_def by (simp add: bind_assoc)

lemma sc_lrest_spec:
  assumes rep: "solver_rep t p (sr5_eff cs r (lit_of lt))" and w: "swfB L B H R X Z cs"
    and rc: "r ∈ set (cls cs)" and rR: "r ∉ R" and l3: "3 ≤ length (clits cs r)" and r0: "tlim cs = []"
    and sm: "small L cs r" and bf: "bfree L B R cs" and c: "c = cpt t (sar p) (ar cs) r"
  shows "sc_lrest p r lt c ∙ t ⦃λres u. sstep t p {} u ∧ lc_post cs r (lit_of lt) p (aslots t (sar p)) res u⦄"
proof -
  let ?l = "lit_of lt"
  let ?a = "sr5_eff cs r ?l" let ?d = "detach_strict_eff ?a r" let ?m = "str_eff ?d r ?l"
  have w0: "swf H R X Z (cs⦇ok := False⦈)" by (rule swfB_okF[OF w])
  have rdb0: "r ∈ db_refs (cs⦇ok := False⦈)" using rc by (simp add: db_refs_def)
  have cw: "cwt_ok ?a r" using swf_cwt_ok[OF w0 rdb0 rR] by (simp add: cwt_ok_sr5 cwt_ok_okF)
  have ds: "dstrict_ok ?a r" using swf_dstrict_ok[OF w0 rdb0 rR] by (simp add: dstrict_ok_sr5 dstrict_ok_okF)
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF swfBD(6)[OF w]])
  have awa: "arena_wf' (ar ?a)" using aw by simp
  have ard: "ar ?d = ar cs" by (simp add: detach_strict_eff_def)
  have rin: "r ∈ arefs (ar cs)" using cw by (simp add: cwt_ok_def)
  have awd: "arena_wf' (ar ?d)" and rind: "r ∈ arefs (ar ?d)" using aw rin ard by simp_all
  have cld: "clits ?d r = clits cs r" "cl ?d r = cl cs r" by (simp_all add: clits_def cl_def ard)
  note SL = swfB_strengthen_long[OF w rc rR l3 r0 sm bf, of ?l]
  have sp: "attach_spre H R X Z ?m r" by (rule SL(1))
  have cwm: "cwt_ok ?m r" by (rule attach_spre_cwt[OF sp])
  have awm: "arena_wf' (ar ?m)" using sp unfolding attach_spre_def by (blast intro: SW5_arena)
  have em: "attach_eff ?m r = strl_eff cs r ?l" by (simp add: strl_eff_def)
  show ?thesis
    unfolding sc_lrest_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF detach_strict_ar ms_solver_detach_clause'_spec_w2[OF rep awa, of r 1]]])
    subgoal premises D for r1 t1
    proof -
      have h1: "heap_MsArena_C t1 (sar p) = heap_MsArena_C t (sar p)" and st1: "sstep t p {} t1"
        and R1: "solver_rep t1 p ?d" and e1: "r1 = Result 1" using D cw ds by (auto simp: det_post_def)
      have c1: "c = cpt t1 (sar p) (ar ?d) r" using c cpt_heap_eq[OF h1] ard by simp
      note S = ms_clause_strengthen'_solver[OF R1 awd rind c1, of lt]
      show ?thesis
        apply (simp add: e1)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF S])
        subgoal premises P2 for r2 t2
        proof (cases "lit_of lt ∉ set (clits ?d r) ∨ ¬ c_xtra (cl ?d r) ∨ c_learnt (cl ?d r)")
          case True
          then have e: "r2 = Result 0" "t2 = t1" using P2 by simp_all
          show ?thesis unfolding e apply runs_to_vcg using st1 R1 by (auto simp: lc_post_def)
        next
          case nt: False
          have e2: "r2 = Result (if calc_ok (remove1 (lit_of lt) (clits ?d r)) then 1 else 0)" and R2: "solver_rep t2 p ?m"
            and st2: "sstep t1 p {} t2" and h2: "heap_MsArena_C t2 (sar p) = heap_MsArena_C t1 (sar p)"
            using P2 nt by simp_all
          have st12: "sstep t p {} t2" by (rule sstep_trans[OF st1 st2])
          have lin: "lit_of lt ∈ set (clits cs r)" using nt cld by simp
          show ?thesis
          proof (cases "calc_ok (remove1 (lit_of lt) (clits ?d r))")
            case False
            show ?thesis unfolding e2 using False apply simp apply runs_to_vcg using st12 R2 by (auto simp: lc_post_def)
          next
            case True
            show ?thesis unfolding e2 using True
              apply simp
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF ms_solver_attach_clause'_spec_ar[OF R2 awm]])
              apply (clarsimp simp: att_postA_def att_post_def cwm)
              subgoal premises A for v ta
                using A(3,4) sstep_trans[OF st12 A(2)] lin h2 h1 em
                by (auto simp: lc_post_def Dead_def)
              done
          qed
        qed
        done
    qed
    done
qed

lemma sc_lcore_spec:
  assumes rep: "solver_rep s p cs" and w: "swfB L B H R X Z cs"
    and rc: "r ∈ set (cls cs)" and rR: "r ∉ R" and l3: "3 ≤ length (clits cs r)" and r0: "tlim cs = []"
    and sm: "small L cs r" and bf: "bfree L B R cs" and l0: "0 ≤ lit_of lt" "lit_var (lit_of lt) < nv cs"
    and c: "c = cpt s (sar p) (ar cs) r"
  shows "sc_lcore p r lt c ∙ s ⦃λres t. sstep s p {} t ∧ lc_post cs r (lit_of lt) p (aslots s (sar p)) res t⦄"
proof -
  let ?l = "lit_of lt"
  have w0: "swf H R X Z (cs⦇ok := False⦈)" by (rule swfB_okF[OF w])
  have rdb: "r ∈ db_refs cs" using rc by (simp add: db_refs_def)
  have rdb0: "r ∈ db_refs (cs⦇ok := False⦈)" using rc by (simp add: db_refs_def)
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF swfBD(6)[OF w]])
  have rin: "r ∈ arefs (ar cs)" by (rule SW5_clause(2)[OF swfBD(6)[OF w] rdb rR])
  have lr: "length (rsn cs) = nv cs" using swfBD(1)[OF w] by (simp add: W0_def)
  have cr: "clause_rep s c (aclause (ar cs) r)" using arena_rep_cpt_w2(1)[OF solver_rep_arena[OF rep] aw rin] c by simp
  have ln: "unat (0::64 word) < length (c_lits (aclause (ar cs) r))" using l3 unfolding clits_def cl_def by (cases "c_lits (aclause (ar cs) r)") simp_all
  note CC = clause_cells_w(2)[OF cr refl ln, of lt]
  have V: "IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))))"
    and E: "(heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)))) = SCAST(32 signed → 32) (x_C lt)) =
            (clits cs r ! 0 = ?l)"
    using CC by (simp_all add: clits_def cl_def)
  have lkv: "lk_val cs r ⟷ locked cs r" using swf_lk_val[OF w0 rdb0 rR] by (simp add: lk_val_okF locked_okF)
  show ?thesis
    unfolding sc_lcore_eq
    apply runs_to_vcg
    subgoal by (rule V)
    subgoal premises C0
    proof -
      have c0: "clits cs r ! 0 = ?l" using C0 E by simp
      show ?thesis
        apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF sc_sr5_ar sc_sr5_spec[OF rep aw lr l0]]])
        subgoal premises P for res t1
        proof -
          have h1: "heap_MsArena_C t1 (sar p) = heap_MsArena_C s (sar p)" and st1: "sstep s p {} t1"
            and sp: "sr5_post cs r ?l p res t1" using P by simp_all
          show ?thesis
          proof (cases "res = Exn 0")
            case True then show ?thesis using sp st1 by (auto simp: sr5_post_def lc_post_def)
          next
            case False
            have e: "res = Result ()" and R1: "solver_rep t1 p (sr5_eff cs r ?l)"
              using sp False c0 lkv by (auto simp: sr5_post_def sr5_eff_def)
            have c1: "c = cpt t1 (sar p) (ar cs) r" using c cpt_heap_eq[OF h1] by simp
            show ?thesis unfolding e
              apply simp
              apply (rule runs_to_weaken[OF sc_lrest_spec[OF R1 w rc rR l3 r0 sm bf c1]])
              using sstep_trans[OF st1] h1 by auto
          qed
        qed
        done
    qed
    subgoal premises C1
    proof -
      have e: "sr5_eff cs r ?l = cs" using C1 E by (simp add: sr5_eff_def)
      show ?thesis
        by (rule runs_to_weaken[OF sc_lrest_spec[OF _ w rc rR l3 r0 sm bf c]]) (simp_all add: e rep)
    qed
    done
qed


section ‹‹sc_lcore› at the simplifier level›

lemma sc_lcore_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_lcore x1 x2 x3 x4 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_lcore_def sc_sr5_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma hooks_strl[simp]: "hooks (strl_eff cs r l) = hooks cs"
proof -
  have a: "hooks (attach_eff c r) = hooks c" for c by (simp add: attach_eff_def Let_def)
  show ?thesis by (simp add: strl_eff_def a str_eff_def detach_strict_eff_def sr5_eff_def Let_def)
qed

lemma sc_lcore_simp:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and w: "swfB L B H R X Z (sb ss)"
    and rc: "r ∈ set (cls (sb ss))" and rR: "r ∉ R" and l3: "3 ≤ length (clits (sb ss) r)" and r0: "tlim (sb ss) = []"
    and sm: "small L (sb ss) r" and bf: "bfree L B R (sb ss)"
    and l0: "0 ≤ lit_of lt" "lit_var (lit_of lt) < nv (sb ss)"
    and c: "c = cpt s (sar (bp q)) (ar (sb ss)) r"
  shows "sc_lcore (bp q) r lt c ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 0 ∧ lit_of lt ∈ set (clits (sb ss) r) ∧
       sr.simp_rep t q (ss⦇sb := strl_eff (sb ss) r (lit_of lt)⦈) ∧ simp_step q s t ∧ spk q s t) ∨
      (res ≠ Result 0 ∧ sstep s (bp q) {} t ∧ (∃c. solver_rep t (bp q) c) ∧
       (res = Result 1 ∨ (res = Exn 0 ∧ Dead t (bp q)))))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have sd: "sdisj q s" by (rule sskeep_sdisj[OF k])
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF sc_lcore_sk[OF sskeep_refl[OF sd]]
                                    sc_lcore_spec[OF rb w rc rR l3 r0 sm bf l0 c]]])
    subgoal premises P for res t
    proof -
      have kt: "sskeep q s t" and st: "sstep s (bp q) {} t"
        and lp: "lc_post (sb ss) r (lit_of lt) (bp q) (aslots s (sar (bp q))) res t" using P by simp_all
      have ki: "sskeep q inz t" by (rule sskeep_trans[OF k kt])
      show ?thesis
      proof (cases "res = Result 0")
        case True
        have R: "solver_rep t (bp q) (strl_eff (sb ss) r (lit_of lt))" and lin: "lit_of lt ∈ set (clits (sb ss) r)"
          and as: "aslots t (sar (bp q)) = aslots s (sar (bp q))" using lp True by (simp_all add: lc_post_def)
        have S: "sr.simp_rep t q (ss⦇sb := strl_eff (sb ss) r (lit_of lt)⦈) ∧ simp_step q s t"
          by (rule simp_rep_sstep[OF r st R sskeep_ssded[OF kt]]) simp
        have pk: "spk q s t" using sstep_opk[OF r st] as by (simp add: spk_def bak_def)
        show ?thesis using True ki lin S pk by simp
      next
        case False
        then show ?thesis using lp ki st by (auto simp: lc_post_def Dead_def)
      qed
    qed
    done
qed


section ‹The simplifier tail of the long branch (‹sc_ltail›)›

lemma sc_ltail_ok:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and us: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and l: "lit_of lt = l" and l0: "0 ≤ l" "lit_var l < nv (sb ss)"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)" "nv (sb ss) < 2^30"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
  shows "sc_ltail q x lt (bp q) 0 ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result () ∧ simp_step q s t ∧ spk q s t ∧
       (∃HS IX. length IX ≤ nv (sb ss) ∧
          sr.simp_rep t q ((occ_remove_eff ss (lit_var l) x)⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1],
                                                            s_eheap := HS, s_eix := IX⦈))) ∨
      (res = Exn 0 ∧ simp_step q s t ∧ fstep q s t ∧ Dead t (bp q)))⦄"
proof -
  have sd: "sdisj q s" by (rule sskeep_sdisj[OF k])
  have sdv: "l sdiv 2 = int (lit_var l)" using l0(1) by (simp add: sdiv2_nonneg' lit_var_def)
  have vb: "int (lit_var l) < 2^31" using l0(2) L(3) by simp
  show ?thesis
    unfolding sc_ltail_def l fold_ints_L unfolding sdv
    apply runs_to_vcg
    subgoal by (simp add: INT_MAX_def)
    subgoal using vb by (simp add: INT_MAX_def)
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF simp_occ_remove'_sk[OF sskeep_refl[OF sd]]
                 simp_occ_remove'_spk[OF r vb]] simp_occ_remove'_spec[OF r vb]]])
    subgoal premises P for res u
    proof -
      have ku: "sskeep q s u" using P by simp
      have ki: "sskeep q inz u" by (rule sskeep_trans[OF k ku])
      have sv: "svar_ok ss (int (lit_var l))" "nat (int (lit_var l)) < length (s_occ ss)"
        using nf l0 O by (simp_all add: svar_ok_def)
      show ?thesis
      proof (cases "x ∈ set (fst (s_occ ss ! lit_var l))")
        case False
        then have e: "res = Result 0" and sf: "sfailed q ss s u" using P sv by auto
        have ru: "sr.simp_rep u q (sfail ss)" and su: "simp_step q s u" using sf by (simp_all add: sfailed_def)
        show ?thesis unfolding e
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF ki] solver_fail'_sfailed[OF ru]]])
          apply runs_to_vcg
          using su by (auto simp: sfailed_def intro: simp_step_trans SDead_Dead fstep_ss)
      next
        case True
        then have e: "res = Result 1" and ru: "sr.simp_rep u q (occ_remove_eff ss (lit_var l) x)"
          and su: "simp_step q s u" and pu: "spk q s u" using P sv by auto
        let ?s1 = "occ_remove_eff ss (lit_var l) x"
        let ?p = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)"
        have b1: "sb ?s1 = sb ss" "s_nocc ?s1 = s_nocc ss" "s_eix ?s1 = s_eix ss" "s_use_simp ?s1 = s_use_simp ss"
          "s_frozen ?s1 = s_frozen ss" "s_elim ?s1 = s_elim ss" "length (s_occ ?s1) = length (s_occ ss)"
          by (simp_all add: occ_remove_eff_def)
        have nl0: "nat l < 2 * nv (sb ss)" using l0 by (simp add: lit_var_def)
        have nl: "nat l < length (s_nocc ?s1)" using nl0 L(1) b1 by simp
        have NC: "IS_VALID(32 word) u ?p ∧ heap_w32 u ?p = word_of_int (s_nocc ss ! nat l)"
          using simp_rep_scell[OF ru l0(1), of SNocc] nl b1 by simp
        have irN: "irange (s_nocc ss)" using sr.simp_rep_ivec[OF ru, of SNocc] b1 by (simp add: irep_def)
        have NCs: "sint (heap_w32 u ?p) = s_nocc ss ! nat l" using NC irange_sint[OF irN] nl b1 by simp
        have rng: "- (2^31) ≤ s_nocc ss ! nat l ∧ s_nocc ss ! nat l < 2^31" using irN nl b1 by (simp add: irange_def)
        have vu: "IS_VALID(MsSimpSolver_C) u q" by (rule sr.simp_rep_valid[OF ru])
        show ?thesis unfolding e
          apply simp
          apply runs_to_vcg
          subgoal by (rule vu)
          subgoal using NC by simp
          subgoal
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF ki] solver_fail'_sfailed[OF ru]]])
            apply runs_to_vcg
            using su by (auto simp: sfailed_def intro: simp_step_trans SDead_Dead fstep_ss)
          subgoal by (rule vu)
          subgoal using NC by simp
          subgoal using NCs rng by (simp add: INT_MAX_def)
          subgoal using NCs rng by (simp add: INT_MAX_def)
          subgoal by (simp add: INT_MAX_def)
          subgoal using vb by (simp add: INT_MAX_def)
          subgoal premises G
          proof -
            let ?u1 = "heap_w32_update (λh. h(?p := heap_w32 u ?p - 1)) u"
            have pos: "0 < s_nocc ss ! nat l" using G NCs by simp
            note NW = simp_rep_nocc_write_so[OF ru l0(1) nl, of "heap_w32 u ?p - 1"]
            have sw: "sint (heap_w32 u ?p - 1) = s_nocc ss ! nat l - 1" using sint_minus1[of "heap_w32 u ?p"] NCs pos by simp
            define ss1 where "ss1 = ?s1⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1]⦈"
            have r1: "sr.simp_rep ?u1 q ss1" and so1: "sostep q u ?u1" using NW sw b1 unfolding ss1_def by auto
            have sd1: "sdisj q ?u1" using sskeep_sdisj[OF ku] by simp
            have sb1: "sb ss1 = sb ss" using b1 by (simp add: ss1_def)
            have L1: "length (s_nocc ss1) = 2 * nv (sb ss1)" using L(1) b1 sb1 by (simp add: ss1_def)
            have L2: "length (s_eix ss1) ≤ nv (sb ss1)" using L(2) b1 sb1 by (simp add: ss1_def)
            have L3: "nv (sb ss1) < 2^31" using L(3) sb1 by simp
            have sv1: "svar_ok ss1 (int (lit_var l))" using sv b1 sb1 by (simp add: ss1_def svar_ok_def)
            have us1: "s_use_simp ss1" using us b1 by (simp add: ss1_def)
            have su1: "simp_step q s ?u1" by (rule simp_step_trans[OF su sostep_simp_step[OF ru so1]])
            have pu1: "spk q s ?u1" by (rule spk_w32[OF pu])
            have ki1: "sskeep q inz ?u1" using ki sd1 by (auto simp: sskeep_def ssded_def)
            show ?thesis
              unfolding w32_upd_dec
              apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_simp_update_elim_heap'_sk[OF sskeep_refl[OF sd1]]
                                             ms_simp_update_elim_heap'_spk[OF r1 vb ed L1 L2 L3]] ms_simp_update_elim_heap'_spec[OF r1 sd1 vb ed L1 L2 L3]]])
              subgoal premises H for res t
              proof -
                have sk: "sskeep q inz t" using sskeep_trans[OF ki1] H by simp
                have st: "simp_step q s t" using H sv1 us1 simp_step_trans[OF su1] by auto
                obtain HS IX where lx: "length IX ≤ nv (sb ss1)" and
                  C: "(res = Result 1 ∧ sostep q ?u1 t ∧ sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)) ∨
                      (res = Result 0 ∧ sr.SDead t q)"
                  using H sv1 us1 by auto
                from C show ?thesis
                proof (elim disjE conjE)
                  assume a: "res = Result 0" "sr.SDead t q"
                  show ?thesis unfolding a(1) apply simp apply runs_to_vcg using SDead_Dead[OF a(2)] sk st a(2) by (auto simp: sr.SDead_def intro: fstep_ss)
                next
                  assume a: "res = Result 1" "sostep q ?u1 t" "sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)"
                  have pt: "spk q s t" using H a(1) spk_trans[OF pu1] by auto
                  show ?thesis unfolding a(1) apply simp apply runs_to_vcg
                    using sk st pt a(3) lx sb1 by (auto simp: ss1_def)
                qed
              qed
              done
          qed
          done
      qed
    qed
    done
qed


section ‹The long branch at the simplifier level›

lemma failed_strl[simp]: "failed (strl_eff cs r l) = failed cs" and nv_strl[simp]: "nv (strl_eff cs r l) = nv cs"
proof -
  have a: "failed (attach_eff c r) = failed c" "nv (attach_eff c r) = nv c" for c by (simp_all add: attach_eff_def Let_def)
  show "failed (strl_eff cs r l) = failed cs" "nv (strl_eff cs r l) = nv cs"
    by (simp_all add: strl_eff_def a str_eff_def detach_strict_eff_def sr5_eff_def Let_def)
qed

lemma sc_long_simp:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct" and w: "swfB L B H R X Z (sb ss)"
    and rc: "x ∈ set (cls (sb ss))" and rR: "x ∉ R" and l3: "3 ≤ length (clits (sb ss) x)" and r0: "tlim (sb ss) = []"
    and sm: "small L (sb ss) x" and bf: "bfree L B R (sb ss)"
    and l0: "0 ≤ lit_of lt" "lit_var (lit_of lt) < nv (sb ss)"
    and c: "c = cpt s (sar (bp q)) (ar (sb ss)) x"
    and us: "s_use_simp ss"
    and LL: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)" "nv (sb ss) < 2^30"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
  shows "sc_long q x lt c (bp q) ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result () ∧ lit_of lt ∈ set (clits (sb ss) x) ∧ simp_step q s t ∧ spk q s t ∧
       (∃HS IX. length IX ≤ nv (sb ss) ∧
          sr.simp_rep t q ((occ_remove_eff (ss⦇sb := strl_eff (sb ss) x (lit_of lt)⦈) (lit_var (lit_of lt)) x)
              ⦇s_nocc := (s_nocc ss)[nat (lit_of lt) := s_nocc ss ! nat (lit_of lt) - 1], s_eheap := HS, s_eix := IX⦈))) ∨
      (res = Exn 0 ∧ tyk q s t ∧ fstep q s t ∧ Dead t (bp q)))⦄"
proof -
  have nf: "¬ failed (sb ss)" using swfBD(1)[OF w] by (simp add: W0_def)
  show ?thesis
    unfolding sc_long_eq
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF sc_lcore_simp[OF r k w rc rR l3 r0 sm bf l0 c]])
    subgoal premises P for res t
    proof (cases "res = Result 0")
      case True
      have kt: "sskeep q inz t" and lin: "lit_of lt ∈ set (clits (sb ss) x)"
        and rt: "sr.simp_rep t q (ss⦇sb := strl_eff (sb ss) x (lit_of lt)⦈)" and st: "simp_step q s t" and pt: "spk q s t"
        using P True by simp_all
      show ?thesis unfolding True
        apply simp
        apply (rule runs_to_weaken[OF sc_ltail_ok[OF rt kt ed _ _ refl, where x=x]])
        using us nf l0 LL O apply simp_all
        using lin st pt simp_step_trans[OF st] spk_trans[OF pt] simp_step_tyk[OF simp_step_trans[OF st]] simp_step_fstep[OF st]
        by (auto simp: occ_remove_eff_def)
    next
      case False
      have kt: "sskeep q inz t" and st: "sstep s (bp q) {} t"
        and C: "(res = Result 1 ∧ (∃c. solver_rep t (bp q) c)) ∨ (res = Exn 0 ∧ Dead t (bp q))"
        using P False by auto
      from C show ?thesis
      proof (elim disjE conjE exE)
        fix c' assume a: "res = Result 1" "solver_rep t (bp q) c'"
        show ?thesis unfolding a(1)
          apply (simp add: sc_ltail_def)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF kt] solver_fail'_after[OF a(2) st]]])
          apply runs_to_vcg
          using tyk_ss_sstep[OF simp_step_refl] fstepI[OF r simp_step_refl] by auto
      next
        assume a: "res = Exn 0" "Dead t (bp q)"
        show ?thesis using a kt tyk_ss_sstep[OF simp_step_refl st] fstepI[OF r simp_step_refl st] by simp
      qed
    qed
    done
qed


section ‹The size-2 branch at the simplifier level›

lemma tyk_sstep:
  assumes 1: "tyk q s t" and 2: "sstep t (bp q) {} u"
  shows "tyk q s u"
  unfolding tyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  have tu: "heap_typing t a = heap_typing s a" and au: "a ∉ sfp t (bp q)" using 1 a by (auto simp: tyk_def)
  obtain B2 where b2: "sfresh t (sfp t (bp q)) B2" "lframe (sfp t (bp q) ∪ B2 ∪ {}) t u" "sfp u (bp q) ⊆ sfp t (bp q) ∪ B2"
    using 2 by (auto simp: sstep_def)
  have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
  have sf: "a ∉ stack_free (heap_typing t)"
    using a root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing s" "heap_typing t"] sp tu by (auto simp: stack_free_def)
  have aB2: "a ∉ B2" using b2(1) au a tu sf by (auto simp: sfresh_def)
  show "heap_typing u a = heap_typing s a ∧ a ∉ sfp u (bp q)"
    using lframe_typing_out[OF b2(2)] b2(3) au aB2 tu by auto
qed

lemma sref_remove: "map s_ref (a_slots (ar (remove_eff cs x))) = map s_ref (a_slots (ar cs))"
  by (simp add: map_s_ref_aupd free_slot_def)

lemma hooks_str[simp]: "hooks (str_eff cs r l) = hooks cs"
  by (simp add: str_eff_def)

lemma sc_two_simp:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct" and w: "swfB L B H R X Z (sb ss)"
    and rc: "x ∈ set (cls (sb ss))" and rR: "x ∉ R" and r0: "tlim (sb ss) = []"
    and c: "c = cpt s (sar (bp q)) (ar (sb ss)) x"
    and LL: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "sc_two q x lt c (bp q) ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result () ∧ simp_step q s t ∧ spk q s t ∧ lit_of lt ∈ set (clits (sb ss) x) ∧
       (∃ss1. (if s_use_simp ss then rml (clits (sb ss) x) (nv (sb ss)) ss ss1 else ss1 = ss) ∧
          sr.simp_rep t q (ss1⦇sb := str_eff (remove_eff (sb ss) x) x (lit_of lt)⦈) ∧
          swfB L B H (insert x R) X Z (remove_eff (sb ss) x))) ∨
      (res = Exn 0 ∧ tyk q s t ∧ fstep q s t ∧ Dead t (bp q)))⦄"
proof -
  have sd: "sdisj q s" by (rule sskeep_sdisj[OF k])
  have lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    using swfBD(3)[OF w] r0 by (auto simp: locked_def true_lit_def W2_def lv_def level_at_def dl_def in_set_conv_nth)
  have m7: "swf_m7 H R X Z (sb ss)" using w by (simp add: swfB_def)
  show ?thesis
    unfolding sc_two_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_simp_remove_clause'_spk[OF r sd ed m7 rc rR LL O]
                                   runs_to_partial_of_runs_to[OF ms_simp_remove_clause'_ss[OF r sd ed m7 rc rR LL O]]]
                                   ms_simp_remove_clause'_spec_kB[OF r k ed w rc rR lk LL O]]])
        apply assumption+
    subgoal premises P for res t
    proof -
      have ty: "tyk q s t" and kt: "sskeep q inz t" and fs: "fstep q s t" using P by simp_all
      show ?thesis
      proof (cases "res = Result 1")
        case False
        then have e: "res = Result 0" and D: "Dead t (bp q)" using P by auto
        obtain cs' where rt: "solver_rep t (bp q) cs'" using D by (auto simp: Dead_def)
        show ?thesis unfolding e
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF kt] solver_fail'_after[OF rt sstep_refl[of t "bp q" "{}"]]]])
          apply runs_to_vcg
          using tyk_sstep[OF ty] fstep_sstep[OF fs] by auto
      next
        case True
        obtain ss1 where st: "simp_step q s t" and pt: "spk q s t"
          and rm: "if s_use_simp ss then rml (clits (sb ss) x) (nv (sb ss)) ss ss1 else ss1 = ss"
          and r1: "sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈)" and w1: "swfB L B H (insert x R) X Z (remove_eff (sb ss) x)"
          using P True by auto
        let ?d = "remove_eff (sb ss) x"
        have rb: "solver_rep t (bp q) ?d" using sr.simp_rep_base[OF r1] by simp
        have aw1: "arena_wf' (ar ?d)" by (rule SW5_arena[OF swfBD(6)[OF w1]])
        have xa: "x ∈ arefs (ar (sb ss))" by (rule SW5_clause(2)[OF swfBD(6)[OF w] _ rR]) (use rc in ‹simp add: db_refs_def›)
        have xa1: "x ∈ arefs (ar ?d)" using xa sref_remove[of "sb ss" x] by (metis arefs_def set_map)
        have bk: "aslots t (sar (bp q)) = aslots s (sar (bp q))" using pt by (simp add: spk_def bak_def)
        have c1: "c = cpt t (sar (bp q)) (ar ?d) x" using c bk aidx_cong[OF sref_remove] by (simp add: cpt_def)
        have kt0: "sskeep q t t" by (rule sskeep_refl[OF sskeep_sdisj[OF kt]])
        show ?thesis unfolding True
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_clause_strengthen'_sk[OF kt0] ms_clause_strengthen'_solver[OF rb aw1 xa1 c1]]])
          subgoal premises S for r2 t2
          proof -
            have k2: "sskeep q t t2" using S by simp
            have ki2: "sskeep q inz t2" by (rule sskeep_trans[OF kt k2])
            show ?thesis
            proof (cases "lit_of lt ∉ set (clits ?d x) ∨ ¬ c_xtra (cl ?d x) ∨ c_learnt (cl ?d x)")
              case True
              then have e: "r2 = Result 0" "t2 = t" using S by simp_all
              show ?thesis unfolding e apply simp apply runs_to_vcg
                apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF kt] solver_fail'_after[OF rb sstep_refl[of t "bp q" "{}"]]]])
                apply runs_to_vcg
                using tyk_sstep[OF ty] fstep_sstep[OF fs] by auto
            next
              case nt: False
              have R2: "solver_rep t2 (bp q) (str_eff ?d x (lit_of lt))" and st2: "sstep t (bp q) {} t2"
                and h2: "heap_MsArena_C t2 (sar (bp q)) = heap_MsArena_C t (sar (bp q))"
                and e2: "r2 = Result (if calc_ok (remove1 (lit_of lt) (clits ?d x)) then 1 else 0)" using S nt by simp_all
              show ?thesis
              proof (cases "calc_ok (remove1 (lit_of lt) (clits ?d x))")
                case False
                show ?thesis unfolding e2 using False apply simp apply runs_to_vcg
                  apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF ki2] solver_fail'_after[OF R2 st2]]])
                  apply runs_to_vcg
                  using tyk_sstep[OF ty] fstep_sstep[OF fs] by auto
              next
                case True
                have S2: "sr.simp_rep t2 q ((ss1⦇sb := ?d⦈)⦇sb := str_eff ?d x (lit_of lt)⦈) ∧ simp_step q t t2"
                  by (rule simp_rep_sstep[OF r1 st2 _ sskeep_ssded[OF k2]]) (use R2 in simp_all)
                have p2: "spk q t t2" using sstep_opk[OF r1 st2] h2 by (simp add: spk_def bak_def)
                have lin: "lit_of lt ∈ set (clits (sb ss) x)" using nt by simp
                show ?thesis unfolding e2 using True apply simp apply runs_to_vcg
                  using ki2 S2 simp_step_trans[OF st] spk_trans[OF pt p2] lin rm w1 by auto
              qed
            qed
          qed
          done
      qed
    qed
    done
qed

end
