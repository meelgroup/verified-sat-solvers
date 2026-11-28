(* SR3_DESIGN.md section 4 item 3, steps a-d: the unit case, the top-level
   assembly of ms_simp_strengthen_clause' and the str_hyp bridge
   (Simp_Subsume). Imports Simp_Strengthen4 (the branch specs) and
   Simp_Subsume (the interface). *)
theory Simp_Strengthen5
  imports Simp_Strengthen4 Simp_StrLogic
begin

section ‹‹ms_solver_enqueue'› under ‹arena_wf'››

text ‹Copy of ‹ms_solver_enqueue'_spec› (Assign2.thy) with the relaxed arena
  invariant of the simp phase (‹ms_solver_unchecked_enqueue'_spec_w2›).›
lemma ms_solver_enqueue'_spec_w2:
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs" and ll: "length (lvl cs) = nv cs"
    and aw: "arena_wf' (ar cs)" and d: "dl cs < 2^31"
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
          note ue = ms_solver_unchecked_enqueue'_spec_w2[OF r2 lr ll aw d, of l r]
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

section ‹Propagation under ‹swfB› with the typing of the conflict cell›

text ‹Copy of ‹ms_solver_propagate'_swfE› (SPropagateE) with the typing of
  the conflict cell kept (‹pg_fin_typ›, as ‹ms_solver_propagate'_swf_ty0›).›
lemma ms_solver_propagate'_swfE_ty:
  assumes rep: "solver_rep s p cs" and wf: "swf_m7 H R X Z cs" and wi: "wl_invE ex (qh cs) (SD R cs)" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ SPropagateE.spg_post ex H R X Z cs cs' (heap_w32 t cf))) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c0 = "clean_all_eff cs"
  note EN = SPropagateE.SPO_entry[OF wf okc wi]
  have po0: "SPropagateE.SPO ex H R X Z ?c0" by (rule EN(1))
  have pr0: "sprel2 R cs ?c0" by (rule EN(2))
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[of R X Z]) (use wf in ‹simp add: swf_m7_def›)
  have nf: "¬ failed cs" using wf by (simp add: swf_m7_def W0_def)
  show ?thesis
    unfolding pg_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_spec_w2[OF rep aw]])
    subgoal premises H for r t0
    proof -
      have r1: "r = Result 1" and rt0: "solver_rep t0 p ?c0" and st0: "sstep s p {} t0" using H nf EN(3) by simp_all
      note OUT = SPropagateE.pg_outer_spec_s[OF rt0 refl po0 pr0]
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule solver_rep_valid[OF rt0])
        apply (rule runs_to_weaken[OF OUT])
        apply (rule conjI)
         prefer 2
        subgoal for r t
          using sstep_trans[OF st0, of "{}" t] sstep_mono[of s p "{}" t "ptr_span cf"]
            BCP3.sstep_typing_out[of s p "{}" t "ptr_span cf"] loc by auto
        apply (intro allI impI)
        subgoal premises Q for r t v
        proof -
          obtain cfl np where v: "v = (cfl, np)" by (cases v)
          have st: "sstep s p {} t" by (rule sstep_trans[OF st0]) (use Q in simp)
          have tyt: "∀x∈ptr_span cf. heap_typing t x = heap_typing s x"
            by (rule BCP3.sstep_typing_out[OF st loc]) simp
          obtain c where rt: "solver_rep t p c" and prc: "sprel2 R cs c"
            and md: "(cfl = 0xFFFFFFFF ∧ SPropagateE.SPO ex H R X Z c ∧ qh c = length (trail c)) ∨ (∃qc. SPropagateE.SCM ex H R X Z c cfl qc)"
            using Q v by blast
          note CF2 = pg_cf_step[OF st loc vc]
          have pp: "pfin_ok np c ⟹ SPropagateE.spg_post ex H R X Z cs (pctr np c) cfl"
            unfolding SPropagateE.spg_post_def by (intro exI[of _ c] exI[of _ np]) (use prc md in ‹simp add: cref_undef_def›)
          show ?thesis
            unfolding v prod.case
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF pg_fin_typ
                      pg_fin_spec[OF rt CF2[THEN conjunct2] CF2[THEN conjunct1]]]])
            subgoal for r' t'
              using sstep_trans[OF st, of "ptr_span cf" t'] pp tyt by (cases "pfin_ok np c") auto
            done
        qed
        done
    qed
    done
qed

text ‹Copy of ‹ms_solver_propagate'_swfB› (SPropagateE) with the typing of the
  conflict cell kept.›
theorem ms_solver_propagate'_swfB_ty:
  assumes rep: "solver_rep s p cs" and wf: "swfB L B H R X Z cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ SPropagateE.spg_post (exB L B R cs) H R X Z cs cs' (heap_w32 t cf) ∧
         (heap_w32 t cf = cref_undef ⟶ swfB L B H R X Z cs' ∧ qh cs' = length (trail cs')) ∧
         (heap_w32 t cf ≠ cref_undef ⟶ swf_m7 H R X Z cs'))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have m7: "swf_m7 H R X Z cs" and wB: "wl_invB L B (qh cs) (SD R cs)"
    using wf okc by (simp_all add: swfB_def W7B_def)
  have wi: "wl_invE (exB L B R cs) (qh cs) (SD R cs)"
    using wl_invB_wl_invE[OF wB] by simp
  have post: "swfB L B H R X Z cs' ∧ qh cs' = length (trail cs')"
    if sp: "SPropagateE.spg_post (exB L B R cs) H R X Z cs cs' cr" and u: "cr = cref_undef" for cs' cr
  proof -
    note S = SPropagateE.spg_post_swf(1)[OF sp u]
    note F = SPropagateE.spg_post_frame[OF sp]
    have cl: "cls cs' = cls cs" by (rule SPropagateE.spg_postD(5)[OF sp])
    have pf: "prefix (trail cs) (trail cs')" using SPropagateE.spg_post_tframe[OF sp] by (simp add: tframe_def)
    have ar: "∀r∈db_refs (SD R cs'). r ∈ arefs (ar cs)"
    proof
      fix r assume "r ∈ db_refs (SD R cs')"
      moreover have "SW5 R X Z cs'" using S by (simp add: swf_m7_def)
      ultimately have "r ∈ arefs (ar cs')" using sW5_arefs SW5_W5v by blast
      then show "r ∈ arefs (ar cs)" using F(2) by simp
    qed
    have ms: "∀r∈arefs (ar cs). mset (clits cs' r) = mset (clits cs r)" using F(4) by blast
    have "wl_invB L B (qh cs') (SD R cs')"
      by (rule wl_invE_wl_invB[OF _ cl pf ar ms]) (use S in blast)
    then show ?thesis using S by (simp add: swfB_def W7B_def)
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_propagate'_swfE_ty[OF rep m7 wi okc loc vc]])
    using post SPropagateE.spg_post_swf(2) by blast
qed

section ‹Root propagation after the unit enqueue (‹sc_prop›)›

definition sc_pbody :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ 32 word ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "sc_pbody bs out cf ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_propagate' bs cf);
     when (ret'_Bool'1 = 0) (throw 0);
     liftE (do {
         x ← guard (λs. IS_VALID(32 word) s cf);
         guard (λs. IS_VALID(8 word) s out);
         modify (λs. heap_w8_update (λh. h(out := if heap_w32 s cf = 0xFFFFFFFF then 1 else 0)) s)
       })
   }"

lemma sc_prop_fold: "sc_prop bs out = heap_w32.guard_with_fresh_stack_ptr 1 (λt. UNIV) (sc_pbody bs out)"
  unfolding sc_prop_def sc_pbody_def by (rule refl)

definition sc_ppost :: "int ⇒ nat ⇒ 64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒
                        (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sc_ppost L B H R X Z cs p out r t ⟷ (r = Exn 0 ∧ Dead t p) ∨
     (r = Result () ∧ (∃c3 cr. solver_rep t p c3 ∧ SPropagateE.spg_post (exB L B R cs) H R X Z cs c3 cr ∧
        heap_w8 t out = (if cr = cref_undef then 1 else 0) ∧
        (cr = cref_undef ⟶ swfB L B H R X Z c3 ∧ qh c3 = length (trail c3)) ∧ (cr ≠ cref_undef ⟶ swf_m7 H R X Z c3)))"

lemma sc_ppost_frame:
  assumes P: "sc_ppost L B H R X Z cs p out r t" and fr: "lframe A t t'" and d: "A ∩ sfp t p = {}"
    and o: "A ∩ ptr_span out = {}"
  shows "sc_ppost L B H R X Z cs p out r t'"
  using P solver_rep_frame[OF _ fr d] Dead_frame[OF _ fr d] lframe_w8[OF fr, of out] o
  unfolding sc_ppost_def by (metis Int_commute)

lemma sc_pbody_spec:
  assumes r1: "solver_rep s1 p cs" and w: "swfB L B H R X Z cs" and okc: "ok cs"
    and lc1: "sloc s1 p (ptr_span cf)" and rv1: "root_ptr_valid (heap_typing s1) cf"
    and lo1: "sloc s1 p (ptr_span out)" and vo1: "IS_VALID(8 word) s1 out" and dco: "ptr_span cf ∩ ptr_span out = {}"
  shows "sc_pbody p out cf ∙ s1 ⦃λr t. sstep s1 p (ptr_span cf ∪ ptr_span out) t ∧
     (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
     IS_VALID(8 word) t out ∧ (∃cs'. solver_rep t p cs') ∧ sc_ppost L B H R X Z cs p out r t⦄"
proof -
  have vc1: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rv1])
  have lX: "sloc s1 p (ptr_span cf ∪ ptr_span out)" using lc1 lo1 by (auto simp: sloc_def)
  show ?thesis
    unfolding sc_pbody_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_solver_propagate'_swfB_ty[OF r1 w okc lc1 vc1]])
    subgoal premises P for r t1
    proof -
      have st1: "sstep s1 p (ptr_span cf) t1" and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x" using P by simp_all
      have to1: "∀x∈ptr_span out. heap_typing t1 x = heap_typing s1 x"
        by (rule BCP3.sstep_typing_out[OF st1 lo1]) (use dco in blast)
      have vo2: "IS_VALID(8 word) t1 out"
      proof -
        obtain B1 where b: "sfresh s1 (sfp s1 p) B1" "lframe (sfp s1 p ∪ B1 ∪ ptr_span cf) s1 t1" using st1 by (auto simp: sstep_def)
        have "ptr_span out ∩ (sfp s1 p ∪ B1 ∪ ptr_span cf) = {}" using lo1 b(1) dco by (auto simp: sloc_def sfresh_def)
        then show ?thesis using lframe_valid[OF b(2), of out] vo1 by (simp add: Int_commute)
      qed
      have stX: "sstep s1 p (ptr_span cf ∪ ptr_span out) t1" by (rule sstep_mono[OF st1]) blast
      have tX: "∀x∈ptr_span cf ∪ ptr_span out. heap_typing t1 x = heap_typing s1 x" using tc1 to1 by blast
      have lX1: "sloc t1 p (ptr_span cf ∪ ptr_span out)" by (rule pg_sloc_step[OF stX tX lX])
      have lo2: "sloc t1 p (ptr_span out)" using lX1 by (auto simp: sloc_def)
      have vc2: "IS_VALID(32 word) t1 cf" using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv1 tc1]] by simp
      show ?thesis
      proof (cases "r = Result 0")
        case True
        then have dd: "Dead t1 p" using P by simp
        then obtain c' where "solver_rep t1 p c'" by (auto simp: Dead_def)
        then show ?thesis using True dd stX tc1 to1 vo2 by (simp; runs_to_vcg; auto simp: sc_ppost_def)
      next
        case False
        then obtain c3 where e: "r = Result 1" and R3: "solver_rep t1 p c3"
          and pp: "SPropagateE.spg_post (exB L B R cs) H R X Z cs c3 (heap_w32 t1 cf)"
          and pu: "heap_w32 t1 cf = cref_undef ⟶ swfB L B H R X Z c3 ∧ qh c3 = length (trail c3)"
          and pc: "heap_w32 t1 cf ≠ cref_undef ⟶ swf_m7 H R X Z c3" using P by auto
        let ?v = "if heap_w32 t1 cf = 0xFFFFFFFF then 1 else (0::8 word)"
        note OW = out_write_step[OF R3 lo2, of ?v]
        let ?t2 = "heap_w8_update (λh. h(out := ?v)) t1"
        have st2: "sstep t1 p (ptr_span out) ?t2" using OW by simp
        have stF: "sstep s1 p (ptr_span cf ∪ ptr_span out) ?t2"
          by (rule sstep_trans_sloc[OF stX sstep_mono[OF st2] _ lX1]) blast+
        have w32e: "heap_w32 ?t2 cf = heap_w32 t1 cf" by simp
        have post: "sc_ppost L B H R X Z cs p out (Result ()) ?t2"
          unfolding sc_ppost_def using OW pp pu pc w32e by (auto simp: cref_undef_def)
        show ?thesis unfolding e
          apply simp
          apply runs_to_vcg
          using vc2 vo2 stF OW tc1 to1 post by auto
      qed
    qed
    done
qed

lemma sc_prop_spec:
  assumes rep: "solver_rep s p cs" and w: "swfB L B H R X Z cs" and okc: "ok cs"
    and lo: "sloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "sc_prop p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
     IS_VALID(8 word) t out ∧ sc_ppost L B H R X Z cs p out r t⦄"
  unfolding sc_prop_fold
  apply runs_to_vcg
  subgoal premises B for d ptr vs
  proof -
    have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using B by simp
    have dco: "ptr_span ptr ∩ ptr_span out = {}" using stack_alloc_facts(2)[OF al] lo by (auto simp: sloc_def)
    define Rr where "Rr = (λr u. (∀x∈ptr_span out. heap_typing u x = heap_typing s x) ∧ IS_VALID(8 word) u out ∧ sc_ppost L B H R X Z cs p out r u)"
    show ?thesis
      unfolding One_nat_def[symmetric]
      apply (rule runs_to_weaken[OF w32_stack_wrapV[OF rep al, where Y="ptr_span out" and R=Rr]])
      subgoal premises A for s1
      proof -
        have r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp s p" and rv1: "root_ptr_valid (heap_typing s1) ptr"
          and lc1: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1" using A by simp_all
        have ty: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x" using lframe_typing_out[OF f1] dco by blast
        have lo1: "sloc s1 p (ptr_span out)" using lo ty sf1 stack_free_pt[of _ "heap_typing s1" "heap_typing s"]
          by (auto simp: sloc_def)
        have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1, of out] dco vo by (simp add: Int_commute)
        show ?thesis unfolding Rr_def
          by (rule runs_to_weaken[OF sc_pbody_spec[OF r1 w okc lc1 rv1 lo1 vo1 dco]]) (use ty in auto)
      qed
      subgoal premises a for r t
      proof -
        have fr: "lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t)" by (rule a(3))
        have "sc_ppost L B H R X Z cs p out r (heap_w32.stack_ptr_release 1 ptr t)"
          by (rule sc_ppost_frame[OF _ fr]) (use a(1,2) dco in ‹simp_all add: Rr_def›)
        moreover have "∀x∈ptr_span out. heap_typing (heap_w32.stack_ptr_release 1 ptr t) x = heap_typing t x"
          using lframe_typing_out[OF fr] dco by blast
        moreover have "IS_VALID(8 word) (heap_w32.stack_ptr_release 1 ptr t) out ⟷ IS_VALID(8 word) t out"
          by (rule lframe_valid[OF fr]) (use dco in blast)
        ultimately show ?thesis using a(1) by (simp add: Rr_def)
      qed
      subgoal for r t by (auto simp: Rr_def)
      done
  qed
  done

section ‹The unit case (‹sc_unit›)›

lemma sloc_after:
  assumes st: "sstep s p {} t" and l: "sloc s p X"
  shows "sloc t p X ∧ (∀x∈X. heap_typing t x = heap_typing s x)"
proof -
  have ty: "∀x∈X. heap_typing t x = heap_typing s x" by (rule BCP3.sstep_typing_out[OF st l]) simp
  have st': "sstep s p X t" by (rule sstep_mono[OF st]) simp
  show ?thesis using pg_sloc_step[OF st' ty l] ty by simp
qed

lemma sc_unit_spec:
  assumes rep: "solver_rep s p cs" and w: "swfB L B H R X Z cs" and okc: "ok cs" and r0: "tlim cs = []"
    and cr: "clause_rep s c cv" and cl1: "c_lits cv = [u]" and vu: "valid_lit (nv cs) u"
    and lo: "sloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and c2: "c2 = (if u ∈ set (trail cs) then cs else enq cs u cref_undef)"
  shows "sc_unit p out c ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
     IS_VALID(8 word) t out ∧ ((r = Exn 1 ∧ lit_neg u ∈ set (trail cs) ∧ heap_w8 t out = 0 ∧ solver_rep t p cs) ∨
      (lit_neg u ∉ set (trail cs) ∧ sc_ppost L B H R X Z c2 p out r t))⦄"
proof -
  note W = swfBD[OF w]
  have w0: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs" using W(1) by (simp_all add: W0_def)
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF W(6)])
  have dls: "dl cs < 2^31" using r0 by (simp add: dl_def)
  have nf: "¬ failed cs" using W(1) by (simp add: W0_def)
  note CC = clause_cells[OF cr]
  have V0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))))"
    using CC(2)[of 0] cl1 by simp
  have U0: "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)))) = word_of_int u"
    "- 2147483648 ≤ u ∧ u ≤ 2147483647" using CC(3,4)[of 0] cl1 by simp_all
  have su: "sint (word_of_int u :: 32 word) = u" using U0(2) by (simp add: sint_of_int_eq)
  have la: "lit_of (ms_lit_from_int' u) = u" using ms_lit_from_int'_spec U0(2) by simp
  note LV = L_VAL[OF W(1,2) vu]
  have ro: "reason_ok (SD R cs) u cref_undef" using r0 by (simp add: reason_ok_def dl_def)
  have u0: "0 ≤ u" "lit_var u < nv cs" using vu by (simp_all add: valid_lit_def lit_ok_def)
  note EQ = ms_solver_enqueue'_spec_w2[OF rep w0 aw dls]
  show ?thesis
    unfolding sc_unit_def
    apply runs_to_vcg
    subgoal by (rule V0)
    apply (simp only: U0(1) su)
    apply (rule runs_to_weaken[OF EQ])
    subgoal premises P for r t
    proof -
      have st: "sstep s p {} t" using P by simp
      note SL = sloc_after[OF st lo]
      have vo1: "IS_VALID(8 word) t out"
      proof -
        obtain B1 where b: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1 ∪ {}) s t" using st by (auto simp: sstep_def)
        have "ptr_span out ∩ (sfp s p ∪ B1 ∪ {}) = {}" using lo b(1) by (auto simp: sloc_def sfresh_def)
        then show ?thesis using lframe_valid[OF b(2), of out] vo by (simp add: Int_commute)
      qed
      have post_prop: "sc_prop p out ∙ t ⦃λr u. sstep s p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing s x) ∧
                          IS_VALID(8 word) u out ∧ sc_ppost L B H R X Z c' p out r u⦄"
        if R': "solver_rep t p c'" and w': "swfB L B H R X Z c'" and ok': "ok c'" for c'
        apply (rule runs_to_weaken[OF sc_prop_spec[OF R' w' ok' SL[THEN conjunct1] vo1]])
        using sstep_trans[OF st] SL by auto
      consider (T) "u ∈ set (trail cs)" | (Fa) "lit_neg u ∈ set (trail cs)" | (N) "u ∉ set (trail cs)" "lit_neg u ∉ set (trail cs)"
        by blast
      then show ?thesis
      proof cases
        case T
        have nF: "lit_neg u ∉ set (trail cs)"
          using T LV(1,2) by (auto simp: true_lit_def false_lit_def lbool_eq_def)
        have e: "r = Result 1" and R1: "solver_rep t p cs" using P T nf u0 la LV
          by (auto simp: true_lit_def lbool_eq_def split: if_splits)
        show ?thesis unfolding e
          apply simp
          apply (rule runs_to_weaken[OF post_prop[OF R1 w okc]])
          using T nF c2 by simp
      next
        case Fa
        have e: "r = Result 0" and R1: "solver_rep t p cs" using P Fa nf u0 la LV
          by (auto simp: false_lit_def true_lit_def lbool_eq_def split: if_splits)
        have FC: "(failed_C (heap_MsSolver_C t p) ≠ 0) = failed cs"
          using solver_rep_scalars_heap[OF R1] by (simp add: scalars_fields_def)
        note OW = out_write_step[OF R1 SL[THEN conjunct1], of 0]
        show ?thesis unfolding e
          apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
          using FC nf vo1 OW Fa sstep_trans[OF st, of "ptr_span out"] SL by auto
      next
        case N
        have pre: "enq_pre cs u" using N assigned_lit_cases[OF W(1,2) vu] vu by (simp add: enq_pre_def true_lit_def false_lit_def)
        have uo: "uenq_ok cs (ms_lit_from_int' u) 0xFFFFFFFF"
          using nf la u0 enq_value_undef[OF W(1,2) pre] enq_trail_room[OF W(1,2) pre] by (simp add: uenq_ok_def cref_undef_def)
        have e: "r = Result 1" and R1: "solver_rep t p (enq cs u cref_undef)"
          using P uo nf u0 la enq_value_undef[OF W(1,2) pre] by (auto simp: cref_undef_def lbool_eq_def split: if_splits)
        have w1: "swfB L B H R X Z (enq cs u cref_undef)" by (rule swfB_enq[OF w pre ro])
        have ok1: "ok (enq cs u cref_undef)" using okc by (simp add: enq_def)
        show ?thesis unfolding e
          apply simp
          apply (rule runs_to_weaken[OF post_prop[OF R1 w1 ok1]])
          using N c2 by simp
      qed
    qed
    done
qed

end