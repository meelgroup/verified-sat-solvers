(* Partial frames (every outcome, including failure) of simplifier calls whose
   total specs carry no frame on failure:
   - sstep_simp_step: a step of the embedded base solver is a simplifier step
     (no representation needed after the step, so it applies to failures);
   - ms_simp_remove_clause'_ss: copy of ms_simp_remove_clause'_opk
     (Simp_Strengthen2) with simp_step in every outcome;
   - rmf_hyp_holds: the hypothesis rmf_hyp of Simp_Elim0. *)
theory Simp_PFrame
  imports Simp_Strengthen2 Simp_Elim0
begin

section ‹A base step is a simplifier step›

lemma sstep_simp_step:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) {} t"
  shows "simp_step q s t"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ {}) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  note dsf = sr.simp_rep_sofp_sfp[OF r]
  have dB: "(sfp s (bp q) ∪ B) ∩ sr.sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use dsf sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in auto)
  have dc: "(sfp s (bp q) ∪ B ∪ {}) ∩ sr.scfp s q c = {}" for c using dB sr.scfp_sofp[OF r, of c] by blast
  have scb: "sr.scblk t q c = sr.scblk s q c" for c
    using sr.screp_frame[OF sr.simp_rep_screp[OF r] fr dc] by (simp add: sr.scblk_def)
  have so: "sr.sofp t q = sr.sofp s q" by (simp add: sr.sofp_def scb)
  show ?thesis unfolding simp_step_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF fresh sr.sfp_ssfp order_refl])
    show "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of s q] in blast)
    show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using sub so by (auto simp: sr.ssfp_def)
  qed
qed

section ‹Failure steps›

text ‹A step whose end state need not represent the simplifier (a failure):
  a simplifier step to a represented state ‹s0›, then a base step.›
definition fstep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "fstep q s t ⟷ (∃s0 ss0. sr.simp_rep s0 q ss0 ∧ simp_step q s s0 ∧ sstep s0 (bp q) {} t)"

lemma fstepI: "sr.simp_rep s0 q ss0 ⟹ simp_step q s s0 ⟹ sstep s0 (bp q) {} t ⟹ fstep q s t"
  unfolding fstep_def by blast

lemma fstep_ss: "simp_step q s t ⟹ sr.simp_rep t q ss ⟹ fstep q s t"
  unfolding fstep_def by (blast intro: sstep_refl)

lemma fstep_simp_step: "fstep q s t ⟹ simp_step q s t"
  unfolding fstep_def by (blast intro: simp_step_trans sstep_simp_step)

lemma fstep_sstep: "fstep q s t ⟹ sstep t (bp q) {} u ⟹ fstep q s u"
  unfolding fstep_def by (blast intro: sstep_trans)

lemma simp_step_fstep: "simp_step q s u ⟹ fstep q u t ⟹ fstep q s t"
  unfolding fstep_def by (blast intro: simp_step_trans)

text ‹The same with caller cells ‹X› (as ‹nstep›); ‹X› stays outside the
  footprint of the represented intermediate state.›
definition fstepN :: "MsSimpSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "fstepN q X s t ⟷ (∃s0 ss0. sr.simp_rep s0 q ss0 ∧ nstep q X s s0 ∧ sstep s0 (bp q) {} t ∧
     (∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)))"

lemma fstepN_nstep: "fstepN q X s t ⟹ nstep q X s t"
  unfolding fstepN_def by (blast intro: nstep_simp_trans sstep_simp_step)

lemma fstepN_sstep: "fstepN q X s t ⟹ sstep t (bp q) {} u ⟹ fstepN q X s u"
  unfolding fstepN_def by (blast intro: sstep_trans)

lemma nstep_fstepN:
  "sr.simp_rep t q ss ⟹ nstep q X s t ⟹ ∀x∈X. x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t) ⟹
   fstepN q X s t"
  unfolding fstepN_def by (blast intro: sstep_refl)

lemma xl_simp_step:
  assumes st: "simp_step q u t" and xl: "∀x∈X. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
  shows "∀x∈X. x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
proof
  fix x assume x: "x ∈ X"
  have A: "X ∩ sr.ssfp t q = {} ∧ (∀y∈X - {}. heap_typing t y = heap_typing u y)"
    by (rule nstep_avoid[OF nstep_simp[OF st] xl])
  have ty: "heap_typing t x = heap_typing u x" using A x by blast
  have "x ∉ stack_free (heap_typing t)"
    using xl x stack_free_pt[of x "heap_typing t" "heap_typing u"] ty by auto
  then show "x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)" using A x ty xl by auto
qed

lemma nstep_fstep:
  assumes n: "nstep q X s u" and xl: "∀x∈X. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
    and f: "fstep q u t"
  shows "fstepN q X s t"
proof -
  obtain s0 ss0 where r0: "sr.simp_rep s0 q ss0" and st: "simp_step q u s0" and b: "sstep s0 (bp q) {} t"
    using f by (auto simp: fstep_def)
  show ?thesis unfolding fstepN_def
    using r0 nstep_simp_trans[OF n st xl] b xl_simp_step[OF st xl] by blast
qed

lemma fstepN_fstep: "fstep q s t ⟹ fstepN q {} s t"
  by (rule nstep_fstep[OF nstep_refl]) simp_all

section ‹‹ms_simp_remove_clause'› in every outcome›

text ‹A copy of ‹ms_simp_remove_clause'_opk› (Simp_Strengthen2) with ‹fstep›
  in place of ‹tyk›/‹opk›.›
lemma ms_simp_remove_clause'_ss:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "swf_m7 H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. fstep q s t⦄"
proof -
  let ?cs = "sb ss" and ?A = "ar (sb ss)"
  let ?LL = "clits (sb ss) x"
  have W: "W0 (sb ss)" "SW5 R X Z (sb ss)" using w by (simp_all add: swf_m7_def)
  have nf: "¬ failed ?cs" using W(1) by (simp add: W0_def)
  have nv31: "nv ?cs < 2^31" using W(1) by (simp add: W0_def ms_int_max_def)
  have nv30: "nv ?cs < 2^30" using W(1) by (simp add: W0_def ms_int_max_def)
  have xdb: "x ∈ db_refs ?cs" using xc by (simp add: db_refs_def)
  note C = SW5_clause[OF W(2) xdb xR]
  have aw: "arena_wf' ?A" by (rule SW5_arena[OF W(2)])
  have lr0: "length (rsn ?cs) = nv ?cs" using W(1) by (simp add: W0_def)
  note rb = sr.simp_rep_base[OF r]
  define cp where "cp = cpt s (sar (bp q)) ?A x"
  note CP = clause_ptr_w2[OF rb aw C(2), folded cp_def]
  have lv: "∀l∈set ?LL. valid_lit (nv ?cs) l" by (rule C(5))
  have nn: "∀l∈set (c_lits (aclause ?A x)). 0 ≤ l" using lv by (simp add: clits_def cl_def valid_lit_def)
  have cfp: "clause_fp s cp ⊆ sfp s (bp q)"
    using arena_mclause_w2[OF r aw C(2) nn] CP(2) cblk_sfp unfolding mclause_def cp_def by blast
  have fl: "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = False" using simp_rep_failed[OF r] nf by simp
  define RI where "RI i u ⟷ unat i ≤ length ?LL ∧ sdisj q u ∧
     (∃ssi. sr.simp_rep u q ssi ∧ sostep q s u ∧ rml (take (unat i) ?LL) (nv ?cs) ss ssi)"
    for i :: "64 word" and u
  have gc: "ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) x s = Some cp"
    using get_const_w2[OF r aw] C(2) unfolding cp_def base_arena_ptr by simp
  show ?thesis
    unfolding ms_simp_remove_clause'_def
    supply gc[simp] CP(2)[simp] fl[simp]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal by (rule CP(3))
    defer
    subgoal premises P
      by (rule runs_to_weaken[OF srm_tail_o[OF r aw lr0]]) (runs_to_vcg; auto intro: fstepI[OF r simp_step_refl])
    subgoal premises P
      apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length ?LL - unat i)" and
              I="λr u. (∀i. r = Result i ⟶ RI i u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead u (bp q) ∧ fstep q s u)"])
      subgoal by simp
      subgoal using sd r by (simp add: RI_def)
      subgoal premises E for i u
      proof -
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          using E(2) unfolding RI_def by auto
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ie: "unat i = length ?LL" using E(1) il ls by (simp add: word_less_nat_alt)
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv O[OF us] by (auto simp: valid_lit_def dest: in_set_takeD)
        have bs: "sb ssi = sb ss" using rml_ok[OF rm lvo] by (auto simp: rml_ok_def)
        have rm': "rml ?LL (nv ?cs) ss ssi" using rm ie by simp
        show ?thesis
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF srm_tail_o[OF ru]])
          using aw lr0 bs apply simp_all
          apply runs_to_vcg
          using fstepI[OF ru sostep_simp_step[OF r so]] by auto
      qed
      subgoal for e u by runs_to_vcg auto
      subgoal premises B for i u
      proof -
        have RI: "RI i u" using B(2) by simp
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          using RI unfolding RI_def by blast
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        note Oc = O[OF us]
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ilt: "unat i < length ?LL" using B(1) ls by (simp add: word_less_nat_alt)
        define l where "l = ?LL ! unat i"
        have vl: "valid_lit (nv ?cs) l" using lv ilt by (simp add: l_def)
        note CR = clause_cell_read[OF cr, of i, folded clits_def, OF ilt, folded l_def]
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv Oc by (auto simp: valid_lit_def dest: in_set_takeD)
        obtain N OC D HS IX where ei: "ssi = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
          and lN: "length N = length (s_nocc ss)" and lOC: "length OC = length (s_occ ss)"
          and IXc: "take (unat i) ?LL = [] ⟶ IX = s_eix ss" "take (unat i) ?LL ≠ [] ⟶ length IX ≤ nv ?cs"
          using rml_ok[OF rm lvo] unfolding rml_ok_def by (elim exE conjE) (rule that, assumption+)
        have lIX: "length IX ≤ nv ?cs" using IXc L(2) by (cases "take (unat i) ?LL = []") simp_all
        have l0a: "0 ≤ l" "nat l < 2 * nv ?cs" using valid_lit_idx[OF vl] by linarith+
        have e1: "int (nat l) < int (2 * nv ?cs)" using l0a(2) by (simp only: of_nat_less_iff)
        have e2: "int (nv ?cs) < 2^30" using nv30 by simp
        have l0: "0 ≤ l" "nat l < 2 * nv ?cs" "l < 2^31" using l0a e1 e2 by simp_all
        have rN: "s_nocc ssi = N" using ei by simp
        have NL: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))) = 2 * nv ?cs"
          using simp_rep_sivec_len[OF ru, of SNocc] rN lN L(1) by simp
        have nlN: "nat l < length N" using lN L(1) l0 by simp
        have irN: "irange N" using sr.simp_rep_ivec[OF ru, of SNocc] rN by (simp add: irep_def)
        have NC: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) ∧
                  heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) =
                    word_of_int (N ! nat l)"
          using simp_rep_scell[OF ru l0(1), of SNocc] rN nlN by simp
        have NCs: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l))) =
                    N ! nat l" using NC irange_sint[OF irN nlN] by simp
        have szt: "(MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q)) ≤ SCAST(32 signed → 64) (word_of_int l)) = False"
          using size_le_scast_s[OF l0(1,3), of "MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))"] NL l0(2) by simp
        have sdv: "l sdiv 2 = int (lit_var l)" using l0(1) by (simp add: sdiv2_nonneg' lit_var_def)
        show ?thesis
          supply CR[THEN conjunct1, simp] CR[THEN conjunct2, THEN conjunct1, simp] NC[THEN conjunct1, simp]
            NCs[simp] szt[simp] sdv[simp] clause_rep_valid[OF cr, simp] sr.simp_rep_valid[OF ru, simp]
          apply runs_to_vcg
          subgoal by (simp add: INT_MAX_def)
          subgoal using vl nv30 by (simp add: valid_lit_def INT_MAX_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead simp_step_trans[OF sostep_simp_step[OF r so]] by (auto simp: sfailed_def intro: fstep_ss)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead simp_step_trans[OF sostep_simp_step[OF r so]] by (auto simp: sfailed_def intro: fstep_ss)
          subgoal using irN nlN by (auto simp: irange_def INT_MAX_def)
          subgoal using irN nth_mem[OF nlN] by (fastforce simp: irange_def INT_MAX_def)
          subgoal premises G
          proof -
            let ?p = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)"
            let ?u1 = "heap_w32_update (λh. h(?p := heap_w32 u ?p - 1)) u"
            let ?v = "lit_var l"
            have pos: "0 < N ! nat l" using G by auto
            have nlN': "nat l < length (s_nocc ssi)" using rN nlN by simp
            note NW = simp_rep_nocc_write_so[OF ru l0(1) nlN', of "heap_w32 u ?p - 1"]
            have sw: "sint (heap_w32 u ?p - 1) = N ! nat l - 1" using sint_minus1[of "heap_w32 u ?p"] NCs pos by simp
            define ss1 where "ss1 = ssi⦇s_nocc := N[nat l := N ! nat l - 1]⦈"
            have r1: "sr.simp_rep ?u1 q ss1" and so1: "sostep q u ?u1" using NW sw rN unfolding ss1_def by auto
            have sd1: "sdisj q ?u1" using sdu by simp
            have vb: "int ?v < 2^31" using vl nv30 by (simp add: valid_lit_def)
            have b1: "sb ss1 = sb ss" using ei by (simp add: ss1_def)
            have L1: "length (s_nocc ss1) = 2 * nv (sb ss1)" using lN L(1) ei b1 by (simp add: ss1_def)
            have L2: "length (s_eix ss1) ≤ nv (sb ss1)" using lIX ei b1 by (simp add: ss1_def)
            have L3: "nv (sb ss1) < 2^31" using nv31 b1 by simp
            have sv1: "svar_ok ss1 (int ?v)" using b1 nf vl Oc ei by (simp add: ss1_def svar_ok_def valid_lit_def)
            have us1: "s_use_simp ss1" using us ei by (simp add: ss1_def)
            have i1: "unat (i + 1) = Suc (unat i)"
              by (rule unat_Suc2) (use B(1) word_order.extremum[of "lsize u cp"] in ‹auto›)
            have tk: "take (Suc (unat i)) ?LL = take (unat i) ?LL @ [l]"
              using ilt by (simp add: take_Suc_conv_app_nth l_def)
            show ?thesis
              unfolding w32_upd_dec
              apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_update_elim_heap'_sk[OF sskeep_refl[OF sd1]] ms_simp_update_elim_heap'_spec[OF r1 sd1 vb ed L1 L2 L3]]])
              subgoal premises H for res t
              proof -
                have sk: "sskeep q ?u1 t" using H by simp
                obtain HS IX where lx: "length IX ≤ nv (sb ss1)" and
                  C: "(res = Result 1 ∧ sostep q ?u1 t ∧ sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)) ∨
                      (res = Result 0 ∧ sr.SDead t q)"
                  using H sv1 us1 by (auto simp: sfailed_def)
                from C show ?thesis
                proof (elim disjE conjE)
                  assume a: "res = Result 0" "sr.SDead t q"
                  have "simp_step q ?u1 t" using H sv1 us1 by auto
                  then have "simp_step q s t" by (rule simp_step_trans[OF sostep_simp_step[OF r sostep_trans[OF so so1]]])
                  then show ?thesis unfolding a(1) apply simp apply runs_to_vcg using SDead_Dead[OF a(2)] a(2) by (auto simp: sr.SDead_def intro: fstep_ss)
                next
                  assume a: "res = Result 1" "sostep q ?u1 t" "sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)"
                  define ss2 where "ss2 = ss1⦇s_eheap := HS, s_eix := IX⦈"
                  have r2: "sr.simp_rep t q ss2" using a(3) by (simp add: ss2_def)
                  have sd2: "sdisj q t" by (rule sskeep_sdisj[OF sk])
                  have sv2: "svar_ok ss2 (int ?v)" "nat (int ?v) < length (s_occ ss2)"
                    using sv1 Oc lOC ei vl by (simp_all add: ss2_def ss1_def svar_ok_def valid_lit_def)
                  have dd: "snd (s_occ ss2 ! ?v) = snd (s_occ ssi ! ?v)" by (simp add: ss2_def ss1_def)
                  have e2: "ss2 = ssi⦇s_nocc := (s_nocc ssi)[nat l := s_nocc ssi ! nat l - 1], s_eheap := HS, s_eix := IX⦈"
                    using rN by (simp add: ss2_def ss1_def)
                  have so2: "sostep q s t" using sostep_trans[OF sostep_trans[OF so so1] a(2)] .
                  have RIok: "RI (i + 1) t2" if "sdisj q t2" "sr.simp_rep t2 q ss3" "sostep q t t2"
                    "ss3 = (if snd (s_occ ssi ! ?v) then ss2 else smudge_eff ss2 ?v)" for t2 ss3
                  proof -
                    have "rml_step l (nv ?cs) ssi ss3" unfolding that(4) e2 by (rule rml_step_I[OF lx[unfolded b1]])
                    then have "rml (take (unat (i + 1)) ?LL) (nv ?cs) ss ss3" using rm i1 tk rml_snoc by auto
                    then show ?thesis unfolding RI_def using that(1-3) i1 ilt sostep_trans[OF so2 that(3)] by auto
                  qed
                  have ms: "((i + 1, t2), i, u) ∈ measure (λ(i, u). length ?LL - unat i)" for t2
                    using i1 ilt by simp
                  show ?thesis
                    unfolding a(1)
                    apply simp
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_smudge'_sk[OF sskeep_refl[OF sd2]] ms_simp_smudge'_so[OF r2 vb]]])
                    subgoal premises S for res2 t2
                    proof -
                      have sd3: "sdisj q t2" using S sskeep_sdisj by blast
                      show ?thesis
                      proof (cases "snd (s_occ ss2 ! ?v)")
                        case True
                        then have "res2 = Result 1" "t2 = t" using S sv2 by auto
                        then show ?thesis apply simp apply runs_to_vcg
                          using RIok[of t ss2] sd2 r2 True dd ms clause_rep_valid[OF sostep_clause[OF r so2 CP(1) cfp]] by auto
                      next
                        case False
                        then have "(res2 = Result 1 ∧ sostep q t t2 ∧ sr.simp_rep t2 q (smudge_eff ss2 ?v)) ∨
                                   (res2 = Result 0 ∧ sr.SDead t2 q)" using S sv2 by auto
                        then show ?thesis
                        proof (elim disjE conjE)
                          assume b: "res2 = Result 1" "sostep q t t2" "sr.simp_rep t2 q (smudge_eff ss2 ?v)"
                          have so3: "sostep q s t2" by (rule sostep_trans[OF so2 b(2)])
                          show ?thesis unfolding b(1) apply simp apply runs_to_vcg
                            using RIok[of t2 "smudge_eff ss2 ?v"] sd3 b False dd ms
                              clause_rep_valid[OF sostep_clause[OF r so3 CP(1) cfp]] by auto
                        next
                          assume b: "res2 = Result 0" "sr.SDead t2 q"
                          have "simp_step q t t2" using S sv2 False by auto
                          then have "simp_step q s t2" by (rule simp_step_trans[OF sostep_simp_step[OF r so2]])
                          then show ?thesis unfolding b(1) apply simp apply runs_to_vcg using SDead_Dead[OF b(2)] b(2) by (auto simp: sr.SDead_def intro: fstep_ss)
                        qed
                      qed
                    qed
                    done
                qed
              qed
              done
          qed
          done
      qed
      done
    done
qed

lemma rmf_hyp_holds: "rmf_hyp q"
  unfolding rmf_hyp_def
proof (intro allI impI)
  fix s ss inz H R X Z x
  assume r: "sr.simp_rep s q ss" and k: "sskeep q (inz::lifted_globals) s" and ed: "elim_fn_distinct"
    and w: "swf H R X Z (sb ss)" and us: "s_use_simp ss" and sl: "simp_lens ss" and tl: "tlim (sb ss) = []"
    and o1: "length (s_occ ss) = nv (sb ss)" and o2: "nv (sb ss) ≤ length (s_frozen ss)"
    and o3: "nv (sb ss) ≤ length (s_elim ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
  have w7: "swf_m7 H R X Z (sb ss)" using w by (simp add: swf_m7_iff)
  have L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)" using sl us by (simp_all add: simp_lens_def)
  show "ms_simp_remove_clause' q x ∙ s ?⦃λ_ t. simp_step q s t⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_simp_remove_clause'_ss[OF r sskeep_sdisj[OF k] ed w7 xc xR L]]])
       (use o1 o2 o3 in ‹auto intro: fstep_simp_step›)
qed

end
