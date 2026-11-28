(* SIMP_PLAN WP4 class (c), SGC part 2: the simplifier-level functions of the
   simplifier's garbage collection, over the concrete representation
   sr.simp_rep (Simp_Reps_Inst):
     ms_simp_cleanup_clauses (after ms_simp_clean_all_occ, Simp_Occ),
   building on the base-solver relocation results of SGC.thy.

   Name clash: GC.tkeep (imported through SGC) and Queue.tkeep (through
   Simp_Reps_Inst) have different types; this theory uses only qualified
   names for them. *)
theory SGC2
  imports SGC Simp_Basic Simp_Reps_Inst Simp_Ssded Simp_Occ
begin

section ‹A core step on the base, lifted to the simplifier›

text ‹Copy of ‹simp_rep_sstep› (Simp_Extend.thy, not imported here).›
lemma simp_rep_sstep_g:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) {} t" and b: "solver_rep t (bp q) cs'"
    and sd: "ssded q s t" and hk: "hooks cs' = hooks (sb ss)"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ simp_step q s t"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ {}) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  have hk': "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
    using sr.simp_rep_ctx[OF r] hk by simp
  note k = sr.simp_rep_core_step[OF r st b _ sd hk']
  have k': "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
    using k by simp
  have "simp_step q s t"
    unfolding simp_step_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF fresh sr.sfp_ssfp order_refl])
    show "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of s q] in blast)
    show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using k' sub by blast
  qed
  then show ?thesis using k' by blast
qed

lemma base_clauses_ptr: "PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']) = cvp (bp q) CClauses"
  by (simp add: field_lvalue_def)

section ‹‹ms_simp_cleanup_clauses››

definition cu_keep :: "cst ⇒ 32 word ⇒ bool" where
  "cu_keep c r ⟷ c_mark (cl c r) = 0"

definition cuK :: "cst ⇒ nat ⇒ 32 word list" where
  "cuK c i = filter (cu_keep c) (take i (cls c))"

definition cuV :: "cst ⇒ nat ⇒ 32 word list" where
  "cuV c i = cuK c i @ drop (length (cuK c i)) (cls c)"

lemma cuK_len: "length (cuK c i) ≤ i"
  using length_filter_le[of _ "take i (cls c)"] by (simp add: cuK_def)

lemma cuK_len2: "length (cuK c i) ≤ length (cls c)"
  using length_filter_le[of _ "take i (cls c)"] by (simp add: cuK_def)

lemma cuV_len[simp]: "length (cuV c i) = length (cls c)"
  using cuK_len2[of c i] by (simp add: cuV_def)

lemma cuV_nth: "i < length (cls c) ⟹ cuV c i ! i = cls c ! i"
  using cuK_len[of c i] by (simp add: cuV_def nth_append)

lemma cuV_0: "cuV c 0 = cls c"
  by (simp add: cuV_def cuK_def)

lemma cuK_step:
  "i < length (cls c) ⟹ cuK c (Suc i) = cuK c i @ (if cu_keep c (cls c ! i) then [cls c ! i] else [])"
  by (simp add: cuK_def take_Suc_conv_app_nth)

lemma cuV_keep:
  assumes i: "i < length (cls c)" and k: "cu_keep c (cls c ! i)"
  shows "(cuV c i)[length (cuK c i) := cls c ! i] = cuV c (Suc i)"
proof -
  let ?O = "cls c" and ?K = "cuK c i"
  have kl: "length ?K < length ?O" using cuK_len[of c i] i by linarith
  have d: "drop (length ?K) ?O = ?O ! length ?K # drop (Suc (length ?K)) ?O" using kl by (simp add: Cons_nth_drop_Suc)
  show ?thesis using cuK_step[OF i] k d by (simp add: cuV_def list_update_append)
qed

lemma cuV_skip: "i < length (cls c) ⟹ ¬ cu_keep c (cls c ! i) ⟹ cuV c (Suc i) = cuV c i"
  by (simp add: cuV_def cuK_step)

lemma cuV_take: "take (length (cuK c i)) (cuV c i) = cuK c i"
  by (simp add: cuV_def)

definition cleanup_eff :: "sst ⇒ sst" where
  "cleanup_eff ss = (occ_clean_all_eff ss)⦇sb := (sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈⦈"

definition cu_inv :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ 32 word ptr ⇒ 64 word × 64 word ⇒ lifted_globals ⇒ bool" where
  "cu_inv u0 q ss refs ik u ⟷
     sr.simp_rep u q (ss⦇sb := (sb ss)⦇cls := cuV (sb ss) (unat (fst ik))⦈⦈) ∧ simp_step q u0 u ∧
     unat (fst ik) ≤ length (cls (sb ss)) ∧ unat (snd ik) = length (cuK (sb ss) (unat (fst ik))) ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp (bp q) CClauses)) = refs"

lemma cupd_cls[simp]: "cupd CClauses g c = c⦇cls := g (cls c)⦈"
  by simp

lemma ms_simp_cleanup_clauses'_spec:
  assumes r: "sr.simp_rep s q ss" and ok: "¬ failed (sb ss) ⟹ ca_ok ss"
    and aw: "arena_wfx (ar (sb ss))" and ca: "set (cls (sb ss)) ⊆ arefs (ar (sb ss))"
  shows "ms_simp_cleanup_clauses' q ∙ s ⦃λres t.
           if failed (sb ss) then res = Result 0 ∧ t = s
           else res = Result 1 ∧ sr.simp_rep t q (cleanup_eff ss) ∧ simp_step q s t⦄"
proof -
  have CA: "ms_simp_clean_all_occ' q ∙ s ⦃λres t.
           if failed (sb ss) then res = Result 0 ∧ t = s
           else res = Result 1 ∧ sr.simp_rep t q (occ_clean_all_eff ss) ∧ simp_step q s t⦄"
    by (rule ms_simp_clean_all_occ'_spec[OF r]) (rule ok)
  show ?thesis
proof (cases "failed (sb ss)")
  case True
  show ?thesis
    unfolding ms_simp_cleanup_clauses'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF CA])
    subgoal premises P for res t
    proof -
      have e: "res = Result 0" "t = s" using P True by simp_all
      show ?thesis unfolding e
        apply (simp only: case_exception_or_result_Result)
        apply runs_to_vcg
        using True by simp
    qed
    done
next
  case nf: False
  let ?ss1 = "occ_clean_all_eff ss"
  let ?c = "sb ss" let ?L = "cls (sb ss)"
  have sb1: "sb ?ss1 = sb ss" by (simp add: occ_clean_all_eff_def)
  show ?thesis
    unfolding ms_simp_cleanup_clauses'_def base_clauses_ptr
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF CA])
    subgoal premises P for res u0
    proof -
      have e: "res = Result 1" and r1: "sr.simp_rep u0 q ?ss1" and st1: "simp_step q s u0"
        using P nf by simp_all
      have rb1: "solver_rep u0 (bp q) ?c" using sr.simp_rep_base[OF r1] sb1 by simp
      define refs where "refs = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp (bp q) CClauses))"
      have I0: "cu_inv u0 q ?ss1 refs (0, 0) u0"
        using r1 sb1 by (simp add: cu_inv_def cuV_0 cuK_def refs_def occ_clean_all_eff_def)
      have cap: "length ?L ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C u (cvp (bp q) CClauses)))"
        if "solver_rep u (bp q) (?c⦇cls := V⦈)" "length V = length ?L" for u V
        using cref.rep_cap[OF solver_rep_cvec[OF that(1), of CClauses]] that(2) by simp
      show ?thesis
        unfolding e
        apply (simp only: case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal by (rule sr.simp_rep_valid[OF r1])
        subgoal using solver_rep_cvec[OF rb1, of CClauses] by (auto intro: cref.rep_valid)
        apply (simp only: base_clauses_ptr base_arena_ptr refs_def[symmetric])
        apply (rule runs_to_whileLoop_exn'[where
               I="λr u. (∀ik. r = Result ik ⟶ cu_inv u0 q ?ss1 refs ik u) ∧ (∀e. r = Exn e ⟶ False)" and
               R="measure (λ(ik, u). length ?L - unat (fst ik))"])
        subgoal premises B for ik u
        proof -
          obtain i kept where ik: "ik = (i, kept)" by (cases ik)
          let ?V = "cuV ?c (unat i)" let ?K = "cuK ?c (unat i)"
          have ru: "sr.simp_rep u q (?ss1⦇sb := ?c⦇cls := ?V⦈⦈)" and stu: "simp_step q u0 u"
            and il: "unat i ≤ length ?L" and kk: "unat kept = length ?K"
            and dt: "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp (bp q) CClauses)) = refs"
            using B(1) ik sb1 by (simp_all add: cu_inv_def)
          have rb: "solver_rep u (bp q) (?c⦇cls := ?V⦈)" using sr.simp_rep_base[OF ru] by simp
          have szl: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp (bp q) CClauses))) = length ?L"
            using cref.rep_len[OF solver_rep_cvec[OF rb, of CClauses]] by simp
          have lt: "unat i < length ?L" using B(2) ik szl by (simp add: word_less_nat_alt)
          have lt': "unat i < length (cget CClauses (?c⦇cls := ?V⦈))" using lt by simp
          note RD = gc_cvec_read[OF rb lt', unfolded dt]
          have RD': "IS_VALID(32 word) u (refs +⇩p uint i) ∧ heap_w32 u (refs +⇩p uint i) = ?L ! unat i"
            unfolding uint_nat using RD cuV_nth[OF lt] by simp
          let ?r = "?L ! unat i"
          have rin: "?r ∈ arefs (ar ?c)" using ca lt by auto
          have aw': "arena_wfx (ar (?c⦇cls := ?V⦈))" using aw by simp
          note G = clause_get_x(1)[OF rb aw', of ?r]
          note CP = clause_ptr_x[OF rb aw', of ?r]
          have get: "ms_arena_get_const' (sar (bp q)) ?r u = Some (cpt u (sar (bp q)) (ar ?c) ?r)"
            using G rin by simp
          have nn: "cpt u (sar (bp q)) (ar ?c) ?r ≠ NULL" and vc: "IS_VALID(MsClause_C) u (cpt u (sar (bp q)) (ar ?c) ?r)"
            using CP rin by simp_all
          have mk: "mark_C (heap_MsClause_C u (cpt u (sar (bp q)) (ar ?c) ?r)) = c_mark (cl ?c ?r)"
            using clause_fields_read(2)[OF CP(1)] rin by (simp add: cl_def)
          have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt cap[OF rb]]) simp
          have M: "length ?L - unat (i + 1) < length ?L - unat i" using i1 lt by simp
          have hk: "hooks (?c⦇cls := V⦈) = hooks (sb ?ss1)" for V using sb1 by simp
          have keepcase: "IS_VALID(32 word) u (refs +⇩p uint kept) ∧
              cu_inv u0 q ?ss1 refs (i + 1, kept + 1) (heap_w32_update (λa. a(refs +⇩p uint kept := a (refs +⇩p uint i))) u)"
            if keep: "cu_keep ?c ?r"
          proof -
            have kl: "unat kept < length ?L" using kk cuK_len[of ?c "unat i"] lt by linarith
            have k0: "0 ≤ int (unat kept)" "nat (int (unat kept)) < length (cget CClauses (?c⦇cls := ?V⦈))" using kl by simp_all
            note CS = solver_rep_cvec_set[OF rb k0, of ?r]
            let ?t = "heap_w32_update (λh. h(refs +⇩p uint kept := ?r)) u"
            have cv: "IS_VALID(32 word) u (refs +⇩p uint kept)" unfolding uint_nat using CS dt by simp
            have rt: "solver_rep ?t (bp q) (?c⦇cls := ?V[unat kept := ?r]⦈)" "sstep u (bp q) {} ?t"
              unfolding uint_nat using CS dt by (simp_all add: comp_def)
            have e: "?V[unat kept := ?r] = cuV ?c (Suc (unat i))" using cuV_keep[OF lt keep] kk by simp
            note L = simp_rep_sstep_g[OF ru rt(2) rt(1) ssded_w32, simplified e]
            have k1: "unat (kept + 1) = Suc (unat kept)" by (rule unat_suc_64[OF kl cap[OF rb]]) simp
            have inv: "cu_inv u0 q ?ss1 refs (i + 1, kept + 1) ?t"
              unfolding cu_inv_def fst_conv snd_conv i1 k1
              using L sb1 simp_step_trans[OF stu] lt kk cuK_step[OF lt] keep dt by simp
            have ee: "heap_w32_update (λa. a(refs +⇩p uint kept := a (refs +⇩p uint i))) u = ?t"
              using RD' by (simp only: w32_upd_self)
            show ?thesis using cv inv ee by simp
          qed
          have skipcase: "cu_inv u0 q ?ss1 refs (i + 1, kept) u" if keep: "¬ cu_keep ?c ?r"
            unfolding cu_inv_def fst_conv snd_conv i1
            using ru stu lt kk cuK_step[OF lt] keep cuV_skip[OF lt keep] dt sb1 by simp
          note mk' = mk[folded base_arena_ptr]
          show ?thesis
            unfolding ik
            apply (simp only: prod.case base_arena_ptr)
            apply runs_to_vcg
            subgoal using RD' by simp
            apply (rule exI, rule conjI, simp only: RD', rule get[folded base_arena_ptr])
            apply (insert nn[folded base_arena_ptr] vc[folded base_arena_ptr])
            apply runs_to_vcg
            subgoal by simp
            subgoal using keepcase mk' by (simp add: cu_keep_def)
            subgoal using keepcase mk' by (simp add: cu_keep_def)
            subgoal by (rule M)
            subgoal using skipcase mk' by (simp add: cu_keep_def)
            subgoal by (rule M)
            done
        qed
        subgoal premises E for ik u
        proof -
          obtain i kept where ik: "ik = (i, kept)" by (cases ik)
          let ?V = "cuV ?c (unat i)" let ?K = "cuK ?c (unat i)"
          have ru: "sr.simp_rep u q (?ss1⦇sb := ?c⦇cls := ?V⦈⦈)" and stu: "simp_step q u0 u"
            and il: "unat i ≤ length ?L" and kk: "unat kept = length ?K"
            using E(1) ik sb1 by (simp_all add: cu_inv_def)
          have rb: "solver_rep u (bp q) (?c⦇cls := ?V⦈)" using sr.simp_rep_base[OF ru] by simp
          have szl: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp (bp q) CClauses))) = length ?L"
            using cref.rep_len[OF solver_rep_cvec[OF rb, of CClauses]] by simp
          have ie: "unat i = length ?L" using E(2) ik szl il by (simp add: word_less_nat_alt not_less)
          have Ke: "?K = filter (cu_keep ?c) ?L" using ie by (simp add: cuK_def)
          note SZ = solver_rep_cvec_size_upd[OF rb, where f=CClauses and g="λ_. kept"]
          let ?t = "heap_MsCRefVec_C_update (λh. h(cvp (bp q) CClauses := MsCRefVec_C.size_C_update (λ_. kept) (h (cvp (bp q) CClauses)))) u"
          have n: "unat kept ≤ length (cls (?c⦇cls := ?V⦈))" using kk cuK_len2[of ?c "unat i"] by simp
          have rt: "solver_rep ?t (bp q) (?c⦇cls := take (unat kept) ?V⦈)" "sstep u (bp q) {} ?t"
            using SZ n by (simp_all add: take_append comp_def)
          have tk: "take (unat kept) ?V = filter (cu_keep ?c) ?L" using cuV_take[of ?c "unat i"] kk Ke by simp
          have sd: "ssded q u ?t" by (rule ssdedI) simp
          note L = simp_rep_sstep_g[OF ru rt(2) rt(1) sd, simplified tk]
          have fin: "sr.simp_rep ?t q (cleanup_eff ss) ∧ simp_step q s ?t"
            using L sb1 simp_step_trans[OF st1 simp_step_trans[OF stu]]
            by (simp add: cleanup_eff_def occ_clean_all_eff_def)
          let ?t' = "heap_MsCRefVec_C_update (λh. h(PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']) := MsCRefVec_C.size_C_update (λ_. kept) (h (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']))))) u"
          have fin': "sr.simp_rep ?t' q (cleanup_eff ss) ∧ simp_step q s ?t'"
            using fin by (simp only: base_clauses_ptr)
          show ?thesis
            unfolding ik
            apply (rule conjI)
             apply (intro allI impI)
             apply (simp only: Result_eq_Result)
             apply hypsubst
             apply (simp only: prod.case)
             apply runs_to_vcg
             apply (use fin' nf in blast)+
            by simp
        qed
        subgoal by simp
        subgoal by simp
        subgoal using I0 by simp
        done
    qed
    done
qed
qed


section ‹‹ms_simp_reloc_all› with simplification off›

text ‹After turn-off (‹use_simplification = false›) the simplifier
  relocation returns at once (‹minisat_simp.c:347›, source
  ‹if (!use_simplification) return;›).›
lemma ms_simp_reloc_all'_off:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss"
  shows "ms_simp_reloc_all' q tgt ∙ s ⦃λres t. t = s ∧ res = Result (if failed (sb ss) then 0 else 1)⦄"
proof -
  have u: "(use_simplification_C (heap_MsSimpSolver_C s q) = 0)"
    using sr.simp_rep_scalars_heap[OF r] off by (simp add: simp_scalars_def)
  have f: "(failed_C (base_C (heap_MsSimpSolver_C s q)) ≠ 0) = failed (sb ss)"
    using simp_rep_failed[OF r] by simp
  show ?thesis
    unfolding ms_simp_reloc_all'_def
    apply runs_to_vcg
    using sr.simp_rep_valid[OF r] u f by auto
qed

section ‹‹ms_simp_cleanup_clauses› and ‹swf› (pure)›

text ‹Under ‹swf›, keeping the original clauses with mark 0 removes exactly
  the lazily removed ones (‹R›, freed, mark 1): the result is ‹swf› with
  ‹R = {}›.›
lemma cleanup_drop:
  assumes w: "swf H R X Z c"
  shows "filter (cu_keep c) (cls c) = filter (λr. r ∉ R) (cls c)"
proof (rule filter_cong[OF refl])
  fix r assume r: "r ∈ set (cls c)"
  note sw = swfD[OF w]
  show "cu_keep c r ⟷ r ∉ R"
  proof
    assume k: "cu_keep c r"
    show "r ∉ R"
    proof
      assume rR: "r ∈ R"
      have RR: "∀r∈R. r ∈ arefs (ar c) ∧ ¬ alive (ar c) r" using sw(6) unfolding SW5_def by (elim conjE) assumption
      have a: "r ∈ arefs (ar c)" "¬ alive (ar c) r" using RR rR by blast+
      have "alive (ar c) r" using SW5_mark_alive[OF sw(6) a(1)] k by (simp add: cu_keep_def cl_def)
      then show False using a(2) by simp
    qed
  next
    assume "r ∉ R"
    then have "r ∈ db_refs (drop_refs R c)" using r by (simp add: db_refs_drop)
    then show "cu_keep c r" using SW5_db_mark[OF sw(6)] by (simp add: cu_keep_def cl_def)
  qed
qed

lemma swf_cleanup:
  assumes w: "swf H R X Z c"
  shows "swf H {} X Z (c⦇cls := filter (cu_keep c) (cls c)⦈)"
proof -
  note sw = swfD[OF w]
  let ?d = "drop_refs R c"
  have e: "c⦇cls := filter (cu_keep c) (cls c)⦈ = ?d" by (simp add: cleanup_drop[OF w] drop_refs_def)
  have db: "db_refs ?d = db_refs (drop_refs R c)" by simp
  have S5: "SW5 {} X Z ?d"
  proof -
    have A0: "arena_wf' (ar c)" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A1: "∀s∈set (a_slots (ar c)). ¬ s_reloced s" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A2: "distinct (cls c @ lrn c)" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A3: "{r. alive (ar c) r} = db_refs (drop_refs R c) ∪ X ∪ Z" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A4: "X ∩ Z = {}" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A5: "X ∩ db_refs c = {}" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A6: "Z ∩ db_refs c = {}" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A7: "∀r∈set (cls c). ¬ c_learnt (cl c r)" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A8: "∀r∈set (lrn c). c_learnt (cl c r)" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A9: "∀r∈db_refs (drop_refs R c). 2 ≤ length (clits c r) ∧ distinct (map lit_var (clits c r)) ∧
                     (∀l∈set (clits c r). valid_lit (nv c) l) ∧ c_mark (cl c r) = 0" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A10: "∀r∈X. length (clits c r) = 1 ∧ ¬ c_learnt (cl c r) ∧ c_mark (cl c r) = 0" using sw(6) unfolding SW5_def by (elim conjE) assumption
    have A11: "∀s∈set (a_slots (ar c)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1" using sw(6) unfolding SW5_def by (elim conjE) assumption
    note A = A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11
    have dd: "distinct (cls ?d @ lrn ?d)" using A(3) by (auto simp: distinct_filter)
    have dbs: "db_refs ?d ⊆ db_refs c" by (auto simp: db_refs_def)
    show ?thesis unfolding SW5_def drop_refs_empty
      using A dd dbs by (auto simp: db_refs_drop)
  qed
  have "W0 ?d" using sw(1) by (simp add: W0_def dl_def drop_refs_def)
  moreover have "W1 ?d" using sw(2) W1_cong[of ?d c] by simp
  moreover have "W2 ?d" using sw(3) W2_cong[of ?d c] by simp
  moreover have "W3 ?d" using sw(4) W3_cong[of ?d c] by (simp add: drop_refs_def)
  moreover have "W8 ?d" using sw(10) W8_cong[of ?d c] by (simp add: drop_refs_def)
  moreover have "W9 ?d" using sw(11) bcp_W9_cong[of ?d c] by (simp add: drop_refs_def)
  moreover have "SWX (X ∪ Z) ?d" using sw(8) by (simp add: SWX_def)
  moreover have "SW11 H ?d" using sw(13) by (simp add: SW11_def)
  ultimately have "swf H {} X Z ?d"
    unfolding swf_def drop_refs_empty using sw(5,7,9,12) S5 by simp
  then show ?thesis using e by simp
qed

section ‹The simplifier scalars survive ‹ms_simp_cleanup_clauses› (‹sskeep›)›

lemma ssded_simp_map_dirty:
  "ssded q s (heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C s q)) s)"
proof -
  have "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C s q)) s) q =
        dirty_occ_C_update g (heap_MsSimpSolver_C s q)"
    by (rule heap_MsSimpSolver_C.read_write_same)
  then show ?thesis unfolding ssded_def
  proof (intro allI)
    fix ss
    assume e: "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C s q)) s) q =
        dirty_occ_C_update g (heap_MsSimpSolver_C s q)"
    have "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C s q)) s) q) ss
          = simp_scalars (dirty_occ_C_update g (heap_MsSimpSolver_C s q)) ss"
      using simp_scalars_heap[of "heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C s q)) s" q ss] e by simp
    also have "… = simp_scalars (heap_MsSimpSolver_C s q) ss" by (simp add: simp_scalars_def)
    also have "… = simp_scalars (dedicated_heap_MsSimpSolver_C s q) ss" by (rule simp_scalars_heap)
    finally show "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C s q)) s) q) ss =
          simp_scalars (dedicated_heap_MsSimpSolver_C s q) ss" .
  qed
qed

lemma sk_simp_map_dirty:
  "sskeep q i0 u ⟹ sskeep q i0 (heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update g (heap_MsSimpSolver_C u q)) u)"
  unfolding sskeep_def
  using ssded_simp_map_dirty[of q u g] ssded_trans
  by (simp add: sdisj_def heap_MsSimpSolver_C_map_def) blast

lemma simp_var'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ simp_var' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding simp_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma simp_var'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ simp_var' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_var'_sk]) auto

lemma ms_simp_clean_occ'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_clean_occ' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_clean_occ'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_clean_occ'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_clean_occ' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_clean_occ'_sk]) auto

lemma ms_simp_clean_all_occ'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_clean_all_occ' q ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_clean_all_occ'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(rule sk_simp_map_dirty)?›)
  apply (all ‹sk?›)
  done

lemma ms_simp_clean_all_occ'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_clean_all_occ' q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_clean_all_occ'_sk]) auto

lemma ms_simp_cleanup_clauses'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_cleanup_clauses' q ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_cleanup_clauses'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_cleanup_clauses'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_cleanup_clauses' q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_cleanup_clauses'_sk]) auto

lemma report_partial: "Q (Result ()) s ⟹ ms_report_garbage_collection' a b ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (simp add: ms_report_garbage_collection'_spec)

lemma ms_queue_get'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_get' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_queue_get'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_get'_sk]) auto

lemma ms_queue_set'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_set' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_set'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_queue_set'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_set' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_set'_sk]) auto

lemma ms_simp_reloc_all'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_reloc_all' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_reloc_all'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_reloc_all'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_reloc_all' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_reloc_all'_sk]) auto

lemma ms_simp_garbage_collect'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_garbage_collect' q ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_garbage_collect'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_garbage_collect'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_garbage_collect' q ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_garbage_collect'_sk]) auto

section ‹‹ms_simp_garbage_collect› after turn-off›

lemma cu_keep_xf[simp]: "cu_keep (c⦇ar := (ar c)⦇a_xfield := x⦈⦈) = cu_keep c"
  by (simp add: cu_keep_def[abs_def] cl_def)

lemma ssded_sym_trans: "ssded q s t ⟹ ssded q s u ⟹ ssded q t u"
  by (simp add: ssded_def)

text ‹The frame of the collection, seen from the base after cleanup: the
  relocation (‹gstep› on base and target), the move into the base arena and
  the release of the stack target give an ‹sstep› whose external region is
  the target struct.›
lemma gc_tail_sstep:
  assumes G: "gstep p ptr s3 {} u" and a3: "arena_fp s3 ptr = ptr_span ptr"
    and fr: "lframe (sfp u p ∪ arena_fp u ptr) u t" and sft: "sfp t p ⊆ sfp u p ∪ arena_fp u ptr"
    and lr: "lframe (ptr_span ptr) t t'" and sf': "sfp t' p = sfp t p" and dt: "ptr_span ptr ∩ sfp t p = {}"
  shows "sstep s3 p (ptr_span ptr) t'"
proof -
  obtain B where b: "sfresh s3 (sfp s3 p ∪ arena_fp s3 ptr) B" "lframe (sfp s3 p ∪ arena_fp s3 ptr ∪ B ∪ {}) s3 u"
      "sfp u p ∪ arena_fp u ptr ⊆ sfp s3 p ∪ arena_fp s3 ptr ∪ B"
    using G by (auto simp: gstep_def)
  let ?B = "B - ptr_span ptr"
  have L: "lframe (sfp s3 p ∪ ?B ∪ ptr_span ptr) s3 t'"
  proof -
    have "lframe ((sfp s3 p ∪ arena_fp s3 ptr ∪ B ∪ {}) ∪ (sfp u p ∪ arena_fp u ptr) ∪ ptr_span ptr) s3 t'"
      by (rule lframe_trans[OF lframe_trans[OF b(2) fr] lr])
    then show ?thesis by (rule lframe_mono) (use b(3) a3 in auto)
  qed
  have S: "sfresh s3 (sfp s3 p) ?B" using b(1) a3 by (auto simp: sfresh_def)
  have "sfp t' p ⊆ sfp s3 p ∪ ?B" using sft b(3) sf' dt a3 by blast
  then show ?thesis using sstepI[OF L _ S] by simp
qed

lemma ms_simp_garbage_collect'_off:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
  defines "c0 ≡ (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T. sr.simp_rep t q ((cleanup_eff ss)⦇sb := gc_reloc (clean_all_eff c0) ρ T⦈) ∧
         relinvX ((ar c0)⦇a_xfield := a_xfield (ar (sb ss))⦈) (db_refs c0) ρ T ∧
         a_xfield T = a_xfield (ar (sb ss)))))⦄"
proof -
  let ?c = "sb ss" let ?ss1 = "cleanup_eff ss" let ?c1 = "sb (cleanup_eff ss)"
  let ?S = "ar ?c" let ?xf = "a_xfield (ar ?c)"
  note sw0 = swfD[OF sw]
  have "arena_wf' ((ar ?c)⦇a_xfield := x⦈)" using sw0(6) unfolding SW5_def by simp
  then have aw: "arena_wfx (ar ?c)" unfolding arena_wfx_def by blast
  have ca: "set (cls ?c) ⊆ arefs (ar ?c)"
  proof -
    have "set (cls ?c) ⊆ db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ∪ R"
      by (auto simp: db_refs_drop)
    moreover have "db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ⊆ arefs (ar ?c)"
      using swf_reloc_hyps(11,12)[OF sw refl, of x "{}" id 0] by (auto simp: db_refs_def)
    moreover have "R ⊆ arefs (ar ?c)"
      using sw0(6) unfolding SW5_def by auto
    ultimately show ?thesis by blast
  qed
  have c1: "?c1 = ?c⦇cls := filter (cu_keep ?c) (cls ?c)⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c0_def c1)
  have sw1: "swf H {} X Z c0"
    using swf_cleanup[OF sw] unfolding e0 by simp
  have arc1: "ar ?c1 = ?S" using c1 by simp
  have Sc0: "(ar c0)⦇a_xfield := ?xf⦈ = ?S" by (simp add: c0_def arc1)
  have c0c1: "c0⦇ar := ?S⦈ = ?c1" by (simp add: c0_def c1)
  note CU = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk ms_simp_cleanup_clauses'_spec]
  have fl: "(extra_clause_field_C (arena_C (base_C (heap_MsSimpSolver_C s q))) ≠ 0) = ?xf"
    using solver_rep_arena[OF sr.simp_rep_base[OF r]]
    by (simp add: arena_rep_def heap_MsSolver_C_comp_reads)
  show ?thesis
    unfolding ms_simp_garbage_collect'_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal premises P for d ptr vs
    proof -
      let ?s1 = "heap_MsArena_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      let ?own = "ptr_val ptr"
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)" using P(2) by simp
      note sfa = stack_alloc_facts[OF al]
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using arena_stack_acquire[OF al, of vs] by simp_all
      have dps: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
      have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
        by (rule sr.simp_rep_frame[OF r A1(1)]) (use dps in blast)
      have v1: "IS_VALID(MsArena_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have sk1: "sskeep q s ?s1" by (rule sk_acq_MsArena_C[OF sskeep_refl[OF sd] P(2)])
      have fl1: "(extra_clause_field_C (heap_MsArena_C ?s1 (PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']))) ≠ 0) = ?xf"
      proof -
        have AR1: "arena_rep ?s1 (sar (bp q)) (ar ?c)" using solver_rep_arena[OF sr.simp_rep_base[OF conjunct1[OF r1]]] .
        show ?thesis unfolding base_arena_ptr using AR1 unfolding arena_rep_def by blast
      qed
      note INIT = runs_to_partial_runs_to_fuse[OF ms_arena_init'_sk[OF sk1]
                    runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF v1]]]
      show ?thesis
        apply (rule runs_to_weaken[OF INIT])
        subgoal premises Q for r2 s2
        proof -
          have rv: "r2 = Result ()" by (cases r2) (simp_all add: default_unit_def)
          have sk2: "sskeep q s s2" and i2: "arena_rep s2 ptr (empty_arena ?xf)" and af2: "arena_fp s2 ptr = ptr_span ptr"
            and f12: "lframe (ptr_span ptr) ?s1 s2" using Q fl1 by simp_all
          have ty2: "heap_typing s2 = d" using Q A1(2) by (auto simp: unchanged_typing_on_def equal_on_def fun_eq_iff)
          have L02: "lframe (ptr_span ptr) s s2" using lframe_trans[OF A1(1) f12] by simp
          have r2: "sr.simp_rep s2 q ss ∧ sr.ssfp s2 q = sr.ssfp s q"
            using sr.simp_rep_frame[OF conjunct1[OF r1] f12] dps r1 by auto
          note CU2 = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sk2]
                       ms_simp_cleanup_clauses'_spec[OF conjunct1[OF r2] _ aw ca]]
          show ?thesis
            unfolding rv
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF CU2])
            subgoal using ok .
            subgoal premises Q3 for r3 s3
            proof -
              have e3: "r3 = Result 1" and r3: "sr.simp_rep s3 q ?ss1" and st3: "simp_step q s2 s3" and sk3: "sskeep q s s3"
                using Q3 nf by simp_all
              obtain B3 where b3: "sfresh s2 (sr.ssfp s2 q) B3" "lframe (sr.ssfp s2 q ∪ B3) s2 s3"
                  "sr.ssfp s3 q ⊆ sr.ssfp s2 q ∪ B3"
                using st3 by (auto simp: simp_step_def)
              have a3: "arena_rep s3 ptr (empty_arena ?xf) ∧ arena_fp s3 ptr = arena_fp s2 ptr ∧ B3 ∩ arena_fp s3 ptr = {}"
                by (rule arena_rep_frame_sfresh[OF i2 b3(2) b3(1)]) (use dps r2 af2 in auto)
              have dps3: "ptr_span ptr ∩ sr.ssfp s3 q = {}" using b3(3) a3 af2 dps r2 by blast
              have ty3: "∀x∈ptr_span ptr. heap_typing s3 x = d x"
                using lframe_typing_out[OF b3(2)] dps r2 a3 af2 ty2 by blast
              have rb3: "solver_rep s3 (bp q) ?c1" by (rule sr.simp_rep_base[OF r3])
              have dt3: "arena_fp s3 ptr ∩ sfp s3 (bp q) = {}"
                using dps3 a3 af2 sr.sfp_ssfp[of s3 q] by blast
              have G3: "gstX (bp q) ptr ((ar c0)⦇a_xfield := ?xf⦈) {} id (empty_arena ?xf)
                          (c0⦇ar := gc_mark ((ar c0)⦇a_xfield := ?xf⦈) {} id ?own⦈) s3"
                unfolding gstX_def gc_mark_empty Sc0 c0c1
                using rb3 a3 dt3 relinvX_init[of ?S id ?xf] arc1 by (simp add: empty_arena_def)
              note RA = runs_to_partial_runs_to_fuse[OF ms_solver_reloc_all'_sk[OF sk3]
                          ms_solver_reloc_all'_swf[OF sw1 refl G3]]
              have uss: "s_use_simp ?ss1 = s_use_simp ss" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
              have nf1: "¬ failed ?c1" using nf c1 by simp
              have SR: "ms_simp_reloc_all' q ptr ∙ s3 ⦃λres t. t = s3 ∧ res = Result 1⦄"
                using ms_simp_reloc_all'_off[OF r3, of ptr] off uss nf1 by simp
              show ?thesis
                unfolding e3
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF SR])
                subgoal premises S4 for r4 s4
                  using S4
                  apply clarsimp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF RA])
                  subgoal premises Q5 for r5 t
                  proof -
                    consider (fail) "r5 = Result 0" "sskeep q s t" "gdead (bp q) ptr s3 t"
                      | (ok) R ρ T where "r5 = Result 1" "sskeep q s t"
                          "gstX (bp q) ptr (ar c0⦇a_xfield := ?xf⦈) R ρ T
                             ((gc_reloc (clean_all_eff c0) ρ T)⦇ar := gc_mark (ar c0⦇a_xfield := ?xf⦈) R ρ ?own⦈) t"
                          "R = db_refs c0" "gstep (bp q) ptr s3 {} t"
                      using Q5(3) by auto
                    then show ?thesis
                    proof cases
                      case fail
                      obtain T' where g: "Dead t (bp q)" "arena_rep t ptr T'" "arena_fp t ptr ∩ sfp t (bp q) = {}"
                          "gstep (bp q) ptr s3 {} t"
                        using fail(3) by (auto simp: gdead_def)
                      obtain c' where cu: "solver_rep t (bp q) c'" "failed c'" using g(1) by (auto simp: Dead_def)
                      note REL = runs_to_partial_runs_to_fuse[OF ms_arena_release'_sk[OF fail(2)] ms_arena_release'_spec_tk[OF g(2)]]
                      show ?thesis
                        using fail(1)
                        apply simp
                        apply runs_to_vcg
                        apply (rule runs_to_weaken[OF REL])
                        subgoal premises Q6 for r6 t6
                        proof -
                          have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                          have sk6: "sskeep q s t6" and fr6: "lframe (arena_fp t ptr) t t6" and k6: "GC.tkeep ptr t t6"
                            using Q6 by simp_all
                          have rt6: "solver_rep t6 (bp q) c' ∧ sfp t6 (bp q) = sfp t (bp q)"
                            by (rule solver_rep_frame[OF cu(1) fr6]) (use g(3) in blast)
                          have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                            using ty3 g(4) k6 by (auto simp: gstep_def GC.tkeep_def)
                          have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                          have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using rt6 g(3) spu by blast
                          have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule arena_stack_release_local[OF al tyt])
                          have rt7: "solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) c'"
                            using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 by blast
                          have sk7: "sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule sk_rel_MsArena_C[OF al sk6 sskeep_refl[OF sd]])
                          have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                          show ?thesis unfolding rv6
                            apply (simp only: case_exception_or_result_Result)
                            apply runs_to_vcg
                            using rvt sk7 rt7 cu(2) by (auto intro: DeadI)
                        qed
                        done
                    next
                      case ok
                      let ?cR = "gc_reloc (clean_all_eff c0) ρ T"
                      let ?cu = "?cR⦇ar := gc_mark (ar c0⦇a_xfield := ?xf⦈) R ρ ?own⦈"
                      have g: "solver_rep t (bp q) ?cu" "arena_rep t ptr T" "relinvX (ar c0⦇a_xfield := ?xf⦈) R ρ T"
                        "arena_fp t ptr ∩ sfp t (bp q) = {}" "a_xfield T = a_xfield (ar c0⦇a_xfield := ?xf⦈)"
                        using ok(3) by (simp_all add: gstX_def)
                      have au: "arena_rep t (sar (bp q)) (ar ?cu)" by (rule solver_rep_arena[OF g(1)])
                      have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                      have dmv: "ptr_span ptr ∩ arena_fp t (sar (bp q)) = {}"
                        using g(4) spu solver_arena_fp_sfp[of t "bp q"] by blast
                      note MV = runs_to_partial_runs_to_fuse[OF ms_arena_move'_sk[OF ok(2)]
                                  runs_to_partial_runs_to_fuse[OF ms_arena_move'_tk[OF au dmv] ms_arena_move'_solver[OF g(1) g(2) g(4)]]]
                      have hkR: "hooks ?cR = hooks ?c"
                      proof -
                        obtain W where W: "clean_all_eff c0 = c0⦇cst.wl := W, dirties := []⦈" using clean_all_swf(3)[OF sw1] by blast
                        show ?thesis using W c1 by (simp add: c0_def)
                      qed
                      have fin: "root_ptr_valid (heap_typing t6) ptr ∧
                          sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6) ∧
                          sr.simp_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) q (?ss1⦇sb := ?cR⦈)"
                        if mv: "sskeep q s t6 ∧ GC.tkeep ptr t t6 ∧ solver_rep t6 (bp q) (?cu⦇ar := T⦈) ∧
                          arena_rep t6 ptr (empty_arena (a_xfield T)) ∧
                          arena_fp t6 ptr = ptr_span ptr ∧ lframe (sfp t (bp q) ∪ arena_fp t ptr) t t6 ∧
                          sfp t6 (bp q) ⊆ sfp t (bp q) ∪ (arena_fp t ptr - ptr_span ptr)" for t6
                      proof -
                        let ?t7 = "heap_MsArena_C.stack_ptr_release 1 ptr t6"
                        have e: "?cu⦇ar := T⦈ = ?cR" by (simp add: gc_reloc_def)
                        have rt6: "solver_rep t6 (bp q) ?cR" using mv e by simp
                        have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                          using ty3 ok(5) mv by (auto simp: gstep_def GC.tkeep_def)
                        have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using mv g(4) spu by blast
                        have lr: "lframe (ptr_span ptr) t6 ?t7" by (rule arena_stack_release_local[OF al tyt])
                        have rt7: "solver_rep ?t7 (bp q) ?cR ∧ sfp ?t7 (bp q) = sfp t6 (bp q)"
                          using solver_rep_frame[OF rt6 lr] dt6 by blast
                        have sk7: "sskeep q s ?t7" by (rule sk_rel_MsArena_C[OF al conjunct1[OF mv] sskeep_refl[OF sd]])
                        have a3': "arena_fp s3 ptr = ptr_span ptr" using a3 af2 by simp
                        have st: "sstep s3 (bp q) (ptr_span ptr) ?t7"
                          by (rule gc_tail_sstep[OF ok(5) a3']) (use mv rt7 dt6 lr in auto)
                        have dX: "ptr_span ptr ∩ sr.sofp s3 q = {}" using dps3 sr.sofp_ssfp[of s3 q] by blast
                        have sd7: "ssded q s3 ?t7" by (rule ssded_sym_trans[OF sskeep_ssded[OF sk3] sskeep_ssded[OF sk7]])
                        have hk: "coll_hook (hooks ?cR) ≠ 0 ⟶ coll_ctx (hooks ?cR) = ptr_val q"
                          using sr.simp_rep_ctx[OF r] hkR by simp
                        note K = sr.simp_rep_core_step[OF r3 st conjunct1[OF rt7] dX sd7 hk]
                        have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                        show ?thesis using K rvt sk7 by simp
                      qed
                      have rel: "relinvX (ar c0) (db_refs c0) ρ T ∧ a_xfield T = ?xf"
                        using g(3,5) ok(4) by simp
                      show ?thesis
                        using ok(1)
                        supply ms_report_garbage_collection'_spec[THEN iffD2, runs_to_vcg] ms_wrap_int'_Some[simp]
                        apply (simp only: base_arena_ptr)
                        apply simp
                        apply runs_to_vcg
                        subgoal using sdisj_valid[OF sskeep_sdisj[OF ok(2)]] by simp
                        subgoal by (rule arena_rep_valid[OF g(2)])
                        subgoal by (rule runs_to_weaken[OF MV[folded base_arena_ptr]]) (use fin rel in ‹auto simp: default_unit_def›)
                        subgoal by (rule runs_to_weaken[OF MV[folded base_arena_ptr]]) (use fin rel in ‹auto simp: default_unit_def›)
                        done
                    qed
                  qed
                  done
                done
            qed
            done
        qed
        done
    qed
    done
qed

section ‹Turn-off: ‹swf› up to the extra-field flag (‹swfx›) and the final collection›

text ‹On the turn-off path (‹minisat_simp.c:764-780›) the flag
  ‹extra_clause_field› is cleared before the collection, which breaks
  ‹arena_wf'› (finding SR2); everything else of ‹swf› is kept.  ‹swfx› is
  ‹swf› for some value of the flag.›
definition swfx :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ bool" where
  "swfx H R X Z c ⟷ (∃x. swf H R X Z (c⦇ar := (ar c)⦇a_xfield := x⦈⦈))"

lemma swf_swfx: "swf H R X Z c ⟹ swfx H R X Z c"
  unfolding swfx_def by (rule exI[of _ "a_xfield (ar c)"]) simp

lemma swfx_flag: "swfx H R X Z c ⟹ swfx H R X Z (c⦇ar := (ar c)⦇a_xfield := y⦈⦈)"
  unfolding swfx_def by simp

text ‹The final collection of the turn-off path, through
  ‹ms_simp_garbage_collect›: on success the base is ‹swf› with no lazily
  removed clause, no dummy unit and no zombie, its arena is compact and has no
  extra field, and it is ‹solver_wf› once the collect hook is cleared (C
  change A8, the next statement of ‹ms_simp_eliminate›).›
theorem ms_simp_garbage_collect'_turn_off:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss" and nx: "¬ a_xfield (ar (sb ss))"
    and sw: "swfx H R X Z (sb ss)"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃cR. sr.simp_rep t q ((cleanup_eff ss)⦇sb := cR⦈) ∧
         swf H {} {} {} cR ∧ arena_compact (ar cR) ∧ ¬ a_xfield (ar cR) ∧ hooks cR = hooks (sb ss) ∧
         (coll_hook (hooks (sb ss)) = 0 ⟶ solver_wf cR))))⦄"
proof -
  obtain x where swx: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)" using sw by (auto simp: swfx_def)
  let ?c0 = "(sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  have c1: "sb (cleanup_eff ss) = (sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "?c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c1)
  have sw1: "swf H {} X Z ?c0" using swf_cleanup[OF swx] unfolding e0 by simp
  have succ: "sr.simp_rep t q ((cleanup_eff ss)⦇sb := cR⦈) ∧
         swf H {} {} {} cR ∧ arena_compact (ar cR) ∧ ¬ a_xfield (ar cR) ∧ hooks cR = hooks (sb ss) ∧
         (coll_hook (hooks (sb ss)) = 0 ⟶ solver_wf cR)"
    if R: "sr.simp_rep t q ((cleanup_eff ss)⦇sb := gc_reloc (clean_all_eff ?c0) ρ T⦈)"
      and I: "relinvX ((ar ?c0)⦇a_xfield := a_xfield (ar (sb ss))⦈) (db_refs ?c0) ρ T"
      and xT: "a_xfield T = a_xfield (ar (sb ss))"
      and cR: "cR = gc_reloc (clean_all_eff ?c0) ρ T" for t ρ T cR
  proof -
    have nT: "¬ a_xfield T" using xT nx by simp
    note TO = gc_reloc_turn_off[OF sw1 I nT]
    obtain W where W: "clean_all_eff ?c0 = ?c0⦇cst.wl := W, dirties := []⦈" using clean_all_swf(3)[OF sw1] by blast
    have hk: "hooks cR = hooks (sb ss)" using W c1 cR by simp
    show ?thesis using R TO nT hk cR c1 by simp
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_garbage_collect'_off[OF r off nf sd ok swx]])
    apply (elim conjE disjE exE)
    subgoal by blast
    subgoal for res t ρ T using succ[OF _ _ _ refl, of t ρ T] by blast
    done
qed


section ‹Dispatch through the collect hook›

text ‹‹ms_solver_garbage_collect› on the embedded base with the simplifier's
  hook installed calls ‹simp_collect_hook› (closed-world dispatch
  ‹collect_hook.𝒫 = map_of_default ⊤ [(core.simp_collect_hook,
  simp_collect_hook')]›), whose context is the simplifier struct; that in
  turn runs ‹ms_simp_garbage_collect›.›
lemma ms_solver_garbage_collect'_hook:
  assumes r: "sr.simp_rep s q ss" and nf: "¬ failed (sb ss)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
    and G: "ms_simp_garbage_collect' q ∙ s ⦃Q⦄"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃Q⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  note F = solver_rep_scalars_heap[OF rb, unfolded scalars_fields_def]
  have hp: "ptr_val (collect_hook_C (heap_MsSolver_C s (bp q))) = ptr_val core.simp_collect_hook" using F h by simp
  then have he: "collect_hook_C (heap_MsSolver_C s (bp q)) = core.simp_collect_hook"
    by (cases "collect_hook_C (heap_MsSolver_C s (bp q))", cases "core.simp_collect_hook") simp
  have hnn: "collect_hook_C (heap_MsSolver_C s (bp q)) ≠ NULL"
  proof
    assume "collect_hook_C (heap_MsSolver_C s (bp q)) = NULL"
    then have "ptr_val (collect_hook_C (heap_MsSolver_C s (bp q))) = 0" by simp
    then show False using hp h hn by simp
  qed
  have cp: "ptr_val (collect_context_C (heap_MsSolver_C s (bp q))) = ptr_val q"
    using F sr.simp_rep_ctx[OF r hn] by simp
  have cq: "PTR_COERCE(unit → MsSimpSolver_C) (collect_context_C (heap_MsSolver_C s (bp q))) = q"
    using cp by (cases "collect_context_C (heap_MsSolver_C s (bp q))", cases q) simp
  show ?thesis
    unfolding ms_solver_garbage_collect'_def ms_solver_garbage_collect.solver.collect_hook.𝒫_def
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rb] .
    subgoal using bcp_failed_read[OF rb] nf by simp
    subgoal
      unfolding simp_collect_hook'_def cq
      apply runs_to_vcg
      subgoal using sr.simp_rep_valid[OF r] .
      using G by simp
    subgoal using he by simp
    subgoal using hnn by simp
    done
qed

text ‹‹ms_solver_check_garbage› in simplifier mode: no collection, a failure
  (negative fraction), or the simplifier collection.›
lemma ms_solver_check_garbage'_hook:
  assumes r: "sr.simp_rep s q ss" and nf: "¬ failed (sb ss)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
    and G: "ms_simp_garbage_collect' q ∙ s ⦃λr t. (r = Result 0 ∨ r = Result 1) ∧ Q r t⦄" and FA: "solver_fail' (bp q) ∙ s ⦃Q⦄" and Q1: "Q (Result 1) s"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ⦃Q⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  note GC = ms_solver_garbage_collect'_hook[OF r nf h hn G]
  show ?thesis
    unfolding ms_solver_check_garbage'_def
    supply ms_real_from_uint64'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal using bcp_failed_read[OF rb] nf by simp
    subgoal by (rule FA)
    subgoal by (rule runs_to_weaken[OF GC]) (auto simp: default_unit_def)
    subgoal using Q1 by simp
    done
qed

text ‹The turn-off collection as the C calls it: ‹ms_solver_garbage_collect›
  on the base, dispatching to the simplifier (‹minisat_simp.c:778›).›
corollary ms_solver_garbage_collect'_turn_off:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss" and nx: "¬ a_xfield (ar (sb ss))"
    and sw: "swfx H R X Z (sb ss)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃cR. sr.simp_rep t q ((cleanup_eff ss)⦇sb := cR⦈) ∧
         swf H {} {} {} cR ∧ arena_compact (ar cR) ∧ ¬ a_xfield (ar cR) ∧ hooks cR = hooks (sb ss) ∧
         (coll_hook (hooks (sb ss)) = 0 ⟶ solver_wf cR))))⦄"
  by (rule ms_solver_garbage_collect'_hook[OF r nf h hn ms_simp_garbage_collect'_turn_off[OF r off nf sd ok nx sw]])

end
