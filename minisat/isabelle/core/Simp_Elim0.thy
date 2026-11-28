(* WP5 Simp_Elim, interface facts for ms_simp_eliminate_var' (c/minisat_simp.c):
   - removal at decision level 0 (the locked-clause premise of
     ms_simp_remove_clause'_full; copy of Simp_Subsume's lk_root);
   - caller-owned memory (the stack vectors positive/negative/resolvent and the
     out cells) survives every simplifier step (frame_rep keep lemmas);
   - the A13 copies between the base's add_tmp and the stack-local resolvent;
   - pushes, init and clear of stack MsCRefVecs next to the simplifier;
   - the parametric hypotheses for what is not yet proved elsewhere:
     occurrence-pointer stability (ocp_hyp, in akeep form), the frame of a
     failing removal (rmf_hyp) and backward subsumption (bsub_hyp). *)
theory Simp_Elim0
  imports SAddClause_Full Simp_Record
begin

section ‹Removal at decision level 0›

lemma lv_root_tlim_e: "W2 cs ⟹ tlim cs = [] ⟹ l ∈ set (trail cs) ⟹ lv cs (lit_var l) = 0"
  by (auto simp: W2_def lv_def level_at_def dl_def in_set_conv_nth)

lemma lk_root_e: "swf H R X Z cs ⟹ tlim cs = [] ⟹ locked cs x ⟹ lv cs (lit_var (clits cs x ! 0)) = 0"
  by (auto simp: locked_def true_lit_def intro: lv_root_tlim_e[OF swfD(3)])

section ‹Caller-owned memory across simplifier steps›

context frame_rep
begin

lemma keep_sfresh:
  assumes r: "rep s v x" and f: "sfresh s A B" and fr: "lframe (A ∪ B ∪ X) s t" and d: "fp s v ∩ (A ∪ X) = {}"
  shows "rep t v x ∧ fp t v = fp s v ∧ fp s v ∩ B = {}"
proof -
  have dB: "fp s v ∩ B = {}" using f d typed[OF r] stack[OF r] by (fastforce simp: sfresh_def)
  have "(A ∪ B ∪ X) ∩ fp s v = {}" using d dB by blast
  then show ?thesis using frame[OF r fr] dB by blast
qed

lemma keep_simp_step:
  assumes r: "rep s v x" and st: "simp_step q s t" and d: "fp s v ∩ sr.ssfp s q = {}"
  shows "rep t v x ∧ fp t v = fp s v ∧ fp t v ∩ sr.ssfp t q = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: simp_step_def)
  have "lframe (sr.ssfp s q ∪ B ∪ {}) s t" using b(2) by simp
  note k = keep_sfresh[OF r b(1) this]
  show ?thesis using k d b(3) by auto
qed

lemma keep_xstep:
  assumes r: "rep s v x" and st: "xstep q Y s t" and d: "fp s v ∩ (sr.ssfp s q ∪ Y) = {}"
  shows "rep t v x ∧ fp t v = fp s v ∧ fp t v ∩ sr.ssfp t q = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ Y) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: xstep_def)
  note k = keep_sfresh[OF r b(1,2) d]
  show ?thesis using k d b(3) by auto
qed

lemma keep_nstep:
  assumes r: "rep s v x" and st: "nstep q Y s t" and d: "fp s v ∩ (sr.ssfp s q ∪ Y) = {}"
  shows "rep t v x ∧ fp t v = fp s v ∧ fp t v ∩ sr.ssfp t q = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ Y) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: nstep_def)
  note k = keep_sfresh[OF r b(1,2) d]
  show ?thesis using k d b(3) by auto
qed

lemma keep_sastep:
  assumes r: "rep s v x" and st: "sastep q lp Y s t" and d: "fp s v ∩ (sr.ssfp s q ∪ int.fp s lp ∪ Y) = {}"
  shows "rep t v x ∧ fp t v = fp s v ∧ fp t v ∩ (sr.ssfp t q ∪ int.fp t lp) = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q ∪ int.fp s lp) B" "lframe (sr.ssfp s q ∪ int.fp s lp ∪ B ∪ Y) s t"
      "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B"
    using st by (auto simp: sastep_def)
  note k = keep_sfresh[OF r b(1,2)]
  have k': "rep t v x ∧ fp t v = fp s v ∧ fp s v ∩ B = {}" by (rule k) (use d in blast)
  show ?thesis using k' d b(3) by auto
qed

end

text ‹The same for an addressable cell (an out pointer on the stack).›
lemma cell_keep_sfresh:
  fixes p :: "'a::mem_type ptr"
  assumes ty: "∀y∈ptr_span p. fst (heap_typing s y) ∧ y ∉ stack_free (heap_typing s)"
    and f: "sfresh s A B" and d: "ptr_span p ∩ A = {}"
  shows "ptr_span p ∩ B = {}"
  using ty f d by (fastforce simp: sfresh_def)

section ‹The A13 copies between ‹add_tmp› and the stack-local resolvent›

text ‹‹ms_vec_copy(&base->add_tmp, &resolvent)›.›
lemma ev_copy_in:
  assumes r: "sr.simp_rep s q ss" and il: "irep s lp Wl" and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
  shows "ms_vec_copy' (ivp (bp q) IAddTmp) lp ∙ s ⦃λres t.
     (res = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ irep t lp (iget IAddTmp (sb ss)) ∧
        int.fp t lp ∩ sr.ssfp t q = {} ∧ lframe (int.fp s lp ∪ int.blk t lp) s t ∧
        fresh_in s (int.fp s lp) (int.blk t lp)) ∨
     (res = Result 0 ∧ t = s)⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  let ?a = "ivp (bp q) IAddTmp"
  have ra: "int.rep s ?a (map word_of_int (iget IAddTmp (sb ss)))" and ia: "irange (iget IAddTmp (sb ss))"
    using solver_rep_ivec_rep[OF rb, of IAddTmp] by simp_all
  have fa: "int.fp s ?a ⊆ sr.ssfp s q" using cfp_sfp[of s "bp q" "CI IAddTmp"] sr.sfp_ssfp[of s q] by simp
  have dis: "int.fp s ?a ∩ int.fp s lp = {}" using fa dl by blast
  have ne: "?a ≠ lp" using dis ptr_span_self[of lp] by (auto simp: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_copy'_spec[OF ra irep_rep[OF il] dis]])
    subgoal for res t
    proof (cases "res = Result 1")
      case True
      assume P: "if ?a = lp then res = Result 1 ∧ t = s
        else res = Result 1 ∧ int.rep t lp (map word_of_int (iget IAddTmp (sb ss))) ∧
             int.rep t ?a (map word_of_int (iget IAddTmp (sb ss))) ∧ int.fp t ?a = int.fp s ?a ∧
             lframe (int.fp s lp ∪ int.blk t lp) s t ∧ fresh_in s (int.fp s lp) (int.blk t lp) ∨
             res = Result 0 ∧ t = s"
      have Q: "int.rep t lp (map word_of_int (iget IAddTmp (sb ss))) ∧
               lframe (int.fp s lp ∪ int.blk t lp) s t ∧ fresh_in s (int.fp s lp) (int.blk t lp)"
        using P ne True by auto
      have dA: "(int.fp s lp ∪ int.blk t lp) ∩ sr.ssfp s q = {}"
        using dl Q sr.simp_rep_typed[OF r] by (fastforce simp: fresh_in_def)
      note R = sr.simp_rep_frame[OF r conjunct1[OF conjunct2[OF Q]] dA]
      have "int.fp t lp ∩ sr.ssfp t q = {}" using dA R by (auto simp: int.fp_def)
      then show ?thesis using True Q R ia by (simp add: irep_def)
    next
      case False
      assume P: "if ?a = lp then res = Result 1 ∧ t = s
        else res = Result 1 ∧ int.rep t lp (map word_of_int (iget IAddTmp (sb ss))) ∧
             int.rep t ?a (map word_of_int (iget IAddTmp (sb ss))) ∧ int.fp t ?a = int.fp s ?a ∧
             lframe (int.fp s lp ∪ int.blk t lp) s t ∧ fresh_in s (int.fp s lp) (int.blk t lp) ∨
             res = Result 0 ∧ t = s"
      then show ?thesis using False ne by auto
    qed
    done
qed

text ‹‹ms_vec_copy(&resolvent, &base->add_tmp)› (the copy back).›
lemma ev_copy_back:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and il: "irep s lp W"
    and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
  shows "ms_vec_copy' lp (ivp (bp q) IAddTmp) ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇sb := iupd IAddTmp (λ_. W) (sb ss)⦈) ∧ simp_step q s t ∧
        irep t lp W ∧ int.fp t lp = int.fp s lp ∧ int.fp t lp ∩ sr.ssfp t q = {}) ∨
      (res = Result 0 ∧ t = s))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  let ?a = "ivp (bp q) IAddTmp"
  have ra: "int.rep s ?a (map word_of_int (iget IAddTmp (sb ss)))"
    using solver_rep_ivec_rep[OF rb, of IAddTmp] by simp_all
  have fa: "int.fp s ?a ⊆ sr.ssfp s q" using cfp_sfp[of s "bp q" "CI IAddTmp"] sr.sfp_ssfp[of s q] by simp
  have dis: "int.fp s lp ∩ int.fp s ?a = {}" using fa dl by blast
  have ne: "lp ≠ ?a" using dis ptr_span_self[of lp] by (auto simp: int.fp_def)
  have iw: "irange W" using il by (simp add: irep_def)
  note F1 = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_sd[OF ra solver_rep_valid[OF rb] solver_rep_ivec_dj[OF rb], of lp]
              ms_vec_copy'_spec[OF irep_rep[OF il] ra dis]]
  note F2 = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_sk[OF k, of lp ?a] F1]
  show ?thesis
    apply (rule runs_to_weaken[OF F2])
    subgoal for res t
    proof (elim conjE)
      assume kt: "sskeep q inz t" and de: "sd_eq (bp q) s t"
        and P: "if lp = ?a then res = Result 1 ∧ t = s
          else res = Result 1 ∧ int.rep t ?a (map word_of_int W) ∧ int.rep t lp (map word_of_int W) ∧
               int.fp t lp = int.fp s lp ∧ lframe (int.fp s ?a ∪ int.blk t ?a) s t ∧
               fresh_in s (int.fp s ?a) (int.blk t ?a) ∨
               res = Result 0 ∧ t = s"
      show ?thesis
      proof (cases "res = Result 1")
        case True
        have Q: "int.rep t ?a (map word_of_int W) ∧ int.rep t lp (map word_of_int W) ∧
               int.fp t lp = int.fp s lp ∧ lframe (int.fp s ?a ∪ int.blk t ?a) s t ∧
               fresh_in s (int.fp s ?a) (int.blk t ?a)" using P ne True by auto
        have sd: "ssded q s t" using k kt by (simp add: sskeep_def ssded_def)
        have new: "irep t ?a W" using Q iw by (simp add: irep_def)
        note A = addtmp_step[OF r conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF Q]]]]
                   conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF Q]]]] new _ de sd]
        have A': "sr.simp_rep t q (ss⦇sb := iupd IAddTmp (λ_. W) (sb ss)⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ int.blk t ?a"
          by (rule A) blast
        have sf: "sfresh s (sr.ssfp s q) (int.blk t ?a)"
          by (rule sfresh_mono[OF fresh_in_sfresh[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF Q]]]]] fa subset_refl])
        have frs: "lframe (sr.ssfp s q ∪ int.blk t ?a) s t"
          by (rule lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF Q]]]]]) (use fa in blast)
        have st: "simp_step q s t" unfolding simp_step_def using sf frs A' by blast
        have lB: "int.fp s lp ∩ int.blk t ?a = {}"
          using Q dis irep_fr.typed[OF il] by (fastforce simp: fresh_in_def)
        have dt: "int.fp t lp ∩ sr.ssfp t q = {}" using A' lB dl Q by blast
        show ?thesis using True kt A' st Q iw dt by (simp add: irep_def)
      next
        case False
        then show ?thesis using P ne kt by auto
      qed
    qed
    done
qed

section ‹Stack-local ‹MsCRefVec›s next to the simplifier›

lemma ev_cv_push:
  assumes r: "sr.simp_rep s q ss" and cv: "cref.rep s v xs" and d: "cref.fp s v ∩ sr.ssfp s q = {}"
  shows "ms_cref_vec_push' v x ∙ s ⦃λres t.
     (res = Result 1 ∧ cref.rep t v (xs @ [x]) ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧
        cref.fp t v ∩ sr.ssfp t q = {} ∧ lframe (cref.fp s v ∪ cref.blk t v) s t ∧
        fresh_in s (cref.fp s v) (cref.blk t v)) ∨
     (res = Result 0 ∧ t = s)⦄"
  apply (rule runs_to_weaken[OF ms_cref_vec_push'_spec[OF cv, of x]])
  subgoal for res t
  proof (elim disjE conjE)
    assume R: "res = Result 1" and c: "cref.rep t v (xs @ [x])" and fr: "lframe (cref.fp s v ∪ cref.blk t v) s t"
      and fi: "fresh_in s (cref.fp s v) (cref.blk t v)"
    have dA: "(cref.fp s v ∪ cref.blk t v) ∩ sr.ssfp s q = {}"
      using d fi sr.simp_rep_typed[OF r] by (fastforce simp: fresh_in_def)
    note S = sr.simp_rep_frame[OF r fr dA]
    have "cref.fp t v ∩ sr.ssfp t q = {}" using dA S by (auto simp: cref.fp_def)
    then show ?thesis using R c fr fi S by simp
  qed simp
  done

lemma ev_cv_init:
  assumes r: "sr.simp_rep s q ss" and v: "IS_VALID(MsCRefVec_C) s v" and d: "ptr_span v ∩ sr.ssfp s q = {}"
  shows "ms_cref_vec_init' v ∙ s ⦃λres t. cref.rep t v [] ∧ cref.blk t v = {} ∧ lframe (ptr_span v) s t ∧
     sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ cref.fp t v ∩ sr.ssfp t q = {}⦄"
  apply (rule runs_to_weaken[OF ms_cref_vec_init'_spec[OF v]])
  subgoal for res t
  proof (elim conjE)
    assume c: "cref.rep t v []" and b: "cref.blk t v = {}" and fr: "lframe (ptr_span v) s t"
    note S = sr.simp_rep_frame[OF r fr d]
    have "cref.fp t v ∩ sr.ssfp t q = {}" using d S b by (simp add: cref.fp_def Int_commute)
    then show ?thesis using c b fr S by simp
  qed
  done

lemma ev_cv_clear:
  assumes r: "sr.simp_rep s q ss" and cv: "cref.rep s v xs" and d: "cref.fp s v ∩ sr.ssfp s q = {}"
  shows "ms_cref_vec_clear' v 1 ∙ s ⦃λres t. cref.rep t v [] ∧ cref.blk t v = {} ∧ lframe (cref.fp s v) s t ∧
     sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q⦄"
  apply (rule runs_to_weaken[OF ms_cref_vec_clear'_spec[OF cv, of 1]])
  subgoal for res t
  proof -
    assume P: "if (1::8 word) = 0 then cref.rep t v [] ∧ cref.blk t v = cref.blk s v ∧ lframe (ptr_span v) s t
      else cref.rep t v [] ∧ cref.blk t v = {} ∧ lframe (cref.fp s v) s t ∧
          (∀x ∈ cref.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsCRefVec_C.data_C (heap_MsCRefVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s v))) = None)"
    then have c: "cref.rep t v []" "cref.blk t v = {}" "lframe (cref.fp s v) s t" by simp_all
    note S = sr.simp_rep_frame[OF r c(3) d]
    show ?thesis using c S by simp
  qed
  done

section ‹Typing of stack-local ‹MsCRefVec›s (for the release guards)›

lemma ty_realloc_c:
  assumes rep: "cref.rep s v xs" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ cref.blk s v = {}"
      and post: "cref.realloc_post (MsCRefVec_C.data_C (heap_MsCRefVec_C s v)) n s q t" and q: "q ≠ NULL" and n: "0 < n"
  shows "tyeq X s t"
proof -
  let ?p = "MsCRefVec_C.data_C (heap_MsCRefVec_C s v)"
  let ?NB = "{ptr_val q ..+ n * size_of TYPE(32 word)}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)) * size_of TYPE(32 word)"
    by (rule cref.rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = cref.blk s v" by (simp add: osz cref.blk_def)
  have P: "lframe (cref.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
          "∀x ∈ ?NB. x ∈ cref.blk s v ∨ ¬ fst (heap_typing s x)"
    using post q unfolding cref.realloc_post_def Let_def ob by blast+
  have qin: "ptr_val q ∈ ?NB" using n by (auto simp: intvl_def intro!: exI[of _ 0])
  have pin: "?p ≠ NULL ⟹ ptr_val ?p ∈ cref.blk s v" by (rule cref.rep_data_in_blk[OF rep])
  have "X ∩ (cref.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) = {}"
  proof -
    { fix x assume x: "x ∈ X"
      have "x ∉ cref.blk s v" using x dj by blast
      moreover have "x ∉ ?NB" using x X P(2) ‹x ∉ cref.blk s v› by blast
      moreover have "x ≠ ptr_val q" using qin ‹x ∉ ?NB› by blast
      moreover have "?p ≠ NULL ⟹ x ≠ ptr_val ?p" using pin ‹x ∉ cref.blk s v› by blast
      ultimately have "x ∉ cref.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}" by auto }
    then show ?thesis by blast
  qed
  then show ?thesis by (rule tyeq_lframe[OF P(1)])
qed

lemma ms_cref_vec_reserve'_ty:
  assumes rep: "cref.rep s v xs" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ cref.blk s v = {}"
  shows "ms_cref_vec_reserve' v mc ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_cref_vec_reserve'_def fold_crefs_L if_less_max limit_cref
  supply realloc_crefs_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def; fail)?›)
  subgoal by (rule cref.rep_realloc_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p
    by (rule ty_realloc_c[OF rep X dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "tyeq X s t"
      apply (rule ty_realloc_c[OF rep X dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: tyeq_def)
  qed
  done

lemma ms_cref_vec_push'_ty:
  assumes rep: "cref.rep s v xs" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ cref.blk s v = {}"
  shows "ms_cref_vec_push' v x ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_cref_vec_push'_def
  supply runs_to_partial_weaken[OF ms_cref_vec_reserve'_ty[OF rep X dj], runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def)?›)
  done

section ‹The cached occurrence list ‹list = &occurs[v].refs››

lemma oref_ssfp:
  assumes r: "sr.simp_rep s q ss" and i: "i < length (s_occ ss)"
  shows "cref.fp s (oref s (socc q) i) ⊆ sr.ssfp s q"
proof -
  note OR = sr_simp_rep_occ[OF r]
  have of: "occ_fp s (socc q) ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r, of SOcc] sr.sofp_ssfp[of s q] by simp
  have io: "i < osize s (socc q)" using i occ_rep_len[OF OR] by simp
  have ic: "i < ocap s (socc q)" using i occ_rep_cap[OF OR] by simp
  have b1: "cref.blk s (oref s (socc q) i) ⊆ occ_fp s (socc q)" using io by (auto simp: occ_fp_def)
  have b2: "ptr_span (oref s (socc q) i) ⊆ occ_fp s (socc q)"
    using oref_span_blk[OF ic] occ_fp_occv[of s "socc q"] by (auto simp: occv.fp_def)
  show ?thesis using b1 b2 of by (auto simp: cref.fp_def)
qed

text ‹With the occurrence pointer unchanged since ‹s›, the list pointer computed
  in ‹s› still addresses the current refs vector of ‹v›.›
lemma oref_entry:
  assumes r: "sr.simp_rep t q ss" and od: "odata t (socc q) = odata s (socc q)" and i: "i < length (s_occ ss)"
  shows "cref.rep t (oref s (socc q) i) (fst (s_occ ss ! i))"
  using occ_rep_entry[OF sr_simp_rep_occ[OF r] i] od by simp

section ‹Parametric hypotheses›

text ‹Occurrence-pointer stability, in the form of the ‹akeep› lemmas of
  Simp_Strengthen2 (a state predicate relative to an anchor ‹inz›, kept by every
  callee in every outcome).  The base calls (‹set_decision_var›, the write of
  ‹eliminated[v]›) and the vector operations on caller-owned vectors keep the
  pointer by their frames (‹heap_MsOccurrenceVec_C_lframe›) and are not listed.›
definition okeep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "okeep q inz t ≡ sdisj q t ∧ odata t (socc q) = odata inz (socc q)"

text ‹Not ‹sskeep›: its ‹ssded› part fixes the simplifier scalars, but
  ‹merge_size›/‹merge› increment ‹merges›, backward subsumption sets
  ‹bwdsub_assigns› and the elimination increments ‹eliminated_vars›.  Only the
  side condition ‹sdisj› is kept; a base call gets its ‹ssded› from
  ‹sskeep_refl› at the call.›

definition ocp_hyp :: "MsSimpSolver_C ptr ⇒ bool" where
  "ocp_hyp q ⟷
     (∀(inz::lifted_globals) s v. okeep q inz s ⟶ ms_simp_clean_occ' q v ∙ s ?⦃λ_ t. okeep q inz t⦄) ∧
     (∀(inz::lifted_globals) s l l' v sz out. okeep q inz s ⟶
        ptr_span (PTR_COERCE(32 signed word → 32 word) sz) ∩ ptr_span (socc q) = {} ⟶ ptr_span out ∩ ptr_span (socc q) = {} ⟶
        ms_simp_merge_size' q l l' v sz out ∙ s ?⦃λ_ t. okeep q inz t⦄) ∧
     (∀(inz::lifted_globals) s l l' v out. okeep q inz s ⟶ ptr_span out ∩ ptr_span (socc q) = {} ⟶
        ms_simp_merge' q l l' v (ivp (bp q) IAddTmp) out ∙ s ?⦃λ_ t. okeep q inz t⦄) ∧
     (∀(inz::lifted_globals) s var x. okeep q inz s ⟶ simp_record_clause' q var x ∙ s ?⦃λ_ t. okeep q inz t⦄) ∧
     (∀(inz::lifted_globals) s lt. okeep q inz s ⟶ simp_record_literal' q lt ∙ s ?⦃λ_ t. okeep q inz t⦄) ∧
     (∀(inz::lifted_globals) s x. okeep q inz s ⟶ ms_simp_remove_clause' q x ∙ s ?⦃λ_ t. okeep q inz t⦄) ∧
     (∀(inz::lifted_globals) s lp out. okeep q inz s ⟶ ptr_span out ∩ ptr_span (socc q) = {} ⟶
        int.fp s lp ∩ ptr_span (socc q) = {} ⟶ ms_simp_add_clause' q lp out ∙ s ?⦃λ_ t. okeep q inz t⦄)"

text ‹The frame of ‹ms_simp_remove_clause'› in every outcome (its total spec
  ‹ms_simp_remove_clause'_full› has no frame in the failure outcome; the caller's
  stack vectors must survive it to be released).  Precondition as in
  ‹ms_simp_remove_clause'_spec_k› (‹swf› and the lengths, not ‹simp_wf_full›):
  the elimination removes several clauses in a row, and ‹simp_wf_full› does not
  hold between two of these removals.›
definition rmf_hyp :: "MsSimpSolver_C ptr ⇒ bool" where
  "rmf_hyp q ⟷ (∀s ss (inz::lifted_globals) H R X Z x.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ swf H R X Z (sb ss) ⟶ s_use_simp ss ⟶
     simp_lens ss ⟶ tlim (sb ss) = [] ⟶ length (s_occ ss) = nv (sb ss) ⟶ nv (sb ss) ≤ length (s_frozen ss) ⟶
     nv (sb ss) ≤ length (s_elim ss) ⟶ x ∈ set (cls (sb ss)) ⟶ x ∉ R ⟶ ms_simp_remove_clause' q x ∙ s ?⦃λ_ t. simp_step q s t⦄)"

text ‹Backward subsumption (Simp_Subsume has no main theorem yet).›
definition bsub_hyp :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "bsub_hyp q H F X Z ⟷ (∀s ss (inz::lifted_globals) R outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wf_full H F R X Z ss ⟶ s_use_simp ss ⟶
     lrn (sb ss) = [] ⟶ tlim (sb ss) = [] ⟶ 0 ≤ s_bwd_assigns ss ⟶ nat (s_bwd_assigns ss) ≤ length (trail (sb ss)) ⟶
     IS_VALID(8 word) s outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_backward_subsumption' q outp ∙ s ⦃λres t. sdisj q t ∧ nstep q (ptr_span outp) s t ∧
       (∀y∈ptr_span outp. heap_typing t y = heap_typing s y) ∧
       ((res = Result 1 ∧ IS_VALID(8 word) t outp ∧
          (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z ss' ∧ lrn (sb ss') = [] ∧
             s_ecl ss' = s_ecl ss ∧ s_elim ss' = s_elim ss ∧ s_frozen ss' = s_frozen ss ∧
             (heap_w8 t outp = 0 ⟶ ¬ satisfiable F))) ∨
        (res = Result 0 ∧ Dead t (bp q)))⦄)"

end
