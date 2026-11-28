(* WP5 (continued): the three stack cells of ms_simp_eliminate_var', its
   prefix (variable checks, clean of the occurrence list) and the proof of
   Simp_Eliminate's elim_hyp under ocp_hyp, rmf_hyp, bsubw_hyp and bsubf_hyp. *)
theory Simp_Elim6
  imports Simp_Elim5
begin

section ‹The three stack cells›

definition el_cells where
  "el_cells q bs var out list ≡
     heap_MsCRefVec_C.guard_with_fresh_stack_ptr 1 (λta. UNIV) (λpositive⇩p.
       heap_MsCRefVec_C.guard_with_fresh_stack_ptr 1 (λs. UNIV) (λnegative⇩p. do {
         ret ← ms_cref_vec_init' positive⇩p;
         ret ← ms_cref_vec_init' negative⇩p;
         heap_w8.guard_with_fresh_stack_ptr 1 (λta. {[1]}) (el_body q bs var out list positive⇩p negative⇩p)
       }))"

lemmas el_fold3 = el_fold2[folded el_cells_def]

lemma el_w8_acquire:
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

lemma sdisj_rel_cv: "(p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹ sdisj q t ⟹ sdisj q s ⟹
    sdisj q (heap_MsCRefVec_C.stack_ptr_release n p t)"
  by (rule sdisj_release) (simp_all add: heap_MsCRefVec_C.stack_ptr_release_def fold_keep)

text ‹From the post of the body (relative to the state ‹U› after the
  acquisitions) to the post relative to the call state ‹s›, given the
  releases as a local frame on the cells ‹C›.›
lemma el_release:
  fixes out :: "8 word ptr" and r :: "(unit, 8 word) exception_or_result"
  assumes frU: "lframe C s U" and sfs: "C ⊆ stack_free (heap_typing s)" and eU: "sr.ssfp U q = sr.ssfp s q"
    and cU: "∀a∈C. a ∉ sr.ssfp U q ∧ fst (heap_typing U a) ∧ a ∉ stack_free (heap_typing U)"
    and rvo: "root_ptr_valid (heap_typing s) out" and dout: "ptr_span out ∩ sr.ssfp s q = {}"
    and frT: "lframe C t T" and sT: "sdisj q T"
    and P: "sdisj q t ∧
     ((r = Result 1 ∧ otyk q U t ∧ IS_VALID(8 word) t out ∧
       (∃ss'. sr.simp_rep t q ss' ∧ elo H F v ss ss' (heap_w8 t out))) ∨
      (r = Result 0 ∧ otykD q U t ∧ Dead t (bp q)))"
  shows "sdisj q T ∧
     ((r = Result 1 ∧ otyk q s T ∧ IS_VALID(8 word) T out ∧
       (∃ss'. sr.simp_rep T q ss' ∧ elo H F v ss ss' (heap_w8 T out))) ∨
      (r = Result 0 ∧ otykD q s T ∧ Dead T (bp q)))"
proof -
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have OUT: "heap_typing U a = heap_typing s a ∧ a ∉ sr.ssfp U q ∧ a ∉ stack_free (heap_typing U) ∧ a ∉ C"
    if a: "a ∉ sr.ssfp s q" "fst (heap_typing s a)" "a ∉ stack_free (heap_typing s)" for a
  proof -
    have ac: "a ∉ C" using a(3) sfs by blast
    have e: "heap_typing U a = heap_typing s a" using lframe_typing_out[OF frU] ac by blast
    show ?thesis using e ac a eU ec_nsf_keep[OF a(3) e] by simp
  qed
  have oc: "∀a∈ptr_span out. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
    using ec_cell_ok[OF rvo nsb] dout by blast
  have tyo: "∀a∈ptr_span out. heap_typing T a = heap_typing t a" and oC: "ptr_span out ∩ C = {}"
    using lframe_typing_out[OF frT] OUT oc by blast+
  show ?thesis
  proof (cases "r = Result 1")
    case True
    then have r1: "r = Result 1" and oy: "otyk q U t" and vo: "IS_VALID(8 word) t out"
      and ex: "∃ss'. sr.simp_rep t q ss' ∧ elo H F v ss ss' (heap_w8 t out)" using P by auto
    obtain ss' where rt: "sr.simp_rep t q ss'" and el: "elo H F v ss ss' (heap_w8 t out)" using ex by blast
    have dt: "C ∩ sr.ssfp t q = {}" using oy cU by (auto simp: otyk_def)
    have rT: "sr.simp_rep T q ss' ∧ sr.ssfp T q = sr.ssfp t q" by (rule sr.simp_rep_frame[OF rt frT dt])
    have ot: "otyk q s T"
      unfolding otyk_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing U a)" using O a by simp
      then have "heap_typing t a = heap_typing U a ∧ a ∉ sr.ssfp t q" using oy O by (auto simp: otyk_def)
      then show "heap_typing T a = heap_typing s a ∧ a ∉ sr.ssfp T q"
        using lframe_typing_out[OF frT] O rT by auto
    qed
    have rvU: "root_ptr_valid (heap_typing U) out"
      by (rule root_ptr_valid_cong[OF rvo]) (use OUT oc in blast)
    have rvT: "root_ptr_valid (heap_typing T) out"
    proof (rule root_ptr_valid_cong[OF rvU], intro ballI)
      fix x assume x: "x ∈ ptr_span out"
      note O = OUT[of x] 
      have "heap_typing t x = heap_typing U x" using oy O oc x by (auto simp: otyk_def)
      then show "heap_typing T x = heap_typing U x" using tyo x by simp
    qed
    have w: "heap_w8 T out = heap_w8 t out" by (rule ev_lframe_w8[OF frT oC])
    show ?thesis using sT r1 ot core.root_ptr_valid_ptr_valid[OF rvT] rT el w by auto
  next
    case False
    then have r0: "r = Result 0" and oy: "otykD q U t" and dd: "Dead t (bp q)" using P by auto
    obtain cs where rep: "solver_rep t (bp q) cs" "failed cs" using dd by (auto simp: Dead_def)
    have dt: "C ∩ sfp t (bp q) = {}" using oy cU by (auto simp: otykD_def)
    have e: "solver_rep T (bp q) cs ∧ sfp T (bp q) = sfp t (bp q)" by (rule solver_rep_frame[OF rep(1) frT dt])
    have "otykD q s T"
      unfolding otykD_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing U a)" using O a by simp
      then have "heap_typing t a = heap_typing U a ∧ a ∉ sfp t (bp q)" using oy O by (auto simp: otykD_def)
      then show "heap_typing T a = heap_typing s a ∧ a ∉ sfp T (bp q)"
        using lframe_typing_out[OF frT] O e by auto
    qed
    then show ?thesis using sT r0 e rep(2) by (auto simp: Dead_def)
  qed
qed


theorem el_cells_spec:
  fixes s0 :: lifted_globals and out :: "8 word ptr"
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and BH: "bsubw_hyp q H F" and BF: "bsubf_hyp q H F"
    and ed: "elim_fn_distinct"
    and E: "einv H F ss" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and nd: "¬ snd (s_occ ssx ! v)"
    and L_def: "L = fst (s_occ ssx ! v)"
    and rs: "sr.simp_rep s q ssx" and ks: "okeep q s0 s" and lst: "list = oref s0 (socc q) v"
    and rvo: "root_ptr_valid (heap_typing s) out" and dout: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "el_cells q (bp q) (int v) out list ∙ s ⦃λr t. (sdisj q t ∧
     ((r = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t out ∧
       (∃ss'. sr.simp_rep t q ss' ∧ elo H F v ss ss' (heap_w8 t out))) ∨
      (r = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))) ∧ ofr q (ptr_span out) s t⦄"
  unfolding el_cells_def
  apply runs_to_vcg
  subgoal premises PA for d1 pp vs1 d2 nn vs2
  proof -
    have al1: "(pp, d1) ∈ stack_allocs 1 𝒮 TYPE(MsCRefVec_C) (heap_typing s)" using PA by simp
    define S1 where "S1 = heap_MsCRefVec_C.stack_ptr_acquire 1 vs1 pp d1 s"
    have al2: "(nn, d2) ∈ stack_allocs 1 𝒮 TYPE(MsCRefVec_C) (heap_typing S1)" using PA by (simp add: S1_def)
    define S2 where "S2 = heap_MsCRefVec_C.stack_ptr_acquire 1 vs2 nn d2 S1"
    note f1 = stack_alloc_facts[OF al1] and f2 = stack_alloc_facts[OF al2]
    have A1: "lframe (ptr_span pp) s S1" "heap_typing S1 = d1"
      using cv_stack_acquire[OF al1, of vs1] by (simp_all add: S1_def)
    have A2: "lframe (ptr_span nn) S1 S2" "heap_typing S2 = d2"
      using cv_stack_acquire[OF al2, of vs2] by (simp_all add: S2_def)
    have sd: "sdisj q s" by (rule okeep_sdisj[OF ks])
    have dss1: "ptr_span pp ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF rs] f1(2) by blast
    have R1: "sr.simp_rep S1 q ssx ∧ sr.ssfp S1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF rs A1(1) dss1])
    have dss2: "ptr_span nn ∩ sr.ssfp S1 q = {}" using sr.simp_rep_stack_disj[OF R1[THEN conjunct1]] f2(2) by blast
    have R2: "sr.simp_rep S2 q ssx ∧ sr.ssfp S2 q = sr.ssfp s q"
      using sr.simp_rep_frame[OF R1[THEN conjunct1] A2(1) dss2] R1 by simp
    have nsbc: "typ_uinfo_t TYPE(MsCRefVec_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have rv1: "root_ptr_valid (heap_typing S1) pp" using f1(3) A1(2) by simp
    have rv2: "root_ptr_valid (heap_typing S2) nn" using f2(3) A2(2) by simp
    have dpn: "ptr_span pp ∩ ptr_span nn = {}" using root_valid_not_stack_free[OF rv1 nsbc] f2(2) by blast
    have rv12: "root_ptr_valid (heap_typing S2) pp"
      by (rule root_ptr_valid_cong[OF rv1]) (use lframe_typing_out[OF A2(1)] dpn in blast)
    have sk1: "sskeep q s S1" unfolding S1_def by (rule sk_acq_MsCRefVec_C[OF sskeep_refl[OF sd] al1])
    have sk2: "sskeep q s S2" unfolding S2_def by (rule sk_acq_MsCRefVec_C[OF sk1 al2])
    have sfn: "ptr_span nn ⊆ stack_free (heap_typing s)"
    proof
      fix x assume x: "x ∈ ptr_span nn"
      then have "x ∉ ptr_span pp" using dpn by blast
      then have "heap_typing S1 x = heap_typing s x" using lframe_typing_out[OF A1(1)] by blast
      then show "x ∈ stack_free (heap_typing s)"
        using f2(2) x stack_free_pt[of x "heap_typing S1" "heap_typing s"] by auto
    qed
    have vpp: "IS_VALID(MsCRefVec_C) S2 pp" by (rule core.root_ptr_valid_ptr_valid[OF rv12])
    have dpp: "ptr_span pp ∩ sr.ssfp S2 q = {}" using dss1 R2 by simp
    note I1 = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_cref_vec_init'_sk[OF sk2]
                ms_cref_vec_init'_typ] ev_cv_init[OF R2[THEN conjunct1] vpp dpp]]
    show ?thesis
      unfolding One_nat_def[symmetric] S1_def[symmetric] S2_def[symmetric]
      apply (rule runs_to_weaken[OF I1])
      subgoal premises P1 for r1 T1
      proof -
        have skT1: "sskeep q s T1" and tyT1: "heap_typing T1 = heap_typing S2" and cT1: "cref.rep T1 pp []"
          and bT1: "cref.blk T1 pp = {}" and frT1: "lframe (ptr_span pp) S2 T1" and rT1: "sr.simp_rep T1 q ssx"
          and eT1: "sr.ssfp T1 q = sr.ssfp S2 q" using P1 by auto
        have vnn: "IS_VALID(MsCRefVec_C) T1 nn" using core.root_ptr_valid_ptr_valid[OF rv2] tyT1 by simp
        have dnn: "ptr_span nn ∩ sr.ssfp T1 q = {}" using dss2 R1 R2 eT1 by simp
        note I2 = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_cref_vec_init'_sk[OF skT1]
                    ms_cref_vec_init'_typ] ev_cv_init[OF rT1 vnn dnn]]
        obtain x1 where rx: "r1 = Result x1" by (cases r1) auto
        show ?thesis
          unfolding rx
          supply I2[THEN runs_to_weaken, runs_to_vcg]
          apply simp
          apply runs_to_vcg
          subgoal premises P3 for T2 d3 cv
          proof -
            have skT2: "sskeep q s T2" and tyT2: "heap_typing T2 = heap_typing T1" and cT2: "cref.rep T2 nn []"
              and bT2: "cref.blk T2 nn = {}" and frT2: "lframe (ptr_span nn) T1 T2" and rT2: "sr.simp_rep T2 q ssx"
              and eT2: "sr.ssfp T2 q = sr.ssfp T1 q" using P3 by simp_all
            have al3: "(cv, d3) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing T2)" using P3 by simp
            define U where "U = heap_w8.stack_ptr_acquire 1 [1] cv d3 T2"
            have A3: "lframe (ptr_span cv) T2 U" "heap_typing U = d3" "heap_w8 U cv = 1"
              using el_w8_acquire[OF al3, of "[1]"] by (simp_all add: U_def)
            note f3 = stack_alloc_facts[OF al3]
            have ty2: "heap_typing T2 = heap_typing S2" using tyT2 tyT1 by simp
            have tyU: "heap_typing U x = heap_typing S2 x" if "x ∉ ptr_span cv" for x
              using lframe_typing_out[OF A3(1) that] ty2 by simp
            have rv3: "root_ptr_valid (heap_typing U) cv" using f3(3) A3(2) by simp
            have dcp: "ptr_span pp ∩ ptr_span cv = {}"
              using root_valid_not_stack_free[OF rv12 nsbc] f3(2) ty2 by auto
            have dcn: "ptr_span nn ∩ ptr_span cv = {}"
              using root_valid_not_stack_free[OF rv2 nsbc] f3(2) ty2 by auto
            have rvUp: "root_ptr_valid (heap_typing U) pp"
              by (rule root_ptr_valid_cong[OF rv12]) (use tyU dcp in blast)
            have rvUn: "root_ptr_valid (heap_typing U) nn"
              by (rule root_ptr_valid_cong[OF rv2]) (use tyU dcn in blast)
            have tyS2: "heap_typing S2 x = heap_typing s x" if "x ∉ ptr_span pp" "x ∉ ptr_span nn" for x
              using lframe_typing_out[OF A2(1) that(2)] lframe_typing_out[OF A1(1) that(1)] by simp
            have sfc: "ptr_span cv ⊆ stack_free (heap_typing s)"
            proof
              fix x assume x: "x ∈ ptr_span cv"
              have xp: "x ∉ ptr_span pp" "x ∉ ptr_span nn" using x dcp dcn by blast+
              have e: "heap_typing s x = heap_typing T2 x" using ty2 tyS2[OF xp] by simp
              have "x ∈ stack_free (heap_typing T2)" using f3(2) x by blast
              then show "x ∈ stack_free (heap_typing s)" by (rule stack_free_pt[where d'="heap_typing s" and d="heap_typing T2", OF _ e])
            qed
            have sfs: "elX pp nn cv ⊆ stack_free (heap_typing s)" using f1(2) sfn sfc by (simp only: Un_subset_iff)
            have frU: "lframe (elX pp nn cv) s U"
              by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF A1(1) A2(1)] frT1] frT2] A3(1)]]) blast
            have ss0: "sr.ssfp s q ∩ stack_free (heap_typing s) = {}" by (rule sr.simp_rep_stack_disj[OF rs])
            have eT2s: "sr.ssfp T2 q = sr.ssfp s q" using eT2 eT1 R2 by simp
            have d3s: "ptr_span cv ∩ sr.ssfp T2 q = {}" using sfc ss0 eT2s by blast
            have RU: "sr.simp_rep U q ssx ∧ sr.ssfp U q = sr.ssfp T2 q" by (rule sr.simp_rep_frame[OF rT2 A3(1) d3s])
            have eU: "sr.ssfp U q = sr.ssfp s q" using RU eT2s by simp
            have skU: "sskeep q s U" unfolding U_def by (rule sk_acq_w8[OF skT2 al3])
            have so: "elX pp nn cv ∩ ptr_span (socc q) = {}" using socc_ssfp[OF rs] sfs ss0 by blast
            have kU: "okeep q s0 U" by (rule okeep_frame[OF ks sskeep_sdisj[OF skU] frU so])
            have cU: "∀a∈elX pp nn cv. a ∉ sr.ssfp U q ∧ fst (heap_typing U a) ∧ a ∉ stack_free (heap_typing U)"
              using ec_cell_ok[OF rvUp nsbc] ec_cell_ok[OF rvUn nsbc] ec_cell_ok[OF rv3 nsb] sfs ss0 eU by blast
            have bU: "elb q U pp nn cv" using cU by (simp add: elb_def)
            have fT1p: "cref.fp T1 pp = ptr_span pp" using bT1 by (simp add: cref.fp_def)
            have PT2: "cref.rep T2 pp [] ∧ cref.fp T2 pp = cref.fp T1 pp"
              by (rule cref_fr.frame[OF cT1 frT2]) (use fT1p dpn in blast)
            have PU: "cref.rep U pp [] ∧ cref.fp U pp = cref.fp T2 pp"
              by (rule cref_fr.frame[OF PT2[THEN conjunct1] A3(1)]) (use PT2 fT1p dcp in blast)
            have fT2n: "cref.fp T2 nn = ptr_span nn" using bT2 by (simp add: cref.fp_def)
            have NU: "cref.rep U nn [] ∧ cref.fp U nn = cref.fp T2 nn"
              by (rule cref_fr.frame[OF cT2 A3(1)]) (use fT2n dcn in blast)
            have bUp: "cref.blk U pp = {}"
              using PU PT2 fT1p cref.rep_disj[OF PU[THEN conjunct1]] by (auto simp: cref.fp_def)
            have bUn: "cref.blk U nn = {}"
              using NU fT2n cref.rep_disj[OF NU[THEN conjunct1]] by (auto simp: cref.fp_def)
            have oC: "ptr_span out ∩ elX pp nn cv = {}" using root_valid_not_stack_free[OF rvo nsb] sfs by blast
            have rvoU: "root_ptr_valid (heap_typing U) out"
              by (rule root_ptr_valid_cong[OF rvo]) (use lframe_typing_out[OF frU] oC in blast)
            have doutU: "ptr_span out ∩ sr.ssfp U q = {}" using dout eU by simp
            note EB = el_body_spec[OF OH RF BH BF ed E okk v wx xx nd L_def bU rv3 RU[THEN conjunct1] kU lst
                        PU[THEN conjunct1] NU[THEN conjunct1] bUp bUn dpn dcp dcn A3(3) rvoU doutU]
            show ?thesis
              unfolding One_nat_def[symmetric] U_def[symmetric]
              apply (rule runs_to_weaken[OF EB])
              subgoal premises P4 for r t
              proof -
                have sdt: "sdisj q t" and oD: "otykD q U t" using P4 otyk_otykD by blast+
                have CT: "∀a∈elX pp nn cv. heap_typing t a = heap_typing U a"
                  using oD cU by (auto simp: otykD_def)
                define T3 where "T3 = heap_w8.stack_ptr_release 1 cv t"
                define T4 where "T4 = heap_MsCRefVec_C.stack_ptr_release 1 nn T3"
                define T5 where "T5 = heap_MsCRefVec_C.stack_ptr_release 1 pp T4"
                have lr3: "lframe (ptr_span cv) t T3" unfolding T3_def
                  by (rule w8_stack_release_local[OF al3]) (use CT A3(2) in auto)
                have ty3: "heap_typing T3 x = heap_typing U x" if x: "x ∈ ptr_span pp ∪ ptr_span nn" for x
                proof -
                  have xc: "x ∉ ptr_span cv" using x dcp dcn by blast
                  have xe: "x ∈ elX pp nn cv" using x by blast
                  show ?thesis using lframe_typing_out[OF lr3 xc] bspec[OF CT xe] by simp
                qed
                have lr4: "lframe (ptr_span nn) T3 T4" unfolding T4_def
                proof (rule cv_stack_release_local[OF al2], intro ballI)
                  fix x assume x: "x ∈ ptr_span nn"
                  have xc: "x ∉ ptr_span cv" using x dcn by blast
                  have xu: "x ∈ ptr_span pp ∪ ptr_span nn" using x by blast
                  show "heap_typing T3 x = d2 x" using ty3[OF xu] tyU[OF xc] A2(2) by simp
                qed
                have ty4: "heap_typing T4 x = heap_typing U x" if x: "x ∈ ptr_span pp" for x
                proof -
                  have xn: "x ∉ ptr_span nn" using x dpn by blast
                  have xu: "x ∈ ptr_span pp ∪ ptr_span nn" using x by blast
                  show ?thesis using lframe_typing_out[OF lr4 xn] ty3[OF xu] by simp
                qed
                have lr5: "lframe (ptr_span pp) T4 T5" unfolding T5_def
                proof (rule cv_stack_release_local[OF al1], intro ballI)
                  fix x assume x: "x ∈ ptr_span pp"
                  have xn: "x ∉ ptr_span nn" using x dpn by blast
                  have xc: "x ∉ ptr_span cv" using x dcp by blast
                  have "heap_typing S2 x = heap_typing S1 x" using lframe_typing_out[OF A2(1) xn] .
                  then show "heap_typing T4 x = d1 x" using ty4[OF x] tyU[OF xc] A1(2) by simp
                qed
                have frT: "lframe (elX pp nn cv) t T5"
                  by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lr3 lr4] lr5]]) blast
                have s3: "sdisj q T3" unfolding T3_def
                  by (rule sdisj_rel_w8[OF al3 sdt sskeep_sdisj[OF skT2]])
                have s4: "sdisj q T4" unfolding T4_def
                  by (rule sdisj_rel_cv[OF al2 s3 sskeep_sdisj[OF sk1]])
                have s5: "sdisj q T5" unfolding T5_def by (rule sdisj_rel_cv[OF al1 s4 sd])
                have r3: "root_ptr_valid (heap_typing t) cv"
                  by (rule root_ptr_valid_cong[OF rv3]) (use CT in blast)
                have r4: "root_ptr_valid (heap_typing T3) nn"
                  by (rule root_ptr_valid_cong[OF rvUn]) (use ty3 in blast)
                have r5: "root_ptr_valid (heap_typing T4) pp"
                  by (rule root_ptr_valid_cong[OF rvUp]) (use ty4 in blast)
                note RL = el_release[OF frU sfs eU cU rvo dout frT s5 P4[THEN conjunct1]]
                have oU: "otyk q s U" unfolding otyk_def using lframe_typing_out[OF frU] sfs eU by blast
                have A: "ofr q {} s U" by (rule ofr_lframe[OF ofr_refl frU]) (use sfs in blast)
                have F2: "ofr q (elX pp nn cv ∪ ptr_span out) s t" using ofr_trans[OF oU A P4[THEN conjunct2]] by simp
                have F3: "ofr q (elX pp nn cv ∪ ptr_span out) s T5" by (rule ofr_lframe[OF F2 frT]) blast
                have F4: "ofr q (ptr_span out) s T5" by (rule ofr_unX[OF F3]) (use sfs in blast)
                show ?thesis using r3 r4 r5 RL F4 unfolding T3_def T4_def T5_def by simp
              qed
              done
          qed
          done
      qed
      done
  qed
  done


section ‹The whole function›

theorem el_main:
  fixes inz :: lifted_globals and cp :: "8 word ptr"
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and BH: "bsubw_hyp q H F" and BF: "bsubf_hyp q H F"
    and r: "sr.simp_rep s q ss" and sk: "sskeep q inz s" and ed: "elim_fn_distinct"
    and E: "einv H F ss" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and rvo: "root_ptr_valid (heap_typing s) cp" and dout: "ptr_span cp ∩ sr.ssfp s q = {}"
  shows "ms_simp_eliminate_var' q (int v) cp ∙ s ⦃λres t. (sdisj q t ∧
       ((res = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t cp ∧
          (∃ss'. sr.simp_rep t q ss' ∧ elo H F v ss ss' (heap_w8 t cp))) ∨
        (res = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))) ∧ ofr q (ptr_span cp) s t⦄"
proof -
  have eb: "ebase H F ss" using E by (simp add: einv_def)
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss" using eb unfolding ebase_def by blast
  have w: "simp_wf_full H F R X Z ss" using w2 by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w]
  have us: "s_use_simp ss" using eb by (simp add: ebase_def)
  have vb: "int v < 2^31" using D(5) v(1) by simp
  have sv: "svar_ok ss (int v)" using D(4,6,7) v(1) by (simp add: svar_ok_def)
  have usC: "(use_simplification_C (heap_MsSimpSolver_C s q) ≠ 0) = s_use_simp ss" by (rule simp_rep_use_simp[OF r])
  have lf: "nat (int v) < length (siget SFrozen ss)" using v(1) D(6) by simp
  have le: "nat (int v) < length (siget SElim ss)" using v(1) D(7) by simp
  note Fz = simp_rep_scell[OF r of_nat_0_le_iff lf] and El = simp_rep_scell[OF r of_nat_0_le_iff le]
  have f0: "s_frozen ss ! v = 0" "s_elim ss ! v = 0" using v(1-3) by (auto simp: sfroz_def selim_def)
  have A: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v))) = 2"
    using simp_rep_ass_cell[OF r, of "int v"] v(1,4) by simp
  have qv: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF qv])
  note OR = sr_simp_rep_occ[OF r]
  have lx: "length (s_occ ss) = nv (sb ss)" using D(12) us by simp
  have lo: "v < length (s_occ ss)" using lx v(1) by simp
  have sz: "unat (MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C s (socc q))) = length (s_occ ss)"
    by (rule occ_rep_len[OF OR])
  have su: "unat (SCAST(32 signed → 64) (word_of_nat v :: 32 signed word)) = v"
    using ev_scast_unat[of "int v"] vb by simp
  have sd: "sdisj q s" by (rule sskeep_sdisj[OF sk])
  have ks: "okeep q s s" using sd by (simp add: okeep_def)
  have ks0: "okeep q s s" by (rule ks)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  show ?thesis
    unfolding el_fold3
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(solves ‹use sv usC us Fz El f0 A qv bv in ‹simp››)?›)
    subgoal premises P using P(6) sz su lo by (simp add: word_le_nat_alt)
    subgoal by (rule occ_cell_valid[OF OR]) (use lo occ_rep_cap[OF OR] in simp)
    subgoal premises P
    proof -
      note CL = runs_to_partial_runs_to_fuse[OF OH[unfolded ocp_hyp_def, THEN conjunct1, rule_format, OF ks]
                  ms_simp_clean_occ'_wf[OF r D(1) us vb]]
      show ?thesis
        apply (rule runs_to_weaken[OF CL])
        subgoal premises Q for res t
        proof -
          have rt: "sr.simp_rep t q (clean_occ_eff ss v)" and wo: "simp_wf_occ H F R X Z (clean_occ_eff ss v)"
            and st: "simp_step q s t" and kt: "okeep q s t" and rs: "res = Result 1"
            using Q sv lo by (auto split: if_splits)
          have wc: "simp_wf_full H F R X Z (clean_occ_eff ss v)"
            using wo D(2) by (simp add: simp_wf_full_def simp_lens_def clean_occ_eff_def)
          have ndc: "¬ snd (s_occ (clean_occ_eff ss v) ! v)" using lo by (simp add: clean_occ_eff_def)
          have ot: "otyk q s t" by (rule simp_step_otyk[OF st])
          have dt: "ptr_span cp ∩ sr.ssfp t q = {}" using ot ec_cell_ok[OF rvo nsb] dout by (auto simp: otyk_def)
          have rvt: "root_ptr_valid (heap_typing t) cp"
            by (rule root_ptr_valid_cong[OF rvo]) (use ot ec_cell_ok[OF rvo nsb] dout in ‹auto simp: otyk_def›)
          note EC = el_cells_spec[OF OH RF BH BF ed E okk v wc disjI2[OF refl] ndc refl rt kt refl rvt dt]
          show ?thesis
            unfolding rs apply simp
            apply (rule runs_to_weaken[OF EC])
            apply simp
            using otyk_trans[OF ot] otyk_otykD_trans[OF ot] ofr_trans0[OF ot simp_step_ofr[OF st], of "ptr_span cp"] by simp blast
        qed
        done
    qed
    subgoal premises P
    proof -
      have ndx: "¬ snd (s_occ ss ! v)" using P(7) occ_rep_dirty[OF OR lo] by simp
      note EC = el_cells_spec[OF OH RF BH BF ed E okk v w disjI1[OF refl] ndx refl r ks0 refl rvo dout]
      show ?thesis by (rule EC)
    qed
    done
qed


theorem elim_hyp_holds:
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and BH: "bsubw_hyp q H F" and BF: "bsubf_hyp q H F"
  shows "elim_hyp q H F"
  unfolding elim_hyp_def
  apply (intro allI impI)
  subgoal premises p for s ss inz cp v
    by (rule runs_to_weaken[OF el_main[OF OH RF BH BF p(1,2,3,4,5,6,7,8,9,11,12)]]) (auto simp: elo_def)
  done

end
