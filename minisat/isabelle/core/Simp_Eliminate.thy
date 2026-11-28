(* WP5 Simp_Eliminate (isabelle/SIMP_PLAN.md): ms_simp_eliminate'
   (c/minisat_simp.c:876-934) with its loop helpers simp_eliminate_round'
   and simp_eliminate_candidate', and the turn-off branch (K3, A8).

   Part 1 (this file, first section group): the turn-off cleanup block
   (minisat_simp.c:891-928).  From the simplifier-phase invariant it releases
   the simplifier data, clears use_simplification and extra_clause_field,
   sets remove_satisfied, rebuilds the order heap, runs the final collection
   (through the simplifier's collect hook) and uninstalls the hook (A8).  On
   success the base satisfies solver_wf, the formula view sv is unchanged, so
   the simp invariant linv F (sv S) still holds and the core solve applies to
   the current formula scur S. *)
theory Simp_Eliminate
  imports Simp_Inv2 Simp_Strengthen "MiniSat_AC2.Api"
begin

section ‹Integer-vector components of the simplifier›

fun siset :: "sivf ⇒ int list ⇒ sst ⇒ sst" where
  "siset SFrozen xs ss = ss⦇s_frozen := xs⦈"
| "siset SElim xs ss = ss⦇s_elim := xs⦈"
| "siset STouched xs ss = ss⦇s_touched := xs⦈"
| "siset SNocc xs ss = ss⦇s_nocc := xs⦈"
| "siset SDirty xs ss = ss⦇s_dirty_occ := xs⦈"

lemma siset_sel[simp]:
  "sb (siset f xs ss) = sb ss" "s_tmpunit (siset f xs ss) = s_tmpunit ss"
  "s_occ (siset f xs ss) = s_occ ss" "s_queue (siset f xs ss) = s_queue ss"
  "s_ecl (siset f xs ss) = s_ecl ss" "s_eheap (siset f xs ss) = s_eheap ss" "s_eix (siset f xs ss) = s_eix ss"
  "s_use_simp (siset f xs ss) = s_use_simp ss"
  "siget f (siset f xs ss) = xs" "f' ≠ f ⟹ siget f' (siset f xs ss) = siget f' ss"
  by (cases f; cases f'; simp)+

lemma siset_scalars[simp]: "simp_scalars x (siset f xs ss) = simp_scalars x ss"
  by (cases f) (simp_all add: simp_scalars_def)

text ‹A change of one integer-vector component, lifted to the simplifier.›
lemma simp_rep_iv_step:
  assumes r: "sr.simp_rep s q ss"
    and fr: "lframe (int.fp s (sivp q f) ∪ B) s t" and fresh: "sfresh s (int.fp s (sivp q f)) B"
    and new: "irep t (sivp q f) xs" and nfp: "int.fp t (sivp q f) ⊆ int.fp s (sivp q f) ∪ B"
    and sdt: "ssded q s t"
  shows "sr.simp_rep t q (siset f xs ss) ∧ simp_step q s t"
proof -
  have k: "sr.simp_rep t q (siset f xs ss) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  proof (rule sr.simp_rep_comp_step[where c="SV f" and X="{}", OF r _ _ _ _ _ _ _ _ _ sdt])
    show "lframe (sr.scfp s q (SV f) ∪ B ∪ {}) s t" using fr by simp
    show "sfresh s (sr.scfp s q (SV f)) B" using fresh by simp
    show "sr.screp t q (SV f) (siset f xs ss)" using new by simp
    show "sr.scfp t q (SV f) ⊆ sr.scfp s q (SV f) ∪ B" using nfp by simp
    show "sr.screp u q c' (siset f xs ss) = sr.screp u q c' ss" if "c' ≠ SV f" for c' u
      using that by (cases c') auto
  qed simp_all
  have "simp_step q s t" by (rule comp_simp_step[OF r, where c="SV f"]) (use fr fresh k in auto)
  then show ?thesis using k by simp
qed

lemma eo_vclear:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "ms_vec_clear' (sivp q f) 1 ∙ s ⦃λ_ t. sskeep q s0 t ∧ simp_step q s t ∧ sr.simp_rep t q (siset f [] ss)⦄"
proof -
  have rep: "int.rep s (sivp q f) (map word_of_int (siget f ss))"
    using sr.simp_rep_ivec[OF r, of f] by (simp add: irep_def)
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_clear'_sk[OF k] ms_vec_clear'_spec[OF rep, of 1]]])
    fix res t
    assume P: "sskeep q s0 t ∧
      (if (1::8 word) = 0 then int.rep t (sivp q f) [] ∧ int.blk t (sivp q f) = int.blk s (sivp q f) ∧
                  lframe (ptr_span (sivp q f)) s t
               else int.rep t (sivp q f) [] ∧ int.blk t (sivp q f) = {} ∧ lframe (int.fp s (sivp q f)) s t ∧
                  (∀x ∈ int.blk s (sivp q f). ¬ fst (heap_typing t x)) ∧
                  (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q f)) ≠ NULL ⟶
                     ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q f)))) = None))"
    have kt: "sskeep q s0 t" using P by blast
    have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
    have fr: "lframe (int.fp s (sivp q f) ∪ {}) s t" and nr: "irep t (sivp q f) []"
      and nf: "int.fp t (sivp q f) ⊆ int.fp s (sivp q f) ∪ {}"
      using P by (auto simp: irep_def int.fp_def irange_def)
    note S = simp_rep_iv_step[OF r fr _ nr nf sd]
    show "sskeep q s0 t ∧ simp_step q s t ∧ sr.simp_rep t q (siset f [] ss)"
      using S kt by (simp add: sfresh_def)
  qed
qed

section ‹The occurrence release loop and the occurrence table›

lemma eo_occ_loop_sk:
  fixes s0 :: lifted_globals
  shows "sskeep q s0 s ⟹ whileLoop (λi s. i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s q)))
           (λi. do {
                 guard (λs. IS_VALID(MsOccurrence_C) s (oc +⇩p uint i));
                 ret ← ms_cref_vec_clear' (PTR(MsCRefVec_C) &(oc +⇩p uint i→[''refs_C''])) 1;
                 guard (λs. IS_VALID(MsSimpSolver_C) s q);
                 return (i + 1)
               }) 0 ∙ s ?⦃λ_ t. sskeep q s0 t⦄"
  apply (rule runs_to_partial_whileLoop[where I="λ_ t. sskeep q s0 t"])
  apply simp_all
  apply runs_to_vcg
  apply (rule runs_to_partial_weaken[OF ms_cref_vec_clear'_sk], assumption)
  apply (case_tac r; simp)
  apply runs_to_vcg
  done

lemma eo_occ_loop:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and oc: "oc = odata s (socc q)"
  shows "whileLoop (λi s. i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s q)))
           (λi. do {
                 guard (λs. IS_VALID(MsOccurrence_C) s (oc +⇩p uint i));
                 ret ← ms_cref_vec_clear' (PTR(MsCRefVec_C) &(oc +⇩p uint i→[''refs_C''])) 1;
                 guard (λs. IS_VALID(MsSimpSolver_C) s q);
                 return (i + 1)
               }) 0
         ∙ s ⦃λres t. ∃i. res = Result i ∧ rl_inv s q ss i t ∧ length (s_occ ss) ≤ unat i ∧ sskeep q s0 t⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF eo_occ_loop_sk[OF k] occ_release_loop[OF r oc]]]) blast

lemma eo_occ_loop2:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and oc: "oc = odata s (socc q)"
  shows "whileLoop (λi s. i < MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C s (socc q)))
           (λi. do {
                 guard (λs. IS_VALID(MsOccurrence_C) s (oc +⇩p uint i));
                 ret ← ms_cref_vec_clear' (PTR(MsCRefVec_C) &(oc +⇩p uint i→[''refs_C''])) 1;
                 guard (λs. IS_VALID(MsSimpSolver_C) s q);
                 return (i + 1)
               }) 0
         ∙ s ⦃λres t. ∃i. res = Result i ∧ rl_inv s q ss i t ∧ length (s_occ ss) ≤ unat i ∧ sskeep q s0 t⦄"
  using eo_occ_loop[OF r k oc] by (simp add: heap_MsSimpSolver_C_occurs)

lemma eo_occ_clear:
  assumes r: "sr.simp_rep s q ss" and rl: "rl_inv s q ss i t1" and len: "length (s_occ ss) ≤ unat i"
    and k1: "sskeep q s0 t1"
  shows "ms_occurrence_vec_clear' (socc q) 1 ∙ t1 ⦃λ_ t. sskeep q s0 t ∧ simp_step q s t ∧
           sr.simp_rep t q (ss⦇s_occ := []⦈)⦄"
proof -
  let ?w = "socc q"
  have r1: "sr.simp_rep t1 q (ss⦇s_occ := oclr (s_occ ss) (unat i)⦈)" and st1: "simp_step q s t1"
    using rl by (simp_all add: rl_inv_def)
  have o1: "occ_rep t1 ?w (oclr (s_occ ss) (unat i))" using sr_simp_rep_occ[OF r1] by simp
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_occurrence_vec_clear'_sk[OF k1]
                                ms_occurrence_vec_clear'_occ[OF o1, of 1]]])
    fix res t
    assume P: "sskeep q s0 t ∧ occ_rep t ?w [] ∧
      (if (1::8 word) = 0 then lframe (ptr_span ?w) t1 t ∧ occ_fp t ?w = occv.fp t1 ?w
       else lframe (occv.fp t1 ?w) t1 t ∧ occ_fp t ?w = ptr_span ?w ∧
            (∀x ∈ occv.blk t1 ?w. ¬ fst (heap_typing t x)))"
    have kt: "sskeep q s0 t" using P by blast
    have sd: "ssded q t1 t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k1] sskeep_ssded[OF kt]])
    have A: "occv.fp t1 ?w ⊆ occ_fp t1 ?w" using occ_fp_occv[of t1 ?w] by simp
    have nf: "occ_fp t ?w ⊆ occ_fp t1 ?w" using P occ_fp_occv[of t1 ?w] occv.fp_def[of t1 ?w] by auto
    note S = simp_rep_occ_step[OF r1 _ A _ nf sd, of "[]"]
    have "sr.simp_rep t q (ss⦇s_occ := []⦈) ∧ simp_step q t1 t" using S P by simp
    then show "sskeep q s0 t ∧ simp_step q s t ∧ sr.simp_rep t q (ss⦇s_occ := []⦈)"
      using kt simp_step_trans[OF st1] by blast
  qed
qed

section ‹Elimination heap and subsumption queue›

lemma eo_queue_init'_skv:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_init'_sk]) auto

lemma eo_queue_release'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_release' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma eo_queue_release'_skv:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF eo_queue_release'_sk]) auto

lemma eo_queue_clear'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    eo_queue_init'_skv[where q=q and ini=ini, runs_to_vcg] eo_queue_release'_skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma eo_heap_clear'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_clear' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma eo_queue_gen:
  assumes r: "sr.simp_rep s q ss" and sd: "ssded q s t"
    and fr: "lframe (queue_fp s (sque q) ∪ B) s t" and f: "sfresh s (queue_fp s (sque q)) B"
    and new: "queue_rep t (sque q) Q'" and nfp: "queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B"
  shows "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ simp_step q s t"
proof -
  have fr': "lframe (sr.scfp s q SQue ∪ B ∪ {}) s t" using fr by simp
  have f': "sfresh s (sr.scfp s q SQue) B" using f by simp
  have K: "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  proof (rule sr.simp_rep_comp_step[where c=SQue and X="{}", OF r fr' f' _ _ _ _ _ _ _ sd])
    show "sr.screp t q SQue (ss⦇s_queue := Q'⦈)" using new by simp
    show "sr.scfp t q SQue ⊆ sr.scfp s q SQue ∪ B" using nfp by simp
    show "sr.screp u q c' (ss⦇s_queue := Q'⦈) = sr.screp u q c' ss" if "c' ≠ SQue" for c' u
      using that by (cases c') simp_all
    show "simp_scalars x (ss⦇s_queue := Q'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed simp_all
  have fq: "lframe (sr.scfp s q SQue ∪ B) s t" using fr by simp
  show ?thesis using K comp_simp_step[OF r fq f'] by blast
qed

lemma eo_queue_clear:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "ms_queue_clear' (sque q) d ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := []⦈)) ∨ (res = Result 0 ∧ sr.simp_rep t q ss))⦄"
proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF eo_queue_clear'_sk[OF k]
                               ms_queue_clear'_spec[OF sr_simp_rep_queue[OF r]]]])
  fix res t
  assume P: "sskeep q s0 t ∧
     ((res = Result 1 ∧ queue_rep t (sque q) [] ∧
        (∃B. lframe (queue_fp s (sque q) ∪ B) s t ∧ sfresh s (queue_fp s (sque q)) B ∧
             queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B)) ∨
      (res = Result 0 ∧ queue_rep t (sque q) (s_queue ss) ∧ queue_fp t (sque q) = queue_fp s (sque q) ∧
        (∃B. lframe B s t ∧ sfresh s {} B)))"
  have kt: "sskeep q s0 t" using P by blast
  have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
  from P show "sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := []⦈)) ∨ (res = Result 0 ∧ sr.simp_rep t q ss))"
  proof (elim conjE disjE exE)
    fix B assume a: "res = Result 1" "queue_rep t (sque q) []" "lframe (queue_fp s (sque q) ∪ B) s t"
      "sfresh s (queue_fp s (sque q)) B" "queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B"
    then show ?thesis using eo_queue_gen[OF r sd a(3,4,2,5)] kt by blast
  next
    fix B assume a: "res = Result 0" "queue_rep t (sque q) (s_queue ss)"
      "queue_fp t (sque q) = queue_fp s (sque q)" "lframe B s t" "sfresh s {} B"
    have "lframe (queue_fp s (sque q) ∪ B) s t" using a(4) by (rule lframe_mono) blast
    moreover have "sfresh s (queue_fp s (sque q)) B" using a(5) by (rule sfresh_mono) simp_all
    ultimately have "sr.simp_rep t q (ss⦇s_queue := s_queue ss⦈) ∧ simp_step q s t"
      using eo_queue_gen[OF r sd _ _ a(2)] a(3) by blast
    then show ?thesis using a(1) kt by simp
  qed
qed

lemma eo_heap_clear:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "ms_heap_clear' (seh q) 1 ∙ s ⦃λ_ t. sskeep q s0 t ∧ simp_step q s t ∧
     sr.simp_rep t q (ss⦇s_eheap := [], s_eix := replicate (length (s_eix ss)) (-1)⦈)⦄"
proof -
  note hr = sr.simp_rep_eheap[OF r]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF eo_heap_clear'_sk[OF k]
            runs_to_conj[THEN iffD2, OF conjI[OF ms_heap_clear'_spec[OF hr] ms_heap_clear'_hfields[OF hr]]]]])
    fix res t
    assume P: "sskeep q s0 t ∧ (heap_rep t (seh q) ([], replicate (length (s_eix ss)) (-1)) ∧
           lframe (heap_fp s (seh q)) s t ∧ heap_fp t (seh q) ⊆ heap_fp s (seh q) ∧
           ((1::8 word) ≠ 0 ⟶ (∀x∈int.blk s (hh (seh q)). ¬ fst (heap_typing t x)))) ∧
           hfields t (seh q) = hfields s (seh q)"
    have kt: "sskeep q s0 t" using P by blast
    have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
    have "sr.simp_rep t q (ss⦇s_eheap := [], s_eix := replicate (length (s_eix ss)) (-1)⦈) ∧ simp_step q s t"
      by (rule simp_rep_eheap_step[OF r _ _ _ _ _ sd]) (use P in ‹auto simp: sfresh_def›)
    then show "sskeep q s0 t ∧ simp_step q s t ∧
     sr.simp_rep t q (ss⦇s_eheap := [], s_eix := replicate (length (s_eix ss)) (-1)⦈)" using kt by simp
  qed
qed

section ‹Scalar writes›

text ‹As ‹SGC2.simp_rep_sstep_g›, with the hook premise of
  ‹simp_rep_core_step› instead of unchanged hooks.›
lemma eo_sstep_g:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) {} t" and b: "solver_rep t (bp q) cs'"
    and sd: "ssded q s t" and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ simp_step q s t"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ {}) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  note k = sr.simp_rep_core_step[OF r st b _ sd hk]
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

text ‹A write of base scalars (‹base->f = v›) on the simplifier.›
lemma eo_base_write:
  assumes r: "sr.simp_rep s q ss"
    and ae: "addr_eq (g (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
    and sc: "scalars_fields (g (heap_MsSolver_C s (bp q))) (heap_MsReal_C s (spe (bp q))) cs'"
    and oth: "⋀c u. crep u (bp q) c cs' = crep u (bp q) c (sb ss)"
    and nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap (sb ss)"
    and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. g (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ simp_step q s t" "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  have fr: "lframe (ptr_span (bp q)) s t"
    unfolding t_def heap_MsSolver_C_map_keep[OF ae]
    by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of "bp q"] in blast)
  have W: "solver_rep t (bp q) cs' ∧ sfp t (bp q) = sfp s (bp q)"
    unfolding t_def using solver_rep_scalar_write[OF rep ae sc oth nv tc] by simp
  show sd: "ssded q s t" unfolding t_def by (simp add: ssded_def)
  show "sdisj q s ⟹ sdisj q t" unfolding t_def by (simp add: sdisj_def)
  have st: "sstep s (bp q) {} t"
    by (rule sstepI[OF fr, of _ "{}"]) (use span_sfp[of "bp q" s] W in ‹auto simp: sfresh_def›)
  show "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ simp_step q s t"
    by (rule eo_sstep_g[OF r st conjunct1[OF W] sd hk])
qed

lemma eo_remsat_write:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. remove_satisfied_C_update (λ_. 1) (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  note E = eo_base_write[OF r, where g="remove_satisfied_C_update (λ_. 1)"
      and cs'="(sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈", folded t_def]
  have P: "addr_eq (remove_satisfied_C_update (λ_. 1) (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
    "scalars_fields (remove_satisfied_C_update (λ_. 1) (heap_MsSolver_C s (bp q))) (heap_MsReal_C s (spe (bp q)))
       ((sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈)"
    "nv ((sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈) = length (ass ((sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈))"
    using solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] by (simp_all add: addr_eq_def scalars_fields_def)
  have hk: "coll_hook (hooks (sb ss)) ≠ 0 ⟶ coll_ctx (hooks (sb ss)) = ptr_val q" using sr.simp_rep_ctx[OF r] by blast
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
    using E[OF P(1,2) _ P(3)] hk by simp_all
qed

lemma eo_hook_write:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. collect_hook_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇hooks := (hooks (sb ss))⦇coll_hook := 0⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  note E = eo_base_write[OF r, where g="collect_hook_C_update (λ_. NULL)"
      and cs'="(sb ss)⦇hooks := (hooks (sb ss))⦇coll_hook := 0⦈⦈", folded t_def]
  have P: "addr_eq (collect_hook_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
    "scalars_fields (collect_hook_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) (heap_MsReal_C s (spe (bp q)))
       ((sb ss)⦇hooks := (hooks (sb ss))⦇coll_hook := 0⦈⦈)"
    "nv ((sb ss)⦇hooks := (hooks (sb ss))⦇coll_hook := 0⦈⦈) = length (ass ((sb ss)⦇hooks := (hooks (sb ss))⦇coll_hook := 0⦈⦈))"
    using solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] by (simp_all add: addr_eq_def scalars_fields_def)
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇hooks := (hooks (sb ss))⦇coll_hook := 0⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
    using E[OF P(1,2) _ P(3)] by simp_all
qed

lemma eo_ctx_write:
  assumes r: "sr.simp_rep s q ss" and h0: "coll_hook (hooks (sb ss)) = 0"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. collect_context_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇hooks := (hooks (sb ss))⦇coll_ctx := 0⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  note E = eo_base_write[OF r, where g="collect_context_C_update (λ_. NULL)"
      and cs'="(sb ss)⦇hooks := (hooks (sb ss))⦇coll_ctx := 0⦈⦈", folded t_def]
  have P: "addr_eq (collect_context_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
    "scalars_fields (collect_context_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) (heap_MsReal_C s (spe (bp q)))
       ((sb ss)⦇hooks := (hooks (sb ss))⦇coll_ctx := 0⦈⦈)"
    "nv ((sb ss)⦇hooks := (hooks (sb ss))⦇coll_ctx := 0⦈⦈) = length (ass ((sb ss)⦇hooks := (hooks (sb ss))⦇coll_ctx := 0⦈⦈))"
    using solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] by (simp_all add: addr_eq_def scalars_fields_def)
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇hooks := (hooks (sb ss))⦇coll_ctx := 0⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
    using E[OF P(1,2) _ P(3)] h0 by simp_all
qed

text ‹‹solver->use_simplification = false›.›
lemma eo_usesimp_write:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. use_simplification_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_use_simp := False⦈) ∧ simp_step q s t" "sdisj q s ⟹ sdisj q t"
proof -
  have ae: "saddr_eq (use_simplification_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "sdisj q s ⟹ sdisj q t" unfolding t_def k by (simp add: sdisj_def)
  have sc: "simp_scalars (use_simplification_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) (ss⦇s_use_simp := False⦈)"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have oth: "sr.screp u q c (ss⦇s_use_simp := False⦈) = sr.screp u q c ss" for u c
  proof (cases c)
    case (SV f) then show ?thesis by (cases f) simp_all
  qed simp_all
  have R: "sr.simp_rep t q (ss⦇s_use_simp := False⦈) ∧ sr.ssfp t q = sr.ssfp s q"
    unfolding t_def by (rule sr.simp_rep_scalar_write[OF r ae sc _ oth]) simp_all
  have fr: "lframe {ptr_val q} s t" unfolding t_def k by (rule lframe_ded_simp0)
  have "simp_step q s t" by (rule simp_stepI[OF fr]) (use R sr.span_ssfp[of q s] ptr_span_self[of q] in auto)
  then show "sr.simp_rep t q (ss⦇s_use_simp := False⦈) ∧ simp_step q s t" using R by simp
qed

text ‹‹base->arena.extra_clause_field = false› (cf. ‹SInit.sinv_xf›).›
abbreviation (input) xf0 :: "MsArena_C ⇒ MsArena_C" where
  "xf0 ≡ extra_clause_field_C_update (λa. 0)"

lemma solver_map_xf0:
  assumes y: "heap_MsSolver_C s p = y"
  shows "heap_MsSolver_C_map p (λ_. arena_C_update xf0 y) s =
   heap_MsArena_C_map (sar p) (λ_. xf0 (arena_C y))
     (dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old (arena_C_update xf0 y))) s)"
  unfolding heap_MsSolver_C_map_def y[symmetric]
  by (simp add: upd_triv heap_MsHeap_C.write_same heap_MsWatchListVec_C.write_same)

lemma solver_rep_xf0:
  assumes rep: "solver_rep s p cs" and y: "heap_MsSolver_C s p = y"
  defines "t ≡ heap_MsSolver_C_map p (λ_. arena_C_update xf0 y) s"
  shows "solver_rep t p (cs⦇ar := (ar cs)⦇a_xfield := False⦈⦈) ∧ sfp t p ⊆ sfp s p ∧ lframe (ptr_span p) s t"
proof -
  let ?a = "sar p"
  let ?s1 = "dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old (arena_C_update xf0 y))) s"
  have eq: "t = heap_MsArena_C_map ?a (λ_. xf0 (arena_C y)) ?s1" unfolding t_def by (rule solver_map_xf0[OF y])
  have f1: "lframe {ptr_val p} s ?s1" by (rule lframe_ded_solver0)
  have dis: "{ptr_val p} ∩ cfp s p CAr = {}"
    using ptr_val_notin_fspan[of p CAr] OWN_cblk_span[OF solver_rep_OWN[OF rep], of CAr] ptr_span_self[of p]
    by (auto simp: cfp_split)
  have ar1: "arena_rep ?s1 ?a (ar cs)" and af1: "arena_fp ?s1 ?a = arena_fp s ?a"
    using crep_frame[OF solver_rep_crep[OF rep, of CAr] f1 dis] by simp_all
  have ya: "arena_C y = heap_MsArena_C ?s1 ?a" using y by auto
  note ar2 = arena_rep_struct_upd[OF ar1, where f="λ_. xf0 (heap_MsArena_C ?s1 ?a)", simplified]
  have wd: "unat (words_C (heap_MsArena_C ?s1 ?a)) = a_words (ar cs)"
           "unat (wasted_C (heap_MsArena_C ?s1 ?a)) = a_wasted (ar cs)"
    using ar1 by (simp_all add: arena_rep_def)
  have ar3: "arena_rep t ?a ((ar cs)⦇a_xfield := False⦈) ∧ arena_fp t ?a = arena_fp s ?a"
    using ar2 wd af1 eq ya by simp
  have f2: "lframe (ptr_span ?a) s ?s1" by (rule lframe_ded_solver_meet[OF sar_meet])
  have fr: "lframe (ptr_span ?a) s t"
    using lframe_trans[OF f2 lframe_heap_MsArena_C_map0[of ?a ?s1 "λ_. xf0 (arena_C y)"]] eq by simp
  have sd: "sded p s t"
  proof -
    have h: "heap_MsSolver_C t p = arena_C_update xf0 y" unfolding t_def by (rule heap_MsSolver_C.read_write_same)
    show ?thesis unfolding sded_def
    proof (intro allI)
      fix pe cs0
      have e: "scalars_fields (arena_C_update xf0 y) pe cs0 = scalars_fields y pe cs0"
        by (simp add: scalars_fields_def)
      show "scalars_fields (dedicated_heap_MsSolver_C t p) pe cs0 = scalars_fields (dedicated_heap_MsSolver_C s p) pe cs0"
        using scalars_fields_heap[of t p pe cs0] scalars_fields_heap[of s p pe cs0] e
        unfolding h y by simp
    qed
  qed
  have b: "solver_rep t p (cs⦇ar := (ar cs)⦇a_xfield := False⦈⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena[OF rep fr _ _ _ conjunct1[OF ar3] _ sd, where B="{}" and X="{}"])
       (use arena_span_sub[of ?a s] ar3 in ‹auto simp: sfresh_def›)
  have "lframe (ptr_span p) s t" by (rule lframe_mono[OF fr]) (use sar_span_sub[of p] in blast)
  then show ?thesis using b by simp
qed

lemma eo_xf0_write:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf0 (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇ar := (ar (sb ss))⦇a_xfield := False⦈⦈⦈) ∧ simp_step q s t"
    "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  note W = solver_rep_xf0[OF rep refl, folded t_def]
  show sd: "ssded q s t" unfolding t_def by (simp add: ssded_def)
  show "sdisj q s ⟹ sdisj q t" unfolding t_def by (simp add: sdisj_def)
  have st: "sstep s (bp q) {} t"
    by (rule sstepI[OF conjunct2[OF conjunct2[OF W]], of _ "{}"]) (use W span_sfp[of "bp q" s] in ‹auto simp: sfresh_def›)
  have hk: "coll_hook (hooks (sb ss)) ≠ 0 ⟶ coll_ctx (hooks (sb ss)) = ptr_val q" using sr.simp_rep_ctx[OF r] by blast
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇ar := (ar (sb ss))⦇a_xfield := False⦈⦈⦈) ∧ simp_step q s t"
    by (rule eo_sstep_g[OF r st conjunct1[OF W] sd]) (use hk in simp)
qed

section ‹Clause reads do not depend on the extra-field flag›

lemma eo_arena_xf_reads:
  fixes s :: lifted_globals and a :: "MsArena_C ptr" and v :: "8 word"
  defines "s' ≡ heap_MsArena_C_map a (extra_clause_field_C_update (λ_. v)) s"
  shows "ms_arena_get_const' a r s' = ms_arena_get_const' a r s" "clause_rep s' c cv = clause_rep s c cv"
    "acell s' a i = acell s a i"
proof -
  have h: "heap_MsArena_C s' a = extra_clause_field_C_update (λ_. v) (heap_MsArena_C s a)"
    unfolding s'_def by (rule heap_MsArena_C.read_write_same)
  have o: "heap_MsAllocation_C s' = heap_MsAllocation_C s" "heap_typing s' = heap_typing s"
    "heap_MsClause_C s' = heap_MsClause_C s" "heap_MsIntVec_C s' = heap_MsIntVec_C s" "heap_w32 s' = heap_w32 s"
    "ghost'state_'' s' = ghost'state_'' s"
    unfolding s'_def by simp_all
  show "acell s' a i = acell s a i" using h by simp
  show "clause_rep s' c cv = clause_rep s c cv"
    using o by (simp add: clause_rep_def int.rep_def int.fp_def int.blk_def)
  have ow: "⋀C B i. (⋀x. C x s' = C x s) ⟹ (⋀x. B x s' = B x s) ⟹ owhile C B i s' = owhile C B i s"
    by (simp add: owhile_def)
  show "ms_arena_get_const' a r s' = ms_arena_get_const' a r s"
    unfolding ms_arena_get_const'_def arena_index'_def obind_def ocondition_def oguard_def ogets_def oreturn_def K_def
    apply (subst ow)
      apply (simp add: h o split: prod.splits)
     apply (simp add: h o split: prod.splits)
    apply (simp add: h o split: prod.splits option.splits)
    done
qed

lemma cread_ok_xf:
  assumes wf: "arena_wf' ((ar cs)⦇a_xfield := x⦈)"
  shows "cread_ok cs"
  unfolding cread_ok_def
proof (intro allI impI)
  fix s p r assume rep: "solver_rep s p cs" and r: "r ∈ arefs (ar cs)"
  let ?a = "sar p" and ?v = "if x then 1 else 0 :: 8 word" and ?A1 = "(ar cs)⦇a_xfield := x⦈"
  let ?s' = "heap_MsArena_C_map ?a (extra_clause_field_C_update (λ_. ?v)) s"
  note R = eo_arena_xf_reads[where s=s and a="sar p" and v="if x then 1 else 0"]
  have ar: "arena_rep s ?a (ar cs)" by (rule solver_rep_arena[OF rep])
  have wd: "unat (words_C (heap_MsArena_C s ?a)) = a_words (ar cs)"
           "unat (wasted_C (heap_MsArena_C s ?a)) = a_wasted (ar cs)"
    using ar by (simp_all add: arena_rep_def)
  have ar': "arena_rep ?s' ?a ?A1"
    using arena_rep_struct_upd[OF ar, where f="extra_clause_field_C_update (λ_. ?v)"] wd by simp
  have r': "r ∈ arefs ?A1" using r by (simp add: arefs_def)
  have G: "ms_arena_get_const' ?a r ?s' = Some (cpt ?s' ?a ?A1 r)"
    using ms_arena_get_const'_spec_w2[OF ar' wf] r' by simp
  have C: "clause_rep ?s' (cpt ?s' ?a ?A1 r) (aclause ?A1 r)" by (rule arena_rep_cpt_w2(1)[OF ar' wf r'])
  have cp: "cpt ?s' ?a ?A1 r = cpt s ?a (ar cs) r" using R(3) by (simp add: cpt_def aidx_def)
  have ac: "aclause ?A1 r = cl cs r" by (simp add: aclause_def aidx_def cl_def)
  show "ms_arena_get_const' ?a r s = Some (cpt s ?a (ar cs) r) ∧ clause_rep s (cpt s ?a (ar cs) r) (cl cs r)"
    using G C R(1,2) cp ac by simp
qed

section ‹The final collection of the turn-off path keeps the formula›

text ‹What the turn-off collection keeps of the base solver ‹c› (before
  ‹ms_simp_cleanup_clauses›; ‹F› is the current formula ‹scur›).›
definition gc_keep :: "cst ⇒ formula ⇒ cst ⇒ bool" where
  "gc_keep c F c' ⟷ map (clits c') (cls c') @ units (root (α c')) = F ∧
     nv c' = nv c ∧ trail c' = trail c ∧ tlim c' = tlim c ∧ ass c' = ass c ∧ lvl c' = lvl c ∧
     dec c' = dec c ∧ ok c' = ok c ∧ failed c' = failed c ∧ qh c' = qh c ∧ cfg c' = cfg c ∧
     hooks c' = hooks c ∧ asm c' = asm c ∧ (lrn c = [] ⟶ lrn c' = [])"

lemma scur_cleanup:
  "scur ((cleanup_eff ss)⦇sb := (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈⦈) = scur ss"
proof -
  have f: "filter (slive ((cleanup_eff ss)⦇sb := (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈⦈))
              (cls (sb (cleanup_eff ss))) = filter (slive ss) (cls (sb ss))"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def slive_def filter_filter cu_keep_def alive_def arefs_def
                  aidx_def cl_def aclause_def conj_commute cong: filter_cong)
  show ?thesis using f
    by (simp add: scur_def cleanup_eff_def occ_clean_all_eff_def clits_def cl_def aclause_def aidx_def
                  α_def rootlen_def)
qed

lemma gc_off_keep:
  assumes sw: "swf H {} X Z c0" and I: "relinvX ((ar c0)⦇a_xfield := xf⦈) (db_refs c0) ρ T"
    and sc: "map (clits c0) (cls c0) @ units (root (α c0)) = F"
  shows "gc_keep c0 F (gc_reloc (clean_all_eff c0) ρ T)"
proof -
  let ?c = "clean_all_eff c0" let ?c' = "gc_reloc ?c ρ T"
  note CA = clean_all_swf[OF sw]
  obtain W where cW: "?c = c0⦇cst.wl := W, dirties := []⦈" using CA(3) by blast
  have gB: "∀r∈db_refs c0. aclause T (ρ r) = reloc_cl T (aclause (ar c0) r)"
    using I by (simp add: relinvX_def aclause_def aidx_def)
  have CL: "clits ?c' (ρ r) = clits c0 r" if "r ∈ db_refs c0" for r
    using gB that cW by (simp add: cl_def clits_def reloc_cl_def new_clause_def)
  have clsR: "set (cls c0) ⊆ db_refs c0" by (auto simp: db_refs_def)
  have mc: "map (clits ?c') (cls ?c') = map (clits c0) (cls c0)"
    using CL clsR cW by auto
  have rt: "root (α ?c') = root (α c0)" using cW by (simp add: α_def rootlen_def)
  have f1: "map (clits ?c') (cls ?c') @ units (root (α ?c')) = F" unfolding mc rt by (rule sc)
  show ?thesis unfolding gc_keep_def
    by (intro conjI f1) (use cW in ‹simp_all add: gc_reloc_def›)
qed

lemma swfx_cleanup_sc:
  assumes sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
  defines "c0 ≡ (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  shows "swf H {} X Z c0" "map (clits c0) (cls c0) @ units (root (α c0)) = scur ss"
proof -
  have c1: "sb (cleanup_eff ss) = (sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c0_def c1)
  show sw1: "swf H {} X Z c0" using swf_cleanup[OF sw] unfolding e0 by (simp add: cu_keep_def cl_def aclause_def aidx_def)
  have "scur ((cleanup_eff ss)⦇sb := c0⦈) = map (clits c0) (cls c0) @ units (root (α c0))"
    using swf_scur[of H X Z "(cleanup_eff ss)⦇sb := c0⦈"] sw1 by simp
  then show "map (clits c0) (cls c0) @ units (root (α c0)) = scur ss"
    using scur_cleanup[where ss=ss and x=x] by (simp add: c0_def)
qed

theorem ms_solver_garbage_collect'_off_keep:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss" and nx: "¬ a_xfield (ar (sb ss))"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃cR. sr.simp_rep t q ((cleanup_eff ss)⦇sb := cR⦈) ∧
         swf H {} {} {} cR ∧ arena_compact (ar cR) ∧ ¬ a_xfield (ar cR) ∧ gc_keep (sb ss) (scur ss) cR)))⦄"
proof -
  let ?c0 = "(sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  note SC = swfx_cleanup_sc[OF sw]
  have c1: "sb (cleanup_eff ss) = (sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have succ: "∃cR. sr.simp_rep t q ((cleanup_eff ss)⦇sb := cR⦈) ∧
         swf H {} {} {} cR ∧ arena_compact (ar cR) ∧ ¬ a_xfield (ar cR) ∧ gc_keep (sb ss) (scur ss) cR"
    if R: "sr.simp_rep t q ((cleanup_eff ss)⦇sb := gc_reloc (clean_all_eff ?c0) ρ T⦈)"
      and I: "relinvX ((ar ?c0)⦇a_xfield := a_xfield (ar (sb ss))⦈) (db_refs ?c0) ρ T"
      and xT: "a_xfield T = a_xfield (ar (sb ss))" for t ρ T
  proof -
    have nT: "¬ a_xfield T" using xT nx by simp
    note TO = gc_reloc_turn_off[OF SC(1) I nT]
    note K = gc_off_keep[OF SC(1) I SC(2)]
    have K': "gc_keep (sb ss) (scur ss) (gc_reloc (clean_all_eff ?c0) ρ T)"
      using K c1 by (simp add: gc_keep_def)
    obtain W where W: "clean_all_eff ?c0 = ?c0⦇cst.wl := W, dirties := []⦈"
      using clean_all_swf(3)[OF SC(1)] by blast
    show ?thesis using R TO(1,2) nT K' W by (intro exI[of _ "gc_reloc (clean_all_eff ?c0) ρ T"]) simp
  qed
  show ?thesis
    apply (rule ms_solver_garbage_collect'_hook[OF r nf h hn])
    apply (rule runs_to_weaken[OF ms_simp_garbage_collect'_off[OF r off nf sd ok sw]])
    apply (elim conjE disjE exE)
    subgoal by blast
    subgoal for res t ρ T using succ[of t ρ T] by blast
    done
qed

section ‹The turn-off block›

text ‹The ‹turn_off› branch of the cleanup of ‹ms_simp_eliminate'›
  (‹minisat_simp.c:891-928›), as AutoCorres2 produced it (with ‹base› =
  ‹bp q›), split into the release part and the rest.›
definition eo_rel :: "MsSimpSolver_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "eo_rel q ≡ do {
     ret ← liftE (ms_vec_clear' (PTR(MsIntVec_C) &(q→[''touched_C''])) 1);
     guard (λs. IS_VALID(MsSimpSolver_C) s q);
     occurs ← gets (λs. MsOccurrenceVec_C.data_C (occurs_C (heap_MsSimpSolver_C s q)));
     i ← liftE (whileLoop (λi s. i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s q)))
       (λi. do {
         guard (λs. IS_VALID(MsOccurrence_C) s (occurs +⇩p uint i));
         ret ← ms_cref_vec_clear' (PTR(MsCRefVec_C) &(occurs +⇩p uint i→[''refs_C''])) 1;
         guard (λs. IS_VALID(MsSimpSolver_C) s q);
         return (i + 1)
       }) 0);
     ret ← liftE (ms_occurrence_vec_clear' (PTR(MsOccurrenceVec_C) &(q→[''occurs_C''])) 1);
     ret ← liftE (ms_vec_clear' (PTR(MsIntVec_C) &(q→[''dirty_occ_C''])) 1);
     ret ← liftE (ms_vec_clear' (PTR(MsIntVec_C) &(q→[''n_occ_C''])) 1);
     ret ← liftE (ms_heap_clear' (PTR(MsHeap_C) &(q→[''elim_heap_C''])) 1);
     ret'_Bool'1 ← liftE (ms_queue_clear' (PTR(MsRefQueue_C) &(q→[''subsumption_C''])) 1);
     when (ret'_Bool'1 = 0) (liftE (solver_fail' (bp q)) >>= throw)
   }"

definition eo_fin :: "MsSimpSolver_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "eo_fin q ≡ do {
     guard (λs. IS_VALID(MsSimpSolver_C) s q);
     modify (λs. heap_MsSimpSolver_C_map q (λ_. use_simplification_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) s);
     guard (λs. IS_VALID(MsSolver_C) s (bp q));
     modify (λs. heap_MsSolver_C_map (bp q) (λ_. remove_satisfied_C_update (λ_. 1) (heap_MsSolver_C s (bp q))) s);
     modify (λs. heap_MsSolver_C_map (bp q) (λ_. arena_C_update (extra_clause_field_C_update (λa. 0)) (heap_MsSolver_C s (bp q))) s);
     ret'_Bool'1 ← liftE (ms_solver_rebuild_order_heap' (bp q));
     ret ← liftE (condition (λs. ret'_Bool'1 = 0)
       (return (1::int))
       (do {
         ret'_Bool'2 ← ms_solver_garbage_collect' (bp q);
         return (if ret'_Bool'2 = 0 then 1 else 0)
       }));
     unless (ret = 0) (throw 0);
     liftE (do {
       guard (λs. IS_VALID(MsSolver_C) s (bp q));
       modify (λs. heap_MsSolver_C_map (bp q) (λ_. collect_hook_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) s);
       modify (λs. heap_MsSolver_C_map (bp q) (λ_. collect_context_C_update (λ_. NULL) (heap_MsSolver_C s (bp q))) s)
     })
   }"

text ‹Typing of every typed non-stack cell outside the footprint is kept (as
  ‹Simp_Strengthen2.tyk›, which is not an ancestor).›
definition otyk :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "otyk q s t ⟷ (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶
                    heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q)"

lemma simp_step_otyk: "simp_step q s t ⟹ otyk q s t"
  unfolding simp_step_def otyk_def sfresh_def using lframe_typing_out by blast

lemma otyk_refl[simp]: "otyk q s s"
  by (simp add: otyk_def)

lemma otyk_trans:
  assumes 1: "otyk q s u" and 2: "otyk q u t"
  shows "otyk q s t"
  unfolding otyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  have u: "heap_typing u a = heap_typing s a" "a ∉ sr.ssfp u q" using 1 a by (auto simp: otyk_def)
  have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
  have sf: "a ∉ stack_free (heap_typing u)"
    using a root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing s" "heap_typing u"] sp u(1)
    by (auto simp: stack_free_def)
  show "heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q" using 2 u sf a by (auto simp: otyk_def)
qed

text ‹G-FR: the value frame of a step from ‹s›: everything outside the
  simplifier footprint of ‹s›, blocks ‹B› fresh at ‹s› and the caller cells
  ‹X› is unchanged.  Unlike ‹nstep› it says nothing about the footprint of the
  end state, so it also holds for a failed (‹Dead›) end state, whose
  simplifier footprint is not represented; with ‹otyk› it gives ‹nstep›
  (‹ofr_nstep›).›
definition ofr :: "MsSimpSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "ofr q X s t ⟷ (∃B. sfresh s (sr.ssfp s q) B ∧ lframe (sr.ssfp s q ∪ B ∪ X) s t)"

lemma ofr_refl[simp]: "ofr q X s s"
  unfolding ofr_def by (rule exI[of _ "{}"]) (simp add: sfresh_def)

lemma ofr_mono: "ofr q X s t ⟹ X ⊆ Y ⟹ ofr q Y s t"
  unfolding ofr_def by (blast intro: lframe_mono)

lemma simp_step_ofr: "simp_step q s t ⟹ ofr q X s t"
  unfolding simp_step_def ofr_def by (blast intro: lframe_mono)

lemma nstep_ofr: "nstep q X s t ⟹ ofr q X s t"
  unfolding nstep_def ofr_def by blast

lemma smstep_ofr: "smstep q s Y t ⟹ ofr q Y s t"
  unfolding smstep_def ofr_def by blast

lemma ofr_trans:
  assumes ot: "otyk q s u" and 1: "ofr q X s u" and 2: "ofr q Y u t"
  shows "ofr q (X ∪ Y) s t"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1 ∪ X) s u"
    using 1 by (auto simp: ofr_def)
  obtain B2 where b2: "sfresh u (sr.ssfp u q) B2" "lframe (sr.ssfp u q ∪ B2 ∪ Y) u t"
    using 2 by (auto simp: ofr_def)
  let ?A = "sr.ssfp s q ∪ B1 ∪ X"
  let ?B = "B1 ∪ ((B2 ∪ sr.ssfp u q) - ?A)"
  have fr: "sfresh s (sr.ssfp s q) ?B"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ ?B"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xA: "x ∉ ?A" and xu: "x ∈ B2 ∪ sr.ssfp u q" using x by auto
      have ty: "heap_typing u x = heap_typing s x" using lframe_typing_out[OF b1(2) xA] .
      show ?thesis
      proof (cases "x ∈ sr.ssfp u q")
        case True
        have "x ∉ sr.ssfp s q" using xA by blast
        then show ?thesis using ot True unfolding otyk_def by blast
      next
        case False
        then have "¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)" using xu b2(1) unfolding sfresh_def by blast
        then show ?thesis
        proof
          assume "¬ fst (heap_typing u x)" then show ?thesis using ty by simp
        next
          assume "x ∈ stack_free (heap_typing u)"
          then have "x ∈ stack_free (heap_typing s)" by (rule stack_free_pt) (use ty in simp)
          then show ?thesis by blast
        qed
      qed
    qed
  qed
  have "lframe (?A ∪ (sr.ssfp u q ∪ B2 ∪ Y)) s t" by (rule lframe_trans[OF b1(2) b2(2)])
  then have "lframe (sr.ssfp s q ∪ ?B ∪ (X ∪ Y)) s t" by (rule lframe_mono) blast
  then show ?thesis unfolding ofr_def using fr by blast
qed

lemma ofr_trans0: "otyk q s u ⟹ ofr q X s u ⟹ ofr q X u t ⟹ ofr q X s t"
  by (drule (2) ofr_trans) simp

lemma ofr_lframe:
  assumes 1: "ofr q X s u" and fr: "lframe C u t"
    and C: "∀a∈C. a ∈ sr.ssfp s q ∨ a ∈ X ∨ ¬ fst (heap_typing s a) ∨ a ∈ stack_free (heap_typing s)"
  shows "ofr q X s t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s u"
    using 1 by (auto simp: ofr_def)
  have f: "sfresh s (sr.ssfp s q) (B ∪ (C - X))" using b(1) C by (auto simp: sfresh_def)
  have "lframe (sr.ssfp s q ∪ B ∪ X ∪ C) s t" by (rule lframe_trans[OF b(2) fr])
  then have "lframe (sr.ssfp s q ∪ (B ∪ (C - X)) ∪ X) s t" by (rule lframe_mono) blast
  then show ?thesis unfolding ofr_def using f by blast
qed

lemma ofr_unX:
  assumes 1: "ofr q (C ∪ X) s t"
    and C: "∀a∈C. ¬ fst (heap_typing s a) ∨ a ∈ stack_free (heap_typing s)"
  shows "ofr q X s t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ (C ∪ X)) s t"
    using 1 by (auto simp: ofr_def)
  have f: "sfresh s (sr.ssfp s q) (B ∪ C)" using b(1) C by (auto simp: sfresh_def)
  have "lframe (sr.ssfp s q ∪ (B ∪ C) ∪ X) s t" by (rule lframe_mono[OF b(2)]) blast
  then show ?thesis unfolding ofr_def using f by blast
qed

lemma ofr_nstep:
  assumes ot: "otyk q s t" and 1: "ofr q X s t"
  shows "nstep q X s t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t"
    using 1 by (auto simp: ofr_def)
  let ?B = "B ∪ (sr.ssfp t q - sr.ssfp s q)"
  have f: "sfresh s (sr.ssfp s q) ?B" using b(1) ot by (auto simp: sfresh_def otyk_def)
  have "lframe (sr.ssfp s q ∪ ?B ∪ X) s t" by (rule lframe_mono[OF b(2)]) blast
  then show ?thesis unfolding nstep_def using f by blast
qed

definition eo_rel_eff :: "sst ⇒ sst" where
  "eo_rel_eff ss = ss⦇s_touched := [], s_occ := [], s_dirty_occ := [], s_nocc := [], s_eheap := [],
                      s_eix := replicate (length (s_eix ss)) (-1), s_queue := []⦈"

lemma eo_rel_spec:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "eo_rel q ∙ s ⦃λres t. sskeep q s0 t ∧ otyk q s t ∧ simp_step q s t ∧
           ((res = Exn 0 ∧ Dead t (bp q)) ∨ (res = Result () ∧ sr.simp_rep t q (eo_rel_eff ss)))⦄"
  unfolding eo_rel_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF eo_vclear[OF r k, where f=STouched, simplified]])
  subgoal premises P1 for r1 t1
  proof -
    have k1: "sskeep q s0 t1" and st1: "simp_step q s t1" and r1: "sr.simp_rep t1 q (siset STouched [] ss)"
      using P1 by simp_all
    have rv1: "r1 = Result ()" by (cases r1) (simp_all add: default_unit_def)
    show ?thesis
      unfolding rv1
      apply simp
      apply runs_to_vcg
      subgoal by (rule sr.simp_rep_valid[OF r1])
      apply (rule runs_to_weaken[OF eo_occ_loop2[OF r1 k1 refl]])
      subgoal premises P2 for r2 t2
      proof -
        obtain i where rv: "r2 = Result i" and rl: "rl_inv t1 q (siset STouched [] ss) i t2"
          and len: "length (s_occ (siset STouched [] ss)) ≤ unat i" and k2: "sskeep q s0 t2"
          using P2 by blast
        show ?thesis
          unfolding rv
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF eo_occ_clear[OF r1 rl len k2]])
          subgoal premises P3 for r3 t3
          proof -
            let ?s3 = "(siset STouched [] ss)⦇s_occ := []⦈"
            have k3: "sskeep q s0 t3" and st3: "simp_step q t1 t3" and r3: "sr.simp_rep t3 q ?s3" using P3 by simp_all
            have rv3: "r3 = Result ()" by (cases r3) (simp_all add: default_unit_def)
            show ?thesis
              unfolding rv3
              apply simp
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF eo_vclear[OF r3 k3, where f=SDirty, simplified]])
              subgoal premises P4 for r4 t4
              proof -
                let ?s4 = "siset SDirty [] ?s3"
                have k4: "sskeep q s0 t4" and st4: "simp_step q t3 t4" and r4: "sr.simp_rep t4 q ?s4" using P4 by simp_all
                have rv4: "r4 = Result ()" by (cases r4) (simp_all add: default_unit_def)
                show ?thesis
                  unfolding rv4
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF eo_vclear[OF r4 k4, where f=SNocc, simplified]])
                  subgoal premises P5 for r5 t5
                  proof -
                    let ?s5 = "siset SNocc [] ?s4"
                    have k5: "sskeep q s0 t5" and st5: "simp_step q t4 t5" and r5: "sr.simp_rep t5 q ?s5" using P5 by simp_all
                    have rv5: "r5 = Result ()" by (cases r5) (simp_all add: default_unit_def)
                    show ?thesis
                      unfolding rv5
                      apply simp
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF eo_heap_clear[OF r5 k5]])
                      subgoal premises P6 for r6 t6
                      proof -
                        let ?s6 = "?s5⦇s_eheap := [], s_eix := replicate (length (s_eix ?s5)) (-1)⦈"
                        have k6: "sskeep q s0 t6" and st6: "simp_step q t5 t6" and r6: "sr.simp_rep t6 q ?s6"
                          using P6 by simp_all
                        have st06: "simp_step q s t6"
                          using simp_step_trans[OF simp_step_trans[OF simp_step_trans[OF simp_step_trans[OF
                                  simp_step_trans[OF st1 _] st3] st4] st5] st6] rl by (simp add: rl_inv_def)
                        have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                        show ?thesis
                          unfolding rv6
                          apply simp
                          apply runs_to_vcg
                          apply (rule runs_to_weaken[OF eo_queue_clear[OF r6 k6, of 1]])
                          subgoal premises P7 for r7 t7
                          proof -
                            have k7: "sskeep q s0 t7" and st7: "simp_step q t6 t7" using P7 by simp_all
                            have st07: "simp_step q s t7" by (rule simp_step_trans[OF st06 st7])
                            have e: "?s6⦇s_queue := []⦈ = eo_rel_eff ss"
                              by (simp add: eo_rel_eff_def)
                            from P7 consider (ok) "r7 = Result 1" "sr.simp_rep t7 q (?s6⦇s_queue := []⦈)"
                              | (fl) "r7 = Result 0" "sr.simp_rep t7 q ?s6" by blast
                            then show ?thesis
                            proof cases
                              case ok
                              show ?thesis using ok k7 simp_step_otyk[OF st07] st07 e by simp
                            next
                              case fl
                              have sd7: "sdisj q t7" using k7 by (simp add: sskeep_def)
                              note FA = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF k7] solver_fail'_sfailed[OF fl(2)]]
                              show ?thesis
                                using fl(1)
                                apply simp
                                apply runs_to_vcg
                                apply (rule runs_to_weaken[OF FA])
                                subgoal premises P8 for r8 t8
                                proof -
                                  have rf: "sr.simp_rep t8 q (sfail ?s6)" and st8: "simp_step q t7 t8"
                                    using P8 by (simp_all add: sfailed_def)
                                  have dd: "Dead t8 (bp q)" using DeadI[OF sr.simp_rep_base[OF rf]] by simp
                                  show ?thesis using P8 dd simp_step_otyk[OF simp_step_trans[OF st07 st8]]
                                      simp_step_trans[OF st07 st8]
                                    by (cases r8) auto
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
              done
          qed
          done
      qed
      done
  qed
  done


lemma hksU_sel [simp]:
  "lv (cs⦇hooks := h⦈) = lv cs" "dl (cs⦇hooks := h⦈) = dl cs" "tlast (cs⦇hooks := h⦈) = tlast cs"
  "level_at (cs⦇hooks := h⦈) = level_at cs" "clits (cs⦇hooks := h⦈) = clits cs" "cl (cs⦇hooks := h⦈) = cl cs"
  "db_refs (cs⦇hooks := h⦈) = db_refs cs" "α (cs⦇hooks := h⦈) = α cs"
  "drop_refs R (cs⦇hooks := h⦈) = (drop_refs R cs)⦇hooks := h⦈"
  "wl_inv Q (cs⦇hooks := h⦈) = wl_inv Q cs"
  by (simp_all add: lv_def dl_def tlast_def level_at_def clits_def cl_def db_refs_def
      Simp_State.drop_refs_def fun_eq_iff α_def rootlen_def wl_inv_def)

lemma cfgE_sel [simp]:
  "lv (cs⦇cfg := c⦈) = lv cs" "dl (cs⦇cfg := c⦈) = dl cs" "tlast (cs⦇cfg := c⦈) = tlast cs"
  "level_at (cs⦇cfg := c⦈) = level_at cs" "clits (cs⦇cfg := c⦈) = clits cs" "cl (cs⦇cfg := c⦈) = cl cs"
  "db_refs (cs⦇cfg := c⦈) = db_refs cs" "α (cs⦇cfg := c⦈) = α cs"
  "drop_refs R (cs⦇cfg := c⦈) = (drop_refs R cs)⦇cfg := c⦈"
  "wl_inv Q (cs⦇cfg := c⦈) = wl_inv Q cs"
  by (simp_all add: lv_def dl_def tlast_def level_at_def clits_def cl_def db_refs_def
      Simp_State.drop_refs_def fun_eq_iff α_def rootlen_def wl_inv_def)

lemma swf_cfg: "swf H R X Z (cs⦇cfg := c⦈) = swf H R X Z cs"
  unfolding swf_def by (simp add: W0_def W1_def W2_def W3_def W4_def SW5_def W6_def SWX_def W7_def W8_def W9_def
      W10_def SW11_def)

lemma swf_hook0: "swf H R X Z cs ⟹ swf H R X Z (cs⦇hooks := (hooks cs)⦇coll_hook := 0, coll_ctx := y⦈⦈)"
  unfolding swf_def by (simp add: W0_def W1_def W2_def W3_def W4_def SW5_def W6_def SWX_def W7_def W8_def W9_def
      W10_def SW11_def)

text ‹The result of the turn-off block, relative to the state ‹ss› before it.›
definition eo_off_post :: "sst ⇒ sst ⇒ bool" where
  "eo_off_post ss S ⟷ ¬ s_use_simp S ∧ solver_wf (sb S) ∧ arena_compact (ar (sb S)) ∧
     coll_hook (hooks (sb S)) = 0 ∧ remove_satisfied (cfg (sb S)) ∧
     map (clits (sb S)) (cls (sb S)) @ units (root (α (sb S))) = scur ss ∧
     nv (sb S) = nv (sb ss) ∧ trail (sb S) = trail (sb ss) ∧ tlim (sb S) = tlim (sb ss) ∧
     ass (sb S) = ass (sb ss) ∧ lvl (sb S) = lvl (sb ss) ∧ dec (sb S) = dec (sb ss) ∧
     ok (sb S) = ok (sb ss) ∧ qh (sb S) = qh (sb ss) ∧
     asynch_interrupt (cfg (sb S)) = asynch_interrupt (cfg (sb ss)) ∧
     (lrn (sb ss) = [] ⟶ lrn (sb S) = []) ∧ asm (sb S) = asm (sb ss) ∧
     s_ecl S = s_ecl ss ∧ s_elim S = s_elim ss ∧ s_frozen S = s_frozen ss"

text ‹Typing frame of the final collection on the turn-off path (simplification
  off).  ‹SGC4.ms_simp_garbage_collect'_on_fr› proves the frame of the
  simplification-on path; ‹ms_simp_garbage_collect'_off_fr› below is
  ‹SGC2.ms_simp_garbage_collect'_off› with the frame of every outcome added
  (‹simp_step›).  (Moved here from Simp_GCO.)›
theorem ms_simp_garbage_collect'_off_fr:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
  defines "c0 ≡ (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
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
              have F23: "fstep (λu. sr.ssfp u q ∪ arena_fp u ptr) s2 {} s3"
                by (rule simp_step_fstep_tgt[OF st3]) (use a3 in simp)
              have e2: "sr.ssfp s2 q = sr.ssfp s q" using r2 by simp
              have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by simp
              have dps3: "ptr_span ptr ∩ sr.ssfp s3 q = {}" using b3(3) a3 af2 dps r2 by blast
              have ty3: "∀x∈ptr_span ptr. heap_typing s3 x = d x"
                using lframe_typing_out[OF b3(2)] dps r2 a3 af2 ty2 by blast
              have rb3: "solver_rep s3 (bp q) ?c1" by (rule sr.simp_rep_base[OF r3])
              have dt3: "arena_fp s3 ptr ∩ sfp s3 (bp q) = {}"
                using dps3 a3 af2 sr.sfp_ssfp[of s3 q] by blast
              have da3: "arena_fp s3 ptr ∩ sr.ssfp s3 q = {}" using dps3 a3 af2 by simp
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
              text ‹Frame of a tail from ‹s3› whose base relocation is a ‹gstep›.›
              have tail: "simp_step q s t7 ∧ sr.sofp t7 q = sr.sofp s3 q"
                if G: "GC.gstep (bp q) ptr s3 {} t" and fr6: "lframe (arena_fp t ptr) t t6"
                  and lr: "lframe (ptr_span ptr) t6 t7"
                  and sf7: "sfp t7 (bp q) ⊆ sfp t (bp q) ∪ arena_fp t ptr" for t t6 t7
              proof -
                obtain B4 where b4: "sfresh s3 (sfp s3 (bp q) ∪ arena_fp s3 ptr) B4"
                    "lframe (sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4 ∪ {}) s3 t"
                    "sfp t (bp q) ∪ arena_fp t ptr ⊆ sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4"
                  using G by (auto simp: GC.gstep_def)
                have LL: "lframe (sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4) s3 t7"
                  by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF b4(2) fr6] lr]])
                     (use b4(3) arena_span_sub[of ptr t] in blast)
                have dA: "(sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4) ∩ sr.sofp s3 q = {}"
                  by (rule frame_sfresh_disj[OF b4(1)])
                     (use sr.simp_rep_sofp_sfp[OF r3] da3 sr.sofp_ssfp[of s3 q] sr.simp_rep_typed[OF r3] sr.simp_rep_stack_disj[OF r3] in auto)
                have so: "sr.sofp t7 q = sr.sofp s3 q" by (rule sofp_lframe[OF r3 LL dA])
                have e7: "sr.ssfp t7 q ⊆ sr.ssfp s3 q ∪ arena_fp s3 ptr ∪ B4"
                  using so sf7 b4(3) sr.sfp_ssfp[of s3 q] by (auto simp: sr.ssfp_def)
                have "simp_step q s t7"
                  by (rule sgc_frame[OF L02 e2 af2 sfs F23 _ _ e7])
                     (use b4(1) LL sr.sfp_ssfp[of s3 q] in ‹auto elim: sfresh_mono_fp lframe_mono›)
                then show ?thesis using so by simp
              qed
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
                          "R = db_refs c0" "GC.gstep (bp q) ptr s3 {} t"
                      using Q5(3) by auto
                    then show ?thesis
                    proof cases
                      case fail
                      obtain T' where g: "Dead t (bp q)" "arena_rep t ptr T'" "arena_fp t ptr ∩ sfp t (bp q) = {}"
                          "GC.gstep (bp q) ptr s3 {} t"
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
                            using ty3 g(4) k6 by (auto simp: GC.gstep_def GC.tkeep_def)
                          have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                          have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using rt6 g(3) spu by blast
                          have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule arena_stack_release_local[OF al tyt])
                          have rt7: "solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) c' ∧
                              sfp (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) = sfp t6 (bp q)"
                            using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 by blast
                          have sk7: "sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule sk_rel_MsArena_C[OF al sk6 sskeep_refl[OF sd]])
                          have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                          have fr7: "simp_step q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            using tail[OF g(4) fr6 lr] rt7 rt6 by blast
                          show ?thesis unfolding rv6
                            apply (simp only: case_exception_or_result_Result)
                            apply runs_to_vcg
                            using rvt sk7 rt7 cu(2) fr7 by (auto intro: DeadI)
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
                          sr.simp_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) q (?ss1⦇sb := ?cR⦈) ∧
                          simp_step q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                        if mv: "sskeep q s t6 ∧ GC.tkeep ptr t t6 ∧ solver_rep t6 (bp q) (?cu⦇ar := T⦈) ∧
                          arena_rep t6 ptr (empty_arena (a_xfield T)) ∧
                          arena_fp t6 ptr = ptr_span ptr ∧ lframe (sfp t (bp q) ∪ arena_fp t ptr) t t6 ∧
                          sfp t6 (bp q) ⊆ sfp t (bp q) ∪ (arena_fp t ptr - ptr_span ptr)" for t6
                      proof -
                        let ?t7 = "heap_MsArena_C.stack_ptr_release 1 ptr t6"
                        have e: "?cu⦇ar := T⦈ = ?cR" by (simp add: gc_reloc_def)
                        have rt6: "solver_rep t6 (bp q) ?cR" using mv e by simp
                        have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                          using ty3 ok(5) mv by (auto simp: GC.gstep_def GC.tkeep_def)
                        have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using mv g(4) spu by blast
                        have lr: "lframe (ptr_span ptr) t6 ?t7" by (rule arena_stack_release_local[OF al tyt])
                        have rt7: "solver_rep ?t7 (bp q) ?cR ∧ sfp ?t7 (bp q) = sfp t6 (bp q)"
                          using solver_rep_frame[OF rt6 lr] dt6 by blast
                        have sk7: "sskeep q s ?t7" by (rule sk_rel_MsArena_C[OF al conjunct1[OF mv] sskeep_refl[OF sd]])
                        have fr6: "lframe (sfp t (bp q) ∪ arena_fp t ptr) t t6" using mv by blast
                        obtain B4 where b4: "sfresh s3 (sfp s3 (bp q) ∪ arena_fp s3 ptr) B4"
                            "lframe (sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4 ∪ {}) s3 t"
                            "sfp t (bp q) ∪ arena_fp t ptr ⊆ sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4"
                          using ok(5) by (auto simp: GC.gstep_def)
                        have dA: "(sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4) ∩ sr.sofp s3 q = {}"
                          by (rule frame_sfresh_disj[OF b4(1)])
                             (use sr.simp_rep_sofp_sfp[OF r3] da3 sr.sofp_ssfp[of s3 q] sr.simp_rep_typed[OF r3] sr.simp_rep_stack_disj[OF r3] in auto)
                        have L: "lframe (sfp s3 (bp q) ∪ arena_fp s3 ptr ∪ B4) s3 ?t7"
                          by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF b4(2) fr6] lr]])
                             (use b4(3) arena_span_sub[of ptr s3] spu in auto)
                        have bd: "sfp ?t7 (bp q) ∩ sr.sofp s3 q = {}" using rt7 mv b4(3) dA by blast
                        have sd7: "ssded q s3 ?t7" by (rule ssded_sym_trans[OF sskeep_ssded[OF sk3] sskeep_ssded[OF sk7]])
                        have hk: "coll_hook (hooks ?cR) ≠ 0 ⟶ coll_ctx (hooks ?cR) = ptr_val q"
                          using sr.simp_rep_ctx[OF r] hkR by simp
                        note K = sr.simp_rep_keep[OF r3 L dA conjunct1[OF rt7] bd sd7 hk]
                        have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                        have sf7: "sfp ?t7 (bp q) ⊆ sfp t (bp q) ∪ arena_fp t ptr" using rt7 mv by blast
                        have fl6: "lframe (arena_fp t ptr ∪ sfp t (bp q)) t t6" using fr6 by (simp add: Un_commute)
                        have fr7: "simp_step q s ?t7"
                        proof -
                          have e7: "sr.ssfp ?t7 q ⊆ sr.ssfp s3 q ∪ arena_fp s3 ptr ∪ B4"
                            using K sf7 b4(3) sr.sfp_ssfp[of s3 q] by (auto simp: sr.ssfp_def)
                          show ?thesis
                            by (rule sgc_frame[OF L02 e2 af2 sfs F23 _ _ e7])
                               (use b4(1) L sr.sfp_ssfp[of s3 q] in ‹auto elim: sfresh_mono_fp lframe_mono›)
                        qed
                        show ?thesis using K rvt sk7 fr7 by simp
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

theorem ms_solver_garbage_collect'_off_otyk:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λ_ t. sskeep q s t ∧ simp_step q s t ∧ otyk q s t⦄"
  by (rule ms_solver_garbage_collect'_hook[OF r nf h hn
        runs_to_weaken[OF ms_simp_garbage_collect'_off_fr[OF r off nf sd ok sw]]])
     (auto intro: simp_step_otyk)

text ‹The frame of the final collection on the turn-off path, under the
  premises ‹eo_fin_spec› has for it: ‹swf› up to the extra-field flag and the
  simplifier's collect hook installed (so the call dispatches to
  ‹ms_simp_garbage_collect›).  Without them the statement is not provable:
  for hook 0 or an ill-formed base the relocation may write a typed cell
  outside the footprint (see the header of Simp_GCO).›
definition gco_hyp :: "MsSimpSolver_C ptr ⇒ bool" where
  "gco_hyp q ⟷ (∀s ss H R X Z x. sr.simp_rep s q ss ⟶ ¬ s_use_simp ss ⟶ ¬ failed (sb ss) ⟶ sdisj q s ⟶ ca_ok ss ⟶
                  swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈) ⟶
                  coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook ⟶ coll_hook (hooks (sb ss)) ≠ 0 ⟶
                  ms_solver_garbage_collect' (bp q) ∙ s ?⦃λ_ t. otyk q s t⦄)"

theorem gco_hyp_holds: "gco_hyp q"
  unfolding gco_hyp_def
  by (intro allI impI, rule runs_to_partial_of_runs_to,
      rule runs_to_weaken[OF ms_solver_garbage_collect'_off_otyk], assumption+) simp

lemma eo_state_eq: "t' = t ⟹ f ∙ t ⦃Q⦄ ⟹ f ∙ t' ⦃Q⦄"
  by simp

lemma eo_fin_spec:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
    and nf: "¬ failed (sb ss)" and sw: "swf H R X Z (sb ss)" and xf: "a_xfield (ar (sb ss))"
    and oe: "s_occ ss = []" and de: "s_dirty_occ ss = []"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "eo_fin q ∙ s ⦃λres t. sdisj q t ∧ otyk q s t ∧ simp_step q s t ∧
           ((res = Exn 0 ∧ Dead t (bp q)) ∨ (res = Result () ∧ (∃S. sr.simp_rep t q S ∧ eo_off_post ss S)))⦄"
proof -
  let ?c1 = "(sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈"
  let ?c2 = "?c1⦇ar := (ar ?c1)⦇a_xfield := False⦈⦈"
  let ?ss1 = "ss⦇s_use_simp := False⦈"
  let ?ss2 = "?ss1⦇sb := ?c1⦈" let ?ss3 = "?ss2⦇sb := ?c2⦈"
  let ?t1 = "heap_MsSimpSolver_C_map q (λ_. use_simplification_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) s"
  let ?t2 = "heap_MsSolver_C_map (bp q) (λ_. remove_satisfied_C_update (λ_. 1) (heap_MsSolver_C ?t1 (bp q))) ?t1"
  let ?t3 = "heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf0 (heap_MsSolver_C ?t2 (bp q))) ?t2"
  have sd: "sdisj q s" using k by (simp add: sskeep_def)
  note W1 = eo_usesimp_write[OF r]
  have r1: "sr.simp_rep ?t1 q ?ss1" and st1: "simp_step q s ?t1" and sd1: "sdisj q ?t1" using W1 sd by auto
  note W2 = eo_remsat_write[OF r1]
  have r2: "sr.simp_rep ?t2 q ?ss2" and st2: "simp_step q ?t1 ?t2" and sd2: "sdisj q ?t2"
    and sk2: "ssded q ?t1 ?t2" using W2 sd1 by auto
  note W3 = eo_xf0_write[OF r2]
  have r3: "sr.simp_rep ?t3 q ?ss3" and st3: "simp_step q ?t2 ?t3" and sd3: "sdisj q ?t3"
    and sk3: "ssded q ?t2 ?t3" using W3 sd2 by auto
  have st03: "simp_step q s ?t3" by (rule simp_step_trans[OF simp_step_trans[OF st1 st2] st3])
  have w0: "W0 ?c2" using swfD(1)[OF sw] by (simp add: W0_def dl_def)
  have rb3: "solver_rep ?t3 (bp q) ?c2" using sr.simp_rep_base[OF r3] by simp
  note RB = lift_base[OF r3 sd3 ms_solver_rebuild_order_heap'_W0[OF rb3 w0]
                       ms_solver_rebuild_order_heap'_sk[OF sskeep_refl[OF sd3]] Int_empty_left]
  show ?thesis
    unfolding eo_fin_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule simp_bp_valid[OF sr.simp_rep_valid[OF r]])
    apply (rule eo_state_eq[where t="?t3"])
     apply (simp; fail)
    apply (rule runs_to_weaken[OF RB])
    subgoal premises P4 for r4 t4
    proof -
      have st4: "smstep q ?t3 {} t4" and k4: "sskeep q ?t3 t4" using P4 by simp_all
      have st04: "simp_step q s t4"
        using simp_step_trans[OF st03] st4 by (simp add: smstep_def simp_step_def)
      have k04: "sdisj q t4" using k4 by (simp add: sskeep_def)
      from P4 consider (d) "r4 = Result 0" "Dead t4 (bp q)"
        | (o) HH IX where "r4 = Result 1" "solver_rep t4 (bp q) (rebuild_eff ?c2 HH IX)" "rebuild_ok ?c2 HH IX"
        by blast
      then show ?thesis
      proof cases
        case d
        show ?thesis using d k04 simp_step_otyk[OF st04] st04 by simp
      next
        case o
        let ?c4 = "rebuild_eff ?c2 HH IX" let ?ss4 = "?ss3⦇sb := ?c4⦈"
        have r4: "sr.simp_rep t4 q ?ss4"
          by (rule rep_after[where Y="{}", OF r3 _ _ sskeep_ssded[OF k4] o(2)])
             (use P4 in ‹auto simp: rebuild_eff_def›)
        have sd4: "sdisj q t4" using k4 by (simp add: sskeep_def)
        have aw: "arena_wf' (ar (sb ss))" using swfD(6)[OF sw] by (simp add: SW5_def)
        have axe: "(ar (sb ss))⦇a_xfield := True⦈ = ar (sb ss)" using xf by (cases "ar (sb ss)") simp
        have cr: "cread_ok ?c4" by (rule cread_ok_xf[where x=True]) (use aw axe in ‹simp add: rebuild_eff_def›)
        have ca: "ca_ok ?ss4" using cr oe de by (simp add: ca_ok_def)
        have sw4: "swf H R X Z (?c4⦇ar := (ar ?c4)⦇a_xfield := True⦈⦈)"
        proof -
          have e: "?c4⦇ar := (ar ?c4)⦇a_xfield := True⦈⦈ = rebuild_eff ?c1 HH IX"
            using xf by (simp add: rebuild_eff_def)
          have ok1: "rebuild_ok ?c1 HH IX" using o(3) by (simp add: rebuild_ok_def)
          have s1: "swf H R X Z ?c1" using sw swf_cfg by blast
          show ?thesis unfolding e by (rule rebuild_swf[OF s1 ok1])
        qed
        have nx4: "¬ a_xfield (ar (sb ?ss4))" by (simp add: rebuild_eff_def)
        have nf4: "¬ failed (sb ?ss4)" using nf by (simp add: rebuild_eff_def)
        have h4: "coll_hook (hooks (sb ?ss4)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ?ss4)) ≠ 0"
          using h hn by (simp_all add: rebuild_eff_def)
        have sw4': "swf H R X Z ((sb ?ss4)⦇ar := (ar (sb ?ss4))⦇a_xfield := True⦈⦈)" using sw4 by simp
        have off4: "¬ s_use_simp ?ss4" by simp
        note GC = ms_solver_garbage_collect'_off_keep[OF r4 off4 nf4 sd4 ca nx4 sw4' h4]
        have gt: "ms_solver_garbage_collect' (bp q) ∙ t4 ?⦃λ_ t. simp_step q t4 t⦄"
          by (rule runs_to_partial_of_runs_to, rule runs_to_weaken[OF ms_solver_garbage_collect'_off_otyk[OF r4 off4 nf4 sd4 ca sw4' h4]]) simp
        note GC2 = runs_to_partial_runs_to_fuse[OF gt GC]
        show ?thesis
          unfolding o(1)
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF GC2])
          subgoal premises P5 for r5 t5
          proof -
            have st5: "simp_step q t4 t5" and k5: "sskeep q t4 t5" using P5 by simp_all
            have st05: "simp_step q s t5" by (rule simp_step_trans[OF st04 st5])
            have ty05: "otyk q s t5" by (rule simp_step_otyk[OF st05])
            have k05: "sdisj q t5" using k5 by (simp add: sskeep_def)
            from P5 consider (d) "r5 = Result 0" "Dead t5 (bp q)"
              | (o) cR where "r5 = Result 1" "sr.simp_rep t5 q ((cleanup_eff ?ss4)⦇sb := cR⦈)"
                  "swf H {} {} {} cR" "arena_compact (ar cR)" "¬ a_xfield (ar cR)"
                  "gc_keep (sb ?ss4) (scur ?ss4) cR"
              by blast
            then show ?thesis
            proof cases
              case d
              show ?thesis using d k05 ty05 st05 by simp
            next
              case o5: o
              let ?S5 = "(cleanup_eff ?ss4)⦇sb := cR⦈"
              note W6 = eo_hook_write[OF o5(2)]
              let ?t6 = "heap_MsSolver_C_map (bp q) (λ_. collect_hook_C_update (λ_. NULL) (heap_MsSolver_C t5 (bp q))) t5"
              let ?S6 = "?S5⦇sb := (sb ?S5)⦇hooks := (hooks (sb ?S5))⦇coll_hook := 0⦈⦈⦈"
              have r6: "sr.simp_rep ?t6 q ?S6" and st6: "simp_step q t5 ?t6" using W6 by simp_all
              note W7 = eo_ctx_write[OF r6]
              let ?t7 = "heap_MsSolver_C_map (bp q) (λ_. collect_context_C_update (λ_. NULL) (heap_MsSolver_C ?t6 (bp q))) ?t6"
              let ?S7 = "?S6⦇sb := (sb ?S6)⦇hooks := (hooks (sb ?S6))⦇coll_ctx := 0⦈⦈⦈"
              have r7: "sr.simp_rep ?t7 q ?S7" and st7: "simp_step q ?t6 ?t7" using W7 by simp_all
              have sd5: "sdisj q t5" using k5 by (simp add: sskeep_def)
              have k07: "sdisj q ?t7" using W6(3) W7(3) sd5 by simp
              have ty07: "otyk q s ?t7"
                by (rule otyk_trans[OF ty05 simp_step_otyk[OF simp_step_trans[OF st6 st7]]])
              have sl4: "slive ?ss4 = slive ss"
                by (simp add: fun_eq_iff slive_def cl_def alive_def rebuild_eff_def aclause_def aidx_def arefs_def)
              have sc4: "scur ?ss4 = scur ss"
                using sl4 by (simp add: scur_def clits_def cl_def rebuild_eff_def α_def rootlen_def aclause_def aidx_def)
              have G: "gc_keep (sb ?ss4) (scur ss) cR" using o5(6) sc4 by simp
              have swR: "swf H {} {} {} (sb ?S7)" using swf_hook0[OF o5(3), of 0] by simp
              have post: "eo_off_post ss ?S7"
                unfolding eo_off_post_def
              proof (intro conjI impI)
                show "solver_wf (sb ?S7)" by (rule swf_turn_off[OF swR]) (use o5(4,5) in simp_all)
              qed (use G o5(4) in ‹simp_all add: gc_keep_def rebuild_eff_def cleanup_eff_def occ_clean_all_eff_def›)
              have st07: "simp_step q s ?t7" by (rule simp_step_trans[OF st05 simp_step_trans[OF st6 st7]])
              have F: "sdisj q ?t7 ∧ otyk q s ?t7 ∧ simp_step q s ?t7 ∧ (∃S. sr.simp_rep ?t7 q S ∧ eo_off_post ss S)"
                using r7 k07 ty07 st07 post by blast
              have eqT: "?t7 = heap_MsSolver_C_map (bp q) (λ_. collect_context_C_update (λ_. NULL) (heap_MsSolver_C ?t6 (bp q))) t5"
                by (simp add: heap_MsSolver_C.write_comp o_def)
              note F' = F[unfolded eqT]
              show ?thesis
                unfolding o5(1)
                apply simp
                apply runs_to_vcg
                subgoal by (rule simp_bp_valid[OF sr.simp_rep_valid[OF o5(2)]])
                using F' by auto
            qed
          qed
          done
      qed
    qed
    done
qed


section ‹After turn-off: the core solve applies (K3)›

text ‹Every non-eliminated variable is a decision variable (needed for ‹DC›;
  ‹ms_simp_new_var q 1 1› creates decision variables and only the
  elimination clears the flag, of the eliminated variable).›
definition sdc :: "sst ⇒ bool" where
  "sdc S ⟷ (∀v<nv (sb S). v ∉ selim S ⟶ dec (sb S) ! v = 1)"

lemma models_append_eo: "models σ (A @ B) ⟷ models σ A ∧ models σ B"
  by (auto simp: models_def)

text ‹From the state ‹ss› before the turn-off block (simp invariant with
  ‹ok›, no learnt clause, root level, empty propagation queue) the result
  satisfies the core API invariant for the current formula ‹scur ss›, and the
  formula view (including the elimination stack for model extension) is
  unchanged, so the simp invariant ‹linv F› still holds.›
theorem eo_off_API:
  assumes p: "eo_off_post ss S" and li: "linv F (sv ss)" and okS: "ok (sb ss)" and dc: "sdc ss"
    and lr: "lrn (sb ss) = []" and tl: "tlim (sb ss) = []" and qh: "qh (sb ss) = length (trail (sb ss))"
  shows "API (scur ss) (sb S)" "scur S = scur ss" "sv S = sv ss" "linv F (sv S)"
proof -
  have P: "solver_wf (sb S)" "map (clits (sb S)) (cls (sb S)) @ units (root (α (sb S))) = scur ss"
    "nv (sb S) = nv (sb ss)" "trail (sb S) = trail (sb ss)" "tlim (sb S) = tlim (sb ss)"
    "dec (sb S) = dec (sb ss)" "ok (sb S) = ok (sb ss)" "qh (sb S) = qh (sb ss)"
    "lrn (sb S) = []" "s_ecl S = s_ecl ss" "s_elim S = s_elim ss" "s_frozen S = s_frozen ss"
    using p lr by (simp_all add: eo_off_post_def)
  have sw: "swf 0 {} {} {} (sb S)" by (rule solver_wf_swf[OF P(1)])
  show sc: "scur S = scur ss" using swf_scur[OF sw] P(2) by simp
  show sv: "sv S = sv ss" using sc P(3,6,10,11,12) by (simp add: sv_def selim_def sfroz_def sdec_def)
  show "linv F (sv S)" using li sv by simp
  note L = linvD[OF li]
  have dcS: "DC (sb S)"
    unfolding DC_def
  proof (intro ballI)
    fix r l assume r: "r ∈ set (cls (sb S))" and l: "l ∈ set (clits (sb S) r)"
    have C: "clits (sb S) r ∈ set (scur ss)" using r P(2)[symmetric] by auto
    have cv: "clits (sb S) r ∈ set (vcur (sv ss))" using C by (simp add: sv_def)
    have vl: "lit_var l < nv (sb ss)"
      using L(3) cv l by (auto simp: clause_ok_def valid_lit_def sv_def)
    have ne: "lit_var l ∉ selim ss"
    proof
      assume e: "lit_var l ∈ selim ss"
      have "lit_var l ∉ fvars (vcur (sv ss))" using L(6) e by (simp add: sv_def)
      moreover have "lit_var l ∈ fvars (vcur (sv ss))" using cv l by (auto simp: fvars_def)
      ultimately show False by blast
    qed
    show "dec (sb S) ! lit_var l = 1" using dc vl ne P(6) by (simp add: sdc_def)
  qed
  have tc: "trail_consistent (trail (sb S))" using solver_wfD(2)[OF P(1)] by (simp add: W1_def)
  have ai: "AINV (scur ss) (sb S)"
    unfolding AINV_def ainv_def solver_inv_def
    using okS P(7) P(9) tc P(2)[symmetric]
    by (auto simp: α_def models_append_eo take_is_prefix)
  show "API (scur ss) (sb S)"
    unfolding API_def using P(1) P(5) tl P(4,7,8) qh ai dcS by simp
qed


lemma eo_rel_eff_sel[simp]:
  "sb (eo_rel_eff ss) = sb ss" "s_occ (eo_rel_eff ss) = []" "s_dirty_occ (eo_rel_eff ss) = []"
  "s_ecl (eo_rel_eff ss) = s_ecl ss" "s_elim (eo_rel_eff ss) = s_elim ss" "s_frozen (eo_rel_eff ss) = s_frozen ss"
  "scur (eo_rel_eff ss) = scur ss"
proof -
  have "slive (eo_rel_eff ss) = slive ss" by (simp add: fun_eq_iff slive_def eo_rel_eff_def)
  then show "scur (eo_rel_eff ss) = scur ss" by (simp add: scur_def eo_rel_eff_def)
qed (simp_all add: eo_rel_eff_def)

lemma eo_off_post_rel: "eo_off_post (eo_rel_eff ss) S = eo_off_post ss S"
  by (simp add: eo_off_post_def)

text ‹The whole turn-off block, from the simplifier-phase invariant.›
theorem eo_off_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "do { eo_rel q; eo_fin q } ∙ s ⦃λres t. sdisj q t ∧ otyk q s t ∧ simp_step q s t ∧
           ((res = Exn 0 ∧ Dead t (bp q)) ∨ (res = Result () ∧ (∃S. sr.simp_rep t q S ∧ eo_off_post ss S)))⦄"
proof -
  note D = simp_wf_occD[OF w] simp_wfD[OF simp_wf_occD(1)[OF w]]
  have sw: "swf H R X Z (sb ss)" by (rule D(2))
  have xf: "a_xfield (ar (sb ss))" using D(10)[OF u] .
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF eo_rel_spec[OF r sskeep_refl[OF sd]]])
    subgoal premises P for r1 t1
    proof -
      have k1: "sskeep q s t1" and ty1: "otyk q s t1" and st1: "simp_step q s t1" using P by simp_all
      from P consider (d) "r1 = Exn 0" "Dead t1 (bp q)" | (o) "r1 = Result ()" "sr.simp_rep t1 q (eo_rel_eff ss)"
        by blast
      then show ?thesis
      proof cases
        case d
        then show ?thesis using k1 ty1 st1 by (simp add: sskeep_def)
      next
        case o
        let ?e = "eo_rel_eff ss"
        have pr: "¬ failed (sb ?e)" "swf H R X Z (sb ?e)" "a_xfield (ar (sb ?e))" "s_occ ?e = []" "s_dirty_occ ?e = []"
          "coll_hook (hooks (sb ?e)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ?e)) ≠ 0"
          using nf sw xf h hn by simp_all
        note F = eo_fin_spec[OF o(2) k1 pr]
        show ?thesis
          using o(1)
          apply simp
          apply (rule runs_to_weaken[OF F])
          using ty1 otyk_trans st1 simp_step_trans eo_off_post_rel by blast
      qed
    qed
    done
qed


section ‹The cleanup without turn-off›

definition eo_on :: "MsSimpSolver_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "eo_on q ≡ do {
     ret'_Bool'1 ← liftE (ms_simp_cleanup_clauses' q);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0)
       (return (1::int))
       (do {
         guard (λs. IS_VALID(MsSolver_C) s (bp q));
         fraction ← gets (λs. garbage_frac_C (heap_MsSolver_C s (bp q)));
         ret'_Bool'2 ← ms_solver_check_garbage' (bp q) fraction;
         return (if ret'_Bool'2 = 0 then 1 else 0)
       }));
     unless (ret = 0) (throw 0)
   }"

lemma swf_cls_arefs:
  assumes sw: "swf H R X Z c"
  shows "set (cls c) ⊆ arefs (ar c)"
proof -
  have "set (cls c) ⊆ db_refs (drop_refs R c) ∪ R" by (auto simp: db_refs_drop)
  moreover have "db_refs (drop_refs R c) ⊆ arefs (ar c)"
    using swf_reloc_hyps(11,12)[OF sw[unfolded swf_cfg[symmetric]] refl, of "a_xfield (ar c)" "{}" id 0]
    by (auto simp: db_refs_def)
  moreover have "R ⊆ arefs (ar c)" using swfD(6)[OF sw] unfolding SW5_def by auto
  ultimately show ?thesis by blast
qed

lemma simp_wf_full2_cleanup:
  assumes w: "simp_wf_full2 H F R X Z ss"
  shows "simp_wf_full2 H F {} X Z (cleanup_eff ss)" "sv (cleanup_eff ss) = sv ss"
    "sb (cleanup_eff ss) = (sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    "s_use_simp (cleanup_eff ss) = s_use_simp ss"
proof -
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  note C = simp_wf_occ_cleanup[OF D(1)]
  show sbe: "sb (cleanup_eff ss) = (sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    and "s_use_simp (cleanup_eff ss) = s_use_simp ss"
    by (simp_all add: cleanup_eff_def occ_clean_all_eff_def)
  have l: "simp_lens (cleanup_eff ss)" using D(2) by (simp add: simp_lens_def cleanup_eff_def occ_clean_all_eff_def)
  have qc: "qnt (cleanup_eff ss)" using qn by (simp add: qnt_def cleanup_eff_def occ_clean_all_eff_def)
  show "simp_wf_full2 H F {} X Z (cleanup_eff ss)" using C(1) l qc by (simp add: simp_wf_full2_def simp_wf_full_def)
  show "sv (cleanup_eff ss) = sv ss" by (rule C(2))
qed

text ‹Result of the cleanup without turn-off: the simplifier-phase invariant
  with no lazily removed clause, the same formula view.›
lemma sgc_res_asm[simp]: "asm (sb (sgc_res ss ρ T)) = asm (sb ss)"
proof -
  obtain W where e: "sb (sgc_res ss ρ T) =
      gc_reloc ((sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss)), cst.wl := W, dirties := []⦈) ρ T"
    using sgc_res_sb by blast
  show ?thesis by (simp add: e gc_reloc_def)
qed

definition eo_on_post :: "64 word ⇒ formula ⇒ sst ⇒ sst ⇒ bool" where
  "eo_on_post H F ss S ⟷ (∃X Z. simp_wf_full2 H F {} X Z S) ∧ sv S = sv ss ∧ s_use_simp S = s_use_simp ss ∧
     trail (sb S) = trail (sb ss) ∧ qh (sb S) = qh (sb ss) ∧ tlim (sb S) = tlim (sb ss) ∧ ok (sb S) = ok (sb ss) ∧
     hooks (sb S) = hooks (sb ss) ∧ cfg (sb S) = cfg (sb ss) ∧ (lrn (sb ss) = [] ⟶ lrn (sb S) = []) ∧
     asm (sb S) = asm (sb ss)"

lemma eo_on_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and w: "simp_wf_full2 H F R X Z ss" and u: "s_use_simp ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "eo_on q ∙ s ⦃λres t. sdisj q t ∧ otyk q s t ∧ simp_step q s t ∧
           ((res = Exn 0 ∧ Dead t (bp q)) ∨ (res = Result () ∧ (∃S. sr.simp_rep t q S ∧ eo_on_post H F ss S)))⦄"
proof -
  have w1: "simp_wf_full H F R X Z ss" using w by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have nf: "¬ failed (sb ss)" by (rule D(4))
  have ca: "ca_ok ss" by (rule simp_wf_occ_ca_ok[OF D(1) u nf])
  have aw: "arena_wfx (ar (sb ss))"
    using swfD(6)[OF D(3)] unfolding SW5_def arena_wfx_def by (metis arena_abs.update_convs(4) arena_abs.surjective)
  have cs: "set (cls (sb ss)) ⊆ arefs (ar (sb ss))" by (rule swf_cls_arefs[OF D(3)])
  note CU = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sskeep_refl[OF sd]]
              ms_simp_cleanup_clauses'_spec[OF r _ aw cs]]
  note E = simp_wf_full2_cleanup[OF w]
  let ?s1 = "cleanup_eff ss"
  show ?thesis
    unfolding eo_on_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF CU])
    subgoal using ca .
    subgoal premises P for r1 t1
    proof -
      have r1: "r1 = Result 1" and rt1: "sr.simp_rep t1 q ?s1" and st1: "simp_step q s t1" and k1: "sskeep q s t1"
        using P nf by simp_all
      have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
      have w2: "simp_wf_full2 H F {} X Z ?s1" by (rule E(1))
      have h1: "coll_hook (hooks (sb ?s1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ?s1)) ≠ 0"
        using h hn E(3) by simp_all
      have u1: "s_use_simp ?s1" using u E(4) by simp
      note CG = ms_solver_check_garbage'_full2[OF rt1 w2 u1 sd1 h1, of "garbage_frac_C (heap_MsSolver_C t1 (bp q))"]
      have post1: "eo_on_post H F ss ?s1"
        using w2 E(2,3,4) by (auto simp: eo_on_post_def)
      have postg: "eo_on_post H F ss (sgc_res ?s1 ρ T)"
        if "simp_wf_full2 H F {} {s_tmpunit (sgc_res ?s1 ρ T)} Z' (sgc_res ?s1 ρ T)" "sv (sgc_res ?s1 ρ T) = sv ?s1"
        for ρ T Z'
      proof -
        obtain W where e: "sb (sgc_res ?s1 ρ T) =
            gc_reloc ((sb ?s1)⦇cls := filter (cu_keep (sb ?s1)) (cls (sb ?s1)), cst.wl := W, dirties := []⦈) ρ T"
          using sgc_res_sb by blast
        have "cfg (sb (sgc_res ?s1 ρ T)) = cfg (sb ss)" "lrn (sb ss) = [] ⟶ lrn (sb (sgc_res ?s1 ρ T)) = []"
          using E(3) by (simp_all add: e gc_reloc_def)
        then show ?thesis using that E(2,3,4) by (auto simp: eo_on_post_def)
      qed
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule simp_bp_valid[OF sr.simp_rep_valid[OF rt1]])
        apply (rule runs_to_weaken[OF CG])
        subgoal premises Q for r2 t2
        proof -
          have k2: "sskeep q t1 t2" and st2: "simp_step q t1 t2" using Q by simp_all
          have sd2: "sdisj q t2" using k2 by (simp add: sskeep_def)
          have st12: "simp_step q s t2" by (rule simp_step_trans[OF st1 st2])
          have ty2: "otyk q s t2" by (rule simp_step_otyk[OF st12])
          from Q consider (f) "r2 = Result 0" "Dead t2 (bp q) ∨ sfailed q ?s1 t1 t2"
            | (s) "r2 = Result 1" "t2 = t1"
            | (g) ρ T Z' where "r2 = Result 1" "sr.simp_rep t2 q (sgc_res ?s1 ρ T)"
                "simp_wf_full2 H F {} {s_tmpunit (sgc_res ?s1 ρ T)} Z' (sgc_res ?s1 ρ T)" "sv (sgc_res ?s1 ρ T) = sv ?s1"
            by blast
          then show ?thesis
          proof cases
            case f
            have dd: "Dead t2 (bp q)"
              using f(2) DeadI[OF sr.simp_rep_base, of t2 q "sfail ?s1"] by (auto simp: sfailed_def)
            show ?thesis using f(1) dd sd2 ty2 st12 by simp
          next
            case s
            show ?thesis using s rt1 post1 sd2 ty2 st12 by auto
          next
            case g
            show ?thesis using g(1,2) postg[OF g(3,4)] sd2 ty2 st12 by auto
          qed
        qed
        done
    qed
    done
qed


section ‹Small steps of the loop helpers›

text ‹‹base->ok = false› (on an unsatisfiable resolvent / strengthening).›
lemma eo_ok0_write:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp q))) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇ok := False⦈⦈) ∧ simp_step q s t" "ssded q s t" "sdisj q s ⟹ sdisj q t"
proof -
  note rep = sr.simp_rep_base[OF r]
  note E = eo_base_write[OF r, where g="MsSolver_C.ok_C_update (λ_. 0)"
      and cs'="(sb ss)⦇ok := False⦈", folded t_def]
  have P: "addr_eq (MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
    "scalars_fields (MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp q))) (heap_MsReal_C s (spe (bp q)))
       ((sb ss)⦇ok := False⦈)"
    "nv ((sb ss)⦇ok := False⦈) = length (ass ((sb ss)⦇ok := False⦈))"
    using solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] by (simp_all add: addr_eq_def scalars_fields_def)
  have hk: "coll_hook (hooks (sb ss)) ≠ 0 ⟶ coll_ctx (hooks (sb ss)) = ptr_val q" using sr.simp_rep_ctx[OF r] by blast
  show "sr.simp_rep t q (ss⦇sb := (sb ss)⦇ok := False⦈⦈) ∧ simp_step q s t" "ssded q s t" "sdisj q s ⟹ sdisj q t"
    using E[OF P(1,2) _ P(3)] hk by simp_all
qed

text ‹An unsatisfiable input keeps the simp invariant with ‹ok = false›.›
lemma simp_inv_ok0:
  assumes "simp_inv F S" "¬ satisfiable F"
  shows "simp_inv F (S⦇sb := (sb S)⦇ok := False⦈⦈)"
proof -
  have sl: "slive (S⦇sb := (sb S)⦇ok := False⦈⦈) = slive S" by (simp add: fun_eq_iff slive_def cl_def alive_def)
  show ?thesis using assms sl by (simp add: simp_inv_def occ_inv_def queue_ok_def clits_def cl_def)
qed

text ‹‹ms_solver_interrupted› on the embedded base does not change the state.›
lemma eo_interrupted:
  assumes r: "sr.simp_rep s q ss" and hk: "hook_ok (sb ss)"
  shows "ms_solver_interrupted' (bp q) ∙ s ⦃λres t. t = s ∧ (∃v. res = Result v) ∧
           (asynch_interrupt (cfg (sb ss)) ⟶ res = Result 1)⦄"
  by (rule runs_to_weaken[OF ms_solver_interrupted'_spec[OF sr.simp_rep_base[OF r] hk]]) auto


section ‹The loop invariant and the parametric hypotheses›

text ‹Simplifier-phase facts every state of the elimination loop has
  (also the unsatisfiable exits): the simp invariant with the queue fact, the
  simplifier's collect hook, the configuration of the main theorem.›
definition ebase :: "64 word ⇒ formula ⇒ sst ⇒ bool" where
  "ebase H F S ⟷ (∃R X Z. simp_wf_full2 H F R X Z S) ∧ s_use_simp S ∧
     coll_hook (hooks (sb S)) = H ∧ H = ptr_val core.simp_collect_hook ∧ H ≠ 0 ∧
     ¬ s_use_asymm S ∧ ¬ s_use_rcheck S ∧ ¬ remove_satisfied (cfg (sb S)) ∧
     lrn (sb S) = [] ∧ tlim (sb S) = []"

text ‹Backward-subsumption completeness (Simp_Strengthen's ‹bfree›,
  SR3_DESIGN.md 2(d)) stated over the live original clauses only, so that it
  does not mention the removed set ‹R›; ‹ebfree_bfree› gives ‹bfree› for any
  ‹R› of the simp invariant.›
definition slcl :: "sst ⇒ lit list list" where
  "slcl S = map (clits (sb S)) (filter (slive S) (cls (sb S)))"

definition ebfree :: "int ⇒ nat ⇒ sst ⇒ bool" where
  "ebfree L B S ⟷ (∀C∈set (slcl S). (L = -1 ∨ int (length C) < L) ⟶
     (∀l∈set C. lit_neg l ∉ set (take B (trail (sb S)))))"

lemma ebfree_bfree:
  assumes "swf H R X Z (sb S)"
  shows "bfree L B R (sb S) ⟷ ebfree L B S"
proof -
  have w: "SW5 R X Z (sb S)" using swfD(6)[OF assms] .
  have e: "r ∈ set (cls (sb S)) ⟹ r ∉ R ⟷ slive S r" for r
    using SW5_alive_cls[OF w] SW5_R[OF w] by (auto simp: slive_def)
  show ?thesis unfolding bfree_def ebfree_def slcl_def small_def using e by auto
qed

lemma ebfree_cong:
  "slcl S' = slcl S ⟹ trail (sb S') = trail (sb S) ⟹ ebfree L B S' = ebfree L B S"
  by (simp add: ebfree_def)

lemma slcl_scur:
  assumes "scur S' = scur S" "root (α (sb S')) = root (α (sb S))"
  shows "slcl S' = slcl S"
  using assms by (simp add: scur_def slcl_def)

text ‹The loop invariant: in addition, decision variables (‹sdc›), the
  backward-subsumption cursor inside the trail, and an empty propagation
  queue unless an interrupt was recorded (finding F-E1).›
definition einv :: "64 word ⇒ formula ⇒ sst ⇒ bool" where
  "einv H F S ⟷ ebase H F S ∧ sdc S ∧
     0 ≤ s_bwd_assigns S ∧ nat (s_bwd_assigns S) ≤ length (trail (sb S)) ∧ qh (sb S) ≤ length (trail (sb S)) ∧
     (ok (sb S) ∧ ¬ asynch_interrupt (cfg (sb S)) ⟶ qh (sb S) = length (trail (sb S))) ∧
     ebfree (s_subsumption_lim S) (nat (s_bwd_assigns S)) S"

lemma einv_bfree:
  "einv H F S ⟹ simp_wf_full2 H F R X Z S ⟹ bfree (s_subsumption_lim S) (nat (s_bwd_assigns S)) R (sb S)"
  using ebfree_bfree[OF simp_wf_occD(2)[OF simp_wf_fullD(1)[OF simp_wf_full2D(1)]]]
  by (auto simp: einv_def)

text ‹What every step keeps relative to an earlier state.›
definition ekeep :: "sst ⇒ sst ⇒ bool" where
  "ekeep S S' ⟷ nv (sb S') = nv (sb S) ∧ s_frozen S' = s_frozen S ∧ selim S ⊆ selim S' ∧
     s_use_elim S' = s_use_elim S ∧ hooks (sb S') = hooks (sb S) ∧ asm (sb S') = asm (sb S) ∧
     (asynch_interrupt (cfg (sb S)) ⟶ asynch_interrupt (cfg (sb S')))"

lemma ekeep_refl[simp]: "ekeep S S"
  by (simp add: ekeep_def)

lemma ekeep_trans: "ekeep S1 S2 ⟹ ekeep S2 S3 ⟹ ekeep S1 S3"
  by (auto simp: ekeep_def)

text ‹The components of the termination measures a step without
  elimination keeps.›
definition estay :: "sst ⇒ sst ⇒ bool" where
  "estay S S' ⟷ slits S' = slits S ∧ s_ntouched S' = s_ntouched S ∧ trail (sb S') = trail (sb S) ∧
     s_bwd_assigns S' = s_bwd_assigns S"

lemma estay_refl[simp]: "estay S S"
  by (simp add: estay_def)

lemma estay_trans: "estay S1 S2 ⟹ estay S2 S3 ⟹ estay S1 S3"
  by (simp add: estay_def)

text ‹Frame of a failure: typing of the outside typed non-stack cells kept,
  and they stay outside the base footprint (enough to release stack cells
  around a dead base, ‹Dead_frame›).›
definition otykD :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "otykD q s t ⟷ (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶
                    heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q))"

lemma otyk_otykD: "otyk q s t ⟹ otykD q s t"
  unfolding otyk_def otykD_def using sr.sfp_ssfp by blast

lemma otyk_otykD_trans:
  assumes 1: "otyk q s u" and 2: "otykD q u t"
  shows "otykD q s t"
  unfolding otykD_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  have u: "heap_typing u a = heap_typing s a" "a ∉ sr.ssfp u q" using 1 a by (auto simp: otyk_def)
  have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
  have sf: "a ∉ stack_free (heap_typing u)"
    using a root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing s" "heap_typing u"] sp u(1)
    by (auto simp: stack_free_def)
  show "heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q)" using 2 u sf a by (auto simp: otykD_def)
qed

text ‹A step with write set ‹Y› that keeps the typing of ‹Y› (typed cells
  outside the footprint) keeps the outside typing.›
lemma smstep_otyk:
  assumes st: "smstep q s Y t" and ty: "∀y∈Y. heap_typing t y = heap_typing s y"
  shows "otyk q s t"
  unfolding otyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ Y) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: smstep_def)
  have aB: "a ∉ B" using b(1) a by (auto simp: sfresh_def)
  have "heap_typing t a = heap_typing s a"
  proof (cases "a ∈ Y")
    case True then show ?thesis using ty by blast
  next
    case False then show ?thesis using lframe_typing_out[OF b(2)] a aB by blast
  qed
  then show "heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q" using b(3) a aB by blast
qed

lemma nstep_otyk: "nstep q Y s t ⟹ ∀y∈Y. heap_typing t y = heap_typing s y ⟹ otyk q s t"
  by (rule smstep_otyk) (simp_all add: nstep_def smstep_def)

text ‹Backward subsumption as called by ‹simp_eliminate_round›
  (verbose, cell ‹outp›), from the loop invariant with ‹ok›.  Outcomes:
  unsatisfiable (‹*outp = 0›; the invariant holds once the caller clears ‹ok›); finished (queue empty, cursor at the trail end,
  no growth of the clause literals, and the heap and touched counter kept if
  nothing changed) or interrupted (A11: the sticky interrupt flag set, queue
  empty, ‹qh› rewound; the loop invariant allows that); failure.›
definition bsubv_hyp :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ bool" where
  "bsubv_hyp q H F ⟷ (∀s ss (inz::lifted_globals) outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ einv H F ss ⟶ ok (sb ss) ⟶
     root_ptr_valid (heap_typing s) outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_backward_subsumption_verbose' q 1 outp ∙ s ⦃λres t. sdisj q t ∧ ofr q (ptr_span outp) s t ∧
       ((res = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t outp ∧
          (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧ selim ss' = selim ss ∧
            ((heap_w8 t outp = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
             (heap_w8 t outp ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧ s_queue ss' = [] ∧
              (asynch_interrupt (cfg (sb ss')) ∨
               (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
                (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss))))))) ∨
        (res = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))⦄)"

text ‹Elimination of one candidate variable ‹v› (not eliminated, not frozen,
  unassigned), from the loop invariant with ‹ok›.  Outcomes: unsatisfiable
  (‹*cp = 0›; the invariant holds once the caller clears ‹ok›); not eliminated (the measure components and the heap kept) or
  eliminated (‹selim› grows by ‹v›; ‹sdc› in ‹einv› then says that the
  decision flag is cleared only at ‹v›); failure.›
definition elim_hyp :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ bool" where
  "elim_hyp q H F ⟷ (∀s ss (inz::lifted_globals) cp v.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ einv H F ss ⟶ ok (sb ss) ⟶
     v < nv (sb ss) ⟶ v ∉ selim ss ⟶ v ∉ sfroz ss ⟶ ass (sb ss) ! v = 2 ⟶ s_use_elim ss ⟶
     root_ptr_valid (heap_typing s) cp ⟶ ptr_span cp ∩ sr.ssfp s q = {} ⟶
     ms_simp_eliminate_var' q (int v) cp ∙ s ⦃λres t. sdisj q t ∧ ofr q (ptr_span cp) s t ∧
       ((res = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t cp ∧
          (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧
            ((heap_w8 t cp = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
             (heap_w8 t cp ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧
              ((selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss) ∨
               selim ss' = insert v (selim ss)))))) ∨
        (res = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))⦄)"


section ‹Small steps of the candidate step›

lemma heap_percolate_down'_typ: "heap_percolate_down' h i ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding heap_percolate_down'_def
  apply runs_to_vcg
  apply (all ‹(rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_typing u = heap_typing s"])?›)
  apply (all ‹clarsimp?›)
  apply (all ‹(runs_to_vcg)?›)
  done

lemma ms_heap_remove_min'_typ: "ms_heap_remove_min' h out ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_heap_remove_min'_def
  supply runs_to_partial_weaken[OF heap_percolate_down'_typ, runs_to_vcg]
  by runs_to_vcg

lemma ms_heap_remove_min'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_remove_min' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_remove_min'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ec_heap_fp: "sr.simp_rep s q ss ⟹ heap_fp s (seh q) ⊆ sr.ssfp s q"
  using sr.scfp_sofp[of s q ss SEh] sr.sofp_ssfp by force

lemma ec_ecmp_fp: "sr.simp_rep s q ss ⟹ ecmp_fp s (seh q) ⊆ sr.ssfp s q"
proof -
  assume r: "sr.simp_rep s q ss"
  have c: "ecmp_ctx s (seh q) = q"
    using sr.simp_rep_hfields[OF r] by (cases q) (simp add: ecmp_ctx_def)
  show ?thesis using sr.scfp_sofp[OF r, of "SV SNocc"] sr.sofp_ssfp c by (force simp: ecmp_fp_def)
qed

text ‹Removal of the minimum of the (nonempty) elimination heap into a cell
  ‹out› outside the footprint.›
lemma ec_pop:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and ed: "elim_fn_distinct"
    and w: "simp_wf_full H F R X Z ss" and u: "s_use_simp ss" and ne: "s_eheap ss ≠ []"
    and ov: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out)" and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_heap_remove_min' (seh q) out ∙ s ⦃λres t. res = Result 1 ∧ sskeep q s0 t ∧ nstep q (ptr_span out) s t ∧
     heap_typing t = heap_typing s ∧
     sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = s_eheap ss ! 0 ∧
     (∃HS' IX'. sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧
        mset HS' = mset (s_eheap ss) - {#s_eheap ss ! 0#} ∧ length IX' = length (s_eix ss))⦄"
proof -
  note D = simp_wf_fullD[OF w]
  have nvb: "nv (sb ss) < 2^31" by (rule simp_wf_full_nv[OF w])
  have ln: "2 * nv (sb ss) ≤ length (s_nocc ss)" "length (s_eix ss) ≤ nv (sb ss)"
    using D(2) u by (simp_all add: simp_lens_def)
  note hr = sr.simp_rep_eheap[OF r]
  note cmp = simp_rep_ecmp_ok[OF r ed nvb ln(1)]
  have o1: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧ ptr_span out ∩ heap_fp s (seh q) = {}"
    using ov od ec_heap_fp[OF r] by blast
  have o2: "ptr_span out ∩ ecmp_fp s (seh q) = {}" using od ec_ecmp_fp[OF r] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_heap_remove_min'_typ
             runs_to_partial_runs_to_fuse[OF ms_heap_remove_min'_sk[OF k]
                ms_heap_remove_min'_espec[OF hr cmp ln(2) o1 o2]]]])
    apply (simp only: if_not_P[OF ne])
    apply (elim conjE exE)
    subgoal premises P for res t HS' IX'
    proof -
      have kt: "sskeep q s0 t" using P by blast
      have sdt: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
      have fr: "lframe (sr.scfp s q SEh ∪ {} ∪ ptr_span out) s t" using P by simp
      have K: "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
      proof (rule sr.simp_rep_comp_step[where c=SEh, OF r fr _ od _ _ _ _ _ _ sdt])
        show "sr.screp t q SEh (ss⦇s_eheap := HS', s_eix := IX'⦈)" using P by simp
        show "sr.scfp t q SEh ⊆ sr.scfp s q SEh ∪ {}" using P by simp
        show "sr.screp u q c' (ss⦇s_eheap := HS', s_eix := IX'⦈) = sr.screp u q c' ss" if "c' ≠ SEh" for c' u
          using that by (cases c') (simp_all add: siget_upd)
        show "simp_scalars x (ss⦇s_eheap := HS', s_eix := IX'⦈) = simp_scalars x ss" for x
          by (simp add: simp_scalars_def)
      qed (use P in ‹simp_all add: sfresh_def›)
      have st: "nstep q (ptr_span out) s t"
        unfolding nstep_def
        by (rule exI[of _ "{}"]) (use fr K ec_heap_fp[OF r] in ‹auto simp: sfresh_def intro: lframe_mono›)
      show ?thesis using P K st kt by blast
    qed
    done
qed

lemma slits_scur:
  assumes "scur S' = scur S" "root (α (sb S')) = root (α (sb S))"
  shows "slits S' = slits S"
proof -
  have "map (clits (sb S')) (filter (slive S') (cls (sb S'))) = map (clits (sb S)) (filter (slive S) (cls (sb S)))"
    using assms by (simp add: scur_def)
  then have "map length (map (clits (sb S')) (filter (slive S') (cls (sb S')))) =
             map length (map (clits (sb S)) (filter (slive S) (cls (sb S))))" by simp
  then show ?thesis by (simp add: slits_def comp_def)
qed

lemma root_alpha_eq: "trail c' = trail c ⟹ tlim c' = tlim c ⟹ root (α c') = root (α c)"
  by (simp add: α_def rootlen_def)

lemma sdc_cong: "nv (sb S') = nv (sb S) ⟹ selim S' = selim S ⟹ dec (sb S') = dec (sb S) ⟹ sdc S' = sdc S"
  by (simp add: sdc_def)

lemma sgc_res_scal[simp]:
  "s_eheap (sgc_res ss ρ T) = s_eheap ss" "s_ntouched (sgc_res ss ρ T) = s_ntouched ss"
  "s_bwd_assigns (sgc_res ss ρ T) = s_bwd_assigns ss" "s_frozen (sgc_res ss ρ T) = s_frozen ss"
  "s_elim (sgc_res ss ρ T) = s_elim ss" "s_use_simp (sgc_res ss ρ T) = s_use_simp ss"
  "s_use_asymm (sgc_res ss ρ T) = s_use_asymm ss" "s_use_rcheck (sgc_res ss ρ T) = s_use_rcheck ss"
  "s_use_elim (sgc_res ss ρ T) = s_use_elim ss"
  by (simp_all add: sgc_res_def)

lemma sgc_res_cfg_lrn:
  "cfg (sb (sgc_res ss ρ T)) = cfg (sb ss)" "lrn (sb ss) = [] ⟹ lrn (sb (sgc_res ss ρ T)) = []"
proof -
  obtain W where e: "sb (sgc_res ss ρ T) =
      gc_reloc ((sb ss)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss)), cst.wl := W, dirties := []⦈) ρ T"
    using sgc_res_sb by blast
  show "cfg (sb (sgc_res ss ρ T)) = cfg (sb ss)" "lrn (sb ss) = [] ⟹ lrn (sb (sgc_res ss ρ T)) = []"
    by (simp_all add: e gc_reloc_def)
qed

lemma selim_sgc_res[simp]: "selim (sgc_res ss ρ T) = selim ss"
  by (simp add: selim_def)

text ‹‹ms_solver_check_garbage› on the base from a state of the loop invariant.›
lemma ec_cg:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ⦃λres t. sdisj q t ∧ otyk q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ Dead t (bp q)) ∨
      (res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ekeep ss ss' ∧ estay ss ss' ∧
                               selim ss' = selim ss ∧ s_eheap ss' = s_eheap ss ∧ ok (sb ss') = ok (sb ss) ∧
                               cfg (sb ss') = cfg (sb ss))))⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have u: "s_use_simp ss" and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook"
    and hn: "coll_hook (hooks (sb ss)) ≠ 0" using I by (auto simp: einv_def ebase_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_check_garbage'_full2[OF r w u sd h hn]])
    fix res t
    assume P: "sskeep q s t ∧ simp_step q s t ∧
      ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
       (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
         simp_wf_full2 H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss))))"
    have sdt: "sdisj q t" using P by (simp add: sskeep_def)
    have ty: "otyk q s t" using P simp_step_otyk by blast
    have stt: "simp_step q s t" using P by blast
    have G: "einv H F (sgc_res ss ρ T) ∧ ekeep ss (sgc_res ss ρ T) ∧ estay ss (sgc_res ss ρ T)"
      if w2: "simp_wf_full2 H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T)" and sv: "sv (sgc_res ss ρ T) = sv ss"
      for ρ T Z'
    proof -
      let ?g = "sgc_res ss ρ T"
      have sc: "scur ?g = scur ss" using sv by (simp add: sv_def)
      have sl: "slits ?g = slits ss" by (rule slits_scur[OF sc root_alpha_eq]) simp_all
      note L = sgc_res_cfg_lrn[of ss ρ T]
      have lr: "lrn (sb ss) = []" using I by (simp add: einv_def ebase_def)
      have "ebase H F ?g" using I w2 L lr by (auto simp: einv_def ebase_def)
      moreover have "sdc ?g = sdc ss" by (rule sdc_cong) simp_all
      moreover have "ebfree (s_subsumption_lim ?g) (nat (s_bwd_assigns ?g)) ?g =
                     ebfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss"
      proof -
        have "s_subsumption_lim ?g = s_subsumption_lim ss" by (simp add: sgc_res_def)
        moreover have "ebfree L B ?g = ebfree L B ss" for L B
          using ebfree_cong[OF slcl_scur[OF sc root_alpha_eq]] by simp
        ultimately show ?thesis by simp
      qed
      ultimately show ?thesis using I sl L by (auto simp: einv_def ekeep_def estay_def)
    qed
    show "sdisj q t ∧ otyk q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ Dead t (bp q)) ∨
      (res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ekeep ss ss' ∧ estay ss ss' ∧
                               selim ss' = selim ss ∧ s_eheap ss' = s_eheap ss ∧ ok (sb ss') = ok (sb ss) ∧
                               cfg (sb ss') = cfg (sb ss))))"
    proof -
      from P consider (f) "res = Result 0" "Dead t (bp q) ∨ sfailed q ss s t" | (o) "res = Result 1" "t = s"
        | (g) ρ T Z' where "res = Result 1" "sr.simp_rep t q (sgc_res ss ρ T)"
          "simp_wf_full2 H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T)" "sv (sgc_res ss ρ T) = sv ss"
        by blast
      then show ?thesis
      proof cases
        case f
        have "Dead t (bp q)" using f(2) DeadI[OF sr.simp_rep_base, of t q "sfail ss"] by (auto simp: sfailed_def)
        then show ?thesis using f(1) sdt ty stt by simp
      next
        case o
        then show ?thesis using sdt ty stt r I by auto
      next
        case g
        show ?thesis using g(1,2) G[OF g(3,4)] sdt ty stt sgc_res_cfg_lrn[of ss ρ T] by auto
      qed
    qed
  qed
qed

lemma ebase_ok0:
  assumes b: "ebase H F S" and ns: "¬ satisfiable F"
  shows "ebase H F (S⦇sb := (sb S)⦇ok := False⦈⦈)"
proof -
  let ?S = "S⦇sb := (sb S)⦇ok := False⦈⦈"
  obtain R X Z where w: "simp_wf_full2 H F R X Z S" using b unfolding ebase_def by blast
  have w1: "simp_wf_full H F R X Z S" and qn: "qnt S" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have sl: "slive ?S = slive S" by (simp add: fun_eq_iff slive_def cl_def alive_def)
  have si: "simp_inv F ?S" by (rule simp_inv_ok0[OF simp_wfD(2)[OF simp_wf_occD(1)[OF D(1)]] ns])
  have sw: "swf H R X Z (sb ?S)" using swf_not_ok[OF D(3)] by simp
  have "simp_wf H F R X Z ?S"
    using simp_wf_occD(1)[OF D(1)] si sw by (simp add: simp_wf_def)
  moreover have "slen_ok ?S = slen_ok S" by (simp add: slen_ok_def)
  moreover have "occ_ext X ?S = occ_ext X S" by (simp add: occ_ext_def sl cl_def clits_def)
  ultimately have "simp_wf_occ H F R X Z ?S" using D(1) by (simp add: simp_wf_occ_def)
  moreover have "simp_lens ?S" using D(2) by (simp add: simp_lens_def)
  ultimately have "simp_wf_full2 H F R X Z ?S" using qn by (simp add: simp_wf_full2_def simp_wf_full_def)
  then show ?thesis using b unfolding ebase_def by auto
qed


section ‹Stack cells around a simplifier step›

text ‹(Copies of Simp_Elim's ‹sdisj_*› lemmas; Simp_Elim is not an ancestor.)›
lemma ec_sdisj_release:
  fixes p :: "'a::mem_type ptr"
  assumes k: "sdisj q t" and k0: "sdisj q s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "ghost'state_'' u = ghost'state_'' t" "heap_typing u = stack_releases n p (heap_typing t)"
  shows "sdisj q u"
proof -
  have dj: "{ptr_val p ..+ n * size_of TYPE('a)} ∩ ptr_span q = {}" by (rule stack_alloc_sdisj[OF k0 al])
  have "root_ptr_valid (heap_typing t) q" using k by (simp add: sdisj_def)
  then have "root_ptr_valid (stack_releases n p (heap_typing t)) q"
    using root_ptr_valid_frame[of q "stack_releases n p (heap_typing t)" "heap_typing t"]
          stack_releases_other[of _ p n "heap_typing t"] dj by blast
  then show ?thesis using k e by (simp add: sdisj_def)
qed

lemma ec_sdisj_acq_w8: "sdisj q s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹
    sdisj q (heap_w8.stack_ptr_acquire n vs p d s)"
  using sskeep_sdisj[OF sk_acq_w8[OF sskeep_refl]] by blast

lemma ec_sdisj_acq_slot: "sdisj q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹
    sdisj q (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
  using sskeep_sdisj[OF sk_acq_MsIntSlot_C[OF sskeep_refl]] by blast

lemma ec_sdisj_rel_w8: "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹ sdisj q t ⟹ sdisj q s ⟹
    sdisj q (heap_w8.stack_ptr_release n p t)"
  by (rule ec_sdisj_release) (simp_all add: heap_w8.stack_ptr_release_def fold_keep)

lemma ec_sdisj_rel_slot: "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹ sdisj q t ⟹ sdisj q s ⟹
    sdisj q (heap_MsIntSlot_C.stack_ptr_release n p t)"
  by (rule ec_sdisj_release) (simp_all add: heap_MsIntSlot_C.stack_ptr_release_def fold_keep)

lemma ec_cell_ok:
  fixes p :: "'a::mem_type ptr"
  assumes "root_ptr_valid (heap_typing s) p" "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
  shows "∀a∈ptr_span p. fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  using root_ptr_valid_typed[OF assms(1)] root_valid_not_stack_free[OF assms] by blast

lemma ec_nsf_keep:
  assumes "a ∉ stack_free (heap_typing s)" "heap_typing t a = heap_typing s a"
  shows "a ∉ stack_free (heap_typing t)"
proof -
  have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
  show ?thesis
    using assms root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing t" "heap_typing s"] sp
    by (auto simp: stack_free_def)
qed

text ‹The two cells of ‹simp_eliminate_candidate› (‹consistent›, ‹slot›):
  acquisition and release around a body with the frame ‹otyk› (or ‹otykD›
  on failure).›
lemma ec_cells:
  fixes u t :: lifted_globals and mp :: "8 word ptr" and sp :: "MsIntSlot_C ptr" and vs1 vs2 d1 d2
  defines "S1 ≡ heap_w8.stack_ptr_acquire 1 vs1 mp d1 u"
  defines "S2 ≡ heap_MsIntSlot_C.stack_ptr_acquire 1 vs2 sp d2 S1"
  defines "T ≡ heap_w8.stack_ptr_release 1 mp (heap_MsIntSlot_C.stack_ptr_release 1 sp t)"
  assumes al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)"
    and al2: "(sp, d2) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing S1)"
    and r: "sr.simp_rep u q ss" and sd: "sdisj q u"
  shows "sr.simp_rep S2 q ss ∧ sr.ssfp S2 q = sr.ssfp u q ∧ sdisj q S2 ∧
         root_ptr_valid (heap_typing S2) mp ∧ root_ptr_valid (heap_typing S2) sp ∧
         ptr_span mp ∩ ptr_span sp = {} ∧
         (∀a∈ptr_span mp ∪ ptr_span sp. a ∉ sr.ssfp S2 q ∧ fst (heap_typing S2 a) ∧ a ∉ stack_free (heap_typing S2))"
    and "sdisj q t ⟹ otykD q S2 t ⟹ sdisj q T"
    and "sdisj q t ⟹ otyk q S2 t ⟹ sr.simp_rep t q S ⟹ sr.simp_rep T q S ∧ otyk q u T"
    and "sdisj q t ⟹ otykD q S2 t ⟹ Dead t (bp q) ⟹ Dead T (bp q) ∧ otykD q u T"
    and "sdisj q t ⟹ otykD q S2 t ⟹ ofr q (ptr_span mp ∪ ptr_span sp ∪ X) S2 t ⟹ ofr q X u T"
proof -
  let ?T2 = "heap_MsIntSlot_C.stack_ptr_release 1 sp t"
  note sf1 = stack_alloc_facts[OF al1] and sf2 = stack_alloc_facts[OF al2]
  have fr1: "lframe (ptr_span mp) u S1" and ty1: "heap_typing S1 = d1"
    using w8_stack_acquire[OF al1, of vs1] by (simp_all add: S1_def)
  have fr2: "lframe (ptr_span sp) S1 S2" and ty2: "heap_typing S2 = d2"
    using slot_stack_acquire[OF al2, of vs2] by (simp_all add: S2_def)
  have dss: "ptr_span mp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf1(2) by blast
  have R1: "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
  have dss2: "ptr_span sp ∩ sr.ssfp S1 q = {}" using sr.simp_rep_stack_disj[OF R1[THEN conjunct1]] sf2(2) by blast
  have R2: "sr.simp_rep S2 q ss ∧ sr.ssfp S2 q = sr.ssfp u q"
    using sr.simp_rep_frame[OF R1[THEN conjunct1] fr2 dss2] R1 by simp
  have rv1: "root_ptr_valid (heap_typing S1) mp" using sf1(3) ty1 by simp
  have rv2: "root_ptr_valid (heap_typing S2) sp" using sf2(3) ty2 by simp
  have nsb1: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have nsb2: "typ_uinfo_t TYPE(MsIntSlot_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have dms: "ptr_span mp ∩ ptr_span sp = {}"
    using root_valid_not_stack_free[OF rv1 nsb1] sf2(2) by blast
  have rv12: "root_ptr_valid (heap_typing S2) mp"
    by (rule root_ptr_valid_cong[OF rv1]) (use lframe_typing_out[OF fr2] dms in blast)
  have k1: "sdisj q S1" unfolding S1_def by (rule ec_sdisj_acq_w8[OF sd al1])
  have k2: "sdisj q S2" unfolding S2_def by (rule ec_sdisj_acq_slot[OF k1 al2])
  have sfu: "ptr_span mp ∪ ptr_span sp ⊆ stack_free (heap_typing u)"
  proof -
    have "ptr_span sp ⊆ stack_free (heap_typing u)"
    proof
      fix x assume x: "x ∈ ptr_span sp"
      then have "x ∉ ptr_span mp" using dms by blast
      then have "heap_typing S1 x = heap_typing u x" using lframe_typing_out[OF fr1] by blast
      then show "x ∈ stack_free (heap_typing u)"
        using sf2(2) x stack_free_pt[of x "heap_typing S1" "heap_typing u"] by auto
    qed
    then show ?thesis using sf1(2) by blast
  qed
  have cm: "∀a∈ptr_span mp ∪ ptr_span sp. a ∉ sr.ssfp S2 q ∧ fst (heap_typing S2 a) ∧ a ∉ stack_free (heap_typing S2)"
    using ec_cell_ok[OF rv12 nsb1] ec_cell_ok[OF rv2 nsb2] R2 sr.simp_rep_stack_disj[OF r] sfu by blast
  show "sr.simp_rep S2 q ss ∧ sr.ssfp S2 q = sr.ssfp u q ∧ sdisj q S2 ∧
         root_ptr_valid (heap_typing S2) mp ∧ root_ptr_valid (heap_typing S2) sp ∧
         ptr_span mp ∩ ptr_span sp = {} ∧
         (∀a∈ptr_span mp ∪ ptr_span sp. a ∉ sr.ssfp S2 q ∧ fst (heap_typing S2 a) ∧ a ∉ stack_free (heap_typing S2))"
    using R2 k2 rv12 rv2 dms cm by blast
  have fr12: "lframe (ptr_span mp ∪ ptr_span sp) u S2" using lframe_trans[OF fr1 fr2] unfolding S2_def by simp
  text ‹Release, given the typing of the cells at ‹t›.›
  have REL: "lframe (ptr_span mp ∪ ptr_span sp) t T ∧ sdisj q T ∧
             (∀a. a ∉ ptr_span mp ∪ ptr_span sp ⟶ heap_typing T a = heap_typing t a)"
    if kt: "sdisj q t" and cty: "∀a∈ptr_span mp ∪ ptr_span sp. heap_typing t a = heap_typing S2 a"
  proof -
    have tys: "∀x∈ptr_span sp. heap_typing t x = d2 x" using cty ty2 by simp
    have lr2: "lframe (ptr_span sp) t ?T2" by (rule slot_stack_release_local[OF al2 tys])
    have tym: "∀x∈ptr_span mp. heap_typing ?T2 x = d1 x"
    proof
      fix x assume x: "x ∈ ptr_span mp"
      then have xs: "x ∉ ptr_span sp" using dms by blast
      have "heap_typing ?T2 x = heap_typing t x" using lframe_typing_out[OF lr2 xs] .
      also have "… = heap_typing S1 x" using cty x lframe_typing_out[OF fr2 xs] by simp
      finally show "heap_typing ?T2 x = d1 x" using ty1 by simp
    qed
    have lr1: "lframe (ptr_span mp) ?T2 T" unfolding T_def by (rule w8_stack_release_local[OF al1 tym])
    have lr: "lframe (ptr_span mp ∪ ptr_span sp) t T"
      by (rule lframe_mono[OF lframe_trans[OF lr2 lr1]]) blast
    have kT2: "sdisj q ?T2" by (rule ec_sdisj_rel_slot[OF al2 kt k1])
    have kT: "sdisj q T" unfolding T_def by (rule ec_sdisj_rel_w8[OF al1 kT2 sd])
    show ?thesis using lr kT lframe_typing_out[OF lr] by blast
  qed
  have CT: "∀a∈ptr_span mp ∪ ptr_span sp. heap_typing t a = heap_typing S2 a ∧ a ∉ sfp t (bp q)"
    if "otykD q S2 t" using that cm by (auto simp: otykD_def)
  show "sdisj q T" if "sdisj q t" "otykD q S2 t" using REL[OF that(1)] CT[OF that(2)] by blast
  have OUT: "heap_typing S2 a = heap_typing u a ∧ a ∉ sr.ssfp S2 q ∧ a ∉ stack_free (heap_typing S2) ∧
             a ∉ ptr_span mp ∪ ptr_span sp"
    if a: "a ∉ sr.ssfp u q" "fst (heap_typing u a)" "a ∉ stack_free (heap_typing u)" for a
  proof -
    have ac: "a ∉ ptr_span mp ∪ ptr_span sp" using a(3) sfu by blast
    have e: "heap_typing S2 a = heap_typing u a" using lframe_typing_out[OF fr12] ac by blast
    show ?thesis using e ac a R2 ec_nsf_keep[OF a(3) e] by simp
  qed
  show "sr.simp_rep T q S ∧ otyk q u T" if kt: "sdisj q t" and oy: "otyk q S2 t" and rt: "sr.simp_rep t q S"
  proof -
    have RL': "lframe (ptr_span mp ∪ ptr_span sp) t T ∧ sdisj q T ∧
             (∀a. a ∉ ptr_span mp ∪ ptr_span sp ⟶ heap_typing T a = heap_typing t a)"
      using REL[OF kt] CT[OF otyk_otykD[OF oy]] by blast
    have dt: "(ptr_span mp ∪ ptr_span sp) ∩ sr.ssfp t q = {}" using oy cm by (auto simp: otyk_def)
    have rT: "sr.simp_rep T q S ∧ sr.ssfp T q = sr.ssfp t q" by (rule sr.simp_rep_frame[OF rt RL'[THEN conjunct1] dt])
    have "otyk q u T"
      unfolding otyk_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing S2 a)" using O a by simp
      then have "heap_typing t a = heap_typing S2 a ∧ a ∉ sr.ssfp t q" using oy O by (auto simp: otyk_def)
      then show "heap_typing T a = heap_typing u a ∧ a ∉ sr.ssfp T q" using RL' O rT by auto
    qed
    then show ?thesis using rT by blast
  qed
  show "Dead T (bp q) ∧ otykD q u T" if kt: "sdisj q t" and oy: "otykD q S2 t" and dd: "Dead t (bp q)"
  proof -
    have RL': "lframe (ptr_span mp ∪ ptr_span sp) t T ∧ sdisj q T ∧
             (∀a. a ∉ ptr_span mp ∪ ptr_span sp ⟶ heap_typing T a = heap_typing t a)"
      using REL[OF kt] CT[OF oy] by blast
    obtain cs where rep: "solver_rep t (bp q) cs" "failed cs" using dd by (auto simp: Dead_def)
    have dt: "(ptr_span mp ∪ ptr_span sp) ∩ sfp t (bp q) = {}" using CT[OF oy] by blast
    have e: "solver_rep T (bp q) cs ∧ sfp T (bp q) = sfp t (bp q)"
      by (rule solver_rep_frame[OF rep(1) RL'[THEN conjunct1] dt])
    have "otykD q u T"
      unfolding otykD_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing S2 a)" using O a by simp
      then have "heap_typing t a = heap_typing S2 a ∧ a ∉ sfp t (bp q)" using oy O by (auto simp: otykD_def)
      then show "heap_typing T a = heap_typing u a ∧ a ∉ sfp T (bp q)" using RL' O e by auto
    qed
    then show ?thesis using e rep(2) by (auto simp: Dead_def)
  qed
  show "ofr q X u T" if kt: "sdisj q t" and oy: "otykD q S2 t" and F: "ofr q (ptr_span mp ∪ ptr_span sp ∪ X) S2 t"
  proof -
    have sfc: "∀a∈ptr_span mp ∪ ptr_span sp. ¬ fst (heap_typing u a) ∨ a ∈ stack_free (heap_typing u)"
      using sfu by blast
    have A: "ofr q {} u S2" by (rule ofr_lframe[OF ofr_refl fr12]) (use sfc in blast)
    have ou: "otyk q u S2" unfolding otyk_def using OUT by blast
    have F2: "ofr q (ptr_span mp ∪ ptr_span sp ∪ X) u t" using ofr_trans[OF ou A F] by simp
    have lT: "lframe (ptr_span mp ∪ ptr_span sp) t T" using REL[OF kt] CT[OF oy] by blast
    have F3: "ofr q (ptr_span mp ∪ ptr_span sp ∪ X) u T" by (rule ofr_lframe[OF F2 lT]) blast
    show ?thesis by (rule ofr_unX[OF _ sfc]) (use F3 in ‹simp add: Un_assoc›)
  qed
qed


text ‹‹ms_heap_clear› of the elimination heap with either release flag
  (the round clears it with ‹d = 0› on an interrupt).›
lemma ec_heap_clear:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "ms_heap_clear' (seh q) d ∙ s ⦃λ_ t. sskeep q s0 t ∧ simp_step q s t ∧
     sr.simp_rep t q (ss⦇s_eheap := [], s_eix := replicate (length (s_eix ss)) (-1)⦈)⦄"
proof -
  note hr = sr.simp_rep_eheap[OF r]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF eo_heap_clear'_sk[OF k]
            runs_to_conj[THEN iffD2, OF conjI[OF ms_heap_clear'_spec[OF hr] ms_heap_clear'_hfields[OF hr]]]]])
    fix res t
    assume P: "sskeep q s0 t ∧ (heap_rep t (seh q) ([], replicate (length (s_eix ss)) (-1)) ∧
           lframe (heap_fp s (seh q)) s t ∧ heap_fp t (seh q) ⊆ heap_fp s (seh q) ∧
           (d ≠ 0 ⟶ (∀x∈int.blk s (hh (seh q)). ¬ fst (heap_typing t x)))) ∧
           hfields t (seh q) = hfields s (seh q)"
    have kt: "sskeep q s0 t" using P by blast
    have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
    have "sr.simp_rep t q (ss⦇s_eheap := [], s_eix := replicate (length (s_eix ss)) (-1)⦈) ∧ simp_step q s t"
      by (rule simp_rep_eheap_step[OF r _ _ _ _ _ sd, where B="{}"]) (use P in ‹simp_all add: sfresh_def›)
    then show "sskeep q s0 t ∧ simp_step q s t ∧
     sr.simp_rep t q (ss⦇s_eheap := [], s_eix := replicate (length (s_eix ss)) (-1)⦈)" using kt by simp
  qed
qed


section ‹The candidate step (‹simp_eliminate_candidate'›)›

text ‹The body of ‹simp_eliminate_candidate'› folded into three constants
  (equation ‹ec_unfold›): ‹ec_body› (heap removal, interrupt test),
  ‹ec_rest› (variable check, reads, verbose report), ‹ec_fin› (the
  ‹finally› block: asymmetric branch, elimination, check_garbage).›
definition ec_fin :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ int ⇒ (unit, int, lifted_globals) spec_monad" where
  "ec_fin solver consistent var ≡
     finally (do {
       condition (λs. use_asymm_C (heap_MsSimpSolver_C s solver) ≠ 0)
       (do {
       guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var)));
     frozen ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var))));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var) := 1)) s);
     ret'_Bool'1 ← liftE (ms_simp_asymm_var' solver var consistent);
     when (ret'_Bool'1 = 0) (throw (sint SIMP_STEP_ERROR));
     guard (λs. IS_VALID(8 word) s consistent);
     condition (λs. heap_w8 s consistent = 0)
       (do {
       guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     modify (λs. heap_MsSolver_C_map (bp solver) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp solver))) s);
     throw (sint SIMP_STEP_CLEANUP)
     })
       skip;
     liftE (do {
       x ← guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var)));
     modify (λs. heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var) := UCAST(32 signed → 32) (word_of_int frozen))) s)
     })
     })
       skip;
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     ret ← gets (λs. use_elim_C (heap_MsSimpSolver_C s solver) ≠ 0);
     ret ← liftE (condition (λs. ret)
       (do {
       x ← guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s (bp solver))) +⇩p var)));
     gets (λs. if 2 ≤ sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s (bp solver))) +⇩p var))) then (1::int) else 0)
     })
       (return 0));
     ret ← liftE (do {
       guard (λs. ret ≠ 0 ⟶ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var)));
     gets (λs. if ret ≠ 0 ∧ heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver)) +⇩p var)) = 0 then (1::int) else 0)
     });
     unless (ret = 0) (do {
       guard (λs. IS_VALID(8 word) s consistent);
     ret'_Bool'1 ← liftE (ms_simp_eliminate_var' solver var consistent);
     when (ret'_Bool'1 = 0) (throw (sint SIMP_STEP_ERROR));
     guard (λs. IS_VALID(8 word) s consistent);
     condition (λs. heap_w8 s consistent = 0)
       (do {
       guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     modify (λs. heap_MsSolver_C_map (bp solver) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp solver))) s);
     throw (sint SIMP_STEP_CLEANUP)
     })
       skip
     });
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     fraction ← gets (λs. simp_garbage_frac_C (heap_MsSimpSolver_C s solver));
     ret'_Bool'1 ← liftE (ms_solver_check_garbage' (bp solver) fraction);
     when (ret'_Bool'1 = 0) (throw (sint SIMP_STEP_ERROR));
     throw (sint SIMP_STEP_NEXT)
     })"

definition ec_rest :: "MsSimpSolver_C ptr ⇒ int ⇒ 8 word ptr ⇒ int ⇒ (unit, int, lifted_globals) spec_monad" where
  "ec_rest solver iteration consistent var ≡ do {
       ret'_Bool'1 ← simp_var' solver var;
     condition (λs. ret'_Bool'1 = 0)
       (return (sint SIMP_STEP_ERROR))
       (do {
       guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s solver)) +⇩p var)));
     ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s solver)) +⇩p var)) ≠ 0);
     ret ← condition (λs. ret)
       (return (1::int))
       (do {
       x ← guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s (bp solver))) +⇩p var)));
     gets (λs. if sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s (bp solver))) +⇩p var))) < 2 then 1 else 0)
     });
     condition (λs. ret ≠ 0)
       (return (sint SIMP_STEP_NEXT))
       (do {
       guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     ret ← gets (λs. 2 ≤ sint (verbosity_C (heap_MsSolver_C s (bp solver))));
     ret ← condition (λs. ret)
       (do {
       guard (λs. - INT_MAX - 1 ≤ iteration smod 100);
     guard (λ_. iteration smod 100 ≤ INT_MAX);
     return (if iteration smod 100 = 0 then (1::int) else 0)
     })
       (return 0);
     ret ← unless (ret = 0) (do {
       x ← gets (λs. UCAST(64 → 32) (MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s solver)))));
     gets_the (ms_wrap_int' x) >>= ms_report_elimination_left'
     });
       ec_fin solver consistent var
     })
     })
   }"

definition ec_body :: "MsSimpSolver_C ptr ⇒ int ⇒ 8 word ptr ⇒ MsIntSlot_C ptr ⇒ (unit, int, lifted_globals) spec_monad" where
  "ec_body solver iteration consistent slot ≡ do {
       ret'_Bool'1 ← ms_heap_remove_min' (PTR(MsHeap_C) &(solver→[''elim_heap_C''])) (PTR(32 signed word) &(slot→[''value_C'']));
     condition (λs. ret'_Bool'1 = 0)
       (return (sint SIMP_STEP_FAIL))
       (do {
       var ← gets (λs. sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s slot)));
     ret'_Bool'1 ← ms_solver_interrupted' (bp solver);
     condition (λs. ret'_Bool'1 ≠ 0)
       (return (sint SIMP_STEP_BREAK))
       (ec_rest solver iteration consistent var)
     })
   }"

lemma ec_unfold: "simp_eliminate_candidate' solver iteration = do {
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV) (λconsistent. heap_MsIntSlot_C.guard_with_fresh_stack_ptr 1 (λs. UNIV)
       (λslot. ec_body solver iteration consistent slot))
   }"
  unfolding simp_eliminate_candidate'_def ec_body_def ec_rest_def ec_fin_def by simp

text ‹Outcomes of the tail of the candidate step (from the state ‹ss› after
  the pop): continue, unsatisfiable (‹ok› cleared), failure.›
definition ec_post :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒
                       (unit, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ec_post H F q s ss res t ⟷ sdisj q t ∧
     ((res = Result (sint SIMP_STEP_NEXT) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ok (sb ss') ∧ ekeep ss ss' ∧
           (selim ss ⊂ selim ss' ∨ (selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss)))) ∨
      (res = Result (sint SIMP_STEP_CLEANUP) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F ∧ ekeep ss ss')) ∨
      (res = Result (sint SIMP_STEP_ERROR) ∧ otykD q s t ∧ Dead t (bp q)))"

lemma ec_cg_post:
  assumes r: "sr.simp_rep t q ss'" and sd: "sdisj q t" and I: "einv H F ss'" and ok: "ok (sb ss')"
    and K: "ekeep ss ss'" and oy: "otyk q s t" and of: "ofr q X s t"
    and E: "selim ss ⊂ selim ss' ∨ (selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss)"
  shows "ms_solver_check_garbage' (bp q) fr ∙ t ⦃λres u.
           (res = Result 0 ∧ ec_post H F q s ss (Result (sint SIMP_STEP_ERROR)) u ∧ ofr q X s u) ∨
           (res = Result 1 ∧ ec_post H F q s ss (Result (sint SIMP_STEP_NEXT)) u ∧ ofr q X s u)⦄"
proof (rule runs_to_weaken[OF ec_cg[OF r sd I]])
  fix res u
  assume P: "sdisj q u ∧ otyk q t u ∧ simp_step q t u ∧
     ((res = Result 0 ∧ Dead u (bp q)) ∨
      (res = Result 1 ∧ (∃ss''. sr.simp_rep u q ss'' ∧ einv H F ss'' ∧ ekeep ss' ss'' ∧ estay ss' ss'' ∧
                               selim ss'' = selim ss' ∧ s_eheap ss'' = s_eheap ss' ∧ ok (sb ss'') = ok (sb ss') ∧
                               cfg (sb ss'') = cfg (sb ss'))))"
  have oy2: "otyk q s u" using otyk_trans[OF oy] P by blast
  have of2: "ofr q X s u" using ofr_trans[OF oy of simp_step_ofr[of q t u "{}"]] P by simp
  show "(res = Result 0 ∧ ec_post H F q s ss (Result (sint SIMP_STEP_ERROR)) u ∧ ofr q X s u) ∨
        (res = Result 1 ∧ ec_post H F q s ss (Result (sint SIMP_STEP_NEXT)) u ∧ ofr q X s u)"
    using P oy2 otyk_otykD[OF oy2] ok of2
    apply (elim conjE disjE exE)
    subgoal by (simp add: ec_post_def)
    subgoal premises Q for ss''
    proof -
      have k: "ekeep ss ss''" by (rule ekeep_trans[OF K]) (use Q in blast)
      have x: "selim ss ⊂ selim ss'' ∨ (selim ss'' = selim ss ∧ estay ss ss'' ∧ s_eheap ss'' = s_eheap ss)"
        using E Q estay_trans[of ss ss' ss''] by (metis (no_types, lifting))
      show ?thesis unfolding ec_post_def using Q k x of2 by blast
    qed
    done
qed

lemma ec_fin_spec:
  assumes EH: "elim_hyp q H F" and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)"
    and vn: "v < nv (sb ss)" and ve: "v ∉ selim ss" and va: "ass (sb ss) ! v = 2"
    and rc: "root_ptr_valid (heap_typing s) c" and cd: "ptr_span c ∩ sr.ssfp s q = {}"
  shows "ec_fin q c (int v) ∙ s ⦃λres t. ec_post H F q s ss res t ∧ ofr q (ptr_span c) s t⦄"
proof -
  have cv: "IS_VALID(8 word) s c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have sc: "simp_scalars (heap_MsSimpSolver_C s q) ss" by (rule sr.simp_rep_scalars_heap[OF r])
  have na: "¬ s_use_asymm ss" using I by (simp add: einv_def ebase_def)
  have ua: "use_asymm_C (heap_MsSimpSolver_C s q) = 0" using sc na by (simp add: simp_scalars_def)
  have ue: "(use_elim_C (heap_MsSimpSolver_C s q) ≠ 0) = s_use_elim ss" using sc by (simp add: simp_scalars_def)
  have A: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v))) = 2"
    using simp_rep_ass_cell[OF r, of "int v"] vn va by simp
  have lf: "nat (int v) < length (siget SFrozen ss)" using vn D(6) by simp
  note Fz = simp_rep_scell[OF r of_nat_0_le_iff lf]
  have qv: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF qv])
  have EE: "selim ss ⊂ selim ss ∨ (selim ss = selim ss ∧ estay ss ss ∧ s_eheap ss = s_eheap ss)" by simp
  note CG = ec_cg_post[OF r sd I ok ekeep_refl otyk_refl ofr_refl[of q "ptr_span c" s] EE]
  show ?thesis
    unfolding ec_fin_def
    apply runs_to_vcg
    apply (all ‹(solves ‹use ua qv bv A Fz cv in ‹simp››)?›)
    subgoal premises P
    proof -
      have use: "s_use_elim ss" using P(2) ue by simp
      have vf: "v ∉ sfroz ss" using P(4) Fz by (simp add: sfroz_def)
      note EL = EH[unfolded elim_hyp_def, rule_format, OF r sskeep_refl[OF sd] ed I ok vn ve vf va use rc cd]
      show ?thesis
        apply (rule runs_to_weaken[OF EL])
        apply (elim conjE disjE exE)
        subgoal premises Q for res t ss'
        proof -
          have rt: "sr.simp_rep t q ss'" and kt: "sdisj q t" and ot: "otyk q s t" and ct: "IS_VALID(8 word) t c"
            and h0: "heap_w8 t c = 0" and eb: "ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈)" and ns: "¬ satisfiable F" and ek: "ekeep ss ss'"
            and rs: "res = Result 1" and oft: "ofr q (ptr_span c) s t" using Q by blast+
          let ?t = "heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t (bp q))) t"
          note W = eo_ok0_write[OF rt]
          have ek2: "ekeep ss (ss'⦇sb := (sb ss')⦇ok := False⦈⦈)" using ek unfolding ekeep_def selim_def by auto
          have ot2: "otyk q s ?t" by (rule otyk_trans[OF ot simp_step_otyk[OF W(1)[THEN conjunct2]]])
          have of2: "ofr q (ptr_span c) s ?t"
            using ofr_trans[OF ot oft simp_step_ofr[OF W(1)[THEN conjunct2], of "{}"]] by simp
          have post: "ec_post H F q s ss (Result (sint SIMP_STEP_CLEANUP)) ?t ∧ ofr q (ptr_span c) s ?t"
            unfolding ec_post_def using W(1) W(3)[OF kt] ot2 eb ns ek2 of2 by auto
          have bt: "IS_VALID(MsSolver_C) t (bp q)" by (rule simp_bp_valid[OF sr.simp_rep_valid[OF rt]])
          show ?thesis unfolding rs apply simp apply runs_to_vcg using ct h0 bt post by auto
        qed
        subgoal premises Q for res t ss'
        proof -
          have rt: "sr.simp_rep t q ss'" and kt: "sdisj q t" and ot: "otyk q s t" and ct: "IS_VALID(8 word) t c"
            and h0: "heap_w8 t c ≠ 0" and I': "einv H F ss'" and ok': "ok (sb ss')" and ek: "ekeep ss ss'"
            and E: "selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss"
            and rs: "res = Result 1" and oft: "ofr q (ptr_span c) s t" using Q by blast+
          have E': "selim ss ⊂ selim ss' ∨ (selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss)"
            using E by blast
          note C = ec_cg_post[OF rt kt I' ok' ek ot oft E']
          have qt: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
          show ?thesis unfolding rs
            apply simp
            apply runs_to_vcg
            using ct h0 qt apply simp_all
            apply (rule runs_to_weaken[OF C])
            apply (elim disjE conjE; simp; runs_to_vcg; simp)
            done
        qed
        subgoal premises Q for res t ss'
        proof -
          have rt: "sr.simp_rep t q ss'" and kt: "sdisj q t" and ot: "otyk q s t" and ct: "IS_VALID(8 word) t c"
            and h0: "heap_w8 t c ≠ 0" and I': "einv H F ss'" and ok': "ok (sb ss')" and ek: "ekeep ss ss'"
            and E: "selim ss' = insert v (selim ss)"
            and rs: "res = Result 1" and oft: "ofr q (ptr_span c) s t" using Q by blast+
          have E': "selim ss ⊂ selim ss' ∨ (selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss)"
            using E ve by blast
          note C = ec_cg_post[OF rt kt I' ok' ek ot oft E']
          have qt: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
          show ?thesis unfolding rs
            apply simp
            apply runs_to_vcg
            using ct h0 qt apply simp_all
            apply (rule runs_to_weaken[OF C])
            apply (elim disjE conjE; simp; runs_to_vcg; simp)
            done
        qed
        subgoal premises Q for res t
        proof -
          have "res = Result 0" "ec_post H F q s ss (Result (sint SIMP_STEP_ERROR)) t ∧ ofr q (ptr_span c) s t"
            using Q by (simp_all add: ec_post_def)
          then show ?thesis by simp
        qed
        done
    qed
    subgoal
      apply (rule runs_to_weaken[OF CG])
      apply (elim disjE conjE; simp; runs_to_vcg; simp)
      done
    subgoal
      apply (rule runs_to_weaken[OF CG])
      apply (elim disjE conjE; simp; runs_to_vcg; simp)
      done
    done
qed

lemma ptr_span_w8_eq: "ptr_span (c :: 8 word ptr) = {ptr_val c..+Suc 0}"
  by simp

lemma ec_rest_spec:
  assumes EH: "elim_hyp q H F" and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)" and vn: "v < nv (sb ss)" and it: "0 ≤ it" "it ≤ INT_MAX"
    and rc: "root_ptr_valid (heap_typing s) c" and cd: "ptr_span c ∩ sr.ssfp s q = {}"
  shows "ec_rest q it c (int v) ∙ s ⦃λres t. ec_post H F q s ss res t ∧ ofr q (ptr_span c) s t⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have vb: "int v < 2^31" using vn D(5) by simp
  have sv: "svar_ok ss (int v)" using vn D(4,6,7) by (simp add: svar_ok_def)
  have le: "nat (int v) < length (siget SElim ss)" using vn D(7) by simp
  note El = simp_rep_scell[OF r of_nat_0_le_iff le]
  have Ac: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v))) =
           ass (sb ss) ! v"
    using simp_rep_ass_cell[OF r, of "int v"] vn by simp
  have a3: "ass (sb ss) ! v ∈ {0, 1, 2}" using swfD(1)[OF D(3)] vn by (simp add: W0_def)
  have qv: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF qv])
  have sm: "- INT_MAX - 1 ≤ it smod 100" "it smod 100 ≤ INT_MAX"
    using it by (auto simp: smod_int_def INT_MAX_def sgn_if)
  have NX: "ec_post H F q s ss (Result (sint SIMP_STEP_NEXT)) s"
    unfolding ec_post_def using sd r I ok by auto
  show ?thesis
    unfolding ec_rest_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg] ms_wrap_int'_Some[simp] ms_report_elimination_left'_spec[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(solves ‹use sv El Ac qv bv NX sm in ‹simp››)?›)
    apply (all ‹(solves ‹rule sm(1)›)?›)
    apply (all ‹((simp only: ms_report_elimination_left'_spec), simp)?›)
    apply (all ‹(rule ec_fin_spec[OF EH r sd ed I ok vn _ _ rc cd, unfolded ptr_span_w8_eq])?›)
    apply (all ‹(rule ec_fin_spec[OF EH r sd ed I ok vn _ _ rc cd])?›)
    apply (all ‹(solves ‹use El Ac a3 in ‹simp add: selim_def››)?›)
    done
qed

lemma slive_eheap[simp]: "slive (S⦇s_eheap := HS, s_eix := IX⦈) = slive S"
  by (simp add: fun_eq_iff slive_def)

lemma einv_eheap:
  assumes I: "einv H F S" and l: "length IX = length (s_eix S)"
  shows "einv H F (S⦇s_eheap := HS, s_eix := IX⦈)"
proof -
  let ?S = "S⦇s_eheap := HS, s_eix := IX⦈"
  obtain R X Z where w: "simp_wf_full2 H F R X Z S" using I unfolding einv_def ebase_def by blast
  have w1: "simp_wf_full H F R X Z S" and qn: "qnt S" using w by (simp_all add: simp_wf_full2_def)
  have o: "simp_wf_occ H F R X Z ?S"
    using simp_wf_occ_scratch[OF simp_wf_fullD(1)[OF w1], where N="s_nocc S" and T="s_touched S" and nt="s_ntouched S"
        and HS=HS and IX=IX] by simp
  have "simp_lens ?S" by (rule simp_lens_cong[OF simp_wf_fullD(2)[OF w1]]) (use l in simp_all)
  then have "simp_wf_full2 H F R X Z ?S" using o qn by (simp add: simp_wf_full2_def simp_wf_full_def qnt_def)
  moreover have "slcl ?S = slcl S" by (simp add: slcl_def)
  ultimately show ?thesis using I unfolding einv_def ebase_def
    by (auto simp: sdc_def selim_def ebfree_def)
qed

text ‹Outcomes of the whole candidate step relative to the state ‹ss›
  before the removal of the heap minimum.›
definition ec_bpost :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒
                        (unit, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ec_bpost H F q s ss res t ⟷ sdisj q t ∧
     ((res ∈ {Result (sint SIMP_STEP_NEXT), Result (sint SIMP_STEP_BREAK)} ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ok (sb ss') ∧ ekeep ss ss' ∧
           (selim ss ⊂ selim ss' ∨ (selim ss' = selim ss ∧ estay ss ss' ∧ length (s_eheap ss') < length (s_eheap ss))))) ∨
      (res = Result (sint SIMP_STEP_CLEANUP) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F ∧ ekeep ss ss')) ∨
      (res = Result (sint SIMP_STEP_ERROR) ∧ otykD q s t ∧ Dead t (bp q)))"

lemma ec_bpost_of:
  assumes P: "ec_post H F q t1 ss1 res t" and ot: "otyk q s t1"
    and e: "ss1 = ss⦇s_eheap := HS, s_eix := IX⦈" and lt: "length HS < length (s_eheap ss)"
  shows "ec_bpost H F q s ss res t"
proof -
  have k1: "ekeep ss ss1" using e by (simp add: ekeep_def selim_def)
  have s1: "estay ss ss1" using e by (simp add: estay_def slits_def)
  have l1: "selim ss1 = selim ss" "length (s_eheap ss1) < length (s_eheap ss)" using e lt by (simp_all add: selim_def)
  from P[unfolded ec_post_def] show ?thesis
  proof (elim conjE disjE exE)
    fix ss' assume a: "sdisj q t" "res = Result (sint SIMP_STEP_NEXT)" "otyk q t1 t" "sr.simp_rep t q ss'"
      "einv H F ss'" "ok (sb ss')" "ekeep ss1 ss'" "selim ss1 ⊂ selim ss'"
    then show ?thesis unfolding ec_bpost_def using otyk_trans[OF ot a(3)] ekeep_trans[OF k1 a(7)] l1 by auto
  next
    fix ss' assume a: "sdisj q t" "res = Result (sint SIMP_STEP_NEXT)" "otyk q t1 t" "sr.simp_rep t q ss'"
      "einv H F ss'" "ok (sb ss')" "ekeep ss1 ss'" "selim ss' = selim ss1" "estay ss1 ss'" "s_eheap ss' = s_eheap ss1"
    then show ?thesis unfolding ec_bpost_def using otyk_trans[OF ot a(3)] ekeep_trans[OF k1 a(7)] estay_trans[OF s1 a(9)] l1 by auto
  next
    fix ss' assume a: "sdisj q t" "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q t1 t" "sr.simp_rep t q ss'"
      "ebase H F ss'" "¬ ok (sb ss')" "¬ satisfiable F" "ekeep ss1 ss'"
    then show ?thesis unfolding ec_bpost_def using otyk_trans[OF ot a(3)] ekeep_trans[OF k1 a(8)] by auto
  next
    assume a: "sdisj q t" "res = Result (sint SIMP_STEP_ERROR)" "otykD q t1 t" "Dead t (bp q)"
    then show ?thesis unfolding ec_bpost_def using otyk_otykD_trans[OF ot a(3)] by auto
  qed
qed

lemma ec_body_spec:
  assumes EH: "elim_hyp q H F" and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)" and ne: "s_eheap ss ≠ []" and it: "0 ≤ it" "it ≤ INT_MAX"
    and rc: "root_ptr_valid (heap_typing s) c" and cl: "ssloc q s (ptr_span c)"
    and ov: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (nxp sp))"
    and od: "ptr_span (nxp sp) ∩ sr.ssfp s q = {}"
  shows "ec_body q it c sp ∙ s ⦃λr t. ec_bpost H F q s ss r t ∧ ofr q (ptr_span c ∪ ptr_span (nxp sp)) s t⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have w1: "simp_wf_full H F R X Z ss" using w by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have u: "s_use_simp ss" using I by (simp add: einv_def ebase_def)
  have hk: "hook_ok (sb ss)" using swfD(13)[OF D(3)] by (simp add: SW11_def hook_ok_def)
  have kok: "heap_keys_ok (s_eheap ss) (s_eix ss)" using sr.simp_rep_eheap[OF r] by (simp add: heap_rep_pair)
  have h0: "0 ≤ s_eheap ss ! 0" "nat (s_eheap ss ! 0) < nv (sb ss)"
    using heap_keys_ok_contains[OF kok, of "s_eheap ss ! 0"] ne D(9)[OF u] by auto
  note P = ec_pop[OF r sskeep_refl[OF sd] ed w1 u ne ov od]
  show ?thesis
    unfolding ec_body_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF P])
    apply (elim conjE exE)
    subgoal premises Q for res t1 HS IX
    proof -
      let ?ss1 = "ss⦇s_eheap := HS, s_eix := IX⦈"
      have r1: "sr.simp_rep t1 q ?ss1" and k1: "sskeep q s t1" and ns: "nstep q (ptr_span (nxp sp)) s t1"
        and ty: "heap_typing t1 = heap_typing s" and rs: "res = Result 1"
        and vv: "sint (heap_w32 t1 (PTR_COERCE(32 signed word → 32 word) (nxp sp))) = s_eheap ss ! 0"
        and ms: "mset HS = mset (s_eheap ss) - {#s_eheap ss ! 0#}" and li: "length IX = length (s_eix ss)"
        using Q by blast+
      have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
      have ot: "otyk q s t1" by (rule nstep_otyk[OF ns]) (use ty in simp)
      have of1: "ofr q (ptr_span c ∪ ptr_span (nxp sp)) s t1" by (rule ofr_mono[OF nstep_ofr[OF ns]]) blast
      have lt: "length HS < length (s_eheap ss)"
      proof -
        have m: "s_eheap ss ! 0 ∈# mset (s_eheap ss)" using ne by simp
        have "size (mset HS) = size (mset (s_eheap ss)) - 1" using ms size_Diff_singleton[OF m] by simp
        then show ?thesis using ne by simp
      qed
      have I1: "einv H F ?ss1" by (rule einv_eheap[OF I li])
      have ok1: "ok (sb ?ss1)" using ok by simp
      have vn: "nat (s_eheap ss ! 0) < nv (sb ?ss1)" using h0 by simp
      have cv1: "root_ptr_valid (heap_typing t1) c" using rc ty by simp
      have cd1: "ptr_span c ∩ sr.ssfp t1 q = {}" using cl ot by (auto simp: ssloc_def otyk_def)
      have var: "nxv t1 sp = int (nat (s_eheap ss ! 0))" using vv h0 by (simp add: nxv_heap)
      note RS = ec_rest_spec[OF EH r1 sd1 ed I1 ok1 vn it cv1 cd1]
      have hk1: "hook_ok (sb ?ss1)" using hk by simp
      have BR: "ec_bpost H F q s ss (Result (sint SIMP_STEP_BREAK)) t1"
      proof -
        have K: "ekeep ss ?ss1" by (simp add: ekeep_def selim_def)
        have E: "estay ss ?ss1" by (simp add: estay_def slits_def)
        have S: "selim ?ss1 = selim ss" by (simp add: selim_def)
        show ?thesis unfolding ec_bpost_def
          apply (rule conjI[OF sd1], rule disjI1, intro conjI)
          subgoal by simp
          subgoal by (rule ot)
          subgoal apply (rule exI[of _ ?ss1]) using r1 I1 ok1 K E S lt by simp
          done
      qed
      show ?thesis
        unfolding rs
        apply simp
        supply runs_to_weaken[OF eo_interrupted[OF r1 hk1], runs_to_vcg]
        apply runs_to_vcg
        subgoal using BR of1 by simp
        subgoal using BR of1 by simp
        apply (simp only: var)
        apply (rule runs_to_weaken[OF RS])
        apply (rule conjI)
         apply (erule conjE, erule ec_bpost_of[OF _ ot refl lt])
        apply (erule conjE)
        apply (erule ofr_mono[OF ofr_trans[OF ot of1]])
        apply simp
        done
    qed
    done
qed

lemma ec_spec:
  assumes EH: "elim_hyp q H F" and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)" and ne: "s_eheap ss ≠ []" and it: "0 ≤ it" "it ≤ INT_MAX"
  shows "simp_eliminate_candidate' q it ∙ s ⦃λr t. ec_bpost H F q s ss r t ∧ ofr q {} s t⦄"
  unfolding ec_unfold
  apply runs_to_vcg
  apply (rule sr.simp_rep_valid[OF r])
  subgoal premises PA for d1 mp vs1 d2 sp vs2
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 s"
    let ?S2 = "heap_MsIntSlot_C.stack_ptr_acquire 1 vs2 sp d2 ?S1"
    let ?T2 = "λu. heap_MsIntSlot_C.stack_ptr_release 1 sp u"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
    have al2: "(sp, d2) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing ?S1)" using PA by simp
    note C = ec_cells[OF al1 al2 r sd]
    have r2: "sr.simp_rep ?S2 q ss" and sd2: "sdisj q ?S2" and rv1: "root_ptr_valid (heap_typing ?S2) mp"
      and rv2: "root_ptr_valid (heap_typing ?S2) sp" and dms: "ptr_span mp ∩ ptr_span sp = {}"
      and cm: "∀a∈ptr_span mp ∪ ptr_span sp. a ∉ sr.ssfp ?S2 q ∧ fst (heap_typing ?S2 a) ∧ a ∉ stack_free (heap_typing ?S2)"
      using C(1) by blast+
    have ty2: "heap_typing ?S2 = d2" using slot_stack_acquire[OF al2, of vs2] by simp
    have cv: "IS_VALID(8 word) ?S2 mp" by (rule core.root_ptr_valid_ptr_valid[OF rv1])
    have cl: "ssloc q ?S2 (ptr_span mp)" using cm by (simp add: ssloc_def)
    have ov: "IS_VALID(32 word) ?S2 (PTR_COERCE(32 signed word → 32 word) (nxp sp))"
      by (rule slot_val_valid[OF core.root_ptr_valid_ptr_valid[OF rv2]])
    have od: "ptr_span (nxp sp) ∩ sr.ssfp ?S2 q = {}" by (simp only: nxp_span) (use cm in blast)
    note B = ec_body_spec[OF EH r2 sd2 ed I ok ne it rv1 cl ov od]
    have X: "ec_body q it mp sp ∙ ?S2 ⦃λr u. (∀i<1. root_ptr_valid (heap_typing u) (sp +⇩p int i)) ∧
              (∀i<1. root_ptr_valid (heap_typing (?T2 u)) (mp +⇩p int i)) ∧
              ec_bpost H F q s ss r (heap_w8.stack_ptr_release 1 mp (?T2 u)) ∧
              ofr q {} s (heap_w8.stack_ptr_release 1 mp (?T2 u))⦄"
    proof (rule runs_to_weaken[OF B])
      fix res u assume P0: "ec_bpost H F q ?S2 ss res u ∧ ofr q (ptr_span mp ∪ ptr_span (nxp sp)) ?S2 u"
      have P: "ec_bpost H F q ?S2 ss res u" using P0 by blast
      have su: "sdisj q u" using P by (simp add: ec_bpost_def)
      have oD: "otykD q ?S2 u" using P otyk_otykD by (auto simp: ec_bpost_def)
      have CT: "∀a∈ptr_span mp ∪ ptr_span sp. heap_typing u a = heap_typing ?S2 a"
        using oD cm by (auto simp: otykD_def)
      have rsp: "root_ptr_valid (heap_typing u) sp" by (rule root_ptr_valid_cong[OF rv2]) (use CT in simp)
      have lr: "lframe (ptr_span sp) u (?T2 u)" by (rule slot_stack_release_local[OF al2]) (use CT ty2 in simp)
      have rmp: "root_ptr_valid (heap_typing (?T2 u)) mp"
      proof (rule root_ptr_valid_cong[OF rv1], intro ballI)
        fix x assume x: "x ∈ ptr_span mp"
        then have "x ∉ ptr_span sp" using dms by blast
        then show "heap_typing (?T2 u) x = heap_typing ?S2 x" using lframe_typing_out[OF lr] CT x by simp
      qed
      let ?T = "heap_w8.stack_ptr_release 1 mp (?T2 u)"
      have sT: "sdisj q ?T" by (rule C(2)[OF su oD])
      have Q: "ec_bpost H F q s ss res ?T"
      proof -
        consider (n) ss' where "res ∈ {Result (sint SIMP_STEP_NEXT), Result (sint SIMP_STEP_BREAK)}" "otyk q ?S2 u"
          "sr.simp_rep u q ss'" "einv H F ss'" "ok (sb ss')" "ekeep ss ss'"
          "selim ss ⊂ selim ss' ∨ selim ss' = selim ss ∧ estay ss ss' ∧ length (s_eheap ss') < length (s_eheap ss)"
        | (c) ss' where "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q ?S2 u"
          "sr.simp_rep u q ss'" "ebase H F ss'" "¬ ok (sb ss')" "¬ satisfiable F" "ekeep ss ss'"
        | (e) "res = Result (sint SIMP_STEP_ERROR)" "otykD q ?S2 u" "Dead u (bp q)"
          using P unfolding ec_bpost_def by blast
        then show ?thesis
      proof cases
        case (n ss')
        note a = n
        note c = C(3)[OF su a(2,3)]
        show ?thesis unfolding ec_bpost_def
          apply (rule conjI[OF sT], rule disjI1, intro conjI)
          subgoal by (rule a(1))
          subgoal by (rule c[THEN conjunct2])
          subgoal apply (rule exI[of _ ss']) using c a by blast
          done
      next
        case (c ss')
        note a = c
        note c = C(3)[OF su a(2,3)]
        show ?thesis unfolding ec_bpost_def
          apply (rule conjI[OF sT], rule disjI2, rule disjI1, intro conjI)
          subgoal by (rule a(1))
          subgoal by (rule c[THEN conjunct2])
          subgoal apply (rule exI[of _ ss']) using c a by blast
          done
      next
        case e
        note a = e
        note c = C(4)[OF su a(2,3)]
        show ?thesis unfolding ec_bpost_def using sT a(1) c by blast
      qed
      qed
      have of: "ofr q (ptr_span mp ∪ ptr_span sp ∪ {}) ?S2 u" using P0 unfolding nxp_span Un_empty_right by blast
      have ofT: "ofr q {} s ?T" by (rule C(5)[OF su oD of])
      show "(∀i<1. root_ptr_valid (heap_typing u) (sp +⇩p int i)) ∧
            (∀i<1. root_ptr_valid (heap_typing (?T2 u)) (mp +⇩p int i)) ∧
            ec_bpost H F q s ss res (heap_w8.stack_ptr_release 1 mp (?T2 u)) ∧
            ofr q {} s (heap_w8.stack_ptr_release 1 mp (?T2 u))"
        using rsp rmp Q ofT by simp
    qed
    show ?thesis apply (simp only: One_nat_def) using X[unfolded One_nat_def] by simp
  qed
  done



section ‹The elimination round (‹simp_eliminate_round'›)›

text ‹Folded blocks (equation ‹er_unfold›): ‹er_body› (gather, the
  backward-subsumption test), ‹er_fin› (the ‹finally› block: backward
  subsumption, interrupt test, candidate loop, queue check), ‹er_loop› (the
  candidate loop).  The loop terminates by the counter (FAIL at INT_MAX).›
definition er_loop :: "MsSimpSolver_C ptr ⇒ int ⇒ (unit, int × int × int, lifted_globals) spec_monad" where
  "er_loop solver r0 ≡
     whileLoop (λ(count, ret, status) s. ret ≠ 0)
       (λ(count, ret, status). do {
       (count, status) ← condition (λs. count = INT_MAX)
       (return (INT_MAX, sint SIMP_STEP_FAIL))
       (do {
       guard (λs. 0 ≤ 2147483649 + count);
     guard (λs. count < INT_MAX);
     status ← simp_eliminate_candidate' solver count;
     return (count + 1, status)
     });
     x ← guard (λs. status = sint SIMP_STEP_NEXT ⟶ IS_VALID(MsSimpSolver_C) s solver);
     ret ← gets (λs. status = sint SIMP_STEP_NEXT ∧ 0 < MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s solver))));
     return (count, if ret then (1::int) else 0, status)
     }) (0, r0, sint SIMP_STEP_NEXT)"

definition er_fin :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ int ⇒ (unit, int, lifted_globals) spec_monad" where
  "er_fin solver consistent ret ≡
     finally (do {
       unless (ret = 0) (do {
       guard (λs. IS_VALID(8 word) s consistent);
     ret'_Bool'1 ← liftE (ms_simp_backward_subsumption_verbose' solver 1 consistent);
     when (ret'_Bool'1 = 0) (throw (sint SIMP_STEP_ERROR));
     guard (λs. IS_VALID(8 word) s consistent);
     condition (λs. heap_w8 s consistent = 0)
       (do {
       guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     modify (λs. heap_MsSolver_C_map (bp solver) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp solver))) s);
     throw (sint SIMP_STEP_CLEANUP)
     })
       skip
     });
     ret'_Bool'1 ← liftE (ms_solver_interrupted' (bp solver));
     unless (ret'_Bool'1 = 0) (do {
       ret ← liftE (ms_heap_clear' (PTR(MsHeap_C) &(solver→[''elim_heap_C''])) 0);
     throw (sint SIMP_STEP_CLEANUP)
     });
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     ret ← gets (λs. 0 < MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s solver))));
     (count, ret, status) ← liftE (er_loop solver (if ret then 1 else 0));
     status ← return (if status = sint SIMP_STEP_BREAK then sint SIMP_STEP_NEXT else status);
     unless (status = sint SIMP_STEP_NEXT) (throw status);
     ret'unsigned_long'1 ← gets_the (ms_queue_size' (PTR(MsRefQueue_C) &(solver→[''subsumption_C''])));
     unless (ret'unsigned_long'1 = 0) (throw (sint SIMP_STEP_FAIL));
     throw (sint SIMP_STEP_NEXT)
     })"

definition er_body :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ (unit, int, lifted_globals) spec_monad" where
  "er_body solver consistent ≡ do {
       ret'_Bool'1 ← ms_simp_gather_touched' solver;
     condition (λs. ret'_Bool'1 = 0)
       (return (sint SIMP_STEP_ERROR))
       (do {
       ret'unsigned_long'1 ← gets_the (ms_queue_size' (PTR(MsRefQueue_C) &(solver→[''subsumption_C''])));
     ret ← condition (λs. 0 < ret'unsigned_long'1)
       (return (1::int))
       (do {
       x ← guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     gets (λs. if SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp solver))) then 1 else 0)
     });
       er_fin solver consistent ret
     })
   }"

lemma er_unfold: "simp_eliminate_round' solver = do {
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV) (λconsistent. er_body solver consistent)
   }"
  unfolding simp_eliminate_round'_def er_body_def er_fin_def er_loop_def by simp

lemma es_heap_size:
  assumes r: "sr.simp_rep s q ss"
  shows "(0 < MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s q)))) = (s_eheap ss ≠ [])"
proof -
  have "int.rep s (hh (seh q)) (wl (s_eheap ss))"
    using sr.simp_rep_eheap[OF r] by (simp add: heap_rep_pair hraw_def)
  note L = int.rep_len[OF this]
  show ?thesis using L apply (simp add: word_less_nat_alt) by (metis length_greater_0_conv)
qed

lemma es_heap_size2:
  assumes r: "sr.simp_rep s q ss"
  shows "(0 < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''elim_heap_C'', ''heap_C''])))) =
         (s_eheap ss ≠ [])"
  using es_heap_size[OF r] by simp

text ‹Invariant of the candidate loop of ‹simp_eliminate_round› (‹ssL›: the
  state at loop entry).›
definition el_inv :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ int × int × int ⇒
                      lifted_globals ⇒ bool" where
  "el_inv H F q s0 ssL x u ⟷ (case x of (c, rt, st) ⇒ 0 ≤ c ∧ c ≤ INT_MAX ∧ sdisj q u ∧ ofr q {} s0 u ∧
     ((st ∈ {sint SIMP_STEP_NEXT, sint SIMP_STEP_BREAK} ∧ otyk q s0 u ∧
        (∃ss'. sr.simp_rep u q ss' ∧ einv H F ss' ∧ ok (sb ss') ∧ ekeep ssL ss' ∧
           (selim ss' = selim ssL ⟶ estay ssL ss' ∧ length (s_eheap ss') + nat c ≤ length (s_eheap ssL)) ∧
           (rt ≠ 0 ⟷ st = sint SIMP_STEP_NEXT ∧ s_eheap ss' ≠ []) ∧ (st = sint SIMP_STEP_BREAK ⟶ 0 < c))) ∨
      (st = sint SIMP_STEP_CLEANUP ∧ rt = 0 ∧ otyk q s0 u ∧
        (∃ss'. sr.simp_rep u q ss' ∧ ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F ∧ ekeep ssL ss')) ∨
      (st = sint SIMP_STEP_FAIL ∧ rt = 0 ∧ otyk q s0 u ∧ (∃ss'. sr.simp_rep u q ss')) ∨
      (st = sint SIMP_STEP_ERROR ∧ rt = 0 ∧ otykD q s0 u ∧ Dead u (bp q))))"

lemmas ss_codes = SIMP_STEP_ERROR_def SIMP_STEP_FAIL_def SIMP_STEP_NEXT_def SIMP_STEP_BREAK_def SIMP_STEP_CLEANUP_def

lemma el_invN:
  "0 ≤ c ⟹ c ≤ INT_MAX ⟹ sdisj q u ⟹ ofr q {} s0 u ⟹ st ∈ {sint SIMP_STEP_NEXT, sint SIMP_STEP_BREAK} ⟹ otyk q s0 u ⟹
   sr.simp_rep u q ss' ⟹ einv H F ss' ⟹ ok (sb ss') ⟹ ekeep ssL ss' ⟹
   (selim ss' = selim ssL ⟶ estay ssL ss' ∧ length (s_eheap ss') + nat c ≤ length (s_eheap ssL)) ⟹
   (rt ≠ 0 ⟷ st = sint SIMP_STEP_NEXT ∧ s_eheap ss' ≠ []) ⟹ (st = sint SIMP_STEP_BREAK ⟶ 0 < c) ⟹
   el_inv H F q s0 ssL (c, rt, st) u"
  unfolding el_inv_def prod.case by blast

lemma el_invC:
  "0 ≤ c ⟹ c ≤ INT_MAX ⟹ sdisj q u ⟹ ofr q {} s0 u ⟹ otyk q s0 u ⟹
   sr.simp_rep u q ss' ⟹ ebase H F ss' ⟹ ¬ ok (sb ss') ⟹ ¬ satisfiable F ⟹ ekeep ssL ss' ⟹
   el_inv H F q s0 ssL (c, 0, sint SIMP_STEP_CLEANUP) u"
  unfolding el_inv_def prod.case by blast

lemma el_invF:
  "0 ≤ c ⟹ c ≤ INT_MAX ⟹ sdisj q u ⟹ ofr q {} s0 u ⟹ otyk q s0 u ⟹ sr.simp_rep u q ss' ⟹
   el_inv H F q s0 ssL (c, 0, sint SIMP_STEP_FAIL) u"
  unfolding el_inv_def prod.case by blast

lemma el_invE:
  "0 ≤ c ⟹ c ≤ INT_MAX ⟹ sdisj q u ⟹ ofr q {} s0 u ⟹ otykD q s0 u ⟹ Dead u (bp q) ⟹
   el_inv H F q s0 ssL (c, 0, sint SIMP_STEP_ERROR) u"
  unfolding el_inv_def prod.case by blast

lemma er_loop_spec:
  assumes EH: "elim_hyp q H F" and ed: "elim_fn_distinct" and r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and I: "einv H F ss" and ok: "ok (sb ss)" and r0: "r0 = (if s_eheap ss ≠ [] then 1 else 0)"
  shows "er_loop q r0 ∙ s ⦃λres t. ∃c st. res = Result (c, 0, st) ∧ el_inv H F q s ss (c, 0, st) t⦄"
  unfolding er_loop_def
  apply (rule runs_to_whileLoop_res'[where I="el_inv H F q s ss" and
         R="measure (λ((c, rt, st), u). nat (INT_MAX - c) + (if rt ≠ 0 then 1 else 0))"])
  subgoal by simp
  subgoal by (rule el_invN[OF _ _ sd ofr_refl _ otyk_refl r I ok ekeep_refl]) (use r0 in ‹simp_all add: INT_MAX_def ss_codes›)
  subgoal for x u by (cases x) auto
  subgoal premises P for x u
  proof -
    obtain c rt st where x: "x = (c, rt, st)" by (cases x)
    have rt: "rt ≠ 0" using P(1) x by simp
    note J = P(2)[unfolded x]
    have c0: "0 ≤ c" "c ≤ INT_MAX" and su: "sdisj q u" and ofu: "ofr q {} s u" using J by (simp_all add: el_inv_def)
    obtain ss' where st: "st = sint SIMP_STEP_NEXT" and ou: "otyk q s u" and ru: "sr.simp_rep u q ss'"
      and Iu: "einv H F ss'" and oku: "ok (sb ss')" and ku: "ekeep ss ss'"
      and eu: "selim ss' = selim ss ⟶ estay ss ss' ∧ length (s_eheap ss') + nat c ≤ length (s_eheap ss)"
      and ne: "s_eheap ss' ≠ []"
      using J rt unfolding el_inv_def prod.case by auto
    show ?thesis
      unfolding x prod.case
      apply runs_to_vcg
      apply (all ‹(solves ‹simp add: ss_codes›)?›)
      apply (all ‹(solves ‹use c0 in ‹simp add: INT_MAX_def››)?›)
      apply (all ‹(solves ‹use c0 su ofu ou ru rt in ‹auto intro!: el_invF simp: INT_MAX_def››)?›)
      apply (rule runs_to_weaken[OF ec_spec[OF EH ru su ed Iu oku ne c0]])
      subgoal premises Q for res t
      proof -
        have cI: "c < INT_MAX" using Q(1) c0 by simp
        have st1: "sdisj q t" using Q(2) by (simp add: ec_bpost_def)
        have ofs: "ofr q {} s t" by (rule ofr_trans0[OF ou ofu]) (use Q(2) in blast)
        consider (n) ss'' st' where "res = Result st'" "st' ∈ {sint SIMP_STEP_NEXT, sint SIMP_STEP_BREAK}"
            "otyk q u t" "sr.simp_rep t q ss''" "einv H F ss''" "ok (sb ss'')" "ekeep ss' ss''"
            "selim ss' ⊂ selim ss'' ∨ (selim ss'' = selim ss' ∧ estay ss' ss'' ∧ length (s_eheap ss'') < length (s_eheap ss'))"
          | (c) ss'' where "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q u t" "sr.simp_rep t q ss''" "ebase H F ss''"
            "¬ ok (sb ss'')" "¬ satisfiable F" "ekeep ss' ss''"
          | (e) "res = Result (sint SIMP_STEP_ERROR)" "otykD q u t" "Dead t (bp q)"
          using Q(2) unfolding ec_bpost_def by blast
        then show ?thesis
        proof cases
          case (n ss'' st')
          have k2: "ekeep ss ss''" by (rule ekeep_trans[OF ku n(7)])
          have E2: "selim ss'' = selim ss ⟶ estay ss ss'' ∧ length (s_eheap ss'') + nat (c + 1) ≤ length (s_eheap ss)"
          proof
            assume e: "selim ss'' = selim ss"
            have "selim ss ⊆ selim ss'" "selim ss' ⊆ selim ss''" using ku n(7) by (simp_all add: ekeep_def)
            then have e1: "selim ss' = selim ss" and e2: "selim ss'' = selim ss'" using e by blast+
            have "estay ss' ss'' ∧ length (s_eheap ss'') < length (s_eheap ss')" using n(8) e2 by blast
            then show "estay ss ss'' ∧ length (s_eheap ss'') + nat (c + 1) ≤ length (s_eheap ss)"
              using eu e1 estay_trans[of ss ss' ss''] c0 by auto
          qed
          have EI: "el_inv H F q s ss (c + 1, rr, st') t" if "rr ≠ 0 ⟷ st' = sint SIMP_STEP_NEXT ∧ s_eheap ss'' ≠ []" for rr
            by (rule el_invN[OF _ _ st1 ofs n(2) otyk_trans[OF ou n(3)] n(4,5,6) k2 E2 that]) (use c0 cI in simp_all)
          show ?thesis unfolding n(1)
            apply (simp add: rt)
            apply runs_to_vcg
            using EI es_heap_size[OF n(4)] sr.simp_rep_valid[OF n(4)] cI by (auto simp: INT_MAX_def)
        next
          case (c ss'')
          have EI: "el_inv H F q s ss (c + 1, 0, sint SIMP_STEP_CLEANUP) t"
            by (rule el_invC[OF _ _ st1 ofs otyk_trans[OF ou c(2)] c(3-6) ekeep_trans[OF ku c(7)]]) (use c0 cI in simp_all)
          show ?thesis unfolding c(1)
            apply (simp add: rt)
            apply runs_to_vcg
            using EI cI by (auto simp: ss_codes INT_MAX_def)
        next
          case e
          have EI: "el_inv H F q s ss (c + 1, 0, sint SIMP_STEP_ERROR) t"
            by (rule el_invE[OF _ _ st1 ofs otyk_otykD_trans[OF ou e(2)] e(3)]) (use c0 cI in simp_all)
          show ?thesis unfolding e(1)
            apply (simp add: rt)
            apply runs_to_vcg
            using EI cI by (auto simp: ss_codes INT_MAX_def)
        qed
      qed
      done
  qed
  done



text ‹Progress of a round that ends with ‹NEXT› (relative to the state ‹S›
  after the gathering): an elimination, or no more clause literals, and if
  their number stays, the touched counter kept, the subsumption cursor at
  the trail end and the heap emptied or shrunk.›
definition emeas :: "sst ⇒ sst ⇒ bool" where
  "emeas S S' ⟷ selim S ⊂ selim S' ∨
     (selim S' = selim S ∧ slits S' ≤ slits S ∧
      (slits S' = slits S ⟶ s_ntouched S' = s_ntouched S ∧ nat (s_bwd_assigns S') = length (trail (sb S')) ∧
         (s_eheap S' = [] ∨ length (s_eheap S') < length (s_eheap S))))"

text ‹Outcomes of the ‹finally› block of the round.›
definition er_fpost :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒
                        (unit, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "er_fpost H F q s ss res t ⟷ sdisj q t ∧
     ((res = Result (sint SIMP_STEP_NEXT) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ok (sb ss') ∧ ekeep ss ss' ∧ emeas ss ss')) ∨
      (res = Result (sint SIMP_STEP_CLEANUP) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧
           ((ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F) ∨ (einv H F ss' ∧ ok (sb ss'))))) ∨
      (res = Result (sint SIMP_STEP_FAIL) ∧ otyk q s t ∧ (∃ss'. sr.simp_rep t q ss')) ∨
      (res = Result (sint SIMP_STEP_ERROR) ∧ otykD q s t ∧ Dead t (bp q)))"

definition er_tail :: "MsSimpSolver_C ptr ⇒ (int option, int, lifted_globals) spec_monad" where
  "er_tail solver ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_interrupted' (bp solver));
     unless (ret'_Bool'1 = 0) (do {
       ret ← liftE (ms_heap_clear' (PTR(MsHeap_C) &(solver→[''elim_heap_C''])) 0);
     throw (sint SIMP_STEP_CLEANUP)
     });
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     ret ← gets (λs. 0 < MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s solver))));
     (count, ret, status) ← liftE (er_loop solver (if ret then 1 else 0));
     status ← return (if status = sint SIMP_STEP_BREAK then sint SIMP_STEP_NEXT else status);
     unless (status = sint SIMP_STEP_NEXT) (throw status);
     ret'unsigned_long'1 ← gets_the (ms_queue_size' (PTR(MsRefQueue_C) &(solver→[''subsumption_C''])));
     unless (ret'unsigned_long'1 = 0) (throw (sint SIMP_STEP_FAIL));
     throw (sint SIMP_STEP_NEXT)
   }"

lemma er_fin_eq: "er_fin solver consistent ret =
     finally (do {
       unless (ret = 0) (do {
       guard (λs. IS_VALID(8 word) s consistent);
     ret'_Bool'1 ← liftE (ms_simp_backward_subsumption_verbose' solver 1 consistent);
     when (ret'_Bool'1 = 0) (throw (sint SIMP_STEP_ERROR));
     guard (λs. IS_VALID(8 word) s consistent);
     condition (λs. heap_w8 s consistent = 0)
       (do {
       guard (λs. IS_VALID(MsSolver_C) s (bp solver));
     modify (λs. heap_MsSolver_C_map (bp solver) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp solver))) s);
     throw (sint SIMP_STEP_CLEANUP)
     })
       skip
     });
     er_tail solver
   })"
  unfolding er_fin_def er_tail_def by simp

definition er_k :: "MsSimpSolver_C ptr ⇒ int ⇒ (int option, int, lifted_globals) spec_monad" where
  "er_k solver status ≡ do {
     status ← return (if status = sint SIMP_STEP_BREAK then sint SIMP_STEP_NEXT else status);
     unless (status = sint SIMP_STEP_NEXT) (throw status);
     ret'unsigned_long'1 ← gets_the (ms_queue_size' (PTR(MsRefQueue_C) &(solver→[''subsumption_C''])));
     unless (ret'unsigned_long'1 = 0) (throw (sint SIMP_STEP_FAIL));
     throw (sint SIMP_STEP_NEXT)
   }"

definition er_rest :: "MsSimpSolver_C ptr ⇒ (int option, int, lifted_globals) spec_monad" where
  "er_rest solver ≡ do {
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     ret ← gets (λs. 0 < MsIntVec_C.size_C (heap_C (elim_heap_C (heap_MsSimpSolver_C s solver))));
     (count, ret, status) ← liftE (er_loop solver (if ret then 1 else 0));
     er_k solver status
   }"

lemma er_tail_eq: "er_tail solver = do {
     ret'_Bool'1 ← liftE (ms_solver_interrupted' (bp solver));
     condition (λ_. ret'_Bool'1 ≠ 0)
       (do {
         ret ← liftE (ms_heap_clear' (PTR(MsHeap_C) &(solver→[''elim_heap_C''])) 0);
         throw (sint SIMP_STEP_CLEANUP)
       })
       (er_rest solver)
   }"
  unfolding er_tail_def er_rest_def er_k_def when_def by (simp add: condition_bind throw_bind bind_assoc)

lemma er_k_spec:
  assumes EL: "el_inv H F q s1 ss1 (c, 0, st) t" and oy: "otyk q s s1" and of: "ofr q X s s1" and K: "ekeep ss ss1"
    and se: "selim ss1 = selim ss"
    and B: "nat (s_bwd_assigns ss1) = length (trail (sb ss1)) ∧ slits ss1 ≤ slits ss ∧
            (slits ss1 = slits ss ⟶ s_eheap ss1 = s_eheap ss ∧ s_ntouched ss1 = s_ntouched ss)"
  shows "er_k q st ∙ t ⦃λres t. ∃st. res = Exn st ∧ er_fpost H F q s ss (Result st) t ∧ ofr q X s t⦄"
proof -
  have st: "sdisj q t" using EL by (simp add: el_inv_def)
  have oft: "ofr q X s t" using ofr_trans[OF oy of, of "{}" t] EL by (simp add: el_inv_def)
  from EL[unfolded el_inv_def prod.case] consider
      (n) ss' where "st ∈ {sint SIMP_STEP_NEXT, sint SIMP_STEP_BREAK}" "otyk q s1 t" "sr.simp_rep t q ss'"
        "einv H F ss'" "ok (sb ss')" "ekeep ss1 ss'"
        "selim ss' = selim ss1 ⟶ estay ss1 ss' ∧ length (s_eheap ss') + nat c ≤ length (s_eheap ss1)"
        "st = sint SIMP_STEP_NEXT ⟶ s_eheap ss' = []" "st = sint SIMP_STEP_BREAK ⟶ 0 < c"
    | (c) ss' where "st = sint SIMP_STEP_CLEANUP" "otyk q s1 t" "sr.simp_rep t q ss'" "ebase H F ss'"
        "¬ ok (sb ss')" "¬ satisfiable F" "ekeep ss1 ss'"
    | (f) ss' where "st = sint SIMP_STEP_FAIL" "otyk q s1 t" "sr.simp_rep t q ss'"
    | (e) "st = sint SIMP_STEP_ERROR" "otykD q s1 t" "Dead t (bp q)"
    by auto
  then show ?thesis
  proof cases
    case (n ss')
    have ot: "otyk q s t" by (rule otyk_trans[OF oy n(2)])
    have k2: "ekeep ss ss'" by (rule ekeep_trans[OF K n(6)])
    have em: "emeas ss ss'"
    proof (cases "selim ss' = selim ss")
      case True
      then have e1: "selim ss' = selim ss1" using se by simp
      have es: "estay ss1 ss'" and hl: "length (s_eheap ss') + nat c ≤ length (s_eheap ss1)" using n(7) e1 by auto
      have hh: "s_eheap ss' = [] ∨ length (s_eheap ss') < length (s_eheap ss1)"
        using n(1,8,9) hl by auto
      show ?thesis unfolding emeas_def using True es B hh by (auto simp: estay_def)
    next
      case False
      have "selim ss1 ⊆ selim ss'" using n(6) by (simp add: ekeep_def)
      then show ?thesis unfolding emeas_def using False se by auto
    qed
    have PN: "er_fpost H F q s ss (Result (sint SIMP_STEP_NEXT)) t"
      unfolding er_fpost_def using st ot n(3,4,5) k2 em by blast
    have PF: "er_fpost H F q s ss (Result (sint SIMP_STEP_FAIL)) t"
      unfolding er_fpost_def using st ot n(3) by blast
    have s': "(if st = sint SIMP_STEP_BREAK then sint SIMP_STEP_NEXT else st) = sint SIMP_STEP_NEXT"
      using n(1) by auto
    show ?thesis
      unfolding er_k_def
      apply (simp only: s')
      apply runs_to_vcg
      apply (rule exI, rule conjI, rule ms_queue_size'_spec[OF sr_simp_rep_queue[OF n(3)]])
      apply runs_to_vcg
      using PN PF oft by auto
  next
    case (c ss')
    have P: "er_fpost H F q s ss (Result (sint SIMP_STEP_CLEANUP)) t"
      unfolding er_fpost_def using st otyk_trans[OF oy c(2)] c(3-6) ekeep_trans[OF K c(7)] by blast
    show ?thesis unfolding er_k_def c(1) using P oft by (simp add: ss_codes)
  next
    case (f ss')
    have P: "er_fpost H F q s ss (Result (sint SIMP_STEP_FAIL)) t"
      unfolding er_fpost_def using st otyk_trans[OF oy f(2)] f(3) by blast
    show ?thesis unfolding er_k_def f(1) using P oft by (simp add: ss_codes)
  next
    case e
    have P: "er_fpost H F q s ss (Result (sint SIMP_STEP_ERROR)) t"
      unfolding er_fpost_def using st otyk_otykD_trans[OF oy e(2)] e(3) by blast
    show ?thesis unfolding er_k_def e(1) using P oft by (simp add: ss_codes)
  qed
qed

lemma er_tail_spec:
  assumes EH: "elim_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s1 q ss1" and sd: "sdisj q s1" and I: "einv H F ss1" and ok: "ok (sb ss1)"
    and oy: "otyk q s s1" and of: "ofr q Y s s1" and K: "ekeep ss ss1" and se: "selim ss1 = selim ss"
    and B: "asynch_interrupt (cfg (sb ss1)) ∨
            (nat (s_bwd_assigns ss1) = length (trail (sb ss1)) ∧ slits ss1 ≤ slits ss ∧
             (slits ss1 = slits ss ⟶ s_eheap ss1 = s_eheap ss ∧ s_ntouched ss1 = s_ntouched ss))"
  shows "er_tail q ∙ s1 ⦃λres t. ∃st. res = Exn st ∧ er_fpost H F q s ss (Result st) t ∧ ofr q Y s t⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss1" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have hk: "hook_ok (sb ss1)" using swfD(13)[OF D(3)] by (simp add: SW11_def hook_ok_def)
  have L: "liftE (ms_solver_interrupted' (bp q)) ∙ s1 ⦃λr t. t = s1 ∧
             (∃v. r = Result v ∧ (asynch_interrupt (cfg (sb ss1)) ⟶ v = 1))⦄"
    supply runs_to_weaken[OF eo_interrupted[OF r hk], runs_to_vcg]
    by runs_to_vcg
  have C: "(do { ret ← liftE (ms_heap_clear' (seh q) 0); throw (sint SIMP_STEP_CLEANUP) }) ∙ s1
             ⦃λres t. ∃st. res = Exn st ∧ er_fpost H F q s ss (Result st) t ∧ ofr q Y s t⦄"
    supply runs_to_weaken[OF ec_heap_clear[OF r sskeep_refl[OF sd]], runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for t
    proof -
      let ?S = "ss1⦇s_eheap := [], s_eix := replicate (length (s_eix ss1)) (- 1)⦈"
      have "einv H F ?S" by (rule einv_eheap[OF I]) simp
      moreover have "ekeep ss ?S" using K unfolding ekeep_def selim_def by auto
      moreover have "otyk q s t" by (rule otyk_trans[OF oy simp_step_otyk[OF P(2)]])
      moreover have "sdisj q t" using P(1) by (simp add: sskeep_def)
      moreover have "ofr q Y s t" by (rule ofr_trans0[OF oy of simp_step_ofr[OF P(2)]])
      ultimately show ?thesis unfolding er_fpost_def using P(3) ok by auto
    qed
    subgoal premises P for t by (rule ofr_trans0[OF oy of simp_step_ofr[OF P(2)]])
    done
  have N: "er_rest q ∙ s1 ⦃λres t. ∃st. res = Exn st ∧ er_fpost H F q s ss (Result st) t ∧ ofr q Y s t⦄"
    if na: "¬ asynch_interrupt (cfg (sb ss1))"
  proof -
    have B': "nat (s_bwd_assigns ss1) = length (trail (sb ss1)) ∧ slits ss1 ≤ slits ss ∧
            (slits ss1 = slits ss ⟶ s_eheap ss1 = s_eheap ss ∧ s_ntouched ss1 = s_ntouched ss)"
      using B na by blast
    have LP: "er_loop q r0 ∙ s1 ⦃λres t. ∃c st. res = Result (c, 0, st) ∧ el_inv H F q s1 ss1 (c, 0, st) t⦄"
      if "r0 = (if s_eheap ss1 ≠ [] then 1 else 0)" for r0
      by (rule er_loop_spec[OF EH ed r sd I ok that])
    show ?thesis
      unfolding er_rest_def
      apply runs_to_vcg
      apply (rule sr.simp_rep_valid[OF r])
      apply (all ‹rule runs_to_weaken[OF LP]›)
      apply (all ‹(solves ‹use es_heap_size2[OF r] in simp›)?›)
      apply (all ‹elim exE conjE›)
      apply (all ‹simp›)
      apply (all ‹rule er_k_spec[OF _ oy of K se B']›)
      apply (all ‹assumption›)
      done
  qed
  show ?thesis
    unfolding er_tail_eq runs_to_bind_iff
    apply (rule runs_to_weaken[OF L])
    apply (elim conjE exE)
    using C N of by (auto simp: runs_to_condition_iff)
qed



lemma er_fin_spec:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and ok: "ok (sb ss)"
    and rc: "root_ptr_valid (heap_typing s) c" and cd: "ptr_span c ∩ sr.ssfp s q = {}"
    and r0: "ret = 0 ⟹ length (trail (sb ss)) ≤ nat (s_bwd_assigns ss)"
  shows "er_fin q c ret ∙ s ⦃λres t. er_fpost H F q s ss res t ∧ ofr q (ptr_span c) s t⦄"
proof -
  have cv: "IS_VALID(8 word) s c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  note BS = BH[unfolded bsubv_hyp_def, rule_format, OF r sskeep_refl[OF sd] ed I ok rc cd]
  show ?thesis
    unfolding er_fin_eq
    apply runs_to_vcg
    subgoal by (rule cv)
    subgoal
      apply (rule runs_to_weaken[OF BS])
      apply (elim conjE disjE exE)
      subgoal premises Q for res t ss'
      proof -
        have rt: "sr.simp_rep t q ss'" and kt: "sdisj q t" and ot: "otyk q s t" and ct: "IS_VALID(8 word) t c"
          and h0: "heap_w8 t c = 0" and eb: "ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈)"
          and ns: "¬ satisfiable F" and ek: "ekeep ss ss'" and rs: "res = Result 1"
          and oft: "ofr q (ptr_span c) s t" using Q by blast+
        let ?t = "heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t (bp q))) t"
        note W = eo_ok0_write[OF rt]
        have ek2: "ekeep ss (ss'⦇sb := (sb ss')⦇ok := False⦈⦈)" using ek unfolding ekeep_def selim_def by auto
        have ot2: "otyk q s ?t" by (rule otyk_trans[OF ot simp_step_otyk[OF W(1)[THEN conjunct2]]])
        have of2: "ofr q (ptr_span c) s ?t"
          using ofr_trans[OF ot oft simp_step_ofr[OF W(1)[THEN conjunct2], of "{}"]] by simp
        have post: "er_fpost H F q s ss (Result (sint SIMP_STEP_CLEANUP)) ?t ∧ ofr q (ptr_span c) s ?t"
          unfolding er_fpost_def using W(1) W(3)[OF kt] ot2 eb ns ek2 of2 by auto
        have bt: "IS_VALID(MsSolver_C) t (bp q)" by (rule simp_bp_valid[OF sr.simp_rep_valid[OF rt]])
        show ?thesis unfolding rs apply simp apply runs_to_vcg using ct h0 bt post by auto
      qed
      subgoal premises Q for res t ss'
      proof -
        have rt: "sr.simp_rep t q ss'" and kt: "sdisj q t" and ot: "otyk q s t" and ct: "IS_VALID(8 word) t c"
          and h0: "heap_w8 t c ≠ 0" and I': "einv H F ss'" and ok': "ok (sb ss')" and ek: "ekeep ss ss'"
          and se: "selim ss' = selim ss" and rs: "res = Result 1"
          and B: "asynch_interrupt (cfg (sb ss')) ∨
            (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
             (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss))"
          and oft: "ofr q (ptr_span c) s t" using Q by blast+
        note T = er_tail_spec[OF EH ed rt kt I' ok' ot oft ek se B]
        show ?thesis unfolding rs
          apply simp
          apply runs_to_vcg
          using ct h0 apply simp_all
          apply (rule runs_to_weaken[OF T])
          by auto
      qed
      subgoal premises Q for res t ss'
      proof -
        have rt: "sr.simp_rep t q ss'" and kt: "sdisj q t" and ot: "otyk q s t" and ct: "IS_VALID(8 word) t c"
          and h0: "heap_w8 t c ≠ 0" and I': "einv H F ss'" and ok': "ok (sb ss')" and ek: "ekeep ss ss'"
          and se: "selim ss' = selim ss" and rs: "res = Result 1"
          and B: "asynch_interrupt (cfg (sb ss')) ∨
            (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
             (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss))"
          and oft: "ofr q (ptr_span c) s t" using Q by blast+
        note T = er_tail_spec[OF EH ed rt kt I' ok' ot oft ek se B]
        show ?thesis unfolding rs
          apply simp
          apply runs_to_vcg
          using ct h0 apply simp_all
          apply (rule runs_to_weaken[OF T])
          by auto
      qed
      subgoal premises Q for res t
      proof -
        have rs: "res = Result 0" and P: "er_fpost H F q s ss (Result (sint SIMP_STEP_ERROR)) t ∧ ofr q (ptr_span c) s t"
          using Q by (simp_all add: er_fpost_def)
        show ?thesis unfolding rs apply simp apply runs_to_vcg using P by simp
      qed
      done
    subgoal premises P
    proof -
      have b: "nat (s_bwd_assigns ss) = length (trail (sb ss))" using r0[OF P] I by (auto simp: einv_def)
      have B: "asynch_interrupt (cfg (sb ss)) ∨
            (nat (s_bwd_assigns ss) = length (trail (sb ss)) ∧ slits ss ≤ slits ss ∧
             (slits ss = slits ss ⟶ s_eheap ss = s_eheap ss ∧ s_ntouched ss = s_ntouched ss))"
        using b by simp
      show ?thesis
        by (rule runs_to_weaken[OF er_tail_spec[OF EH ed r sd I ok otyk_refl ofr_refl ekeep_refl refl B]]) auto
    qed
    done
qed


section ‹The body of the round (gathering, the subsumption test)›

lemma gstep_shape: "∃Oc Qc Tc. gstep S v = S⦇s_occ := Oc, s_queue := Qc, s_touched := Tc⦈"
proof (cases "s_touched S ! v = 0")
  case True
  show ?thesis
    by (rule exI[of _ "s_occ S"], rule exI[of _ "s_queue S"], rule exI[of _ "s_touched S"]) (simp add: gstep_def True)
next
  case False
  show ?thesis
    by (rule exI[of _ "s_occ (clean_occ_eff S v)"], rule exI[of _ "gq (omk S) (s_queue S) (fst (s_occ (clean_occ_eff S v) ! v))"],
        rule exI[of _ "(s_touched S)[v := 0]"]) (simp add: gstep_def False clean_occ_eff_def)
qed

lemma foldl_gstep_shape: "∃Oc Qc Tc. foldl gstep S xs = S⦇s_occ := Oc, s_queue := Qc, s_touched := Tc⦈"
proof (induct xs arbitrary: S)
  case Nil
  show ?case by (rule exI[of _ "s_occ S"], rule exI[of _ "s_queue S"], rule exI[of _ "s_touched S"]) simp
next
  case (Cons v xs)
  obtain O1 Q1 T1 where 1: "gstep S v = S⦇s_occ := O1, s_queue := Q1, s_touched := T1⦈" using gstep_shape by blast
  obtain Oc Qc Tc where 2: "foldl gstep (gstep S v) xs = (gstep S v)⦇s_occ := Oc, s_queue := Qc, s_touched := Tc⦈"
    using Cons by blast
  show ?case using 1 2 by (simp, blast)
qed

lemma gather_eff_shape: "∃Oc Qc Tc. gather_eff S = S⦇s_occ := Oc, s_queue := Qc, s_touched := Tc, s_ntouched := 0⦈"
proof (cases "s_ntouched S = 0")
  case True
  show ?thesis
    by (rule exI[of _ "s_occ S"], rule exI[of _ "s_queue S"], rule exI[of _ "s_touched S"]) (simp add: gather_eff_def True)
next
  case False
  obtain Oc Qc Tc where e: "foldl gstep S [0..<length (s_touched S)] = S⦇s_occ := Oc, s_queue := Qc, s_touched := Tc⦈"
    using foldl_gstep_shape by blast
  show ?thesis using e False by (simp add: gather_eff_def, blast)
qed

lemma gather_eff_sel:
  "sb (gather_eff S) = sb S" "s_eheap (gather_eff S) = s_eheap S" "s_eix (gather_eff S) = s_eix S"
  "s_elim (gather_eff S) = s_elim S" "s_frozen (gather_eff S) = s_frozen S"
  "s_bwd_assigns (gather_eff S) = s_bwd_assigns S" "s_subsumption_lim (gather_eff S) = s_subsumption_lim S"
  "s_use_simp (gather_eff S) = s_use_simp S" "s_use_asymm (gather_eff S) = s_use_asymm S"
  "s_use_rcheck (gather_eff S) = s_use_rcheck S" "s_use_elim (gather_eff S) = s_use_elim S"
  "s_ntouched (gather_eff S) = 0"
  "slive (gather_eff S) = slive S" "selim (gather_eff S) = selim S" "slits (gather_eff S) = slits S"
  "slcl (gather_eff S) = slcl S"
  using gather_eff_shape[of S] by (auto simp: slive_def[abs_def] selim_def slits_def slcl_def)

lemma einv_gather:
  assumes I: "einv H F S" and w: "simp_wf_full2 H F R X Z (gather_eff S)"
  shows "einv H F (gather_eff S)" "ekeep S (gather_eff S)"
proof -
  note G = gather_eff_sel[of S]
  have "ebase H F (gather_eff S)" using I w G unfolding einv_def ebase_def by auto
  moreover have "sdc (gather_eff S) = sdc S" by (rule sdc_cong) (simp_all add: G)
  moreover have "ebfree L B (gather_eff S) = ebfree L B S" for L B by (rule ebfree_cong) (simp_all add: G)
  ultimately show "einv H F (gather_eff S)" using I G unfolding einv_def by auto
  show "ekeep S (gather_eff S)" using G by (simp add: ekeep_def)
qed

lemma unat_scast_nonneg: "0 ≤ sint (x :: 32 signed word) ⟹ unat (SCAST(32 signed → 64) x) = nat (sint x)"
  using lev_conv[of "sint x"] sint_lt[of x] by simp

lemma es_bwd_test:
  assumes r: "sr.simp_rep s q ss" and b0: "0 ≤ s_bwd_assigns ss"
  shows "(SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s q)) <
          MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C''])))) =
         (nat (s_bwd_assigns ss) < length (trail (sb ss)))"
proof -
  have sv: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C s q)) = s_bwd_assigns ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_C''])))) =
            length (trail (sb ss))"
    using int.rep_len[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF r], of ITrail, THEN conjunct1]] by simp
  show ?thesis using unat_scast_nonneg[of "bwdsub_assigns_C (heap_MsSimpSolver_C s q)"] sv b0 tl
    by (simp add: word_less_nat_alt)
qed

lemma er_fpost_otyk:
  assumes "otyk q s s1" "er_fpost H F q s1 ss res t"
  shows "er_fpost H F q s ss res t"
  using assms otyk_trans[OF assms(1)] otyk_otykD_trans[OF assms(1)] unfolding er_fpost_def by blast

lemma er_body_spec:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and ok: "ok (sb ss)"
    and rc: "root_ptr_valid (heap_typing s) c"
    and cm: "∀a∈ptr_span c. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  shows "er_body q c ∙ s ⦃λres t. er_fpost H F q s (gather_eff ss) res t ∧ ofr q (ptr_span c) s t⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have u: "s_use_simp ss" using I by (simp add: einv_def ebase_def)
  show ?thesis
    unfolding er_body_def
    supply runs_to_weaken[OF ms_simp_gather_touched'_full2[OF r sd w u], runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for t
    proof -
      let ?G = "gather_eff ss"
      have I1: "einv H F ?G" by (rule einv_gather(1)[OF I P(4)])
      have ok1: "ok (sb ?G)" using ok by (simp add: gather_eff_sel)
      have ot: "otyk q s t" by (rule simp_step_otyk[OF P(2)])
      have ct: "∀a∈ptr_span c. heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q"
        using ot cm by (auto simp: otyk_def)
      have rc1: "root_ptr_valid (heap_typing t) c" by (rule root_ptr_valid_cong[OF rc]) (use ct in simp)
      have cd1: "ptr_span c ∩ sr.ssfp t q = {}" using ct by blast
      have FS: "er_fin q c ret ∙ t ⦃λres u. er_fpost H F q s ?G res u ∧ ofr q (ptr_span c) s u⦄"
        if "ret = 0 ⟹ length (trail (sb ?G)) ≤ nat (s_bwd_assigns ?G)" for ret
        apply (rule runs_to_weaken[OF er_fin_spec[OF EH BH ed P(3) P(1) I1 ok1 rc1 cd1]])
        using that er_fpost_otyk[OF ot] ofr_trans0[OF ot simp_step_ofr[OF P(2)]] by auto
      have qv: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF P(3)])
      have bv: "IS_VALID(MsSolver_C) t (bp q)" by (rule simp_bp_valid[OF qv])
      show ?thesis
        apply (rule exI, rule conjI, rule ms_queue_size'_spec[OF sr_simp_rep_queue[OF P(3)]])
        apply runs_to_vcg
        apply (all ‹(solves ‹use qv bv in simp›)?›)
        apply (all ‹rule FS›)
        apply (all ‹(solves simp)?›)
        using es_bwd_test[OF P(3)] I1 by (auto simp: einv_def)
    qed
    subgoal premises P for t
    proof -
      have "Dead t (bp q)" using P(3) DeadI[OF sr.simp_rep_base] by (auto simp: sr.SDead_def)
      then show ?thesis unfolding er_fpost_def using P(1) otyk_otykD[OF simp_step_otyk[OF P(2)]] simp_step_ofr[OF P(2)] by simp
    qed
    subgoal premises P for t by (rule simp_step_ofr[OF P(2)])
    done
qed


section ‹The round (‹simp_eliminate_round'›)›

text ‹The one cell of ‹simp_eliminate_round› (‹consistent›): acquisition
  and release around a body with the frame ‹otyk› (‹otykD› on failure).›
lemma er_cell:
  fixes u t :: lifted_globals and mp :: "8 word ptr" and vs1 d1
  defines "S1 ≡ heap_w8.stack_ptr_acquire 1 vs1 mp d1 u"
  defines "T ≡ heap_w8.stack_ptr_release 1 mp t"
  assumes al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)"
    and r: "sr.simp_rep u q ss" and sd: "sdisj q u"
  shows "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q ∧ sdisj q S1 ∧ root_ptr_valid (heap_typing S1) mp ∧
         (∀a∈ptr_span mp. a ∉ sr.ssfp S1 q ∧ fst (heap_typing S1 a) ∧ a ∉ stack_free (heap_typing S1))"
    and "otykD q S1 t ⟹ root_ptr_valid (heap_typing t) mp"
    and "sdisj q t ⟹ otykD q S1 t ⟹ sdisj q T"
    and "sdisj q t ⟹ otyk q S1 t ⟹ sr.simp_rep t q S ⟹ sr.simp_rep T q S ∧ otyk q u T"
    and "sdisj q t ⟹ otykD q S1 t ⟹ Dead t (bp q) ⟹ Dead T (bp q) ∧ otykD q u T"
    and "sdisj q t ⟹ otykD q S1 t ⟹ lframe (ptr_span mp) t T"
    and "otyk q u S1"
    and "sdisj q t ⟹ otykD q S1 t ⟹ ofr q (ptr_span mp ∪ X) S1 t ⟹ ofr q X u T"
proof -
  note sf1 = stack_alloc_facts[OF al1]
  have fr1: "lframe (ptr_span mp) u S1" and ty1: "heap_typing S1 = d1"
    using w8_stack_acquire[OF al1, of vs1] by (simp_all add: S1_def)
  have dss: "ptr_span mp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf1(2) by blast
  have R1: "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
  have rv1: "root_ptr_valid (heap_typing S1) mp" using sf1(3) ty1 by simp
  have nsb1: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have k1: "sdisj q S1" unfolding S1_def by (rule ec_sdisj_acq_w8[OF sd al1])
  have cm: "∀a∈ptr_span mp. a ∉ sr.ssfp S1 q ∧ fst (heap_typing S1 a) ∧ a ∉ stack_free (heap_typing S1)"
    using ec_cell_ok[OF rv1 nsb1] R1 dss by blast
  show "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q ∧ sdisj q S1 ∧ root_ptr_valid (heap_typing S1) mp ∧
         (∀a∈ptr_span mp. a ∉ sr.ssfp S1 q ∧ fst (heap_typing S1 a) ∧ a ∉ stack_free (heap_typing S1))"
    using R1 k1 rv1 cm by blast
  have CT: "∀a∈ptr_span mp. heap_typing t a = heap_typing S1 a ∧ a ∉ sfp t (bp q)"
    if "otykD q S1 t" using that cm by (auto simp: otykD_def)
  show "root_ptr_valid (heap_typing t) mp" if "otykD q S1 t"
    by (rule root_ptr_valid_cong[OF rv1]) (use CT[OF that] in simp)
  have REL: "lframe (ptr_span mp) t T ∧ sdisj q T ∧ (∀a. a ∉ ptr_span mp ⟶ heap_typing T a = heap_typing t a)"
    if kt: "sdisj q t" and cty: "∀a∈ptr_span mp. heap_typing t a = heap_typing S1 a"
  proof -
    have lr: "lframe (ptr_span mp) t T" unfolding T_def by (rule w8_stack_release_local[OF al1]) (use cty ty1 in simp)
    have kT: "sdisj q T" unfolding T_def by (rule ec_sdisj_rel_w8[OF al1 kt sd])
    show ?thesis using lr kT lframe_typing_out[OF lr] by blast
  qed
  show "sdisj q T" if "sdisj q t" "otykD q S1 t" using REL[OF that(1)] CT[OF that(2)] by blast
  show "lframe (ptr_span mp) t T" if "sdisj q t" "otykD q S1 t" using REL[OF that(1)] CT[OF that(2)] by blast
  have OUT: "heap_typing S1 a = heap_typing u a ∧ a ∉ sr.ssfp S1 q ∧ a ∉ stack_free (heap_typing S1) ∧ a ∉ ptr_span mp"
    if a: "a ∉ sr.ssfp u q" "fst (heap_typing u a)" "a ∉ stack_free (heap_typing u)" for a
  proof -
    have ac: "a ∉ ptr_span mp" using a(3) sf1(2) by blast
    have e: "heap_typing S1 a = heap_typing u a" using lframe_typing_out[OF fr1] ac by blast
    show ?thesis using e ac a R1 ec_nsf_keep[OF a(3) e] by simp
  qed
  show "otyk q u S1" unfolding otyk_def using OUT by blast
  show "sr.simp_rep T q S ∧ otyk q u T" if kt: "sdisj q t" and oy: "otyk q S1 t" and rt: "sr.simp_rep t q S"
  proof -
    have RL': "lframe (ptr_span mp) t T ∧ sdisj q T ∧ (∀a. a ∉ ptr_span mp ⟶ heap_typing T a = heap_typing t a)"
      using REL[OF kt] CT[OF otyk_otykD[OF oy]] by blast
    have dt: "ptr_span mp ∩ sr.ssfp t q = {}" using oy cm by (auto simp: otyk_def)
    have rT: "sr.simp_rep T q S ∧ sr.ssfp T q = sr.ssfp t q" by (rule sr.simp_rep_frame[OF rt RL'[THEN conjunct1] dt])
    have "otyk q u T"
      unfolding otyk_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing S1 a)" using O a by simp
      then have "heap_typing t a = heap_typing S1 a ∧ a ∉ sr.ssfp t q" using oy O by (auto simp: otyk_def)
      then show "heap_typing T a = heap_typing u a ∧ a ∉ sr.ssfp T q" using RL' O rT by auto
    qed
    then show ?thesis using rT by blast
  qed
  show "Dead T (bp q) ∧ otykD q u T" if kt: "sdisj q t" and oy: "otykD q S1 t" and dd: "Dead t (bp q)"
  proof -
    have RL': "lframe (ptr_span mp) t T ∧ sdisj q T ∧ (∀a. a ∉ ptr_span mp ⟶ heap_typing T a = heap_typing t a)"
      using REL[OF kt] CT[OF oy] by blast
    obtain cs where rep: "solver_rep t (bp q) cs" "failed cs" using dd by (auto simp: Dead_def)
    have dt: "ptr_span mp ∩ sfp t (bp q) = {}" using CT[OF oy] by blast
    have e: "solver_rep T (bp q) cs ∧ sfp T (bp q) = sfp t (bp q)"
      by (rule solver_rep_frame[OF rep(1) RL'[THEN conjunct1] dt])
    have "otykD q u T"
      unfolding otykD_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing S1 a)" using O a by simp
      then have "heap_typing t a = heap_typing S1 a ∧ a ∉ sfp t (bp q)" using oy O by (auto simp: otykD_def)
      then show "heap_typing T a = heap_typing u a ∧ a ∉ sfp T (bp q)" using RL' O e by auto
    qed
    then show ?thesis using e rep(2) by (auto simp: Dead_def)
  qed
  show "ofr q X u T" if kt: "sdisj q t" and oy: "otykD q S1 t" and F: "ofr q (ptr_span mp ∪ X) S1 t"
  proof -
    have sfc: "∀a∈ptr_span mp. ¬ fst (heap_typing u a) ∨ a ∈ stack_free (heap_typing u)"
      using sf1(2) by blast
    have A: "ofr q {} u S1" by (rule ofr_lframe[OF ofr_refl fr1]) (use sfc in blast)
    have ou: "otyk q u S1" unfolding otyk_def using OUT by blast
    have F2: "ofr q (ptr_span mp ∪ X) u t" using ofr_trans[OF ou A F] by simp
    have lT: "lframe (ptr_span mp) t T" using REL[OF kt] CT[OF oy] by blast
    have F3: "ofr q (ptr_span mp ∪ X) u T" by (rule ofr_lframe[OF F2 lT]) blast
    show ?thesis by (rule ofr_unX[OF F3 sfc])
  qed
qed

text ‹Termination measure of the outer elimination loop (lexicographic):
  unprocessed variables, clause literals, pending gathering/subsumption work,
  heap size.  ‹emc›: the loop condition of ‹ms_simp_eliminate›.›
definition elim_meas :: "sst ⇒ nat × nat × nat × nat" where
  "elim_meas S = (nv (sb S) - card (selim S), slits S,
     (if 0 < s_ntouched S ∨ nat (s_bwd_assigns S) < length (trail (sb S)) then 1 else 0), length (s_eheap S))"

abbreviation elim_lex :: "((nat × nat × nat × nat) × (nat × nat × nat × nat)) set" where
  "elim_lex ≡ less_than <*lex*> less_than <*lex*> less_than <*lex*> less_than"

definition emc :: "sst ⇒ bool" where
  "emc S ⟷ 0 < s_ntouched S ∨ nat (s_bwd_assigns S) < length (trail (sb S)) ∨ s_eheap S ≠ []"

lemma selim_sub_nv: "selim S ⊆ {..<nv (sb S)}"
  by (auto simp: selim_def)

lemma emeas_lt:
  assumes K: "ekeep ss ss'" and E: "emeas (gather_eff ss) ss'" and m: "emc ss"
  shows "(elim_meas ss', elim_meas ss) ∈ elim_lex"
proof -
  note G = gather_eff_sel[of ss]
  have nv: "nv (sb ss') = nv (sb ss)" using K by (simp add: ekeep_def)
  have fin: "finite (selim ss')" using finite_subset[OF selim_sub_nv] by blast
  have c': "card (selim ss') ≤ nv (sb ss)" using card_mono[OF _ selim_sub_nv[of ss']] nv by simp
  show ?thesis
  proof (cases "selim ss ⊂ selim ss'")
    case True
    have "card (selim ss) < card (selim ss')" by (rule psubset_card_mono[OF fin True])
    then have "nv (sb ss') - card (selim ss') < nv (sb ss) - card (selim ss)" using c' nv by linarith
    then show ?thesis by (simp add: elim_meas_def)
  next
    case False
    then have se: "selim ss' = selim ss" and sl: "slits ss' ≤ slits ss"
      and eq: "slits ss' = slits ss ⟶ s_ntouched ss' = 0 ∧ nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧
                 (s_eheap ss' = [] ∨ length (s_eheap ss') < length (s_eheap ss))"
      using E G unfolding emeas_def by auto
    show ?thesis
    proof (cases "slits ss' < slits ss")
      case True then show ?thesis using se nv by (simp add: elim_meas_def)
    next
      case False
      then have e: "slits ss' = slits ss" using sl by simp
      have h: "s_eheap ss' = [] ∨ length (s_eheap ss') < length (s_eheap ss)" and c3: "s_ntouched ss' = 0"
        "nat (s_bwd_assigns ss') = length (trail (sb ss'))" using eq e by auto
      show ?thesis using se nv e h c3 m by (auto simp: elim_meas_def emc_def)
    qed
  qed
qed

text ‹Outcomes of one round from the state ‹ss›.›
definition er_post :: "64 word ⇒ formula ⇒ MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒
                       (unit, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "er_post H F q s ss res t ⟷ sdisj q t ∧ ofr q {} s t ∧
     ((res = Result (sint SIMP_STEP_NEXT) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ einv H F ss' ∧ ok (sb ss') ∧ ekeep ss ss' ∧
           (emc ss ⟶ (elim_meas ss', elim_meas ss) ∈ elim_lex))) ∨
      (res = Result (sint SIMP_STEP_CLEANUP) ∧ otyk q s t ∧
        (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧
           ((ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F) ∨ (einv H F ss' ∧ ok (sb ss'))))) ∨
      (res = Result (sint SIMP_STEP_FAIL) ∧ otyk q s t ∧ (∃ss'. sr.simp_rep t q ss')) ∨
      (res = Result (sint SIMP_STEP_ERROR) ∧ otykD q s t ∧ Dead t (bp q)))"

lemma er_spec:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and ok: "ok (sb ss)"
  shows "simp_eliminate_round' q ∙ s ⦃er_post H F q s ss⦄"
  unfolding er_unfold
  apply runs_to_vcg
  apply (rule sr.simp_rep_valid[OF r])
  subgoal premises PA for d1 mp vs1
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 s"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
    note C = er_cell[OF al1 r sd]
    have r1: "sr.simp_rep ?S1 q ss" and sd1: "sdisj q ?S1" and rv1: "root_ptr_valid (heap_typing ?S1) mp"
      and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    note B = er_body_spec[OF EH BH ed r1 sd1 I ok rv1 cm]
    have X: "er_body q mp ∙ ?S1 ⦃λr u. (∀i<1. root_ptr_valid (heap_typing u) (mp +⇩p int i)) ∧
              er_post H F q s ss r (heap_w8.stack_ptr_release 1 mp u)⦄"
    proof (rule runs_to_weaken[OF B])
      fix res u assume P0: "er_fpost H F q ?S1 (gather_eff ss) res u ∧ ofr q (ptr_span mp) ?S1 u"
      have P: "er_fpost H F q ?S1 (gather_eff ss) res u" using P0 by blast
      have su: "sdisj q u" using P by (simp add: er_fpost_def)
      have oD: "otykD q ?S1 u" using P otyk_otykD by (auto simp: er_fpost_def)
      have rmp: "root_ptr_valid (heap_typing u) mp" by (rule C(2)[OF oD])
      let ?T = "heap_w8.stack_ptr_release 1 mp u"
      have sT0: "sdisj q ?T" by (rule C(3)[OF su oD])
      have ofT: "ofr q {} s ?T" by (rule C(8)[OF su oD]) (use P0 in simp)
      have sT: "sdisj q ?T ∧ ofr q {} s ?T" using sT0 ofT by blast
      note G = gather_eff_sel[of ss]
      obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
      have KG: "ekeep ss (gather_eff ss)" using G by (simp add: ekeep_def)
      have Q: "er_post H F q s ss res ?T"
        using P unfolding er_fpost_def
      proof (elim conjE disjE exE)
        fix ss' assume a: "res = Result (sint SIMP_STEP_NEXT)" "otyk q ?S1 u" "sr.simp_rep u q ss'" "einv H F ss'"
          "ok (sb ss')" "ekeep (gather_eff ss) ss'" "emeas (gather_eff ss) ss'"
        note c = C(4)[OF su a(2,3)]
        have k: "ekeep ss ss'" by (rule ekeep_trans[OF KG a(6)])
        show ?thesis unfolding er_post_def using sT a c k emeas_lt[OF k a(7)] by blast
      next
        fix ss' assume a: "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q ?S1 u" "sr.simp_rep u q ss'"
          "ekeep (gather_eff ss) ss'" "ebase H F ss'" "¬ ok (sb ss')" "¬ satisfiable F"
        note c = C(4)[OF su a(2,3)]
        show ?thesis unfolding er_post_def using sT a c ekeep_trans[OF KG a(4)] by blast
      next
        fix ss' assume a: "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q ?S1 u" "sr.simp_rep u q ss'"
          "ekeep (gather_eff ss) ss'" "einv H F ss'" "ok (sb ss')"
        note c = C(4)[OF su a(2,3)]
        show ?thesis unfolding er_post_def using sT a c ekeep_trans[OF KG a(4)] by blast
      next
        fix ss' assume a: "res = Result (sint SIMP_STEP_FAIL)" "otyk q ?S1 u" "sr.simp_rep u q ss'"
        note c = C(4)[OF su a(2,3)]
        show ?thesis unfolding er_post_def using sT a c by blast
      next
        assume a: "res = Result (sint SIMP_STEP_ERROR)" "otykD q ?S1 u" "Dead u (bp q)"
        note c = C(5)[OF su a(2,3)]
        show ?thesis unfolding er_post_def using sT a c by blast
      qed
      show "(∀i<1. root_ptr_valid (heap_typing u) (mp +⇩p int i)) ∧ er_post H F q s ss res ?T"
        using rmp Q by simp
    qed
    show ?thesis apply (simp only: One_nat_def) using X[unfolded One_nat_def] by simp
  qed
  done

end
