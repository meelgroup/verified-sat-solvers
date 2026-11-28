(* C-level specifications of the simplifier's basic and simplifier-local
   functions (c/minisat_simp.c; isabelle/SIMP_PLAN.md WP5a):
   simp_var, ms_simp_is_eliminated, ms_simp_update_elim_heap,
   ms_simp_set_frozen, ms_simp_smudge, ms_simp_clean_occ,
   ms_simp_clean_all_occ, simp_occ_remove.

   Specs are stated over the concrete representation sr.simp_rep
   (core/Simp_Reps_Inst.thy): pre sr.simp_rep s q ss, post sr.simp_rep t q ss'
   with the effect on the record sst; a failure is solver_fail on the base
   (failed := True, SDead), as in the C. *)
theory Simp_Basic
  imports Simp_Reps_Inst Elim_Heap "MiniSat_AC2.Arena" "MiniSat_AC2.Assign" "../theories/Simp_Steps"
begin

declare simp_heap_base[simp]

lemma ded_simp_maps[simp]:
  "dedicated_heap_MsSimpSolver_C (heap_MsSolver_C_map p0 g0 h) = dedicated_heap_MsSimpSolver_C h"
  "dedicated_heap_MsSimpSolver_C (heap_MsOccurrence_C_map p1 g1 h) = dedicated_heap_MsSimpSolver_C h"
  "dedicated_heap_MsSimpSolver_C (heap_MsOccurrenceVec_C_map p2 g2 h) = dedicated_heap_MsSimpSolver_C h"
  "dedicated_heap_MsSimpSolver_C (heap_MsHeap_C_map p3 g3 h) = dedicated_heap_MsSimpSolver_C h"
  "dedicated_heap_MsSimpSolver_C (heap_MsArena_C_map p4 g4 h) = dedicated_heap_MsSimpSolver_C h"
  by (simp_all add: heap_MsSolver_C_map_def heap_MsOccurrence_C_map_def heap_MsOccurrenceVec_C_map_def
       heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def heap_MsHeap_C_map_def heap_MsClause_C_map_def
       heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def)

lemma base_arena_ptr: "PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']) = sar (bp q)"
  by (simp add: field_lvalue_def)

section ‹Steps of the whole simplifier›

text ‹A simplifier step: everything outside the footprint and the fresh
  blocks ‹B› is unchanged; the new footprint lies in the old one and ‹B›.›
definition simp_step :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "simp_step q s t ≡ ∃B. sfresh s (sr.ssfp s q) B ∧ lframe (sr.ssfp s q ∪ B) s t ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"

lemma simp_step_refl[simp]: "simp_step q s s"
  unfolding simp_step_def by (rule exI[of _ "{}"]) (simp add: lframe_refl)

lemma simp_stepI: "lframe A s t ⟹ A ⊆ sr.ssfp s q ⟹ sr.ssfp t q ⊆ sr.ssfp s q ⟹ simp_step q s t"
  unfolding simp_step_def by (rule exI[of _ "{}"]) (auto intro: lframe_mono)

lemma simp_step_trans:
  assumes 1: "simp_step q s t" and 2: "simp_step q t u"
  shows "simp_step q s u"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: simp_step_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q) B2" "lframe (sr.ssfp t q ∪ B2) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ B2"
    using 2 by (auto simp: simp_step_def)
  have fr: "lframe (sr.ssfp s q ∪ (B1 ∪ B2)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sr.ssfp s q) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sr.ssfp s q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sr.ssfp t q" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding simp_step_def using fr sf b2(3) b1(3) by blast
qed

section ‹‹solver_fail› on the embedded base›

lemma (in simp_reps) bp_sofp_disj: "simp_rep s q ss ⟹ ptr_span (bp q) ∩ sofp s q = {}"
  using simp_rep_SOWN[of s q ss] bp_span_sub[of q] unfolding SOWN_def sofp_def by blast

lemma solver_fail'_simp:
  assumes r: "sr.simp_rep s q ss"
  shows "solver_fail' (bp q) ∙ s ⦃λr t. r = Result 0 ∧ sr.simp_rep t q (ss⦇sb := (sb ss)⦇failed := True⦈⦈) ∧
                                       sr.ssfp t q = sr.ssfp s q ∧ sr.SDead t q ∧ lframe (ptr_span (bp q)) s t⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  let ?t = "heap_MsSolver_C_map (bp q) (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C s (bp q))) s"
  have eq: "?t = dedicated_heap_MsSolver_C_update
                   (upd_fun (bp q) (λold. merge_addressable_fields old (failed_C_update (λ_. 1) (heap_MsSolver_C s (bp q))))) s"
    by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span (bp q)) s ?t"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of "bp q"] in blast)
  note w = solver_rep_failed_write[OF rb]
  have sd: "ssded q s ?t" by (simp add: ssded_def)
  have k: "sr.simp_rep ?t q (ss⦇sb := (sb ss)⦇failed := True⦈⦈) ∧ sr.sofp ?t q = sr.sofp s q"
  proof (rule sr.simp_rep_keep[OF r fr _ conjunct1[OF w] _ sd])
    show "ptr_span (bp q) ∩ sr.sofp s q = {}" by (rule sr.bp_sofp_disj[OF r])
    show "sfp ?t (bp q) ∩ sr.sofp s q = {}" using w sr.simp_rep_sofp_sfp[OF r] by auto
    show "coll_hook (hooks ((sb ss)⦇failed := True⦈)) ≠ 0 ⟶ coll_ctx (hooks ((sb ss)⦇failed := True⦈)) = ptr_val q"
      using sr.simp_rep_ctx[OF r] by simp
  qed
  have so: "sr.ssfp ?t q = sr.ssfp s q" using k w by (simp add: sr.ssfp_def)
  show ?thesis
    unfolding solver_fail'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rb] k so fr by (auto intro: sr.SDeadI)
qed

abbreviation sfail :: "sst ⇒ sst" where
  "sfail ss ≡ ss⦇sb := (sb ss)⦇failed := True⦈⦈"

text ‹The failure outcome of a simplifier function: the base is failed,
  nothing else changes, the struct is release-only.›
definition sfailed :: "MsSimpSolver_C ptr ⇒ sst ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sfailed q ss s t ≡ sr.simp_rep t q (sfail ss) ∧ sr.ssfp t q = sr.ssfp s q ∧ sr.SDead t q ∧ simp_step q s t"

lemma solver_fail'_sfailed:
  "sr.simp_rep s q ss ⟹ solver_fail' (bp q) ∙ s ⦃λr t. r = Result 0 ∧ sfailed q ss s t⦄"
  unfolding sfailed_def
  apply (rule runs_to_weaken[OF solver_fail'_simp], assumption)
  using bp_span_sub[of q] sr.span_ssfp[of q] by (blast intro: simp_stepI)

lemma solver_fail'_sfailed_vcg:
  "sr.simp_rep s q ss ⟹ (⋀t. sfailed q ss s t ⟹ Q (Result 0) t) ⟹ solver_fail' (bp q) ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF solver_fail'_sfailed]) auto

section ‹‹simp_var››

text ‹A variable index the simplifier accepts (C lines 7-16).›
definition svar_ok :: "sst ⇒ int ⇒ bool" where
  "svar_ok ss v ⟷ ¬ failed (sb ss) ∧ 0 ≤ v ∧ nat v < nv (sb ss) ∧
                  nat v < length (s_frozen ss) ∧ nat v < length (s_elim ss)"

lemma simp_rep_failed:
  "sr.simp_rep s q ss ⟹ (failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = failed (sb ss)"
  using solver_rep_scalars_heap[OF sr.simp_rep_base] by (simp add: scalars_fields_def)

lemma simp_rep_assigns_len:
  "sr.simp_rep s q ss ⟹ unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp (bp q) IAssigns))) = nv (sb ss)"
  using int.rep_len[OF solver_rep_ivec_rep[OF sr.simp_rep_base, THEN conjunct1], of s q ss IAssigns]
        solver_rep_nv[OF sr.simp_rep_base, of s q ss] by simp

lemma simp_rep_sivec_len:
  "sr.simp_rep s q ss ⟹ unat (MsIntVec_C.size_C (heap_MsIntVec_C s (sivp q f))) = length (siget f ss)"
  using int.rep_len[OF irep_rep[OF sr.simp_rep_ivec]] by simp

lemma size_le_scast_s:
  "0 ≤ k ⟹ k < 2^31 ⟹ ((n::64 word) ≤ SCAST(32 signed → 64) (word_of_int k)) ⟷ unat n ≤ nat k"
  by (simp add: scast_wi word_le_nat_alt wi64_unat)

lemma simp_var'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
  shows "simp_var' q v ∙ s ⦃λr t. if svar_ok ss v then r = Result 1 ∧ t = s
                                    else r = Result 0 ∧ sfailed q ss s t⦄"
proof -
  note fl = simp_rep_failed[OF r] and la = simp_rep_assigns_len[OF r]
  note lf = simp_rep_sivec_len[OF r, of SFrozen] and le = simp_rep_sivec_len[OF r, of SElim]
  show ?thesis
    unfolding simp_var'_def
    supply solver_fail'_sfailed_vcg[OF r, runs_to_vcg]
    apply runs_to_vcg
    using sr.simp_rep_valid[OF r] fl la lf le vb
    by (auto simp: svar_ok_def size_le_scast_s)
qed

lemma simp_var'_vcg:
  "sr.simp_rep s q ss ⟹ v < 2^31 ⟹ (svar_ok ss v ⟹ Q (Result 1) s) ⟹
   (⋀t. ¬ svar_ok ss v ⟹ sfailed q ss s t ⟹ Q (Result 0) t) ⟹ simp_var' q v ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF simp_var'_spec]) (auto split: if_splits)

section ‹Cells of integer vectors›

lemma irep_cell:
  assumes ir: "irep s w xs" and k: "0 ≤ k" "nat k < length xs"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s w) +⇩p k)"
  shows "IS_VALID(32 word) s c ∧ heap_w32 s c = word_of_int (xs ! nat k) ∧
         (heap_w32 s c = 0 ⟷ xs ! nat k = 0)"
proof -
  note r = irep_rep[OF ir]
  have ck: "nat k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s w))" using int.rep_cap[OF r] k by simp
  have v: "IS_VALID(32 word) s c" using int.rep_cell_valid[OF r ck] k by (simp add: c_def)
  have e: "heap_w32 s c = word_of_int (xs ! nat k)" using int.rep_cell_val[OF r, of "nat k"] k by (simp add: c_def)
  have "sint (word_of_int (xs ! nat k) :: 32 word) = xs ! nat k"
    by (rule irange_sint[OF conjunct2[OF ir[unfolded irep_def]] k(2)])
  then have "(word_of_int (xs ! nat k) :: 32 word) = 0 ⟷ xs ! nat k = 0" by force
  then show ?thesis using v e by simp
qed

lemma simp_rep_scell:
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (siget f ss)"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q f)) +⇩p k)"
  shows "IS_VALID(32 word) s c ∧ heap_w32 s c = word_of_int (siget f ss ! nat k) ∧
         (heap_w32 s c = 0 ⟷ siget f ss ! nat k = 0)"
  unfolding c_def by (rule irep_cell[OF sr.simp_rep_ivec[OF r] k])

lemma simp_rep_scell_valid:
  "sr.simp_rep s q ss ⟹ 0 ≤ k ⟹ nat k < length (siget f ss) ⟹
   IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q f)) +⇩p k))"
  using simp_rep_scell by blast

lemma simp_rep_scell_zero:
  "sr.simp_rep s q ss ⟹ 0 ≤ k ⟹ nat k < length (siget f ss) ⟹
   (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q f)) +⇩p k)) = 0) =
   (siget f ss ! nat k = 0)"
  using simp_rep_scell by blast

lemma lframe_heap_w8_upd0':
  "(⋀p. p ≠ v ⟹ f (heap_w8 s) p = heap_w8 s p) ⟹ lframe (ptr_span v) s (heap_w8_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

section ‹‹ms_simp_is_eliminated››

lemma ms_simp_is_eliminated'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and ov: "IS_VALID(8 word) s out" and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_is_eliminated' q v out ∙ s ⦃λr t.
           if svar_ok ss v
           then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe (ptr_span out) s t ∧
                heap_w8 t out = (if s_elim ss ! nat v ≠ 0 then 1 else 0)
           else r = Result 0 ∧ sfailed q ss s t⦄"
proof -
  have W: "sr.simp_rep (heap_w8_update (λh. h(out := b)) s) q ss ∧
           sr.ssfp (heap_w8_update (λh. h(out := b)) s) q = sr.ssfp s q ∧
           lframe (ptr_span out) s (heap_w8_update (λh. h(out := b)) s)" for b
  proof -
    have fr: "lframe (ptr_span out) s (heap_w8_update (λh. h(out := b)) s)" by (rule lframe_heap_w8_upd0') simp
    then show ?thesis using sr.simp_rep_frame[OF r fr od] by simp
  qed
  note C = simp_rep_scell_valid[OF r, of v SElim, simplified] simp_rep_scell_zero[OF r, of v SElim, simplified]
  note W' = W[simplified]
  show ?thesis
    unfolding ms_simp_is_eliminated'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all add: W' ov sr.simp_rep_valid[OF r] C svar_ok_def)
    done
qed

section ‹A step confined to one simplifier component›

context simp_reps
begin

lemma scfp_other_disj:
  assumes r: "simp_rep s q ss" and ne: "c' ≠ c"
  shows "scfp s q c' ∩ scfp s q c = {}"
proof -
  have o: "scblk s q c'' ∩ ptr_span q = {}" for c'' using simp_rep_SOWN[OF r] by (simp add: SOWN_def)
  have p: "scblk s q c' ∩ scblk s q c = {}" using simp_rep_SOWN[OF r] ne by (simp add: SOWN_def)
  have "sfspan q c' ∩ sfspan q c = {}" by (rule sfspan_disj[OF ne])
  then show ?thesis using screp_split[OF simp_rep_screp[OF r, of c']] screp_split[OF simp_rep_screp[OF r, of c]]
      o[of c] o[of c'] p sfspan_sub[of q c] sfspan_sub[of q c'] by blast
qed

lemma simp_rep_comp_step:
  assumes r: "simp_rep s q ss"
    and fr: "lframe (scfp s q c ∪ B ∪ X) s t" and fresh: "sfresh s (scfp s q c) B"
    and dX: "X ∩ ssfp s q = {}"
    and new: "screp t q c ss'" and nfp: "scfp t q c ⊆ scfp s q c ∪ B"
    and oth: "⋀c' u. c' ≠ c ⟹ screp u q c' ss' = screp u q c' ss"
    and b: "sb ss' = sb ss" and tu: "s_tmpunit ss' = s_tmpunit ss"
    and sc: "⋀x. simp_scalars x ss' = simp_scalars x ss"
    and sd: "ssded q s t"
    and hf: "c = SEh ⟹ hfields t (seh q) = hfields s (seh q)"
  shows "simp_rep t q ss' ∧ ssfp t q ⊆ ssfp s q ∪ B"
proof -
  let ?A = "scfp s q c ∪ B ∪ X"
  let ?R = "ssfp s q - scfp s q c"
  note rb = simp_rep_base[OF r]
  have ty: "∀x∈?R. fst (heap_typing s x)" using simp_rep_typed[OF r] by blast
  have st: "?R ∩ stack_free (heap_typing s) = {}" using simp_rep_stack_disj[OF r] by blast
  have dB: "(scfp s q c ∪ B) ∩ ?R = {}" by (rule frame_sfresh_disj[OF fresh _ ty st]) blast
  have dR: "?A ∩ ?R = {}" using dB dX by blast
  have osq: "scblk s q c'' ∩ ptr_span q = {}" for c'' using simp_rep_SOWN[OF r] by (simp add: SOWN_def)
  have cs: "scfp s q c = sfspan q c ∪ scblk s q c" by (rule screp_split[OF simp_rep_screp[OF r]])
  ― ‹the base›
  have sfpR: "sfp s (bp q) ⊆ ?R" using scfp_sofp[OF r, of c] simp_rep_sofp_sfp[OF r] sfp_ssfp[of s q] by blast
  have dAb: "?A ∩ sfp s (bp q) = {}" using dR sfpR by blast
  note bf = solver_rep_frame[OF rb fr dAb]
  ― ‹the other components›
  have oR: "c' ≠ c ⟹ scfp s q c' ⊆ ?R" for c'
    using scfp_other_disj[OF r] scfp_sofp[OF r, of c'] sofp_ssfp[of s q] by blast
  have of: "c' ≠ c ⟹ screp t q c' ss ∧ scfp t q c' = scfp s q c'" for c'
    by (rule screp_frame[OF simp_rep_screp[OF r] fr]) (use dR oR in blast)
  have ob: "c' ≠ c ⟹ scblk t q c' = scblk s q c'" for c' using of by (simp add: scblk_def)
  ― ‹fields of the struct outside the component›
  have qR: "ptr_span q - sfspan q c ⊆ ?R" using span_ssfp[of q s] cs osq[of c] by blast
  have Bq: "B ∩ ptr_span q ⊆ sfspan q c" using dB qR by blast
  have stuR: "ptr_span (stu q) ⊆ ptr_span q - sfspan q c" using stu_span_sub[of q] sfspan_stu_disj[of q c] by blast
  have stu_d: "ptr_span (stu q) ∩ ?A = {}" using stuR qR dR by blast
  have nsub: "¬ ptr_span q ⊆ ?A"
  proof
    assume "ptr_span q ⊆ ?A"
    then have "ptr_span (stu q) ⊆ ?A" using stu_span_sub[of q] by blast
    then show False using stu_d ptr_span_self[of "stu q"] by blast
  qed
  have v: "IS_VALID(MsSimpSolver_C) t q"
    by (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] nsub simp_rep_valid[OF r]])
  have hft: "hfields t (seh q) = hfields s (seh q)"
  proof (cases "c = SEh")
    case True then show ?thesis by (rule hf)
  next
    case False
    have "ptr_span (seh q) ⊆ ptr_span q - sfspan q c"
      using sfspan_sub[of q SEh] sfspan_disj[of SEh c q] False by auto
    then have "ptr_span (seh q) ∩ ?A = {}" using qR dR by blast
    then show ?thesis by (rule hfields_frame[OF fr])
  qed
  ― ‹the new block of the component›
  have nb: "scblk t q c ⊆ scblk s q c ∪ (B - sfspan q c)" unfolding scblk_def using nfp cs by blast
  have own_b: "cblk t (bp q) c'' ∩ ptr_span q = {}" for c''
  proof -
    have "cblk t (bp q) c'' ∩ ptr_span (bp q) = {}" by (rule OWN_cblk_span[OF solver_rep_OWN[OF conjunct1[OF bf]]])
    moreover have "cblk t (bp q) c'' ∩ (ptr_span q - ptr_span (bp q)) = {}"
      using bf cblk_sfp[of t "bp q" c''] simp_rep_sofp_sfp[OF r] by (auto simp: sofp_def)
    ultimately show ?thesis by blast
  qed
  have own: "SOWN t q"
    unfolding SOWN_def
  proof (intro conjI allI impI)
    show "scblk t q c' ∩ ptr_span q = {}" for c'
    proof (cases "c' = c")
      case True then show ?thesis using nb osq[of c] Bq by blast
    next
      case False then show ?thesis using ob osq by simp
    qed
    show "scblk t q c1 ∩ scblk t q c2 = {}" if ne: "c1 ≠ c2" for c1 c2
    proof -
      have gen: "scblk t q c ∩ scblk t q c' = {}" if "c' ≠ c" for c'
      proof -
        have "scblk s q c' ⊆ ?R" using oR[OF that] screp_split[OF simp_rep_screp[OF r, of c']] by blast
        moreover have "scblk s q c ∩ scblk s q c' = {}" using simp_rep_SOWN[OF r] that by (simp add: SOWN_def)
        ultimately show ?thesis using nb ob[OF that] dB by blast
      qed
      show ?thesis
      proof (cases "c1 = c")
        case True then show ?thesis using gen ne by simp
      next
        case F1: False
        show ?thesis
        proof (cases "c2 = c")
          case True then show ?thesis using gen[OF F1] by blast
        next
          case False then show ?thesis using ob F1 simp_rep_SOWN[OF r] ne by (simp add: SOWN_def)
        qed
      qed
    qed
    show "scblk t q c' ∩ sfp t (bp q) = {}" for c'
    proof (cases "c' = c")
      case True
      have "scblk s q c ∩ sfp s (bp q) = {}" using simp_rep_SOWN[OF r] by (simp add: SOWN_def)
      then show ?thesis using True nb bf sfpR dB by blast
    next
      case False then show ?thesis using ob bf simp_rep_SOWN[OF r] by (simp add: SOWN_def)
    qed
    show "cblk t (bp q) c' ∩ ptr_span q = {}" for c' by (rule own_b)
  qed
  have rt: "simp_rep t q ss'"
    unfolding simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" by (rule v)
    show "solver_rep t (bp q) (sb ss')" using bf b by simp
    show "screp t q c' ss'" for c'
      using new of[of c'] oth[of c' t] by (cases "c' = c") simp_all
    show "SOWN t q" by (rule own)
    show "heap_w32 t (stu q) = s_tmpunit ss'" using simp_rep_tmpunit[OF r] heap_w32_frame[OF fr stu_d] tu by simp
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss'"
      using simp_rep_scalars[OF r] sd sc by (simp add: ssded_def)
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using simp_rep_hfields[OF r] hft by simp
    show "coll_hook (hooks (sb ss')) ≠ 0 ⟶ coll_ctx (hooks (sb ss')) = ptr_val q"
      using simp_rep_ctx[OF r] b by simp
  qed
  have "ssfp t q ⊆ ssfp s q ∪ B"
  proof -
    have "scblk t q c' ⊆ ssfp s q ∪ B" for c'
    proof (cases "c' = c")
      case True then show ?thesis using nb scblk_sofp[of s q c] sofp_ssfp[of s q] by blast
    next
      case False then show ?thesis using ob scblk_sofp[of s q c'] sofp_ssfp[of s q] by simp blast
    qed
    then show ?thesis using bf by (auto simp: ssfp_def sofp_def)
  qed
  then show ?thesis using rt by simp
qed
end

lemma comp_simp_step:
  assumes r: "sr.simp_rep s q ss" and fr: "lframe (sr.scfp s q c ∪ B) s t" and f: "sfresh s (sr.scfp s q c) B"
    and sub: "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  shows "simp_step q s t"
proof -
  have c: "sr.scfp s q c ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r] sr.sofp_ssfp by blast
  have "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF f c order_refl])
  moreover have "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF fr]) (use c in blast)
  ultimately show ?thesis unfolding simp_step_def using sub by blast
qed

section ‹The elimination heap›

lemma simp_rep_ecmp_ok:
  assumes r: "sr.simp_rep s q ss" and ed: "elim_fn_distinct"
    and n: "n < 2^31" "2 * n ≤ length (s_nocc ss)"
  shows "ecmp_ok s (seh q) n"
proof (rule ecmp_okI[OF ed sr.simp_rep_hfields[OF r] sr.simp_rep_valid[OF r] n(1) _ n(2)])
  show "irep s (enocc q) (s_nocc ss)" using sr.simp_rep_ivec[OF r, of SNocc] by simp
  show "int.fp s (enocc q) ∩ heap_fp s (seh q) = {}"
    using sr.scfp_other_disj[OF r, of "SV SNocc" SEh] by simp
qed

lemma siget_upd[simp]:
  "siget f (ss⦇s_eheap := a, s_eix := b⦈) = siget f ss"
  "siget f (ss⦇s_eix := b⦈) = siget f ss"
  "siget f (ss⦇s_eheap := a⦈) = siget f ss"
  "siget f (ss⦇s_occ := oc⦈) = siget f ss"
  "siget f (ss⦇s_ecl := e⦈) = siget f ss"
  "siget f (ss⦇s_queue := qu⦈) = siget f ss"
  by (cases f; simp)+

text ‹A change of the elimination heap alone, lifted to the simplifier.›
lemma simp_rep_eheap_step:
  assumes r: "sr.simp_rep s q ss"
    and new: "heap_rep t (seh q) (HS', IX')" and fr: "lframe (heap_fp s (seh q) ∪ B) s t"
    and f: "sfresh s (heap_fp s (seh q)) B" and nfp: "heap_fp t (seh q) ⊆ heap_fp s (seh q) ∪ B"
    and hf: "hfields t (seh q) = hfields s (seh q)" and sdt: "ssded q s t"
  shows "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ simp_step q s t"
proof -
  have k: "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  proof (rule sr.simp_rep_comp_step[where c=SEh and X="{}", OF r _ _ _ _ _ _ _ _ _ sdt])
    show "lframe (sr.scfp s q SEh ∪ B ∪ {}) s t" using fr by simp
    show "sfresh s (sr.scfp s q SEh) B" using f by simp
    show "sr.screp t q SEh (ss⦇s_eheap := HS', s_eix := IX'⦈)" using new by simp
    show "sr.scfp t q SEh ⊆ sr.scfp s q SEh ∪ B" using nfp by simp
    show "sr.screp u q c' (ss⦇s_eheap := HS', s_eix := IX'⦈) = sr.screp u q c' ss" if "c' ≠ SEh" for c' u
      using that by (cases c') (simp_all add: siget_upd)
    show "simp_scalars x (ss⦇s_eheap := HS', s_eix := IX'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed (use hf in simp_all)
  then show ?thesis using comp_simp_step[OF r, where c=SEh and B=B and t=t] fr f by simp
qed

text ‹‹ms_heap_update› on the elimination heap, lifted to the simplifier.
  The simplifier scalars must survive the call (‹sd›): this is the
  ‹ssded› fact for ‹ms_heap_update'› (open item; Simp_Ssded supplies such
  facts as ‹_sk› lemmas).›
lemma ms_heap_update'_simp:
  assumes r: "sr.simp_rep s q ss" and kr: "key < 2^31" and ed: "elim_fn_distinct"
    and n: "n < 2^31" "2 * n ≤ length (s_nocc ss)" "length (s_eix ss) ≤ n" "key < int n"
    and sd: "ms_heap_update' (seh q) key ∙ s ?⦃λ_ t. ssded q s t⦄"
  shows "ms_heap_update' (seh q) key ∙ s ⦃λr t. simp_step q s t ∧ (∃HS' IX'.
           sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧
           length (s_eix ss) ≤ length IX' ∧ length IX' ≤ max (length (s_eix ss)) (nat key + 1) ∧
           (r = Result 1 ⟶ mset HS' = mset (s_eheap ss) + (if key ∈ set (s_eheap ss) then {#} else {#key#})) ∧
           (r ≠ Result 1 ⟶ r = Result 0 ∧ HS' = s_eheap ss))⦄"
proof -
  let ?HS = "s_eheap ss" and ?IX = "s_eix ss"
  note hr = sr.simp_rep_eheap[OF r]
  note cmp = simp_rep_ecmp_ok[OF r ed n(1,2)]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF sd elim.ms_heap_update'_spec_c[OF hr kr cmp n(3,4)]]])
    apply (elim conjE)
    subgoal premises p for r t
    proof (cases "key ∈ set ?HS")
      case True
      then have P: "r = Result 1" "heap_moved s (seh q) ?HS ?IX t" using p(2) by simp_all
      then obtain HS' IX' f where m: "heap_rep t (seh q) (HS', IX')" "mset HS' = mset ?HS" "length IX' = length ?IX"
          "t = heap_w32_update f s" "lframe (int.blk s (hh (seh q)) ∪ int.blk s (hi (seh q))) s t"
        unfolding heap_moved_def by blast
      have fp: "heap_fp t (seh q) = heap_fp s (seh q)" using m(4) by (simp add: heap_fp_def int.blk_def)
      have fr: "lframe (heap_fp s (seh q) ∪ {}) s t"
        by (rule lframe_mono[OF m(5)]) (auto simp: heap_fp_def)
      have "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ simp_step q s t"
        by (rule simp_rep_eheap_step[OF r m(1) fr]) (use fp m(4) p(1) in ‹simp_all add: hfields_def›)
      then show ?thesis using m P True
        by (intro conjI exI[of _ HS'] exI[of _ IX']) simp_all
    next
      case False
      show ?thesis
      proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ 2147483646 ≤ length ?HS ∨ fst (hfields s (seh q)) = NULL")
        case True
        then have "r = Result 0" "t = s" using p(2) False by simp_all
        then show ?thesis using r
          by (intro conjI exI[of _ ?HS] exI[of _ ?IX]) simp_all
      next
        case nf: False
        then have Q: "hfields t (seh q) = hfields s (seh q)" "lframe (heap_fp s (seh q) ∪ heap_fp t (seh q)) s t"
            "fresh_in s (heap_fp s (seh q)) (heap_fp t (seh q))"
            "(r = Result 1 ∧ (∃HS' IX'. heap_rep t (seh q) (HS', IX') ∧ mset HS' = mset ?HS + {#key#} ∧
                                      length IX' = max (length ?IX) (nat key + 1))) ∨
             (r = Result 0 ∧ (∃IX'. heap_rep t (seh q) (?HS, IX') ∧ length ?IX ≤ length IX' ∧
                                  length IX' ≤ max (length ?IX) (nat key + 1)))"
          using p(2) False by (simp_all only: if_False if_not_P not_False_eq_True)
        have st: "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ simp_step q s t"
          if "heap_rep t (seh q) (HS', IX')" for HS' IX'
          by (rule simp_rep_eheap_step[OF r that Q(2) fresh_in_sfresh[OF Q(3)] _ Q(1) p(1)]) simp
        from Q(4) show ?thesis
        proof (elim disjE conjE exE)
          fix HS' IX' assume a: "r = Result 1" "heap_rep t (seh q) (HS', IX')" "mset HS' = mset ?HS + {#key#}"
            "length IX' = max (length ?IX) (nat key + 1)"
          show ?thesis
            apply (rule conjI[OF conjunct2[OF st[OF a(2)]]])
            apply (rule exI[of _ HS'], rule exI[of _ IX'])
            using st[OF a(2)] a False by simp
        next
          fix IX' assume a: "r = Result 0" "heap_rep t (seh q) (?HS, IX')" "length ?IX ≤ length IX'"
            "length IX' ≤ max (length ?IX) (nat key + 1)"
          show ?thesis
            apply (rule conjI[OF conjunct2[OF st[OF a(2)]]])
            apply (rule exI[of _ ?HS], rule exI[of _ IX'])
            using st[OF a(2)] a by simp
        qed
      qed
    qed
    done
qed

end
