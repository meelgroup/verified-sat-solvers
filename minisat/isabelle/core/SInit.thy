(* Total specification of ms_simp_init (c/minisat_simp.c, lines 36-59).

   ms_simp_init(q) initialises the embedded base (ms_solver_init), the
   simplifier containers, the scalars, the base configuration
   (extra_clause_field, remove_satisfied, collect hook/context), the
   subsumption queue and the private dummy unit bwdsub_tmpunit (a one-literal
   original clause [lit_Undef] allocated in the arena from a stack-local
   MsIntVec).  The input is any root object q whose span avoids the
   allocator's blocks (sdisj); nothing of its previous contents is read.

   Result:
     1  sr.simp_rep t q (ssi q) and simp_wf_occ for the empty formula, with
        R = Z = {}, X = {s_tmpunit} and hook H = ptr_val simp_collect_hook;
     0  allocation failure (queue or dummy unit): sr.SDead t q, the
        release-only state (never SAT/UNSAT).

   Proof layout: the component phase is tracked by sini (cf. Lifecycle.ini):
   every initialised component has its own field span as footprint; the
   twenty field writes collapse into one struct write, decomposed into a
   dedicated update of the simplifier struct, a scalar write of the base and
   an arena struct write (xfield); after the queue all of simp_rep holds and
   the dummy-unit block is a simplifier-level step. *)
theory SInit
  imports SInput "MiniSat_AC2.Heap_Build"
begin

section ‹The initial state›

text ‹The base after the configuration writes (before the dummy unit).›
definition csw :: "MsSimpSolver_C ptr ⇒ cst" where
  "csw q = cs_init⦇ar := empty_arena True, cfg := (cfg cs_init)⦇remove_satisfied := False⦈,
                   hooks := (hooks cs_init)⦇coll_hook := ptr_val core.simp_collect_hook, coll_ctx := ptr_val q⦈⦈"

text ‹The literal of the dummy unit: ‹MS_LIT_UNDEF.x = -2›.›
definition csi :: "MsSimpSolver_C ptr ⇒ cst" where
  "csi q = (csw q)⦇ar := aalloc (empty_arena True) [-2] False⦈"

definition ssi :: "MsSimpSolver_C ptr ⇒ sst" where
  "ssi q = ⦇sb = csi q, s_frozen = [], s_elim = [], s_touched = [], s_nocc = [], s_dirty_occ = [],
            s_occ = [], s_ecl = [], s_queue = [], s_eheap = [], s_eix = [], s_tmpunit = 0,
            s_elimorder = 1, s_bwd_assigns = 0, s_ntouched = 0, s_grow = 0, s_clause_lim = 20,
            s_subsumption_lim = 1000, s_merges = 0, s_asymm_lits = 0, s_elim_vars = 0,
            s_garbage_frac = 0x3FE0000000000000, s_use_simp = True, s_use_asymm = False,
            s_use_rcheck = False, s_use_elim = True⦈"

text ‹The state after the field writes, before the queue and the dummy unit.›
definition ssw :: "MsSimpSolver_C ptr ⇒ sst" where
  "ssw q = (ssi q)⦇sb := csw q, s_tmpunit := 0xFFFFFFFF⦈"

lemma ssi_simps[simp]:
  "siget f (ssi q) = []" "s_occ (ssi q) = []" "s_ecl (ssi q) = []" "s_queue (ssi q) = []"
  "s_eheap (ssi q) = []" "s_eix (ssi q) = []" "sb (ssi q) = csi q" "s_tmpunit (ssi q) = 0"
  "siget f (ssw q) = []" "s_occ (ssw q) = []" "s_ecl (ssw q) = []" "s_queue (ssw q) = []"
  "s_eheap (ssw q) = []" "s_eix (ssw q) = []" "sb (ssw q) = csw q" "s_tmpunit (ssw q) = 0xFFFFFFFF"
  by (cases f; simp add: ssi_def ssw_def)+

section ‹The component phase›

lemma stu_nsub: "ptr_span (stu q) ∩ A = {} ⟹ ¬ ptr_span q ⊆ A"
  using stu_span_sub[of q] ptr_span_self[of "stu q"] by blast

definition sini :: "MsSimpSolver_C ptr ⇒ scomp set ⇒ lifted_globals ⇒ bool" where
  "sini q D s ≡ IS_VALID(MsSimpSolver_C) s q ∧ solver_rep s (bp q) cs_init ∧ sfp s (bp q) = ptr_span (bp q) ∧
     (∀c∈D. sr.screp s q c (ssi q) ∧ sr.scfp s q c = sfspan q c) ∧
     (SEh ∈ D ⟶ hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q))"

lemma sini_start:
  assumes v: "IS_VALID(MsSimpSolver_C) s q"
    and P: "solver_rep t (bp q) cs_init ∧ sfp t (bp q) = ptr_span (bp q) ∧ lframe (ptr_span (bp q)) s t"
  shows "sini q {} t"
proof -
  have "IS_VALID(MsSimpSolver_C) t q"
    by (rule ptr_valid_frame_notin[OF lframe_typing[of "ptr_span (bp q)" s t] stu_nsub v])
       (use P stu_bp_disj[of q] in ‹auto simp: Int_commute›)
  then show ?thesis using P by (simp add: sini_def)
qed

lemma sini_step:
  assumes I: "sini q D s" and fr: "lframe (sfspan q c) s t"
    and r: "sr.screp t q c (ssi q)" and f: "sr.scfp t q c = sfspan q c"
    and h: "c = SEh ⟹ hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
  shows "sini q (insert c D) t"
proof -
  have i: "IS_VALID(MsSimpSolver_C) s q" "solver_rep s (bp q) cs_init" "sfp s (bp q) = ptr_span (bp q)"
    "⋀c'. c' ∈ D ⟹ sr.screp s q c' (ssi q) ∧ sr.scfp s q c' = sfspan q c'"
    "SEh ∈ D ⟹ hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    using I by (auto simp: sini_def)
  have v: "IS_VALID(MsSimpSolver_C) t q"
    by (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] stu_nsub i(1)])
       (use sfspan_stu_disj[of q c] in ‹auto simp: Int_commute›)
  have bf: "solver_rep t (bp q) cs_init ∧ sfp t (bp q) = sfp s (bp q)"
    by (rule solver_rep_frame[OF i(2) fr]) (use i(3) sfspan_bp_disj[of q c] in simp)
  have oth: "sr.screp t q c' (ssi q) ∧ sr.scfp t q c' = sfspan q c'" if c': "c' ∈ insert c D" for c'
  proof (cases "c' = c")
    case True then show ?thesis using r f by simp
  next
    case False
    then have "c' ∈ D" using c' by simp
    note x = i(4)[OF this]
    have "sfspan q c ∩ sr.scfp s q c' = {}" using x sfspan_disj[OF False, of q] by (auto simp: Int_commute)
    then show ?thesis using sr.screp_frame[OF conjunct1[OF x] fr] x by simp
  qed
  have hf: "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    if "SEh ∈ insert c D"
  proof (cases "c = SEh")
    case True then show ?thesis using h by simp
  next
    case False
    then have "SEh ∈ D" using that by simp
    moreover have "ptr_span (seh q) ∩ sfspan q c = {}" using sfspan_disj[of SEh c q] False by auto
    ultimately show ?thesis using i(5) sr.hfields_frame[OF fr] by simp
  qed
  show ?thesis unfolding sini_def using v bf i(3) oth hf by simp
qed

lemma sini_valid: "sini q D s ⟹ IS_VALID(MsSimpSolver_C) s q"
  by (simp add: sini_def)

lemma sini_ivec:
  assumes I: "sini q D s"
  shows "ms_vec_init' (sivp q f) ∙ s ⦃λr t. sini q (insert (SV f) D) t⦄"
  apply (rule runs_to_weaken[OF ms_vec_init'_spec[OF simp_sivp_valid[OF sini_valid[OF I]]]])
  apply (elim conjE)
  apply (rule sini_step[OF I, where c="SV f"])
  by (auto simp: irep_def irange_def int.fp_def)

lemma sini_occ:
  assumes I: "sini q D s"
  shows "ms_occurrence_vec_init' (socc q) ∙ s ⦃λr t. sini q (insert SOcc D) t⦄"
  apply (rule runs_to_weaken[OF ms_occurrence_vec_init'_spec[OF simp_socc_valid[OF sini_valid[OF I]]]])
  apply (elim conjE)
  apply (rule sini_step[OF I, where c=SOcc])
  by (auto simp: occ_rep_def occ_fp_def occv.fp_def dest: occv.rep_len)

lemma sini_ecl:
  assumes I: "sini q D s"
  shows "ms_cref_vec_init' (secl q) ∙ s ⦃λr t. sini q (insert SEcl D) t⦄"
  apply (rule runs_to_weaken[OF ms_cref_vec_init'_spec[OF simp_secl_valid[OF sini_valid[OF I]]]])
  apply (elim conjE)
  apply (rule sini_step[OF I, where c=SEcl])
  by (auto simp: cref.fp_def)

lemma sini_eh:
  assumes I: "sini q D s"
  shows "ms_heap_init' (seh q) core.simp_var_elim_order (PTR_COERCE(MsSimpSolver_C → unit) q) ∙ s
           ⦃λr t. sini q (insert SEh D) t⦄"
  apply (rule runs_to_weaken[OF ms_heap_init'_spec[OF simp_seh_valid[OF sini_valid[OF I]]]])
  apply (elim conjE)
  apply (rule sini_step[OF I, where c=SEh])
  by auto

lemmas sini_vcg =
  sini_ivec[where f=SFrozen, simplified, THEN runs_to_weaken]
  sini_ivec[where f=SElim, simplified, THEN runs_to_weaken]
  sini_ivec[where f=STouched, simplified, THEN runs_to_weaken]
  sini_ivec[where f=SNocc, simplified, THEN runs_to_weaken]
  sini_ivec[where f=SDirty, simplified, THEN runs_to_weaken]
  sini_occ[THEN runs_to_weaken] sini_ecl[THEN runs_to_weaken] sini_eh[THEN runs_to_weaken]

lemma sini_base:
  assumes v: "IS_VALID(MsSimpSolver_C) s q"
  shows "ms_solver_init' (bp q) ∙ s ⦃λr t. sini q {} t⦄"
  by (rule runs_to_weaken[OF ms_solver_init'_spec[OF simp_bp_valid[OF v]]]) (rule sini_start[OF v])

section ‹The field writes›

text ‹The twenty writes of ‹ms_simp_init› after the containers, collapsed
  into one struct write.›
definition swr :: "MsSimpSolver_C ptr ⇒ MsSimpSolver_C ⇒ MsSimpSolver_C" where
  "swr q x = base_C_update (collect_context_C_update (λa. PTR_COERCE(MsSimpSolver_C → unit) q))
      (base_C_update (collect_hook_C_update (λa. core.simp_collect_hook))
        (base_C_update (remove_satisfied_C_update (λa. 0))
          (base_C_update (arena_C_update (extra_clause_field_C_update (λa. 1)))
            (use_asymm_C_update (λ_. 0) (use_rcheck_C_update (λ_. 0)
              (use_simplification_C_update (λ_. 1) (use_elim_C_update (λ_. 1)
                (simp_garbage_frac_C_update (λ_. MsReal_C 0x3FE0000000000000)
                  (merges_C_update (λ_. 0) (asymm_lits_C_update (λ_. 0)
                    (eliminated_vars_C_update (λ_. 0) (subsumption_lim_C_update (λ_. 0x3E8)
                      (clause_lim_C_update (λ_. 0x14) (grow_C_update (λ_. 0)
                        (bwdsub_assigns_C_update (λ_. 0) (n_touched_C_update (λ_. 0)
                          (elimorder_C_update (λ_. 1)
                            (bwdsub_tmpunit_C_update (λ_. 0xFFFFFFFF) x))))))))))))))))))"

definition bg0 :: "MsSimpSolver_C ptr ⇒ MsSolver_C ⇒ MsSolver_C" where
  "bg0 q x = collect_context_C_update (λa. PTR_COERCE(MsSimpSolver_C → unit) q)
               (collect_hook_C_update (λa. core.simp_collect_hook) (remove_satisfied_C_update (λa. 0) x))"

abbreviation (input) xf1 :: "MsArena_C ⇒ MsArena_C" where
  "xf1 ≡ extra_clause_field_C_update (λa. 1)"

lemma arena_map_reads[simp]:
  "heap_MsHeap_C (heap_MsArena_C_map a f s) = heap_MsHeap_C s"
  "heap_MsWatchListVec_C (heap_MsArena_C_map a f s) = heap_MsWatchListVec_C s"
  "heap_MsRefQueue_C (heap_MsArena_C_map a f s) = heap_MsRefQueue_C s"
  "heap_MsOccurrenceVec_C (heap_MsArena_C_map a f s) = heap_MsOccurrenceVec_C s"
  "heap_MsIntVec_C (heap_MsArena_C_map a f s) = heap_MsIntVec_C s"
  "heap_MsCRefVec_C (heap_MsArena_C_map a f s) = heap_MsCRefVec_C s"
  "heap_MsRealVec_C (heap_MsArena_C_map a f s) = heap_MsRealVec_C s"
  "heap_MsReal_C (heap_MsArena_C_map a f s) = heap_MsReal_C s"
  "heap_w32 (heap_MsArena_C_map a f s) = heap_w32 s"
  "dedicated_heap_MsSolver_C (heap_MsArena_C_map a f s) = dedicated_heap_MsSolver_C s"
  "dedicated_heap_MsSimpSolver_C (heap_MsArena_C_map a f s) = dedicated_heap_MsSimpSolver_C s"
  "dedicated_heap_MsHeap_C (heap_MsArena_C_map a f s) = dedicated_heap_MsHeap_C s"
  by (simp_all add: heap_MsArena_C_map_def fun_eq_iff heap_MsHeap_C_def heap_MsWatchListVec_C_def
                    heap_MsRefQueue_C_def heap_MsOccurrenceVec_C_def)

lemma ded_solver_reads2[simp]:
  "heap_MsWatchListVec_C (dedicated_heap_MsSolver_C_update f s) = heap_MsWatchListVec_C s"
  "heap_MsArena_C (dedicated_heap_MsSolver_C_update f s) = heap_MsArena_C s"
  by (simp_all add: fun_eq_iff heap_MsWatchListVec_C_def heap_MsArena_C_def)

lemma solver_map_xf:
  assumes y: "heap_MsSolver_C s p = y"
  shows "heap_MsSolver_C_map p (λ_. arena_C_update xf1 y) s =
   heap_MsArena_C_map (sar p) (λ_. xf1 (arena_C y))
     (dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old (arena_C_update xf1 y))) s)"
  unfolding heap_MsSolver_C_map_def y[symmetric]
  by (simp add: upd_triv heap_MsHeap_C.write_same heap_MsWatchListVec_C.write_same)

text ‹The four groups of writes.›
definition g_tu :: "MsSimpSolver_C ⇒ MsSimpSolver_C" where
  "g_tu x = bwdsub_tmpunit_C_update (λ_. 0xFFFFFFFF) x"

definition g_sc :: "MsSimpSolver_C ⇒ MsSimpSolver_C" where
  "g_sc x = use_asymm_C_update (λ_. 0) (use_rcheck_C_update (λ_. 0)
              (use_simplification_C_update (λ_. 1) (use_elim_C_update (λ_. 1)
                (simp_garbage_frac_C_update (λ_. MsReal_C 0x3FE0000000000000)
                  (merges_C_update (λ_. 0) (asymm_lits_C_update (λ_. 0)
                    (eliminated_vars_C_update (λ_. 0) (subsumption_lim_C_update (λ_. 0x3E8)
                      (clause_lim_C_update (λ_. 0x14) (grow_C_update (λ_. 0)
                        (bwdsub_assigns_C_update (λ_. 0) (n_touched_C_update (λ_. 0)
                          (elimorder_C_update (λ_. 1) x)))))))))))))"

definition g_ar :: "MsSimpSolver_C ⇒ MsSimpSolver_C" where
  "g_ar x = base_C_update (arena_C_update xf1) x"

lemma swr_split:
  "heap_MsSimpSolver_C_map q (λ_. swr q (heap_MsSimpSolver_C t q)) t =
   (let t1 = heap_MsSimpSolver_C_map q (λ_. g_tu (heap_MsSimpSolver_C t q)) t;
        t2 = heap_MsSimpSolver_C_map q (λ_. g_sc (heap_MsSimpSolver_C t1 q)) t1;
        t3 = heap_MsSimpSolver_C_map q (λ_. g_ar (heap_MsSimpSolver_C t2 q)) t2
    in heap_MsSimpSolver_C_map q (λ_. base_C_update (bg0 q) (heap_MsSimpSolver_C t3 q)) t3)"
  by (simp add: Let_def heap_MsSimpSolver_C.read_write_same heap_MsSimpSolver_C.write_comp o_def
                swr_def g_tu_def g_sc_def g_ar_def bg0_def)

lemma simp_map_tu:
  "heap_MsSimpSolver_C_map q (λ_. g_tu (heap_MsSimpSolver_C s q)) s =
   heap_w32_update (λh. h(stu q := 0xFFFFFFFF))
     (dedicated_heap_MsSimpSolver_C_update
        (upd_fun q (λold. merge_addressable_fields old (g_tu (heap_MsSimpSolver_C s q)))) s)"
  unfolding heap_MsSimpSolver_C_map_def g_tu_def
  by (simp add: simp_heap_base upd_triv heap_MsSolver_C.write_same heap_MsHeap_C.write_same
                heap_MsRefQueue_C.write_same heap_MsOccurrenceVec_C.write_same)

lemma simp_map_ar:
  "heap_MsSimpSolver_C_map q (λ_. g_ar (heap_MsSimpSolver_C s q)) s =
   heap_MsArena_C_map (sar (bp q)) (λ_. xf1 (heap_MsArena_C s (sar (bp q))))
     (dedicated_heap_MsSolver_C_update
        (upd_fun (bp q) (λold. merge_addressable_fields old (arena_C_update xf1 (heap_MsSolver_C s (bp q)))))
        (dedicated_heap_MsSimpSolver_C_update
           (upd_fun q (λold. merge_addressable_fields old (g_ar (heap_MsSimpSolver_C s q)))) s))"
proof -
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update
               (upd_fun q (λold. merge_addressable_fields old (g_ar (heap_MsSimpSolver_C s q)))) s"
  have k: "heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf1 (heap_MsSolver_C s (bp q))) ?s0 =
     heap_MsArena_C_map (sar (bp q)) (λ_. xf1 (arena_C (heap_MsSolver_C s (bp q))))
       (dedicated_heap_MsSolver_C_update (upd_fun (bp q) (λold. merge_addressable_fields old
          (arena_C_update xf1 (heap_MsSolver_C s (bp q))))) ?s0)"
    by (rule solver_map_xf) simp
  show ?thesis
    unfolding heap_MsSimpSolver_C_map_def g_ar_def
    by (simp add: simp_heap_base k[unfolded g_ar_def] upd_triv upd_triv_w32 heap_MsHeap_C.write_same
                  heap_MsRefQueue_C.write_same heap_MsOccurrenceVec_C.write_same)
qed

section ‹The representation through the field writes›

definition sinv :: "MsSimpSolver_C ptr ⇒ cst ⇒ lifted_globals ⇒ bool" where
  "sinv q cs s ≡ IS_VALID(MsSimpSolver_C) s q ∧ solver_rep s (bp q) cs ∧ sfp s (bp q) = ptr_span (bp q) ∧
     (∀c. c ≠ SQue ⟶ sr.screp s q c (ssi q) ∧ sr.scfp s q c = sfspan q c) ∧
     hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"

lemma sinv_sini0:
  assumes "sini q D s" and "⋀c. c ≠ SQue ⟹ c ∈ D"
  shows "sinv q cs_init s"
  using assms unfolding sini_def sinv_def by blast

lemma comps_noque: "c ≠ SQue ⟹ c ∈ {SEh, SEcl, SOcc, SV SDirty, SV SNocc, SV STouched, SV SElim, SV SFrozen}"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) simp_all
qed simp_all

lemmas sinv_sini = sinv_sini0[OF _ comps_noque]

lemma sinv_frame:
  assumes I: "sinv q cs s" and fr: "lframe A s t" and ns: "¬ ptr_span q ⊆ A"
    and dc: "⋀c. A ∩ sfspan q c = {}"
    and b: "solver_rep t (bp q) cs'" and f: "sfp t (bp q) = ptr_span (bp q)"
  shows "sinv q cs' t"
proof -
  have i: "IS_VALID(MsSimpSolver_C) s q" "⋀c. c ≠ SQue ⟹ sr.screp s q c (ssi q) ∧ sr.scfp s q c = sfspan q c"
    "hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    using I by (auto simp: sinv_def)
  have v: "IS_VALID(MsSimpSolver_C) t q" by (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] ns i(1)])
  have c: "sr.screp t q c (ssi q) ∧ sr.scfp t q c = sfspan q c" if "c ≠ SQue" for c
    using sr.screp_frame[OF conjunct1[OF i(2)[OF that]] fr] i(2)[OF that] dc[of c] by simp
  have h: "hfields t (seh q) = hfields s (seh q)"
    by (rule sr.hfields_frame[OF fr]) (use dc[of SEh] in ‹simp add: Int_commute›)
  show ?thesis unfolding sinv_def using v b f c h i(3) by simp
qed

lemma qval_bp: "ptr_val (q::MsSimpSolver_C ptr) ∈ ptr_span (bp q)"
  using ptr_span_self[of "bp q"] bp_val[of q] by simp

lemma qval_sfspan: "{ptr_val q} ∩ sfspan q c = {}"
  using qval_bp[of q] sfspan_bp_disj[of q c] by blast

lemma qval_nsub: "¬ ptr_span (q::MsSimpSolver_C ptr) ⊆ {ptr_val q}"
  using stu_nsub[of q "{ptr_val q}"] qval_bp[of q] stu_bp_disj[of q] by blast

lemma sinv_ded_simp:
  assumes I: "sinv q cs s"
  shows "sinv q cs (dedicated_heap_MsSimpSolver_C_update (upd_fun q g) s)"
proof -
  note bs = solver_rep_ded_simp[OF _ refl, of s q cs g]
  have "solver_rep s (bp q) cs" "sfp s (bp q) = ptr_span (bp q)" using I by (simp_all add: sinv_def)
  then show ?thesis
    using sinv_frame[OF I lframe_ded_simp0 qval_nsub qval_sfspan] bs by simp
qed

lemma sinv_stu:
  assumes I: "sinv q cs s"
  shows "sinv q cs (heap_w32_update (λh. h(stu q := v)) s)"
proof -
  let ?t = "heap_w32_update (λh. h(stu q := v)) s"
  have fr: "lframe (ptr_span (stu q)) s ?t" by (rule lframe_heap_w32_upd0) simp
  have b: "solver_rep s (bp q) cs" "sfp s (bp q) = ptr_span (bp q)" using I by (simp_all add: sinv_def)
  note bf = solver_rep_frame[OF b(1) fr] 
  have "ptr_span (stu q) ∩ sfp s (bp q) = {}" using b(2) stu_bp_disj[of q] by simp
  then have bt: "solver_rep ?t (bp q) cs ∧ sfp ?t (bp q) = ptr_span (bp q)" using bf b(2) by simp
  have ns: "¬ ptr_span q ⊆ ptr_span (stu q)"
  proof
    assume "ptr_span q ⊆ ptr_span (stu q)"
    then show False using qval_bp[of q] stu_bp_disj[of q] ptr_span_self[of q] by blast
  qed
  show ?thesis
    by (rule sinv_frame[OF I fr ns _ conjunct1[OF bt] conjunct2[OF bt]])
       (use sfspan_stu_disj in ‹auto simp: Int_commute›)
qed

lemma lframe_ded_solver_meet:
  "ptr_span p ∩ A ≠ {} ⟹ lframe A s (dedicated_heap_MsSolver_C_update (upd_fun p g) s)"
  unfolding lframe_def heaps_agree_def by (auto simp: upd_fun_def)

lemma sar_span_sub: "ptr_span (sar p) ⊆ ptr_span p"
  using fspan_sub[of p CAr] by simp

lemma sar_meet: "ptr_span p ∩ ptr_span (sar p) ≠ {}"
  using sar_span_sub[of p] ptr_span_self[of "sar p"] by blast

lemma sinv_xf:
  assumes I: "sinv q cs s" and y: "heap_MsSolver_C s (bp q) = y"
  shows "sinv q (cs⦇ar := (ar cs)⦇a_xfield := True⦈⦈) (heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf1 y) s)"
proof -
  let ?p = "bp q"
  let ?a = "sar (bp q)"
  let ?s1 = "dedicated_heap_MsSolver_C_update (upd_fun ?p (λold. merge_addressable_fields old (arena_C_update xf1 y))) s"
  let ?t = "heap_MsSolver_C_map ?p (λ_. arena_C_update xf1 y) s"
  have eq: "?t = heap_MsArena_C_map ?a (λ_. xf1 (arena_C y)) ?s1" by (rule solver_map_xf[OF y])
  have rep: "solver_rep s ?p cs" and sf: "sfp s ?p = ptr_span ?p" using I by (simp_all add: sinv_def)
  have f1: "lframe {ptr_val ?p} s ?s1" by (rule lframe_ded_solver0)
  have dis: "{ptr_val ?p} ∩ cfp s ?p CAr = {}"
    using ptr_val_notin_fspan[of ?p CAr] OWN_cblk_span[OF solver_rep_OWN[OF rep], of CAr] ptr_span_self[of ?p]
    by (auto simp: cfp_split)
  have ar1: "arena_rep ?s1 ?a (ar cs)" and af1: "arena_fp ?s1 ?a = arena_fp s ?a"
    using crep_frame[OF solver_rep_crep[OF rep, of CAr] f1 dis] by simp_all
  have ya: "arena_C y = heap_MsArena_C ?s1 ?a" using y by auto
  note ar2 = arena_rep_struct_upd[OF ar1, where f="λ_. xf1 (heap_MsArena_C ?s1 ?a)", simplified]
  have wd: "unat (words_C (heap_MsArena_C ?s1 ?a)) = a_words (ar cs)"
           "unat (wasted_C (heap_MsArena_C ?s1 ?a)) = a_wasted (ar cs)"
    using ar1 by (simp_all add: arena_rep_def)
  have ar3: "arena_rep ?t ?a ((ar cs)⦇a_xfield := True⦈) ∧ arena_fp ?t ?a = arena_fp s ?a"
    using ar2 wd af1 eq ya by simp
  have f2: "lframe (ptr_span ?a) s ?s1" by (rule lframe_ded_solver_meet[OF sar_meet])
  have fr: "lframe (ptr_span ?a) s ?t"
    using lframe_trans[OF f2 lframe_heap_MsArena_C_map0[of ?a ?s1 "λ_. xf1 (arena_C y)"]] eq by simp
  have sd: "sded ?p s ?t"
  proof -
    have h: "heap_MsSolver_C ?t ?p = arena_C_update xf1 y" by (rule heap_MsSolver_C.read_write_same)
    show ?thesis unfolding sded_def
    proof (intro allI)
      fix pe cs0
      have e: "scalars_fields (arena_C_update xf1 y) pe cs0 = scalars_fields y pe cs0"
        by (simp add: scalars_fields_def)
      show "scalars_fields (dedicated_heap_MsSolver_C ?t ?p) pe cs0 = scalars_fields (dedicated_heap_MsSolver_C s ?p) pe cs0"
        using scalars_fields_heap[of ?t ?p pe cs0] scalars_fields_heap[of s ?p pe cs0] e
        unfolding h y by simp
    qed
  qed
  have b: "solver_rep ?t ?p (cs⦇ar := (ar cs)⦇a_xfield := True⦈⦈) ∧ sfp ?t ?p ⊆ sfp s ?p ∪ {}"
    by (rule solver_rep_upd_arena[OF rep fr _ _ _ conjunct1[OF ar3] _ sd, where B="{}" and X="{}"])
       (use arena_span_sub[of ?a s] ar3 in ‹auto simp: sfresh_def›)
  have f: "sfp ?t ?p = ptr_span ?p" using b sf span_sfp[of ?p ?t] by auto
  have ns: "¬ ptr_span q ⊆ ptr_span ?a"
    by (rule stu_nsub) (use stu_bp_disj[of q] sar_span_sub[of ?p] in blast)
  show ?thesis
    by (rule sinv_frame[OF I fr ns _ conjunct1[OF b] f])
       (use sfspan_bp_disj sar_span_sub[of ?p] in blast)
qed

lemma sinv_bs:
  assumes I: "sinv q cs s" and y: "heap_MsSolver_C s (bp q) = y"
    and ae: "addr_eq (g y) y"
    and sc: "scalars_fields (g y) (heap_MsReal_C s (spe (bp q))) cs'"
    and oth: "⋀c u. crep u (bp q) c cs' = crep u (bp q) c cs"
    and nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap cs"
  shows "sinv q cs' (heap_MsSolver_C_map (bp q) (λ_. g y) s)"
proof -
  have rep: "solver_rep s (bp q) cs" and sf: "sfp s (bp q) = ptr_span (bp q)" using I by (simp_all add: sinv_def)
  have ae': "addr_eq (g y) (heap_MsSolver_C s (bp q))" using ae y by simp
  note bw = solver_rep_scalar_write[OF rep ae' sc oth nv tc]
  have fr: "lframe {ptr_val q} s (heap_MsSolver_C_map (bp q) (λ_. g y) s)"
    unfolding heap_MsSolver_C_map_keep[OF ae'] bp_val[of q, symmetric] by (rule lframe_ded_solver0)
  show ?thesis
    by (rule sinv_frame[OF I fr qval_nsub qval_sfspan conjunct1[OF bw]]) (use bw sf in simp)
qed

lemma ar_xf_init: "cs_init⦇ar := (ar cs_init)⦇a_xfield := True⦈⦈ = cs_init⦇ar := empty_arena True⦈"
  by (simp add: cs_init_def empty_arena_def)

lemma sini_writes:
  assumes I: "sini q {SEh, SEcl, SOcc, SV SDirty, SV SNocc, SV STouched, SV SElim, SV SFrozen} t"
  defines "W ≡ heap_MsSimpSolver_C_map q (λ_. swr q (heap_MsSimpSolver_C t q)) t"
  shows "sinv q (csw q) W ∧ heap_w32 W (stu q) = 0xFFFFFFFF ∧
         simp_scalars (dedicated_heap_MsSimpSolver_C W q) (ssw q)"
proof -
  let ?t1 = "heap_MsSimpSolver_C_map q (λ_. g_tu (heap_MsSimpSolver_C t q)) t"
  let ?t2 = "heap_MsSimpSolver_C_map q (λ_. g_sc (heap_MsSimpSolver_C ?t1 q)) ?t1"
  let ?t3 = "heap_MsSimpSolver_C_map q (λ_. g_ar (heap_MsSimpSolver_C ?t2 q)) ?t2"
  let ?t4 = "heap_MsSimpSolver_C_map q (λ_. base_C_update (bg0 q) (heap_MsSimpSolver_C ?t3 q)) ?t3"
  have Wt: "W = ?t4" unfolding W_def swr_split Let_def ..
  have s0: "sinv q cs_init t" by (rule sinv_sini[OF I])
  have s1: "sinv q cs_init ?t1" unfolding simp_map_tu by (rule sinv_stu[OF sinv_ded_simp[OF s0]])
  have ae2: "saddr_eq (g_sc (heap_MsSimpSolver_C ?t1 q)) (heap_MsSimpSolver_C ?t1 q)"
    by (simp add: saddr_eq_def g_sc_def)
  have s2: "sinv q cs_init ?t2"
    unfolding heap_MsSimpSolver_C_map_keep[OF ae2] by (rule sinv_ded_simp[OF s1])
  have s3: "sinv q (cs_init⦇ar := empty_arena True⦈) ?t3"
  proof -
    let ?u = "dedicated_heap_MsSimpSolver_C_update
                (upd_fun q (λold. merge_addressable_fields old (g_ar (heap_MsSimpSolver_C ?t2 q)))) ?t2"
    have e: "?t3 = heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf1 (heap_MsSolver_C ?t2 (bp q))) ?u"
    proof -
      have k: "heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf1 (heap_MsSolver_C ?t2 (bp q))) ?u =
        heap_MsArena_C_map (sar (bp q)) (λ_. xf1 (arena_C (heap_MsSolver_C ?t2 (bp q))))
          (dedicated_heap_MsSolver_C_update (upd_fun (bp q) (λold. merge_addressable_fields old
             (arena_C_update xf1 (heap_MsSolver_C ?t2 (bp q))))) ?u)"
        by (rule solver_map_xf) simp
      show ?thesis unfolding simp_map_ar k by (simp only: heap_MsSolver_C_comp_reads)
    qed
    show ?thesis unfolding e ar_xf_init[symmetric]
      by (rule sinv_xf[OF sinv_ded_simp[OF s2]]) simp
  qed
  have s4: "sinv q (csw q) ?t4"
  proof -
    let ?u = "dedicated_heap_MsSimpSolver_C_update
                (upd_fun q (λold. merge_addressable_fields old (base_C_update (bg0 q) (heap_MsSimpSolver_C ?t3 q)))) ?t3"
    have ae: "addr_eq (bg0 q (heap_MsSolver_C ?t3 (bp q))) (heap_MsSolver_C ?t3 (bp q))"
      by (simp add: addr_eq_def bg0_def)
    have e: "?t4 = heap_MsSolver_C_map (bp q) (λ_. bg0 q (heap_MsSolver_C ?t3 (bp q))) ?u"
      by (rule simp_map_base_scalar[where g="bg0 q", OF ae])
    have s3u: "sinv q (cs_init⦇ar := empty_arena True⦈) ?u" by (rule sinv_ded_simp[OF s3])
    have rep: "solver_rep ?u (bp q) (cs_init⦇ar := empty_arena True⦈)" using s3u by (simp add: sinv_def)
    have sc0: "scalars_fields (heap_MsSolver_C ?u (bp q)) (heap_MsReal_C ?u (spe (bp q))) (cs_init⦇ar := empty_arena True⦈)"
      by (rule solver_rep_scalars_heap[OF rep])
    show ?thesis unfolding e
    proof (rule sinv_bs[where y="heap_MsSolver_C ?t3 (bp q)" and g="bg0 q", OF s3u])
      show "heap_MsSolver_C ?u (bp q) = heap_MsSolver_C ?t3 (bp q)" by simp
      show "addr_eq (bg0 q (heap_MsSolver_C ?t3 (bp q))) (heap_MsSolver_C ?t3 (bp q))" by (rule ae)
      show "scalars_fields (bg0 q (heap_MsSolver_C ?t3 (bp q))) (heap_MsReal_C ?u (spe (bp q))) (csw q)"
        using sc0 by (simp add: scalars_fields_def bg0_def csw_def cs_init_def)
      show "crep u (bp q) c (csw q) = crep u (bp q) c (cs_init⦇ar := empty_arena True⦈)" for c u
        by (cases c) (simp_all add: csw_def)
      show "nv (csw q) = length (ass (csw q))" by (simp add: csw_def cs_init_def)
      show "tcap (csw q) = tcap (cs_init⦇ar := empty_arena True⦈)" by (simp add: csw_def)
    qed
  qed
  have hW: "heap_MsSimpSolver_C W q = swr q (heap_MsSimpSolver_C t q)"
    unfolding W_def by (rule heap_MsSimpSolver_C.read_write_same)
  have tu: "heap_w32 W (stu q) = 0xFFFFFFFF"
    using simp_heap_reads(10)[of W q] hW by (simp add: swr_def)
  have sc: "simp_scalars (dedicated_heap_MsSimpSolver_C W q) (ssw q)"
    unfolding simp_scalars_heap[symmetric] hW
    by (simp add: simp_scalars_def swr_def ssw_def ssi_def)
  show ?thesis using s4 Wt tu sc by simp
qed

section ‹The subsumption queue›

lemma ms_queue_init'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sinv_cblk_empty:
  assumes I: "sinv q cs s" shows "cblk s (bp q) c = {}"
proof -
  have rep: "solver_rep s (bp q) cs" and sf: "sfp s (bp q) = ptr_span (bp q)" using I by (simp_all add: sinv_def)
  show ?thesis using cblk_sfp[of s "bp q" c] sf OWN_cblk_span[OF solver_rep_OWN[OF rep], of c] by blast
qed

text ‹After the queue: the whole simplifier representation.›
lemma sinv_queue_rep:
  assumes I: "sinv q (csw q) s" and tu: "heap_w32 s (stu q) = 0xFFFFFFFF"
    and sc: "simp_scalars (dedicated_heap_MsSimpSolver_C s q) (ssw q)"
    and qr: "queue_rep t (sque q) []" and fr: "lframe (queue_fp t (sque q)) s t"
    and fi: "fresh_in s (ptr_span (sque q)) (queue_fp t (sque q))" and sd: "ssded q s t"
  shows "sr.simp_rep t q (ssw q) ∧ sr.ssfp t q ⊆ ptr_span q ∪ queue_fp t (sque q)"
proof -
  let ?Q = "queue_fp t (sque q)"
  have i: "IS_VALID(MsSimpSolver_C) s q" "solver_rep s (bp q) (csw q)" "sfp s (bp q) = ptr_span (bp q)"
    "⋀c. c ≠ SQue ⟹ sr.screp s q c (ssi q) ∧ sr.scfp s q c = sfspan q c"
    "hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    using I by (auto simp: sinv_def)
  have ty: "x ∈ ptr_span q ⟹ fst (heap_typing s x)" for x using ptr_valid_typed[OF i(1)] by blast
  have Qq: "?Q ∩ ptr_span q ⊆ ptr_span (sque q)" using fi ty by (auto simp: fresh_in_def)
  have dA: "?Q ∩ A = {}" if "A ⊆ ptr_span q" "A ∩ ptr_span (sque q) = {}" for A using Qq that by blast
  have dc: "?Q ∩ sfspan q c = {}" if "c ≠ SQue" for c
    by (rule dA[OF sfspan_sub]) (use sfspan_disj[OF that, of q] in simp)
  have db: "?Q ∩ ptr_span (bp q) = {}"
    by (rule dA[OF bp_span_sub]) (use sfspan_bp_disj[of q SQue] in ‹simp add: Int_commute›)
  have dstu: "?Q ∩ ptr_span (stu q) = {}"
    by (rule dA[OF stu_span_sub]) (use sfspan_stu_disj[of q SQue] in ‹simp add: Int_commute›)
  have v: "IS_VALID(MsSimpSolver_C) t q"
    by (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] stu_nsub i(1)]) (use dstu in ‹simp add: Int_commute›)
  have bf: "solver_rep t (bp q) (csw q) ∧ sfp t (bp q) = ptr_span (bp q)"
    using solver_rep_frame[OF i(2) fr] db i(3) by simp
  have cf: "sr.screp t q c (ssw q) ∧ sr.scfp t q c = sfspan q c" if "c ≠ SQue" for c
  proof -
    have "sr.screp t q c (ssi q) ∧ sr.scfp t q c = sr.scfp s q c"
      by (rule sr.screp_frame[OF conjunct1[OF i(4)[OF that]] fr]) (use i(4)[OF that] dc[OF that] in simp)
    moreover have "sr.screp u q c (ssw q) = sr.screp u q c (ssi q)" for u by (cases c) simp_all
    ultimately show ?thesis using i(4)[OF that] by simp
  qed
  have cq: "sr.screp t q SQue (ssw q)" using qr by simp
  have bq: "sr.scblk t q c = (if c = SQue then ?Q - ptr_span (sque q) else {})" for c
    using cf[of c] by (cases "c = SQue") (auto simp: sr.scblk_def)
  have cbe: "cblk t (bp q) c = {}" for c
    using cblk_sfp[of t "bp q" c] bf OWN_cblk_span[OF solver_rep_OWN[OF conjunct1[OF bf]], of c] by blast
  have R: "sr.simp_rep t q (ssw q)"
    unfolding sr.simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" by (rule v)
    show "solver_rep t (bp q) (sb (ssw q))" using bf by simp
    show "sr.screp t q c (ssw q)" for c using cf cq by (cases "c = SQue") auto
    show "sr.SOWN t q"
      unfolding sr.SOWN_def using Qq bf bp_span_sub[of q] cbe by (auto simp: bq)
    show "heap_w32 t (stu q) = s_tmpunit (ssw q)"
      using tu sr.heap_w32_frame[OF fr] dstu by (simp add: Int_commute)
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) (ssw q)" using sc sd by (simp add: ssded_def)
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using i(5) sr.hfields_frame[OF fr] dc[of SEh] by (simp add: Int_commute)
    show "coll_hook (hooks (sb (ssw q))) ≠ 0 ⟶ coll_ctx (hooks (sb (ssw q))) = ptr_val q"
      by (simp add: csw_def)
  qed
  have "sr.ssfp t q ⊆ ptr_span q ∪ ?Q"
    using bf bq bp_span_sub[of q] by (auto simp: sr.ssfp_def sr.sofp_def)
  then show ?thesis using R by simp
qed

section ‹The dummy unit›

definition dbody :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "dbody q = (λdummy⇩p.
      do {
        ret ← ms_vec_init' dummy⇩p;
        ret'_Bool'1 ← ms_vec_push' dummy⇩p (- 2);
        ret ← condition (λs. ret'_Bool'1 ≠ 0)
                (do {
                   ret'_Bool'2 ← ms_arena_alloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) dummy⇩p 0 (stu q);
                   return (if ret'_Bool'2 ≠ 0 then 1 else (0 :: int))
                 })
                (return 0);
        reta ← ms_vec_clear' dummy⇩p 1;
        ret ← condition (λs. ret ≠ 0)
                (return (1 :: int))
                (do {
                   ret'_Bool'1 ← solver_fail' (bp q);
                   return (uint ret'_Bool'1)
                 });
        return (if ret ≠ 0 then 1 else 0)
      })"

section ‹The allocator side condition ‹sdisj››

lemma ms_heap_init'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_init' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_init'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_init' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_init'_sk]) auto

lemma ms_solver_init'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_init' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma fuse_sd:
  assumes "f ∙ s ?⦃λ_ t. sskeep q s t⦄" and "f ∙ s ⦃P⦄"
  shows "f ∙ s ⦃λr t. P r t ∧ sdisj q t⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF assms]]) (auto simp: sskeep_def)

lemma sdisj_simp_map[simp]: "sdisj q (heap_MsSimpSolver_C_map p f s) = sdisj q s"
  by (simp add: sdisj_def heap_MsSimpSolver_C_map_def heap_MsSolver_C_map_def heap_MsHeap_C_map_def
                heap_MsRefQueue_C_map_def heap_MsOccurrenceVec_C_map_def heap_MsWatchListVec_C_map_def)

lemma siget_sb_tu[simp]: "siget f (ss⦇sb := x, s_tmpunit := y⦈) = siget f ss"
  by (cases f) simp_all

text ‹A core step on the base that also writes ‹bwdsub_tmpunit› (the out cell
  of ‹ms_arena_alloc›).›
lemma simp_rep_core_step_stu:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) (ptr_span (stu q)) t"
    and b: "solver_rep t (bp q) cs'" and sd: "ssded q s t"
    and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  shows "sr.simp_rep t q (ss⦇sb := cs', s_tmpunit := heap_w32 t (stu q)⦈) ∧ sr.sofp t q = sr.sofp s q ∧
         sr.ssfp t q ⊆ sr.ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ ptr_span (stu q)) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  let ?A = "sfp s (bp q) ∪ B ∪ ptr_span (stu q)"
  note dsf = sr.simp_rep_sofp_sfp[OF r]
  have dB: "(sfp s (bp q) ∪ B) ∩ sr.sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use dsf sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in auto)
  have ow: "sr.SOWN s q" by (rule sr.simp_rep_SOWN[OF r])
  have dstu: "ptr_span (stu q) ∩ sr.scfp s q c = {}" for c
  proof -
    have "sr.scblk s q c ∩ ptr_span q = {}" using ow by (simp add: sr.SOWN_def)
    then show ?thesis
      using sr.screp_split[OF sr.simp_rep_screp[OF r, of c]] sfspan_stu_disj[of q c] stu_span_sub[of q] by blast
  qed
  have dc: "?A ∩ sr.scfp s q c = {}" for c using dB dstu[of c] sr.scfp_sofp[OF r, of c] by blast
  note cf = sr.screp_frame[OF sr.simp_rep_screp[OF r] fr dc]
  have scb: "sr.scblk t q c = sr.scblk s q c" for c using cf[of c] by (simp add: sr.scblk_def)
  have so: "sr.sofp t q = sr.sofp s q" by (simp add: sr.sofp_def scb)
  have seh_d: "ptr_span (seh q) ∩ ?A = {}"
    using dB sr.sfspan_sofp[of q SEh s] sfspan_stu_disj[of q SEh] by auto
  have v: "IS_VALID(MsSimpSolver_C) t q"
  proof (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] _ sr.simp_rep_valid[OF r]])
    show "¬ ptr_span q ⊆ ?A"
      using seh_d sfspan_sub[of q SEh] ptr_span_self[of "seh q"] by auto
  qed
  have own_b: "cblk t (bp q) c ∩ ptr_span q = {}" for c
  proof -
    have "cblk t (bp q) c ∩ ptr_span (bp q) = {}" by (rule OWN_cblk_span[OF solver_rep_OWN[OF b]])
    moreover have "cblk t (bp q) c ∩ (ptr_span q - ptr_span (bp q)) = {}"
      using dB sub cblk_sfp[of t "bp q" c] by (auto simp: sr.sofp_def)
    ultimately show ?thesis by blast
  qed
  let ?ss = "ss⦇sb := cs', s_tmpunit := heap_w32 t (stu q)⦈"
  have "sr.simp_rep t q ?ss"
    unfolding sr.simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" by (rule v)
    show "solver_rep t (bp q) (sb ?ss)" using b by simp
    show "sr.screp t q c ?ss" for c using cf[of c] by (cases c) simp_all
    show "sr.SOWN t q"
      unfolding sr.SOWN_def
    proof (intro conjI allI impI)
      show "sr.scblk t q c ∩ ptr_span q = {}" for c using ow by (simp add: sr.SOWN_def scb)
      show "sr.scblk t q c ∩ sr.scblk t q c' = {}" if "c ≠ c'" for c c' using ow that by (simp add: sr.SOWN_def scb)
      show "sr.scblk t q c ∩ sfp t (bp q) = {}" for c using dB sub sr.scblk_sofp[of s q c] by (auto simp: scb)
      show "cblk t (bp q) c ∩ ptr_span q = {}" for c by (rule own_b)
    qed
    show "heap_w32 t (stu q) = s_tmpunit ?ss" by simp
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ?ss"
      using sr.simp_rep_scalars[OF r] sd by (simp add: ssded_def simp_scalars_def)
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using sr.simp_rep_hfields[OF r] sr.hfields_frame[OF fr seh_d] by simp
    show "coll_hook (hooks (sb ?ss)) ≠ 0 ⟶ coll_ctx (hooks (sb ?ss)) = ptr_val q" using hk by simp
  qed
  moreover have "sr.ssfp t q ⊆ sr.ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
    using so by (auto simp: sr.ssfp_def)
  ultimately show ?thesis using so by simp
qed

subsection ‹Steps on the stack-local vector›

text ‹The simplifier is represented, ‹sskeep› relative to the state before the
  stack frame, the local vector is represented with footprint outside the
  simplifier's, and the typing of its cell is the one of the frame (‹d›).›
text ‹The frame of the dummy-unit block relative to the state ‹s0› before the
  stack frame: the simplifier footprint and the local vector's footprint
  stay inside the old simplifier footprint plus fresh memory ‹B›.›
definition dfr :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "dfr q s0 p t ≡ ∃B. sfresh s0 (sr.ssfp s0 q) B ∧ lframe (sr.ssfp s0 q ∪ B) s0 t ∧
                      sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ B"

lemma dfr_step:
  assumes D: "dfr q s0 p t" and fr': "sfresh t (sr.ssfp t q ∪ int.fp t p) B'"
    and lf: "lframe (sr.ssfp t q ∪ int.fp t p ∪ B') t u"
    and sub: "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ B'"
  shows "dfr q s0 p u"
proof -
  obtain B where b: "sfresh s0 (sr.ssfp s0 q) B" "lframe (sr.ssfp s0 q ∪ B) s0 t"
      "sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ B"
    using D by (auto simp: dfr_def)
  have sf: "sfresh s0 (sr.ssfp s0 q) (B ∪ B')"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ B'"
    show "x ∈ sr.ssfp s0 q ∨ ¬ fst (heap_typing s0 x) ∨ x ∈ stack_free (heap_typing s0)"
    proof (cases "x ∈ sr.ssfp s0 q ∪ B")
      case True then show ?thesis using b(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB: "x ∈ B'" and ty: "heap_typing t x = heap_typing s0 x"
        using x lframe_typing_out[OF b(2)] by auto
      have "x ∉ sr.ssfp t q ∪ int.fp t p" using False b(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using fr' xB by (auto simp: sfresh_def)
      then show ?thesis
      proof
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s0"] ty by simp
      qed
    qed
  qed
  have "lframe (sr.ssfp s0 q ∪ (B ∪ B')) s0 u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) lf]]) (use b(3) in blast)
  then show ?thesis unfolding dfr_def using sf sub b(3) by blast
qed

lemma dfr_same: "dfr q s0 p t ⟹ lframe A t u ⟹ A ⊆ sr.ssfp t q ∪ int.fp t p ⟹
   sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ⟹ dfr q s0 p u"
  by (rule dfr_step[where B'="{}"]) (auto simp: sfresh_def elim: lframe_mono)

definition dinv :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ heap_typ_desc ⇒ sst ⇒
                    32 word list ⇒ lifted_globals ⇒ bool" where
  "dinv q s0 p d ss xs t ≡ sr.simp_rep t q ss ∧ sskeep q s0 t ∧ int.rep t p xs ∧
     int.fp t p ∩ sr.ssfp t q = {} ∧ (∀x∈ptr_span p. heap_typing t x = d x) ∧ dfr q s0 p t"

lemma result_neq: "Result (1::8 word) ≠ Result 0" "Result (0::8 word) ≠ Result 1"
  by simp_all

lemma dinv_fp_notB:
  assumes D: "dinv q s0 p d ss xs t" and B: "sfresh t F B" and F: "int.fp t p ∩ F = {}"
  shows "int.fp t p ∩ B = {}"
proof -
  have "int.rep t p xs" using D by (simp add: dinv_def)
  then have "x ∈ int.fp t p ⟹ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)" for x
    using int.rep_typed[of t p xs x] int.rep_stack_disj[of t p xs] by auto
  then show ?thesis using B F by (auto simp: sfresh_def)
qed

lemma d_init:
  assumes r: "sr.simp_rep s1 q ss" and k: "sskeep q s0 s1" and dj: "ptr_span p ∩ sr.ssfp s1 q = {}"
    and v: "IS_VALID(MsIntVec_C) s1 p" and ty: "heap_typing s1 = d"
    and st: "ptr_span p ⊆ stack_free (heap_typing s0)" and f0: "lframe (ptr_span p) s0 s1"
    and e0: "sr.ssfp s1 q = sr.ssfp s0 q"
  shows "ms_vec_init' p ∙ s1 ⦃λr t. dinv q s0 p d ss [] t⦄"
proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_init'_sk[OF k] ms_vec_init'_spec_ty[OF v]]])
  fix r t assume P: "sskeep q s0 t ∧ heap_typing t = heap_typing s1 ∧ int.rep t p [] ∧ int.blk t p = {} ∧
                     lframe (ptr_span p) s1 t"
  have rt: "sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s1 q"
    by (rule sr.simp_rep_frame[OF r, of "ptr_span p" t]) (use P dj in ‹simp_all add: Int_commute›)
  have "dfr q s0 p t" unfolding dfr_def
  proof (intro exI conjI)
    show "sfresh s0 (sr.ssfp s0 q) (ptr_span p)" using st by (auto simp: sfresh_def)
    show "lframe (sr.ssfp s0 q ∪ ptr_span p) s0 t"
      by (rule lframe_mono[OF lframe_trans[OF f0 conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF P]]]]]]) auto
    show "sr.ssfp t q ∪ int.fp t p ⊆ sr.ssfp s0 q ∪ ptr_span p" using rt e0 P by (auto simp: int.fp_def)
  qed
  then show "dinv q s0 p d ss [] t" unfolding dinv_def using P rt dj ty by (simp add: int.fp_def)
qed

lemma d_push:
  assumes D: "dinv q s0 p d ss [] t"
  shows "ms_vec_push' p x ∙ t ⦃λr u. (r = Result 1 ∧ dinv q s0 p d ss [UCAST(32 signed → 32) (word_of_int x)] u) ∨
                                   (r = Result 0 ∧ dinv q s0 p d ss [] u)⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "sskeep q s0 t" and rep: "int.rep t p []"
    and dj: "int.fp t p ∩ sr.ssfp t q = {}" and ty: "∀x∈ptr_span p. heap_typing t x = d x"
    using D by (simp_all add: dinv_def)
  have X: "∀x∈ptr_span p. fst (heap_typing t x)" using int.rep_typed[OF rep] by (auto simp: int.fp_def)
  have dX: "ptr_span p ∩ int.blk t p = {}" by (rule int.rep_disj[OF rep])
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_vec_push'_sk[OF k] ms_vec_push'_ty[OF rep X dX]]
             ms_vec_push'_spec[OF rep]]
  show ?thesis
  proof (rule runs_to_weaken[OF F])
    fix r u
    assume P: "(sskeep q s0 u ∧ tyeq (ptr_span p) t u) ∧
      ((r = Result 1 ∧ int.rep u p ([] @ [UCAST(32 signed → 32) (word_of_int x)]) ∧
        lframe (int.fp t p ∪ int.blk u p) t u ∧ fresh_in t (int.fp t p) (int.blk u p)) ∨ (r = Result 0 ∧ u = t))"
    show "(r = Result 1 ∧ dinv q s0 p d ss [UCAST(32 signed → 32) (word_of_int x)] u) ∨ (r = Result 0 ∧ dinv q s0 p d ss [] u)"
    proof -
    from P have "(r = Result 1 ∧ int.rep u p [UCAST(32 signed → 32) (word_of_int x)] ∧
        lframe (int.fp t p ∪ int.blk u p) t u ∧ fresh_in t (int.fp t p) (int.blk u p)) ∨ (r = Result 0 ∧ u = t)"
      by simp
    then show ?thesis
    proof
      assume A: "r = Result 1 ∧ int.rep u p [UCAST(32 signed → 32) (word_of_int x)] ∧
        lframe (int.fp t p ∪ int.blk u p) t u ∧ fresh_in t (int.fp t p) (int.blk u p)"
      then have ru: "int.rep u p [UCAST(32 signed → 32) (word_of_int x)]"
        and fr: "lframe (int.fp t p ∪ int.blk u p) t u" and fi: "fresh_in t (int.fp t p) (int.blk u p)"
        by simp_all
      have rt: "sr.simp_rep u q ss ∧ sr.ssfp u q = sr.ssfp t q ∧ int.blk u p ∩ sr.ssfp u q = {}"
        by (rule sr.simp_rep_frame_sfresh[OF r fr fresh_in_sfresh[OF fi]]) (use dj in ‹simp add: Int_commute›)
      have "int.fp u p ∩ sr.ssfp u q = {}"
        using rt dj by (auto simp: int.fp_def)
      moreover have "∀x∈ptr_span p. heap_typing u x = d x" using P ty by (simp add: tyeq_def)
      moreover have "dfr q s0 p u"
      proof (rule dfr_step[OF _ _ _ ])
        show "dfr q s0 p t" using D by (simp add: dinv_def)
        show "sfresh t (sr.ssfp t q ∪ int.fp t p) (int.blk u p)"
          using fresh_in_sfresh[OF fi] by (auto simp: sfresh_def)
        show "lframe (sr.ssfp t q ∪ int.fp t p ∪ int.blk u p) t u" by (rule lframe_mono[OF fr]) auto
        show "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ int.blk u p"
          using rt by (auto simp: int.fp_def)
      qed
      ultimately show ?thesis unfolding dinv_def using A P ru rt by simp
    next
      assume "r = Result 0 ∧ u = t"
      then show ?thesis using D by simp
    qed
    qed
  qed
qed

lemma d_alloc:
  assumes D: "dinv q s0 p d ss ws t"
  shows "ms_arena_alloc' (sar (bp q)) p 0 (stu q) ∙ t ⦃λr u.
     (r = Result 1 ∧ Arena.alloc_ok (ar (sb ss)) (map sint ws) False ∧
        dinv q s0 p d (ss⦇sb := (sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) False⦈,
                         s_tmpunit := of_nat (length (a_slots (ar (sb ss))))⦈) ws u) ∨
     (r = Result 0 ∧ dinv q s0 p d ss ws u)⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "sskeep q s0 t" and rep: "int.rep t p ws"
    and dj: "int.fp t p ∩ sr.ssfp t q = {}" and ty: "∀x∈ptr_span p. heap_typing t x = d x"
    using D by (simp_all add: dinv_def)
  note rb = sr.simp_rep_base[OF r]
  have vr: "IS_VALID(32 word) t (stu q)" by (rule simp_stu_valid[OF sr.simp_rep_valid[OF r]])
  have dr: "ptr_span (stu q) ∩ sfp t (bp q) = {}" using sr.stu_sofp[of q t] sr.simp_rep_sofp_sfp[OF r] by blast
  have dsf: "int.fp t p ∩ sfp t (bp q) = {}" using dj sr.sfp_ssfp[of t q] by blast
  have dstu: "int.fp t p ∩ ptr_span (stu q) = {}" using dj sr.stu_sofp[of q t] sr.sofp_ssfp[of t q] by blast
  note F = runs_to_partial_runs_to_fuse[OF ms_arena_alloc'_sk[OF k] ms_arena_alloc'_solver[OF rb rep vr dr]]
  show ?thesis
  proof (rule runs_to_weaken[OF F])
    fix res u
    assume P: "sskeep q s0 u ∧
      ((res = Result 1 ∧ Arena.alloc_ok (ar (sb ss)) (map sint ws) (0 ≠ (0::8 word)) ∧
        solver_rep u (bp q) ((sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) (0 ≠ (0::8 word))⦈) ∧
        heap_w32 u (stu q) = of_nat (length (a_slots (ar (sb ss)))) ∧ (∀x∈ptr_span (stu q). heap_typing u x = heap_typing t x) ∧
        sstep t (bp q) (ptr_span (stu q)) u) ∨
       (res = Result 0 ∧ solver_rep u (bp q) (sb ss) ∧ sfp u (bp q) = sfp t (bp q) ∧
        (∃B. lframe B t u ∧ sfresh t {} B) ∧ sstep t (bp q) {} u))"
    have ku: "sskeep q s0 u" using P by simp
    have sdu: "ssded q t u" using k ku by (auto simp: sskeep_def ssded_def)
    from P have "(res = Result 1 ∧ Arena.alloc_ok (ar (sb ss)) (map sint ws) False ∧
        solver_rep u (bp q) ((sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) False⦈) ∧
        heap_w32 u (stu q) = of_nat (length (a_slots (ar (sb ss)))) ∧ sstep t (bp q) (ptr_span (stu q)) u) ∨
       (res = Result 0 ∧ solver_rep u (bp q) (sb ss) ∧ (∃B. lframe B t u ∧ sfresh t {} B))"
      by auto
    then show "(res = Result 1 ∧ Arena.alloc_ok (ar (sb ss)) (map sint ws) False ∧
        dinv q s0 p d (ss⦇sb := (sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) False⦈,
                         s_tmpunit := of_nat (length (a_slots (ar (sb ss))))⦈) ws u) ∨
     (res = Result 0 ∧ dinv q s0 p d ss ws u)"
    proof
      assume A: "res = Result 1 ∧ Arena.alloc_ok (ar (sb ss)) (map sint ws) False ∧
        solver_rep u (bp q) ((sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) False⦈) ∧
        heap_w32 u (stu q) = of_nat (length (a_slots (ar (sb ss)))) ∧ sstep t (bp q) (ptr_span (stu q)) u"
      let ?c = "(sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) False⦈"
      have hk: "coll_hook (hooks ?c) ≠ 0 ⟶ coll_ctx (hooks ?c) = ptr_val q" using sr.simp_rep_ctx[OF r] by simp
      have st: "sstep t (bp q) (ptr_span (stu q)) u" using A by simp
      note C = simp_rep_core_step_stu[OF r st conjunct1[OF conjunct2[OF conjunct2[OF A]]] sdu hk]
      obtain B where fresh: "sfresh t (sfp t (bp q)) B" and fr: "lframe (sfp t (bp q) ∪ B ∪ ptr_span (stu q)) t u"
        and sub: "sfp u (bp q) ⊆ sfp t (bp q) ∪ B"
        using st by (auto simp: sstep_def)
      have dB: "int.fp t p ∩ B = {}" by (rule dinv_fp_notB[OF D fresh dsf])
      have dA: "(sfp t (bp q) ∪ B ∪ ptr_span (stu q)) ∩ int.fp t p = {}" using dB dsf dstu by blast
      note RF = int.rep_frame[OF rep fr dA]
      have tyu: "∀x∈ptr_span p. heap_typing u x = d x"
        using ty lframe_typing_out[OF fr] dA int.fp_def by fastforce
      have "int.fp u p ∩ sr.ssfp u q = {}"
        using RF C dj dB sub by blast
      moreover have "dfr q s0 p u"
      proof (rule dfr_step[where B'=B])
        show "dfr q s0 p t" using D by (simp add: dinv_def)
        show "sfresh t (sr.ssfp t q ∪ int.fp t p) B"
          by (rule sfresh_mono[OF fresh]) (use sr.sfp_ssfp[of t q] in auto)
        show "lframe (sr.ssfp t q ∪ int.fp t p ∪ B) t u"
          by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of t q] sr.stu_sofp[of q t] sr.sofp_ssfp[of t q] in blast)
        show "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ B" using C RF sub by blast
      qed
      ultimately show ?thesis unfolding dinv_def using A C RF ku tyu by simp
    next
      assume A: "res = Result 0 ∧ solver_rep u (bp q) (sb ss) ∧ (∃B. lframe B t u ∧ sfresh t {} B)"
      then obtain B where fr: "lframe B t u" and fresh: "sfresh t {} B" by blast
      have rt: "sr.simp_rep u q ss ∧ sr.ssfp u q = sr.ssfp t q ∧ B ∩ sr.ssfp u q = {}"
        by (rule sr.simp_rep_frame_sfresh[OF r _ fresh]) (use fr in simp_all)
      have dB: "int.fp t p ∩ B = {}" by (rule dinv_fp_notB[OF D fresh]) simp
      note RF = int.rep_frame[OF rep fr] 
      have RF': "int.rep u p ws ∧ int.fp u p = int.fp t p" using RF dB by (simp add: Int_commute)
      have tyu: "∀x∈ptr_span p. heap_typing u x = d x"
        using ty lframe_typing_out[OF fr] dB int.fp_def by fastforce
      have "dfr q s0 p u"
      proof (rule dfr_step[where B'=B])
        show "dfr q s0 p t" using D by (simp add: dinv_def)
        show "sfresh t (sr.ssfp t q ∪ int.fp t p) B" by (rule sfresh_mono[OF fresh]) auto
        show "lframe (sr.ssfp t q ∪ int.fp t p ∪ B) t u" by (rule lframe_mono[OF fr]) auto
        show "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ B" using rt RF' by blast
      qed
      then show ?thesis unfolding dinv_def using A rt RF' ku tyu dj by simp
    qed
  qed
qed

lemma d_clear:
  assumes D: "dinv q s0 p d ss ws t"
  shows "ms_vec_clear' p 1 ∙ t ⦃λr u. dinv q s0 p d ss [] u⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "sskeep q s0 t" and rep: "int.rep t p ws"
    and dj: "int.fp t p ∩ sr.ssfp t q = {}" and ty: "∀x∈ptr_span p. heap_typing t x = d x"
    using D by (simp_all add: dinv_def)
  have dX: "ptr_span p ∩ int.blk t p = {}" by (rule int.rep_disj[OF rep])
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_clear'_sk[OF k] ms_vec_clear'_spec_ty[OF rep dX]]
  show ?thesis
  proof (rule runs_to_weaken[OF F])
    fix res u
    assume P: "sskeep q s0 u ∧ tyeq (ptr_span p) t u ∧
      (if (1::8 word) = 0 then int.rep u p [] ∧ int.blk u p = int.blk t p ∧ lframe (ptr_span p) t u
       else int.rep u p [] ∧ int.blk u p = {} ∧ lframe (int.fp t p) t u ∧
            (∀x ∈ int.blk t p. ¬ fst (heap_typing u x)) ∧
            (MsIntVec_C.data_C (heap_MsIntVec_C t p) ≠ NULL ⟶
               ghost'state_'' u (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C t p))) = None))"
    then have ru: "int.rep u p []" and bu: "int.blk u p = {}" and fr: "lframe (int.fp t p) t u" by simp_all
    have rt: "sr.simp_rep u q ss ∧ sr.ssfp u q = sr.ssfp t q"
      by (rule sr.simp_rep_frame[OF r fr]) (use dj in ‹simp add: Int_commute›)
    have "int.fp u p ∩ sr.ssfp u q = {}" using rt dj bu by (auto simp: int.fp_def)
    moreover have "∀x∈ptr_span p. heap_typing u x = d x" using P ty by (simp add: tyeq_def)
    moreover have "dfr q s0 p u"
      by (rule dfr_same[OF _ fr]) (use D rt bu in ‹auto simp: dinv_def int.fp_def›)
    ultimately show "dinv q s0 p d ss [] u" unfolding dinv_def using P ru rt by simp
  qed
qed

lemma d_fail:
  assumes D: "dinv q s0 p d ss ws t"
  shows "solver_fail' (bp q) ∙ t ⦃λr u. r = Result 0 ∧ dinv q s0 p d (sfail ss) ws u ∧ sr.SDead u q⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "sskeep q s0 t" and rep: "int.rep t p ws"
    and dj: "int.fp t p ∩ sr.ssfp t q = {}" and ty: "∀x∈ptr_span p. heap_typing t x = d x"
    using D by (simp_all add: dinv_def)
  note F = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF k] solver_fail'_simp[OF r]]
  show ?thesis
  proof (rule runs_to_weaken[OF F])
    fix res u
    assume P: "sskeep q s0 u ∧ res = Result 0 ∧ sr.simp_rep u q (sfail ss) ∧
      sr.ssfp u q = sr.ssfp t q ∧ sr.SDead u q ∧ lframe (ptr_span (bp q)) t u"
    have fr: "lframe (ptr_span (bp q)) t u" using P by simp
    have db: "ptr_span (bp q) ∩ int.fp t p = {}"
      using dj bp_span_sub[of q] sr.span_ssfp[of q t] by blast
    note RF = int.rep_frame[OF rep fr db]
    have tyu: "∀x∈ptr_span p. heap_typing u x = d x"
      using ty lframe_typing_out[OF fr] db int.fp_def by fastforce
    have "dfr q s0 p u"
      by (rule dfr_same[OF _ fr]) (use D P RF bp_span_sub[of q] sr.span_ssfp[of q t] in ‹auto simp: dinv_def›)
    then show "res = Result 0 ∧ dinv q s0 p d (sfail ss) ws u ∧ sr.SDead u q"
      unfolding dinv_def using P RF tyu dj by simp
  qed
qed

lemma d_push_vcg:
  "dinv q s0 p d ss [] t ⟹ (⋀u. dinv q s0 p d ss [UCAST(32 signed → 32) (word_of_int x)] u ⟹ Q (Result 1) u) ⟹
   (⋀u. dinv q s0 p d ss [] u ⟹ Q (Result 0) u) ⟹ ms_vec_push' p x ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF d_push]) auto

lemma d_alloc_vcg:
  "dinv q s0 p d ss ws t ⟹
   (⋀u. Arena.alloc_ok (ar (sb ss)) (map sint ws) False ⟹
        dinv q s0 p d (ss⦇sb := (sb ss)⦇ar := aalloc (ar (sb ss)) (map sint ws) False⦈,
                         s_tmpunit := of_nat (length (a_slots (ar (sb ss))))⦈) ws u ⟹ Q (Result 1) u) ⟹
   (⋀u. dinv q s0 p d ss ws u ⟹ Q (Result 0) u) ⟹
   ms_arena_alloc' (sar (bp q)) p 0 (stu q) ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF d_alloc]) auto

lemma d_clear_vcg: "dinv q s0 p d ss ws t ⟹ (⋀r u. dinv q s0 p d ss [] u ⟹ Q r u) ⟹ ms_vec_clear' p 1 ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF d_clear]) auto

lemma d_fail_vcg:
  "dinv q s0 p d ss ws t ⟹ (⋀u. dinv q s0 p d (sfail ss) ws u ⟹ sr.SDead u q ⟹ Q (Result 0) u) ⟹
   solver_fail' (bp q) ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF d_fail]) auto

lemma d_release:
  assumes D: "dinv q s p d ss ws u" and al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)"
    and sd: "sdisj q s"
  defines "u' ≡ heap_MsIntVec_C.stack_ptr_release 1 p u"
  shows "root_ptr_valid (heap_typing u) p ∧ sdisj q u' ∧ sr.simp_rep u' q ss ∧ simp_step q s u' ∧
         (sr.SDead u q ⟶ sr.SDead u' q)"
proof -
  have r: "sr.simp_rep u q ss" and k: "sskeep q s u" and rep: "int.rep u p ws"
    and dj: "int.fp u p ∩ sr.ssfp u q = {}" and ty: "∀x∈ptr_span p. heap_typing u x = d x"
    using D by (simp_all add: dinv_def)
  note f = hb_stack_alloc_facts[OF al]
  have rv: "root_ptr_valid (heap_typing u) p" by (rule hb_root_ptr_valid_cong[OF f(3)]) (use ty in simp)
  have stk: "stk s p" using f(2,4) by (simp add: stk_def)
  have fr: "lframe (ptr_span p) u u'" unfolding u'_def by (rule ivec_stack_release_local[OF stk rv])
  have dp: "ptr_span p ∩ sr.ssfp u q = {}" using dj by (auto simp: int.fp_def)
  have rt: "sr.simp_rep u' q ss" using sr.simp_rep_frame[OF r fr dp] by simp
  have ku: "sskeep q s u'" unfolding u'_def by (rule sk_rel_MsIntVec_C[OF al k sskeep_refl[OF sd]])
  have "sr.SDead u q ⟶ sr.SDead u' q" using sr.SDead_frame[OF _ fr] sr.simp_rep_frame[OF r fr dp] dp
    by (auto simp: sr.SDead_def dest: sr.simp_rep_frame[OF _ fr])
  moreover have "simp_step q s u'"
  proof -
    obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s u"
        "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp s q ∪ B"
      using D by (auto simp: dinv_def dfr_def)
    have "lframe (sr.ssfp s q ∪ B) s u'"
      by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use b(3) in ‹auto simp: int.fp_def›)
    moreover have "sr.ssfp u' q ⊆ sr.ssfp s q ∪ B" using sr.simp_rep_frame[OF r fr dp] b(3) by blast
    ultimately show ?thesis unfolding simp_step_def using b(1) by blast
  qed
  ultimately show ?thesis using rv rt ku by (simp add: sskeep_def)
qed

lemma msint_lit: "map sint [0xFFFFFFFE :: 32 word] = [- 2]"
  by simp

abbreviation (input) dpost :: "MsSimpSolver_C ptr ⇒ sst ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "dpost q ss r t ≡ sdisj q t ∧
     ((r = Result 1 ∧ Arena.alloc_ok (ar (sb ss)) [-2] False ∧
       sr.simp_rep t q (ss⦇sb := (sb ss)⦇ar := aalloc (ar (sb ss)) [-2] False⦈, s_tmpunit := of_nat (length (a_slots (ar (sb ss))))⦈)) ∨
      (r = Result 0 ∧ sr.SDead t q))"

lemma dummy_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
  shows "heap_MsIntVec_C.guard_with_fresh_stack_ptr 1 (λ_. UNIV) (dbody q) ∙ s ⦃λr t. dpost q ss r t ∧ simp_step q s t⦄"
proof (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
  fix d p vs
  assume al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)"
  let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs p d s"
  note f = hb_stack_alloc_facts[OF al]
  note a = ivec_stack_acquire[OF al, of vs]
  have v1: "IS_VALID(MsIntVec_C) ?s1 p" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
  have dps: "ptr_span p ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] f(2) by blast
  have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
    by (rule sr.simp_rep_frame[OF r conjunct1[OF a]]) (use dps in ‹simp add: Int_commute›)
  have k1: "sskeep q s ?s1" by (rule sk_acq_MsIntVec_C[OF sskeep_refl[OF sd] al])
  have D0: "ms_vec_init' p ∙ ?s1 ⦃λr t. dinv q s p d ss [] t⦄"
    by (rule d_init[OF conjunct1[OF r1] k1 _ v1]) (use dps r1 a f(2) in simp_all)
  have REL: "root_ptr_valid (heap_typing u) p ∧ sdisj q (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
             sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 p u) q ss' ∧
             simp_step q s (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
             (sr.SDead u q ⟶ sr.SDead (heap_MsIntVec_C.stack_ptr_release 1 p u) q)"
    if "dinv q s p d ss' ws u" for ss' ws u by (rule d_release[OF that al sd])
  note REL' = REL[unfolded One_nat_def]
  show "dbody q p ∙ ?s1 ⦃λr u. (∀i<1. root_ptr_valid (heap_typing u) (p +⇩p int i)) ∧
                                dpost q ss r (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
                                simp_step q s (heap_MsIntVec_C.stack_ptr_release 1 p u)⦄"
    unfolding dbody_def base_arena_ptr
    supply D0[unfolded One_nat_def, THEN runs_to_weaken, runs_to_vcg] d_push_vcg[runs_to_vcg] d_alloc_vcg[runs_to_vcg]
           d_clear_vcg[runs_to_vcg] d_fail_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹assumption?›)
    apply (all ‹(simp only: msint_lit)?›)
    apply (all ‹(rule REL'[THEN conjunct1], assumption)?›)
    apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct1], assumption)?›)
    apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct2, THEN conjunct1], assumption)?›)
    apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1], assumption)?›)
    apply (all ‹(rule REL'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN mp], assumption, assumption)?›)
    apply (all ‹assumption›)
    done
qed

section ‹‹ms_simp_init››

lemma sini_base_sd:
  "sdisj q s ⟹ ms_solver_init' (bp q) ∙ s ⦃λr t. sini q {} t ∧ sdisj q t⦄"
  by (rule fuse_sd[OF ms_solver_init'_sk[OF sskeep_refl] sini_base[OF sdisj_valid]])

lemma sini_ivec_sd:
  "sini q D s ⟹ sdisj q s ⟹ ms_vec_init' (sivp q f) ∙ s ⦃λr t. sini q (insert (SV f) D) t ∧ sdisj q t⦄"
  by (rule fuse_sd[OF ms_vec_init'_sk[OF sskeep_refl] sini_ivec])

lemma sini_occ_sd:
  "sini q D s ⟹ sdisj q s ⟹ ms_occurrence_vec_init' (socc q) ∙ s ⦃λr t. sini q (insert SOcc D) t ∧ sdisj q t⦄"
  by (rule fuse_sd[OF ms_occurrence_vec_init'_sk[OF sskeep_refl] sini_occ])

lemma sini_ecl_sd:
  "sini q D s ⟹ sdisj q s ⟹ ms_cref_vec_init' (secl q) ∙ s ⦃λr t. sini q (insert SEcl D) t ∧ sdisj q t⦄"
  by (rule fuse_sd[OF ms_cref_vec_init'_sk[OF sskeep_refl] sini_ecl])

lemma sini_eh_sd:
  "sini q D s ⟹ sdisj q s ⟹
   ms_heap_init' (seh q) core.simp_var_elim_order (PTR_COERCE(MsSimpSolver_C → unit) q) ∙ s
     ⦃λr t. sini q (insert SEh D) t ∧ sdisj q t⦄"
  by (rule fuse_sd[OF ms_heap_init'_sk[OF sskeep_refl] sini_eh])

lemmas sini_sd_vcg =
  sini_ivec_sd[where f=SFrozen, simplified, THEN runs_to_weaken]
  sini_ivec_sd[where f=SElim, simplified, THEN runs_to_weaken]
  sini_ivec_sd[where f=STouched, simplified, THEN runs_to_weaken]
  sini_ivec_sd[where f=SNocc, simplified, THEN runs_to_weaken]
  sini_ivec_sd[where f=SDirty, simplified, THEN runs_to_weaken]
  sini_occ_sd[THEN runs_to_weaken] sini_ecl_sd[THEN runs_to_weaken] sini_eh_sd[THEN runs_to_weaken]
  sini_base_sd[THEN runs_to_weaken]

lemma queue_step:
  assumes I: "sinv q (csw q) s" and tu: "heap_w32 s (stu q) = 0xFFFFFFFF"
    and sc: "simp_scalars (dedicated_heap_MsSimpSolver_C s q) (ssw q)" and sd: "sdisj q s"
  shows "ms_queue_init' (sque q) ∙ s ⦃λr t. (r = Result 0 ∨ r = Result 1) ∧ sr.simp_rep t q (ssw q) ∧ sdisj q t ∧
       lframe (queue_fp t (sque q)) s t ∧ fresh_in s (ptr_span (sque q)) (queue_fp t (sque q)) ∧
       sr.ssfp t q ⊆ ptr_span q ∪ queue_fp t (sque q)⦄"
proof -
  have v: "IS_VALID(MsRefQueue_C) s (sque q)" using I simp_sque_valid[of s q] by (simp add: sinv_def)
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_queue_init'_sk[OF sskeep_refl[OF sd]] ms_queue_init'_spec[OF v]]])
    fix r t
    assume P: "sskeep q s t ∧ (r = Result 0 ∨ r = Result 1) ∧ queue_rep t (sque q) [] ∧
      lframe (queue_fp t (sque q)) s t ∧ fresh_in s (ptr_span (sque q)) (queue_fp t (sque q)) ∧ tkeep {} s t ∧
      (r = Result 0 ⟶ queue_fp t (sque q) = ptr_span (sque q))"
    have "sr.simp_rep t q (ssw q) ∧ sr.ssfp t q ⊆ ptr_span q ∪ queue_fp t (sque q)"
      by (rule sinv_queue_rep[OF I tu sc]) (use P in ‹simp_all add: sskeep_def›)
    then show "(r = Result 0 ∨ r = Result 1) ∧ sr.simp_rep t q (ssw q) ∧ sdisj q t ∧
       lframe (queue_fp t (sque q)) s t ∧ fresh_in s (ptr_span (sque q)) (queue_fp t (sque q)) ∧
       sr.ssfp t q ⊆ ptr_span q ∪ queue_fp t (sque q)"
      using P by (simp add: sskeep_def)
  qed
qed

lemma ssw_alloc_ssi:
  "(ssw q)⦇sb := (sb (ssw q))⦇ar := aalloc (ar (sb (ssw q))) [- 2] False⦈,
           s_tmpunit := of_nat (length (a_slots (ar (sb (ssw q)))))⦈ = ssi q"
  by (simp add: ssw_def ssi_def csi_def csw_def empty_arena_def)

theorem ms_simp_init'_spec:
  assumes sd: "sdisj q s"
  shows "ms_simp_init' q ∙ s ⦃λr t. sdisj q t ∧
           ((r = Result 1 ∧ sr.simp_rep t q (ssi q)) ∨ (r = Result 0 ∧ sr.SDead t q))⦄"
  unfolding ms_simp_init'_def dbody_def[symmetric]
  supply sini_sd_vcg[runs_to_vcg]
  apply runs_to_vcg
     apply (rule sdisj_valid[OF sd])
    apply (rule sd)
   apply assumption+
  apply (simp only: heap_MsSimpSolver_C.read_write_same heap_MsSimpSolver_C.write_comp o_def)
  apply (frule sini_writes[unfolded swr_def])
  apply (elim conjE)
  apply (rule runs_to_weaken[OF queue_step])
      apply assumption
     apply assumption
    apply assumption
   apply simp
  apply (elim conjE disjE)
   apply simp
   apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl] solver_fail'_simp]])
     apply assumption
    apply assumption
   apply (auto simp: sskeep_def)[1]
  apply simp
  apply (rule runs_to_weaken[OF dummy_spec[unfolded One_nat_def]] runs_to_weaken[OF dummy_spec[unfolded dbody_def One_nat_def]])
    apply assumption
   apply assumption
  apply (auto simp: ssw_alloc_ssi[simplified])
  done

section ‹The simplifier invariant for the empty formula›

lemma csi_simps[simp]:
  "nv (csi q) = 0" "cls (csi q) = []" "lrn (csi q) = []" "trail (csi q) = []" "ok (csi q)"
  "ass (csi q) = []" "hooks (csi q) = ⦇int_hook = IH_Null, int_ctx = 0, coll_hook = ptr_val core.simp_collect_hook, coll_ctx = ptr_val q⦈"
  "ar (csi q) = aalloc (empty_arena True) [- 2] False"
  by (simp_all add: csi_def csw_def cs_init_def)

lemma sv_ssi: "sv (ssi q) = ⦇vcur = [], vE = [], velim = {}, vfroz = sfroz (ssi q), vdec = sdec (ssi q), vn = 0⦈"
  by (simp add: sv_def scur_def selim_def) (simp add: ssi_def α_def units_def)

lemma ssi_simp_inv: "simp_inv [] (ssi q)"
  unfolding simp_inv_def
  apply (intro conjI impI)
  subgoal unfolding sv_ssi by (rule linv_init) simp
  subgoal by simp
  subgoal by (simp add: occ_inv_def occ_ok_def slive_def ssi_def)
  subgoal by (simp add: queue_ok_def ssi_def)
  done

definition dslot :: aslot where
  "dslot = ⦇s_cl = new_clause [- 2] True False, s_ref = 0, s_aw = 3, s_freed = False, s_reloced = False,
            s_reloc = 0xFFFFFFFF, s_owner = 0⦈"

lemma dummy_arena:
  "a_slots (aalloc (empty_arena True) [- 2] False) = [dslot]"
  "a_words (aalloc (empty_arena True) [- 2] False) = 3"
  "a_wasted (aalloc (empty_arena True) [- 2] False) = 0"
  "a_xfield (aalloc (empty_arena True) [- 2] False)"
  by (simp_all add: aalloc_def new_slot_def empty_arena_def alloc_x_def csize_def new_clause_def dslot_def)

lemma dummy_arena_aidx: "aidx (aalloc (empty_arena True) [- 2] False) 0 = 0"
  unfolding aidx_def dummy_arena by (rule the_equality) (auto simp: dslot_def)

lemma dummy_arena_refs:
  "arefs (aalloc (empty_arena True) [- 2] False) = {0}"
  "aidx (aalloc (empty_arena True) [- 2] False) r = 0" if "r = 0"
  using dummy_arena_aidx that by (simp_all add: arefs_def dummy_arena dslot_def)

lemma dummy_arena_alive: "alive (aalloc (empty_arena True) [- 2] False) r ⟷ r = 0"
  by (auto simp: alive_def dummy_arena_refs dummy_arena dslot_def)

lemma csi_cl0: "cl (csi q) 0 = new_clause [- 2] True False"
  by (simp add: cl_def aclause_def dummy_arena_refs dummy_arena dslot_def)

lemma csi_SW5: "SW5 {} {0} {} (csi q)"
  unfolding SW5_def
  by (simp add: arena_wf'_def dummy_arena dummy_arena_refs dummy_arena_alive db_refs_def csi_cl0 clits_def
                new_clause_def csize_def dslot_def ms_clause_max_lits_def drop_refs_def set_eq_iff)

lemma csi_swf: "swf (ptr_val core.simp_collect_hook) {} {0} {} (csi q)"
  unfolding swf_def
  apply (intro conjI)
  apply (simp_all add: W0_def W1_def W2_def W3_def W4_def W6_def W7_def W8_def W9_def W10_def SWX_def SW11_def
                       dl_def tlast_def ms_int_max_def heap_keys_ok_def db_refs_def wl_inv_def trail_consistent_def
                       csi_SW5)
  apply (simp_all add: csi_def csw_def cs_init_def)
  done

lemma ssi_wf: "simp_wf_occ (ptr_val core.simp_collect_hook) [] {} {0} {} (ssi q)"
  unfolding simp_wf_occ_def simp_wf_def
  using csi_swf[of q] ssi_simp_inv[of q]
  by (simp add: slen_ok_def occ_ext_def occ_refs_ok_def dummy_arena) (simp add: ssi_def)

text ‹The current formula of the initial state is empty.›
lemma ssi_scur: "scur (ssi q) = []"
  using sv_ssi[of q] by (simp add: sv_def)

theorem ms_simp_init'_wf:
  assumes sd: "sdisj q s"
  shows "ms_simp_init' q ∙ s ⦃λr t. sdisj q t ∧
           ((r = Result 1 ∧ sr.simp_rep t q (ssi q) ∧
             simp_wf_occ (ptr_val core.simp_collect_hook) [] {} {s_tmpunit (ssi q)} {} (ssi q) ∧
             scur (ssi q) = [] ∧ nv (sb (ssi q)) = 0 ∧ s_use_simp (ssi q)) ∨
            (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have u: "s_use_simp (ssi q)" by (simp add: ssi_def)
  show ?thesis
    by (rule runs_to_weaken[OF ms_simp_init'_spec[OF sd]]) (use u in ‹auto simp: ssi_wf ssi_scur›)
qed


section ‹The frame of ‹ms_simp_init››

text ‹Only the struct and fresh memory change, and the final footprint lies
  inside them (cf. ‹simp_step›, ‹nstep›).›
definition istep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "istep q s t ≡ ∃B. sfresh s (ptr_span q) B ∧ lframe (ptr_span q ∪ B) s t ∧ sr.ssfp t q ⊆ ptr_span q ∪ B"

lemma lf_ext: "lframe (ptr_span q) s0 s ⟹ lframe A s t ⟹ A ⊆ ptr_span q ⟹ lframe (ptr_span q) s0 t"
  by (drule (1) lframe_trans) (erule lframe_mono, blast)

lemma add_fr:
  assumes "f ∙ s ?⦃λr t. lframe A s t⦄" "f ∙ s ⦃P⦄" "A ⊆ ptr_span q" "lframe (ptr_span q) s0 s"
  shows "f ∙ s ⦃λr t. P r t ∧ lframe (ptr_span q) s0 t⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF assms(1,2)]]) (use assms(3,4) lf_ext in blast)

lemma fr_vec: "IS_VALID(MsIntVec_C) s v ⟹ ms_vec_init' v ∙ s ?⦃λr t. lframe (ptr_span v) s t⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_vec_init'_spec]]) auto
lemma fr_occ: "IS_VALID(MsOccurrenceVec_C) s v ⟹ ms_occurrence_vec_init' v ∙ s ?⦃λr t. lframe (ptr_span v) s t⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_occurrence_vec_init'_spec]]) auto
lemma fr_cref: "IS_VALID(MsCRefVec_C) s v ⟹ ms_cref_vec_init' v ∙ s ?⦃λr t. lframe (ptr_span v) s t⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_cref_vec_init'_spec]]) auto
lemma fr_heap: "IS_VALID(MsHeap_C) s h ⟹ ms_heap_init' h lf ctx ∙ s ?⦃λr t. lframe (ptr_span h) s t⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_heap_init'_spec]]) auto
lemma fr_solver: "IS_VALID(MsSolver_C) s p ⟹ ms_solver_init' p ∙ s ?⦃λr t. lframe (ptr_span p) s t⦄"
  by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_solver_init'_spec]]) auto

lemma sfspan_sub': "ptr_span (sivp q f) ⊆ ptr_span q" "ptr_span (socc q) ⊆ ptr_span q"
  "ptr_span (secl q) ⊆ ptr_span q" "ptr_span (seh q) ⊆ ptr_span q"
  using sfspan_sub[of q "SV f"] sfspan_sub[of q SOcc] sfspan_sub[of q SEcl] sfspan_sub[of q SEh] by simp_all

lemma sini_ivec_f:
  "sini q D s ⟹ sdisj q s ⟹ lframe (ptr_span q) s0 s ⟹
   ms_vec_init' (sivp q f) ∙ s ⦃λr t. (sini q (insert (SV f) D) t ∧ sdisj q t) ∧ lframe (ptr_span q) s0 t⦄"
  by (rule add_fr[OF fr_vec[OF simp_sivp_valid[OF sini_valid]] sini_ivec_sd sfspan_sub'(1)])
lemma sini_occ_f:
  "sini q D s ⟹ sdisj q s ⟹ lframe (ptr_span q) s0 s ⟹
   ms_occurrence_vec_init' (socc q) ∙ s ⦃λr t. (sini q (insert SOcc D) t ∧ sdisj q t) ∧ lframe (ptr_span q) s0 t⦄"
  by (rule add_fr[OF fr_occ[OF simp_socc_valid[OF sini_valid]] sini_occ_sd sfspan_sub'(2)])
lemma sini_ecl_f:
  "sini q D s ⟹ sdisj q s ⟹ lframe (ptr_span q) s0 s ⟹
   ms_cref_vec_init' (secl q) ∙ s ⦃λr t. (sini q (insert SEcl D) t ∧ sdisj q t) ∧ lframe (ptr_span q) s0 t⦄"
  by (rule add_fr[OF fr_cref[OF simp_secl_valid[OF sini_valid]] sini_ecl_sd sfspan_sub'(3)])
lemma sini_eh_f:
  "sini q D s ⟹ sdisj q s ⟹ lframe (ptr_span q) s0 s ⟹
   ms_heap_init' (seh q) core.simp_var_elim_order (PTR_COERCE(MsSimpSolver_C → unit) q) ∙ s
     ⦃λr t. (sini q (insert SEh D) t ∧ sdisj q t) ∧ lframe (ptr_span q) s0 t⦄"
  by (rule add_fr[OF fr_heap[OF simp_seh_valid[OF sini_valid]] sini_eh_sd sfspan_sub'(4)])
lemma sini_base_f:
  "sdisj q s ⟹ ms_solver_init' (bp q) ∙ s ⦃λr t. (sini q {} t ∧ sdisj q t) ∧ lframe (ptr_span q) s t⦄"
  by (rule add_fr[OF fr_solver[OF simp_bp_valid[OF sdisj_valid]] sini_base_sd bp_span_sub lframe_refl])

lemmas sini_f_vcg =
  sini_ivec_f[where f=SFrozen, simplified, THEN runs_to_weaken]
  sini_ivec_f[where f=SElim, simplified, THEN runs_to_weaken]
  sini_ivec_f[where f=STouched, simplified, THEN runs_to_weaken]
  sini_ivec_f[where f=SNocc, simplified, THEN runs_to_weaken]
  sini_ivec_f[where f=SDirty, simplified, THEN runs_to_weaken]
  sini_occ_f[THEN runs_to_weaken] sini_ecl_f[THEN runs_to_weaken] sini_eh_f[THEN runs_to_weaken]
  sini_base_f[THEN runs_to_weaken]

lemma W_frame: "lframe (ptr_span q) t (heap_MsSimpSolver_C_map q (λ_. swr q (heap_MsSimpSolver_C t q)) t)"
proof -
  let ?t1 = "heap_MsSimpSolver_C_map q (λ_. g_tu (heap_MsSimpSolver_C t q)) t"
  let ?t2 = "heap_MsSimpSolver_C_map q (λ_. g_sc (heap_MsSimpSolver_C ?t1 q)) ?t1"
  let ?t3 = "heap_MsSimpSolver_C_map q (λ_. g_ar (heap_MsSimpSolver_C ?t2 q)) ?t2"
  let ?t4 = "heap_MsSimpSolver_C_map q (λ_. base_C_update (bg0 q) (heap_MsSimpSolver_C ?t3 q)) ?t3"
  have qv: "{ptr_val q} ⊆ ptr_span q" using ptr_span_self[of q] by blast
  have qb: "{ptr_val (bp q)} ⊆ ptr_span q" using qv bp_val[of q] by simp
  have sa: "ptr_span (sar (bp q)) ⊆ ptr_span q" using sar_span_sub[of "bp q"] bp_span_sub[of q] by blast
  have f1: "lframe (ptr_span q) t ?t1"
    unfolding simp_map_tu
    by (rule lframe_mono[OF lframe_trans[OF lframe_ded_simp0 lframe_heap_w32_upd0]])
       (use qv stu_span_sub[of q] in auto)
  have ae2: "saddr_eq (g_sc (heap_MsSimpSolver_C ?t1 q)) (heap_MsSimpSolver_C ?t1 q)"
    by (simp add: saddr_eq_def g_sc_def)
  have f2: "lframe (ptr_span q) ?t1 ?t2"
    unfolding heap_MsSimpSolver_C_map_keep[OF ae2] by (rule lframe_mono[OF lframe_ded_simp0 qv])
  have f3: "lframe (ptr_span q) ?t2 ?t3"
    unfolding simp_map_ar
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lframe_ded_simp0 lframe_ded_solver0] lframe_heap_MsArena_C_map0]])
       (use qv qb sa in auto)
  let ?u = "dedicated_heap_MsSimpSolver_C_update
              (upd_fun q (λold. merge_addressable_fields old (base_C_update (bg0 q) (heap_MsSimpSolver_C ?t3 q)))) ?t3"
  have ae: "addr_eq (bg0 q (heap_MsSolver_C ?t3 (bp q))) (heap_MsSolver_C ?t3 (bp q))"
    by (simp add: addr_eq_def bg0_def)
  have ae': "addr_eq (bg0 q (heap_MsSolver_C ?t3 (bp q))) (heap_MsSolver_C ?u (bp q))" using ae by simp
  have f4: "lframe (ptr_span q) ?t3 ?t4"
    unfolding simp_map_base_scalar[where g="bg0 q", OF ae] heap_MsSolver_C_map_keep[OF ae']
    by (rule lframe_mono[OF lframe_trans[OF lframe_ded_simp0 lframe_ded_solver0]]) (use qv qb in auto)
  show ?thesis unfolding swr_split Let_def
    using lframe_trans[OF lframe_trans[OF lframe_trans[OF f1 f2] f3] f4] by simp
qed

lemma istep_queue:
  assumes l0: "lframe (ptr_span q) s w" and fr: "lframe (queue_fp t (sque q)) w t"
    and fi: "fresh_in w (ptr_span (sque q)) (queue_fp t (sque q))"
    and sf: "sr.ssfp t q ⊆ ptr_span q ∪ queue_fp t (sque q)"
  shows "istep q s t"
  unfolding istep_def
proof (intro exI conjI)
  let ?Q = "queue_fp t (sque q)"
  show "sfresh s (ptr_span q) ?Q"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ ?Q"
    show "x ∈ ptr_span q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span q")
      case False
      then have "x ∉ ptr_span (sque q)" using sfspan_sub[of q SQue] by auto
      then have "¬ fst (heap_typing w x)" using fi x by (auto simp: fresh_in_def)
      then show ?thesis using lframe_typing_out[OF l0 False] by simp
    qed simp
  qed
  show "lframe (ptr_span q ∪ ?Q) s t" using lframe_trans[OF l0 fr] .
  show "sr.ssfp t q ⊆ ptr_span q ∪ ?Q" by (rule sf)
qed

lemma istep_simp_trans:
  assumes 1: "istep q s t" and 2: "simp_step q t u"
  shows "istep q s u"
proof -
  obtain B1 where b1: "sfresh s (ptr_span q) B1" "lframe (ptr_span q ∪ B1) s t" "sr.ssfp t q ⊆ ptr_span q ∪ B1"
    using 1 by (auto simp: istep_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q) B2" "lframe (sr.ssfp t q ∪ B2) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ B2"
    using 2 by (auto simp: simp_step_def)
  have sf: "sfresh s (ptr_span q) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ ptr_span q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x"
        using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sr.ssfp t q" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB by (auto simp: sfresh_def)
      then show ?thesis
      proof
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have "lframe (ptr_span q ∪ (B1 ∪ B2)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  then show ?thesis unfolding istep_def using sf b1(3) b2(3) by blast
qed

lemma lf_W: "lframe (ptr_span q) s0 t ⟹
  lframe (ptr_span q) s0 (heap_MsSimpSolver_C_map q (λ_. swr q (heap_MsSimpSolver_C t q)) t)"
  by (rule lf_ext[OF _ W_frame subset_refl])

lemma queue_step_i:
  assumes "sinv q (csw q) w" "heap_w32 w (stu q) = 0xFFFFFFFF"
    "simp_scalars (dedicated_heap_MsSimpSolver_C w q) (ssw q)" "sdisj q w" and l0: "lframe (ptr_span q) s w"
  shows "ms_queue_init' (sque q) ∙ w ⦃λr t. (r = Result 0 ∨ r = Result 1) ∧ sr.simp_rep t q (ssw q) ∧
           sdisj q t ∧ istep q s t⦄"
  by (rule runs_to_weaken[OF queue_step[OF assms(1-4)]]) (use istep_queue[OF l0] in blast)

theorem ms_simp_init'_spec_fr:
  assumes sd: "sdisj q s"
  shows "ms_simp_init' q ∙ s ⦃λr t. sdisj q t ∧ istep q s t ∧
           ((r = Result 1 ∧ sr.simp_rep t q (ssi q)) ∨ (r = Result 0 ∧ sr.SDead t q))⦄"
  unfolding ms_simp_init'_def dbody_def[symmetric]
  supply sini_f_vcg[runs_to_vcg]
  apply runs_to_vcg
    apply (rule sdisj_valid[OF sd])
   apply (rule sd)
  apply assumption+
  apply (simp only: heap_MsSimpSolver_C.read_write_same heap_MsSimpSolver_C.write_comp o_def)
  apply (frule sini_writes[unfolded swr_def])
  apply (elim conjE)
  apply (rule runs_to_weaken[OF queue_step_i])
       apply assumption
      apply assumption
     apply assumption
    apply simp
   apply (rule lf_W[unfolded swr_def])
   apply simp
  apply (elim conjE disjE)
   apply simp
   apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl] solver_fail'_sfailed]])
     apply assumption
    apply assumption
   apply (auto simp: sskeep_def sfailed_def intro: istep_simp_trans)[1]
  apply simp
  apply (rule runs_to_weaken[OF dummy_spec[unfolded One_nat_def]])
    apply assumption
   apply assumption
  apply (auto simp: ssw_alloc_ssi[simplified] intro: istep_simp_trans)
  done

corollary ms_simp_init'_wf_fr:
  assumes sd: "sdisj q s"
  shows "ms_simp_init' q ∙ s ⦃λr t. sdisj q t ∧ istep q s t ∧
           ((r = Result 1 ∧ sr.simp_rep t q (ssi q) ∧
             simp_wf_occ (ptr_val core.simp_collect_hook) [] {} {s_tmpunit (ssi q)} {} (ssi q) ∧
             scur (ssi q) = [] ∧ nv (sb (ssi q)) = 0 ∧ s_use_simp (ssi q)) ∨
            (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have u: "s_use_simp (ssi q)" by (simp add: ssi_def)
  show ?thesis
    by (rule runs_to_weaken[OF ms_simp_init'_spec_fr[OF sd]]) (use u in ‹auto simp: ssi_wf ssi_scur›)
qed

end
