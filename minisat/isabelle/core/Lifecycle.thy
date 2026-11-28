(* C-level specifications of the solver lifecycle functions of core.c:
   ms_solver_init (fresh solver: solver_rep of the explicit initial state
   cs_init, solver_wf, the init rule of Input_Steps' inp_reach) and
   ms_solver_release (every owned block released, memory outside the solver
   footprint unchanged). *)
theory Lifecycle
  imports Solver_Field_Ops2 "../theories/Input_Steps"
begin

section ‹Initialisation steps: dedicated solver heap and typing unchanged›

definition sdty :: "MsSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sdty p s t ≡ sd_eq p s t ∧ heap_typing t = heap_typing s"

lemma ms_vec_init'_sdty: "ms_vec_init' v ∙ s ?⦃λr t. sdty p s t⦄"
  unfolding ms_vec_init'_def by runs_to_vcg (simp_all add: sdty_def sd_eq_def)

lemma ms_cref_vec_init'_sdty: "ms_cref_vec_init' v ∙ s ?⦃λr t. sdty p s t⦄"
  unfolding ms_cref_vec_init'_def by runs_to_vcg (simp_all add: sdty_def sd_eq_def)

lemma ms_real_vec_init'_sdty: "ms_real_vec_init' v ∙ s ?⦃λr t. sdty p s t⦄"
  unfolding ms_real_vec_init'_def by runs_to_vcg (simp_all add: sdty_def sd_eq_def)

lemma ms_watch_list_vec_init'_sdty: "ms_watch_list_vec_init' v ∙ s ?⦃λr t. sdty p s t⦄"
  unfolding ms_watch_list_vec_init'_def
  by runs_to_vcg (simp_all add: sdty_def sd_eq_def heap_MsWatchListVec_C_map_def)

lemma ms_arena_init'_sdty: "ms_arena_init' a x ∙ s ?⦃λr t. sdty p s t⦄"
  unfolding ms_arena_init'_def
  by runs_to_vcg (simp_all add: sdty_def sd_eq_def heap_MsArena_C_map_def)

lemma ms_heap_init'_sdty: "ms_heap_init' h lf ctx ∙ s ?⦃λr t. sdty p s t⦄"
  unfolding ms_heap_init'_def
  supply runs_to_partial_weaken[OF ms_vec_init'_sdty[where p=p], runs_to_vcg]
  apply runs_to_vcg
  apply (auto simp: sdty_def sd_eq_def heap_MsHeap_C_map_def)
  done

section ‹The initial abstract state›

text ‹All vectors empty, empty arena without the extra clause field, no
  variables, ‹ok›, and the configuration written by ‹ms_solver_init›
  (‹MsReal› values by their bit patterns).›
definition cs_init :: cst where
  "cs_init = ⦇ok = True, failed = False, nv = 0, ass = [], pol = [], dec = [], seen = [], lvl = [],
     rsn = [], act = [], trail = [], tlim = [], qh = 0, tcap = 0, dirties = [], wl = [],
     ar = empty_arena False, cls = [], lrn = [], hp = [], hix = [], stk = [], tocl = [], asm = [],
     confl = [], model = [], addtmp = [],
     ctr = ⦇dec_vars = 0, decisions = 0, rnd_decisions = 0, propagations = 0, clauses_literals = 0,
            learnts_literals = 0, max_literals = 0, tot_literals = 0, conflicts = 0, starts = 0,
            solves = 0, simpDB_props = 0, conflict_budget = -1, propagation_budget = -1,
            simpDB_assigns = -1, learntsize_adjust_cnt = 100⦈,
     cfg = ⦇var_inc = 0x3FF0000000000000, var_decay = 0x3FEE666666666666,
            random_seed = 0x4195D9C3F4000000, random_var_freq = 0, cla_inc = 0x3FF0000000000000,
            clause_decay = 0x3FEFF7CED916872B, garbage_frac = 0x3FC999999999999A, max_learnts = 0,
            learntsize_factor = 0x3FD5555555555555, learntsize_inc = 0x3FF199999999999A,
            learntsize_adjust_confl = 0x4059000000000000, learntsize_adjust_inc = 0x3FF8000000000000,
            progress_estimate = 0, restart_inc = 0x4000000000000000, rnd_pol = False,
            rnd_init_act = False, phase_saving = 2, ccmin_mode = 2,
            learntsize_adjust_start_confl = 100, restart_first = 100, luby_restart = True,
            remove_satisfied = True, verbosity = 0, asynch_interrupt = False⦈,
     hooks = ⦇int_hook = IH_Null, int_ctx = 0, coll_hook = 0, coll_ctx = 0⦈⦈"

lemma cs_init_wf: "solver_wf cs_init"
  by (simp add: cs_init_def solver_wf_def W0_def W1_def W2_def W3_def W4_def W5_def W6_def W7_def
                W8_def W9_def W10_def W11_def dl_def tlast_def ms_int_max_def heap_keys_ok_def
                arena_wf_empty db_refs_def wl_inv_def trail_consistent_def)
     (simp add: empty_arena_def alive_def arefs_def)

lemma cs_init_reach: "inp_reach Pr [] Api cs_init"
  by (rule inp_reach.init[OF cs_init_wf]) (simp_all add: cs_init_def)

lemma cs_init_API: "API [] cs_init"
  by (rule API_init[OF cs_init_wf]) (simp_all add: cs_init_def)

section ‹‹ms_solver_init››

text ‹Invariant of the component phase: typing unchanged, ‹ok›/‹failed›
  already written, the initialised components ‹D› represent their part of
  ‹cs_init› with footprint the field itself, comparator fields and the
  trail capacity known once written.›
definition ini :: "MsSolver_C ptr ⇒ comp set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "ini p D s0 s ≡ heap_typing s = heap_typing s0 ∧ lframe (ptr_span p) s0 s ∧
     MsSolver_C.ok_C (dedicated_heap_MsSolver_C s p) = 1 ∧
     MsSolver_C.failed_C (dedicated_heap_MsSolver_C s p) = 0 ∧
     (∀c∈D. crep s p c cs_init ∧ cfp s p c = fspan p c) ∧
     (CHp ∈ D ⟶ hfields s (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)) ∧
     (CI ITrail ∈ D ⟶ MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p ITrail)) = 0)"

lemma fspan_ivp_trail: "c ≠ CI ITrail ⟹ fspan p c ∩ ptr_span (ivp p ITrail) = {}"
  using fspan_disj[of c "CI ITrail" p] by simp

lemma fspan_shp: "c ≠ CHp ⟹ fspan p c ∩ ptr_span (shp p) = {}"
  using fspan_disj[of c CHp p] by simp

lemma ini_step:
  assumes I: "ini p D s0 s" and st: "sdty p s t" and fr: "lframe (fspan p c) s t"
    and r: "crep t p c cs_init" and f: "cfp t p c = fspan p c"
    and h: "c = CHp ⟹ hfields t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
    and tc: "c = CI ITrail ⟹ MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)) = 0"
  shows "ini p (insert c D) s0 t"
proof -
  have i: "heap_typing s = heap_typing s0" "lframe (ptr_span p) s0 s"
    "MsSolver_C.ok_C (dedicated_heap_MsSolver_C s p) = 1"
    "MsSolver_C.failed_C (dedicated_heap_MsSolver_C s p) = 0"
    "⋀c'. c' ∈ D ⟹ crep s p c' cs_init ∧ cfp s p c' = fspan p c'"
    "CHp ∈ D ⟹ hfields s (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
    "CI ITrail ∈ D ⟹ MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p ITrail)) = 0"
    using I by (auto simp: ini_def)
  have sd: "dedicated_heap_MsSolver_C t p = dedicated_heap_MsSolver_C s p" "heap_typing t = heap_typing s"
    using st by (simp_all add: sdty_def sd_eq_def)
  have fr0: "lframe (ptr_span p) s0 t"
    using lframe_trans[OF i(2) fr] fspan_sub[of p c] by (auto elim: lframe_mono)
  have oth: "crep t p c' cs_init ∧ cfp t p c' = fspan p c'" if c': "c' ∈ insert c D" for c'
  proof (cases "c' = c")
    case True then show ?thesis using r f by simp
  next
    case False
    then have "c' ∈ D" using c' by simp
    note x = i(5)[OF this]
    have "fspan p c ∩ cfp s p c' = {}" using x fspan_disj[OF False] by (auto simp: fspan_eq intvl_off_disj)
    then show ?thesis using crep_frame[OF conjunct1[OF x] fr] x by simp
  qed
  have hf: "hfields t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)" if "CHp ∈ insert c D"
  proof (cases "c = CHp")
    case True then show ?thesis using h by simp
  next
    case False
    then have "CHp ∈ D" using that by simp
    moreover have "dedicated_heap_MsHeap_C t (shp p) = dedicated_heap_MsHeap_C s (shp p)"
      using fr fspan_shp[OF False] by (auto simp: lframe_def heaps_agree_def Int_commute)
    ultimately show ?thesis using i(6) by (simp add: hfields_def)
  qed
  have cp: "MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)) = 0" if "CI ITrail ∈ insert c D"
  proof (cases "c = CI ITrail")
    case True then show ?thesis using tc by simp
  next
    case False
    then have "CI ITrail ∈ D" using that by simp
    moreover have "heap_MsIntVec_C t (ivp p ITrail) = heap_MsIntVec_C s (ivp p ITrail)"
      using fr fspan_ivp_trail[OF False] by (auto simp: lframe_def heaps_agree_def Int_commute)
    ultimately show ?thesis using i(7) by simp
  qed
  show ?thesis
    unfolding ini_def using sd i(1,3,4) fr0 oth hf cp by simp
qed

lemma iget_init[simp]: "iget f cs_init = []" by (cases f) (simp_all add: cs_init_def)
lemma cget_init[simp]: "cget g cs_init = []" by (cases g) (simp_all add: cs_init_def)

lemma ini_valid:
  fixes q :: "'a::mem_type ptr"
  shows "ini p D s0 s ⟹ IS_VALID('a) s q ⟷ IS_VALID('a) s0 q"
  by (simp add: ini_def)

lemma int_blk_empty_cap: "int.blk s v = {} ⟹ MsIntVec_C.capacity_C (heap_MsIntVec_C s v) = 0"
proof -
  assume e: "int.blk s v = {}"
  have "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) * size_of TYPE(32 word) = 0"
  proof (rule ccontr)
    assume "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) * size_of TYPE(32 word) ≠ 0"
    then have "ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v)) ∈ int.blk s v"
      by (auto simp: int.blk_def intvl_def intro!: exI[of _ 0])
    then show False using e by simp
  qed
  then show ?thesis by (simp add: unat_eq_zero)
qed

lemma ini_ivec:
  assumes I: "ini p D s0 s" and v: "IS_VALID(MsSolver_C) s0 p"
  shows "ms_vec_init' (ivp p f) ∙ s ⦃λr t. ini p (insert (CI f) D) s0 t⦄"
proof -
  have vv: "IS_VALID(MsIntVec_C) s (ivp p f)" using solver_ivp_valid v ini_valid[OF I] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_init'_sdty[where p=p] ms_vec_init'_spec[OF vv]]])
    apply (elim conjE)
    apply (rule ini_step[OF I, where c="CI f"])
    by (auto simp: irep_def irange_def int.fp_def int_blk_empty_cap)
qed

lemma ini_cvec:
  assumes I: "ini p D s0 s" and v: "IS_VALID(MsSolver_C) s0 p"
  shows "ms_cref_vec_init' (cvp p f) ∙ s ⦃λr t. ini p (insert (CC f) D) s0 t⦄"
proof -
  have vv: "IS_VALID(MsCRefVec_C) s (cvp p f)" using solver_cvp_valid v ini_valid[OF I] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_init'_sdty[where p=p] ms_cref_vec_init'_spec[OF vv]]])
    apply (elim conjE)
    apply (rule ini_step[OF I, where c="CC f"])
    by (auto simp: cref.fp_def)
qed

lemma ini_act:
  assumes I: "ini p D s0 s" and v: "IS_VALID(MsSolver_C) s0 p"
  shows "ms_real_vec_init' (sact p) ∙ s ⦃λr t. ini p (insert CAct D) s0 t⦄"
proof -
  have vv: "IS_VALID(MsRealVec_C) s (sact p)" using solver_sact_valid v ini_valid[OF I] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_real_vec_init'_sdty[where p=p] ms_real_vec_init'_spec[OF vv]]])
    apply (elim conjE)
    apply (rule ini_step[OF I, where c="CAct"])
    by (auto simp: cs_init_def real.fp_def)
qed

lemma ini_wl:
  assumes I: "ini p D s0 s" and v: "IS_VALID(MsSolver_C) s0 p"
  shows "ms_watch_list_vec_init' (swl p) ∙ s ⦃λr t. ini p (insert CWl D) s0 t⦄"
proof -
  have vv: "IS_VALID(MsWatchListVec_C) s (swl p)" using solver_swl_valid v ini_valid[OF I] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_watch_list_vec_init'_sdty[where p=p] ms_watch_list_vec_init'_spec[OF vv]]])
    apply (elim conjE)
    apply (rule ini_step[OF I, where c="CWl"])
    by (auto simp: cs_init_def wl_rep_def wl_fp_def wlist.fp_def dest: wlist.rep_len)
qed

lemma ini_ar:
  assumes I: "ini p D s0 s" and v: "IS_VALID(MsSolver_C) s0 p"
  shows "ms_arena_init' (sar p) 0 ∙ s ⦃λr t. ini p (insert CAr D) s0 t⦄"
proof -
  have vv: "IS_VALID(MsArena_C) s (sar p)" using solver_sar_valid v ini_valid[OF I] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_arena_init'_sdty[where p=p] ms_arena_init'_spec[OF vv]]])
    apply (elim conjE)
    apply (rule ini_step[OF I, where c="CAr"])
    by (auto simp: cs_init_def)
qed

lemma ini_hp:
  assumes I: "ini p D s0 s" and v: "IS_VALID(MsSolver_C) s0 p"
  shows "ms_heap_init' (shp p) core.solver_var_order (PTR_COERCE(MsSolver_C → unit) p) ∙ s
           ⦃λr t. ini p (insert CHp D) s0 t⦄"
proof -
  have vv: "IS_VALID(MsHeap_C) s (shp p)" using solver_shp_valid v ini_valid[OF I] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_heap_init'_sdty[where p=p] ms_heap_init'_spec[OF vv]]])
    apply (elim conjE)
    apply (rule ini_step[OF I, where c="CHp"])
    by (auto simp: cs_init_def)
qed

lemma ded_ok_failed:
  "MsSolver_C.ok_C (dedicated_heap_MsSolver_C s p) = MsSolver_C.ok_C (heap_MsSolver_C s p)"
  "MsSolver_C.failed_C (dedicated_heap_MsSolver_C s p) = MsSolver_C.failed_C (heap_MsSolver_C s p)"
  by (simp_all add: heap_MsSolver_C_def)

lemma ini_start:
  assumes ae: "addr_eq x (heap_MsSolver_C s p)" and o: "MsSolver_C.ok_C x = 1" "MsSolver_C.failed_C x = 0"
  shows "ini p {} s (heap_MsSolver_C_map p (λ_. x) s)"
proof -
  let ?t = "heap_MsSolver_C_map p (λ_. x) s"
  have eq: "?t = dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old x)) s"
    by (rule heap_MsSolver_C_map_keep[OF ae])
  have rd: "heap_MsSolver_C ?t p = x" by (rule heap_MsSolver_C.read_write_same)
  have "lframe {ptr_val p} s ?t" unfolding eq by (rule lframe_ded_solver0)
  then have "lframe (ptr_span p) s ?t" by (rule lframe_mono) (use ptr_span_self[of p] in auto)
  then show ?thesis using o rd unfolding ini_def ded_ok_failed by (simp add: eq)
qed

lemmas ini_vcg =
  ini_ivec[where f=IAssigns, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IPolarity, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IDecision, simplified, THEN runs_to_weaken]
  ini_ivec[where f=ISeen, simplified, THEN runs_to_weaken]
  ini_ivec[where f=ILevels, simplified, THEN runs_to_weaken]
  ini_ivec[where f=ITrail, simplified, THEN runs_to_weaken]
  ini_ivec[where f=ITrailLim, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IDirties, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IStack, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IToclear, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IAssumptions, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IConflict, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IModel, simplified, THEN runs_to_weaken]
  ini_ivec[where f=IAddTmp, simplified, THEN runs_to_weaken]
  ini_cvec[where f=CReasons, simplified, THEN runs_to_weaken]
  ini_cvec[where f=CClauses, simplified, THEN runs_to_weaken]
  ini_cvec[where f=CLearnts, simplified, THEN runs_to_weaken]
  ini_act[THEN runs_to_weaken]
  ini_wl[THEN runs_to_weaken] ini_ar[THEN runs_to_weaken] ini_hp[THEN runs_to_weaken]

lemma solver_map_pe:
  assumes ae: "addr_eq (progress_estimate_C_update (λ_. heap_MsReal_C s (spe p)) x) (heap_MsSolver_C s p)"
  shows "heap_MsSolver_C_map p (λ_. x) s =
         heap_MsReal_C_update (λh. h(spe p := progress_estimate_C x))
           (dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old x)) s)"
  using ae unfolding heap_MsSolver_C_map_def addr_eq_def
  by (simp add: upd_triv heap_MsArena_C.write_same heap_MsHeap_C.write_same
                heap_MsWatchListVec_C.write_same heap_MsSolver_C_def heap_MsArena_C_def
                heap_MsHeap_C_def heap_MsWatchListVec_C_def)

lemma ini_final:
  assumes I: "ini p D s0 u" and D: "set comps ⊆ D" and v: "IS_VALID(MsSolver_C) s0 p"
    and ae: "addr_eq (progress_estimate_C_update (λ_. heap_MsReal_C u (spe p)) x) (heap_MsSolver_C u p)"
    and sc0: "MsSolver_C.ok_C (heap_MsSolver_C u p) = 1 ⟹ MsSolver_C.failed_C (heap_MsSolver_C u p) = 0 ⟹
              scalars_fields x (progress_estimate_C x) cs_init"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. x) u) p cs_init ∧
         sfp (heap_MsSolver_C_map p (λ_. x) u) p = ptr_span p ∧
         lframe (ptr_span p) s0 (heap_MsSolver_C_map p (λ_. x) u)"
proof -
  let ?t1 = "dedicated_heap_MsSolver_C_update (upd_fun p (λold. merge_addressable_fields old x)) u"
  let ?t = "heap_MsSolver_C_map p (λ_. x) u"
  have eq: "?t = heap_MsReal_C_update (λh. h(spe p := progress_estimate_C x)) ?t1"
    by (rule solver_map_pe[OF ae])
  have i: "heap_typing u = heap_typing s0" "lframe (ptr_span p) s0 u"
    "⋀c. crep u p c cs_init ∧ cfp u p c = fspan p c"
    "hfields u (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
    "MsIntVec_C.capacity_C (heap_MsIntVec_C u (ivp p ITrail)) = 0"
    using I D comps_all by (auto simp: ini_def)
  have sc: "scalars_fields x (progress_estimate_C x) cs_init"
    using I by (intro sc0) (simp_all add: ini_def ded_ok_failed)
  have f1: "lframe {ptr_val p} u ?t1" by (rule lframe_ded_solver0)
  have f2: "lframe (ptr_span (spe p)) ?t1 ?t"
    unfolding eq by (rule lframe_heap_MsReal_C_upd0) simp
  let ?A = "{ptr_val p} ∪ ptr_span (spe p)"
  have fr: "lframe ?A u ?t" using lframe_trans[OF f1 f2] .
  have ty: "heap_typing ?t = heap_typing u" by (simp add: eq)
  have Asub: "?A ⊆ ptr_span p" using spe_sub[of p] ptr_span_self[of p] by blast
  have dA: "?A ∩ fspan p c = {}" for c
    using ptr_val_notin_fspan[of p c] fspan_spe_disj[of p c] by blast
  have cr: "crep ?t p c cs_init ∧ cfp ?t p c = fspan p c" for c
    using crep_frame[OF conjunct1[OF i(3)] fr] i(3)[of c] dA[of c] by (simp add: Int_commute)
  have cb: "cblk ?t p c = {}" for c using cr[of c] by (simp add: cblk_def)
  have rd: "heap_MsSolver_C ?t p = x" by (rule heap_MsSolver_C.read_write_same)
  have pe: "heap_MsReal_C ?t (spe p) = progress_estimate_C x" by (simp add: eq)
  have dsj: "ptr_span (shp p) ∩ ?A = {}" "ptr_span (ivp p ITrail) ∩ ?A = {}"
    using dA[of CHp] dA[of "CI ITrail"] by auto
  have hf: "hfields ?t (shp p) = hfields u (shp p)"
    using fr dsj(1) by (simp add: lframe_def heaps_agree_def hfields_def)
  have tc: "heap_MsIntVec_C ?t (ivp p ITrail) = heap_MsIntVec_C u (ivp p ITrail)"
    using fr dsj(2) by (simp add: lframe_def heaps_agree_def)
  have rep: "solver_rep ?t p cs_init"
    unfolding solver_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSolver_C) ?t p" using v ty i(1) by simp
    show "crep ?t p c cs_init" for c using cr by simp
    show "OWN ?t p" by (simp add: OWN_def cb)
    show "scalars_rep ?t p cs_init"
      unfolding scalars_rep_def scalars_fields_heap[symmetric] rd pe by (rule sc)
    show "nv cs_init = length (ass cs_init)" by (simp add: cs_init_def)
    show "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C ?t (ivp p ITrail))) = tcap cs_init"
      using tc i(5) by (simp add: cs_init_def)
    show "hfields ?t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
      using hf i(4) by simp
  qed
  moreover have "sfp ?t p = ptr_span p" by (simp add: sfp_def cb)
  moreover have "lframe (ptr_span p) s0 ?t"
    using lframe_trans[OF i(2) fr] Asub by (auto elim: lframe_mono)
  ultimately show ?thesis by simp
qed

lemma comps_sub_all:
  "set comps ⊆ {CHp, CC CLearnts, CC CClauses, CWl, CAct, CC CReasons, CI IAddTmp, CI IModel,
     CI IConflict, CI IAssumptions, CI IToclear, CI IStack, CI IDirties, CI ITrailLim, CI ITrail,
     CI ILevels, CI ISeen, CI IDecision, CI IPolarity, CI IAssigns, CAr}"
  unfolding comps_def by simp

lemma ms_solver_init'_spec:
  assumes v: "IS_VALID(MsSolver_C) s p"
  shows "ms_solver_init' p ∙ s ⦃λr t. solver_rep t p cs_init ∧ sfp t p = ptr_span p ∧ lframe (ptr_span p) s t⦄"
  unfolding ms_solver_init'_def
  supply ini_vcg[runs_to_vcg]
  apply runs_to_vcg
     apply (rule v)
    apply (rule ini_start)
      apply (simp add: addr_eq_def heap_MsSolver_C.read_write_same)
     apply (simp add: heap_MsSolver_C.read_write_same)
    apply (simp add: heap_MsSolver_C.read_write_same)
   apply (rule v)
   apply (assumption | rule v)+
  apply (all ‹simp only: heap_MsSolver_C.read_write_same heap_MsSolver_C.write_comp o_def›)
  apply (all ‹(rule ini_final[THEN conjunct1] ini_final[THEN conjunct2, THEN conjunct1, unfolded solver_size]
                    ini_final[THEN conjunct2, THEN conjunct2, unfolded solver_size])?›)
  apply (all ‹(assumption | rule comps_sub_all | rule v | (simp add: addr_eq_def; fail) |
               (simp add: scalars_fields_def cs_init_def ihook_of_def; fail))?›)
  done

text ‹The freshly initialised solver is an API state for the empty formula
  and the initial state of Input_Steps' reachability relation.›
theorem ms_solver_init'_API:
  assumes v: "IS_VALID(MsSolver_C) s p"
  shows "ms_solver_init' p ∙ s ⦃λr t. solver_rep t p cs_init ∧ sfp t p = ptr_span p ∧
           lframe (ptr_span p) s t ∧ solver_wf cs_init ∧ API [] cs_init ∧ inp_reach Pr [] Api cs_init⦄"
  by (rule runs_to_weaken[OF ms_solver_init'_spec[OF v]]) (simp add: cs_init_wf cs_init_API cs_init_reach)

end
