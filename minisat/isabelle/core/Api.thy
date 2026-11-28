(* Layer 6 helpers: C-level specifications of the small API functions of
   core.c (budgets, interrupts, luby, progress estimate) over the
   AutoCorres2 abstraction. Floating-point results come from the opaque
   float unit and are left unconstrained; the interrupt hook is external. *)
theory Api
  imports Assign
begin

section ‹Scalar writes to the solver struct›

lemma solver_scalar_write:
  assumes rep: "solver_rep s p cs" and ae: "addr_eq x (heap_MsSolver_C s p)"
    and sc: "scalars_fields x (heap_MsReal_C s (spe p)) cs'"
    and oth: "⋀c u. crep u p c cs' = crep u p c cs"
    and nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. x) s) p cs' ∧
         sfp (heap_MsSolver_C_map p (λ_. x) s) p = sfp s p ∧
         lframe (ptr_span p) s (heap_MsSolver_C_map p (λ_. x) s)"
proof -
  have fr: "lframe (ptr_span p) s (heap_MsSolver_C_map p (λ_. x) s)"
    unfolding heap_MsSolver_C_map_keep[OF ae]
    by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  show ?thesis using solver_rep_scalar_write[OF rep ae sc oth nv tc] fr by simp
qed

lemma solver_failed_read: "solver_rep s p cs ⟹ (failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
  using solver_rep_scalars_heap by (simp add: scalars_fields_def)

section ‹Budgets and the asynchronous interrupt flag›

text ‹‹budget_at count delta› (two's-complement decoding of the wrapped sum)
  is abstracted by AutoCorres2 to ‹sint (count + word_of_int delta)›.›
definition budget_val :: "64 word ⇒ int ⇒ int" where
  "budget_val c d = sint (c + word_of_int d)"

lemma budget_guard:
  "- sint (w::64 word) ≤ LONG_MAX + 1 ∧ sint w ≤ LONG_MAX"
  using sint_ge[of w] sint_lt[of w] by (simp add: LONG_MAX_def)

lemma sint_scast64: "sint (SCAST(64 → 64 signed) w) = sint w"
  by (rule sint_up_scast) (simp add: is_up_def source_size target_size)

lemma ms_solver_set_conf_budget'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_set_conf_budget' p d ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sfp t p = sfp s p ∧ lframe (ptr_span p) s t ∧
          solver_rep t p (cs⦇ctr := (ctr cs)⦇conflict_budget := budget_val (conflicts (ctr cs)) d⦈⦈)⦄"
  unfolding ms_solver_set_conf_budget'_def budget_at'_def
  apply runs_to_vcg
  apply (simp add: solver_rep_valid[OF rep])
  apply (simp add: solver_failed_read[OF rep])
  apply (simp only: budget_guard obind_def oguard_def oreturn_def K_def if_True option.case
      option.inject simp_thms)
  apply runs_to_vcg
  subgoal premises P
  proof -
    let ?cs = "cs⦇ctr := (ctr cs)⦇conflict_budget := budget_val (conflicts (ctr cs)) d⦈⦈"
    note W = solver_scalar_write[OF rep, where cs'="?cs" and
      x="conflict_budget_C_update (λ_. SCAST(64 → 64 signed) (conflicts_C (heap_MsSolver_C s p) + word_of_int d))
          (heap_MsSolver_C s p)"]
    have nf: "¬ failed cs" using P solver_failed_read[OF rep] by simp
    have W': "solver_rep (heap_MsSolver_C_map p (λ_. conflict_budget_C_update
         (λ_. SCAST(64 → 64 signed) (conflicts_C (heap_MsSolver_C s p) + word_of_int d)) (heap_MsSolver_C s p)) s) p ?cs ∧
       sfp (heap_MsSolver_C_map p (λ_. conflict_budget_C_update
         (λ_. SCAST(64 → 64 signed) (conflicts_C (heap_MsSolver_C s p) + word_of_int d)) (heap_MsSolver_C s p)) s) p = sfp s p ∧
       lframe (ptr_span p) s (heap_MsSolver_C_map p (λ_. conflict_budget_C_update
         (λ_. SCAST(64 → 64 signed) (conflicts_C (heap_MsSolver_C s p) + word_of_int d)) (heap_MsSolver_C s p)) s)"
      by (rule W) (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in
            ‹simp_all add: addr_eq_def scalars_fields_def budget_val_def sint_scast64›)
    show ?thesis
      apply (simp only: comp_def option.inject simp_thms)
      apply runs_to_vcg
      using nf W' by simp_all
  qed
  done

text ‹One scalar write as a VCG step.›
lemma scalar_modify_vcg:
  assumes rep: "solver_rep s p cs" and ae: "addr_eq (f (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    and sc: "scalars_fields (f (heap_MsSolver_C s p)) (heap_MsReal_C s (spe p)) cs'"
    and oth: "⋀c u. crep u p c cs' = crep u p c cs"
    and nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap cs"
    and Q: "⋀t. solver_rep t p cs' ⟹ sfp t p = sfp s p ⟹ lframe (ptr_span p) s t ⟹ Q (Result ()) t"
  shows "modify (λs. heap_MsSolver_C_map p (λ_. f (heap_MsSolver_C s p)) s) ∙ s ⦃Q⦄"
  apply runs_to_vcg
  using solver_scalar_write[OF rep ae sc oth nv tc] Q by blast

lemma ms_solver_set_prop_budget'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_set_prop_budget' p d ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sfp t p = sfp s p ∧ lframe (ptr_span p) s t ∧
          solver_rep t p (cs⦇ctr := (ctr cs)⦇propagation_budget := budget_val (propagations (ctr cs)) d⦈⦈)⦄"
  unfolding ms_solver_set_prop_budget'_def budget_at'_def
  apply runs_to_vcg
  apply (simp add: solver_rep_valid[OF rep])
  apply (simp add: solver_failed_read[OF rep])
  apply (simp only: budget_guard obind_def oguard_def oreturn_def K_def if_True option.case
      option.inject simp_thms comp_def)
  apply (rule runs_to_bind)
   apply (rule scalar_modify_vcg[OF rep, where
       cs'="cs⦇ctr := (ctr cs)⦇propagation_budget := budget_val (propagations (ctr cs)) d⦈⦈"])
  using solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] solver_failed_read[OF rep]
  by (simp_all add: addr_eq_def scalars_fields_def budget_val_def sint_scast64)

lemma ms_solver_budget_off'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_budget_off' p ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sfp t p = sfp s p ∧ lframe (ptr_span p) s t ∧
          solver_rep t p (cs⦇ctr := (ctr cs)⦇propagation_budget := -1, conflict_budget := -1⦈⦈)⦄"
proof -
  let ?c1 = "cs⦇ctr := (ctr cs)⦇propagation_budget := -1⦈⦈"
  let ?c2 = "cs⦇ctr := (ctr cs)⦇propagation_budget := -1, conflict_budget := -1⦈⦈"
  define t1 where "t1 = heap_MsSolver_C_map p (λ_. propagation_budget_C_update (λ_. -1) (heap_MsSolver_C s p)) s"
  define t2 where "t2 = heap_MsSolver_C_map p (λ_. conflict_budget_C_update (λ_. -1) (heap_MsSolver_C t1 p)) s"
  have e2: "t2 = heap_MsSolver_C_map p (λ_. conflict_budget_C_update (λ_. -1) (heap_MsSolver_C t1 p)) t1"
    unfolding t2_def t1_def by simp
  have W1: "solver_rep t1 p ?c1 ∧ sfp t1 p = sfp s p ∧ lframe (ptr_span p) s t1"
    unfolding t1_def
    by (rule solver_scalar_write[OF rep])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  have r1: "solver_rep t1 p ?c1" using W1 by blast
  have W2: "solver_rep t2 p ?c2 ∧ sfp t2 p = sfp t1 p ∧ lframe (ptr_span p) t1 t2"
    unfolding e2
    by (rule solver_scalar_write[OF r1])
       (use solver_rep_scalars_heap[OF r1] solver_rep_nv[OF r1] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  have fr: "lframe (ptr_span p) s t2" using lframe_trans[OF conjunct2[OF conjunct2[OF W1]] conjunct2[OF conjunct2[OF W2]]] by simp
  show ?thesis
    unfolding ms_solver_budget_off'_def
    apply runs_to_vcg
    apply (simp_all only: t1_def[symmetric])
    apply (simp_all only: t2_def[symmetric])
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] W1 W2 fr
    by simp_all
qed

lemma ms_solver_interrupt'_spec:
  assumes rep: "solver_rep s p cs"
  shows "ms_solver_interrupt' p b ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sfp t p = sfp s p ∧ lframe (ptr_span p) s t ∧
          solver_rep t p (cs⦇cfg := (cfg cs)⦇asynch_interrupt := b ≠ 0⦈⦈)⦄"
proof -
  define t1 where "t1 = heap_MsSolver_C_map p (λ_. asynch_interrupt_C_update (λ_. b) (heap_MsSolver_C s p)) s"
  have W1: "solver_rep t1 p (cs⦇cfg := (cfg cs)⦇asynch_interrupt := b ≠ 0⦈⦈) ∧ sfp t1 p = sfp s p ∧ lframe (ptr_span p) s t1"
    unfolding t1_def
    by (rule solver_scalar_write[OF rep])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  show ?thesis
    unfolding ms_solver_interrupt'_def
    apply runs_to_vcg
    apply (simp_all only: t1_def[symmetric])
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] W1
    by simp_all
qed

section ‹Interrupt query and budget check›

text ‹The interrupt hook is external: ‹NULL› or the trusted
  ‹ms_external_interrupt_hook›, whose result is unconstrained (any
  ‹_Bool› byte, no state change; ‹Core_Abs›). Any other function address
  has no body (the call is undefined), so it is excluded by the
  configuration precondition ‹hook_ok›.›
definition hook_ok :: "cst ⇒ bool" where
  "hook_ok cs ⟷ int_hook (hooks cs) = IH_Null ∨ int_hook (hooks cs) = IH_External"

lemma solver_hook_read:
  assumes rep: "solver_rep s p cs"
  shows "(interrupt_hook_C (heap_MsSolver_C s p) = NULL) = (int_hook (hooks cs) = IH_Null)"
    "int_hook (hooks cs) = IH_External ⟹ interrupt_hook_C (heap_MsSolver_C s p) = core.ms_external_interrupt_hook"
    "(asynch_interrupt_C (heap_MsSolver_C s p) ≠ 0) = asynch_interrupt (cfg cs)"
proof -
  have h: "ihook_of (interrupt_hook_C (heap_MsSolver_C s p)) = int_hook (hooks cs)"
    and a: "(asynch_interrupt_C (heap_MsSolver_C s p) ≠ 0) = asynch_interrupt (cfg cs)"
    using solver_rep_scalars_heap[OF rep] by (simp_all add: scalars_fields_def)
  show "(interrupt_hook_C (heap_MsSolver_C s p) = NULL) = (int_hook (hooks cs) = IH_Null)"
    using h[symmetric] by (simp add: ihook_of_def)
  show "int_hook (hooks cs) = IH_External ⟹ interrupt_hook_C (heap_MsSolver_C s p) = core.ms_external_interrupt_hook"
    using h[symmetric] by (simp add: ihook_of_def split: if_splits)
  show "(asynch_interrupt_C (heap_MsSolver_C s p) ≠ 0) = asynch_interrupt (cfg cs)" by (rule a)
qed

lemma ms_solver_interrupted'_spec:
  assumes rep: "solver_rep s p cs" and hk: "hook_ok cs"
  shows "ms_solver_interrupted' p ∙ s ⦃λr t. t = s ∧
     (asynch_interrupt (cfg cs) ⟶ r = Result 1) ∧
     (¬ asynch_interrupt (cfg cs) ∧ int_hook (hooks cs) = IH_Null ⟶ r = Result 0) ∧
     (∃v. r = Result v)⦄"
  unfolding ms_solver_interrupted'_def
  apply runs_to_vcg
  using solver_rep_valid[OF rep] solver_hook_read[OF rep] hk
  by (auto simp: hook_ok_def interrupt_hook.𝒫_def map_of_default_def ms_external_interrupt_hook'_spec)

text ‹The budget condition of ‹ms_solver_within_budget› without the
  interrupt test.›
definition budget_ok :: "cst ⇒ bool" where
  "budget_ok cs ⟷
     (conflict_budget (ctr cs) < 0 ∨ conflicts (ctr cs) < word_of_int (conflict_budget (ctr cs))) ∧
     (propagation_budget (ctr cs) < 0 ∨ propagations (ctr cs) < word_of_int (propagation_budget (ctr cs)))"

lemma ms_solver_within_budget'_spec:
  assumes rep: "solver_rep s p cs" and hk: "hook_ok cs"
  shows "ms_solver_within_budget' p ∙ s ⦃λr t. t = s ∧ (r = Result 0 ∨ r = Result 1) ∧
     (r = Result 1 ⟶ ¬ failed cs ∧ ¬ asynch_interrupt (cfg cs) ∧ budget_ok cs) ∧
     (int_hook (hooks cs) = IH_Null ⟶
        (r = Result 1 ⟷ ¬ failed cs ∧ ¬ asynch_interrupt (cfg cs) ∧ budget_ok cs))⦄"
proof -
  have sc: "scalars_fields (heap_MsSolver_C s p) (heap_MsReal_C s (spe p)) cs" by (rule solver_rep_scalars_heap[OF rep])
  have cb: "SCAST(64 signed → 64) (conflict_budget_C (heap_MsSolver_C s p)) = word_of_int (conflict_budget (ctr cs))"
    "SCAST(64 signed → 64) (propagation_budget_C (heap_MsSolver_C s p)) = word_of_int (propagation_budget (ctr cs))"
    using sc by (simp_all add: scalars_fields_def scast_def)
  have rd: "sint (conflict_budget_C (heap_MsSolver_C s p)) = conflict_budget (ctr cs)"
    "sint (propagation_budget_C (heap_MsSolver_C s p)) = propagation_budget (ctr cs)"
    "conflicts_C (heap_MsSolver_C s p) = conflicts (ctr cs)"
    "propagations_C (heap_MsSolver_C s p) = propagations (ctr cs)"
    using sc by (simp_all add: scalars_fields_def)
  show ?thesis
    unfolding ms_solver_within_budget'_def
    supply runs_to_weaken[OF ms_solver_interrupted'_spec[OF rep hk], runs_to_vcg]
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] cb rd
    by (auto simp: budget_ok_def)
qed

section ‹‹ms_solver_luby››

text ‹Exponent of the Luby sequence (MiniSat's ‹luby(y, x)› returns
  ‹y ^ luby_exp x›): ‹luby_k x› is the size class of ‹x›, ‹luby_e› the
  descent of the second loop.›
definition luby_k :: "nat ⇒ nat" where
  "luby_k x = (LEAST k. x + 1 ≤ 2 ^ (k + 1) - 1)"

function luby_e :: "nat ⇒ nat ⇒ nat" where
  "luby_e k x = (if x = 2 ^ (k + 1) - 2 ∨ k = 0 then k else luby_e (k - 1) (x mod (2 ^ k - 1)))"
  by auto
termination by (relation "measure fst") auto

declare luby_e.simps [simp del]

definition luby_exp :: "nat ⇒ nat" where
  "luby_exp x = luby_e (luby_k x) x"

lemma pw1: "1 < (2::nat) ^ (k + 1)"
  using one_less_power[of "2::nat" "k + 1"] by simp

lemma pw_div: "((2::nat) ^ (k + 1) - 2) div 2 = 2 ^ k - 1"
proof -
  have "(2::nat) ^ (k + 1) - 2 = 2 * (2 ^ k - 1)" by (simp add: right_diff_distrib')
  then show ?thesis by simp
qed

lemma pw_nz: "k ≠ 0 ⟹ (2::nat) ^ k - 1 ≠ 0"
  using one_less_power[of "2::nat" k] by simp

lemma pw_step: "2 * ((2::nat) ^ (n + 1) - 1) + 1 = 2 ^ (Suc n + 1) - 1"
  by (induction n) auto

lemma ms_solver_luby'_spec:
  assumes v: "IS_VALID(MsReal_C) s out" and ib: "idx ≤ INT_MAX"
  shows "ms_solver_luby' bs idx out ∙ s ⦃λr t.
     if idx < 0 ∨ idx = INT_MAX then r = Result 0 ∧ t = s
     else r = Result 1 ∧ (∃w. t = heap_MsReal_C_update (λh. h(out := w)) s ∧
            (luby_exp (nat idx) = 0 ⟶ w = MsReal_C 0x3FF0000000000000))⦄"
proof (cases "idx < 0 ∨ idx = INT_MAX")
  case True then show ?thesis unfolding ms_solver_luby'_def by runs_to_vcg
next
  case False
  note nf = this
  have nf': "(idx < 0) = False" "(idx = INT_MAX) = False" using nf by simp_all
  define X where "X = nat idx"
  have X: "X < 2^31 - 1" "idx = int X" using False ib by (auto simp: X_def INT_MAX_def)
  have ux: "unat (word_of_int idx :: 32 word) = X" using X by (simp add: unat_of_nat_eq)
  have ux1: "unat (word_of_int idx + 1 :: 32 word) = X + 1"
    using X by (simp add: unat_of_nat_eq unat_word_ariths)
  have lk: "luby_k X = n" if "X + 1 ≤ 2 ^ (n + 1) - 1" "∀k<n. 2 ^ (k + 1) - 1 < X + 1" for n
    unfolding luby_k_def by (rule Least_equality) (use that in ‹auto simp: not_le[symmetric]›)
  show ?thesis
    unfolding ms_solver_luby'_def
    supply ms_real_pow'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_res'[where
        I="λ(sq, sz) t. t = s ∧ 0 ≤ sq ∧ sq ≤ 31 ∧ unat sz = 2 ^ (nat sq + 1) - 1 ∧
                        (∀k<nat sq. 2 ^ (k + 1) - 1 < X + 1)" and
        R="measure (λ((sq, sz), t). 32 - nat sq)"])
       apply simp
      apply simp
     subgoal premises P for qz t
     proof -
       obtain sq sz where qz: "qz = (sq, sz)" by (cases qz)
       have I: "t = s" "0 ≤ sq" "sq ≤ 31" "unat sz = 2 ^ (nat sq + 1) - 1" "∀k<nat sq. 2 ^ (k + 1) - 1 < X + 1"
         "X + 1 ≤ unat sz" using P qz by (simp_all add: word_less_nat_alt ux1 not_less)
       have k: "luby_k X = nat sq" by (rule lk) (use I(4,5,6) in simp_all)
       show ?thesis
         unfolding qz I(1) apply (simp only: prod.case case_exception_or_result_Result)
         apply runs_to_vcg
         apply (rule runs_to_whileLoop_exn[where
             I="λr t'. (∀sq' sz' x'. r = Result (sq', sz', x') ⟶ t' = s ∧ 0 ≤ sq' ∧ sq' ≤ 31 ∧
                         unat sz' = 2 ^ (nat sq' + 1) - 1 ∧ unat x' < unat sz' ∧ luby_e (nat sq') (unat x') = luby_exp X) ∧
                       (∀e. r ≠ Exn e)" and
             R="measure (λ((sq', sz', x'), t'). nat sq')"])
             apply simp
            subgoal using I(2,3,4,6) k ux by (simp add: luby_exp_def)
           subgoal premises E for qx t'
           proof -
             obtain sq' sz' x' where qx: "qx = (sq', sz', x')" by (cases qx)
             have J: "t' = s" "0 ≤ sq'" "unat sz' = 2 ^ (nat sq' + 1) - 1" "luby_e (nat sq') (unat x') = luby_exp X"
               "sz' - 1 = x'" using E qx by simp_all
             have sz0: "unat sz' ≠ 0" using J(3) pw1[of "nat sq'"] by linarith
             have "unat (sz' - 1) = unat sz' - 1" using sz0 by (simp add: unat_minus_one unat_eq_zero)
             then have "unat x' = 2 ^ (nat sq' + 1) - 2" using J(3,5) by simp
             then have le: "luby_exp X = nat sq'" using J(4) by (simp add: luby_e.simps)
             have c1: "nat sq' = 0 ⟹ sq' = 0" using J(2) by simp
             show ?thesis
               unfolding qx J(1) apply simp
               apply (unfold search_power'_def)
               apply runs_to_vcg
                      apply (simp_all only: v nf' simp_thms)
                subgoal by (rule exI[of _ "MsReal_C 0x3FF0000000000000"]) simp
               subgoal premises Q for v' va
               proof -
                 have "luby_exp (nat idx) ≠ 0" using le J(2) Q by (simp add: X_def)
                 then show ?thesis by (intro exI[of _ va]) simp
               qed
               done
           qed
          subgoal by simp
         subgoal premises B for qx t'
         proof -
           obtain sq' sz' x' where qx: "qx = (sq', sz', x')" by (cases qx)
           have J: "t' = s" "0 ≤ sq'" "sq' ≤ 31" "unat sz' = 2 ^ (nat sq' + 1) - 1" "unat x' < unat sz'"
             "luby_e (nat sq') (unat x') = luby_exp X" "sz' - 1 ≠ x'" using B qx by simp_all
           let ?k = "nat sq'"
           have sz0: "sz' ≠ 0" using J(4) pw1[of ?k] by (auto simp: unat_eq_zero)
           have us1: "unat (sz' - 1) = 2 ^ (?k + 1) - 2" using J(4) sz0 by (simp add: unat_minus_one)
           have xne: "unat x' ≠ 2 ^ (?k + 1) - 2" using J(7) us1 by (metis word_unat.Rep_inject)
           have k0: "?k ≠ 0"
           proof
             assume "?k = 0"
             then have "unat x' = 0" using J(4,5) by simp
             then show False using xne ‹?k = 0› by simp
           qed
           have u2: "unat (sz' - 1 >> 1) = 2 ^ ?k - 1"
             using us1 pw_div[of ?k] by (simp add: shiftr_div_2n')
           have nz: "sz' - 1 >> 1 ≠ 0" using u2 pw_nz[OF k0] by (metis unat_0)
           have xm: "unat (x' mod (sz' - 1 >> 1)) = unat x' mod (2 ^ ?k - 1)" using u2 by (simp add: unat_mod)
           have ml: "unat x' mod (2 ^ ?k - 1) < 2 ^ ?k - 1" by (rule mod_less_divisor) (use pw_nz[OF k0] in simp)
           have le: "luby_e (?k - 1) (unat x' mod (2 ^ ?k - 1)) = luby_exp X"
             using J(6) xne k0 by (subst (asm) luby_e.simps) simp
           have nk: "nat (sq' - 1) = ?k - 1" using J(2) by simp
           have nk1: "nat (sq' - 1) + 1 = ?k" using k0 nk by simp
           have g1: "unat (sz' - 1 >> 1) = 2 ^ (nat (sq' - 1) + 1) - 1" unfolding nk1 by (rule u2)
           have g2: "unat (x' mod (sz' - 1 >> 1)) < unat (sz' - 1 >> 1)" using xm ml u2 by simp
           have g3: "luby_e (nat (sq' - 1)) (unat (x' mod (sz' - 1 >> 1))) = luby_exp X" unfolding xm nk by (rule le)
           have sq0: "sq' ≠ 0" using k0 by auto
             have ri: "- INT_MAX - 1 < sq'" "sq' ≤ INT_MAX + 1" "0 ≤ sq' - 1" "sq' - 1 ≤ 31" "nat (sq' - 1) < nat sq'"
               using J(2,3) sq0 by (simp_all add: INT_MAX_def)
             show ?thesis
             unfolding qx J(1) apply (simp only: prod.case case_exception_or_result_Result) apply runs_to_vcg
             using nz sq0 ri g1 g2 g3 by simp_all
         qed
         done
     qed
    subgoal premises P for qz t
    proof -
      obtain sq sz where qz: "qz = (sq, sz)" by (cases qz)
      have I: "t = s" "0 ≤ sq" "sq ≤ 31" "unat sz = 2 ^ (nat sq + 1) - 1" "∀k<nat sq. 2 ^ (k + 1) - 1 < X + 1"
        "unat sz < X + 1" using P qz by (simp_all add: word_less_nat_alt ux1)
      have k30: "nat sq ≤ 29"
      proof (rule ccontr)
        assume "¬ nat sq ≤ 29"
        then have "2 ^ 31 ≤ (2::nat) ^ (nat sq + 1)" by (intro power_increasing) simp_all
        then show False using I(4,6) X(1) by simp
      qed
      have pw: "(2::nat) ^ (nat sq + 2) ≤ 2 ^ 31" using k30 by (intro power_increasing) simp_all
      have u2: "unat (2 * sz + 1) = 2 ^ (nat (sq + 1) + 1) - 1"
      proof -
        have "2 * unat sz + 1 < 2 ^ 32" using I(4) pw by simp
        then have "unat (2 * sz + 1) = 2 * unat sz + 1" by (simp add: unat_word_ariths)
        also have "… = 2 ^ (nat (sq + 1) + 1) - 1"
        proof -
          have n1: "nat (sq + 1) = Suc (nat sq)" using I(2) by simp
          show ?thesis unfolding I(4) n1 by (rule pw_step)
        qed
        finally show ?thesis .
      qed
      have lt: "∀k<nat (sq + 1). 2 ^ (k + 1) - 1 < X + 1" using I(2,4,5,6) by (auto simp: nat_add_distrib less_Suc_eq)
      show ?thesis unfolding qz I(1) apply simp apply runs_to_vcg using I(2) k30 u2 lt by (auto simp: INT_MAX_def)
    qed
    done
qed

section ‹‹ms_solver_progress_estimate››

text ‹Memory safety and frame only: the estimate is a float-unit value and is
  left unconstrained. The output cell is outside the solver footprint (the
  call in ‹ms_solver_search› that targets ‹&solver->progress_estimate›
  needs a separate write lemma for that addressable field).›
lemma ms_solver_progress_estimate'_spec:
  assumes rep: "solver_rep s p cs" and v: "IS_VALID(MsReal_C) s out"
  shows "ms_solver_progress_estimate' p out ∙ s ⦃λr t.
     (r = Result 1 ∧ (∃w. t = heap_MsReal_C_update (λh. h(out := w)) s)) ∨
     (r = Result 0 ∧ Dead t p ∧ lframe (ptr_span p) s t)⦄"
proof -
  let ?tl = "MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p ITrailLim))"
  have rd: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p ITrailLim)) +⇩p int k))" if "k < length (tlim cs)" for k
    using solver_ivec_read[OF rep, of "int k" ITrailLim] that by simp
  have sz: "unat ?tl = length (tlim cs)"
    using int.rep_len[OF conjunct1[OF solver_rep_ivec_rep[OF rep, of ITrailLim]]] by simp
  note fail = runs_to_weaken[OF solver_fail'_spec[OF rep]]
  show ?thesis
    unfolding ms_solver_progress_estimate'_def
    supply ms_real_pow'_spec[THEN iffD2, OF allI, runs_to_vcg] ms_real_add_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
      apply (simp add: solver_rep_valid[OF rep])
     apply (rule fail) apply simp
    subgoal premises P for n fac
      apply (rule runs_to_whileLoop_exn[where
          I="λr u. (∀b i pr. r = Result (b, i, pr) ⟶ u = s ∧ unat i ≤ unat ?tl + 1) ∧
                   (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ lframe (ptr_span p) s u)" and
          R="measure (λ((b, i, pr), u). unat ?tl + 1 - unat i)"])
          apply simp
         apply simp
        subgoal for bip u by (cases bip) (simp, runs_to_vcg, use v in auto)
       subgoal by auto
      subgoal premises B for bip u
      proof -
        obtain b i pr where bip: "bip = (b, i, pr)" by (cases bip)
        have J: "u = s" "i ≤ ?tl" using B bip by (simp_all add: word_le_nat_alt)
        have tlb: "unat ?tl ≤ 0x7FFFFFFF" using P(2) by (simp add: word_le_nat_alt not_less)
        have il: "unat i ≤ unat ?tl" using J(2) by (simp add: word_le_nat_alt)
        have i1: "unat (i + 1) = unat i + 1" using il tlb by (simp add: unat_word_ariths)
        have rdi: "i ≠ ?tl ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p ITrailLim)) +⇩p uint i))"
        proof -
          assume ne: "i ≠ ?tl"
          have "unat i ≠ unat ?tl" using ne by (metis word_unat_eq_iff)
          then have "unat i < length (tlim cs)" using il sz by (metis le_neq_implies_less)
          then show ?thesis unfolding uint_nat by (rule rd)
        qed
        show ?thesis
          unfolding bip J(1) apply (simp only: prod.case)
          apply (unfold search_power'_def)
          supply runs_to_weaken[OF solver_fail'_spec[OF rep], runs_to_vcg]
          apply runs_to_vcg
          using rdi i1 il tlb by (auto simp: word_le_nat_alt)
      qed
      done
    done
qed

end
