(* WP5 Simp_Solve (isabelle/SIMP_PLAN.md): ms_simp_solve' and
   ms_simp_solve_limited' (c/minisat_simp.c:936-975) in the CLI/client shape
   (simplify ≠ 0, turn_off ≠ 0): freeze the assumption variables, eliminate
   with turn-off (Simp_Eliminate2.ms_simp_eliminate'_spec), the core solve on
   the turned-off base from API0 (Solve_Intr, finding F-E1: no interrupt
   premise), model extension (Simp_Extend), unfreeze. *)
theory Simp_Solve
  imports Simp_Eliminate2 Solve_Intr Simp_SolveSk
begin

section ‹Pure glue›

text ‹After the turn-off the core API invariant holds up to the empty
  propagation queue, whether or not an interrupt was recorded (F-E1).›
theorem eo_off_API0:
  assumes p: "eo_off_post ss S" and li: "linv F (sv ss)" and okS: "ok (sb ss)" and dc: "sdc ss"
    and lr: "lrn (sb ss) = []" and tl: "tlim (sb ss) = []"
  shows "API0 (scur ss) (sb S)" "scur S = scur ss" "sv S = sv ss" "linv F (sv S)"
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
  show "API0 (scur ss) (sb S)"
    unfolding API0_def using P(1) P(5) tl ai dcS by simp
qed

text ‹Freezing a non-eliminated variable keeps the loop invariant.›
lemma einv_frz:
  assumes I: "einv H F ss" and fe: "nat v ∉ selim ss"
  shows "einv H F (sfrz_eff ss v 1)"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have so: "simp_wf_occ H F R X Z (sfrz_eff ss v 1)"
    using simp_wf_occ_frozen[OF D(1), where fz=1 and v=v and HS="s_eheap ss" and IX="s_eix ss"] fe by (simp add: sfrz_eff_def)
  have "simp_wf_full H F R X Z (sfrz_eff ss v 1)"
    by (rule simp_wf_fullI[OF so]) (use D(2) in ‹auto simp: simp_lens_def sfrz_eff_def›)
  then have "simp_wf_full2 H F R X Z (sfrz_eff ss v 1)"
    using w by (auto simp: simp_wf_full2_def qnt_def sfrz_eff_def)
  then show ?thesis using I
    by (auto simp: einv_def ebase_def sdc_def selim_def ebfree_def slcl_def slive_def sfrz_eff_def)
qed

text ‹SAT: the core model of the current formula, extended by the
  elimination records, is a total model of the original formula and of the
  assumptions whose variables are not eliminated.›
theorem simp_sat_final:
  assumes li: "linv F (sv S0)" and dc: "sdc S0" and sp: "solve_post (scur S0) A SR_True c"
    and nv: "nv c = nv (sb S0)" and dec: "dec c = dec (sb S0)"
    and ae: "∀a∈set A. lit_var a ∉ selim S0"
  shows "length (ext (s_ecl S0) (model c)) = nv (sb S0)" "∀u<nv (sb S0). ext (s_ecl S0) (model c) ! u ∈ {0, 1}"
    "models (asg (ext (s_ecl S0) (model c))) F" "∀a∈set A. lit_true (asg (ext (s_ecl S0) (model c))) a"
proof -
  let ?M = "model c"
  have lm: "length ?M = nv c" and m3: "∀v<nv c. ?M ! v ∈ {0, 1, 2}" and md: "∀v<nv c. dec c ! v = 1 ⟶ ?M ! v ≠ 2"
    and S: "⋀σ. (∀v<nv c. ?M ! v ≠ 2 ⟶ σ v = (?M ! v = 0)) ⟹ models σ (scur S0) ∧ (∀a∈set A. lit_true σ a)"
    using sp by (simp_all add: solve_post_def)
  have ag: "∀v<nv c. ?M ! v ≠ 2 ⟶ asg ?M v = (?M ! v = 0)" using lm by (simp add: asg_def)
  note SM = S[OF ag]
  have d: "dfd (vn (sv S0)) (velim (sv S0)) ?M"
    using lm m3 md dc nv dec by (auto simp: dfd_def sv_def sdc_def)
  have m: "models (asg ?M) (vcur (sv S0))" using SM by (simp add: sv_def)
  note T = simp_sat_transfer[OF li d m]
  show "length (ext (s_ecl S0) ?M) = nv (sb S0)" using T(3) lm nv by (simp add: sv_def)
  show "∀u<nv (sb S0). ext (s_ecl S0) ?M ! u ∈ {0, 1}" using T(2) by (simp add: sv_def)
  show "models (asg (ext (s_ecl S0) ?M)) F" using T(1) by (simp add: sv_def)
  show "∀a∈set A. lit_true (asg (ext (s_ecl S0) ?M)) a" using T(4) SM ae by (simp add: sv_def)
qed

text ‹UNSAT under the assumptions.›
lemma simp_unsat_final:
  assumes li: "linv F (sv S0)" and u: "¬ sat_under (scur S0) A"
  shows "¬ sat_under F A"
  using simp_unsat_transfer[OF li] u unfolding sv_def by simp blast

section ‹Folding ‹ms_simp_solve'››

definition frz_chk :: "MsSimpSolver_C ptr ⇒ int ⇒ ('e + unit, unit, lifted_globals) exn_monad" where
  "frz_chk solver literal ≡ do {
        ret ← liftE (condition (λs. literal < 0)
                       (return (1::int))
                       (do {
                          ret'_Bool'1 ← simp_var' solver (literal sdiv 2);
                          return (if ret'_Bool'1 = 0 then 1 else 0)
                        }));
        ret ←
          liftE
           (condition (λs. ret ≠ 0)
              (return ret)
              (do {
                 x ← guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                 guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s solver))) (literal sdiv 2)));
                 gets (λs. if heap_w32 s (cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s solver))) (literal sdiv 2)) ≠ 0
                       then (1::int) else 0)
               }));
        unless (ret = 0) (throw (Inr ()))
     }"

definition frz_one :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ int ⇒ ('e + unit, unit, lifted_globals) exn_monad" where
  "frz_one solver ef var ≡ do {
        liftE
         (do {
            guard (λs. IS_VALID(MsSimpSolver_C) s solver);
            guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver))) var))
          });
        condition (λs. heap_w32 s (cell (MsIntVec_C.data_C (frozen_C (heap_MsSimpSolver_C s solver))) var) = 0)
          (do {
             ret'_Bool'1 ← liftE (ms_simp_set_frozen' solver var 1);
             ret ←
               liftE (condition (λs. ret'_Bool'1 = 0)
                        (return (1::int))
                        (do {
                           ret'_Bool'2 ← ms_vec_push' ef var;
                           return (if ret'_Bool'2 = 0 then 1 else 0)
                         }));
             unless (ret = 0) (throw (Inr ()))
           })
          skip
     }"

definition ss_frz :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ ('e + unit, 64 word, lifted_globals) exn_monad" where
  "ss_frz solver ef ≡ whileLoop (λi s. i < MsIntVec_C.size_C (assumptions_C (heap_MsSolver_C s (bp solver))))
  (λi. do {
        liftE
         (do {
            guard (λs. IS_VALID(MsSolver_C) s (bp solver));
            guard
             (λs. IS_VALID(32 word) s
                   (cell (MsIntVec_C.data_C (assumptions_C (heap_MsSolver_C s (bp solver)))) (uint i)))
          });
        literal ←
          gets (λs. sint (heap_w32 s (cell (MsIntVec_C.data_C (assumptions_C (heap_MsSolver_C s (bp solver)))) (uint i))));
        liftE (do {
                 guard (λs. - INT_MAX - 1 ≤ literal sdiv 2);
                 guard (λ_. literal sdiv 2 ≤ INT_MAX)
               });
        frz_chk solver literal;
        frz_one solver ef (literal sdiv 2);
        liftE (do {
                 guard (λs. IS_VALID(MsSolver_C) s (bp solver));
                 return (i + 1)
               })
      })
 0"

definition ss_unfrz :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ ('e + unit, 64 word, lifted_globals) exn_monad" where
  "ss_unfrz solver ef ≡ whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s ef))
  (λi. do {
        liftE
         (do {
            guard (λs. IS_VALID(MsIntVec_C) s ef);
            guard (λs. IS_VALID(32 word) s (cell (Input.ldata s ef) (uint i)))
          });
        var ← gets (λs. sint (heap_w32 s (cell (Input.ldata s ef) (uint i))));
        ret'_Bool'1 ← liftE (ms_simp_set_frozen' solver var 0);
        when (ret'_Bool'1 = 0) (throw (Inr ()));
        liftE (do {
                 guard (λs. IS_VALID(MsIntVec_C) s ef);
                 return (i + 1)
               })
      })
 0"


definition ss_elim :: "MsSimpSolver_C ptr ⇒ 8 word ⇒ MsLbool_C ptr ⇒ ('e + unit, unit, lifted_globals) exn_monad" where
  "ss_elim solver turn_off result ≡ heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV) (λconsistent. do {
     ret'_Bool'1 ← liftE (ms_simp_eliminate' solver turn_off consistent);
     when (ret'_Bool'1 = 0) (throw (Inr ()));
     liftE (do {
        guard (λs. IS_VALID(8 word) s consistent);
        b ← gets (λs. heap_w8 s consistent);
        ret ← return (ms_lbool_from_bool' b);
        guard (λs. IS_VALID(MsLbool_C) s result);
        modify (heap_MsLbool_C_update (λh. h(result := ret)))
     })
   })"

definition ss_mid :: "MsSimpSolver_C ptr ⇒ MsLbool_C ptr ⇒ ('e + unit, unit, lifted_globals) exn_monad" where
  "ss_mid solver result ≡ do {
     guard (λs. IS_VALID(MsLbool_C) s result);
     a ← gets (λs. heap_MsLbool_C s result);
     called_core ← return (ms_lbool_equal' a (MsLbool_C 0));
     reta ← liftE (condition (λs. called_core ≠ 0)
                     (do { ret'_Bool'1 ← ms_solver_solve' (bp solver) result;
                           return (if ret'_Bool'1 = 0 then (1::int) else 0) })
                     (return 0));
     unless (reta = 0) (throw (Inr ()));
     reta ← liftE (do {
        guard (λs. called_core = 0 ⟶ IS_VALID(MsSolver_C) s (bp solver));
        gets (λs. if called_core = 0 ∧ 1 ≤ sint (verbosity_C (heap_MsSolver_C s (bp solver))) then (1::int) else 0)
      });
     reta ← liftE (unless (reta = 0) ms_report_rule');
     guard (λs. IS_VALID(MsLbool_C) s result);
     a ← gets (λs. heap_MsLbool_C s result);
     ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
     reta ← liftE (condition (λs. ret'_Bool'1 ≠ 0)
                     (do { ret'_Bool'2 ← ms_simp_extend_model' solver;
                           return (if ret'_Bool'2 = 0 then (1::int) else 0) })
                     (return 0));
     unless (reta = 0) (throw (Inr ()))
   }"

definition ss_fin :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ MsLbool_C ptr ⇒
                      (8 word + unit, unit, lifted_globals) exn_monad" where
  "ss_fin solver ef out result ≡ do {
     ret ← liftE (ms_vec_clear' ef 1);
     liftE (do { guard (λs. IS_VALID(MsLbool_C) s out); guard (λs. IS_VALID(MsLbool_C) s result) });
     modify (heap_MsLbool_C_update (λa. a(out := a result)));
     throw (Inl 1)
   }"

lemma ss_unfold: "ms_simp_solve' solver simplify turn_off out = do {
   guard (λs. IS_VALID(MsSimpSolver_C) s solver);
   guard (λs. IS_VALID(MsSolver_C) s (bp solver));
   condition (λs. failed_C (heap_MsSolver_C s (bp solver)) ≠ 0) (return 0)
    (heap_MsIntVec_C.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λef. do {
       ret ← ms_vec_init' ef;
       heap_MsLbool_C.guard_with_fresh_stack_ptr 1 (λta. {[MsLbool_C 0]}) (λresult. do {
          ret ← gets (λs. simplify ≠ 0 ∧ use_simplification_C (heap_MsSimpSolver_C s solver) ≠ 0);
          finally (do {
             try (do {
               when ret (do { i ← ss_frz solver ef; ss_elim solver turn_off result });
               ss_mid solver result;
               when ret (do { guard (λs. IS_VALID(MsIntVec_C) s ef); i ← ss_unfrz solver ef; skip });
               ss_fin solver ef out result
             });
             ret ← liftE (ms_vec_clear' ef 1);
             liftE (solver_fail' (bp solver)) >>= throw
          })
       })
    }))
  }"
  unfolding ms_simp_solve'_def ss_frz_def frz_chk_def frz_one_def ss_elim_def ss_mid_def ss_unfrz_def ss_fin_def
  by (simp add: bind_assoc)



section ‹The core solve on the turned-off base, lifted›

text ‹Partial frame of the core solve on the simplifier (the simp scalars and
  the side condition are kept); discharged by ‹Simp_SolveSk›.›
definition solve_sk_hyp :: "MsSimpSolver_C ptr ⇒ bool" where
  "solve_sk_hyp q ⟷ (∀s rp. sdisj q s ⟶ ms_solver_solve' (bp q) rp ∙ s ?⦃λ_ t. sskeep q s t⦄)"

lemma solve_sk_hyp_holds: "solve_sk_hyp q"
  unfolding solve_sk_hyp_def by (blast intro: ms_solver_solve'_sk[OF sskeep_refl])

lemma simp_core_solve:
  assumes r: "sr.simp_rep t q S" and sd: "sdisj q t" and api: "API0 F0 (sb S)" and al: "length (asm (sb S)) < 2^30"
    and lo: "ssloc q t (ptr_span rp)" and rv: "root_ptr_valid (heap_typing t) rp"
    and SK: "solve_sk_hyp q"
  shows "ms_solver_solve' (bp q) rp ∙ t ⦃λres u. smstep q t (ptr_span rp) u ∧ sskeep q t u ∧
     (∀x∈ptr_span rp. heap_typing u x = heap_typing t x) ∧
     ((res = Result 0 ∧ Dead u (bp q)) ∨
      (res = Result 1 ∧ (∃c' sr'. sr.simp_rep u q (S⦇sb := c'⦈) ∧ solve_post F0 (asm (sb S)) sr' c' ∧
                                  heap_MsLbool_C u rp = sres_enc sr')))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have xo: "xloc t (bp q) (ptr_span rp)" using ssloc_sloc[OF lo] by (simp add: sloc_xloc)
  note B = ms_solver_solve'_spec0[OF rb api al xo rv]
  have K: "ms_solver_solve' (bp q) rp ∙ t ?⦃λ_ u. sskeep q t u⦄" using SK sd by (simp add: solve_sk_hyp_def)
  note L = lift_base[OF r sd B K ssloc_sofp[OF lo]]
  show ?thesis
    apply (rule runs_to_weaken[OF L])
    apply (elim conjE)
    subgoal for res u
      unfolding solveR_def
      apply (elim disjE conjE exE)
      subgoal by blast
      subgoal premises P for c' sr'
      proof -
        have w: "solver_wf c'" using P by (simp add: solve_post_def API_def)
        have h0: "coll_hook (hooks c') = 0" using w by (simp add: solver_wf_def W11_def)
        have "sr.simp_rep u q (S⦇sb := c'⦈)"
          using sr.simp_rep_core_step[OF r _ _ ssloc_sofp[OF lo] sskeep_ssded, of u c'] P h0 by blast
        then show ?thesis using P by blast
      qed
      done
    done
qed

section ‹Model extension after a SAT answer›

text ‹A total model of ‹F› and the assumptions ‹A› on ‹n› variables.›
definition total_sat :: "formula ⇒ lit list ⇒ nat ⇒ int list ⇒ bool" where
  "total_sat F A n M ⟷ length M = n ∧ (∀u<n. M ! u ∈ {0, 1}) ∧ models (asg M) F ∧ (∀a∈set A. lit_true (asg M) a)"

lemma simp_extend_sat:
  assumes r: "sr.simp_rep u q (S⦇sb := c'⦈)" and sp: "solve_post (scur S0) A SR_True c'"
    and eo: "eo_off_post S0 S" and I0: "einv H F S0" and ok0: "ok (sb S0)"
    and nv: "nv c' = nv (sb S)" and dec: "dec c' = dec (sb S)" and ae: "∀a∈set A. lit_var a ∉ selim S0"
  shows "ms_simp_extend_model' q ∙ u ⦃λres w. simp_step q u w ∧
     ((res = Result 0 ∧ sr.SDead w q ∧ (∃S'. sr.simp_rep w q S')) ∨
      (res = Result 1 ∧ (∃S'. sr.simp_rep w q S' ∧ sb S' = c'⦇model := ext (s_ecl S0) (model c')⦈ ∧
                             S' = S⦇sb := sb S'⦈ ∧ total_sat F A (nv (sb S0)) (model (sb S'))))) ⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z S0" using I0 unfolding einv_def ebase_def by blast
  have si: "simp_inv F S0"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF simp_wf_full2D(1)[OF w]]]] .
  have li: "linv F (sv S0)" using si ok0 by (simp add: simp_inv_def)
  have dc: "sdc S0" using I0 by (simp add: einv_def)
  have E: "nv (sb S) = nv (sb S0)" "dec (sb S) = dec (sb S0)" "s_ecl S = s_ecl S0"
    using eo by (simp_all add: eo_off_post_def)
  note T = simp_sat_final[OF li dc sp _ _ ae]
  have nf: "¬ failed c'" using sp by (simp add: solve_post_def API_def solver_wf_def W0_def)
  have ts: "total_sat F A (nv (sb S0)) (ext (s_ecl S0) (model c'))"
    using T[of] nv dec E unfolding total_sat_def by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_extend_model'_spec[OF r]])
    using nf ts E by (auto simp: sfailed_def)
qed


section ‹Stack cells›

lemma er_cellL:
  fixes u t :: lifted_globals and mp :: "MsLbool_C ptr" and vs1 d1
  defines "S1 ≡ heap_MsLbool_C.stack_ptr_acquire 1 vs1 mp d1 u"
  defines "T ≡ heap_MsLbool_C.stack_ptr_release 1 mp t"
  assumes al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)"
    and r: "sr.simp_rep u q ss" and sd: "sdisj q u"
  shows "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q ∧ sdisj q S1 ∧ root_ptr_valid (heap_typing S1) mp ∧
         (∀a∈ptr_span mp. a ∉ sr.ssfp S1 q ∧ fst (heap_typing S1 a) ∧ a ∉ stack_free (heap_typing S1))"
    and "otykD q S1 t ⟹ root_ptr_valid (heap_typing t) mp"
    and "sdisj q t ⟹ otykD q S1 t ⟹ sdisj q T"
    and "sdisj q t ⟹ otyk q S1 t ⟹ sr.simp_rep t q S ⟹ sr.simp_rep T q S ∧ otyk q u T"
    and "sdisj q t ⟹ otykD q S1 t ⟹ Dead t (bp q) ⟹ Dead T (bp q) ∧ otykD q u T"
    and "sdisj q t ⟹ otykD q S1 t ⟹ lframe (ptr_span mp) t T"
    and "otyk q u S1"
proof -
  note sf1 = stack_alloc_facts[OF al1]
  have fr1: "lframe (ptr_span mp) u S1" and ty1: "heap_typing S1 = d1"
    using lbool_stack_acquire[OF al1, of vs1] by (simp_all add: S1_def)
  have dss: "ptr_span mp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf1(2) by blast
  have R1: "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
  have rv1: "root_ptr_valid (heap_typing S1) mp" using sf1(3) ty1 by simp
  have nsb1: "typ_uinfo_t TYPE(MsLbool_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have k1: "sdisj q S1" unfolding S1_def using sskeep_sdisj[OF sk_acq_MsLbool_C[OF sskeep_refl[OF sd] al1]] by blast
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
    have lr: "lframe (ptr_span mp) t T" unfolding T_def by (rule lbool_stack_release_local[OF al1]) (use cty ty1 in simp)
    have kT: "sdisj q T" unfolding T_def by (rule ec_sdisj_release[OF kt sd al1]) (simp_all add: heap_MsLbool_C.stack_ptr_release_def fold_keep)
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
qed

section ‹Frame facts the existing specs do not export (open hypotheses)›

text ‹G-NV: the core solve keeps the number of variables and the decision
  flags (no callee of ‹ms_solver_solve› writes them).  ‹solveR›/‹solve_post›
  relate the result state only to the formula, not to the entry state, so
  ‹simp_sat_final› (totality through ‹linv›'s I2, which needs every
  non-eliminated variable defined) cannot be applied without it.  To be
  discharged by threading ‹nv›/‹dec› through the Search2/Search3 specs.›
definition solve_nd_hyp :: "MsSimpSolver_C ptr ⇒ bool" where
  "solve_nd_hyp q ⟷ (∀s cs F0 rp. solver_rep s (bp q) cs ⟶ API0 F0 cs ⟶ length (asm cs) < 2^30 ⟶
     xloc s (bp q) (ptr_span rp) ⟶ root_ptr_valid (heap_typing s) rp ⟶
     ms_solver_solve' (bp q) rp ∙ s ?⦃λr t. r = Result 1 ⟶
        (∀c'. solver_rep t (bp q) c' ⟶ nv c' = nv cs ∧ dec c' = dec cs)⦄)"

lemma simp_core_solve2:
  assumes r: "sr.simp_rep t q S" and sd: "sdisj q t" and api: "API0 F0 (sb S)" and al: "length (asm (sb S)) < 2^30"
    and lo: "ssloc q t (ptr_span rp)" and rv: "root_ptr_valid (heap_typing t) rp" and ND: "solve_nd_hyp q"
  shows "ms_solver_solve' (bp q) rp ∙ t ⦃λres u. smstep q t (ptr_span rp) u ∧ sdisj q u ∧
     (∀x∈ptr_span rp. heap_typing u x = heap_typing t x) ∧
     ((res = Result 0 ∧ Dead u (bp q)) ∨
      (res = Result 1 ∧ (∃c' sr'. sr.simp_rep u q (S⦇sb := c'⦈) ∧ solve_post F0 (asm (sb S)) sr' c' ∧
                                  nv c' = nv (sb S) ∧ dec c' = dec (sb S) ∧
                                  heap_MsLbool_C u rp = sres_enc sr')))⦄"
proof -
  have xo: "xloc t (bp q) (ptr_span rp)" using ssloc_sloc[OF lo] by (simp add: sloc_xloc)
  note NDp = ND[unfolded solve_nd_hyp_def, rule_format, OF sr.simp_rep_base[OF r] api al xo rv]
  note C = runs_to_partial_runs_to_fuse[OF NDp simp_core_solve[OF r sd api al lo rv solve_sk_hyp_holds]]
  show ?thesis
  proof (rule runs_to_weaken[OF C], goal_cases)
    case (1 res u)
    then show ?case using sskeep_sdisj sr.simp_rep_base by fastforce
  qed
qed

text ‹G-FR (new): the value frame of the elimination.  ‹me_post› only keeps
  the typing outside the footprint (‹otyk›), not the contents, so the local
  vector ‹extra_frozen› of ‹ms_simp_solve› (read again by the unfreeze loop)
  is not known to survive ‹ms_simp_eliminate›.  The step relation ‹nstep›
  with the output cell is what the subsumption and strengthening specs
  already give (‹fstepG›/‹bsubf_hyp›); the elimination specs need the same.
  The second conjunct (a dead base comes with result 0) tightens the first
  disjunct of ‹me_post› (‹∃e. res = Result e›).›
definition elim_fr_hyp :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ bool" where
  "elim_fr_hyp q H F ⟷ (∀s ss turn_off out. sr.simp_rep s q ss ⟶ sdisj q s ⟶ einv H F ss ⟶ ocell q s out ⟶
     ms_simp_eliminate' q turn_off out ∙ s ?⦃λr t. ofr q (ptr_span out) s t ∧ (Dead t (bp q) ⟶ r = Result 0)⦄)"

theorem elim_fr_hyp_holds:
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
  shows "elim_fr_hyp q H F"
  unfolding elim_fr_hyp_def
  by (intro allI impI, rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_simp_eliminate'_fr[OF EH BH ed]]]) auto

section ‹The local vector ‹extra_frozen› across simplifier steps›

lemma ivec_simp_step:
  assumes st: "simp_step q s t" and ev: "int.rep s ef xs" and dj: "int.fp s ef ∩ sr.ssfp s q = {}"
  shows "int.rep t ef xs ∧ int.fp t ef = int.fp s ef ∧ int.fp t ef ∩ sr.ssfp t q = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using st by (auto simp: simp_step_def)
  have ty: "∀x∈int.fp s ef. fst (heap_typing s x)" using int.rep_typed[OF ev] by blast
  have ns: "int.fp s ef ∩ stack_free (heap_typing s) = {}" by (rule int_blk_not_stack[OF ev])
  have dB: "B ∩ int.fp s ef = {}" using b(1) ty ns dj by (auto simp: sfresh_def)
  have d: "(sr.ssfp s q ∪ B) ∩ int.fp s ef = {}" using dB dj by blast
  note F = int.rep_frame[OF ev b(2) d]
  show ?thesis using F b(3) dj dB by blast
qed

text ‹One ‹ms_simp_set_frozen'› call of the unfreeze loop (or any flag
  value), with the local vector outside the footprint.›
definition skp :: "sst ⇒ sst ⇒ bool" where
  "skp S S' ⟷ sb S' = sb S ∧ s_use_simp S' = s_use_simp S ∧ s_ecl S' = s_ecl S ∧ s_elim S' = s_elim S"

lemma skp_refl[simp]: "skp S S" by (simp add: skp_def)

lemma skp_trans: "skp S1 S2 ⟹ skp S2 S3 ⟹ skp S1 S3" by (simp add: skp_def)

lemma sf_step:
  assumes r: "sr.simp_rep s q S" and sl: "slen S" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and vb: "v < 2^31" and ev: "int.rep s ef xs" and dj: "int.fp s ef ∩ sr.ssfp s q = {}"
  shows "ms_simp_set_frozen' q v fz ∙ s ⦃λres t. sdisj q t ∧ simp_step q s t ∧ otyk q s t ∧ int.rep t ef xs ∧
     int.fp t ef = int.fp s ef ∧ int.fp t ef ∩ sr.ssfp t q = {} ∧
     ((res = Result 1 ∧ (∃S'. sr.simp_rep t q S' ∧ slen S' ∧ skp S S' ∧
                             (¬ (s_use_simp S ∧ fz = 0) ⟶ S' = sfrz_eff S v fz))) ∨
      (res = Result 0 ∧ sr.SDead t q ∧ (∃S'. sr.simp_rep t q S')))⦄"
proof -
  have L: "s_use_simp S ⟹ length (s_nocc S) = 2 * nv (sb S) ∧ length (s_eix S) ≤ nv (sb S) ∧ nv (sb S) < 2^31"
    using sl by (simp add: slen_def)
  note SP = runs_to_partial_runs_to_fuse[OF ms_simp_set_frozen'_sk[OF sskeep_refl[OF sd]] ms_simp_set_frozen'_spec[OF r sd vb ed L]]
  have SL: "slen (sfrz_eff S v fz)" "slen ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)"
    if "length IX ≤ nv (sb S)" for HS IX
    using sl that by (simp_all add: slen_def sfrz_eff_def)
  have SL0: "slen (sfrz_eff S v fz)" using sl by (simp add: slen_def sfrz_eff_def)
  have K: "skp S (sfrz_eff S v fz)" "skp S ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)" for HS IX
    by (simp_all add: skp_def sfrz_eff_def)
  show ?thesis
  proof (rule runs_to_weaken[OF SP])
    fix res t
    assume P: "sskeep q s t ∧ (if svar_ok S v then simp_step q s t ∧
       (if s_use_simp S ∧ fz = 0 then
          ∃HS IX. length IX ≤ nv (sb S) ∧
            ((res = Result 1 ∧ sr.simp_rep t q ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈) ∧
              (ueh_cond (sfrz_eff S v fz) v ⟶ mset HS = mset (s_eheap S) + ueh_ms S v) ∧
              (¬ ueh_cond (sfrz_eff S v fz) v ⟶ HS = s_eheap S ∧ IX = s_eix S)) ∨
             (res = Result 0 ∧ sr.SDead t q ∧
              sr.simp_rep t q (sfail ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈))))
        else res = Result 1 ∧ sr.simp_rep t q (sfrz_eff S v fz))
     else res = Result 0 ∧ sfailed q S s t)"
    have sdt: "sdisj q t" using P sskeep_sdisj by blast
    have st: "simp_step q s t" using P by (auto simp: sfailed_def split: if_splits)
    note V = ivec_simp_step[OF st ev dj]
    have C: "(res = Result 1 ∧ (∃S'. sr.simp_rep t q S' ∧ slen S' ∧ skp S S' ∧
                             (¬ (s_use_simp S ∧ fz = 0) ⟶ S' = sfrz_eff S v fz))) ∨
      (res = Result 0 ∧ sr.SDead t q ∧ (∃S'. sr.simp_rep t q S'))"
    proof (cases "svar_ok S v")
      case False then show ?thesis using P by (auto simp: sfailed_def)
    next
      case True
      show ?thesis
      proof (cases "s_use_simp S ∧ fz = 0")
        case True2: True
        then obtain HS IX where l: "length IX ≤ nv (sb S)" and
          D: "(res = Result 1 ∧ sr.simp_rep t q ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)) ∨
              (res = Result 0 ∧ sr.SDead t q ∧ sr.simp_rep t q (sfail ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)))"
          using P True by (auto split: if_splits)
        have s2: "slen ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)" by (rule SL(2)[OF l])
        have k2: "skp S ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)" by (rule K(2))
        from D show ?thesis
        proof
          assume a: "res = Result 1 ∧ sr.simp_rep t q ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈)"
          show ?thesis by (rule disjI1, rule conjI[OF a[THEN conjunct1]],
                rule exI[of _ "(sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈"]) (use a s2 k2 True2 in simp)
        next
          assume a: "res = Result 0 ∧ sr.SDead t q ∧ sr.simp_rep t q (sfail ((sfrz_eff S v fz)⦇s_eheap := HS, s_eix := IX⦈))"
          then show ?thesis by blast
        qed
      next
        case False2: False
        then show ?thesis using P True SL0 K(1) by auto
      qed
    qed
    show "sdisj q t ∧ simp_step q s t ∧ otyk q s t ∧ int.rep t ef xs ∧ int.fp t ef = int.fp s ef ∧ int.fp t ef ∩ sr.ssfp t q = {} ∧
      ((res = Result 1 ∧ (∃S'. sr.simp_rep t q S' ∧ slen S' ∧ skp S S' ∧
                             (¬ (s_use_simp S ∧ fz = 0) ⟶ S' = sfrz_eff S v fz))) ∨
      (res = Result 0 ∧ sr.SDead t q ∧ (∃S'. sr.simp_rep t q S')))"
      using sdt st simp_step_otyk[OF st] V C by blast
  qed
qed

section ‹The local vector ‹extra_frozen›: footprint invariant›

text ‹‹s1›: the state right after the two stack cells and ‹ms_vec_init'›.
  The block of the vector holds no byte that was a typed non-stack cell
  outside the footprint at ‹s1›, so a ‹realloc› that frees it keeps
  ‹otyk q s1› (‹otyk› itself is not transitive across the push).›
definition efj :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "efj q s1 ef t ⟷ (∀a∈int.fp t ef. a ∉ ptr_span ef ⟶
     ¬ (a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)))"

definition efi :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "efi q s1 ef t ⟷ sdisj q t ∧ otyk q s1 t ∧ (∃xs. int.rep t ef xs) ∧ int.fp t ef ∩ sr.ssfp t q = {} ∧
     efj q s1 ef t"

lemma efi_step:
  assumes E: "efi q s1 ef t" and sd: "sdisj q u" and ot: "otyk q t u" and ev: "int.rep u ef xs"
    and fe: "int.fp u ef = int.fp t ef" and dj: "int.fp u ef ∩ sr.ssfp u q = {}"
  shows "efi q s1 ef u"
proof -
  have "otyk q s1 u" using E otyk_trans[OF _ ot] by (simp add: efi_def)
  then show ?thesis using E sd ev fe dj unfolding efi_def efj_def by auto
qed

lemma efi_simp_step:
  assumes E: "efi q s1 ef t" and st: "simp_step q t u" and sd: "sdisj q u"
  shows "efi q s1 ef u"
proof -
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have dj: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  note V = ivec_simp_step[OF st ev dj]
  show ?thesis by (rule efi_step[OF E sd simp_step_otyk[OF st]]) (use V in auto)
qed

lemma efi_push:
  assumes E: "efi q s1 ef t" and r: "sr.simp_rep t q S" and ev: "int.rep t ef xs"
  shows "ms_vec_push' ef x ∙ t ⦃λres u. (res = Result 1 ∧ efi q s1 ef u ∧ sr.simp_rep u q S) ∨
                                        (res = Result 0 ∧ u = t)⦄"
proof -
  have sd: "sdisj q t" and ot: "otyk q s1 t" and dj: "int.fp t ef ∩ sr.ssfp t q = {}" and J: "efj q s1 ef t"
    using E by (simp_all add: efi_def)
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_vec_push'_sk[OF sskeep_refl[OF sd]]
             ms_vec_push'_vty[OF ev]] ms_vec_push'_spec[OF ev]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res u)
    note P = 1
    show ?case
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      then have eu: "int.rep u ef (xs @ [UCAST(32 signed → 32) (word_of_int x)])"
        and fr: "lframe (int.fp t ef ∪ int.blk u ef) t u" and fi: "fresh_in t (int.fp t ef) (int.blk u ef)"
        and vt: "∀y∈ptr_span ef. heap_typing u y = heap_typing t y" and sdu: "sdisj q u"
        using P sskeep_sdisj by auto
      note R = sr.simp_rep_frame_sfresh[OF r fr fresh_in_sfresh[OF fi] dj]
      have fpu: "int.fp u ef = ptr_span ef ∪ int.blk u ef" by (simp add: int.fp_def)
      have fpt: "int.fp t ef = ptr_span ef ∪ int.blk t ef" by (simp add: int.fp_def)
      have dju: "int.fp u ef ∩ sr.ssfp u q = {}" using R dj fpu fpt by blast
      have OUT: "a ∉ int.blk u ef ∧ (a ∉ ptr_span ef ⟶ a ∉ int.fp t ef)"
        if a: "a ∉ sr.ssfp s1 q" "fst (heap_typing s1 a)" "a ∉ stack_free (heap_typing s1)" for a
      proof -
        have ht: "heap_typing t a = heap_typing s1 a" using ot a by (auto simp: otyk_def)
        have nb: "a ∉ ptr_span ef ⟶ a ∉ int.fp t ef" using J a by (auto simp: efj_def)
        have "a ∉ int.blk u ef"
        proof
          assume b: "a ∈ int.blk u ef"
          have "a ∈ int.fp t ef ∨ ¬ fst (heap_typing t a)" using fi b by (auto simp: fresh_in_def)
          moreover have "a ∉ ptr_span ef" using b int.rep_disj[OF eu] by blast
          ultimately show False using nb ht a(2) by auto
        qed
        then show ?thesis using nb by blast
      qed
      have otu: "otyk q s1 u"
        unfolding otyk_def
      proof (intro allI impI)
        fix a assume a: "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
        have ht: "heap_typing t a = heap_typing s1 a" "a ∉ sr.ssfp t q" using ot a by (auto simp: otyk_def)
        note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
        have "heap_typing u a = heap_typing t a"
        proof (cases "a ∈ ptr_span ef")
          case True then show ?thesis using vt by blast
        next
          case False then show ?thesis using O lframe_typing_out[OF fr] by blast
        qed
        then show "heap_typing u a = heap_typing s1 a ∧ a ∉ sr.ssfp u q" using ht R by simp
      qed
      have Ju: "efj q s1 ef u"
        unfolding efj_def
      proof (intro ballI impI notI)
        fix a assume a: "a ∈ int.fp u ef" "a ∉ ptr_span ef"
          and c: "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
        have "a ∈ int.blk u ef" using a fpu by blast
        then show False using OUT c by blast
      qed
      show ?thesis using True sdu otu eu dju Ju R by (auto simp: efi_def)
    qed
  qed
qed

section ‹The freeze loop›

lemma sdiv2_bounds:
  "- (2^31) ≤ (l::int) ⟹ l < 2^31 ⟹ - INT_MAX - 1 ≤ l sdiv 2 ∧ l sdiv 2 ≤ INT_MAX"
  by (auto simp: signed_divide_int_def sgn_if INT_MAX_def)

lemma simp_var'_vcg2:
  "sr.simp_rep s q ss ⟹ sdisj q s ⟹ v < 2^31 ⟹ (svar_ok ss v ⟹ Q (Result 1) s) ⟹
   (⋀t. ¬ svar_ok ss v ⟹ sfailed q ss s t ⟹ sdisj q t ⟹ Q (Result 0) t) ⟹ simp_var' q v ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF simp_var'_sk[OF sskeep_refl] simp_var'_spec]])
     (auto split: if_splits dest: sskeep_sdisj)

lemma frz_chk_vcg:
  assumes rt: "sr.simp_rep t q S" and E: "efi q s1 ef t" and lb: "- (2^31) ≤ l" "l < 2^31"
    and OK: "0 ≤ l ⟹ svar_ok S (l sdiv 2) ⟹ s_elim S ! nat (l div 2) = 0 ⟹ Q (Result ()) t"
    and FL: "⋀u S'. efi q s1 ef u ⟹ sr.simp_rep u q S' ⟹ Q (Exn (Inr ())) u"
  shows "frz_chk q l ∙ t ⦃Q⦄"
proof -
  have sdt: "sdisj q t" using E by (simp add: efi_def)
  have vb: "l sdiv 2 < 2^31" using sdiv2_bounds[OF lb] by (simp add: INT_MAX_def)
  have qv: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
  have EL: "IS_VALID(32 word) t (cell (MsIntVec_C.data_C (heap_MsIntVec_C t (sivp q SElim))) (l sdiv 2)) ∧
            (heap_w32 t (cell (MsIntVec_C.data_C (heap_MsIntVec_C t (sivp q SElim))) (l sdiv 2)) = 0 ⟷
             s_elim S ! nat (l sdiv 2) = 0)"
    if "svar_ok S (l sdiv 2)"
  proof -
    have "0 ≤ l sdiv 2" "nat (l sdiv 2) < length (siget SElim S)" using that by (simp_all add: svar_ok_def)
    from simp_rep_scell[OF rt this] show ?thesis unfolding siget.simps by blast
  qed
  have FS: "Q (Exn (Inr ())) u" if "sfailed q S t u" "sdisj q u" for u
  proof -
    have "simp_step q t u" "sr.simp_rep u q (sfail S)" using that(1) by (simp_all add: sfailed_def)
    then show ?thesis using FL efi_simp_step[OF E _ that(2)] by blast
  qed
  show ?thesis
    unfolding frz_chk_def
    supply simp_var'_vcg2[OF rt sdt vb, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(use FL[OF E rt] FS in ‹fastforce›)?›)
    subgoal using qv by simp
    subgoal using EL by (simp add: svar_ok_def)
    subgoal using EL OK sdiv2_nonneg' by (auto simp: svar_ok_def)
    done
qed

lemma efi_push_vcg:
  assumes E: "efi q s1 ef u" and r: "sr.simp_rep u q S'"
    and P: "⋀r w. (r = Result 1 ∧ efi q s1 ef w ∧ sr.simp_rep w q S') ∨ (r = Result 0 ∧ w = u) ⟹ Q r w"
  shows "ms_vec_push' ef x ∙ u ⦃Q⦄"
proof -
  obtain xs where ev: "int.rep u ef xs" using E by (auto simp: efi_def)
  show ?thesis by (rule runs_to_weaken[OF efi_push[OF E r ev]]) (rule P)
qed

lemma frz_one_vcg:
  assumes rt: "sr.simp_rep t q S" and E: "efi q s1 ef t" and I: "einv H F S" and ed: "elim_fn_distinct"
    and v0: "0 ≤ v" and sv: "svar_ok S v" and ne: "s_elim S ! nat v = 0"
    and OK: "⋀u S'. efi q s1 ef u ⟹ sr.simp_rep u q S' ⟹ sb S' = sb S ⟹ einv H F S' ⟹ sfroz S ⊆ sfroz S' ⟹
               nat v ∈ sfroz S' ⟹ Q (Result ()) u"
    and FL: "⋀u S'. efi q s1 ef u ⟹ sr.simp_rep u q S' ⟹ Q (Exn (Inr ())) u"
  shows "frz_one q ef v ∙ t ⦃Q⦄"
proof -
  have sdt: "sdisj q t" using E by (simp add: efi_def)
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have dj: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  have sl: "slen S" by (rule slen_ebase[of H F S]) (use I in ‹simp add: einv_def›)
  have nvb: "nv (sb S) < 2^31" using I simp_wf_fullD(5) by (auto simp: einv_def ebase_def simp_wf_full2_def)
  have qv: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
  have nl: "nat v < nv (sb S)" "nat v < length (s_frozen S)" using sv by (simp_all add: svar_ok_def)
  have "v < int (nv (sb S))" using nl(1) v0 by (simp add: nat_less_iff)
  moreover have "int (nv (sb S)) < 2^31" using nvb by simp
  ultimately have vb: "v < 2^31" by linarith
  have FZ: "IS_VALID(32 word) t (cell (MsIntVec_C.data_C (heap_MsIntVec_C t (sivp q SFrozen))) v) ∧
            (heap_w32 t (cell (MsIntVec_C.data_C (heap_MsIntVec_C t (sivp q SFrozen))) v) = 0 ⟷
             s_frozen S ! nat v = 0)"
    using simp_rep_scell[OF rt v0, of SFrozen, unfolded siget.simps, OF nl(2)] by blast
  let ?S' = "sfrz_eff S v 1"
  have nse: "nat v ∉ selim S" using ne by (simp add: selim_def)
  have K': "sb ?S' = sb S" "einv H F ?S'" "sfroz S ⊆ sfroz ?S'" "nat v ∈ sfroz ?S'"
    using einv_frz[OF I nse] nl by (auto simp: sfrz_eff_def sfroz_def nth_list_update)
  note SF = sf_step[OF rt sl sdt ed vb ev dj, of 1]
  have SFv: "ms_simp_set_frozen' q v 1 ∙ t ⦃λr u. efi q s1 ef u ∧
     ((r = Result 1 ∧ sr.simp_rep u q ?S') ∨ (r = Result 0 ∧ (∃S'. sr.simp_rep u q S')))⦄"
  proof (rule runs_to_weaken[OF SF], goal_cases)
    case (1 r u)
    have "efi q s1 ef u" using efi_step[OF E, of u xs] 1 by blast
    then show ?case using 1 by auto
  qed
  show ?thesis
    unfolding frz_one_def
    supply runs_to_weaken[OF SFv, runs_to_vcg] efi_push_vcg[where S'="?S'", runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(use qv FZ in simp; fail)?›)
    apply (all ‹(use OK FL K' in blast)?›)
    apply (all ‹(use OK[OF E rt refl I subset_refl] FZ nl in ‹auto simp: sfroz_def›)?›)
    done
qed

text ‹Frozen state of the loop: the base is the entry base, the simp
  invariant holds, the variables of the first ‹i› assumptions are frozen.›
definition frzK :: "64 word ⇒ formula ⇒ sst ⇒ nat ⇒ sst ⇒ bool" where
  "frzK H F S0 i S ⟷ sb S = sb S0 ∧ einv H F S ∧ (∀j<i. lit_var (asm (sb S0) ! j) ∈ sfroz S)"

lemma ss_frz_spec:
  assumes r: "sr.simp_rep t0 q S0" and I0: "einv H F S0" and E0: "efi q s1 ef t0" and ed: "elim_fn_distinct"
  shows "ss_frz q ef ∙ t0 ⦃λres t. efi q s1 ef t ∧
     ((∃i. res = Result i ∧ (∃S. sr.simp_rep t q S ∧ frzK H F S0 (length (asm (sb S0))) S)) ∨
      (res = Exn (Inr ()) ∧ (∃S. sr.simp_rep t q S)))⦄"
proof -
  let ?A = "asm (sb S0)"
  let ?I = "λr t. efi q s1 ef t ∧
     ((∃i. r = Result i ∧ unat i ≤ length ?A ∧ (∃S. sr.simp_rep t q S ∧ frzK H F S0 (unat i) S)) ∨
      (r = Exn (Inr ()) ∧ (∃S. sr.simp_rep t q S)))"
  have SZ: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(bp q→[''assumptions_C''])))) = length ?A"
    if "sr.simp_rep t q S" "sb S = sb S0" for t S
    using int.rep_len[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF that(1)], of IAssumptions, THEN conjunct1]] that(2)
    by simp
  show ?thesis
    unfolding ss_frz_def
    apply (rule runs_to_whileLoop_exn[where I="?I" and R="measure (λ(i, t). length ?A - unat i)"])
    apply (all ‹(solves ‹simp›)?›)
    subgoal using r I0 E0 by (auto simp: frzK_def)
    subgoal premises P for r t
    proof -
      obtain S where rt: "sr.simp_rep t q S" and K: "frzK H F S0 (unat r) S" using P(2) by auto
      have "length ?A ≤ unat r" using P(1) SZ[OF rt] K by (simp add: frzK_def word_less_nat_alt)
      then have "frzK H F S0 (length ?A) S" using K by (auto simp: frzK_def)
      then show ?thesis using P(2) rt by auto
    qed
    subgoal premises P for i t
    proof -
      obtain S where E: "efi q s1 ef t" and rt: "sr.simp_rep t q S" and K: "frzK H F S0 (unat i) S"
        and il0: "unat i ≤ length ?A"
        using P(2) by auto
      have sbS: "sb S = sb S0" and IS: "einv H F S" and FZ: "∀j<unat i. lit_var (?A ! j) ∈ sfroz S"
        using K by (simp_all add: frzK_def)
      have sdt: "sdisj q t" using E by (simp add: efi_def)
      have il: "unat i < length ?A" using P(1) SZ[OF rt sbS] by (simp add: word_less_nat_alt)
      have m1: "Suc (unat i) ≤ length ?A" and m2: "length ?A - Suc (unat i) < length ?A - unat i" using il by auto
      have nov: "unat (i + 1) = Suc (unat i)" by (rule unatSuc2[OF less_is_non_zero_p1[OF P(1)]])
      note rb = sr.simp_rep_base[OF rt]
      have k: "0 ≤ uint i" "nat (uint i) < length (iget IAssumptions (sb S))" using il sbS
        by (simp_all add: unat_eq_nat_uint[symmetric])
      note RD = solver_ivec_read[OF rb k]
      define l where "l = ?A ! unat i"
      have e1: "nat (uint i) = unat i" by (rule unat_eq_nat_uint[symmetric])
      have lv0: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IAssumptions)) +⇩p uint i))) = l"
        using RD[THEN conjunct2, THEN conjunct2] by (simp only: iget.simps sbS e1 l_def)
      have RD1n: "IS_VALID(32 word) t (cell (MsIntVec_C.data_C (heap_MsIntVec_C t
                    (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])))) (uint i))"
        using RD[THEN conjunct1] by simp
      have lv: "sint (heap_w32 t (cell (MsIntVec_C.data_C (heap_MsIntVec_C t
                    (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])))) (uint i))) = l"
        using lv0 by simp
      have lb: "- (2^31) ≤ l" "l < 2^31"
        unfolding lv0[symmetric] using sint_ge[of "heap_w32 t _"] sint_lt[of "heap_w32 t _"] by simp_all
      note SB = sdiv2_bounds[OF lb]
      have vb: "l sdiv 2 < 2^31" using SB by (simp add: INT_MAX_def)
      have eb: "ebase H F S" using IS by (simp add: einv_def)
      have slS: "slen S" by (rule slen_ebase[OF eb])
      obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
      have dj: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
      have FAILK: "?I (Exn (Inr ())) u" if "efi q s1 ef u" "sr.simp_rep u q S'" for u S' using that by blast
      have NEXT: "unat (i + 1) ≤ length ?A ∧ (∃S. sr.simp_rep u q S ∧ frzK H F S0 (unat (i + 1)) S) ∧
                  length ?A - unat (i + 1) < length ?A - unat i"
        if "efi q s1 ef u" "sr.simp_rep u q S'" "sb S' = sb S" "einv H F S'" "sfroz S ⊆ sfroz S'"
           "nat (l sdiv 2) ∈ sfroz S'" "0 ≤ l" for u S'
      proof -
        have "lit_var (?A ! unat i) ∈ sfroz S'" using that(6,7) sdiv2_nonneg'[OF that(7)] by (simp add: l_def lit_var_def)
        then have "∀j<Suc (unat i). lit_var (?A ! j) ∈ sfroz S'" using FZ that(5) less_Suc_eq by blast
        then show ?thesis using that sbS m1 m2 nov by (auto simp: frzK_def)
      qed
      have IV: "IS_VALID(MsSolver_C) u (bp q)" if "sr.simp_rep u q S'" for u S'
        by (rule simp_bp_valid[OF sr.simp_rep_valid[OF that]])
      show ?thesis
        supply frz_chk_vcg[OF rt E, runs_to_vcg] frz_one_vcg[OF rt E IS ed, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(simp only: lv)?›)
        apply (all ‹(use RD1n IV[OF rt] SB lb in simp; fail)?›)
        apply (all ‹(simp add: sdiv2_nonneg'; fail)?›)
        apply (all ‹(rule IV; assumption)?›)
        apply (all ‹(use NEXT in blast)?›)
        done
    qed
    done
qed

section ‹The local vector on the failure paths; caller cells›

definition efiD :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "efiD q s1 ef t ⟷ sdisj q t ∧ otykD q s1 t ∧ (∃xs. int.rep t ef xs) ∧ int.fp t ef ∩ sfp t (bp q) = {} ∧
     efj q s1 ef t"

lemma efi_efiD: "efi q s1 ef t ⟹ efiD q s1 ef t"
  unfolding efi_def efiD_def using otyk_otykD sr.sfp_ssfp by blast

lemma efiD_from:
  assumes E: "efi q s1 ef t" and ot: "otykD q t u" and sd: "sdisj q u" and ev: "int.rep u ef xs"
    and fe: "int.fp u ef = int.fp t ef"
  shows "efiD q s1 ef u"
proof -
  obtain ys where et: "int.rep t ef ys" using E by (auto simp: efi_def)
  have dj: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  have "∀a∈int.fp t ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    using dj int.rep_typed[OF et] int_blk_not_stack[OF et] by blast
  then have "int.fp u ef ∩ sfp u (bp q) = {}" using ot fe by (auto simp: otykD_def)
  moreover have "otykD q s1 u" using E otyk_otykD_trans[OF _ ot] by (simp add: efi_def)
  ultimately show ?thesis using E sd ev fe unfolding efi_def efiD_def efj_def by auto
qed

lemma ivec_ofr:
  assumes st: "ofr q X s t" and ev: "int.rep s ef xs" and dj: "int.fp s ef ∩ sr.ssfp s q = {}"
    and dX: "X ∩ int.fp s ef = {}"
  shows "int.rep t ef xs ∧ int.fp t ef = int.fp s ef"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t"
    using st by (auto simp: ofr_def)
  have ty: "∀x∈int.fp s ef. fst (heap_typing s x)" using int.rep_typed[OF ev] by blast
  have ns: "int.fp s ef ∩ stack_free (heap_typing s) = {}" by (rule int_blk_not_stack[OF ev])
  have dB: "B ∩ int.fp s ef = {}" using b(1) ty ns dj by (auto simp: sfresh_def)
  have "(sr.ssfp s q ∪ B ∪ X) ∩ int.fp s ef = {}" using dB dj dX by blast
  then show ?thesis using int.rep_frame[OF ev b(2)] by blast
qed

lemma ivec_nstep:
  "nstep q X s t ⟹ int.rep s ef xs ⟹ int.fp s ef ∩ sr.ssfp s q = {} ⟹ X ∩ int.fp s ef = {} ⟹
   int.rep t ef xs ∧ int.fp t ef = int.fp s ef"
  by (rule ivec_ofr[OF nstep_ofr])

text ‹A caller cell at the reference state ‹s1› (outside the footprint and
  the stack vector, typed, not on the free stack).›
definition lc0 :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ 'a::mem_type ptr ⇒ bool" where
  "lc0 q s1 ef p ⟷ root_ptr_valid (heap_typing s1) p ∧
     (∀a∈ptr_span p. a ∉ sr.ssfp s1 q ∧ a ∉ ptr_span ef ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1))"

lemma lc0_efi:
  fixes p :: "'a::mem_type ptr"
  assumes c: "lc0 q s1 ef p" and E: "efi q s1 ef t"
  shows "root_ptr_valid (heap_typing t) p ∧
    (∀a∈ptr_span p. a ∉ sr.ssfp t q ∧ a ∉ int.fp t ef ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t) ∧
                    heap_typing t a = heap_typing s1 a)"
proof -
  have ot: "otyk q s1 t" and J: "efj q s1 ef t" using E by (simp_all add: efi_def)
  have A: "a ∉ sr.ssfp t q ∧ a ∉ int.fp t ef ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t) ∧
           heap_typing t a = heap_typing s1 a" if a: "a ∈ ptr_span p" for a
  proof -
    have a0: "a ∉ sr.ssfp s1 q" "a ∉ ptr_span ef" "fst (heap_typing s1 a)" "a ∉ stack_free (heap_typing s1)"
      using c a by (auto simp: lc0_def)
    have ty: "heap_typing t a = heap_typing s1 a" "a ∉ sr.ssfp t q" using ot a0 by (auto simp: otyk_def)
    have "a ∉ int.fp t ef" using J a0 by (auto simp: efj_def)
    then show ?thesis using ty a0 ec_nsf_keep[OF a0(4) ty(1)] by simp
  qed
  have "root_ptr_valid (heap_typing t) p" by (rule root_ptr_valid_cong[of "heap_typing s1"]) (use c A in ‹auto simp: lc0_def›)
  then show ?thesis using A by blast
qed

lemma lc0_efiD:
  fixes p :: "'a::mem_type ptr"
  assumes c: "lc0 q s1 ef p" and E: "efiD q s1 ef t"
  shows "root_ptr_valid (heap_typing t) p ∧
    (∀a∈ptr_span p. a ∉ sfp t (bp q) ∧ a ∉ int.fp t ef ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t) ∧
                    heap_typing t a = heap_typing s1 a)"
proof -
  have ot: "otykD q s1 t" and J: "efj q s1 ef t" using E by (simp_all add: efiD_def)
  have A: "a ∉ sfp t (bp q) ∧ a ∉ int.fp t ef ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t) ∧
           heap_typing t a = heap_typing s1 a" if a: "a ∈ ptr_span p" for a
  proof -
    have a0: "a ∉ sr.ssfp s1 q" "a ∉ ptr_span ef" "fst (heap_typing s1 a)" "a ∉ stack_free (heap_typing s1)"
      using c a by (auto simp: lc0_def)
    have ty: "heap_typing t a = heap_typing s1 a" "a ∉ sfp t (bp q)" using ot a0 by (auto simp: otykD_def)
    have "a ∉ int.fp t ef" using J a0 by (auto simp: efj_def)
    then show ?thesis using ty a0 ec_nsf_keep[OF a0(4) ty(1)] by simp
  qed
  have "root_ptr_valid (heap_typing t) p" by (rule root_ptr_valid_cong[of "heap_typing s1"]) (use c A in ‹auto simp: lc0_def›)
  then show ?thesis using A by blast
qed

section ‹The unfreeze loop›

lemma lbool_simp_step:
  assumes st: "simp_step q u w" and c: "∀a∈ptr_span rp. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
  shows "heap_MsLbool_C w rp = heap_MsLbool_C u rp"
proof -
  obtain B where b: "sfresh u (sr.ssfp u q) B" "lframe (sr.ssfp u q ∪ B) u w" using st by (auto simp: simp_step_def)
  have "ptr_span rp ∩ (sr.ssfp u q ∪ B) = {}" using c b(1) by (fastforce simp: sfresh_def)
  then show ?thesis using b(2) by (simp add: lframe_def heaps_agree_def Int_commute)
qed

lemma ss_unfrz_spec:
  fixes rp :: "MsLbool_C ptr"
  assumes r: "sr.simp_rep s q S0" and sl: "slen S0" and E: "efi q s1 ef s" and ed: "elim_fn_distinct"
    and lc: "lc0 q s1 ef rp"
  shows "ss_unfrz q ef ∙ s ⦃λr t. efi q s1 ef t ∧ heap_MsLbool_C t rp = heap_MsLbool_C s rp ∧
     ((∃i. r = Result i ∧ (∃S. sr.simp_rep t q S ∧ skp S0 S)) ∨
      (r = Exn (Inr ()) ∧ (∃S. sr.simp_rep t q S)))⦄"
proof -
  obtain xs where ev: "int.rep s ef xs" using E by (auto simp: efi_def)
  define G where "G t ⟷ efi q s1 ef t ∧ int.rep t ef xs ∧ heap_MsLbool_C t rp = heap_MsLbool_C s rp" for t
  let ?I = "λr t. G t ∧
     ((∃i. r = Result i ∧ unat i ≤ length xs ∧ (∃S. sr.simp_rep t q S ∧ slen S ∧ skp S0 S)) ∨
      (r = Exn (Inr ()) ∧ (∃S. sr.simp_rep t q S)))"
  show ?thesis
    unfolding ss_unfrz_def
    apply (rule runs_to_whileLoop_exn[where I="?I" and R="measure (λ(i, t). length xs - unat i)"])
    apply (all ‹(solves ‹simp›)?›)
    subgoal using r sl E ev by (auto simp: G_def)
    subgoal by (auto simp: G_def)
    subgoal by (auto simp: G_def)
    subgoal premises P for i t
    proof -
      obtain S where g: "G t" and rt: "sr.simp_rep t q S" and slS: "slen S" and kS: "skp S0 S"
        and il0: "unat i ≤ length xs"
        using P(2) by auto
      have Et: "efi q s1 ef t" and evt: "int.rep t ef xs" and hv: "heap_MsLbool_C t rp = heap_MsLbool_C s rp"
        using g by (simp_all add: G_def)
      have sdt: "sdisj q t" and djt: "int.fp t ef ∩ sr.ssfp t q = {}" using Et by (simp_all add: efi_def)
      have cu: "∀a∈ptr_span rp. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
        using lc0_efi[OF lc Et] by blast
      have il: "unat i < length xs" using P(1) int.rep_len[OF evt] by (simp add: word_less_nat_alt)
      have e: "int (unat i) = uint i" by (metis uint_nat)
      have m1: "Suc (unat i) ≤ length xs" and m2: "length xs - Suc (unat i) < length xs - unat i" using il by auto
      have ic: "unat i < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t ef))" using il int.rep_cap[OF evt] by simp
      have cv: "IS_VALID(32 word) t (cell (Input.ldata t ef) (uint i))"
        using int.rep_cell_valid[OF evt ic] unfolding e by simp
      have STEP: "⋀ta. simp_step q t ta ⟹ sdisj q ta ⟹ int.rep ta ef xs ⟹ G ta"
        using efi_simp_step[OF Et] lbool_simp_step[OF _ cu] hv by (simp add: G_def)
      have KS: "⋀S'. skp S S' ⟹ skp S0 S'" using skp_trans[OF kS] by blast
      have vb: "sint (heap_w32 t (cell (Input.ldata t ef) (uint i))) < 2^31" using sint_lt[of "heap_w32 t _"] by simp
      note SF = sf_step[OF rt slS sdt ed vb evt djt, of 0]
      have nov: "unat (i + 1) = Suc (unat i)"
        by (rule unatSuc2[OF less_is_non_zero_p1[OF P(1)]])
      show ?thesis
        supply runs_to_weaken[OF SF, runs_to_vcg]
        apply runs_to_vcg
        subgoal by (rule int.rep_valid[OF evt])
        subgoal by (rule cv)
        apply (all ‹(insert STEP KS m1 m2, auto simp: nov intro: int.rep_valid)›)
        done
    qed
    done
qed

section ‹The elimination block›

lemma lbool_upd_typing[simp]: "heap_typing (heap_MsLbool_C_update f s) = heap_typing s"
  by simp

lemma ss_elim_spec:
  fixes rp :: "MsLbool_C ptr"
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and EF: "elim_fr_hyp q H F"
    and rt: "sr.simp_rep t q S1" and E: "efi q s1 ef t" and I: "einv H F S1" and to: "turn_off ≠ 0"
    and lc: "lc0 q s1 ef rp"
  shows "ss_elim q turn_off rp ∙ t ⦃λr u.
     (r = Result () ∧ efi q s1 ef u ∧ (∃c. heap_MsLbool_C u rp = ms_lbool_from_bool' c ∧
        ((c = 0 ∧ ¬ satisfiable F ∧ (∃S. sr.simp_rep u q S ∧ slen S)) ∨
         (c ≠ 0 ∧ (∃S0 S. sr.simp_rep u q S ∧ einv H F S0 ∧ ok (sb S0) ∧ ekeep S1 S0 ∧ eo_off_post S0 S ∧
                          asm (sb S) = asm (sb S1)))))) ∨
     (r = Exn (Inr ()) ∧ efiD q s1 ef u ∧ Dead u (bp q))⦄"
proof -
  have sdt: "sdisj q t" using E by (simp add: efi_def)
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have djt: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  note L = lc0_efi[OF lc E]
  have nsf: "int.fp t ef ∩ stack_free (heap_typing t) = {}" by (rule int_blk_not_stack[OF ev])
  show ?thesis
    unfolding ss_elim_def
    apply runs_to_vcg
    subgoal premises PA for d1 mp vs1
    proof -
      let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 t"
      let ?R = "λu. heap_w8.stack_ptr_release 1 mp u"
      have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing t)" using PA by simp
      note C = er_cell[OF al1 rt sdt]
      note sf1 = stack_alloc_facts[OF al1]
      have fr1: "lframe (ptr_span mp) t ?S1" using w8_stack_acquire[OF al1, of vs1] by simp
      have r1: "sr.simp_rep ?S1 q S1" and e1: "sr.ssfp ?S1 q = sr.ssfp t q" and sd1: "sdisj q ?S1"
        and rv1: "root_ptr_valid (heap_typing ?S1) mp"
        and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
        using C(1) by blast+
      have dmp: "ptr_span mp ∩ int.fp t ef = {}" using sf1(2) nsf by blast
      have F1: "int.rep ?S1 ef xs ∧ int.fp ?S1 ef = int.fp t ef" using int.rep_frame[OF ev fr1] dmp by blast
      have dj1: "int.fp ?S1 ef ∩ sr.ssfp ?S1 q = {}" using F1 djt e1 by simp
      have oc1: "ocell q ?S1 mp" unfolding ocell_def using rv1 cm by blast
      have drp: "ptr_span rp ∩ ptr_span mp = {}" using sf1(2) L by blast
      have dmp1: "ptr_span mp ∩ int.fp ?S1 ef = {}" using dmp F1 by simp
      have ot1: "otyk q t ?S1" by (rule C(7))
      have KE: "efi q s1 ef u" if "otyk q t u" "sdisj q u" "int.rep u ef xs" "int.fp u ef = int.fp t ef"
        for u
      proof (rule efi_step[OF E that(2) that(1) that(3) that(4)])
        have "∀a∈int.fp t ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
          using djt int.rep_typed[OF ev] nsf by blast
        then show "int.fp u ef ∩ sr.ssfp u q = {}" using that(1,4) by (auto simp: otyk_def)
      qed
      note EF1 = EF[unfolded elim_fr_hyp_def, rule_format, OF r1 sd1 I oc1, of turn_off]
      note ELIM = runs_to_partial_runs_to_fuse[OF EF1 ms_simp_eliminate'_spec[OF EH BH ed r1 sd1 I oc1, of turn_off]]
      have FR: "int.rep u ef xs ∧ int.fp u ef = int.fp t ef" if "ofr q (ptr_span mp) ?S1 u" for u
        using ivec_ofr[OF that conjunct1[OF F1] dj1 dmp1] F1 by simp
      have RELD: "root_ptr_valid (heap_typing u) mp ∧ efiD q s1 ef (?R u) ∧ Dead (?R u) (bp q)"
        if "ofr q (ptr_span mp) ?S1 u" "otykD q ?S1 u" "sdisj q u" "Dead u (bp q)" for u
      proof -
        have fr: "lframe (ptr_span mp) u (?R u)" by (rule C(6)[OF that(3,2)])
        note D = C(5)[OF that(3,2,4)]
        have FRu: "int.rep (?R u) ef xs ∧ int.fp (?R u) ef = int.fp t ef"
          using int.rep_frame[OF conjunct1[OF FR[OF that(1)]] fr] FR[OF that(1)] dmp by simp
        have "efiD q s1 ef (?R u)" by (rule efiD_from[OF E conjunct2[OF D] C(3)[OF that(3,2)], of xs]) (use FRu in simp_all)
        then show ?thesis using C(2)[OF that(2)] D by blast
      qed
      have RELS: "IS_VALID(8 word) u mp ∧ IS_VALID(MsLbool_C) u rp ∧
          root_ptr_valid (heap_typing (heap_MsLbool_C_update (λh. h(rp := v)) u)) mp ∧
          efi q s1 ef (?R (heap_MsLbool_C_update (λh. h(rp := v)) u)) ∧
          sr.simp_rep (?R (heap_MsLbool_C_update (λh. h(rp := v)) u)) q S ∧
          heap_MsLbool_C (?R (heap_MsLbool_C_update (λh. h(rp := v)) u)) rp = v"
        if "ofr q (ptr_span mp) ?S1 u" "otyk q ?S1 u" "sdisj q u" "sr.simp_rep u q S" for u S v
      proof -
        let ?u = "heap_MsLbool_C_update (λh. h(rp := v)) u"
        have otu: "otyk q t u" by (rule otyk_trans[OF ot1 that(2)])
        have rvm: "root_ptr_valid (heap_typing u) mp" by (rule C(2)[OF otyk_otykD[OF that(2)]])
        have rpu: "∀a∈ptr_span rp. heap_typing u a = heap_typing t a ∧ a ∉ sr.ssfp u q"
          using otu L by (auto simp: otyk_def)
        have rvr: "root_ptr_valid (heap_typing u) rp" by (rule root_ptr_valid_cong[OF conjunct1[OF L]]) (use rpu in simp)
        have fw: "lframe (ptr_span rp) u ?u" by (rule lbool_cell_lframe)
        have dsr: "ptr_span rp ∩ sr.ssfp u q = {}" using rpu by blast
        have Ru: "sr.simp_rep ?u q S ∧ sr.ssfp ?u q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF that(4) fw]) (use dsr in blast)
        have sdu: "sdisj q ?u" using that(3) by (simp add: sdisj_def)
        have ow: "otyk q u ?u" using Ru by (auto simp: otyk_def)
        have ot': "otyk q ?S1 ?u" by (rule otyk_trans[OF that(2) ow])
        have fr: "lframe (ptr_span mp) ?u (?R ?u)" by (rule C(6)[OF sdu otyk_otykD[OF ot']])
        note RT = C(4)[OF sdu ot' conjunct1[OF Ru]]
        have dre: "ptr_span rp ∩ int.fp t ef = {}" using L by blast
        have FRu: "int.rep (?R ?u) ef xs ∧ int.fp (?R ?u) ef = int.fp t ef"
          using int.rep_frame[OF int.rep_frame[OF conjunct1[OF FR[OF that(1)]] fw, THEN conjunct1] fr]
                int.rep_frame[OF conjunct1[OF FR[OF that(1)]] fw] FR[OF that(1)] dre dmp by (simp add: Int_commute)
        have Eu: "efi q s1 ef (?R ?u)" by (rule KE[OF conjunct2[OF RT] C(3)[OF sdu otyk_otykD[OF ot']]]) (use FRu in simp_all)
        have hv: "heap_MsLbool_C (?R ?u) rp = v"
          using fr drp by (simp add: lframe_def heaps_agree_def Int_commute)
        show ?thesis using core.root_ptr_valid_ptr_valid[OF rvm] core.root_ptr_valid_ptr_valid[OF rvr] rvm Eu RT hv by simp
      qed
      let ?POST = "λr u. (r = Result () ∧ efi q s1 ef u ∧ (∃c. heap_MsLbool_C u rp = ms_lbool_from_bool' c ∧
        ((c = 0 ∧ ¬ satisfiable F ∧ (∃S. sr.simp_rep u q S ∧ slen S)) ∨
         (c ≠ 0 ∧ (∃S0 S. sr.simp_rep u q S ∧ einv H F S0 ∧ ok (sb S0) ∧ ekeep S1 S0 ∧ eo_off_post S0 S ∧
                          asm (sb S) = asm (sb S1)))))) ∨
        (r = Exn (Inr ()) ∧ efiD q s1 ef u ∧ Dead u (bp q))"
      have mpe: "{ptr_val mp..+1} = ptr_span mp" by simp
      have ELV: "ms_simp_eliminate' q turn_off mp ∙ ?S1 ⦃Q⦄"
        if D: "⋀u. ofr q (ptr_span mp) ?S1 u ⟹ otykD q ?S1 u ⟹ sdisj q u ⟹ Dead u (bp q) ⟹ Q (Result 0) u"
          and O: "⋀u. me_post H F q ?S1 S1 turn_off mp (Result 1) u ⟹ ofr q (ptr_span mp) ?S1 u ⟹
                    ¬ Dead u (bp q) ⟹ Q (Result 1) u" for Q
      proof (rule runs_to_weaken[OF ELIM], goal_cases)
        case (1 r u)
        have ns: "ofr q (ptr_span mp) ?S1 u" and dd: "Dead u (bp q) ⟶ r = Result 0"
          and mpo: "me_post H F q ?S1 S1 turn_off mp r u" using 1 by simp_all
        show ?case
        proof (cases "Dead u (bp q)")
          case True
          then have r0: "r = Result 0" using dd by simp
          have "otykD q ?S1 u ∧ sdisj q u" using mpo otyk_otykD by (auto simp: me_post_def)
          then show ?thesis using D[OF ns] True r0 by blast
        next
          case False
          then have "r = Result 1" using mpo by (auto simp: me_post_def)
          then show ?thesis using O[of u] mpo ns False by simp
        qed
      qed
      have SS: "IS_VALID(8 word) u mp ∧ IS_VALID(MsLbool_C) u rp ∧ root_ptr_valid (heap_typing u) mp ∧
          root_ptr_valid (heap_typing (heap_MsLbool_C_update (λh. h(rp := ms_lbool_from_bool' (heap_w8 u mp))) u)) mp ∧
          ?POST (Result ()) (?R (heap_MsLbool_C_update (λh. h(rp := ms_lbool_from_bool' (heap_w8 u mp))) u))"
        if "me_post H F q ?S1 S1 turn_off mp (Result v) u" "ofr q (ptr_span mp) ?S1 u" "¬ Dead u (bp q)"
           "v ≠ 0" for u v
      proof -
        let ?v = "ms_lbool_from_bool' (heap_w8 u mp)"
        let ?u = "heap_MsLbool_C_update (λh. h(rp := ?v)) u"
        have nd: "¬ Dead u (bp q)" by (rule that(3))
        have sdu: "sdisj q u" using that(1) by (simp add: me_post_def)
        from that(1) nd consider
            (z) S where "otyk q ?S1 u" "heap_w8 u mp = 0" "¬ satisfiable F" "sr.simp_rep u q S" "slen S"
          | (o) S0 S where "otyk q ?S1 u" "heap_w8 u mp ≠ 0" "sr.simp_rep u q S" "einv H F S0" "ok (sb S0)"
              "ekeep S1 S0" "eo_off_post S0 S"
          using to unfolding me_post_def by blast
        then show ?thesis
        proof cases
          case (z S)
          note R = RELS[OF that(2) z(1) sdu z(4), of ?v]
          have rv: "root_ptr_valid (heap_typing u) mp" by (rule C(2)[OF otyk_otykD[OF z(1)]])
          show ?thesis using R rv z(2,3) z(5) by auto
        next
          case (o S0 S)
          note R = RELS[OF that(2) o(1) sdu o(3), of ?v]
          have rv: "root_ptr_valid (heap_typing u) mp" by (rule C(2)[OF otyk_otykD[OF o(1)]])
          have "asm (sb S) = asm (sb S1)" using me_post_asm[of S1 S0 turn_off H F S] o(6,7) to by blast
          then show ?thesis using R rv o(2,4-7) by blast
        qed
      qed
      show ?thesis
        supply ELV[unfolded One_nat_def, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(simp only: One_nat_def[symmetric] mpe)?›)
        apply (all ‹((rule RELD[THEN conjunct1] RELD[THEN conjunct2, THEN conjunct1]
                       RELD[THEN conjunct2, THEN conjunct2]); assumption)?›)
        apply (all ‹((rule SS[THEN conjunct1] SS[THEN conjunct2, THEN conjunct1]
               SS[THEN conjunct2, THEN conjunct2, THEN conjunct1]
               SS[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]); (assumption | simp))?›)
        apply (all ‹(rule one_neq_zero)?›)
        apply (all ‹(frule (2) SS[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2], simp; simp)?›)
        done

    qed
    done
qed

section ‹The core solve, report and model extension block›

lemma ms_simp_extend_model'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_extend_model' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_extend_model'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ivec_smstep:
  "smstep q s X t ⟹ int.rep s ef xs ⟹ int.fp s ef ∩ sr.ssfp s q = {} ⟹ X ∩ int.fp s ef = {} ⟹
   int.rep t ef xs ∧ int.fp t ef = int.fp s ef"
  by (rule ivec_nstep) (simp_all add: nstep_def smstep_def)

text ‹The answer in the result cell, relative to the entry state ‹Sb›.›
definition resok :: "formula ⇒ sst ⇒ MsLbool_C ⇒ sst ⇒ bool" where
  "resok F Sb v S ⟷ MsLbool_C.value_C v ∈ {0, 1, 2} ∧
     (MsLbool_C.value_C v = 0 ⟶ total_sat F (asm (sb Sb)) (nv (sb Sb)) (model (sb S))) ∧
     (MsLbool_C.value_C v = 1 ⟶ ¬ sat_under F (asm (sb Sb)))"

lemma lbool_facts:
  "ms_lbool_equal' (ms_lbool_from_bool' 0) (MsLbool_C 0) = 0"
  "c ≠ 0 ⟹ ms_lbool_equal' (ms_lbool_from_bool' c) (MsLbool_C 0) ≠ 0"
  "ms_lbool_equal' (sres_enc r) (MsLbool_C 0) ≠ 0 ⟷ r = SR_True"
  "MsLbool_C.value_C (ms_lbool_from_bool' 0) = 1"
  by (cases r; simp add: ms_lbool_equal'_spec lbool_eq_def ms_lbool_from_bool'_def)+

lemma ss_mid_unsat:
  assumes E: "efi q s1 ef t" and lc: "lc0 q s1 ef rp" and rt: "sr.simp_rep t q S" and sl: "slen S"
    and h: "heap_MsLbool_C t rp = ms_lbool_from_bool' 0" and ns: "¬ satisfiable F"
  shows "ss_mid q rp ∙ t ⦃λr u. r = Result () ∧ efi q s1 ef u ∧
            (∃S'. sr.simp_rep u q S' ∧ slen S' ∧ resok F Sb (heap_MsLbool_C u rp) S')⦄"
proof -
  note L = lc0_efi[OF lc E]
  have bv: "IS_VALID(MsSolver_C) t (bp q)" by (rule simp_bp_valid[OF sr.simp_rep_valid[OF rt]])
  have nsu: "¬ sat_under F A" for A using ns by (auto simp: sat_under_def satisfiable_def)
  show ?thesis
    unfolding ss_mid_def
    supply ms_report_rule'_spec[THEN iffD2, runs_to_vcg]
    apply runs_to_vcg
    using core.root_ptr_valid_ptr_valid[OF conjunct1[OF L]] bv E rt sl h nsu lbool_facts
    by (auto simp: resok_def)
qed

lemma ss_mid_sat:
  assumes ND: "solve_nd_hyp q" and E: "efi q s1 ef t" and lc: "lc0 q s1 ef rp"
    and FZ: "frzK H F Sb (length (asm (sb Sb))) S1" and al: "length (asm (sb Sb)) < 2^30"
    and h: "heap_MsLbool_C t rp = ms_lbool_from_bool' c" and c0: "c ≠ 0"
    and rt: "sr.simp_rep t q S" and I0: "einv H F S0" and ok0: "ok (sb S0)" and ek: "ekeep S1 S0"
    and eo: "eo_off_post S0 S" and asS: "asm (sb S) = asm (sb S1)"
  shows "ss_mid q rp ∙ t ⦃λr u. (r = Result () ∧ efi q s1 ef u ∧
            (∃S'. sr.simp_rep u q S' ∧ slen S' ∧ resok F Sb (heap_MsLbool_C u rp) S')) ∨
          (r = Exn (Inr ()) ∧ ((efi q s1 ef u ∧ (∃S'. sr.simp_rep u q S')) ∨ (efiD q s1 ef u ∧ Dead u (bp q))))⦄"
proof -
  note L = lc0_efi[OF lc E]
  have sdt: "sdisj q t" using E by (simp add: efi_def)
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have djt: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  have nsf: "int.fp t ef ∩ stack_free (heap_typing t) = {}" by (rule int_blk_not_stack[OF ev])
  have rpv: "IS_VALID(MsLbool_C) t rp" using core.root_ptr_valid_ptr_valid[OF conjunct1[OF L]] .
  obtain R X Z where w: "simp_wf_full2 H F R X Z S0" using I0 unfolding einv_def ebase_def by blast
  have si: "simp_inv F S0" using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF simp_wf_full2D(1)[OF w]]]] .
  have li: "linv F (sv S0)" using si ok0 by (simp add: simp_inv_def)
  have dc: "sdc S0" and lr: "lrn (sb S0) = []" and tl: "tlim (sb S0) = []" using I0 by (auto simp: einv_def ebase_def)
  note AP = eo_off_API0[OF eo li ok0 dc lr tl]
  have sbS1: "sb S1 = sb Sb" and fz1: "∀j<length (asm (sb Sb)). lit_var (asm (sb Sb) ! j) ∈ sfroz S1"
    using FZ by (simp_all add: frzK_def)
  have A: "asm (sb S) = asm (sb Sb)" using asS sbS1 by simp
  have al': "length (asm (sb S)) < 2^30" using A al by simp
  have fe: "sfroz S0 = sfroz S1" using ek by (simp add: ekeep_def sfroz_def)
  have ae: "∀a∈set (asm (sb S)). lit_var a ∉ selim S0"
  proof
    fix a assume a: "a ∈ set (asm (sb S))"
    then obtain j where j: "j < length (asm (sb Sb))" "a = asm (sb Sb) ! j" using A by (metis in_set_conv_nth)
    have "lit_var a ∈ sfroz S0" using fz1 j fe by simp
    then show "lit_var a ∉ selim S0" using linvD(6)[OF li] by (auto simp: sv_def)
  qed
  have nv0: "nv (sb S0) = nv (sb Sb)" using ek sbS1 by (simp add: ekeep_def)
  have nus: "¬ s_use_simp S" using eo by (simp add: eo_off_post_def)
  have lo: "ssloc q t (ptr_span rp)" using L by (auto simp: ssloc_def)
  note CS = simp_core_solve2[OF rt sdt AP(1) al' lo conjunct1[OF L] ND]
  have drp: "ptr_span rp ∩ int.fp t ef = {}" using L by blast
  have EU: "efi q s1 ef u ∧ (∀a∈ptr_span rp. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)) ∧
            IS_VALID(MsLbool_C) u rp"
    if "smstep q t (ptr_span rp) u" "∀x∈ptr_span rp. heap_typing u x = heap_typing t x" "sdisj q u" for u
  proof -
    have ot: "otyk q t u" by (rule smstep_otyk[OF that(1,2)])
    note F = ivec_smstep[OF that(1) ev djt drp]
    have "∀a∈int.fp t ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
      using djt int.rep_typed[OF ev] nsf by blast
    then have "int.fp u ef ∩ sr.ssfp u q = {}" using ot F by (auto simp: otyk_def)
    then have Eu: "efi q s1 ef u" using efi_step[OF E that(3) ot] F by blast
    note Lu = lc0_efi[OF lc Eu]
    show ?thesis using Eu Lu core.root_ptr_valid_ptr_valid[OF conjunct1[OF Lu]] by blast
  qed
  have DU: "efiD q s1 ef u"
    if "smstep q t (ptr_span rp) u" "∀x∈ptr_span rp. heap_typing u x = heap_typing t x" "sdisj q u" for u
    using efi_efiD EU[OF that] by blast
  have CSV: "ms_solver_solve' (bp q) rp ∙ t ⦃Q⦄"
    if D: "⋀u. smstep q t (ptr_span rp) u ⟹ sdisj q u ⟹ (∀x∈ptr_span rp. heap_typing u x = heap_typing t x) ⟹
              Dead u (bp q) ⟹ Q (Result 0) u"
      and O: "⋀u c' sr'. smstep q t (ptr_span rp) u ⟹ sdisj q u ⟹ (∀x∈ptr_span rp. heap_typing u x = heap_typing t x) ⟹
              sr.simp_rep u q (S⦇sb := c'⦈) ⟹ solve_post (scur S0) (asm (sb S)) sr' c' ⟹
              nv c' = nv (sb S) ⟹ dec c' = dec (sb S) ⟹ heap_MsLbool_C u rp = sres_enc sr' ⟹ Q (Result 1) u" for Q
    by (rule runs_to_weaken[OF CS]) (use D O in blast)
  have EXV: "ms_simp_extend_model' q ∙ u ⦃Q⦄"
    if r: "sr.simp_rep u q (S⦇sb := c'⦈)" and sd: "sdisj q u" and sp: "solve_post (scur S0) (asm (sb S)) SR_True c'"
      and nv: "nv c' = nv (sb S)" and dec: "dec c' = dec (sb S)"
      and D: "⋀w S'. simp_step q u w ⟹ sdisj q w ⟹ sr.simp_rep w q S' ⟹ Q (Result 0) w"
      and O: "⋀w S'. simp_step q u w ⟹ sdisj q w ⟹ sr.simp_rep w q S' ⟹ s_use_simp S' = s_use_simp S ⟹
                total_sat F (asm (sb S)) (nv (sb S0)) (model (sb S')) ⟹ Q (Result 1) w" for u c' Q
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_extend_model'_sk[OF sskeep_refl[OF sd]]
              simp_extend_sat[OF r sp eo I0 ok0 nv dec ae]]], goal_cases)
    case (1 res w)
    have sw: "sdisj q w" using 1 sskeep_sdisj by blast
    have st: "simp_step q u w" using 1 by blast
    consider (a) "res = Result 0" "∃S'. sr.simp_rep w q S'"
      | (b) S' where "res = Result 1" "sr.simp_rep w q S'" "S' = S⦇sb := sb S'⦈"
          "total_sat F (asm (sb S)) (nv (sb S0)) (model (sb S'))"
      using 1 by blast
    then show ?case
    proof cases
      case a then show ?thesis using D[OF st sw] by blast
    next
      case (b S')
      have "s_use_simp S' = s_use_simp S" using arg_cong[OF b(3), of s_use_simp] by simp
      then show ?thesis using O[OF st sw b(2)] b(1,4) by blast
    qed
  qed
  have rps: "{ptr_val rp..+Suc 0} = ptr_span rp" by simp
  have cc: "ms_lbool_equal' (heap_MsLbool_C t rp) (MsLbool_C 0) ≠ 0" using h c0 lbool_facts(2) by simp
  have nsu: "¬ sat_under F (asm (sb Sb))" if "solve_post (scur S0) (asm (sb S)) SR_False c'" for c'
  proof -
    have "¬ sat_under (scur S0) (asm (sb S))" using that by (auto simp: solve_post_def sat_under_def satisfiable_def)
    then show ?thesis using simp_unsat_final[OF li] A by simp
  qed
  show ?thesis
    unfolding ss_mid_def
    supply ms_report_rule'_spec[THEN iffD2, runs_to_vcg] CSV[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp only: rps)?›)
    apply (all ‹(use rpv cc in simp; fail)?›)
    subgoal for u using DU by blast
    subgoal for u using EU by blast
    subgoal premises P for u c' sr'
    proof -
      have srT: "sr' = SR_True" using P(9,11) lbool_facts(3) by simp
      have Eu: "efi q s1 ef u" and cu: "∀a∈ptr_span rp. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
        using EU[OF P(2,4,3)] by blast+
      have HV: "heap_MsLbool_C w rp = MsLbool_C 0" if "simp_step q u w" for w
        using lbool_simp_step[OF that cu] P(9) srT by simp
      have RS: "resok F Sb (MsLbool_C 0) S'" if "total_sat F (asm (sb S)) (nv (sb S0)) (model (sb S'))" for S'
        using that A nv0 by (simp add: resok_def)
      have SL: "slen S'" if "s_use_simp S' = s_use_simp S" for S' using that nus slen_off by simp
      show ?thesis
        apply (rule EXV[OF P(5) P(3) P(6)[unfolded srT] P(7,8)])
        apply runs_to_vcg
        apply (all ‹(use efi_simp_step[OF Eu] HV RS SL in ‹auto›; fail)?›)
        done
    qed
    subgoal for u using EU by blast
    subgoal premises P for u c' sr'
    proof -
      have srT: "sr' ≠ SR_True" using P(11) lbool_facts(3)[of sr'] by blast
      have "resok F Sb (sres_enc sr') (S⦇sb := c'⦈)"
        using srT nsu P(6) by (cases sr') (simp_all add: resok_def)
      moreover have "slen (S⦇sb := c'⦈)" using nus slen_off by simp
      ultimately show ?thesis using P(5) by blast
    qed
    done
qed

section ‹Clearing the local vector; the failure block; ‹ss_fin››

definition ss_fail :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ (8 word, 'a, lifted_globals) exn_monad" where
  "ss_fail solver ef ≡ do { ret ← liftE (ms_vec_clear' ef 1); liftE (solver_fail' (bp solver)) >>= throw }"

definition ss_core :: "MsSimpSolver_C ptr ⇒ 8 word ⇒ MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ MsLbool_C ptr ⇒ bool ⇒
                       (8 word + unit, unit, lifted_globals) exn_monad" where
  "ss_core solver turn_off ef out result ret ≡ do {
     when ret (do { i ← ss_frz solver ef; ss_elim solver turn_off result });
     ss_mid solver result;
     when ret (do { guard (λs. IS_VALID(MsIntVec_C) s ef); i ← ss_unfrz solver ef; skip });
     ss_fin solver ef out result
   }"

lemma ss_unfold2: "ms_simp_solve' solver simplify turn_off out = do {
   guard (λs. IS_VALID(MsSimpSolver_C) s solver);
   guard (λs. IS_VALID(MsSolver_C) s (bp solver));
   condition (λs. failed_C (heap_MsSolver_C s (bp solver)) ≠ 0) (return 0)
    (heap_MsIntVec_C.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λef. do {
       ret ← ms_vec_init' ef;
       heap_MsLbool_C.guard_with_fresh_stack_ptr 1 (λta. {[MsLbool_C 0]}) (λresult. do {
          ret ← gets (λs. simplify ≠ 0 ∧ use_simplification_C (heap_MsSimpSolver_C s solver) ≠ 0);
          finally (do { try (ss_core solver turn_off ef out result ret); ss_fail solver ef })
       })
    }))
  }"
  unfolding ss_core_def ss_fail_def by (rule ss_unfold)

lemma otykD_sstep:
  assumes o: "otykD q s1 t" and st: "sstep t (bp q) {} u"
  shows "otykD q s1 u"
  unfolding otykD_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
  have t: "heap_typing t a = heap_typing s1 a" "a ∉ sfp t (bp q)" using o a by (auto simp: otykD_def)
  have nsf: "a ∉ stack_free (heap_typing t)" by (rule ec_nsf_keep) (use a t in simp_all)
  obtain B where b: "sfresh t (sfp t (bp q)) B" "lframe (sfp t (bp q) ∪ B ∪ {}) t u" "sfp u (bp q) ⊆ sfp t (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  have aB: "a ∉ B" using b(1) t a nsf by (auto simp: sfresh_def)
  have "heap_typing u a = heap_typing t a" using lframe_typing_out[OF b(2)] t(2) aB by simp
  then show "heap_typing u a = heap_typing s1 a ∧ a ∉ sfp u (bp q)" using t b(3) aB by auto
qed

lemma ef_clear0:
  assumes ev: "int.rep t ef xs" and sd: "sdisj q t"
  shows "ms_vec_clear' ef 1 ∙ t ⦃λr u. sdisj q u ∧ int.rep u ef [] ∧ int.blk u ef = {} ∧
            lframe (int.fp t ef) t u ∧ tyeq (ptr_span ef) t u⦄"
proof -
  have dX: "ptr_span ef ∩ int.blk t ef = {}" by (rule int.rep_disj[OF ev])
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_clear'_sk[OF sskeep_refl[OF sd]] ms_vec_clear'_spec_ty[OF ev dX]]
  show ?thesis by (rule runs_to_weaken[OF F]) (auto dest: sskeep_sdisj)
qed

lemma efi_clear:
  assumes E: "efi q s1 ef t" and rt: "sr.simp_rep t q S"
  shows "ms_vec_clear' ef 1 ∙ t ⦃λr u. sdisj q u ∧ otyk q s1 u ∧ sr.simp_rep u q S ∧ lframe (int.fp t ef) t u⦄"
proof -
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have sd: "sdisj q t" and ot: "otyk q s1 t" and dj: "int.fp t ef ∩ sr.ssfp t q = {}" and J: "efj q s1 ef t"
    using E by (simp_all add: efi_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ef_clear0[OF ev sd]], goal_cases)
    case (1 r u)
    have fr: "lframe (int.fp t ef) t u" and te: "tyeq (ptr_span ef) t u" and sdu: "sdisj q u" using 1 by simp_all
    have R: "sr.simp_rep u q S ∧ sr.ssfp u q = sr.ssfp t q"
      by (rule sr.simp_rep_frame[OF rt fr]) (use dj in ‹simp add: Int_commute›)
    have "otyk q s1 u"
      unfolding otyk_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
      have ht: "heap_typing t a = heap_typing s1 a" "a ∉ sr.ssfp t q" using ot a by (auto simp: otyk_def)
      have "heap_typing u a = heap_typing t a"
      proof (cases "a ∈ ptr_span ef")
        case True then show ?thesis using te by (simp add: tyeq_def)
      next
        case False
        then have "a ∉ int.fp t ef" using J a by (auto simp: efj_def)
        then show ?thesis using lframe_typing_out[OF fr] by simp
      qed
      then show "heap_typing u a = heap_typing s1 a ∧ a ∉ sr.ssfp u q" using ht R by simp
    qed
    then show ?case using sdu R fr by blast
  qed
qed

lemma efiD_clear:
  assumes E: "efiD q s1 ef t" and dd: "Dead t (bp q)"
  shows "ms_vec_clear' ef 1 ∙ t ⦃λr u. sdisj q u ∧ otykD q s1 u ∧ Dead u (bp q)⦄"
proof -
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efiD_def)
  have sd: "sdisj q t" and ot: "otykD q s1 t" and dj: "int.fp t ef ∩ sfp t (bp q) = {}" and J: "efj q s1 ef t"
    using E by (simp_all add: efiD_def)
  obtain cs where rep: "solver_rep t (bp q) cs" "failed cs" using dd by (auto simp: Dead_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ef_clear0[OF ev sd]], goal_cases)
    case (1 r u)
    have fr: "lframe (int.fp t ef) t u" and te: "tyeq (ptr_span ef) t u" and sdu: "sdisj q u" using 1 by simp_all
    have R: "solver_rep u (bp q) cs ∧ sfp u (bp q) = sfp t (bp q)"
      by (rule solver_rep_frame[OF rep(1) fr]) (use dj in ‹simp add: Int_commute›)
    have "otykD q s1 u"
      unfolding otykD_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
      have ht: "heap_typing t a = heap_typing s1 a" "a ∉ sfp t (bp q)" using ot a by (auto simp: otykD_def)
      have "heap_typing u a = heap_typing t a"
      proof (cases "a ∈ ptr_span ef")
        case True then show ?thesis using te by (simp add: tyeq_def)
      next
        case False
        then have "a ∉ int.fp t ef" using J a by (auto simp: efj_def)
        then show ?thesis using lframe_typing_out[OF fr] by simp
      qed
      then show "heap_typing u a = heap_typing s1 a ∧ a ∉ sfp u (bp q)" using ht R by simp
    qed
    then show ?case using sdu R rep(2) DeadI by blast
  qed
qed

definition ssfc :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "ssfc q s1 ef u ⟷ (efi q s1 ef u ∧ (∃S. sr.simp_rep u q S)) ∨ (efiD q s1 ef u ∧ Dead u (bp q))"

lemma ss_fail_spec:
  assumes C: "ssfc q s1 ef t"
  shows "ss_fail q ef ∙ t ⦃λr u. r = Exn 0 ∧ sdisj q u ∧ otykD q s1 u ∧ Dead u (bp q)⦄"
proof -
  have A: "liftE (solver_fail' (bp q)) ∙ u ⦃λr w. ∃v. r = Result v ∧ v = 0 ∧ sdisj q w ∧ otykD q s1 w ∧ Dead w (bp q)⦄"
    if h: "sdisj q u ∧ otyk q s1 u ∧ (∃S. sr.simp_rep u q S)" for u
  proof -
    obtain S where ru: "sr.simp_rep u q S" and sdu: "sdisj q u" and ou: "otyk q s1 u" using h by blast
    note SF = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sdu]] solver_fail'_sfailed[OF ru]]
    show ?thesis
      apply (rule runs_to_liftE)
      apply (rule runs_to_weaken[OF SF])
      subgoal premises Q for r w
      proof -
        have sf: "sfailed q S u w" and sk: "sskeep q u w" and r0: "r = Result 0" using Q by blast+
        have ow: "otyk q u w" using sf simp_step_otyk by (auto simp: sfailed_def)
        have dw: "Dead w (bp q)" using sf DeadI[OF sr.simp_rep_base] by (auto simp: sfailed_def)
        show ?thesis using r0 sskeep_sdisj[OF sk] otyk_otykD[OF otyk_trans[OF ou ow]] dw by simp
      qed
      done
  qed
  have B: "liftE (solver_fail' (bp q)) ∙ u ⦃λr w. ∃v. r = Result v ∧ v = 0 ∧ sdisj q w ∧ otykD q s1 w ∧ Dead w (bp q)⦄"
    if h: "sdisj q u ∧ otykD q s1 u ∧ Dead u (bp q)" for u
  proof -
    obtain cs where rep: "solver_rep u (bp q) cs" and sdu: "sdisj q u" and ou: "otykD q s1 u" using h by (auto simp: Dead_def)
    note SF = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sdu]] solver_fail'_solver[OF rep, of "{}"]]
    show ?thesis
      apply (rule runs_to_liftE)
      apply (rule runs_to_weaken[OF SF])
      by (auto intro: sskeep_sdisj otykD_sstep[OF ou])
  qed
  have CL: "ms_vec_clear' ef 1 ∙ t ⦃λr u. (sdisj q u ∧ otyk q s1 u ∧ (∃S. sr.simp_rep u q S)) ∨
                                         (sdisj q u ∧ otykD q s1 u ∧ Dead u (bp q))⦄"
    using C unfolding ssfc_def
  proof (elim disjE conjE exE)
    fix S assume E: "efi q s1 ef t" and rt: "sr.simp_rep t q S"
    show ?thesis by (rule runs_to_weaken[OF efi_clear[OF E rt]]) blast
  next
    assume E: "efiD q s1 ef t" and dd: "Dead t (bp q)"
    show ?thesis by (rule runs_to_weaken[OF efiD_clear[OF E dd]]) blast
  qed
  show ?thesis
    unfolding ss_fail_def
    apply (rule runs_to_bind)
    apply (rule runs_to_liftE)
    apply (rule runs_to_weaken[OF CL])
    apply clarsimp
    apply (rule runs_to_bind)
    apply (erule disjE)
     apply (rule runs_to_weaken[OF A], assumption, fastforce)
    apply (rule runs_to_weaken[OF B], assumption, fastforce)
    done
qed

lemma ss_fin_spec:
  assumes E: "efi q s1 ef t" and rt: "sr.simp_rep t q S" and lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
  shows "ss_fin q ef out rp ∙ t ⦃λr u. r = Exn (Inl 1) ∧ sdisj q u ∧ otyk q s1 u ∧ sr.simp_rep u q S ∧
            heap_MsLbool_C u out = heap_MsLbool_C t rp⦄"
proof -
  note Lr = lc0_efi[OF lcr E] and Lo = lc0_efi[OF lco E]
  have POST: "IS_VALID(MsLbool_C) u out ∧ IS_VALID(MsLbool_C) u rp ∧
      sdisj q (heap_MsLbool_C_update (λa. a(out := a rp)) u) ∧ otyk q s1 (heap_MsLbool_C_update (λa. a(out := a rp)) u) ∧
      sr.simp_rep (heap_MsLbool_C_update (λa. a(out := a rp)) u) q S ∧
      heap_MsLbool_C (heap_MsLbool_C_update (λa. a(out := a rp)) u) out = heap_MsLbool_C t rp ∧
      heap_MsLbool_C u rp = heap_MsLbool_C t rp"
    if "sdisj q u" "otyk q s1 u" "sr.simp_rep u q S" "lframe (int.fp t ef) t u" for u
  proof -
    let ?u = "heap_MsLbool_C_update (λa. a(out := a rp)) u"
    have tr: "∀a∈ptr_span rp. heap_typing u a = heap_typing t a" and to: "∀a∈ptr_span out. heap_typing u a = heap_typing t a"
      using lframe_typing_out[OF that(4)] Lr Lo by blast+
    have rvr: "root_ptr_valid (heap_typing u) rp" by (rule root_ptr_valid_cong[OF conjunct1[OF Lr]]) (use tr in simp)
    have rvo: "root_ptr_valid (heap_typing u) out" by (rule root_ptr_valid_cong[OF conjunct1[OF Lo]]) (use to in simp)
    have hv: "heap_MsLbool_C u rp = heap_MsLbool_C t rp"
      using that(4) Lr[THEN conjunct2] by (simp add: lframe_def heaps_agree_def Int_commute disjoint_iff)
    have ssu: "sr.ssfp u q = sr.ssfp t q"
      by (rule conjunct2[OF sr.simp_rep_frame[OF rt that(4)]]) (use E in ‹auto simp: efi_def›)
    have fw: "lframe (ptr_span out) u ?u"
      by (rule lframe_heap_MsLbool_C_upd0) simp
    have dso: "ptr_span out ∩ sr.ssfp u q = {}" using Lo ssu by blast
    have Ru: "sr.simp_rep ?u q S ∧ sr.ssfp ?u q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF that(3) fw dso])
    have sdu: "sdisj q ?u" using that(1) by (simp add: sdisj_def)
    have "otyk q u ?u" using Ru by (auto simp: otyk_def)
    then have ot: "otyk q s1 ?u" by (rule otyk_trans[OF that(2)])
    show ?thesis using core.root_ptr_valid_ptr_valid[OF rvr] core.root_ptr_valid_ptr_valid[OF rvo] sdu ot Ru hv by simp
  qed
  show ?thesis
    unfolding ss_fin_def
    supply runs_to_weaken[OF efi_clear[OF E rt], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹drule (3) POST, blast›)
    done
qed

section ‹The body of ‹ms_simp_solve'› (simplification on)›

lemma resok_skp: "resok F Sb v S ⟹ skp S S' ⟹ resok F Sb v S'"
  by (simp add: resok_def skp_def)

lemma ss_fin_vcg:
  fixes rp out :: "MsLbool_C ptr"
  assumes lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
    and E: "efi q s1 ef w" and rt: "sr.simp_rep w q S" and ro: "resok F ss (heap_MsLbool_C w rp) S"
  shows "ss_fin q ef out rp ∙ w ⦃λr u. (r = Exn (Inl 1) ∧ sdisj q u ∧ otyk q s1 u ∧
            (∃S. sr.simp_rep u q S ∧ resok F ss (heap_MsLbool_C u out) S)) ∨ (r = Exn (Inr ()) ∧ ssfc q s1 ef u)⦄"
  by (rule runs_to_weaken[OF ss_fin_spec[OF E rt lcr lco]]) (use ro in auto)

lemma ss_unf_fin:
  fixes rp out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct" and lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
    and E: "efi q s1 ef u" and rt: "sr.simp_rep u q S'" and sl: "slen S'" and ro: "resok F ss (heap_MsLbool_C u rp) S'"
  shows "do { do { guard (λs. IS_VALID(MsIntVec_C) s ef); i ← ss_unfrz q ef; skip }; ss_fin q ef out rp }
          ∙ u ⦃λr u. (r = Exn (Inl 1) ∧ sdisj q u ∧ otyk q s1 u ∧
            (∃S. sr.simp_rep u q S ∧ resok F ss (heap_MsLbool_C u out) S)) ∨ (r = Exn (Inr ()) ∧ ssfc q s1 ef u)⦄"
proof -
  obtain xs where ev: "int.rep u ef xs" using E by (auto simp: efi_def)
  show ?thesis
    supply runs_to_weaken[OF ss_unfrz_spec[OF rt sl E ed lcr], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule int.rep_valid[OF ev])
    subgoal premises P for t S using ss_fin_vcg[OF lcr lco P(1) P(3)] resok_skp[OF ro P(4)] P(2) by simp
    subgoal by (auto simp: ssfc_def)
    done
qed

lemma ss_rest_unsat:
  fixes rp out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct" and lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
    and E: "efi q s1 ef u" and rt: "sr.simp_rep u q S" and sl: "slen S"
    and h: "heap_MsLbool_C u rp = ms_lbool_from_bool' 0" and ns: "¬ satisfiable F"
  shows "do { ss_mid q rp; do { guard (λs. IS_VALID(MsIntVec_C) s ef); i ← ss_unfrz q ef; skip }; ss_fin q ef out rp }
          ∙ u ⦃λr u. (r = Exn (Inl 1) ∧ sdisj q u ∧ otyk q s1 u ∧
            (∃S. sr.simp_rep u q S ∧ resok F ss (heap_MsLbool_C u out) S)) ∨ (r = Exn (Inr ()) ∧ ssfc q s1 ef u)⦄"
proof (rule runs_to_bind, rule runs_to_weaken[OF ss_mid_unsat[OF E lcr rt sl h ns, of ss]], goal_cases)
  case (1 r t)
  then obtain S' where r: "r = Result ()" and P: "efi q s1 ef t" "sr.simp_rep t q S'" "slen S'"
    "resok F ss (heap_MsLbool_C t rp) S'" by blast
  show ?case using ss_unf_fin[OF ed lcr lco P] r by simp
qed

lemma ss_rest_sat:
  fixes rp out :: "MsLbool_C ptr"
  assumes ND: "solve_nd_hyp q" and ed: "elim_fn_distinct" and lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
    and E: "efi q s1 ef t" and FZ: "frzK H F ss (length (asm (sb ss))) S1" and al: "length (asm (sb ss)) < 2^30"
    and h: "heap_MsLbool_C t rp = ms_lbool_from_bool' c" and c0: "c ≠ 0"
    and rt: "sr.simp_rep t q S" and I0: "einv H F S0" and ok0: "ok (sb S0)" and ek: "ekeep S1 S0"
    and eo: "eo_off_post S0 S" and asS: "asm (sb S) = asm (sb S1)"
  shows "do { ss_mid q rp; do { guard (λs. IS_VALID(MsIntVec_C) s ef); i ← ss_unfrz q ef; skip }; ss_fin q ef out rp }
          ∙ t ⦃λr u. (r = Exn (Inl 1) ∧ sdisj q u ∧ otyk q s1 u ∧
            (∃S. sr.simp_rep u q S ∧ resok F ss (heap_MsLbool_C u out) S)) ∨ (r = Exn (Inr ()) ∧ ssfc q s1 ef u)⦄"
proof (rule runs_to_bind, rule runs_to_weaken[OF ss_mid_sat[OF ND E lcr FZ al h c0 rt I0 ok0 ek eo asS]], goal_cases)
  case (1 r u)
  then consider (a) S' where "r = Result ()" "efi q s1 ef u" "sr.simp_rep u q S'" "slen S'"
      "resok F ss (heap_MsLbool_C u rp) S'"
    | (b) "r = Exn (Inr ())" "ssfc q s1 ef u" unfolding ssfc_def by blast
  then show ?case
  proof cases
    case (a S')
    show ?thesis using ss_unf_fin[OF ed lcr lco a(2-5)] a(1) by simp
  next
    case b then show ?thesis by simp
  qed
qed

lemma ss_core_spec:
  fixes rp out :: "MsLbool_C ptr"
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and EF: "elim_fr_hyp q H F" and ND: "solve_nd_hyp q"
    and r: "sr.simp_rep s1 q ss" and I: "einv H F ss" and E: "efi q s1 ef s1" and to: "turn_off ≠ 0"
    and al: "length (asm (sb ss)) < 2^30" and lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
  shows "ss_core q turn_off ef out rp True ∙ s1 ⦃λr u. (r = Exn (Inl 1) ∧ sdisj q u ∧ otyk q s1 u ∧
            (∃S. sr.simp_rep u q S ∧ resok F ss (heap_MsLbool_C u out) S)) ∨ (r = Exn (Inr ()) ∧ ssfc q s1 ef u)⦄"
proof -
  have FRZV: "ss_frz q ef ∙ s1 ⦃Q⦄"
    if "⋀t i S. efi q s1 ef t ⟹ sr.simp_rep t q S ⟹ frzK H F ss (length (asm (sb ss))) S ⟹ Q (Result i) t"
       "⋀t S. efi q s1 ef t ⟹ sr.simp_rep t q S ⟹ Q (Exn (Inr ())) t" for Q
    by (rule runs_to_weaken[OF ss_frz_spec[OF r I E ed]]) (use that in blast)
  show ?thesis
    unfolding ss_core_def when_def condition_True
    supply FRZV[runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for t S1
    proof -
      have IS: "einv H F S1" using P(3) by (simp add: frzK_def)
      show ?thesis
      proof (rule runs_to_weaken[OF ss_elim_spec[OF EH BH ed EF P(2) P(1) IS to lcr]], goal_cases)
        case (1 r u)
        then consider
            (z) c S where "r = Result ()" "efi q s1 ef u" "heap_MsLbool_C u rp = ms_lbool_from_bool' c" "c = 0"
              "¬ satisfiable F" "sr.simp_rep u q S" "slen S"
          | (o) c S0 S where "r = Result ()" "efi q s1 ef u" "heap_MsLbool_C u rp = ms_lbool_from_bool' c" "c ≠ 0"
              "sr.simp_rep u q S" "einv H F S0" "ok (sb S0)" "ekeep S1 S0" "eo_off_post S0 S" "asm (sb S) = asm (sb S1)"
          | (e) "r = Exn (Inr ())" "efiD q s1 ef u" "Dead u (bp q)"
          by blast
        then show ?case
        proof cases
          case (z c S)
          show ?thesis using ss_rest_unsat[OF ed lcr lco z(2) z(6) z(7) _ z(5), of ss] z(1,3,4) by simp
        next
          case (o c S0 S)
          show ?thesis using ss_rest_sat[OF ND ed lcr lco o(2) P(3) al o(3) o(4) o(5-10)] o(1) by simp
        next
          case e then show ?thesis by (simp add: ssfc_def)
        qed
      qed
    qed
    subgoal by (auto simp: ssfc_def)
    done
qed

section ‹The stack vector ‹extra_frozen››

lemma er_cellV:
  fixes u sb t :: lifted_globals and ef :: "MsIntVec_C ptr"
  defines "T ≡ heap_MsIntVec_C.stack_ptr_release 1 ef t"
  assumes al: "(ef, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing u)"
    and fr: "lframe (ptr_span ef) u sb" and ty: "heap_typing sb = d"
    and r: "sr.simp_rep u q ss" and sd: "sdisj q u"
  shows "sr.simp_rep sb q ss ∧ sr.ssfp sb q = sr.ssfp u q ∧ root_ptr_valid (heap_typing sb) ef ∧
         (∀a∈ptr_span ef. a ∉ sr.ssfp sb q ∧ fst (heap_typing sb a) ∧ a ∉ stack_free (heap_typing sb))"
    and "otykD q sb t ⟹ root_ptr_valid (heap_typing t) ef"
    and "sdisj q t ⟹ otykD q sb t ⟹ sdisj q T"
    and "sdisj q t ⟹ otyk q sb t ⟹ sr.simp_rep t q S ⟹ sr.simp_rep T q S ∧ otyk q u T"
    and "sdisj q t ⟹ otykD q sb t ⟹ Dead t (bp q) ⟹ Dead T (bp q) ∧ otykD q u T"
    and "sdisj q t ⟹ otykD q sb t ⟹ lframe (ptr_span ef) t T"
    and "otyk q u sb"
proof -
  note sf1 = hb_stack_alloc_facts[OF al]
  have dss: "ptr_span ef ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf1(2) by blast
  have R1: "sr.simp_rep sb q ss ∧ sr.ssfp sb q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr dss])
  have rv1: "root_ptr_valid (heap_typing sb) ef" using sf1(3) ty by simp
  have nsb1: "typ_uinfo_t TYPE(MsIntVec_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have cm: "∀a∈ptr_span ef. a ∉ sr.ssfp sb q ∧ fst (heap_typing sb a) ∧ a ∉ stack_free (heap_typing sb)"
    using ec_cell_ok[OF rv1 nsb1] R1 dss by blast
  show "sr.simp_rep sb q ss ∧ sr.ssfp sb q = sr.ssfp u q ∧ root_ptr_valid (heap_typing sb) ef ∧
         (∀a∈ptr_span ef. a ∉ sr.ssfp sb q ∧ fst (heap_typing sb a) ∧ a ∉ stack_free (heap_typing sb))"
    using R1 rv1 cm by blast
  have CT: "∀a∈ptr_span ef. heap_typing t a = heap_typing sb a ∧ a ∉ sfp t (bp q)"
    if "otykD q sb t" using that cm by (auto simp: otykD_def)
  show rvt: "root_ptr_valid (heap_typing t) ef" if "otykD q sb t"
    by (rule root_ptr_valid_cong[OF rv1]) (use CT[OF that] in simp)
  have stk: "stk u ef" using sf1(2,4) by (simp add: stk_def)
  have REL: "lframe (ptr_span ef) t T ∧ sdisj q T ∧ (∀a. a ∉ ptr_span ef ⟶ heap_typing T a = heap_typing t a)"
    if kt: "sdisj q t" and oy: "otykD q sb t"
  proof -
    have lr: "lframe (ptr_span ef) t T" unfolding T_def by (rule ivec_stack_release_local[OF stk rvt[OF oy]])
    have kT: "sdisj q T" unfolding T_def
      by (rule ec_sdisj_release[OF kt sd al]) (simp_all add: heap_MsIntVec_C.stack_ptr_release_def fold_keep)
    show ?thesis using lr kT lframe_typing_out[OF lr] by blast
  qed
  show "sdisj q T" if "sdisj q t" "otykD q sb t" using REL[OF that] by blast
  show "lframe (ptr_span ef) t T" if "sdisj q t" "otykD q sb t" using REL[OF that] by blast
  have OUT: "heap_typing sb a = heap_typing u a ∧ a ∉ sr.ssfp sb q ∧ a ∉ stack_free (heap_typing sb) ∧ a ∉ ptr_span ef"
    if a: "a ∉ sr.ssfp u q" "fst (heap_typing u a)" "a ∉ stack_free (heap_typing u)" for a
  proof -
    have ac: "a ∉ ptr_span ef" using a(3) sf1(2) by blast
    have e: "heap_typing sb a = heap_typing u a" using lframe_typing_out[OF fr] ac by blast
    show ?thesis using e ac a R1 ec_nsf_keep[OF a(3) e] by simp
  qed
  show "otyk q u sb" unfolding otyk_def using OUT by blast
  show "sr.simp_rep T q S ∧ otyk q u T" if kt: "sdisj q t" and oy: "otyk q sb t" and rt: "sr.simp_rep t q S"
  proof -
    note RL' = REL[OF kt otyk_otykD[OF oy]]
    have dt: "ptr_span ef ∩ sr.ssfp t q = {}" using oy cm by (auto simp: otyk_def)
    have rT: "sr.simp_rep T q S ∧ sr.ssfp T q = sr.ssfp t q" by (rule sr.simp_rep_frame[OF rt RL'[THEN conjunct1] dt])
    have "otyk q u T"
      unfolding otyk_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing sb a)" using O a by simp
      then have "heap_typing t a = heap_typing sb a ∧ a ∉ sr.ssfp t q" using oy O by (auto simp: otyk_def)
      then show "heap_typing T a = heap_typing u a ∧ a ∉ sr.ssfp T q" using RL' O rT by auto
    qed
    then show ?thesis using rT by blast
  qed
  show "Dead T (bp q) ∧ otykD q u T" if kt: "sdisj q t" and oy: "otykD q sb t" and dd: "Dead t (bp q)"
  proof -
    note RL' = REL[OF kt oy]
    obtain cs where rep: "solver_rep t (bp q) cs" "failed cs" using dd by (auto simp: Dead_def)
    have dt: "ptr_span ef ∩ sfp t (bp q) = {}" using CT[OF oy] by blast
    have e: "solver_rep T (bp q) cs ∧ sfp T (bp q) = sfp t (bp q)"
      by (rule solver_rep_frame[OF rep(1) RL'[THEN conjunct1] dt])
    have "otykD q u T"
      unfolding otykD_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
      have "fst (heap_typing sb a)" using O a by simp
      then have "heap_typing t a = heap_typing sb a ∧ a ∉ sfp t (bp q)" using oy O by (auto simp: otykD_def)
      then show "heap_typing T a = heap_typing u a ∧ a ∉ sfp T (bp q)" using RL' O e by auto
    qed
    then show ?thesis using e rep(2) by (auto simp: Dead_def)
  qed
qed

definition ss_in where
  "ss_in solver simplify turn_off ef out ≡
     heap_MsLbool_C.guard_with_fresh_stack_ptr 1 (λta. {[MsLbool_C 0]}) (λresult. do {
          ret ← gets (λs. simplify ≠ 0 ∧ use_simplification_C (heap_MsSimpSolver_C s solver) ≠ 0);
          finally (do { try (ss_core solver turn_off ef out result ret); ss_fail solver ef })
       })"

lemma ss_unfold3: "ms_simp_solve' solver simplify turn_off out = do {
   guard (λs. IS_VALID(MsSimpSolver_C) s solver);
   guard (λs. IS_VALID(MsSolver_C) s (bp solver));
   condition (λs. failed_C (heap_MsSolver_C s (bp solver)) ≠ 0) (return 0)
    (heap_MsIntVec_C.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λef. do {
       ret ← ms_vec_init' ef;
       ss_in solver simplify turn_off ef out
    }))
  }"
  unfolding ss_in_def by (rule ss_unfold2)

lemma ss_in_vcg:
  fixes out :: "MsLbool_C ptr"
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and EF: "elim_fr_hyp q H F" and ND: "solve_nd_hyp q"
    and rb: "sr.simp_rep s0 q ss" and sdb: "sdisj q s0" and I: "einv H F ss"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length (asm (sb ss)) < 2^30"
    and evb: "int.rep s0 ef []" and bb: "int.blk s0 ef = {}"
    and cmb: "∀a∈ptr_span ef. a ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 a) ∧ a ∉ stack_free (heap_typing s0)"
    and rvo: "root_ptr_valid (heap_typing s0) out" and olb: "ssloc q s0 (ptr_span out)"
    and doe: "ptr_span out ∩ ptr_span ef = {}"
    and OK: "⋀u S. sdisj q u ⟹ otyk q s0 u ⟹ sr.simp_rep u q S ⟹ resok F ss (heap_MsLbool_C u out) S ⟹ Q (Result 1) u"
    and FL: "⋀u. sdisj q u ⟹ otykD q s0 u ⟹ Dead u (bp q) ⟹ Q (Result 0) u"
  shows "ss_in q simplify turn_off ef out ∙ s0 ⦃Q⦄"
  unfolding ss_in_def
  apply (rule MsLbool_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d1 mp vs1
  proof -
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing s0)" using PA by simp
    let ?S1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs1 mp d1 s0"
    let ?R = "λu. heap_MsLbool_C.stack_ptr_release 1 mp u"
    note C = er_cellL[where ?vs1.0=vs1, OF al1 rb sdb]
    note sf1 = stack_alloc_facts[OF al1]
    have fr1: "lframe (ptr_span mp) s0 ?S1" using lbool_stack_acquire[OF al1, of vs1] by simp
    have r1: "sr.simp_rep ?S1 q ss" and e1: "sr.ssfp ?S1 q = sr.ssfp s0 q" and sd1: "sdisj q ?S1"
      and rv1: "root_ptr_valid (heap_typing ?S1) mp"
      and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    have fpb: "int.fp s0 ef = ptr_span ef" using bb by (simp add: int.fp_def)
    have dme: "ptr_span mp ∩ int.fp s0 ef = {}" using sf1(2) cmb fpb by blast
    have F1: "int.rep ?S1 ef [] ∧ int.fp ?S1 ef = int.fp s0 ef" using int.rep_frame[OF evb fr1] dme by blast
    have E1: "efi q ?S1 ef ?S1"
      unfolding efi_def efj_def using sd1 F1 fpb cmb e1 by auto
    have lcr: "lc0 q ?S1 ef mp" unfolding lc0_def using rv1 cm sf1(2) cmb by blast
    have dmo: "ptr_span out ∩ ptr_span mp = {}"
      using root_valid_not_stack_free[OF rvo] sf1(2) by fastforce
    have tyo: "∀a∈ptr_span out. heap_typing ?S1 a = heap_typing s0 a" using lframe_typing_out[OF fr1] dmo by blast
    have lco: "lc0 q ?S1 ef out"
      unfolding lc0_def
    proof
      show "root_ptr_valid (heap_typing ?S1) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
      show "∀a∈ptr_span out. a ∉ sr.ssfp ?S1 q ∧ a ∉ ptr_span ef ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
        using olb tyo e1 doe ec_nsf_keep by (fastforce simp: ssloc_def)
    qed
    have us: "s_use_simp ss" using I by (simp add: einv_def ebase_def)
    have ret: "simplify ≠ 0 ∧ use_simplification_C (heap_MsSimpSolver_C ?S1 q) ≠ 0"
      using sp us sr.simp_rep_scalars_heap[OF r1] by (simp add: simp_scalars_def)
    have CORE: "ss_core q turn_off ef out mp b ∙ ?S1 ⦃P⦄"
      if "b" "⋀u S. sdisj q u ⟹ otyk q ?S1 u ⟹ sr.simp_rep u q S ⟹ resok F ss (heap_MsLbool_C u out) S ⟹ P (Exn (Inl 1)) u"
         "⋀u. ssfc q ?S1 ef u ⟹ P (Exn (Inr ())) u" for b P
    proof -
      have "ss_core q turn_off ef out mp True ∙ ?S1 ⦃P⦄"
        by (rule runs_to_weaken[OF ss_core_spec[OF EH BH ed EF ND r1 I E1 to al lcr lco]]) (use that(2,3) in blast)
      then show ?thesis using that(1) by simp
    qed
    have FAIL: "ss_fail q ef ∙ u ⦃P⦄"
      if "ssfc q ?S1 ef u" "⋀w. sdisj q w ⟹ otykD q ?S1 w ⟹ Dead w (bp q) ⟹ P (Exn 0) w" for u P
      by (rule runs_to_weaken[OF ss_fail_spec[OF that(1)]]) (use that(2) in blast)
    have SUCC: "root_ptr_valid (heap_typing u) mp ∧ Q (Result 1) (?R u)"
      if "sdisj q u" "otyk q ?S1 u" "sr.simp_rep u q S" "resok F ss (heap_MsLbool_C u out) S" for u S
    proof -
      note T = C(4)[OF that(1,2,3)]
      have fr: "lframe (ptr_span mp) u (?R u)" by (rule C(6)[OF that(1) otyk_otykD[OF that(2)]])
      have "heap_MsLbool_C (?R u) out = heap_MsLbool_C u out"
        using fr dmo by (simp add: lframe_def heaps_agree_def Int_commute)
      then show ?thesis using C(2)[OF otyk_otykD[OF that(2)]] OK[OF C(3)[OF that(1) otyk_otykD[OF that(2)]]
          conjunct2[OF T] conjunct1[OF T]] that(4) by simp
    qed
    have DEADF: "root_ptr_valid (heap_typing u) mp ∧ Q (Result 0) (?R u)"
      if "sdisj q u" "otykD q ?S1 u" "Dead u (bp q)" for u
      using C(2)[OF that(2)] C(5)[OF that] FL C(3)[OF that(1,2)] by blast
    show ?thesis
      supply CORE[unfolded One_nat_def, runs_to_vcg] FAIL[unfolded One_nat_def, runs_to_vcg]
      apply runs_to_vcg
      subgoal by (rule sp)
      subgoal using ret by (simp add: One_nat_def)
      subgoal using SUCC[unfolded One_nat_def] by blast
      subgoal using SUCC[unfolded One_nat_def] by blast
      subgoal using DEADF[unfolded One_nat_def] by blast
      subgoal using DEADF[unfolded One_nat_def] by blast
      done
  qed
  done

section ‹‹ms_simp_solve'››

text ‹The total specification in the CLI/client shape (simplification
  requested, turn-off): a failure leaves a dead base; otherwise ‹*out› holds
  the answer: TRUE comes with a total model of the input formula and the
  assumptions (after model extension), FALSE means unsatisfiable under the
  assumptions, UNDEF is the third value.›
theorem ms_simp_solve'_spec:
  fixes out :: "MsLbool_C ptr"
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and EF: "elim_fr_hyp q H F" and ND: "solve_nd_hyp q"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length (asm (sb ss)) < 2^30"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve' q simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧
     ((r = Result 0 ∧ otykD q s t ∧ Dead t (bp q)) ∨
      (r = Result 1 ∧ otyk q s t ∧ (∃S. sr.simp_rep t q S ∧ resok F ss (heap_MsLbool_C t out) S)))⦄"
  unfolding ss_unfold3
  apply runs_to_vcg
  subgoal by (rule sr.simp_rep_valid[OF r])
  subgoal by (rule simp_bp_valid[OF sr.simp_rep_valid[OF r]])
  subgoal by (rule sd)
  subgoal by (simp add: otyk_otykD)
  subgoal using solver_failed_read[OF sr.simp_rep_base[OF r]] DeadI[OF sr.simp_rep_base[OF r]] by simp
  subgoal premises PA for d ef vs
  proof -
    have al0: "(ef, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)" using PA by simp
    let ?Sa = "heap_MsIntVec_C.stack_ptr_acquire 1 vs ef d s"
    note A = ivec_stack_acquire[OF al0, of vs]
    note sf = hb_stack_alloc_facts[OF al0]
    have v1: "IS_VALID(MsIntVec_C) ?Sa ef" using core.root_ptr_valid_ptr_valid[OF sf(3)] A by simp
    have sda: "sdisj q ?Sa" using sskeep_sdisj[OF sk_acq_MsIntVec_C[OF sskeep_refl[OF sd] al0]] by blast
    note INIT = runs_to_partial_runs_to_fuse[OF ms_vec_init'_sk[OF sskeep_refl[OF sda]] ms_vec_init'_spec_ty[OF v1]]
    have doe: "ptr_span out ∩ ptr_span ef = {}" using root_valid_not_stack_free[OF rvo] sf(2) by fastforce
    have AFTER: "ss_in q simplify turn_off ef out ∙ t ⦃λr u. root_ptr_valid (heap_typing u) ef ∧
        sdisj q (heap_MsIntVec_C.stack_ptr_release 1 ef u) ∧
        ((r = Result 0 ∧ otykD q s (heap_MsIntVec_C.stack_ptr_release 1 ef u) ∧ Dead (heap_MsIntVec_C.stack_ptr_release 1 ef u) (bp q)) ∨
         (r = Result 1 ∧ otyk q s (heap_MsIntVec_C.stack_ptr_release 1 ef u) ∧
          (∃S. sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 ef u) q S ∧
               resok F ss (heap_MsLbool_C (heap_MsIntVec_C.stack_ptr_release 1 ef u) out) S)))⦄"
      if P: "sskeep q ?Sa t" "heap_typing t = heap_typing ?Sa" "int.rep t ef []" "int.blk t ef = {}" "lframe (ptr_span ef) ?Sa t"
      for t
    proof -
      have sdt: "sdisj q t" using sskeep_sdisj[OF P(1)] .
      have fr: "lframe (ptr_span ef) s t" using lframe_trans[OF conjunct1[OF A] P(5)] by simp
      have ty: "heap_typing t = d" using P(2) A by simp
      note V = er_cellV[OF al0 fr ty r sd]
      have rb: "sr.simp_rep t q ss" and est: "sr.ssfp t q = sr.ssfp s q" and cmb: "∀a∈ptr_span ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
        using V(1) by blast+
      have tyo: "∀a∈ptr_span out. heap_typing t a = heap_typing s a" using lframe_typing_out[OF fr] doe by blast
      have rvt: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
      have olt: "ssloc q t (ptr_span out)" using ol tyo est ec_nsf_keep by (fastforce simp: ssloc_def)
      show ?thesis
      proof (rule ss_in_vcg[OF EH BH ed EF ND rb sdt I sp to al P(3,4) cmb rvt olt doe], goal_cases)
        case (1 u S)
        note T = V(4)[OF 1(1,2,3)]
        have fr2: "lframe (ptr_span ef) u (heap_MsIntVec_C.stack_ptr_release 1 ef u)" by (rule V(6)[OF 1(1) otyk_otykD[OF 1(2)]])
        have "heap_MsLbool_C (heap_MsIntVec_C.stack_ptr_release 1 ef u) out = heap_MsLbool_C u out"
          using fr2 doe by (simp add: lframe_def heaps_agree_def Int_commute)
        then show ?case using V(2)[OF otyk_otykD[OF 1(2)]] V(3)[OF 1(1) otyk_otykD[OF 1(2)]] T 1(4) by auto
      next
        case (2 u)
        then show ?case using V(2)[OF 2(2)] V(3)[OF 2(1,2)] V(5)[OF 2] by blast
      qed
    qed
    show ?thesis
      supply runs_to_weaken[OF INIT, unfolded One_nat_def, runs_to_vcg]
      apply runs_to_vcg
      subgoal premises P for t
      proof -
        have l5: "lframe (ptr_span ef) (heap_MsIntVec_C.stack_ptr_acquire (Suc 0) vs ef d s) t" using P(5) by simp
        show ?thesis
          by (rule runs_to_weaken[OF AFTER[unfolded One_nat_def, OF P(1-4) l5]]) simp
      qed
      done
  qed
  done

section ‹‹ms_simp_solve_limited'››

text ‹The wrapper copies the caller's assumption vector into the base and
  calls ‹ms_simp_solve›.  The simplifier invariant is required of the state
  with the new assumptions (‹ss⦇sb := (sb ss)⦇asm := A⦈⦈›), the state the copy
  produces.›
theorem ms_simp_solve_limited'_spec:
  fixes out :: "MsLbool_C ptr"
  assumes EH: "elim_hyp q H F" and BH: "bsubv_hyp q H F" and ed: "elim_fn_distinct"
    and EF: "elim_fr_hyp q H F" and ND: "solve_nd_hyp q"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_limited' q av simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧
     ((r = Result 0 ∧ otykD q s t ∧ Dead t (bp q)) ∨
      (r = Result 1 ∧ otyk q s t ∧
       (∃S. sr.simp_rep t q S ∧ resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) (heap_MsLbool_C t out) S)))⦄"
proof -
  let ?ss = "ss⦇sb := (sb ss)⦇asm := A⦈⦈"
  note rb = sr.simp_rep_base[OF r]
  have f: "IAssumptions ≠ IAssigns" "IAssumptions ≠ ITrail" by simp_all
  have eq: "iupd IAssumptions (λ_. map sint (map word_of_int A :: 32 word list)) (sb ss) = (sb ss)⦇asm := A⦈"
    using map_sint_woi[OF av(2)] by (simp add: comp_def)
  have eqp: "ivp (bp q) IAssumptions = PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])" by simp
  note COPY = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_sk[OF sskeep_refl[OF sd]] ms_vec_copy'_solver[OF rb f av(1) dis]]
  have AFT: "ms_simp_solve' q simplify turn_off out ∙ t ⦃λr u. sdisj q u ∧
     ((r = Result 0 ∧ otykD q s u ∧ Dead u (bp q)) ∨
      (r = Result 1 ∧ otyk q s u ∧ (∃S. sr.simp_rep u q S ∧ resok F ?ss (heap_MsLbool_C u out) S)))⦄"
    if k: "sskeep q s t" and rt: "solver_rep t (bp q) ((sb ss)⦇asm := A⦈)" and st: "sstep s (bp q) {} t" for t
  proof -
    have hk: "coll_hook (hooks ((sb ss)⦇asm := A⦈)) ≠ 0 ⟶ coll_ctx (hooks ((sb ss)⦇asm := A⦈)) = ptr_val q"
      using sr.simp_rep_ctx[OF r] by simp
    note CS = sr.simp_rep_core_step[OF r st rt _ sskeep_ssded[OF k] hk]
    have r1: "sr.simp_rep t q ?ss" and sub: "sr.ssfp t q ⊆ sr.ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
      using CS by simp_all
    obtain B where b: "sfresh s (sfp s (bp q)) B" "lframe (sfp s (bp q) ∪ B ∪ {}) s t" "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
      using st by (auto simp: sstep_def)
    have fs: "sfp s (bp q) ⊆ sr.ssfp s q" by (rule sr.sfp_ssfp)
    have "simp_step q s t"
      unfolding simp_step_def
    proof (intro exI conjI)
      show "sfresh s (sr.ssfp s q) B" using b(1) fs by (auto simp: sfresh_def)
      show "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF b(2)]) (use fs in blast)
      show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using sub b(3) by blast
    qed
    then have ot: "otyk q s t" by (rule simp_step_otyk)
    have sdt: "sdisj q t" by (rule sskeep_sdisj[OF k])
    have tyo: "∀a∈ptr_span out. heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q"
      using ot ol by (auto simp: otyk_def ssloc_def)
    have rvt: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
    have olt: "ssloc q t (ptr_span out)" using ol tyo ec_nsf_keep by (fastforce simp: ssloc_def)
    have al': "length (asm (sb ?ss)) < 2^30" using al by simp
    show ?thesis
      by (rule runs_to_weaken[OF ms_simp_solve'_spec[OF EH BH ed EF ND r1 sdt I sp to al' rvt olt]])
         (use otyk_trans[OF ot] otyk_otykD_trans[OF ot] in blast)
  qed
  have FL: "solver_fail' (bp q) ∙ s ⦃λr u. r = Result 0 ∧ sdisj q u ∧ otykD q s u ∧ Dead u (bp q)⦄"
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sd]] solver_fail'_sfailed[OF r]]], goal_cases)
    case (1 res w)
    have sf: "sfailed q ss s w" and sk: "sskeep q s w" using 1 by blast+
    have "otyk q s w" using sf simp_step_otyk by (auto simp: sfailed_def)
    moreover have "Dead w (bp q)" using sf DeadI[OF sr.simp_rep_base] by (auto simp: sfailed_def)
    ultimately show ?case using 1 sskeep_sdisj[OF sk] otyk_otykD by blast
  qed
  show ?thesis
    unfolding ms_simp_solve_limited'_def
    supply runs_to_weaken[OF COPY[unfolded eqp], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule sd)
    subgoal by (simp add: otyk_otykD)
    subgoal using solver_failed_read[OF rb] DeadI[OF rb] by simp
    subgoal premises P for t
    proof -
      have m: "map (sint ∘ (word_of_int :: int ⇒ 32 word)) A = A" using map_sint_woi[OF av(2)] by (simp add: comp_def)
      show ?thesis by (rule AFT[OF P(2) _ P(5)]) (use P(3) m in simp)
    qed
    subgoal by (rule runs_to_weaken[OF FL]) auto
    done
qed

end
