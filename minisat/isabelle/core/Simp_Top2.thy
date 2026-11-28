(*
  Unconditional top-level memory-safety, termination and SAT/UNSAT soundness
  theorems for the MiniSAT simplifier (SimpSolver), discharging every
  hypothesis of Simp_Top.shyps:
    - elim_hyp:    Simp_Elim7.elim_hyp_full
    - bsubv_hyp:   Simp_Subsume_Bridge.bsubv_hyp_holds
    - elim_fr_hyp: Simp_Solve.elim_fr_hyp_holds
    - solve_nd_hyp: Simp_SolveNd.solve_nd_hyp_holds
    - sfail_hyp:   Simp_Fail.sfail_hyp_holds
    - elim_fn_distinct and simp_collect_hook ≠ NULL: core_global_addresses.
*)
theory Simp_Top2
  imports Simp_Fail
begin

theorem (in core_global_addresses) shyps_open_holds: "shyps_open q"
  unfolding shyps_open_def
  using elim_hyp_full bsubv_hyp_holds elim_fr_hyp_holds[OF _ _ elim_fn_distinct]
        solve_nd_hyp_holds sfail_hyp_holds
  by blast

theorem (in core_global_addresses) shyps_holds: "shyps q"
  by (rule shyps_open[OF shyps_open_holds])

theorem (in core_global_addresses) ssolve_stage_full:
  fixes out :: "MsLbool_C ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "Simp_Top.cinv F ss"
    and sub: "set F ⊆ set Cs" and e: "F = Cs ∨ ¬ satisfiable F"
    and av: "irep s av A" and la: "length A < 2^30"
    and xl: "ssloc q s (int.fp s av ∪ ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_simp_solve_limited' q av 1 1 out ∙ s ⦃λr t. sdisj q t ∧ ssloc q t (ptr_span out) ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (∃S. sr.simp_rep t q S ∧ (r = Result 1 ⟶ cres Cs A (nv (sb ss)) (heap_MsLbool_C t out) (model (sb S))))⦄"
  using shyps_holds[of q] unfolding shyps_def
  by (intro ssolve_stage[OF _ _ _ _ _ _ _ r sd I sub e av la xl rvo]) blast+

theorem (in core_global_addresses) sadd_solve_stage_full:
  fixes out :: "MsLbool_C ptr"
  assumes rep: "sr.simp_rep t1 q c1" and ci: "Simp_Top.cinv [] c1" and ok: "ok (sb c1)" and sd: "sdisj q t1"
    and cl: "list_all2 (spok t1) xs Cs"
    and pd: "pdisj (map (pc t1) xs @ [int.fp t1 av, ptr_span out])"
    and xl: "ssloc q t1 (⋃ (pc t1 ` set xs) ∪ (int.fp t1 av ∪ ptr_span out))"
    and av: "irep t1 av A" and rvo: "root_ptr_valid (heap_typing t1) out" and la: "length A < 2 ^ 30"
  shows "(do { r ← sadd_clauses q xs; if r = 0 then return 0 else ms_simp_solve_limited' q av 1 1 out }) ∙ t1
     ⦃scpost Cs A (nv (sb c1)) q out⦄"
  by (rule sadd_solve_stage[OF shyps_holds rep ci ok sd cl pd xl av rvo la])

theorem (in core_global_addresses) simp_client_solve_spec_full:
  assumes sd: "sdisj q s"
    and ro: "∀c∈set qs. root_ptr_valid (heap_typing s) (outp c)"
    and cl: "list_all2 (spok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span q # map (λc. ptr_span (outp c)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and la: "length A < 2 ^ 30"
  shows "simp_client_solve q qs xs av out ∙ s ⦃scpost Cs A (length qs) q out⦄"
  by (rule simp_client_solve_spec[OF shyps_holds sd ro cl av rvo dj loc nb la])

theorem (in core_global_addresses) simp_client_safe_and_sound_full:
  assumes sd: "sdisj q s"
    and ro: "∀c∈set qs. root_ptr_valid (heap_typing s) (outp c)"
    and cl: "list_all2 (spok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span q # map (λc. ptr_span (outp c)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and la: "length A < 2 ^ 30"
  shows "simp_client q qs xs av out ∙ s ⦃λr u. (r = Result 0 ∨ r = Result 1) ∧ (∀x∈ptr_span out. fst (heap_typing u x)) ∧
     (∃t S. sr.simp_rep t q S ∧ lframe (sr.ssfp t q) t u ∧ (∀x∈sr.ssfp t q - ptr_span q. ¬ fst (heap_typing u x)) ∧
        heap_MsLbool_C u out = heap_MsLbool_C t out ∧
        (r = Result 1 ⟶ cres Cs A (length qs) (heap_MsLbool_C u out) (model (sb S))))⦄"
  by (rule simp_client_safe_and_sound[OF shyps_holds sd ro cl av rvo dj loc nb la])

end
