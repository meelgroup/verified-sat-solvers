(* The top-level client theorems of Top.thy with the search-loop contract
   search_hyp discharged (Search3: search_hyp_full, from search_hyp_holds and conf_fail_hyp_holds).
   The hypotheses that remain are exactly the caller layout/range
   conditions; the trusted base is listed in Top.thy. *)
theory Top2
  imports Top Search3
begin

theorem client_solve_sound_full:
  assumes v: "IS_VALID(MsSolver_C) s p"
    and ro: "∀q∈set qs. root_ptr_valid (heap_typing s) (outp q)"
    and cl: "list_all2 (pok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span p # map (λq. ptr_span (outp q)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and rng: "∀C∈set Cs. ∀l∈set C. lit_var l < length qs"
    and la: "length A < 2 ^ 30"
  shows "client_solve p qs xs av out ∙ s ⦃λr t. cfr s p (creg s qs xs av out) t ∧
           (∀x∈ptr_span out. x ∉ sfp t p) ∧ (∃c. solver_rep t p c) ∧
           ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ sound_result Cs A p out t))⦄"
  by (rule client_solve_sound[OF v ro cl av rvo dj loc nb rng la search_hyp_full[OF la]])

theorem client_safe_and_sound_full:
  assumes v: "IS_VALID(MsSolver_C) s p"
    and ro: "∀q∈set qs. root_ptr_valid (heap_typing s) (outp q)"
    and cl: "list_all2 (pok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span p # map (λq. ptr_span (outp q)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and rng: "∀C∈set Cs. ∀l∈set C. lit_var l < length qs"
    and la: "length A < 2 ^ 30"
  shows "client p qs xs av out ∙ s ⦃λr u.
     (∃B. sfresh s (ptr_span p ∪ creg s qs xs av out) B ∧ lframe (ptr_span p ∪ creg s qs xs av out ∪ B) s u) ∧
     IS_VALID(MsSolver_C) u p ∧ MsSolver_C.failed_C (heap_MsSolver_C u p) = 1 ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (r = Result 1 ⟶ (∃res. heap_MsLbool_C u out = sres_enc res ∧
        (res = SR_True ⟶ sat_under Cs A) ∧ (res = SR_False ⟶ ¬ sat_under Cs A))) ∧
     (∃t. cfr s p (creg s qs xs av out) t ∧ (r = Result 1 ⟶ sound_result Cs A p out t) ∧ (r = Result 0 ⟶ Dead t p) ∧
          lframe (sfp t p) t u ∧ (∀x∈sfp t p - ptr_span p. ¬ fst (heap_typing u x)))⦄"
  by (rule client_safe_and_sound[OF v ro cl av rvo dj loc nb rng la search_hyp_full[OF la]])

text ‹Special case: no assumptions.  FALSE means the clause set is
  unsatisfiable.›
corollary unsat_no_assumptions: "¬ sat_under Cs [] ⟷ ¬ satisfiable Cs"
  by (simp add: sat_under_def satisfiable_def)

end
