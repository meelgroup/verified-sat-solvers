(* SIMP_PLAN WP6: the simp_wf_full form (core/Simp_Inv.thy) of
   SAddClause4.ms_simp_add_clause'_spec, the simp-mode ms_simp_add_clause
   (c/minisat_simp.c) without the redundancy check.  A separate theory so
   that neither SAddClause4 nor Simp_Inv has to import the other. *)
theory SAddClause_Full
  imports SAddClause4 Simp_Inv
begin

corollary ms_simp_add_clause'_full:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "simp_wf_full H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and ro: "root_ptr_valid (heap_typing s) out" and od: "ptr_span out ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "ms_simp_add_clause' q lp out ∙ s ⦃λres t. sastep q lp (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧ (∃W. irep t lp W) ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have LN: "length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧ length (s_touched ss) = nv (sb ss)"
    if "s_use_simp ss" using simp_wf_fullD(8-10)[OF w that] by simp
  show ?thesis
    by (rule runs_to_weaken[OF ms_simp_add_clause'_spec[OF r sd ed simp_wf_fullD(1)[OF w] d0 nrc lent lel ir ls dl LN ro od]])
       (auto simp: simp_wf_full_def simp_lens_def)
qed

end
