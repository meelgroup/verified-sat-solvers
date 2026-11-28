(* WP5: the parametric hypothesis on the non-verbose backward subsumption
   ms_simp_backward_subsumption' (verbose = 0 wrapper), as called by
   ms_simp_eliminate_var' (c/minisat_simp.c, after the watch-list release).
   Same statement as Simp_Eliminate.bsubv_hyp with the callee replaced; the
   Simp_Subsume agent discharges it (core/Simp_Subsume_Bridge.thy). *)
theory Simp_BsubW
  imports Simp_Eliminate
begin

definition bsubw_hyp :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ bool" where
  "bsubw_hyp q H F ⟷ (∀s ss (inz::lifted_globals) outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ einv H F ss ⟶ ok (sb ss) ⟶
     root_ptr_valid (heap_typing s) outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_backward_subsumption' q outp ∙ s ⦃λres t. sdisj q t ∧ ofr q (ptr_span outp) s t ∧
       ((res = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t outp ∧
          (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧ selim ss' = selim ss ∧
            ((heap_w8 t outp = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
             (heap_w8 t outp ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧ s_queue ss' = [] ∧
              (asynch_interrupt (cfg (sb ss')) ∨
               (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
                (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss))))))) ∨
        (res = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))⦄)"

end
