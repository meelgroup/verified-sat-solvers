(* WP5 Simp_Subsume3: the outer loop of ms_simp_backward_subsumption_verbose'
   (c/minisat_simp.c lines 404-495), the main theorem (generic in the verbose
   flag) and the wrapper ms_simp_backward_subsumption' (continuation of
   Simp_Subsume2). *)
theory Simp_Subsume3
  imports Simp_Subsume2 "MiniSat_AC2.Api"
begin

section ‹The outer loop body as AutoCorres2 produces it›

definition bs_tail where
  "bs_tail solver cnA delA subA ≡ do {
     ret'unsigned_long'1 ← gets_the (ms_queue_size' (sque solver));
     ret ← condition (λs. 0 < ret'unsigned_long'1)
       (return (1::int))
       (do {
          x ← guard (λs. IS_VALID(MsSimpSolver_C) s solver);
          guard (λs. IS_VALID(MsSolver_C) s (bp solver));
          gets (λs. if SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s solver))
                         < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp solver)))
                    then 1 else 0)
        });
     return (cnA, delA, ret, subA)
   }"

definition bs_rest where
  "bs_rest solver verbose out cnA delA subA ≡ do {
     (count, deleted_literals, subsumed) ← bs_iter solver verbose out (bp solver) cnA delA subA;
     liftE (bs_tail solver count deleted_literals subsumed)
   }"

definition bs_mid where
  "bs_mid solver verbose out cnA delA subA ≡ do {
     x ← gets_the (ms_queue_size' (sque solver));
     x ← liftE (condition (λs. x = 0)
            (do {
               x ← guard (λs. IS_VALID(MsSimpSolver_C) s solver);
               guard (λs. IS_VALID(MsSolver_C) s (bp solver));
               gets (λs. if SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s solver))
                              < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp solver)))
                         then 1 else 0)
             })
            (return (0::int)));
     x ← unless (x = 0) (bs_dummy solver (bp solver));
     bs_rest solver verbose out cnA delA subA
   }"

definition bs_body where
  "bs_body solver verbose out ≡ (λ(count, deleted_literals, ret::int, subsumed). do {
     x ← liftE (ms_solver_interrupted' (bp solver));
     x ← unless (x = 0) (bs_intr solver (bp solver));
     bs_mid solver verbose out count deleted_literals subsumed
   })"

lemma bs_fold3: "ms_simp_backward_subsumption_verbose' solver verbose out =
  do {
    guard (λs. IS_VALID(MsSimpSolver_C) s solver);
    guard (λs. IS_VALID(MsSolver_C) s (bp solver));
    condition (λs. failed_C (heap_MsSolver_C s (bp solver)) ≠ 0)
      (solver_fail' (bp solver))
      (condition (λs. MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s (bp solver))) ≠ 0)
         (solver_fail' (bp solver))
         (condition (λs. use_simplification_C (heap_MsSimpSolver_C s solver) = 0)
            (solver_fail' (bp solver))
            (condition (λs. sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) < 0)
               (solver_fail' (bp solver))
               (do {
                  ret'unsigned_long'1 ← gets_the (ms_queue_size' (sque solver));
                  ret ← condition (λs. 0 < ret'unsigned_long'1) (return (1::int))
                    (gets (λs. if SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s solver))
                                    < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp solver)))
                               then 1 else 0));
                  finally
                   (do {
                      try (do {
                             (count, deleted_literals, ret, subsumed) ←
                               whileLoop (λ(count, deleted_literals, ret, subsumed) s. ret ≠ 0)
                                 (bs_body solver verbose out) (0, 0, ret, 0);
                             skip
                           });
                      guard (λs. IS_VALID(8 word) s out);
                      modify (heap_w8_update (λh. h(out := 1)));
                      throw 1
                    })
                }))))
  }"
  unfolding bs_fold2 bs_body_def bs_mid_def bs_rest_def bs_tail_def return_bind by (rule refl)

section ‹Helper facts›

lemma bs_tmp_not_slive:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
  shows "¬ slive ss (s_tmpunit ss)"
proof -
  note W = simp_wfBD[OF w]
  have X: "X = {s_tmpunit ss}" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(4))
  have "s_tmpunit ss ∉ db_refs (sb ss)" using SW5_X_alive[OF swfBD(6)[OF W(1)]] X by simp
  then show ?thesis by (auto simp: slive_def db_refs_def)
qed

lemma bs_bwd_test:
  assumes r: "sr.simp_rep s q ss" and b0: "0 ≤ s_bwd_assigns ss"
  shows "(SCAST(32 signed → 64) (bwdsub_assigns_C (heap_MsSimpSolver_C s q)) <
          MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp q)))) =
         (nat (s_bwd_assigns ss) < length (trail (sb ss)))"
proof -
  have sv: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C s q)) = s_bwd_assigns ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have tl: "unat (MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp q)))) = length (trail (sb ss))"
    using int.rep_len[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF r], of ITrail, THEN conjunct1]]
    by (simp only: heap_MsSolver_C_comp_reads) simp
  show ?thesis using bwd_unat[of "bwdsub_assigns_C (heap_MsSimpSolver_C s q)"] sv b0 tl
    by (simp add: word_less_nat_alt)
qed

lemma bs_bwd_test2:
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
  show ?thesis using bwd_unat[of "bwdsub_assigns_C (heap_MsSimpSolver_C s q)"] sv b0 tl
    by (simp add: word_less_nat_alt)
qed

lemma bs_tlim_test:
  assumes r: "sr.simp_rep s q ss"
  shows "(MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s (bp q))) = 0) = (tlim (sb ss) = [])"
proof -
  have tl: "unat (MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s (bp q)))) = length (tlim (sb ss))"
    using int.rep_len[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF r], of ITrailLim, THEN conjunct1]]
    by (simp only: heap_MsSolver_C_comp_reads) simp
  show ?thesis using tl by (metis length_0_conv unat_eq_zero)
qed

lemma bs_qsize:
  assumes r: "sr.simp_rep s q ss"
  shows "ms_queue_size' (sque q) s = Some (of_nat (length (s_queue ss)))"
    "unat (of_nat (length (s_queue ss)) :: 64 word) = length (s_queue ss)"
    "((of_nat (length (s_queue ss)) :: 64 word) = 0) = (s_queue ss = [])"
    "(0 < (of_nat (length (s_queue ss)) :: 64 word)) = (s_queue ss ≠ [])"
proof -
  note qr = sr_simp_rep_queue[OF r]
  show "ms_queue_size' (sque q) s = Some (of_nat (length (s_queue ss)))" by (rule ms_queue_size'_spec[OF qr])
  have lb: "length (s_queue ss) < 2^62" using qr queue_len_bound by (auto simp: queue_rep_def)
  show u: "unat (of_nat (length (s_queue ss)) :: 64 word) = length (s_queue ss)"
    using lb by (simp add: unat_of_nat_eq)
  show "((of_nat (length (s_queue ss)) :: 64 word) = 0) = (s_queue ss = [])"
    using u by (metis length_0_conv unat_0 word_unat.Rep_inverse')
  then show "(0 < (of_nat (length (s_queue ss)) :: 64 word)) = (s_queue ss ≠ [])"
    by (metis word_neq_0_conv)
qed

text ‹The cell ‹out› stays a root-valid cell outside the footprint along ‹nstep›.›
lemma bs_out_ok:
  assumes st: "nstep q (ptr_span out) s0 t" and ty: "∀a∈ptr_span out. heap_typing t a = heap_typing s0 a"
    and ov: "root_ptr_valid (heap_typing s0) (out :: 8 word ptr)" "ptr_span out ∩ sr.ssfp s0 q = {}"
  shows "root_ptr_valid (heap_typing t) out" "ptr_span out ∩ sr.ssfp t q = {}"
    "∀a∈ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
proof -
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have ou: "∀a∈ptr_span out. fst (heap_typing s0 a) ∧ a ∉ stack_free (heap_typing s0)"
    by (rule root_cell_ok[OF ov(1) nsb])
  show rv: "root_ptr_valid (heap_typing t) out" using root_ptr_valid_cong[OF ov(1), of "heap_typing t"] ty by auto
  show d: "ptr_span out ∩ sr.ssfp t q = {}" using nstep_avoid[OF st, of "ptr_span out"] ou ov(2) by blast
  show "∀a∈ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    using root_cell_ok[OF rv nsb] d by blast
qed

lemma bs_nstep_simp:
  assumes st: "nstep q (ptr_span out) s0 t" and ty: "∀a∈ptr_span out. heap_typing t a = heap_typing s0 a"
    and ov: "root_ptr_valid (heap_typing s0) (out :: 8 word ptr)" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and ss: "simp_step q t u"
  shows "nstep q (ptr_span out) s0 u" "∀a∈ptr_span out. heap_typing u a = heap_typing s0 a"
proof -
  note O = bs_out_ok[OF st ty ov]
  show "nstep q (ptr_span out) s0 u" by (rule nstep_simp_trans[OF st ss O(3)])
  have "ptr_span out ∩ sr.ssfp u q = {} ∧ (∀x∈ptr_span out - {}. heap_typing u x = heap_typing t x)"
    by (rule nstep_avoid[OF nstep_simp[OF ss, of "{}"]]) (use O(3) in blast)
  then show "∀a∈ptr_span out. heap_typing u a = heap_typing s0 a" using ty by simp
qed

lemma bs_nstep_nstep:
  assumes st: "nstep q (ptr_span out) s0 t" and ty: "∀a∈ptr_span out. heap_typing t a = heap_typing s0 a"
    and ov: "root_ptr_valid (heap_typing s0) (out :: 8 word ptr)" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and s2: "nstep q (ptr_span out) t u" and ty2: "∀a∈ptr_span out. heap_typing u a = heap_typing t a"
  shows "nstep q (ptr_span out) s0 u" "∀a∈ptr_span out. heap_typing u a = heap_typing s0 a"
  using nstep_trans[OF st s2 bs_out_ok(3)[OF st ty ov]] ty ty2 by simp_all

lemma bs_dfr:
  assumes st: "nstep q (ptr_span out) s0 t" and ty: "∀a∈ptr_span out. heap_typing t a = heap_typing s0 a"
    and d: "Simp_Subsume.dfr q t u"
  shows "Simp_Subsume.dfr q s0 u"
  by (rule dfr_nstep[OF st _ d]) (use ty in simp)

lemma bs_write_out:
  fixes v :: "8 word"
  assumes r: "sr.simp_rep t q S" and sd: "sdisj q t" and st: "nstep q (ptr_span out) s0 t"
    and ty: "∀a∈ptr_span out. heap_typing t a = heap_typing s0 a"
    and ov: "root_ptr_valid (heap_typing s0) (out :: 8 word ptr)" "ptr_span out ∩ sr.ssfp s0 q = {}"
  defines "t' ≡ heap_w8_update (λh. h(out := v)) t"
  shows "sr.simp_rep t' q S ∧ sdisj q t' ∧ nstep q (ptr_span out) s0 t' ∧
         (∀a∈ptr_span out. heap_typing t' a = heap_typing s0 a) ∧ heap_w8 t' out = v ∧ IS_VALID(8 word) t out ∧
         root_ptr_valid (heap_typing t') out"
proof -
  note O = bs_out_ok[OF st ty ov]
  have R: "sr.simp_rep t' q S ∧ sr.ssfp t' q = sr.ssfp t q"
    unfolding t'_def by (rule sr.simp_rep_frame[OF r lframe_w8_upd O(2)])
  have tyt: "heap_typing t' = heap_typing t" by (simp add: t'_def)
  have "nstep q (ptr_span out) t t'" unfolding t'_def
    by (rule nstep_lframe[OF lframe_w8_upd]) (use R in ‹simp_all add: t'_def›)
  then have "nstep q (ptr_span out) s0 t'" by (rule bs_nstep_nstep(1)[OF st ty ov]) (simp add: tyt)
  moreover have "sdisj q t'" using sd by (simp add: sdisj_def t'_def)
  moreover have "IS_VALID(8 word) t out" using O(1) by (rule core.root_ptr_valid_ptr_valid)
  ultimately show ?thesis using R tyt ty O(1) by (simp add: t'_def)
qed

lemma bs_tail_spec:
  assumes r: "sr.simp_rep t q S" and b0: "0 ≤ s_bwd_assigns S"
    and Q: "⋀ret. (ret ≠ 0 ⟷ s_queue S ≠ [] ∨ nat (s_bwd_assigns S) < length (trail (sb S))) ⟹
                 Q (Result (c, d, ret, e)) t"
  shows "liftE (bs_tail q c d e) ∙ t ⦃Q⦄"
  unfolding bs_tail_def
  apply runs_to_vcg
  apply (rule exI, rule conjI, rule bs_qsize(1)[OF r])
  apply runs_to_vcg
  using bs_qsize(2-4)[OF r] bs_bwd_test[OF r b0] bs_bwd_test2[OF r b0] sr.simp_rep_valid[OF r]
    solver_rep_valid[OF sr.simp_rep_base[OF r]] Q
  by auto

section ‹The loop invariant›

text ‹What the loop keeps relative to the state ‹ss0› at its entry.›
definition bkeep :: "sst ⇒ sst ⇒ bool" where
  "bkeep S S' ⟷ skeep S S' ∧ s_tmpunit S' = s_tmpunit S ∧ s_subsumption_lim S' = s_subsumption_lim S ∧
     slits S' ≤ slits S ∧ (slits S' = slits S ⟶ s_eheap S' = s_eheap S ∧ s_ntouched S' = s_ntouched S) ∧
     (qh (sb S) = length (trail (sb S)) ⟶ qh (sb S') = length (trail (sb S')))"

lemma bkeep_refl[simp]: "bkeep S S"
  by (simp add: bkeep_def)

lemma bkeep_trans: "bkeep S1 S2 ⟹ bkeep S2 S3 ⟹ bkeep S1 S3"
  unfolding bkeep_def by (auto intro: skeep_trans)

lemma jrel_bkeep: "jrel S S' ⟹ bkeep S S'"
  unfolding jrel_def bkeep_def by blast

lemma bkeep_queue: "bkeep S (S⦇s_queue := Q⦈)"
proof -
  have "slive (S⦇s_queue := Q⦈) = slive S" by (simp add: slive_def fun_eq_iff)
  then show ?thesis by (simp add: bkeep_def skeep_def slits_def)
qed

text ‹The same after the interrupt exit (sticky flag set).›
definition bkeepI :: "sst ⇒ sst ⇒ bool" where
  "bkeepI S S' ⟷ skeep S (S'⦇sb := (sb S')⦇cfg := cfg (sb S)⦈⦈) ∧
     cfg (sb S') = (cfg (sb S))⦇asynch_interrupt := True⦈ ∧
     s_tmpunit S' = s_tmpunit S ∧ s_subsumption_lim S' = s_subsumption_lim S"

definition bs_lres :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ lifted_globals ⇒ sst ⇒ int ⇒ 64 word ⇒ formula ⇒
    32 word set ⇒ 32 word set ⇒ 32 word set ⇒ int × int × int × int ⇒ lifted_globals ⇒ bool" where
  "bs_lres q out s0 ss0 L H F R0 X Z a t ⟷ (case a of (cn, del, ret, sub) ⇒
     sdisj q t ∧ nstep q (ptr_span out) s0 t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s0 x) ∧
     0 ≤ cn ∧ cn ≤ INT_MAX ∧ 0 ≤ del ∧ del ≤ INT_MAX ∧ 0 ≤ sub ∧ sub ≤ INT_MAX ∧
     (∃ss R B. sr.simp_rep t q ss ∧ simp_wfB L B H F R X Z ss ∧ R0 ⊆ R ∧ s_bwd_assigns ss = int B ∧
        B ≤ length (trail (sb ss)) ∧ s_tmpunit ss ∉ set (s_queue ss) ∧ ok (sb ss) ∧ lrn (sb ss) = [] ∧
        s_use_simp ss ∧ L = s_subsumption_lim ss ∧ (ret ≠ 0 ⟷ s_queue ss ≠ [] ∨ B < length (trail (sb ss))) ∧
        bkeep ss0 ss))"

definition bs_lint :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ lifted_globals ⇒ sst ⇒ int ⇒ 64 word ⇒ formula ⇒
    32 word set ⇒ 32 word set ⇒ 32 word set ⇒ lifted_globals ⇒ bool" where
  "bs_lint q out s0 ss0 L H F R0 X Z t ⟷
     sdisj q t ∧ nstep q (ptr_span out) s0 t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s0 x) ∧
     (∃ss R B. sr.simp_rep t q ss ∧ simp_wf_full H F R X Z ss ∧ R0 ⊆ R ∧ s_queue ss = [] ∧ ok (sb ss) ∧
        asynch_interrupt (cfg (sb ss)) ∧ s_bwd_assigns ss = int B ∧ B ≤ length (trail (sb ss)) ∧
        qh (sb ss) ≤ length (trail (sb ss)) ∧ bfree L B R (sb ss) ∧ bkeepI ss0 ss)"

definition bs_lunsat :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ lifted_globals ⇒ sst ⇒ 64 word ⇒ formula ⇒
    32 word set ⇒ 32 word set ⇒ lifted_globals ⇒ bool" where
  "bs_lunsat q out s0 ss0 H F X Z t ⟷
     sdisj q t ∧ nstep q (ptr_span out) s0 t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s0 x) ∧
     heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
     (∃ss R. sr.simp_rep t q ss ∧ simp_wf_full H F R X Z (okF ss) ∧ skeep ss0 ss ∧
        s_tmpunit ss = s_tmpunit ss0 ∧ s_tmpunit ss ∉ set (s_queue ss))"

definition bs_li :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ lifted_globals ⇒ sst ⇒ int ⇒ 64 word ⇒ formula ⇒
    32 word set ⇒ 32 word set ⇒ 32 word set ⇒ ((8 word + unit) option, int × int × int × int) exception_or_result ⇒
    lifted_globals ⇒ bool" where
  "bs_li q out s0 ss0 L H F R0 X Z r t ⟷
     (∀a. r = Result a ⟶ bs_lres q out s0 ss0 L H F R0 X Z a t) ∧
     (r = Exn (Inr ()) ⟶ bs_lint q out s0 ss0 L H F R0 X Z t) ∧
     (r = Exn (Inl 1) ⟶ bs_lunsat q out s0 ss0 H F X Z t) ∧
     (r = Exn (Inl 0) ⟶ sdisj q t ∧ Simp_Subsume.dfr q s0 t ∧ fstepG q (ptr_span out) s0 t) ∧
     (∀e. r = Exn (Inl e) ⟶ e = 0 ∨ e = 1)"

text ‹Measure: the counters (bounded by ‹INT_MAX›), then ‹bwdsub_assigns›, then the queue length.›
definition bs_meas :: "MsSimpSolver_C ptr ⇒ ((int × int × int × int) × lifted_globals) rel" where
  "bs_meas q = inv_image (less_than <*lex*> less_than <*lex*> less_than)
     (λ((cn, del, ret, sub), t). (nat (2 * INT_MAX - del - sub),
        nat (INT_MAX - sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q))),
        unat (the (ms_queue_size' (sque q) t))))"

lemma wf_bs_meas: "wf (bs_meas q)"
  unfolding bs_meas_def by (intro wf_inv_image wf_lex_prod wf_less_than)

section ‹One iteration after the dummy load (‹bs_rest›)›

lemma prefix_nth_eq: "prefix xs ys ⟹ i < length xs ⟹ ys ! i = xs ! i"
  by (auto simp: prefix_def nth_append)

lemma skeep_queue: "skeep (S⦇s_queue := Q⦈) S' = skeep S S'"
  by (simp add: skeep_def)

lemma bkeep_skeep: "bkeep S S' ⟹ skeep S S'"
  by (simp add: bkeep_def)

lemma bs_rest_spec:
  fixes out :: "8 word ptr"
  assumes ed: "elim_fn_distinct" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and r: "sr.simp_rep u q ss" and sd: "sdisj q u" and st: "nstep q (ptr_span out) s0 u"
    and ty: "∀x∈ptr_span out. heap_typing u x = heap_typing s0 x"
    and w: "simp_wfB L B H F R X Z ss" and R0: "R0 ⊆ R" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))"
    and bw: "s_bwd_assigns ss = int B + (if DM then 1 else 0)" and ne: "s_queue ss ≠ []"
    and dmy: "DM ⟹ s_queue ss = [s_tmpunit ss] ∧ B < length (trail (sb ss)) ∧
                 set (clits (sb ss) (s_tmpunit ss)) = {trail (sb ss) ! B} ∧
                 cinv ss (s_tmpunit ss) (clits (sb ss) (s_tmpunit ss)) ∧ cl_ok (clits (sb ss) (s_tmpunit ss))"
    and nd: "¬ DM ⟹ s_tmpunit ss ∉ set (s_queue ss)"
    and bk: "bkeep ss0 ss"
    and cnt: "0 ≤ cn" "cn ≤ INT_MAX" "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  shows "bs_rest q vb out cn del sub ∙ u ⦃λr t. bs_li q out s0 ss0 L H F R0 X Z r t ∧
     (∀cn' d' ret' s'. r = Result (cn', d', ret', s') ⟶ del + sub ≤ d' + s' ∧
        sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) = s_bwd_assigns ss ∧
        (d' + s' = del + sub ⟶ unat (the (ms_queue_size' (sque q) t)) < length (s_queue ss)))⦄"
proof -
  have k: "sskeep q u u" by (rule sskeep_refl[OF sd])
  note O = bs_out_ok[OF st ty ov]
  let ?y = "lit_neg (trail (sb ss) ! B)"
  have tu: "s_tmpunit ss ∈ set (s_queue ss) ⟹
      cinv ss (s_tmpunit ss) (clits (sb ss) (s_tmpunit ss)) ∧ cl_ok (clits (sb ss) (s_tmpunit ss))"
    using dmy nd by (cases DM) auto
  have dm: "DM ⟹ hd (s_queue ss) = s_tmpunit ss ∧ set (clits (sb ss) (s_tmpunit ss)) = {lit_neg ?y}"
    using dmy by simp
  note BI = bs_iter_spec[where DM=DM and y="?y", OF r k ed w us Ld ln okc bt SH RH RF RS ne tu dm O(1,2) cnt, of vb]
  have ntl: "s_tmpunit ss ∉ set (tl (s_queue ss))"
    by (cases DM) (use dmy nd list.set_sel(2)[OF ne] in auto)
  have nsl: "¬ slive (ss⦇s_queue := tl (s_queue ss)⦈) (s_tmpunit ss)"
    using bs_tmp_not_slive[OF w us] by (simp add: slive_def)
  show ?thesis
    unfolding bs_rest_def
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_weaken[OF BI])
      apply (all ‹(assumption)?›)
    subgoal premises P for res t
    proof -
      have ty2: "∀a∈ptr_span out. heap_typing t a = heap_typing u a" using P by blast
      have sdt: "sdisj q t" using P sskeep_sdisj by blast
      from P[THEN conjunct2, THEN conjunct2] show ?thesis
      proof (elim disjE exE conjE)
        fix cn' d' s' ss' R'
        assume a: "res = Result (cn', d', s')" "nstep q (ptr_span out) u t" "sr.simp_rep t q ss'"
          "R ⊆ R'" "simp_wfB L B H F R' X Z ss'" "ok (sb ss')" "jrel (ss⦇s_queue := tl (s_queue ss)⦈) ss'"
          "0 ≤ cn'" "cn' ≤ INT_MAX" "0 ≤ d'" "d' ≤ INT_MAX" "0 ≤ s'" "s' ≤ INT_MAX"
          "DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ ?y ∉ set (clits (sb ss') w))"
          "del + sub ≤ d' + s'" "d' + s' = del + sub ⟶ s_queue ss' = tl (s_queue ss)"
        note N = bs_nstep_nstep[OF st ty ov a(2) ty2]
        have J: "s_bwd_assigns ss' = s_bwd_assigns ss" "s_tmpunit ss' = s_tmpunit ss"
          "s_subsumption_lim ss' = s_subsumption_lim ss" "s_use_simp ss' = s_use_simp ss"
          "lrn (sb ss') = lrn (sb ss)" "prefix (trail (sb ss)) (trail (sb ss'))"
          "set (s_queue ss') ⊆ set (tl (s_queue ss)) ∪ Collect (slive (ss⦇s_queue := tl (s_queue ss)⦈))"
          using a(7) by (simp_all add: jrel_def)
        define B' where "B' = (if DM then Suc B else B)"
        have tl': "length (trail (sb ss)) ≤ length (trail (sb ss'))" using J(6) by (auto simp: prefix_def)
        have w': "simp_wfB L B' H F R' X Z ss'"
        proof (cases DM)
          case True
          have bl: "B < length (trail (sb ss))" using dmy True by blast
          have nth: "trail (sb ss') ! B = trail (sb ss) ! B" by (rule prefix_nth_eq[OF J(6) bl])
          have "simp_wfB L (Suc B) H F R' X Z ss'"
            by (rule simp_wfB_dummy[OF a(5)]) (use bl tl' a(14) True nth in auto)
          then show ?thesis using True by (simp add: B'_def)
        qed (use a(5) in ‹simp add: B'_def›)
        have bw': "s_bwd_assigns ss' = int B'" using J(1) bw by (simp add: B'_def)
        have bt': "B' ≤ length (trail (sb ss'))" using bt tl' dmy by (cases DM) (auto simp: B'_def)
        have nq: "s_tmpunit ss' ∉ set (s_queue ss')" using J(2,7) ntl nsl by auto
        have bk': "bkeep ss0 ss'" using bkeep_trans[OF bk bkeep_trans[OF bkeep_queue jrel_bkeep[OF a(7)]]] .
        have b0: "0 ≤ s_bwd_assigns ss'" using bw' by simp
        note QS = bs_qsize[OF a(3)]
        note BT = bs_bwd_test[OF a(3) b0]
        have nb: "nat (s_bwd_assigns ss') = B'" using bw' by simp
        have hb: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) = s_bwd_assigns ss"
          using sr.simp_rep_scalars_heap[OF a(3)] J(1) by (simp add: simp_scalars_def)
        have mq: "d' + s' = del + sub ⟶ unat (the (ms_queue_size' (sque q) t)) < length (s_queue ss)"
        proof
          assume e: "d' + s' = del + sub"
          have "s_queue ss' = tl (s_queue ss)" using a(16) e by blast
          then have "length (s_queue ss') < length (s_queue ss)" using ne by simp
          then show "unat (the (ms_queue_size' (sque q) t)) < length (s_queue ss)"
            using QS(1,2) by simp
        qed
        have FIN: "bs_li q out s0 ss0 L H F R0 X Z (Result (cn', d', ret', s')) t ∧
            (∀cn'' d'' ret'' s''. Result (cn', d', ret', s') = Result (cn'', d'', ret'', s'') ⟶ del + sub ≤ d'' + s'' ∧
               sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) = s_bwd_assigns ss ∧
               (d'' + s'' = del + sub ⟶ unat (the (ms_queue_size' (sque q) t)) < length (s_queue ss)))"
          if rt: "ret' ≠ 0 ⟷ s_queue ss' ≠ [] ∨ B' < length (trail (sb ss'))" for ret'
        proof -
          have "bs_lres q out s0 ss0 L H F R0 X Z (cn', d', ret', s') t"
            unfolding bs_lres_def prod.case
            using sdt N a(3,6,8-13) w' a(4) R0 bw' bt' nq J(3,4,5) ln us Ld rt bk' by (intro conjI exI[of _ ss'] exI[of _ R'] exI[of _ B']) auto
          then show ?thesis using a(15) hb mq by (simp add: bs_li_def)
        qed
        show ?thesis
          unfolding a(1)
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case)
          apply (rule bs_tail_spec[OF a(3) b0])
          apply (rule FIN)
          using nb by simp
      next
        fix ss' R'
        assume a: "res = Exn (Inl 1)" "nstep q (ptr_span out) u t" "heap_w8 t out = 0" "¬ satisfiable F"
          "sr.simp_rep t q ss'" "simp_wf_full H F R' X Z (okF ss')" "ukeep (ss⦇s_queue := tl (s_queue ss)⦈) ss'"
        note N = bs_nstep_nstep[OF st ty ov a(2) ty2]
        have U: "skeep ss ss'" "s_tmpunit ss' = s_tmpunit ss"
          "set (s_queue ss') ⊆ set (tl (s_queue ss)) ∪ Collect (slive (ss⦇s_queue := tl (s_queue ss)⦈))"
          using a(7) by (simp_all add: ukeep_def skeep_queue)
        have sk: "skeep ss0 ss'" by (rule skeep_trans[OF bkeep_skeep[OF bk] U(1)])
        have nq: "s_tmpunit ss' ∉ set (s_queue ss')" using U(2,3) ntl nsl by auto
        have tq: "s_tmpunit ss' = s_tmpunit ss0" using U(2) bk by (simp add: bkeep_def)
        have "bs_lunsat q out s0 ss0 H F X Z t"
          unfolding bs_lunsat_def using sdt N a(3,4,5,6) sk tq nq by blast
        then show ?thesis using a(1) by (simp add: bs_li_def)
      next
        assume a: "res = Exn (Inl 0)" "Simp_Subsume.dfr q u t" "fstepG q (ptr_span out) u t"
        have "Simp_Subsume.dfr q s0 t" by (rule bs_dfr[OF st ty a(2)])
        moreover have "fstepG q (ptr_span out) s0 t" by (rule fstepG_preS[OF st bs_out_ok(3)[OF st ty ov] a(3) subset_refl])
        ultimately show ?thesis using a(1) sdt by (simp add: bs_li_def)
      qed
    qed
    done
qed

section ‹The dummy-unit state›

lemma bs_dmy_facts:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and bl: "B < length (trail (sb ss))"
  defines "ss1 ≡ ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) (trail (sb ss) ! B), s_bwd_assigns := int B + 1,
                    s_queue := [s_tmpunit ss]⦈"
  shows "simp_wfB L B H F R X Z ss1" "set (clits (sb ss1) (s_tmpunit ss1)) = {trail (sb ss1) ! B}"
    "cinv ss1 (s_tmpunit ss1) (clits (sb ss1) (s_tmpunit ss1))" "cl_ok (clits (sb ss1) (s_tmpunit ss1))"
    "bkeep ss ss1" "s_tmpunit ss1 = s_tmpunit ss" "s_use_simp ss1" "s_subsumption_lim ss1 = s_subsumption_lim ss"
    "lrn (sb ss1) = lrn (sb ss)" "ok (sb ss1) = ok (sb ss)" "trail (sb ss1) = trail (sb ss)"
    "s_queue ss1 = [s_tmpunit ss1]" "s_bwd_assigns ss1 = int B + 1"
proof -
  let ?d = "s_tmpunit ss" let ?l = "trail (sb ss) ! B" let ?cs = "sb ss"
  note W = simp_wfBD[OF w]
  have X: "X = {?d}" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(4))
  have S5: "SW5 R X Z ?cs" by (rule swfBD(6)[OF W(1)])
  have dX: "?d ∈ X" using X by simp
  note DB = dmy_basics(1-4)[OF S5 dX] dmy_basics(5-10)[where l="?l", OF S5 dX] dmy_basics(11-12)[OF S5 dX]
    dmy_basics(13-15)[where l="?l", OF S5 dX]
  have W1: "W1 ?cs" by (rule swfBD(2)[OF W(1)])
  have l0: "0 ≤ ?l" using W1 bl by (auto simp: W1_def valid_lit_def)
  show "simp_wfB L B H F R X Z ss1" unfolding ss1_def by (rule simp_wfB_dmy[OF w us l0])
  show c1: "set (clits (sb ss1) (s_tmpunit ss1)) = {trail (sb ss1) ! B}" using DB(10) by (simp add: ss1_def)
  have al: "alive (ar ?cs) ?d" using SW5_X_alive[OF S5 dX] by simp
  have mk: "c_mark (cl ?cs ?d) = 0" using S5 dX unfolding SW5_def by blast
  have un: "[?l] ∈ set (units (trail ?cs))" using bl by (auto simp: units_def)
  show "cinv ss1 (s_tmpunit ss1) (clits (sb ss1) (s_tmpunit ss1))"
    unfolding cinv_def using DB(2,5,6,8,10) al mk un by (simp add: ss1_def)
  show "cl_ok (clits (sb ss1) (s_tmpunit ss1))" using DB(10) l0 by (simp add: ss1_def cl_ok_def)
  have sl: "slive ss1 = slive ss" by (rule ext) (simp add: slive_def ss1_def DB(5) DB(8))
  have cl: "clits (sb ss1) r = clits ?cs r" if "slive ss r" for r
  proof -
    have "r ∈ db_refs (SD R ?cs)" using that slive_def S5 SW5_R[OF S5] by (auto simp: db_refs_drop)
    then show ?thesis using DB(13) by (simp add: ss1_def)
  qed
  have slt: "slits ss1 = slits ss"
  proof -
    have m: "map (λr. length (clits (sb ss1) r)) (filter (slive ss) (cls ?cs)) =
          map (λr. length (clits ?cs r)) (filter (slive ss) (cls ?cs))"
      by (rule map_cong[OF refl]) (use cl in simp)
    have c: "cls (sb ss1) = cls ?cs" by (simp add: ss1_def)
    show ?thesis unfolding slits_def sl c m by (rule refl)
  qed
  have e: "sb ss1 = ?cs⦇ar := ar (dmy_eff ?cs ?d ?l)⦈" using DB(15) by (simp add: ss1_def)
  show "bkeep ss ss1" unfolding bkeep_def skeep_def e using slt by (simp add: ss1_def)
  show "s_tmpunit ss1 = s_tmpunit ss" "s_use_simp ss1" "s_subsumption_lim ss1 = s_subsumption_lim ss"
    "lrn (sb ss1) = lrn (sb ss)" "ok (sb ss1) = ok (sb ss)" "trail (sb ss1) = trail (sb ss)"
    "s_queue ss1 = [s_tmpunit ss1]" "s_bwd_assigns ss1 = int B + 1" using us by (simp_all add: ss1_def)
qed

lemma bs_meas_I:
  assumes c: "0 ≤ d'" "d' ≤ INT_MAX" "0 ≤ s'" "s' ≤ INT_MAX" "0 ≤ del" "del ≤ INT_MAX" "0 ≤ sub" "sub ≤ INT_MAX"
    and le: "del + sub ≤ d' + s'"
    and eq: "d' + s' = del + sub ⟹
       (sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) < sint (bwdsub_assigns_C (heap_MsSimpSolver_C t' q)) ∧
        sint (bwdsub_assigns_C (heap_MsSimpSolver_C t' q)) ≤ INT_MAX) ∨
       (sint (bwdsub_assigns_C (heap_MsSimpSolver_C t' q)) = sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) ∧
        unat (the (ms_queue_size' (sque q) t')) < unat (the (ms_queue_size' (sque q) t)))"
  shows "(((c1, d', r1, s'), t'), ((c0, del, r0, sub), t)) ∈ bs_meas q"
proof (cases "d' + s' = del + sub")
  case True
  then show ?thesis using eq[OF True] sint_lt[of "bwdsub_assigns_C (heap_MsSimpSolver_C t' q)"]
    by (auto simp: bs_meas_def INT_MAX_def)
next
  case False
  then have "nat (2 * INT_MAX - d' - s') < nat (2 * INT_MAX - del - sub)" using c le by (simp add: INT_MAX_def)
  then show ?thesis by (simp add: bs_meas_def)
qed

section ‹The iteration after the interrupt test (‹bs_mid›)›

lemma bs_mid_spec:
  fixes out :: "8 word ptr"
  assumes ed: "elim_fn_distinct" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and r: "sr.simp_rep t q ss" and sd: "sdisj q t" and st: "nstep q (ptr_span out) s0 t"
    and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x"
    and w: "simp_wfB L B H F R X Z ss" and R0: "R0 ⊆ R" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))"
    and bw: "s_bwd_assigns ss = int B" and nq: "s_tmpunit ss ∉ set (s_queue ss)" and bk: "bkeep ss0 ss"
    and rc: "s_queue ss ≠ [] ∨ B < length (trail (sb ss))"
    and cnt: "0 ≤ cn" "cn ≤ INT_MAX" "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  shows "bs_mid q vb out cn del sub ∙ t ⦃λr t'. bs_li q out s0 ss0 L H F R0 X Z r t' ∧
     (∀b. r = Result b ⟶ ((b, t'), ((cn, del, ret, sub), t)) ∈ bs_meas q)⦄"
proof -
  have b0: "0 ≤ s_bwd_assigns ss" using bw by simp
  have nb: "nat (s_bwd_assigns ss) = B" using bw by simp
  note BT = bs_bwd_test2[OF r b0, unfolded nb]
  note QS = bs_qsize[OF r]
  have hb0: "sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) = int B"
    using sr.simp_rep_scalars_heap[OF r] bw by (simp add: simp_scalars_def)
  have qn0: "unat (the (ms_queue_size' (sque q) t)) = length (s_queue ss)" using QS(1,2) by simp
  note V = sr.simp_rep_valid[OF r] solver_rep_valid[OF sr.simp_rep_base[OF r]]
  show ?thesis
    unfolding bs_mid_def
    apply runs_to_vcg
    apply (rule exI, rule conjI, rule bs_qsize(1)[OF r])
    apply runs_to_vcg
        apply (rule V)
       apply (rule V)
    subgoal premises P
    proof -
      have e: "s_queue ss = []" and bl: "B < length (trail (sb ss))" using P QS(3) BT by simp_all
      note DF = bs_dmy_facts[OF w us bl]
      let ?ss1 = "ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) (trail (sb ss) ! B), s_bwd_assigns := int B + 1,
                    s_queue := [s_tmpunit ss]⦈"
      have W1: "W1 (sb ss)" by (rule swfBD(2)[OF simp_wfBD(1)[OF w]])
      have Bm: "int B + 1 ≤ INT_MAX" using bl wf_trail_le_nv[OF W1] simp_wfBD(7)[OF w] by (simp add: INT_MAX_def)
      show ?thesis
        apply (rule runs_to_weaken[OF bs_dummy_spec[OF r sd w us bw bl]])
        subgoal premises D for res t1
        proof -
          have sd1: "sdisj q t1" using D by blast
          from D[THEN conjunct2] show ?thesis
          proof (elim disjE conjE)
            assume a: "res = Result ()" "simp_step q t t1"
              "sr.simp_rep t1 q (ss⦇sb := dmy_eff (sb ss) (s_tmpunit ss) (trail (sb ss) ! B), s_bwd_assigns := int B + 1,
                            s_queue := s_queue ss @ [s_tmpunit ss]⦈)"
            have r1: "sr.simp_rep t1 q ?ss1" using a(3) e by simp
            note N = bs_nstep_simp[OF st ty ov a(2)]
            have bk1: "bkeep ss0 ?ss1" by (rule bkeep_trans[OF bk DF(5)])
            have RS: "bs_rest q vb out cn del sub ∙ t1 ⦃λr t. bs_li q out s0 ss0 L H F R0 X Z r t ∧
               (∀cn' d' ret' s'. r = Result (cn', d', ret', s') ⟶ del + sub ≤ d' + s' ∧
                 sint (bwdsub_assigns_C (heap_MsSimpSolver_C t q)) = s_bwd_assigns ?ss1 ∧
                 (d' + s' = del + sub ⟶ unat (the (ms_queue_size' (sque q) t)) < length (s_queue ?ss1)))⦄"
              by (rule bs_rest_spec[where DM=True, OF ed SH RH RF RS ov r1 sd1 N DF(1) R0])
                 (use DF(2-13) Ld ln okc bt bl bk1 cnt in simp_all)
            show ?thesis
              unfolding a(1)
              apply (simp only: Result_eq_Result Result_neq_Exn simp_thms)
              apply (rule runs_to_weaken[OF RS])
              subgoal premises Q for res' t'
              proof -
                have M: "((b, t'), ((cn, del, ret, sub), t)) ∈ bs_meas q" if rb: "res' = Result b" for b
                proof -
                  obtain cn' d' ret' s' where bb: "b = (cn', d', ret', s')" by (cases b) auto
                  have l: "bs_lres q out s0 ss0 L H F R0 X Z (cn', d', ret', s') t'" using Q rb bb by (simp add: bs_li_def)
                  have m: "del + sub ≤ d' + s'" "sint (bwdsub_assigns_C (heap_MsSimpSolver_C t' q)) = int B + 1"
                    using Q rb bb by simp_all
                  show ?thesis unfolding bb
                    by (rule bs_meas_I) (use l m hb0 Bm cnt in ‹simp_all add: bs_lres_def›)
                qed
                show ?thesis using Q M by blast
              qed
              done
          next
            assume a: "res = Exn (Inl 0)" "Simp_Subsume.dfr q t t1" "fstepG q {} t t1"
            have "Simp_Subsume.dfr q s0 t1" by (rule bs_dfr[OF st ty a(2)])
            moreover have "fstepG q (ptr_span out) s0 t1" by (rule fstepG_preS[OF st bs_out_ok(3)[OF st ty ov] a(3)]) simp
            ultimately show ?thesis using a(1) sd1 by (simp add: bs_li_def)
          qed
        qed
        done
    qed
    subgoal premises P using P QS(3) BT rc by simp
    subgoal premises P
    proof -
      have ne: "s_queue ss ≠ []" using P QS(3) by simp
      have RS: "bs_rest q vb out cn del sub ∙ t ⦃λr t'. bs_li q out s0 ss0 L H F R0 X Z r t' ∧
         (∀cn' d' ret' s'. r = Result (cn', d', ret', s') ⟶ del + sub ≤ d' + s' ∧
           sint (bwdsub_assigns_C (heap_MsSimpSolver_C t' q)) = s_bwd_assigns ss ∧
           (d' + s' = del + sub ⟶ unat (the (ms_queue_size' (sque q) t')) < length (s_queue ss)))⦄"
        by (rule bs_rest_spec[where DM=False, OF ed SH RH RF RS ov r sd st ty w R0 us Ld ln okc bt])
           (use bw ne nq bk cnt in simp_all)
      show ?thesis
        apply (rule runs_to_weaken[OF RS])
        subgoal premises Q for res' t'
        proof -
          have M: "((b, t'), ((cn, del, ret, sub), t)) ∈ bs_meas q" if rb: "res' = Result b" for b
          proof -
            obtain cn' d' ret' s' where bb: "b = (cn', d', ret', s')" by (cases b) auto
            have l: "bs_lres q out s0 ss0 L H F R0 X Z (cn', d', ret', s') t'" using Q rb bb by (simp add: bs_li_def)
            have m: "del + sub ≤ d' + s'" "sint (bwdsub_assigns_C (heap_MsSimpSolver_C t' q)) = int B"
              "d' + s' = del + sub ⟶ unat (the (ms_queue_size' (sque q) t')) < length (s_queue ss)"
              using Q rb bb bw by simp_all
            show ?thesis unfolding bb
              by (rule bs_meas_I) (use l m hb0 qn0 cnt in ‹simp_all add: bs_lres_def›)
          qed
          show ?thesis using Q M by blast
        qed
        done
    qed
    done
qed

section ‹One iteration of the outer loop (‹bs_body›)›

lemma bfree_qh_cfg: "bfree L B R (cs⦇qh := n, cfg := c⦈) = bfree L B R cs"
  by (simp add: bfree_def small_def clits_def cl_def)

lemma bs_body_spec:
  fixes out :: "8 word ptr"
  assumes ed: "elim_fn_distinct" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and hk: "hook_ok (sb ss0)"
    and I: "bs_lres q out s0 ss0 L H F R0 X Z (cn, del, ret, sub) t" and c: "ret ≠ 0"
  shows "bs_body q vb out (cn, del, ret, sub) ∙ t ⦃λr t'. bs_li q out s0 ss0 L H F R0 X Z r t' ∧
     (∀b. r = Result b ⟶ ((b, t'), ((cn, del, ret, sub), t)) ∈ bs_meas q)⦄"
proof -
  obtain ss R B where sd: "sdisj q t" and st: "nstep q (ptr_span out) s0 t"
    and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x"
    and cnt: "0 ≤ cn" "cn ≤ INT_MAX" "0 ≤ del" "del ≤ INT_MAX" "0 ≤ sub" "sub ≤ INT_MAX"
    and r: "sr.simp_rep t q ss" and w: "simp_wfB L B H F R X Z ss" and R0: "R0 ⊆ R" and bw: "s_bwd_assigns ss = int B"
    and bt: "B ≤ length (trail (sb ss))" and nq: "s_tmpunit ss ∉ set (s_queue ss)" and okc: "ok (sb ss)"
    and ln: "lrn (sb ss) = []" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and rc: "ret ≠ 0 ⟷ s_queue ss ≠ [] ∨ B < length (trail (sb ss))" and bk: "bkeep ss0 ss"
    using I unfolding bs_lres_def prod.case by blast
  have sk: "skeep ss0 ss" by (rule bkeep_skeep[OF bk])
  have hk1: "hook_ok (sb ss)" using hk sk by (simp add: skeep_def hook_ok_def)
  note INT = ms_solver_interrupted'_spec[OF sr.simp_rep_base[OF r] hk1]
  show ?thesis
    unfolding bs_body_def prod.case
    supply runs_to_weaken[OF INT, runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P
    proof -
      note BI = bs_intr_spec[OF r sskeep_refl[OF sd] w bw]
      let ?S = "ss⦇sb := (sb ss)⦇qh := min (qh (sb ss)) B, cfg := (cfg (sb ss))⦇asynch_interrupt := True⦈⦈, s_queue := []⦈"
      show ?thesis
        apply (rule runs_to_weaken[OF BI])
        subgoal premises D for res t1
        proof -
          have sd1: "sdisj q t1" using D by blast
          from D[THEN conjunct2] show ?thesis
          proof (elim disjE conjE)
            assume a: "res = Exn (Inr ())" "simp_step q t t1" "sr.simp_rep t1 q ?S" "simp_wf_full H F R X Z ?S"
            note N = bs_nstep_simp[OF st ty ov a(2)]
            have bf: "bfree L B R (sb ?S)" using simp_wfBD(4)[OF w] bfree_qh_cfg by simp
            have bI: "bkeepI ss0 ?S" using sk bk by (simp add: bkeepI_def skeep_def bkeep_def)
            have "bs_lint q out s0 ss0 L H F R0 X Z t1"
              unfolding bs_lint_def
              by (intro conjI sd1 N exI[of _ ?S] exI[of _ R] exI[of _ B]) (use a(3,4) R0 okc bw bt bf bI in auto)
            then show ?thesis using a(1) by (simp add: bs_li_def)
          next
            assume a: "res = Exn (Inl 0)" "Simp_Subsume.dfr q t t1" "fstepG q {} t t1"
            have "Simp_Subsume.dfr q s0 t1" by (rule bs_dfr[OF st ty a(2)])
            moreover have "fstepG q (ptr_span out) s0 t1" by (rule fstepG_preS[OF st bs_out_ok(3)[OF st ty ov] a(3)]) simp
            ultimately show ?thesis using a(1) sd1 by (simp add: bs_li_def)
          qed
        qed
        done
    qed
    subgoal
      by (rule bs_mid_spec[OF ed SH RH RF RS ov r sd st ty w R0 us Ld ln okc bt bw nq bk _ cnt(1,2,3,5,4,6)])
         (use rc c in simp)
    done
qed

section ‹The outer loop›

lemma bs_loop_spec:
  fixes out :: "8 word ptr"
  assumes ed: "elim_fn_distinct" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and hk: "hook_ok (sb ss0)"
    and I: "bs_lres q out s0 ss0 L H F R0 X Z a t"
    and Q: "⋀r t. bs_li q out s0 ss0 L H F R0 X Z r t ⟹
              (∀cn del ret sub. r = Result (cn, del, ret, sub) ⟶ ret = 0) ⟹
              (∃a. r = Result a) ∨ (∃e. r = Exn e) ⟹ Q r t"
  shows "whileLoop (λ(count, deleted_literals, ret, subsumed) s. ret ≠ 0) (bs_body q vb out) a ∙ t ⦃Q⦄"
proof (rule runs_to_whileLoop_exn[where I="bs_li q out s0 ss0 L H F R0 X Z" and R="bs_meas q", OF wf_bs_meas])
  show "bs_li q out s0 ss0 L H F R0 X Z (Result a) t" using I by (simp add: bs_li_def)
  show "Q (Result b) u" if "¬ (case b of (c1, d1, r1, s1) ⇒ λs. r1 ≠ 0) u"
    "bs_li q out s0 ss0 L H F R0 X Z (Result b) u" for b u
    by (rule Q[OF that(2)]) (use that(1) in auto)
  show "Q (Exn e) u" if "bs_li q out s0 ss0 L H F R0 X Z (Exn e) u" for e u
    by (rule Q[OF that]) simp_all
  show "bs_body q vb out b ∙ u ⦃λr t. bs_li q out s0 ss0 L H F R0 X Z r t ∧ (∀b'. r = Result b' ⟶ ((b', t), b, u) ∈ bs_meas q)⦄"
    if c: "(case b of (c1, d1, r1, s1) ⇒ λs. r1 ≠ 0) u"
      and i: "bs_li q out s0 ss0 L H F R0 X Z (Result b) u" for b u
  proof -
    obtain cn del ret sub where bb: "b = (cn, del, ret, sub)" by (cases b) auto
    show ?thesis unfolding bb
      by (rule bs_body_spec[OF ed SH RH RF RS ov hk]) (use c i bb in ‹simp_all add: bs_li_def›)
  qed
qed

lemma bs_li_cases:
  assumes "bs_li q out s0 ss0 L H F R0 X Z r t" "∀cn del ret sub. r = Result (cn, del, ret, sub) ⟶ ret = 0"
    "(∃a. r = Result a) ∨ (∃e. r = Exn e)"
  obtains (res) cn del sub where "r = Result (cn, del, 0, sub)" "bs_lres q out s0 ss0 L H F R0 X Z (cn, del, 0, sub) t"
  | (intr) "r = Exn (Inr ())" "bs_lint q out s0 ss0 L H F R0 X Z t"
  | (unsat) "r = Exn (Inl 1)" "bs_lunsat q out s0 ss0 H F X Z t"
  | (fail) "r = Exn (Inl 0)" "sdisj q t" "Simp_Subsume.dfr q s0 t" "fstepG q (ptr_span out) s0 t"
proof -
  from assms(3) show ?thesis
  proof (elim disjE exE)
    fix a assume ra: "r = Result a"
    obtain cn del ret sub where a: "a = (cn, del, ret, sub)" by (cases a) auto
    show ?thesis using assms(1,2) ra a res by (auto simp: bs_li_def)
  next
    fix e assume re: "r = Exn e"
    show ?thesis
    proof (cases e)
      case (Inl c)
      then show ?thesis using assms(1) re unsat fail by (auto simp: bs_li_def)
    next
      case (Inr u)
      then show ?thesis using assms(1) re intr by (auto simp: bs_li_def)
    qed
  qed
qed

section ‹The main theorem›

definition bs_post :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ lifted_globals ⇒ sst ⇒ int ⇒ 64 word ⇒ formula ⇒
    32 word set ⇒ 32 word set ⇒ 32 word set ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "bs_post q out s0 ss0 L H F R0 X Z res t ⟷ sdisj q t ∧
     ((res = Result 1 ∧ nstep q (ptr_span out) s0 t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s0 x) ∧
        IS_VALID(8 word) t out ∧
        (∃ss'. sr.simp_rep t q ss' ∧
          ((heap_w8 t out = 0 ∧ ¬ satisfiable F ∧ (∃R'. simp_wf_full H F R' X Z (okF ss')) ∧ skeep ss0 ss' ∧
            s_tmpunit ss' = s_tmpunit ss0 ∧ s_tmpunit ss' ∉ set (s_queue ss')) ∨
           (heap_w8 t out ≠ 0 ∧
            (∃R'. R0 ⊆ R' ∧ simp_wf_full H F R' X Z ss' ∧ bfree L (nat (s_bwd_assigns ss')) R' (sb ss')) ∧
            ok (sb ss') ∧ s_queue ss' = [] ∧ 0 ≤ s_bwd_assigns ss' ∧
            nat (s_bwd_assigns ss') ≤ length (trail (sb ss')) ∧ qh (sb ss') ≤ length (trail (sb ss')) ∧
            s_tmpunit ss' = s_tmpunit ss0 ∧ s_subsumption_lim ss' = s_subsumption_lim ss0 ∧
            ((asynch_interrupt (cfg (sb ss')) ∧ bkeepI ss0 ss') ∨
             (bkeep ss0 ss' ∧ nat (s_bwd_assigns ss') = length (trail (sb ss')))))))) ∨
      (res = Result 0 ∧ Simp_Subsume.dfr q s0 t ∧ fstepG q (ptr_span out) s0 t))"

lemma bs_post_res:
  fixes out :: "8 word ptr"
  assumes ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and I: "bs_lres q out s0 ss0 L H F R0 X Z (cn, del, 0, sub) t"
  shows "IS_VALID(8 word) t out ∧ bs_post q out s0 ss0 L H F R0 X Z (Result 1) (heap_w8_update (λh. h(out := 1)) t)"
proof -
  obtain ss R B where sd: "sdisj q t" and st: "nstep q (ptr_span out) s0 t"
    and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x"
    and r: "sr.simp_rep t q ss" and w: "simp_wfB L B H F R X Z ss" and R0: "R0 ⊆ R" and bw: "s_bwd_assigns ss = int B"
    and bt: "B ≤ length (trail (sb ss))" and okc: "ok (sb ss)" and Ld: "L = s_subsumption_lim ss"
    and rc: "s_queue ss = [] ∧ ¬ B < length (trail (sb ss))" and bk: "bkeep ss0 ss"
    using I unfolding bs_lres_def prod.case by auto
  have Bt: "B = length (trail (sb ss))" using bt rc by simp
  have wf: "simp_wf_full H F R X Z ss" by (rule simp_wfB_exit[OF w]) (use Bt in simp)
  have bf: "bfree L (nat (s_bwd_assigns ss)) R (sb ss)" using simp_wfBD(4)[OF w] bw by simp
  have qh: "qh (sb ss) ≤ length (trail (sb ss))" using swfD(4)[OF simp_wf_fullD(3)[OF wf]] by (simp add: W3_def)
  note WO = bs_write_out[OF r sd st ty ov, of 1]
  have kk: "s_tmpunit ss = s_tmpunit ss0" "s_subsumption_lim ss = s_subsumption_lim ss0" using bk by (simp_all add: bkeep_def)
  let ?t = "heap_w8_update (λh. h(out := 1)) t"
  have N: "heap_w8 ?t out ≠ 0 ∧
            (∃R'. R0 ⊆ R' ∧ simp_wf_full H F R' X Z ss ∧ bfree L (nat (s_bwd_assigns ss)) R' (sb ss)) ∧
            ok (sb ss) ∧ s_queue ss = [] ∧ 0 ≤ s_bwd_assigns ss ∧
            nat (s_bwd_assigns ss) ≤ length (trail (sb ss)) ∧ qh (sb ss) ≤ length (trail (sb ss)) ∧
            s_tmpunit ss = s_tmpunit ss0 ∧ s_subsumption_lim ss = s_subsumption_lim ss0 ∧
            ((asynch_interrupt (cfg (sb ss)) ∧ bkeepI ss0 ss) ∨
             (bkeep ss0 ss ∧ nat (s_bwd_assigns ss) = length (trail (sb ss))))"
    using WO wf bf R0 okc rc bw Bt qh kk bk by auto
  have v: "IS_VALID(8 word) ?t out" using WO core.root_ptr_valid_ptr_valid by blast
  show ?thesis
    unfolding bs_post_def using WO N v by blast
qed

lemma bs_post_intr:
  fixes out :: "8 word ptr"
  assumes ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and I: "bs_lint q out s0 ss0 L H F R0 X Z t"
  shows "IS_VALID(8 word) t out ∧ bs_post q out s0 ss0 L H F R0 X Z (Result 1) (heap_w8_update (λh. h(out := 1)) t)"
proof -
  obtain ss R B where sd: "sdisj q t" and st: "nstep q (ptr_span out) s0 t"
    and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x"
    and r: "sr.simp_rep t q ss" and wf: "simp_wf_full H F R X Z ss" and R0: "R0 ⊆ R" and qe: "s_queue ss = []"
    and okc: "ok (sb ss)" and ai: "asynch_interrupt (cfg (sb ss))" and bw: "s_bwd_assigns ss = int B"
    and bt: "B ≤ length (trail (sb ss))" and qh: "qh (sb ss) ≤ length (trail (sb ss))"
    and bf: "bfree L B R (sb ss)" and bI: "bkeepI ss0 ss"
    using I unfolding bs_lint_def by blast
  note WO = bs_write_out[OF r sd st ty ov, of 1]
  have kk: "s_tmpunit ss = s_tmpunit ss0" "s_subsumption_lim ss = s_subsumption_lim ss0" using bI by (simp_all add: bkeepI_def)
  let ?t = "heap_w8_update (λh. h(out := 1)) t"
  have N: "heap_w8 ?t out ≠ 0 ∧
            (∃R'. R0 ⊆ R' ∧ simp_wf_full H F R' X Z ss ∧ bfree L (nat (s_bwd_assigns ss)) R' (sb ss)) ∧
            ok (sb ss) ∧ s_queue ss = [] ∧ 0 ≤ s_bwd_assigns ss ∧
            nat (s_bwd_assigns ss) ≤ length (trail (sb ss)) ∧ qh (sb ss) ≤ length (trail (sb ss)) ∧
            s_tmpunit ss = s_tmpunit ss0 ∧ s_subsumption_lim ss = s_subsumption_lim ss0 ∧
            ((asynch_interrupt (cfg (sb ss)) ∧ bkeepI ss0 ss) ∨
             (bkeep ss0 ss ∧ nat (s_bwd_assigns ss) = length (trail (sb ss))))"
    using WO wf bf R0 okc qe bw bt qh kk ai bI by auto
  have v: "IS_VALID(8 word) ?t out" using WO core.root_ptr_valid_ptr_valid by blast
  show ?thesis
    unfolding bs_post_def using WO N v by blast
qed

lemma bs_post_unsat:
  fixes out :: "8 word ptr"
  assumes ov: "root_ptr_valid (heap_typing s0) out" "ptr_span out ∩ sr.ssfp s0 q = {}"
    and I: "bs_lunsat q out s0 ss0 H F X Z t"
  shows "bs_post q out s0 ss0 L H F R0 X Z (Result 1) t"
proof -
  have st: "nstep q (ptr_span out) s0 t" and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x"
    using I by (simp_all add: bs_lunsat_def)
  have "IS_VALID(8 word) t out" by (rule core.root_ptr_valid_ptr_valid[OF bs_out_ok(1)[OF st ty ov]])
  then show ?thesis using I unfolding bs_post_def bs_lunsat_def by blast
qed

lemma bs_post_fail: "sdisj q t ⟹ Simp_Subsume.dfr q s0 t ⟹ fstepG q (ptr_span out) s0 t ⟹
  bs_post q out s0 ss0 L H F R0 X Z (Result 0) t"
  by (simp add: bs_post_def)

theorem ms_simp_backward_subsumption_verbose'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z" and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and w: "simp_wf_full H F R X Z ss" and qn: "s_tmpunit ss ∉ set (s_queue ss)" and tl: "tlim (sb ss) = []"
    and bf: "bfree L (nat (s_bwd_assigns ss)) R (sb ss)" and b0: "0 ≤ s_bwd_assigns ss"
    and bt: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    and okc: "ok (sb ss)" and ln: "lrn (sb ss) = []" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and hk: "hook_ok (sb ss)"
    and ov: "root_ptr_valid (heap_typing s) out" "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_backward_subsumption_verbose' q vb out ∙ s ⦃bs_post q out s ss L H F R X Z⦄"
proof -
  note W = simp_wfB_entry[OF w tl bf]
  have sc: "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = failed (sb ss)"
    using solver_rep_scalars_heap[OF sr.simp_rep_base[OF r]] by (simp add: scalars_fields_def)
  have us': "(use_simplification_C (heap_MsSimpSolver_C s q) ≠ 0) = s_use_simp ss"
    "sint (bwdsub_assigns_C (heap_MsSimpSolver_C s q)) = s_bwd_assigns ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp_all add: simp_scalars_def)
  have tl': "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_lim_C'']))) = 0"
  proof -
    have "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''trail_lim_C''])))) =
            length (tlim (sb ss))"
      using int.rep_len[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF r], of ITrailLim, THEN conjunct1]] by simp
    then show ?thesis using tl by (simp add: unat_eq_zero)
  qed
  note V = sr.simp_rep_valid[OF r] solver_rep_valid[OF sr.simp_rep_base[OF r]]
  note QS = bs_qsize[OF r]
  note BT = bs_bwd_test2[OF r b0]
  note LOOP = bs_loop_spec[OF ed SH RH RF RS ov hk]
  have I0: "bs_lres q out s ss L H F R X Z (0, 0, rt, 0) s"
    if "rt ≠ 0 ⟷ s_queue ss ≠ [] ∨ nat (s_bwd_assigns ss) < length (trail (sb ss))" for rt
    unfolding bs_lres_def prod.case
    using that r sd W b0 bt qn okc ln us Ld
    by (intro conjI nstep_refl ballI refl exI[of _ ss] exI[of _ R] exI[of _ "nat (s_bwd_assigns ss)"] bkeep_refl subset_refl)
       (simp_all add: INT_MAX_def)
  show ?thesis
    unfolding bs_fold3
    apply runs_to_vcg
         apply (rule V)
        apply (rule V)
    using sc simp_wf_fullD(4)[OF w] tl' us' us b0 apply simp_all
    apply (rule exI, rule conjI, rule bs_qsize(1)[OF r])
    apply runs_to_vcg
      apply (all ‹rule LOOP›)
         apply (rule I0) apply (simp add: QS(4))
        apply (erule (2) bs_li_cases;
               simp; runs_to_vcg?; simp add: bs_post_res[OF ov] bs_post_intr[OF ov] bs_post_unsat[OF ov] bs_post_fail)
       apply (rule I0) apply (use QS(4) BT in simp)
      apply (erule (2) bs_li_cases;
             simp; runs_to_vcg?; simp add: bs_post_res[OF ov] bs_post_intr[OF ov] bs_post_unsat[OF ov] bs_post_fail)
     apply (rule I0) apply (use QS(4) BT in simp)
    apply (erule (2) bs_li_cases;
           simp; runs_to_vcg?; simp add: bs_post_res[OF ov] bs_post_intr[OF ov] bs_post_unsat[OF ov] bs_post_fail)
    done
qed

text ‹The non-verbose wrapper (‹verbose = 0›).›
corollary ms_simp_backward_subsumption'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z" and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and w: "simp_wf_full H F R X Z ss" and qn: "s_tmpunit ss ∉ set (s_queue ss)" and tl: "tlim (sb ss) = []"
    and bf: "bfree L (nat (s_bwd_assigns ss)) R (sb ss)" and b0: "0 ≤ s_bwd_assigns ss"
    and bt: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    and okc: "ok (sb ss)" and ln: "lrn (sb ss) = []" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and hk: "hook_ok (sb ss)"
    and ov: "root_ptr_valid (heap_typing s) out" "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_backward_subsumption' q out ∙ s ⦃bs_post q out s ss L H F R X Z⦄"
  unfolding ms_simp_backward_subsumption'_def
  by (rule ms_simp_backward_subsumption_verbose'_spec[OF r sd ed SH RH RF RS w qn tl bf b0 bt okc ln us Ld hk ov])

end
