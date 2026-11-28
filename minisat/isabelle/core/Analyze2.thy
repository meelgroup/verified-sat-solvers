(* Layer 3: C-level specification of ms_solver_analyze (core.c), the
   resolution loop, minimisation, backjump selection and clearing, over the
   AutoCorres2 abstraction, connected to the pure accounts of
   theories/Analyze_Steps.thy. *)
theory Analyze2
  imports Analyze
begin

section ‹States reached during analysis›

text ‹A state ‹c› reached during analysis is in the frame of the entry state
  ‹cs› and keeps the entry (all-zero) seen vector; the C state is ‹c› with
  the current marks, stack and toclear overridden.›
definition afr :: "cst ⇒ cst ⇒ bool" where
  "afr cs c ⟷ ana_frame cs c ∧ seen c = seen cs"

lemma afr_refl: "W8 cs ⟹ afr cs cs"
  by (simp add: afr_def ana_frame_refl)

lemma afr_wf7: "wf_except_W7 cs ⟹ afr cs c ⟹ wf_except_W7 c"
  using ana_frame_wf_except_W7[of cs c] wf7D(9)[of cs] ana_frameD(3)[of cs c] by (auto simp: afr_def W9_def)

lemma afr_bump: "afr cs c ⟹ bump_ok c A H IX ⟹ afr cs (bump c A vi H IX)"
  using bump_frame[of cs c A H IX vi] by (simp add: afr_def bump_def)

lemma afr_clause_bump: "afr cs c ⟹ act_equiv (ar c) A ⟹ afr cs (clause_bump c A ci)"
  using clause_bump_frame_trans[of cs c A ci] by (simp add: afr_def clause_bump_def)

lemma afr_ctr:
  "afr cs c ⟹ afr cs (c⦇ctr := (ctr c)⦇max_literals := a⦈⦈)"
  "afr cs c ⟹ afr cs (c⦇ctr := (ctr c)⦇tot_literals := b⦈⦈)"
  by (auto simp: afr_def ana_frame_def)

lemma bump_sst: "bump (c⦇seen := a, stk := b, tocl := d⦈) A vi H IX = (bump c A vi H IX)⦇seen := a, stk := b, tocl := d⦈"
  by (simp add: bump_def)

lemma bump_ok_sst: "bump_ok (c⦇seen := a, stk := b, tocl := d⦈) A H IX = bump_ok c A H IX"
  by (simp add: bump_ok_def)

lemma clause_bump_sst:
  "clause_bump (c⦇seen := a, stk := b, tocl := d⦈) A ci = (clause_bump c A ci)⦇seen := a, stk := b, tocl := d⦈"
  by (simp add: clause_bump_def)

lemma afr_reads:
  assumes "afr cs c"
  shows "trail c = trail cs" "lvl c = lvl cs" "rsn c = rsn cs" "tlim c = tlim cs"
    "clits c = clits cs" "nv c = nv cs" "lrn c = lrn cs" "cls c = cls cs"
    "ccmin_mode (cfg c) = ccmin_mode (cfg cs)" "failed c = failed cs"
    "db_refs c = db_refs cs" "dl c = dl cs" "lv c = lv cs" "tpos c = tpos cs"
    "false_lit c = false_lit cs" "closed c = closed cs" "G c = G cs" "seen c = seen cs"
    "length (act c) = length (act cs)" "length (hix c) = length (hix cs)"
  using assms ana_frame_reads[of cs c] ana_frame_derived[of cs c] ana_frameD(20,22)[of cs c]
  by (simp_all add: afr_def)

lemma red_inv_afr:
  assumes "afr cs c" "wf_except_W7 cs"
  shows "red_inv c q sn0 tc0 X sn st tc = red_inv cs q sn0 tc0 X sn st tc"
  using afr_wf7[OF assms(2,1)] assms(2) afr_reads[OF assms(1)] by (simp add: red_inv_def)

lemma lc_ok_afr:
  assumes "afr cs c" "wf_except_W7 cs"
  shows "lc_ok c Kc = lc_ok cs Kc"
  using afr_wf7[OF assms(2,1)] assms(2) afr_reads[OF assms(1)] by (simp add: lc_ok_def)

section ‹Loop bodies of the abstraction›

text ‹Clause loop (lines 103-113), index scan (lines 116-122) and the
  do-while body (lines 100-127) of the resolution loop; the abstract-level
  loop (lines 133-138), the ‹ccmin_mode = 2› loop with the stack cell
  ‹redundant› (lines 139-152), the ‹ccmin_mode = 1› loop and its inner scan
  (lines 153-168), the backjump loop (lines 178-185); the clear loop is
  ‹lr_rbody› of ‹lit_redundant›.›
definition an_cbody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsClause_C ptr ⇒ 64 word × 64 word ⇒
                        (8 word, 64 word × 64 word, lifted_globals) exn_monad" where
  "an_cbody p lvp clause = (λ(j, path_count).
    do {
      liftE (do { guard (λs. IS_VALID(MsClause_C) s clause);
                  guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint j))) });
      q ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint j))));
      var ← liftE (analysis_var' p q);
      when (var < 0) (throw 0);
      liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                  guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var))) });
      ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)) = 0);
      ret ← liftE (condition (λs. ret)
              (do { x ← guard (λs. IS_VALID(MsSolver_C) s p);
                    guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)));
                    gets (λs. if 0 < sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var))) then (1::int) else 0) })
              (return 0));
      path_count ← condition (λs. ret ≠ 0)
         (do { guard (λs. IS_VALID(MsSolver_C) s p);
               increment ← gets (λs. var_inc_C (heap_MsSolver_C s p));
               ret'_Bool'1 ← liftE (ms_solver_var_bump' p var increment);
               when (ret'_Bool'1 = 0) (throw 0);
               guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)));
               modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var) := 1)) s);
               guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)));
               condition (λs. MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s p)) ≤ SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)))))
                 (return (path_count + 1))
                 (do { ret'_Bool'1 ← liftE (ms_vec_push' lvp q);
                       when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
                       return path_count }) })
         (return path_count);
      liftE (do { (j, path_count) ← return (j + 1, path_count);
                  guard (λs. IS_VALID(MsClause_C) s clause);
                  return (j, path_count) })
    })"

definition an_sbody :: "MsSolver_C ptr ⇒ 8 word × 64 word × int × int ⇒
                        (8 word + 8 word × 64 word × int × int, 8 word × 64 word × int × int, lifted_globals) exn_monad" where
  "an_sbody p = (λ(found, index, pl, var). do {
     index ← return (index - 1);
     liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint index))) });
     pl ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint index))));
     var ← liftE (analysis_var' p pl);
     when (var < 0) (throw (Inl 0));
     liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var))) });
     found ← condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)) ≠ 0)
               (throw (Inr (1, index, pl, var)))
               (return found);
     return (found, index, pl, var) })"

definition an_obody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word × 64 word × int × 64 word ⇒
                        (8 word, 32 word × 64 word × int × 64 word, lifted_globals) exn_monad" where
  "an_obody p lvp = (λ(conflict, index, pl, path_count). do {
     clause ← gets_the (ms_arena_get_const' (PTR(MsArena_C) &(p→[''arena_C''])) conflict);
     when (conflict = 0xFFFFFFFF ∨ clause = NULL) (liftE (solver_fail' p) >>= throw);
     guard (λs. IS_VALID(MsClause_C) s clause);
     ret ← gets (λs. learnt_C (heap_MsClause_C s clause) ≠ 0);
     ret ← liftE (condition (λs. ret)
                    (do { ret'_Bool'1 ← ms_solver_clause_bump' p conflict;
                          return (if ret'_Bool'1 = 0 then (1::int) else 0) })
                    (return 0));
     unless (ret = 0) (throw 0);
     (j, path_count) ← whileLoop (λ(j, path_count) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
                         (an_cbody p lvp clause) (if pl = - 2 then 0 else 1, path_count);
     (found, index, pl, var) ← try (whileLoop (λ(found, index, pl, var) s. 0 < index) (an_sbody p) (0, index, pl, 0));
     when (found = 0 ∨ path_count = 0) (liftE (solver_fail' p) >>= throw);
     liftE (do {
        x ← guard (λs. IS_VALID(MsSolver_C) s p);
        x ← guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)));
        conflict ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
        modify (λs. heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var) := 0)) s);
        return (conflict, index, pl, path_count - 1) })
   })"

definition an_albody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word × 64 word ⇒
                         (8 word, 32 word × 64 word, lifted_globals) exn_monad" where
  "an_albody p lvp = (λ(abstract_levels, i). do {
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)));
     literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))));
     var ← liftE (analysis_var' p literal);
     when (var < 0) (throw 0);
     liftE (do { ret'unsigned'1 ← gets_the (analysis_abstract_level' p var);
                 return (abstract_levels || ret'unsigned'1, i + 1) })
   })"

definition an_m2in :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word ⇒ 64 word ⇒ 64 word ⇒ int ⇒ 8 word ptr ⇒
                       (8 word, 64 word, lifted_globals) exn_monad" where
  "an_m2in p lvp al i kept var redp = do {
     liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                 guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var)) });
     condition (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var) ≠ 0xFFFFFFFF)
       (do { liftE (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                         guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))) });
             x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))));
             ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
             ret'_Bool'1 ← liftE (ms_solver_lit_redundant' p ret'struct_MsLit_C'1 al redp);
             when (ret'_Bool'1 = 0) (throw 0) })
       skip;
     liftE (do {
        guard (λs. IS_VALID(8 word) s redp);
        condition (λs. heap_w8 s redp = 0)
          (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept)));
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)));
                modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept) :=
                                                   a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)))) s);
                return (kept + 1) })
          (return kept) })
   }"

definition an_m2body :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word ⇒ 64 word × 64 word ⇒
                         (8 word, 64 word × 64 word, lifted_globals) exn_monad" where
  "an_m2body p lvp al = (λ(i, kept). do {
     liftE (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))) });
     literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))));
     var ← liftE (analysis_var' p literal);
     when (var < 0) (throw 0);
     kept ← heap_w8.guard_with_fresh_stack_ptr 1 (λt. {[0]}) (an_m2in p lvp al i kept var);
     liftE (do { (i, kept) ← return (i + 1, kept);
                 guard (λs. IS_VALID(MsIntVec_C) s lvp);
                 return (i, kept) })
   })"

definition an_m1k :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsClause_C ptr ⇒ 64 word ⇒ 64 word × 64 word ⇒
                      (8 word + 64 word, 64 word × 64 word, lifted_globals) exn_monad" where
  "an_m1k p lvp clause i = (λ(k, kept). do {
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint k)));
     literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint k))));
     var ← liftE (analysis_var' p literal);
     when (var < 0) (throw (Inl 0));
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)));
     ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)) = 0);
     ret ← liftE (do {
        guard (λs. ret ⟶ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)));
        gets (λs. if ret ∧ 0 < sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var))) then (1::int) else 0) });
     kept ← condition (λs. ret ≠ 0)
        (do { liftE (do { guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept)));
                          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))) });
              modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept) :=
                                                 a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)))) s);
              throw (Inr (kept + 1)) })
        (return kept);
     return (k + 1, kept)
   })"

definition an_m1body :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 64 word × 64 word ⇒
                         (8 word, 64 word × 64 word, lifted_globals) exn_monad" where
  "an_m1body p lvp = (λ(i, kept). do {
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)));
     literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))));
     var ← liftE (analysis_var' p literal);
     when (var < 0) (throw 0);
     guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
     reason ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
     kept ← condition (λs. reason = 0xFFFFFFFF)
       (liftE (do {
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept)));
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)));
          modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint kept) :=
                                             a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)))) s);
          return (kept + 1) }))
       (do {
          clause ← gets_the (ms_arena_get_const' (PTR(MsArena_C) &(p→[''arena_C''])) reason);
          when (clause = NULL) (liftE (solver_fail' p) >>= throw);
          guard (λs. IS_VALID(MsClause_C) s clause);
          try (do { (k, kept) ← whileLoop (λ(k, kept) s. k < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
                                   (an_m1k p lvp clause i) (1, kept);
                    return kept }) });
     return (i + 1, kept)
   })"

definition an_bjbody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 64 word × 64 word ⇒
                         (8 word, 64 word × 64 word, lifted_globals) exn_monad" where
  "an_bjbody p lvp = (λ(i, max_i). do {
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i)));
     literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint i))));
     v ← liftE (analysis_var' p literal);
     when (v < 0) (throw 0);
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint max_i)));
     literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint max_i))));
     max_v ← liftE (analysis_var' p literal);
     when (max_v < 0) (throw 0);
     liftE (do {
        guard (λs. IS_VALID(MsSolver_C) s p);
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p v)));
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p max_v)));
        max_i ← condition (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p max_v)))
                               < sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p v))))
                  (return i) (return max_i);
        return (i + 1, max_i) })
   })"

definition an_kept :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "an_kept p lvp = condition (λs. sint (ccmin_mode_C (heap_MsSolver_C s p)) = 2)
     (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
           (abstract_levels, i) ← whileLoop (λ(abstract_levels, i) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_albody p lvp) (0, 1);
           (i, kept) ← whileLoop (λ(i, kept) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_m2body p lvp abstract_levels) (1, 1);
           return kept })
     (condition (λs. sint (ccmin_mode_C (heap_MsSolver_C s p)) = 1)
        (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
              (i, kept) ← whileLoop (λ(i, kept) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_m1body p lvp) (1, 1);
              return kept })
        (liftE (do { guard (λs. IS_VALID(MsIntVec_C) s lvp);
                     gets (λs. MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) })))"

definition an_bjset :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "an_bjset p lvp bj = condition (λs. MsIntVec_C.size_C (heap_MsIntVec_C s lvp) = 1)
     (liftE (do { guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) bj));
                  modify (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) bj := 0))) }))
     (do {
        (i, max_i) ← whileLoop (λ(i, max_i) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_bjbody p lvp) (2, 1);
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint max_i)));
        literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint max_i))));
        var ← liftE (analysis_var' p literal);
        when (var < 0) (throw 0);
        liftE (do {
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint max_i)));
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p 1)));
          modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p uint max_i) :=
                                             a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p 1)))) s);
          modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s lvp) +⇩p 1) :=
                                             UCAST(32 signed → 32) (word_of_int literal))) s);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) bj));
          guard (λs. IS_VALID(MsSolver_C) s p);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)));
          modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) bj :=
                                             a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p var)))) s) })
     })"

lemmas an_fold = ms_solver_analyze'_def[folded an_cbody_def an_sbody_def, folded an_obody_def an_m2in_def,
  folded an_albody_def an_m2body_def an_m1k_def, folded an_m1body_def an_bjbody_def lr_rbody_def,
  folded an_kept_def an_bjset_def]

section ‹The learned vector and the backjump cell›

text ‹‹learned› is a caller vector outside the solver (a local of
  ‹ms_solver_search›).  Steps of the analysis change the solver and this
  vector; their frame is stated over the joint footprint ‹afp›.›
definition afp :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ addr set" where
  "afp s p lvp ≡ sfp s p ∪ int.fp s lvp"

text ‹The vector lies outside the solver and the free stack.›
definition lsep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ bool" where
  "lsep s p lvp ≡ int.fp s lvp ∩ sfp s p = {} ∧ int.fp s lvp ∩ stack_free (heap_typing s) = {}"

text ‹The vector is represented and separated.›
definition lvok :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ bool" where
  "lvok s p lvp ≡ (∃L. irep s lvp L) ∧ lsep s p lvp"

text ‹A joint step: the footprint changes only by fresh blocks (plus ‹X›);
  the typing of the vector struct itself is kept (it is a caller local whose
  stack cell is released later), and a represented vector stays represented
  (also on failure exits).›
definition astep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "astep s p lvp X t ≡ (∃B. sfresh s (afp s p lvp) B ∧ lframe (afp s p lvp ∪ B ∪ X) s t ∧ afp t p lvp ⊆ afp s p lvp ∪ B) ∧
     (∀x∈ptr_span lvp. heap_typing t x = heap_typing s x) ∧ (lvok s p lvp ⟶ lvok t p lvp)"

text ‹Caller cells (‹*backjump›, the stack cell ‹redundant›) outside both.›
definition xsep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ addr set ⇒ bool" where
  "xsep s p lvp X ≡ ∀x∈X. x ∉ afp s p lvp ∧ fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"

lemma astep_refl [simp]: "astep s p lvp X s"
  unfolding astep_def by (intro conjI exI[of _ "{}"]) (simp_all add: sfresh_def)

lemma astep_mono: "astep s p lvp X t ⟹ X ⊆ Y ⟹ astep s p lvp Y t"
  unfolding astep_def by (blast intro: lframe_mono)

lemma astepI:
  assumes "lframe A s t" "A ⊆ afp s p lvp ∪ B ∪ X" "sfresh s (afp s p lvp) B" "afp t p lvp ⊆ afp s p lvp ∪ B"
    "∀x∈ptr_span lvp. heap_typing t x = heap_typing s x" "lvok s p lvp ⟹ lvok t p lvp"
  shows "astep s p lvp X t"
  unfolding astep_def using assms by (blast intro: lframe_mono)

lemma astep_ty: "astep s p lvp X t ⟹ ∀x∈ptr_span lvp. heap_typing t x = heap_typing s x"
  by (simp add: astep_def)

lemma astep_lvok: "astep s p lvp X t ⟹ lvok s p lvp ⟹ lvok t p lvp"
  by (simp add: astep_def)

lemma lvokI: "irep s lvp L ⟹ lsep s p lvp ⟹ lvok s p lvp"
  by (auto simp: lvok_def)

lemma sfresh_trans_step:
  assumes b1: "sfresh s F B1" "lframe (F ∪ B1 ∪ X) s t" "F' ⊆ F ∪ B1"
    and b2: "sfresh t F' B2" and dX: "X ∩ B2 = {}"
  shows "sfresh s F (B1 ∪ B2)"
  unfolding sfresh_def
proof
  fix x assume x: "x ∈ B1 ∪ B2"
  show "x ∈ F ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
  proof (cases "x ∈ F ∪ B1 ∪ X")
    case True
    moreover have "x ∉ X ∨ x ∈ B1" using x dX by blast
    ultimately show ?thesis using b1(1) by (auto simp: sfresh_def)
  next
    case False
    then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
    have "x ∉ F'" using False b1(3) by blast
    then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2 xB2 by (auto simp: sfresh_def)
    then show ?thesis
    proof (elim disjE)
      assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
    next
      assume "x ∈ stack_free (heap_typing t)"
      then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
    qed
  qed
qed

lemma astep_trans:
  assumes 1: "astep s p lvp {} t" and 2: "astep t p lvp Y u"
  shows "astep s p lvp Y u"
proof -
  obtain B1 where b1: "sfresh s (afp s p lvp) B1" "lframe (afp s p lvp ∪ B1 ∪ {}) s t" "afp t p lvp ⊆ afp s p lvp ∪ B1"
    using 1 by (auto simp: astep_def)
  obtain B2 where b2: "sfresh t (afp t p lvp) B2" "lframe (afp t p lvp ∪ B2 ∪ Y) t u" "afp u p lvp ⊆ afp t p lvp ∪ B2"
    using 2 by (auto simp: astep_def)
  have fr: "lframe (afp s p lvp ∪ (B1 ∪ B2) ∪ Y) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (afp s p lvp) (B1 ∪ B2)" by (rule sfresh_trans_step[OF b1 b2(1)]) simp
  have ty: "∀x∈ptr_span lvp. heap_typing u x = heap_typing s x" using astep_ty[OF 1] astep_ty[OF 2] by simp
  have lk: "lvok s p lvp ⟶ lvok u p lvp" using astep_lvok[OF 1] astep_lvok[OF 2] by blast
  show ?thesis unfolding astep_def using fr sf b2(3) b1(3) ty lk by blast
qed

lemma astep_trans_x:
  assumes 1: "astep s p lvp X t" and 2: "astep t p lvp Y u" and sub: "Y ⊆ X" and loc: "xsep t p lvp X"
  shows "astep s p lvp X u"
proof -
  obtain B1 where b1: "sfresh s (afp s p lvp) B1" "lframe (afp s p lvp ∪ B1 ∪ X) s t" "afp t p lvp ⊆ afp s p lvp ∪ B1"
    using 1 by (auto simp: astep_def)
  obtain B2 where b2: "sfresh t (afp t p lvp) B2" "lframe (afp t p lvp ∪ B2 ∪ Y) t u" "afp u p lvp ⊆ afp t p lvp ∪ B2"
    using 2 by (auto simp: astep_def)
  have dX: "X ∩ B2 = {}" using b2(1) loc by (auto simp: sfresh_def xsep_def)
  have fr: "lframe (afp s p lvp ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) sub in blast)
  have sf: "sfresh s (afp s p lvp) (B1 ∪ B2)" by (rule sfresh_trans_step[OF b1 b2(1) dX])
  have ty: "∀x∈ptr_span lvp. heap_typing u x = heap_typing s x" using astep_ty[OF 1] astep_ty[OF 2] by simp
  have lk: "lvok s p lvp ⟶ lvok u p lvp" using astep_lvok[OF 1] astep_lvok[OF 2] by blast
  show ?thesis unfolding astep_def using fr sf b2(3) b1(3) ty lk by blast
qed

lemma xsep_step:
  assumes st: "astep s p lvp {} t" and l: "xsep s p lvp X"
  shows "xsep t p lvp X ∧ (∃A. lframe A s t ∧ A ∩ X = {})"
proof -
  obtain B where b: "sfresh s (afp s p lvp) B" "lframe (afp s p lvp ∪ B ∪ {}) s t" "afp t p lvp ⊆ afp s p lvp ∪ B"
    using st by (auto simp: astep_def)
  have dj: "(afp s p lvp ∪ B ∪ {}) ∩ X = {}" using b(1) l by (auto simp: sfresh_def xsep_def)
  have ty: "∀x∈X. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "xsep t p lvp X"
    unfolding xsep_def
  proof
    fix x assume x: "x ∈ X"
    have l1: "x ∉ afp s p lvp" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xsep_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ afp t p lvp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) l1 ty x by auto
  qed
  then show ?thesis using b(2) dj by blast
qed

lemma xsep_valid:
  fixes q :: "'a::mem_type ptr"
  assumes st: "astep s p lvp {} t" and l: "xsep s p lvp X" and q: "ptr_span q ⊆ X" and v: "IS_VALID('a) s q"
  shows "IS_VALID('a) t q"
proof -
  obtain A where "lframe A s t" "A ∩ X = {}" using xsep_step[OF st l] by blast
  then show ?thesis using lframe_valid[of A s t q] q v by blast
qed

lemma irep_typed: "irep s v xs ⟹ x ∈ int.fp s v ⟹ fst (heap_typing s x)"
  using int.rep_typed irep_rep by blast

text ‹A solver step leaves the separated vector alone.›
lemma sstep_astep:
  assumes rep: "solver_rep u p c" and ir: "irep u lvp L" and ls: "lsep u p lvp"
    and st: "sstep u p Y t" and dY: "Y ∩ int.fp u lvp = {}"
  shows "irep t lvp L ∧ int.fp t lvp = int.fp u lvp ∧ lsep t p lvp ∧ astep u p lvp Y t"
proof -
  obtain B where b: "sfresh u (sfp u p) B" "lframe (sfp u p ∪ B ∪ Y) u t" "sfp t p ⊆ sfp u p ∪ B"
    using st by (auto simp: sstep_def)
  have dB: "B ∩ int.fp u lvp = {}"
    using b(1) ls irep_typed[OF ir] by (auto simp: sfresh_def lsep_def)
  have dA: "(sfp u p ∪ B ∪ Y) ∩ int.fp u lvp = {}" using dB dY ls by (auto simp: lsep_def)
  note IR = irep_frame[OF ir b(2) dA]
  have ty: "∀x∈int.fp u lvp. heap_typing t x = heap_typing u x" using lframe_typing_out[OF b(2)] dA by blast
  have "int.fp t lvp ∩ stack_free (heap_typing t) = {}"
  proof -
    have "x ∉ stack_free (heap_typing t)" if x: "x ∈ int.fp t lvp" for x
    proof
      assume "x ∈ stack_free (heap_typing t)"
      then have "x ∈ stack_free (heap_typing u)" using stack_free_pt[of x "heap_typing t" "heap_typing u"] ty x IR by simp
      then show False using ls x IR by (auto simp: lsep_def)
    qed
    then show ?thesis by blast
  qed
  moreover have "int.fp t lvp ∩ sfp t p = {}" using IR b(3) dB ls by (auto simp: lsep_def)
  ultimately have ls': "lsep t p lvp" by (simp add: lsep_def)
  have tyl: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" using ty by (auto simp: int.fp_def)
  have lk: "lvok t p lvp" using IR ls' by (auto simp: lvok_def)
  have "astep u p lvp Y t"
    by (rule astepI[OF b(2) _ _ _ tyl, where B=B]) (use b(1) b(3) IR lk in ‹auto simp: afp_def sfresh_def›)
  then show ?thesis using IR ls' by simp
qed

lemma lvok_frame:
  assumes rep: "solver_rep t p c" and ok: "lvok t p lvp" and fr: "lframe A t t'" and d: "A ∩ afp t p lvp = {}"
  shows "lvok t' p lvp"
proof -
  obtain L where ir: "irep t lvp L" and ls: "lsep t p lvp" using ok by (auto simp: lvok_def)
  have d1: "A ∩ sfp t p = {}" "A ∩ int.fp t lvp = {}" using d by (auto simp: afp_def)
  note R = solver_rep_frame[OF rep fr d1(1)]
  note I = irep_frame[OF ir fr d1(2)]
  have ty: "∀x∈int.fp t lvp. heap_typing t' x = heap_typing t x" using lframe_typing_out[OF fr] d1(2) by blast
  have "x ∉ stack_free (heap_typing t')" if x: "x ∈ int.fp t' lvp" for x
  proof
    assume "x ∈ stack_free (heap_typing t')"
    then have "x ∈ stack_free (heap_typing t)" using stack_free_pt[of x "heap_typing t'" "heap_typing t"] ty x I by simp
    then show False using ls x I by (auto simp: lsep_def)
  qed
  then have "lsep t' p lvp" using ls R I by (auto simp: lsep_def)
  then show ?thesis using I by (auto simp: lvok_def)
qed

text ‹The extra components of ‹astep› around a caller stack cell ‹C›
  (acquire, body, release).›
lemma astep_cell_extra:
  assumes rep0: "solver_rep s p c0" and fr1: "lframe C s s1" and dj0: "C ∩ afp s p lvp = {}"
    and st: "astep s1 p lvp Z t" and rt: "solver_rep t p c" and lr: "lframe C t t3" and djt: "C ∩ afp t p lvp = {}"
  shows "(∀x∈ptr_span lvp. heap_typing t3 x = heap_typing s x) ∧ (lvok s p lvp ⟶ lvok t3 p lvp)"
proof -
  have sp: "⋀u. ptr_span lvp ⊆ afp u p lvp" by (auto simp: afp_def int.fp_def)
  have ty1: "∀x∈ptr_span lvp. heap_typing s1 x = heap_typing s x" using lframe_typing_out[OF fr1] dj0 sp by blast
  have ty3: "∀x∈ptr_span lvp. heap_typing t3 x = heap_typing t x" using lframe_typing_out[OF lr] djt sp by blast
  have lk: "lvok s1 p lvp" if "lvok s p lvp" by (rule lvok_frame[OF rep0 that fr1 dj0])
  show ?thesis using ty1 astep_ty[OF st] ty3 astep_lvok[OF st] lk lvok_frame[OF rt _ lr djt] by simp
qed

text ‹A step on the vector alone (pushes, cell and size writes).›
lemma lstep_solver:
  assumes rep: "solver_rep u p c" and ls: "lsep u p lvp" and ir: "irep u lvp L"
    and fr: "lframe (int.fp u lvp ∪ NB) u t" and fi: "fresh_in u (int.fp u lvp) NB"
    and ir': "irep t lvp L'" and fp': "int.fp t lvp ⊆ int.fp u lvp ∪ NB"
    and ns: "int.fp t lvp ∩ stack_free (heap_typing t) = {}"
    and ty: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x"
  shows "solver_rep t p c ∧ sfp t p = sfp u p ∧ lsep t p lvp ∧ astep u p lvp {} t"
proof -
  have dS: "(int.fp u lvp ∪ NB) ∩ sfp u p = {}"
    using ls fi solver_rep_typed[OF rep] by (auto simp: lsep_def fresh_in_def)
  note R = solver_rep_frame[OF rep fr dS]
  have "int.fp t lvp ∩ sfp t p = {}" using fp' dS R by blast
  then have ls': "lsep t p lvp" using ns by (simp add: lsep_def)
  have lk: "lvok t p lvp" using ir' ls' by (auto simp: lvok_def)
  have "astep u p lvp {} t"
    by (rule astepI[OF fr _ _ _ ty, where B="NB - int.fp u lvp"])
       (use fi fp' R lk in ‹auto simp: afp_def sfresh_def fresh_in_def›)
  then show ?thesis using R ls' by simp
qed

lemma int_blk_not_stack:
  assumes "int.rep t v ws"
  shows "int.fp t v ∩ stack_free (heap_typing t) = {}"
proof -
  have s1: "ptr_span v ∩ stack_free (heap_typing t) = {}"
    by (rule ptr_valid_stack_free_disj[OF int.rep_valid[OF assms]]) simp
  have "x ∉ stack_free (heap_typing t)" if x: "x ∈ int.blk t v" for x
  proof -
    obtain i where i: "i < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v))"
      "x ∈ ptr_span (MsIntVec_C.data_C (heap_MsIntVec_C t v) +⇩p int i)"
      using blk_in_cell[of x "MsIntVec_C.data_C (heap_MsIntVec_C t v)" "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v))"] x
      by (auto simp: int.blk_def)
    have "root_ptr_valid (heap_typing t) (MsIntVec_C.data_C (heap_MsIntVec_C t v) +⇩p int i)"
      using int.rep_cells[OF assms] i(1) by blast
    then show ?thesis using root_valid_not_stack_free[of "heap_typing t"] i(2) by fastforce
  qed
  then show ?thesis using s1 by (auto simp: int.fp_def)
qed

text ‹‹ms_vec_push› keeps the typing of the vector struct.›
lemma ms_vec_reserve'_vty_vcg:
  assumes rep: "int.rep s v xs" and Q: "⋀r t. ∀y∈ptr_span v. heap_typing t y = heap_typing s y ⟹ Q r t"
  shows "ms_vec_reserve' v mc ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_vec_reserve'_fine[OF rep, of mc]]])
  apply (rule Q)
  apply (erule disjE)
   subgoal premises P for r t
   proof -
     have vf: "vframe (int.blk s v ∪ int.blk t v) v s t" and rt: "int.rep t v xs" using P by simp_all
     have "ptr_span v ∩ (int.blk s v ∪ int.blk t v) = {}" using int.rep_disj[OF rep] int.rep_disj[OF rt] by blast
     then show ?thesis using vframe_typing_out[OF vf] by blast
   qed
  by simp

lemma ms_vec_push'_vty:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_push' v x ∙ s ?⦃λr t. ∀y∈ptr_span v. heap_typing t y = heap_typing s y⦄"
  unfolding ms_vec_push'_def
  supply ms_vec_reserve'_vty_vcg[OF rep, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹simp?›)
  done

lemma push_learned:
  assumes rep: "solver_rep u p c" and ls: "lsep u p lvp" and ir: "irep u lvp L"
    and x: "- (2^31) ≤ x" "x < 2^31"
  shows "ms_vec_push' lvp x ∙ u ⦃λr t.
     (r = Result 1 ∧ solver_rep t p c ∧ irep t lvp (L @ [x]) ∧ lsep t p lvp ∧ astep u p lvp {} t ∧
      heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_push'_vty[OF irep_rep[OF ir]]
             ms_vec_push'_spec[OF irep_rep[OF ir]]]])
    subgoal for r t
    proof (elim conjE disjE)
      assume ty: "∀y∈ptr_span lvp. heap_typing t y = heap_typing u y"
        and r: "r = Result 1" and ir1: "int.rep t lvp (map word_of_int L @ [UCAST(32 signed → 32) (word_of_int x)])"
        and fr: "lframe (int.fp u lvp ∪ int.blk t lvp) u t" and fi: "fresh_in u (int.fp u lvp) (int.blk t lvp)"
      have ir': "irep t lvp (L @ [x])"
        using ir1 irange_append1[OF conjunct2[OF ir[unfolded irep_def]] x] by (simp add: irep_def ucast_s32_wi)
      have vv: "ptr_span lvp ⊆ int.fp u lvp" by (simp add: int.fp_def)
      have fp': "int.fp t lvp ⊆ int.fp u lvp ∪ int.blk t lvp" using vv by (auto simp: int.fp_def)
      note L = lstep_solver[OF rep ls ir fr fi ir' fp' int_blk_not_stack[OF ir1] ty]
      have dA: "ptr_span (sar p) ∩ (int.fp u lvp ∪ int.blk t lvp) = {}"
      proof -
        have "ptr_span (sar p) ⊆ sfp u p" using span_sfp[of p u] fspan_sub[of p CAr] by auto
        moreover have "(int.fp u lvp ∪ int.blk t lvp) ∩ sfp u p = {}"
          using ls fi solver_rep_typed[OF rep] by (auto simp: lsep_def fresh_in_def)
        ultimately show ?thesis by blast
      qed
      show ?thesis using r ir' L heap_MsArena_C_lframe[OF fr dA] by simp
    qed simp
    done
qed

section ‹‹ms_solver_var_bump› keeps the arena struct›

text ‹The clause loop keeps the clause pointer read at its start across
  ‹var_bump› calls; this needs the arena struct (its slot pointer) to be
  unchanged.›
lemma float_partial:
  "(⋀v. Q (Result v) s) ⟹ ms_real_mul' x y ∙ s ?⦃Q⦄"
  "(⋀v. Q (Result v) s) ⟹ ms_real_add' x y ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to, simp add: ms_real_mul'_spec ms_real_add'_spec)+

lemma float_partial_gt: "(⋀v. R (Result v) s) ⟹ ms_real_gt' x y ∙ s ?⦃R⦄"
  by (rule runs_to_partial_of_runs_to, simp add: ms_real_gt'_spec)

lemma arena_heap_upds [simp]:
  "heap_MsArena_C (heap_MsReal_C_update f s) a = heap_MsArena_C s a"
  "heap_MsArena_C (heap_w32_update g s) a = heap_MsArena_C s a"
  by (simp_all add: heap_MsArena_C_def)

lemma arena_of_map: "heap_MsArena_C (heap_MsSolver_C_map p (λ_. X) s) (sar p) = arena_C X"
  by (metis heap_MsSolver_C_comp_reads(19) heap_MsSolver_C.read_write_same)

lemma arena_solver_map [simp]:
  "heap_MsArena_C (heap_MsSolver_C_map p (λ_. failed_C_update g (heap_MsSolver_C s p)) s) (sar p) = heap_MsArena_C s (sar p)"
  "heap_MsArena_C (heap_MsSolver_C_map p (λ_. var_inc_C_update h (heap_MsSolver_C s p)) s) (sar p) = heap_MsArena_C s (sar p)"
  by (simp_all add: arena_of_map)

lemma heap_percolate_up'_ar: "heap_percolate_up' h i ∙ s ?⦃λr t. heap_MsArena_C t a = heap_MsArena_C s a⦄"
  unfolding heap_percolate_up'_def
  apply runs_to_vcg
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_MsArena_C u a = heap_MsArena_C s a"])
     apply (all ‹(clarsimp)?›)
     apply (all ‹(runs_to_vcg)?›)
     apply (all ‹(simp)?›)
  done

lemma ms_heap_decrease'_ar: "ms_heap_decrease' h key ∙ s ?⦃λr t. heap_MsArena_C t a = heap_MsArena_C s a⦄"
  unfolding ms_heap_decrease'_def
  supply runs_to_partial_weaken[OF heap_percolate_up'_ar, runs_to_vcg]
  by runs_to_vcg

lemma var_bump_ar:
  "ms_solver_var_bump' p v inc ∙ s ?⦃λr t. heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
  unfolding bump_fold bump_tail_def bump_rescale_def bump_dec_def solver_fail'_def
  supply float_partial[runs_to_vcg] float_partial_gt[runs_to_vcg]
    runs_to_partial_weaken[OF ms_heap_decrease'_ar[where a="sar p"], runs_to_vcg]
  apply runs_to_vcg
     apply (all ‹(simp)?›)
  apply (rule runs_to_partial_whileLoop[where I="λ_ u. heap_MsArena_C u (sar p) = heap_MsArena_C s (sar p)"])
     apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp)?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp)?›)
  done

section ‹The analysis state on the heap›

text ‹The solver holds ‹c⦇seen := sn, tocl := tc⦈› for a state ‹c› reached
  from the entry state ‹cs› (stack contents unconstrained); ‹learned› holds
  ‹L›.›
definition arep :: "cst ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ int list ⇒ lit list ⇒ int list ⇒ bool" where
  "arep cs p lvp u sn tc L ≡
     (∃c st. afr cs c ∧ solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)) ∧ irep u lvp L ∧ lsep u p lvp"

lemma arepE:
  assumes "arep cs p lvp u sn tc L"
  obtains c st where "afr cs c" "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)" "irep u lvp L" "lsep u p lvp"
  using assms by (auto simp: arep_def)

lemma arepI: "afr cs c ⟹ solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈) ⟹ irep u lvp L ⟹ lsep u p lvp ⟹
  arep cs p lvp u sn tc L"
  by (auto simp: arep_def)

text ‹Reads of the solver fields used by the analysis.›
lemma arep_reads:
  assumes ar: "arep cs p lvp u sn tc L" and wf: "wf_except_W7 cs"
  shows "IS_VALID(MsSolver_C) u p"
    "(failed_C (heap_MsSolver_C u p) ≠ 0) = failed cs"
    "sint (ccmin_mode_C (heap_MsSolver_C u p)) = ccmin_mode (cfg cs)"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = length (tlim cs)"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail cs)"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])))) = length tc"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) = length L"
    "v < length sn ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int v)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int v))) = sn ! v"
    "v < nv cs ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int v)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int v))) = lvl cs ! v"
    "v < nv cs ⟹ IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int v) ∧
       heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int v) = rsn cs ! v"
    "k < length (trail cs) ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p int k)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p int k))) = trail cs ! k"
    "k < length tc ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))) +⇩p int k)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))) +⇩p int k))) = tc ! k"
    "k < length L ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p int k)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p int k))) = L ! k"
    "IS_VALID(MsIntVec_C) u lvp"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  note R = afr_reads[OF fr]
  have w0: "W0 cs" using wf7D(1)[OF wf] .
  have nl: "length (lvl cs) = nv cs" "length (rsn cs) = nv cs" using w0 by (simp_all add: W0_def)
  show "IS_VALID(MsSolver_C) u p" by (rule solver_rep_valid[OF rep])
  show "(failed_C (heap_MsSolver_C u p) ≠ 0) = failed cs" using solver_failed_read[OF rep] R by simp
  show "sint (ccmin_mode_C (heap_MsSolver_C u p)) = ccmin_mode (cfg cs)"
    using solver_rep_scalars_heap[OF rep] R by (simp add: scalars_fields_def)
  show "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = length (tlim cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrailLim, THEN conjunct1]] R by simp
  show "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail cs)"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] R by simp
  show "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])))) = length tc"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IToclear, THEN conjunct1]] by simp
  show "unat (MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) = length L" using irep_len[OF ir] by simp
  show "v < length sn ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int v)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int v))) = sn ! v"
    using bcp_ivec_read[OF rep, of v ISeen] by simp
  show "v < nv cs ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int v)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int v))) = lvl cs ! v"
    using bcp_ivec_read[OF rep, of v ILevels] R nl by simp
  show "v < nv cs ⟹ IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int v) ∧
       heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int v) = rsn cs ! v"
    using cvec_read[OF rep, of v CReasons] R nl by simp
  show "k < length (trail cs) ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p int k)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p int k))) = trail cs ! k"
    using bcp_ivec_read[OF rep, of k ITrail] R by simp
  show "k < length tc ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))) +⇩p int k)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))) +⇩p int k))) = tc ! k"
    using bcp_ivec_read[OF rep, of k IToclear] by simp
  show "k < length L ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p int k)) ∧
       sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p int k))) = L ! k"
  proof -
    assume k: "k < length L"
    note r = irep_rep[OF ir]
    have cap: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u lvp))" using int.rep_cap[OF r] k by simp
    show ?thesis using int.rep_cell_valid[OF r cap] int.rep_cell_val[OF r, of k] k irange_sint[of L k] ir
      by (simp add: irep_def)
  qed
  show "IS_VALID(MsIntVec_C) u lvp" using int.rep_valid[OF irep_rep[OF ir]] .
qed

lemma arep_seen_write:
  fixes y :: "32 word"
  assumes ar: "arep cs p lvp u sn tc L" and w: "w < length sn"
  defines "t ≡ heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int w) := y)) u"
  shows "arep cs p lvp t (sn[w := sint y]) tc L ∧ astep u p lvp {} t ∧ heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  have k: "0 ≤ int w" "nat (int w) < length (seen (c⦇seen := sn, stk := st, tocl := tc⦈))" using w by simp_all
  note W = seen_set_ar[OF rep k, of y]
  have r1: "solver_rep t p (c⦇seen := sn[w := sint y], stk := st, tocl := tc⦈)" using W by (simp add: t_def)
  have st1: "sstep u p {} t" using W by (simp add: t_def)
  note S = sstep_astep[OF rep ir ls st1]
  show ?thesis using S r1 fr W by (auto simp: t_def intro!: arepI)
qed

lemma arep_var_bump:
  assumes ar: "arep cs p lvp u sn tc L" and wf: "wf_except_W7 cs" and w: "w < nv cs"
  shows "ms_solver_var_bump' p (int w) inc ∙ u ⦃λr t. r = Result 1 ∧ arep cs p lvp t sn tc L ∧ astep u p lvp {} t ∧
           heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  note R = afr_reads[OF fr]
  have w0: "W0 cs" using wf7D(1)[OF wf] .
  have vb: "int w < 2^31" using w wf7_nv[OF wf] by simp
  have na: "nv (c⦇seen := sn, stk := st, tocl := tc⦈) ≤ length (act (c⦇seen := sn, stk := st, tocl := tc⦈))"
    "length (hix (c⦇seen := sn, stk := st, tocl := tc⦈)) ≤ nv (c⦇seen := sn, stk := st, tocl := tc⦈)"
    using w0 R by (simp_all add: W0_def)
  have nf: "¬ failed cs" by (rule wf7_nf[OF wf])
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF var_bump_ar ms_solver_var_bump'_spec[OF rep vb na]]])
    subgoal for r t
    proof -
      assume P: "heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p) ∧
        (if failed (c⦇seen := sn, stk := st, tocl := tc⦈) ∨ int w < 0 ∨ nv (c⦇seen := sn, stk := st, tocl := tc⦈) ≤ nat (int w)
         then r = Result 0 ∧ Dead t p ∧ solver_rep t p (c⦇seen := sn, stk := st, tocl := tc⦈⦇failed := True⦈) ∧ sstep u p {} t
         else r = Result 1 ∧ (∃A vi H IX. bump_ok (c⦇seen := sn, stk := st, tocl := tc⦈) A H IX ∧
                 solver_rep t p (bump (c⦇seen := sn, stk := st, tocl := tc⦈) A vi H IX)) ∧ sstep u p {} t)"
      have ok: "¬ (failed (c⦇seen := sn, stk := st, tocl := tc⦈) ∨ int w < 0 ∨ nv (c⦇seen := sn, stk := st, tocl := tc⦈) ≤ nat (int w))"
        using nf w R by simp
      obtain A vi H IX where b: "bump_ok c A H IX" and rt: "solver_rep t p ((bump c A vi H IX)⦇seen := sn, stk := st, tocl := tc⦈)"
        and r1: "r = Result 1" and st1: "sstep u p {} t"
        using P ok by (auto simp: bump_sst bump_ok_sst)
      note S = sstep_astep[OF rep ir ls st1]
      show ?thesis using S rt afr_bump[OF fr b] r1 P by (auto intro!: arepI)
    qed
    done
qed

lemma arep_push:
  assumes ar: "arep cs p lvp u sn tc L" and x: "- (2^31) ≤ x" "x < 2^31"
  shows "ms_vec_push' lvp x ∙ u ⦃λr t.
     (r = Result 1 ∧ arep cs p lvp t sn tc (L @ [x]) ∧ astep u p lvp {} t ∧
      heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  show ?thesis
    apply (rule runs_to_weaken[OF push_learned[OF rep ls ir x]])
    using fr by (auto intro: arepI)
qed

lemma arep_fail:
  assumes ar: "arep cs p lvp u sn tc L"
  shows "solver_fail' p ∙ u ⦃λr t. r = Result 0 ∧ Dead t p ∧ astep u p lvp {} t⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  show ?thesis
    apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
    using sstep_astep[OF rep ir ls] by blast
qed

lemma arep_clause:
  assumes ar: "arep cs p lvp u sn tc L" and wf: "wf_except_W7 cs" and r: "r ∈ db_refs cs"
  shows "∃cv. clause_rep u (cpt u (sar p) (ar cs) r) cv ∧ c_lits cv = clits cs r ∧ c_learnt cv = c_learnt (cl cs r)"
    "IS_VALID(MsClause_C) u (cpt u (sar p) (ar cs) r)" "cpt u (sar p) (ar cs) r ≠ NULL"
    "Q (Result (cpt u (sar p) (ar cs) r)) u ⟹ gets_the (ms_arena_get_const' (sar p) r) ∙ u ⦃Q⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  have e: "act_equiv (ar cs) (ar c)" using fr ana_frameD(15) by (simp add: afr_def)
  have wfa: "arena_wf (ar (c⦇seen := sn, stk := st, tocl := tc⦈))"
    using wf7_arena[OF wf] act_equiv_arena(1)[OF e] by simp
  have rin: "r ∈ arefs (ar (c⦇seen := sn, stk := st, tocl := tc⦈))"
    using db_arefs[OF wf r] act_equiv_arena(2)[OF e] by simp
  have cp: "cpt u (sar p) (ar (c⦇seen := sn, stk := st, tocl := tc⦈)) r = cpt u (sar p) (ar cs) r"
    by (simp add: cpt_def act_equiv_arena(3)[OF e])
  note CP = clause_ptr[OF rep wfa rin, unfolded cp]
  have cl: "cl (c⦇seen := sn, stk := st, tocl := tc⦈) r = cl c r" by (simp add: cl_def)
  have lits: "c_lits (cl c r) = clits cs r" using afr_reads(5)[OF fr] by (simp add: clits_def fun_eq_iff)
  have lrn: "c_learnt (cl c r) = c_learnt (cl cs r)" using fr ana_frame_derived(2) by (simp add: afr_def)
  show "∃cv. clause_rep u (cpt u (sar p) (ar cs) r) cv ∧ c_lits cv = clits cs r ∧ c_learnt cv = c_learnt (cl cs r)"
    using CP(1) cl lits lrn by auto
  show "IS_VALID(MsClause_C) u (cpt u (sar p) (ar cs) r)" "cpt u (sar p) (ar cs) r ≠ NULL" using CP by simp_all
  show "Q (Result (cpt u (sar p) (ar cs) r)) u ⟹ gets_the (ms_arena_get_const' (sar p) r) ∙ u ⦃Q⦄"
    by (rule arena_get_const_vcg[OF rep wfa]) (use rin cp in simp)
qed

lemma scast_ucast_le:
  assumes "sint (x::32 word) = l" "0 ≤ l"
  shows "((n::64 word) ≤ SCAST(32 signed → 64) (UCAST(32 → 32 signed) x)) ⟷ unat n ≤ nat l"
proof -
  have x: "x = word_of_int l" using assms(1) by (metis word_sint.Rep_inverse)
  have lb: "l < 2147483648" using assms(1) sint_lt[of x] by simp
  show ?thesis unfolding x using ucast_s_unat[OF assms(2) lb] by (simp add: word_le_nat_alt)
qed

lemma unat_inc64: "unat (i::64 word) < 2^63 ⟹ unat (i + 1) = Suc (unat i)"
  by (rule unat_suc_64[of i "Suc (unat i)" "-1"]) (simp_all add: unat_minus_one_word)

lemma arep_lvl_cmp:
  assumes ar: "arep cs p lvp t sn tc L" and wf: "wf_except_W7 cs" and v: "v < nv cs" and l0: "0 ≤ lvl cs ! v"
  shows "(MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) ≤
          SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 t (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''levels_C'']))) +⇩p int v))))) =
         (int (dl cs) ≤ lvl cs ! v)"
proof -
  note RD = arep_reads[OF ar wf]
  note e1 = scast_ucast_le[OF conjunct2[OF RD(9)[OF v]] l0,
    of "MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))"]
  show ?thesis by (simp only: e1 RD(4) le_nat_iff[OF l0] dl_def)
qed

lemma solver_ivec_data_ne:
  assumes rep: "solver_rep s p c" and fg: "f ≠ g" and ne: "iget f c ≠ []"
  shows "(MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) = MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p g))) = False"
proof -
  note rf = solver_rep_ivec_rep[OF rep, of f, THEN conjunct1]
  note rg = solver_rep_ivec_rep[OF rep, of g, THEN conjunct1]
  have nn: "MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) ≠ NULL"
  proof
    assume "MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) = NULL"
    then have "MsIntVec_C.capacity_C (heap_MsIntVec_C s (ivp p f)) = 0" using rf by (simp add: int.rep_def)
    then show False using int.rep_cap[OF rf] ne by simp
  qed
  have "ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f))) ∈ int.fp s (ivp p f)"
    using int.rep_data_in_blk[OF rf nn] by (simp add: int.fp_def)
  moreover have "MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) = MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p g)) ⟹
                 ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f))) ∈ int.fp s (ivp p g)"
    using int.rep_data_in_blk[OF rg] nn by (simp add: int.fp_def)
  ultimately show ?thesis using solver_rep_ivec_fp_disj[OF rep fg] by blast
qed

lemma arep_lvl_seen_ne:
  assumes ar: "arep cs p lvp u sn tc L" and wf: "wf_except_W7 cs" and n: "0 < nv cs"
  shows "(MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''levels_C'']))) =
          MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C''])))) = False"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)" using ar by (rule arepE)
  have "lvl c ≠ []" using wf7D(1)[OF wf] n afr_reads(2)[OF fr] by (auto simp: W0_def)
  then show ?thesis using solver_ivec_data_ne[OF rep, of ILevels ISeen] by simp
qed

section ‹The clause loop (lines 103-113)›

definition cl_inv :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ int ⇒ 32 word ⇒ nat ⇒ lit list ⇒ int list ⇒
                      lit list ⇒ lifted_globals ⇒ 64 word ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw u ⟷
     (∃sn Lt. ana_cl cs cr pl cf idx Lt0 sn0 (unat jw) sn (unat pcw) Lt ∧ arep cs p lvp u sn tc (0 # Lt) ∧
              heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)) ∧ astep u0 p lvp {} u"

lemma card_cur_le: "length sn = nv cs ⟹ card (cur cs sn) ≤ nv cs"
  using card_mono[of "{..<length sn}" "cur cs sn"] by (auto simp: cur_def seen_set_def)

lemma an_cloop:
  assumes inv0: "ana_inv cs cr sn0 pc0 idx pl cf Lt0"
    and ar0: "arep cs p lvp u0 sn0 tc (0 # Lt0)"
    and cdef: "clause = cpt u0 (sar p) (ar cs) cf"
    and j0: "unat jw0 = ana_j0 pl" and pc0w: "unat pcw0 = pc0"
  shows "whileLoop (λ(j, path_count) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
           (an_cbody p lvp clause) (jw0, pcw0) ∙ u0
     ⦃λr u. (∃jw pcw sn Lt. r = Result (jw, pcw) ∧ ana_mid cs cr sn (unat pcw) idx Lt ∧
               arep cs p lvp u sn tc (0 # Lt) ∧ astep u0 p lvp {} u) ∨
            (r = Exn 0 ∧ Dead u p ∧ astep u0 p lvp {} u)⦄"
proof -
  note W = ana_preD[OF ana_invD(2)[OF inv0]]
  have wf7: "wf_except_W7 cs" using ana_invD(2)[OF inv0] by (simp add: ana_pre_def)
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7]
  have cdb: "cf ∈ db_refs cs" by (rule ana_confl_db(1)[OF inv0])
  let ?n = "length (clits cs cf)"
  have CR: "⋀u sn L. arep cs p lvp u sn tc L ⟹ heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p) ⟹
              (∃cv. clause_rep u clause cv ∧ c_lits cv = clits cs cf) ∧ IS_VALID(MsClause_C) u clause"
  proof -
    fix u sn L assume a: "arep cs p lvp u sn tc L" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"
    have cu: "cpt u (sar p) (ar cs) cf = clause" using ae cdef by (simp add: cpt_def)
    show "(∃cv. clause_rep u clause cv ∧ c_lits cv = clits cs cf) ∧ IS_VALID(MsClause_C) u clause"
      using arep_clause(1,2)[OF a wf7 cdb] cu by auto
  qed
  have SZ: "⋀u sn L. arep cs p lvp u sn tc L ⟹ heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p) ⟹
              unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u clause))) = ?n"
    using CR clause_size_read by metis
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr u. (∀jw pcw. r = Result (jw, pcw) ⟶ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw u) ∧
                  (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ astep u0 p lvp {} u)" and
         R="measure (λ((jw, pcw), u). ?n - unat jw)"])
    fix jp :: "64 word × 64 word" and u
    obtain jw pcw where jp: "jp = (jw, pcw)" by (cases jp)
    assume I: "(∀jw pcw. Result jp = Result (jw, pcw) ⟶ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw u) ∧
               (∀e. Result jp = Exn e ⟶ e = 0 ∧ Dead u p ∧ astep u0 p lvp {} u)"
      and C: "(case jp of (j, path_count) ⇒ λs. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause))) u"
    obtain sn Lt where cl: "ana_cl cs cr pl cf idx Lt0 sn0 (unat jw) sn (unat pcw) Lt"
      and ar: "arep cs p lvp u sn tc (0 # Lt)" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"
      and st: "astep u0 p lvp {} u"
      using I by (auto simp: jp cl_inv_def)
    note Cl = ana_clD[OF cl]
    obtain pc1 where inv1: "ana_inv cs cr sn0 pc1 idx pl cf Lt0" using Cl(1) by blast
    note B = ana_bookD[OF Cl(2)]
    have jl: "unat jw < ?n" using C SZ[OF ar ae] by (simp add: jp word_less_nat_alt)
    let ?q = "clits cs cf ! unat jw" let ?w = "lit_var (clits cs cf ! unat jw)"
    note L = ana_clause_lit[OF inv1 Cl(5) jl]
    have q0: "0 ≤ ?q" using false_valid[OF W(2) L(1)] by simp
    have qb: "?q < 2147483648" by (rule valid_lit_small[OF q0 L(3) nvb])
    have kw: "?q div 2 = int ?w" by (rule lit_div2[OF q0])
    obtain cv where cr: "clause_rep u clause cv" and cvl: "c_lits cv = clits cs cf" and cvv: "IS_VALID(MsClause_C) u clause"
      using CR[OF ar ae] by blast
    note CL = clause_lit_read[OF cr, of "unat jw"]
    have rl: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u clause)) +⇩p uint jw))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C u clause)) +⇩p uint jw))) = ?q"
      unfolding uint_nat using CL jl cvl by simp_all
    obtain c0 st0 where fr0: "afr cs c0" and rep0: "solver_rep u p (c0⦇seen := sn, stk := st0, tocl := tc⦈)"
      using ar by (rule arepE)
    have AV: "⋀Q. Q (Result (?q div 2)) u ⟹ analysis_var' p ?q ∙ u ⦃Q⦄"
      by (rule analysis_var_vcg[OF rep0]) (use nf q0 L(3) qb afr_reads[OF fr0] in simp_all)
    have wsn: "?w < length sn" using L(3) B(2) by simp
    note RD = arep_reads[OF ar wf7]
    have i1: "unat (jw + 1) = Suc (unat jw)"
      using unat_suc_64[OF jl, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u clause))"] SZ[OF ar ae] by simp
    have M: "?n - unat (jw + 1) < ?n - unat jw" using i1 jl by simp
    have pcb: "unat pcw < 2^63"
    proof -
      have "unat pcw ≤ nv cs" using B(8) card_cur_le[OF B(2)] by simp
      then show ?thesis using nvb by simp
    qed
    have pc1: "unat (pcw + 1) = Suc (unat pcw)" using unat_inc64[OF pcb] .
    have skip: "¬ (sn ! ?w = 0 ∧ 0 < lvl cs ! ?w) ⟹ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 (jw + 1) pcw u"
      using ana_cl_skip[OF cl jl] ar ae st i1 unfolding cl_inv_def by auto
    show "an_cbody p lvp clause jp ∙ u ⦃λr t. ((∀jw pcw. r = Result (jw, pcw) ⟶ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw t) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p ∧ astep u0 p lvp {} t)) ∧
            (∀b. r = Result b ⟶ ((b, t), jp, u) ∈ measure (λ((jw, pcw), u). ?n - unat jw))⦄"
      unfolding an_cbody_def jp prod.case
      supply AV[runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: rl kw)
      subgoal using cvv by simp
      apply runs_to_vcg
      apply (simp_all only: kw)
      subgoal using q0 by simp
      subgoal using q0 by simp
      subgoal using RD(1) .
      subgoal using RD(8)[OF wsn] by simp
      subgoal using RD(1) .
      subgoal using RD(9)[OF L(3)] by simp
      subgoal using RD(1) .
      subgoal premises P
      proof -
        have c1a: "sn ! ?w = 0" using P(2) conjunct2[OF RD(8)[OF wsn]] by (metis sint_0)
        have c1b: "0 < lvl cs ! ?w" using P(3) conjunct2[OF RD(9)[OF L(3)]] by metis
        note c1 = c1a c1b
        have c1b': "0 ≤ lvl cs ! ?w" using c1b by simp
        have nvpos: "0 < nv cs" using L(3) by simp
        have qr: "- (2^31) ≤ ?q" "?q < 2^31" using q0 qb by simp_all
        show ?thesis
          apply (rule runs_to_weaken[OF arep_var_bump[OF ar wf7 L(3), of "var_inc_C (heap_MsSolver_C u p)"]])
          subgoal premises Q for r t1
          proof -
            have r1: "r = Result 1" and ar1: "arep cs p lvp t1 sn tc (0 # Lt)" and st1: "astep u p lvp {} t1"
              and ae1: "heap_MsArena_C t1 (sar p) = heap_MsArena_C u (sar p)" using Q by auto
            note RD1 = arep_reads[OF ar1 wf7]
            note SW = arep_seen_write[OF ar1 wsn, of 1]
            let ?t2 = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t1 (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int ?w) := 1)) t1"
            have ar2: "arep cs p lvp ?t2 (sn[?w := 1]) tc (0 # Lt)" using SW by simp
            have st2: "astep u0 p lvp {} ?t2" using astep_trans[OF st astep_trans[OF st1 SW[THEN conjunct2, THEN conjunct1]]] .
            have ae2: "heap_MsArena_C ?t2 (sar p) = heap_MsArena_C u0 (sar p)" using SW ae1 ae by simp
            note RD2 = arep_reads[OF ar2 wf7]
            note cmp = arep_lvl_cmp[OF ar2 wf7 L(3)] c1(2)
            show ?thesis
              apply (simp add: r1)
              apply runs_to_vcg
              subgoal using RD1(8)[OF wsn] by simp
              subgoal using RD2(9)[OF L(3)] by simp
              apply (simp_all only: arep_lvl_seen_ne[OF ar1 wf7 nvpos] if_False arep_lvl_cmp[OF ar1 wf7 L(3) c1b'])
              subgoal using CR[OF ar1] ae1 ae by simp
              subgoal premises P
                using ana_cl_cur[OF cl jl c1a c1b P] ar2 ae2 st2 i1 pc1 unfolding cl_inv_def by auto
              subgoal using M by simp
              subgoal premises P
                apply (rule runs_to_weaken[OF arep_push[OF ar2 qr]])
                subgoal premises Q for r t
                  using Q
                proof (elim disjE conjE)
                  assume r1: "r = Result 1" and ar3: "arep cs p lvp t (sn[?w := 1]) tc ((0 # Lt) @ [?q])"
                    and st3: "astep ?t2 p lvp {} t" and ae3: "heap_MsArena_C t (sar p) = heap_MsArena_C ?t2 (sar p)"
                  have lt: "lvl cs ! ?w < int (dl cs)" using P by simp
                  have ar3': "arep cs p lvp t (sn[?w := 1]) tc (0 # (Lt @ [?q]))" using ar3 by simp
                  have ae3': "heap_MsArena_C t (sar p) = heap_MsArena_C u0 (sar p)" using ae3 ae2 by simp
                  have ci: "cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 (jw + 1) pcw t"
                    using ana_cl_lt[OF cl jl c1a c1b lt] ar3' ae3' astep_trans[OF st2 st3] i1 unfolding cl_inv_def by auto
                  show ?thesis
                    apply (simp add: r1)
                    apply runs_to_vcg
                    using CR[OF ar3' ae3'] ci M by simp_all
                next
                  assume r0: "r = Result 0" and tt: "t = ?t2"
                  show ?thesis
                    supply runs_to_weaken[OF arep_fail[OF ar2], runs_to_vcg]
                    apply (simp add: r0 tt)
                    apply runs_to_vcg
                    using astep_trans[OF st2] by auto
                qed
                done
              done
          qed
          done
      qed
      subgoal using cvv by simp
      subgoal premises P using skip P(3) conjunct2[OF RD(9)[OF L(3)]] by simp
      subgoal using M by simp
      subgoal using cvv by simp
      subgoal premises P
      proof -
        have "sn ! ?w ≠ 0" using P(2) conjunct2[OF RD(8)[OF wsn]] w32_eq0 by metis
        then show ?thesis using skip by simp
      qed
      subgoal using M by simp
      done
  next
    fix jp :: "64 word × 64 word" and u
    obtain jw pcw where jp: "jp = (jw, pcw)" by (cases jp)
    assume I: "(∀jw pcw. Result jp = Result (jw, pcw) ⟶ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw u) ∧
               (∀e. Result jp = Exn e ⟶ e = 0 ∧ Dead u p ∧ astep u0 p lvp {} u)"
      and C: "¬ (case jp of (j, path_count) ⇒ λs. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause))) u"
    obtain sn Lt where cl: "ana_cl cs cr pl cf idx Lt0 sn0 (unat jw) sn (unat pcw) Lt"
      and ar: "arep cs p lvp u sn tc (0 # Lt)" and ae: "heap_MsArena_C u (sar p) = heap_MsArena_C u0 (sar p)"
      and st: "astep u0 p lvp {} u"
      using I by (auto simp: jp cl_inv_def)
    have "unat jw = ?n" using C SZ[OF ar ae] ana_clD(6)[OF cl] by (simp add: jp word_less_nat_alt)
    then have "ana_mid cs cr sn (unat pcw) idx Lt" using ana_cl_end[of cs cr pl cf idx Lt0 sn0 sn "unat pcw" Lt] cl by simp
    then show "(∃jw pcw sn Lt. Result jp = Result (jw, pcw) ∧ ana_mid cs cr sn (unat pcw) idx Lt ∧
               arep cs p lvp u sn tc (0 # Lt) ∧ astep u0 p lvp {} u) ∨ Result jp = Exn 0 ∧ Dead u p ∧ astep u0 p lvp {} u"
      using ar st jp by blast
  next
    fix e :: "8 word" and u
    show "(∀jw pcw. Exn e = Result (jw, pcw) ⟶ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw u) ∧
          (∀ea. Exn e = Exn ea ⟶ ea = 0 ∧ Dead u p ∧ astep u0 p lvp {} u) ⟹
          (∃jw pcw sn Lt. Exn e = Result (jw, pcw) ∧ ana_mid cs cr sn (unat pcw) idx Lt ∧
               arep cs p lvp u sn tc (0 # Lt) ∧ astep u0 p lvp {} u) ∨ Exn e = Exn 0 ∧ Dead u p ∧ astep u0 p lvp {} u"
      by simp
  next
    show "wf (measure (λ((jw, pcw), u). ?n - unat jw))" by simp
  next
    have "cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw0 pcw0 u0"
      using ana_cl_start[OF inv0] ar0 j0 pc0w unfolding cl_inv_def by auto
    then show "(∀jw pcw. Result (jw0, pcw0) = Result (jw, pcw) ⟶ cl_inv cs cr p lvp pl cf idx Lt0 sn0 tc u0 jw pcw u0) ∧
               (∀e. Result (jw0, pcw0) = Exn e ⟶ e = 0 ∧ Dead u0 p ∧ astep u0 p lvp {} u0)" by simp
  qed
qed

section ‹The index scan (lines 116-122)›

definition sc_post :: "cst ⇒ int list ⇒ nat ⇒ lifted_globals ⇒
                       ((8 word + 8 word × 64 word × int × int) option, 8 word × 64 word × int × int) exception_or_result ⇒
                       lifted_globals ⇒ bool" where
  "sc_post cs sn idx u r t ⟷ t = u ∧
     (∃kw. r = Exn (Inr (1, kw, trail cs ! unat kw, int (lit_var (trail cs ! unat kw)))) ∧ unat kw < idx ∧
           sn ! lit_var (trail cs ! unat kw) ≠ 0 ∧ (∀i'. unat kw < i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0))"

lemma an_scan:
  assumes mid: "ana_mid cs cr sn pc idx Lt" and ar: "arep cs p lvp u sn tc L" and iw: "unat idxw = idx"
  shows "whileLoop (λ(found, index, pl, var) s. 0 < index) (an_sbody p) (f0, idxw, pl0, v0) ∙ u ⦃sc_post cs sn idx u⦄"
proof -
  have b: "ana_book cs cr sn pc idx Lt" using mid by (simp add: ana_mid_def)
  note B = ana_bookD[OF b]
  note W = ana_preD[OF B(1)]
  have wf7: "wf_except_W7 cs" using B(1) by (simp add: ana_pre_def)
  note nf = wf7_nf[OF wf7] and nvb = wf7_nv[OF wf7]
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)" using ar by (rule arepE)
  note RD = arep_reads[OF ar wf7]
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr t. t = u ∧ (∀fd i pl v. r = Result (fd, i, pl, v) ⟶ unat i ≤ idx ∧
                     (∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)) ∧
                  (∀e. r = Exn e ⟶ sc_post cs sn idx u r t)" and
         R="measure (λ((fd, i, pl, v), t). unat i)"])
    fix a :: "8 word × 64 word × int × int" and t
    obtain fd i pl v where a: "a = (fd, i, pl, v)" by (cases a)
    assume I: "t = u ∧ (∀fd i pl v. Result a = Result (fd, i, pl, v) ⟶ unat i ≤ idx ∧
                     (∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)) ∧
               (∀e. Result a = Exn e ⟶ sc_post cs sn idx u (Result a) t)"
      and C: "(case a of (found, ix, pl, var) ⇒ λs. 0 < ix) t"
    have tu: "t = u" and il: "unat i ≤ idx" and z: "∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0"
      using I by (auto simp: a)
    have i0: "0 < unat i" using C by (simp add: a unat_gt_0)
    obtain k where ik: "unat i = Suc k" using i0 by (cases "unat i") auto
    let ?k = "k"
    have i1: "unat (i - 1) = ?k" using i0 ik by (simp add: unat_minus_one unat_gt_0[symmetric])
    have kl: "?k < length (trail cs)" using ik il B(7) by simp
    let ?l = "trail cs ! ?k" let ?x = "lit_var (trail cs ! ?k)"
    have lv: "0 ≤ ?l" "?x < nv cs" using W(2) kl by (auto simp: W1_def valid_lit_def)
    have lb: "?l < 2147483648" by (rule valid_lit_small[OF lv nvb])
    have kw: "?l div 2 = int ?x" by (rule lit_div2[OF lv(1)])
    have AV: "⋀Q. Q (Result (?l div 2)) u ⟹ analysis_var' p ?l ∙ u ⦃Q⦄"
      by (rule analysis_var_vcg[OF rep]) (use nf lv lb afr_reads[OF fr] in simp_all)
    have xs: "?x < length sn" using lv B(2) by simp
    have tr: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))"
      "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint (i - 1)))) = ?l"
      unfolding uint_nat i1 using RD(11)[OF kl] by simp_all
    show "an_sbody p a ∙ t ⦃λr ta. (ta = u ∧ (∀fd i pl v. r = Result (fd, i, pl, v) ⟶ unat i ≤ idx ∧
                     (∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)) ∧
               (∀e. r = Exn e ⟶ sc_post cs sn idx u r ta)) ∧
               (∀b. r = Result b ⟶ ((b, ta), a, t) ∈ measure (λ((fd, i, pl, v), t). unat i))⦄"
      unfolding an_sbody_def a prod.case tu
      supply AV[runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: tr)
      subgoal using RD(1) .
      apply runs_to_vcg
      apply (simp_all only: kw)
      subgoal using lv by simp
      subgoal using RD(1) .
      subgoal using RD(8)[OF xs] by simp
      subgoal premises P
      proof -
        have "sn ! ?x ≠ 0" using P conjunct2[OF RD(8)[OF xs]] w32_eq0 by metis
        moreover have "∀i'. unat (i - 1) < i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0"
          using z i1 ik by auto
        ultimately show ?thesis using i1 il ik by (auto simp: sc_post_def)
      qed
      subgoal using i1 il ik by simp
      subgoal premises P for i'
      proof -
        have s0: "sn ! ?x = 0" using P(2) conjunct2[OF RD(8)[OF xs]] by (metis sint_0)
        show ?thesis using z s0 i1 ik P(3,4) by (cases "i' = ?k") auto
      qed
      subgoal using i1 ik by simp
      done
  next
    fix a :: "8 word × 64 word × int × int" and t
    obtain fd i pl v where a: "a = (fd, i, pl, v)" by (cases a)
    assume I: "t = u ∧ (∀fd i pl v. Result a = Result (fd, i, pl, v) ⟶ unat i ≤ idx ∧
                     (∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)) ∧
               (∀e. Result a = Exn e ⟶ sc_post cs sn idx u (Result a) t)"
      and C: "¬ (case a of (found, ix, pl, var) ⇒ λs. 0 < ix) t"
    have "∀i'. 0 ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0" using I C by (auto simp: a word_gt_0)
    then have "0 < (0::nat)" using ana_scan_bound[OF mid, of 0] by simp
    then show "sc_post cs sn idx u (Result a) t" by simp
  next
    fix e :: "8 word + 8 word × 64 word × int × int" and t
    show "t = u ∧ (∀fd i pl v. Exn e = Result (fd, i, pl, v) ⟶ unat i ≤ idx ∧
                     (∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)) ∧
               (∀ea. Exn e = Exn ea ⟶ sc_post cs sn idx u (Exn e) t) ⟹ sc_post cs sn idx u (Exn e) t" by auto
  next
    show "wf (measure (λ((fd, i, pl, v), t). unat i))" by simp
  next
    show "u = u ∧ (∀fd i pl v. Result (f0, idxw, pl0, v0) = Result (fd, i, pl, v) ⟶ unat i ≤ idx ∧
                     (∀i'. unat i ≤ i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)) ∧
               (∀e. Result (f0, idxw, pl0, v0) = Exn e ⟶ sc_post cs sn idx u (Result (f0, idxw, pl0, v0)) u)"
      using iw by auto
  qed
qed

section ‹‹ms_solver_clause_bump› on the analysis state›

lemmas float_partial2[runs_to_vcg] =
  runs_to_partial_of_runs_to[OF ms_real_from_realf'_spec[THEN iffD2, OF allI]]
  runs_to_partial_of_runs_to[OF ms_realf_from_real'_spec[THEN iffD2, OF allI]]

lemma arena_clause_map [simp]: "heap_MsArena_C (heap_MsClause_C_map c f s) a = heap_MsArena_C s a"
  by (simp add: heap_MsClause_C_map_def heap_MsArena_C_def)

lemma arena_solver_map2 [simp]:
  "heap_MsArena_C (heap_MsSolver_C_map p (λ_. cla_inc_C_update g (heap_MsSolver_C s p)) s) (sar p) = heap_MsArena_C s (sar p)"
  by (simp add: arena_of_map)

lemma clause_bump_ar:
  "ms_solver_clause_bump' p r ∙ s ?⦃λres t. heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)⦄"
  unfolding cb_fold cb_body_def solver_fail'_def
  supply float_partial[runs_to_vcg] float_partial_gt[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp)?›)
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_MsArena_C u (sar p) = heap_MsArena_C s (sar p)"])
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp)?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp)?›)
  done

lemma lrn_act_ok_wf7: "wf_except_W7 c ⟹ lrn_act_ok c"
  using clause_bump_checks[OF wf7D(6)] by (simp add: lrn_act_ok_def)

lemma arep_clause_bump:
  assumes ar: "arep cs p lvp u sn tc L" and wf: "wf_except_W7 cs" and r: "r ∈ db_refs cs" and l: "c_learnt (cl cs r)"
  shows "ms_solver_clause_bump' p r ∙ u ⦃λres t. res = Result 1 ∧ arep cs p lvp t sn tc L ∧ astep u p lvp {} t ∧
           heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  let ?X = "c⦇seen := sn, stk := st, tocl := tc⦈"
  have wfc: "wf_except_W7 c" by (rule afr_wf7[OF wf fr])
  have af: "ana_frame cs c" using fr by (simp add: afr_def)
  have rl: "r ∈ set (lrn cs)" by (rule db_learnt_in_lrn[OF wf7D(6)[OF wf] r l])
  note CK = clause_bump_checks_frame[OF wf7D(6)[OF wf] af rl]
  have wfa: "arena_wf (ar ?X)" using wf7_arena[OF wfc] by simp
  have nb: "¬ cb_bad ?X r" using CK wf7_nf[OF wfc] by (simp add: cb_bad_def cl_def)
  have lo: "lrn_act_ok ?X" using lrn_act_ok_wf7[OF wfc] by (simp add: lrn_act_ok_def cl_def)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF clause_bump_ar ms_solver_clause_bump'_spec[OF rep wfa]]])
    subgoal for res t
    proof -
      assume P: "heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p) ∧
        (if cb_bad ?X r then res = Result 0 ∧ Dead t p ∧ solver_rep t p (?X⦇failed := True⦈) ∧ sstep u p {} t
         else (res = Result 1 ∧ (∃A ci. act_equiv (ar ?X) A ∧ solver_rep t p (clause_bump ?X A ci)) ∧ sstep u p {} t) ∨
              (res = Result 0 ∧ ¬ lrn_act_ok ?X ∧ Dead t p ∧ sstep u p {} t))"
      obtain A ci where r1: "res = Result 1" and e: "act_equiv (ar c) A"
        and rt: "solver_rep t p ((clause_bump c A ci)⦇seen := sn, stk := st, tocl := tc⦈)" and st1: "sstep u p {} t"
        using P nb lo by (auto simp: clause_bump_sst)
      note S = sstep_astep[OF rep ir ls st1]
      show ?thesis using S rt afr_clause_bump[OF fr e] r1 P by (auto intro!: arepI)
    qed
    done
qed

section ‹One iteration of the resolution loop (lines 103-126)›

definition an_rest :: "MsSolver_C ptr ⇒ 64 word ⇒ int ⇒ 64 word ⇒
                       (8 word, 32 word × 64 word × int × 64 word, lifted_globals) exn_monad" where
  "an_rest p ix pl path_count = do {
     (found, index, pl, var) ← try (whileLoop (λ(found, index, pl, var) s. 0 < index) (an_sbody p) (0, ix, pl, 0));
     when (found = 0 ∨ path_count = 0) (liftE (solver_fail' p) >>= throw);
     liftE (do {
        x ← guard (λs. IS_VALID(MsSolver_C) s p);
        x ← guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var)));
        conflict ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p var));
        modify (λs. heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p var) := 0)) s);
        return (conflict, index, pl, path_count - 1) })
   }"

definition an_iter :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsClause_C ptr ⇒ 64 word ⇒ int ⇒ 64 word ⇒
                       (8 word, 32 word × 64 word × int × 64 word, lifted_globals) exn_monad" where
  "an_iter p lvp clause ix pl path_count = do {
     (j, path_count) ← whileLoop (λ(j, path_count) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
                         (an_cbody p lvp clause) (if pl = - 2 then 0 else 1, path_count);
     an_rest p ix pl path_count
   }"

lemmas an_obody_fold = an_obody_def[folded an_rest_def, folded an_iter_def]

text ‹The loop state after an iteration: AI again, or the first UIP.›
definition ol_inv :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ lit list ⇒ lifted_globals ⇒
                      32 word ⇒ 64 word ⇒ int ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "ol_inv cs cr p lvp tc s0 cfw idxw pl pcw u ⟷
     (∃sn Lt. arep cs p lvp u sn tc (0 # Lt) ∧
        (0 < unat pcw ⟶ ana_inv cs cr sn (unat pcw) (unat idxw) pl cfw Lt) ∧
        (unat pcw = 0 ⟶ ana_exit cs sn (lit_neg pl # Lt))) ∧ astep s0 p lvp {} u"

lemma j0_word: "unat (if pl = - 2 then (0::64 word) else 1) = ana_j0 pl"
  by (simp add: ana_j0_def lit_undef_def)

lemma sc_postD:
  assumes "sc_post cs sn idx u r t"
  shows "unnest_exn r = Result (a, kw, pl, v) ⟹ t = u ∧ a = 1 ∧ pl = trail cs ! unat kw ∧ v = int (lit_var (trail cs ! unat kw)) ∧
           unat kw < idx ∧ sn ! lit_var (trail cs ! unat kw) ≠ 0 ∧
           (∀i'. unat kw < i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0)"
    "unnest_exn r ≠ Exn e"
  using assms by (auto simp: sc_post_def unnest_exn_def)

lemma an_rest_spec:
  assumes mid: "ana_mid cs cr sn pc idx Lt" and ar: "arep cs p lvp u sn tc (0 # Lt)"
    and iw: "unat idxw = idx" and pw: "unat pcw = pc" and st: "astep s0 p lvp {} u"
  shows "an_rest p idxw pl pcw ∙ u ⦃λr t.
     (∃cf' kw pl' pcw'. r = Result (cf', kw, pl', pcw') ∧ unat kw < idx ∧ ol_inv cs cr p lvp tc s0 cf' kw pl' pcw' t) ∨
     (r = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t)⦄"
proof -
  have b: "ana_book cs cr sn pc idx Lt" and pc0: "0 < pc" using mid by (simp_all add: ana_mid_def)
  note B = ana_bookD[OF b]
  note W = ana_preD[OF B(1)]
  have wf7: "wf_except_W7 cs" using B(1) by (simp add: ana_pre_def)
  note RD = arep_reads[OF ar wf7]
  have pw1: "unat (pcw - 1) = pc - 1" using pw pc0 by (simp add: unat_minus_one unat_gt_0[symmetric])
  have FAIL: "⋀Q. (⋀t. Dead t p ⟹ astep u p lvp {} t ⟹ Q (Result 0) t) ⟹ solver_fail' p ∙ u ⦃Q⦄"
    by (rule runs_to_weaken[OF arep_fail[OF ar]]) blast
  show ?thesis
    unfolding an_rest_def
    supply runs_to_weaken[OF an_scan[OF mid ar iw], runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for r t a kw pl v
    proof -
      have tu: "t = u" using sc_postD(1)[OF P(1) P(2)] by simp
      show ?thesis unfolding tu apply (rule FAIL) apply runs_to_vcg using astep_trans[OF st] by auto
    qed
    subgoal premises P for r t a kw pl v
    proof -
      have tu: "t = u" using sc_postD(1)[OF P(1) P(2)] by simp
      show ?thesis unfolding tu apply (rule FAIL) apply runs_to_vcg using astep_trans[OF st] by auto
    qed
    subgoal for r t a kw pl v using sc_postD(1)[of cs sn idx u r t a kw pl v] RD(1) by auto
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      have x: "lit_var (trail cs ! unat kw) < nv cs" using trail_var_lt[OF W(2)] S B(7) by simp
      show ?thesis using S RD(10)[OF x] by simp
    qed
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      have x: "lit_var (trail cs ! unat kw) < length sn" using trail_var_lt[OF W(2)] S B(7) B(2) by simp
      show ?thesis using S RD(8)[OF x] by simp
    qed
    subgoal for r t a kw pl v using sc_postD(1)[of cs sn idx u r t a kw pl v] by auto
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      let ?k = "unat kw" let ?x = "lit_var (trail cs ! unat kw)"
      have xn: "?x < nv cs" using trail_var_lt[OF W(2)] S B(7) by simp
      have xs: "?x < length sn" using xn B(2) by simp
      note SW = arep_seen_write[OF ar xs, of 0]
      note F = ana_found[OF mid conjunct1[OF S[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]]]
      have rd: "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?x) = rsn cs ! ?x"
        using RD(10)[OF xn] by simp
      have kk: "?k < idx" "sn ! lit_var (trail cs ! ?k) ≠ 0"
        "∀i'. ?k < i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0" using S by auto
      note F = ana_found[OF mid kk]
      show ?thesis
        unfolding ol_inv_def
        apply (rule conjI)
         apply (rule exI[of _ "sn[?x := 0]"], rule exI[of _ Lt])
        using S SW F(2) F(3) rd pw1 apply auto[1]
        using astep_trans[OF st SW[THEN conjunct2, THEN conjunct1]] S by simp
    qed
    subgoal for r t e using sc_postD(2) by blast
    subgoal for r t e using sc_postD(2) by blast
    subgoal for r t e using sc_postD(2) by blast
    done
qed

lemma an_iter_spec:
  assumes inv: "ana_inv cs cr sn pc idx pl cf Lt"
    and ar: "arep cs p lvp u sn tc (0 # Lt)" and cdef: "clause = cpt u (sar p) (ar cs) cf"
    and iw: "unat idxw = idx" and pw: "unat pcw = pc" and st: "astep s0 p lvp {} u"
  shows "an_iter p lvp clause idxw pl pcw ∙ u ⦃λr t.
     (∃cf' kw pl' pcw'. r = Result (cf', kw, pl', pcw') ∧ unat kw < idx ∧ ol_inv cs cr p lvp tc s0 cf' kw pl' pcw' t) ∨
     (r = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t)⦄"
proof -
  have R: "⋀jw0. unat jw0 = ana_j0 pl ⟹
     whileLoop (λ(j, path_count) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
       (an_cbody p lvp clause) (jw0, pcw) ∙ u ⦃λr t.
       (∀v. r = Result v ⟶ (case v of (j, path_count) ⇒ an_rest p idxw pl path_count) ∙ t ⦃λr t.
          (∃cf' kw pl' pcw'. r = Result (cf', kw, pl', pcw') ∧ unat kw < idx ∧ ol_inv cs cr p lvp tc s0 cf' kw pl' pcw' t) ∨
          (r = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t)⦄) ∧
       (∀e. r = Exn e ⟶ (∃cf' kw pl' pcw'. Exn e = Result (cf', kw, pl', pcw') ∧ unat kw < idx ∧ ol_inv cs cr p lvp tc s0 cf' kw pl' pcw' t) ∨
          (Exn e = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t))⦄"
  proof -
    fix jw0 :: "64 word" assume j0: "unat jw0 = ana_j0 pl"
    show "?thesis jw0"
      apply (rule runs_to_weaken[OF an_cloop[OF inv ar cdef j0 pw]])
      subgoal for r t
      proof (elim disjE exE conjE)
        fix jw pcw' sn' Lt'
        assume r: "r = Result (jw, pcw')" and mid: "ana_mid cs cr sn' (unat pcw') idx Lt'"
          and ar': "arep cs p lvp t sn' tc (0 # Lt')" and st': "astep u p lvp {} t"
        show ?thesis
          unfolding r using an_rest_spec[OF mid ar' iw refl astep_trans[OF st st'], of pl] by simp
      next
        assume "r = Exn 0" "Dead t p" "astep u p lvp {} t"
        then show ?thesis using astep_trans[OF st] by simp
      qed
      done
  qed
  show ?thesis
    unfolding an_iter_def
    apply runs_to_vcg
    subgoal using R[of 0] by (simp add: ana_j0_def lit_undef_def)
    subgoal using R[of 1] by (simp add: ana_j0_def lit_undef_def)
    done
qed

section ‹The resolution loop (lines 99-127)›

lemma an_obody_spec:
  assumes ol: "ol_inv cs cr p lvp tc s0 cfw idxw pl pcw u" and pc: "0 < unat pcw"
  shows "an_obody p lvp (cfw, idxw, pl, pcw) ∙ u ⦃λr t.
     (∃cf' kw pl' pcw'. r = Result (cf', kw, pl', pcw') ∧ unat kw < unat idxw ∧ ol_inv cs cr p lvp tc s0 cf' kw pl' pcw' t) ∨
     (r = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t)⦄"
proof -
  obtain sn Lt where ar: "arep cs p lvp u sn tc (0 # Lt)" and inv: "ana_inv cs cr sn (unat pcw) (unat idxw) pl cfw Lt"
    and st: "astep s0 p lvp {} u" using ol pc by (auto simp: ol_inv_def)
  note W = ana_preD[OF ana_invD(2)[OF inv]]
  have wf7: "wf_except_W7 cs" using ana_invD(2)[OF inv] by (simp add: ana_pre_def)
  have cdb: "cfw ∈ db_refs cs" and cnu: "cfw ≠ cref_undef" using ana_confl_db[OF inv] by simp_all
  note CL = arep_clause[OF ar wf7 cdb]
  obtain cv where cr: "clause_rep u (cpt u (sar p) (ar cs) cfw) cv" and cvl: "c_learnt cv = c_learnt (cl cs cfw)"
    using CL(1) by blast
  have lr: "(learnt_C (heap_MsClause_C u (cpt u (sar p) (ar cs) cfw)) ≠ 0) = c_learnt (cl cs cfw)"
    using clause_fields_read(1)[OF cr] cvl by simp
  have IT: "⋀t. arep cs p lvp t sn tc (0 # Lt) ⟹ astep u p lvp {} t ⟹ heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p) ⟹
     an_iter p lvp (cpt u (sar p) (ar cs) cfw) idxw pl pcw ∙ t ⦃λr t'.
       (∃cf' kw pl' pcw'. r = Result (cf', kw, pl', pcw') ∧ unat kw < unat idxw ∧ ol_inv cs cr p lvp tc s0 cf' kw pl' pcw' t') ∨
       (r = Exn 0 ∧ Dead t' p ∧ astep s0 p lvp {} t')⦄"
  proof -
    fix t assume a: "arep cs p lvp t sn tc (0 # Lt)" and st1: "astep u p lvp {} t"
      and ae: "heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)"
    have cd: "cpt u (sar p) (ar cs) cfw = cpt t (sar p) (ar cs) cfw" using ae by (simp add: cpt_def)
    show "?thesis t" by (rule an_iter_spec[OF inv a cd refl refl astep_trans[OF st st1]])
  qed
  show ?thesis
  proof (cases "c_learnt (cl cs cfw)")
    case True
    show ?thesis
      unfolding an_obody_fold prod.case
      supply CL(4)[runs_to_vcg] runs_to_weaken[OF arep_clause_bump[OF ar wf7 cdb True], runs_to_vcg]
      apply runs_to_vcg
      using cnu CL(2,3) lr True IT
      by (auto simp: cref_undef_def)
  next
    case False
    show ?thesis
      unfolding an_obody_fold prod.case
      supply CL(4)[runs_to_vcg]
      apply runs_to_vcg
      using cnu CL(2,3) lr False IT[OF ar astep_refl refl]
      by (auto simp: cref_undef_def)
  qed
qed

lemma an_oloop:
  assumes ol: "ol_inv cs cr p lvp tc s0 cfw0 idxw0 pl0 pcw0 u0"
  shows "whileLoop (λ(conflict, index, p, path_count) s. 0 < path_count) (an_obody p lvp) (cfw0, idxw0, pl0, pcw0) ∙ u0
     ⦃λr t. (∃cfw idxw pl. r = Result (cfw, idxw, pl, 0) ∧ ol_inv cs cr p lvp tc s0 cfw idxw pl 0 t) ∨
            (r = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t)⦄"
proof (rule runs_to_whileLoop_exn'[where
         I="λr t. (∀cfw idxw pl pcw. r = Result (cfw, idxw, pl, pcw) ⟶ ol_inv cs cr p lvp tc s0 cfw idxw pl pcw t) ∧
                  (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p ∧ astep s0 p lvp {} t)" and
         R="measure (λ((cfw, idxw, pl, pcw), t). unat idxw)"])
  fix a :: "32 word × 64 word × int × 64 word" and t
  obtain cfw idxw pl pcw where a: "a = (cfw, idxw, pl, pcw)" by (cases a)
  assume I: "(∀cfw idxw pl pcw. Result a = Result (cfw, idxw, pl, pcw) ⟶ ol_inv cs cr p lvp tc s0 cfw idxw pl pcw t) ∧
             (∀e. Result a = Exn e ⟶ e = 0 ∧ Dead t p ∧ astep s0 p lvp {} t)"
    and C: "(case a of (conflict, ix, p, path_count) ⇒ λs. 0 < path_count) t"
  have ol: "ol_inv cs cr p lvp tc s0 cfw idxw pl pcw t" using I by (simp add: a)
  have pc: "0 < unat pcw" using C by (simp add: a unat_gt_0)
  show "an_obody p lvp a ∙ t ⦃λr ta. ((∀cfw idxw pl pcw. r = Result (cfw, idxw, pl, pcw) ⟶ ol_inv cs cr p lvp tc s0 cfw idxw pl pcw ta) ∧
          (∀e. r = Exn e ⟶ e = 0 ∧ Dead ta p ∧ astep s0 p lvp {} ta)) ∧
          (∀b. r = Result b ⟶ ((b, ta), a, t) ∈ measure (λ((cfw, idxw, pl, pcw), t). unat idxw))⦄"
    unfolding a by (rule runs_to_weaken[OF an_obody_spec[OF ol pc]]) auto
next
  fix a :: "32 word × 64 word × int × 64 word" and t
  obtain cfw idxw pl pcw where a: "a = (cfw, idxw, pl, pcw)" by (cases a)
  assume I: "(∀cfw idxw pl pcw. Result a = Result (cfw, idxw, pl, pcw) ⟶ ol_inv cs cr p lvp tc s0 cfw idxw pl pcw t) ∧
             (∀e. Result a = Exn e ⟶ e = 0 ∧ Dead t p ∧ astep s0 p lvp {} t)"
    and C: "¬ (case a of (conflict, ix, p, path_count) ⇒ λs. 0 < path_count) t"
  show "(∃cfw idxw pl. Result a = Result (cfw, idxw, pl, 0) ∧ ol_inv cs cr p lvp tc s0 cfw idxw pl 0 t) ∨
        (Result a = Exn 0 ∧ Dead t p ∧ astep s0 p lvp {} t)"
    using I C by (auto simp: a word_gt_0)
qed (use assms in auto)

section ‹Writes after the resolution loop›

lemma arep_learned_write:
  fixes y :: "32 word"
  assumes ar: "arep cs p lvp u sn tc L" and k: "k < length L"
  defines "t ≡ heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p int k) := y)) u"
  shows "arep cs p lvp t sn tc (L[k := sint y]) ∧ astep u p lvp {} t ∧ heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  note r = irep_rep[OF ir]
  let ?c = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp) +⇩p int k)"
  have kc: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u lvp))" using int.rep_cap[OF r] k by simp
  have S: "int.rep t lvp ((map word_of_int L)[k := y]) ∧ int.blk t lvp = int.blk u lvp ∧ int.fp t lvp = int.fp u lvp"
    apply (rule int.rep_set_cell[OF r])
    using k apply simp
    apply (simp_all add: t_def)
    using int.cell_cc_neq[OF r _ kc] int.rep_cap[OF r] by (auto simp: fun_upd_apply)
  have e: "map word_of_int (L[k := sint y]) = (map word_of_int L)[k := y]" by (simp add: map_update)
  have ra: "irange (L[k := sint y])"
    using ir sint_ge[of y] sint_lt[of y] by (auto simp: irep_def irange_def dest: set_update_subset_insert[THEN subsetD])
  have ir': "irep t lvp (L[k := sint y])" using S e ra by (simp add: irep_def)
  have sp: "ptr_span ?c ⊆ int.fp u lvp" using int.rep_cell_span[OF kc] by (auto simp: int.fp_def int.span_cc)
  have fr0: "lframe (int.fp u lvp ∪ {}) u t"
    unfolding t_def by (rule lframe_mono[OF lframe_heap_w32_upd0]) (use sp in auto)
  have tyt: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" by (simp add: t_def)
  note LS = lstep_solver[OF rep ls ir fr0 _ ir' _ int_blk_not_stack[OF S[THEN conjunct1]] tyt]
  have A: "solver_rep t p (c⦇seen := sn, stk := st, tocl := tc⦈) ∧ sfp t p = sfp u p ∧ lsep t p lvp ∧ astep u p lvp {} t"
    by (rule LS) (use S in ‹simp_all add: fresh_in_def›)
  show ?thesis using A fr ir' by (auto simp: t_def intro: arepI)
qed

lemma arep_copy_toclear:
  assumes ar: "arep cs p lvp u sn tc L"
  shows "ms_vec_copy' lvp (PTR(MsIntVec_C) &(p→[''analyze_toclear_C''])) ∙ u ⦃λr t.
     (r = Result 1 ∧ arep cs p lvp t sn L L ∧ astep u p lvp {} t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  have f: "IToclear ≠ IAssigns" "IToclear ≠ ITrail" by simp_all
  have dis: "int.fp u lvp ∩ int.fp u (ivp p IToclear) = {}"
    using ls cfp_sfp[of u p "CI IToclear"] by (auto simp: lsep_def)
  have ms: "map sint (map word_of_int L :: 32 word list) = L"
    using ir by (simp add: irep_def irange_def sint_wi comp_def map_idI)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_copy'_solver[OF rep f irep_rep[OF ir] dis, unfolded ivname.simps]])
    subgoal for r t
    proof (elim disjE conjE)
      assume r: "r = Result 1" and rt: "solver_rep t p (iupd IToclear (λ_. map sint (map word_of_int L :: 32 word list)) (c⦇seen := sn, stk := st, tocl := tc⦈))"
        and st1: "sstep u p {} t"
      have eq: "iupd IToclear (λ_. map sint (map word_of_int L :: 32 word list)) (c⦇seen := sn, stk := st, tocl := tc⦈) =
                c⦇seen := sn, stk := st, tocl := L⦈" by (simp only: iupd.simps ms) simp
      have rt': "solver_rep t p (c⦇seen := sn, stk := st, tocl := L⦈)" using rt[unfolded eq] .
      note S = sstep_astep[OF rep ir ls st1]
      show ?thesis using r rt' S fr by (auto intro: arepI)
    qed simp
    done
qed

lemma arep_ctr_write:
  assumes ar: "arep cs p lvp u sn tc L"
    and ae: "addr_eq x (heap_MsSolver_C u p)"
    and sc: "⋀c'. scalars_fields (heap_MsSolver_C u p) (heap_MsReal_C u (spe p)) c' ⟹
               scalars_fields x (heap_MsReal_C u (spe p)) (c'⦇ctr := (ctr c')⦇max_literals := max_literals_C x, tot_literals := tot_literals_C x⦈⦈)"
  shows "arep cs p lvp (heap_MsSolver_C_map p (λ_. x) u) sn tc L ∧ astep u p lvp {} (heap_MsSolver_C_map p (λ_. x) u)"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  let ?t = "heap_MsSolver_C_map p (λ_. x) u"
  let ?c' = "c⦇ctr := (ctr c)⦇max_literals := max_literals_C x, tot_literals := tot_literals_C x⦈⦈"
  have fr': "afr cs ?c'" using fr by (auto simp: afr_def ana_frame_def)
  have e: "?c'⦇seen := sn, stk := st, tocl := tc⦈ =
           (c⦇seen := sn, stk := st, tocl := tc⦈)⦇ctr := (ctr (c⦇seen := sn, stk := st, tocl := tc⦈))⦇max_literals := max_literals_C x, tot_literals := tot_literals_C x⦈⦈"
    by simp
  have r: "solver_rep ?t p (?c'⦇seen := sn, stk := st, tocl := tc⦈) ∧ sfp ?t p = sfp u p"
    unfolding e
    by (rule solver_rep_scalar_write[OF rep ae sc[OF solver_rep_scalars_heap[OF rep]]])
       (use solver_rep_nv[OF rep] in simp_all)
  have st1: "sstep u p {} ?t" using sstep_scalar_write[OF ae r[THEN conjunct2]] .
  note S = sstep_astep[OF rep ir ls st1]
  show ?thesis using S r fr' by (auto intro: arepI)
qed

lemma ctr_write_cases:
  "addr_eq (max_literals_C_update g y) y"
  "scalars_fields y pe c' ⟹ scalars_fields (max_literals_C_update g y) pe
     (c'⦇ctr := (ctr c')⦇max_literals := max_literals_C (max_literals_C_update g y), tot_literals := tot_literals_C (max_literals_C_update g y)⦈⦈)"
  "addr_eq (tot_literals_C_update g y) y"
  "scalars_fields y pe c' ⟹ scalars_fields (tot_literals_C_update g y) pe
     (c'⦇ctr := (ctr c')⦇max_literals := max_literals_C (tot_literals_C_update g y), tot_literals := tot_literals_C (tot_literals_C_update g y)⦈⦈)"
  by (simp_all add: addr_eq_def scalars_fields_def)

lemma arep_size_write:
  assumes ar: "arep cs p lvp u sn tc L" and k: "unat kw ≤ length L"
  defines "t ≡ heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kw) (h lvp))) u"
  shows "arep cs p lvp t sn tc (take (unat kw) L) ∧ astep u p lvp {} t ∧ heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  note r = irep_rep[OF ir]
  have S: "int.rep t lvp (take (unat kw) (map word_of_int L)) ∧ int.blk t lvp = int.blk u lvp ∧ int.fp t lvp = int.fp u lvp"
    by (rule int.rep_truncate[OF r]) (use k in ‹simp_all add: t_def›)
  have ir': "irep t lvp (take (unat kw) L)"
    using S ir by (auto simp: irep_def take_map irange_def dest: in_set_takeD)
  have fr0: "lframe (int.fp u lvp ∪ {}) u t"
    unfolding t_def by (rule lframe_mono[OF lframe_heap_MsIntVec_C_upd0]) (auto simp: int.fp_def)
  have tyt: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" by (simp add: t_def)
  note LS = lstep_solver[OF rep ls ir fr0 _ ir' _ int_blk_not_stack[OF S[THEN conjunct1]] tyt]
  have A: "solver_rep t p (c⦇seen := sn, stk := st, tocl := tc⦈) ∧ sfp t p = sfp u p ∧ lsep t p lvp ∧ astep u p lvp {} t"
    by (rule LS) (use S in ‹simp_all add: fresh_in_def›)
  have "heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)"
  proof (rule heap_MsArena_C_lframe[OF fr0])
    have "ptr_span (sar p) ⊆ sfp u p" using span_sfp[of p u] fspan_sub[of p CAr] by auto
    then show "ptr_span (sar p) ∩ (int.fp u lvp ∪ {}) = {}" using ls by (auto simp: lsep_def)
  qed
  then show ?thesis using A fr ir' by (auto intro: arepI)
qed

lemma arep_clear:
  assumes ar: "arep cs p lvp u sn tc L" and wf: "wf_except_W7 cs" and len: "length sn = nv cs"
    and vl: "∀l∈set tc. 0 ≤ l ∧ lit_var l < nv cs"
  shows "whileLoop (λj s. j < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''analyze_toclear_C'']))))
           (lr_rbody p) 0 ∙ u ⦃λr t. (∃j. r = Result j) ∧ arep cs p lvp t (clear_marks tc sn) tc L ∧ astep u p lvp {} t⦄"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  note R = afr_reads[OF fr]
  have wfc: "wf_except_W7 c" by (rule afr_wf7[OF wf fr])
  show ?thesis
    apply (rule runs_to_weaken[OF lr_restore[OF rep wf7_nf[OF wfc] wf7_nv[OF wfc]]])
    using len vl R apply simp_all
    using sstep_astep[OF rep ir ls] fr by (auto intro: arepI)
qed

section ‹Backjump level (lines 174-190)›

lemma ptr_span_bj: "ptr_span (PTR_COERCE(32 signed word → 32 word) bj) = ptr_span bj"
  by simp

lemma arep_bj_write:
  fixes y :: "32 word"
  assumes ar: "arep cs p lvp u sn tc L" and xs: "xsep u p lvp (ptr_span bj)"
  defines "t ≡ heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) bj := y)) u"
  shows "arep cs p lvp t sn tc L ∧ astep u p lvp (ptr_span bj) t ∧ heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj) = y"
proof -
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)"
    and ir: "irep u lvp L" and ls: "lsep u p lvp" using ar by (rule arepE)
  have fr0: "lframe (ptr_span bj) u t"
    unfolding t_def using lframe_heap_w32_upd0[where v="PTR_COERCE(32 signed word → 32 word) bj" and s=u] by simp
  have d: "ptr_span bj ∩ sfp u p = {}" "ptr_span bj ∩ int.fp u lvp = {}" using xs by (auto simp: xsep_def afp_def)
  note R = solver_rep_frame[OF rep fr0 d(1)]
  note I = irep_frame[OF ir fr0 d(2)]
  have ty: "∀x∈int.fp u lvp. heap_typing t x = heap_typing u x" using lframe_typing_out[OF fr0] d(2) by blast
  have "int.fp t lvp ∩ stack_free (heap_typing t) = {}"
  proof -
    have "x ∉ stack_free (heap_typing t)" if x: "x ∈ int.fp t lvp" for x
    proof
      assume "x ∈ stack_free (heap_typing t)"
      then have "x ∈ stack_free (heap_typing u)" using stack_free_pt[of x "heap_typing t" "heap_typing u"] ty x I by simp
      then show False using ls x I by (auto simp: lsep_def)
    qed
    then show ?thesis by blast
  qed
  then have ls': "lsep t p lvp" using ls R I by (simp add: lsep_def)
  have tyl: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" using ty by (auto simp: int.fp_def)
  have lk: "lvok t p lvp" using I ls' by (auto simp: lvok_def)
  have "astep u p lvp (ptr_span bj) t"
    by (rule astepI[OF fr0 _ _ _ tyl, where B="{}"]) (use R I lk in ‹auto simp: afp_def sfresh_def›)
  then show ?thesis using R I ls' fr by (auto simp: t_def intro: arepI)
qed

lemma lc_lit:
  assumes lc: "lc_ok cs Kc" and k: "k < length Kc"
  shows "0 ≤ Kc ! k" "lit_var (Kc ! k) < nv cs" "Kc ! k < 2147483648" "Kc ! k div 2 = int (lit_var (Kc ! k))"
proof -
  note C = lc_okD[OF lc]
  have f: "false_lit cs (Kc ! k)" using lc_ok_false[OF lc] k by simp
  show "0 ≤ Kc ! k" "lit_var (Kc ! k) < nv cs" using false_valid[OF wf7D(2)[OF C(1)] f] by simp_all
  then show "Kc ! k < 2147483648" "Kc ! k div 2 = int (lit_var (Kc ! k))"
    using valid_lit_small[OF _ _ wf7_nv[OF C(1)]] lit_div2 by blast+
qed

lemma an_bjloop:
  assumes lc: "lc_ok cs Kc" and l2: "2 ≤ length Kc" and ar: "arep cs p lvp u sn tc Kc"
  shows "whileLoop (λ(i, max_i) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) (an_bjbody p lvp) (2, 1) ∙ u
     ⦃λr t. t = u ∧ (∃iw mw. r = Result (iw, mw) ∧ bj_inv cs Kc (length Kc) (unat mw))⦄"
proof -
  note C = lc_okD[OF lc]
  have wf7: "wf_except_W7 cs" by (rule C(1))
  obtain c st where fr: "afr cs c" and rep: "solver_rep u p (c⦇seen := sn, stk := st, tocl := tc⦈)" using ar by (rule arepE)
  note RD = arep_reads[OF ar wf7]
  have AV: "⋀Q k. k < length Kc ⟹ Q (Result (Kc ! k div 2)) u ⟹ analysis_var' p (Kc ! k) ∙ u ⦃Q⦄"
    by (rule analysis_var_vcg[OF rep]) (use wf7_nf[OF wf7] lc_lit[OF lc] afr_reads[OF fr] in simp_all)
  have kn: "length Kc ≤ nv cs"
  proof -
    have "length Kc = card (set (map lit_var Kc))" using distinct_card[OF C(8)] by simp
    also have "… ≤ card {..<nv cs}" by (rule card_mono) (use lc_lit(2)[OF lc] in ‹auto simp: in_set_conv_nth›)
    finally show ?thesis by simp
  qed
  have kb: "length Kc < 2^63" using kn wf7_nv[OF wf7] by simp
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where
         I="λr t. t = u ∧ (∀iw mw. r = Result (iw, mw) ⟶ bj_inv cs Kc (unat iw) (unat mw)) ∧ (∀e. r = Exn e ⟶ False)" and
         R="measure (λ((iw, mw), t). length Kc - unat iw)"])
    fix a :: "64 word × 64 word" and t
    obtain iw mw where a: "a = (iw, mw)" by (cases a)
    assume I: "t = u ∧ (∀iw mw. Result a = Result (iw, mw) ⟶ bj_inv cs Kc (unat iw) (unat mw)) ∧ (∀e. Result a = Exn e ⟶ False)"
      and Cd: "(case a of (i, max_i) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
    have tu: "t = u" and bi: "bj_inv cs Kc (unat iw) (unat mw)" using I by (auto simp: a)
    have il: "unat iw < length Kc" using Cd RD(7) tu by (simp add: a word_less_nat_alt)
    have ml: "unat mw < length Kc" using bi il by (simp add: bj_inv_def)
    note Li = lc_lit[OF lc il] and Lm = lc_lit[OF lc ml]
    have i1: "unat (iw + 1) = Suc (unat iw)" using unat_inc64[of iw] il kb by simp
    note BS = bj_step[OF lc bi il]
    show "an_bjbody p lvp a ∙ t ⦃λr ta. (ta = u ∧ (∀iw mw. r = Result (iw, mw) ⟶ bj_inv cs Kc (unat iw) (unat mw)) ∧
            (∀e. r = Exn e ⟶ False)) ∧ (∀b. r = Result b ⟶ ((b, ta), a, t) ∈ measure (λ((iw, mw), t). length Kc - unat iw))⦄"
      unfolding an_bjbody_def a prod.case tu
      supply AV[OF il, runs_to_vcg] AV[OF ml, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: uint_nat conjunct2[OF RD(13)[OF il]])
      subgoal by (rule conjunct1[OF RD(13)[OF il]])
      apply runs_to_vcg
      subgoal using Li(1) by simp
      subgoal unfolding uint_nat by (rule conjunct1[OF RD(13)[OF ml]])
      apply (simp only: uint_nat conjunct2[OF RD(13)[OF ml]])
      apply runs_to_vcg
      apply (simp_all only: Li(4) Lm(4))
      subgoal using Lm(1) by simp
      subgoal using RD(1) .
      subgoal using RD(9)[OF Li(2)] by simp
      subgoal using RD(9)[OF Lm(2)] by simp
      apply (simp_all only: conjunct2[OF RD(9)[OF Li(2)]] conjunct2[OF RD(9)[OF Lm(2)]])
      using BS i1 il by (auto simp: unat_of_nat_eq)
  next
    fix a :: "64 word × 64 word" and t
    obtain iw mw where a: "a = (iw, mw)" by (cases a)
    assume I: "t = u ∧ (∀iw mw. Result a = Result (iw, mw) ⟶ bj_inv cs Kc (unat iw) (unat mw)) ∧ (∀e. Result a = Exn e ⟶ False)"
      and Cd: "¬ (case a of (i, max_i) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lvp)) t"
    have tu: "t = u" and bi: "bj_inv cs Kc (unat iw) (unat mw)" using I by (auto simp: a)
    have "unat iw = length Kc" using Cd RD(7) tu bi by (auto simp: a word_less_nat_alt bj_inv_def)
    then show "t = u ∧ (∃iw mw. Result a = Result (iw, mw) ∧ bj_inv cs Kc (length Kc) (unat mw))" using tu bi a by auto
  qed (use bj_init[OF l2] in auto)
qed

lemma w32_upd_read': "heap_w32_update (λa. a(q := a q')) s = heap_w32_update (λh. h(q := heap_w32 s q')) s"
  by (simp cong: lifted_globals.fold_congs)

text ‹Unit learned clause (line 175): ‹*backjump = 0›.  The case ‹|K| ≥ 2›
  (max-level search ‹an_bjloop› followed by the swap of lines 186-189) is
  still open at the level of the whole ‹an_bjset›.›
lemma an_bjset_unit:
  assumes lc: "lc_ok cs Kc" and ar: "arep cs p lvp u sn tc Kc" and xs: "xsep u p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) bj)" and one: "length Kc = 1"
  shows "an_bjset p lvp bj ∙ u ⦃λr t. r = Result () ∧ (∃Kc' bjl. learn_ok cs Kc' bjl ∧ arep cs p lvp t sn tc Kc' ∧
            sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl) ∧ astep u p lvp (ptr_span bj) t⦄"
proof -
  note C = lc_okD[OF lc]
  note RD = arep_reads[OF ar C(1)]
  have sz: "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) = 1" using RD(7) one by (simp add: unat_eq_1)
  note BW = arep_bj_write[OF ar xs, of 0]
  show ?thesis
    unfolding an_bjset_def
    apply runs_to_vcg
    using sz bv BW bj_unit[OF lc one] by auto
qed

end
