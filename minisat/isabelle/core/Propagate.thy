(* Layer 3 (continued): C-level specification of ms_solver_propagate
   (c/minisat_bcp.c) over the AutoCorres2 abstraction, connected to the pure
   loop invariants and step theorems of BCP_Steps.thy (PO, PI and the step theorems), and
   the hypothesis inp_prop_ok of Input_Steps.thy. *)
theory Propagate
  imports BCP Assign2 Solver_Arena_Ops "../theories/Input_Steps"
begin

section ‹The function body as named pieces›

text ‹The search for a new watch (lines 193-210) as a ‹try› block.›
definition pg_kloop :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsLit_C ⇒ 32 signed word ptr ⇒ MsClause_C ptr ⇒
    int ⇒ MsWatcher_C ⇒ MsLbool_C ptr ⇒ (8 word option, 8 word, lifted_globals) spec_monad" where
  "pg_kloop p lsts lp literals clause flit watcher vp ≡
   try (do {
     (k, moved) ← whileLoop (λ(k, moved) s. k < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)))
       (λ(k, moved). do {
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)));
          x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k))));
          ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
          ret'_Bool'1 ← liftE (ms_solver_value' p ret'struct_MsLit_C'1 vp);
          when (ret'_Bool'1 = 0) (do { ret ← liftE (solver_fail' p); throw (Inl ret) });
          guard (λs. IS_VALID(MsLbool_C) s vp);
          a ← gets (λs. heap_MsLbool_C s vp);
          ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 1));
          moved ← condition (λs. ret'_Bool'1 = 0)
            (do {
               guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)));
               modify (heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) :=
                          a (PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k)))));
               modify (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p uint k) :=
                          UCAST(32 signed → 32) (word_of_int flit))));
               guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)));
               index ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1))) XOR 1);
               ret ← liftE (do {
                  guard (λs. ¬ index < 0 ⟶ IS_VALID(MsSolver_C) s p);
                  gets (λs. if index < 0 ∨ MsWatchListVec_C.size_C (watches_C (heap_MsSolver_C s p))
                                             ≤ SCAST(32 signed → 64) (word_of_int index) then (1::int) else 0) });
               ret ← return (if ret ≠ 0 then ret else if index = lit_of lp then 1 else 0);
               ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                  (do {
                     guard (λs. IS_VALID(MsWatchList_C) s (lsts +⇩p index));
                     ret'_Bool'1 ← ms_watcher_vec_push' (PTR(MsWatcherVec_C) &(lsts +⇩p index→[''entries_C''])) watcher;
                     return (if ret'_Bool'1 = 0 then 1 else 0) }));
               unless (ret = 0) (do { ret ← liftE (solver_fail' p); throw (Inl ret) });
               throw (Inr 1) })
            (return moved);
          liftE (do { (k, moved) ← return (k + 1, moved); guard (λs. IS_VALID(MsClause_C) s clause); return (k, moved) })
       }) (2 :: 64 word, 0 :: 8 word);
     return moved })"

text ‹The conflict branch (lines 213-215).›
definition pg_ctail :: "MsSolver_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ 32 word ⇒ 64 word ⇒ 64 word ⇒
    (8 word option, 32 word × 64 word × 64 word, lifted_globals) spec_monad" where
  "pg_ctail p entries end cr i j ≡ liftE (do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. qhead_C_update (λr. MsIntVec_C.size_C (trail_C (heap_MsSolver_C s p)))
                   (heap_MsSolver_C s p)) s);
     (i, j) ← whileLoop (λ(i, j) s. i < end)
        (λ(i, j). do {
           x ← guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
           guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint i));
           modify (λs. heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. heap_MsWatcher_C s (entries +⇩p uint i)) s);
           return (i + 1, j + 1) }) (i, j);
     return (cr, i, j) })"

text ‹After the swap and the ‹first›-is-true test (lines 192-218).›
definition pg_after :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ MsLit_C ⇒ 32 word ⇒
    64 word ⇒ 64 word ⇒ 32 word ⇒ 32 signed word ptr ⇒ MsClause_C ptr ⇒ int ⇒ MsLit_C ⇒ MsWatcher_C ⇒ MsLbool_C ptr ⇒
    (8 word option, 32 word × 64 word × 64 word, lifted_globals) spec_monad" where
  "pg_after p lsts entries end lp cfl i j cr literals clause flit first watcher vp ≡ do {
     j ← return j;
     moved ← pg_kloop p lsts lp literals clause flit watcher vp;
     condition (λs. moved ≠ 0) (return (cfl, i, j))
       (do {
          guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
          modify (heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. watcher));
          j ← return (j + 1);
          ret'_Bool'1 ← liftE (ms_solver_value' p first vp);
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          guard (λs. IS_VALID(MsLbool_C) s vp);
          a ← gets (λs. heap_MsLbool_C s vp);
          ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 1));
          condition (λs. ret'_Bool'1 ≠ 0)
            (pg_ctail p entries end cr i j)
            (do {
               ret'_Bool'1 ← liftE (ms_solver_unchecked_enqueue' p first cr);
               when (ret'_Bool'1 = 0) (throw 0);
               return (cfl, i, j) }) }) }"

text ‹One iteration of the inner loop inside the scope of the local ‹value›.›
definition pg_body :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ MsLit_C ⇒ 32 word ⇒
    64 word ⇒ 64 word ⇒ MsLit_C ⇒ MsLbool_C ptr ⇒ (8 word option, 32 word × 64 word × 64 word, lifted_globals) spec_monad" where
  "pg_body p lsts entries end lp cfl i j blocker vp ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_value' p blocker vp);
     when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
     a ← gets (λs. heap_MsLbool_C s vp);
     ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
     condition (λs. ret'_Bool'1 ≠ 0)
       (do {
          guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
          modify (λs. heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. heap_MsWatcher_C s (entries +⇩p uint i)) s);
          return (cfl, i + 1, j + 1) })
       (do {
          (i, j) ← return (i, j);
          cr ← gets (λs. MsWatcher_C.reference_C (heap_MsWatcher_C s (entries +⇩p uint i)));
          clause ← gets_the (ms_arena_get' (sar p) cr);
          ret ← liftE (do {
             guard (λs. clause ≠ NULL ⟶ IS_VALID(MsClause_C) s clause);
             gets (λs. if clause = NULL ∨ MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)) < 2
                       then (1::int) else 0) });
          unless (ret = 0) (liftE (solver_fail' p) >>= throw);
          ret'struct_MsLit_C'1 ← return (ms_lit_neg' lp);
          guard (λs. IS_VALID(MsClause_C) s clause);
          flit ← return (lit_of ret'struct_MsLit_C'1);
          literals ← gets (λs. MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)));
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) literals));
          liftE (condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) literals) = word_of_int flit)
             (do {
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)));
                modify (heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) literals :=
                          a (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)))));
                modify (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1) :=
                          UCAST(32 signed → 32) (word_of_int flit)))) })
             skip);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)));
          condition (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (literals +⇩p 1)) ≠ word_of_int flit)
            (liftE (solver_fail' p) >>= throw) skip;
          i ← return (i + 1);
          x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) literals)));
          first ← return (ms_lit_from_int' x);
          watcher ← return (MsWatcher_C cr first);
          ret'_Bool'1 ← liftE (ms_solver_value' p first vp);
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          ret ← liftE (condition (λs. x_C first ≠ x_C blocker)
             (do {
                a ← gets (λs. heap_MsLbool_C s vp);
                ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
                return (if ret'_Bool'1 ≠ 0 then (1::int) else 0) })
             (return 0));
          condition (λs. ret ≠ 0)
            (do {
               guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint j));
               modify (heap_MsWatcher_C_map (entries +⇩p uint j) (λ_. watcher));
               return (cfl, i, j + 1) })
            (pg_after p lsts entries end lp cfl i j cr literals clause flit first watcher vp) }) }"

text ‹The inner loop body (lines 172-218).›
definition pg_iter :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ 64 word ⇒ MsLit_C ⇒
    32 word × 64 word × 64 word ⇒ (8 word option, 32 word × 64 word × 64 word, lifted_globals) spec_monad" where
  "pg_iter p lsts entries end lp ≡ λ(cfl, i, j). do {
     guard (λs. IS_VALID(MsWatcher_C) s (entries +⇩p uint i));
     blocker ← gets (λs. blocker_C (heap_MsWatcher_C s (entries +⇩p uint i)));
     heap_MsLbool_C.guard_with_fresh_stack_ptr 1 (λt. UNIV) (λvp. pg_body p lsts entries end lp cfl i j blocker vp) }"

text ‹The outer loop body (lines 165-219).›
definition pg_obody :: "MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ 32 word × 64 word ⇒
    (8 word option, 32 word × 64 word, lifted_globals) spec_monad" where
  "pg_obody p lsts ≡ λ(cfl, num_props). do {
     liftE (do {
        guard (λs. IS_VALID(MsSolver_C) s p);
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                     (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint (qhead_C (heap_MsSolver_C s p))))) });
     x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                     (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s p)) +⇩p uint (qhead_C (heap_MsSolver_C s p))))));
     lp ← return (ms_lit_from_int' x);
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. qhead_C_update (λa. a + 1) (heap_MsSolver_C s p)) s);
     ret ← gets (λs. lit_of lp < 0 ∨ MsWatchListVec_C.size_C (watches_C (heap_MsSolver_C s p)) ≤ SCAST(32 signed → 64) (x_C lp));
     unless (¬ ret ∨ False) (liftE (solver_fail' p) >>= throw);
     guard (λs. IS_VALID(MsWatchList_C) s (lsts +⇩p lit_of lp));
     list ← return (lsts +⇩p lit_of lp);
     entries ← gets (λs. MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C s list)));
     end ← gets (λs. MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C s list)));
     (cfl, i, j) ← whileLoop (λ(cfl, i, j) s. i < end) (pg_iter p lsts entries end lp) (cfl, 0, 0);
     liftE (do {
        guard (λs. IS_VALID(MsWatchList_C) s list);
        modify (λs. heap_MsWatchList_C_map list (λ_. entries_C_update (MsWatcherVec_C.size_C_update (λa. j))
                      (heap_MsWatchList_C s list)) s);
        (cfl, num_props) ← return (cfl, num_props + 1);
        guard (λs. IS_VALID(MsSolver_C) s p);
        return (cfl, num_props) }) }"

text ‹The counters and the result (lines 221-226).›
definition pg_fin :: "MsSolver_C ptr ⇒ 32 word ptr ⇒ 32 word ⇒ 64 word ⇒ (8 word option, 8 word, lifted_globals) spec_monad" where
  "pg_fin p cf cfl num_props ≡ do {
     ret ← liftE (condition (λs. 0x7FFFFFFFFFFFFFFF < num_props) (return (1::int))
        (do {
           x ← guard (λs. 0 ≤ sint num_props);
           x ← guard (λs. sint num_props ≤ 18446744073709551615);
           guard (λs. IS_VALID(MsSolver_C) s p);
           gets (λs. if sint (simpDB_props_C (heap_MsSolver_C s p)) < sint num_props - (LONG_MAX + 1) then 1 else 0) }));
     unless (ret = 0) (liftE (solver_fail' p) >>= throw);
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. propagations_C_update (λa. a + num_props) (heap_MsSolver_C s p)) s);
     liftE (do {
        guard (λs. - LONG_MAX - 1 ≤ sint (simpDB_props_C (heap_MsSolver_C s p)) - sint num_props);
        guard (λs. sint (simpDB_props_C (heap_MsSolver_C s p)) - sint num_props ≤ LONG_MAX) });
     modify (λs. heap_MsSolver_C_map p (λ_. simpDB_props_C_update (λa. a - UCAST(64 → 64 signed) num_props)
                   (heap_MsSolver_C s p)) s);
     guard (λs. IS_VALID(32 word) s cf);
     modify (heap_w32_update (λh. h(cf := cfl)));
     throw 1 }"

lemma pg_fold: "ms_solver_propagate' p cf = do {
     ret'_Bool'1 ← ms_solver_clean_all_watches' p;
     condition (λs. ret'_Bool'1 = 0) (return 0)
       (do {
          guard (λs. IS_VALID(MsSolver_C) s p);
          lsts ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s p)));
          finally (do {
             (cfl, num_props) ← whileLoop (λ(cfl, num_props) s.
                  qhead_C (heap_MsSolver_C s p) < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s p)))
                (pg_obody p lsts) (0xFFFFFFFF, 0);
             pg_fin p cf cfl num_props }) }) }"
  unfolding ms_solver_propagate'_def pg_fin_def pg_obody_def pg_iter_def pg_body_def pg_after_def pg_ctail_def pg_kloop_def
  by (simp only: bind_assoc)


section ‹Writing one literal of a clause›

lemma arena_rep_lit_write:
  assumes rep: "arena_rep s a A" and j: "j < length (a_slots A)" and k: "k < length (c_lits (s_cl (a_slots A ! j)))"
    and v: "- 2147483648 ≤ v" "v ≤ 2147483647"
  defines "q ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (clause_of (acell s a j)))) +⇩p int k)"
  defines "t ≡ heap_w32_update (λh. h(q := word_of_int v)) s"
  defines "S' ≡ (a_slots A ! j)⦇s_cl := (s_cl (a_slots A ! j))⦇c_lits := (c_lits (s_cl (a_slots A ! j)))[k := v]⦈⦈"
  shows "IS_VALID(32 word) s q ∧ ptr_span q ⊆ arena_fp s a ∧ lframe (ptr_span q) s t ∧
         arena_rep t a (A⦇a_slots := (a_slots A)[j := S']⦈) ∧ arena_fp t a = arena_fp s a"
proof -
  let ?c = "clause_of (acell s a j)" let ?lv = "lits_of ?c" let ?L = "c_lits (s_cl (a_slots A ! j))"
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have sr: "slot_rep s (acell s a j) (a_slots A ! j)" by (rule arena_rep_slot[OF rep j])
  have cr: "clause_rep s ?c (s_cl (a_slots A ! j))" using sr by (simp add: slot_rep_def)
  have ir: "int.rep s ?lv (map word_of_int ?L)" by (rule clause_rep_lits[OF cr])
  have kc: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s ?lv))" using int.rep_cap[OF ir] k by simp
  have cv: "IS_VALID(32 word) s q" using int.rep_cell_valid[OF ir kc] by (simp add: q_def)
  have qs: "ptr_span q ⊆ lblk s a j" using int.rep_cell_span[OF kc] by (simp add: q_def lblk_def)
  have qfp: "ptr_span q ⊆ arena_fp s a" using qs lblk_sub_fp[of j s a] arena_rep_count[OF rep] j by auto
  have fr: "lframe (ptr_span q) s t" unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have da: "ptr_span q ∩ alloc.fp s a = {}" using qs rep j by (auto simp: arena_rep_def)
  note ar = alloc.rep_frame[OF cs fr da]
  have sa: "ptr_span a ∩ ptr_span q = {}" using da by (auto simp: alloc.fp_def)
  have h: "heap_MsArena_C t a = heap_MsArena_C s a" by (rule heap_MsArena_C_lframe[OF fr sa])
  have cellj: "ptr_span (acell s a j) ⊆ alloc.fp s a"
    using arena_cell_span[of j s a] cap j by (auto simp: alloc.fp_def)
  have sl: "slot_rep t (acell s a i) ((a_slots A)[j := S'] ! i) ∧ lblk t a i = lblk s a i"
    if i: "i < length (a_slots A)" for i
  proof (cases "i = j")
    case False
    have celli: "ptr_span (acell s a i) ⊆ alloc.fp s a"
      using arena_cell_span[of i s a] cap i by (auto simp: alloc.fp_def)
    have "lblk s a j ∩ lblk s a i = {}" using rep i j False by (auto simp: arena_rep_def)
    then have "ptr_span q ∩ (ptr_span (acell s a i) ∪ int.blk s (lits_of (clause_of (acell s a i)))) = {}"
      using qs celli da by (auto simp: lblk_def)
    note r = slot_rep_frame[OF arena_rep_slot[OF rep i] fr this]
    then show ?thesis using h False by (simp add: lblk_def)
  next
    case True
    have hv: "heap_MsIntVec_C t = heap_MsIntVec_C s" by (simp add: t_def)
    have bk: "int.blk t ?lv = int.blk s ?lv" by (simp add: int.blk_def hv)
    have nr: "int.rep t ?lv ((map word_of_int ?L)[k := word_of_int v])"
      apply (rule int.rep_set_cell[OF ir, THEN conjunct1])
      using k int.cell_cc_neq[OF ir, of _ k] int.rep_cap[OF ir]
      by (auto simp: t_def q_def fun_upd_apply)
    have nr': "int.rep t ?lv (map word_of_int (?L[k := v]))" using nr by (simp add: map_update)
    have lo: "lits_ok (?L[k := v])"
      using cr v by (auto simp: clause_rep_def lits_ok_def dest: set_update_subset_insert[THEN subsetD])
    have cspan: "ptr_span ?c ∩ ptr_span q = {}" using alloc_clause_span[of "acell s a j"] cellj da by blast
    have hc: "heap_MsClause_C t ?c = heap_MsClause_C s ?c" by (rule heap_MsClause_C_lframe[OF fr cspan])
    have aspan: "ptr_span (acell s a j) ∩ ptr_span q = {}" using cellj da by blast
    have ha: "heap_MsAllocation_C t (acell s a j) = heap_MsAllocation_C s (acell s a j)"
      by (rule heap_MsAllocation_C_lframe[OF fr aspan])
    have vt: "IS_VALID(MsClause_C) t ?c" using clause_rep_valid[OF cr] by (simp add: t_def)
    have crt: "clause_rep t ?c (s_cl S')"
      using cr nr' lo hc bk vt by (simp add: clause_rep_def S'_def clause_fields_def)
    have "slot_rep t (acell s a j) S'"
      using crt sr ha by (simp add: slot_rep_def S'_def slot_fields_def)
    then show ?thesis using True j h bk by (simp add: lblk_def)
  qed
  have "arena_rep t a (A⦇a_slots := (a_slots A)[j := S']⦈)"
    unfolding arena_rep_def using ar rep sl h by (auto simp: arena_rep_def)
  moreover have "arena_fp t a = arena_fp s a"
    using ar sl h arena_rep_count[OF rep] by (auto simp: arena_fp_def)
  ultimately show ?thesis using cv qfp fr by simp
qed


lemma solver_rep_lit_write:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf (ar cs)" and r: "r ∈ arefs (ar cs)"
    and k: "k < length (clits cs r)" and v: "- 2147483648 ≤ v" "v ≤ 2147483647"
  defines "q ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (cpt s (sar p) (ar cs) r))) +⇩p int k)"
  defines "t ≡ heap_w32_update (λh. h(q := word_of_int v)) s"
  shows "IS_VALID(32 word) s q ∧ solver_rep t p (set_lits cs r ((clits cs r)[k := v])) ∧ sstep s p {} t ∧
         heap_MsWatcherVec_C t = heap_MsWatcherVec_C s ∧ wdata t (swl p) = wdata s (swl p) ∧
         heap_MsIntVec_C t = heap_MsIntVec_C s ∧ heap_MsAllocation_C'ptr t = heap_MsAllocation_C'ptr s ∧
         heap_typing t = heap_typing s ∧ ptr_span q ⊆ sfp s p"
proof -
  let ?j = "aidx (ar cs) r"
  have j: "?j < length (a_slots (ar cs))" by (rule aidx_props(1)[OF aw r])
  have kk: "k < length (c_lits (s_cl (a_slots (ar cs) ! ?j)))" using k by (simp add: clits_def cl_def aclause_def)
  note AR = arena_rep_lit_write[OF solver_rep_arena[OF rep] j kk v]
  have qe: "q = PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of (clause_of (acell s (sar p) ?j)))) +⇩p int k)"
    by (simp add: q_def cpt_def)
  let ?S' = "(a_slots (ar cs) ! ?j)⦇s_cl := (s_cl (a_slots (ar cs) ! ?j))⦇c_lits := (c_lits (s_cl (a_slots (ar cs) ! ?j)))[k := v]⦈⦈"
  have cv: "IS_VALID(32 word) s q" and qf: "ptr_span q ⊆ arena_fp s (sar p)" and fr: "lframe (ptr_span q) s t"
    and na: "arena_rep t (sar p) ((ar cs)⦇a_slots := (a_slots (ar cs))[?j := ?S']⦈)"
    and nf: "arena_fp t (sar p) = arena_fp s (sar p)"
    using AR unfolding qe[symmetric] t_def by simp_all
  have ae: "(ar cs)⦇a_slots := (a_slots (ar cs))[?j := ?S']⦈ =
            aupd (ar cs) r (λs. s⦇s_cl := (s_cl s)⦇c_lits := (clits cs r)[k := v]⦈⦈)"
    by (simp add: aupd_def clits_def cl_def aclause_def)
  have ded: "sded p s t" by (rule sdedI) (simp add: t_def)
  have R: "solver_rep t p (cs⦇ar := aupd (ar cs) r (λs. s⦇s_cl := (s_cl s)⦇c_lits := (clits cs r)[k := v]⦈⦈)⦈) ∧
           sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena'[OF rep fr _ _ _ na[unfolded ae] _ ded, where B="{}" and X="{}"])
       (use qf nf in auto)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr _ _ , where B="{}"]) (use qf solver_arena_fp_sfp[of s p] R in ‹auto simp: sfresh_def›)
  show ?thesis using cv R st qf solver_arena_fp_sfp[of s p] by (auto simp: set_lits_def t_def)
qed


lemma wdata_ptr: "wdata s w = heap_MsWatchList_C'ptr s (PTR(MsWatchList_C ptr) &(w→[''data_C'']))"
  by (simp add: heap_MsWatchListVec_C_def)

section ‹The relation kept by propagation (pure)›

text ‹What ‹inp_prop_ok› needs of every step: AINV, ASM and DC are kept, and
  ‹tlim›, ‹asm›, ‹confl› (and ‹nv›) are unchanged.  Propagation also never
  writes the hooks or the configuration, and only extends the trail.›
definition prel :: "cst ⇒ cst ⇒ bool" where
  "prel c0 c ⟷ (∀F0. AINV F0 c0 ⟶ AINV F0 c) ∧ (ASM c0 ⟶ ASM c) ∧ (DC c0 ⟶ DC c) ∧
     tlim c = tlim c0 ∧ asm c = asm c0 ∧ confl c = confl c0 ∧ nv c = nv c0 ∧
     hooks c = hooks c0 ∧ cfg c = cfg c0 ∧ length (trail c0) ≤ length (trail c)"

lemma prel_refl [simp]: "prel c c"
  by (simp add: prel_def)

lemma prel_trans: "prel a b ⟹ prel b c ⟹ prel a c"
  by (auto simp: prel_def)

lemma prel_wl: "prel c (c⦇wl := W⦈)"
proof -
  have "AINV F0 (c⦇wl := W⦈) = AINV F0 c" for F0 by (simp add: AINV_def)
  moreover have "ASM (c⦇wl := W⦈) = ASM c" by (simp add: ASM_def lv_def dl_def)
  moreover have "DC (c⦇wl := W⦈) = DC c" by (rule DC_cong) simp_all
  ultimately show ?thesis by (simp add: prel_def)
qed

lemma prel_qh: "prel c (c⦇qh := n⦈)"
proof -
  have "AINV F0 (c⦇qh := n⦈) = AINV F0 c" for F0 by (simp add: AINV_def)
  moreover have "ASM (c⦇qh := n⦈) = ASM c" by (simp add: ASM_def lv_def dl_def)
  moreover have "DC (c⦇qh := n⦈) = DC c" by (rule DC_cong) simp_all
  ultimately show ?thesis by (simp add: prel_def)
qed

lemma prel_perm:
  assumes w5: "W5 c" and ok: "ok c" and r: "r ∈ db_refs c" and pm: "mset L' = mset (clits c r)"
  shows "prel c (set_lits c r L')"
proof -
  have aw: "arena_wf (ar c)" using w5 by (simp add: W5_def)
  have arr: "r ∈ arefs (ar c)" using W5_alive[OF w5 r] by (simp add: alive_def)
  have A: "AINV F0 c ⟹ AINV F0 (set_lits c r L')" for F0
    using perm_alpha[OF w5 r pm] ok by (simp add: AINV_def ainv_def)
  have S: "ASM (set_lits c r L') = ASM c" by (simp add: ASM_def lv_def dl_def)
  have D: "DC (set_lits c r L')" if dc: "DC c"
    unfolding DC_def
  proof (intro ballI)
    fix r' l assume r': "r' ∈ set (cls (set_lits c r L'))" and l: "l ∈ set (clits (set_lits c r L') r')"
    have r'db: "r' ∈ db_refs c" using r' by (simp add: db_refs_def)
    have r'a: "r' ∈ arefs (ar c)" using W5_alive[OF w5 r'db] by (simp add: alive_def)
    have "set (clits (set_lits c r L') r') = set (clits c r')"
      using set_lits_props(3)[OF aw arr r'a] mset_lits(2)[OF pm] by simp
    then show "dec (set_lits c r L') ! lit_var l = 1" using dc r' l by (simp add: DC_def)
  qed
  have K: "hooks (set_lits c r L') = hooks c" "cfg (set_lits c r L') = cfg c" "trail (set_lits c r L') = trail c"
    by (simp_all add: set_lits_def)
  show ?thesis using A S D K by (simp add: prel_def)
qed

lemma prel_enq:
  assumes w: "W0 c" "W1 c" "W2 c" "W5 c" and ok: "ok c"
    and vl: "valid_lit (nv c) l" and un: "l ∉ set (trail c)" "lit_neg l ∉ set (trail c)"
    and rdb: "r ∈ db_refs c" and r0: "clits c r ! 0 = l"
    and rf: "∀l'∈set (tl (clits c r)). lit_neg l' ∈ set (trail c)"
  shows "prel c (enq c l r)"
proof -
  have A: "AINV F0 c ⟹ AINV F0 (enq c l r)" for F0
    using bcp_enq_alpha[OF _ w(2,3,4) vl un rdb r0 rf] ok by (simp add: AINV_def ainv_def)
  have pre: "enq_pre c l"
    using unassigned_var[OF w(2) valid_lit_ok[OF vl] un] W1_assigned_iff[OF w(1,2), of l] vl
    by (auto simp: enq_pre_def valid_lit_def)
  have ao: "asm_ok c l r" using W5_db_ref_ne_undef[OF w(4) rdb] by (simp add: asm_ok_def)
  have S: "ASM c ⟹ ASM (enq c l r)" by (rule srch_enq_ASM[OF w(1,2) pre _ ao])
  have K: "hooks (enq c l r) = hooks c" "cfg (enq c l r) = cfg c" "length (trail c) ≤ length (trail (enq c l r))"
    by (simp_all add: enq_def)
  show ?thesis using A S enq_DC[of c l r] K by (simp add: prel_def)
qed


section ‹The watch list being propagated: physical array versus logical list›

text ‹‹pphys u p lsts E x c Ph›: the heap represents ‹c› with the list of
  literal index ‹x› replaced by the physical array ‹Ph› (clean); the cached
  pointers ‹lists› and ‹entries› of lines 163 and 168 are still current.›
abbreviation entp :: "MsWatchList_C ptr ⇒ nat ⇒ MsWatcherVec_C ptr" where
  "entp lsts x ≡ PTR(MsWatcherVec_C) &((lsts +⇩p int x)→[''entries_C''])"

definition pphys :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsWatchList_C ptr ⇒ MsWatcher_C ptr ⇒ nat ⇒ cst ⇒
    watcher list ⇒ bool" where
  "pphys u p lsts E x c Ph ⟷ solver_rep u p (c⦇wl := (cst.wl c)[x := (Ph, False)]⦈) ∧ x < length (cst.wl c) ∧
     wdata u (swl p) = lsts ∧ MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E"

lemma pphys_read:
  assumes pp: "pphys u p lsts E x c Ph"
  shows "IS_VALID(MsWatchList_C) u (lsts +⇩p int x)"
    "MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C u (lsts +⇩p int x))) = E"
    "unat (MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p int x)))) = length Ph"
    "wrange Ph"
    "⋀k. k < length Ph ⟹ IS_VALID(MsWatcher_C) u (E +⇩p int k)"
    "⋀k. k < length Ph ⟹ heap_MsWatcher_C u (E +⇩p int k) = wenc (Ph ! k)"
proof -
  let ?c = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  have r: "solver_rep u p ?c" and x: "x < length (cst.wl ?c)" and wx: "cst.wl ?c ! x = (Ph, False)"
    and wd: "wdata u (swl p) = lsts" and e: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E"
    using pp by (simp_all add: pphys_def)
  note R = wl_read[OF r x, unfolded wx fst_conv snd_conv wd e]
  show "IS_VALID(MsWatchList_C) u (lsts +⇩p int x)" by (rule R(1))
  show "MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C u (lsts +⇩p int x))) = E" using R(2) e by simp
  show "unat (MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p int x)))) = length Ph"
    using R(2,3) by simp
  show "wrange Ph" by (rule R(5))
  fix k assume k: "k < length Ph"
  show "IS_VALID(MsWatcher_C) u (E +⇩p int k)" using R(6)[OF k] by simp
  show "heap_MsWatcher_C u (E +⇩p int k) = wenc (Ph ! k)" using R(7)[OF k] by simp
qed

lemma pphys_write:
  assumes pp: "pphys u p lsts E x c Ph" and k: "k < length Ph" and w: "wrange [w']"
  defines "t ≡ heap_MsWatcher_C_map (E +⇩p int k) (λ_. wenc w') u"
  shows "IS_VALID(MsWatcher_C) u (E +⇩p int k) ∧ pphys t p lsts E x c (Ph[k := w']) ∧ sstep u p {} t"
proof -
  let ?c = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  have r: "solver_rep u p ?c" and x: "x < length (cst.wl ?c)" and wx: "cst.wl ?c ! x = (Ph, False)"
    and wd: "wdata u (swl p) = lsts" and e: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E"
    using pp by (simp_all add: pphys_def)
  have kk: "k < length (fst (cst.wl ?c ! x))" using k wx by simp
  note W = solver_rep_wl_cell_write[OF r x kk, of "wenc w'", unfolded wx fst_conv snd_conv wd e]
  have eq: "?c⦇wl := (cst.wl ?c)[x := (Ph[k := wdec (wenc w')], False)]⦈ = c⦇wl := (cst.wl c)[x := (Ph[k := w'], False)]⦈"
    using wdec_wenc[OF w] by simp
  have A: "IS_VALID(MsWatcher_C) u (E +⇩p int k)" and B: "solver_rep t p (c⦇wl := (cst.wl c)[x := (Ph[k := w'], False)]⦈)"
    and C: "sstep u p {} t" and D: "wdata t (swl p) = lsts" and F: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C u"
    using W unfolding eq t_def[symmetric] by simp_all
  have x': "x < length (cst.wl c)" using x by simp
  show ?thesis unfolding pphys_def using A B C D F e x' by simp
qed

lemma pphys_copy:
  assumes pp: "pphys u p lsts E x c Ph" and k: "k < length Ph" and i: "i < length Ph"
  defines "t ≡ heap_MsWatcher_C_map (E +⇩p int k) (λ_. heap_MsWatcher_C u (E +⇩p int i)) u"
  shows "IS_VALID(MsWatcher_C) u (E +⇩p int k) ∧ IS_VALID(MsWatcher_C) u (E +⇩p int i) ∧
         pphys t p lsts E x c (Ph[k := Ph ! i]) ∧ sstep u p {} t"
proof -
  note R = pphys_read[OF pp]
  have w: "wrange [Ph ! i]" using R(4) i by (simp add: wrange_def)
  show ?thesis using pphys_write[OF pp k w] R(5)[OF i] R(6)[OF i] unfolding t_def by simp
qed

lemma pg_swl_span: "ptr_span (swl p) ⊆ ptr_span p"
  using field_lvalue_ptr_span_root_contained[where 'b="MsWatchListVec_C" and p=p and f="[''watches_C'']"]
  by simp

lemma pphys_frame:
  assumes pp: "pphys u p lsts E x c Ph" and fr: "lframe A u t" and d: "A ∩ sfp u p = {}"
  shows "pphys t p lsts E x c Ph"
proof -
  let ?c = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  have r: "solver_rep u p ?c" and x: "x < length (cst.wl ?c)"
    and wd: "wdata u (swl p) = lsts" and e: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E"
    using pp by (simp_all add: pphys_def)
  have rt: "solver_rep t p ?c" using solver_rep_frame[OF r fr d] by simp
  have sw: "ptr_span (swl p) ⊆ sfp u p" using span_sfp[of p u] pg_swl_span[of p] by blast
  have wt: "heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C u (swl p)"
    by (rule heap_MsWatchListVec_C_lframe[OF fr]) (use sw d in blast)
  have es: "ptr_span (entp lsts x) ⊆ sfp u p"
    using wl_ent_fp[OF solver_rep_wl[OF r] x] cfp_sfp[of u p CWl] wd by (auto simp: watcher.fp_def)
  have et: "heap_MsWatcherVec_C t (entp lsts x) = heap_MsWatcherVec_C u (entp lsts x)"
    by (rule heap_MsWatcherVec_C_lframe'[OF fr]) (use es d in blast)
  show ?thesis using rt wt et wd e x unfolding pphys_def by simp
qed


lemma wlv_solver: "heap_MsWatchListVec_C s (swl p) = watches_C (heap_MsSolver_C s p)"
  by (simp add: heap_MsSolver_C_def)

lemma pphys_qhead:
  fixes v :: "64 word"
  assumes pp: "pphys u p lsts E x c Ph"
  defines "t ≡ heap_MsSolver_C_map p (λ_. qhead_C_update (λ_. v) (heap_MsSolver_C u p)) u"
  shows "pphys t p lsts E x (c⦇qh := unat v⦈) Ph ∧ sstep u p {} t"
proof -
  let ?c = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  have r: "solver_rep u p ?c" and x: "x < length (cst.wl c)"
    and wd: "wdata u (swl p) = lsts" and e: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E"
    using pp by (simp_all add: pphys_def)
  note R = solver_rep_qhead_write[OF r, of v, folded t_def]
  have st: "sstep u p {} t" unfolding t_def
    by (rule bcp_sstep_scalar_write) (use R[unfolded t_def] solver_rep_scalars_heap[OF r] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  have hs: "heap_MsSolver_C t p = qhead_C_update (λ_. v) (heap_MsSolver_C u p)" unfolding t_def by (rule heap_MsSolver_C.read_write_same)
  have wt: "wdata t (swl p) = lsts" using wd hs by (simp only: wlv_solver) simp
  have et: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C u" by (simp add: t_def)
  have eqr: "c⦇wl := W, qh := n⦈ = c⦇qh := n, wl := W⦈" for W n by (cases c) simp
  have rr: "solver_rep t p (c⦇qh := unat v, wl := (cst.wl c)[x := (Ph, False)]⦈)"
    using R[THEN conjunct1] by (simp only: eqr)
  show ?thesis unfolding pphys_def using rr st wt et e x by simp
qed

lemma pg_unat_suc: "unat (i::64 word) < unat (n::64 word) ⟹ unat (i + 1) = Suc (unat i)"
  by (metis unat_suc_64 order_refl)

lemma pg_ctail_spec:
  assumes pp: "pphys u p lsts E x c Ph" and ji: "unat j ≤ unat i" "unat i ≤ unat en" and en: "unat en = length Ph"
  shows "pg_ctail p E en cr i j ∙ u ⦃λr t. ∃j' Ph'. r = Result (cr, en, j') ∧
     pphys t p lsts E x (c⦇qh := length (trail c)⦈) Ph' ∧ length Ph' = length Ph ∧ unat j' ≤ unat en ∧
     take (unat j') Ph' = take (unat j) Ph @ drop (unat i) Ph ∧ sstep u p {} t⦄"
proof -
  let ?c = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  have r: "solver_rep u p ?c" using pp by (simp add: pphys_def)
  let ?v = "MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C''])))"
  have tl: "unat ?v = length (trail c)"
    using int.rep_len[OF solver_rep_ivec_rep[OF r, of ITrail, THEN conjunct1]] by simp
  let ?u1 = "heap_MsSolver_C_map p (λ_. qhead_C_update (λ_. ?v) (heap_MsSolver_C u p)) u"
  let ?c1 = "c⦇qh := length (trail c)⦈"
  have Q: "pphys ?u1 p lsts E x ?c1 Ph ∧ sstep u p {} ?u1" using pphys_qhead[OF pp, of ?v] tl by simp
  define I where "I = (λ(i'::64 word, j'::64 word) (t::lifted_globals). ∃Ph'. pphys t p lsts E x ?c1 Ph' ∧
       length Ph' = length Ph ∧ unat i ≤ unat i' ∧ unat i' ≤ unat en ∧ unat j' + unat i = unat j + unat i' ∧
       take (unat j') Ph' = take (unat j) Ph @ take (unat i' - unat i) (drop (unat i) Ph) ∧
       drop (unat i') Ph' = drop (unat i') Ph ∧ sstep u p {} t)"
  have I0: "I (i, j) ?u1" unfolding I_def using Q ji by (auto intro: exI[of _ Ph])
  have L: "(whileLoop (λ(i, j) s. i < en)
        (λ(i, j). do {
           x ← guard (λs. IS_VALID(MsWatcher_C) s (E +⇩p uint j));
           guard (λs. IS_VALID(MsWatcher_C) s (E +⇩p uint i));
           modify (λs. heap_MsWatcher_C_map (E +⇩p uint j) (λ_. heap_MsWatcher_C s (E +⇩p uint i)) s);
           return (i + 1, j + 1) }) (i, j) :: (unit, 64 word × 64 word, lifted_globals) spec_monad) ∙ ?u1
        ⦃λr t. ∃i' j'. r = Result (i', j') ∧ I (i', j') t ∧ ¬ i' < en⦄"
    apply (rule runs_to_whileLoop_res'[where I=I and R="measure (λ((i', j'), t). unat en - unat i')"])
    subgoal by simp
    subgoal by (rule I0)
    subgoal for a t by (cases a) auto
    subgoal premises P for a t
    proof -
      obtain i' j' where a: "a = (i', j')" by (cases a)
      have lt: "unat i' < unat en" using P(1) a by (simp add: word_less_nat_alt)
      obtain Ph' where pp': "pphys t p lsts E x ?c1 Ph'" and l: "length Ph' = length Ph" and ii: "unat i ≤ unat i'"
        and jj: "unat j' + unat i = unat j + unat i'"
        and tk: "take (unat j') Ph' = take (unat j) Ph @ take (unat i' - unat i) (drop (unat i) Ph)"
        and dr: "drop (unat i') Ph' = drop (unat i') Ph" and st: "sstep u p {} t"
        using P(2) a unfolding I_def by auto
      have jl: "unat j' ≤ unat i'" using jj ji ii by simp
      have il: "unat i' < length Ph'" using lt l en by simp
      have jl': "unat j' < length Ph'" using jl il by simp
      note C = pphys_copy[OF pp' jl' il]
      have pi: "Ph' ! unat i' = Ph ! unat i'" using arg_cong[OF dr, of "λl. l ! 0"] il l by simp
      have i1: "unat (i' + 1) = Suc (unat i')" by (rule pg_unat_suc[OF lt])
      have j1: "unat (j' + 1) = Suc (unat j')" by (rule pg_unat_suc[of _ en]) (use jl lt in simp)
      let ?t = "heap_MsWatcher_C_map (E +⇩p int (unat j')) (λ_. heap_MsWatcher_C t (E +⇩p int (unat i'))) t"
      have I1: "I (i' + 1, j' + 1) ?t"
        unfolding I_def prod.case
      proof (intro exI[of _ "Ph'[unat j' := Ph' ! unat i']"] conjI)
        show "pphys ?t p lsts E x ?c1 (Ph'[unat j' := Ph' ! unat i'])" using C by simp
        show "length (Ph'[unat j' := Ph' ! unat i']) = length Ph" using l by simp
        show "unat i ≤ unat (i' + 1)" "unat (i' + 1) ≤ unat en" using i1 ii lt by simp_all
        show "unat (j' + 1) + unat i = unat j + unat (i' + 1)" using i1 j1 jj by simp
        show "take (unat (j' + 1)) (Ph'[unat j' := Ph' ! unat i']) =
              take (unat j) Ph @ take (unat (i' + 1) - unat i) (drop (unat i) Ph)"
        proof -
          have "take (unat (j' + 1)) (Ph'[unat j' := Ph' ! unat i']) = take (unat j') Ph' @ [Ph ! unat i']"
            using j1 jl' pi by (simp add: take_Suc_conv_app_nth take_update_cancel)
          moreover have "take (unat (i' + 1) - unat i) (drop (unat i) Ph) =
                         take (unat i' - unat i) (drop (unat i) Ph) @ [Ph ! unat i']"
            using i1 ii il l by (simp add: Suc_diff_le take_Suc_conv_app_nth)
          ultimately show ?thesis using tk by simp
        qed
        show "drop (unat (i' + 1)) (Ph'[unat j' := Ph' ! unat i']) = drop (unat (i' + 1)) Ph"
          using i1 jl arg_cong[OF dr, of "drop 1"] by (simp add: drop_update_cancel)
        show "sstep u p {} ?t" using bcp_sstep_trans[OF st] C by blast
      qed
      have M: "unat en - unat (i' + 1) < unat en - unat i'" using i1 lt by simp
      show ?thesis
        unfolding a prod.case uint_nat
        apply runs_to_vcg
        using C I1 M by simp_all
    qed
    done
  have X: "∃Ph'. pphys t p lsts E x ?c1 Ph' ∧ length Ph' = length Ph ∧ unat j' ≤ unat en ∧
             take (unat j') Ph' = take (unat j) Ph @ drop (unat i) Ph ∧ sstep u p {} t ∧ i' = en"
    if A: "I (i', j') t" "¬ i' < en" for i' j' t
  proof -
    obtain Ph' where pp': "pphys t p lsts E x ?c1 Ph'" and l: "length Ph' = length Ph" and ii: "unat i ≤ unat i'"
      and ie: "unat i' ≤ unat en" and jj: "unat j' + unat i = unat j + unat i'"
      and tk: "take (unat j') Ph' = take (unat j) Ph @ take (unat i' - unat i) (drop (unat i) Ph)"
      and st: "sstep u p {} t"
      using A(1) unfolding I_def by auto
    have "unat i' = unat en" using A(2) ie by (simp add: word_less_nat_alt)
    then have e: "i' = en" by (rule word_unat.Rep_eqD)
    have "take (unat i' - unat i) (drop (unat i) Ph) = drop (unat i) Ph" using e en by simp
    then show ?thesis using pp' l jj ii ie tk st e en ji by (intro exI[of _ Ph']) simp
  qed
  show ?thesis
    unfolding pg_ctail_def
    supply runs_to_weaken[OF L, runs_to_vcg]
    apply runs_to_vcg
    using solver_rep_valid[OF r] apply simp
    subgoal for a b t using X[of a b t] by blast
    subgoal for a b t using X[of a b t] by blast
    done
qed


section ‹Pushing a watcher to another list›

text ‹The other list cells and the list-vector struct lie outside the
  footprint of entry vector ‹i› and are typed (as in BCP2).›
lemma pg_wl_entry_outside:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "⋀j. j < length (cst.wl cs) ⟹ j ≠ i ⟹
           ptr_span (wdata s (swl p) +⇩p int j) ∩ watcher.fp s (ent s (swl p) i) = {} ∧
           (∀x∈ptr_span (wdata s (swl p) +⇩p int j). fst (heap_typing s x))"
    and "ptr_span p ∩ watcher.fp s (ent s (swl p) i) = {}"
    and "∀x∈ptr_span p. fst (heap_typing s x)"
proof -
  let ?w = "swl p"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s ?w Ls" "length Ls = length (cst.wl cs)"
    using wl_rep_wlist[OF r] by blast
  let ?cap = "unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s ?w))"
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (wdata s ?w +⇩p int j)" by (rule wlist.rep_cells[OF ls(1)])
  have bnd: "?cap * size_of TYPE(MsWatchList_C) ≤ addr_card" by (rule wlist.rep_bound[OF ls(1)])
  have icap: "i < ?cap" using wl_rep_cap[OF r] i by simp
  have wd: "watcher.blk s (ent s ?w i) ∩ wlist.fp s ?w = {}" using r i by (simp add: wl_rep_def)
  have efp: "watcher.fp s (ent s ?w i) ⊆ ptr_span (wdata s ?w +⇩p int i) ∪ watcher.blk s (ent s ?w i)"
    using wlist_entries_span[of "wdata s ?w +⇩p int i"] by (auto simp: watcher.fp_def)
  have cblk: "ptr_span (wdata s ?w +⇩p int j) ⊆ wlist.fp s ?w" if "j < ?cap" for j
    using wlist.rep_cell_span[OF that] by (auto simp: wlist.fp_def)
  { fix j assume j: "j < length (cst.wl cs)" "j ≠ i"
    have jcap: "j < ?cap" using wl_rep_cap[OF r] j by simp
    have "ptr_span (wdata s ?w +⇩p int j) ∩ ptr_span (wdata s ?w +⇩p int i) = {}"
      by (rule root_cells_disj[OF cells bnd jcap icap j(2)])
    then show "ptr_span (wdata s (swl p) +⇩p int j) ∩ watcher.fp s (ent s (swl p) i) = {} ∧
           (∀x∈ptr_span (wdata s (swl p) +⇩p int j). fst (heap_typing s x))"
      using efp cblk[OF jcap] wd root_ptr_valid_typed[OF cells[rule_format, OF jcap]] by blast }
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have b1: "watcher.blk s (ent s ?w i) ⊆ cblk s p CWl"
    using wd wl_rep_len[OF r] i by (auto simp: cblk_def wl_fp_def wlist.fp_def)
  have b2: "ptr_span p ∩ cblk s p CWl = {}" by (rule solver_rep_cblk_span[OF rep])
  have b3: "ptr_span (wdata s ?w +⇩p int i) ⊆ cblk s p CWl"
    using wlist_blk_cblk[OF r] wlist.rep_cell_span[OF icap] by blast
  show "ptr_span p ∩ watcher.fp s (ent s (swl p) i) = {}"
    using b1 b2 b3 efp by blast
  show "∀x∈ptr_span p. fst (heap_typing s x)"
    using ptr_valid_typed[OF vp] by blast
qed

lemma pg_wl_entry_frame:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
    and L: "lframe (watcher.fp s (ent s (swl p) i) ∪ B) s t" and F: "fresh_in s (watcher.fp s (ent s (swl p) i)) B"
  shows "heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
      (∀j<length (cst.wl cs). j ≠ i ⟶
         heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j))"
proof -
  note O = pg_wl_entry_outside[OF rep i]
  have dj: "ptr_span q ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}"
    if "ptr_span q ∩ watcher.fp s (ent s (swl p) i) = {}" "∀x∈ptr_span q. fst (heap_typing s x)" for q :: "'a::mem_type ptr"
    using that F by (auto simp: fresh_in_def)
  have dp: "ptr_span p ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}" by (rule dj[OF O(2,3)])
  have d1: "ptr_span (swl p) ∩ (watcher.fp s (ent s (swl p) i) ∪ B) = {}" using dp pg_swl_span[of p] by blast
  have "∀j<length (cst.wl cs). j ≠ i ⟶
         heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j)"
    using heap_MsWatchList_C_lframe[OF L dj] O(1) by blast
  then show ?thesis using heap_MsWatchListVec_C_lframe[OF L d1] by blast
qed

lemma pg_push:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)" and wr: "wrange [w]"
  shows "ms_watcher_vec_push' (ent s (swl p) i) (wenc w) ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (cs⦇wl := wl_push i w (cst.wl cs)⦈) ∧ sstep s p {} t ∧
      heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
      (∀j<length (cst.wl cs). j ≠ i ⟶
         heap_MsWatchList_C t (wdata s (swl p) +⇩p int j) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int j))) ∨
     (r = Result 0 ∧ t = s)⦄"
proof -
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  show ?thesis
    apply (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI,
             OF ms_watcher_vec_push'_solver[OF rep i wr] ms_watcher_vec_push'_spec[OF we[THEN conjunct1]]]])
    apply (elim conjE disjE)
       apply (rule disjI1)
    subgoal for res t
      using pg_wl_entry_frame[OF rep i, of "watcher.blk t (ent s (swl p) i)" t] by (simp add: wl_push_def)
      apply simp
     apply simp
    apply (rule disjI2)
    apply simp
    done
qed

text ‹After a push to list ‹y ≠ x›, the cached pointers of list ‹x› are current.›
lemma pphys_push:
  assumes pp: "pphys u p lsts E x c Ph" and y: "y < length (cst.wl c)" "y ≠ x" and wr: "wrange [w]"
  shows "ms_watcher_vec_push' (entp lsts y) (wenc w) ∙ u ⦃λr t.
     (r = Result 1 ∧ pphys t p lsts E x (c⦇wl := wl_push y w (cst.wl c)⦈) Ph ∧ sstep u p {} t) ∨
     (r = Result 0 ∧ t = u)⦄"
proof -
  let ?c = "c⦇wl := (cst.wl c)[x := (Ph, False)]⦈"
  have r: "solver_rep u p ?c" and x: "x < length (cst.wl c)"
    and wd: "wdata u (swl p) = lsts" and e: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (entp lsts x)) = E"
    using pp by (simp_all add: pphys_def)
  have y': "y < length (cst.wl ?c)" using y by simp
  have eq: "?c⦇wl := wl_push y w (cst.wl ?c)⦈ = (c⦇wl := wl_push y w (cst.wl c)⦈)⦇wl := (cst.wl (c⦇wl := wl_push y w (cst.wl c)⦈))[x := (Ph, False)]⦈"
    using y by (simp add: wl_push_def list_update_swap)
  show ?thesis
    apply (rule runs_to_weaken[OF pg_push[OF r y' wr, unfolded wd]])
    apply (elim disjE conjE)
     apply (rule disjI1)
    subgoal for res t
    proof -
      assume A: "res = Result 1" "solver_rep t p (?c⦇wl := wl_push y w (cst.wl ?c)⦈)" "sstep u p {} t"
        "heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C u (swl p)"
        "∀j<length (cst.wl ?c). j ≠ y ⟶ heap_MsWatchList_C t (lsts +⇩p int j) = heap_MsWatchList_C u (lsts +⇩p int j)"
      have hx: "heap_MsWatchList_C t (lsts +⇩p int x) = heap_MsWatchList_C u (lsts +⇩p int x)" using A(5) x y by simp
      have ex: "heap_MsWatcherVec_C t (entp lsts x) = heap_MsWatcherVec_C u (entp lsts x)"
        using arg_cong[OF hx, of entries_C] by (simp add: wl_entries_heap)
      show ?thesis using A eq ex e wd x unfolding pphys_def by simp
    qed
    by simp
qed

section ‹Reading the literals of a clause›

lemma pg_lits_read:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf (ar cs)" and r: "r ∈ arefs (ar cs)"
  defines "cp ≡ cpt s (sar p) (ar cs) r"
  shows "IS_VALID(MsClause_C) s cp" "cp ≠ NULL"
    "literals_C (heap_MsClause_C s cp) = heap_MsIntVec_C s (lits_of cp)"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (lits_of cp))) = length (clits cs r)"
    "⋀k. k < length (clits cs r) ⟹
       IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) ∧
       sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k))) =
         clits cs r ! k"
    "⋀k. k < length (clits cs r) ⟹
       heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) =
         word_of_int (clits cs r ! k)"
    "⋀j k. j < length (clits cs r) ⟹ k < length (clits cs r) ⟹ j ≠ k ⟹
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int j) ≠
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)"
proof -
  note C = clause_ptr[OF rep aw r, folded cp_def]
  show "IS_VALID(MsClause_C) s cp" "cp ≠ NULL" using C by simp_all
  show "literals_C (heap_MsClause_C s cp) = heap_MsIntVec_C s (lits_of cp)" by (rule lits_heap)
  have cr: "clause_rep s cp (cl cs r)" by (rule C(1))
  note ir = clause_rep_lits[OF cr]
  have lo: "lits_ok (clits cs r)" using cr by (simp add: clause_rep_def clits_def)
  show "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (lits_of cp))) = length (clits cs r)"
    using int.rep_len[OF ir] by (simp add: clits_def)
  show "⋀j k. j < length (clits cs r) ⟹ k < length (clits cs r) ⟹ j ≠ k ⟹
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int j) ≠
       PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)"
    using int.cell_cc_neq[OF ir] int.rep_cap[OF ir] by (fastforce simp: clits_def)
  show "⋀k. k < length (clits cs r) ⟹
       heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) =
         word_of_int (clits cs r ! k)"
    using int.rep_cell_val[OF ir] by (simp add: clits_def)
  fix k assume k: "k < length (clits cs r)"
  have kc: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (lits_of cp)))"
    using int.rep_cap[OF ir] k by (simp add: clits_def)
  have rg: "- 2147483648 ≤ clits cs r ! k" "clits cs r ! k ≤ 2147483647"
    using lo k by (auto simp: lits_ok_def)
  show "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k)) ∧
       sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of cp)) +⇩p int k))) =
         clits cs r ! k"
    using int.rep_cell_valid[OF ir kc] int.rep_cell_val[OF ir, of k] k rg
    by (simp add: clits_def sint_word_of_int_32u)
qed


section ‹The search for a new watch (lines 193-210)›

lemma w32_upd_read: "heap_w32_update (λa. a(q := a q')) s = heap_w32_update (λh. h(q := heap_w32 s q')) s"
  by (simp cong: lifted_globals.fold_congs)

lemma cpt_lbool [simp]: "cpt (heap_MsLbool_C_update f s) a A r = cpt s a A r"
  by (simp add: cpt_def heap_MsArena_C_def)

lemma cpt_w32 [simp]: "cpt (heap_w32_update f s) a A r = cpt s a A r"
  by (simp add: cpt_def heap_MsArena_C_def)

lemma ucast_woi: "UCAST(32 signed → 32) (word_of_int v) = (word_of_int v :: 32 word)"
  by (rule bit_word_eqI) (simp add: bit_simps)

lemma xor1_lit_neg: "(k::int) XOR 1 = lit_neg k"
  by (simp add: int_xor_1 lit_neg_def)

lemma set_lits_aidx [simp]: "aidx (ar (set_lits cs r L')) r' = aidx (ar cs) r'"
  unfolding set_lits_def by (simp add: aidx_cong[OF map_s_ref_aupd])

lemma cpt_set_lits [simp]: "cpt s a (ar (set_lits cs r L')) r' = cpt s a (ar cs) r'"
  by (simp add: cpt_def)

lemma set_lits_twice: "set_lits (set_lits cs r A) r B = set_lits cs r B"
proof -
  have i: "aidx (ar (set_lits cs r A)) r = aidx (ar cs) r" by simp
  show ?thesis
    using i by (cases "aidx (ar cs) r < length (a_slots (ar cs))")
      (simp_all add: set_lits_def aupd_def not_less list_update_beyond)
qed

lemma set_lits_wl: "set_lits (c⦇wl := W⦈) r L' = (set_lits c r L')⦇wl := W⦈"
  by (simp add: set_lits_def)

lemma pg_value:
  assumes rep: "solver_rep s p cs" and nf: "¬ failed cs" and vl: "valid_lit (nv cs) (lit_of l)"
    and out: "IS_VALID(MsLbool_C) s out"
  shows "ms_solver_value' p l out ∙ s ⦃λr t. r = Result 1 ∧
           t = heap_MsLbool_C_update (λh. h(out := MsLbool_C (lit_value (ass cs) (lit_of l)))) s⦄"
  by (rule runs_to_weaken[OF ms_solver_value'_spec[OF rep]]) (use nf vl out in ‹auto simp: valid_lit_def›)

end
