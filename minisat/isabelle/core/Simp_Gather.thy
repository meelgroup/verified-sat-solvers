(* Total specification (runs_to) of ms_simp_gather_touched (c/minisat_simp.c;
   isabelle/SIMP_PLAN.md WP5), preserving sr.simp_rep and simp_wf_occ
   (core/Simp_Wf.thy).

   The function marks (mark 2) every queued clause of mark 0, then for every
   touched variable cleans its occurrence list and queues each listed
   clause of mark 0 (marking it 2), zeroes the touched flag, and finally
   resets the marks 2 of the queued clauses to 0.  While it runs the arena
   is the original one with mark 2 on the clauses of a set M of original
   mark 0 (amarks); at the end M = {} again.  The net effect (gather_eff):
   the occurrence lists of the touched variables are cleaned
   (clean_occ_eff), the queue gains (gq) the clauses of mark 0 of those
   lists that were not queued, in order, touched becomes all-zero and
   n_touched 0. *)
theory Simp_Gather
  imports Simp_Record SGC3
begin

section ‹Marks 2 on a set of clauses›

definition amk :: "32 word ⇒ aslot ⇒ aslot" where
  "amk m s = s⦇s_cl := (s_cl s)⦇c_mark := m⦈⦈"

definition mk2 :: "32 word set ⇒ aslot ⇒ aslot" where
  "mk2 M s = (if s_ref s ∈ M ∧ c_mark (s_cl s) = 0 then amk 2 s else s)"

definition amarks :: "arena_abs ⇒ 32 word set ⇒ arena_abs" where
  "amarks A M = A⦇a_slots := map (mk2 M) (a_slots A)⦈"

lemma mk2_sel[simp]:
  "s_ref (mk2 M s) = s_ref s" "s_aw (mk2 M s) = s_aw s" "s_freed (mk2 M s) = s_freed s"
  "s_reloced (mk2 M s) = s_reloced s" "c_lits (s_cl (mk2 M s)) = c_lits (s_cl s)"
  "c_learnt (s_cl (mk2 M s)) = c_learnt (s_cl s)" "c_xtra (s_cl (mk2 M s)) = c_xtra (s_cl s)"
  "c_absw (s_cl (mk2 M s)) = c_absw (s_cl s)" "csize (s_cl (mk2 M s)) = csize (s_cl s)"
  by (simp_all add: mk2_def amk_def csize_def)

lemma amk_sel[simp]:
  "s_ref (amk m s) = s_ref s" "s_aw (amk m s) = s_aw s" "s_freed (amk m s) = s_freed s"
  "s_reloced (amk m s) = s_reloced s" "c_lits (s_cl (amk m s)) = c_lits (s_cl s)"
  "c_learnt (s_cl (amk m s)) = c_learnt (s_cl s)" "c_xtra (s_cl (amk m s)) = c_xtra (s_cl s)"
  "c_absw (s_cl (amk m s)) = c_absw (s_cl s)" "c_mark (s_cl (amk m s)) = m"
  by (simp_all add: amk_def)

lemma mk2_mark: "c_mark (s_cl (mk2 M s)) = (if s_ref s ∈ M ∧ c_mark (s_cl s) = 0 then 2 else c_mark (s_cl s))"
  by (simp add: mk2_def amk_def)

lemma mk2_ne1: "(c_mark (s_cl (mk2 M s)) = 1) = (c_mark (s_cl s) = 1)"
  by (simp add: mk2_mark)

lemma amarks_sel[simp]:
  "a_words (amarks A M) = a_words A" "a_wasted (amarks A M) = a_wasted A"
  "a_xfield (amarks A M) = a_xfield A" "length (a_slots (amarks A M)) = length (a_slots A)"
  by (simp_all add: amarks_def)

lemma amarks_refs: "map s_ref (a_slots (amarks A M)) = map s_ref (a_slots A)"
  by (simp add: amarks_def comp_def)

lemma amarks_aidx[simp]: "aidx (amarks A M) = aidx A"
  using aidx_cong[OF amarks_refs] by (simp add: fun_eq_iff)

lemma amarks_arefs[simp]: "arefs (amarks A M) = arefs A"
  using arg_cong[OF amarks_refs, of set] by (simp add: arefs_def)

lemma mk2_empty: "mk2 {} = id"
  by (simp add: fun_eq_iff mk2_def)

lemma amarks_empty[simp]: "amarks A {} = A"
  by (simp add: amarks_def mk2_empty)

lemma amarks_wf: "arena_wf' (amarks A M) = arena_wf' A"
proof -
  have a: "map s_aw (take j (a_slots (amarks A M))) = map s_aw (take j (a_slots A))" for j
    by (simp add: amarks_def take_map comp_def)
  have b: "map s_aw (a_slots (amarks A M)) = map s_aw (a_slots A)"
    by (simp add: amarks_def comp_def)
  have c: "map (csize ∘ s_cl) (filter s_freed (a_slots (amarks A M))) =
           map (csize ∘ s_cl) (filter s_freed (a_slots A))"
    by (simp add: amarks_def filter_map comp_def)
  have e: "map s_aw (filter s_freed (a_slots (amarks A M))) = map s_aw (filter s_freed (a_slots A))"
    by (simp add: amarks_def filter_map comp_def)
  have d: "set (a_slots (amarks A M)) = mk2 M ` set (a_slots A)" by (simp add: amarks_def)
  show ?thesis
    unfolding arena_wf'_def a b c d e
    by (simp add: amarks_def)
qed

text ‹The clause of a slot after the marks.›
lemma amarks_aclause:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "aclause (amarks A M) r = s_cl (mk2 M (a_slots A ! aidx A r))"
  using aidx_props_w2[OF wf r] unfolding aclause_def amarks_aidx by (simp add: amarks_def)

lemma amarks_mark:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "c_mark (aclause (amarks A M) r) = (if r ∈ M ∧ c_mark (aclause A r) = 0 then 2 else c_mark (aclause A r))"
  using amarks_aclause[OF wf r, of M] aidx_props_w2[OF wf r] by (simp add: mk2_mark aclause_def)

lemma amarks_ne1:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A"
  shows "(c_mark (aclause (amarks A M) r) = 1) = (c_mark (aclause A r) = 1)"
  using amarks_mark[OF wf r, of M] by auto

text ‹Two mark sets with the same effect.›
lemma amarks_cong:
  assumes "∀r∈arefs A. (r ∈ M ∧ c_mark (aclause A r) = 0) = (r ∈ M' ∧ c_mark (aclause A r) = 0)"
    and wf: "arena_wf' A"
  shows "amarks A M = amarks A M'"
proof -
  have "mk2 M s = mk2 M' s" if s: "s ∈ set (a_slots A)" for s
  proof -
    obtain j where j: "j < length (a_slots A)" "s = a_slots A ! j" using s by (auto simp: in_set_conv_nth)
    have r: "s_ref s ∈ arefs A" using s by (simp add: arefs_def)
    have "aidx A (s_ref s) = j"
      using aidx_props_w2[OF wf r] distinct_map_nth_inj[OF arena_refs_distinct_w2[OF wf] _ j(1)] j
      by (metis)
    then have "aclause A (s_ref s) = s_cl s" using j by (simp add: aclause_def)
    then have "(s_ref s ∈ M ∧ c_mark (s_cl s) = 0) = (s_ref s ∈ M' ∧ c_mark (s_cl s) = 0)"
      using bspec[OF assms(1) r] by simp
    then show ?thesis by (simp add: mk2_def)
  qed
  then show ?thesis by (simp add: amarks_def)
qed

text ‹A write of the mark of one slot.›
lemma aupd_amarks:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A"
    and f: "⋀s. s_ref (f s) = s_ref s"
    and e: "f (mk2 M (a_slots A ! aidx A r)) = mk2 M' (a_slots A ! aidx A r)"
    and o: "⋀x. x ≠ r ⟹ (x ∈ M) = (x ∈ M')"
  shows "aupd (amarks A M) r f = amarks A M'"
proof -
  let ?j = "aidx A r"
  note ap = aidx_props_w2[OF wf r]
  have "(map (mk2 M) (a_slots A))[?j := f (mk2 M (a_slots A ! ?j))] = map (mk2 M') (a_slots A)"
  proof (rule nth_equalityI)
    show "length ((map (mk2 M) (a_slots A))[?j := f (mk2 M (a_slots A ! ?j))]) = length (map (mk2 M') (a_slots A))"
      by simp
    fix k assume k: "k < length ((map (mk2 M) (a_slots A))[?j := f (mk2 M (a_slots A ! ?j))])"
    then have kl: "k < length (a_slots A)" by simp
    show "(map (mk2 M) (a_slots A))[?j := f (mk2 M (a_slots A ! ?j))] ! k = map (mk2 M') (a_slots A) ! k"
    proof (cases "k = ?j")
      case True then show ?thesis using e ap kl by simp
    next
      case False
      have "s_ref (a_slots A ! k) ≠ r"
        using distinct_map_nth_inj[OF arena_refs_distinct_w2[OF wf] kl ap(1)] ap(2) False by auto
      then have "mk2 M (a_slots A ! k) = mk2 M' (a_slots A ! k)" using o by (simp add: mk2_def)
      then show ?thesis using False kl by simp
    qed
  qed
  then show ?thesis using ap(1) unfolding aupd_def amarks_aidx by (simp add: amarks_def)
qed

lemma aupd_amarks_set2:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A" and m: "c_mark (aclause A r) = 0" and nm: "r ∉ M"
  shows "aupd (amarks A M) r (amk 2) = amarks A (insert r M)"
  by (rule aupd_amarks[OF wf r])
     (use aidx_props_w2[OF wf r] m nm in ‹auto simp: mk2_def amk_def aclause_def›)

lemma aupd_amarks_set0:
  assumes wf: "arena_wf' A" and r: "r ∈ arefs A" and m: "c_mark (aclause A r) = 0" and nm: "r ∈ M"
  shows "aupd (amarks A M) r (amk 0) = amarks A (M - {r})"
  by (rule aupd_amarks[OF wf r])
     (use aidx_props_w2[OF wf r] m nm in ‹auto simp: mk2_def amk_def aclause_def›)

section ‹The net effect›

text ‹Queueing the references ‹rs› whose original mark (‹m›) is 0 and that
  are not yet queued.›
definition gq :: "(32 word ⇒ 32 word) ⇒ 32 word list ⇒ 32 word list ⇒ 32 word list" where
  "gq m Q rs = foldl (λQ r. if m r = 0 ∧ r ∉ set Q then Q @ [r] else Q) Q rs"

lemma gq_Nil[simp]: "gq m Q [] = Q"
  by (simp add: gq_def)

lemma gq_snoc: "gq m Q (rs @ [r]) = (let Q' = gq m Q rs in if m r = 0 ∧ r ∉ set Q' then Q' @ [r] else Q')"
  by (simp add: gq_def Let_def)

lemma gq_set: "set (gq m Q rs) ⊆ set Q ∪ set rs"
  by (induct rs rule: rev_induct) (auto simp: gq_snoc Let_def)

text ‹The original mark of a reference.›
definition omk :: "sst ⇒ 32 word ⇒ 32 word" where
  "omk S r = c_mark (cl (sb S) r)"

definition gstep :: "sst ⇒ nat ⇒ sst" where
  "gstep S v = (if s_touched S ! v = 0 then S else
     (clean_occ_eff S v)⦇s_queue := gq (omk S) (s_queue S) (fst (s_occ (clean_occ_eff S v) ! v)),
                         s_touched := (s_touched S)[v := 0]⦈)"

definition gather_eff :: "sst ⇒ sst" where
  "gather_eff S = (if s_ntouched S = 0 then S
                   else (foldl gstep S [0..<length (s_touched S)])⦇s_ntouched := 0⦈)"

lemma gstep_sel[simp]:
  "sb (gstep S v) = sb S" "length (s_touched (gstep S v)) = length (s_touched S)"
  "length (s_occ (gstep S v)) = length (s_occ S)" "s_ntouched (gstep S v) = s_ntouched S"
  "s_use_simp (gstep S v) = s_use_simp S"
  by (cases "s_touched S ! v = 0"; simp add: gstep_def clean_occ_eff_def)+

lemma omk_occ[simp]: "omk (S⦇s_occ := x⦈) = omk S"
  by (simp add: omk_def fun_eq_iff)

lemma omk_gstep[simp]: "omk (gstep S v) = omk S"
  by (simp add: omk_def fun_eq_iff)

lemma foldl_gstep_sel[simp]:
  "sb (foldl gstep S vs) = sb S" "length (s_touched (foldl gstep S vs)) = length (s_touched S)"
  "length (s_occ (foldl gstep S vs)) = length (s_occ S)" "s_ntouched (foldl gstep S vs) = s_ntouched S"
  "s_use_simp (foldl gstep S vs) = s_use_simp S" "omk (foldl gstep S vs) = omk S"
  by (induct vs arbitrary: S) simp_all

lemma foldl_gstep_touched:
  "v ∉ set vs ⟹ s_touched (foldl gstep S vs) ! v = s_touched S ! v"
  by (induct vs arbitrary: S) (auto simp: gstep_def)

section ‹‹simp_wf_occ› of the net effect›

lemma sv_queue_touched[simp]: "sv (S⦇s_queue := Q, s_touched := T⦈) = sv S"
  by (simp add: sv_def scur_def slive_def[abs_def] selim_def sfroz_def sdec_def)

lemma simp_wf_occ_queue_touched:
  assumes w: "simp_wf_occ H F R X Z S" and Q: "s_use_simp S ⟹ ∀r∈set Q. r ∈ arefs (ar (sb S))"
  shows "simp_wf_occ H F R X Z (S⦇s_queue := Q, s_touched := T⦈)"
proof -
  have sw: "simp_wf H F R X Z S" by (rule simp_wf_occD(1)[OF w])
  have i: "simp_inv F S" by (rule simp_wfD(2)[OF sw])
  have oi: "occ_inv (S⦇s_queue := Q, s_touched := T⦈) = occ_inv S"
    by (simp add: occ_inv_def slive_def[abs_def])
  have "simp_inv F (S⦇s_queue := Q, s_touched := T⦈)"
    using i Q oi by (simp add: simp_inv_def queue_ok_def)
  then show ?thesis using w sw
    by (auto simp: simp_wf_occ_def simp_wf_def slen_ok_def occ_ext_def)
qed

lemma simp_wf_occ_ntouched:
  "simp_wf_occ H F R X Z S ⟹ simp_wf_occ H F R X Z (S⦇s_ntouched := n⦈)"
  by (auto simp: simp_wf_occ_def simp_wf_def slen_ok_def occ_ext_def simp_inv_def queue_ok_def occ_inv_def
                slive_def[abs_def] sv_def scur_def selim_def sfroz_def sdec_def)

lemma simp_wf_occ_gstep:
  assumes w: "simp_wf_occ H F R X Z S" and u: "s_use_simp S"
    and v: "s_touched S ! v ≠ 0 ⟹ v < length (s_occ S)"
  shows "simp_wf_occ H F R X Z (gstep S v)"
proof (cases "s_touched S ! v = 0")
  case True then show ?thesis using w by (simp add: gstep_def)
next
  case False
  have vl: "v < length (s_occ S)" using v False by simp
  have w1: "simp_wf_occ H F R X Z (clean_occ_eff S v)" by (rule simp_wf_occ_clean_occ[OF w vl])
  have q: "∀r∈set (s_queue S). r ∈ arefs (ar (sb S))"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF w]] u by (simp add: simp_inv_def queue_ok_def)
  have o: "∀r∈set (fst (s_occ (clean_occ_eff S v) ! v)). r ∈ arefs (ar (sb S))"
    using simp_wf_occ_refs[OF w1, of v] u vl by (simp add: clean_occ_eff_def)
  have "∀r∈set (gq (omk S) (s_queue S) (fst (s_occ (clean_occ_eff S v) ! v))). r ∈ arefs (ar (sb S))"
    using gq_set q o by blast
  then show ?thesis
    using simp_wf_occ_queue_touched[OF w1, of "gq (omk S) (s_queue S) (fst (s_occ (clean_occ_eff S v) ! v))"
          "(s_touched S)[v := 0]"]
    by (simp add: gstep_def False clean_occ_eff_def)
qed

section ‹The function as AutoCorres2 produces it›

text ‹The bodies of the first and the last loop (C lines 296-302 and
  318-324): the mark of the ‹i›-th queued clause, if it is ‹a›, becomes ‹b›.›
definition qbody :: "MsSimpSolver_C ptr ⇒ 32 word ⇒ 32 word ⇒ 64 word ⇒
    (8 word, 64 word, lifted_globals) exn_monad" where
  "qbody q a b i = do {
     heap_w32.assume_with_fresh_stack_ptr 1 (λtb. UNIV) (λrp. do {
       rb ← liftE (ms_queue_get' (sque q) i rp);
       when (rb = 0) (liftE (solver_fail' (bp q)) >>= throw);
       reference ← gets (λs. heap_w32 s rp);
       clause ← gets_the (ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) reference);
       when (clause = NULL) (liftE (solver_fail' (bp q)) >>= throw);
       liftE (do {
         guard (λs. IS_VALID(MsClause_C) s clause);
         condition (λs. mark_C (heap_MsClause_C s clause) = a)
           (modify (λs. heap_MsClause_C_map clause (λ_. mark_C_update (λ_. b) (heap_MsClause_C s clause)) s))
           skip })
     });
     return (i + 1) }"

text ‹The inner loop over the cleaned occurrence list (C lines 307-314).›
definition g2inner :: "MsSimpSolver_C ptr ⇒ MsCRefVec_C ptr ⇒ 32 word ptr ⇒
    (8 word, 64 word, lifted_globals) exn_monad" where
  "g2inner q list refs =
     whileLoop (λj s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
       (λj. do {
          guard (λs. IS_VALID(32 word) s (refs +⇩p uint j));
          reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
          clause ← gets_the (ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) reference);
          when (clause = NULL) (liftE (solver_fail' (bp q)) >>= throw);
          guard (λs. IS_VALID(MsClause_C) s clause);
          condition (λs. mark_C (heap_MsClause_C s clause) = 0)
            (do {
               value ← gets (λs. heap_w32 s (refs +⇩p uint j));
               rb ← liftE (ms_queue_insert' (sque q) value);
               when (rb = 0) (liftE (solver_fail' (bp q)) >>= throw);
               liftE (do {
                 guard (λs. IS_VALID(MsClause_C) s clause);
                 modify (λs. heap_MsClause_C_map clause (λ_. mark_C_update (λ_. 2) (heap_MsClause_C s clause)) s) })
             })
            skip;
          liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list); return (j + 1) })
        }) 0"

abbreviation tcell :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ 64 word ⇒ 32 word ptr" where
  "tcell s q v ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (touched_C (heap_MsSimpSolver_C s q)) +⇩p uint v)"

text ‹The body of the loop over the touched variables (C lines 303-316).›
definition g2body :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "g2body q v = do {
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s q); guard (λs. IS_VALID(32 word) s (tcell s q v)) });
     condition (λs. heap_w32 s (tcell s q v) ≠ 0)
       (do {
          rb ← liftE (ms_simp_clean_occ' q (sint (UCAST(64 → 32 signed) v)));
          when (rb = 0) (throw 0);
          liftE (do {
            guard (λs. IS_VALID(MsSimpSolver_C) s q);
            guard (λs. IS_VALID(MsOccurrence_C) s (MsOccurrenceVec_C.data_C (occurs_C (heap_MsSimpSolver_C s q)) +⇩p uint v)) });
          list ← gets (λs. PTR(MsCRefVec_C) &(MsOccurrenceVec_C.data_C (occurs_C (heap_MsSimpSolver_C s q)) +⇩p uint v→[''refs_C'']));
          guard (λs. IS_VALID(MsCRefVec_C) s list);
          refs ← gets (λs. MsCRefVec_C.data_C (heap_MsCRefVec_C s list));
          j ← g2inner q list refs;
          liftE (do {
            guard (λs. IS_VALID(MsSimpSolver_C) s q);
            guard (λs. IS_VALID(32 word) s (tcell s q v));
            modify (λs. heap_w32_update (λh. h(tcell s q v := 0)) s) })
        })
       skip;
     liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s q); return (v + 1) })
   }"

lemma ms_simp_gather_touched'_unf:
  "ms_simp_gather_touched' q = do {
     guard (λs. IS_VALID(MsSimpSolver_C) s q);
     condition (λs. failed_C (base_C (heap_MsSimpSolver_C s q)) ≠ 0) (return 0)
      (condition (λs. n_touched_C (heap_MsSimpSolver_C s q) = 0) (return 1)
        (do {
           count ← gets_the (ms_queue_size' (sque q));
           finally (do {
             i ← whileLoop (λi s. i < count) (qbody q 0 2) 0;
             v ← whileLoop (λv s. v < MsIntVec_C.size_C (touched_C (heap_MsSimpSolver_C s q))) (g2body q) 0;
             count ← gets_the (ms_queue_size' (sque q));
             i ← whileLoop (λi s. i < count) (qbody q 2 0) 0;
             guard (λs. IS_VALID(MsSimpSolver_C) s q);
             modify (λs. heap_MsSimpSolver_C_map q (λ_. n_touched_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) s);
             throw 1 })
         }))
   }"
  unfolding ms_simp_gather_touched'_def qbody_def g2body_def g2inner_def by (rule refl)

section ‹Heap steps›

subsection ‹Writing a clause mark›

text ‹Copy of ‹solver_rep_clause_mark_write_w2› (Arena_Wf2) for any mark.›
lemma solver_rep_clause_mark_write_m:
  fixes m :: "32 word"
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and r: "r ∈ arefs (ar cs)"
  defines "c ≡ cpt s (sar p) (ar cs) r"
  defines "t ≡ heap_MsClause_C_map c (λ_. mark_C_update (λ_. m) (heap_MsClause_C s c)) s"
  shows "solver_rep t p (cs⦇ar := aupd (ar cs) r (amk m)⦈) ∧ sstep s p {} t"
proof -
  let ?j = "aidx (ar cs) r"
  have j: "?j < length (a_slots (ar cs))" using aidx_props_w2(1)[OF wf r] .
  note ar = solver_rep_arena[OF rep]
  have cr: "clause_rep s c (cl cs r)" using clause_ptr_w2(1)[OF rep wf r] by (simp add: c_def)
  have fl: "clause_fields (heap_MsClause_C s c) (cl cs r)" using cr by (simp add: clause_rep_def)
  have cdef: "c = clause_of (acell s (sar p) ?j)" by (simp add: c_def cpt_def)
  have U: "arena_rep t (sar p) (aupd (ar cs) r (amk m)) ∧ arena_fp t (sar p) = arena_fp s (sar p)"
    unfolding t_def aupd_def amk_def cdef
    by (rule arena_rep_clause_upd[OF ar j])
       (use fl in ‹simp_all add: cdef[symmetric] clause_fields_def cl_def aclause_def›)
  have sp: "ptr_span c ⊆ arena_fp s (sar p)"
    using arena_rep_cpt_w2(2)[OF ar wf r] by (auto simp: c_def clause_fp_def)
  have fr: "lframe (ptr_span c) s t" unfolding t_def by (rule lframe_heap_MsClause_C_map0)
  have ded: "sded p s t" by (rule sd_eq_sded) (simp add: sd_eq_def t_def heap_MsClause_C_map_def)
  have R: "solver_rep t p (cs⦇ar := aupd (ar cs) r (amk m)⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena[OF rep fr _ _ _ _ _ ded, where B="{}" and X="{}"]) (use sp U in ‹auto simp: sfresh_def›)
  have "sstep s p {} t"
    by (rule sstepI[OF fr, of p "{}"]) (use sp cfp_sfp[of s p CAr] R in ‹auto simp: sfresh_def›)
  then show ?thesis using R by simp
qed

lemma nstep_empty: "nstep q {} s t = simp_step q s t"
  by (simp add: nstep_def simp_step_def)

lemma simp_mark_write:
  fixes m :: "32 word"
  assumes r: "sr.simp_rep s q ss" and wf: "arena_wf' (ar (sb ss))" and x: "x ∈ arefs (ar (sb ss))"
  defines "c ≡ cpt s (sar (bp q)) (ar (sb ss)) x"
  defines "t ≡ heap_MsClause_C_map c (λ_. mark_C_update (λ_. m) (heap_MsClause_C s c)) s"
  shows "sr.simp_rep t q (ss⦇sb := (sb ss)⦇ar := aupd (ar (sb ss)) x (amk m)⦈⦈) ∧ simp_step q s t ∧
         lframe (ptr_span c) s t ∧ ptr_span c ∩ sr.sofp s q = {}"
proof -
  note M = solver_rep_clause_mark_write_m[OF sr.simp_rep_base[OF r] wf x, of m, folded c_def t_def]
  have sd: "ssded q s t" by (rule ssdedI) (simp add: t_def heap_MsClause_C_map_def)
  note K = simp_rep_sstepX[OF r conjunct2[OF M] conjunct1[OF M] _ sd]
  have fr: "lframe (ptr_span c) s t" unfolding t_def by (rule lframe_heap_MsClause_C_map0)
  have sp: "ptr_span c ⊆ sfp s (bp q)"
    using arena_rep_cpt_w2(2)[OF solver_rep_arena[OF sr.simp_rep_base[OF r]] wf x] cfp_sfp[of s "bp q" CAr]
    by (auto simp: c_def clause_fp_def)
  show ?thesis using K fr sp sr.simp_rep_sofp_sfp[OF r] by (auto simp: nstep_empty)
qed

subsection ‹Queue insertion›

lemma ms_queue_insert'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_queue_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
    report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_queue_insert'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_insert'_sk]) auto

lemma simp_queue_insert:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "ms_queue_insert' (sque q) x ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := s_queue ss @ [x]⦈) ∧
       (∃A. lframe A s t ∧ A ∩ sr.scfp s q SOcc = {} ∧ A ∩ sfp s (bp q) = {})) ∨
      (res = Result 0 ∧ sr.simp_rep t q ss))⦄"
proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_queue_insert'_sk[OF k]
                               ms_queue_insert'_spec[OF sr_simp_rep_queue[OF r]]]])
  fix res t
  assume P: "sskeep q s0 t ∧
     ((res = Result 1 ∧ queue_rep t (sque q) (s_queue ss @ [x]) ∧
        (∃B. lframe (queue_fp s (sque q) ∪ B) s t ∧ sfresh s (queue_fp s (sque q)) B ∧
             queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B)) ∨
      (res = Result 0 ∧ queue_rep t (sque q) (s_queue ss) ∧ queue_fp t (sque q) = queue_fp s (sque q) ∧
        (∃B. lframe B s t ∧ sfresh s {} B)))"
  have kt: "sskeep q s0 t" using P by blast
  have sd: "ssded q s t" by (rule ssded_sym_trans[OF sskeep_ssded[OF k] sskeep_ssded[OF kt]])
  have gen: "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ simp_step q s t ∧
             (∃A. lframe A s t ∧ A ∩ sr.scfp s q SOcc = {} ∧ A ∩ sfp s (bp q) = {})"
    if fr: "lframe (queue_fp s (sque q) ∪ B) s t" and f: "sfresh s (queue_fp s (sque q)) B"
      and new: "queue_rep t (sque q) Q'" and nfp: "queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B" for B Q'
  proof -
    have fr': "lframe (sr.scfp s q SQue ∪ B ∪ {}) s t" using fr by simp
    have f': "sfresh s (sr.scfp s q SQue) B" using f by simp
    have K: "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    proof (rule sr.simp_rep_comp_step[where c=SQue and X="{}", OF r fr' f' _ _ _ _ _ _ _ sd])
      show "sr.screp t q SQue (ss⦇s_queue := Q'⦈)" using new by simp
      show "sr.scfp t q SQue ⊆ sr.scfp s q SQue ∪ B" using nfp by simp
      show "sr.screp u q c' (ss⦇s_queue := Q'⦈) = sr.screp u q c' ss" if "c' ≠ SQue" for c' u
        using that by (cases c') simp_all
      show "simp_scalars x (ss⦇s_queue := Q'⦈) = simp_scalars x ss" for x
        by (simp add: simp_scalars_def)
    qed simp_all
    have fq: "lframe (sr.scfp s q SQue ∪ B) s t" using fr by simp
    have dO: "(sr.scfp s q SQue ∪ B) ∩ sr.scfp s q SOcc = {}"
    proof (rule frame_sfresh_disj[OF f'])
      show "sr.scfp s q SQue ∩ sr.scfp s q SOcc = {}" using sr.scfp_other_disj[OF r, of SQue SOcc] by simp
      have "sr.scfp s q SOcc ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r, of SOcc] sr.sofp_ssfp[of s q] by blast
      then show "∀x∈sr.scfp s q SOcc. fst (heap_typing s x)" "sr.scfp s q SOcc ∩ stack_free (heap_typing s) = {}"
        using sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] by blast+
    qed
    have dB: "(sr.scfp s q SQue ∪ B) ∩ sfp s (bp q) = {}"
    proof (rule frame_sfresh_disj[OF f'])
      show "sr.scfp s q SQue ∩ sfp s (bp q) = {}" using sr.scfp_sofp[OF r, of SQue] sr.simp_rep_sofp_sfp[OF r] by blast
      have "sfp s (bp q) ⊆ sr.ssfp s q" by (rule sr.sfp_ssfp)
      then show "∀x∈sfp s (bp q). fst (heap_typing s x)" "sfp s (bp q) ∩ stack_free (heap_typing s) = {}"
        using sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] by blast+
    qed
    show ?thesis using K comp_simp_step[OF r fq f'] fq dO dB by blast
  qed
  from P show "sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (ss⦇s_queue := s_queue ss @ [x]⦈) ∧
       (∃A. lframe A s t ∧ A ∩ sr.scfp s q SOcc = {} ∧ A ∩ sfp s (bp q) = {})) ∨
      (res = Result 0 ∧ sr.simp_rep t q ss))"
  proof (elim conjE disjE exE)
    fix B assume "res = Result 1" "queue_rep t (sque q) (s_queue ss @ [x])"
      "lframe (queue_fp s (sque q) ∪ B) s t" "sfresh s (queue_fp s (sque q)) B"
      "queue_fp t (sque q) ⊆ queue_fp s (sque q) ∪ B"
    then show ?thesis using gen kt by blast
  next
    fix B assume a: "res = Result 0" "queue_rep t (sque q) (s_queue ss)"
      "queue_fp t (sque q) = queue_fp s (sque q)" "lframe B s t" "sfresh s {} B"
    have "lframe (queue_fp s (sque q) ∪ B) s t" using a(4) by (rule lframe_mono) blast
    moreover have "sfresh s (queue_fp s (sque q)) B" using a(5) by (rule sfresh_mono) simp_all
    ultimately have "sr.simp_rep t q (ss⦇s_queue := s_queue ss⦈) ∧ simp_step q s t"
      using gen[OF _ _ a(2)] a(3) by blast
    then show ?thesis using a(1) kt by simp
  qed
qed

subsection ‹A stack cell around simplifier steps›

text ‹Like ‹SInput.slot_wrap›, for a 32-bit cell written once (by a frame
  confined to the cell) and then left alone by simplifier steps.›
lemma w32_wrap:
  assumes r0: "sr.simp_rep s q ss0"
    and al: "(ptr, d) ∈ stack_allocs (Suc 0) 𝒮 TYPE(32 word) (heap_typing s)"
    and f2: "lframe (ptr_span ptr) (heap_w32.stack_ptr_acquire (Suc 0) vs ptr d s) s2"
    and ty2: "heap_typing s2 = d"
    and st: "simp_step q s2 u" and ru: "sr.simp_rep u q ssu"
  shows "simp_step q s (heap_w32.stack_ptr_release 1 ptr u) ∧ sr.simp_rep (heap_w32.stack_ptr_release 1 ptr u) q ssu"
proof -
  let ?s1 = "heap_w32.stack_ptr_acquire (Suc 0) vs ptr d s"
  let ?u = "heap_w32.stack_ptr_release 1 ptr u"
  have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using al by simp
  note sfa = stack_alloc_facts[OF al1]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d" using w32_stack_acquire[OF al1, of vs] by simp_all
  have dss: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r0] sfa(2) by blast
  have R1: "sr.simp_rep ?s1 q ss0 ∧ sr.ssfp ?s1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF r0 fr1]) (use dss in blast)
  have R2: "sr.simp_rep s2 q ss0 ∧ sr.ssfp s2 q = sr.ssfp ?s1 q"
    by (rule sr.simp_rep_frame[OF conjunct1[OF R1] f2]) (use dss R1 in blast)
  have rv2: "root_ptr_valid (heap_typing s2) ptr" using sfa(3) ty2 by simp
  have nsb: "typ_uinfo_t TYPE(32 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have y2: "∀x∈ptr_span ptr. x ∉ sr.ssfp s2 q ∧ fst (heap_typing s2 x) ∧ x ∉ stack_free (heap_typing s2)"
    using R1 R2 dss root_ptr_valid_typed[OF rv2] root_valid_not_stack_free[OF rv2 nsb] by blast
  note av = nstep_avoid[OF nstep_simp[OF st, of "{}"] y2]
  have tyu: "∀x∈ptr_span ptr. heap_typing u x = d x" using av ty2 by simp
  have du: "ptr_span ptr ∩ sr.ssfp u q = {}" using av by blast
  have lr: "lframe (ptr_span ptr) u ?u" by (rule w32_stack_release_local[OF al1 tyu])
  have ru': "sr.simp_rep ?u q ssu ∧ sr.ssfp ?u q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF ru lr]) (use du in blast)
  obtain B where b: "sfresh s2 (sr.ssfp s2 q) B" "lframe (sr.ssfp s2 q ∪ B) s2 u" "sr.ssfp u q ⊆ sr.ssfp s2 q ∪ B"
    using st by (auto simp: simp_step_def)
  have e2: "sr.ssfp s2 q = sr.ssfp s q" using R1 R2 by simp
  have tys2: "heap_typing s2 x = heap_typing s x" if "x ∉ ptr_span ptr" for x
    using lframe_typing_out[OF lframe_trans[OF fr1 f2]] that by simp
  have sf: "sfresh s (sr.ssfp s q) (B ∪ ptr_span ptr)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ ptr_span ptr"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span ptr")
      case True then show ?thesis using sfa(2) by blast
    next
      case False
      then have xB: "x ∈ B" and ty: "heap_typing s2 x = heap_typing s x" using x tys2 by auto
      have "x ∈ sr.ssfp s2 q ∨ ¬ fst (heap_typing s2 x) ∨ x ∈ stack_free (heap_typing s2)"
        using b(1) xB by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "x ∈ sr.ssfp s2 q" then show ?thesis using e2 by simp
      next
        assume "¬ fst (heap_typing s2 x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing s2)"
        then show ?thesis using stack_free_pt[of x "heap_typing s2" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have fr: "lframe (sr.ssfp s q ∪ (B ∪ ptr_span ptr)) s ?u"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF fr1 f2] b(2)] lr]]) (use e2 b(3) in blast)
  have "simp_step q s ?u" unfolding simp_step_def using sf fr b(3) e2 ru' by blast
  then show ?thesis using ru' by blast
qed

subsection ‹One step of the first or last loop›

definition qeff :: "sst ⇒ 32 word ⇒ 32 word ⇒ 32 word ⇒ sst" where
  "qeff ss x a b = (if c_mark (cl (sb ss) x) = a then ss⦇sb := (sb ss)⦇ar := aupd (ar (sb ss)) x (amk b)⦈⦈ else ss)"

lemma qbody_spec:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s" and wf: "arena_wf' (ar (sb ss))"
    and il: "unat i < length (s_queue ss)"
  defines "x ≡ s_queue ss ! unat i"
  shows "qbody q a b i ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result (i + 1) ∧ x ∈ arefs (ar (sb ss)) ∧ sr.simp_rep t q (qeff ss x a b)) ∨
      (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  have sts: "sr.ssfp s q ∩ stack_free (heap_typing s) = {}" using sr.simp_rep_stack_disj[OF r] by blast
  show ?thesis
    unfolding qbody_def
    apply runs_to_vcg
    subgoal premises P for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using P(1) by simp
      note sfa = stack_alloc_facts[OF al]
      let ?s1 = "heap_w32.stack_ptr_acquire (Suc 0) vs ptr d s"
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using w32_stack_acquire[OF al, of vs] by simp_all
      have dP: "ptr_span ptr ∩ sr.ssfp s q = {}" using sfa(2) sts by blast
      have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF r A1(1)]) (use dP in blast)
      have k1: "sskeep q s0 ?s1" using sk_acq_w32[OF k al, of vs] by simp
      have vp1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have dq1: "ptr_span ptr ∩ queue_fp ?s1 (sque q) = {}"
        using R1 dP sr.scfp_sofp[OF conjunct1[OF R1], of SQue] sr.sofp_ssfp[of ?s1 q] by auto
      note QG = runs_to_partial_runs_to_fuse[OF ms_queue_get'_sk[OF k1]
                  runs_to_partial_runs_to_fuse[OF ms_queue_get'_ty ms_queue_get'_spec[OF sr_simp_rep_queue[OF conjunct1[OF R1]] conjI[OF vp1 dq1]]]]
      show ?thesis
        apply (rule runs_to_weaken[OF QG])
        subgoal premises Q for res2 s2
        proof -
          have e2: "res2 = Result 1" "heap_w32 s2 ptr = x" "lframe (ptr_span ptr) ?s1 s2" "heap_typing s2 = d" "sskeep q s0 s2"
            using Q il A1(2) by (simp_all add: x_def)
          have R2: "sr.simp_rep s2 q ss ∧ sr.ssfp s2 q = sr.ssfp ?s1 q"
            by (rule sr.simp_rep_frame[OF conjunct1[OF R1] e2(3)]) (use dP R1 in blast)
          note r2 = conjunct1[OF R2]
          note W = w32_wrap[OF r P(1) e2(3) e2(4)]
          have G: "ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (heap_w32 s2 ptr) s2 =
                   Some (if x ∈ arefs (ar (sb ss)) then cpt s2 (sar (bp q)) (ar (sb ss)) x else NULL)"
            unfolding base_arena_ptr e2(2) by (rule clause_get_w2(2)[OF sr.simp_rep_base[OF r2] wf])
          have fin: "sskeep q s0 (heap_w32.stack_ptr_release (Suc 0) ptr u) ∧
                     simp_step q s (heap_w32.stack_ptr_release (Suc 0) ptr u) ∧
                     sr.simp_rep (heap_w32.stack_ptr_release (Suc 0) ptr u) q ssu"
            if "sskeep q s0 u" "simp_step q s2 u" "sr.simp_rep u q ssu" for u ssu
            using W[OF that(2,3)] sk_rel_w32[OF al that(1) k] by simp
          show ?thesis
          proof (cases "x ∈ arefs (ar (sb ss))")
            case True
            let ?c = "cpt s2 (sar (bp q)) (ar (sb ss)) x"
            note CP = clause_ptr_w2[OF sr.simp_rep_base[OF r2] wf True]
            have mk: "mark_C (heap_MsClause_C s2 ?c) = c_mark (cl (sb ss) x)" by (rule clause_fields_read(2)[OF CP(1)])
            note MW = simp_mark_write[OF r2 wf True, of b]
            show ?thesis
              unfolding e2(1)
              apply simp
              apply runs_to_vcg
              apply (rule exI[of _ ?c], rule conjI)
               apply (simp add: G True)
              apply (simp only: CP(2) when_def if_False)
              apply runs_to_vcg
              apply (simp_all only: base_arena_ptr)
              subgoal by (rule CP(3))
              using fin[OF _ conjunct1[OF conjunct2[OF MW]] conjunct1[OF MW]] fin[OF e2(5) simp_step_refl r2] e2(5) True mk
              by (simp_all add: qeff_def sk_upd)
          next
            case False
            show ?thesis
              unfolding e2(1)
              apply simp
              apply runs_to_vcg
              apply (rule exI[of _ NULL], rule conjI)
               apply (simp add: G False)
              apply simp
              apply runs_to_vcg
              apply (rule solver_fail'_sfk_vcg[OF r2 e2(5) simp_step_refl])
              subgoal for t using fin[of t "sfail ss"] sr.SDeadI[of _ q "sfail ss"] by auto
              done
          qed
        qed
        done
    qed
    done
qed

section ‹The loops›

subsection ‹The simplifier state with marks 2›

definition withm :: "sst ⇒ 32 word set ⇒ sst" where
  "withm S M = S⦇sb := (sb S)⦇ar := amarks (ar (sb S)) M⦈⦈"

lemma withm_empty[simp]: "withm S {} = S"
  by (simp add: withm_def)

lemma withm_sel[simp]:
  "s_queue (withm S M) = s_queue S" "s_occ (withm S M) = s_occ S" "s_touched (withm S M) = s_touched S"
  "s_ntouched (withm S M) = s_ntouched S" "s_use_simp (withm S M) = s_use_simp S"
  "failed (sb (withm S M)) = failed (sb S)" "nv (sb (withm S M)) = nv (sb S)"
  "s_frozen (withm S M) = s_frozen S" "s_elim (withm S M) = s_elim S"
  "arefs (ar (sb (withm S M))) = arefs (ar (sb S))"
  "arena_wf' (ar (sb (withm S M))) = arena_wf' (ar (sb S))"
  by (simp_all add: withm_def amarks_wf)

lemma withm_svar_ok[simp]: "svar_ok (withm S M) v = svar_ok S v"
  by (simp add: svar_ok_def)

lemma withm_mark:
  assumes wf: "arena_wf' (ar (sb S))" and x: "x ∈ arefs (ar (sb S))"
  shows "c_mark (cl (sb (withm S M)) x) = (if x ∈ M ∧ omk S x = 0 then 2 else omk S x)"
  using amarks_mark[OF wf x, of M] by (simp add: withm_def cl_def omk_def)

lemma withm_cong:
  assumes wf: "arena_wf' (ar (sb S))"
    and e: "∀r∈arefs (ar (sb S)). (r ∈ M ∧ omk S r = 0) = (r ∈ M' ∧ omk S r = 0)"
  shows "withm S M = withm S M'"
  using amarks_cong[OF _ wf, of M M'] e by (simp add: withm_def omk_def cl_def)

lemma qeff_withm_02:
  assumes wf: "arena_wf' (ar (sb S))" and x: "x ∈ arefs (ar (sb S))"
  shows "qeff (withm S M) x 0 2 = withm S (insert x M)"
proof (cases "x ∉ M ∧ omk S x = 0")
  case True
  have "aupd (amarks (ar (sb S)) M) x (amk 2) = amarks (ar (sb S)) (insert x M)"
    by (rule aupd_amarks_set2[OF wf x]) (use True in ‹simp_all add: omk_def cl_def›)
  then show ?thesis using withm_mark[OF wf x, of M] True by (simp add: qeff_def withm_def)
next
  case False
  have "withm S (insert x M) = withm S M" by (rule withm_cong[OF wf]) (use False in auto)
  then show ?thesis using withm_mark[OF wf x, of M] False by (auto simp: qeff_def)
qed

lemma qeff_withm_20:
  assumes wf: "arena_wf' (ar (sb S))" and x: "x ∈ arefs (ar (sb S))" and n2: "omk S x ≠ 2"
  shows "qeff (withm S M) x 2 0 = withm S (M - {x})"
proof (cases "x ∈ M ∧ omk S x = 0")
  case True
  have "aupd (amarks (ar (sb S)) M) x (amk 0) = amarks (ar (sb S)) (M - {x})"
    by (rule aupd_amarks_set0[OF wf x]) (use True in ‹simp_all add: omk_def cl_def›)
  then show ?thesis using withm_mark[OF wf x, of M] True by (simp add: qeff_def withm_def)
next
  case False
  have "withm S (M - {x}) = withm S M" by (rule withm_cong[OF wf]) (use False in auto)
  then show ?thesis using withm_mark[OF wf x, of M] False n2 by (auto simp: qeff_def)
qed

subsection ‹The first loop›

lemma queue_len_bound2: "queue_rep s qq xs ⟹ length xs < 2^62"
  by (erule queue_repE) (use queue_len_bound in simp)

lemma loop1_spec:
  assumes r: "sr.simp_rep s q S" and k: "sskeep q s0 s" and wf: "arena_wf' (ar (sb S))"
  shows "whileLoop (λi s. i < of_nat (length (s_queue S))) (qbody q 0 2) 0 ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((∃i. res = Result i ∧ set (s_queue S) ⊆ arefs (ar (sb S)) ∧ sr.simp_rep t q (withm S (set (s_queue S)))) ∨
      (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  let ?Q = "s_queue S"
  have lq: "length ?Q < 2^62" using queue_len_bound2[OF sr_simp_rep_queue[OF r]] .
  define I where "I res u ⟷ sskeep q s0 u ∧ simp_step q s u ∧
      ((∃i. res = Result i ∧ unat i ≤ length ?Q ∧ set (take (unat i) ?Q) ⊆ arefs (ar (sb S)) ∧
            sr.simp_rep u q (withm S (set (take (unat i) ?Q)))) ∨
       (res = Exn 0 ∧ sr.SDead u q))" for res :: "(8 word option, 64 word) exception_or_result" and u
  show ?thesis
    apply (rule runs_to_whileLoop[where I = I and R = "measure (λ(i, _). length ?Q - unat i)"])
        apply simp
       apply (simp add: I_def r k)
    subgoal premises P for i u
    proof -
      have ie: "unat i = length ?Q" using P lq by (auto simp: I_def word_less_nat_alt unat_of_nat_eq)
      show ?thesis using P(2) ie by (auto simp: I_def)
    qed
    subgoal premises P for e u using P(1,2) by (auto simp: I_def Result_eq_Exception)
    subgoal premises P for i u
    proof -
      have ru: "sr.simp_rep u q (withm S (set (take (unat i) ?Q)))" and ku: "sskeep q s0 u"
        and su: "simp_step q s u" and sub: "set (take (unat i) ?Q) ⊆ arefs (ar (sb S))"
        using P(2) by (auto simp: I_def)
      have il: "unat i < length ?Q" using P(1) lq by (simp add: word_less_nat_alt unat_of_nat_eq)
      have suc: "unat (i + 1) = Suc (unat i)" using il lq by (metis unatSuc2 word_less_nat_alt P(1) less_is_non_zero_p1)
      show ?thesis
        apply (rule runs_to_weaken[OF qbody_spec[OF ru ku _ , of i 0 2]])
          apply (simp add: wf)
         apply (simp add: il)
        subgoal for res t
          using qeff_withm_02[OF wf, of "?Q ! unat i" "set (take (unat i) ?Q)"] sub suc il
          by (auto simp: I_def take_Suc_conv_app_nth simp_step_trans[OF su])
        done
    qed
    done
qed

subsection ‹The last loop›

lemma loop3_spec:
  assumes r: "sr.simp_rep s q (withm S (set (s_queue S)))" and k: "sskeep q s0 s" and wf: "arena_wf' (ar (sb S))"
    and n2: "∀x∈set (s_queue S). omk S x ≠ 2"
  shows "whileLoop (λi s. i < of_nat (length (s_queue S))) (qbody q 2 0) 0 ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((∃i. res = Result i ∧ sr.simp_rep t q S) ∨ (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  let ?Q = "s_queue S"
  have lq: "length ?Q < 2^62" using queue_len_bound2[OF sr_simp_rep_queue[OF r]] by simp
  define I where "I res u ⟷ sskeep q s0 u ∧ simp_step q s u ∧
      ((∃i. res = Result i ∧ unat i ≤ length ?Q ∧ sr.simp_rep u q (withm S (set ?Q - set (take (unat i) ?Q)))) ∨
       (res = Exn 0 ∧ sr.SDead u q))" for res :: "(8 word option, 64 word) exception_or_result" and u
  show ?thesis
    apply (rule runs_to_whileLoop[where I = I and R = "measure (λ(i, _). length ?Q - unat i)"])
        apply simp
       apply (simp add: I_def r k)
    subgoal premises P for i u
    proof -
      have ie: "unat i = length ?Q" using P lq by (auto simp: I_def word_less_nat_alt unat_of_nat_eq)
      show ?thesis using P(2) ie by (auto simp: I_def)
    qed
    subgoal premises P for e u using P(1,2) by (auto simp: I_def Result_eq_Exception)
    subgoal premises P for i u
    proof -
      have ru: "sr.simp_rep u q (withm S (set ?Q - set (take (unat i) ?Q)))" and ku: "sskeep q s0 u"
        and su: "simp_step q s u"
        using P(2) by (auto simp: I_def)
      have il: "unat i < length ?Q" using P(1) lq by (simp add: word_less_nat_alt unat_of_nat_eq)
      have suc: "unat (i + 1) = Suc (unat i)" using il lq by (metis unatSuc2 word_less_nat_alt P(1) less_is_non_zero_p1)
      have dm: "set ?Q - set (take (unat i) ?Q) - {?Q ! unat i} = set ?Q - set (take (Suc (unat i)) ?Q)"
        using il by (auto simp: take_Suc_conv_app_nth)
      show ?thesis
        apply (rule runs_to_weaken[OF qbody_spec[OF ru ku _ , of i 2 0]])
          apply (simp add: wf)
         apply (simp add: il)
        subgoal for res t
          using qeff_withm_20[OF wf, of "?Q ! unat i" "set ?Q - set (take (unat i) ?Q)"] n2 nth_mem[OF il] suc il dm
          by (auto simp: I_def simp_step_trans[OF su])
        done
    qed
    done
qed

subsection ‹More heap steps›

text ‹A frame away from the occurrence table keeps its struct and the
  ‹refs› vector struct of an entry.›
lemma occ_frame_eq:
  assumes r: "sr.simp_rep u q ss" and fr: "lframe A u t" and d: "A ∩ sr.scfp u q SOcc = {}"
    and v: "v < length (s_occ ss)"
  shows "heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C u (socc q) ∧
         heap_MsCRefVec_C t (oref u (socc q) v) = heap_MsCRefVec_C u (oref u (socc q) v)"
proof -
  note o = sr_simp_rep_occ[OF r]
  have e: "sr.scfp u q SOcc = occ_fp u (socc q)" by simp
  have a: "ptr_span (socc q) ⊆ occ_fp u (socc q)" by (rule occ_fp_span)
  have b: "ptr_span (oref u (socc q) v) ⊆ occ_fp u (socc q)"
    using oref_span_blk[of v u "socc q"] occ_rep_cap[OF o] v occ_fp_occv[of u "socc q"]
    by (auto simp: occv.fp_def)
  show ?thesis
    using heap_MsOccurrenceVec_C_lframe[OF fr] heap_MsCRefVec_C_lframe'[OF fr] a b d e by blast
qed

text ‹Copy of ‹Simp_Lifecycle.simp_rep_frozen_write› for ‹touched›.›
lemma siget_touched_other: "f ≠ STouched ⟹ siget f (ss⦇s_touched := xs⦈) = siget f ss"
  by (cases f) simp_all

lemma simp_rep_touched_write:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (s_touched ss)"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q STouched)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "IS_VALID(32 word) s p ∧ sr.simp_rep t q (ss⦇s_touched := (s_touched ss)[nat k := sint y]⦈) ∧
         simp_step q s t"
proof -
  let ?ss = "ss⦇s_touched := (s_touched ss)[nat k := sint y]⦈"
  have ir: "irep s (sivp q STouched) (s_touched ss)" using sr.simp_rep_ivec[OF r, of STouched] by simp
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  have fr: "lframe (sr.scfp s q (SV STouched) ∪ {} ∪ {}) s t"
    using lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF W]]]]] W
    by (simp add: int.fp_def) blast
  have f: "sfresh s (sr.scfp s q (SV STouched)) {}" by (simp add: sfresh_def)
  have k1: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV STouched" and X="{}", OF r fr f])
    show "sr.screp t q (SV STouched) ?ss" using W by simp
    show "sr.scfp t q (SV STouched) ⊆ sr.scfp s q (SV STouched) ∪ {}" using W by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SV STouched" for c' u
      using that by (cases c') (auto simp: siget_touched_other)
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "simp_step q s t" using comp_simp_step[OF r _ f, of t] fr k1 by simp
  show ?thesis using W k1 st by simp
qed

lemma clean_occ_eff_withm:
  assumes wf: "arena_wf' (ar (sb S))" and v: "v < length (s_occ S)"
    and a: "set (fst (s_occ S ! v)) ⊆ arefs (ar (sb S))"
  shows "clean_occ_eff (withm S M) v = withm (clean_occ_eff S v) M"
proof -
  have "filter (occ_keep (withm S M)) (fst (s_occ S ! v)) = filter (occ_keep S) (fst (s_occ S ! v))"
  proof (rule filter_cong[OF refl])
    fix x assume "x ∈ set (fst (s_occ S ! v))"
    then have x: "x ∈ arefs (ar (sb S))" using a by blast
    show "occ_keep (withm S M) x = occ_keep S x"
      using amarks_ne1[OF wf x, of M] by (simp add: occ_keep_def withm_def cl_def)
  qed
  then show ?thesis by (simp add: clean_occ_eff_def withm_def)
qed

lemma withm_upd:
  "(withm S M)⦇s_queue := Q⦈ = withm (S⦇s_queue := Q⦈) M"
  "(withm S M)⦇s_touched := T⦈ = withm (S⦇s_touched := T⦈) M"
  "(withm S M)⦇s_ntouched := n⦈ = withm (S⦇s_ntouched := n⦈) M"
  by (simp_all add: withm_def)

lemma withm_aupd2:
  assumes wf: "arena_wf' (ar (sb S))" and x: "x ∈ arefs (ar (sb S))" and m: "omk S x = 0" and nm: "x ∉ M"
  shows "(withm S M)⦇sb := (sb (withm S M))⦇ar := aupd (ar (sb (withm S M))) x (amk 2)⦈⦈ = withm S (insert x M)"
  using aupd_amarks_set2[OF wf x _ nm] m by (simp add: withm_def omk_def cl_def)

text ‹Under ‹swf› no clause has mark 2.›
lemma swf_mark_ne2:
  assumes w: "swf H R X Z cs" and x: "x ∈ arefs (ar cs)"
  shows "c_mark (cl cs x) ≠ 2"
proof -
  have s5: "SW5 R X Z cs" by (rule swfD(6)[OF w])
  note S = s5[unfolded SW5_def]
  have wf: "arena_wf' (ar cs)" using S by (elim conjE)
  have nr: "∀s∈set (a_slots (ar cs)). ¬ s_reloced s" using S by (elim conjE)
  have al: "{r. alive (ar cs) r} = db_refs (Simp_State.drop_refs R cs) ∪ X ∪ Z" using S by (elim conjE)
  have m0: "∀r∈db_refs (Simp_State.drop_refs R cs). c_mark (cl cs r) = 0"
  proof
    fix r assume "r ∈ db_refs (Simp_State.drop_refs R cs)"
    moreover have "∀r∈db_refs (Simp_State.drop_refs R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0" using S by (elim conjE)
    ultimately show "c_mark (cl cs r) = 0" by blast
  qed
  have mX: "∀r∈X. c_mark (cl cs r) = 0"
  proof
    fix r assume "r ∈ X"
    moreover have "∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0" using S by (elim conjE)
    ultimately show "c_mark (cl cs r) = 0" by blast
  qed
  have m1: "∀s∈set (a_slots (ar cs)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1" using S by (elim conjE)
  note ap = aidx_props_w2[OF wf x]
  let ?s = "a_slots (ar cs) ! aidx (ar cs) x"
  have sin: "?s ∈ set (a_slots (ar cs))" using ap(1) by simp
  have cl: "cl cs x = s_cl ?s" by (simp add: cl_def aclause_def)
  show ?thesis
  proof (cases "s_freed ?s ∨ s_ref ?s ∈ Z")
    case True then show ?thesis using m1 sin cl by auto
  next
    case False
    have "alive (ar cs) x" using x False nr sin by (simp add: alive_def)
    then have "x ∈ db_refs (Simp_State.drop_refs R cs) ∪ X ∪ Z" using al by blast
    moreover have "x ∉ Z" using False ap(2) by simp
    ultimately show ?thesis using m0 mX by auto
  qed
qed


subsection ‹The inner loop›

lemma inner_spec:
  assumes r: "sr.simp_rep u0 q (withm S (set (s_queue S)))" and k: "sskeep q s0 u0"
    and wf: "arena_wf' (ar (sb S))" and vl: "v < length (s_occ S)"
    and La: "set (fst (s_occ S ! v)) ⊆ arefs (ar (sb S))"
  defines "L ≡ fst (s_occ S ! v)" and "lp ≡ oref u0 (socc q) v"
  defines "Gq ≡ λn. gq (omk S) (s_queue S) (take n L)"
  shows "g2inner q lp (MsCRefVec_C.data_C (heap_MsCRefVec_C u0 lp)) ∙ u0 ⦃λres t. sskeep q s0 t ∧ simp_step q u0 t ∧
     ((∃j. res = Result j ∧ sr.simp_rep t q (withm (S⦇s_queue := Gq (length L)⦈) (set (Gq (length L))))) ∨
      (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  let ?D = "MsCRefVec_C.data_C (heap_MsCRefVec_C u0 lp)"
  let ?St = "λn. withm (S⦇s_queue := Gq n⦈) (set (Gq n))"
  have ce: "cref.rep u0 lp L" using occ_rep_entry[OF sr_simp_rep_occ[OF r]] vl by (simp add: L_def lp_def)
  have sz0: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u0 lp)) = length L" using cref.rep_len[OF ce] by simp
  define I where "I res u ⟷ sskeep q s0 u ∧ simp_step q u0 u ∧
      ((∃j. res = Result j ∧ unat j ≤ length L ∧ sr.simp_rep u q (?St (unat j)) ∧
            heap_MsOccurrenceVec_C u (socc q) = heap_MsOccurrenceVec_C u0 (socc q) ∧
            heap_MsCRefVec_C u lp = heap_MsCRefVec_C u0 lp) ∨
       (res = Exn 0 ∧ sr.SDead u q))" for res :: "(8 word option, 64 word) exception_or_result" and u
  have Gq0: "?St 0 = withm S (set (s_queue S))" by (simp add: Gq_def)
  show ?thesis
    unfolding g2inner_def
    apply (rule runs_to_whileLoop[where I = I and R = "measure (λ(j, _). length L - unat j)"])
        apply simp
       apply (simp add: I_def r k Gq0)
    subgoal premises P for j u
    proof -
      have "unat j = length L" using P sz0 by (auto simp: I_def word_less_nat_alt not_less)
      then show ?thesis using P(2) by (auto simp: I_def)
    qed
    subgoal premises P for e u using P(1,2) by (auto simp: I_def Result_eq_Exception)
    subgoal premises P for j u
    proof -
      have ku: "sskeep q s0 u" and su: "simp_step q u0 u" and jl0: "unat j ≤ length L"
        and ru: "sr.simp_rep u q (?St (unat j))"
        and ho: "heap_MsOccurrenceVec_C u (socc q) = heap_MsOccurrenceVec_C u0 (socc q)"
        and hl: "heap_MsCRefVec_C u lp = heap_MsCRefVec_C u0 lp"
        using P(2) by (auto simp: I_def)
      have jl: "unat j < length L" using P(1) hl sz0 by (simp add: word_less_nat_alt)
      have suc: "unat (j + 1) = Suc (unat j)" using P(1) by (metis unatSuc2 less_is_non_zero_p1)
      let ?Sj = "S⦇s_queue := Gq (unat j)⦈" and ?Mj = "set (Gq (unat j))"
      have lpu: "oref u (socc q) v = lp" using ho by (simp add: lp_def)
      have "cref.rep u (oref u (socc q) v) L" using occ_rep_entry[OF sr_simp_rep_occ[OF ru], of v] vl by (simp add: L_def)
      then have ceu: "cref.rep u lp L" unfolding lpu .
      have Du: "MsCRefVec_C.data_C (heap_MsCRefVec_C u lp) = ?D" using hl by simp
      have cap: "unat j < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C u lp))" using cref.rep_cap[OF ceu] jl by simp
      have cv: "IS_VALID(32 word) u (?D +⇩p uint j)"
        using cref.rep_cell_valid[OF ceu cap] Du unfolding uint_nat by simp
      have cval: "heap_w32 u (?D +⇩p uint j) = L ! unat j"
        using cref.rep_cell_val[OF ceu jl] Du unfolding uint_nat by simp
      let ?x = "L ! unat j"
      have xa: "?x ∈ arefs (ar (sb S))" using La jl by (auto simp: L_def)
      have wfj: "arena_wf' (ar (sb (?St (unat j))))" using wf by simp
      have xaj: "?x ∈ arefs (ar (sb (?St (unat j))))" using xa by simp
      note rbu = sr.simp_rep_base[OF ru]
      let ?c = "cpt u (sar (bp q)) (ar (sb (?St (unat j)))) ?x"
      note CP = clause_ptr_w2[OF rbu wfj xaj]
      have Gx: "ms_arena_get' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (heap_w32 u (?D +⇩p uint j)) u = Some ?c"
        unfolding base_arena_ptr cval using clause_get_w2(2)[OF rbu wfj, of ?x] xaj by simp
      have om: "omk ?Sj = omk S" by (simp add: omk_def fun_eq_iff)
      have mk: "mark_C (heap_MsClause_C u ?c) = (if ?x ∈ ?Mj ∧ omk S ?x = 0 then 2 else omk S ?x)"
        using clause_fields_read(2)[OF CP(1)] withm_mark[of ?Sj ?x ?Mj] wf xa om by simp
      have Gs: "Gq (Suc (unat j)) = (if omk S ?x = 0 ∧ ?x ∉ ?Mj then Gq (unat j) @ [?x] else Gq (unat j))"
        using jl by (simp add: Gq_def take_Suc_conv_app_nth gq_snoc Let_def)
      show ?thesis
        apply runs_to_vcg
         apply (rule cv)
        apply (rule exI[of _ ?c], rule conjI, rule Gx)
        apply (simp only: CP(2) when_def if_False cval)
        apply runs_to_vcg
        apply (simp_all only: base_arena_ptr)
        subgoal by (rule CP(3))
        subgoal premises M0
        proof -
          have m0: "omk S ?x = 0" "?x ∉ ?Mj" using M0 mk by (auto split: if_splits)
          have vlj: "v < length (s_occ (?St (unat j)))" using vl by simp
          show ?thesis
            apply (simp only: cval)
            apply (rule runs_to_weaken[OF simp_queue_insert[OF ru ku, of ?x]])
            subgoal premises Q for res t1
            proof -
              have k1: "sskeep q s0 t1" and st1: "simp_step q u t1" using Q by auto
              from Q consider (ok) "res = Result 1" "sr.simp_rep t1 q ((?St (unat j))⦇s_queue := s_queue (?St (unat j)) @ [?x]⦈)"
                  "∃A. lframe A u t1 ∧ A ∩ sr.scfp u q SOcc = {} ∧ A ∩ sfp u (bp q) = {}"
                | (fl) "res = Result 0" "sr.simp_rep t1 q (?St (unat j))" by blast
              then show ?thesis
              proof cases
                case fl
                show ?thesis
                  unfolding fl(1)
                  apply simp
                  apply runs_to_vcg
                  apply (rule solver_fail'_sfk_vcg[OF fl(2) k1 simp_step_trans[OF su st1]])
                  subgoal for t by (auto simp: I_def)
                  done
              next
                case ok
                obtain A where fA: "lframe A u t1" "A ∩ sr.scfp u q SOcc = {}" "A ∩ sfp u (bp q) = {}"
                  using ok(3) by blast
                let ?S1 = "S⦇s_queue := Gq (unat j) @ [?x]⦈"
                let ?ss1 = "withm ?S1 ?Mj"
                have r1: "sr.simp_rep t1 q ?ss1" using ok(2) by (simp add: withm_upd)
                have spa: "ptr_span (sar (bp q)) ⊆ sfp u (bp q)"
                  using arena_span_sub[of "sar (bp q)" u] cfp_sfp[of u "bp q" CAr] by simp
                have ha: "heap_MsArena_C t1 (sar (bp q)) = heap_MsArena_C u (sar (bp q))"
                  by (rule heap_MsArena_C_lframe[OF fA(1)]) (use spa fA(3) in blast)
                have wf1: "arena_wf' (ar (sb ?ss1))" and xa1: "?x ∈ arefs (ar (sb ?ss1))" using wf xa by simp_all
                have cc: "cpt t1 (sar (bp q)) (ar (sb ?ss1)) ?x = ?c"
                  using cpt_heap_eq[OF ha] by (simp add: withm_def)
                note MW = simp_mark_write[OF r1 wf1 xa1, of 2, unfolded cc]
                let ?t2 = "heap_MsClause_C_map ?c (λ_. mark_C_update (λ_. 2) (heap_MsClause_C t1 ?c)) t1"
                have e2: "?ss1⦇sb := (sb ?ss1)⦇ar := aupd (ar (sb ?ss1)) ?x (amk 2)⦈⦈ = ?St (Suc (unat j))"
                proof -
                  have "?ss1⦇sb := (sb ?ss1)⦇ar := aupd (ar (sb ?ss1)) ?x (amk 2)⦈⦈ = withm ?S1 (insert ?x ?Mj)"
                    by (rule withm_aupd2) (use wf xa m0 in ‹simp_all add: omk_def›)
                  then show ?thesis using Gs m0 by simp
                qed
                have R2: "sr.simp_rep ?t2 q (?St (Suc (unat j)))" and st2: "simp_step q t1 ?t2"
                  and fr2: "lframe (ptr_span ?c) t1 ?t2" and d2: "ptr_span ?c ∩ sr.sofp t1 q = {}"
                  using MW e2 by simp_all
                have vc1: "IS_VALID(MsClause_C) t1 ?c" using clause_ptr_w2(3)[OF sr.simp_rep_base[OF r1] wf1 xa1] cc by simp
                note h1 = occ_frame_eq[OF ru fA(1) fA(2) vlj]
                have lp1: "oref t1 (socc q) v = lp" using h1 lpu by simp
                have d2': "ptr_span ?c ∩ sr.scfp t1 q SOcc = {}" using d2 sr.scfp_sofp[OF r1, of SOcc] by blast
                note h2 = occ_frame_eq[OF r1 fr2 d2', of v]
                have ho2: "heap_MsOccurrenceVec_C ?t2 (socc q) = heap_MsOccurrenceVec_C u0 (socc q)"
                  and hl2: "heap_MsCRefVec_C ?t2 lp = heap_MsCRefVec_C u0 lp"
                  using h1 h2 lp1 lpu ho hl vl by simp_all
                have lp2: "oref ?t2 (socc q) v = lp" using ho2 by (simp add: lp_def)
                have "cref.rep ?t2 (oref ?t2 (socc q) v) L"
                  using occ_rep_entry[OF sr_simp_rep_occ[OF R2], of v] vl by (simp add: L_def)
                then have vl2: "IS_VALID(MsCRefVec_C) ?t2 lp" using cref.rep_valid lp2 by metis
                have I2: "I (Result (j + 1)) ?t2"
                  using R2 ho2 hl2 suc jl k1 simp_step_trans[OF simp_step_trans[OF su st1] st2]
                  by (simp add: I_def sk_upd)
                show ?thesis
                  unfolding ok(1)
                  apply simp
                  apply runs_to_vcg
                  using vc1 vl2 I2 suc jl by simp_all
              qed
            qed
            done
        qed
        subgoal by (rule cref.rep_valid[OF ceu])
        subgoal using mk Gs suc jl ku su ru ho hl by (auto simp: I_def split: if_splits)
        subgoal using suc jl by simp
        done
    qed
    done
qed

subsection ‹One step of the loop over the touched variables›

lemma simp_wf_occ_arena_wf: "simp_wf_occ H F R X Z S ⟹ arena_wf' (ar (sb S))"
  using swfD(6)[OF simp_wf_occD(2)] by (simp add: SW5_def)

lemma g2body_spec:
  assumes r: "sr.simp_rep s q (withm Sv (set (s_queue Sv)))" and k: "sskeep q s0 s"
    and w: "simp_wf_occ H F R X Z Sv" and u: "s_use_simp Sv"
    and vt: "unat v < length (s_touched Sv)" and tl: "length (s_touched Sv) < 2^31"
  shows "g2body q v ∙ s ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
     ((res = Result (v + 1) ∧ (s_touched Sv ! unat v ≠ 0 ⟶ unat v < length (s_occ Sv)) ∧
       sr.simp_rep t q (withm (gstep Sv (unat v)) (set (s_queue (gstep Sv (unat v)))))) ∨
      (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  let ?M = "set (s_queue Sv)"
  have wf: "arena_wf' (ar (sb Sv))" by (rule simp_wf_occ_arena_wf[OF w])
  have uv: "uint v = int (unat v)" by (rule uint_nat)
  have nu: "nat (uint v) = unat v" by (rule nat_uint_eq)
  let ?tp = "λs. PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q STouched)) +⇩p uint v)"
  have tv: "IS_VALID(32 word) s (?tp s) ∧ (heap_w32 s (?tp s) = 0 ⟷ s_touched Sv ! unat v = 0)"
    using simp_rep_scell[OF r, of "uint v" STouched, unfolded nu] vt by force
  have vq: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  show ?thesis
    unfolding g2body_def
    apply runs_to_vcg
    subgoal by (rule vq)
    subgoal using tv by simp
    defer
    subgoal by (rule vq)
    subgoal by (rule k)
    subgoal using tv by simp
    subgoal using tv r by (simp add: gstep_def)
    subgoal premises P
    proof -
      have tn: "s_touched Sv ! unat v ≠ 0" using P tv by simp
      have vb: "sint (UCAST(64 → 32 signed) v) = int (unat v)" by (rule sint_ucast_64_s32) (use vt tl in simp)
      have cr: "cread_ok (sb (withm Sv ?M))" by (rule arena_wf'_cread_ok) (simp add: wf)
      have pres: "svar_ok (withm Sv ?M) (int (unat v)) ⟹ nat (int (unat v)) < length (s_occ (withm Sv ?M)) ⟹
            ∀x∈set (fst (s_occ (withm Sv ?M) ! nat (int (unat v)))). x ∈ arefs (ar (sb (withm Sv ?M)))"
        using simp_wf_occ_refs[OF w u, of "unat v"] by simp
      have u31: "unat v < 2^31" using vt tl by linarith
      have vb2: "int (unat v) < 2^31" using of_nat_less_iff[of "unat v" "2^31", where 'a=int] u31 by simp
      note CO = runs_to_partial_runs_to_fuse[OF ms_simp_clean_occ'_sk[OF k] ms_simp_clean_occ'_spec[OF r vb2 cr pres]]
      show ?thesis
        unfolding vb
        apply (rule runs_to_weaken[OF CO])
          apply blast
         apply blast
        subgoal premises Q for res t1
        proof (cases "svar_ok Sv (int (unat v)) ∧ unat v < length (s_occ Sv)")
          case False
          have e: "res = Result 0" and k1: "sskeep q s0 t1" and sf: "sfailed q (withm Sv ?M) s t1"
            using Q False by auto
          show ?thesis
            unfolding e using k1 sf by (simp add: sfailed_def)
        next
          case True
          let ?S1 = "clean_occ_eff Sv (unat v)"
          have vl: "unat v < length (s_occ Sv)" using True by simp
          have La0: "set (fst (s_occ Sv ! unat v)) ⊆ arefs (ar (sb Sv))" using simp_wf_occ_refs[OF w u vl] by blast
          have e1: "clean_occ_eff (withm Sv ?M) (unat v) = withm ?S1 ?M" by (rule clean_occ_eff_withm[OF wf vl La0])
          have e: "res = Result 1" and k1: "sskeep q s0 t1" and st1: "simp_step q s t1"
            and r1': "sr.simp_rep t1 q (clean_occ_eff (withm Sv ?M) (unat v))"
            using Q True by auto
          have r1: "sr.simp_rep t1 q (withm ?S1 (set (s_queue ?S1)))" using r1' e1 by (simp add: clean_occ_eff_def)
          have w1: "simp_wf_occ H F R X Z ?S1" by (rule simp_wf_occ_clean_occ[OF w vl])
          have vl1: "unat v < length (s_occ ?S1)" using vl by (simp add: clean_occ_eff_def)
          have La1: "set (fst (s_occ ?S1 ! unat v)) ⊆ arefs (ar (sb ?S1))"
            using simp_wf_occ_refs[OF w1 _ vl1] u by (auto simp: clean_occ_eff_def)
          have wf1: "arena_wf' (ar (sb ?S1))" using wf by (simp add: clean_occ_eff_def)
          note o1 = sr_simp_rep_occ[OF r1]
          have cap1: "unat v < ocap t1 (socc q)" using occ_rep_cap[OF o1] vl1 by simp
          have ocv: "IS_VALID(MsOccurrence_C) t1 (odata t1 (socc q) +⇩p int (unat v))" by (rule occ_cell_valid[OF o1 cap1])
          have olv: "IS_VALID(MsCRefVec_C) t1 (oref t1 (socc q) (unat v))" by (rule oref_valid[OF o1 cap1])
          note IN = inner_spec[OF r1 k1 wf1 vl1 La1]
          let ?L = "fst (s_occ ?S1 ! unat v)"
          let ?Gq = "gq (omk ?S1) (s_queue ?S1) (take (length ?L) ?L)"
          have geq: "?S1⦇s_queue := ?Gq, s_touched := (s_touched ?S1)[unat v := 0]⦈ = gstep Sv (unat v)"
            using tn by (simp add: gstep_def clean_occ_eff_def omk_occ)
          show ?thesis
            unfolding e
            apply simp
            apply runs_to_vcg
            subgoal by (rule sr.simp_rep_valid[OF r1])
            subgoal using ocv[folded uv] by simp
            subgoal using olv[folded uv] by simp
            apply (simp only: uv)
            apply (rule runs_to_weaken[OF IN])
            subgoal premises Q2 for res2 t2
            proof -
              from Q2 consider (ok) j where "res2 = Result j" "sskeep q s0 t2" "simp_step q t1 t2"
                  "sr.simp_rep t2 q (withm (?S1⦇s_queue := ?Gq⦈) (set ?Gq))"
                | (fl) "res2 = Exn 0" "sskeep q s0 t2" "simp_step q t1 t2" "sr.SDead t2 q" by blast
              then show ?thesis
              proof cases
                case fl
                then show ?thesis using simp_step_trans[OF st1] by simp
              next
                case ok
                have tl2: "nat (uint v) < length (s_touched (withm (?S1⦇s_queue := ?Gq⦈) (set ?Gq)))"
                  using vt nu by (simp add: clean_occ_eff_def)
                note TW = simp_rep_touched_write[OF ok(4) uint_ge_0 tl2, of 0, unfolded nu]
                let ?t3 = "heap_w32_update (λf. f(?tp t2 := 0)) t2"
                have eqf: "(withm (?S1⦇s_queue := ?Gq⦈) (set ?Gq))⦇s_touched :=
                     (s_touched (withm (?S1⦇s_queue := ?Gq⦈) (set ?Gq)))[unat v := sint (0::32 word)]⦈ =
                   withm (gstep Sv (unat v)) (set (s_queue (gstep Sv (unat v))))"
                proof -
                  have qq: "s_queue (gstep Sv (unat v)) = ?Gq" using arg_cong[OF geq, of s_queue] by simp
                  show ?thesis unfolding qq geq[symmetric] by (simp add: withm_def)
                qed
                have r3: "sr.simp_rep ?t3 q (withm (gstep Sv (unat v)) (set (s_queue (gstep Sv (unat v)))))"
                  using conjunct1[OF conjunct2[OF TW]] unfolding eqf .
                have st3: "simp_step q s ?t3" by (rule simp_step_trans[OF simp_step_trans[OF st1 ok(3)] conjunct2[OF conjunct2[OF TW]]])
                have pv2: "IS_VALID(32 word) t2 (?tp t2)" by (rule conjunct1[OF TW])
                have k3: "sskeep q s0 ?t3" using ok(2) by (simp add: sk_upd)
                show ?thesis
                  unfolding ok(1)
                  apply simp
                  apply runs_to_vcg
                  using sr.simp_rep_valid[OF ok(4)] pv2 r3 st3 k3 vl sr.simp_rep_valid[OF r3] by simp_all
              qed
            qed
            done
        qed
        done
    qed
    done
qed

subsection ‹The loop over the touched variables›

lemma loop2_spec:
  assumes r: "sr.simp_rep s q (withm S (set (s_queue S)))" and k: "sskeep q s0 s"
    and w: "simp_wf_occ H F R X Z S" and u: "s_use_simp S" and tl: "length (s_touched S) < 2^31"
  defines "Sf ≡ foldl gstep S [0..<length (s_touched S)]"
  shows "whileLoop (λv s. v < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''touched_C''])))) (g2body q) 0 ∙ s
     ⦃λres t. sskeep q s0 t ∧ simp_step q s t ∧
       ((∃v. res = Result v ∧ simp_wf_occ H F R X Z Sf ∧ sr.simp_rep t q (withm Sf (set (s_queue Sf)))) ∨
        (res = Exn 0 ∧ sr.SDead t q))⦄"
proof -
  let ?T = "s_touched S"
  let ?V = "λn. foldl gstep S [0..<n]"
  define I where "I res u ⟷ sskeep q s0 u ∧ simp_step q s u ∧
      ((∃v. res = Result v ∧ unat v ≤ length ?T ∧ simp_wf_occ H F R X Z (?V (unat v)) ∧
            sr.simp_rep u q (withm (?V (unat v)) (set (s_queue (?V (unat v)))))) ∨
       (res = Exn 0 ∧ sr.SDead u q))" for res :: "(8 word option, 64 word) exception_or_result" and u
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(q→[''touched_C''])))) = length ?T"
    if "sr.simp_rep u q (withm (?V n) M)" for u n M
    using simp_rep_sivec_len[OF that, of STouched] by simp
  show ?thesis
    apply (rule runs_to_whileLoop[where I = I and R = "measure (λ(v, _). length ?T - unat v)"])
        apply simp
       apply (simp add: I_def r k w)
    subgoal premises P for v u
    proof -
      obtain v' where P2: "Result v = Result v'" "unat v' ≤ length ?T" "simp_wf_occ H F R X Z (?V (unat v'))"
        "sr.simp_rep u q (withm (?V (unat v')) (set (s_queue (?V (unat v')))))" "sskeep q s0 u" "simp_step q s u"
        using P(2) by (auto simp: I_def)
      have "unat v = length ?T" using P(1) P2 sz[OF P2(4)] by (simp add: word_less_nat_alt not_less)
      then show ?thesis using P2 by (auto simp: Sf_def)
    qed
    subgoal premises P for e u using P(1,2) by (auto simp: I_def Result_eq_Exception)
    subgoal premises P for v u
    proof -
      have ku: "sskeep q s0 u" and su: "simp_step q s u" and vl0: "unat v ≤ length ?T"
        and wv: "simp_wf_occ H F R X Z (?V (unat v))"
        and ru: "sr.simp_rep u q (withm (?V (unat v)) (set (s_queue (?V (unat v)))))"
        using P(2) by (auto simp: I_def)
      have vt: "unat v < length ?T" using P(1) sz[OF ru] by (simp add: word_less_nat_alt)
      have suc: "unat (v + 1) = Suc (unat v)" using P(1) by (metis unatSuc2 less_is_non_zero_p1)
      have u': "s_use_simp (?V (unat v))" using u by simp
      have vt': "unat v < length (s_touched (?V (unat v)))" using vt by simp
      have tl': "length (s_touched (?V (unat v))) < 2^31" using tl by simp
      have VS: "?V (Suc (unat v)) = gstep (?V (unat v)) (unat v)" by simp
      show ?thesis
        apply (rule runs_to_weaken[OF g2body_spec[OF ru ku wv u' vt' tl']])
        subgoal for res t
          using simp_wf_occ_gstep[OF wv u', of "unat v"] suc vt VS
          by (auto simp: I_def simp_step_trans[OF su] simp del: foldl_Cons upt_Suc)
        done
    qed
    done
qed

section ‹‹ms_simp_gather_touched››

lemma screp_ntouched: "sr.screp u q c (ss⦇s_ntouched := n⦈) = sr.screp u q c ss"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) simp_all
qed simp_all

text ‹‹solver->n_touched = 0›.›
lemma ntouched_write:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. n_touched_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_ntouched := 0⦈) ∧ simp_step q s t ∧ (sdisj q s ⟶ sdisj q t)"
proof -
  have ae: "saddr_eq (n_touched_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note keq = heap_MsSimpSolver_C_map_keep[OF ae]
  have sc: "simp_scalars (n_touched_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) (ss⦇s_ntouched := 0⦈)"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have k: "sr.simp_rep t q (ss⦇s_ntouched := 0⦈) ∧ sr.ssfp t q = sr.ssfp s q"
    unfolding t_def by (rule sr.simp_rep_scalar_write[OF r ae sc _ screp_ntouched]) simp_all
  have fr: "lframe {ptr_val q} s t" unfolding t_def keq by (rule lframe_ded_simp0)
  have st: "simp_step q s t"
    by (rule simp_stepI[OF fr]) (use sr.span_ssfp[of q s] ptr_span_self[of q] k in auto)
  have "sdisj q s ⟹ sdisj q t" unfolding t_def keq by (simp add: sdisj_def)
  then show ?thesis using k st by blast
qed

theorem ms_simp_gather_touched'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and w: "simp_wf_occ H F R X Z ss"
    and u: "s_ntouched ss ≠ 0 ⟹ s_use_simp ss" and tl: "length (s_touched ss) < 2^31"
  shows "ms_simp_gather_touched' q ∙ s ⦃λres t. sdisj q t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ ¬ failed (sb ss) ∧ sr.simp_rep t q (gather_eff ss) ∧ simp_wf_occ H F R X Z (gather_eff ss)) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have k0: "sskeep q s s" by (rule sskeep_refl[OF sd])
  have vq: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have fl: "(failed_C (base_C (heap_MsSimpSolver_C s q)) ≠ 0) = failed (sb ss)"
    using simp_rep_failed[OF r] by (simp add: simp_heap_base)
  have nt: "(n_touched_C (heap_MsSimpSolver_C s q) = 0) = (s_ntouched ss = 0)"
    using sr.simp_rep_scalars_heap[OF r] by (auto simp: simp_scalars_def)
  have wf: "arena_wf' (ar (sb ss))" by (rule simp_wf_occ_arena_wf[OF w])
  show ?thesis
    unfolding ms_simp_gather_touched'_unf
    apply runs_to_vcg
    subgoal by (rule vq)
    subgoal by (rule sd)
    subgoal using sr.SDeadI[OF r] simp_rep_failed[OF r] by simp
    subgoal by (rule sd)
    subgoal using simp_rep_failed[OF r] by simp
    subgoal using r nt by (simp add: gather_eff_def)
    subgoal using w nt by (simp add: gather_eff_def)
    apply (rule exI[of _ "of_nat (length (s_queue ss))"], rule conjI, rule ms_queue_size'_spec[OF sr_simp_rep_queue[OF r]])
    apply runs_to_vcg
    subgoal premises P0
    proof -
      have nz: "s_ntouched ss ≠ 0" using P0(2) nt by simp
      have nf: "¬ failed (sb ss)" using P0(1) simp_rep_failed[OF r] by simp
      have us: "s_use_simp ss" by (rule u[OF nz])
      define Sf where "Sf = foldl gstep ss [0..<length (s_touched ss)]"
      have ge: "gather_eff ss = Sf⦇s_ntouched := 0⦈" using nz by (simp add: gather_eff_def Sf_def)
      have wff: "arena_wf' (ar (sb Sf))" using wf by (simp add: Sf_def)
      show ?thesis
        apply (rule runs_to_weaken[OF loop1_spec[OF r k0 wf]])
        subgoal premises Q1 for res1 t1
        proof -
          from Q1 consider (ok) i where "res1 = Result i" "sskeep q s t1" "simp_step q s t1"
              "sr.simp_rep t1 q (withm ss (set (s_queue ss)))"
            | (fl) "res1 = Exn 0" "sskeep q s t1" "simp_step q s t1" "sr.SDead t1 q" by blast
          then show ?thesis
          proof cases
            case fl then show ?thesis using sskeep_sdisj[OF fl(2)] by simp
          next
            case ok
            show ?thesis
              unfolding ok(1)
              apply simp
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF loop2_spec[OF ok(4) ok(2) w us tl, folded Sf_def]])
              subgoal premises Q2 for res2 t2
              proof -
                from Q2 consider (ok2) v where "res2 = Result v" "sskeep q s t2" "simp_step q t1 t2"
                    "simp_wf_occ H F R X Z Sf" "sr.simp_rep t2 q (withm Sf (set (s_queue Sf)))"
                  | (fl2) "res2 = Exn 0" "sskeep q s t2" "simp_step q t1 t2" "sr.SDead t2 q" by blast
                then show ?thesis
                proof cases
                  case fl2 then show ?thesis using sskeep_sdisj[OF fl2(2)] simp_step_trans[OF ok(3)] by simp
                next
                  case ok2
                  have wS: "swf H R X Z (sb Sf)" by (rule simp_wf_occD(2)[OF ok2(4)])
                  have qa: "∀x∈set (s_queue Sf). x ∈ arefs (ar (sb Sf))"
                    using simp_wfD(2)[OF simp_wf_occD(1)[OF ok2(4)]] us by (simp add: simp_inv_def queue_ok_def Sf_def)
                  have n2: "∀x∈set (s_queue Sf). omk Sf x ≠ 2"
                    using swf_mark_ne2[OF wS] qa by (simp add: omk_def)
                  have qs: "ms_queue_size' (sque q) t2 = Some (of_nat (length (s_queue Sf)))"
                    using ms_queue_size'_spec[OF sr_simp_rep_queue[OF ok2(5)]] by simp
                  show ?thesis
                    unfolding ok2(1)
                    apply simp
                    apply runs_to_vcg
                    apply (rule exI[of _ "of_nat (length (s_queue Sf))"], rule conjI, rule qs)
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF loop3_spec[OF ok2(5) ok2(2) wff n2]])
                    subgoal premises Q3 for res3 t3
                    proof -
                      from Q3 consider (ok3) i3 where "res3 = Result i3" "sskeep q s t3" "simp_step q t2 t3"
                          "sr.simp_rep t3 q Sf"
                        | (fl3) "res3 = Exn 0" "sskeep q s t3" "simp_step q t2 t3" "sr.SDead t3 q" by blast
                      then show ?thesis
                      proof cases
                        case fl3 then show ?thesis
                          using sskeep_sdisj[OF fl3(2)] simp_step_trans[OF simp_step_trans[OF ok(3) ok2(3)] fl3(3)] by simp
                      next
                        case ok3
                        note NW = ntouched_write[OF ok3(4)]
                        have w4: "simp_wf_occ H F R X Z (gather_eff ss)"
                          unfolding ge by (rule simp_wf_occ_ntouched[OF ok2(4)])
                        show ?thesis
                          unfolding ok3(1)
                          apply simp
                          apply runs_to_vcg
                          using sr.simp_rep_valid[OF ok3(4)] NW sskeep_sdisj[OF ok3(2)]
                            simp_step_trans[OF simp_step_trans[OF simp_step_trans[OF ok(3) ok2(3)] ok3(3)]] nf w4 ge
                          by auto
                      qed
                    qed
                    done
                qed
              qed
              done
          qed
        qed
        done
    qed
    done
qed

end
