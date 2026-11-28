(* C-level specification of the removal loop of ms_solver_reduce_db
   (Maintain3's opaque continuation rd_rm), the full reduce_db and simplify
   specs composed with check_garbage (GC2) and rebuild_order_heap (Maintain3),
   connected to Maintain_Steps / Input_Steps.

   The float test `activity < cla_inc / n` is a call of the opaque float unit
   whose result is arbitrary per call; so the removal rule is stated with a
   per-position outcome B (Maintain_Steps' reduce_removed, with a threshold
   predicate on the activity bits, is the special case B i = thr (act (P!i))
   and would be too strong: two clauses with equal activity bits may get
   different outcomes from the opaque unit). *)
theory Maintain4
  imports Maintain3 GC2
begin

section ‹The removal rule with a per-position float outcome›

definition rdsel :: "cst ⇒ 32 word list ⇒ (nat ⇒ bool) ⇒ nat ⇒ bool" where
  "rdsel cs P B i ⟷ 2 < length (clits cs (P ! i)) ∧ ¬ locked cs (P ! i) ∧ (i < length P div 2 ∨ B i)"

definition rdx_removed :: "cst ⇒ 32 word list ⇒ (nat ⇒ bool) ⇒ 32 word list" where
  "rdx_removed cs P B = map (λi. P ! i) (filter (rdsel cs P B) [0..<length P])"

definition rdx_eff :: "cst ⇒ 32 word list ⇒ (nat ⇒ bool) ⇒ cst" where
  "rdx_eff cs P B = remove_all (cs⦇lrn := P⦈) (rdx_removed cs P B)"

lemma reduce_removed_rdx: "reduce_removed cs P thr = rdx_removed cs P (λi. thr (c_act (cl cs (P ! i))))"
  by (simp add: reduce_removed_def rdx_removed_def rdsel_def[abs_def])

lemma reduce_eff_rdx: "reduce_eff cs P thr = rdx_eff cs P (λi. thr (c_act (cl cs (P ! i))))"
  by (simp add: reduce_eff_def rdx_eff_def reduce_removed_rdx)

lemma rdx_removed_props:
  assumes "distinct P"
  shows "distinct (rdx_removed cs P B)" "set (rdx_removed cs P B) ⊆ set P"
    "r ∈ set (rdx_removed cs P B) ⟹ ¬ locked cs r ∧ 2 < length (clits cs r)"
proof -
  have inj: "inj_on (λi. P ! i) {0..<length P}" using assms by (simp add: inj_on_def nth_eq_iff_index_eq)
  have "inj_on (λi. P ! i) (set (filter Q [0..<length P]))" for Q by (rule inj_on_subset[OF inj]) auto
  then show "distinct (rdx_removed cs P B)" unfolding rdx_removed_def distinct_map by simp
  show "set (rdx_removed cs P B) ⊆ set P" by (auto simp: rdx_removed_def)
  show "r ∈ set (rdx_removed cs P B) ⟹ ¬ locked cs r ∧ 2 < length (clits cs r)"
    by (auto simp: rdx_removed_def rdsel_def)
qed

theorem rdx_wf:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)"
  shows "solver_wf (rdx_eff cs P B)"
proof -
  have wf': "solver_wf (cs⦇lrn := P⦈)" by (rule lrn_perm_wf[OF wf P])
  have dP: "distinct P" using W5_distinct(2)[OF solver_wfD(6)[OF wf']] by simp
  note R = rdx_removed_props[OF dP, where cs = cs and B = B]
  show ?thesis unfolding rdx_eff_def
  proof (rule remove_all_wf[OF wf' R(1)])
    show "set (rdx_removed cs P B) ⊆ db_refs (cs⦇lrn := P⦈)" using R(2) by (auto simp: db_refs_def)
    show "∀r∈set (rdx_removed cs P B). locked (cs⦇lrn := P⦈) r ⟶
            lv (cs⦇lrn := P⦈) (lit_var (clits (cs⦇lrn := P⦈) r ! 0)) = 0"
      using R(3) by simp
  qed
qed

theorem rdx_solver_inv:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)" and inv: "solver_inv F0 (α cs)"
  shows "solver_inv F0 (α (rdx_eff cs P B))"
proof -
  have sP: "set P = set (lrn cs)" using P by (metis set_mset_mset)
  have e: "α (cs⦇lrn := P⦈) = (α cs)⦇learnt := map (clits cs) P⦈" by (simp add: α_def rootlen_def)
  have inv': "solver_inv F0 (α (cs⦇lrn := P⦈))"
    unfolding e by (rule inv_reduce[OF inv]) (simp add: α_def sP)
  have dP: "distinct P" using P W5_distinct(2)[OF solver_wfD(6)[OF wf]]
    by (metis mset_eq_imp_distinct_iff)
  note R = rdx_removed_props[OF dP, where cs = cs and B = B]
  have "∀r∈set (rdx_removed cs P B). r ∉ set (cls cs)"
    using R(2) sP W5_disjoint[OF solver_wfD(6)[OF wf]] by auto
  then show ?thesis unfolding rdx_eff_def
    by (intro remove_all_solver_inv[OF inv']) simp
qed

theorem rdx_AINV:
  assumes "solver_wf cs" "mset P = mset (lrn cs)" "AINV F0 cs"
  shows "AINV F0 (rdx_eff cs P B)"
proof (rule AINV_of_solver_inv[OF assms(3)])
  show "ok (rdx_eff cs P B) = ok cs" by (simp add: rdx_eff_def)
  show "solver_inv F0 (α (rdx_eff cs P B))" if "ok cs"
    by (rule rdx_solver_inv[OF assms(1,2) AINV_ok[OF assms(3) that]])
qed

theorem rdx_ASM_DC:
  assumes wf: "solver_wf cs" and P: "mset P = mset (lrn cs)" and asm: "ASM cs" and dc: "DC cs"
  shows "ASM (rdx_eff cs P B)" "DC (rdx_eff cs P B)"
proof -
  have wf': "solver_wf (cs⦇lrn := P⦈)" by (rule lrn_perm_wf[OF wf P])
  have dP: "distinct P" using W5_distinct(2)[OF solver_wfD(6)[OF wf']] by simp
  have nl: "∀r∈set (rdx_removed cs P B). ¬ locked (cs⦇lrn := P⦈) r"
    using rdx_removed_props(3)[OF dP] by simp
  have "ASM (cs⦇lrn := P⦈)" using asm by (simp add: ASM_def lv_def dl_def)
  then show "ASM (rdx_eff cs P B)" unfolding rdx_eff_def by (rule inp_remove_all_ASM[OF wf' nl])
  have "DC (cs⦇lrn := P⦈)" using dc by (simp add: DC_def)
  then show "DC (rdx_eff cs P B)" unfolding rdx_eff_def by (rule inp_remove_all_DC)
qed

lemma rdx_sel [simp]:
  "ok (rdx_eff cs P B) = ok cs" "trail (rdx_eff cs P B) = trail cs" "tlim (rdx_eff cs P B) = tlim cs"
  "qh (rdx_eff cs P B) = qh cs" "asm (rdx_eff cs P B) = asm cs" "cfg (rdx_eff cs P B) = cfg cs"
  "confl (rdx_eff cs P B) = confl cs" "hooks (rdx_eff cs P B) = hooks cs"
  by (simp_all add: rdx_eff_def)


section ‹The removal loop of ‹ms_solver_reduce_db››

definition rd_cell where
  "rd_cell solver refs n extra_limit i kept clause locked⇩p ≡ do {
                guard (λs. IS_VALID(MsClause_C) s clause);
                ret ← gets (λs. 2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)));
                ret ← liftE (condition (λs. ret)
                   (do { reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
                         ret'_Bool'1 ← ms_solver_locked' solver reference locked⇩p;
                         return (if ret'_Bool'1 = 0 then 1 else 0 :: int) })
                   (return 0));
                unless (ret = 0) (throw 0);
                unlocked ← gets (λs. heap_w8 s locked⇩p = 0);
                ret ← gets (λs. 2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)));
                ret ← return (ret ∧ unlocked);
                ret ← liftE (condition (λs. ret)
                   (condition (λs. i < n div 2) (return 1)
                      (do { x ← gets (λs. MsClause_C'extra_C'struct.activity_C (extra_C (heap_MsClause_C s clause)));
                            ret'struct_MsReal_C'1 ← ms_real_from_realf' x;
                            ret'_Bool'1 ← ms_real_lt' ret'struct_MsReal_C'1 extra_limit;
                            return (if ret'_Bool'1 ≠ 0 then 1 else 0 :: int) }))
                   (return 0));
                condition (λs. ret ≠ 0)
                  (do { reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
                        ret'_Bool'1 ← liftE (ms_solver_remove_clause' solver reference);
                        when (ret'_Bool'1 = 0) (throw 0);
                        return kept })
                  (liftE (do { guard (λs. IS_VALID(32 word) s (refs +⇩p uint kept));
                               modify (heap_w32_update (λa. a(refs +⇩p uint kept := a (refs +⇩p uint i))));
                               return (kept + 1) }))
             }"

definition rd_body where
  "rd_body solver refs n extra_limit ≡ λ(i, kept). do {
           guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
           reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
           clause ← gets_the (ms_arena_get_const' (sar solver) reference);
           kept ← heap_w8.guard_with_fresh_stack_ptr 1 (λta. {[0]}) (rd_cell solver refs n extra_limit i kept clause);
           return (i + 1, kept) }"

definition rd_fin where
  "rd_fin solver kept ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s solver);
     modify (λs. heap_MsSolver_C_map solver
                   (λ_. learnts_C_update (MsCRefVec_C.size_C_update (λa. kept)) (heap_MsSolver_C s solver)) s);
     fraction ← gets (λs. garbage_frac_C (heap_MsSolver_C s solver));
     liftE (ms_solver_check_garbage' solver fraction) >>= throw
   }"

lemma rd_rm_unf: "rd_rm solver refs n extra_limit = do {
     (i, kept) ← whileLoop (λ(i, kept) s. i < n) (rd_body solver refs n extra_limit) (0, 0);
     rd_fin solver kept }"
  unfolding rd_rm_def rd_body_def rd_cell_def rd_fin_def by (rule refl)


subsection ‹Abstract loop state›

text ‹The loop runs on ‹c› (the solver after the sort, ‹lrn c = P›); ‹B›
  holds the float outcomes of the iterations so far.›
definition rr_R :: "cst ⇒ (nat ⇒ bool) ⇒ nat ⇒ 32 word list" where
  "rr_R c B j = map (λi. lrn c ! i) (filter (rdsel c (lrn c) B) [0..<j])"

definition rr_K :: "cst ⇒ (nat ⇒ bool) ⇒ nat ⇒ 32 word list" where
  "rr_K c B j = map (λi. lrn c ! i) (filter (λi. ¬ rdsel c (lrn c) B i) [0..<j])"

definition rr_c :: "cst ⇒ (nat ⇒ bool) ⇒ nat ⇒ cst" where
  "rr_c c B j = foldl remove_eff c (rr_R c B j)"

definition rr_V :: "cst ⇒ (nat ⇒ bool) ⇒ nat ⇒ 32 word list" where
  "rr_V c B j = rr_K c B j @ drop (length (rr_K c B j)) (lrn c)"

lemma rr_cong:
  assumes "∀i<j. B i = B' i"
  shows "rr_R c B j = rr_R c B' j" "rr_K c B j = rr_K c B' j" "rr_c c B j = rr_c c B' j" "rr_V c B j = rr_V c B' j"
proof -
  have "filter (rdsel c (lrn c) B) [0..<j] = filter (rdsel c (lrn c) B') [0..<j]"
    "filter (λi. ¬ rdsel c (lrn c) B i) [0..<j] = filter (λi. ¬ rdsel c (lrn c) B' i) [0..<j]"
    using assms by (auto intro!: filter_cong simp: rdsel_def)
  then show "rr_R c B j = rr_R c B' j" "rr_K c B j = rr_K c B' j" "rr_c c B j = rr_c c B' j" "rr_V c B j = rr_V c B' j"
    by (simp_all add: rr_R_def rr_K_def rr_c_def rr_V_def)
qed

lemma rr_K_len: "length (rr_K c B j) ≤ j"
  using length_filter_le[of _ "[0..<j]"] by (simp add: rr_K_def)

lemma rr_V_len: "j ≤ length (lrn c) ⟹ length (rr_V c B j) = length (lrn c)"
  using rr_K_len[of c B j] by (simp add: rr_V_def)

lemma rr_V_nth: "j < length (lrn c) ⟹ rr_V c B j ! j = lrn c ! j"
  using rr_K_len[of c B j] by (simp add: rr_V_def nth_append)

lemma rr_step:
  assumes "j < length (lrn c)"
  shows "rr_R c B (Suc j) = rr_R c B j @ (if rdsel c (lrn c) B j then [lrn c ! j] else [])"
    "rr_K c B (Suc j) = rr_K c B j @ (if rdsel c (lrn c) B j then [] else [lrn c ! j])"
  by (simp_all add: rr_R_def rr_K_def)

lemma rr_V_upd:
  assumes j: "j < length (lrn c)" and ns: "¬ rdsel c (lrn c) B j"
  shows "(rr_V c B j)[length (rr_K c B j) := lrn c ! j] = rr_V c B (Suc j)"
proof -
  let ?O = "lrn c" and ?K = "rr_K c B j"
  have k: "length ?K < length ?O" using rr_K_len[of c B j] j by linarith
  have d: "drop (length ?K) ?O = ?O ! length ?K # drop (Suc (length ?K)) ?O" using k by (simp add: Cons_nth_drop_Suc)
  show ?thesis using rr_step(2)[OF j, of B] ns d by (simp add: rr_V_def list_update_append)
qed

lemma rr_R_set: "set (rr_R c B j) = {lrn c ! i | i. i < j ∧ rdsel c (lrn c) B i}"
  by (auto simp: rr_R_def)

lemma rr_R_distinct_notin:
  assumes "distinct (lrn c)" "j < length (lrn c)"
  shows "lrn c ! j ∉ set (rr_R c B j)"
proof
  assume "lrn c ! j ∈ set (rr_R c B j)"
  then obtain i where "i < j" "lrn c ! i = lrn c ! j" by (auto simp: rr_R_set)
  then show False using assms nth_eq_iff_index_eq[of "lrn c" i j] by simp
qed

lemma rr_c_sel [simp]: "db_refs (rr_c c B j) = db_refs c" "lrn (rr_c c B j) = lrn c" "cls (rr_c c B j) = cls c"
  by (simp_all add: rr_c_def db_refs_def)

lemma rr_init: "rr_R c B 0 = []" "rr_K c B 0 = []" "rr_c c B 0 = c" "rr_V c B 0 = lrn c"
  by (simp_all add: rr_R_def rr_K_def rr_c_def rr_V_def)

text ‹The loop end: the C state is ‹remove_all c (rr_R …)›.›
lemma rr_final:
  assumes w5: "W5 c"
  defines "n ≡ length (lrn c)"
  shows "rset True (rr_K c B n) (rr_c c B n) = remove_all c (rr_R c B n)"
proof -
  let ?R = "rr_R c B n" and ?P = "lrn c"
  have dP: "distinct ?P" and dj: "set (cls c) ∩ set ?P = {}" using W5_distinct[OF w5] W5_disjoint[OF w5] by simp_all
  have sR: "set ?R ⊆ set ?P" by (auto simp: rr_R_def n_def)
  have mem: "?P ! i ∈ set ?R ⟷ rdsel c ?P B i" if i: "i < n" for i
  proof
    assume "?P ! i ∈ set ?R"
    then obtain i' where "i' < n" "rdsel c ?P B i'" "?P ! i' = ?P ! i" by (auto simp: rr_R_set)
    then show "rdsel c ?P B i" using dP i nth_eq_iff_index_eq[of ?P i' i] by (simp add: n_def)
  qed (use i in ‹auto simp: rr_R_set›)
  have K: "filter (λr. r ∉ set ?R) ?P = rr_K c B n"
  proof -
    have e: "map (λi. ?P ! i) [0..<n] = ?P" by (simp add: n_def map_nth)
    have "filter (λr. r ∉ set ?R) (map (λi. ?P ! i) [0..<n]) = map (λi. ?P ! i) (filter (λi. ?P ! i ∉ set ?R) [0..<n])"
      by (simp only: filter_map comp_def)
    then have "filter (λr. r ∉ set ?R) ?P = map (λi. ?P ! i) (filter (λi. ?P ! i ∉ set ?R) [0..<n])"
      by (simp only: e)
    also have "… = rr_K c B n" unfolding rr_K_def using mem by (auto intro!: arg_cong[where f="map _"] filter_cong)
    finally show ?thesis .
  qed
  have C: "filter (λr. r ∉ set ?R) (cls c) = cls c" using sR dj by (auto intro!: filter_True)
  show ?thesis
    using K C by (simp add: remove_all_def drop_refs_def rset_def rr_c_def)
qed

lemma rr_stepB:
  assumes j: "j < length (lrn c)"
  shows "rr_R c (B(j := b)) (Suc j) = rr_R c B j @ (if rdsel c (lrn c) (B(j := b)) j then [lrn c ! j] else [])"
    "rr_K c (B(j := b)) (Suc j) = rr_K c B j @ (if rdsel c (lrn c) (B(j := b)) j then [] else [lrn c ! j])"
    "rr_R c (B(j := b)) j = rr_R c B j" "rr_K c (B(j := b)) j = rr_K c B j"
    "rr_V c (B(j := b)) j = rr_V c B j" "rr_c c (B(j := b)) j = rr_c c B j"
proof -
  have a: "∀i<j. (B(j := b)) i = B i" by simp
  note C = rr_cong[OF a, of c]
  show "rr_R c (B(j := b)) (Suc j) = rr_R c B j @ (if rdsel c (lrn c) (B(j := b)) j then [lrn c ! j] else [])"
    using rr_step(1)[OF j, of "B(j := b)"] C(1) by simp
  show "rr_K c (B(j := b)) (Suc j) = rr_K c B j @ (if rdsel c (lrn c) (B(j := b)) j then [] else [lrn c ! j])"
    using rr_step(2)[OF j, of "B(j := b)"] C(2) by simp
  show "rr_R c (B(j := b)) j = rr_R c B j" "rr_K c (B(j := b)) j = rr_K c B j"
    "rr_V c (B(j := b)) j = rr_V c B j" "rr_c c (B(j := b)) j = rr_c c B j" using C by (simp_all only: fun_upd_def)
qed


subsection ‹Loop body›

definition rr_inv :: "cst ⇒ 32 word ptr ⇒ MsSolver_C ptr ⇒ nat ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "rr_inv c refs p j k t ≡ ∃B. j ≤ length (lrn c) ∧ unat k = length (rr_K c B j) ∧
     solver_rep t p (rset True (rr_V c B j) (rr_c c B j)) ∧
     solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j)) ∧
     MsCRefVec_C.data_C (hdr t p (rf True)) = refs"

lemma rr_invI:
  "j ≤ length (lrn c) ⟹ unat k = length (rr_K c B j) ⟹ solver_rep t p (rset True (rr_V c B j) (rr_c c B j)) ⟹
   solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j)) ⟹ MsCRefVec_C.data_C (hdr t p (rf True)) = refs ⟹
   rr_inv c refs p j k t"
  unfolding rr_inv_def by blast

definition rd_cpost where
  "rd_cpost c refs p j r t ≡
     (∀k'. r = Result k' ⟶ rr_inv c refs p (Suc j) k' t) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)"

lemma rd_cpost_frame:
  assumes "rd_cpost c refs p j r t" "ptr_span X ∩ sfp t p = {}" "lframe (ptr_span X) t t'"
  shows "rd_cpost c refs p j r t'"
proof -
  have h: "hdr t' p (rf True) = hdr t p (rf True)" by (rule hdr_lframe[OF assms(3)]) (use assms(2) span_sfp[of p t] in blast)
  have r: "solver_rep t' p x" if "solver_rep t p x" for x
    using solver_rep_frame[OF that assms(3) assms(2)] by simp
  have d: "Dead t' p" if "Dead t p"
    using Dead_frame[of t p "ptr_span X" t'] that assms(2,3) by blast
  have i: "rr_inv c refs p (Suc j) k t'" if a: "rr_inv c refs p (Suc j) k t" for k
  proof -
    obtain B where "Suc j ≤ length (lrn c)" "unat k = length (rr_K c B (Suc j))"
      "solver_rep t p (rset True (rr_V c B (Suc j)) (rr_c c B (Suc j)))"
      "solver_wf (drop_refs (set (rr_R c B (Suc j))) (rr_c c B (Suc j)))" "MsCRefVec_C.data_C (hdr t p (rf True)) = refs"
      using a unfolding rr_inv_def by blast
    then show ?thesis using r h by (intro rr_invI[where B=B]) simp_all
  qed
  show ?thesis using assms(1) i d unfolding rd_cpost_def by blast
qed

text ‹The keep branch: ‹refs[kept++] = refs[i]›.›
lemma rd_keep_br:
  fixes i k :: "64 word"
  assumes j: "j < length (lrn c)" and ij: "unat i = j" and kj: "unat k = length (rr_K c B j)"
    and repu: "solver_rep u p (rset True (rr_V c B j) (rr_c c B j))"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))"
    and rfu: "MsCRefVec_C.data_C (hdr u p (rf True)) = refs"
    and st: "sstep s1 p (ptr_span sp) u" and ty: "∀x∈ptr_span sp. heap_typing u x = heap_typing s1 x"
    and lo: "sloc s1 p (ptr_span sp)" and ns: "¬ rdsel c (lrn c) (B(j := b)) j"
  shows "liftE (do { guard (λs. IS_VALID(32 word) s (refs +⇩p uint k));
                     modify (heap_w32_update (λa. a(refs +⇩p uint k := a (refs +⇩p uint i))));
                     return (k + 1) }) ∙ u
     ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
            (∃cs'. solver_rep t p cs') ∧ rd_cpost c refs p j r t⦄"
proof -
  let ?V = "rr_V c B j" and ?c = "rr_c c B j" and ?r = "lrn c ! j"
  have lV: "length ?V = length (lrn c)" using rr_V_len[of j c B] j by simp
  have ui: "uint i = int j" using ij by (simp add: uint_nat)
  have rd: "IS_VALID(32 word) u (refs +⇩p uint i) ∧ heap_w32 u (refs +⇩p uint i) = ?r"
    using mcvec_read[OF repu, of j "rf True"] j lV rr_V_nth[OF j, of B] rfu ui by simp
  have kn: "unat k < length (lrn c)" using kj rr_K_len[of c B j] j by linarith
  have uk: "uint k = int (unat k)" by (rule uint_nat)
  note W = solver_rep_cvec_set[OF repu, of "int (unat k)" "rf True" ?r]
  define t3 where "t3 = heap_w32_update (λh. h(refs +⇩p uint k := ?r)) u"
  have W': "IS_VALID(32 word) u (refs +⇩p uint k) ∧ solver_rep t3 p (rset True (?V[unat k := ?r]) ?c) ∧ sstep u p {} t3"
    using W[unfolded uk[symmetric]] kn lV rfu by (simp add: t3_def)
  have ns': "¬ rdsel c (lrn c) (B(j := b)) j" by (rule ns)
  note E = rr_stepB[OF j, of B b]
  have eV: "?V[unat k := ?r] = rr_V c (B(j := b)) (Suc j)"
    using rr_V_upd[OF j ns'] E kj by simp
  have eR: "rr_R c (B(j := b)) (Suc j) = rr_R c B j" "rr_K c (B(j := b)) (Suc j) = rr_K c B j @ [?r]"
    using E ns by simp_all
  have ec: "rr_c c (B(j := b)) (Suc j) = ?c" by (simp add: rr_c_def eR)
  have k1: "unat (k + 1) = Suc (unat k)"
    by (rule unat_suc_64[OF kn, of "MsCRefVec_C.size_C (hdr u p (rf True))"]) (use mcvec_size[OF repu, of "rf True"] lV in simp)
  note L = lstep_trans[OF st ty W'[THEN conjunct2, THEN conjunct2] lo]
  have h3: "hdr t3 p (rf True) = hdr u p (rf True)" by (simp add: t3_def)
  have I: "rr_inv c refs p (Suc j) (k + 1) t3"
    by (rule rr_invI[where B="B(j := b)"]) (use j W' eV eR ec k1 kj h3 rfu wfj in simp_all)
  show ?thesis
    apply runs_to_vcg
    using rd W' apply (simp_all add: upd_self_w32 t3_def[symmetric])
    using L W' I ty by (auto simp: rd_cpost_def)
qed

lemma rr_facts:
  assumes dP: "distinct (lrn c)" and j: "j < length (lrn c)"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))"
  shows "lrn c ! j ∈ db_refs (rr_c c B j)" "lrn c ! j ∉ set (rr_R c B j)" "lrn c ! j ≠ cref_undef"
    "locked (rr_c c B j) (lrn c ! j) ⟷ locked c (lrn c ! j)" "clits (rr_c c B j) = clits c"
    "arena_wf (ar (rr_c c B j))" "lrn c ! j ∈ arefs (ar (rr_c c B j))"
proof -
  let ?c = "rr_c c B j" and ?r = "lrn c ! j" and ?R = "rr_R c B j"
  note w = solver_wfD[OF wfj]
  show rdb: "?r ∈ db_refs ?c" using j by (simp add: db_refs_def)
  show rn: "?r ∉ set ?R" by (rule rr_R_distinct_notin[OF dP j])
  have "?r ∈ db_refs (drop_refs (set ?R) ?c)" using rdb rn by simp
  then show nu: "?r ≠ cref_undef" by (rule W5_db_ref_ne_undef[OF w(6)])
  show "locked ?c ?r ⟷ locked c ?r" unfolding rr_c_def by (rule foldl_remove_locked_iff[OF nu rn[unfolded rr_c_def]])
  show "clits ?c = clits c" by (simp add: rr_c_def)
  show "arena_wf (ar ?c)" using wf_cwt_ok(2)[OF w(1) w(6) rdb rn] by simp
  show "?r ∈ arefs (ar ?c)" using wf_cwt_ok(1)[OF w(1) w(6) rdb rn] by (simp add: cwt_ok_def)
qed

text ‹The removal branch: ‹ms_solver_remove_clause(refs[i])›.›
lemma rd_rm_br:
  fixes i k :: "64 word"
  assumes dP: "distinct (lrn c)" and j: "j < length (lrn c)" and ij: "unat i = j" and kj: "unat k = length (rr_K c B j)"
    and repu: "solver_rep u p (rset True (rr_V c B j) (rr_c c B j))"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))"
    and rfu: "MsCRefVec_C.data_C (hdr u p (rf True)) = refs"
    and st: "sstep s1 p (ptr_span sp) u" and ty: "∀x∈ptr_span sp. heap_typing u x = heap_typing s1 x"
    and lo: "sloc s1 p (ptr_span sp)" and sel: "rdsel c (lrn c) (B(j := b)) j"
  shows "do { reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
              ret'_Bool'1 ← liftE (ms_solver_remove_clause' p reference);
              when (ret'_Bool'1 = 0) (throw 0);
              return k } ∙ u
     ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
            (∃cs'. solver_rep t p cs') ∧ rd_cpost c refs p j r t⦄"
proof -
  let ?V = "rr_V c B j" and ?c = "rr_c c B j" and ?r = "lrn c ! j" and ?R = "rr_R c B j"
  note F = rr_facts[OF dP j wfj]
  have lV: "length ?V = length (lrn c)" using rr_V_len[of j c B] j by simp
  have ui: "uint i = int j" using ij by (simp add: uint_nat)
  have rd: "heap_w32 u (refs +⇩p uint i) = ?r"
    using mcvec_read[OF repu, of j "rf True"] j lV rr_V_nth[OF j, of B] rfu ui by simp
  have nl: "¬ locked c ?r" using sel by (simp add: rdsel_def)
  have lk: "locked ?c ?r ⟹ lv ?c (lit_var (clits ?c ?r ! 0)) = 0" using nl F(4) by simp
  note RM = rs_rm_step[OF repu wfj F(1) F(2) lk, where f="rf True"]
  note E = rr_stepB[OF j, of B b]
  have eR: "rr_R c (B(j := b)) (Suc j) = ?R @ [?r]" "rr_K c (B(j := b)) (Suc j) = rr_K c B j"
    using E sel by simp_all
  have eV: "rr_V c (B(j := b)) (Suc j) = ?V" by (simp add: rr_V_def eR)
  have ec: "rr_c c (B(j := b)) (Suc j) = remove_eff ?c ?r" by (simp add: rr_c_def eR)
  show ?thesis
    apply runs_to_vcg
    apply (simp add: rd)
    apply (rule runs_to_weaken[OF RM])
     apply assumption
    subgoal premises Q for res3 t3
    proof -
      have st3: "sstep u p {} t3" using Q by simp
      note L = lstep_trans[OF st ty st3 lo]
      show ?thesis
      proof (cases "res3 = Result 1")
        case True
        have I: "rr_inv c refs p (Suc j) k t3"
          by (rule rr_invI[where B="B(j := b)"]) (use j Q True eV eR ec kj rfu in simp_all)
        show ?thesis using True
          apply simp
          apply runs_to_vcg
          using Q L I by (auto simp: rd_cpost_def)
      next
        case False
        then have "res3 = Result 0 ∧ Dead t3 p" using Q by auto
        then show ?thesis
          apply simp
          apply runs_to_vcg
          using L by (auto simp: rd_cpost_def Dead_def)
      qed
    qed
    done
qed

definition rd_cfin where
  "rd_cfin solver refs i kept ret ≡ condition (λs. ret ≠ 0)
                  (do { reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
                        ret'_Bool'1 ← liftE (ms_solver_remove_clause' solver reference);
                        when (ret'_Bool'1 = 0) (throw 0);
                        return kept })
                  (liftE (do { guard (λs. IS_VALID(32 word) s (refs +⇩p uint kept));
                               modify (heap_w32_update (λa. a(refs +⇩p uint kept := a (refs +⇩p uint i))));
                               return (kept + 1) }))"

lemmas rd_cell_unf = rd_cell_def[folded rd_cfin_def]

lemma rd_cfin_spec:
  fixes i k :: "64 word" and ret :: int
  assumes dP: "distinct (lrn c)" and j: "j < length (lrn c)" and ij: "unat i = j" and kj: "unat k = length (rr_K c B j)"
    and repu: "solver_rep u p (rset True (rr_V c B j) (rr_c c B j))"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))"
    and rfu: "MsCRefVec_C.data_C (hdr u p (rf True)) = refs"
    and st: "sstep s1 p (ptr_span sp) u" and ty: "∀x∈ptr_span sp. heap_typing u x = heap_typing s1 x"
    and lo: "sloc s1 p (ptr_span sp)" and d: "(ret ≠ 0) = rdsel c (lrn c) (B(j := b)) j"
  shows "rd_cfin p refs i k ret ∙ u
     ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
            (∃cs'. solver_rep t p cs') ∧ rd_cpost c refs p j r t⦄"
proof (cases "ret ≠ 0")
  case True
  then show ?thesis unfolding rd_cfin_def
    using rd_rm_br[OF dP j ij kj repu wfj rfu st ty lo, of b] d by simp
next
  case False
  then show ?thesis unfolding rd_cfin_def
    using rd_keep_br[OF j ij kj repu wfj rfu st ty lo, of b] d by simp
qed

lemma rd_tail_spec:
  fixes i k n :: "64 word"
  assumes dP: "distinct (lrn c)" and nn: "unat n = length (lrn c)"
    and j: "j < length (lrn c)" and ij: "unat i = j" and kj: "unat k = length (rr_K c B j)"
    and repu: "solver_rep u p (rset True (rr_V c B j) (rr_c c B j))"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))"
    and rfu: "MsCRefVec_C.data_C (hdr u p (rf True)) = refs"
    and st: "sstep s1 p (ptr_span sp) u" and ty: "∀x∈ptr_span sp. heap_typing u x = heap_typing s1 x"
    and lo: "sloc s1 p (ptr_span sp)"
    and sz: "(2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C u cp))) = (2 < length (clits c (lrn c ! j)))"
    and hb: "(2 < length (clits c (lrn c ! j)) ∧ heap_w8 u sp = 0) = (2 < length (clits c (lrn c ! j)) ∧ ¬ locked c (lrn c ! j))"
  shows "do { unlocked ← gets (λs. heap_w8 s sp = 0);
              ret ← gets (λs. 2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C s cp)));
              ret ← return (ret ∧ unlocked);
              liftE (condition (λs. ret)
                   (condition (λs. i < n div 2) (return 1)
                      (do { x ← gets (λs. MsClause_C'extra_C'struct.activity_C (extra_C (heap_MsClause_C s cp)));
                            ret'struct_MsReal_C'1 ← ms_real_from_realf' x;
                            ret'_Bool'1 ← ms_real_lt' ret'struct_MsReal_C'1 el;
                            return (if ret'_Bool'1 ≠ 0 then 1 else 0 :: int) }))
                   (return 0)) >>= rd_cfin p refs i k } ∙ u
     ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
            (∃cs'. solver_rep t p cs') ∧ rd_cpost c refs p j r t⦄"
proof -
  have hf: "(i < n div 2) = (j < length (lrn c) div 2)"
    using ij nn by (simp add: word_less_nat_alt unat_div)
  note CF = rd_cfin_spec[OF dP j ij kj repu wfj rfu st ty lo]
  show ?thesis
    supply ms_real_from_realf'_spec[THEN iffD2, OF allI, runs_to_vcg] ms_real_lt'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
       apply (rule CF[where b=False]) using sz hb hf apply (simp add: rdsel_def)
      apply (rule CF[where b=True]) using sz hb hf apply (simp add: rdsel_def)
     apply (rule CF[where b=False]) using sz hb hf apply (simp add: rdsel_def)
    apply (rule CF[where b=False]) using sz hb hf apply (auto simp: rdsel_def)
    done
qed

lemma rd_cell_spec:
  fixes i k n :: "64 word"
  assumes dP: "distinct (lrn c)" and nn: "unat n = length (lrn c)"
    and j: "j < length (lrn c)" and ij: "unat i = j" and kj: "unat k = length (rr_K c B j)"
    and rep1: "solver_rep s1 p (rset True (rr_V c B j) (rr_c c B j))"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))"
    and rf1: "MsCRefVec_C.data_C (hdr s1 p (rf True)) = refs"
    and vo: "IS_VALID(8 word) s1 sp" and lo: "sloc s1 p (ptr_span sp)"
  shows "rd_cell p refs n el i k (cpt s1 (sar p) (ar (rr_c c B j)) (lrn c ! j)) sp ∙ s1
     ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
            (∃cs'. solver_rep t p cs') ∧ rd_cpost c refs p j r t⦄"
proof -
  let ?V = "rr_V c B j" and ?c = "rr_c c B j" and ?r = "lrn c ! j" and ?X = "rset True (rr_V c B j) (rr_c c B j)"
  let ?cp = "cpt s1 (sar p) (ar ?c) ?r"
  note F = rr_facts[OF dP j wfj]
  note w = solver_wfD[OF wfj]
  have lV: "length ?V = length (lrn c)" using rr_V_len[of j c B] j by simp
  have ui: "uint i = int j" using ij by (simp add: uint_nat)
  have rd1: "heap_w32 s1 (refs +⇩p uint i) = ?r"
    using mcvec_read[OF rep1, of j "rf True"] j lV rr_V_nth[OF j, of B] rf1 ui by simp
  have aw: "arena_wf (ar ?X)" using F(6) by simp
  have lr: "length (rsn ?X) = nv ?X" using w(1) by (simp add: W0_def)
  have rdb': "?r ∈ db_refs (drop_refs (set (rr_R c B j)) ?c)" using F(1,2) by simp
  note L = W5_l01[OF w(6) rdb', simplified]
  have lko: "lk_ok ?X ?r"
    using wf_cwt_ok(1)[OF w(1) w(6) F(1) F(2)] L(3) by (auto simp: lk_ok_def cwt_ok_def valid_lit_def)
  have lkv: "lk_val ?X ?r = locked c ?r" using wf_lk_val[OF wfj F(1) F(2)] F(4) by simp
  have clen: "length (clits c ?r) = length (c_lits (aclause (ar ?c) ?r))"
    using fun_cong[OF F(5), of ?r] by (simp add: clits_def cl_def)
  have szr: "(2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C x ?cp))) = (2 < length (clits c ?r))"
    if "clause_rep x ?cp (aclause (ar ?c) ?r)" for x
    using clause_size_read[OF that] clen by (simp add: word_less_nat_alt)
  have cr1: "clause_rep s1 ?cp (aclause (ar ?c) ?r)"
    using arena_rep_cpt(1)[OF solver_rep_arena[OF rep1] aw] F(7) by simp
  have dsp: "ptr_span sp ∩ sfp s1 p = {}" using lo by (auto simp: sloc_def)
  have dsf: "sfp s1 p ∩ stack_free (heap_typing s1) = {}" by (rule solver_rep_stack_disj[OF rep1])
  have sarsp: "ptr_span (sar p) ⊆ sfp s1 p" using span_sfp[of p s1] fspan_sub[of p CAr] by auto
  note LK = runs_to_conj[THEN iffD2, OF conjI[OF ms_solver_locked'_spec[OF rep1 aw lr vo lo, of ?r]
                                                ms_solver_locked'_frame[OF rep1 aw lr vo lo lko]]]
  note CF = rd_cfin_spec[OF dP j ij kj rep1 wfj rf1 sstep_refl[of s1 p "ptr_span sp"] _ lo]
  show ?thesis
    unfolding rd_cell_unf
    supply ms_real_from_realf'_spec[THEN iffD2, OF allI, runs_to_vcg] ms_real_lt'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule clause_rep_valid[OF cr1])
    subgoal
      apply (simp only: rd1)
      apply (rule runs_to_weaken[OF LK])
      subgoal premises P for r2 t2
      proof -
        have st2: "sstep s1 p (ptr_span sp) t2" and ty2: "∀x∈ptr_span sp. heap_typing t2 x = heap_typing s1 x"
          and r2: "r2 = Result 1" and rep2: "solver_rep t2 p ?X" and hw: "heap_w8 t2 sp = (if lk_val ?X ?r then 1 else 0)"
          using P lko by (simp_all add: lk_post_def)
        obtain Bf where Bf: "Bf ⊆ stack_free (heap_typing s1)" and fr: "lframe (Bf ∪ ptr_span sp) s1 t2" using P by blast
        have ae: "heap_MsArena_C t2 (sar p) = heap_MsArena_C s1 (sar p)"
          by (rule heap_MsArena_C_lframe[OF fr]) (use sarsp dsp dsf Bf in blast)
        have cpe: "cpt t2 (sar p) (ar ?c) ?r = ?cp" using ae by (simp add: cpt_def)
        have rX: "?r ∈ arefs (ar ?X)" using F(7) by simp
        have cr2: "clause_rep t2 ?cp (aclause (ar ?c) ?r)"
          using arena_rep_cpt(1)[OF solver_rep_arena[OF rep2] aw rX] cpe by simp
        have h2: "hdr t2 p (rf True) = hdr s1 p (rf True)"
          by (rule hdr_lframe[OF fr]) (use span_sfp[of p s1] dsp dsf Bf in blast)
        have rf2: "MsCRefVec_C.data_C (hdr t2 p (rf True)) = refs" using h2 rf1 by simp
        have hb: "(2 < length (clits c ?r) ∧ heap_w8 t2 sp = 0) = (2 < length (clits c ?r) ∧ ¬ locked c ?r)"
          using hw lkv by simp
        note CF2 = rd_cfin_spec[OF dP j ij kj rep2 wfj rf2 st2 ty2 lo]
        have T: "rd_cfin p refs i k ret ∙ t2 ⦃λr t. sstep s1 p {ptr_val sp..+Suc 0} t ∧
                   (∀x∈{ptr_val sp..+Suc 0}. heap_typing t x = heap_typing s1 x) ∧ Ex (solver_rep t p) ∧ rd_cpost c refs p j r t⦄"
          if "(ret ≠ 0) = rdsel c (lrn c) (B(j := b)) j" for ret :: int and b
          using CF2[OF that] by simp
        have hf: "(i < n div 2) = (j < length (lrn c) div 2)"
          using ij nn by (simp add: word_less_nat_alt unat_div)
        note sz2 = szr[OF cr2]
        show ?thesis
          unfolding r2
          apply simp
          apply runs_to_vcg
             apply (rule T[of _ False]) using sz2 hb hf apply (simp add: rdsel_def)
            apply (rule T[of _ True]) using sz2 hb hf apply (simp add: rdsel_def)
           apply (rule T[of _ False]) using sz2 hb hf apply (simp add: rdsel_def)
          apply (rule T[of _ False]) using sz2 hb hf apply (auto simp: rdsel_def)
          done
      qed
      done
    apply (simp; fail)+
    apply (rule CF[where b=False]) apply simp using szr[OF cr1] apply (simp add: rdsel_def)
    done
qed

lemma rd_body_spec:
  fixes i k n :: "64 word"
  assumes dP: "distinct (lrn c)" and nn: "unat n = length (lrn c)"
    and j: "j < length (lrn c)" and ij: "unat i = j" and I: "rr_inv c refs p j k u"
  shows "rd_body p refs n el (i, k) ∙ u ⦃λr t. sstep u p {} t ∧
           (∀v. r = Result v ⟶ unat (fst v) = Suc j ∧ rr_inv c refs p (Suc j) (snd v) t) ∧
           (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  obtain B where kj: "unat k = length (rr_K c B j)" and repu: "solver_rep u p (rset True (rr_V c B j) (rr_c c B j))"
    and wfj: "solver_wf (drop_refs (set (rr_R c B j)) (rr_c c B j))" and rfu: "MsCRefVec_C.data_C (hdr u p (rf True)) = refs"
    using I unfolding rr_inv_def by blast
  let ?V = "rr_V c B j" and ?c = "rr_c c B j" and ?r = "lrn c ! j"
  note F = rr_facts[OF dP j wfj]
  have lV: "length ?V = length (lrn c)" using rr_V_len[of j c B] j by simp
  have ui: "uint i = int j" using ij by (simp add: uint_nat)
  have rd: "IS_VALID(32 word) u (refs +⇩p uint i) ∧ heap_w32 u (refs +⇩p uint i) = ?r"
    using mcvec_read[OF repu, of j "rf True"] j lV rr_V_nth[OF j, of B] rfu ui by simp
  have aw: "arena_wf (ar (rset True ?V ?c))" using F(6) by simp
  have ag: "ms_arena_get_const' (sar p) ?r u = Some (cpt u (sar p) (ar ?c) ?r)"
    using ms_arena_get_const'_spec[OF solver_rep_arena[OF repu] aw, of ?r] F(7) by simp
  have i1: "unat (i + 1) = Suc j" using unat_suc_64[of i "length (lrn c)" n] nn j ij by simp
  show ?thesis
    unfolding rd_body_def prod.case
    apply runs_to_vcg
    using rd ag apply simp_all
    apply runs_to_vcg
    subgoal premises A for d ptr
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using A by simp
      have W: "rd_cell p refs n el i k (cpt u (sar p) (ar ?c) ?r) ptr ∙ (heap_w8.stack_ptr_acquire 1 [0] ptr d u)
           ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
             sstep u p {} (heap_w8.stack_ptr_release 1 ptr t) ∧ rd_cpost c refs p j r (heap_w8.stack_ptr_release 1 ptr t)⦄"
      proof (rule w8_stack_wrapV[OF repu al])
        fix s1 assume r1: "solver_rep s1 p (rset True ?V ?c)" and "sfp s1 p = sfp u p"
          and v1: "IS_VALID(8 word) s1 ptr" and l1: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) u s1"
        have dj: "ptr_span ptr ∩ sfp u p = {}" using l1 ‹sfp s1 p = sfp u p› by (auto simp: sloc_def)
        have h1: "hdr s1 p (rf True) = hdr u p (rf True)" by (rule hdr_lframe[OF f1]) (use dj span_sfp[of p u] in blast)
        have rf1: "MsCRefVec_C.data_C (hdr s1 p (rf True)) = refs" using h1 rfu by simp
        have ae: "heap_MsArena_C s1 (sar p) = heap_MsArena_C u (sar p)"
        proof (rule heap_MsArena_C_lframe[OF f1])
          have "ptr_span (sar p) ⊆ sfp u p" using span_sfp[of p u] fspan_sub[of p CAr] by auto
          then show "ptr_span (sar p) ∩ ptr_span ptr = {}" using dj by blast
        qed
        have cpe: "cpt u (sar p) (ar ?c) ?r = cpt s1 (sar p) (ar ?c) ?r" using ae by (simp add: cpt_def)
        show "rd_cell p refs n el i k (cpt u (sar p) (ar ?c) ?r) ptr ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ {}) t ∧
             (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃cs'. solver_rep t p cs') ∧ rd_cpost c refs p j r t⦄"
          unfolding cpe by (rule rd_cell_spec[OF dP nn j ij kj r1 wfj rf1 v1 l1])
      next
        fix r t assume "rd_cpost c refs p j r t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t)"
        then show "rd_cpost c refs p j r (heap_w8.stack_ptr_release 1 ptr t)" by (rule rd_cpost_frame)
      qed
      show ?thesis
        apply (simp only: One_nat_def[symmetric])
        apply (rule runs_to_weaken[OF W])
        using i1 by (auto simp: rd_cpost_def)
    qed
    done
qed

lemma rd_loop_spec:
  fixes n :: "64 word"
  assumes dP: "distinct (lrn c)" and nn: "unat n = length (lrn c)"
    and rep: "solver_rep s p c" and wf: "solver_wf c" and rf: "MsCRefVec_C.data_C (hdr s p (rf True)) = refs"
  shows "whileLoop (λ(i, kept) s. i < n) (rd_body p refs n el) (0, 0) ∙ s
    ⦃λr t. sstep s p {} t ∧ (∀v. r = Result v ⟶ rr_inv c refs p (length (lrn c)) (snd v) t) ∧
           (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof (rule runs_to_whileLoop_exn'[where
     I="λr u. sstep s p {} u ∧ (∀v :: 64 word × 64 word. r = Result v ⟶ rr_inv c refs p (unat (fst v)) (snd v) u) ∧
              (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p)" and
     R="measure (λ((i, k), t). length (lrn c) - unat i)"])
  fix ik :: "64 word × 64 word" and u
  assume I: "sstep s p {} u ∧ (∀v :: 64 word × 64 word. Result ik = Result v ⟶ rr_inv c refs p (unat (fst v)) (snd v) u) ∧
              (∀e. Result ik = Exn e ⟶ e = 0 ∧ Dead u p)"
    and C: "(case ik of (i, kept) ⇒ λs. i < n) u"
  obtain i k where ik: "ik = (i, k)" by (cases ik)
  have inv: "rr_inv c refs p (unat i) k u" and st: "sstep s p {} u" using I ik by auto
  have jn: "unat i < length (lrn c)" using C ik nn by (simp add: word_less_nat_alt)
  show "rd_body p refs n el ik ∙ u ⦃λr t. (sstep s p {} t ∧
          (∀v :: 64 word × 64 word. r = Result v ⟶ rr_inv c refs p (unat (fst v)) (snd v) t) ∧
          (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)) ∧ (∀b. r = Result b ⟶ ((b, t), ik, u) ∈ measure (λ((i, k), t). length (lrn c) - unat i))⦄"
    unfolding ik
    apply (rule runs_to_weaken[OF rd_body_spec[OF dP nn jn refl inv]])
    using sstep_trans[OF st] jn by auto
next
  show "wf (measure (λ((i, k), t). length (lrn c) - unat i))" by simp
next
  have "rr_inv c refs p 0 0 s"
    by (rule rr_invI[where B="λ_. False"]) (use rep wf rf in ‹simp_all add: rr_init rset_def›)
  then show "sstep s p {} s ∧ (∀v :: 64 word × 64 word. Result (0, 0) = Result v ⟶ rr_inv c refs p (unat (fst v)) (snd v) s) ∧
        (∀e. Result (0::64 word, 0::64 word) = Exn e ⟶ e = 0 ∧ Dead s p)" by simp
next
  fix v :: "64 word × 64 word" and u
  assume I: "sstep s p {} u ∧ (∀v'. Result v = Result v' ⟶ rr_inv c refs p (unat (fst v')) (snd v') u) ∧
              (∀e. Result v = Exn e ⟶ e = 0 ∧ Dead u p)"
    and C: "¬ (case v of (i, kept) ⇒ λs. i < n) u"
  obtain i k where v: "v = (i, k)" by (cases v)
  have inv: "rr_inv c refs p (unat i) k u" using I v by auto
  have "length (lrn c) ≤ unat i" using C v nn by (simp add: word_less_nat_alt)
  moreover have "unat i ≤ length (lrn c)" using inv by (simp add: rr_inv_def)
  ultimately have "unat i = length (lrn c)" by simp
  then show "sstep s p {} u ∧ (∀v'. Result v = Result v' ⟶ rr_inv c refs p (length (lrn c)) (snd v') u) ∧
              (∀e. Result v = Exn e ⟶ e = 0 ∧ Dead u p)"
    using v inv I by simp
next
  fix e u
  assume "sstep s p {} u ∧ (∀v' :: 64 word × 64 word. Exn e = Result v' ⟶ rr_inv c refs p (unat (fst v')) (snd v') u) ∧
              (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p)"
  then show "sstep s p {} u ∧ (∀v' :: 64 word × 64 word. Exn e = Result v' ⟶ rr_inv c refs p (length (lrn c)) (snd v') u) ∧
              (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p)" by simp
qed

lemma rr_rdx:
  assumes c: "c = cs⦇lrn := P⦈"
  shows "rr_R c B (length (lrn c)) = rdx_removed cs P B"
proof -
  have "rdsel c P B = rdsel cs P B" by (simp add: c rdsel_def[abs_def])
  then show ?thesis by (simp add: rr_R_def rdx_removed_def c)
qed

lemma a_words_remove_all: "a_words (ar (remove_all cs rs)) = a_words (ar cs)"
proof -
  have "a_words (ar (foldl remove_eff cs rs)) = a_words (ar cs)" by (induction rs arbitrary: cs) simp_all
  then show ?thesis by (simp add: remove_all_def drop_refs_def)
qed

lemma rdx_ar_words [simp]: "a_words (ar (rdx_eff cs P B)) = a_words (ar cs)"
  by (simp add: rdx_eff_def a_words_remove_all)

lemma cupd_learnts_rset: "cupd CLearnts g (rset True V c) = rset True (g V) c"
  by (simp add: rset_def)

text ‹After the loop: the size write and the final ‹check_garbage›.›
lemma rd_fin_spec:
  fixes k :: "64 word"
  assumes c: "c = cs⦇lrn := P⦈" and wf: "solver_wf cs" and P: "mset P = mset (lrn cs)"
    and repN: "solver_rep t p (rset True (rr_V c B (length P)) (rr_c c B (length P)))"
    and kN: "unat k = length (rr_K c B (length P))"
    and nh: "coll_hook (hooks cs) = 0"
  shows "rd_fin p k ∙ t ⦃λr u. sstep t p {} u ∧ (∀v. r ≠ Result v) ∧
           (∀v. r = Exn v ⟶ (v = 0 ∧ Dead u p) ∨
              (v = 1 ∧ (∃cs'. solver_rep u p cs' ∧
                 (cs' = rdx_eff cs P B ∨ (∃ρ A. gc_map_ok (rdx_eff cs P B) ρ A ∧ cs' = garbage_collect_eff (rdx_eff cs P B) ρ A)))))⦄"
proof -
  let ?X = "rdx_eff cs P B" and ?N = "length P"
  have lc: "lrn c = P" by (simp add: c)
  have wfc: "solver_wf c" unfolding c by (rule lrn_perm_wf[OF wf P])
  have w5: "W5 c" using solver_wfD(6)[OF wfc] .
  have eX: "rset True (rr_K c B ?N) (rr_c c B ?N) = ?X"
    using rr_final[OF w5, of B] rr_rdx[OF c, of B] lc by (simp add: rdx_eff_def c)
  have kl: "length (rr_K c B ?N) ≤ length (rr_V c B ?N)" using rr_K_len[of c B ?N] rr_V_len[of ?N c B] lc by simp
  have tk: "take (length (rr_K c B ?N)) (rr_V c B ?N @ xs) = rr_K c B ?N" for xs using kl by (simp add: rr_V_def)
  define t1 where "t1 = heap_MsSolver_C_map p (λ_. learnts_C_update (MsCRefVec_C.size_C_update (λa. k)) (heap_MsSolver_C t p)) t"
  have U: "solver_rep t1 p ?X ∧ sstep t p {} t1"
    using solver_rep_cvec_size_map[OF repN, where f=CLearnts and g="λ_. k", unfolded csfld.simps] kN kl tk eX
    by (simp add: t1_def cupd_learnts_rset[unfolded rset_def] rset_def comp_def)
  have wfX: "solver_wf ?X" by (rule rdx_wf[OF wf P])
  have nhX: "coll_hook (hooks ?X) = 0" using nh by simp
  note CG = ms_solver_check_garbage'_wf_nv[OF U[THEN conjunct1] wfX nhX]
  show ?thesis
    unfolding rd_fin_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF repN])
    apply (simp only: t1_def[symmetric])
    apply (rule runs_to_weaken[OF CG])
    subgoal for r u
      apply (elim conjE disjE exE)
       apply (simp; runs_to_vcg; simp add: sstep_trans[OF U[THEN conjunct2]])
      apply (simp; runs_to_vcg)
      using sstep_trans[OF U[THEN conjunct2]] by auto
    done
qed

lemma rd_rm_spec:
  fixes n :: "64 word"
  assumes rep: "solver_rep t p (cs⦇lrn := P⦈)" and wf: "solver_wf cs" and P: "mset P = mset (lrn cs)"
    and nn: "unat n = length (lrn cs)"
    and nh: "coll_hook (hooks cs) = 0"
  shows "rd_rm p (ldata t p) n el ∙ t ⦃λr u. sstep t p {} u ∧ (∀v. r ≠ Result v) ∧
           (∀v. r = Exn v ⟶ (v = 0 ∧ Dead u p) ∨
              (v = 1 ∧ (∃B cs'. solver_rep u p cs' ∧
                 (cs' = rdx_eff cs P B ∨ (∃ρ A. gc_map_ok (rdx_eff cs P B) ρ A ∧ cs' = garbage_collect_eff (rdx_eff cs P B) ρ A)))))⦄"
proof -
  let ?c = "cs⦇lrn := P⦈"
  have wfc: "solver_wf ?c" by (rule lrn_perm_wf[OF wf P])
  have dP: "distinct (lrn ?c)" using W5_distinct(2)[OF solver_wfD(6)[OF wfc]] .
  have lP: "length P = length (lrn cs)" using P by (metis size_mset)
  have nn': "unat n = length (lrn ?c)" using nn lP by simp
  have rf: "MsCRefVec_C.data_C (hdr t p (rf True)) = ldata t p" by (simp add: rf_def)
  note LP = rd_loop_spec[OF dP nn' rep wfc rf, of el]
  show ?thesis
    unfolding rd_rm_unf
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF LP])
    subgoal premises Q for r u
    proof (cases r)
      case (Exception x)
      then show ?thesis using Q by (cases x) (auto simp: default_option_def Exn_def)
    next
      case (Result v)
      obtain i k where v: "v = (i, k)" by (cases v)
      obtain B where kN: "unat k = length (rr_K ?c B (length P))"
        and repN: "solver_rep u p (rset True (rr_V ?c B (length P)) (rr_c ?c B (length P)))"
        using Q Result v unfolding rr_inv_def by auto
      have st: "sstep t p {} u" using Q by simp
      note F = rd_fin_spec[OF refl wf P repN kN nh]
      show ?thesis
        unfolding Result v
        apply simp
        apply (rule runs_to_weaken[OF F])
        apply (all ‹(assumption)?›)
        by (fastforce intro: sstep_trans[OF st])
    qed
    done
qed



section ‹‹ms_solver_reduce_db››

text ‹Success effect: the removal with some permutation ‹P› (the sort) and
  some per-position float outcome ‹B›, then ‹check_garbage› (no collection,
  or a collection with a valid relocation map).›
definition rdb_rel :: "cst ⇒ cst ⇒ bool" where
  "rdb_rel cs cs' ⟷ (∃P B. mset P = mset (lrn cs) ∧
     (cs' = rdx_eff cs P B ∨ (∃ρ A. gc_map_ok (rdx_eff cs P B) ρ A ∧ cs' = garbage_collect_eff (rdx_eff cs P B) ρ A)))"

lemma rdx_nil: "lrn cs = [] ⟹ rdx_eff cs [] B = cs"
  by (simp add: rdx_eff_def rdx_removed_def remove_all_def drop_refs_def)

lemma rdb_rel_noop: "lrn cs = [] ⟹ rdb_rel cs cs"
  unfolding rdb_rel_def by (rule exI[of _ "[]"]) (simp add: rdx_nil)

lemma rdb_rel_gc: "lrn cs = [] ⟹ gc_map_ok cs ρ A ⟹ rdb_rel cs (garbage_collect_eff cs ρ A)"
  unfolding rdb_rel_def by (rule exI[of _ "[]"]) (auto simp: rdx_nil)

theorem ms_solver_reduce_db'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
  shows "ms_solver_reduce_db' p ∙ s ⦃λr t. sstep s p {} t ∧
           ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ rdb_rel cs cs')))⦄"
proof -
  note w = solver_wfD[OF wf]
  have nf: "¬ failed cs" using w(1) by (simp add: W0_def)
  have aw: "arena_wf (ar cs)" by (rule wf_arena[OF wf])
  show ?thesis
  proof (rule ms_solver_reduce_db'_prefix[OF rep aw])
    assume "failed cs" then show "sstep s p {} s ∧ ((Result (0::8 word) = Result 0 ∧ Dead s p) ∨
          (Result (0::8 word) = Result 1 ∧ (∃cs'. solver_rep s p cs' ∧ rdb_rel cs cs')))" using nf by simp
  next
    assume "¬ failed cs" and ne: "lrn cs = []"
    show "ms_solver_check_garbage' p (garbage_frac_C (heap_MsSolver_C s p)) ∙ s
      ⦃λr t. sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ rdb_rel cs cs')))⦄"
    proof (rule runs_to_weaken[OF ms_solver_check_garbage'_wf_nv[OF rep wf nh]])
      fix r t
      assume "sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨
        (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ solver_wf cs' ∧ α cs' = α cs ∧ ASM cs' = ASM cs ∧ DC cs' = DC cs ∧
                          (cs' = cs ∨ (∃ρ B. gc_map_ok cs ρ B ∧ cs' = garbage_collect_eff cs ρ B)))))"
      then show "sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ rdb_rel cs cs')))"
        using rdb_rel_noop[OF ne] rdb_rel_gc[OF ne] by blast
    qed
  next
    fix t P assume "Dead t p" "solver_rep t p (cs⦇lrn := P, failed := True⦈)" "mset P = mset (lrn cs)" "sstep s p {} t"
    then show "sstep s p {} t ∧ ((Result (0::8 word) = Result 0 ∧ Dead t p) ∨
          (Result (0::8 word) = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ rdb_rel cs cs')))" by simp
  next
    fix n :: "64 word" and el t P
    assume "¬ failed cs" and nn: "unat n = length (lrn cs)" and "lrn cs ≠ []" and "∀x∈set (lrn cs). rd_good cs x"
      and rt: "solver_rep t p (cs⦇lrn := P⦈)" and P: "mset P = mset (lrn cs)"
      and st: "sstep s p {} t" and ld: "ldata t p = ldata s p"
    note R = rd_rm_spec[OF rt wf P nn nh, of el, unfolded ld]
    show "rd_rm p (ldata s p) n el ∙ t ⦃λr u. (∀v. r = Result v ⟶ sstep s p {} u ∧
            ((Result v = Result 0 ∧ Dead u p) ∨ (Result v = Result 1 ∧ (∃cs'. solver_rep u p cs' ∧ rdb_rel cs cs')))) ∧
          (∀v. r = Exn v ⟶ sstep s p {} u ∧
            ((Result v = Result 0 ∧ Dead u p) ∨ (Result v = Result 1 ∧ (∃cs'. solver_rep u p cs' ∧ rdb_rel cs cs'))))⦄"
      apply (rule runs_to_weaken[OF R])
      using sstep_trans[OF st] P unfolding rdb_rel_def apply auto
      by blast+
  qed
qed


text ‹The success effect keeps Search_Steps' maintenance invariants.›
theorem rdb_post:
  assumes st: "rdb_rel cs cs'" and wf: "solver_wf cs" and ai: "AINV F0 cs" and asm: "ASM cs"
    and dc: "DC cs" and q: "qh cs = length (trail cs)"
  shows "inp_maint_post F0 cs cs'"
proof -
  obtain P B where P: "mset P = mset (lrn cs)"
    and e: "cs' = rdx_eff cs P B ∨ (∃ρ A. gc_map_ok (rdx_eff cs P B) ρ A ∧ cs' = garbage_collect_eff (rdx_eff cs P B) ρ A)"
    using st unfolding rdb_rel_def by blast
  let ?X = "rdx_eff cs P B"
  have wX: "solver_wf ?X" by (rule rdx_wf[OF wf P])
  have aX: "AINV F0 ?X" by (rule rdx_AINV[OF wf P ai])
  note AD = rdx_ASM_DC[OF wf P asm dc, of B]
  show ?thesis using e
  proof (elim disjE exE conjE)
    assume "cs' = ?X" then show ?thesis using wX aX AD q by simp
  next
    fix ρ A assume g: "gc_map_ok ?X ρ A" and e': "cs' = garbage_collect_eff ?X ρ A"
    note G = garbage_collect_wf[OF wX g] and S = garbage_collect_sel[OF wX, of ρ A]
    have "AINV F0 cs'" unfolding e' using garbage_collect_AINV[OF wX g] aX by simp
    then show ?thesis using G AD S q unfolding e' by simp
  qed
qed



section ‹The tail of ‹ms_solver_simplify››

definition simp_db :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "simp_db solver out ≡ do {
              guard (λs. IS_VALID(MsSolver_C) s solver);
              condition (λs. 0x7FFFFFFF < MsIntVec_C.size_C (trail_C (heap_MsSolver_C s solver)))
                (solver_fail' solver)
                (condition (λs. 0x7FFFFFFFFFFFFFFF < clauses_literals_C (heap_MsSolver_C s solver))
                   (solver_fail' solver)
                   (condition (λs. 0x7FFFFFFFFFFFFFFF - clauses_literals_C (heap_MsSolver_C s solver)
                                   < learnts_literals_C (heap_MsSolver_C s solver))
                      (solver_fail' solver)
                      (do {
                         modify (λs. heap_MsSolver_C_map solver
                                (λ_. simpDB_assigns_C_update
                                      (λr. UCAST(64 → 32 signed) (MsIntVec_C.size_C (trail_C (heap_MsSolver_C s solver))))
                                      (heap_MsSolver_C s solver)) s);
                         modify (λs. heap_MsSolver_C_map solver
                                (λ_. simpDB_props_C_update
                                      (λr. UCAST(64 → 64 signed) (clauses_literals_C (heap_MsSolver_C s solver)) +
                                           UCAST(64 → 64 signed) (learnts_literals_C (heap_MsSolver_C s solver)))
                                      (heap_MsSolver_C s solver)) s);
                         guard (λs. IS_VALID(8 word) s out);
                         modify (heap_w8_update (λh. h(out := 1)));
                         return 1
                       })))
            }"

lemmas simp_tail_unf = simp_tail_def[folded simp_db_def]

lemma sint_add_nov:
  fixes a b :: "64 signed word"
  assumes "- 9223372036854775808 ≤ sint a + sint b" "sint a + sint b ≤ 9223372036854775807"
  shows "sint (a + b) = sint a + sint b"
  using assms by (simp add: sint_word_ariths signed_take_bit_int_eq_self)

lemma simp_db_spec:
  assumes rep: "solver_rep v p c" and lo: "sloc v p (ptr_span out)" and vo: "IS_VALID(8 word) v out"
  shows "simp_db p out ∙ v ⦃λr w. sstep v p (ptr_span out) w ∧ (∀x∈ptr_span out. heap_typing w x = heap_typing v x) ∧
           (∃c'. solver_rep w p c') ∧
           ((r = Result 0 ∧ Dead w p) ∨
            (r = Result 1 ∧ heap_w8 w out = 1 ∧ solver_rep w p (simpdb_upd c (length (trail c)))))⦄"
proof -
  note SF = solver_rep_scalars_heap[OF rep]
  have tl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C v (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail c)"
    using irep_len[OF solver_rep_ivec[OF rep, of ITrail]] by simp
  have cl: "clauses_literals_C (heap_MsSolver_C v p) = clauses_literals (ctr c)"
    and ll: "learnts_literals_C (heap_MsSolver_C v p) = learnts_literals (ctr c)"
    using SF by (simp_all add: scalars_fields_def)
  let ?sz = "MsIntVec_C.size_C (heap_MsIntVec_C v (PTR(MsIntVec_C) &(p→[''trail_C''])))"
  define K1 where "K1 = (ctr c)⦇simpDB_assigns := int (length (trail c))⦈"
  define x1 where "x1 = simpDB_assigns_C_update (λr. UCAST(64 → 32 signed) ?sz) (heap_MsSolver_C v p)"
  define v1 where "v1 = heap_MsSolver_C_map p (λ_. x1) v"
  have W1: "solver_rep v1 p (c⦇ctr := K1⦈) ∧ sstep v p {} v1" if sz: "¬ 0x7FFFFFFF < ?sz"
  proof -
    have u: "unat ?sz ≤ 2147483647" using sz by (simp add: word_less_nat_alt not_less)
    have "sint (UCAST(64 → 32 signed) ?sz) = int (unat ?sz)" by (rule sint_u64_s32[OF u])
    then have "sint (UCAST(64 → 32 signed) ?sz) = int (length (trail c))" by (simp only: tl)
    then show ?thesis unfolding v1_def
      by (intro pg_ctr_write[OF rep]) (use SF in ‹simp_all add: addr_eq_def scalars_fields_def x1_def K1_def›)
  qed
  define K2 where "K2 = K1⦇simpDB_props := int (unat (clauses_literals (ctr c)) + unat (learnts_literals (ctr c)))⦈"
  define x2 where "x2 = simpDB_props_C_update (λr. UCAST(64 → 64 signed) (clauses_literals_C (heap_MsSolver_C v1 p)) +
                                           UCAST(64 → 64 signed) (learnts_literals_C (heap_MsSolver_C v1 p))) (heap_MsSolver_C v1 p)"
  define v2 where "v2 = heap_MsSolver_C_map p (λ_. x2) v1"
  have e2: "simpdb_upd c (length (trail c)) = (c⦇ctr := K1⦈)⦇ctr := K2⦈"
    by (simp add: simpdb_upd_def K1_def K2_def)
  have W2: "solver_rep v2 p (simpdb_upd c (length (trail c))) ∧ sstep v1 p {} v2"
    if sz: "¬ 0x7FFFFFFF < ?sz" and c1: "¬ 0x7FFFFFFFFFFFFFFF < clauses_literals_C (heap_MsSolver_C v p)"
      and c2: "¬ 0x7FFFFFFFFFFFFFFF - clauses_literals_C (heap_MsSolver_C v p) < learnts_literals_C (heap_MsSolver_C v p)"
  proof -
    note R1 = W1[OF sz]
    have h1: "clauses_literals_C (heap_MsSolver_C v1 p) = clauses_literals (ctr c)"
      "learnts_literals_C (heap_MsSolver_C v1 p) = learnts_literals (ctr c)"
      using solver_rep_scalars_heap[OF R1[THEN conjunct1]] by (simp_all add: scalars_fields_def K1_def)
    have a: "unat (clauses_literals (ctr c)) ≤ 9223372036854775807" using c1 cl by (simp add: word_less_nat_alt not_less)
    have b: "unat (learnts_literals (ctr c)) ≤ 9223372036854775807 - unat (clauses_literals (ctr c))"
    proof -
      have "learnts_literals (ctr c) ≤ 0x7FFFFFFFFFFFFFFF - clauses_literals (ctr c)" using c2 cl ll by (simp add: not_less)
      moreover have "unat (0x7FFFFFFFFFFFFFFF - clauses_literals (ctr c)) = 9223372036854775807 - unat (clauses_literals (ctr c))"
        using a by (subst unat_sub) (simp_all add: word_le_nat_alt)
      ultimately show ?thesis by (simp add: word_le_nat_alt)
    qed
    have sa: "sint (UCAST(64 → 64 signed) (clauses_literals (ctr c))) = int (unat (clauses_literals (ctr c)))"
      using pg_sint_np[of "clauses_literals (ctr c)"] a pg_sint_ucast by (simp add: word_less_nat_alt not_less)
    have sb: "sint (UCAST(64 → 64 signed) (learnts_literals (ctr c))) = int (unat (learnts_literals (ctr c)))"
      using pg_sint_np[of "learnts_literals (ctr c)"] b pg_sint_ucast by (simp add: word_less_nat_alt not_less)
    have sum: "sint (UCAST(64 → 64 signed) (clauses_literals (ctr c)) + UCAST(64 → 64 signed) (learnts_literals (ctr c))) =
               int (unat (clauses_literals (ctr c)) + unat (learnts_literals (ctr c)))"
    proof -
      have r1: "- 9223372036854775808 ≤ sint (UCAST(64 → 64 signed) (clauses_literals (ctr c))) +
                  sint (UCAST(64 → 64 signed) (learnts_literals (ctr c)))" unfolding sa sb by linarith
      have r2: "sint (UCAST(64 → 64 signed) (clauses_literals (ctr c))) +
                  sint (UCAST(64 → 64 signed) (learnts_literals (ctr c))) ≤ 9223372036854775807"
        unfolding sa sb using a b by linarith
      show ?thesis unfolding sint_add_nov[OF r1 r2] sa sb by (simp only: of_nat_add)
    qed
    show ?thesis unfolding v2_def e2
      by (intro pg_ctr_write[OF R1[THEN conjunct1]])
         (use solver_rep_scalars_heap[OF R1[THEN conjunct1]] sum h1 in ‹simp_all add: addr_eq_def scalars_fields_def x2_def K2_def›)
  qed
  have FIN: "IS_VALID(8 word) v out ∧ sstep v p (ptr_span out) (heap_w8_update (λh. h(out := 1)) v2) ∧
             solver_rep (heap_w8_update (λh. h(out := 1)) v2) p (simpdb_upd c (length (trail c))) ∧
             heap_w8 (heap_w8_update (λh. h(out := 1)) v2) out = 1"
    if A: "¬ 0x7FFFFFFF < ?sz" "¬ 0x7FFFFFFFFFFFFFFF < clauses_literals_C (heap_MsSolver_C v p)"
      "¬ 0x7FFFFFFFFFFFFFFF - clauses_literals_C (heap_MsSolver_C v p) < learnts_literals_C (heap_MsSolver_C v p)"
  proof -
    note R1 = W1[OF A(1)] and R2 = W2[OF A(1-3)]
    have st2: "sstep v p {} v2" using sstep_trans[OF R1[THEN conjunct2] R2[THEN conjunct2]] .
    have L: "sloc v2 p (ptr_span out) ∧ IS_VALID(8 word) v2 out" by (rule sloc_step0[OF st2 lo vo])
    note O = out_write_step[OF R2[THEN conjunct1] L[THEN conjunct1], of 1]
    show ?thesis using O sstep_trans[OF st2 O[THEN conjunct2, THEN conjunct1]] vo by simp
  qed
  have DD: "sstep v p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing v x)" if "sstep v p {} u" for u
    using sstep_mono[OF that, of "ptr_span out"] sstep_typing_out[OF that lo] by simp
  have DD1: "sstep v p {ptr_val out..+Suc 0} u" if "sstep v p {} u" for u
    using DD[OF that] by simp
  have DD2: "heap_typing u x = heap_typing v x" if "sstep v p {} u" "x ∈ {ptr_val out..+Suc 0}" for u x
    using DD[OF that(1)] that(2) by simp
  show ?thesis
    unfolding simp_db_def
    supply bcp_solver_fail'_vcg[OF rep sstep_refl[of v p "{}"], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    using FIN unfolding v2_def x2_def v1_def x1_def by (auto simp: Dead_def intro: DD1 DD2)
qed


definition simp_tail_post :: "cst ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "simp_tail_post c2 p out r u ≡ (r = Result 0 ∧ Dead u p) ∨
     (r = Result 1 ∧ heap_w8 u out = 1 ∧
      (∃tg ρ B H IX. (tg ⟶ gc_map_ok c2 ρ B) ∧ rebuild_ok c2 H IX ∧
         solver_rep u p (simpdb_upd (rebuild_eff (check_garbage_eff tg ρ B c2) H IX) (length (trail c2)))))"

lemma simp_tail_spec:
  assumes rep: "solver_rep t p c2" and wf2: "solver_wf c2" and nh: "coll_hook (hooks c2) = 0"
    and lo: "sloc t p (ptr_span out)" and vo: "IS_VALID(8 word) t out"
  shows "simp_tail p out ∙ t ⦃λr u. sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
           (∃c'. solver_rep u p c') ∧ simp_tail_post c2 p out r u⦄"
proof -
  have ty0: "∀x∈ptr_span out. heap_typing u x = heap_typing t x" if "sstep t p {} u" for u
    by (rule sstep_typing_out[OF that lo]) simp
  have dead: "sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
      (∃c'. solver_rep u p c') ∧ simp_tail_post c2 p out (Result 0) u"
    if "sstep t p {} u" "Dead u p" for u
    using that sstep_mono[OF that(1)] ty0[OF that(1)] by (auto simp: simp_tail_post_def Dead_def)
  have after: "simp_db p out ∙ u2 ⦃λr u. sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
      (∃c'. solver_rep u p c') ∧ simp_tail_post c2 p out r u⦄"
    if st2: "sstep t p {} u2" and g: "tg ⟶ gc_map_ok c2 ρ B" and hk: "rebuild_ok (check_garbage_eff tg ρ B c2) H IX"
      and r2: "solver_rep u2 p (rebuild_eff (check_garbage_eff tg ρ B c2) H IX)" for u2 tg ρ B H IX
  proof -
    let ?c4 = "rebuild_eff (check_garbage_eff tg ρ B c2) H IX"
    have g': "tg ⟹ gc_map_ok c2 ρ B" using g by blast
    have tr: "trail ?c4 = trail c2" using check_garbage_sel(1)[OF wf2, of tg ρ B] by simp
    have L: "sloc u2 p (ptr_span out) ∧ IS_VALID(8 word) u2 out" by (rule sloc_step0[OF st2 lo vo])
    have hk2: "rebuild_ok c2 H IX" using hk check_garbage_sel[OF wf2, of tg ρ B] by (simp add: rebuild_ok_def)
    show ?thesis
      apply (rule runs_to_weaken[OF simp_db_spec[OF r2 L[THEN conjunct1] L[THEN conjunct2]]])
      using sstep_trans[OF st2] ty0[OF st2] tr g hk2 unfolding simp_tail_post_def by fastforce
  qed
  show ?thesis
    unfolding simp_tail_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    apply (rule runs_to_weaken[OF ms_solver_check_garbage'_wf_nv[OF rep wf2 nh]])
    subgoal premises Q for r1 u1
    proof -
      have st1: "sstep t p {} u1" using Q by simp
      consider (d) "r1 = Result 0" "Dead u1 p"
        | (o) cs' where "r1 = Result 1" "solver_rep u1 p cs'" "solver_wf cs'"
            "cs' = c2 ∨ (∃ρ B. gc_map_ok c2 ρ B ∧ cs' = garbage_collect_eff c2 ρ B)"
        using Q by blast
      then show ?thesis
      proof cases
        case d
        then show ?thesis using dead[OF st1] by simp
      next
        case (o cs')
        note r1 = o(1) and R1 = o(2) and W1 = o(3)
        obtain tg ρ B where g: "tg ⟶ gc_map_ok c2 ρ B" and ce: "cs' = check_garbage_eff tg ρ B c2"
          using o(4) by (metis check_garbage_eff_def)
        show ?thesis
          unfolding r1
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF ms_solver_rebuild_order_heap'_wf[OF R1 W1]])
          subgoal premises U for r2 u2
          proof -
            have st2: "sstep t p {} u2" using sstep_trans[OF st1] U by blast
            consider (d2) "r2 = Result 0" "Dead u2 p"
              | (o2) H IX where "r2 = Result 1" "solver_rep u2 p (rebuild_eff cs' H IX)" "rebuild_ok cs' H IX"
              using U by blast
            then show ?thesis
            proof cases
              case d2
              then show ?thesis using dead[OF st2] by simp
            next
              case (o2 H IX)
              show ?thesis unfolding o2(1)
                apply simp
                by (rule runs_to_weaken[OF after[OF st2 g o2(3)[unfolded ce] o2(2)[unfolded ce]]]) simp
            qed
          qed
          done
      qed
    qed
    done
qed



section ‹‹ms_solver_simplify››

lemma simp_removed_hooks [simp]: "hooks (simp_removed c) = hooks c" "cfg (simp_removed c) = cfg c"
  by (simp_all add: simp_removed_def Let_def remove_satisfied_eff_def)

lemma simp_tail_post_frame:
  assumes P: "simp_tail_post c2 p out r u" and fr: "lframe X u u'" and d1: "X ∩ sfp u p = {}" and d2: "X ∩ ptr_span out = {}"
  shows "simp_tail_post c2 p out r u'"
proof -
  have w: "heap_w8 u' out = heap_w8 u out" using fr d2 by (auto simp: lframe_def heaps_agree_def Int_commute)
  have R: "solver_rep u' p c" if "solver_rep u p c" for c using solver_rep_frame[OF that fr d1] by simp
  have D: "Dead u' p" if "Dead u p" using Dead_frame[OF that fr d1] .
  show ?thesis using P R D w unfolding simp_tail_post_def by metis
qed

text ‹The continuation outcome of ‹ms_solver_simplify›: ‹simp_tail› on
  ‹simp_removed c1›.›
abbreviation simp_T :: "MsSolver_C ptr ⇒ 8 word ptr ⇒ cst ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "simp_T p out c1 ≡ simp_tail_post (simp_removed c1) p out"

text ‹Configuration condition ‹coll_hook = NULL› (as for ‹reduce_db›); the
  propagation step keeps the hooks (‹prel›, Propagate).›
theorem ms_solver_simplify'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and d0: "tlim cs = []"
    and lo: "sloc s p (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and nh0: "coll_hook (hooks cs) = 0"
  shows "ms_solver_simplify' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
           simp_post (simp_T p out) cs p out r t⦄"
proof (rule ms_solver_simplify'_prefix[OF rep wf lo vo])
  fix t c1
  assume pp: "pg_post cs c1 cref_undef" and po: "PO c1" and q: "qh c1 = length (trail c1)"
    and r2: "solver_rep t p (simp_removed c1)" and lo2: "sloc t p (ptr_span out)" and vo2: "IS_VALID(8 word) t out"
  have wf1: "solver_wf c1" by (rule inp_prop_PO(1)[OF po q])
  have d1: "dl c1 = 0" using pg_postD(1)[OF pp] d0 by (simp add: prel_def dl_def)
  have wf2: "solver_wf (simp_removed c1)" by (rule simp_removed_wf[OF wf1 d1])
  have nh: "coll_hook (hooks (simp_removed c1)) = 0" using pg_postD(1)[OF pp] nh0 by (simp add: prel_def)
  show "simp_tail p out ∙ t ⦃λr u. sstep t p (ptr_span out) u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
           (∃c'. solver_rep u p c') ∧ simp_T p out c1 r u⦄"
    by (rule simp_tail_spec[OF r2 wf2 nh lo2 vo2])
next
  fix c1 r u X u'
  assume "simp_T p out c1 r u" "lframe X u u'" "X ∩ sfp u p = {}" "X ∩ ptr_span out = {}"
  then show "simp_T p out c1 r u'" by (rule simp_tail_post_frame)
qed

text ‹Every normal outcome from an ‹ok› level-0 state is an
  ‹inp_simplify pg_rel› step of Input_Steps.›
corollary ms_solver_simplify'_inp:
  assumes P: "simp_post (simp_T p out) cs p out (Result 1) t" and okc: "ok cs" and d0: "tlim cs = []"
    and wf: "solver_wf cs"
  shows "∃cs'. solver_rep t p cs' ∧ inp_simplify pg_rel cs cs'"
proof (rule simp_post_inp_simplify[OF P okc d0])
  fix c1 assume T: "simp_T p out c1 (Result 1) t"
  obtain tg ρ B H IX where g: "tg ⟶ gc_map_ok (simp_removed c1) ρ B"
    and hk: "rebuild_ok (simp_removed c1) H IX"
    and r: "solver_rep t p (simpdb_upd (rebuild_eff (check_garbage_eff tg ρ B (simp_removed c1)) H IX) (length (trail c1)))"
  proof -
    have "∃tg ρ B H IX. (tg ⟶ gc_map_ok (simp_removed c1) ρ B) ∧ rebuild_ok (simp_removed c1) H IX ∧
            solver_rep t p (simpdb_upd (rebuild_eff (check_garbage_eff tg ρ B (simp_removed c1)) H IX) (length (trail c1)))"
      using T by (simp add: simp_tail_post_def)
    then show ?thesis using that by blast
  qed
  have hk1: "rebuild_ok c1 H IX" using hk by (simp add: rebuild_ok_def)
  have "solver_rep t p (simplify_eff c1 tg ρ B H IX)" using r by (simp add: simplify_eff_def)
  then show "∃tg ρ B H IX. (tg ⟶ gc_map_ok (simp_removed c1) ρ B) ∧ rebuild_ok c1 H IX ∧
                           solver_rep t p (simplify_eff c1 tg ρ B H IX)" using g hk1 by blast
qed



section ‹The two maintenance functions as Search_Steps' step relation›

text ‹‹reduce_db› with the per-position float outcome (‹rdb_rel›) or
  ‹simplify› (‹inp_simplify pg_rel›); both C specs above produce these.›
definition maint4 :: "cst ⇒ cst ⇒ bool" where
  "maint4 cs cs' ⟷ rdb_rel cs cs' ∨ inp_simplify pg_rel cs cs'"

theorem maint4_ok: "maint_ok F0 maint4"
  unfolding maint_ok_def
proof (intro allI impI)
  fix cs cs' assume st: "maint4 cs cs'" and wf: "solver_wf cs" and okc: "ok cs" and ai: "AINV F0 cs"
    and asm: "ASM cs" and dc: "DC cs" and q: "qh cs = length (trail cs)"
  show "inp_maint_post F0 cs cs'"
    using st rdb_post[OF _ wf ai asm dc q] inp_simplify_post[OF pg_rel_inp_prop_ok _ wf okc ai dc]
    unfolding maint4_def by blast
qed

end
