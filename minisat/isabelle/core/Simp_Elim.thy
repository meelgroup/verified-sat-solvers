(* WP5 Simp_Elim: ms_simp_eliminate_var' (c/minisat_simp.c, with change A13).

   The C order of the elimination is: eliminated[v] := 1, set_decision_var,
   the records, the removal of every clause on v, then the resolvents are
   added one by one (through ms_simp_add_clause on a stack-local copy of
   add_tmp), then backward subsumption.  Between the removals and the last
   add the state does not satisfy linv F for the input formula F (the
   resolvents that make the recorded clauses recoverable are not all there
   yet).  The proof therefore runs the middle part against an intermediate
   formula: right after the removals the state satisfies linv Gs for
   Gs = its own current clauses (linv_elim_mid), each add extends Gs by the
   added clause (ms_simp_add_clause'_full), and once all resolvents are in,
   linv_elim_fin turns linv Gs back into linv F (via linv_elim_merge of
   Simp_Steps).  simp_wf_full_reform swaps the formula of simp_wf_full. *)
theory Simp_Elim
  imports Simp_Elim0
begin

section ‹Elimination at the view level›

lemma erecs_ok_elim:
  assumes e: "erecs_ok n X E" and v: "lit_var p = v" "lit_ok p" "v < n" "n < 1073741823"
    and S: "∀C∈set S. p ∈ set C ∧ clause_ok n C"
  shows "erecs_ok n (insert v X) (E @ concat (map (rec_clause v) S) @ rec_unit (lit_neg p))"
proof -
  have pv: "valid_lit n p" using v by (simp add: valid_lit_def lit_ok_def)
  have wp: "wlit p" using valid_wlit[OF v(4) pv] .
  have SS0: "∀C∈set S. p ∈ set C ∧ distinct (map lit_var C) ∧ rwf n C"
    using S clause_ok_rwf[OF _ _ v(4) order_refl] by (fastforce simp: clause_ok_def)
  note er = elim_recs[OF v(1) wp v(3) SS0]
  obtain Rs where Rs: "ewf_recs n E Rs" "rpiv Rs ⊆ X" "∀u∈X. ∃x. [x] ∈ set Rs ∧ lit_var x = u"
    using e by (auto simp: erecs_ok_def)
  let ?Rs' = "Rs @ map (rec_lits v) S @ [[lit_neg p]]"
  have a: "ewf_recs n (E @ concat (map (rec_clause v) S) @ rec_unit (lit_neg p)) ?Rs'"
    using ewf_recs_append[OF Rs(1) er(1)] by simp
  have "rpiv ?Rs' = rpiv Rs ∪ {v}"
    by (simp only: rpiv_append[of Rs "map (rec_lits v) S @ [[lit_neg p]]"] er(2))
  then have b: "rpiv ?Rs' ⊆ insert v X" using Rs(2) by blast
  have c: "∀u∈insert v X. ∃x. [x] ∈ set ?Rs' ∧ lit_var x = u" using Rs(3) v(1) by auto
  show ?thesis unfolding erecs_ok_def using a b c by blast
qed

text ‹After the records and the removals (before any resolvent is added): the
  state satisfies ‹linv› for its own current clauses.›
theorem linv_elim_mid:
  assumes inv: "linv F V" and v: "v < vn V" "lit_var p = v" "lit_ok p"
    and S: "∀C∈set S. C ∈ set (vcur V) ∧ p ∈ set C"
    and sub: "∀C∈set (vcur V'). C ∈ set (vcur V) ∧ v ∉ lit_var ` set C"
    and E': "vE V' = vE V @ concat (map (rec_clause v) S) @ rec_unit (lit_neg p)"
    and fr: "velim V' = insert v (velim V)" "vn V' = vn V"
      "insert v (velim V) ∩ vdec V' = {}" "insert v (velim V) ∩ vfroz V' = {}"
  shows "linv (vcur V') V'"
proof -
  note D = linvD[OF inv]
  have I4: "erecs_ok (vn V') (velim V') (vE V')"
    unfolding E' fr(1,2) by (rule erecs_ok_elim[OF D(7) v(2,3,1) D(1)]) (use S D(3) in blast)
  have okc: "C ∈ set (vcur V') ⟹ clause_ok (vn V') C" for C using sub D(3) fr(2) by auto
  have nel: "C ∈ set (vcur V') ⟹ l ∈ set C ⟹ lit_var l ∉ velim V'" for C l
  proof -
    assume C: "C ∈ set (vcur V')" and l: "l ∈ set C"
    have "lit_var l ≠ v" using sub C l by force
    moreover have "lit_var l ∉ velim V" using D(6) sub C l by (fastforce simp: fvars_def)
    ultimately show ?thesis using fr(1) by simp
  qed
  have I2: "models (asg (ext (vE V') M)) (vcur V')" if "models (asg M) (vcur V')" for M
    using that erecs_lit_true_other[OF I4] nel by (fastforce simp: models_def clause_true_def)
  have I3: "∀u∈velim V'. u < vn V' ∧ u ∉ fvars (vcur V') ∧ u ∉ vdec V' ∧ u ∉ vfroz V'"
    using D(6) v(1) fr nel by (fastforce simp: fvars_def)
  have I1: "∀C∈set (vcur V'). vcur V' ⊨c C" by (auto simp: entails_def models_def)
  have VL: "∀C∈set (vcur V'). ∀l∈set C. valid_lit (vn V') l" using okc by (simp add: clause_ok_def)
  show ?thesis unfolding linv_def using D(1) fr(2) VL okc I1 I2 I3 I4 by simp
qed

text ‹From ‹linv Gs› back to models of ‹Gs› for an arbitrary assignment, when ‹Gs›
  mentions only non-eliminated variables below ‹vn›.›
lemma linv_models_back:
  assumes inv: "linv Gs V" and gv: "∀C∈set Gs. ∀l∈set C. valid_lit (vn V) l ∧ lit_var l ∉ velim V"
    and m: "models σ (vcur V)"
  shows "models σ Gs"
proof -
  note D = linvD[OF inv]
  define M where "M = map (λu. if σ u then 0 else 1 :: int) [0..<vn V]"
  have aM: "u < vn V ⟹ asg M u = σ u" for u by (simp add: M_def asg_def)
  have dM: "dfd (vn V) (velim V) M" by (auto simp: dfd_def M_def)
  have lt: "lit_var l < vn V ⟹ lit_true (asg M) l ⟷ lit_true σ l" for l by (simp add: lit_true_def aM)
  have "models (asg M) (vcur V)"
    using m D(3) lt by (fastforce simp: models_def clause_true_def clause_ok_def valid_lit_def)
  then have e: "models (asg (ext (vE V) M)) Gs" using D(5)[OF dM] by blast
  show ?thesis
    unfolding models_def clause_true_def
  proof
    fix C assume C: "C ∈ set Gs"
    then obtain l where l: "l ∈ set C" "lit_true (asg (ext (vE V) M)) l" using e by (auto simp: models_def clause_true_def)
    have "lit_true (asg M) l" using l erecs_lit_true_other[OF D(7)] gv C by blast
    then show "∃l∈set C. lit_true σ l" using l(1) lt gv C by (auto simp: valid_lit_def)
  qed
qed

text ‹All resolvents added: ‹linv Gs› for the intermediate formula ‹Gs› (the
  surviving clauses without ‹v› and the non-tautological merges) gives ‹linv F›
  for the input formula.›
theorem linv_elim_fin:
  assumes inv: "linv F V" and v: "v < vn V" "v ∉ velim V" "v ∉ vfroz V"
    and P: "∀C∈set Pos. C ∈ set (vcur V) ∧ mk_lit v False ∈ set C"
    and N: "∀D∈set Neg. D ∈ set (vcur V) ∧ mk_lit v True ∈ set D"
    and occ: "∀C∈set (vcur V). v ∈ lit_var ` set C ⟶ C ∈ set Pos ∪ set Neg"
    and E': "vE V' = vE V @ concat (map (rec_clause v) (if length Neg < length Pos then Neg else Pos)) @
                     rec_unit (mk_lit v (¬ length Neg < length Pos))"
    and fr: "velim V' = insert v (velim V)" "vn V' = vn V"
    and Gs: "linv Gs V'"
    and G1: "∀C∈set Gs. (C ∈ set (vcur V) ∧ v ∉ lit_var ` set C) ∨
                        (∃C'∈set Pos. ∃D∈set Neg. ∃r. merge v C' D = Some r ∧ set C = set r)"
    and G2: "∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ C ∈ set Gs"
    and G3: "∀C∈set Pos. ∀D∈set Neg. ∀r. merge v C D = Some r ⟶ (∃C''∈set Gs. set C'' = set r)"
  shows "linv F V'"
proof -
  note Dn = linvD[OF inv] and DG = linvD[OF Gs]
  let ?p = "mk_lit v False"
  have lp: "lit_var ?p = v" "lit_neg ?p = mk_lit v True" by simp_all
  have okc: "C ∈ set (vcur V) ⟹ distinct (map lit_var C) ∧ (∀x∈set C. lit_ok x)" for C
    using Dn(3) by (auto simp: clause_ok_def valid_lit_def lit_ok_def)
  have vl: "C ∈ set (vcur V) ⟹ l ∈ set C ⟹ valid_lit (vn V) l ∧ lit_var l ∉ velim V" for C l
    using Dn(3,6) by (fastforce simp: clause_ok_def fvars_def)
  have mres: "set r = set (resolve ?p C D) ∧ vcur V ⊨c r"
    if C: "C ∈ set Pos" and D: "D ∈ set Neg" and mr: "merge v C D = Some r" for C D r
  proof -
    have cC: "C ∈ set (vcur V)" "?p ∈ set C" using P C by auto
    have cD: "D ∈ set (vcur V)" "lit_neg ?p ∈ set D" using N D by auto
    have e1: "set r = set (resolve ?p C D)"
      using merge_props(2)[OF conjunct1[OF okc[OF cC(1)]] conjunct1[OF okc[OF cD(1)]]
              conjunct2[OF okc[OF cC(1)]] conjunct2[OF okc[OF cD(1)]] mr]
            rset_resolve[OF cC(2) cD(2) conjunct1[OF okc[OF cC(1)]] conjunct1[OF okc[OF cD(1)]]] by simp
    have "vcur V ⊨c resolve ?p C D"
      by (rule resolve_sound[OF _ _ cC(2) cD(2)]) (use cC(1) cD(1) in ‹auto simp: entails_def models_def›)
    then show ?thesis using e1 clause_true_set_cong by (metis entails_def)
  qed
  have gv: "∀C∈set Gs. ∀l∈set C. valid_lit (vn V') l ∧ lit_var l ∉ velim V'"
  proof (intro ballI)
    fix C l assume C: "C ∈ set Gs" and l: "l ∈ set C"
    from G1 C show "valid_lit (vn V') l ∧ lit_var l ∉ velim V'"
    proof (elim ballE disjE conjE bexE exE)
      assume "C ∈ set (vcur V)" "v ∉ lit_var ` set C"
      then show ?thesis using vl l fr by force
    next
      fix C' D r assume C': "C' ∈ set Pos" and D: "D ∈ set Neg" and mr: "merge v C' D = Some r"
        and sr: "set C = set r"
      have "l ∈ set (resolve ?p C' D)" using mres[OF C' D mr] l sr by simp
      moreover have "set (resolve ?p C' D) = Simp_Model.rset v C' D"
        using rset_resolve[of ?p C' D] P N C' D okc by fastforce
      ultimately have "(l ∈ set C' ∨ l ∈ set D) ∧ lit_var l ≠ v" by (simp add: Simp_Model.rset_def)
      then show ?thesis using vl P N C' D fr by fastforce
    qed simp
  qed
  have entG: "vcur V ⊨c C" if C: "C ∈ set Gs" for C
  proof -
    from G1 C show ?thesis
    proof (elim ballE disjE conjE bexE exE)
      assume "C ∈ set (vcur V)" then show ?thesis by (auto simp: entails_def models_def)
    next
      fix C' D r assume "C' ∈ set Pos" "D ∈ set Neg" "merge v C' D = Some r" "set C = set r"
      then show ?thesis using mres clause_true_set_cong by (metis entails_def)
    qed simp
  qed
  have ent: "∀D∈set (vcur V'). vcur V ⊨c D"
    using DG(4) entG by (auto simp: entails_def models_def)
  have sem: "∀σ. models σ (vcur V') ⟶
                (∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true σ C) ∧
                (∀C∈set Pos. ∀D∈set Neg. ∀r. merge v C D = Some r ⟶ clause_true σ r)"
  proof (intro allI impI)
    fix σ assume m: "models σ (vcur V')"
    have mg: "models σ Gs" by (rule linv_models_back[OF Gs gv m])
    have "clause_true σ r" if h: "C ∈ set Pos" "D ∈ set Neg" "merge v C D = Some r" for C D r
    proof -
      obtain C'' where "C'' ∈ set Gs" "set C'' = set r" using G3 h by blast
      then show ?thesis using mg clause_true_set_cong[of C'' r σ] by (simp add: models_def)
    qed
    then show "(∀C∈set (vcur V). v ∉ lit_var ` set C ⟶ clause_true σ C) ∧
               (∀C∈set Pos. ∀D∈set Neg. ∀r. merge v C D = Some r ⟶ clause_true σ r)"
      using G2 mg by (auto simp: models_def)
  qed
  have ok: "∀D∈set (vcur V'). clause_ok (vn V) D ∧ (∀l∈set D. lit_var l ∉ insert v (velim V))"
    using DG(3,6) fr by (fastforce simp: fvars_def)
  have fr2: "insert v (velim V) ∩ vdec V' = {}" "insert v (velim V) ∩ vfroz V' = {}"
    using DG(6) fr(1) by auto
  show ?thesis by (rule linv_elim_merge[OF inv v P N occ E' fr(1,2) fr2 ent sem ok])
qed

text ‹Swapping the formula of ‹simp_wf_full›: only ‹simp_inv› reads it.›
lemma simp_wf_full_reform:
  assumes "simp_wf_full H Gs R X Z S" "ok (sb S) ⟹ linv F (sv S)" "¬ ok (sb S) ⟹ ¬ satisfiable F"
  shows "simp_wf_full H F R X Z S"
  using assms by (auto simp: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def)

text ‹An added clause entailed by the input formula leaves the invariant for the
  input formula.›
lemma linv_drop_entailed:
  assumes l: "linv (F @ Cs) V" and e: "∀C∈set Cs. F ⊨c C"
  shows "linv F V"
proof -
  note D = linvD[OF l]
  have "∀C∈set (vcur V). F ⊨c C" using D(4) e by (auto simp: entails_def models_def)
  then show ?thesis using D unfolding linv_def by (auto simp: models_def)
qed


section ‹The function as AutoCorres2 produces it›

text ‹Body of the classification loop over the occurrence list (C lines 676-683).›
definition ev_cbody where
  "ev_cbody list bs positive negative var ≡ (λi. do {
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list);
                 guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s list) +⇩p uint i)) });
     reference ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s list) +⇩p uint i));
     clause ← gets_the (ms_arena_get_const' (sar bs) reference);
     when (clause = NULL) (throw (Inr ()));
     guard (λs. IS_VALID(MsClause_C) s clause);
     (j, pos) ← liftE (whileLoop (λ(j, pos) s. j < lsize s clause)
        (λ(j, pos). do {
           guard (λs. - 1073741824 ≤ var);
           guard (λs. 2 * var ≤ INT_MAX);
           guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))) (uint j)));
           pos ← condition (λs. heap_w32 s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))) (uint j)) =
                                2 * word_of_int var)
                   (return 1) (return pos);
           return (j + 1, pos) })
        (0, 0));
     ret'_Bool'1 ← liftE (ms_cref_vec_push' (if pos ≠ 0 then positive else negative) reference);
     when (ret'_Bool'1 = 0) (throw (Inr ()));
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list); return (i + 1) })
   })"

text ‹Body of the inner counting loop (C lines 686-696): ‹merge_size› and the limits.›
definition ev_mbody where
  "ev_mbody solver list positive negative var i ≡ (λ(count, j). do {
     count ← heap_w8.assume_with_fresh_stack_ptr 1 (λt. UNIV)
       (λmerged⇩p. heap_MsIntSlot_C.assume_with_fresh_stack_ptr 1 (λs. UNIV)
         (λsize⇩p. do {
            liftE (do { guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
                        guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j)) });
            left ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
            right ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j));
            ret'_Bool'1 ← liftE (ms_simp_merge_size' solver left right var (nxp size⇩p) merged⇩p);
            when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
            condition (λs. heap_w8 s merged⇩p ≠ 0)
              (do {
                 length ← gets (λs. nxv s size⇩p);
                 ret ← liftE (do { guard (λs. count ≠ INT_MAX ⟶ IS_VALID(MsCRefVec_C) s list);
                                   gets (λs. if count = INT_MAX ∨ 0x7FFFFFFF < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)
                                             then 1 else 0) });
                 unless (ret = 0) (throw (Inl (Inr ())));
                 liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list);
                             guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                             guard (λs. - LONG_MAX - 1 ≤ sint (MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) +
                                                         sint (grow_C (heap_MsSimpSolver_C s solver)));
                             guard (λs. sint (MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) +
                                        sint (grow_C (heap_MsSimpSolver_C s solver)) ≤ LONG_MAX) });
                 limit ← gets (λs. sint (MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) +
                                   sint (grow_C (heap_MsSimpSolver_C s solver)));
                 when (limit < - INT_MAX - 1 ∨ INT_MAX < limit) (throw (Inl (Inr ())));
                 liftE (do { guard (λs. 0 ≤ 2147483649 + count); guard (λs. count < INT_MAX) });
                 count ← return (count + 1);
                 ret ← liftE (condition (λs. limit < count) (return 1)
                         (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                               ret ← gets (λs. clause_lim_C (heap_MsSimpSolver_C s solver) ≠ - 1);
                               gets (λs. if ret ∧ sint (clause_lim_C (heap_MsSimpSolver_C s solver)) < length
                                         then 1 else 0) }));
                 unless (ret = 0) (throw (Inr ()));
                 return count
               })
              (return count) }));
     return (count, j + 1)
   })"

text ‹Body of the record loop (C lines 703-704).›
definition ev_rbody where
  "ev_rbody solver var records ≡ (λi. do {
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s records);
                 guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s records) +⇩p uint i)) });
     reference ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s records) +⇩p uint i));
     ret'_Bool'1 ← liftE (simp_record_clause' solver var reference);
     when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s records); return (i + 1) })
   })"

text ‹Body of the removal loop (C lines 706-707).›
definition ev_dbody where
  "ev_dbody solver list ≡ (λi. do {
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list);
                 guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s list) +⇩p uint i)) });
     reference ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s list) +⇩p uint i));
     ret'_Bool'1 ← liftE (ms_simp_remove_clause' solver reference);
     when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list); return (i + 1) })
   })"

text ‹The add of one resolvent through a stack-local copy of ‹add_tmp› (A13, C lines 712-719).›
definition ev_add where
  "ev_add solver bs consistent ≡
     heap_MsIntVec_C.guard_with_fresh_stack_ptr 1 (λt. UNIV)
       (λresolvent⇩p. do {
          ret ← liftE (ms_vec_init' resolvent⇩p);
          ret'_Bool'1 ← liftE (ms_vec_copy' (PTR(MsIntVec_C) &(bs→[''add_tmp_C''])) resolvent⇩p);
          when (ret'_Bool'1 = 0) (do { ret ← liftE (ms_vec_clear' resolvent⇩p 1); throw (Inl (Inr ())) });
          guard (λs. IS_VALID(8 word) s consistent);
          ret'_Bool'1 ← liftE (ms_simp_add_clause' solver resolvent⇩p consistent);
          when (ret'_Bool'1 = 0) (do { ret ← liftE (ms_vec_clear' resolvent⇩p 1); throw (Inl (Inr ())) });
          ret'_Bool'1 ← liftE (ms_vec_copy' resolvent⇩p (PTR(MsIntVec_C) &(bs→[''add_tmp_C''])));
          when (ret'_Bool'1 = 0) (do { ret ← liftE (ms_vec_clear' resolvent⇩p 1); throw (Inl (Inr ())) });
          ret ← liftE (ms_vec_clear' resolvent⇩p 1);
          guard (λs. IS_VALID(8 word) s consistent);
          condition (λs. heap_w8 s consistent = 0) (throw (Inr ())) skip
        })"

text ‹Body of the inner resolvent loop (C lines 709-720).›
definition ev_abody where
  "ev_abody solver bs positive negative var consistent i ≡ (λj. do {
     heap_w8.guard_with_fresh_stack_ptr 1 (λt. UNIV)
       (λmerged⇩p. do {
          liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s positive);
                      guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
                      guard (λs. IS_VALID(MsCRefVec_C) s negative);
                      guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j)) });
          left ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
          right ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j));
          ret'_Bool'1 ← liftE (ms_simp_merge' solver left right var (PTR(MsIntVec_C) &(bs→[''add_tmp_C''])) merged⇩p);
          when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
          guard (λs. IS_VALID(8 word) s merged⇩p);
          condition (λs. heap_w8 s merged⇩p ≠ 0) (ev_add solver bs consistent) skip
        });
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s negative); return (j + 1) })
   })"

text ‹Body of the watch-list release loop (C lines 723-725).›
definition ev_wbody where
  "ev_wbody watches ≡ (λi. do {
     guard (λs. IS_VALID(MsWatchList_C) s (watches +⇩p uint i));
     ret ← condition (λs. MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C s (watches +⇩p uint i))) = 0)
             (ms_watcher_vec_clear' (PTR(MsWatcherVec_C) &(watches +⇩p uint i→[''entries_C''])) 1)
             skip;
     return (i + 1)
   })"

lemmas ev_fold0 = ms_simp_eliminate_var'_def[folded ev_add_def]
lemmas ev_fold = ev_fold0[folded ev_cbody_def ev_mbody_def ev_rbody_def ev_dbody_def ev_abody_def ev_wbody_def]

text ‹‹ev_fold› contains all of ‹ev_cbody›, ‹ev_mbody›, ‹ev_rbody›, ‹ev_dbody›, ‹ev_abody›
  (with ‹ev_add›) and ‹ev_wbody› (checked with ‹Term.add_const_names› when written).›

text ‹The two stack cells of one counting step, folded so that ‹runs_to_vcg›
  does not descend into them.›
definition ev_msz where
  "ev_msz solver list positive negative var i cnt j ≡
     heap_w8.assume_with_fresh_stack_ptr 1 (λt. UNIV)
       (λmerged⇩p. heap_MsIntSlot_C.assume_with_fresh_stack_ptr 1 (λs. UNIV)
         (λsize⇩p. do {
            liftE (do { guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
                        guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j)) });
            left ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
            right ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j));
            ret'_Bool'1 ← liftE (ms_simp_merge_size' solver left right var (nxp size⇩p) merged⇩p);
            when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
            condition (λs. heap_w8 s merged⇩p ≠ 0)
              (do {
                 length ← gets (λs. nxv s size⇩p);
                 ret ← liftE (do { guard (λs. cnt ≠ INT_MAX ⟶ IS_VALID(MsCRefVec_C) s list);
                                   gets (λs. if cnt = INT_MAX ∨ 0x7FFFFFFF < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)
                                             then 1 else 0) });
                 unless (ret = 0) (throw (Inl (Inr ())));
                 liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s list);
                             guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                             guard (λs. - LONG_MAX - 1 ≤ sint (MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) +
                                                         sint (grow_C (heap_MsSimpSolver_C s solver)));
                             guard (λs. sint (MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) +
                                        sint (grow_C (heap_MsSimpSolver_C s solver)) ≤ LONG_MAX) });
                 limit ← gets (λs. sint (MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) +
                                   sint (grow_C (heap_MsSimpSolver_C s solver)));
                 when (limit < - INT_MAX - 1 ∨ INT_MAX < limit) (throw (Inl (Inr ())));
                 liftE (do { guard (λs. 0 ≤ 2147483649 + cnt); guard (λs. cnt < INT_MAX) });
                 cnt ← return (cnt + 1);
                 ret ← liftE (condition (λs. limit < cnt) (return 1)
                         (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                               ret ← gets (λs. clause_lim_C (heap_MsSimpSolver_C s solver) ≠ - 1);
                               gets (λs. if ret ∧ sint (clause_lim_C (heap_MsSimpSolver_C s solver)) < length
                                         then 1 else 0) }));
                 unless (ret = 0) (throw (Inr ()));
                 return cnt
               })
              (return cnt) }))"

lemma ev_mbody_eq:
  "ev_mbody TYPE('a::{one,zero}) TYPE('b::{one,zero}) solver list positive negative var i = (λ(cnt, j). do {
     cnt ← ev_msz TYPE('a) TYPE('b) solver list positive negative var i cnt j;
     return (cnt, j + 1) })"
  unfolding ev_mbody_def ev_msz_def by (rule refl)

section ‹The classification loop›

lemma w32_eq_int:
  assumes "0 ≤ a" "a < 2^32" "0 ≤ b" "b < 2^32"
  shows "(word_of_int a = (word_of_int b :: 32 word)) ⟷ a = b"
  using assms by (metis take_bit_int_eq_self word_of_int_inverse word_size len32 size_word.rep_eq)

text ‹The literal scan (C line 681): ‹pos› is set iff ‹2·var› occurs.›
lemma ev_lit_loop:
  assumes cr: "clause_rep u c cv" and lok: "∀l∈set (c_lits cv). 0 ≤ l"
    and v: "0 ≤ var" "2 * var ≤ INT_MAX"
  shows "whileLoop (λ(j, pos) s. j < lsize s c)
        (λ(j, pos). do {
           guard (λs. - 1073741824 ≤ var);
           guard (λs. 2 * var ≤ INT_MAX);
           guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))) (uint j)));
           pos ← condition (λs. heap_w32 s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))) (uint j)) =
                                2 * word_of_int var)
                   (return 1) (return pos);
           return (j + 1, pos) })
        (0, 0 :: 8 word) ∙ u ⦃λr t. t = u ∧ (∃j pos. r = Result (j, pos) ∧ (pos ≠ 0 ⟷ 2 * var ∈ set (c_lits cv)))⦄"
proof -
  let ?L = "c_lits cv"
  note CC = clause_cells[OF cr]
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ((j, _), _). length ?L - unat j)" and
        I = "λr t. t = u ∧ (∃j pos. r = Result (j, pos) ∧ unat j ≤ length ?L ∧
                   (pos ≠ 0 ⟷ 2 * var ∈ set (take (unat j) ?L)))"])
    subgoal by simp
    subgoal by simp
    subgoal for jp t
      apply (cases jp)
      apply clarsimp
      subgoal premises P for a b
      proof -
        have "unat a = length ?L" using P CC(1) by (simp add: word_less_nat_alt)
        then show ?thesis using P by simp
      qed
      done
    subgoal by simp
    subgoal for jp t
      apply (cases jp)
      apply clarsimp
      subgoal premises P for a b
      proof -
        have al: "unat a < length ?L" using P(1) CC(1) by (simp add: word_less_nat_alt)
        have suc: "unat (a + 1) = Suc (unat a)" using P(1) by (metis unatSuc2 less_is_non_zero_p1)
        have ua: "uint a = int (unat a)" by (rule uint_nat)
        have cv: "IS_VALID(32 word) u (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c))) (uint a))"
          using CC(2)[OF al] unfolding ua by simp
        have hv: "heap_w32 u (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C u c))) (uint a)) = word_of_int (?L ! unat a)"
          using CC(3)[OF al] unfolding ua by simp
        have b1: "0 ≤ ?L ! unat a" "?L ! unat a ≤ 2147483647" using lok CC(4)[OF al] al by auto
        have b2: "0 ≤ 2 * var" "2 * var ≤ 2147483647" using v by (simp_all add: INT_MAX_def)
        have mw: "(2 :: 32 word) * word_of_int var = word_of_int (2 * var)" by simp
        have eq: "(word_of_int (?L ! unat a) = (2 :: 32 word) * word_of_int var) ⟷ ?L ! unat a = 2 * var"
          unfolding mw by (rule w32_eq_int) (use b1 b2 in simp_all)
        have tk: "take (Suc (unat a)) ?L = take (unat a) ?L @ [?L ! unat a]" using al by (simp add: take_Suc_conv_app_nth)
        show ?thesis
          apply runs_to_vcg
          using v cv hv eq tk suc al P(5) by (auto simp: INT_MAX_def)
      qed
      done
    done
qed

lemma ev_lit_loop_vcg:
  assumes cr: "clause_rep u c cv" and lok: "∀l∈set (c_lits cv). 0 ≤ l"
    and v: "0 ≤ var" "2 * var ≤ INT_MAX"
    and Q: "⋀j pos. (pos ≠ 0 ⟷ 2 * var ∈ set (c_lits cv)) ⟹ Q (Result (j, pos)) u"
  shows "whileLoop (λ(j, pos) s. j < lsize s c)
        (λ(j, pos). do {
           guard (λs. - 1073741824 ≤ var);
           guard (λs. 2 * var ≤ INT_MAX);
           guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))) (uint j)));
           pos ← condition (λs. heap_w32 s (cell (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c))) (uint j)) =
                                2 * word_of_int var)
                   (return 1) (return pos);
           return (j + 1, pos) })
        (0, 0 :: 8 word) ∙ u ⦃Q⦄"
  by (rule runs_to_weaken[OF ev_lit_loop[OF cr lok v]]) (use Q in auto)

text ‹The classification loop over an abstract state predicate ‹CS P N u› (the
  two local vectors hold ‹P› and ‹N›); the caller instantiates it with the
  representation and frame facts and supplies the two push specifications.›
lemma ev_cloop:
  fixes CS :: "32 word list ⇒ 32 word list ⇒ lifted_globals ⇒ bool"
  assumes lst: "⋀P N u. CS P N u ⟹ cref.rep u list L"
    and rs: "⋀P N u. CS P N u ⟹ sr.simp_rep u q ss"
    and aw: "arena_wf' (ar (sb ss))"
    and Lok: "∀r∈set L. r ∈ arefs (ar (sb ss)) ∧ (∀l∈set (clits (sb ss) r). 0 ≤ l)"
    and v: "0 ≤ var" "2 * var ≤ INT_MAX"
    and pP: "⋀P N u x. CS P N u ⟹ ms_cref_vec_push' pp x ∙ u ⦃λr t. (r = Result 1 ∧ CS (P @ [x]) N t) ∨ (r = Result 0 ∧ t = u)⦄"
    and pN: "⋀P N u x. CS P N u ⟹ ms_cref_vec_push' nn x ∙ u ⦃λr t. (r = Result 1 ∧ CS P (N @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
    and c0: "CS [] [] s"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) (ev_cbody TYPE(8 word) list (bp q) pp nn var) 0 ∙ s
     ⦃λr t. (∃i. r = Result i ∧ CS (filter (λr. 2 * var ∈ set (clits (sb ss) r)) L)
                                    (filter (λr. 2 * var ∉ set (clits (sb ss) r)) L) t) ∨
            (r = Exn (Inr ()) ∧ (∃P N. CS P N t))⦄"
proof -
  let ?p = "λr. 2 * var ∈ set (clits (sb ss) r)"
  let ?n = "λr. 2 * var ∉ set (clits (sb ss) r)"
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(i, _). length L - unat i)" and
        I = "λr t. (∃i. r = Result i ∧ unat i ≤ length L ∧ CS (filter ?p (take (unat i) L)) (filter ?n (take (unat i) L)) t) ∨
                   (r = Exn (Inr ()) ∧ (∃P N. CS P N t))"])
    subgoal by simp
    subgoal using c0 by simp
    subgoal for i t
    proof (elim disjE exE conjE)
      fix j assume nc: "¬ i < MsCRefVec_C.size_C (heap_MsCRefVec_C t list)" and e: "Result i = Result j"
        and jl: "unat j ≤ length L" and C: "CS (filter ?p (take (unat j) L)) (filter ?n (take (unat j) L)) t"
      have "unat j = length L" using nc e jl cref.rep_len[OF lst[OF C]] by (simp add: word_less_nat_alt)
      then show ?thesis using C e by simp
    qed simp
    subgoal for e t by auto
    subgoal for i t
    proof (elim disjE exE conjE)
      fix j assume ci: "i < MsCRefVec_C.size_C (heap_MsCRefVec_C t list)" and e: "Result i = Result j"
        and jl: "unat j ≤ length L" and C: "CS (filter ?p (take (unat j) L)) (filter ?n (take (unat j) L)) t"
      have ij: "i = j" using e by simp
      note cl = lst[OF C] and rt = rs[OF C]
      have il: "unat i < length L" using ci cref.rep_len[OF cl] by (simp add: word_less_nat_alt)
      have suc: "unat (i + 1) = Suc (unat i)" using ci by (metis unatSuc2 less_is_non_zero_p1)
      have ua: "uint i = int (unat i)" by (rule uint_nat)
      let ?r = "L ! unat i"
      have cv: "IS_VALID(32 word) t (MsCRefVec_C.data_C (heap_MsCRefVec_C t list) +⇩p uint i)"
        using cref.rep_cell_valid[OF cl, of "unat i"] cref.rep_cap[OF cl] il unfolding ua by simp
      have hv: "heap_w32 t (MsCRefVec_C.data_C (heap_MsCRefVec_C t list) +⇩p uint i) = ?r"
        using cref.rep_cell_val[OF cl il] unfolding ua by simp
      have rA: "?r ∈ arefs (ar (sb ss))" and rn: "∀l∈set (clits (sb ss) ?r). 0 ≤ l" using Lok il by auto
      note rb = sr.simp_rep_base[OF rt]
      have GC: "ms_arena_get_const' (sar (bp q)) ?r t = Some (cpt t (sar (bp q)) (ar (sb ss)) ?r)"
        using get_const_w2[OF rt aw] rA by simp
      have GC': "ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) ?r t = Some (cpt t (sar (bp q)) (ar (sb ss)) ?r)"
        using GC unfolding base_arena_ptr .
      note CP = clause_ptr_w2[OF rb aw rA, folded base_arena_ptr]
      have cn: "(cpt t (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (ar (sb ss)) ?r = NULL) = False" using CP(2) by simp
      have lk: "∀l∈set (c_lits (cl (sb ss) ?r)). 0 ≤ l" using rn by (simp add: clits_def)
      have tk: "take (Suc (unat i)) L = take (unat i) L @ [?r]" using il by (simp add: take_Suc_conv_app_nth)
      have pc: "2 * var ∈ set (c_lits (cl (sb ss) ?r)) ⟷ ?p ?r" by (simp add: clits_def)
      show ?thesis
        unfolding ev_cbody_def ij[symmetric]
        supply GC'[simp] cn[simp] hv[simp] ev_lit_loop_vcg[OF CP(1) lk v, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(simp add: cref.rep_valid[OF cl] cv CP(3); fail)?›)
        subgoal premises pr
          apply (rule runs_to_weaken[OF pP[OF C[unfolded ij[symmetric]]]])
          apply (elim disjE conjE)
          subgoal for r1 t1
            apply simp
            apply runs_to_vcg
            apply (all ‹(use cref.rep_valid[OF lst] in blast)?›)
            using pr pc tk suc il by (auto simp: ij)
          subgoal using C ij by auto
          done
        subgoal premises pr
          apply (rule runs_to_weaken[OF pN[OF C[unfolded ij[symmetric]]]])
          apply (elim disjE conjE)
          subgoal for r1 t1
            apply simp
            apply runs_to_vcg
            apply (all ‹(use cref.rep_valid[OF lst] in blast)?›)
            using pr pc tk suc il by (auto simp: ij)
          subgoal using C ij by auto
          done
        done
    qed simp
    done
qed


section ‹Typing of the stack-local ‹MsCRefVec›s›

lemma ms_cref_vec_clear'_ty:
  assumes rep: "cref.rep s v xs" and dj: "X ∩ cref.blk s v = {}"
  shows "ms_cref_vec_clear' v d ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_cref_vec_clear'_def fold_crefs_L
  supply free_crefs_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def; fail)?›)
  subgoal by (rule cref.rep_free_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p for t
  proof -
    let ?p = "MsCRefVec_C.data_C (heap_MsCRefVec_C s v)"
    have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = cref.blk s v"
      by (simp add: cref.rep_old_size[OF rep] cref.blk_def)
    have fr: "lframe (cref.blk s v ∪ (if ?p = NULL then {} else {ptr_val ?p}))
                (heap_MsCRefVec_C_update (λh. h(v := MsCRefVec_C.size_C_update (λ_. 0) (h v))) s) t"
      using p(3) ob unfolding cref.free_post_def Let_def by simp
    have "X ∩ (cref.blk s v ∪ (if ?p = NULL then {} else {ptr_val ?p})) = {}"
      using dj cref.rep_data_in_blk[OF rep] by auto
    then have "tyeq X (heap_MsCRefVec_C_update (λh. h(v := MsCRefVec_C.size_C_update (λ_. 0) (h v))) s) t"
      by (rule tyeq_lframe[OF fr])
    then show ?thesis by (simp add: tyeq_def)
  qed
  done

lemma ms_cref_vec_init'_typ: "ms_cref_vec_init' v ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_cref_vec_init'_def by runs_to_vcg

section ‹The two stack vectors during the classification loop›

text ‹‹ev_loc s1 pp nn Xt u›: since ‹s1› (both vectors initialised), only the
  two stack cells and blocks fresh in ‹s1› changed, the typing of ‹Xt› is kept,
  and the two vectors are disjoint.›
definition ev_loc :: "lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "ev_loc s1 pp nn Xt u ≡ cref.fp u pp ∩ cref.fp u nn = {} ∧ tyeq Xt s1 u ∧ (∀x∈Xt. fst (heap_typing s1 x)) ∧
     (∃B. fresh_in s1 (ptr_span pp ∪ ptr_span nn) B ∧ lframe (ptr_span pp ∪ ptr_span nn ∪ B) s1 u ∧
          cref.blk u pp ∪ cref.blk u nn ⊆ B)"

lemma ev_loc_sym: "ev_loc s1 pp nn Xt u = ev_loc s1 nn pp Xt u"
  unfolding ev_loc_def by (simp add: Int_commute Un_commute Un_left_commute Un_assoc)

lemma ev_loc_init:
  assumes "cref.blk s1 pp = {}" "cref.blk s1 nn = {}" "ptr_span pp ∩ ptr_span nn = {}" "∀x∈Xt. fst (heap_typing s1 x)"
  shows "ev_loc s1 pp nn Xt s1"
  using assms unfolding ev_loc_def cref.fp_def
  by (intro conjI exI[of _ "{}"]) (auto simp: fresh_in_def lframe_refl)

lemma ev_loc_push:
  assumes r: "sr.simp_rep u q ss" and cp: "cref.rep u pp P" and cn: "cref.rep u nn N"
    and dp: "cref.fp u pp ∩ sr.ssfp u q = {}" and L: "ev_loc s1 pp nn Xt u"
  shows "ms_cref_vec_push' pp x ∙ u ⦃λres t. (res = Result 1 ∧ cref.rep t pp (P @ [x]) ∧ cref.rep t nn N ∧
      sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp u q ∧ cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn = cref.fp u nn ∧
      lframe (cref.fp u pp ∪ cref.blk t pp) u t ∧ fresh_in u (cref.fp u pp) (cref.blk t pp) ∧ ev_loc s1 pp nn Xt t) ∨
    (res = Result 0 ∧ t = u)⦄"
proof -
  obtain B where B: "fresh_in s1 (ptr_span pp ∪ ptr_span nn) B" "lframe (ptr_span pp ∪ ptr_span nn ∪ B) s1 u"
      "cref.blk u pp ∪ cref.blk u nn ⊆ B"
    using L unfolding ev_loc_def by blast
  have dpn: "cref.fp u pp ∩ cref.fp u nn = {}" and ty: "tyeq Xt s1 u" and Xt1: "∀x∈Xt. fst (heap_typing s1 x)"
    using L unfolding ev_loc_def by blast+
  have Xty: "∀x∈Xt. fst (heap_typing u x)" using ty Xt1 by (simp add: tyeq_def)
  have spn: "ptr_span nn ⊆ cref.fp u nn" by (rule cref_fr.span[OF cn])
  have Xd: "Xt ∩ cref.blk u pp = {}"
  proof -
    { fix y assume y: "y ∈ Xt" "y ∈ cref.blk u pp"
      have "y ∈ B" using y B(3) by blast
      then have "y ∈ ptr_span pp ∪ ptr_span nn" using B(1) Xt1 y(1) by (auto simp: fresh_in_def)
      moreover have "y ∉ ptr_span pp" using y(2) cref.rep_disj[OF cp] by blast
      moreover have "y ∉ ptr_span nn" using y(2) spn dpn by (auto simp: cref.fp_def)
      ultimately have False by blast }
    then show ?thesis by blast
  qed
  note F = runs_to_partial_runs_to_fuse[OF ms_cref_vec_push'_ty[OF cp Xty Xd, of x] ev_cv_push[OF r cp dp, of x]]
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal for res t
    proof (elim conjE disjE)
      assume tyt: "tyeq Xt u t" and R: "res = Result 1" and c: "cref.rep t pp (P @ [x])" and rt: "sr.simp_rep t q ss"
        and se: "sr.ssfp t q = sr.ssfp u q" and dt: "cref.fp t pp ∩ sr.ssfp t q = {}"
        and fr: "lframe (cref.fp u pp ∪ cref.blk t pp) u t" and fi: "fresh_in u (cref.fp u pp) (cref.blk t pp)"
      have tyn: "∀y∈cref.fp u nn. fst (heap_typing u y)" using cref.rep_typed[OF cn] by blast
      have bn: "cref.blk t pp ∩ cref.fp u nn = {}" using fi tyn dpn by (auto simp: fresh_in_def)
      have dA: "(cref.fp u pp ∪ cref.blk t pp) ∩ cref.fp u nn = {}" using dpn bn by blast
      note N = cref_fr.frame[OF cn fr dA]
      have bnt: "cref.blk t nn ⊆ cref.blk u nn"
        using N cref.rep_disj[of t nn N] by (auto simp: cref.fp_def)
      have d2: "cref.fp t pp ∩ cref.fp t nn = {}"
        using N bn dpn cref_fr.span[OF cp] by (auto simp: cref.fp_def)
      let ?B = "B ∪ cref.blk t pp"
      have f2: "fresh_in s1 (ptr_span pp ∪ ptr_span nn) ?B"
        unfolding fresh_in_def
      proof
        fix y assume y: "y ∈ ?B"
        show "y ∈ ptr_span pp ∪ ptr_span nn ∨ ¬ fst (heap_typing s1 y)"
        proof (cases "y ∈ B")
          case True then show ?thesis using B(1) by (auto simp: fresh_in_def)
        next
          case False
          then have yb: "y ∈ cref.blk t pp" using y by blast
          show ?thesis
          proof (cases "y ∈ cref.fp u pp")
            case True then show ?thesis using B(3) False by (auto simp: cref.fp_def)
          next
            case nf: False
            have nt: "¬ fst (heap_typing u y)" using fi yb nf by (auto simp: fresh_in_def)
            show ?thesis
            proof (cases "y ∈ ptr_span pp ∪ ptr_span nn ∪ B")
              case True then show ?thesis using False by blast
            next
              case nB: False
              have "heap_typing u y = heap_typing s1 y" by (rule lframe_typing_out[OF B(2) nB])
              then show ?thesis using nt by simp
            qed
          qed
        qed
      qed
      have l2: "lframe (ptr_span pp ∪ ptr_span nn ∪ ?B) s1 t"
        by (rule lframe_mono[OF lframe_trans[OF B(2) fr]]) (use B(3) in ‹auto simp: cref.fp_def›)
      have L2: "ev_loc s1 pp nn Xt t"
        unfolding ev_loc_def using d2 tyeq_trans[OF ty tyt] Xt1 f2 l2 bnt B(3)
        by (intro conjI exI[of _ ?B]) blast+
      show ?thesis using R c N rt se dt fr fi L2 by simp
    qed simp
    done
qed

lemma ev_loc_push2:
  assumes r: "sr.simp_rep u q ss" and cp: "cref.rep u pp P" and cn: "cref.rep u nn N"
    and dn: "cref.fp u nn ∩ sr.ssfp u q = {}" and L: "ev_loc s1 pp nn Xt u"
  shows "ms_cref_vec_push' nn x ∙ u ⦃λres t. (res = Result 1 ∧ cref.rep t nn (N @ [x]) ∧ cref.rep t pp P ∧
      sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp u q ∧ cref.fp t nn ∩ sr.ssfp t q = {} ∧ cref.fp t pp = cref.fp u pp ∧
      lframe (cref.fp u nn ∪ cref.blk t nn) u t ∧ fresh_in u (cref.fp u nn) (cref.blk t nn) ∧ ev_loc s1 pp nn Xt t) ∨
    (res = Result 0 ∧ t = u)⦄"
  using ev_loc_push[OF r cn cp dn L[unfolded ev_loc_sym[of s1 pp]], of x] by (simp add: ev_loc_sym[of s1 nn])


text ‹State of the classification loop: the simplifier and the cached list
  unchanged, the two stack vectors hold ‹P› and ‹N›.›
definition ev_cs :: "MsSimpSolver_C ptr ⇒ sst ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ 32 word list ⇒
    MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ addr set ⇒ 32 word list ⇒ 32 word list ⇒ lifted_globals ⇒ bool" where
  "ev_cs q ss s1 list L pp nn Xt P N u ≡ sr.simp_rep u q ss ∧ sr.ssfp u q = sr.ssfp s1 q ∧
     cref.rep u list L ∧ cref.fp u list ⊆ sr.ssfp u q ∧ cref.rep u pp P ∧ cref.rep u nn N ∧
     cref.fp u pp ∩ sr.ssfp u q = {} ∧ cref.fp u nn ∩ sr.ssfp u q = {} ∧ ev_loc s1 pp nn Xt u"

lemma ev_cs_push1:
  assumes C: "ev_cs q ss s1 list L pp nn Xt P N u"
  shows "ms_cref_vec_push' pp x ∙ u ⦃λr t. (r = Result 1 ∧ ev_cs q ss s1 list L pp nn Xt (P @ [x]) N t) ∨
                                          (r = Result 0 ∧ t = u)⦄"
proof -
  note D = C[unfolded ev_cs_def]
  have r: "sr.simp_rep u q ss" and cl: "cref.rep u list L" and ls: "cref.fp u list ⊆ sr.ssfp u q"
    and cp: "cref.rep u pp P" and cn: "cref.rep u nn N" and dp: "cref.fp u pp ∩ sr.ssfp u q = {}"
    and dn: "cref.fp u nn ∩ sr.ssfp u q = {}" and L: "ev_loc s1 pp nn Xt u" and e: "sr.ssfp u q = sr.ssfp s1 q"
    using D by blast+
  show ?thesis
    apply (rule runs_to_weaken[OF ev_loc_push[OF r cp cn dp L, of x]])
    subgoal for res t
    proof (elim conjE disjE)
      assume R: "res = Result 1" and c: "cref.rep t pp (P @ [x])" and c2: "cref.rep t nn N" and rt: "sr.simp_rep t q ss"
        and se: "sr.ssfp t q = sr.ssfp u q" and dt: "cref.fp t pp ∩ sr.ssfp t q = {}" and fe: "cref.fp t nn = cref.fp u nn"
        and fr: "lframe (cref.fp u pp ∪ cref.blk t pp) u t" and fi: "fresh_in u (cref.fp u pp) (cref.blk t pp)"
        and L2: "ev_loc s1 pp nn Xt t"
      have tyl: "∀y∈cref.fp u list. fst (heap_typing u y)" using cref.rep_typed[OF cl] by blast
      have dA: "(cref.fp u pp ∪ cref.blk t pp) ∩ cref.fp u list = {}"
        using dp ls fi tyl by (auto simp: fresh_in_def)
      note LS = cref_fr.frame[OF cl fr dA]
      show ?thesis unfolding ev_cs_def using R c c2 rt se dt fe L2 LS ls dn e by simp
    qed simp
    done
qed

lemma ev_cs_push2:
  assumes C: "ev_cs q ss s1 list L pp nn Xt P N u"
  shows "ms_cref_vec_push' nn x ∙ u ⦃λr t. (r = Result 1 ∧ ev_cs q ss s1 list L pp nn Xt P (N @ [x]) t) ∨
                                          (r = Result 0 ∧ t = u)⦄"
proof -
  have C': "ev_cs q ss s1 list L nn pp Xt N P u" using C unfolding ev_cs_def by (simp add: ev_loc_sym[of s1 pp]) blast
  show ?thesis
    by (rule runs_to_weaken[OF ev_cs_push1[OF C', of x]]) (auto simp: ev_cs_def ev_loc_sym[of s1 nn])
qed

text ‹The classification loop from the initialised vectors.›
lemma ev_classify:
  assumes C0: "ev_cs q ss s1 list L pp nn Xt [] [] s1"
    and aw: "arena_wf' (ar (sb ss))"
    and Lok: "∀r∈set L. r ∈ arefs (ar (sb ss)) ∧ (∀l∈set (clits (sb ss) r). 0 ≤ l)"
    and v: "0 ≤ var" "2 * var ≤ INT_MAX"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) (ev_cbody TYPE(8 word) list (bp q) pp nn var) 0 ∙ s1
     ⦃λr t. (∃i. r = Result i ∧ ev_cs q ss s1 list L pp nn Xt (filter (λr. 2 * var ∈ set (clits (sb ss) r)) L)
                                    (filter (λr. 2 * var ∉ set (clits (sb ss) r)) L) t) ∨
            (r = Exn (Inr ()) ∧ (∃P N. ev_cs q ss s1 list L pp nn Xt P N t))⦄"
  apply (rule ev_cloop[where CS = "ev_cs q ss s1 list L pp nn Xt", OF _ _ aw Lok v])
  subgoal unfolding ev_cs_def by blast
  subgoal unfolding ev_cs_def by blast
  subgoal by (rule ev_cs_push1)
  subgoal by (rule ev_cs_push2)
  by (rule C0)


section ‹The general local step across the whole function›

text ‹‹ev_gen q s1 pp nn X u›: an ‹nstep› from ‹s1› with write set ‹X›
  (the two stack cells and the ‹out› cell) whose fresh set also holds the
  current blocks of the two stack vectors (they are released at the end).›
definition ev_gen :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ addr set ⇒
    lifted_globals ⇒ bool" where
  "ev_gen q s1 pp nn X u ≡ ∃B. sfresh s1 (sr.ssfp s1 q) B ∧ lframe (sr.ssfp s1 q ∪ B ∪ X) s1 u ∧
     sr.ssfp u q ⊆ sr.ssfp s1 q ∪ B ∧ cref.blk u pp ∪ cref.blk u nn ⊆ B"

lemma ev_gen_nstep: "ev_gen q s1 pp nn X u ⟹ nstep q X s1 u"
  unfolding ev_gen_def nstep_def by blast

lemma ev_loc_gen:
  assumes L: "ev_loc s1 pp nn Xt u" and cp: "cref.rep u pp P" and cn: "cref.rep u nn N"
    and e: "sr.ssfp u q = sr.ssfp s1 q" and X: "ptr_span pp ∪ ptr_span nn ⊆ X"
  shows "ev_gen q s1 pp nn X u"
proof -
  obtain B where B: "fresh_in s1 (ptr_span pp ∪ ptr_span nn) B" "lframe (ptr_span pp ∪ ptr_span nn ∪ B) s1 u"
      "cref.blk u pp ∪ cref.blk u nn ⊆ B"
    using L unfolding ev_loc_def by blast
  have d: "cref.fp u pp ∩ cref.fp u nn = {}" using L unfolding ev_loc_def by blast
  let ?B = "B - (ptr_span pp ∪ ptr_span nn)"
  have b: "(cref.blk u pp ∪ cref.blk u nn) ∩ (ptr_span pp ∪ ptr_span nn) = {}"
    using cref.rep_disj[OF cp] cref.rep_disj[OF cn] d by (auto simp: cref.fp_def)
  have sf: "sfresh s1 (sr.ssfp s1 q) ?B" using B(1) by (auto simp: fresh_in_def sfresh_def)
  have fr: "lframe (sr.ssfp s1 q ∪ ?B ∪ X) s1 u" by (rule lframe_mono[OF B(2)]) (use X in blast)
  show ?thesis unfolding ev_gen_def using sf fr e B(3) b by (intro exI[of _ ?B]) blast
qed

text ‹A later ‹nstep› whose write set is inside ‹X› (with the cells of ‹X›
  typed, outside the footprint and not stack-free), not growing the blocks.›
lemma ev_gen_step:
  assumes 1: "ev_gen q s1 pp nn X u" and 2: "nstep q X' u t" and X': "X' ⊆ X"
    and xl: "∀x∈X. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
    and bl: "cref.blk t pp ∪ cref.blk t nn ⊆ cref.blk u pp ∪ cref.blk u nn"
  shows "ev_gen q s1 pp nn X t"
proof -
  obtain B1 where b1: "sfresh s1 (sr.ssfp s1 q) B1" "lframe (sr.ssfp s1 q ∪ B1 ∪ X) s1 u"
      "sr.ssfp u q ⊆ sr.ssfp s1 q ∪ B1" "cref.blk u pp ∪ cref.blk u nn ⊆ B1"
    using 1 by (auto simp: ev_gen_def)
  obtain B2 where b2: "sfresh u (sr.ssfp u q) B2" "lframe (sr.ssfp u q ∪ B2 ∪ X') u t" "sr.ssfp t q ⊆ sr.ssfp u q ∪ B2"
    using 2 by (auto simp: nstep_def)
  have x2: "X ∩ B2 = {}" using b2(1) xl by (auto simp: sfresh_def)
  have fr: "lframe (sr.ssfp s1 q ∪ (B1 ∪ B2) ∪ X) s1 t"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) X' in blast)
  have sf: "sfresh s1 (sr.ssfp s1 q) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sr.ssfp s1 q ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
    proof (cases "x ∈ sr.ssfp s1 q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" using x by blast
      then have xX: "x ∉ X" using x2 by blast
      have ty: "heap_typing u x = heap_typing s1 x" using False xX lframe_typing_out[OF b1(2)] by blast
      have "x ∉ sr.ssfp u q" using False b1(3) by blast
      then have "¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing u x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing u)"
        then show ?thesis using stack_free_pt[of x "heap_typing u" "heap_typing s1"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding ev_gen_def using fr sf b2(3) b1(3,4) bl by (intro exI[of _ "B1 ∪ B2"]) blast
qed

text ‹A push onto ‹pp› (the frame of ‹ev_cv_push›).›
lemma ev_gen_push:
  assumes 1: "ev_gen q s1 pp nn X u" and ct: "cref.rep t pp P'"
    and fr: "lframe (cref.fp u pp ∪ cref.blk t pp) u t" and fi: "fresh_in u (cref.fp u pp) (cref.blk t pp)"
    and e: "sr.ssfp t q = sr.ssfp u q" and bn: "cref.blk t nn ⊆ cref.blk u nn" and sp: "ptr_span pp ⊆ X"
    and xl: "∀x∈X. fst (heap_typing u x)"
  shows "ev_gen q s1 pp nn X t"
proof -
  obtain B where b: "sfresh s1 (sr.ssfp s1 q) B" "lframe (sr.ssfp s1 q ∪ B ∪ X) s1 u"
      "sr.ssfp u q ⊆ sr.ssfp s1 q ∪ B" "cref.blk u pp ∪ cref.blk u nn ⊆ B"
    using 1 by (auto simp: ev_gen_def)
  let ?B = "B ∪ cref.blk t pp"
  have dt: "ptr_span pp ∩ cref.blk t pp = {}" by (rule cref.rep_disj[OF ct])
  have sf: "sfresh s1 (sr.ssfp s1 q) ?B"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ ?B"
    show "x ∈ sr.ssfp s1 q ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
    proof (cases "x ∈ B")
      case True then show ?thesis using b(1) by (auto simp: sfresh_def)
    next
      case False
      then have xb: "x ∈ cref.blk t pp" using x by blast
      have xu: "x ∉ cref.fp u pp" using False b(4) xb dt by (auto simp: cref.fp_def)
      have nt: "¬ fst (heap_typing u x)" using fi xb xu by (auto simp: fresh_in_def)
      have xX: "x ∉ X" using xl nt by blast
      show ?thesis
      proof (cases "x ∈ sr.ssfp s1 q")
        case True then show ?thesis by blast
      next
        case nS: False
        have "heap_typing u x = heap_typing s1 x" using lframe_typing_out[OF b(2)] nS False xX by blast
        then show ?thesis using nt by simp
      qed
    qed
  qed
  have l2: "lframe (sr.ssfp s1 q ∪ ?B ∪ X) s1 t"
    by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use b(4) sp in ‹auto simp: cref.fp_def›)
  show ?thesis unfolding ev_gen_def using sf l2 e b(3,4) bn by (intro exI[of _ ?B]) blast
qed


section ‹One counting step (‹ev_msz›)›

lemma solver_fail'_typ: "solver_fail' p ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding solver_fail'_def by runs_to_vcg

lemma simp_var'_typ: "simp_var' q v ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding simp_var'_def supply runs_to_partial_weaken[OF solver_fail'_typ, runs_to_vcg] by runs_to_vcg

lemma simp_merge_premises'_typ: "simp_merge_premises' q v ps qs ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding simp_merge_premises'_def
  supply runs_to_partial_weaken[OF solver_fail'_typ, runs_to_vcg] runs_to_partial_weaken[OF simp_var'_typ, runs_to_vcg]
  apply runs_to_vcg
  apply (simp_all add: heap_MsSimpSolver_C_map_def)?
  done

lemma ms_simp_merge_size'_typ: "ms_simp_merge_size' q l l' v sz out ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_simp_merge_size'_def
  supply runs_to_partial_weaken[OF solver_fail'_typ, runs_to_vcg]
    runs_to_partial_weaken[OF simp_merge_premises'_typ, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_typing u = heap_typing s"])?›)
  apply (all ‹clarsimp?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_typing u = heap_typing s"])?›)
  apply (all ‹clarsimp?›)
  apply (all ‹(runs_to_vcg)?›)
  apply (simp_all)?
  done

lemma socc_ssfp: "sr.simp_rep s q ss ⟹ ptr_span (socc q) ⊆ sr.ssfp s q"
  using occ_fp_span[of "socc q" s] occ_fp_sofp sr.sofp_ssfp[of s q] by blast

lemma okeep_frame:
  assumes k: "okeep q inz s" and kt: "sdisj q t" and fr: "lframe A s t" and d: "A ∩ ptr_span (socc q) = {}"
  shows "okeep q inz t"
  using k kt heap_MsOccurrenceVec_C_lframe[OF fr, of "socc q"] d by (auto simp: okeep_def Int_commute)

lemma okeep_sdisj: "okeep q inz s ⟹ sdisj q s"
  by (simp add: okeep_def)

text ‹The side condition ‹sdisj› across stack cells (from ‹sskeep_acquire›/‹sskeep_release›).›
lemma sdisj_release:
  fixes p :: "'a::mem_type ptr"
  assumes k: "sdisj q t" and k0: "sdisj q s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "ghost'state_'' u = ghost'state_'' t" "heap_typing u = stack_releases n p (heap_typing t)"
  shows "sdisj q u"
proof -
  have dj: "{ptr_val p ..+ n * size_of TYPE('a)} ∩ ptr_span q = {}" by (rule stack_alloc_sdisj[OF k0 al])
  have "root_ptr_valid (heap_typing t) q" using k by (simp add: sdisj_def)
  then have "root_ptr_valid (stack_releases n p (heap_typing t)) q"
    using root_ptr_valid_frame[of q "stack_releases n p (heap_typing t)" "heap_typing t"]
          stack_releases_other[of _ p n "heap_typing t"] dj by blast
  then show ?thesis using k e by (simp add: sdisj_def)
qed

lemma sdisj_acq_w8: "sdisj q s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹
    sdisj q (heap_w8.stack_ptr_acquire n vs p d s)"
  using sskeep_sdisj[OF sk_acq_w8[OF sskeep_refl]] by blast

lemma sdisj_acq_MsIntSlot_C: "sdisj q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹
    sdisj q (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
  using sskeep_sdisj[OF sk_acq_MsIntSlot_C[OF sskeep_refl]] by blast

lemma sdisj_rel_w8: "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹ sdisj q t ⟹ sdisj q s ⟹
    sdisj q (heap_w8.stack_ptr_release n p t)"
  by (rule sdisj_release) (simp_all add: heap_w8.stack_ptr_release_def fold_keep)

lemma sdisj_rel_MsIntSlot_C: "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹ sdisj q t ⟹ sdisj q s ⟹
    sdisj q (heap_MsIntSlot_C.stack_ptr_release n p t)"
  by (rule sdisj_release) (simp_all add: heap_MsIntSlot_C.stack_ptr_release_def fold_keep)

text ‹A stack cell around a body that is an ‹nstep› with the cell in its
  write set (copy of Simp_Subsume's ‹cell_wrapN›; Simp_Subsume is not an ancestor).›
lemma ev_cell_wrapN:
  fixes ptr :: "'a::mem_type ptr"
  assumes r0: "sr.simp_rep s q ss0"
    and sfr: "ptr_span ptr ⊆ stack_free (heap_typing s)"
    and fr1: "lframe (ptr_span ptr) s s1" and rv1: "root_ptr_valid (heap_typing s1) ptr"
    and nsb: "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
    and st: "nstep q (ptr_span ptr ∪ OX) s1 u"
    and ru: "sr.simp_rep u q ssu"
    and lr: "lframe (ptr_span ptr) u u'"
  shows "nstep q OX s u' ∧ sr.simp_rep u' q ssu ∧ sr.ssfp u' q = sr.ssfp u q"
proof -
  have dss: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r0] sfr by blast
  have e1: "sr.ssfp s1 q = sr.ssfp s q" using sr.simp_rep_frame[OF r0 fr1] dss by blast
  obtain B where b: "sfresh s1 (sr.ssfp s1 q) B" "lframe (sr.ssfp s1 q ∪ B ∪ (ptr_span ptr ∪ OX)) s1 u"
      "sr.ssfp u q ⊆ sr.ssfp s1 q ∪ B"
    using st by (auto simp: nstep_def)
  have y1: "∀x∈ptr_span ptr. x ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 x) ∧ x ∉ stack_free (heap_typing s1)"
    using e1 dss root_ptr_valid_typed[OF rv1] root_valid_not_stack_free[OF rv1 nsb] by blast
  have du: "ptr_span ptr ∩ sr.ssfp u q = {}" using nstep_avoid[OF st y1] by blast
  have ru': "sr.simp_rep u' q ssu ∧ sr.ssfp u' q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF ru lr]) (use du in blast)
  have sf: "sfresh s (sr.ssfp s q) (B ∪ ptr_span ptr)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ ptr_span ptr"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span ptr")
      case True then show ?thesis using sfr by blast
    next
      case False
      then have xB: "x ∈ B" and ty: "heap_typing s1 x = heap_typing s x" using x lframe_typing_out[OF fr1] by auto
      have "x ∈ sr.ssfp s1 q ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
        using b(1) xB by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "x ∈ sr.ssfp s1 q" then show ?thesis using e1 by simp
      next
        assume "¬ fst (heap_typing s1 x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing s1)"
        then show ?thesis using stack_free_pt[of x "heap_typing s1" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have fr: "lframe (sr.ssfp s q ∪ (B ∪ ptr_span ptr) ∪ OX) s u'"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 b(2)] lr]]) (use e1 in blast)
  have "nstep q OX s u'" unfolding nstep_def using sf fr b(3) e1 ru' by blast
  then show ?thesis using ru' by blast
qed

lemma ev_root_cell_ok:
  fixes p :: "'a::mem_type ptr"
  assumes "root_ptr_valid (heap_typing s) p" "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
  shows "∀a∈ptr_span p. fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  using root_ptr_valid_typed[OF assms(1)] root_valid_not_stack_free[OF assms] by blast

text ‹Release of the two cells ‹merged› (‹mp›) and ‹size› (‹sp›) of one
  counting step, from an ‹nstep› naming both that keeps the typing.›
lemma ev_cells:
  fixes inz u :: lifted_globals and mp :: "8 word ptr" and sp :: "MsIntSlot_C ptr" and vs1 vs2 d1 d2
  defines "S1 ≡ heap_w8.stack_ptr_acquire 1 vs1 mp d1 u"
  defines "S2 ≡ heap_MsIntSlot_C.stack_ptr_acquire 1 vs2 sp d2 S1"
  assumes al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)"
    and al2: "(sp, d2) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing S1)"
    and r: "sr.simp_rep u q ss" and k: "okeep q inz u"
    and st: "nstep q (ptr_span sp ∪ ptr_span mp) S2 t" and ty: "heap_typing t = heap_typing S2"
    and rt: "sr.simp_rep t q sst" and kt: "okeep q inz t"
  shows "okeep q inz (heap_w8.stack_ptr_release 1 mp (heap_MsIntSlot_C.stack_ptr_release 1 sp t)) ∧
         nstep q {} u (heap_w8.stack_ptr_release 1 mp (heap_MsIntSlot_C.stack_ptr_release 1 sp t)) ∧
         sr.simp_rep (heap_w8.stack_ptr_release 1 mp (heap_MsIntSlot_C.stack_ptr_release 1 sp t)) q sst ∧
         sr.ssfp (heap_w8.stack_ptr_release 1 mp (heap_MsIntSlot_C.stack_ptr_release 1 sp t)) q = sr.ssfp t q"
proof -
  let ?T2 = "heap_MsIntSlot_C.stack_ptr_release 1 sp t"
  let ?T = "heap_w8.stack_ptr_release 1 mp ?T2"
  note sf1 = stack_alloc_facts[OF al1] and sf2 = stack_alloc_facts[OF al2]
  have fr1: "lframe (ptr_span mp) u S1" and ty1: "heap_typing S1 = d1"
    using w8_stack_acquire[OF al1, of vs1] by (simp_all add: S1_def)
  have fr2: "lframe (ptr_span sp) S1 S2" and ty2: "heap_typing S2 = d2"
    using slot_stack_acquire[OF al2, of vs2] by (simp_all add: S2_def)
  have dss: "ptr_span mp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf1(2) by blast
  have R1: "sr.simp_rep S1 q ss ∧ sr.ssfp S1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
  have rv1: "root_ptr_valid (heap_typing S1) mp" using sf1(3) ty1 by simp
  have rv2: "root_ptr_valid (heap_typing S2) sp" using sf2(3) ty2 by simp
  have nsb1: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have nsb2: "typ_uinfo_t TYPE(MsIntSlot_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have dms: "ptr_span mp ∩ ptr_span sp = {}"
    using root_valid_not_stack_free[OF rv1 nsb1] sf2(2) by blast
  have tys: "∀x∈ptr_span sp. heap_typing t x = d2 x" using ty ty2 by simp
  have lr2: "lframe (ptr_span sp) t ?T2" by (rule slot_stack_release_local[OF al2 tys])
  have W2: "nstep q (ptr_span mp) S1 ?T2 ∧ sr.simp_rep ?T2 q sst ∧ sr.ssfp ?T2 q = sr.ssfp t q"
    by (rule ev_cell_wrapN[OF R1[THEN conjunct1] sf2(2) fr2 rv2 nsb2 st rt lr2])
  have tym: "∀x∈ptr_span mp. heap_typing ?T2 x = d1 x"
  proof
    fix x assume x: "x ∈ ptr_span mp"
    then have xs: "x ∉ ptr_span sp" using dms by blast
    have "heap_typing ?T2 x = heap_typing t x" using lframe_typing_out[OF lr2 xs] .
    also have "… = heap_typing S1 x" using ty lframe_typing_out[OF fr2 xs] by simp
    finally show "heap_typing ?T2 x = d1 x" using ty1 by simp
  qed
  have lr1: "lframe (ptr_span mp) ?T2 ?T" by (rule w8_stack_release_local[OF al1 tym])
  have st1: "nstep q (ptr_span mp ∪ {}) S1 ?T2" using W2 by simp
  have W1: "nstep q {} u ?T ∧ sr.simp_rep ?T q sst ∧ sr.ssfp ?T q = sr.ssfp ?T2 q"
    by (rule ev_cell_wrapN[OF r sf1(2) fr1 rv1 nsb1 st1 W2[THEN conjunct2, THEN conjunct1] lr1])
  have k1: "sdisj q S1" unfolding S1_def by (rule sdisj_acq_w8[OF okeep_sdisj[OF k] al1])
  have kT2: "sdisj q ?T2" by (rule sdisj_rel_MsIntSlot_C[OF al2 okeep_sdisj[OF kt] k1])
  have kT: "sdisj q ?T" by (rule sdisj_rel_w8[OF al1 kT2 okeep_sdisj[OF k]])
  have so: "ptr_span (socc q) ⊆ sr.ssfp t q" by (rule socc_ssfp[OF rt])
  have so2: "ptr_span (socc q) ⊆ sr.ssfp ?T2 q" using so W2 by simp
  have dsp: "ptr_span sp ∩ sr.ssfp t q = {}"
  proof -
    have "∀a∈ptr_span sp. a ∉ sr.ssfp S2 q ∧ fst (heap_typing S2 a) ∧ a ∉ stack_free (heap_typing S2)"
    proof -
      have "sr.ssfp S2 q = sr.ssfp S1 q"
        using sr.simp_rep_frame[OF R1[THEN conjunct1] fr2] sr.simp_rep_stack_disj[OF R1[THEN conjunct1]] sf2(2) by blast
      then show ?thesis using sr.simp_rep_stack_disj[OF R1[THEN conjunct1]] sf2(2) ev_root_cell_ok[OF rv2 nsb2] by blast
    qed
    then show ?thesis using nstep_avoid[OF st] by blast
  qed
  have dmp: "ptr_span mp ∩ sr.ssfp ?T2 q = {}"
  proof -
    have "∀a∈ptr_span mp. a ∉ sr.ssfp S1 q ∧ fst (heap_typing S1 a) ∧ a ∉ stack_free (heap_typing S1)"
      using R1 dss ev_root_cell_ok[OF rv1 nsb1] by blast
    then show ?thesis using nstep_avoid[OF W2[THEN conjunct1]] by blast
  qed
  have kT2': "okeep q inz ?T2" by (rule okeep_frame[OF kt kT2 lr2]) (use so dsp in blast)
  have kT': "okeep q inz ?T" by (rule okeep_frame[OF kT2' kT lr1]) (use so2 dmp in blast)
  show ?thesis using kT' W1 W2 by simp
qed

lemma ev_sz_small: "¬ (0x7FFFFFFF::64 word) < w ⟹ sint w = uint w ∧ uint w ≤ 2147483647"
proof -
  assume a: "¬ (0x7FFFFFFF::64 word) < w"
  have u: "uint w ≤ 2147483647" using a by (simp add: word_less_def not_less)
  have "sint w = signed_take_bit 63 (uint w)" by (simp add: sint_uint)
  also have "… = uint w" by (rule signed_take_bit_int_eq_self) (use u uint_ge_0[of w] in ‹simp_all, linarith›)
  finally show ?thesis using u by simp
qed

lemma ev_msz_spec:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q" and r: "sr.simp_rep u q ss" and k: "okeep q inz u"
    and cp: "cref.rep u pp P" and cn: "cref.rep u nn N" and cl: "cref.rep u list L"
    and i: "unat i < length P" and j: "unat j < length N"
    and aw: "arena_wf' (ar (sb ss))"
    and Pa: "P ! unat i ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (P ! unat i)). 0 ≤ l"
    and Na: "N ! unat j ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (N ! unat j)). 0 ≤ l"
    and v: "0 ≤ var" "var < 2^31" and c0: "0 ≤ cnt" "cnt ≤ INT_MAX"
    and o1: "(1::'a::{one,zero}) ≠ 0" and o2: "(1::'b::{one,zero}) ≠ 0"
  shows "ev_msz TYPE('a::{one,zero}) TYPE('b::{one,zero}) q list pp nn var i cnt j ∙ u
    ⦃λres t. okeep q inz t ∧ nstep q {} u t ∧ (∃ss'. sr.simp_rep t q ss' ∧
       ((∃c. res = Result c ∧ 0 ≤ c ∧ c ≤ INT_MAX ∧ ss' = ss⦇s_merges := s_merges ss + 1⦈ ∧ sr.ssfp t q = sr.ssfp u q) ∨
        (res = Exn (Inr ()) ∧ ss' = ss⦇s_merges := s_merges ss + 1⦈ ∧ sr.ssfp t q = sr.ssfp u q) ∨
        res = Exn (Inl (Inr ()))))⦄"
  unfolding ev_msz_def
  apply (rule w8.runs_to_with_fresh_stack_ptr(1))
  apply (rule MsIntSlot_C.runs_to_with_fresh_stack_ptr(1))
  subgoal premises PA for d1 mp vs1 d2 sp vs2
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 u"
    let ?S2 = "heap_MsIntSlot_C.stack_ptr_acquire 1 vs2 sp d2 ?S1"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using PA by simp
    have al2: "(sp, d2) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing ?S1)" using PA by simp
    note sf1 = stack_alloc_facts[OF al1] and sf2 = stack_alloc_facts[OF al2]
    have fr1: "lframe (ptr_span mp) u ?S1" and ty1: "heap_typing ?S1 = d1"
      using w8_stack_acquire[OF al1, of vs1] by simp_all
    have fr2: "lframe (ptr_span sp) ?S1 ?S2" and ty2: "heap_typing ?S2 = d2"
      using slot_stack_acquire[OF al2, of vs2] by simp_all
    have dss: "ptr_span mp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf1(2) by blast
    have R1: "sr.simp_rep ?S1 q ss ∧ sr.ssfp ?S1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
    have dss2: "ptr_span sp ∩ sr.ssfp ?S1 q = {}" using sr.simp_rep_stack_disj[OF R1[THEN conjunct1]] sf2(2) by blast
    have R2: "sr.simp_rep ?S2 q ss ∧ sr.ssfp ?S2 q = sr.ssfp u q"
      using sr.simp_rep_frame[OF R1[THEN conjunct1] fr2 dss2] R1 by simp
    have rv1: "root_ptr_valid (heap_typing ?S1) mp" using sf1(3) ty1 by simp
    have rv2: "root_ptr_valid (heap_typing ?S2) sp" using sf2(3) ty2 by simp
    have nsb1: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have dms: "ptr_span mp ∩ ptr_span sp = {}"
      using root_valid_not_stack_free[OF rv1 nsb1] sf2(2) by blast
    have rv12: "root_ptr_valid (heap_typing ?S2) mp"
      by (rule root_ptr_valid_cong[OF rv1]) (use lframe_typing_out[OF fr2] dms in blast)
    have fr12: "lframe (ptr_span mp ∪ ptr_span sp) u ?S2" by (rule lframe_trans[OF fr1 fr2])
    have sfu: "ptr_span mp ∪ ptr_span sp ⊆ stack_free (heap_typing u)"
    proof -
      have "ptr_span sp ⊆ stack_free (heap_typing u)"
      proof
        fix x assume x: "x ∈ ptr_span sp"
        then have "x ∉ ptr_span mp" using dms by blast
        then have "heap_typing ?S1 x = heap_typing u x" using lframe_typing_out[OF fr1] by blast
        then show "x ∈ stack_free (heap_typing u)"
          using sf2(2) x stack_free_pt[of x "heap_typing ?S1" "heap_typing u"] by auto
      qed
      then show ?thesis using sf1(2) by blast
    qed
    have dpp: "(ptr_span mp ∪ ptr_span sp) ∩ cref.fp u pp = {}" using cref_fr.stack[OF cp] sfu by blast
    have dnn: "(ptr_span mp ∪ ptr_span sp) ∩ cref.fp u nn = {}" using cref_fr.stack[OF cn] sfu by blast
    have dll: "(ptr_span mp ∪ ptr_span sp) ∩ cref.fp u list = {}" using cref_fr.stack[OF cl] sfu by blast
    have cp2: "cref.rep ?S2 pp P" using cref_fr.frame[OF cp fr12 dpp] by blast
    have cn2: "cref.rep ?S2 nn N" using cref_fr.frame[OF cn fr12 dnn] by blast
    have cl2: "cref.rep ?S2 list L" using cref_fr.frame[OF cl fr12 dll] by blast
    have ua: "uint i = int (unat i)" "uint j = int (unat j)" by (rule uint_nat)+
    have gv: "IS_VALID(32 word) ?S2 (MsCRefVec_C.data_C (heap_MsCRefVec_C ?S2 pp) +⇩p uint i)"
      "IS_VALID(32 word) ?S2 (MsCRefVec_C.data_C (heap_MsCRefVec_C ?S2 nn) +⇩p uint j)"
      using cref.rep_cell_valid[OF cp2, of "unat i"] cref.rep_cap[OF cp2] i
            cref.rep_cell_valid[OF cn2, of "unat j"] cref.rep_cap[OF cn2] j unfolding ua by simp_all
    have hv: "heap_w32 ?S2 (MsCRefVec_C.data_C (heap_MsCRefVec_C ?S2 pp) +⇩p uint i) = P ! unat i"
      "heap_w32 ?S2 (MsCRefVec_C.data_C (heap_MsCRefVec_C ?S2 nn) +⇩p uint j) = N ! unat j"
      using cref.rep_cell_val[OF cp2 i] cref.rep_cell_val[OF cn2 j] unfolding ua by simp_all
    have r2: "sr.simp_rep ?S2 q ss" using R2 by blast
    have GL: "ms_arena_get_const' (sar (bp q)) (P ! unat i) ?S2 = Some (cpt ?S2 (sar (bp q)) (ar (sb ss)) (P ! unat i))"
      using get_const_w2[OF r2 aw] Pa(1) by simp
    have GR: "ms_arena_get_const' (sar (bp q)) (N ! unat j) ?S2 = Some (cpt ?S2 (sar (bp q)) (ar (sb ss)) (N ! unat j))"
      using get_const_w2[OF r2 aw] Na(1) by simp
    have MP: "mclause ?S2 q (cpt ?S2 (sar (bp q)) (ar (sb ss)) (P ! unat i)) (aclause (ar (sb ss)) (P ! unat i))"
      by (rule arena_mclause_w2[OF r2 aw Pa(1)]) (use Pa(2) in ‹simp add: clits_def cl_def›)
    have MQ: "mclause ?S2 q (cpt ?S2 (sar (bp q)) (ar (sb ss)) (N ! unat j)) (aclause (ar (sb ss)) (N ! unat j))"
      by (rule arena_mclause_w2[OF r2 aw Na(1)]) (use Na(2) in ‹simp add: clits_def cl_def›)
    have SO: "IS_VALID(32 word) ?S2 (PTR_COERCE(32 signed word → 32 word) (nxp sp))"
      by (rule slot_val_valid[OF core.root_ptr_valid_ptr_valid[OF rv2]])
    have OO: "IS_VALID(8 word) ?S2 mp" by (rule core.root_ptr_valid_ptr_valid[OF rv12])
    have DSO: "ptr_span (PTR_COERCE(32 signed word → 32 word) (nxp sp)) ∩ sr.ssfp ?S2 q = {}"
      unfolding slot_val_span using dss2 R1 R2 by simp
    have DOO: "ptr_span mp ∩ sr.ssfp ?S2 q = {}" using dss R2 by simp
    have k1: "okeep q inz ?S1"
      by (rule okeep_frame[OF k sdisj_acq_w8[OF okeep_sdisj[OF k] al1] fr1]) (use dss socc_ssfp[OF r] in blast)
    have k2: "okeep q inz ?S2"
      by (rule okeep_frame[OF k1 sdisj_acq_MsIntSlot_C[OF okeep_sdisj[OF k1] al2] fr2])
         (use dss2 socc_ssfp[OF R1[THEN conjunct1]] in blast)
    note MS0 = ms_simp_merge_size'_spec[OF r2 v(2) GL GR MP MQ SO OO DSO DOO]
    have so2: "ptr_span (socc q) ⊆ sr.ssfp ?S2 q" by (rule socc_ssfp[OF r2])
    have MSk: "ms_simp_merge_size' q (P ! unat i) (N ! unat j) var (nxp sp) mp ∙ ?S2 ?⦃λ_ t. okeep q inz t⦄"
    proof -
      note H = OH[unfolded ocp_hyp_def, THEN conjunct2, THEN conjunct1, rule_format, OF k2]
      show ?thesis by (rule H) (use DSO DOO so2 in blast)+
    qed
    note MS = runs_to_partial_runs_to_fuse[OF ms_simp_merge_size'_typ runs_to_partial_runs_to_fuse[OF MSk MS0]]
    have lv: "IS_VALID(MsCRefVec_C) ?S2 list" by (rule cref.rep_valid[OF cl2])
    show ?thesis
      apply runs_to_vcg
      apply (all ‹(simp only: One_nat_def[symmetric])?›)
      subgoal by (rule gv(1))
      subgoal by (rule gv(2))
      apply (simp only: hv)
      apply (rule runs_to_weaken[OF MS])
      subgoal premises PP for res t
      proof -
        have ty: "heap_typing t = heap_typing ?S2" and kt: "okeep q inz t" using PP by simp_all
        have xn: "xstep q (ptr_span (PTR_COERCE(32 signed word → 32 word) (nxp sp)) ∪ ptr_span mp) ?S2 t ⟹
                  nstep q (ptr_span sp ∪ ptr_span mp) ?S2 t"
          unfolding xstep_def nstep_def slot_val_span by blast
        note EC = ev_cells[OF al1 al2 r k _ ty _ kt]
        from PP[THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim disjE conjE exE)
          fix m assume rs: "res = Result 0" and rt: "sr.simp_rep t q (sfail (ss⦇s_merges := m⦈))"
            and x: "xstep q (ptr_span (PTR_COERCE(32 signed word → 32 word) (nxp sp)) ∪ ptr_span mp) ?S2 t"
          note E = EC[OF xn[OF x] rt]
          show ?thesis unfolding rs apply simp apply runs_to_vcg using E[unfolded One_nat_def] by blast
        next
          assume rs: "res = Result 1" and rt: "sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1⦈)"
            and e: "sr.ssfp t q = sr.ssfp ?S2 q"
            and x: "xstep q (ptr_span (PTR_COERCE(32 signed word → 32 word) (nxp sp)) ∪ ptr_span mp) ?S2 t"
          note E = EC[OF xn[OF x] rt]
          have lvt: "IS_VALID(MsCRefVec_C) t list" using lv ty by simp
          have qv: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
          have ee: "sr.ssfp t q = sr.ssfp u q" using e R2 by simp
          show ?thesis
            unfolding rs
            apply simp
            apply runs_to_vcg
            using E[unfolded One_nat_def] lvt qv ee c0 ev_sz_small[of "MsCRefVec_C.size_C (heap_MsCRefVec_C t list)"] sint_ge[of "grow_C (heap_MsSimpSolver_C t q)"]
              sint_lt[of "grow_C (heap_MsSimpSolver_C t q)"] uint_ge_0[of "MsCRefVec_C.size_C (heap_MsCRefVec_C t list)"]
              o1 o2
            apply (auto simp: INT_MAX_def LONG_MAX_def)
            apply (all ‹(insert uint_ge_0[of "MsCRefVec_C.size_C (heap_MsCRefVec_C t list)"], linarith)›)
            done
        qed
      qed
      done
  qed
  done

section ‹The counting double loop›

lemma ev_nstep_empty: "nstep q {} s t = simp_step q s t"
  by (simp add: nstep_def simp_step_def)

text ‹Frame of the counting loop: the solver steps, the two stack vectors kept.›
definition ev_cg :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒
    32 word list ⇒ 32 word list ⇒ lifted_globals ⇒ bool" where
  "ev_cg q inz u0 pp nn P N t ≡ okeep q inz t ∧ simp_step q u0 t ∧ cref.rep t pp P ∧ cref.rep t nn N ∧
     cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {}"

lemma ev_cg_step:
  assumes g: "ev_cg q inz u0 pp nn P N t" and k: "okeep q inz t'" and st: "nstep q {} t t'"
  shows "ev_cg q inz u0 pp nn P N t'"
proof -
  have d1: "cref.fp t pp ∩ (sr.ssfp t q ∪ {}) = {}" and d2: "cref.fp t nn ∩ (sr.ssfp t q ∪ {}) = {}"
    using g by (simp_all add: ev_cg_def)
  have c1: "cref.rep t pp P" and c2: "cref.rep t nn N" using g by (simp_all add: ev_cg_def)
  note K1 = cref_fr.keep_nstep[OF c1 st d1] and K2 = cref_fr.keep_nstep[OF c2 st d2]
  have "simp_step q u0 t'"
    using g st simp_step_trans unfolding ev_cg_def ev_nstep_empty by blast
  then show ?thesis using K1 K2 k unfolding ev_cg_def by blast
qed

text ‹The inner counting loop (over ‹negative›) for a fixed ‹i›.›
lemma ev_inner:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q"
    and LR: "⋀t m. sr.simp_rep t q (ss⦇s_merges := m⦈) ⟹ okeep q inz t ⟹ cref.rep t list L"
    and aw: "arena_wf' (ar (sb ss))"
    and Pok: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss)) ∧ (∀l∈set (clits (sb ss) x). 0 ≤ l)"
    and v: "0 ≤ var" "var < 2^31" and i: "unat i < length P"
    and G0: "ev_cg q inz u0 pp nn P N u" and R0: "sr.simp_rep u q (ss⦇s_merges := m0⦈)"
    and e0: "sr.ssfp u q = sr.ssfp u0 q" and c0: "0 ≤ cnt" "cnt ≤ INT_MAX"
  shows "whileLoop (λ(count, j) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn))
             (ev_mbody TYPE(int) TYPE(int) q list pp nn var i) (cnt, 0) ∙ u
     ⦃λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃c j. r = Result (c, j) ∧ 0 ≤ c ∧ c ≤ INT_MAX ∧ (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧
              sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inr ()) ∧ (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss')))⦄"
  unfolding ev_mbody_eq
  apply (rule runs_to_whileLoop[where R = "measure (λ((c, j), _). length N - unat j)" and
     I = "λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃c j. r = Result (c, j) ∧ 0 ≤ c ∧ c ≤ INT_MAX ∧ unat j ≤ length N ∧
              (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inr ()) ∧ (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss')))"])
  subgoal by simp
  subgoal using G0 R0 e0 c0 by auto
  subgoal by blast
  subgoal by blast
  subgoal premises PS for a t
  proof -
    obtain c j where a: "a = (c, j)" by (cases a)
    have cj: "j < MsCRefVec_C.size_C (heap_MsCRefVec_C t nn)" using PS(1) a by simp
    have G: "ev_cg q inz u0 pp nn P N t" and cc: "0 ≤ c" "c ≤ INT_MAX"
      and ex: "∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)" and et: "sr.ssfp t q = sr.ssfp u0 q"
      using PS(2) a by auto
    obtain m where rt: "sr.simp_rep t q (ss⦇s_merges := m⦈)" using ex by blast
    have kt: "okeep q inz t" and cpt: "cref.rep t pp P" and cnt: "cref.rep t nn N" using G by (simp_all add: ev_cg_def)
    have jl: "unat j < length N" using cj cref.rep_len[OF cnt] by (simp add: word_less_nat_alt)
    have j1: "unat (j + 1) = Suc (unat j)" using cj by (metis unatSuc2 less_is_non_zero_p1)
    have Pa: "P ! unat i ∈ arefs (ar (sb (ss⦇s_merges := m⦈)))"
      "∀l∈set (clits (sb (ss⦇s_merges := m⦈)) (P ! unat i)). 0 ≤ l"
      "N ! unat j ∈ arefs (ar (sb (ss⦇s_merges := m⦈)))"
      "∀l∈set (clits (sb (ss⦇s_merges := m⦈)) (N ! unat j)). 0 ≤ l"
      using Pok i jl by auto
    have aw': "arena_wf' (ar (sb (ss⦇s_merges := m⦈)))" using aw by simp
    note S = ev_msz_spec[OF OH rt kt cpt cnt LR[OF rt kt] i jl aw' Pa(1,2) Pa(3,4) v cc, simplified]
    have SV: "⋀Q. (⋀r t'. okeep q inz t' ∧ nstep q {} t t' ∧ (∃ss'. sr.simp_rep t' q ss' ∧
       ((∃c. r = Result c ∧ 0 ≤ c ∧ c ≤ INT_MAX ∧ ss' = ss⦇s_merges := m + 1⦈ ∧ sr.ssfp t' q = sr.ssfp t q) ∨
        (r = Exn (Inr ()) ∧ ss' = ss⦇s_merges := m + 1⦈ ∧ sr.ssfp t' q = sr.ssfp t q) ∨
        r = Exn (Inl (Inr ())))) ⟹ Q r t') ⟹
       ev_msz TYPE(int) TYPE(int) q list pp nn var i c j ∙ t ⦃Q⦄"
      by (rule runs_to_weaken[OF S]) simp_all
    show ?thesis
      unfolding a prod.case
      supply SV[runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹use ev_cg_step[OF G] et j1 jl in fastforce›)
      done
  qed
  done

text ‹The counting double loop (C lines 685-697).›
lemma ev_count:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q"
    and LR: "⋀t m. sr.simp_rep t q (ss⦇s_merges := m⦈) ⟹ okeep q inz t ⟹ cref.rep t list L"
    and aw: "arena_wf' (ar (sb ss))"
    and Pok: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss)) ∧ (∀l∈set (clits (sb ss) x). 0 ≤ l)"
    and v: "0 ≤ var" "var < 2^31"
    and r0: "sr.simp_rep u0 q ss" and k0: "okeep q inz u0"
    and cp: "cref.rep u0 pp P" and cn: "cref.rep u0 nn N"
    and dp: "cref.fp u0 pp ∩ sr.ssfp u0 q = {}" and dn: "cref.fp u0 nn ∩ sr.ssfp u0 q = {}"
  shows "whileLoop (λ(count, i) s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp))
     (λ(count, i). do {
        guard (λs. IS_VALID(MsCRefVec_C) s nn);
        (count, j) ← whileLoop (λ(count, j) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn))
                       (ev_mbody TYPE(int) TYPE(int) q list pp nn var i) (count, 0);
        return (count, i + 1) }) (0, 0) ∙ u0
     ⦃λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃c. r = Result c ∧ (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inr ()) ∧ (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss')))⦄"
proof -
  have G0: "ev_cg q inz u0 pp nn P N u0" using k0 cp cn dp dn by (simp add: ev_cg_def)
  have R0: "sr.simp_rep u0 q (ss⦇s_merges := s_merges ss⦈)" using r0 by simp
  then have R0': "∃m. sr.simp_rep u0 q (ss⦇s_merges := m⦈)" by blast
  show ?thesis
  apply (rule runs_to_whileLoop[where R = "measure (λ((c, i), _). length P - unat i)" and
     I = "λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃c i. r = Result (c, i) ∧ 0 ≤ c ∧ c ≤ INT_MAX ∧ unat i ≤ length P ∧
              (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inr ()) ∧ (∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t q = sr.ssfp u0 q) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss')))"])
  subgoal by simp
  subgoal using G0 R0' by (simp add: INT_MAX_def)
  subgoal by blast
  subgoal by blast
  subgoal premises PS for a t
  proof -
    obtain c i where a: "a = (c, i)" by (cases a)
    have ci: "i < MsCRefVec_C.size_C (heap_MsCRefVec_C t pp)" using PS(1) a by simp
    have G: "ev_cg q inz u0 pp nn P N t" and cc: "0 ≤ c" "c ≤ INT_MAX"
      and ex: "∃m. sr.simp_rep t q (ss⦇s_merges := m⦈)" and et: "sr.ssfp t q = sr.ssfp u0 q"
      using PS(2) a by auto
    obtain m where rt: "sr.simp_rep t q (ss⦇s_merges := m⦈)" using ex by blast
    have cpt: "cref.rep t pp P" and cnt: "cref.rep t nn N" using G by (simp_all add: ev_cg_def)
    have il: "unat i < length P" using ci cref.rep_len[OF cpt] by (simp add: word_less_nat_alt)
    have i1: "unat (i + 1) = Suc (unat i)" using ci by (metis unatSuc2 less_is_non_zero_p1)
    note S = ev_inner[OF OH LR aw Pok v il G rt et cc]
    have SV: "⋀Q. (⋀r t'. ev_cg q inz u0 pp nn P N t' ∧
      ((∃c j. r = Result (c, j) ∧ 0 ≤ c ∧ c ≤ INT_MAX ∧ (∃m. sr.simp_rep t' q (ss⦇s_merges := m⦈)) ∧
              sr.ssfp t' q = sr.ssfp u0 q) ∨
       (r = Exn (Inr ()) ∧ (∃m. sr.simp_rep t' q (ss⦇s_merges := m⦈)) ∧ sr.ssfp t' q = sr.ssfp u0 q) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t' q ss'))) ⟹ Q r t') ⟹
       whileLoop (λ(count, j) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn))
         (ev_mbody TYPE(int) TYPE(int) q list pp nn var i) (c, 0) ∙ t ⦃Q⦄"
      by (rule runs_to_weaken[OF S])
    show ?thesis
      unfolding a prod.case
      supply SV[runs_to_vcg]
      apply runs_to_vcg
      subgoal by (rule cref.rep_valid[OF cnt])
      apply (all ‹use i1 il in fastforce›)
      done
  qed
  done
qed

section ‹The entry of the elimination: ‹eliminated[v] := 1› and the counter›

lemma siget_elim_other: "f ≠ SElim ⟹ siget f (ss⦇s_elim := xs⦈) = siget f ss"
  by (cases f) simp_all

text ‹Copy of Simp_Lifecycle's ‹simp_rep_frozen_write› for ‹eliminated›.›
lemma simp_rep_elim_write:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (s_elim ss)"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q SElim)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "IS_VALID(32 word) s p ∧ sr.simp_rep t q (ss⦇s_elim := (s_elim ss)[nat k := sint y]⦈) ∧
         sostep q s t"
proof -
  let ?ss = "ss⦇s_elim := (s_elim ss)[nat k := sint y]⦈"
  have ir: "irep s (sivp q SElim) (s_elim ss)" using sr.simp_rep_ivec[OF r, of SElim] by simp
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  have fr: "lframe (sr.scfp s q (SV SElim) ∪ {} ∪ {}) s t"
    using lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF W]]]]] W
    by (simp add: int.fp_def) blast
  have f: "sfresh s (sr.scfp s q (SV SElim)) {}" by (simp add: sfresh_def)
  have k1: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV SElim" and X="{}", OF r fr f])
    show "sr.screp t q (SV SElim) ?ss" using W by simp
    show "sr.scfp t q (SV SElim) ⊆ sr.scfp s q (SV SElim) ∪ {}" using W by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SV SElim" for c' u
      using that by (cases c') (auto simp: siget_elim_other)
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "sostep q s t" using comp_sostep[OF r conjunct1[OF k1] _ f] fr k1 by simp
  show ?thesis using W k1 st by simp
qed

lemma screp_elim_vars: "sr.screp u q c (ss⦇s_elim_vars := m⦈) = sr.screp u q c ss"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) simp_all
qed simp_all

text ‹Copy of Simp_Merge's ‹merges_state› for ‹eliminated_vars›.›
lemma elim_vars_state:
  assumes r: "sr.simp_rep s q ss" and lt: "s_elim_vars ss < 2147483647"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_elim_vars := s_elim_vars ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe {ptr_val q} s t"
    "heap_typing t = heap_typing s"
proof -
  have ae: "saddr_eq (eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (heap_MsSimpSolver_C s q)"
    by (simp add: saddr_eq_def)
  note k = heap_MsSimpSolver_C_map_keep[OF ae]
  show "heap_typing t = heap_typing s" unfolding t_def k by simp
  have mg: "sint (eliminated_vars_C (heap_MsSimpSolver_C s q)) = s_elim_vars ss"
    using sr.simp_rep_scalars_heap[OF r] by (simp add: simp_scalars_def)
  have sc: "simp_scalars (eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) (ss⦇s_elim_vars := s_elim_vars ss + 1⦈)"
    using sr.simp_rep_scalars_heap[OF r] sint_plus1[of "eliminated_vars_C (heap_MsSimpSolver_C s q)"] mg lt
    by (simp add: simp_scalars_def)
  have "sr.simp_rep t q (ss⦇s_elim_vars := s_elim_vars ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q"
    unfolding t_def by (rule sr.simp_rep_scalar_write[OF r ae sc _ screp_elim_vars]) simp_all
  moreover have "lframe {ptr_val q} s t" unfolding t_def k by (rule lframe_ded_simp0)
  ultimately show "sr.simp_rep t q (ss⦇s_elim_vars := s_elim_vars ss + 1⦈) ∧ sr.ssfp t q = sr.ssfp s q ∧
      lframe {ptr_val q} s t" by simp
qed

text ‹A base step keeps the occurrence vector header (its frame avoids ‹sofp›).›
lemma sstep_odata:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) {} t"
  shows "odata t (socc q) = odata s (socc q)"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ {}) s t"
    using st by (auto simp: sstep_def)
  have dB: "(sfp s (bp q) ∪ B) ∩ sr.sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use sr.simp_rep_sofp_sfp[OF r] sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in auto)
  have "ptr_span (socc q) ⊆ sr.sofp s q"
    using occ_fp_span[of "socc q" s] occ_fp_sofp[OF r] by blast
  then have "ptr_span (socc q) ∩ (sfp s (bp q) ∪ B ∪ {}) = {}" using dB by blast
  then show ?thesis using heap_MsOccurrenceVec_C_lframe[OF fr] by simp
qed

text ‹‹ms_solver_set_decision_var'› on the base, lifted to the simplifier.›
lemma ev_set_dec:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "okeep q inz s" and v: "0 ≤ var" "nat var < nv (sb ss)" and vb: "var < 2^31"
    and ld: "length (dec (sb ss)) = nv (sb ss)" "nv (sb ss) ≤ length (act (sb ss))" "length (hix (sb ss)) = nv (sb ss)"
  shows "ms_solver_set_decision_var' (bp q) var 0 ∙ s ⦃λres t. okeep q inz t ∧ nstep q {} s t ∧
     ((res = Result 1 ∧ ¬ failed (sb ss) ∧ (∃H IX. set_dec_heap (sb ss) (nat var) False H IX ∧
         sr.simp_rep t q (ss⦇sb := set_dec (sb ss) (nat var) False H IX⦈))) ∨
      (res = Result 0 ∧ (∃ss'. sr.simp_rep t q ss')))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have sd: "sdisj q s" using k by (rule okeep_sdisj)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_set_decision_var'_hk[OF hkeep_refl[OF sd]]
                                                                 ms_solver_set_decision_var'_spec[OF rb _ vb ld]]])
     apply simp
    subgoal premises P for res t
    proof -
      have hk: "hkeep q s t" and st: "sstep s (bp q) {} t"
        and D: "(res = Result 1 ∧ ¬ failed (sb ss) ∧ (∃H IX. set_dec_heap (sb ss) (nat var) False H IX ∧
                   solver_rep t (bp q) (set_dec (sb ss) (nat var) False H IX))) ∨ (res = Result 0 ∧ Dead t (bp q))"
        using P v by (auto split: if_splits)
      have sdt: "ssded q s t" using hkeep_sskeep[OF hk] by (rule sskeep_ssded)
      have kt: "okeep q inz t"
        using k sskeep_sdisj[OF hkeep_sskeep[OF hk]] sstep_odata[OF r st] by (simp add: okeep_def)
      have hkeq: "coll_hook (hooks c') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks c') = coll_ctx (hooks (sb ss))"
        if "solver_rep t (bp q) c'" for c'
        by (rule bhk_hooks[OF rb that hkeep_bhk[OF hk]])
      from D show ?thesis
      proof (elim disjE conjE exE)
        fix H IX
        assume r1: "res = Result 1" and nf: "¬ failed (sb ss)" and h: "set_dec_heap (sb ss) (nat var) False H IX"
          and rt: "solver_rep t (bp q) (set_dec (sb ss) (nat var) False H IX)"
        note K = simp_rep_sstepX[OF r st rt _ sdt hkeq[OF rt]]
        show ?thesis using K kt r1 nf h by auto
      next
        assume r0: "res = Result 0" and d: "Dead t (bp q)"
        obtain c' where rt: "solver_rep t (bp q) c'" using d by (auto simp: Dead_def)
        note K = simp_rep_sstepX[OF r st rt _ sdt hkeq[OF rt]]
        show ?thesis using K kt r0 by auto
      qed
    qed
    done
qed


text ‹The entry (C lines 698-705): ‹eliminated[v] := 1›, the decision flag, the counter.›
lemma ev_entry:
  fixes inz :: lifted_globals
  assumes G: "ev_cg q inz u0 pp nn P N t" and r: "sr.simp_rep t q ss"
    and v: "0 ≤ var" "nat var < nv (sb ss)" "var < 2^31" and le: "nat var < length (s_elim ss)"
    and ld: "length (dec (sb ss)) = nv (sb ss)" "nv (sb ss) ≤ length (act (sb ss))" "length (hix (sb ss)) = nv (sb ss)"
    and one0: "(1::'r::{zero,one}) ≠ 0"
  shows "do {
      liftE (do {
        guard (λs. IS_VALID(MsSimpSolver_C) s q);
        guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s q))) var)) });
      modify (λs. heap_w32_update (λa. a(cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s q))) var := 1)) s);
      ret'_Bool'1 ← liftE (ms_solver_set_decision_var' (bp q) var 0);
      ret ← liftE (do {
        guard (λs. ret'_Bool'1 ≠ 0 ⟶ IS_VALID(MsSimpSolver_C) s q);
        gets (λs. if ret'_Bool'1 = 0 ∨ sint (eliminated_vars_C (heap_MsSimpSolver_C s q)) = INT_MAX then (1::'r) else 0) });
      unless (ret = 0) (throw (Inl (Inr ())));
      liftE (do {
        guard (λs. IS_VALID(MsSimpSolver_C) s q);
        guard (λs. 0 ≤ 2147483649 + sint (eliminated_vars_C (heap_MsSimpSolver_C s q)));
        guard (λs. sint (eliminated_vars_C (heap_MsSimpSolver_C s q)) < INT_MAX) });
      modify (λs. heap_MsSimpSolver_C_map q (λ_. eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s)
    } ∙ t
    ⦃λres t'. ev_cg q inz u0 pp nn P N t' ∧
      ((res = Result () ∧ ¬ failed (sb ss) ∧ s_elim_vars ss < INT_MAX ∧
        (∃H IX. set_dec_heap (sb ss) (nat var) False H IX ∧
          sr.simp_rep t' q (ss⦇s_elim := (s_elim ss)[nat var := 1], sb := set_dec (sb ss) (nat var) False H IX,
                               s_elim_vars := s_elim_vars ss + 1⦈))) ∨
       (res = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t' q ss')))⦄"
proof -
  have k: "okeep q inz t" using G by (simp add: ev_cg_def)
  let ?p = "cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C t q))) var"
  define t1 where "t1 = heap_w32_update (λa. a(?p := 1)) t"
  let ?ss1 = "ss⦇s_elim := (s_elim ss)[nat var := 1]⦈"
  note W = simp_rep_elim_write[OF r v(1) le, of 1, folded simp_heap_reads(2), folded t1_def]
  have pv: "IS_VALID(32 word) t ?p" and r1: "sr.simp_rep t1 q ?ss1" and so: "sostep q t t1"
    using W by simp_all
  have k1: "okeep q inz t1" using k by (simp add: t1_def okeep_def sdisj_def)
  have G1: "ev_cg q inz u0 pp nn P N t1"
    by (rule ev_cg_step[OF G k1 nstep_simp[OF sostep_simp_step[OF r so]]])
  have S: "⋀Q. (⋀res t2. okeep q inz t2 ∧ nstep q {} t1 t2 ∧
     ((res = Result 1 ∧ ¬ failed (sb ss) ∧ (∃H IX. set_dec_heap (sb ss) (nat var) False H IX ∧
         sr.simp_rep t2 q (?ss1⦇sb := set_dec (sb ss) (nat var) False H IX⦈))) ∨
      (res = Result 0 ∧ (∃ss'. sr.simp_rep t2 q ss'))) ⟹ Q res t2) ⟹
     ms_solver_set_decision_var' (bp q) var 0 ∙ t1 ⦃Q⦄"
    apply (rule runs_to_weaken[OF ev_set_dec[OF r1 k1]])
    using v ld by simp_all
  have t1eq: "heap_w32_update (λa. a(cell (Input.ldata t (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) var := 1)) t = t1"
    by (simp add: t1_def)
  show ?thesis
    apply runs_to_vcg
    apply (all ‹(use pv sr.simp_rep_valid[OF r] in ‹simp add: t1_def[symmetric]›; fail)?›)
    apply (simp only: t1eq)
    apply (rule S)
    subgoal premises PS for res t2
    proof -
      have k2: "okeep q inz t2" and st2: "nstep q {} t1 t2" using PS by simp_all
      have G2: "ev_cg q inz u0 pp nn P N t2" by (rule ev_cg_step[OF G1 k2 st2])
      from PS show ?thesis
      proof (elim conjE disjE exE)
        fix H IX
        assume r1: "res = Result 1" and nf: "¬ failed (sb ss)" and h: "set_dec_heap (sb ss) (nat var) False H IX"
          and rt: "sr.simp_rep t2 q (?ss1⦇sb := set_dec (sb ss) (nat var) False H IX⦈)"
        let ?ss2 = "?ss1⦇sb := set_dec (sb ss) (nat var) False H IX⦈"
        have ev: "sint (eliminated_vars_C (heap_MsSimpSolver_C t2 q)) = s_elim_vars ss"
          using sr.simp_rep_scalars_heap[OF rt] by (simp add: simp_scalars_def)
        show ?thesis
        proof (cases "s_elim_vars ss = INT_MAX")
          case True
          show ?thesis unfolding r1
            apply simp
            apply runs_to_vcg
            using G2 rt sr.simp_rep_valid[OF rt] ev True one0 by auto
        next
          case False
          have lt: "s_elim_vars ?ss2 < 2147483647" using False ev sint_less[of "eliminated_vars_C (heap_MsSimpSolver_C t2 q)"]
            by (simp add: INT_MAX_def)
          note E = elim_vars_state[OF rt lt]
          let ?t3 = "heap_MsSimpSolver_C_map q (λ_. eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C t2 q)) t2"
          have ae: "saddr_eq (eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C t2 q)) (heap_MsSimpSolver_C t2 q)"
            by (simp add: saddr_eq_def)
          note kk = heap_MsSimpSolver_C_map_keep[OF ae]
          have k3: "okeep q inz ?t3" using k2 unfolding kk by (simp add: okeep_def sdisj_def)
          have st3: "nstep q {} t2 ?t3"
            by (rule nstep_simp[OF simp_stepI[OF conjunct2[OF conjunct2[OF E(1)]]]])
               (use ptr_span_self[of q] sr.span_ssfp[of q t2] E(1) in auto)
          have G3: "ev_cg q inz u0 pp nn P N ?t3" by (rule ev_cg_step[OF G2 k3 st3])
          show ?thesis unfolding r1
            apply simp
            apply runs_to_vcg
            using G3 conjunct1[OF E(1)] sr.simp_rep_valid[OF rt] ev False nf h lt one0
              sint_greater_eq[of "eliminated_vars_C (heap_MsSimpSolver_C t2 q)"]
            by (auto simp: INT_MAX_def)
        qed
      next
        fix ss' assume r0: "res = Result 0" and rt: "sr.simp_rep t2 q ss'"
        show ?thesis unfolding r0
          apply simp
          apply runs_to_vcg
          using G2 rt one0 by auto
      qed
    qed
    done
qed


section ‹The record loop (C lines 703-705)›

lemma ev_records:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q"
    and G0: "ev_cg q inz u0 pp nn P N u" and R0: "sr.simp_rep u q ss" and aw: "arena_wf' (ar (sb ss))"
    and RK: "⋀t. ev_cg q inz u0 pp nn P N t ⟹ cref.rep t rr R"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s rr)) (ev_rbody q var rr) 0 ∙ u
     ⦃λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃i. r = Result i ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @
           concat (map (λx. rec_clause (nat var) (c_lits (cl (sb ss) x))) R)⦈)) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss')))⦄"
proof -
  let ?REC = "λx. rec_clause (nat var) (c_lits (cl (sb ss) x))"
  have H4: "⋀t. okeep q inz t ⟹ simp_record_clause' q var x ∙ t ?⦃λ_ t'. okeep q inz t'⦄" for x
    using OH unfolding ocp_hyp_def by blast
  show ?thesis
  apply (rule runs_to_whileLoop[where R = "measure (λ(i, _). length R - unat i)" and
     I = "λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃i. r = Result i ∧ unat i ≤ length R ∧
            sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ concat (map ?REC (take (unat i) R))⦈)) ∨
       (r = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss')))"])
  subgoal by simp
  subgoal using G0 R0 by simp
  subgoal premises PS for i t
  proof -
    have G: "ev_cg q inz u0 pp nn P N t" and ri: "unat i ≤ length R"
      and rt: "sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ concat (map ?REC (take (unat i) R))⦈)"
      using PS(2) by auto
    have "unat i = length R" using PS(1) ri cref.rep_len[OF RK[OF G]] by (simp add: word_less_nat_alt)
    then show ?thesis using G rt by auto
  qed
  subgoal by auto
  subgoal premises PS for i t
  proof -
    have ci: "i < MsCRefVec_C.size_C (heap_MsCRefVec_C t rr)" using PS(1) by simp
    have G: "ev_cg q inz u0 pp nn P N t"
      and rt: "sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ concat (map ?REC (take (unat i) R))⦈)"
      using PS(2) by auto
    let ?ssi = "ss⦇s_ecl := s_ecl ss @ concat (map ?REC (take (unat i) R))⦈"
    have kt: "okeep q inz t" using G by (simp add: ev_cg_def)
    have cr: "cref.rep t rr R" by (rule RK[OF G])
    have il: "unat i < length R" using ci cref.rep_len[OF cr] by (simp add: word_less_nat_alt)
    have i1: "unat (i + 1) = Suc (unat i)" using ci by (metis unatSuc2 less_is_non_zero_p1)
    have ua: "uint i = int (unat i)" by (rule uint_nat)
    have gv: "IS_VALID(32 word) t (MsCRefVec_C.data_C (heap_MsCRefVec_C t rr) +⇩p uint i)"
      using cref.rep_cell_valid[OF cr, of "unat i"] cref.rep_cap[OF cr] il unfolding ua by simp
    have hv: "heap_w32 t (MsCRefVec_C.data_C (heap_MsCRefVec_C t rr) +⇩p uint i) = R ! unat i"
      using cref.rep_cell_val[OF cr il] unfolding ua by simp
    have aw': "arena_wf' (ar (sb ?ssi))" using aw by simp
    note RC = runs_to_partial_runs_to_fuse[OF H4[OF kt] simp_record_clause'_spec[OF rt okeep_sdisj[OF kt] aw', of var "R ! unat i"]]
    have tk: "take (Suc (unat i)) R = take (unat i) R @ [R ! unat i]" using il by (simp add: take_Suc_conv_app_nth)
    show ?thesis
      unfolding ev_rbody_def
      apply runs_to_vcg
      subgoal by (rule cref.rep_valid[OF cr])
      subgoal by (rule gv)
      apply (simp only: hv)
      apply (rule runs_to_weaken[OF RC])
      subgoal premises PP for res t'
      proof -
        have kt': "okeep q inz t'" and st: "simp_step q t t'" using PP by simp_all
        have G': "ev_cg q inz u0 pp nn P N t'" by (rule ev_cg_step[OF G kt' nstep_simp[OF st]])
        have cr': "cref.rep t' rr R" by (rule RK[OF G'])
        have D: "(res = Result 1 ∧ sr.simp_rep t' q (?ssi⦇s_ecl := s_ecl ?ssi @ ?REC (R ! unat i)⦈)) ∨
                 (res = Result 0 ∧ (∃E. sr.simp_rep t' q (sfail (?ssi⦇s_ecl := E⦈))))"
          using PP by auto
        from D show ?thesis
        proof (elim conjE disjE exE)
          assume r1: "res = Result 1"
            and rt': "sr.simp_rep t' q (?ssi⦇s_ecl := s_ecl ?ssi @ ?REC (R ! unat i)⦈)"
          have rt'': "sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @ concat (map ?REC (take (unat (i + 1)) R))⦈)"
            using rt' unfolding i1 tk by simp
          show ?thesis unfolding r1
            apply simp
            apply runs_to_vcg
            using cref.rep_valid[OF cr'] G' rt'' i1 il by auto
        next
          fix E assume r0: "res = Result 0" and rt': "sr.simp_rep t' q (sfail (?ssi⦇s_ecl := E⦈))"
          show ?thesis unfolding r0
            apply simp
            apply runs_to_vcg
            using G' rt' by auto
        qed
      qed
      done
  qed
  done
qed


section ‹The removal loop (C lines 706-707)›

lemma map_fst_smudge: "map fst ((xs::('a × 'b) list)[v := (fst (xs ! v), y)]) = map fst xs"
  by (cases "v < length xs") (simp_all add: map_update list_update_beyond, metis list_update_id nth_map)

lemma rml_keep:
  "rml L n ss ss' ⟹ map fst (s_occ ss') = map fst (s_occ ss) ∧ sb ss' = sb ss ∧ s_use_simp ss' = s_use_simp ss ∧
     s_ecl ss' = s_ecl ss ∧ s_elim ss' = s_elim ss ∧ s_frozen ss' = s_frozen ss ∧ s_elim_vars ss' = s_elim_vars ss ∧
     s_bwd_assigns ss' = s_bwd_assigns ss"
proof (induct L arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons l L)
  obtain s1 where st: "rml_step l n ss s1" and rs: "rml L n s1 ss'" using Cons.prems by auto
  have "map fst (s_occ s1) = map fst (s_occ ss) ∧ sb s1 = sb ss ∧ s_use_simp s1 = s_use_simp ss ∧
     s_ecl s1 = s_ecl ss ∧ s_elim s1 = s_elim ss ∧ s_frozen s1 = s_frozen ss ∧ s_elim_vars s1 = s_elim_vars ss ∧
     s_bwd_assigns s1 = s_bwd_assigns ss"
    using st by (auto simp: rml_step_def Let_def smudge_eff_def map_fst_smudge split: if_splits)
  then show ?case using Cons.hyps[OF rs] by simp
qed

text ‹A sequence of removals, as the C spec gives them.›
fun rmls :: "32 word list ⇒ sst ⇒ sst ⇒ bool" where
  "rmls [] ss ss' ⟷ ss' = ss"
| "rmls (x # xs) ss ss' ⟷ (∃s1. rml (clits (sb ss) x) (nv (sb ss)) ss s1 ∧ rmls xs (s1⦇sb := remove_eff (sb ss) x⦈) ss')"

lemma rmls_snoc: "rmls (xs @ [x]) ss ss' ⟷
    (∃s1 s2. rmls xs ss s1 ∧ rml (clits (sb s1) x) (nv (sb s1)) s1 s2 ∧ ss' = s2⦇sb := remove_eff (sb s1) x⦈)"
  by (induct xs arbitrary: ss) auto

lemma rmls_keep:
  "rmls xs ss ss' ⟹ map fst (s_occ ss') = map fst (s_occ ss) ∧ nv (sb ss') = nv (sb ss) ∧
     cls (sb ss') = cls (sb ss) ∧ tlim (sb ss') = tlim (sb ss) ∧ lrn (sb ss') = lrn (sb ss) ∧
     trail (sb ss') = trail (sb ss) ∧ s_use_simp ss' = s_use_simp ss ∧
     s_ecl ss' = s_ecl ss ∧ s_elim ss' = s_elim ss ∧ s_frozen ss' = s_frozen ss ∧ s_elim_vars ss' = s_elim_vars ss ∧
     s_bwd_assigns ss' = s_bwd_assigns ss"
proof (induct xs arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain s1 where st: "rml (clits (sb ss) x) (nv (sb ss)) ss s1" and rs: "rmls xs (s1⦇sb := remove_eff (sb ss) x⦈) ss'"
    using Cons.prems by auto
  show ?case using Cons.hyps[OF rs] rml_keep[OF st] by simp
qed

lemma ev_removals:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and ed: "elim_fn_distinct"
    and G0: "ev_cg q inz u0 pp nn P N u" and R0: "sr.simp_rep u q ss"
    and w: "swf H R X Z (sb ss)" and us: "s_use_simp ss" and sl: "simp_lens ss" and tl: "tlim (sb ss) = []"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
    and Ld: "distinct L" "set L ⊆ set (cls (sb ss))" "set L ∩ R = {}"
    and LR: "⋀t ss'. sr.simp_rep t q ss' ⟹ okeep q inz t ⟹ map fst (s_occ ss') = map fst (s_occ ss) ⟹
               cref.rep t list L"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) (ev_dbody q list) 0 ∙ u
     ⦃λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃i ss'. r = Result i ∧ rmls L ss ss' ∧ sr.simp_rep t q ss' ∧ swf H (R ∪ set L) X Z (sb ss') ∧
                simp_lens ss') ∨
       (r = Exn (Inl (Inr ())) ∧ Dead t (bp q)))⦄"
proof -
  have H6: "⋀t. okeep q inz t ⟹ ms_simp_remove_clause' q x ∙ t ?⦃λ_ t'. okeep q inz t'⦄" for x
    using OH unfolding ocp_hyp_def by blast
  have HR: "⋀t ss' H' R' X' Z'. sr.simp_rep t q ss' ⟹ sskeep q t t ⟹ swf H' R' X' Z' (sb ss') ⟹ s_use_simp ss' ⟹
      simp_lens ss' ⟹ tlim (sb ss') = [] ⟹ length (s_occ ss') = nv (sb ss') ⟹ nv (sb ss') ≤ length (s_frozen ss') ⟹
      nv (sb ss') ≤ length (s_elim ss') ⟹ x ∈ set (cls (sb ss')) ⟹ x ∉ R' ⟹
      ms_simp_remove_clause' q x ∙ t ?⦃λ_ t'. simp_step q t t'⦄" for x
    using RF ed unfolding rmf_hyp_def by blast
  let ?I = "λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃i ss'. r = Result i ∧ unat i ≤ length L ∧ rmls (take (unat i) L) ss ss' ∧ sr.simp_rep t q ss' ∧
                swf H (R ∪ set (take (unat i) L)) X Z (sb ss') ∧ simp_lens ss') ∨
       (r = Exn (Inl (Inr ())) ∧ Dead t (bp q)))"
  show ?thesis
  apply (rule runs_to_whileLoop[where R = "measure (λ(i, _). length L - unat i)" and I = ?I])
  subgoal by simp
  subgoal using G0 R0 w sl by auto
  subgoal premises PS for i t
  proof -
    obtain ss' where G: "ev_cg q inz u0 pp nn P N t" and ri: "unat i ≤ length L"
      and rm: "rmls (take (unat i) L) ss ss'" and rt: "sr.simp_rep t q ss'"
      and w': "swf H (R ∪ set (take (unat i) L)) X Z (sb ss')" and sl': "simp_lens ss'"
      using PS(2) by auto
    have kt: "okeep q inz t" using G by (simp add: ev_cg_def)
    note K = rmls_keep[OF rm]
    have "unat i = length L"
      using PS(1) ri cref.rep_len[OF LR[OF rt kt conjunct1[OF K]]] by (simp add: word_less_nat_alt)
    then show ?thesis using G rm rt w' sl' by auto
  qed
  subgoal by auto
  subgoal premises PS for i t
  proof -
    have ci: "i < MsCRefVec_C.size_C (heap_MsCRefVec_C t list)" using PS(1) by simp
    obtain ssi where G: "ev_cg q inz u0 pp nn P N t" and ri: "unat i ≤ length L"
      and rm: "rmls (take (unat i) L) ss ssi" and rt: "sr.simp_rep t q ssi"
      and wi: "swf H (R ∪ set (take (unat i) L)) X Z (sb ssi)" and sli: "simp_lens ssi"
      using PS(2) by auto
    have kt: "okeep q inz t" using G by (simp add: ev_cg_def)
    note K = rmls_keep[OF rm]
    have cr: "cref.rep t list L" by (rule LR[OF rt kt conjunct1[OF K]])
    have il: "unat i < length L" using ci cref.rep_len[OF cr] by (simp add: word_less_nat_alt)
    have i1: "unat (i + 1) = Suc (unat i)" using ci by (metis unatSuc2 less_is_non_zero_p1)
    have ua: "uint i = int (unat i)" by (rule uint_nat)
    have gv: "IS_VALID(32 word) t (MsCRefVec_C.data_C (heap_MsCRefVec_C t list) +⇩p uint i)"
      using cref.rep_cell_valid[OF cr, of "unat i"] cref.rep_cap[OF cr] il unfolding ua by simp
    have hv: "heap_w32 t (MsCRefVec_C.data_C (heap_MsCRefVec_C t list) +⇩p uint i) = L ! unat i"
      using cref.rep_cell_val[OF cr il] unfolding ua by simp
    let ?x = "L ! unat i" and ?Ri = "R ∪ set (take (unat i) L)"
    have xc: "?x ∈ set (cls (sb ssi))" using Ld(2) il K by auto
    have xR1: "?x ∉ R" using Ld(3) nth_mem[OF il] by blast
    have xR2: "?x ∉ set (take (unat i) L)"
    proof
      assume "?x ∈ set (take (unat i) L)"
      then obtain j where j: "j < unat i" "L ! j = ?x" using il by (auto simp: in_set_conv_nth)
      then show False using nth_eq_iff_index_eq[OF Ld(1)] il by fastforce
    qed
    have xR: "?x ∉ ?Ri" using xR1 xR2 by blast
    have usi: "s_use_simp ssi" and tli: "tlim (sb ssi) = []" using K us tl by simp_all
    have Oi: "length (s_occ ssi) = nv (sb ssi)" "nv (sb ssi) ≤ length (s_frozen ssi)" "nv (sb ssi) ≤ length (s_elim ssi)"
      using K O by (metis length_map)+
    have Oi': "s_use_simp ssi ⟹ length (s_occ ssi) = nv (sb ssi) ∧ nv (sb ssi) ≤ length (s_frozen ssi) ∧
        nv (sb ssi) ≤ length (s_elim ssi)" using Oi by simp
    have Li: "length (s_nocc ssi) = 2 * nv (sb ssi)" "length (s_eix ssi) ≤ nv (sb ssi)"
      using sli usi by (simp_all add: simp_lens_def)
    have lk: "locked (sb ssi) ?x ⟹ lv (sb ssi) (lit_var (clits (sb ssi) ?x ! 0)) = 0"
      by (rule lk_root_e[OF wi tli])
    have k0: "sskeep q t t" by (rule sskeep_refl[OF okeep_sdisj[OF kt]])
    note RC = runs_to_partial_runs_to_fuse[OF H6[OF kt] runs_to_partial_runs_to_fuse[OF
       HR[OF rt k0 wi usi sli tli Oi xc xR] ms_simp_remove_clause'_spec_k[OF rt k0 ed wi xc xR lk Li Oi']]]
    have tk: "take (Suc (unat i)) L = take (unat i) L @ [?x]" using il by (simp add: take_Suc_conv_app_nth)
    show ?thesis
      unfolding ev_dbody_def
      apply runs_to_vcg
      subgoal by (rule cref.rep_valid[OF cr])
      subgoal by (rule gv)
      apply (simp only: hv)
      apply (rule runs_to_weaken[OF RC])
      apply (all ‹(assumption; fail)?›)
      subgoal premises PP for res t'
      proof -
        have kt': "okeep q inz t'" and st: "simp_step q t t'" using PP by simp_all
        have G': "ev_cg q inz u0 pp nn P N t'" by (rule ev_cg_step[OF G kt' nstep_simp[OF st]])
        have D: "(res = Result 1 ∧ (∃ss1. rml (clits (sb ssi) ?x) (nv (sb ssi)) ssi ss1 ∧
                    sr.simp_rep t' q (ss1⦇sb := remove_eff (sb ssi) ?x⦈) ∧
                    swf H (insert ?x ?Ri) X Z (remove_eff (sb ssi) ?x))) ∨
                 (res = Result 0 ∧ Dead t' (bp q))"
          using PP usi by auto
        from D show ?thesis
        proof (elim conjE disjE exE)
          fix ss1 assume r1: "res = Result 1" and ml: "rml (clits (sb ssi) ?x) (nv (sb ssi)) ssi ss1"
            and rt': "sr.simp_rep t' q (ss1⦇sb := remove_eff (sb ssi) ?x⦈)"
            and w1: "swf H (insert ?x ?Ri) X Z (remove_eff (sb ssi) ?x)"
          have rm': "rmls (take (unat (i + 1)) L) ss (ss1⦇sb := remove_eff (sb ssi) ?x⦈)"
            unfolding i1 tk rmls_snoc using rm ml by blast
          have w1': "swf H (R ∪ set (take (unat (i + 1)) L)) X Z (sb (ss1⦇sb := remove_eff (sb ssi) ?x⦈))"
            using w1 unfolding i1 tk by (simp add: insert_commute Un_insert_right)
          have sl1: "simp_lens (ss1⦇sb := remove_eff (sb ssi) ?x⦈)" by (rule rml_simp_lens[OF ml sli])
          have cr': "cref.rep t' list L"
            by (rule LR[OF rt' kt']) (use rml_keep[OF ml] K in simp)
          show ?thesis unfolding r1
            apply simp
            apply runs_to_vcg
            using cref.rep_valid[OF cr'] G' rt' rm' w1' sl1 i1 il by auto
        next
          assume r0: "res = Result 0" and d: "Dead t' (bp q)"
          show ?thesis unfolding r0
            apply simp
            apply runs_to_vcg
            using G' d by auto
        qed
      qed
      done
  qed
  done
qed


section ‹The unit record of the eliminated literal (C lines 705-706)›

lemma ev_reclit:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q" and G: "ev_cg q inz u0 pp nn P N t" and r: "sr.simp_rep t q ss"
    and v: "0 ≤ var" "var < 2^30"
  shows "do {
      liftE (do {
        guard (λs. IS_VALID(MsCRefVec_C) s nn);
        guard (λs. IS_VALID(MsCRefVec_C) s pp);
        guard (λs. - INT_MAX - 1 ≤ 2 * var + (if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then 0 else 1));
        guard (λs. 2 * var + (if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then 0 else 1) ≤ INT_MAX);
        guard (λs. - 1073741824 ≤ var);
        guard (λs. 2 * var ≤ INT_MAX) });
      x ← gets (λs. 2 * var + (if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then 0 else 1));
      ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
      ret'_Bool'1 ← liftE (simp_record_literal' q ret'struct_MsLit_C'1);
      when (ret'_Bool'1 = 0) (throw (Inl (Inr ())))
    } ∙ t
    ⦃λres t'. ev_cg q inz u0 pp nn P N t' ∧
      ((res = Result () ∧ sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @ rec_unit (2 * var + (if length N < length P then 0 else 1))⦈)) ∨
       (res = Exn (Inl (Inr ())) ∧ (∃ss'. sr.simp_rep t' q ss')))⦄"
proof -
  have kt: "okeep q inz t" and cp: "cref.rep t pp P" and cn: "cref.rep t nn N" using G by (simp_all add: ev_cg_def)
  have sz: "(MsCRefVec_C.size_C (heap_MsCRefVec_C t nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C t pp)) = (length N < length P)"
    using cref.rep_len[OF cp] cref.rep_len[OF cn] by (simp add: word_less_nat_alt)
  let ?l = "2 * var + (if length N < length P then 0 else 1)"
  have lb: "- 2147483648 ≤ ?l" "?l ≤ 2147483647" using v by auto
  have lf: "lit_of (ms_lit_from_int' ?l) = ?l" by (rule ms_lit_from_int'_spec[OF lb])
  have H5: "⋀t lt. okeep q inz t ⟹ simp_record_literal' q lt ∙ t ?⦃λ_ t'. okeep q inz t'⦄"
    using OH unfolding ocp_hyp_def by blast
  have STEP: "⋀l Q. l = ?l ⟹ (⋀res t'. ev_cg q inz u0 pp nn P N t' ∧
      ((res = Result 1 ∧ sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @ rec_unit ?l⦈)) ∨
       (res = Result 0 ∧ (∃ss'. sr.simp_rep t' q ss'))) ⟹ Q res t') ⟹
      simp_record_literal' q (ms_lit_from_int' l) ∙ t ⦃Q⦄"
  proof -
    fix l and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
    assume l: "l = ?l" and QI: "⋀res t'. ev_cg q inz u0 pp nn P N t' ∧
      ((res = Result 1 ∧ sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @ rec_unit ?l⦈)) ∨
       (res = Result 0 ∧ (∃ss'. sr.simp_rep t' q ss'))) ⟹ Q res t'"
    note RL = runs_to_partial_runs_to_fuse[OF H5[OF kt] simp_record_literal'_spec[OF r okeep_sdisj[OF kt], of "ms_lit_from_int' l"]]
    show "simp_record_literal' q (ms_lit_from_int' l) ∙ t ⦃Q⦄"
    proof (rule runs_to_weaken[OF RL], rule QI)
      fix res t'
      assume PP: "okeep q inz t' ∧ sskeep q t t' ∧ simp_step q t t' ∧
        ((res = Result 1 ∧ 0 ≤ lit_of (ms_lit_from_int' l) ∧ sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of (ms_lit_from_int' l))⦈)) ∨
         (res = Result 0 ∧ (∃E. sr.simp_rep t' q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t' q))"
      have kt': "okeep q inz t'" and st: "simp_step q t t'" using PP by simp_all
      have G': "ev_cg q inz u0 pp nn P N t'" by (rule ev_cg_step[OF G kt' nstep_simp[OF st]])
      show "ev_cg q inz u0 pp nn P N t' ∧
        ((res = Result 1 ∧ sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @ rec_unit ?l⦈)) ∨
         (res = Result 0 ∧ (∃ss'. sr.simp_rep t' q ss')))"
        using PP G' lf l by auto
    qed
  qed
  show ?thesis
    apply runs_to_vcg
    apply (simp_all only: sz)
    apply (all ‹(use cref.rep_valid[OF cp] cref.rep_valid[OF cn] v in ‹auto simp: INT_MAX_def›; fail)?›)
    apply (all ‹rule STEP›)
    apply (all ‹(simp; fail)?›)
    apply (all ‹(elim conjE disjE exE; simp; runs_to_vcg?; auto)›)
    done
qed

end
