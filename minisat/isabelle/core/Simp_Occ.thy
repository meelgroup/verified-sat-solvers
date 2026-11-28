(* Total specifications (runs_to: memory safety and termination) of the
   occurrence-list functions of c/minisat_simp.c, over the concrete
   simplifier representation sr.simp_rep (core/Simp_Reps_Inst.thy) and the
   occurrence-table representation occ_rep (core/Occ_Vec.thy), with the
   effect stated on s_occ so that the pure steps of theories/Simp_Steps.thy
   (occ_clean, occ_strengthen, occ_clear) carry occ_ok (I5) across.

   - ms_simp_clean_occ'_spec: keeps exactly the references whose clause has
     mark ≠ 1, in order; clears the dirty flag.
   - simp_occ_remove'_spec: removes the first occurrence (remove1), fails
     (solver_fail) if the reference is absent.
   - the release loop over the occurrence table (ms_simp_release'):
     every entry's refs vector is cleared and its block freed.
   - Elim_Heap open items: a write of an n_occ cell keeps ecmp_ok
     (ecmp_ok_nocc_write, simp_rep_nocc_write); simp_rep → ecmp_ok is
     Simp_Basic.simp_rep_ecmp_ok.

   Clause reads go through cread_ok cs (a property of the abstract core
   state: every present reference is read by ms_arena_get_const' as a
   represented clause).  It follows from arena_wf (arena_wf_cread_ok, via
   BCP.clause_get/clause_ptr) and from arena_wf' (arena_wf'_cread_ok, via
   Arena_Wf2.clause_get_w2/clause_ptr_w2).  *)
theory Simp_Occ
  imports Simp_Basic "MiniSat_AC2.BCP" "MiniSat_AC2.Release" Arena_Wf2
begin

section ‹Reading the simplifier struct›

lemma heap_MsSimpSolver_C_occurs:
  "occurs_C (heap_MsSimpSolver_C s q) = heap_MsOccurrenceVec_C s (socc q)"
  by (simp add: heap_MsSimpSolver_C_def)

lemma simp_rep_occ_len:
  "sr.simp_rep s q ss ⟹ osize s (socc q) = length (s_occ ss)"
  using occ_rep_len[OF sr_simp_rep_occ] by blast

section ‹Clause reads›

definition cread_ok :: "cst ⇒ bool" where
  "cread_ok cs ⟷ (∀s p r. solver_rep s p cs ⟶ r ∈ arefs (ar cs) ⟶
      ms_arena_get_const' (sar p) r s = Some (cpt s (sar p) (ar cs) r) ∧
      clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r))"

lemma arena_wf_cread_ok: "arena_wf (ar cs) ⟹ cread_ok cs"
  unfolding cread_ok_def using clause_get(1) clause_ptr(1) by simp

lemma arena_wf'_cread_ok: "arena_wf' (ar cs) ⟹ cread_ok cs"
  unfolding cread_ok_def using clause_get_w2(1) clause_ptr_w2(1) by simp

lemma cread_okD:
  assumes "cread_ok cs" "solver_rep s p cs" "r ∈ arefs (ar cs)"
  shows "ms_arena_get_const' (sar p) r s = Some (cpt s (sar p) (ar cs) r)"
    "cpt s (sar p) (ar cs) r ≠ NULL" "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)"
    "mark_C (heap_MsClause_C s (cpt s (sar p) (ar cs) r)) = c_mark (cl cs r)"
proof -
  have g: "ms_arena_get_const' (sar p) r s = Some (cpt s (sar p) (ar cs) r)"
    and c: "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)"
    using assms unfolding cread_ok_def by blast+
  show "ms_arena_get_const' (sar p) r s = Some (cpt s (sar p) (ar cs) r)" by (rule g)
  show v: "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)" by (rule clause_rep_valid[OF c])
  then show "cpt s (sar p) (ar cs) r ≠ NULL" using core.ptr_valid.ptr_valid_c_guard c_guard_NULL by blast
  show "mark_C (heap_MsClause_C s (cpt s (sar p) (ar cs) r)) = c_mark (cl cs r)"
    by (rule clause_fields_read(2)[OF c])
qed

section ‹Failure composition›

lemma sfailed_trans:
  "sfailed q ss s t ⟹ sfailed q (sfail ss) t u ⟹ sfailed q ss s u"
  unfolding sfailed_def by (auto intro: simp_step_trans)

lemma sfail_idem[simp]: "sfail (sfail ss) = sfail ss"
  by simp

section ‹A change of the occurrence table alone›

lemma simp_rep_occ_step:
  assumes r: "sr.simp_rep s q ss"
    and fr: "lframe A s t" and A: "A ⊆ occ_fp s (socc q)"
    and new: "occ_rep t (socc q) OC'" and nfp: "occ_fp t (socc q) ⊆ occ_fp s (socc q)"
    and sdt: "ssded q s t"
  shows "sr.simp_rep t q (ss⦇s_occ := OC'⦈) ∧ simp_step q s t"
proof -
  have fr': "lframe (sr.scfp s q SOcc ∪ {} ∪ {}) s t" using lframe_mono[OF fr] A by simp
  have f: "sfresh s (sr.scfp s q SOcc) {}" by (simp add: sfresh_def)
  have k: "sr.simp_rep t q (ss⦇s_occ := OC'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c=SOcc and X="{}", OF r fr' f _ _ _ _ _ _ _ sdt])
    show "sr.screp t q SOcc (ss⦇s_occ := OC'⦈)" using new by simp
    show "sr.scfp t q SOcc ⊆ sr.scfp s q SOcc ∪ {}" using nfp by simp
    show "sr.screp u q c' (ss⦇s_occ := OC'⦈) = sr.screp u q c' ss" if "c' ≠ SOcc" for c' u
      using that by (cases c') simp_all
    show "simp_scalars x (ss⦇s_occ := OC'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed simp_all
  moreover have "lframe (sr.scfp s q SOcc ∪ {}) s t" using fr' by simp
  ultimately show ?thesis using comp_simp_step[OF r _ f, of t] by simp
qed

lemma ssded_w32[simp]: "ssded q s (heap_w32_update g s)"
  by (rule ssdedI) simp

lemma heap_w32_update_comp: "heap_w32_update f (heap_w32_update g s) = heap_w32_update (f ∘ g) s"
  by simp

section ‹‹ms_simp_clean_occ››

definition occ_keep :: "sst ⇒ 32 word ⇒ bool" where
  "occ_keep ss r ⟷ c_mark (cl (sb ss) r) ≠ 1"

definition clean_occ_eff :: "sst ⇒ nat ⇒ sst" where
  "clean_occ_eff ss v ≡ ss⦇s_occ := (s_occ ss)[v := (filter (occ_keep ss) (fst (s_occ ss ! v)), False)]⦈"

text ‹Loop state after ‹i› references, ‹kept› of them kept.  The state
  differs from ‹s› only in 32-bit cells inside the occurrence footprint.›
definition co_inv :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ nat ⇒ 64 word × 64 word ⇒ lifted_globals ⇒ bool" where
  "co_inv s q ss v ij u ⟷
     (∃ws' g. u = heap_w32_update g s ∧
        occ_rep u (socc q) ((s_occ ss)[v := (ws', snd (s_occ ss ! v))]) ∧
        occ_fp u (socc q) ⊆ occ_fp s (socc q) ∧ lframe (occ_fp s (socc q)) s u ∧
        length ws' = length (fst (s_occ ss ! v)) ∧ unat (snd ij) ≤ unat (fst ij) ∧
        unat (fst ij) ≤ length (fst (s_occ ss ! v)) ∧
        take (unat (snd ij)) ws' = filter (occ_keep ss) (take (unat (fst ij)) (fst (s_occ ss ! v))) ∧
        drop (unat (fst ij)) ws' = drop (unat (fst ij)) (fst (s_occ ss ! v)))"

lemma co_inv_init:
  "sr.simp_rep s q ss ⟹ co_inv s q ss v (0, 0) s"
  unfolding co_inv_def
  apply (rule exI[of _ "fst (s_occ ss ! v)"], rule exI[of _ id])
  using sr_simp_rep_occ[of s q ss] by simp

text ‹Facts about a state satisfying the invariant.›
lemma co_inv_facts:
  assumes r: "sr.simp_rep s q ss" and inv: "co_inv s q ss v (i, j) u" and vl: "v < length (s_occ ss)"
  defines "e ≡ oref s (socc q) v"
  defines "D ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s e)"
  obtains ws' g where "u = heap_w32_update g s"
    "occ_rep u (socc q) ((s_occ ss)[v := (ws', snd (s_occ ss ! v))])"
    "occ_fp u (socc q) ⊆ occ_fp s (socc q)" "lframe (occ_fp s (socc q)) s u"
    "length ws' = length (fst (s_occ ss ! v))" "unat j ≤ unat i" "unat i ≤ length (fst (s_occ ss ! v))"
    "take (unat j) ws' = filter (occ_keep ss) (take (unat i) (fst (s_occ ss ! v)))"
    "drop (unat i) ws' = drop (unat i) (fst (s_occ ss ! v))"
    "sr.simp_rep u q (ss⦇s_occ := (s_occ ss)[v := (ws', snd (s_occ ss ! v))]⦈)"
    "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
    "heap_MsClause_C u = heap_MsClause_C s"
    "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e)) = length (fst (s_occ ss ! v))"
    "⋀k. k < length (fst (s_occ ss ! v)) ⟹ IS_VALID(32 word) u (D +⇩p int k)"
    "⋀k. k < length (fst (s_occ ss ! v)) ⟹ heap_w32 u (D +⇩p int k) = ws' ! k"
    "length (fst (s_occ ss ! v)) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s e))"
proof -
  obtain ws' g where u: "u = heap_w32_update g s"
    and o: "occ_rep u (socc q) ((s_occ ss)[v := (ws', snd (s_occ ss ! v))])"
    and fp: "occ_fp u (socc q) ⊆ occ_fp s (socc q)" and fr: "lframe (occ_fp s (socc q)) s u"
    and rest: "length ws' = length (fst (s_occ ss ! v))" "unat j ≤ unat i" "unat i ≤ length (fst (s_occ ss ! v))"
    "take (unat j) ws' = filter (occ_keep ss) (take (unat i) (fst (s_occ ss ! v)))"
    "drop (unat i) ws' = drop (unat i) (fst (s_occ ss ! v))"
    using inv unfolding co_inv_def by auto
  have hv: "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
    "heap_MsClause_C u = heap_MsClause_C s"
    by (simp_all add: u heap_MsOccurrenceVec_C_def[abs_def] heap_MsClause_C_def[abs_def])
  have sr: "sr.simp_rep u q (ss⦇s_occ := (s_occ ss)[v := (ws', snd (s_occ ss ! v))]⦈)"
    using simp_rep_occ_step[OF r fr order_refl o fp] u by simp
  have vl': "v < length ((s_occ ss)[v := (ws', snd (s_occ ss ! v))])" using vl by simp
  have eu: "oref u (socc q) v = e" using hv by (simp add: e_def)
  note E = occ_rep_entry[OF o vl', unfolded eu]
  have nth: "(s_occ ss)[v := (ws', snd (s_occ ss ! v))] ! v = (ws', snd (s_occ ss ! v))" using vl by simp
  note E' = E[unfolded nth fst_conv]
  have du: "MsCRefVec_C.data_C (heap_MsCRefVec_C u e) = D" using hv by (simp add: D_def)
  have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e)) = length (fst (s_occ ss ! v))"
    using cref.rep_len[OF E'] rest(1) by simp
  have cp: "length (fst (s_occ ss ! v)) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s e))"
    using cref.rep_cap[OF E'] rest(1) hv by simp
  have cv: "IS_VALID(32 word) u (D +⇩p int k)" if "k < length (fst (s_occ ss ! v))" for k
    using cref.rep_cell_valid[OF E', of k] cp that du hv by simp
  have vv: "heap_w32 u (D +⇩p int k) = ws' ! k" if "k < length (fst (s_occ ss ! v))" for k
    using cref.rep_cell_val[OF E', of k] that rest(1) du by simp
  show ?thesis by (rule that[OF u o fp fr rest sr hv sz cv vv cp])
qed

lemma w32_comp_eq: "u = heap_w32_update g s ⟹ heap_w32_update F u = heap_w32_update (F ∘ g) s"
  by simp

lemma w32_upd_self: "heap_w32_update (λa. a(x := a y)) u = heap_w32_update (λh. h(x := heap_w32 u y)) u"
  by simp

lemma co_step_keep:
  assumes r: "sr.simp_rep s q ss" and inv: "co_inv s q ss v (i, j) u" and vl: "v < length (s_occ ss)"
    and lt: "unat i < length (fst (s_occ ss ! v))" and kp: "occ_keep ss (fst (s_occ ss ! v) ! unat i)"
  defines "D ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) v))"
  shows "IS_VALID(32 word) u (D +⇩p uint j) ∧
         co_inv s q ss v (i + 1, j + 1) (heap_w32_update (λa. a(D +⇩p uint j := a (D +⇩p uint i))) u)"
proof -
  let ?ws = "fst (s_occ ss ! v)" and ?d = "snd (s_occ ss ! v)"
  obtain ws' g where F: "u = heap_w32_update g s"
    "occ_rep u (socc q) ((s_occ ss)[v := (ws', ?d)])"
    "occ_fp u (socc q) ⊆ occ_fp s (socc q)" "lframe (occ_fp s (socc q)) s u"
    "length ws' = length ?ws" "unat j ≤ unat i" "unat i ≤ length ?ws"
    "take (unat j) ws' = filter (occ_keep ss) (take (unat i) ?ws)"
    "drop (unat i) ws' = drop (unat i) ?ws"
    "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
    "⋀k. k < length ?ws ⟹ heap_w32 u (D +⇩p int k) = ws' ! k"
    "length ?ws ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (oref s (socc q) v)))"
    by (rule co_inv_facts[OF r inv vl, folded D_def]) blast
  have vl': "v < length ((s_occ ss)[v := (ws', ?d)])" using vl by simp
  have nth: "(s_occ ss)[v := (ws', ?d)] ! v = (ws', ?d)" using vl by simp
  have jl: "unat j < length ws'" using F(5,6) lt by simp
  have du: "MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u (socc q) v)) = D" using F(10,11) by (simp add: D_def)
  have wi: "ws' ! unat i = ?ws ! unat i"
    using arg_cong[OF F(9), of "λl. l ! 0"] lt F(5) by simp
  have y: "heap_w32 u (D +⇩p int (unat i)) = ?ws ! unat i" using F(12)[OF lt] wi by simp
  note CW = occ_rep_cell_write[OF F(2) vl', of "unat j" "heap_w32 u (D +⇩p int (unat i))", unfolded nth fst_conv snd_conv du]
  let ?t = "heap_w32_update (λa. a(D +⇩p uint j := a (D +⇩p uint i))) u"
  have teq: "?t = heap_w32_update (λh. h(D +⇩p int (unat j) := heap_w32 u (D +⇩p int (unat i)))) u"
    unfolding uint_nat by simp
  have C: "IS_VALID(32 word) u (D +⇩p int (unat j)) ∧
       occ_rep ?t (socc q) (((s_occ ss)[v := (ws', ?d)])[v := (ws'[unat j := ?ws ! unat i], ?d)]) ∧
       occ_fp ?t (socc q) ⊆ occ_fp u (socc q) ∧ lframe (ptr_span (D +⇩p int (unat j))) u ?t ∧
       ptr_span (D +⇩p int (unat j)) ⊆ occ_fp u (socc q)"
    using CW[OF jl] y unfolding teq by simp
  have szb: "length ?ws ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (oref s (socc q) v)))" by (rule F(13))
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt szb])
  have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_suc_64[OF _ szb]) (use F(6) lt in simp)
  show ?thesis
    unfolding co_inv_def fst_conv snd_conv
  proof (intro conjI exI[of _ "ws'[unat j := ?ws ! unat i]"] exI[of _ "(λh. h(D +⇩p int (unat j) := heap_w32 u (D +⇩p int (unat i)))) ∘ g"])
    show "IS_VALID(32 word) u (D +⇩p uint j)" using C unfolding uint_nat by simp
    show "?t = heap_w32_update ((λh. h(D +⇩p int (unat j) := heap_w32 u (D +⇩p int (unat i)))) ∘ g) s"
      unfolding teq F(1) by simp
    show "occ_rep ?t (socc q) ((s_occ ss)[v := (ws'[unat j := ?ws ! unat i], ?d)])" using C by simp
    show "occ_fp ?t (socc q) ⊆ occ_fp s (socc q)" using conjunct1[OF conjunct2[OF conjunct2[OF C]]] F(3) by (rule order_trans)
    show "lframe (occ_fp s (socc q)) s ?t"
      by (rule lframe_mono[OF lframe_trans[OF F(4) conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF C]]]]]])
         (use C F(3) in blast)
    show "length (ws'[unat j := ?ws ! unat i]) = length ?ws" using F(5) by simp
    show "unat (j + 1) ≤ unat (i + 1)" using i1 j1 F(6) by simp
    show "unat (i + 1) ≤ length ?ws" using i1 lt by simp
    show "take (unat (j + 1)) (ws'[unat j := ?ws ! unat i]) = filter (occ_keep ss) (take (unat (i + 1)) ?ws)"
      using i1 j1 F(8) jl kp lt by (simp add: take_Suc_conv_app_nth filter_take_Suc)
    show "drop (unat (i + 1)) (ws'[unat j := ?ws ! unat i]) = drop (unat (i + 1)) ?ws"
    proof -
      have "drop (unat (i + 1)) (ws'[unat j := ?ws ! unat i]) = drop (unat (i + 1)) ws'"
        using i1 F(6) by simp
      also have "… = drop (unat (i + 1)) ?ws" using arg_cong[OF F(9), of "drop 1"] i1 by simp
      finally show ?thesis .
    qed
  qed
qed

lemma co_step_skip:
  assumes r: "sr.simp_rep s q ss" and inv: "co_inv s q ss v (i, j) u" and vl: "v < length (s_occ ss)"
    and lt: "unat i < length (fst (s_occ ss ! v))" and kp: "¬ occ_keep ss (fst (s_occ ss ! v) ! unat i)"
  shows "co_inv s q ss v (i + 1, j) u"
proof -
  let ?ws = "fst (s_occ ss ! v)" and ?d = "snd (s_occ ss ! v)"
  obtain ws' g where F: "u = heap_w32_update g s"
    "occ_rep u (socc q) ((s_occ ss)[v := (ws', ?d)])"
    "occ_fp u (socc q) ⊆ occ_fp s (socc q)" "lframe (occ_fp s (socc q)) s u"
    "length ws' = length ?ws" "unat j ≤ unat i" "unat i ≤ length ?ws"
    "take (unat j) ws' = filter (occ_keep ss) (take (unat i) ?ws)"
    "drop (unat i) ws' = drop (unat i) ?ws"
    "length ?ws ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (oref s (socc q) v)))"
    by (rule co_inv_facts[OF r inv vl]) blast
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt F(10)])
  show ?thesis
    unfolding co_inv_def fst_conv snd_conv
  proof (intro conjI exI[of _ ws'] exI[of _ g])
    show "unat j ≤ unat (i + 1)" using i1 F(6) by simp
    show "unat (i + 1) ≤ length ?ws" using i1 lt by simp
    show "take (unat j) ws' = filter (occ_keep ss) (take (unat (i + 1)) ?ws)"
      using i1 F(8) kp lt by (simp add: filter_take_Suc)
    show "drop (unat (i + 1)) ws' = drop (unat (i + 1)) ?ws" using arg_cong[OF F(9), of "drop 1"] i1 by simp
  qed (use F in simp_all)
qed

lemma co_exit:
  assumes r: "sr.simp_rep s q ss" and inv: "co_inv s q ss v (i, j) u" and vl: "v < length (s_occ ss)"
    and ge: "length (fst (s_occ ss ! v)) ≤ unat i"
  defines "e ≡ oref s (socc q) v" and "c ≡ odata s (socc q) +⇩p int v"
  defines "u1 ≡ heap_MsCRefVec_C_update (λh. h(e := MsCRefVec_C.size_C_update (λ_. j) (h e))) u"
  defines "u2 ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. 0) (heap_MsOccurrence_C u1 c)) u1"
  shows "sr.simp_rep u2 q (clean_occ_eff ss v) ∧ simp_step q s u2 ∧
         heap_MsOccurrenceVec_C u2 (socc q) = heap_MsOccurrenceVec_C s (socc q)"
proof -
  let ?ws = "fst (s_occ ss ! v)" and ?d = "snd (s_occ ss ! v)"
  obtain ws' g where F: "u = heap_w32_update g s"
    "occ_rep u (socc q) ((s_occ ss)[v := (ws', ?d)])"
    "occ_fp u (socc q) ⊆ occ_fp s (socc q)" "lframe (occ_fp s (socc q)) s u"
    "length ws' = length ?ws" "unat j ≤ unat i" "unat i ≤ length ?ws"
    "take (unat j) ws' = filter (occ_keep ss) (take (unat i) ?ws)"
    "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
    by (rule co_inv_facts[OF r inv vl]) blast
  have vl': "v < length ((s_occ ss)[v := (ws', ?d)])" using vl by simp
  have nth: "(s_occ ss)[v := (ws', ?d)] ! v = (ws', ?d)" using vl by simp
  have eu: "oref u (socc q) v = e" using F(10) by (simp add: e_def)
  have ie: "unat i = length ?ws" using ge F(7) by simp
  have tk: "take (unat j) ws' = filter (occ_keep ss) ?ws" using F(8) ie by simp
  note SW = occ_rep_size_write[OF F(2) vl', of "λ_. j", unfolded eu nth fst_conv snd_conv, folded u1_def]
  have S: "occ_rep u1 (socc q) (((s_occ ss)[v := (ws', ?d)])[v := (take (unat j) ws', ?d)]) ∧
           occ_fp u1 (socc q) ⊆ occ_fp u (socc q) ∧ lframe (ptr_span e) u u1 ∧ ptr_span e ⊆ occ_fp u (socc q) ∧
           heap_MsOccurrenceVec_C u1 (socc q) = heap_MsOccurrenceVec_C u (socc q)"
    using SW F(5,6) ie by simp
  have o1: "occ_rep u1 (socc q) ((s_occ ss)[v := (filter (occ_keep ss) ?ws, ?d)])" using S tk by simp
  have vl1: "v < length ((s_occ ss)[v := (filter (occ_keep ss) ?ws, ?d)])" using vl by simp
  have c1: "odata u1 (socc q) +⇩p int v = c" using S F(10) by (simp add: c_def)
  have e1: "oref u1 (socc q) v = e" using S F(10) by (simp add: e_def)
  note DW = occ_rep_dirty_write[OF o1 vl1, of 0, unfolded c1 e1, folded u2_def]
  have hw2: "heap_MsOccurrenceVec_C u2 (socc q) = heap_MsOccurrenceVec_C s (socc q)"
    using DW S F(10) by simp
  have D: "occ_rep u2 (socc q) (s_occ (clean_occ_eff ss v)) ∧ occ_fp u2 (socc q) ⊆ occ_fp u1 (socc q) ∧
           lframe (ptr_span e) u1 u2"
  proof -
    have ec: "PTR(MsCRefVec_C) &(c→[''refs_C'']) = e" by (simp add: c_def e_def)
    show ?thesis using DW vl by (simp add: clean_occ_eff_def ec)
  qed
  have fr: "lframe (occ_fp s (socc q)) s u2"
    by (rule lframe_mono[OF lframe_trans[OF F(4) lframe_trans[OF conjunct1[OF conjunct2[OF conjunct2[OF S]]]
                                                                  conjunct2[OF conjunct2[OF D]]]]])
       (use S F(3) in blast)
  have sd: "ssded q s u2"
  proof -
    have a: "ssded q u u2" by (rule ssdedI) (simp add: u2_def u1_def)
    have b: "ssded q s u" using F(1) by simp
    show ?thesis by (rule ssded_trans[OF b a])
  qed
  have "sr.simp_rep u2 q (ss⦇s_occ := s_occ (clean_occ_eff ss v)⦈) ∧ simp_step q s u2"
    by (rule simp_rep_occ_step[OF r fr order_refl conjunct1[OF D] _ sd]) (use D S F(3) in blast)
  then show ?thesis using hw2 by (simp add: clean_occ_eff_def)
qed


lemma sfailed_simp_rep: "sfailed q ss s t ⟹ sr.simp_rep t q (sfail ss)"
  by (simp add: sfailed_def)

text ‹A failing ‹solver_fail'› after a failure.›
lemma solver_fail'_after_sfailed:
  "sfailed q ss s t ⟹ (⋀u. sfailed q ss s u ⟹ Q (Result 0) u) ⟹ solver_fail' (bp q) ∙ t ⦃Q⦄"
  by (rule solver_fail'_sfailed_vcg[OF sfailed_simp_rep]) (auto intro: sfailed_trans)

lemma simp_occ_range_test:
  assumes r: "sr.simp_rep s q ss" and v: "0 ≤ v" "v < 2^31"
  shows "(MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C s (socc q)) ≤ SCAST(32 signed → 64) (word_of_int v))
         ⟷ length (s_occ ss) ≤ nat v"
  using size_le_scast_s[OF v] simp_rep_occ_len[OF r] by simp

lemma ms_simp_clean_occ'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31" and cr: "cread_ok (sb ss)"
    and pres: "svar_ok ss v ⟹ nat v < length (s_occ ss) ⟹
               ∀x∈set (fst (s_occ ss ! nat v)). x ∈ arefs (ar (sb ss))"
  shows "ms_simp_clean_occ' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss)
           then res = Result 1 ∧ sr.simp_rep t q (clean_occ_eff ss (nat v)) ∧ simp_step q s t ∧
                heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C s (socc q)
           else res = Result 0 ∧ sfailed q ss s t⦄"
proof -
  note fl = simp_rep_failed[OF r]
  show ?thesis
    unfolding ms_simp_clean_occ'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal premises P
      apply (rule solver_fail'_sfailed_vcg[OF r])
      using P simp_occ_range_test[OF r _ vb] by (auto simp: svar_ok_def)
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      show ?thesis
        using occ_cell_valid[OF sr_simp_rep_occ[OF r], of "nat v"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] nl v0 by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      show ?thesis
        using oref_valid[OF sr_simp_rep_occ[OF r], of "nat v"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] nl v0 by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      obtain n where vn: "v = int n" using v0 nonneg_eq_int by blast
      have nl: "n < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] vn by simp
      have ok: "svar_ok ss v ∧ nat v < length (s_occ ss)" using P(1) nl vn by simp
      have rf: "∀x∈set (fst (s_occ ss ! n)). x ∈ arefs (ar (sb ss))" using pres ok vn by simp
      let ?ws = "fst (s_occ ss ! n)"
      show ?thesis
        unfolding vn
        apply (rule runs_to_whileLoop_exn'[where
               I="λr u. (∀ij. r = Result ij ⟶ co_inv s q ss n ij u) ∧ (∀e. r = Exn e ⟶ False)" and
               R="measure (λ(ij, u). length ?ws - unat (fst ij))"])
        subgoal premises P for a u
        proof -
          obtain i j where a: "a = (i, j)" by (cases a)
          have inv: "co_inv s q ss n (i, j) u" using P(1) a by simp
          let ?e = "oref s (socc q) n"
          let ?D = "MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e)"
          obtain ws' g where F: "u = heap_w32_update g s"
            "occ_rep u (socc q) ((s_occ ss)[n := (ws', snd (s_occ ss ! n))])"
            "occ_fp u (socc q) ⊆ occ_fp s (socc q)" "lframe (occ_fp s (socc q)) s u"
            "length ws' = length ?ws" "unat j ≤ unat i" "unat i ≤ length ?ws"
            "take (unat j) ws' = filter (occ_keep ss) (take (unat i) ?ws)"
            "drop (unat i) ws' = drop (unat i) ?ws"
            "sr.simp_rep u q (ss⦇s_occ := (s_occ ss)[n := (ws', snd (s_occ ss ! n))]⦈)"
            "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
            "heap_MsClause_C u = heap_MsClause_C s"
            "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u ?e)) = length ?ws"
            "⋀k. k < length ?ws ⟹ IS_VALID(32 word) u (?D +⇩p int k)"
            "⋀k. k < length ?ws ⟹ heap_w32 u (?D +⇩p int k) = ws' ! k"
            "length ?ws ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s ?e))"
            by (rule co_inv_facts[OF r inv nl]) blast
          have lt: "unat i < length ?ws" using P(2) F(14) by (simp add: a word_less_nat_alt)
          let ?x = "?ws ! unat i"
          have wi: "ws' ! unat i = ?x" using arg_cong[OF F(9), of "λl. l ! 0"] lt F(5) by simp
          have cv: "IS_VALID(32 word) u (?D +⇩p uint i)" unfolding uint_nat by (rule F(15)[OF lt])
          have rd: "heap_w32 u (?D +⇩p uint i) = ?x" unfolding uint_nat using F(16)[OF lt] wi by simp
          have rx: "?x ∈ arefs (ar (sb ss))" using rf lt nth_mem by blast
          have sru: "solver_rep u (bp q) (sb ss)" using sr.simp_rep_base[OF F(10)] by simp
          define c where "c = cpt u (sar (bp q)) (ar (sb ss)) ?x"
          note G = cread_okD[OF cr sru rx, folded c_def]
          have mk: "(mark_C (heap_MsClause_C u c) ≠ 1) = occ_keep ss ?x"
            using G(4) by (simp add: occ_keep_def)
          note K = co_step_keep[OF r inv nl lt] and S = co_step_skip[OF r inv nl lt]
          have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt F(17)])
          have M: "length ?ws - unat (i + 1) < length ?ws - unat i" using i1 lt by simp
          show ?thesis
            unfolding a prod.case
            apply runs_to_vcg
            apply (rule cv)
            apply (rule exI[of _ c], rule conjI)
            subgoal by (simp only: rd base_arena_ptr G(1))
            apply (simp only: G(2) when_def if_False)
            apply runs_to_vcg
            subgoal by (rule G(3))
            subgoal using mk K by simp
            subgoal using mk K by simp
            subgoal by (rule M)
            subgoal using mk S by simp
            subgoal by (rule M)
            done
        qed
        subgoal premises P for a u
        proof -
          obtain i j where a: "a = (i, j)" by (cases a)
          have inv: "co_inv s q ss n (i, j) u" using P(1) a by simp
          obtain ws' g where F:
            "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (oref s (socc q) n))) = length ?ws"
            by (rule co_inv_facts[OF r inv nl]) blast
          have ge: "length ?ws ≤ unat i" using P(2) F by (simp add: a word_less_nat_alt not_less)
          note X = co_exit[OF r inv nl ge]
          have ok': "svar_ok ss (int n)" "nat (int n) < length (s_occ ss)" using ok vn by simp_all
          show ?thesis
            unfolding a
            apply (rule conjI)
            subgoal
              apply (intro allI impI)
              subgoal premises Q for v'
              proof -
                have "v' = (i, j)" using Q by simp
                then show ?thesis
                  apply (simp only: prod.case)
                  apply runs_to_vcg
                  apply (all ‹(use X ok' in blast)?›)
                  using ok' X by simp_all
              qed
              done
            subgoal by simp
            done
        qed
        subgoal by simp
        subgoal by simp
        subgoal using co_inv_init[OF r] by simp
        done
    qed
    subgoal premises P using sr.simp_rep_valid[OF sfailed_simp_rep[OF P(2)]] .
    subgoal premises P
      apply (rule solver_fail'_after_sfailed[OF P(2)])
      using P by simp
    done
qed

text ‹The effect preserves ‹occ_ok› (I5) when the mark test agrees with
  liveness on the list (Simp_Steps.occ_clean).›
lemma clean_occ_eff_occ_ok:
  assumes "occ_ok n (s_occ ss) L Kc P D" "v < n" "∀r∈set (fst (s_occ ss ! v)). occ_keep ss r ⟷ L r"
  shows "occ_ok n (s_occ (clean_occ_eff ss v)) L Kc P D"
  using occ_clean[OF assms] by (simp add: clean_occ_eff_def)

lemma slive_occ_upd[simp]: "slive (ss⦇s_occ := oc⦈) = slive ss"
  by (simp add: slive_def[abs_def])

lemma clean_occ_eff_occ_inv:
  assumes "occ_inv ss" "v < nv (sb ss)" "∀r∈set (fst (s_occ ss ! v)). occ_keep ss r ⟷ slive ss r"
  shows "occ_inv (clean_occ_eff ss v)"
  using clean_occ_eff_occ_ok[OF assms(1)[unfolded occ_inv_def] assms(2,3)]
  by (simp add: occ_inv_def clean_occ_eff_def)

text ‹Under ‹occ_inv› the listed references are present (the reference
  premise of ‹ms_simp_clean_occ'_spec›).›
lemma occ_inv_refs:
  "occ_inv ss ⟹ v < nv (sb ss) ⟹ ∀x∈set (fst (s_occ ss ! v)). x ∈ arefs (ar (sb ss))"
  unfolding occ_inv_def using occ_okD(5) by blast

section ‹‹simp_occ_remove››

definition occ_remove_eff :: "sst ⇒ nat ⇒ 32 word ⇒ sst" where
  "occ_remove_eff ss v x ≡ ss⦇s_occ := (s_occ ss)[v := (remove1 x (fst (s_occ ss ! v)), snd (s_occ ss ! v))]⦈"

subsection ‹List facts›

lemma remove1_first_idx:
  assumes "k < length xs" "xs ! k = x" "∀j<k. xs ! j ≠ x"
  shows "remove1 x xs = take k xs @ drop (Suc k) xs"
proof -
  have xs: "xs = take k xs @ xs ! k # drop (Suc k) xs" using assms(1) by (simp add: id_take_nth_drop)
  have "x ∉ set (take k xs)" using assms(3) by (auto simp: in_set_conv_nth)
  then have "remove1 x xs = take k xs @ remove1 x (xs ! k # drop (Suc k) xs)"
    by (subst xs) (simp add: remove1_append)
  then show ?thesis using assms(2) by simp
qed

text ‹The list after shifting the cells ‹k+1 … j› down by one (cell ‹j› not
  yet overwritten).›
definition osh :: "nat ⇒ nat ⇒ 'a list ⇒ 'a list" where
  "osh k j xs = take k xs @ drop (Suc k) (take (Suc j) xs) @ drop j xs"

lemma osh_len: "k ≤ j ⟹ j < length xs ⟹ length (osh k j xs) = length xs"
  by (simp add: osh_def)

lemma osh_init: "k < length xs ⟹ osh k k xs = xs"
  by (simp add: osh_def)

lemma osh_pre_len: "k ≤ j ⟹ j < length xs ⟹ length (take k xs @ drop (Suc k) (take (Suc j) xs)) = j"
  by simp

lemma osh_nth:
  assumes "k ≤ j" "Suc j < length xs"
  shows "osh k j xs ! Suc j = xs ! Suc j"
proof -
  have dj: "drop j xs = xs ! j # drop (Suc j) xs" using assms by (simp add: Cons_nth_drop_Suc)
  have "osh k j xs ! Suc j = (drop j xs) ! 1"
    unfolding osh_def append_assoc[symmetric]
    using nth_append_length_plus[of "take k xs @ drop (Suc k) (take (Suc j) xs)" "drop j xs" 1]
          osh_pre_len[of k j xs] assms by simp
  also have "… = xs ! Suc j" using assms by simp
  finally show ?thesis .
qed

lemma osh_step:
  assumes "k ≤ j" "Suc j < length xs"
  shows "(osh k j xs)[j := xs ! Suc j] = osh k (Suc j) xs"
proof -
  let ?A = "take k xs @ drop (Suc k) (take (Suc j) xs)"
  have l: "length ?A = j" using assms by simp
  have dj: "drop j xs = xs ! j # drop (Suc j) xs" using assms by (simp add: Cons_nth_drop_Suc)
  have tk: "take (Suc (Suc j)) xs = take (Suc j) xs @ [xs ! Suc j]" using assms by (simp add: take_Suc_conv_app_nth)
  have dr: "drop (Suc k) (take (Suc (Suc j)) xs) = drop (Suc k) (take (Suc j) xs) @ [xs ! Suc j]"
    using assms tk by simp
  have e: "osh k j xs = ?A @ xs ! j # drop (Suc j) xs" unfolding osh_def dj by simp
  have "(osh k j xs)[j := xs ! Suc j] = ?A @ xs ! Suc j # drop (Suc j) xs"
    unfolding e using list_update_length[of ?A "xs ! j" "drop (Suc j) xs" "xs ! Suc j"] l by simp
  also have "… = osh k (Suc j) xs" by (simp add: osh_def dr)
  finally show ?thesis .
qed

lemma osh_exit:
  assumes "k < length xs" "Suc j = length xs" "k ≤ j"
  shows "take j (osh k j xs) = take k xs @ drop (Suc k) xs"
  using assms by (simp add: osh_def)

subsection ‹States that differ in 32-bit cells only›

lemma occ_w32_facts:
  assumes u: "u = heap_w32_update g s" and o: "occ_rep u (socc q) (OC[n := (ws', d)])"
    and nl: "n < length OC" and l: "length ws' = m"
  defines "e ≡ oref s (socc q) n"
  defines "D ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s e)"
  shows "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
    "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e)) = m"
    "⋀k. k < m ⟹ IS_VALID(32 word) u (D +⇩p int k)"
    "⋀k. k < m ⟹ heap_w32 u (D +⇩p int k) = ws' ! k"
    "m ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s e))"
proof -
  show hv: "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsOccurrenceVec_C u = heap_MsOccurrenceVec_C s"
    by (simp_all add: u heap_MsOccurrenceVec_C_def[abs_def])
  have nl': "n < length (OC[n := (ws', d)])" using nl by simp
  have eu: "oref u (socc q) n = e" using hv by (simp add: e_def)
  have nth: "OC[n := (ws', d)] ! n = (ws', d)" using nl by simp
  note E = occ_rep_entry[OF o nl', unfolded eu nth fst_conv]
  have du: "MsCRefVec_C.data_C (heap_MsCRefVec_C u e) = D" using hv by (simp add: D_def)
  show "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e)) = m" using cref.rep_len[OF E] l by simp
  show cp: "m ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s e))" using cref.rep_cap[OF E] l hv by simp
  show "IS_VALID(32 word) u (D +⇩p int k)" if "k < m" for k
    using cref.rep_cell_valid[OF E, of k] cp that du hv by simp
  show "heap_w32 u (D +⇩p int k) = ws' ! k" if "k < m" for k
    using cref.rep_cell_val[OF E, of k] that l du by simp
qed

subsection ‹The search loop›

definition fi_inv :: "lifted_globals ⇒ 32 word list ⇒ 32 word ⇒ 64 word ⇒ 'b::zero ⇒ lifted_globals ⇒ bool" where
  "fi_inv s ws x i b u ⟷ u = s ∧ unat i ≤ length ws ∧ (∀k<unat i. ws ! k ≠ x) ∧
                         (b ≠ 0 ⟷ unat i < length ws ∧ ws ! unat i ≠ x)"

subsection ‹The shift loop›

definition sh_inv :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ nat ⇒ nat ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "sh_inv s q ss n k j u ⟷
     (∃g. u = heap_w32_update g s ∧
        occ_rep u (socc q) ((s_occ ss)[n := (osh k (unat j) (fst (s_occ ss ! n)), snd (s_occ ss ! n))]) ∧
        occ_fp u (socc q) ⊆ occ_fp s (socc q) ∧ lframe (occ_fp s (socc q)) s u ∧
        k ≤ unat j ∧ unat j < length (fst (s_occ ss ! n)))"

lemma sh_inv_init:
  "sr.simp_rep s q ss ⟹ k < length (fst (s_occ ss ! n)) ⟹ unat j = k ⟹ sh_inv s q ss n k j s"
  unfolding sh_inv_def
  apply (rule exI[of _ id])
  using sr_simp_rep_occ[of s q ss] by (simp add: osh_init)

lemma sh_step:
  assumes inv: "sh_inv s q ss n k j u" and nl: "n < length (s_occ ss)"
    and lt: "Suc (unat j) < length (fst (s_occ ss ! n))"
  defines "D ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) n))"
  shows "IS_VALID(32 word) u (D +⇩p uint j) ∧ IS_VALID(32 word) u (D +⇩p uint (j + 1)) ∧
         unat (j + 1) = Suc (unat j) ∧
         sh_inv s q ss n k (j + 1) (heap_w32_update (λa. a(D +⇩p uint j := a (D +⇩p uint (j + 1)))) u)"
proof -
  let ?ws = "fst (s_occ ss ! n)" and ?d = "snd (s_occ ss ! n)"
  obtain g where u: "u = heap_w32_update g s"
    and o: "occ_rep u (socc q) ((s_occ ss)[n := (osh k (unat j) ?ws, ?d)])"
    and fp: "occ_fp u (socc q) ⊆ occ_fp s (socc q)" and fr: "lframe (occ_fp s (socc q)) s u"
    and kj: "k ≤ unat j" "unat j < length ?ws"
    using inv unfolding sh_inv_def by blast
  have l: "length (osh k (unat j) ?ws) = length ?ws" by (rule osh_len[OF kj])
  note W = occ_w32_facts[OF u o nl l, folded D_def]
  have i1: "unat (j + 1) = Suc (unat j)" by (rule unat_suc_64[OF kj(2) W(6)])
  have vl': "n < length ((s_occ ss)[n := (osh k (unat j) ?ws, ?d)])" using nl by simp
  have nth: "(s_occ ss)[n := (osh k (unat j) ?ws, ?d)] ! n = (osh k (unat j) ?ws, ?d)" using nl by simp
  have du: "MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u (socc q) n)) = D" using W(1,2) by (simp add: D_def)
  have y: "heap_w32 u (D +⇩p int (Suc (unat j))) = ?ws ! Suc (unat j)"
    using W(5)[OF lt] osh_nth[OF kj(1) lt] by simp
  have jl: "unat j < length (osh k (unat j) ?ws)" using l kj by simp
  note CW = occ_rep_cell_write[OF o vl', of "unat j" "heap_w32 u (D +⇩p int (Suc (unat j)))", unfolded nth fst_conv snd_conv du]
  let ?t = "heap_w32_update (λa. a(D +⇩p uint j := a (D +⇩p uint (j + 1)))) u"
  have teq: "?t = heap_w32_update (λh. h(D +⇩p int (unat j) := heap_w32 u (D +⇩p int (Suc (unat j))))) u"
    unfolding uint_nat i1 by simp
  have C: "occ_rep ?t (socc q) (((s_occ ss)[n := (osh k (unat j) ?ws, ?d)])[n := (osh k (Suc (unat j)) ?ws, ?d)]) ∧
       occ_fp ?t (socc q) ⊆ occ_fp u (socc q) ∧ lframe (ptr_span (D +⇩p int (unat j))) u ?t ∧
       ptr_span (D +⇩p int (unat j)) ⊆ occ_fp u (socc q)"
    using CW[OF jl] y osh_step[OF kj(1) lt] unfolding teq by simp
  show ?thesis
  proof (intro conjI)
    show "IS_VALID(32 word) u (D +⇩p uint j)" unfolding uint_nat by (rule W(4)[OF kj(2)])
    show "IS_VALID(32 word) u (D +⇩p uint (j + 1))" unfolding uint_nat i1 by (rule W(4)[OF lt])
    show "unat (j + 1) = Suc (unat j)" by (rule i1)
    show "sh_inv s q ss n k (j + 1) ?t"
      unfolding sh_inv_def
    proof (intro exI[of _ "(λh. h(D +⇩p int (unat j) := heap_w32 u (D +⇩p int (Suc (unat j))))) ∘ g"] conjI)
      show "?t = heap_w32_update ((λh. h(D +⇩p int (unat j) := heap_w32 u (D +⇩p int (Suc (unat j))))) ∘ g) s"
        unfolding teq by (rule w32_comp_eq[OF u])
      show "occ_rep ?t (socc q) ((s_occ ss)[n := (osh k (unat (j + 1)) ?ws, ?d)])" using C i1 by simp
      show "occ_fp ?t (socc q) ⊆ occ_fp s (socc q)" using conjunct1[OF conjunct2[OF C]] fp by (rule order_trans)
      show "lframe (occ_fp s (socc q)) s ?t"
        by (rule lframe_mono[OF lframe_trans[OF fr conjunct1[OF conjunct2[OF conjunct2[OF C]]]]])
           (use C fp in blast)
      show "k ≤ unat (j + 1)" using i1 kj by simp
      show "unat (j + 1) < length ?ws" using i1 lt by simp
    qed
  qed
qed

lemma sh_exit:
  assumes r: "sr.simp_rep s q ss" and inv: "sh_inv s q ss n k j u" and nl: "n < length (s_occ ss)"
    and ge: "length (fst (s_occ ss ! n)) ≤ Suc (unat j)"
    and kx: "fst (s_occ ss ! n) ! k = x" "∀i<k. fst (s_occ ss ! n) ! i ≠ x"
  defines "e ≡ oref s (socc q) n"
  defines "t ≡ heap_MsCRefVec_C_update (λa. a(e := MsCRefVec_C.size_C_update (λa. a - 1) (a e))) u"
  shows "sr.simp_rep t q (occ_remove_eff ss n x) ∧ simp_step q s t"
proof -
  let ?ws = "fst (s_occ ss ! n)" and ?d = "snd (s_occ ss ! n)"
  obtain g where u: "u = heap_w32_update g s"
    and o: "occ_rep u (socc q) ((s_occ ss)[n := (osh k (unat j) ?ws, ?d)])"
    and fp: "occ_fp u (socc q) ⊆ occ_fp s (socc q)" and fr: "lframe (occ_fp s (socc q)) s u"
    and kj: "k ≤ unat j" "unat j < length ?ws"
    using inv unfolding sh_inv_def by blast
  have l: "length (osh k (unat j) ?ws) = length ?ws" by (rule osh_len[OF kj])
  note W = occ_w32_facts[OF u o nl l]
  have je: "Suc (unat j) = length ?ws" using ge kj by simp
  have kl: "k < length ?ws" using kj by simp
  have vl': "n < length ((s_occ ss)[n := (osh k (unat j) ?ws, ?d)])" using nl by simp
  have nth: "(s_occ ss)[n := (osh k (unat j) ?ws, ?d)] ! n = (osh k (unat j) ?ws, ?d)" using nl by simp
  have eu: "oref u (socc q) n = e" using W(1,2) by (simp add: e_def)
  have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e) - 1) = unat j"
  proof -
    have h: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e)) = Suc (unat j)" using W(3) je by (simp add: e_def)
    then have nz: "MsCRefVec_C.size_C (heap_MsCRefVec_C u e) ≠ 0" by auto
    show ?thesis by (simp add: unat_minus_one[OF nz] h)
  qed
  note SW = occ_rep_size_write[OF o vl', of "λa. a - 1", unfolded eu nth fst_conv snd_conv, folded t_def]
  have rm: "take (unat j) (osh k (unat j) ?ws) = remove1 x ?ws"
    using osh_exit[OF kl je kj(1)] remove1_first_idx[OF kl kx] by simp
  have k: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u e) - 1) ≤ length (osh k (unat j) ?ws)"
    using sz l kj by simp
  have S: "occ_rep t (socc q) (s_occ (occ_remove_eff ss n x)) ∧ occ_fp t (socc q) ⊆ occ_fp u (socc q) ∧
           lframe (ptr_span e) u t ∧ ptr_span e ⊆ occ_fp u (socc q)"
    using SW[OF k, unfolded sz rm] nl by (simp add: occ_remove_eff_def)
  have fr2: "lframe (occ_fp s (socc q)) s t"
    by (rule lframe_mono[OF lframe_trans[OF fr conjunct1[OF conjunct2[OF conjunct2[OF S]]]]]) (use S fp in blast)
  have sd: "ssded q s t"
  proof -
    have a: "ssded q u t" by (rule ssdedI) (simp add: t_def)
    have b: "ssded q s u" using u by simp
    show ?thesis by (rule ssded_trans[OF b a])
  qed
  have "sr.simp_rep t q (ss⦇s_occ := s_occ (occ_remove_eff ss n x)⦈) ∧ simp_step q s t"
    by (rule simp_rep_occ_step[OF r fr2 order_refl conjunct1[OF S] _ sd])
       (use conjunct1[OF conjunct2[OF S]] fp in ‹rule order_trans›)
  then show ?thesis by (simp add: occ_remove_eff_def)
qed

subsection ‹The specification›

lemma simp_occ_remove'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
  shows "simp_occ_remove' q v x ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss) ∧ x ∈ set (fst (s_occ ss ! nat v))
           then res = Result 1 ∧ sr.simp_rep t q (occ_remove_eff ss (nat v) x) ∧ simp_step q s t
           else res = Result 0 ∧ sfailed q ss s t⦄"
proof -
  have o0: "occ_rep s (socc q) ((s_occ ss)[n := (fst (s_occ ss ! n), snd (s_occ ss ! n))])" for n
    using sr_simp_rep_occ[OF r] by simp
  have s0: "s = heap_w32_update id s" by simp
  note W0 = occ_w32_facts[OF s0 o0 _ refl]
  show ?thesis
    unfolding simp_occ_remove'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg] if_split[split del]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal premises P
      apply (rule solver_fail'_sfailed_vcg[OF r])
      using P simp_occ_range_test[OF r _ vb] by (auto simp: svar_ok_def)
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      show ?thesis
        using occ_cell_valid[OF sr_simp_rep_occ[OF r], of "nat v"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] nl v0 by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      show ?thesis
        using oref_valid[OF sr_simp_rep_occ[OF r], of "nat v"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] nl v0 by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      obtain n where vn: "v = int n" using v0 nonneg_eq_int by blast
      have nl: "n < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] vn by simp
      note W = W0[OF nl]
      have "0 < length (fst (s_occ ss ! n))" using P(3) W(3) vn by (simp add: word_less_nat_alt)
      then show ?thesis using W(4)[of 0] vn by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      obtain n where vn: "v = int n" using v0 nonneg_eq_int by blast
      have nl: "n < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] vn by simp
      note W = W0[OF nl]
      let ?ws = "fst (s_occ ss ! n)"
      let ?e = "oref s (socc q) n"
      let ?D = "MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e)"
      have szl: "(w < MsCRefVec_C.size_C (heap_MsCRefVec_C s ?e)) ⟷ unat w < length ?ws" for w
        using W(3) by (simp add: word_less_nat_alt)
      show ?thesis
        unfolding vn
        apply (rule runs_to_whileLoop_res[where I="λ(i, b) u. fi_inv s ?ws x i b u" and
                                                R="measure (λ((i, b), u). length ?ws - unat i)"])
        subgoal premises B for a u
        proof -
          obtain i b where a: "a = (i, b)" by (cases a)
          have F: "u = s" "unat i ≤ length ?ws" "∀k<unat i. ?ws ! k ≠ x"
                  "b ≠ 0 ⟷ unat i < length ?ws ∧ ?ws ! unat i ≠ x"
            using B(2) by (simp_all add: a fi_inv_def)
          have bn: "b ≠ 0" using B(1) by (simp add: a)
          have lt: "unat i < length ?ws" and ne: "?ws ! unat i ≠ x" using F(4) bn by simp_all
          have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt W(6)])
          have cs: "(i + 1 < MsCRefVec_C.size_C (heap_MsCRefVec_C s ?e)) ⟷ Suc (unat i) < length ?ws"
            using szl[of "i + 1"] i1 by simp
          have u1: "uint (i + 1) = int (Suc (unat i))" by (simp only: uint_nat i1)
          have cv: "Suc (unat i) < length ?ws ⟹ IS_VALID(32 word) s (?D +⇩p uint (i + 1)) ∧
                      heap_w32 s (?D +⇩p uint (i + 1)) = ?ws ! Suc (unat i)"
            unfolding u1 using W(4,5) by blast
          have all: "∀k<Suc (unat i). ?ws ! k ≠ x" using F(3) ne less_Suc_eq by auto
          show ?thesis
            unfolding a prod.case F(1)
            apply runs_to_vcg
            subgoal using cs cv by blast
            subgoal using cs cv i1 all lt by (auto simp: fi_inv_def)
            subgoal using i1 lt by simp
            done
        qed
        subgoal premises E for a u
        proof -
          obtain i b where a: "a = (i, b)" by (cases a)
          have F: "u = s" "unat i ≤ length ?ws" "∀k<unat i. ?ws ! k ≠ x"
                  "b ≠ 0 ⟷ unat i < length ?ws ∧ ?ws ! unat i ≠ x"
            using E(1) by (simp_all add: a fi_inv_def)
          have b0: "b = 0" using E(2) by (simp add: a)
          show ?thesis
          proof (cases "x ∈ set ?ws")
            case False
            have ie: "unat i = length ?ws"
            proof (rule ccontr)
              assume "unat i ≠ length ?ws"
              then have "unat i < length ?ws" using F(2) by simp
              then have "?ws ! unat i = x" using F(4) b0 by simp
              then show False using False ‹unat i < length ?ws› nth_mem by metis
            qed
            have eq: "i = MsCRefVec_C.size_C (heap_MsCRefVec_C s ?e)" using ie W(3) by (simp add: word_unat_eq_iff)
            show ?thesis
              unfolding a prod.case F(1)
              apply (rule runs_to_condition)
              subgoal
                apply (rule solver_fail'_sfailed_vcg[OF r])
                using False by simp
              subgoal using eq by simp
              done
          next
            case True
            have lt: "unat i < length ?ws"
            proof (rule ccontr)
              assume "¬ unat i < length ?ws"
              then have "∀k<length ?ws. ?ws ! k ≠ x" using F(3) by simp
              then show False using True by (metis in_set_conv_nth)
            qed
            have kx: "?ws ! unat i = x" using F(4) b0 lt by simp
            have ne: "i ≠ MsCRefVec_C.size_C (heap_MsCRefVec_C s ?e)" using lt W(3) by auto
            have ok: "svar_ok ss (int n) ∧ nat (int n) < length (s_occ ss) ∧ x ∈ set (fst (s_occ ss ! nat (int n)))"
              using P(1) vn nl True by simp
            show ?thesis
              unfolding a prod.case F(1)
              apply (rule runs_to_condition)
              subgoal using ne by simp
              apply runs_to_vcg
              apply (rule runs_to_whileLoop_res[where I="λj u. sh_inv s q ss n (unat i) j u" and
                                                     R="measure (λ(j, u). length ?ws - unat j)"])
              subgoal premises S for j u
              proof -
                obtain g where u: "u = heap_w32_update g s"
                  and o: "occ_rep u (socc q) ((s_occ ss)[n := (osh (unat i) (unat j) ?ws, snd (s_occ ss ! n))])"
                  and kj: "unat i ≤ unat j" "unat j < length ?ws"
                  using S(3) unfolding sh_inv_def by blast
                have l: "length (osh (unat i) (unat j) ?ws) = length ?ws" by (rule osh_len[OF kj])
                note Wu = occ_w32_facts[OF u o nl l]
                have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_suc_64[OF kj(2) Wu(6)])
                have lt1: "Suc (unat j) < length ?ws"
                  using S(2) Wu(1,3) j1 by (simp add: word_less_nat_alt)
                note St = sh_step[OF S(3) nl lt1]
                show ?thesis
                  apply runs_to_vcg
                  using St kj lt1 by auto
              qed
              subgoal premises S for j u
              proof -
                obtain g where u: "u = heap_w32_update g s"
                  and o: "occ_rep u (socc q) ((s_occ ss)[n := (osh (unat i) (unat j) ?ws, snd (s_occ ss ! n))])"
                  and kj: "unat i ≤ unat j" "unat j < length ?ws"
                  using S(2) unfolding sh_inv_def by blast
                have l: "length (osh (unat i) (unat j) ?ws) = length ?ws" by (rule osh_len[OF kj])
                note Wu = occ_w32_facts[OF u o nl l]
                have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_suc_64[OF kj(2) Wu(6)])
                have ge: "length ?ws ≤ Suc (unat j)"
                  using S(3) Wu(1,3) j1 by (simp add: word_less_nat_alt)
                note X = sh_exit[OF r S(2) nl ge kx, simplified F(3)]
                show ?thesis
                  apply runs_to_vcg
                  using X ok F(3) by auto
              qed
              subgoal by simp
              subgoal by (rule sh_inv_init[OF r lt refl])
              done
          qed
        qed
        subgoal by simp
        subgoal
        proof -
          have h0: "(0 < MsCRefVec_C.size_C (heap_MsCRefVec_C s ?e)) ⟷ 0 < length ?ws" using szl[of 0] by simp
          have v0: "0 < length ?ws ⟹ heap_w32 s ?D = ?ws ! 0" using W(5)[of 0] by simp
          show ?thesis using h0 v0 by (auto simp: fi_inv_def split: if_splits)
        qed
        done
    qed
    subgoal premises P using sr.simp_rep_valid[OF sfailed_simp_rep[OF P(2)]] .
    subgoal premises P
      apply (rule solver_fail'_after_sfailed[OF P(2)])
      using P by simp
    done
qed

text ‹With ‹v› the variable of the strengthening literal ‹l›, the effect is
  the occurrence update of Simp_Steps.occ_strengthen, so ‹occ_ok› is kept.›
lemma occ_remove_eff_occ_ok:
  assumes "occ_ok n (s_occ ss) L Kc P D" "L r" "l ∈ set (Kc r)" "distinct (map lit_var (Kc r))"
    "Kc' r = removeAll l (Kc r)" "∀u. u ≠ r ⟶ Kc' u = Kc u"
  shows "occ_ok n (s_occ (occ_remove_eff ss (lit_var l) r)) L Kc' P D"
  by (rule occ_strengthen[OF assms]) (simp add: occ_remove_eff_def)

section ‹Writing an ‹n_occ› cell (Elim_Heap open item)›

text ‹One cell of an ‹irep› vector (‹++v.data[k]›, ‹--v.data[k]›).›
lemma irep_set_cell:
  fixes y :: "32 word"
  assumes ir: "irep s w xs" and k: "0 ≤ k" "nat k < length xs"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s w) +⇩p k)"
  defines "t ≡ heap_w32_update (λh. h(c := y)) s"
  shows "IS_VALID(32 word) s c ∧ irep t w (xs[nat k := sint y]) ∧ int.fp t w = int.fp s w ∧
         lframe (ptr_span c) s t ∧ ptr_span c ⊆ int.blk s w"
proof -
  note R = irep_rep[OF ir]
  have kk: "k = int (nat k)" using k by simp
  have cap: "nat k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s w))"
    using int.rep_cap[OF R] k by simp
  have cv: "IS_VALID(32 word) s c"
    using int.rep_cell_valid[OF R cap] by (subst c_def, subst kk) simp
  have cs: "ptr_span c ⊆ int.blk s w"
    using int.rep_cell_span[OF cap] by (subst c_def, subst kk) simp
  have nr: "int.rep t w ((map word_of_int xs)[nat k := y]) ∧ int.blk t w = int.blk s w ∧ int.fp t w = int.fp s w"
    apply (rule int.rep_set_cell[OF R])
    using k int.cell_cc_neq[OF R, of _ "nat k"] int.rep_cap[OF R]
    by (auto simp: t_def c_def fun_upd_apply)
  have nr': "int.rep t w (map word_of_int (xs[nat k := sint y]))" using nr by (simp add: map_update)
  have ra: "irange (xs[nat k := sint y])"
    by (rule irange_upd[OF conjunct2[OF ir[unfolded irep_def]]]) (use sint_ge[of y] sint_lt[of y] in simp_all)
  have fr: "lframe (ptr_span c) s t"
    unfolding t_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  show ?thesis using cv nr nr' ra fr cs by (simp add: irep_def)
qed

text ‹Heap level: a write of an ‹n_occ› cell of the comparator context keeps
  ‹ecmp_ok› (the comparator then reads the new counts) and its read
  footprint.›
lemma ecmp_ok_nocc_write:
  fixes y :: "32 word"
  assumes c: "ecmp_ok s h n" and ctx: "ecmp_ctx s h = q" and ir: "irep s (enocc q) nocc"
    and k: "0 ≤ k" "nat k < length nocc"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (enocc q)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "ecmp_ok t h n ∧ ecmp_fp t h = ecmp_fp s h ∧ irep t (enocc q) (nocc[nat k := sint y]) ∧
         heap_fp t h = heap_fp s h ∧ hfields t h = hfields s h"
proof -
  note D = ecmp_okD[OF c, unfolded ctx]
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  obtain nocc' where ir': "irep s (enocc q) nocc'" and ln: "2 * n ≤ length nocc'" and v: "IS_VALID(MsSimpSolver_C) s q"
    and n31: "n < 2^31"
    using D by (auto simp: elim_order_ok_def)
  have l: "length nocc = length nocc'" using irep_len[OF ir] irep_len[OF ir'] by simp
  have hf: "hfields t h = hfields s h" by (simp add: t_def hfields_def)
  have hp: "heap_fp t h = heap_fp s h" by (simp add: t_def heap_fp_def int.blk_def)
  have vt: "IS_VALID(MsSimpSolver_C) t q" using v by (simp add: t_def)
  have ct: "ecmp_ctx t h = q" using hf ctx by (simp add: ecmp_ctx_def)
  have dj: "int.fp t (enocc q) ∩ heap_fp t h = {}" using W D hp ctx by (simp add: ecmp_fp_def)
  have "ecmp_ok t h n"
    by (rule ecmp_okI[OF conjunct1[OF D] _ vt n31 conjunct1[OF conjunct2[OF W]]])
       (use D hf ln l dj in simp_all)
  then show ?thesis using W hp hf ct ctx by (simp add: ecmp_fp_def)
qed

text ‹Simplifier level: ‹solver->n_occ.data[k] = y› keeps ‹simp_rep› (with
  the new count list), is a simplifier step, and re-establishes ‹ecmp_ok›
  for the elimination heap (via Simp_Basic.simp_rep_ecmp_ok).›
lemma siget_nocc_other: "f ≠ SNocc ⟹ siget f (ss⦇s_nocc := xs⦈) = siget f ss"
  by (cases f) simp_all

lemma simp_rep_nocc_write:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (s_nocc ss)"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (enocc q)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "IS_VALID(32 word) s p ∧ sr.simp_rep t q (ss⦇s_nocc := (s_nocc ss)[nat k := sint y]⦈) ∧
         simp_step q s t ∧
         (elim_fn_distinct ⟶ n < 2^31 ⟶ 2 * n ≤ length (s_nocc ss) ⟶ ecmp_ok t (seh q) n)"
proof -
  let ?ss = "ss⦇s_nocc := (s_nocc ss)[nat k := sint y]⦈"
  have ir: "irep s (enocc q) (s_nocc ss)" using sr.simp_rep_ivec[OF r, of SNocc] by simp
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  have fr: "lframe (sr.scfp s q (SV SNocc) ∪ {} ∪ {}) s t"
    using lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF W]]]]] W
    by (simp add: int.fp_def) blast
  have f: "sfresh s (sr.scfp s q (SV SNocc)) {}" by (simp add: sfresh_def)
  have k1: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV SNocc" and X="{}", OF r fr f])
    show "sr.screp t q (SV SNocc) ?ss" using W by simp
    show "sr.scfp t q (SV SNocc) ⊆ sr.scfp s q (SV SNocc) ∪ {}" using W by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SV SNocc" for c' u
      using that by (cases c') (auto simp: siget_nocc_other)
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "simp_step q s t" using comp_simp_step[OF r _ f, of t] fr k1 by simp
  have ec: "ecmp_ok t (seh q) n" if "elim_fn_distinct" "n < 2^31" "2 * n ≤ length (s_nocc ss)"
    using simp_rep_ecmp_ok[OF conjunct1[OF k1] that(1,2)] that(3) by simp
  show ?thesis using W k1 st ec by simp
qed

section ‹The release loop over the occurrence table›

text ‹Separation of the entries of the table.›
lemma occ_ent_sep:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  shows "cref.fp s (oref s w i) ∩ ptr_span w = {}"
    "⋀j. j < length OC ⟹ j ≠ i ⟹ cref.fp s (oref s w i) ∩ ptr_span (oref s w j) = {}"
    "⋀j. j < length OC ⟹ j ≠ i ⟹ cref.fp s (oref s w i) ∩ cref.blk s (oref s w j) = {}"
proof -
  obtain Ls where ls: "occv.rep s w Ls" using occ_rep_occv[OF r] by blast
  let ?cap = "ocap s w"
  let ?cell = "λj. odata s w +⇩p int j"
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?cell j)" by (rule occv.rep_cells[OF ls])
  have bound: "?cap * size_of TYPE(MsOccurrence_C) ≤ addr_card" by (rule occv.rep_bound[OF ls])
  have lc: "length OC ≤ ?cap" by (rule occ_rep_cap[OF r])
  have es: "ptr_span (oref s w j) ⊆ ptr_span (?cell j)" for j by (rule occ_refs_span)
  have wdisj: "cref.blk s (oref s w j) ∩ occv.fp s w = {}" if "j < length OC" for j
    using r that by (simp add: occ_rep_def)
  have edisj: "cref.blk s (oref s w j) ∩ cref.blk s (oref s w k) = {}"
    if "j < length OC" "k < length OC" "j ≠ k" for j k
    using r that by (simp add: occ_rep_def)
  have cb: "ptr_span (oref s w j) ⊆ occv.blk s w" if "j < length OC" for j
    using oref_span_blk[of j s w] that lc by simp
  have wb: "ptr_span w ∩ occv.blk s w = {}" by (rule occv.rep_disj[OF ls])
  have fpw: "occv.fp s w = ptr_span w ∪ occv.blk s w" by (simp add: occv.fp_def)
  show "cref.fp s (oref s w i) ∩ ptr_span w = {}"
    using cb[OF i] wb wdisj[OF i] fpw by (auto simp: cref.fp_def)
  show "cref.fp s (oref s w i) ∩ ptr_span (oref s w j) = {}" if j: "j < length OC" "j ≠ i" for j
  proof -
    have "ptr_span (?cell i) ∩ ptr_span (?cell j) = {}"
      using root_cells_disj[OF cells bound, of i j] i j lc by simp
    then show ?thesis using es[of i] es[of j] cb[OF j(1)] wdisj[OF i] fpw by (auto simp: cref.fp_def)
  qed
  show "cref.fp s (oref s w i) ∩ cref.blk s (oref s w j) = {}" if j: "j < length OC" "j ≠ i" for j
    using cb[OF i] wdisj[OF j(1)] edisj[OF i j(1)] j(2) fpw by (auto simp: cref.fp_def)
qed

text ‹An entry of the table lies in the simplifier-only blocks, away from the
  struct (so freeing it keeps the simplifier scalars).›
lemma simp_rep_oent_sep:
  assumes r: "sr.simp_rep s q ss" and i: "i < length (s_occ ss)"
  shows "cref.fp s (oref s (socc q) i) ∩ ptr_span q = {}"
proof -
  note o = sr_simp_rep_occ[OF r]
  have a: "cref.fp s (oref s (socc q) i) ⊆ occ_fp s (socc q)" by (rule occ_ent_fp[OF o i])
  have b: "cref.fp s (oref s (socc q) i) ∩ ptr_span (socc q) = {}" by (rule occ_ent_sep(1)[OF o i])
  have sp: "sfspan q SOcc = ptr_span (socc q)" by simp
  have "cref.fp s (oref s (socc q) i) ⊆ sr.scblk s q SOcc"
    using a b sp by (auto simp: sr.scblk_def)
  then show ?thesis using sr.simp_rep_SOWN[OF r] by (auto simp: sr.SOWN_def)
qed

definition oclr :: "(32 word list × bool) list ⇒ nat ⇒ (32 word list × bool) list" where
  "oclr OC i = map (λe. ([], snd e)) (take i OC) @ drop i OC"

lemma oclr_len[simp]: "length (oclr OC i) = length OC"
  by (simp add: oclr_def)

lemma oclr_0[simp]: "oclr OC 0 = OC"
  by (simp add: oclr_def)

lemma oclr_all: "length OC ≤ i ⟹ oclr OC i = map (λe. ([], snd e)) OC"
  by (simp add: oclr_def)

lemma oclr_nth: "i < length OC ⟹ oclr OC i ! i = OC ! i"
  by (simp add: oclr_def nth_append)

lemma oclr_Suc: "i < length OC ⟹ (oclr OC i)[i := ([], snd (OC ! i))] = oclr OC (Suc i)"
  by (simp add: oclr_def take_Suc_conv_app_nth list_update_append upd_conv_take_nth_drop
                Cons_nth_drop_Suc)

definition rl_inv :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "rl_inv s q ss i u ⟷
     sr.simp_rep u q (ss⦇s_occ := oclr (s_occ ss) (unat i)⦈) ∧ simp_step q s u ∧
     lframe (occ_fp s (socc q)) s u ∧ occ_fp u (socc q) ⊆ occ_fp s (socc q) ∧
     heap_MsOccurrenceVec_C u (socc q) = heap_MsOccurrenceVec_C s (socc q) ∧
     unat i ≤ length (s_occ ss) ∧
     (∀j<length (s_occ ss). cref.blk u (oref s (socc q) j) =
                              (if j < unat i then {} else cref.blk s (oref s (socc q) j))) ∧
     (∀j<unat i. ∀x∈cref.blk s (oref s (socc q) j). ¬ fst (heap_typing u x))"

lemma rl_inv_init: "sr.simp_rep s q ss ⟹ rl_inv s q ss 0 s"
  by (simp add: rl_inv_def)

lemma rl_step:
  assumes r: "sr.simp_rep s q ss" and inv: "rl_inv s q ss i u" and lt: "unat i < length (s_occ ss)"
  defines "e ≡ oref s (socc q) (unat i)"
  shows "IS_VALID(MsOccurrence_C) u (odata s (socc q) +⇩p uint i) ∧
         (ms_cref_vec_clear' e 1 ∙ u ⦃λ_ t. IS_VALID(MsSimpSolver_C) t q ∧ rl_inv s q ss (i + 1) t ∧
                                          unat (i + 1) = Suc (unat i)⦄)"
proof -
  let ?OC = "s_occ ss" and ?w = "socc q"
  have ru: "sr.simp_rep u q (ss⦇s_occ := oclr ?OC (unat i)⦈)" and st: "simp_step q s u"
    and lf: "lframe (occ_fp s ?w) s u" and ofs: "occ_fp u ?w ⊆ occ_fp s ?w"
    and hw: "heap_MsOccurrenceVec_C u ?w = heap_MsOccurrenceVec_C s ?w" and il: "unat i ≤ length ?OC"
    and bl: "∀j<length ?OC. cref.blk u (oref s ?w j) = (if j < unat i then {} else cref.blk s (oref s ?w j))"
    and fd: "∀j<unat i. ∀x∈cref.blk s (oref s ?w j). ¬ fst (heap_typing u x)"
    using inv by (simp_all add: rl_inv_def)
  have ou: "occ_rep u ?w (oclr ?OC (unat i))" using sr_simp_rep_occ[OF ru] by simp
  have eu: "oref u ?w j = oref s ?w j" for j using hw by simp
  have lt': "unat i < length (oclr ?OC (unat i))" using lt by simp
  have cv: "IS_VALID(MsOccurrence_C) u (odata s ?w +⇩p uint i)"
    using occ_cell_valid[OF ou, of "unat i"] occ_rep_cap[OF ou] lt hw unfolding uint_nat by simp
  have i1: "unat (i + 1) = Suc (unat i)"
  proof -
    have "length ?OC ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C u ?w))"
      using occ_rep_cap[OF ou] by simp
    then show ?thesis by (rule unat_suc_64[OF lt])
  qed
  note CL = ms_cref_vec_clear'_occ[OF ou lt', of 1, unfolded eu, folded e_def]
  note SEP = occ_ent_sep[OF ou lt', unfolded eu, folded e_def]
  have sq: "cref.fp u e ∩ ptr_span q = {}"
    using simp_rep_oent_sep[OF ru, of "unat i"] lt hw by (simp add: e_def)
  have efp: "cref.fp u e ⊆ occ_fp u ?w" using occ_ent_fp[OF ou lt'] hw by (simp add: e_def)
  have tyu: "fst (heap_typing u x)" if "x ∈ cref.fp u e" for x
    using occ_rep_typed[OF ou] efp that by blast
  show ?thesis
  proof (rule conjI[OF cv], rule runs_to_weaken[OF CL])
    fix res t
    assume P: "occ_rep t ?w ((oclr ?OC (unat i))[unat i := ([], snd (oclr ?OC (unat i) ! unat i))]) ∧
               occ_fp t ?w ⊆ occ_fp u ?w ∧ lframe (cref.fp u e) u t ∧
               (if (1::8 word) = 0 then cref.blk t e = cref.blk u e
                else cref.blk t e = {} ∧ (∀x∈cref.blk u e. ¬ fst (heap_typing t x)))"
    have ot: "occ_rep t ?w (oclr ?OC (Suc (unat i)))"
      using P oclr_Suc[OF lt] oclr_nth[OF lt] by simp
    have fr: "lframe (cref.fp u e) u t" and bt: "cref.blk t e = {}"
      and fdt: "∀x∈cref.blk u e. ¬ fst (heap_typing t x)" using P by simp_all
    have sd: "ssded q u t" by (rule lframe_ssded[OF fr]) (use sq in blast)
    have K: "sr.simp_rep t q ((ss⦇s_occ := oclr ?OC (unat i)⦈)⦇s_occ := oclr ?OC (Suc (unat i))⦈) ∧ simp_step q u t"
      by (rule simp_rep_occ_step[OF ru fr efp ot _ sd]) (use P in blast)
    have rt: "sr.simp_rep t q (ss⦇s_occ := oclr ?OC (Suc (unat i))⦈)" using K by simp
    have hwt: "heap_MsOccurrenceVec_C t ?w = heap_MsOccurrenceVec_C s ?w"
      using heap_MsOccurrenceVec_C_lframe[OF fr, of ?w] SEP(1) hw by (simp add: Int_commute)
    have blj: "cref.blk t (oref s ?w j) = cref.blk u (oref s ?w j)" if "j < length ?OC" "j ≠ unat i" for j
    proof -
      have "ptr_span (oref s ?w j) ∩ cref.fp u e = {}" using SEP(2)[of j] that by (simp add: Int_commute)
      then show ?thesis using cref.view_frame[OF fr] by (simp add: cref.blk_def)
    qed
    have bue: "cref.blk u e = cref.blk s e" using bl[rule_format, of "unat i"] lt by (simp add: e_def)
    show "IS_VALID(MsSimpSolver_C) t q ∧ rl_inv s q ss (i + 1) t ∧ unat (i + 1) = Suc (unat i)"
      unfolding rl_inv_def i1
    proof (intro conjI allI impI ballI)
      show "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
      show "sr.simp_rep t q (ss⦇s_occ := oclr ?OC (Suc (unat i))⦈)" by (rule rt)
      show "simp_step q s t" using simp_step_trans[OF st] K by blast
      show "lframe (occ_fp s ?w) s t"
        by (rule lframe_mono[OF lframe_trans[OF lf fr]]) (use efp ofs in blast)
      show "occ_fp t ?w ⊆ occ_fp s ?w" using P ofs by blast
      show "heap_MsOccurrenceVec_C t ?w = heap_MsOccurrenceVec_C s ?w" by (rule hwt)
      show "Suc (unat i) ≤ length ?OC" using lt by simp
      show "Suc (unat i) = Suc (unat i)" by (rule refl)
      show "cref.blk t (oref s ?w j) = (if j < Suc (unat i) then {} else cref.blk s (oref s ?w j))"
        if "j < length ?OC" for j
      proof (cases "j = unat i")
        case True then show ?thesis using bt by (simp add: e_def)
      next
        case False then show ?thesis using blj[OF that False] bl that by auto
      qed
      show "¬ fst (heap_typing t x)" if "j < Suc (unat i)" "x ∈ cref.blk s (oref s ?w j)" for j x
      proof (cases "j = unat i")
        case True then show ?thesis using fdt bue that by (simp add: e_def)
      next
        case False
        then have j: "j < unat i" using that by simp
        have nu: "¬ fst (heap_typing u x)" using fd j that by blast
        then have "x ∉ cref.fp u e" using tyu by blast
        then show ?thesis using lframe_typing_out[OF fr] nu by simp
      qed
    qed
  qed
qed

text ‹The release loop of ‹ms_simp_release› (and of the ‹turn_off› cleanup
  of ‹ms_simp_eliminate›): ‹for (i = 0; i < occurs.size; ++i)
  ms_cref_vec_clear(&occurs[i].refs, true)›.›
lemma occ_release_loop:
  assumes r: "sr.simp_rep s q ss" and oc: "oc = odata s (socc q)"
  shows "whileLoop (λi s. i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s q)))
           (λi. do {
                 guard (λs. IS_VALID(MsOccurrence_C) s (oc +⇩p uint i));
                 ret ← ms_cref_vec_clear' (PTR(MsCRefVec_C) &(oc +⇩p uint i→[''refs_C''])) 1;
                 guard (λs. IS_VALID(MsSimpSolver_C) s q);
                 return (i + 1)
               }) 0
         ∙ s ⦃λres t. ∃i. res = Result i ∧ rl_inv s q ss i t ∧ length (s_occ ss) ≤ unat i⦄"
proof -
  have osz: "(w < MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C u (socc q))) ⟷ unat w < length (s_occ ss)"
    if "rl_inv s q ss i u" for w i u
  proof -
    have "sr.simp_rep u q (ss⦇s_occ := oclr (s_occ ss) (unat i)⦈)" using that by (simp add: rl_inv_def)
    then have "osize u (socc q) = length (s_occ ss)" using simp_rep_occ_len by fastforce
    then show ?thesis by (simp add: word_less_nat_alt)
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I="λi u. rl_inv s q ss i u" and
                                            R="measure (λ(i, u). length (s_occ ss) - unat i)"])
    subgoal by simp
    subgoal by (rule rl_inv_init[OF r])
    subgoal premises P for i u
      using P osz[OF P(2)] by (auto simp: heap_MsSimpSolver_C_occurs not_less)
    subgoal premises P for i u
    proof -
      have lt: "unat i < length (s_occ ss)" using P(1) osz[OF P(2)] by (simp add: heap_MsSimpSolver_C_occurs)
      have e: "PTR(MsCRefVec_C) &(oc +⇩p uint i→[''refs_C'']) = oref s (socc q) (unat i)"
        by (simp add: oc)
      note S = rl_step[OF r P(2) lt]
      show ?thesis
        unfolding e
        apply runs_to_vcg
        subgoal using S oc by simp
        apply (rule runs_to_weaken[OF conjunct2[OF S]])
        subgoal premises Q for res t
          using Q lt
          apply clarsimp
          apply runs_to_vcg
          apply auto
          done
        done
    qed
    done
qed

section ‹‹ms_simp_release››

text ‹Release progress: the components in ‹D› have been released (their
  blocks are untyped), and only their footprints (as of ‹s›) changed.›
definition RI :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ scomp set ⇒ lifted_globals ⇒ bool" where
  "RI s q D u ⟷ lframe (⋃c∈D. sr.scfp s q c) s u ∧
                 (∀c∈D. ∀x∈sr.scblk s q c. ¬ fst (heap_typing u x))"

lemma RI_comp:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q D u" and c: "c ∉ D"
  shows "sr.screp u q c ss ∧ sr.scfp u q c = sr.scfp s q c"
proof -
  have fr: "lframe (⋃c∈D. sr.scfp s q c) s u" using ri by (simp add: RI_def)
  have d: "∀c'∈D. sr.scfp s q c' ∩ sr.scfp s q c = {}"
  proof
    fix c' assume "c' ∈ D"
    then have "c' ≠ c" using c by auto
    then show "sr.scfp s q c' ∩ sr.scfp s q c = {}" by (rule sr.scfp_other_disj[OF r])
  qed
  have "(⋃c∈D. sr.scfp s q c) ∩ sr.scfp s q c = {}" using d by blast
  then show ?thesis by (rule sr.screp_frame[OF sr.simp_rep_screp[OF r] fr])
qed

lemma RI_step:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q D u" and c: "c ∉ D"
    and fr: "lframe (sr.scfp s q c) u t" and fd: "∀x∈sr.scblk s q c. ¬ fst (heap_typing t x)"
  shows "RI s q (insert c D) t"
  unfolding RI_def
proof (intro conjI ballI)
  have f0: "lframe (⋃c∈D. sr.scfp s q c) s u" using ri by (simp add: RI_def)
  show "lframe (⋃c∈insert c D. sr.scfp s q c) s t"
    by (rule lframe_mono[OF lframe_trans[OF f0 fr]]) auto
  fix c' x assume c': "c' ∈ insert c D" and x: "x ∈ sr.scblk s q c'"
  show "¬ fst (heap_typing t x)"
  proof (cases "c' = c")
    case True then show ?thesis using fd x by simp
  next
    case False
    then have cD: "c' ∈ D" using c' by simp
    have nu: "¬ fst (heap_typing u x)" using ri cD x by (simp add: RI_def)
    have "x ∉ sr.scfp s q c"
      using sr.scfp_other_disj[OF r False] x sr.screp_split[OF sr.simp_rep_screp[OF r, of c']]
      by blast
    then show ?thesis using lframe_typing_out[OF fr] nu by simp
  qed
qed

lemma RI_vec_clear:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q D u" and c: "SV f ∉ D"
  shows "ms_vec_clear' (sivp q f) 1 ∙ u ⦃λ_ t. RI s q (insert (SV f) D) t⦄"
proof -
  note C = RI_comp[OF r ri c]
  have rep: "int.rep u (sivp q f) (map word_of_int (siget f ss))" using C by (simp add: irep_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_clear'_spec[OF rep, of 1]])
    fix res t
    assume P: "if (1::8 word) = 0 then int.rep t (sivp q f) [] ∧ int.blk t (sivp q f) = int.blk u (sivp q f) ∧
                  lframe (ptr_span (sivp q f)) u t
               else int.rep t (sivp q f) [] ∧ int.blk t (sivp q f) = {} ∧ lframe (int.fp u (sivp q f)) u t ∧
                  (∀x ∈ int.blk u (sivp q f). ¬ fst (heap_typing t x)) ∧
                  (MsIntVec_C.data_C (heap_MsIntVec_C u (sivp q f)) ≠ NULL ⟶
                     ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C u (sivp q f)))) = None)"
    have fr: "lframe (sr.scfp s q (SV f)) u t" using P C by simp
    have "sr.scblk s q (SV f) ⊆ int.blk u (sivp q f)" using C by (auto simp: sr.scblk_def int.fp_def)
    moreover have "∀x ∈ int.blk u (sivp q f). ¬ fst (heap_typing t x)" using P by simp
    ultimately have fd: "∀x∈sr.scblk s q (SV f). ¬ fst (heap_typing t x)" by blast
    show "RI s q (insert (SV f) D) t" by (rule RI_step[OF r ri c fr fd])
  qed
qed

lemma RI_ecl_clear:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q D u" and c: "SEcl ∉ D"
  shows "ms_cref_vec_clear' (secl q) 1 ∙ u ⦃λ_ t. RI s q (insert SEcl D) t⦄"
proof -
  note C = RI_comp[OF r ri c]
  have rep: "cref.rep u (secl q) (s_ecl ss)" using C by simp
  show ?thesis
  proof (rule runs_to_weaken[OF ms_cref_vec_clear'_spec[OF rep, of 1]])
    fix res t
    assume P: "if (1::8 word) = 0 then cref.rep t (secl q) [] ∧ cref.blk t (secl q) = cref.blk u (secl q) ∧
                  lframe (ptr_span (secl q)) u t
               else cref.rep t (secl q) [] ∧ cref.blk t (secl q) = {} ∧ lframe (cref.fp u (secl q)) u t ∧
                  (∀x ∈ cref.blk u (secl q). ¬ fst (heap_typing t x)) ∧
                  (MsCRefVec_C.data_C (heap_MsCRefVec_C u (secl q)) ≠ NULL ⟶
                     ghost'state_'' t (ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C u (secl q)))) = None)"
    have fr: "lframe (sr.scfp s q SEcl) u t" using P C by simp
    have "sr.scblk s q SEcl ⊆ cref.blk u (secl q)" using C by (auto simp: sr.scblk_def cref.fp_def)
    moreover have "∀x ∈ cref.blk u (secl q). ¬ fst (heap_typing t x)" using P by simp
    ultimately have fd: "∀x∈sr.scblk s q SEcl. ¬ fst (heap_typing t x)" by blast
    show "RI s q (insert SEcl D) t" by (rule RI_step[OF r ri c fr fd])
  qed
qed

lemma RI_queue_release:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q D u" and c: "SQue ∉ D"
  shows "ms_queue_release' (sque q) ∙ u ⦃λ_ t. RI s q (insert SQue D) t⦄"
proof -
  note C = RI_comp[OF r ri c]
  have rep: "queue_rep u (sque q) (s_queue ss)" using C by simp
  show ?thesis
  proof (rule runs_to_weaken[OF ms_queue_release'_spec[OF rep]])
    fix res t
    assume P: "queue_rep t (sque q) [] ∧ queue_fp t (sque q) = ptr_span (sque q) ∧
               lframe (queue_fp u (sque q)) u t ∧ (∀x ∈ cref.blk u (qb (sque q)). ¬ fst (heap_typing t x))"
    have fr: "lframe (sr.scfp s q SQue) u t" using P C by simp
    have "sr.scblk s q SQue ⊆ cref.blk u (qb (sque q))" using C by (auto simp: sr.scblk_def queue_fp_def)
    moreover have "∀x ∈ cref.blk u (qb (sque q)). ¬ fst (heap_typing t x)" using P by simp
    ultimately have fd: "∀x∈sr.scblk s q SQue. ¬ fst (heap_typing t x)" by blast
    show "RI s q (insert SQue D) t" by (rule RI_step[OF r ri c fr fd])
  qed
qed

lemma RI_heap_release:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q D u" and c: "SEh ∉ D"
  shows "ms_heap_release' (seh q) ∙ u ⦃λ_ t. RI s q (insert SEh D) t⦄"
proof -
  note C = RI_comp[OF r ri c]
  have rep: "heap_rep u (seh q) (s_eheap ss, s_eix ss)" using C by simp
  show ?thesis
  proof (rule runs_to_weaken[OF ms_heap_release'_spec[OF rep]])
    fix res t
    assume P: "int.rep t (hh (seh q)) [] ∧ int.rep t (hi (seh q)) [] ∧ heap_fp t (seh q) = ptr_span (seh q) ∧
               IS_VALID(MsHeap_C) t (seh q) ∧ lframe (heap_fp u (seh q)) u t ∧
               (∀x ∈ int.blk u (hh (seh q)) ∪ int.blk u (hi (seh q)). ¬ fst (heap_typing t x))"
    have fr: "lframe (sr.scfp s q SEh) u t" using P C by simp
    have "sr.scblk s q SEh ⊆ int.blk u (hh (seh q)) ∪ int.blk u (hi (seh q))"
      using C by (auto simp: sr.scblk_def heap_fp_def)
    moreover have "∀x ∈ int.blk u (hh (seh q)) ∪ int.blk u (hi (seh q)). ¬ fst (heap_typing t x)" using P by simp
    ultimately have fd: "∀x∈sr.scblk s q SEh. ¬ fst (heap_typing t x)" by blast
    show "RI s q (insert SEh D) t" by (rule RI_step[OF r ri c fr fd])
  qed
qed

lemma RI_occ:
  assumes r: "sr.simp_rep s q ss" and rl: "rl_inv s q ss i t1" and len: "length (s_occ ss) ≤ unat i"
  shows "ms_occurrence_vec_clear' (socc q) 1 ∙ t1 ⦃λ_ t. RI s q {SOcc} t⦄"
proof -
  let ?w = "socc q" and ?OC = "s_occ ss"
  have r1: "sr.simp_rep t1 q (ss⦇s_occ := oclr ?OC (unat i)⦈)" and lf: "lframe (occ_fp s ?w) s t1"
    and hw: "heap_MsOccurrenceVec_C t1 ?w = heap_MsOccurrenceVec_C s ?w"
    and fd: "∀j<unat i. ∀x∈cref.blk s (oref s ?w j). ¬ fst (heap_typing t1 x)"
    using rl by (simp_all add: rl_inv_def)
  have o1: "occ_rep t1 ?w (oclr ?OC (unat i))" using sr_simp_rep_occ[OF r1] by simp
  have ofs: "occv.fp t1 ?w = occv.fp s ?w" by (simp add: occv.fp_def occv.blk_def hw)
  have obs: "occv.blk t1 ?w = occv.blk s ?w" by (simp add: occv.blk_def hw)
  note o0 = sr_simp_rep_occ[OF r]
  have L: "osize s ?w = length ?OC" by (rule occ_rep_len[OF o0])
  have wd: "cref.blk s (oref s ?w j) ∩ occv.fp s ?w = {}" if "j < length ?OC" for j
    using o0 that by (simp add: occ_rep_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_occurrence_vec_clear'_occ[OF o1, of 1]])
    fix res t
    assume P: "occ_rep t ?w [] ∧
      (if (1::8 word) = 0 then lframe (ptr_span ?w) t1 t ∧ occ_fp t ?w = occv.fp t1 ?w
       else lframe (occv.fp t1 ?w) t1 t ∧ occ_fp t ?w = ptr_span ?w ∧
            (∀x ∈ occv.blk t1 ?w. ¬ fst (heap_typing t x)))"
    have fr: "lframe (occv.fp s ?w) t1 t" and fb: "∀x ∈ occv.blk s ?w. ¬ fst (heap_typing t x)"
      using P ofs obs by simp_all
    show "RI s q {SOcc} t"
      unfolding RI_def
    proof (intro conjI ballI)
      show "lframe (⋃c∈{SOcc}. sr.scfp s q c) s t"
        using lframe_mono[OF lframe_trans[OF lf fr], of "occ_fp s ?w"] occ_fp_occv[of s ?w] by simp
      fix c x assume c: "c ∈ {SOcc}" and x: "x ∈ sr.scblk s q c"
      have x': "x ∈ occ_fp s ?w" "x ∉ ptr_span ?w" using c x by (auto simp: sr.scblk_def)
      show "¬ fst (heap_typing t x)"
      proof (cases "x ∈ occv.blk s ?w")
        case True then show ?thesis using fb by blast
      next
        case False
        then obtain j where j: "j < length ?OC" "x ∈ cref.blk s (oref s ?w j)"
          using x' L by (auto simp: occ_fp_def occv.fp_def)
        have ji: "j < unat i" using j(1) len by simp
        have "¬ fst (heap_typing t1 x)" using fd ji j(2) by blast
        moreover have "x ∉ occv.fp s ?w" using wd[OF j(1)] j(2) by blast
        ultimately show ?thesis using lframe_typing_out[OF fr] by simp
      qed
    qed
  qed
qed

lemma all_scomps: "insert SEh (insert SQue (insert (SV SDirty) (insert (SV SNocc) (insert (SV STouched)
          (insert (SV SElim) (insert (SV SFrozen) (insert SEcl {SOcc}))))))) = UNIV"
proof -
  have "c ∈ insert SEh (insert SQue (insert (SV SDirty) (insert (SV SNocc) (insert (SV STouched)
          (insert (SV SElim) (insert (SV SFrozen) (insert SEcl {SOcc})))))))" for c
  proof (cases c)
    case (SV f) then show ?thesis by (cases f) simp_all
  qed simp_all
  then show ?thesis by blast
qed

lemma RI_solver_release:
  assumes r: "sr.simp_rep s q ss" and ri: "RI s q UNIV u"
  shows "ms_solver_release' (bp q) ∙ u ⦃λ_ t. lframe (sr.ssfp s q) s t ∧
                                          (∀x ∈ sr.ssfp s q - ptr_span q. ¬ fst (heap_typing t x))⦄"
proof -
  have f0: "lframe (⋃c. sr.scfp s q c) s u" and fd: "∀c. ∀x∈sr.scblk s q c. ¬ fst (heap_typing u x)"
    using ri by (simp_all add: RI_def)
  have so: "(⋃c. sr.scfp s q c) ⊆ sr.sofp s q" using sr.scfp_sofp[OF r] by blast
  have dj: "(⋃c. sr.scfp s q c) ∩ sfp s (bp q) = {}" using so sr.simp_rep_sofp_sfp[OF r] by blast
  note bf = solver_rep_frame[OF sr.simp_rep_base[OF r] f0 dj]
  have bu: "solver_rep u (bp q) (sb ss)" and sf: "sfp u (bp q) = sfp s (bp q)" using bf by simp_all
  have own: "sr.scblk s q c ∩ sfp s (bp q) = {}" for c using sr.simp_rep_SOWN[OF r] by (simp add: sr.SOWN_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_release'_spec[OF bu]], elim conjE)
    fix res t
    assume fr: "lframe (sfp u (bp q)) u t" and fb: "∀x ∈ sfp u (bp q) - ptr_span (bp q). ¬ fst (heap_typing t x)"
    show "lframe (sr.ssfp s q) s t ∧ (∀x ∈ sr.ssfp s q - ptr_span q. ¬ fst (heap_typing t x))"
    proof (intro conjI ballI)
      show "lframe (sr.ssfp s q) s t"
        by (rule lframe_mono[OF lframe_trans[OF f0 fr]])
           (use so sf sr.sofp_ssfp[of s q] sr.sfp_ssfp[of s q] in blast)
      fix x assume x: "x ∈ sr.ssfp s q - ptr_span q"
      show "¬ fst (heap_typing t x)"
      proof (cases "x ∈ sfp s (bp q)")
        case True
        then show ?thesis using fb sf x bp_span_sub[of q] by blast
      next
        case False
        then obtain c where c: "x ∈ sr.scblk s q c" using x by (auto simp: sr.ssfp_def sr.sofp_def)
        have "¬ fst (heap_typing u x)" using fd c by blast
        then show ?thesis using lframe_typing_out[OF fr] False sf by simp
      qed
    qed
  qed
qed

lemma ms_simp_release'_spec:
  assumes r: "sr.simp_rep s q ss"
  shows "ms_simp_release' q ∙ s ⦃λ_ t. lframe (sr.ssfp s q) s t ∧
                                    (∀x ∈ sr.ssfp s q - ptr_span q. ¬ fst (heap_typing t x))⦄"
  unfolding ms_simp_release'_def
  apply runs_to_vcg
  subgoal by (rule sr.simp_rep_valid[OF r])
  apply (rule runs_to_weaken[OF occ_release_loop[OF r refl]])
  subgoal premises P for res t
  proof -
    obtain i where res: "res = Result i" and rl: "rl_inv s q ss i t" and len: "length (s_occ ss) ≤ unat i"
      using P by blast
    show ?thesis
      unfolding res
      apply simp
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_occ[OF r rl len]])
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_ecl_clear[OF r]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_vec_clear[OF r, where f=SFrozen, simplified]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_vec_clear[OF r, where f=SElim, simplified]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_vec_clear[OF r, where f=STouched, simplified]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_vec_clear[OF r, where f=SNocc, simplified]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_vec_clear[OF r, where f=SDirty, simplified]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_queue_release[OF r]], assumption, simp)
      apply runs_to_vcg
      apply (subst runs_to_res_independent_res[symmetric])
      apply (rule runs_to_weaken[OF RI_heap_release[OF r]], assumption, simp)
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF RI_solver_release[OF r]])
       apply (subst all_scomps[symmetric], assumption)
      apply simp
      done
  qed
  done

section ‹‹ms_simp_smudge››

definition smudge_eff :: "sst ⇒ nat ⇒ sst" where
  "smudge_eff ss v ≡ ss⦇s_occ := (s_occ ss)[v := (fst (s_occ ss ! v), True)],
                       s_dirty_occ := s_dirty_occ ss @ [int v]⦈"

lemma siget_dirty_other: "f ≠ SDirty ⟹ siget f (ss⦇s_dirty_occ := xs⦈) = siget f ss"
  by (cases f) simp_all

text ‹The two writes of the ‹dirty == false› branch: the dirty flag, then
  ‹ms_vec_push(&solver->dirty_occ, var)›.›
lemma smudge_push:
  assumes r: "sr.simp_rep s q ss" and nl: "n < length (s_occ ss)" and n31: "n < 2^31"
  defines "c ≡ odata s (socc q) +⇩p int n"
  defines "u1 ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s c)) s"
  shows "ms_vec_push' (PTR(MsIntVec_C) &(q→[''dirty_occ_C''])) (int n) ∙ u1 ⦃λres t.
           (res = Result 1 ∧ sr.simp_rep t q (smudge_eff ss n) ∧ simp_step q s t) ∨
           (res = Result 0 ∧ t = u1 ∧ simp_step q s u1 ∧
            sr.simp_rep u1 q (ss⦇s_occ := (s_occ ss)[n := (fst (s_occ ss ! n), True)]⦈))⦄"
proof -
  let ?OC = "s_occ ss" and ?w = "socc q"
  let ?ss1 = "ss⦇s_occ := ?OC[n := (fst (?OC ! n), True)]⦈"
  note DW = occ_rep_dirty_write[OF sr_simp_rep_occ[OF r] nl, of 1, folded c_def u1_def]
  have sd1: "ssded q s u1" by (rule ssdedI) (simp add: u1_def)
  have e: "PTR(MsCRefVec_C) &(c→[''refs_C'']) = oref s ?w n" by (simp add: c_def)
  have S1: "sr.simp_rep u1 q ?ss1 ∧ simp_step q s u1"
    by (rule simp_rep_occ_step[OF r _ _ _ _ sd1]) (use DW occ_ent_fp[OF sr_simp_rep_occ[OF r] nl] e in ‹auto simp: cref.fp_def›)
  have r1: "sr.simp_rep u1 q ?ss1" and st1: "simp_step q s u1" using S1 by simp_all
  have vp: "PTR(MsIntVec_C) &(q→[''dirty_occ_C'']) = sivp q SDirty" by simp
  have ir: "irep u1 (sivp q SDirty) (s_dirty_occ ss)" using sr.simp_rep_ivec[OF r1, of SDirty] by simp
  note rep = irep_rep[OF ir]
  have pv: "IS_VALID(MsSimpSolver_C) u1 q" by (rule sr.simp_rep_valid[OF r1])
  have dj: "ptr_span q ∩ int.blk u1 (sivp q SDirty) = {}" by (rule sr.simp_rep_simp_ivec_dj[OF r1])
  show ?thesis
    unfolding vp
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_push'_ssded[OF rep pv dj]
                                                                ms_vec_push'_spec[OF rep]]])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "ssded q u1 t ∧
      ((res = Result 1 ∧ int.rep t (sivp q SDirty) (map word_of_int (s_dirty_occ ss) @ [UCAST(32 signed → 32) (word_of_int (int n))]) ∧
        lframe (int.fp u1 (sivp q SDirty) ∪ int.blk t (sivp q SDirty)) u1 t ∧
        fresh_in u1 (int.fp u1 (sivp q SDirty)) (int.blk t (sivp q SDirty))) ∨
       (res = Result 0 ∧ t = u1))"
    show "(res = Result 1 ∧ sr.simp_rep t q (smudge_eff ss n) ∧ simp_step q s t) ∨
          (res = Result 0 ∧ t = u1 ∧ simp_step q s u1 ∧ sr.simp_rep u1 q ?ss1)"
    proof (cases "res = Result 1")
      case False then show ?thesis using P r1 st1 by auto
    next
      case True
      let ?B = "int.blk t (sivp q SDirty)"
      let ?ss2 = "?ss1⦇s_dirty_occ := s_dirty_occ ss @ [int n]⦈"
      have sd: "ssded q u1 t" and nr: "int.rep t (sivp q SDirty) (map word_of_int (s_dirty_occ ss @ [int n]))"
        and fr0: "lframe (int.fp u1 (sivp q SDirty) ∪ ?B) u1 t"
        and fi: "fresh_in u1 (int.fp u1 (sivp q SDirty)) ?B"
        using P True ucast_s32_wi[of "int n"] by auto
      have ra: "irange (s_dirty_occ ss @ [int n])"
        by (rule irange_append1[OF conjunct2[OF ir[unfolded irep_def]]]) (use n31 in simp_all)
      have fr: "lframe (sr.scfp u1 q (SV SDirty) ∪ ?B ∪ {}) u1 t" using fr0 by simp
      have f: "sfresh u1 (sr.scfp u1 q (SV SDirty)) ?B" using fresh_in_sfresh[OF fi] by simp
      have K: "sr.simp_rep t q ?ss2 ∧ sr.ssfp t q ⊆ sr.ssfp u1 q ∪ ?B"
      proof (rule sr.simp_rep_comp_step[where c="SV SDirty" and X="{}", OF r1 fr f])
        show "sr.screp t q (SV SDirty) ?ss2" using nr ra by (simp add: irep_def)
        show "sr.scfp t q (SV SDirty) ⊆ sr.scfp u1 q (SV SDirty) ∪ ?B" by (auto simp: int.fp_def)
        show "sr.screp u q c' ?ss2 = sr.screp u q c' ?ss1" if "c' ≠ SV SDirty" for c' u
          using that by (cases c') (auto simp: siget_dirty_other)
        show "simp_scalars x ?ss2 = simp_scalars x ?ss1" for x by (simp add: simp_scalars_def)
      qed (use sd in simp_all)
      have st2: "simp_step q u1 t" using comp_simp_step[OF r1 _ f, of t] fr K by simp
      have "?ss2 = smudge_eff ss n" by (simp add: smudge_eff_def)
      then show ?thesis using True K simp_step_trans[OF st1 st2] by simp
    qed
  qed
qed

lemma ms_simp_smudge'_spec:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
  shows "ms_simp_smudge' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss) then
             (if snd (s_occ ss ! nat v) then res = Result 1 ∧ t = s
              else simp_step q s t ∧
                   ((res = Result 1 ∧ sr.simp_rep t q (smudge_eff ss (nat v))) ∨
                    (res = Result 0 ∧ sr.SDead t q ∧
                     sr.simp_rep t q (sfail (ss⦇s_occ := (s_occ ss)[nat v := (fst (s_occ ss ! nat v), True)]⦈)))))
           else res = Result 0 ∧ sfailed q ss s t⦄"
proof -
  show ?thesis
    unfolding ms_simp_smudge'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal premises P
      apply (rule solver_fail'_sfailed_vcg[OF r])
      using P simp_occ_range_test[OF r _ vb] by (auto simp: svar_ok_def)
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      show ?thesis
        using occ_cell_valid[OF sr_simp_rep_occ[OF r], of "nat v"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] nl v0 by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      obtain n where vn: "v = int n" using v0 nonneg_eq_int by blast
      have nl: "n < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] vn by simp
      have n31: "n < 2^31" using vb vn by simp
      have nd: "¬ snd (s_occ ss ! n)" using P(3) occ_rep_dirty[OF sr_simp_rep_occ[OF r] nl] vn by simp
      have ok: "svar_ok ss (int n)" "nat (int n) < length (s_occ ss)" using P(1) nl vn by simp_all
      show ?thesis
        unfolding vn
        apply (rule runs_to_weaken[OF smudge_push[OF r nl n31]])
        subgoal premises Q for res t
          using Q
        proof (elim disjE conjE)
          assume a: "res = Result 1" "sr.simp_rep t q (smudge_eff ss n)" "simp_step q s t"
          show ?thesis
            unfolding a(1)
            apply simp
            apply runs_to_vcg
            using ok nd a by simp_all
        next
          let ?ss1 = "ss⦇s_occ := (s_occ ss)[n := (fst (s_occ ss ! n), True)]⦈"
          assume a: "res = Result 0" "t = heap_MsOccurrence_C_map (odata s (socc q) +⇩p int n)
                  (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n))) s"
            "simp_step q s (heap_MsOccurrence_C_map (odata s (socc q) +⇩p int n)
                  (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n))) s)"
            "sr.simp_rep (heap_MsOccurrence_C_map (odata s (socc q) +⇩p int n)
                  (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n))) s) q ?ss1"
          have r1: "sr.simp_rep t q ?ss1" and st1: "simp_step q s t" using a by simp_all
          show ?thesis
            unfolding a(1)
            apply simp
            apply runs_to_vcg
            apply (rule solver_fail'_sfailed_vcg[OF r1])
            apply runs_to_vcg
            using ok nd st1 by (auto simp: sfailed_def intro: simp_step_trans)
        qed
        done
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      show ?thesis using P(2) simp_occ_range_test[OF r v0 vb] by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      have "snd (s_occ ss ! nat v)" using P(3) occ_rep_dirty[OF sr_simp_rep_occ[OF r] nl] v0 by simp
      then show ?thesis using P(4) by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      show ?thesis using P(2) simp_occ_range_test[OF r v0 vb] by simp
    qed
    subgoal premises P using sr.simp_rep_valid[OF sfailed_simp_rep[OF P(2)]] .
    subgoal premises P
      apply (rule solver_fail'_after_sfailed[OF P(2)])
      using P by simp
    done
qed

text ‹Smudging keeps ‹occ_ok›: the list is marked dirty and queued.›
lemma smudge_occ_ok:
  assumes o: "occ_ok n Oc L Kc P D" and v: "v < n"
  shows "occ_ok n (Oc[v := (fst (Oc ! v), True)]) L Kc P (D @ [int v])"
proof (rule occ_okI)
  note O = occ_okD[OF o]
  have nth: "w < n ⟹ Oc[v := (fst (Oc ! v), True)] ! w = (if w = v then (fst (Oc ! v), True) else Oc ! w)" for w
    using O(1) v by simp
  show "length (Oc[v := (fst (Oc ! v), True)]) = n" using O(1) by simp
  show "r ∈ set (fst (Oc[v := (fst (Oc ! v), True)] ! w))" if "w < n" "L r" "w ∈ lit_var ` set (Kc r)" for w r
    using O(4)[OF that] nth[OF that(1)] by auto
  show "r ∈ P" if "w < n" "r ∈ set (fst (Oc[v := (fst (Oc ! v), True)] ! w))" for w r
    using that nth O(5) by (auto split: if_splits)
  show "w ∈ lit_var ` set (Kc r)" if "w < n" "r ∈ set (fst (Oc[v := (fst (Oc ! v), True)] ! w))" "L r" for w r
    using that nth O(6) by (auto split: if_splits)
  show "snd (Oc[v := (fst (Oc ! v), True)] ! w)" if "w < n" "r ∈ set (fst (Oc[v := (fst (Oc ! v), True)] ! w))" "¬ L r" for w r
    using that nth O(7) by (auto split: if_splits)
  show "distinct (fst (Oc[v := (fst (Oc ! v), True)] ! w))" if "w < n" for w using that nth O(8) by auto
  show "int w ∈ set (D @ [int v])" if "w < n" "snd (Oc[v := (fst (Oc ! v), True)] ! w)" for w
    using that nth O(9) by (auto split: if_splits)
qed (use occ_okD[OF o] in auto)

lemma smudge_eff_occ_ok:
  "occ_ok n (s_occ ss) L Kc P (s_dirty_occ ss) ⟹ v < n ⟹
   occ_ok n (s_occ (smudge_eff ss v)) L Kc P (s_dirty_occ (smudge_eff ss v))"
  by (simp add: smudge_eff_def smudge_occ_ok)

section ‹The ‹turn_off› release loop of ‹ms_simp_eliminate››

text ‹Check (by term comparison) that the occurrence release loop inside
  ‹ms_simp_eliminate'› is the same term as the loop of ‹ms_simp_release'›
  (with ‹occurs› the value read before the loop), so ‹occ_release_loop›
  applies to it unchanged.  The bound variable for ‹occurs› is replaced by a
  free variable before comparing; types are compared too.›
ML ‹
local
  fun has_clear t = exists_Const (fn (n, _) => String.isSuffix "ms_cref_vec_clear'" n) t
  fun loops t =
    let
      fun collect (t as (f $ x)) acc =
            let val acc' = collect f (collect x acc)
            in case strip_comb t of
                 (Const (n, _), args) =>
                   if String.isSuffix "whileLoop" n andalso length args = 3 andalso has_clear t
                   then t :: acc' else acc'
               | _ => acc' end
        | collect (Abs (_, _, b)) acc = collect b acc
        | collect _ acc = acc
    in collect t [] end
  val oc = Free ("oc", @{typ "MsOccurrence_C ptr"})
  fun close lev (Bound i) = if i >= lev then oc else Bound i
    | close lev (Abs (x, T, b)) = Abs (x, T, close (lev + 1) b)
    | close lev (f $ x) = close lev f $ close lev x
    | close _ t = t
  val le = map (close 0) (loops (Thm.prop_of @{thm ms_simp_eliminate'_def}))
  val lr = map (close 0) (loops (Thm.prop_of @{thm ms_simp_release'_def}))
in
  val _ = @{assert} (length le = 1 andalso length lr = 1)
  val _ = @{assert} (hd le aconv hd lr)
end
›

section ‹‹ms_simp_clean_all_occ››

subsection ‹‹solver->dirty_occ.size = 0› through the simplifier struct›

lemma simp_map_dirty_size:
  fixes q :: "MsSimpSolver_C ptr" and g :: "64 word ⇒ 64 word"
  defines "X ≡ λs. dirty_occ_C_update (MsIntVec_C.size_C_update g) (heap_MsSimpSolver_C s q)"
  shows "heap_MsSimpSolver_C_map q (λ_. X s) s =
         heap_MsIntVec_C_update (λh. h(sivp q SDirty := MsIntVec_C.size_C_update g (h (sivp q SDirty))))
           (dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old (X s))) s)"
proof -
  let ?u = "heap_MsIntVec_C_update (λh. h(sivp q SDirty := MsIntVec_C.size_C_update g (h (sivp q SDirty))))
           (dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old (X s))) s)"
  have d: "ptr_span (seh q) ∩ ptr_span (sivp q SDirty) = {}"
    using sfspan_disj[of SEh "SV SDirty" q] by simp
  have n1: "hh (seh q) ≠ sivp q SDirty"
    using d hh_span[of "seh q"] ptr_span_self[of "hh (seh q)"] by auto
  have n2: "hi (seh q) ≠ sivp q SDirty"
    using d hi_span[of "seh q"] ptr_span_self[of "hi (seh q)"] by auto
  have hh: "heap_MsHeap_C ?u (seh q) = heap_MsHeap_C s (seh q)"
    using n1 n2 by (simp add: heap_MsHeap_C_def)
  show ?thesis
    unfolding heap_MsSimpSolver_C_map_def X_def
    using hh[unfolded X_def] n1 n2
    by (simp add: heap_MsHeap_C_def simp_heap_base upd_triv upd_triv_w32 heap_MsSolver_C.write_same heap_MsHeap_C.write_same
                  heap_MsRefQueue_C.write_same heap_MsOccurrenceVec_C.write_same)
qed

lemma simp_rep_dirty_clear:
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_MsSimpSolver_C_map q (λ_. dirty_occ_C_update (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSimpSolver_C s q)) s"
  shows "sr.simp_rep t q (ss⦇s_dirty_occ := []⦈) ∧ simp_step q s t"
proof -
  let ?X = "dirty_occ_C_update (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSimpSolver_C s q)"
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old ?X)) s"
  let ?v = "sivp q SDirty"
  have eq: "t = heap_MsIntVec_C_update (λh. h(?v := MsIntVec_C.size_C_update (λ_. 0) (h ?v))) ?s0"
    unfolding t_def by (rule simp_map_dirty_size)
  have sc0: "simp_scalars (dedicated_heap_MsSimpSolver_C ?s0 q) ss"
  proof -
    have "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) s) q = ?X"
      by (rule heap_MsSimpSolver_C.read_write_same)
    then have "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) s) q) ss =
               simp_scalars ?X ss"
      using simp_scalars_heap by metis
    also have "… = simp_scalars (heap_MsSimpSolver_C s q) ss" by (simp add: simp_scalars_def)
    finally have "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss"
      using sr.simp_rep_scalars_heap[OF r] by (simp add: t_def)
    moreover have "dedicated_heap_MsSimpSolver_C t q = dedicated_heap_MsSimpSolver_C ?s0 q"
      unfolding eq by simp
    ultimately show ?thesis by simp
  qed
  have r0: "sr.simp_rep ?s0 q ss ∧ sr.ssfp ?s0 q = sr.ssfp s q"
    by (rule sr.simp_rep_ded_upd[OF r refl sc0 refl _ refl]) simp
  have st0: "simp_step q s ?s0"
    by (rule simp_stepI[OF lframe_ded_simp0]) (use r0 sr.span_ssfp[of q s] ptr_span_self[of q] in auto)
  have r0': "sr.simp_rep ?s0 q ss" using r0 by simp
  note ir = sr.simp_rep_ivec[OF r0', of SDirty]
  have rep: "int.rep ?s0 ?v (map word_of_int (s_dirty_occ ss))" using irep_rep[OF ir] by simp
  let ?t = "heap_MsIntVec_C_update (λh. h(?v := MsIntVec_C.size_C_update (λ_. 0) (h ?v))) ?s0"
  have nr: "int.rep ?t ?v (take 0 (map word_of_int (s_dirty_occ ss))) ∧ int.blk ?t ?v = int.blk ?s0 ?v ∧
            int.fp ?t ?v = int.fp ?s0 ?v"
    by (rule int.rep_truncate[OF rep]) simp_all
  have fr0: "lframe (ptr_span ?v) ?s0 ?t" by (rule lframe_heap_MsIntVec_C_upd0) simp
  have fr: "lframe (sr.scfp ?s0 q (SV SDirty) ∪ {} ∪ {}) ?s0 ?t"
    by (rule lframe_mono[OF fr0]) (auto simp: int.fp_def)
  have f: "sfresh ?s0 (sr.scfp ?s0 q (SV SDirty)) {}" by (simp add: sfresh_def)
  have K: "sr.simp_rep ?t q (ss⦇s_dirty_occ := []⦈) ∧ sr.ssfp ?t q ⊆ sr.ssfp ?s0 q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV SDirty" and X="{}", OF r0' fr f])
    show "sr.screp ?t q (SV SDirty) (ss⦇s_dirty_occ := []⦈)" using nr by (simp add: irep_def irange_def)
    show "sr.scfp ?t q (SV SDirty) ⊆ sr.scfp ?s0 q (SV SDirty) ∪ {}" using nr by simp
    show "sr.screp u q c' (ss⦇s_dirty_occ := []⦈) = sr.screp u q c' ss" if "c' ≠ SV SDirty" for c' u
      using that by (cases c') (auto simp: siget_dirty_other)
    show "simp_scalars x (ss⦇s_dirty_occ := []⦈) = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q ?s0 ?t" by (rule ssdedI) simp
  qed simp_all
  have st1: "simp_step q ?s0 ?t" using comp_simp_step[OF r0' _ f, of ?t] fr K by simp
  show ?thesis using K simp_step_trans[OF st0 st1] eq by simp
qed

subsection ‹The effect›

definition ca_step :: "sst ⇒ (32 word list × bool) list ⇒ int ⇒ (32 word list × bool) list" where
  "ca_step ss OC v = (if snd (OC ! nat v) then OC[nat v := (filter (occ_keep ss) (fst (OC ! nat v)), False)] else OC)"

definition occ_clean_all_eff :: "sst ⇒ sst" where
  "occ_clean_all_eff ss ≡ ss⦇s_occ := foldl (ca_step ss) (s_occ ss) (s_dirty_occ ss), s_dirty_occ := []⦈"

text ‹What the loop needs: every queued variable is accepted by ‹simp_var› and
  indexes the table, the listed references are present, clause reads work.›
definition ca_ok :: "sst ⇒ bool" where
  "ca_ok ss ⟷ (∀v∈set (s_dirty_occ ss). svar_ok ss v ∧ nat v < length (s_occ ss)) ∧
              (∀n<length (s_occ ss). ∀x∈set (fst (s_occ ss ! n)). x ∈ arefs (ar (sb ss))) ∧
              cread_ok (sb ss)"

lemma ca_step_len[simp]: "length (ca_step ss OC v) = length OC"
  by (simp add: ca_step_def)

lemma ca_fold_len[simp]: "length (foldl (ca_step ss) OC vs) = length OC"
  by (induct vs arbitrary: OC) simp_all

lemma ca_step_sub: "n < length OC ⟹ set (fst (ca_step ss OC v ! n)) ⊆ set (fst (OC ! n))"
  by (cases "n = nat v") (auto simp: ca_step_def nth_list_update)

lemma ca_fold_sub: "n < length OC ⟹ set (fst (foldl (ca_step ss) OC vs ! n)) ⊆ set (fst (OC ! n))"
proof (induct vs arbitrary: OC)
  case (Cons v vs)
  have "set (fst (foldl (ca_step ss) (ca_step ss OC v) vs ! n)) ⊆ set (fst (ca_step ss OC v ! n))"
    using Cons by simp
  then show ?case using ca_step_sub[OF Cons(2), of ss v] by simp
qed simp

lemma ca_fold_take_Suc:
  "k < length vs ⟹ foldl (ca_step ss) OC (take (Suc k) vs) = ca_step ss (foldl (ca_step ss) OC (take k vs)) (vs ! k)"
  by (simp add: take_Suc_conv_app_nth)

lemma occ_keep_upd[simp]: "occ_keep (ss⦇s_occ := oc⦈) = occ_keep ss"
  by (simp add: occ_keep_def[abs_def])

lemma svar_ok_upd[simp]: "svar_ok (ss⦇s_occ := oc⦈) = svar_ok ss"
  by (simp add: svar_ok_def[abs_def])

lemma clean_occ_eff_ca:
  "nat v < length OC ⟹ snd (OC ! nat v) ⟹
   clean_occ_eff (ss⦇s_occ := OC⦈) (nat v) = ss⦇s_occ := ca_step ss OC v⦈"
  by (simp add: clean_occ_eff_def ca_step_def)

definition cai :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "cai s q ss i u ⟷
     sr.simp_rep u q (ss⦇s_occ := foldl (ca_step ss) (s_occ ss) (take (unat i) (s_dirty_occ ss))⦈) ∧
     simp_step q s u ∧ heap_MsOccurrenceVec_C u (socc q) = heap_MsOccurrenceVec_C s (socc q) ∧
     unat i ≤ length (s_dirty_occ ss)"

lemma ca_step_nd: "¬ snd (OC ! nat v) ⟹ ca_step ss OC v = OC"
  by (simp add: ca_step_def)

lemma ms_simp_clean_all_occ'_spec:
  assumes r: "sr.simp_rep s q ss" and ok: "¬ failed (sb ss) ⟹ ca_ok ss"
  shows "ms_simp_clean_all_occ' q ∙ s ⦃λres t.
           if failed (sb ss) then res = Result 0 ∧ t = s
           else res = Result 1 ∧ sr.simp_rep t q (occ_clean_all_eff ss) ∧ simp_step q s t⦄"
proof -
  let ?D = "s_dirty_occ ss" and ?OC = "s_occ ss"
  let ?OK = "λk. foldl (ca_step ss) ?OC (take k ?D)"
  have irD: "irep s (sivp q SDirty) ?D" using sr.simp_rep_ivec[OF r, of SDirty] by simp
  show ?thesis
    unfolding ms_simp_clean_all_occ'_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal using simp_rep_failed[OF r] by simp
    subgoal premises P
    proof -
      have nf: "¬ failed (sb ss)" using P simp_rep_failed[OF r] by simp
      have ca: "ca_ok ss" by (rule ok[OF nf])
      have vD: "svar_ok ss x ∧ nat x < length ?OC" if "x ∈ set ?D" for x using ca that by (simp add: ca_ok_def)
      have rf: "∀n<length ?OC. ∀x∈set (fst (?OC ! n)). x ∈ arefs (ar (sb ss))" using ca by (simp add: ca_ok_def)
      have cr: "cread_ok (sb ss)" using ca by (simp add: ca_ok_def)
      have Dr: "∀x∈set ?D. - (2^31) ≤ x ∧ x < 2^31" using irD by (simp add: irep_def irange_def)
      have capD: "length ?D ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u (sivp q SDirty)))"
        if "sr.simp_rep u q ss'" "s_dirty_occ ss' = ?D" for u ss'
        using int.rep_cap[OF irep_rep[OF sr.simp_rep_ivec[OF that(1), of SDirty]]] that(2) by simp
      show ?thesis
        apply (rule runs_to_whileLoop_exn'[where
               I="λr u. (∀i. r = Result i ⟶ cai s q ss i u) ∧ (∀e. r = Exn e ⟶ False)" and
               R="measure (λ(i, u). length ?D - unat i)"])
        subgoal premises B for i u
        proof -
          have ru: "sr.simp_rep u q (ss⦇s_occ := ?OK (unat i)⦈)" and st: "simp_step q s u"
            and hw: "heap_MsOccurrenceVec_C u (socc q) = heap_MsOccurrenceVec_C s (socc q)"
            using B(1) by (simp_all add: cai_def)
          have lt: "unat i < length ?D"
            using B(2) simp_rep_sivec_len[OF ru, of SDirty] by (simp add: word_less_nat_alt)
          let ?x = "?D ! unat i"
          have xD: "?x ∈ set ?D" using lt by simp
          have sx: "svar_ok ss ?x" and nx: "nat ?x < length ?OC" using vD[OF xD] by simp_all
          have x0: "0 ≤ ?x" using sx by (simp add: svar_ok_def)
          have x31: "?x < 2^31" using Dr xD by simp
          obtain n where xn: "?x = int n" using x0 nonneg_eq_int by blast
          have nl: "n < length ?OC" using nx xn by simp
          note SC = simp_rep_scell[OF ru, of "int (unat i)" SDirty]
          have sc1: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (heap_MsIntVec_C u (sivp q SDirty)) +⇩p uint i))"
            and sc2: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (heap_MsIntVec_C u (sivp q SDirty)) +⇩p uint i))) = ?x"
            using SC lt irange_sint[of ?D "unat i"] irD unfolding uint_nat by (auto simp: irep_def)
          have ou: "occ_rep u (socc q) (?OK (unat i))" using sr_simp_rep_occ[OF ru] by simp
          have rng: "¬ (MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C u (socc q)) ≤ SCAST(32 signed → 64) (word_of_int ?x))"
            using simp_occ_range_test[OF ru x0 x31] nx by simp
          have ocv: "IS_VALID(MsOccurrence_C) u (odata s (socc q) +⇩p ?x)"
            using occ_cell_valid[OF ou, of n] occ_rep_cap[OF ou] nl hw xn by simp
          have dr: "(MsOccurrence_C.dirty_C (heap_MsOccurrence_C u (odata s (socc q) +⇩p ?x)) ≠ 0) =
                    snd (?OK (unat i) ! n)"
            using occ_rep_dirty[OF ou, of n] nl hw xn by simp
          have pres: "∀y∈set (fst (?OK (unat i) ! n)). y ∈ arefs (ar (sb ss))"
            using rf nl ca_fold_sub[of n ?OC ss "take (unat i) ?D"] by auto
          note CS = ms_simp_clean_occ'_spec[OF ru x31, simplified, OF cr]
          have CL: "ms_simp_clean_occ' q ?x ∙ u ⦃λres t. res = Result 1 ∧
                      sr.simp_rep t q (clean_occ_eff (ss⦇s_occ := ?OK (unat i)⦈) n) ∧ simp_step q u t ∧
                      heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C u (socc q)⦄"
            by (rule runs_to_weaken[OF CS]) (use sx nl pres xn in simp_all)
          have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt capD[OF ru]]) simp
          have fold1: "?OK (unat (i + 1)) = ca_step ss (?OK (unat i)) ?x"
            using ca_fold_take_Suc[OF lt] i1 by simp
          have M: "length ?D - unat (i + 1) < length ?D - unat i" using i1 lt by simp
          have dp: "sivp q SDirty = PTR(MsIntVec_C) &(q→[''dirty_occ_C''])" by simp
          let ?c = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (sivp q SDirty)) +⇩p uint i)"
          have sc3: "SCAST(32 → 64) (heap_w32 u ?c) = (word_of_int ?x :: 64 word)"
            using sc2 by (metis Word.of_int_sint)
          have rng': "¬ MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C u (socc q)) ≤ (word_of_int ?x :: 64 word)"
            using rng scast_wi[of ?x] x0 x31 by simp
          have cai_d: "cai s q ss (i + 1) t"
            if "snd (?OK (unat i) ! n)" "sr.simp_rep t q (clean_occ_eff (ss⦇s_occ := ?OK (unat i)⦈) n)"
               "simp_step q u t" "heap_MsOccurrenceVec_C t (socc q) = heap_MsOccurrenceVec_C u (socc q)" for t
          proof -
            have "clean_occ_eff (ss⦇s_occ := ?OK (unat i)⦈) n = ss⦇s_occ := ?OK (unat (i + 1))⦈"
              using clean_occ_eff_ca[of "?x" "?OK (unat i)" ss] that(1) nl xn fold1 by simp
            then show ?thesis using that st hw i1 lt simp_step_trans[OF st that(3)] by (simp add: cai_def)
          qed
          have cai_nd: "cai s q ss (i + 1) u" if "¬ snd (?OK (unat i) ! n)"
          proof -
            have "?OK (unat (i + 1)) = ?OK (unat i)" using fold1 ca_step_nd[of "?OK (unat i)" ?x ss] that xn by simp
            then show ?thesis using ru st hw i1 lt by (simp add: cai_def)
          qed
          show ?thesis
            apply runs_to_vcg
            subgoal using sc1 by simp
            subgoal using sc2 x0 by simp
            subgoal using sc3 rng' by simp
            subgoal using ocv sc2 by simp
            subgoal premises Q
              apply (simp only: sc2[unfolded dp])
              apply (rule runs_to_weaken[OF CL])
              subgoal premises R for res t
                using R
                apply clarsimp
                apply runs_to_vcg
                using Q dr sc2 cai_d M by auto
              done
            subgoal premises Q using Q dr sc2 cai_nd by simp
            subgoal by (rule M)
            done
        qed
        subgoal premises E for i u
        proof -
          have ru: "sr.simp_rep u q (ss⦇s_occ := ?OK (unat i)⦈)" and st: "simp_step q s u"
            and il: "unat i ≤ length ?D"
            using E(1) by (simp_all add: cai_def)
          have ge: "length ?D ≤ unat i"
            using E(2) simp_rep_sivec_len[OF ru, of SDirty] by (simp add: word_less_nat_alt not_less)
          have ok_all: "?OK (unat i) = foldl (ca_step ss) ?OC ?D" using ge by simp
          note CL = simp_rep_dirty_clear[OF ru]
          have eqs: "(ss⦇s_occ := ?OK (unat i)⦈)⦇s_dirty_occ := []⦈ = occ_clean_all_eff ss"
            using ok_all by (simp add: occ_clean_all_eff_def)
          show ?thesis
            apply (rule conjI)
            subgoal
              apply (intro allI impI)
              apply runs_to_vcg
              using CL eqs nf simp_step_trans[OF st] by auto
            subgoal by simp
            done
        qed
        subgoal by simp
        subgoal by simp
        subgoal using r by (simp add: cai_def)
        done
    qed
    done
qed

section ‹The mark test agrees with liveness (premise of the clean corollaries)›

text ‹Under ‹swf› (SW5: a slot has mark 1 iff it is freed or a zombie; no
  slot is relocated; alive = database ∪ dummy ∪ zombies), the C test
  ‹mark != 1› of ‹ms_simp_clean_occ› is exactly ‹slive› for every present
  reference that is neither the dummy unit (‹X›) nor a learnt clause.  The
  current invariants do not exclude ‹X› and learnt references from the
  occurrence lists; that is the conjunct to add (see the report).›
lemma swf_occ_keep_slive:
  assumes w: "swf H R X Z (sb ss)" and r: "r ∈ arefs (ar (sb ss))"
    and nX: "r ∉ X" and nL: "r ∉ set (lrn (sb ss))"
  shows "occ_keep ss r ⟷ slive ss r"
proof -
  let ?cs = "sb ss" let ?A = "ar ?cs"
  note S = swfD(6)[OF w]
  have wf: "arena_wf' ?A" using S by (simp add: SW5_def)
  note ix = aidx_props_w2[OF wf r]
  let ?sl = "a_slots ?A ! aidx ?A r"
  have sl: "?sl ∈ set (a_slots ?A)" using ix(1) by simp
  have all: "∀s∈set (a_slots ?A). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    using S by (simp add: SW5_def)
  have mk: "(s_freed ?sl ∨ r ∈ Z) ⟷ c_mark (cl ?cs r) = 1"
    using all[rule_format, OF sl] ix(2) by (simp add: cl_def aclause_def)
  have nr: "¬ s_reloced ?sl" using S sl by (simp add: SW5_def)
  have al: "alive ?A r ⟷ ¬ s_freed ?sl" using r nr by (simp add: alive_def)
  show ?thesis
  proof
    assume k: "occ_keep ss r"
    then have m: "c_mark (cl ?cs r) ≠ 1" by (simp add: occ_keep_def)
    then have a: "alive ?A r" and nZ: "r ∉ Z" using mk al by auto
    have "r ∈ db_refs (Simp_State.drop_refs R ?cs)" using SW5_alive_cases[OF S a] nX nZ by blast
    then have c: "r ∈ set (cls ?cs)" and nR: "r ∉ R" using nL by (auto simp: Simp_State.db_refs_drop)
    have "c_mark (cl ?cs r) = 0" using SW5_alive_cls[OF S c nR] by simp
    then show "slive ss r" using a c by (simp add: slive_def)
  next
    assume "slive ss r"
    then show "occ_keep ss r" by (simp add: slive_def occ_keep_def)
  qed
qed

lemma clean_occ_eff_occ_inv_swf:
  assumes w: "swf H R X Z (sb ss)" and o: "occ_inv ss" and v: "v < nv (sb ss)"
    and nXL: "∀r∈set (fst (s_occ ss ! v)). r ∉ X ∧ r ∉ set (lrn (sb ss))"
  shows "occ_inv (clean_occ_eff ss v)"
proof (rule clean_occ_eff_occ_inv[OF o v])
  show "∀r∈set (fst (s_occ ss ! v)). occ_keep ss r ⟷ slive ss r"
    using swf_occ_keep_slive[OF w] occ_inv_refs[OF o v] nXL by blast
qed

end
