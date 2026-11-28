(* Layer 3 (continued): C-level specifications of ms_solver_detach_clause,
   ms_solver_locked, ms_solver_satisfied and ms_solver_remove_clause
   (c/minisat_bcp.c) over the AutoCorres2 abstraction.  Success post-states
   represent the pure effects of BCP_Steps.thy (detach_eff, remove_eff) and
   Maintain_Steps.thy (sat_root); failure paths end in Dead. *)
theory BCP3
  imports BCP2 "../theories/Maintain_Steps"
begin

section ‹3.3.5 ‹ms_solver_detach_clause››

subsection ‹Pure effects›

text ‹Strict detachment removes the first watcher of the clause from the
  list of each negated watch literal (in order ‹a›, then ‹b›).›
definition wl_rm :: "nat ⇒ 32 word ⇒ (watcher list × bool) list ⇒ (watcher list × bool) list" where
  "wl_rm x r W = W[x := (wremove r (fst (W ! x)), snd (W ! x))]"

definition det_ctr :: "cst ⇒ 32 word ⇒ counters" where
  "det_ctr cs r =
     (if c_learnt (cl cs r)
      then (ctr cs)⦇learnts_literals := learnts_literals (ctr cs) - of_nat (length (clits cs r))⦈
      else (ctr cs)⦇clauses_literals := clauses_literals (ctr cs) - of_nat (length (clits cs r))⦈)"

definition dstrict_ok :: "cst ⇒ 32 word ⇒ bool" where
  "dstrict_ok cs r ⟷
     (let A = nat (lit_neg (clits cs r ! 0)); B = nat (lit_neg (clits cs r ! 1)) in
      wfind r (fst (cst.wl cs ! A)) < length (fst (cst.wl cs ! A)) ∧
      wfind r (fst (wl_rm A r (cst.wl cs) ! B)) < length (fst (wl_rm A r (cst.wl cs) ! B)))"

definition detach_strict_eff :: "cst ⇒ 32 word ⇒ cst" where
  "detach_strict_eff cs r =
     (let A = nat (lit_neg (clits cs r ! 0)); B = nat (lit_neg (clits cs r ! 1)) in
      cs⦇cst.wl := wl_rm B r (wl_rm A r (cst.wl cs)), ctr := det_ctr cs r⦈)"

lemma detach_eff_alt:
  "detach_eff cs r = (mark_dirty (nat (lit_neg (clits cs r ! 1))) (mark_dirty (nat (lit_neg (clits cs r ! 0))) cs))⦇ctr := det_ctr cs r⦈"
  by (simp add: detach_eff_def det_ctr_def Let_def)

subsection ‹Frames›

lemma sstep_w64_keep:
  assumes st: "sstep s p {} t" and l: "sloc s p X" and q: "ptr_span q ⊆ X"
  shows "heap_w64 t q = heap_w64 s q" "IS_VALID(64 word) t q = IS_VALID(64 word) s q"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ {}) s t" using st by (auto simp: sstep_def)
  have d: "ptr_span q ∩ (sfp s p ∪ B ∪ {}) = {}"
    using b(1) l q by (auto simp: sfresh_def sloc_def)
  show "heap_w64 t q = heap_w64 s q" using b(2) d by (simp add: lframe_def heaps_agree_def)
  show "IS_VALID(64 word) t q = IS_VALID(64 word) s q" by (rule lframe_valid[OF b(2) d])
qed

lemma wfr_trans: "wfr p s t ⟹ wfr p t u ⟹ wfr p s u"
  by (simp add: wfr_def)

lemma wfr_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "wfr p s t"
  unfolding wfr_def
  using heap_MsWatchListVec_C_lframe[OF assms(1)] heap_MsArena_C_lframe[OF assms(1)] assms(2)
        swl_span[of p] sar_span[of p] by blast

text ‹‹ms_vec_reserve(&solver->dirties, mc)› keeps the list-vector and the
  arena structs.›
lemma dirties_reserve:
  assumes rep: "solver_rep s p cs"
  shows "ms_vec_reserve' (ivp p IDirties) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p IDirties))) ∧
      sstep s p {} t ∧ wfr p s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of IDirties]
  let ?v = "ivp p IDirties"
  have fpc: "int.fp s ?v ⊆ fspan p (CI IDirties) ∪ cblk s p (CI IDirties)"
    using cfp_split[of s p "CI IDirties"] by simp
  have cb: "ptr_span p ∩ cblk s p (CI IDirties) = {}" by (rule solver_rep_cblk_span[OF rep])
  have ty: "∀x∈ptr_span p. fst (heap_typing s x)" using ptr_valid_typed[OF solver_rep_valid[OF rep]] by blast
  have fr: "wfr p s t"
    if L: "lframe (int.fp s ?v ∪ int.blk t ?v) s t" and F: "fresh_in s (int.fp s ?v) (int.blk t ?v)" for t
  proof -
    have d0: "X ∩ (int.fp s ?v ∪ int.blk t ?v) = {}"
      if X: "X ⊆ ptr_span p" "X ∩ fspan p (CI IDirties) = {}" for X
    proof -
      have "x ∈ int.fp s ?v" if "x ∈ X" "x ∈ int.blk t ?v" for x
        using F that X ty unfolding fresh_in_def by blast
      then show ?thesis using X fpc cb by blast
    qed
    have d1: "ptr_span (swl p) ∩ (int.fp s ?v ∪ int.blk t ?v) = {}"
      by (rule d0) (use swl_span[of p] fspan_disj[of CWl "CI IDirties" p] in simp_all)
    have d2: "ptr_span (sar p) ∩ (int.fp s ?v ∪ int.blk t ?v) = {}"
      by (rule d0) (use sar_span[of p] fspan_disj[of CAr "CI IDirties" p] in simp_all)
    show ?thesis unfolding wfr_def
      using heap_MsWatchListVec_C_lframe[OF L d1] heap_MsArena_C_lframe[OF L d2] by simp
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI,
             OF ms_vec_reserve'_solver[OF rep, of IDirties] ms_vec_reserve'_spec_sd[OF ir[THEN conjunct1]
                 solver_rep_valid[OF rep] solver_rep_ivec_dj[OF rep]]]])
    using fr by auto
qed

subsection ‹Marking one list dirty›

text ‹‹if (!lists[x].dirty) { lists[x].dirty = true; push x on dirties }›
  with ‹x› read from the out cell ‹q›.›
definition mark_blk where
  "mark_blk p W q ≡ do {
     guard (λs. IS_VALID(64 word) s q);
     guard (λs. IS_VALID(MsWatchList_C) s (W +⇩p uint (heap_w64 s q)));
     condition (λs. MsWatchList_C.dirty_C (heap_MsWatchList_C s (W +⇩p uint (heap_w64 s q))) = 0)
       (do {
          modify (λs. heap_MsWatchList_C_map (W +⇩p uint (heap_w64 s q))
                        (λ_. MsWatchList_C.dirty_C_update (λ_. 1) (heap_MsWatchList_C s (W +⇩p uint (heap_w64 s q)))) s);
          guard (λs. IS_VALID(MsSolver_C) s p);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                   (MsIntVec_C.data_C (dirties_C (heap_MsSolver_C s p)) +⇩p
                    uint (MsIntVec_C.size_C (dirties_C (heap_MsSolver_C s p))))));
          modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word)
                   (MsIntVec_C.data_C (dirties_C (heap_MsSolver_C s p)) +⇩p
                    uint (MsIntVec_C.size_C (dirties_C (heap_MsSolver_C s p)))) := UCAST(64 → 32) (heap_w64 s q))) s);
          modify (λs. heap_MsSolver_C_map p (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1))
                        (heap_MsSolver_C s p)) s)
        })
       skip
   }"

lemma mark_cont:
  "do {
     guard (λs. IS_VALID(64 word) s q);
     guard (λs. IS_VALID(MsWatchList_C) s (W +⇩p uint (heap_w64 s q)));
     condition (λs. MsWatchList_C.dirty_C (heap_MsWatchList_C s (W +⇩p uint (heap_w64 s q))) = 0)
       (do {
          modify (λs. heap_MsWatchList_C_map (W +⇩p uint (heap_w64 s q))
                        (λ_. MsWatchList_C.dirty_C_update (λ_. 1) (heap_MsWatchList_C s (W +⇩p uint (heap_w64 s q)))) s);
          guard (λs. IS_VALID(MsSolver_C) s p);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                   (MsIntVec_C.data_C (dirties_C (heap_MsSolver_C s p)) +⇩p
                    uint (MsIntVec_C.size_C (dirties_C (heap_MsSolver_C s p))))));
          modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word)
                   (MsIntVec_C.data_C (dirties_C (heap_MsSolver_C s p)) +⇩p
                    uint (MsIntVec_C.size_C (dirties_C (heap_MsSolver_C s p)))) := UCAST(64 → 32) (heap_w64 s q))) s);
          modify (λs. heap_MsSolver_C_map p (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1))
                        (heap_MsSolver_C s p)) s)
        })
       skip;
     rest
   } = mark_blk p W q >>= (λ_. rest)"
  by (simp add: mark_blk_def bind_assoc)

definition strict_blk where
  "strict_blk p r W a b ≡ do {
     guard (λs. IS_VALID(MsWatchList_C) s (W +⇩p uint (heap_w64 s a)));
     list ← gets (λs. W +⇩p uint (heap_w64 s a));
     ret'_Bool'1 ← liftE (watch_remove' list r);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return 1)
              (do {
                 guard (λs. IS_VALID(MsWatchList_C) s (W +⇩p uint (heap_w64 s b)));
                 list ← gets (λs. W +⇩p uint (heap_w64 s b));
                 ret'_Bool'2 ← watch_remove' list r;
                 return (if ret'_Bool'2 = 0 then 1 else (0::int))
               }));
     unless (ret = 0) (liftE (solver_fail' p) >>= throw)
   }"

definition lazy_blk where
  "lazy_blk p W a b ≡ do {
     ret ← gets (λs. heap_w64 s a ≠ heap_w64 s b);
     ret ← liftE (do {
              guard (λs. ret ⟶ IS_VALID(MsWatchList_C) s (W +⇩p uint (heap_w64 s b)));
              gets (λs. if ret ∧ MsWatchList_C.dirty_C (heap_MsWatchList_C s (W +⇩p uint (heap_w64 s b))) = 0 then 1 else 0)
            });
     guard (λs. IS_VALID(MsWatchList_C) s (W +⇩p uint (heap_w64 s a)));
     needed ← gets (λs. (if MsWatchList_C.dirty_C (heap_MsWatchList_C s (W +⇩p uint (heap_w64 s a))) = 0 then 1 else 0) +
                        SCAST(32 signed → 64) (word_of_int ret));
     min_capacity ← gets (λs. MsIntVec_C.size_C (dirties_C (heap_MsSolver_C s p)) + needed);
     ret'_Bool'1 ← liftE (ms_vec_reserve' (PTR(MsIntVec_C) &(p→[''dirties_C''])) min_capacity);
     when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
     liftE (do { mark_blk p W a; mark_blk p W b })
   }"

definition ctr_blk where
  "ctr_blk p c ≡ condition (λs. learnt_C (heap_MsClause_C s c) ≠ 0)
     (do {
        guard (λs. IS_VALID(MsSolver_C) s p);
        modify (λs. heap_MsSolver_C_map p (λ_. learnts_literals_C_update
                  (λa. a - MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) (heap_MsSolver_C s p)) s)
      })
     (do {
        guard (λs. IS_VALID(MsSolver_C) s p);
        modify (λs. heap_MsSolver_C_map p (λ_. clauses_literals_C_update
                  (λa. a - MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) (heap_MsSolver_C s p)) s)
      })"

lemmas det_unf = ms_solver_detach_clause'_def[unfolded mark_cont, folded mark_blk_def, folded strict_blk_def lazy_blk_def ctr_blk_def]

lemma wfr_lframe2:
  assumes "lframe A s t" "ptr_span (swl p) ∩ A = {}" "ptr_span (sar p) ∩ A = {}"
  shows "wfr p s t"
  unfolding wfr_def using heap_MsWatchListVec_C_lframe[OF assms(1,2)] heap_MsArena_C_lframe[OF assms(1,3)] by blast

lemma smap_dirties:
  "heap_MsSolver_C_map p (λ_. dirties_C_update g (heap_MsSolver_C u p)) u =
   heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''dirties_C'']) := g (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''dirties_C'']))))) u"
  using solver_map_ivec[of p IDirties g u] by simp

lemma ded_wl_ivec_comm:
  "dedicated_heap_MsWatchList_C_update f (heap_MsIntVec_C_update g s) =
   heap_MsIntVec_C_update g (dedicated_heap_MsWatchList_C_update f s)"
  by (cases s) simp

lemma solver_wl_map_comm:
  "heap_MsSolver_C_map p (λ_. X) (heap_MsWatchList_C_map c (λ_. Y) s) =
   heap_MsWatchList_C_map c (λ_. Y) (heap_MsSolver_C_map p (λ_. X) s)"
  unfolding heap_MsSolver_C_map_def heap_MsWatchList_C_map_def heap_MsHeap_C_map_def
    heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def
  by (cases s) simp

lemma bcp3_wl_map_ivh: "heap_MsIntVec_C (heap_MsWatchList_C_map c f s) = heap_MsIntVec_C s"
  by (simp add: heap_MsWatchList_C_map_def)

lemma mark_blk_spec:
  assumes rep: "solver_rep t p cs" and x: "x < length (cst.wl cs)" and xb: "x < 2147483648"
    and W: "wdata t (swl p) = W" and hq: "heap_w64 t q = of_nat x" and vq: "IS_VALID(64 word) t q"
    and cap: "length (dirties cs) + (if snd (cst.wl cs ! x) then 0 else 1) ≤
              unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p IDirties)))"
  shows "mark_blk p W q ∙ t ⦃λres u. res = Result () ∧ solver_rep u p (mark_dirty x cs) ∧ sstep t p {} u ∧
      wfr p t u ∧ heap_w64 u = heap_w64 t ∧ heap_typing u = heap_typing t ∧
      MsIntVec_C.capacity_C (heap_MsIntVec_C u (ivp p IDirties)) = MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p IDirties))⦄"
proof -
  have lw: "length (cst.wl cs) < 2^64"
    using wl_size_read[OF rep] unat_lt2p[of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C t (swl p))"] by simp
  have uq: "uint (heap_w64 t q) = int x" using hq uint_of_nat_64[of x] x lw by simp
  note R = wl_read[OF rep x, unfolded W]
  show ?thesis
  proof (cases "snd (cst.wl cs ! x)")
    case True
    have md: "mark_dirty x cs = cs" using True by (simp add: mark_dirty_def)
    show ?thesis unfolding mark_blk_def
      apply runs_to_vcg
      using vq R(1,4) True md rep by (simp_all add: uq)
  next
    case False
    define c1 where "c1 = W +⇩p int x"
    define t1 where "t1 = heap_MsWatchList_C_map c1 (λ_. MsWatchList_C.dirty_C_update (λ_. 1) (heap_MsWatchList_C t c1)) t"
    let ?cs1 = "cs⦇cst.wl := (cst.wl cs)[x := (fst (cst.wl cs ! x), True)]⦈"
    note D = solver_rep_wl_dirty_write[OF rep x, of 1, unfolded W, folded c1_def, folded t1_def]
    have R1: "solver_rep t1 p ?cs1" and st1: "sstep t p {} t1" using D by simp_all
    have iv1: "heap_MsIntVec_C t1 = heap_MsIntVec_C t" and w1: "heap_w64 t1 = heap_w64 t"
      and ty1: "heap_typing t1 = heap_typing t"
      by (simp_all add: t1_def heap_MsWatchList_C_map_def)
    have fr1: "wfr p t t1"
    proof -
      have "ptr_span p ∩ watcher.fp t (ent t (swl p) x) = {}" by (rule wl_entry_outside(2)[OF rep x])
      then have "ptr_span p ∩ ptr_span (PTR(MsWatcherVec_C) &(c1→[''entries_C''])) = {}"
        using W by (auto simp: c1_def watcher.fp_def)
      then show ?thesis unfolding t1_def by (rule wfr_lframe[OF lframe_heap_MsWatchList_C_map_ent])
    qed
    note ir1 = solver_rep_ivec_rep[OF R1, of IDirties, THEN conjunct1]
    have rl: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t1 (ivp p IDirties))) = length (dirties cs)"
      using int.rep_len[OF ir1] by simp
    have us: "uint (MsIntVec_C.size_C (heap_MsIntVec_C t1 (ivp p IDirties))) = int (length (dirties cs))"
      using rl unfolding uint_nat by simp
    have lt1: "length (iget IDirties ?cs1) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 (ivp p IDirties)))"
      using cap False iv1 by simp
    define y where "y = (UCAST(64 → 32) (of_nat x :: 64 word) :: 32 word)"
    have ux: "unat (of_nat x :: 64 word) = x" using x lw by (simp add: unat_of_nat_eq)
    have sy: "sint y = int x" using sint_ucast_64_32[of "of_nat x"] ux xb by (simp add: y_def)
    define c2 where "c2 = PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C t1 (ivp p IDirties)) +⇩p int (length (dirties cs)))"
    define t2 where "t2 = heap_w32_update (λh. h(c2 := y)) t1"
    define t3 where "t3 = heap_MsSolver_C_map p (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C t2 p)) t2"
    have fD: "IDirties ≠ IAssigns" by simp
    define c2' where "c2' = PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C t1 (ivp p IDirties)) +⇩p int (length (iget IDirties ?cs1)))"
    define t3' where "t3' = heap_MsSolver_C_map p (λ_. isfld IDirties (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C t2 p)) t2"
    have c2e': "c2' = c2" by (simp add: c2'_def c2_def)
    have t3e': "t3' = t3" by (simp add: t3'_def t3_def)
    note P = solver_rep_ivec_push_cell[OF R1 fD lt1, of y, folded c2'_def, unfolded c2e', folded t2_def t3'_def, unfolded t3e']
    have eqm: "iupd IDirties (λxs. xs @ [sint y]) ?cs1 = mark_dirty x cs" using False sy by (simp add: mark_dirty_def)
    have P1: "IS_VALID(32 word) t1 c2" and R3: "solver_rep t3 p (mark_dirty x cs)" and st3: "sstep t1 p {} t3"
      using P unfolding eqm by (simp_all add: t3_def)
    have hm: "t3 = heap_MsIntVec_C_update (λh. h(ivp p IDirties := MsIntVec_C.size_C_update (λa. a + 1) (heap_MsIntVec_C t2 (ivp p IDirties)))) t2"
      using solver_map_ivec[of p IDirties "MsIntVec_C.size_C_update (λa. a + 1)" t2] by (simp add: t3_def)
    have fr2: "wfr p t1 t2"
    proof -
      have k: "length (dirties cs) < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 (ivp p IDirties)))" using lt1 by simp
      have "ptr_span c2 ⊆ int.blk t1 (ivp p IDirties)"
        using int.rep_cell_span[OF k] by (simp add: c2_def)
      then have "ptr_span p ∩ ptr_span c2 = {}"
        using int_blk_cblk[OF ir1] solver_rep_cblk_span[OF R1, of "CI IDirties"] by blast
      moreover have "lframe (ptr_span c2) t1 t2" unfolding t2_def by (rule lframe_heap_w32_upd0) simp
      ultimately show ?thesis using wfr_lframe by blast
    qed
    have fr3: "wfr p t2 t3"
    proof -
      have L: "lframe (ptr_span (ivp p IDirties)) t2 t3" unfolding hm by (rule lframe_heap_MsIntVec_C_upd0) simp
      show ?thesis
        by (rule wfr_lframe2[OF L]) (use fspan_disj[of CWl "CI IDirties" p] fspan_disj[of CAr "CI IDirties" p] in simp_all)
    qed
    have fin: "solver_rep t3 p (mark_dirty x cs) ∧ sstep t p {} t3 ∧ wfr p t t3 ∧ heap_w64 t3 = heap_w64 t ∧
       heap_typing t3 = heap_typing t ∧
       MsIntVec_C.capacity_C (heap_MsIntVec_C t3 (ivp p IDirties)) = MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p IDirties))"
      using R3 sstep_trans[OF st1 st3] wfr_trans[OF fr1 wfr_trans[OF fr2 fr3]] w1 ty1 iv1
      by (simp add: hm t2_def)
    have t1e: "heap_MsWatchList_C_map (W +⇩p int x) (λ_. MsWatchList_C.dirty_C_update (λ_. 1) (heap_MsWatchList_C t (W +⇩p int x))) t = t1"
      by (simp add: t1_def c1_def)
    have t3e: "heap_MsSolver_C_map p (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1))
                 (heap_MsSolver_C (heap_w32_update (λh. h(c2 := y)) t1) p)) (heap_w32_update (λh. h(c2 := y)) t1) = t3"
      by (simp add: t3_def t2_def)
    have c2e: "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t1 (ivp p IDirties)) +⇩p
                 int (length (dirties cs))) = c2" by (simp add: c2_def)
    have ye: "UCAST(64 → 32) (of_nat x :: 64 word) = y" by (simp add: y_def)
    have P1': "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word)
          (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''dirties_C'']))) +⇩p int (length (dirties cs))))"
      using P1 ty1 iv1 by (simp add: c2_def)
    have ste: "heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word)
          (MsIntVec_C.data_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''dirties_C'']))) +⇩p
           uint (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''dirties_C'']))))) := UCAST(64 → 32) (heap_w64 t q)))
         (heap_MsWatchList_C_map (W +⇩p uint (heap_w64 t q))
           (λ_. MsWatchList_C.dirty_C_update (λ_. 1) (heap_MsWatchList_C t (W +⇩p uint (heap_w64 t q))))
           (heap_MsSolver_C_map p (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C t p)) t))
        = t3"
      using us[unfolded iv1] uq[unfolded hq]
      by (simp add: smap_dirties t3_def t2_def t1_def c1_def c2_def heap_MsWatchList_C_map_def uq hq ye ded_wl_ivec_comm)
    have ste2: "heap_MsIntVec_C (heap_MsSolver_C_map p (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C t p)) t) (PTR(MsIntVec_C) &(p→[''dirties_C'']))
       = MsIntVec_C.size_C_update (λa. a + 1) (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''dirties_C''])))"
      using solver_map_ivec[of p IDirties "MsIntVec_C.size_C_update (λa. a + 1)" t] by simp
    have cap: "MsIntVec_C.capacity_C (heap_MsIntVec_C (heap_MsSolver_C_map p
          (λ_. dirties_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsSolver_C t p))
          (heap_MsWatchList_C_map (W +⇩p int x)
            (λ_. MsWatchList_C.dirty_C_update (λ_. 1) (heap_MsWatchList_C t (W +⇩p int x))) t))
          (PTR(MsIntVec_C) &(p→[''dirties_C'']))) =
        MsIntVec_C.capacity_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''dirties_C''])))"
      by (simp only: solver_wl_map_comm bcp3_wl_map_ivh ste2) simp
    show ?thesis unfolding mark_blk_def
      apply runs_to_vcg
      apply (simp_all only: solver_wl_map_comm ste ste2)
      using vq R(1,4) False solver_rep_valid[OF rep] P1' fin us iv1 cap
      by (simp_all add: uq)
  qed
qed


subsection ‹The literal counters›

lemma ctr_blk_spec:
  assumes rep: "solver_rep u p cs" and wf: "arena_wf (ar cs)" and r: "r ∈ arefs (ar cs)"
    and c: "c = cpt u (sar p) (ar cs) r"
  shows "IS_VALID(MsClause_C) u c"
    "ctr_blk p c ∙ u ⦃λres v. res = Result () ∧ solver_rep v p (cs⦇ctr := det_ctr cs r⦈) ∧ sstep u p {} v⦄"
proof -
  note C = clause_ptr[OF rep wf r, folded c]
  show "IS_VALID(MsClause_C) u c" by (rule C(3))
  have lr: "(learnt_C (heap_MsClause_C u c) ≠ 0) = c_learnt (cl cs r)" by (rule clause_fields_read(1)[OF C(1)])
  define n where "n = MsIntVec_C.size_C (literals_C (heap_MsClause_C u c))"
  have "unat n = length (clits cs r)" using clause_cells(1)[OF C(1)] by (simp add: n_def clits_def)
  then have nn: "n = of_nat (length (clits cs r))" by (metis word_unat.Rep_inverse)
  note WL = solver_rep_learnts_literals_write[OF rep, of "λa. a - n" "{}"]
  note WC = solver_rep_clauses_literals_write[OF rep, of "λa. a - n" "{}"]
  show "ctr_blk p c ∙ u ⦃λres v. res = Result () ∧ solver_rep v p (cs⦇ctr := det_ctr cs r⦈) ∧ sstep u p {} v⦄"
    unfolding ctr_blk_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] WL WC lr by (simp_all add: det_ctr_def nn[symmetric] n_def)
qed

subsection ‹The strict branch›

lemma wl_rm_len[simp]: "length (wl_rm x r W) = length W"
  by (simp add: wl_rm_def)

lemma strict_blk_spec:
  assumes rep: "solver_rep s p cs" and A: "A < length (cst.wl cs)" and B: "B < length (cst.wl cs)"
    and W: "wdata s (swl p) = W" and ha: "heap_w64 s a = of_nat A" and hb: "heap_w64 s b = of_nat B"
    and va: "IS_VALID(64 word) s a" and vb: "IS_VALID(64 word) s b" and lb: "sloc s p (ptr_span b)"
  shows "strict_blk p r W a b ∙ s ⦃λres u. sstep s p {} u ∧
     (if wfind r (fst (cst.wl cs ! A)) < length (fst (cst.wl cs ! A)) ∧
         wfind r (fst (wl_rm A r (cst.wl cs) ! B)) < length (fst (wl_rm A r (cst.wl cs) ! B))
      then res = Result () ∧ wfr p s u ∧ solver_rep u p (cs⦇cst.wl := wl_rm B r (wl_rm A r (cst.wl cs))⦈)
      else res = Exn 0 ∧ Dead u p)⦄"
proof -
  have lw: "length (cst.wl cs) < 2^64"
    using wl_size_read[OF rep] unat_lt2p[of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p))"] by simp
  have uA: "uint (heap_w64 s a) = int A" using ha uint_of_nat_64[of A] A lw by simp
  note RA = wl_read[OF rep A, unfolded W]
  note WR1 = watch_remove'_spec_wfr[OF rep A, unfolded W, of r]
  have fl: "solver_fail' p ∙ u ⦃λr v. r = Result 0 ∧ Dead v p ∧ sstep u p {} v⦄" if "solver_rep u p c" for u c
    by (rule runs_to_weaken[OF solver_fail'_solver[OF that, of "{}"]]) simp
  have wle: "wfind r ws ≠ length ws ⟷ wfind r ws < length ws" for ws using wfind_le[of r ws] by linarith
  show ?thesis
  proof (cases "wfind r (fst (cst.wl cs ! A)) = length (fst (cst.wl cs ! A))")
    case True
    have WR1': "watch_remove' (W +⇩p int A) r ∙ s ⦃λres t. res = Result 0 ∧ t = s⦄"
      by (rule runs_to_weaken[OF WR1]) (use True in simp)
    show ?thesis unfolding strict_blk_def
      supply runs_to_weaken[OF WR1', runs_to_vcg] runs_to_weaken[OF fl[OF rep], runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all add: uA RA(1))
      apply (rule runs_to_weaken[OF WR1'])
      apply clarsimp
      apply runs_to_vcg
      using True by simp_all
  next
    case False
    let ?cs1 = "cs⦇cst.wl := wl_rm A r (cst.wl cs)⦈"
    have WR1': "watch_remove' (W +⇩p int A) r ∙ s ⦃λres t. res = Result 1 ∧ sstep s p {} t ∧ wfr p s t ∧ solver_rep t p ?cs1⦄"
      by (rule runs_to_weaken[OF WR1]) (use False in ‹auto simp: wl_rm_def›)
    have K: "B < length (cst.wl ?cs1) ∧ wdata t (swl p) = W ∧ uint (heap_w64 t b) = int B ∧
               IS_VALID(MsWatchList_C) t (W +⇩p int B)"
      if st: "sstep s p {} t" and wt: "wfr p s t" and R: "solver_rep t p ?cs1" for t
    proof -
      have B1: "B < length (cst.wl ?cs1)" using B by simp
      have hbt: "heap_w64 t b = of_nat B" using sstep_w64_keep(1)[OF st lb subset_refl] hb by simp
      have Wt: "wdata t (swl p) = W" using wt W by (simp add: wfr_def)
      have "uint (heap_w64 t b) = int B" using hbt uint_of_nat_64[of B] B lw by simp
      then show ?thesis using B1 Wt wl_read(1)[OF R B1] by simp
    qed
    show ?thesis unfolding strict_blk_def
      apply runs_to_vcg
      apply (simp_all add: uA RA(1))
      apply (rule runs_to_weaken[OF WR1'])
      apply clarsimp
      apply runs_to_vcg
      subgoal premises P for t using K[of t] P by simp
      subgoal premises P for t
      proof -
        have st: "sstep s p {} t" and wt: "wfr p s t" and R: "solver_rep t p ?cs1" using P by simp_all
        note k = K[OF st wt R]
        have kB: "B < length (cst.wl ?cs1)" and kW: "wdata t (swl p) = W" and kU: "uint (heap_w64 t b) = int B"
          using k by simp_all
        note WR2 = watch_remove'_spec_wfr[OF R kB, unfolded kW, of r]
        show ?thesis
        proof (cases "wfind r (fst (wl_rm A r (cst.wl cs) ! B)) = length (fst (wl_rm A r (cst.wl cs) ! B))")
          case True
          have W2: "watch_remove' (W +⇩p int B) r ∙ t ⦃λres u. res = Result 0 ∧ u = t⦄"
            by (rule runs_to_weaken[OF WR2]) (use True in simp)
          show ?thesis
            apply (simp add: kU)
            apply (rule runs_to_weaken[OF W2])
            apply clarsimp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF fl[OF R]])
            using True sstep_trans[OF st] by auto
        next
          case F2: False
          have W2: "watch_remove' (W +⇩p int B) r ∙ t ⦃λres u. res = Result 1 ∧ sstep t p {} u ∧ wfr p t u ∧
                      solver_rep u p (cs⦇cst.wl := wl_rm B r (wl_rm A r (cst.wl cs))⦈)⦄"
            by (rule runs_to_weaken[OF WR2]) (use F2 in ‹auto simp: wl_rm_def›)
          show ?thesis
            apply (simp add: kU)
            apply (rule runs_to_weaken[OF W2])
            apply clarsimp
            apply runs_to_vcg
            using False F2 wle sstep_trans[OF st] wfr_trans[OF wt] by auto
        qed
      qed
      done
  qed
qed

subsection ‹The lazy branch›

lemma mark_dirty_dirties:
  "dirties (mark_dirty x cs) = dirties cs @ (if snd (cst.wl cs ! x) then [] else [int x])"
  by (simp add: mark_dirty_def)

lemma lazy_tail:
  assumes rep: "solver_rep s p cs" and A: "A < length (cst.wl cs)" and B: "B < length (cst.wl cs)"
    and xA: "A < 2147483648" and xB: "B < 2147483648"
    and W: "wdata s (swl p) = W" and ha: "heap_w64 s a = of_nat A" and hb: "heap_w64 s b = of_nat B"
    and va: "IS_VALID(64 word) s a" and vb: "IS_VALID(64 word) s b" and lab: "sloc s p (ptr_span a ∪ ptr_span b)"
    and nd: "length (dirties cs) + (if snd (cst.wl cs ! A) then 0 else 1) + (if A = B ∨ snd (cst.wl cs ! B) then 0 else 1)
             ≤ unat mc"
  shows "ms_vec_reserve' (PTR(MsIntVec_C) &(p→[''dirties_C''])) mc ∙ s ⦃λRes r t.
     (do { when (r = 0) (liftE (solver_fail' p) >>= throw); liftE (do { mark_blk p W a; mark_blk p W b }) }) ∙ t
     ⦃λres u. sstep s p {} u ∧
        ((res = Result () ∧ wfr p s u ∧ solver_rep u p (mark_dirty B (mark_dirty A cs))) ∨ (res = Exn 0 ∧ Dead u p))⦄⦄"
proof -
  have fl: "solver_fail' p ∙ u ⦃λr v. r = Result 0 ∧ Dead v p ∧ sstep u p {} v⦄" if "solver_rep u p c" for u c
    by (rule runs_to_weaken[OF solver_fail'_solver[OF that, of "{}"]]) simp
  show ?thesis
    apply (rule runs_to_weaken[OF dirties_reserve[OF rep, of mc], simplified])
    apply (elim disjE conjE)
     prefer 2
     apply clarsimp
     apply runs_to_vcg
     apply (rule runs_to_weaken[OF fl[OF rep]])
     apply simp
    subgoal premises R for rv t4
    proof -
      have R4: "solver_rep t4 p cs" and st4: "sstep s p {} t4" and w4: "wfr p s t4" and rv: "rv = 1"
        and c4: "unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t4 (PTR(MsIntVec_C) &(p→[''dirties_C'']))))"
        using R by simp_all
      have W4: "wdata t4 (swl p) = W" using w4 W by (simp add: wfr_def)
      have ha4: "heap_w64 t4 a = of_nat A" and va4: "IS_VALID(64 word) t4 a"
        using sstep_w64_keep[OF st4 lab, of a] ha va by auto
      have hb4: "heap_w64 t4 b = of_nat B" and vb4: "IS_VALID(64 word) t4 b"
        using sstep_w64_keep[OF st4 lab, of b] hb vb by auto
      have capA: "length (dirties cs) + (if snd (cst.wl cs ! A) then 0 else 1) ≤
                  unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t4 (ivp p IDirties)))"
        using nd c4 by simp
      note MA = mark_blk_spec[OF R4 A xA W4 ha4 va4 capA]
      show ?thesis
        apply (simp add: rv)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF MA])
        subgoal premises Q for res u1
        proof -
          let ?c1 = "mark_dirty A cs"
          have R1: "solver_rep u1 p ?c1" and st1: "sstep t4 p {} u1" and w1: "wfr p t4 u1" and r1: "res = Result ()"
            and h1: "heap_w64 u1 = heap_w64 t4" and ty1: "heap_typing u1 = heap_typing t4"
            and cp1: "MsIntVec_C.capacity_C (heap_MsIntVec_C u1 (ivp p IDirties)) = MsIntVec_C.capacity_C (heap_MsIntVec_C t4 (ivp p IDirties))"
            using Q by simp_all
          have B1: "B < length (cst.wl ?c1)" using B by simp
          have W1: "wdata u1 (swl p) = W" using w1 W4 by (simp add: wfr_def)
          have hb1: "heap_w64 u1 b = of_nat B" using h1 hb4 by simp
          have vb1: "IS_VALID(64 word) u1 b" using ty1 vb4 by simp
          have capB: "length (dirties ?c1) + (if snd (cst.wl ?c1 ! B) then 0 else 1) ≤
                      unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u1 (ivp p IDirties)))"
            using nd c4 cp1 mark_dirty_wl(2)[OF A, of B] by (auto simp: mark_dirty_dirties split: if_splits)
          note MB = mark_blk_spec[OF R1 B1 xB W1 hb1 vb1 capB]
          show ?thesis
            apply (simp add: r1)
            apply (rule runs_to_weaken[OF MB])
            using sstep_trans[OF st4 sstep_trans[OF st1]] wfr_trans[OF w4 wfr_trans[OF w1]] by auto
        qed
        done
    qed
    done
qed

lemma lazy_blk_spec:
  assumes rep: "solver_rep s p cs" and A: "A < length (cst.wl cs)" and B: "B < length (cst.wl cs)"
    and xA: "A < 2147483648" and xB: "B < 2147483648"
    and W: "wdata s (swl p) = W" and ha: "heap_w64 s a = of_nat A" and hb: "heap_w64 s b = of_nat B"
    and va: "IS_VALID(64 word) s a" and vb: "IS_VALID(64 word) s b" and lab: "sloc s p (ptr_span a ∪ ptr_span b)"
  shows "lazy_blk p W a b ∙ s ⦃λres u. sstep s p {} u ∧
     ((res = Result () ∧ wfr p s u ∧ solver_rep u p (mark_dirty B (mark_dirty A cs))) ∨ (res = Exn 0 ∧ Dead u p))⦄"
proof -
  have lw: "length (cst.wl cs) < 2^64"
    using wl_size_read[OF rep] unat_lt2p[of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p))"] by simp
  have uA: "uint (heap_w64 s a) = int A" using ha uint_of_nat_64[of A] A lw by simp
  have uB: "uint (heap_w64 s b) = int B" using hb uint_of_nat_64[of B] B lw by simp
  have eqAB: "(heap_w64 s a = heap_w64 s b) ⟷ A = B"
    using A B lw ha hb by (auto dest: arg_cong[where f=unat] simp: unat_of_nat_eq)
  note RA = wl_read[OF rep A, unfolded W] and RB = wl_read[OF rep B, unfolded W]
  note ir = solver_rep_ivec_rep[OF rep, of IDirties, THEN conjunct1]
  have dsz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''dirties_C''])))) = length (dirties cs)"
    using int.rep_len[OF ir] by simp
  have dlb: "length (dirties cs) ≤ 2^62"
    using int.rep_cap[OF ir] int.rep_bound[OF ir] by (simp add: addr_card)
  have u1: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''dirties_C'']))) + 1) = Suc (length (dirties cs))"
    using dsz dlb by (subst unat_add_lem[THEN iffD1]) simp_all
  have u2: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''dirties_C'']))) + 2) = Suc (Suc (length (dirties cs)))"
    using dsz dlb by (subst unat_add_lem[THEN iffD1]) simp_all
  have haB: "heap_w64 s a = of_nat B" if "A = B" using ha that by simp
  show ?thesis unfolding lazy_blk_def
    apply runs_to_vcg
    apply (simp_all add: uA uB eqAB RA(1) RB(1))
    apply (all ‹(rule lazy_tail[OF rep A B xA xB W ha hb va vb lab] | rule lazy_tail[OF rep B B xB xB W haB hb va vb lab])›)
    using RA(4) RB(4) by (auto simp: dsz u1 u2)
qed

subsection ‹The specification›

text ‹Result of ‹ms_solver_detach_clause(solver, r, strict)›: if
  ‹clause_watches› fails the solver is dead.  Strict detachment fails (dead
  solver) unless both watchers are found; lazy detachment fails only on a
  failed ‹dirties› reservation.›
definition det_post :: "cst ⇒ 32 word ⇒ 8 word ⇒ MsSolver_C ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "det_post cs r st p res t ≡
     if cwt_ok cs r then
       (if st ≠ 0 then
          (if dstrict_ok cs r then res = Result 1 ∧ solver_rep t p (detach_strict_eff cs r)
           else res = Result 0 ∧ Dead t p)
        else (res = Result 1 ∧ solver_rep t p (detach_eff cs r)) ∨ (res = Result 0 ∧ Dead t p))
     else res = Result 0 ∧ Dead t p"

lemma det_post_frame: "det_post cs r st p rv t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ det_post cs r st p rv t'"
  unfolding det_post_def using solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] by (auto split: if_splits)

lemma det_post_rep: "det_post cs r st p rv t ⟹ ∃c. solver_rep t p c"
  unfolding det_post_def Dead_def by (auto split: if_splits)

lemma ms_solver_detach_clause'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
  shows "ms_solver_detach_clause' p r st ∙ s ⦃λres t. sstep s p {} t ∧ det_post cs r st p res t⦄"
  unfolding det_unf
proof (rule two_cells_wrap[OF rep det_post_frame det_post_rep])
  fix a b :: "64 word ptr" and s2
  assume rep2: "solver_rep s2 p cs" and rva: "root_ptr_valid (heap_typing s2) a" and rvb: "root_ptr_valid (heap_typing s2) b"
    and lX: "sloc s2 p (ptr_span a ∪ ptr_span b)" and dab: "ptr_span a ∩ ptr_span b = {}"
  let ?X = "ptr_span a ∪ ptr_span b"
  have va: "IS_VALID(64 word) s2 a" and vb: "IS_VALID(64 word) s2 b"
    using core.root_ptr_valid_ptr_valid[OF rva] core.root_ptr_valid_ptr_valid[OF rvb] by simp_all
  have da: "ptr_span a ∩ sfp s2 p = {}" and db: "ptr_span b ∩ sfp s2 p = {}" using lX by (auto simp: sloc_def)
  have cw: "clause_watches' p r a b ∙ s2 ⦃λres t. heap_typing t = heap_typing s2 ∧
       (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec[OF rep2 wf va vb da db dab]])
  show "(do { ret'_Bool'1 ← clause_watches' p r a b;
              condition (λs. ret'_Bool'1 = 0) (return 0)
                (do { guard (λs. IS_VALID(MsSolver_C) s p);
                      clause ← gets_the (ms_arena_get_const' (sar p) r);
                      lists ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s p)));
                      finally (do { condition (λs. st ≠ 0) (strict_blk p r lists a b) (lazy_blk p lists a b);
                                    guard (λs. IS_VALID(MsClause_C) s clause);
                                    liftE (ctr_blk p clause);
                                    throw 1 }) }) })
        ∙ s2 ⦃λrv t. sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r st p rv t⦄"
  proof (cases "cwt_ok cs r")
    case False
    have cw0: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 0 ∧ sstep s2 p ?X t ∧
         (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r st p (Result 0) t⦄"
    proof (rule runs_to_weaken[OF cw])
      fix res t
      assume P: "heap_typing t = heap_typing s2 ∧ (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)"
      have st: "sstep s2 p ?X t"
        by (rule sstepI[where B="{}", of "ptr_span p ∪ ptr_span a ∪ ptr_span b"])
           (use P False span_sfp[of p s2] in ‹auto simp: sfresh_def›)
      show "res = Result 0 ∧ sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r st p (Result 0) t"
        using P False st by (simp add: det_post_def)
    qed
    show ?thesis
      supply runs_to_weaken[OF cw0, runs_to_vcg]
      by runs_to_vcg auto
  next
    case ok: True
    let ?L = "clits cs r"
    define A where "A = nat (lit_neg (?L ! 0))"
    define B where "B = nat (lit_neg (?L ! 1))"
    define s3 where "s3 = cwt_post s2 r a b cs"
    have okd: "¬ failed cs" "r ∈ arefs (ar cs)" "2 ≤ length ?L" "0 ≤ ?L ! 0" "0 ≤ ?L ! 1"
        "A < length (cst.wl cs)" "B < length (cst.wl cs)"
      using ok by (simp_all add: cwt_ok_def A_def B_def)
    have cw1: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 1 ∧ t = s3⦄"
      by (rule runs_to_weaken[OF cw]) (use ok in ‹simp add: s3_def›)
    have f3: "lframe ?X s2 s3" unfolding s3_def cwt_post_def by (rule lframe_heap_w64_upd2) simp
    have dX: "?X ∩ sfp s2 p = {}" using da db by blast
    have rep3: "solver_rep s3 p cs" and sf3: "sfp s3 p = sfp s2 p" using solver_rep_frame[OF rep2 f3 dX] by simp_all
    have ty3: "heap_typing s3 = heap_typing s2" by (simp add: s3_def cwt_post_def)
    have st3: "sstep s2 p ?X s3" by (rule sstepI[OF f3, where B="{}"]) (use sf3 in ‹auto simp: sfresh_def›)
    have ab: "a ≠ b" using ptr_span_disj_neq dab by blast
    have ha: "heap_w64 s3 a = of_nat A" and hb: "heap_w64 s3 b = of_nat B"
      using ab by (simp_all add: s3_def cwt_post_def A_def B_def)
    have va3: "IS_VALID(64 word) s3 a" and vb3: "IS_VALID(64 word) s3 b" using va vb ty3 by simp_all
    have ty3X: "∀x∈?X. heap_typing s3 x = heap_typing s2 x" using ty3 by simp
    have lX3: "sloc s3 p ?X" using lX ty3 sf3 by (simp add: sloc_def)
    have lb3: "sloc s3 p (ptr_span b)" using lX3 by (simp add: sloc_def)
    have l01: "0 < length (c_lits (cl cs r))" "1 < length (c_lits (cl cs r))" using okd(3) unfolding clits_def by linarith+
    note CC = clause_cells(4)[OF clause_ptr(1)[OF rep3 wf okd(2)]]
    have xA: "A < 2147483648" using lit_neg_range[OF okd(4)] CC[OF l01(1)] by (simp add: A_def clits_def nat_less_iff)
    have xB: "B < 2147483648" using lit_neg_range[OF okd(5)] CC[OF l01(2)] by (simp add: B_def clits_def nat_less_iff)
    have fin: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x)" if "sstep s3 p {} u" for u
      using lstep_trans[OF st3 ty3X that lX] by simp
    have G3: "ms_arena_get_const' (sar p) r s3 = Some (cpt s3 (sar p) (ar cs) r)"
      using clause_get(1)[OF rep3 wf, of r] okd(2) by simp
    show ?thesis
      supply runs_to_weaken[OF cw1, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all add: solver_rep_valid[OF rep3] G3)
      apply runs_to_vcg
      subgoal premises S
        apply (rule runs_to_weaken[OF strict_blk_spec[OF rep3 okd(6) okd(7) refl ha hb va3 vb3 lb3]])
        subgoal premises P for res u
        proof (cases "dstrict_ok cs r")
          case True
          let ?c1 = "cs⦇cst.wl := wl_rm B r (wl_rm A r (cst.wl cs))⦈"
          have T': "wfind r (fst (cst.wl cs ! A)) < length (fst (cst.wl cs ! A)) ∧
              wfind r (fst (wl_rm A r (cst.wl cs) ! B)) < length (fst (wl_rm A r (cst.wl cs) ! B))"
            using True by (simp add: dstrict_ok_def A_def B_def Let_def)
          have Ru: "solver_rep u p ?c1" and stu: "sstep s3 p {} u" and wu: "wfr p s3 u" and ru: "res = Result ()"
            using P T' by simp_all
          have c3: "cpt s3 (sar p) (ar cs) r = cpt u (sar p) (ar ?c1) r"
            using wu by (simp add: wfr_def cpt_def)
          have wf1: "arena_wf (ar ?c1)" and r1: "r ∈ arefs (ar ?c1)" using wf okd(2) by simp_all
          note CB = ctr_blk_spec[OF Ru wf1 r1 c3]
          have eqe: "?c1⦇ctr := det_ctr ?c1 r⦈ = detach_strict_eff cs r"
            by (simp add: detach_strict_eff_def det_ctr_def A_def B_def Let_def clits_def cl_def)
          show ?thesis
            apply (simp add: ru)
            apply runs_to_vcg
             apply (rule CB(1))
            apply (rule runs_to_weaken[OF CB(2)])
            apply clarsimp
            apply runs_to_vcg
            using S ok True fin[OF sstep_trans[OF stu]] eqe by (auto simp: det_post_def)
        next
          case False
          have F': "¬ (wfind r (fst (cst.wl cs ! A)) < length (fst (cst.wl cs ! A)) ∧
              wfind r (fst (wl_rm A r (cst.wl cs) ! B)) < length (fst (wl_rm A r (cst.wl cs) ! B)))"
            using False by (simp add: dstrict_ok_def A_def B_def Let_def)
          show ?thesis using P S ok False F' fin by (auto simp: det_post_def)
        qed
        done
      subgoal premises S
        apply (rule runs_to_weaken[OF lazy_blk_spec[OF rep3 okd(6) okd(7) xA xB refl ha hb va3 vb3 lX3]])
        subgoal premises P for res u
        proof (cases "res = Result ()")
          case True
          let ?c1 = "mark_dirty B (mark_dirty A cs)"
          have Ru: "solver_rep u p ?c1" and stu: "sstep s3 p {} u" and wu: "wfr p s3 u" and ru: "res = Result ()"
            using P True by simp_all
          have c3: "cpt s3 (sar p) (ar cs) r = cpt u (sar p) (ar ?c1) r"
            using wu by (simp add: wfr_def cpt_def)
          have wf1: "arena_wf (ar ?c1)" and r1: "r ∈ arefs (ar ?c1)" using wf okd(2) by simp_all
          note CB = ctr_blk_spec[OF Ru wf1 r1 c3]
          have eqe: "?c1⦇ctr := det_ctr ?c1 r⦈ = detach_eff cs r"
            by (simp add: detach_eff_alt A_def B_def det_ctr_def)
          show ?thesis
            apply (simp add: ru)
            apply runs_to_vcg
             apply (rule CB(1))
            apply (rule runs_to_weaken[OF CB(2)])
            apply clarsimp
            apply runs_to_vcg
            using S ok fin[OF sstep_trans[OF stu]] eqe by (auto simp: det_post_def)
        next
          case False
          show ?thesis using P S ok False fin by (auto simp: det_post_def)
        qed
        done
      done
  qed
qed

subsection ‹Corollaries from the solver invariants›

text ‹A database clause of a well-formed state passes ‹clause_watches›.  Stated
  for ‹drop_refs R cs›, the shape of the states inside ‹reduce_db› and
  ‹remove_satisfied› (clauses in ‹R› are already freed).›
lemma wf_cwt_ok:
  assumes W0: "W0 (drop_refs R cs)" and W5: "W5 (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "cwt_ok cs r" "arena_wf (ar cs)"
proof -
  let ?c = "drop_refs R cs"
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  have lw: "length (cst.wl cs) = 2 * nv cs" and nf: "¬ failed cs" using W0 by (simp_all add: W0_def)
  show "arena_wf (ar cs)" using W5 by (simp add: W5_def)
  have rin: "r ∈ arefs (ar cs)" using W5 rdb' by (auto simp: W5_def alive_def)
  have len: "2 ≤ length (clits cs r)" using W5 rdb' by (simp add: W5_def)
  note V = W5_l01(3,4)[OF W5 rdb', simplified]
  have i0: "0 ≤ clits cs r ! 0" using valid_lit_idx(2)[OF V(1)] by (metis of_nat_0_le_iff)
  have i1: "0 ≤ clits cs r ! Suc 0" using valid_lit_idx(2)[OF V(2)] by (metis of_nat_0_le_iff)
  show "cwt_ok cs r"
    unfolding cwt_ok_def
    using nf rin len i0 i1 valid_lit_idx(1)[OF V(1)] valid_lit_idx(1)[OF V(2)] valid_lit_neg_idx(1)[OF V(1)]
      valid_lit_neg_idx(1)[OF V(2)] lw
    by simp
qed

lemma wfind_lt_iff: "wfind r ws < length ws ⟷ r ∈ set (map wref ws)"
  unfolding wfind_def by (induction ws) auto

text ‹In a well-formed state both watchers of a database clause are present
  (W6: exactly one in each list) and the lists differ (W5), so strict
  detachment succeeds.›
lemma wf_dstrict_ok:
  assumes W0: "W0 (drop_refs R cs)" and W5: "W5 (drop_refs R cs)" and W6: "W6 (drop_refs R cs)"
    and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "dstrict_ok cs r"
proof -
  let ?c = "drop_refs R cs"
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  define A where "A = nat (lit_neg (clits cs r ! 0))"
  define B where "B = nat (lit_neg (clits cs r ! 1))"
  note L = W5_l01[OF W5 rdb', simplified]
  have AB: "A ≠ B" using nat_lit_neg_inj[OF L(3,4)] L(1) by (simp add: A_def B_def)
  have cnt: "count_list (map wref (fst (cst.wl cs ! A))) r = 1" "count_list (map wref (fst (cst.wl cs ! B))) r = 1"
    using W6 rdb' by (auto simp: W6_def A_def B_def)
  have inA: "r ∈ set (map wref (fst (cst.wl cs ! A)))" and inB: "r ∈ set (map wref (fst (cst.wl cs ! B)))"
    using cnt by (metis count_list_0_iff zero_neq_one)+
  have "wl_rm A r (cst.wl cs) ! B = cst.wl cs ! B" using AB by (simp add: wl_rm_def)
  then show ?thesis using inA inB unfolding dstrict_ok_def Let_def A_def[symmetric] B_def[symmetric]
    by (simp add: wfind_lt_iff)
qed

lemma alpha_detach [simp]: "α (detach_eff cs r) = α cs"
  by (simp add: α_def rootlen_def)

corollary ms_solver_detach_clause'_lazy_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "ms_solver_detach_clause' p r 0 ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (detach_eff cs r) ∧ α (detach_eff cs r) = α cs) ∨ (res = Result 0 ∧ Dead t p))⦄"
proof -
  note w = solver_wfD[OF wf]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_detach_clause'_spec[OF rep wf_cwt_ok(2)[OF w(1) w(6) rdb]]])
       (use wf_cwt_ok(1)[OF w(1) w(6) rdb] in ‹auto simp: det_post_def›)
qed

corollary ms_solver_detach_clause'_strict_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and st: "st ≠ 0"
  shows "ms_solver_detach_clause' p r st ∙ s ⦃λres t. sstep s p {} t ∧
     res = Result 1 ∧ solver_rep t p (detach_strict_eff cs r)⦄"
proof -
  note w = solver_wfD[OF wf]
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_detach_clause'_spec[OF rep wf_cwt_ok(2)[OF w(1) w(6) rdb]]])
       (use wf_cwt_ok(1)[OF w(1) w(6) rdb] wf_dstrict_ok[OF w(1) w(6) w(7) rdb] st in ‹auto simp: det_post_def›)
qed

section ‹3.3.6 ‹ms_solver_locked››

lemma lbool_stack_wrapY:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsLbool_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           sstep s p Y (heap_MsLbool_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using lbool_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule lbool_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    then show "sstep s p Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

lemma rsn_read:
  assumes rep: "solver_rep s p cs" and v: "v < length (rsn cs)"
  shows "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p int v) ∧
         heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p int v) = rsn cs ! v"
proof -
  have cr: "cref.rep s (cvp p CReasons) (rsn cs)" using solver_rep_cvec[OF rep, of CReasons] by simp
  show ?thesis using cref.rep_cell_valid[OF cr, of v] cref.rep_cell_val[OF cr, of v] cref.rep_cap[OF cr] v by simp
qed

text ‹‹ms_solver_locked›: the clause's first literal must be a valid, assigned
  literal; the result is ‹value(first) == true && reason(var(first)) == r›.›
definition lk_ok :: "cst ⇒ 32 word ⇒ bool" where
  "lk_ok cs r ⟷ ¬ failed cs ∧ r ∈ arefs (ar cs) ∧ clits cs r ≠ [] ∧ 0 ≤ clits cs r ! 0 ∧ lit_var (clits cs r ! 0) < nv cs"

definition lk_val :: "cst ⇒ 32 word ⇒ bool" where
  "lk_val cs r ⟷ lbool_eq (lit_value (ass cs) (clits cs r ! 0)) 0 ∧
     rsn cs ! lit_var (clits cs r ! 0) ≠ cref_undef ∧ rsn cs ! lit_var (clits cs r ! 0) = r"

definition lk_post :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "lk_post cs r p out res t ≡
     if lk_ok cs r then res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if lk_val cs r then 1 else 0)
     else res = Result 0 ∧ Dead t p"

definition lk_tail where
  "lk_tail p r out first ≡ heap_MsLbool_C.assume_with_fresh_stack_ptr 1 (λta. UNIV)
     (λvalue⇩p. do {
        ret'_Bool'1 ← ms_solver_value' p first value⇩p;
        condition (λs. ret'_Bool'1 = 0) (solver_fail' p)
          (do {
             ret'int'1 ← gets_the (ms_lit_var' first);
             guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p ret'int'1));
             reason ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p ret'int'1));
             a ← gets (λs. heap_MsLbool_C s value⇩p);
             ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
             guard (λs. IS_VALID(8 word) s out);
             modify (heap_w8_update (λh. h(out := if ret'_Bool'1 ≠ 0 ∧ reason ≠ 0xFFFFFFFF ∧ reason = r then 1 else 0)));
             return 1
           })
      })"

lemmas lk_unf = ms_solver_locked'_def[folded lk_tail_def]

lemma sloc_lframe:
  assumes l: "sloc t p A" and fr: "lframe X t t'" and d: "X ∩ A = {}" and e: "sfp t' p = sfp t p"
  shows "sloc t' p A"
  unfolding sloc_def
proof
  fix x assume x: "x ∈ A"
  have ty: "heap_typing t' x = heap_typing t x" using lframe_typing_out[OF fr] d x by blast
  have "x ∉ stack_free (heap_typing t')"
    using stack_free_pt[of x "heap_typing t'" "heap_typing t"] ty x l by (auto simp: sloc_def)
  then show "x ∉ sfp t' p ∧ fst (heap_typing t' x) ∧ x ∉ stack_free (heap_typing t')"
    using l x ty e by (auto simp: sloc_def)
qed

lemma sstep_typing_out:
  assumes st: "sstep s p X t" and l: "sloc s p Y" and d: "X ∩ Y = {}"
  shows "∀x∈Y. heap_typing t x = heap_typing s x"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" using st by (auto simp: sstep_def)
  have "Y ∩ (sfp s p ∪ B ∪ X) = {}" using b(1) l d by (auto simp: sfresh_def sloc_def)
  then show ?thesis using lframe_typing_out[OF b(2)] by blast
qed

lemma lk_tail_spec:
  fixes first :: MsLit_C and r :: "32 word"
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  defines "lok ≡ ¬ failed cs ∧ 0 ≤ lit_of first ∧ lit_var (lit_of first) < nv cs"
  defines "lval ≡ lbool_eq (lit_value (ass cs) (lit_of first)) 0 ∧ rsn cs ! lit_var (lit_of first) ≠ cref_undef ∧
                 rsn cs ! lit_var (lit_of first) = r"
  shows "lk_tail p r out first ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
     (if lok then res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if lval then 1 else 0)
      else res = Result 0 ∧ Dead t p)⦄"
proof -
  define vv where "vv = (if lval then 1 else 0 :: 8 word)"
  let ?R = "λres t. (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
                    (if lok then res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = vv
                     else res = Result 0 ∧ Dead t p)"
  have dout: "ptr_span out ∩ sfp s p = {}" and nsf: "∀x∈ptr_span out. x ∉ stack_free (heap_typing s)"
    using lo by (auto simp: sloc_def)
  have main: "lk_tail p r out first ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ ?R res t⦄"
    unfolding lk_tail_def
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises A for d ptr vs
    proof -
      note sfa = stack_alloc_facts[OF A(1)]
      have dop: "ptr_span out ∩ ptr_span ptr = {}" using sfa(2) nsf by blast
      have Rst: "?R res (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
        if "?R res t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
        for res t
      proof -
        have "heap_w8 (heap_MsLbool_C.stack_ptr_release 1 ptr t) out = heap_w8 t out"
          using that(3) dop by (simp add: lframe_def heaps_agree_def Int_commute)
        moreover have "∀x∈ptr_span out. heap_typing (heap_MsLbool_C.stack_ptr_release 1 ptr t) x = heap_typing t x"
          using lframe_typing_out[OF that(3)] dop by blast
        ultimately show ?thesis
          using that solver_rep_frame[of t p cs "ptr_span ptr"] Dead_frame[of t p "ptr_span ptr"]
          by (auto split: if_splits)
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF lbool_stack_wrapY[OF rep A(1), where Y="ptr_span out" and R="?R"]])
          defer
          apply (erule (2) Rst)
         apply blast
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp s p" and v1: "IS_VALID(MsLbool_C) s1 ptr"
            and loc: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1" using P by simp_all
          have dj1: "ptr_span ptr ∩ sfp s1 p = {}" using loc by (auto simp: sloc_def)
          have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1] dop vo by blast
          have do1: "ptr_span out ∩ sfp s1 p = {}" using dout sf1 by simp
          have ty1: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x" using lframe_typing_out[OF f1] dop by blast
          have lo1: "sloc s1 p (ptr_span out)" by (rule sloc_lframe[OF lo f1 _ sf1]) (use dop in blast)
          note val' = ms_solver_value'_spec[OF r1, of first ptr]
          show ?thesis
          proof (cases lok)
            case False
            have vs: "ms_solver_value' p first ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
              by (rule runs_to_weaken[OF val']) (use False in ‹auto simp: lok_def split: if_splits›)
            have fl1: "solver_fail' p ∙ s1 ⦃λr u. sstep s1 p (ptr_span ptr ∪ ptr_span out) u ∧
                 (∀x∈ptr_span ptr. heap_typing u x = heap_typing s1 x) ∧ (∃c. solver_rep u p c) ∧
                 (∀x∈ptr_span out. heap_typing u x = heap_typing s x) ∧ r = Result 0 ∧ Dead u p⦄"
            proof (rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])
              fix r u
              assume Q: "sstep s1 p (ptr_span ptr) u ∧ (∀x∈ptr_span ptr. heap_typing u x = heap_typing s1 x) ∧
                         (∃cs'. solver_rep u p cs') ∧ r = Result 0 ∧ Dead u p"
              have "∀x∈ptr_span out. heap_typing u x = heap_typing s1 x"
                by (rule sstep_typing_out[OF _ lo1]) (use Q dop in auto)
              then show "sstep s1 p (ptr_span ptr ∪ ptr_span out) u ∧
                 (∀x∈ptr_span ptr. heap_typing u x = heap_typing s1 x) ∧ (∃c. solver_rep u p c) ∧
                 (∀x∈ptr_span out. heap_typing u x = heap_typing s x) ∧ r = Result 0 ∧ Dead u p"
                using Q ty1 by (auto intro: sstep_mono)
            qed auto
            show ?thesis
              supply runs_to_weaken[OF vs, runs_to_vcg]
              apply runs_to_vcg
              using False fl1 by simp_all
          next
            case True
            have nn: "0 ≤ lit_of first" "¬ failed cs" "lit_var (lit_of first) < nv cs" using True by (auto simp: lok_def)
            let ?v0 = "lit_value (ass cs) (lit_of first)"
            define s2 where "s2 = heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) s1"
            have vs: "ms_solver_value' p first ptr ∙ s1 ⦃λr t. r = Result 1 ∧ t = s2⦄"
              by (rule runs_to_weaken[OF val']) (use nn v1 in ‹auto simp: s2_def›)
            have f12: "lframe (ptr_span ptr) s1 s2"
              unfolding s2_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ ptr] by auto
            have r2: "solver_rep s2 p cs" and sf2: "sfp s2 p = sfp s1 p" using solver_rep_frame[OF r1 f12 dj1] by simp_all
            have lv: "ms_lit_var' first s' = Some (int (lit_var (lit_of first)))" for s' by (rule ms_lit_var'_spec[OF nn(1)])
            note RS = rsn_read[OF r2, of "lit_var (lit_of first)"]
            have rv: "lit_var (lit_of first) < length (rsn cs)" using nn(3) lr by simp
            define s3 where "s3 = heap_w8_update (λh. h(out := vv)) s2"
            have f23: "lframe (ptr_span out) s2 s3" unfolding s3_def by (rule lframe_heap_w8_upd0) simp
            have r3: "solver_rep s3 p cs" and sf3: "sfp s3 p = sfp s2 p"
              using solver_rep_frame[OF r2 f23] do1 sf2 by simp_all
            have st3: "sstep s1 p (ptr_span ptr ∪ ptr_span out) s3"
              by (rule sstepI[where B="{}", OF lframe_trans[OF f12 f23]]) (use sf3 sf2 in ‹auto simp: sfresh_def›)
            have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 0) = (if lbool_eq ?v0 0 then 1 else 0)"
              by (simp add: ms_lbool_equal'_spec)
            have vve: "(if (if lbool_eq ?v0 0 then 1 else 0 :: 8 word) ≠ 0 ∧ rsn cs ! lit_var (lit_of first) ≠ 0xFFFFFFFF ∧
                          rsn cs ! lit_var (lit_of first) = r then 1 else 0) = vv"
              by (simp add: vv_def lval_def cref_undef_def)
            show ?thesis
              supply runs_to_weaken[OF vs, runs_to_vcg]
              apply runs_to_vcg
              apply (simp_all add: lv split del: if_split)
              apply runs_to_vcg
              using RS[OF rv] vo1 True r3 st3 eqv vve ty1
              by (simp_all add: s2_def s3_def) blast+
          qed
        qed
        done
    qed
    done
  show ?thesis by (rule runs_to_weaken[OF main]) (simp add: vv_def)
qed


lemma ms_solver_locked'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and lr: "length (rsn cs) = nv cs"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_locked' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ lk_post cs r p out res t⦄"
proof -
  note G = clause_get(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have dead: "sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
              lk_post cs r p out (Result 0) t"
    if "¬ lk_ok cs r" "Dead t p" "sfp t p = sfp s p" "lframe (ptr_span p) s t" for t
  proof -
    have "sstep s p (ptr_span out) t"
      by (rule sstepI[where B="{}", OF that(4)]) (use that(3) span_sfp[of p s] in ‹auto simp: sfresh_def›)
    moreover have "∀x∈ptr_span out. heap_typing t x = heap_typing s x"
      using lframe_typing_out[OF that(4)] lo span_sfp[of p s] by (auto simp: sloc_def)
    ultimately show ?thesis using that by (simp add: lk_post_def)
  qed
  have fl: "solver_fail' p ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ lk_post cs r p out res t⦄" if "¬ lk_ok cs r"
    by (rule solver_fail'_vcg0[OF rep]) (rule dead[OF that])
  show ?thesis
  proof (cases "failed cs ∨ r ∉ arefs (ar cs)")
    case True
    have nok: "¬ lk_ok cs r" using True by (auto simp: lk_ok_def)
    show ?thesis
    proof (cases "r ∈ arefs (ar cs)")
      case rin: True
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using True rin fr fl[OF nok] by simp_all
    next
      case rn: False
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rn)
        apply runs_to_vcg
        using fl[OF nok] by simp_all
    qed
  next
    case False
    then have nf: "¬ failed cs" and rin: "r ∈ arefs (ar cs)" by auto
    note C = clause_ptr[OF rep wf rin] and CC = clause_cells[OF clause_ptr(1)[OF rep wf rin]]
    let ?c = "cpt s (sar p) (ar cs) r"
    have szL: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c))) = length (clits cs r)"
      using CC(1) by (simp add: clits_def)
    have sz0: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c)) = 0) = (clits cs r = [])"
      using szL by (metis length_0_conv unat_eq_zero)
    show ?thesis
    proof (cases "clits cs r = []")
      case True
      have nok: "¬ lk_ok cs r" using True by (auto simp: lk_ok_def)
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using True fr nf C(2,3) sz0 fl[OF nok] by simp_all
    next
      case ne: False
      have l0: "0 < length (c_lits (cl cs r))" using ne by (simp add: clits_def)
      have rg: "- 2147483648 ≤ clits cs r ! 0" "clits cs r ! 0 ≤ 2147483647" using CC(4)[OF l0] by (simp_all add: clits_def)
      have x0: "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))) = clits cs r ! 0"
        using CC(3)[OF l0] sint_woi[OF rg] by (simp add: clits_def)
      have vx: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))"
        using CC(2)[OF l0] by simp
      have lf: "lit_of (ms_lit_from_int' (clits cs r ! 0)) = clits cs r ! 0" by (rule ms_lit_from_int'_spec[OF rg])
      show ?thesis
        unfolding lk_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin nf fr C(2,3) sz0 ne x0 vx)
        apply runs_to_vcg
        apply (simp_all add: vs G rin nf fr C(2,3) sz0 ne x0 vx)
        apply (rule runs_to_weaken[OF lk_tail_spec[OF rep lr vo lo]])
        using lf nf rin ne by (simp add: lk_post_def lk_ok_def lk_val_def)
    qed
  qed
qed

corollary ms_solver_locked'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_locked' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if locked cs r then 1 else 0)⦄"
proof -
  let ?c = "drop_refs R cs"
  note w = solver_wfD[OF wf]
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  have aw: "arena_wf (ar cs)" using wf_cwt_ok(2)[OF w(1) w(6) rdb] .
  have lr: "length (rsn cs) = nv cs" using w(1) by (simp add: W0_def)
  note L = W5_l01[OF w(6) rdb', simplified]
  have ok: "lk_ok cs r"
    using wf_cwt_ok(1)[OF w(1) w(6) rdb] L(3) by (auto simp: lk_ok_def cwt_ok_def valid_lit_def)
  have tl: "lbool_eq (lit_value (ass cs) (clits cs r ! 0)) 0 ⟷ true_lit cs (clits cs r ! 0)"
    using L_VAL(1)[OF w(1) w(2), of "clits cs r ! 0"] L(3) by (simp add: true_lit_def)
  have nu: "r ≠ cref_undef" using W5_db_ref_ne_undef[OF w(6) rdb'] .
  have lv: "lk_val cs r ⟷ locked cs r" using tl nu by (auto simp: lk_val_def locked_def)
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_locked'_spec[OF rep aw lr vo lo]]) (use ok lv in ‹simp add: lk_post_def›)
qed

section ‹3.3.7 ‹ms_solver_satisfied››

text ‹One loop iteration: a fresh ‹MsLbool› cell, the value of literal ‹i›;
  exits with ‹throw 0› (failed ‹ms_solver_value›) or, after ‹*out = true›,
  ‹throw 1›.›
definition sat_alloc where
  "sat_alloc p c out i ≡ heap_MsLbool_C.assume_with_fresh_stack_ptr 1 (λt. UNIV)
     (λvalue⇩p. do {
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p uint i)));
        x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p uint i))));
        ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
        ret'_Bool'1 ← liftE (ms_solver_value' p ret'struct_MsLit_C'1 value⇩p);
        when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
        a ← gets (λs. heap_MsLbool_C s value⇩p);
        ret'_Bool'1 ← return (ms_lbool_equal' a (MsLbool_C 0));
        unless (ret'_Bool'1 = 0)
          (do { guard (λs. IS_VALID(8 word) s out); modify (heap_w8_update (λh. h(out := 1))); throw 1 })
      })"

lemmas sat_unf = ms_solver_satisfied'_def[folded sat_alloc_def]

text ‹The scan of ‹ms_solver_satisfied›: literals are checked in order up to
  the first true one; an invalid literal before it fails the call.›
fun sat_scan :: "cst ⇒ lit list ⇒ bool option" where
  "sat_scan cs [] = Some False"
| "sat_scan cs (l # ls) =
     (if ¬ (0 ≤ l ∧ lit_var l < nv cs) then None
      else if lbool_eq (lit_value (ass cs) l) 0 then Some True else sat_scan cs ls)"

lemma sat_scan_drop:
  "(∀k<i. (0 ≤ L ! k ∧ lit_var (L ! k) < nv cs) ∧ ¬ lbool_eq (lit_value (ass cs) (L ! k)) 0) ⟹ i ≤ length L ⟹
   sat_scan cs L = sat_scan cs (drop i L)"
proof (induction L arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons l L)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc j)
    have "∀k<j. (0 ≤ L ! k ∧ lit_var (L ! k) < nv cs) ∧ ¬ lbool_eq (lit_value (ass cs) (L ! k)) 0"
      using Cons.prems(1) Suc by auto
    moreover have "(0 ≤ l ∧ lit_var l < nv cs) ∧ ¬ lbool_eq (lit_value (ass cs) l) 0"
      using Cons.prems(1) Suc by (metis nth_Cons_0 zero_less_Suc)
    ultimately show ?thesis using Cons.IH[of j] Cons.prems(2) Suc by simp
  qed
qed

lemma sat_alloc_spec:
  assumes rep: "solver_rep u p cs" and wf: "arena_wf (ar cs)" and rin: "r ∈ arefs (ar cs)"
    and c: "c = cpt u (sar p) (ar cs) r" and k: "unat i < length (clits cs r)"
    and vo: "IS_VALID(8 word) u out" and lo: "sloc u p (ptr_span out)"
  defines "l ≡ clits cs r ! unat i"
  shows "sat_alloc p c out i ∙ u ⦃λres t. sstep u p (ptr_span out) t ∧
     (if ¬ (¬ failed cs ∧ 0 ≤ l ∧ lit_var l < nv cs) then res = Exn 0 ∧ Dead t p
      else if lbool_eq (lit_value (ass cs) l) 0 then res = Exn 1 ∧ solver_rep t p cs ∧ heap_w8 t out = 1
      else res = Result () ∧ solver_rep t p cs ∧ wfr p u t ∧ IS_VALID(8 word) t out ∧ sloc t p (ptr_span out))⦄"
proof -
  define vok where "vok ⟷ ¬ failed cs ∧ 0 ≤ l ∧ lit_var l < nv cs"
  define tr where "tr ⟷ lbool_eq (lit_value (ass cs) l) 0"
  let ?R = "λres t. if ¬ vok then res = Exn 0 ∧ Dead t p
      else if tr then res = Exn 1 ∧ solver_rep t p cs ∧ heap_w8 t out = 1
      else res = Result () ∧ solver_rep t p cs ∧ wfr p u t ∧ IS_VALID(8 word) t out ∧ sloc t p (ptr_span out)"
  have dout: "ptr_span out ∩ sfp u p = {}" and nsf: "∀x∈ptr_span out. x ∉ stack_free (heap_typing u)"
    using lo by (auto simp: sloc_def)
  note C = clause_ptr[OF rep wf rin, folded c] and CC = clause_cells[OF clause_ptr(1)[OF rep wf rin, folded c]]
  have k': "unat i < length (c_lits (cl cs r))" using k by (simp add: clits_def)
  have rg: "- 2147483648 ≤ l" "l ≤ 2147483647" using CC(4)[OF k'] by (simp_all add: l_def clits_def)
  have main: "sat_alloc p c out i ∙ u ⦃λres t. sstep u p (ptr_span out) t ∧ ?R res t⦄"
    unfolding sat_alloc_def
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises A for d ptr vs
    proof -
      note sfa = stack_alloc_facts[OF A(1)]
      have dop: "ptr_span out ∩ ptr_span ptr = {}" using sfa(2) nsf by blast
      have Rst: "?R res (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
        if "?R res t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
        for res t
      proof -
        let ?t = "heap_MsLbool_C.stack_ptr_release 1 ptr t"
        have w8: "heap_w8 ?t out = heap_w8 t out"
          using that(3) dop by (simp add: lframe_def heaps_agree_def Int_commute)
        have vo': "IS_VALID(8 word) ?t out = IS_VALID(8 word) t out"
          using lframe_valid[OF that(3), of out] dop by blast
        have wf': "wfr p t ?t"
          by (rule wfr_lframe2[OF that(3)]) (use that(2) span_sfp[of p t] swl_span[of p] sar_span[of p] in blast)+
        show ?thesis
        proof (cases "vok ∧ ¬ tr")
          case True
          have rt: "solver_rep t p cs" and lt: "sloc t p (ptr_span out)" using that(1) True by simp_all
          have e: "sfp ?t p = sfp t p" using solver_rep_frame[OF rt that(3)] that(2) by blast
          have "sloc ?t p (ptr_span out)" by (rule sloc_lframe[OF lt that(3) _ e]) (use dop in blast)
          then show ?thesis
            using that(1) True solver_rep_frame[OF rt that(3)] that(2) vo' wfr_trans[OF _ wf'] by auto
        next
          case False
          then show ?thesis
            using that w8 solver_rep_frame[of t p cs "ptr_span ptr"] Dead_frame[of t p "ptr_span ptr"]
            by (auto split: if_splits)
        qed
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF lbool_stack_wrapY[OF rep A(1), where Y="ptr_span out" and R="?R"]])
          defer
          apply (erule (2) Rst)
         apply blast
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp u p" and v1: "IS_VALID(MsLbool_C) s1 ptr"
            and loc: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) u s1"
            and sb: "ptr_span ptr ⊆ stack_free (heap_typing u)" using P by simp_all
          have dj1: "ptr_span ptr ∩ sfp s1 p = {}" using loc by (auto simp: sloc_def)
          have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1] dop vo by blast
          have do1: "ptr_span out ∩ sfp s1 p = {}" using dout sf1 by simp
          have ar1: "heap_MsArena_C s1 (sar p) = heap_MsArena_C u (sar p)"
            by (rule heap_MsArena_C_lframe[OF f1]) (use sb span_sfp[of p u] sar_span[of p] solver_rep_stack_disj[OF rep] in blast)
          have c1: "c = cpt s1 (sar p) (ar cs) r" using ar1 c by (simp add: cpt_def)
          note CC1 = clause_cells[OF clause_ptr(1)[OF r1 wf rin, folded c1]]
          have rd: "IS_VALID(32 word) s1 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s1 c)) +⇩p uint i))"
                   "sint (heap_w32 s1 (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s1 c)) +⇩p uint i))) = l"
            using CC1(2)[OF k'] CC1(3)[OF k'] sint_woi[OF rg] unfolding uint_nat by (simp_all add: l_def clits_def)
          have lf: "lit_of (ms_lit_from_int' l) = l" by (rule ms_lit_from_int'_spec[OF rg])
          note val' = ms_solver_value'_spec[OF r1, of "ms_lit_from_int' l" ptr]
          have spd: "ptr_span (swl p) ∩ ptr_span ptr = {}" "ptr_span (sar p) ∩ ptr_span ptr = {}"
            using sb span_sfp[of p u] swl_span[of p] sar_span[of p] solver_rep_stack_disj[OF rep] by blast+
          show ?thesis
          proof (cases vok)
            case False
            have vs: "ms_solver_value' p (ms_lit_from_int' l) ptr ∙ s1 ⦃λr t. r = Result 0 ∧ t = s1⦄"
              by (rule runs_to_weaken[OF val']) (use False lf in ‹auto simp: vok_def split: if_splits›)
            have fl1: "solver_fail' p ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span out) t ∧
                 (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c. solver_rep t p c) ∧ r = Result 0 ∧ Dead t p⦄"
              by (rule runs_to_weaken[OF fail_local[OF r1 sstep_refl _ loc, where R="λr u. r = Result 0 ∧ Dead u p"]])
                 (auto intro: sstep_mono)
            show ?thesis
              apply runs_to_vcg
              apply (simp_all add: rd)
              apply (rule runs_to_weaken[OF vs])
              apply simp
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF fl1])
              using False by simp
          next
            case True
            have nn: "0 ≤ lit_of (ms_lit_from_int' l)" "¬ failed cs" "lit_var (lit_of (ms_lit_from_int' l)) < nv cs"
              using True lf by (auto simp: vok_def)
            let ?v0 = "lit_value (ass cs) l"
            define s2 where "s2 = heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) s1"
            have vs: "ms_solver_value' p (ms_lit_from_int' l) ptr ∙ s1 ⦃λr t. r = Result 1 ∧ t = s2⦄"
              by (rule runs_to_weaken[OF val']) (use nn v1 lf in ‹auto simp: s2_def›)
            have f12: "lframe (ptr_span ptr) s1 s2"
              unfolding s2_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ ptr] by auto
            have r2: "solver_rep s2 p cs" and sf2: "sfp s2 p = sfp s1 p" using solver_rep_frame[OF r1 f12 dj1] by simp_all
            have f02: "lframe (ptr_span ptr) u s2" using lframe_trans[OF f1 f12] by simp
            have vo2: "IS_VALID(8 word) s2 out" using lframe_valid[OF f02, of out] dop vo by blast
            have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 0) = (if tr then 1 else 0)"
              by (simp add: ms_lbool_equal'_spec tr_def)
            show ?thesis
            proof (cases tr)
              case trT: True
              define s3 where "s3 = heap_w8_update (λh. h(out := 1)) s2"
              have f23: "lframe (ptr_span out) s2 s3" unfolding s3_def by (rule lframe_heap_w8_upd0) simp
              have r3: "solver_rep s3 p cs" and sf3: "sfp s3 p = sfp s2 p"
                using solver_rep_frame[OF r2 f23] do1 sf2 by simp_all
              have st3: "sstep s1 p (ptr_span ptr ∪ ptr_span out) s3"
                by (rule sstepI[where B="{}", OF lframe_trans[OF f12 f23]]) (use sf3 sf2 in ‹auto simp: sfresh_def›)
              show ?thesis
                apply runs_to_vcg
                apply (simp_all add: rd)
                apply (rule runs_to_weaken[OF vs])
                apply simp
                apply runs_to_vcg
                using vo2 True trT r3 st3 eqv by (simp_all add: s2_def s3_def) blast+
            next
              case trF: False
              have st2: "sstep s1 p (ptr_span ptr ∪ ptr_span out) s2"
                by (rule sstepI[where B="{}", OF f12]) (use sf2 in ‹auto simp: sfresh_def›)
              have w2: "wfr p u s2" by (rule wfr_lframe2[OF f02 spd(1) spd(2)])
              have l2: "sloc s2 p (ptr_span out)"
                using sloc_after_stack[OF lo f02 _ sb] sf2 sf1 by simp
              show ?thesis
                apply runs_to_vcg
                apply (simp_all add: rd)
                apply (rule runs_to_weaken[OF vs])
                apply simp
                apply runs_to_vcg
                using vo2 True trF r2 st2 w2 l2 eqv by (simp_all add: s2_def) blast+
            qed
          qed
        qed
        done
    qed
    done
  show ?thesis using main unfolding vok_def tr_def .
qed

definition sat_post :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sat_post cs r p out res t ≡
     if ¬ failed cs ∧ r ∈ arefs (ar cs) then
       (case sat_scan cs (clits cs r) of
          None ⇒ res = Result 0 ∧ Dead t p
        | Some b ⇒ res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if b then 1 else 0))
     else res = Result 0 ∧ Dead t p"

lemma sstep_trans_sloc:
  assumes 1: "sstep s p X t" and 2: "sstep t p Y u" and sub: "Y ⊆ X" and loc: "sloc t p X"
  shows "sstep s p X u"
proof -
  obtain B1 where b1: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1 ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B1"
    using 1 by (auto simp: sstep_def)
  obtain B2 where b2: "sfresh t (sfp t p) B2" "lframe (sfp t p ∪ B2 ∪ Y) t u" "sfp u p ⊆ sfp t p ∪ B2"
    using 2 by (auto simp: sstep_def)
  have dX: "X ∩ B2 = {}" using b2(1) loc by (auto simp: sfresh_def sloc_def)
  have fr: "lframe (sfp s p ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) sub in blast)
  have sf: "sfresh s (sfp s p) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sfp s p ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sfp s p ∪ B1 ∪ X")
      case True
      moreover have "x ∉ X ∨ x ∈ B1" using x dX by blast
      ultimately show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sfp t p" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding sstep_def using fr sf b2(3) b1(3) by blast
qed

definition ok_lit :: "cst ⇒ lit ⇒ bool" where
  "ok_lit cs l ⟷ (0 ≤ l ∧ lit_var l < nv cs) ∧ ¬ lbool_eq (lit_value (ass cs) l) 0"

lemma ms_solver_satisfied'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_satisfied' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ sat_post cs r p out res t⦄"
proof -
  note G = clause_get(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have fl: "solver_fail' p ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ sat_post cs r p out res t⦄"
    if "failed cs ∨ r ∉ arefs (ar cs)"
  proof (rule solver_fail'_vcg0[OF rep])
    fix t assume d: "Dead t p" "sfp t p = sfp s p" "lframe (ptr_span p) s t"
    have "sstep s p (ptr_span out) t"
      by (rule sstepI[where B="{}", OF d(3)]) (use d(2) span_sfp[of p s] in ‹auto simp: sfresh_def›)
    then show "sstep s p (ptr_span out) t ∧ sat_post cs r p out (Result 0) t"
      using that d(1) by (auto simp: sat_post_def)
  qed
  show ?thesis
  proof (cases "failed cs ∨ r ∉ arefs (ar cs)")
    case True
    show ?thesis
    proof (cases "r ∈ arefs (ar cs)")
      case rin: True
      show ?thesis
        unfolding sat_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rin)
        apply runs_to_vcg
        using True rin fr fl[OF True] by simp_all
    next
      case rn: False
      show ?thesis
        unfolding sat_unf
        apply runs_to_vcg
        apply (simp_all add: vs G rn)
        apply runs_to_vcg
        using fl[OF True] by simp_all
    qed
  next
    case False
    then have nf: "¬ failed cs" and rin: "r ∈ arefs (ar cs)" by auto
    note C = clause_ptr[OF rep wf rin]
    let ?c = "cpt s (sar p) (ar cs) r"
    let ?L = "clits cs r"
    define SI where "SI = (λra t. sstep s p (ptr_span out) t ∧
       (∀i::64 word. ra = Result i ⟶ unat i ≤ length ?L ∧ (∀k<unat i. ok_lit cs (?L ! k)) ∧ solver_rep t p cs ∧
          wfr p s t ∧ IS_VALID(8 word) t out ∧ sloc t p (ptr_span out)) ∧
       (∀e::8 word. ra = Exn e ⟶ (e = 0 ∧ Dead t p ∧ sat_scan cs ?L = None) ∨
          (e = 1 ∧ solver_rep t p cs ∧ heap_w8 t out = 1 ∧ sat_scan cs ?L = Some True)))"
    show ?thesis
      unfolding sat_unf
      apply runs_to_vcg
      apply (simp_all add: vs G rin nf fr C(2,3))
      apply runs_to_vcg
        subgoal using fr nf by simp
       subgoal by (rule C(3))
      apply (rule runs_to_whileLoop_exn'[where I="SI" and R="measure (λ(i, t). length ?L - unat i)"])
          subgoal premises P for i u
          proof -
            have I: "unat i ≤ length ?L" "∀k<unat i. ok_lit cs (?L ! k)" "solver_rep u p cs" "sstep s p (ptr_span out) u"
              "wfr p s u" "IS_VALID(8 word) u out" "sloc u p (ptr_span out)"
              using P by (simp_all add: SI_def)
            have cu: "cpt s (sar p) (ar cs) r = cpt u (sar p) (ar cs) r" using I(5) by (simp add: wfr_def cpt_def)
            have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u (cpt s (sar p) (ar cs) r)))) = length ?L"
              using clause_cells(1)[OF clause_ptr(1)[OF I(3) wf rin]] cu by (simp add: clits_def)
            have k: "unat i < length ?L" using P sz by (simp add: word_less_nat_alt)
            note SA = sat_alloc_spec[OF I(3) wf rin cu k I(6) I(7)]
            have st: "sstep s p (ptr_span out) t" if "sstep u p (ptr_span out) t" for t
              by (rule sstep_trans_sloc[OF I(4) that subset_refl I(7)])
            have dr: "drop (unat i) ?L = ?L ! unat i # drop (Suc (unat i)) ?L" using k by (simp add: Cons_nth_drop_Suc)
            have sc: "sat_scan cs ?L = sat_scan cs (?L ! unat i # drop (Suc (unat i)) ?L)"
              using sat_scan_drop[of "unat i" ?L cs] I(1,2) dr by (simp add: ok_lit_def)
            have i1: "unat (i + 1) = Suc (unat i)"
              using unat_suc_64[OF k, of "MsIntVec_C.size_C (literals_C (heap_MsClause_C u (cpt s (sar p) (ar cs) r)))"] sz by simp
            show ?thesis
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF SA])
              subgoal premises Q for ra t
              proof -
                let ?l = "?L ! unat i"
                have stt: "sstep s p (ptr_span out) t" using Q st by blast
                show ?thesis
                proof (cases "0 ≤ ?l ∧ lit_var ?l < nv cs")
                  case False
                  have "sat_scan cs ?L = None" using sc False by simp
                  then show ?thesis using Q nf False stt by (simp add: SI_def)
                next
                  case vl: True
                  show ?thesis
                  proof (cases "lbool_eq (lit_value (ass cs) ?l) 0")
                    case True
                    have "sat_scan cs ?L = Some True" using sc vl True by simp
                    then show ?thesis using Q nf vl True stt by (simp add: SI_def)
                  next
                    case False
                    have okl: "ok_lit cs ?l" using vl False by (simp add: ok_lit_def)
                    have pre: "∀k<Suc (unat i). ok_lit cs (?L ! k)" using I(2) okl less_Suc_eq by auto
                    have R': "ra = Result ()" "solver_rep t p cs" "wfr p u t" "IS_VALID(8 word) t out" "sloc t p (ptr_span out)"
                      using Q nf vl False by simp_all
                    show ?thesis
                      using R' pre stt k i1 wfr_trans[OF I(5) R'(3)] by (simp add: SI_def)
                  qed
                qed
              qed
              done
          qed
          subgoal premises P for a u
          proof -
            have I: "unat a ≤ length ?L" "∀k<unat a. ok_lit cs (?L ! k)" "solver_rep u p cs" "sstep s p (ptr_span out) u"
              "wfr p s u" "IS_VALID(8 word) u out" "sloc u p (ptr_span out)"
              using P by (simp_all add: SI_def)
            have cu: "cpt s (sar p) (ar cs) r = cpt u (sar p) (ar cs) r" using I(5) by (simp add: wfr_def cpt_def)
            have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C u (cpt s (sar p) (ar cs) r)))) = length ?L"
              using clause_cells(1)[OF clause_ptr(1)[OF I(3) wf rin]] cu by (simp add: clits_def)
            have an: "unat a = length ?L" using P I(1) sz by (simp add: word_less_nat_alt)
            have sc: "sat_scan cs ?L = Some False"
              using sat_scan_drop[of "unat a" ?L cs] I(2) an by (simp add: ok_lit_def)
            define t' where "t' = heap_w8_update (λh. h(out := 0)) u"
            have f: "lframe (ptr_span out) u t'" unfolding t'_def by (rule lframe_heap_w8_upd0) simp
            have dj: "ptr_span out ∩ sfp u p = {}" using I(7) by (auto simp: sloc_def)
            have rt: "solver_rep t' p cs" and sft: "sfp t' p = sfp u p" using solver_rep_frame[OF I(3) f dj] by simp_all
            have st: "sstep u p (ptr_span out) t'" by (rule sstepI[where B="{}", OF f]) (use sft in ‹auto simp: sfresh_def›)
            have st': "sstep s p (ptr_span out) t'" by (rule sstep_trans_sloc[OF I(4) st subset_refl I(7)])
            show ?thesis
              apply simp
              apply runs_to_vcg
              using I(6) rt st' sc nf rin by (simp_all add: t'_def sat_post_def)
          qed
         subgoal premises P for a u
           using P nf rin by (auto simp: SI_def sat_post_def)
        subgoal by simp
       subgoal using rep vo lo by (simp add: SI_def)
      done
  qed
qed

lemma sat_scan_valid:
  "∀l∈set L. 0 ≤ l ∧ lit_var l < nv cs ⟹ sat_scan cs L = Some (∃l∈set L. lbool_eq (lit_value (ass cs) l) 0)"
  by (induction L) auto

corollary ms_solver_satisfied'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_satisfied' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧
     res = Result 1 ∧ solver_rep t p cs ∧ heap_w8 t out = (if sat_root cs r then 1 else 0)⦄"
proof -
  let ?c = "drop_refs R cs"
  note w = solver_wfD[OF wf]
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  have aw: "arena_wf (ar cs)" using wf_cwt_ok(2)[OF w(1) w(6) rdb] .
  have ok: "¬ failed cs" "r ∈ arefs (ar cs)" using wf_cwt_ok(1)[OF w(1) w(6) rdb] by (simp_all add: cwt_ok_def)
  have vl: "∀l∈set (clits cs r). valid_lit (nv cs) l" using W5_clause[OF w(6) rdb'] by simp
  have sc: "sat_scan cs (clits cs r) = Some (sat_root cs r)"
  proof -
    have "lbool_eq (lit_value (ass cs) l) 0 ⟷ true_lit cs l" if "l ∈ set (clits cs r)" for l
      using L_VAL(1)[OF w(1) w(2), of l] vl that by (simp add: true_lit_def)
    then show ?thesis using sat_scan_valid[of "clits cs r" cs] vl by (auto simp: valid_lit_def sat_root_def)
  qed
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_satisfied'_spec[OF rep aw vo lo]]) (use ok sc in ‹simp add: sat_post_def›)
qed

section ‹3.3.8 ‹ms_solver_remove_clause››

subsection ‹An address-taken ‹bool› local›

lemma w8_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_w8.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_w8.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_w8_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_w8_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_w8.stack_ptr_acquire_def)
qed

lemma w8_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_w8.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_w8_update (λh. h(p := ZERO(8 word))) u"
  have f1: "lframe (ptr_span p) u ?u'"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  have rv: "root_ptr_valid (heap_typing u) p" using root_ptr_valid_cong[OF f(3)] ty by simp
  let ?f = "stack_releases 1 p (heap_typing u)"
  have fx: "⋀x. ?f x = (if x ∈ ptr_span p then heap_typing s x else heap_typing u x)"
    using f(4) by (simp add: stack_releases_def override_on_def)
  have tf: "typing_frame (ptr_span p) (heap_typing u) ?f"
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ ptr_span p" then show "?f x = heap_typing u x" using fx by simp
  next
    fix r a
    assume v: "valid_root_footprint (heap_typing u) a r ∨ valid_root_footprint ?f a r"
       and c: "∃x ∈ {a ..+ size_td r}. ?f x ≠ heap_typing u x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "?f x ≠ heap_typing u x" by blast
    have xp: "x ∈ ptr_span p" using x(2) fx by (auto split: if_splits)
    from v show "{a ..+ size_td r} ⊆ ptr_span p"
    proof
      assume v1: "valid_root_footprint (heap_typing u) a r"
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(8 word))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(8 word))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(8 word)"
        using valid_root_footprint_disjnt_or_eq[OF v1 pr] by blast
      then show ?thesis by (simp add: size_of_tag)
    next
      assume v2: "valid_root_footprint ?f a r"
      have sb: "valid_root_footprint (heap_typing s) x (typ_uinfo_t TYPE(stack_byte))"
        using f(2) xp by (auto simp: stack_free_def root_ptr_valid_def)
      have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
      have "valid_root_footprint ?f x (typ_uinfo_t TYPE(stack_byte))"
        using valid_root_footprint_cong[OF sb, of ?f] fx xp sz1 by (simp add: intvl_def)
      moreover have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
        using x(1) sz1 by (auto simp: disjnt_def intvl_def)
      ultimately have "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)"
        using valid_root_footprint_disjnt_or_eq[OF v2] by blast
      then show ?thesis using xp sz1 by (simp add: intvl_def)
    qed
  qed
  have "lframe (ptr_span p) ?u' (?u'⦇heap_typing := ?f⦈)"
    by (rule lframe_typing_upd) (use tf in simp)
  then have L: "lframe (ptr_span p) u (?u'⦇heap_typing := ?f⦈)" using lframe_trans[OF f1] by fastforce
  have e1: "heap_typing_update (stack_releases 1 p) ?u' = ?u'⦇heap_typing := ?f⦈"
  proof -
    have "heap_typing_update g X = X⦇heap_typing := g (heap_typing X)⦈" for g X by (cases X) simp
    from this[of "stack_releases 1 p" ?u'] show ?thesis by simp
  qed
  have e2: "heap_w8.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_w8.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma w8_stack_wrapY:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(8 word) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_w8.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           sstep s p Y (heap_w8.stack_ptr_release 1 ptr t) ∧ R r (heap_w8.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w8.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w8_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(8 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_w8.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w8_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    then show "sstep s p Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

subsection ‹Pure effect›

text ‹‹remove_eff› with the reason reset taken from the computed lock flag ‹b›
  (‹locked cs r› in a well-formed state).›
definition rm_eff :: "cst ⇒ 32 word ⇒ bool ⇒ cst" where
  "rm_eff cs r b =
     (let cs1 = detach_eff cs r;
          cs2 = (if b then cs1⦇rsn := (rsn cs)[lit_var (clits cs r ! 0) := cref_undef]⦈ else cs1) in
      cs2⦇ar := (aupd (ar cs) r free_slot)⦇a_wasted := a_wasted (ar cs) + csize (cl cs r)⦈⦈)"

lemma remove_eff_rm: "remove_eff cs r = rm_eff cs r (locked cs r)"
  by (simp add: remove_eff_unfold rm_eff_def)

definition mark1 :: "aslot ⇒ aslot" where
  "mark1 s = s⦇s_cl := (s_cl s)⦇c_mark := 1⦈⦈"

lemma afree_mark1:
  assumes "arena_wf A" "r ∈ arefs A"
  shows "afree (aupd A r mark1) r = (aupd A r free_slot)⦇a_wasted := a_wasted A + csize (aclause A r)⦈"
proof -
  have i: "aidx (aupd A r mark1) r = aidx A r" by (rule aupd_props(1)) (use assms in ‹simp_all add: mark1_def›)
  have j: "aidx A r < length (a_slots A)" using aidx_props(1)[OF assms] .
  have c: "csize (aclause (aupd A r mark1) r) = csize (aclause A r)"
    using i j by (simp add: aclause_def aupd_def mark1_def csize_def)
  show ?thesis using i j c by (simp add: afree_def aupd_def mark1_def free_slot_def)
qed

subsection ‹‹clause->mark = 1››

lemma solver_rep_clause_mark_write:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and r: "r ∈ arefs (ar cs)"
  defines "c ≡ cpt s (sar p) (ar cs) r"
  defines "t ≡ heap_MsClause_C_map c (λ_. mark_C_update (λ_. 1) (heap_MsClause_C s c)) s"
  shows "solver_rep t p (cs⦇ar := aupd (ar cs) r mark1⦈) ∧ sstep s p {} t"
proof -
  let ?j = "aidx (ar cs) r"
  have j: "?j < length (a_slots (ar cs))" using aidx_props(1)[OF wf r] .
  note ar = solver_rep_arena[OF rep]
  have cr: "clause_rep s c (cl cs r)" using clause_ptr(1)[OF rep wf r] by (simp add: c_def)
  have fl: "clause_fields (heap_MsClause_C s c) (cl cs r)" using cr by (simp add: clause_rep_def)
  have cdef: "c = clause_of (acell s (sar p) ?j)" by (simp add: c_def cpt_def)
  have U: "arena_rep t (sar p) (aupd (ar cs) r mark1) ∧ arena_fp t (sar p) = arena_fp s (sar p)"
    unfolding t_def aupd_def mark1_def cdef
    by (rule arena_rep_clause_upd[OF ar j])
       (use fl in ‹simp_all add: cdef[symmetric] clause_fields_def cl_def aclause_def›)
  have sp: "ptr_span c ⊆ arena_fp s (sar p)"
    using arena_rep_cpt(2)[OF ar wf r] by (auto simp: c_def clause_fp_def)
  have fr: "lframe (ptr_span c) s t" unfolding t_def by (rule lframe_heap_MsClause_C_map0)
  have ded: "sded p s t" by (rule sd_eq_sded) (simp add: sd_eq_def t_def heap_MsClause_C_map_def)
  have R: "solver_rep t p (cs⦇ar := aupd (ar cs) r mark1⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
    by (rule solver_rep_upd_arena[OF rep fr _ _ _ _ _ ded, where B="{}" and X="{}"]) (use sp U in ‹auto simp: sfresh_def›)
  have "sstep s p {} t"
    by (rule sstepI[OF fr, of p "{}"]) (use sp cfp_sfp[of s p CAr] R in ‹auto simp: sfresh_def›)
  then show ?thesis using R by simp
qed

subsection ‹After ‹ms_solver_locked››

definition rm_tail where
  "rm_tail p r lp ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     clause ← gets_the (ms_arena_get' (sar p) r);
     condition (λs. heap_w8 s lp ≠ 0)
       (do {
          guard (λs. IS_VALID(MsClause_C) s clause);
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                   (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)))));
          x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                   (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause))))));
          ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
          ret'int'1 ← gets_the (ms_lit_var' ret'struct_MsLit_C'1);
          guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p ret'int'1));
          modify (λs. heap_w32_update (λh. h(MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p ret'int'1 := 0xFFFFFFFF)) s)
        })
       skip;
     guard (λs. IS_VALID(MsClause_C) s clause);
     modify (λs. heap_MsClause_C_map clause (λ_. mark_C_update (λ_. 1) (heap_MsClause_C s clause)) s);
     ret'_Bool'1 ← ms_arena_free' (sar p) r;
     condition (λs. ret'_Bool'1 = 0) (solver_fail' p) (return 1)
   }"

lemmas rm_unf = ms_solver_remove_clause'_def[folded rm_tail_def]

lemma arena_wf_mark1:
  assumes wf: "arena_wf A" and r: "r ∈ arefs A" and nx: "¬ a_xfield A"
  shows "arena_wf (aupd A r mark1)"
proof -
  let ?j = "aidx A r" and ?g = "λs. if s_freed s then csize (s_cl s) else 0"
  have j: "?j < length (a_slots A)" using aidx_props(1)[OF wf r] .
  have gm: "?g (mark1 x) = ?g x" for x by (simp add: mark1_def csize_def)
  have "map ?g (a_slots (aupd A r mark1)) = (map ?g (a_slots A))[?j := ?g (mark1 (a_slots A ! ?j))]"
    by (simp add: aupd_def map_update)
  also have "… = (map ?g (a_slots A))[?j := (map ?g (a_slots A)) ! ?j]" using gm j by simp
  also have "… = map ?g (a_slots A)" by (rule list_update_id)
  finally have "map ?g (a_slots (aupd A r mark1)) = map ?g (a_slots A)" .
  then have sf: "sum_freed (a_slots (aupd A r mark1)) = a_wasted A"
    using wf by (simp add: sum_freed_def arena_wf_def sum_freed_filter[unfolded sum_freed_def])
  have e: "(aupd A r mark1)⦇a_wasted := sum_freed (a_slots (aupd A r mark1))⦈ = aupd A r mark1"
    using sf by (simp add: aupd_def)
  have "arena_wf ((aupd A r mark1)⦇a_wasted := sum_freed (a_slots (aupd A r mark1))⦈)"
    by (rule arena_wf_aupd[OF wf r nx]) (simp_all add: mark1_def)
  then show ?thesis unfolding e .
qed

definition rm_fin where
  "rm_fin p r c ≡ do {
     guard (λs. IS_VALID(MsClause_C) s c);
     modify (λs. heap_MsClause_C_map c (λ_. mark_C_update (λ_. 1) (heap_MsClause_C s c)) s);
     ret'_Bool'1 ← ms_arena_free' (sar p) r;
     condition (λs. ret'_Bool'1 = 0) (solver_fail' p) (return 1)
   }"

lemmas rm_tail_alt = rm_tail_def[folded rm_fin_def]

lemma rm_fin_spec:
  assumes rep: "solver_rep u p cs" and wf: "arena_wf (ar cs)" and rin: "r ∈ arefs (ar cs)" and nx: "¬ a_xfield (ar cs)"
    and c: "c = cpt u (sar p) (ar cs) r"
  defines "A' ≡ aupd (ar cs) r mark1"
  shows "rm_fin p r c ∙ u ⦃λres t. sstep u p {} t ∧
     (if free_ok A' r then res = Result 1 ∧ solver_rep t p (cs⦇ar := afree A' r⦈) else res = Result 0 ∧ Dead t p)⦄"
proof -
  note M = solver_rep_clause_mark_write[OF rep wf rin, folded c]
  define u1 where "u1 = heap_MsClause_C_map c (λ_. mark_C_update (λ_. 1) (heap_MsClause_C u c)) u"
  have R1: "solver_rep u1 p (cs⦇ar := A'⦈)" and st1: "sstep u p {} u1" using M by (simp_all add: u1_def A'_def)
  have wf': "arena_wf (ar (cs⦇ar := A'⦈))" using arena_wf_mark1[OF wf rin nx] by (simp add: A'_def)
  note F = ms_arena_free'_solver[OF R1 wf', of r]
  have fl: "solver_fail' p ∙ u1 ⦃λr t. r = Result 0 ∧ Dead t p ∧ sstep u1 p {} t⦄"
    by (rule runs_to_weaken[OF solver_fail'_solver[OF R1, of "{}"]]) simp
  show ?thesis
    unfolding rm_fin_def
    apply runs_to_vcg
     apply (rule clause_ptr(3)[OF rep wf rin, folded c])
    apply (fold u1_def)
    apply (rule runs_to_weaken[OF F])
    apply (simp split: if_splits)
     apply (blast intro: sstep_trans[OF st1])
    apply (rule runs_to_weaken[OF fl])
    using sstep_trans[OF st1] by blast
qed

lemma rm_tail_spec:
  fixes lp :: "8 word ptr"
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and rin: "r ∈ arefs (ar cs)" and nx: "¬ a_xfield (ar cs)"
    and ne: "clits cs r ≠ []" and l0: "0 ≤ clits cs r ! 0" "lit_var (clits cs r ! 0) < length (rsn cs)"
  defines "cs2 ≡ (if heap_w8 s lp ≠ 0 then cs⦇rsn := (rsn cs)[lit_var (clits cs r ! 0) := cref_undef]⦈ else cs)"
  defines "A' ≡ aupd (ar cs) r mark1"
  shows "rm_tail p r lp ∙ s ⦃λres t. sstep s p {} t ∧
     (if free_ok A' r then res = Result 1 ∧ solver_rep t p (cs2⦇ar := afree A' r⦈) else res = Result 0 ∧ Dead t p)⦄"
proof -
  note G = clause_get(2)[OF rep wf, of r]
  note C = clause_ptr[OF rep wf rin] and CC = clause_cells[OF clause_ptr(1)[OF rep wf rin]]
  let ?c = "cpt s (sar p) (ar cs) r"
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  show ?thesis
  proof (cases "heap_w8 s lp ≠ 0")
    case False
    have e: "cs2 = cs" using False by (simp add: cs2_def)
    note F = rm_fin_spec[OF rep wf rin nx refl, folded A'_def]
    show ?thesis
      unfolding rm_tail_alt
      apply runs_to_vcg
      apply (simp_all add: vs G rin False)
      apply runs_to_vcg
      apply (simp_all add: False)
      apply (rule runs_to_weaken[OF F])
      using e by simp
  next
    case True
    let ?L = "clits cs r"
    let ?v = "lit_var (?L ! 0)"
    have l0': "0 < length (c_lits (cl cs r))" using ne by (simp add: clits_def)
    have rg: "- 2147483648 ≤ ?L ! 0" "?L ! 0 ≤ 2147483647" using CC(4)[OF l0'] by (simp_all add: clits_def)
    have x0: "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))) = ?L ! 0"
      using CC(3)[OF l0'] sint_woi[OF rg] by (simp add: clits_def)
    have vx: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))"
      using CC(2)[OF l0'] by simp
    have lf: "lit_of (ms_lit_from_int' (?L ! 0)) = ?L ! 0" by (rule ms_lit_from_int'_spec[OF rg])
    have lv: "ms_lit_var' (ms_lit_from_int' (?L ! 0)) s' = Some (int ?v)" for s'
      using ms_lit_var'_spec[of "ms_lit_from_int' (?L ! 0)" s'] lf l0(1) by simp
    have k0: "0 ≤ int ?v" by simp
    have kv: "nat (int ?v) < length (cget CReasons cs)" using l0(2) by simp
    define cell where "cell = MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p int ?v"
    define s3 where "s3 = heap_w32_update (λh. h(cell := 0xFFFFFFFF)) s"
    note W = solver_rep_cvec_set[OF rep k0 kv, where y="0xFFFFFFFF", folded cell_def s3_def]
    let ?cs' = "rsn_update (λxs. xs[?v := cref_undef]) cs"
    have R3: "solver_rep s3 p ?cs'" and st3: "sstep s p {} s3" and vc: "IS_VALID(32 word) s cell"
      using W by (simp_all add: cref_undef_def s3_def)
    have cr: "cref.rep s (cvp p CReasons) (rsn cs)" using solver_rep_cvec[OF rep, of CReasons] by simp
    have kc: "?v < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p CReasons)))"
      using cref.rep_cap[OF cr] l0(2) by simp
    have csp: "ptr_span cell ⊆ cblk s p (CC CReasons)"
      using cref.rep_cell_span[OF kc] cref_blk_cblk[OF cr] by (simp add: cell_def)
    have dsa: "ptr_span (sar p) ∩ ptr_span cell = {}"
      using csp solver_rep_cblk_span[OF rep, of "CC CReasons"] sar_span[of p] by blast
    have L3: "lframe (ptr_span cell) s s3" unfolding s3_def by (rule lframe_heap_w32_upd0) simp
    have ha3: "heap_MsArena_C s3 (sar p) = heap_MsArena_C s (sar p)" by (rule heap_MsArena_C_lframe[OF L3 dsa])
    have c3: "?c = cpt s3 (sar p) (ar ?cs') r" using ha3 by (simp add: cpt_def)
    have arE: "ar ?cs' = ar cs" by (cases cs) simp
    have wf3: "arena_wf (ar ?cs')" and rin3: "r ∈ arefs (ar ?cs')" and nx3: "¬ a_xfield (ar ?cs')"
      using wf rin nx arE by simp_all
    note F = rm_fin_spec[OF R3 wf3 rin3 nx3 c3]
    have e: "cs2 = ?cs'" using True by (cases cs) (simp add: cs2_def)
    have s3e: "heap_w32_update (λa. a(MsCRefVec_C.data_C (heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?v := 0xFFFFFFFF)) s = s3"
      by (simp add: s3_def cell_def)
    show ?thesis
      unfolding rm_tail_alt
      apply runs_to_vcg
      apply (simp_all add: vs G rin True)
      apply runs_to_vcg
      apply (simp_all add: C(3) x0 vx lv)
       apply runs_to_vcg
       apply (simp_all add: s3e)
        using vc apply (simp add: cell_def)
       apply (rule runs_to_weaken[OF F[unfolded arE, folded A'_def]])
       using e sstep_trans[OF st3] apply (auto simp: A'_def)[1]
      using True by simp
  qed
qed


subsection ‹The specification›

definition rm_ok :: "cst ⇒ 32 word ⇒ bool" where
  "rm_ok cs r ⟷ cwt_ok cs r ∧ lk_ok cs r ∧ free_ok (aupd (ar cs) r mark1) r"

definition rm_post :: "cst ⇒ 32 word ⇒ MsSolver_C ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "rm_post cs r p res t ≡
     (res = Result 1 ∧ rm_ok cs r ∧ solver_rep t p (rm_eff cs r (lk_val cs r))) ∨ (res = Result 0 ∧ Dead t p)"

lemma rm_post_frame: "rm_post cs r p rv t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ rm_post cs r p rv t'"
  unfolding rm_post_def using solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] by blast

lemma rm_post_rep: "rm_post cs r p rv t ⟹ ∃c. solver_rep t p c"
  unfolding rm_post_def Dead_def by blast

lemma rm_eff_tail:
  assumes "arena_wf (ar cs)" "r ∈ arefs (ar cs)"
  shows "(if b then (detach_eff cs r)⦇rsn := (rsn (detach_eff cs r))[lit_var (clits (detach_eff cs r) r ! 0) := cref_undef]⦈
          else detach_eff cs r)⦇ar := afree (aupd (ar (detach_eff cs r)) r mark1) r⦈ = rm_eff cs r b"
  using afree_mark1[OF assms] by (simp add: rm_eff_def cl_def)

lemma ms_solver_remove_clause'_spec:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and nx: "¬ a_xfield (ar cs)"
    and lr: "length (rsn cs) = nv cs"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧ rm_post cs r p res t⦄"
  unfolding rm_unf
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF ms_solver_detach_clause'_spec[OF rep wf, of r 0]])
  subgoal premises D for ra t1
  proof -
    have st1: "sstep s p {} t1" and dp: "det_post cs r 0 p ra t1" using D by simp_all
    show ?thesis
    proof (cases "ra = Result 1 ∧ cwt_ok cs r")
      case False
      have d0: "ra = Result 0 ∧ Dead t1 p"
      proof (cases "cwt_ok cs r")
        case True
        then have "(ra = Result 1 ∧ solver_rep t1 p (detach_eff cs r)) ∨ (ra = Result 0 ∧ Dead t1 p)"
          using dp unfolding det_post_def by simp
        then show ?thesis using False True by blast
      next
        case F2: False
        then show ?thesis using dp unfolding det_post_def by simp
      qed
      show ?thesis
        apply (simp add: d0)
        apply runs_to_vcg
        using d0 st1 by (simp add: rm_post_def)
    next
      case True
      let ?c1 = "detach_eff cs r"
      have R1: "solver_rep t1 p ?c1" using dp True by (simp add: det_post_def)
      have ok: "cwt_ok cs r" using True by simp
      have wf1: "arena_wf (ar ?c1)" and lr1: "length (rsn ?c1) = nv ?c1" and nx1: "¬ a_xfield (ar ?c1)"
        and rin1: "r ∈ arefs (ar ?c1)"
        using wf lr nx ok by (simp_all add: cwt_ok_def)
      show ?thesis
        apply (simp add: True del: One_nat_def)
        apply (rule w8.runs_to_with_fresh_stack_ptr(1))
        subgoal premises A for d ptr vs
          apply (rule runs_to_weaken[OF w8_stack_wrapY[OF R1 A(1), where Y="{}" and R="rm_post cs r p"]])
            defer
            apply (erule (2) rm_post_frame)
           using sstep_trans[OF st1] apply blast
          subgoal premises P for s1
          proof -
            have r1: "solver_rep s1 p ?c1" and v1: "IS_VALID(8 word) s1 ptr" and lo1: "sloc s1 p (ptr_span ptr)"
              using P by simp_all
            note LK = ms_solver_locked'_spec[OF r1 wf1 lr1 v1 lo1, of r]
            show ?thesis
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF LK])
              subgoal premises Q for r2 t2
              proof -
                have st2: "sstep s1 p (ptr_span ptr) t2" and ty2: "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing s1 x"
                  and lp: "lk_post ?c1 r p ptr r2 t2" using Q by simp_all
                show ?thesis
                proof (cases "lk_ok ?c1 r")
                  case False
                  then have "r2 = Result 0 ∧ Dead t2 p" using lp by (simp add: lk_post_def)
                  then show ?thesis
                    apply simp
                    apply runs_to_vcg
                    using st2 ty2 by (auto simp: rm_post_def Dead_def)
                next
                  case lk: True
                  have R2: "solver_rep t2 p ?c1" and r21: "r2 = Result 1"
                    and hw: "heap_w8 t2 ptr = (if lk_val ?c1 r then 1 else 0)" using lp lk by (simp_all add: lk_post_def)
                  have ne: "clits ?c1 r ≠ []" and l0: "0 ≤ clits ?c1 r ! 0" "lit_var (clits ?c1 r ! 0) < length (rsn ?c1)"
                    using lk lr1 by (simp_all add: lk_ok_def)
                  note T = rm_tail_spec[OF R2 wf1 rin1 nx1 ne l0, of ptr]
                  have rin: "r ∈ arefs (ar cs)" using ok by (simp add: cwt_ok_def)
                  have lkv: "lk_val ?c1 r = lk_val cs r" by (simp add: lk_val_def)
                  have lko: "lk_ok cs r" using lk by (simp add: lk_ok_def)
                  have hb: "(heap_w8 t2 ptr ≠ 0) = lk_val cs r" using hw lkv by simp
                  note E = rm_eff_tail[OF wf rin, of "lk_val cs r"]
                  show ?thesis
                    apply (simp add: r21)
                    apply (rule runs_to_weaken[OF T])
                    subgoal premises U for r3 t3
                    proof -
                      have st3: "sstep t2 p {} t3" using U by simp
                      note L = lstep_trans[OF st2 ty2 st3 lo1]
                      show ?thesis
                        using U L E hb ok lko by (auto simp: rm_post_def rm_ok_def Dead_def split: if_splits)
                    qed
                    done
                qed
              qed
              done
          qed
          done
        done
    qed
  qed
  done

lemma wf_lk_val:
  assumes wf: "solver_wf (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
  shows "lk_val cs r ⟷ locked cs r"
proof -
  note w = solver_wfD[OF wf]
  have rdb': "r ∈ db_refs (drop_refs R cs)" using rdb by simp
  note L = W5_l01[OF w(6) rdb', simplified]
  have tl: "lbool_eq (lit_value (ass cs) (clits cs r ! 0)) 0 ⟷ true_lit cs (clits cs r ! 0)"
    using L_VAL(1)[OF w(1) w(2), of "clits cs r ! 0"] L(3) by (simp add: true_lit_def)
  have nu: "r ≠ cref_undef" using W5_db_ref_ne_undef[OF w(6) rdb'] .
  show ?thesis using tl nu by (auto simp: lk_val_def locked_def)
qed

corollary ms_solver_remove_clause'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf (drop_refs R cs)" and rdb: "r ∈ db_refs cs" "r ∉ R"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (remove_eff cs r) ∧ α (remove_eff cs r) = α cs ∧
       solver_wf (drop_refs (insert r R) (remove_eff cs r))) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  note w = solver_wfD[OF wf]
  have aw: "arena_wf (ar cs)" using wf_cwt_ok(2)[OF w(1) w(6) rdb] .
  have nx: "¬ a_xfield (ar cs)" using w(6) by (simp add: W5_def)
  have lr: "length (rsn cs) = nv cs" using w(1) by (simp add: W0_def)
  have e: "rm_eff cs r (lk_val cs r) = remove_eff cs r" using wf_lk_val[OF wf rdb] by (simp add: remove_eff_rm)
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_remove_clause'_spec[OF rep aw nx lr]])
       (use e remove_wf[OF wf rdb lk] in ‹auto simp: rm_post_def›)
qed

end
