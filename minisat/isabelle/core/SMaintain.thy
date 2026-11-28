(* SIMP_PLAN WP4 class (c), SMaintain: ms_solver_simplify on the embedded
   base solver during the simplifier phase, under swf H R X Z
   (theories/Simp_State.thy) instead of solver_wf.

   C behaviour followed (c/minisat_maintain.c:116-145, c/minisat_simp.c):
     - ms_simp_init sets base.remove_satisfied = false, so in the simp phase
       ms_solver_simplify runs ms_solver_remove_satisfied only on the
       learnts; its removals are strict (ms_solver_remove_clause, the clause
       is also dropped from the vector), not the simp lazy removal.  The
       clauses pass (remove_satisfied = true) is covered when R = {}.
     - check_garbage dispatches through the collect hook to
       ms_simp_garbage_collect (SGC2: ms_solver_check_garbage'_hook); the
       simp collection is a hypothesis of the main theorem (its spec is
       SGC3's work), so the result is parametric in it.

   Copies (with swf for solver_wf) of core/Maintain.thy (remove_satisfied
   loop), core/Maintain2.thy (simplify prefix) and core/Maintain4.thy
   (simplify tail). *)
theory SMaintain
  imports SPropagate SGC2 "MiniSat_AC2.Maintain4"
begin

section ‹Strict removal of a database clause under ‹swf››

lemma SD_BD_comm: "SD R (BD D c) = BD D (SD R c)"
  by (simp add: Simp_State.drop_refs_def BCP_Steps.drop_refs_def conj_commute)

lemma SD_eq_BD:
  assumes "R ∩ set (lrn c) = {}" shows "SD R c = BD R c"
proof -
  have "filter (λr. r ∉ R) (lrn c) = lrn c" unfolding filter_id_conv using assms by blast
  then show ?thesis by (simp add: Simp_State.drop_refs_def BCP_Steps.drop_refs_def)
qed

lemma BD_cl: "cl (BD D c) = cl c" "clits (BD D c) = clits c"
  by (simp_all add: BCP_Steps.drop_refs_def cl_def clits_def fun_eq_iff)

text ‹‹ms_solver_remove_clause› followed by dropping the reference from its
  vector (as ‹ms_solver_remove_satisfied› does), for a database clause that
  is not lazily removed: ‹R›, ‹X›, ‹Z› are kept.›
theorem remove_swf_strict:
  assumes w: "swf H R X Z cs" and rdb: "r ∈ db_refs cs" and rR: "r ∉ R"
    and lk: "locked cs r ⟹ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "swf H R X Z (BD {r} (remove_eff cs r))"
proof -
  note W = swfD[OF w]
  have W5: "SW5 R X Z cs" by (rule W(6))
  let ?d = "BD R cs" and ?c = "remove_eff cs r"
  have e: "SD R cs = ?d" by (rule SW5_SD_BD[OF W5])
  note C = SW5_clause[OF W5 rdb rR] and V = SW5_l01(3,4)[OF W5 rdb rR]
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF W5])
  have dis0: "distinct (cls cs @ lrn cs)" "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" "∀r∈set (lrn cs). c_learnt (cl cs r)"
    using W5 by (simp_all add: SW5_def)
  have dis: "distinct (cls ?d @ lrn ?d)" "∀r∈set (cls ?d). ¬ c_learnt (cl ?d r)" "∀r∈set (lrn ?d). c_learnt (cl ?d r)"
    using distinct_filter_append[OF dis0(1)] dis0(2,3) by auto
  have Rl: "R ∩ set (lrn cs) = {}" by (rule SW5_R_lrn[OF W5])
  have eX: "SD R (BD {r} ?c) = BD {r} (remove_eff ?d r)"
  proof -
    have "SD R ?c = BD R ?c" by (rule SD_eq_BD) (use Rl in simp)
    then show ?thesis by (simp add: SD_BD_comm remove_eff_drop)
  qed
  have lkd: "locked ?d r ⟹ lv ?d (lit_var (clits ?d r ! 0)) = 0"
    using lk by (simp add: locked_def true_lit_def lv_def)
  have W0d: "W0 ?d" using W(1) W0_cong[of ?d cs] by simp
  have W1d: "W1 ?d" "W2 ?d" "W3 ?d" "W8 ?d" "W9 ?d"
    using W W1_cong[of ?d cs] W2_cong[of ?d cs] W3_cong[of ?d cs] W8_cong[of ?d cs] bcp_W9_cong[of ?d cs]
    by simp_all
  have rdb': "r ∈ db_refs ?d" using rdb rR by simp
  note RC = remove_core[OF W0d W1d(1,2,3) W(5)[unfolded e] W(7)[unfolded e] W(9)[unfolded e] W1d(4,5)
      W(12)[unfolded e] rdb' _ _ _ _ dis lkd, simplified]
  have core: "W0 (SD R (BD {r} ?c))" "W1 (SD R (BD {r} ?c))" "W2 (SD R (BD {r} ?c))"
    "W3 (SD R (BD {r} ?c))" "W4 (SD R (BD {r} ?c))" "W6 (SD R (BD {r} ?c))" "W7 (SD R (BD {r} ?c))"
    "W8 (SD R (BD {r} ?c))" "W9 (SD R (BD {r} ?c))" "W10 (SD R (BD {r} ?c))"
    unfolding eX using RC aw C V by simp_all
  have bk: "W0 (BD {r} ?c)" "W1 (BD {r} ?c)" "W2 (BD {r} ?c)" "W3 (BD {r} ?c)" "W8 (BD {r} ?c)" "W9 (BD {r} ?c)"
    using core W0_cong[of "SD R (BD {r} ?c)" "BD {r} ?c"] W1_cong[of "SD R (BD {r} ?c)" "BD {r} ?c"]
      W2_cong[of "SD R (BD {r} ?c)" "BD {r} ?c"] W3_cong[of "SD R (BD {r} ?c)" "BD {r} ?c"]
      W8_cong[of "SD R (BD {r} ?c)" "BD {r} ?c"] bcp_W9_cong[of "SD R (BD {r} ?c)" "BD {r} ?c"]
    by simp_all
  ― ‹SW5›
  have arr: "r ∈ arefs (ar cs)" and alr: "alive (ar cs) r" using C by simp_all
  note RA = remove_alive_w2[OF aw arr]
  note P = aupd_props_w2[of free_slot "ar cs" r, OF _ aw arr, simplified]
  have nf: "¬ s_freed (a_slots (ar cs) ! aidx (ar cs) r)" using alr by (simp add: alive_def)
  have arc: "ar ?c = (aupd (ar cs) r free_slot)⦇a_wasted := a_wasted (ar cs) + csize (cl cs r)⦈" by simp
  have awc: "arena_wf' (ar ?c)"
    unfolding arc
    by (rule arena_wf'_aupd_x[OF aw arr]) (simp_all add: sum_freed_free_w2[OF aw arr nf] cl_def free_slot_def)
  have s0: "a_slots (ar cs) ! aidx (ar cs) r ∈ set (a_slots (ar cs))" by (rule aupd_slot_mem_w2[OF aw arr])
  have setc: "set (a_slots (ar ?c)) ⊆ insert (free_slot (a_slots (ar cs) ! aidx (ar cs) r)) (set (a_slots (ar cs)))"
    using aupd_set[of "ar cs" r free_slot] by simp
  have clr: "cl ?c r' = cl cs r'" if "r' ∈ arefs (ar cs)" "r' ≠ r" for r' using RA(3) that .
  have alive_iff: "alive (ar ?c) r' ⟷ alive (ar cs) r' ∧ r' ≠ r" for r' by (rule RA(2))
  have S: "arena_wf' (ar cs)" "∀s∈set (a_slots (ar cs)). ¬ s_reloced s"
    "R ⊆ set (cls cs)" "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r"
    "{r. alive (ar cs) r} = db_refs (SD R cs) ∪ X ∪ Z"
    "X ∩ Z = {}" "X ∩ db_refs cs = {}" "Z ∩ db_refs cs = {}"
    "∀r∈db_refs (SD R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
    "∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0"
    "∀s∈set (a_slots (ar cs)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    using W5 unfolding SW5_def by (simp_all only:) (elim conjE, assumption)+
  have xz: "r ∉ X" "r ∉ Z" using S(7,8) rdb by blast+
  let ?e = "BD {r} ?c"
  have dbc: "db_refs (SD R ?e) = db_refs (SD R cs) - {r}"
    by (auto simp: db_refs_drop db_refs_def BCP_Steps.drop_refs_def)
  have aref_db: "r' ∈ arefs (ar cs)" if "r' ∈ db_refs (SD R cs) ∪ X ∪ Z" for r'
    using S(5) that by (auto simp: alive_def)
  have aref_cls: "r' ∈ arefs (ar cs)" if "r' ∈ set (cls cs) ∪ set (lrn cs)" for r'
    using that S(4) aref_db[of r'] by (cases "r' ∈ R") (auto simp: db_refs_drop db_refs_def)
  have cle: "cl ?e = cl ?c" "clits ?e = clits ?c" by (rule BD_cl)+
  have SW5c: "SW5 R X Z ?e"
    unfolding SW5_def
  proof (intro conjI)
    show "arena_wf' (ar ?e)" using awc by simp
    show "∀s∈set (a_slots (ar ?e)). ¬ s_reloced s" using setc S(2) s0 by auto
    show "distinct (cls ?e @ lrn ?e)" using distinct_filter_append[OF dis0(1)] by (simp add: BCP_Steps.drop_refs_def)
    show "R ⊆ set (cls ?e)" using S(3) rR by (auto simp: BCP_Steps.drop_refs_def)
    show "∀r'∈R. r' ∈ arefs (ar ?e) ∧ ¬ alive (ar ?e) r'" using RA(1) alive_iff S(4) arr by auto
    show "{r'. alive (ar ?e) r'} = db_refs (SD R ?e) ∪ X ∪ Z"
      unfolding dbc using alive_iff S(5) xz by auto
    show "X ∩ Z = {}" using S(6) .
    show "X ∩ db_refs ?e = {}" "Z ∩ db_refs ?e = {}" using S(7,8) by (auto simp: db_refs_def BCP_Steps.drop_refs_def)
    show "∀r'∈set (cls ?e). ¬ c_learnt (cl ?e r')"
      using dis0(2) clr aref_cls unfolding cle by (auto simp: BCP_Steps.drop_refs_def)
    show "∀r'∈set (lrn ?e). c_learnt (cl ?e r')"
      using dis0(3) clr aref_cls unfolding cle by (auto simp: BCP_Steps.drop_refs_def)
    show "∀r'∈db_refs (SD R ?e). 2 ≤ length (clits ?e r') ∧ distinct (map lit_var (clits ?e r')) ∧
                     (∀l∈set (clits ?e r'). valid_lit (nv ?e) l) ∧ c_mark (cl ?e r') = 0"
      unfolding dbc using S(9) clr aref_db by (auto simp: clits_def)
    show "∀r'∈X. length (clits ?e r') = 1 ∧ ¬ c_learnt (cl ?e r') ∧ c_mark (cl ?e r') = 0"
    proof
      fix r' assume x: "r' ∈ X"
      then have "cl ?c r' = cl cs r'" using clr aref_db xz by blast
      then show "length (clits ?e r') = 1 ∧ ¬ c_learnt (cl ?e r') ∧ c_mark (cl ?e r') = 0"
        using S(10) x by (simp add: clits_def)
    qed
    show "∀s∈set (a_slots (ar ?e)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume "s ∈ set (a_slots (ar ?e))"
      with setc have "s = free_slot (a_slots (ar cs) ! aidx (ar cs) r) ∨ s ∈ set (a_slots (ar cs))" by (metis insertE subsetD BCP_Steps.drop_refs_sel(1))
      then show "(s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1" using S(11) by auto
    qed
  qed
  ― ‹SWX, SW11›
  have lw: "length (cst.wl cs) = 2 * nv cs" using W(1) by (simp add: W0_def)
  have ab: "nat (lit_neg (clits cs r ! 0)) < length (cst.wl cs)" "nat (lit_neg (clits cs r ! 1)) < length (cst.wl cs)"
    using valid_lit_neg_idx(1)[OF V(1)] valid_lit_neg_idx(1)[OF V(2)] lw by simp_all
  have SWXc: "SWX (X ∪ Z) ?e" using W(8) detach_wl(1)[OF ab] by (simp add: SWX_def)
  have SW11c: "SW11 H ?e" using W(13) by (simp add: SW11_def)
  show ?thesis using bk core(5,6,7,10) SW5c SWXc SW11c by (simp add: swf_def)
qed

theorem remove_all_swf:
  assumes w: "swf H R X Z cs" and d: "distinct rs" and sub: "set rs ⊆ db_refs cs - R"
    and lk: "∀r∈set rs. locked cs r ⟶ lv cs (lit_var (clits cs r ! 0)) = 0"
  shows "swf H R X Z (remove_all cs rs)"
  using d sub lk
proof (induction rs rule: rev_induct)
  case Nil
  then show ?case using w by (simp add: remove_all_def)
next
  case (snoc r rs)
  let ?c = "foldl remove_eff cs rs"
  have IH: "swf H R X Z (BD (set rs) ?c)" using snoc by (simp add: remove_all_def)
  have r: "r ∈ db_refs (BD (set rs) ?c)" "r ∉ R" using snoc.prems by auto
  have nu: "r ≠ cref_undef" using swf_ref_ne_undef[OF w, of r] snoc.prems by auto
  have rr: "r ∈ set (rs @ [r])" by simp
  have l: "locked cs r ⟶ lv cs (lit_var (clits cs r ! 0)) = 0" by (rule bspec[OF snoc.prems(3) rr])
  have l2: "lv ?c (lit_var (clits ?c r ! 0)) = 0" if "locked ?c r"
    unfolding foldl_remove_lv foldl_remove_sel(19) by (rule mp[OF l foldl_remove_locked[OF nu that]])
  have l3: "lv (BD (set rs) ?c) (lit_var (clits (BD (set rs) ?c) r ! 0)) = 0" if "locked (BD (set rs) ?c) r"
    using l2 that by (simp add: locked_def true_lit_def lv_def)
  have e: "remove_all cs (rs @ [r]) = BD {r} (remove_eff (BD (set rs) ?c) r)"
    by (simp add: remove_all_snoc remove_eff_drop BCP_Steps.drop_refs_insert[of r "set rs"])
  show ?case unfolding e by (rule remove_swf_strict[OF IH r l3])
qed

text ‹‹remove_satisfied› on the learnts (the simp phase: ‹remove_satisfied =
  false›), or on the original clauses when no clause is lazily removed.›
theorem remove_satisfied_swf:
  assumes w: "swf H R X Z cs" and d0: "dl cs = 0" and lr: "¬ lr ⟹ R = {}"
  shows "swf H R X Z (remove_satisfied_eff cs lr)"
  unfolding remove_satisfied_eff_def
proof (rule remove_all_swf[OF w])
  note W = swfD[OF w]
  have dis: "distinct (cls cs @ lrn cs)" and Rl: "R ∩ set (lrn cs) = {}"
    using W(6) SW5_R_lrn[OF W(6)] by (simp_all add: SW5_def)
  show "distinct (rs_removed cs lr)"
    using dis by (simp add: rs_removed_def roots_of_def)
  show "set (rs_removed cs lr) ⊆ db_refs cs - R"
    using Rl lr by (auto simp: rs_removed_def roots_of_def db_refs_def)
  show "∀r∈set (rs_removed cs lr). locked cs r ⟶ lv cs (lit_var (clits cs r ! 0)) = 0"
    using dl0_lv[OF W(3) d0] by (auto simp: locked_def true_lit_def)
qed

section ‹‹ms_solver_remove_clause› keeps the root-vector headers (‹arena_wf'›)›

text ‹Copy of ‹ms_solver_detach_clause'_hdr› (Maintain.thy:195) with the
  ‹arena_wf'› lemmas of Arena_Wf2.›
lemma ms_solver_detach_clause'_hdr_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
  shows "ms_solver_detach_clause' p r 0 ∙ s ⦃λres t. sstep s p {} t ∧ det_post cs r 0 p res t ∧
           (res = Result 1 ⟶ hdr t p f = hdr s p f)⦄"
  unfolding det_unf
proof (rule two_cells_wrapL[OF rep])
  show "⋀X rv t t'. det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = hdr s p f) ⟹ lframe X t t' ⟹
          X ∩ sfp t p = {} ⟹ det_post cs r 0 p rv t' ∧ (rv = Result 1 ⟶ hdr t' p f = hdr s p f)"
    by (rule det_hdr_frame)
  show "⋀rv t. det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = hdr s p f) ⟹ ∃c. solver_rep t p c"
    using det_post_rep by blast
next
  fix a b :: "64 word ptr" and s2
  assume rep2: "solver_rep s2 p cs" and rva: "root_ptr_valid (heap_typing s2) a" and rvb: "root_ptr_valid (heap_typing s2) b"
    and lX: "sloc s2 p (ptr_span a ∪ ptr_span b)" and dab: "ptr_span a ∩ ptr_span b = {}"
    and fr2: "lframe (ptr_span a ∪ ptr_span b) s s2"
  let ?X = "ptr_span a ∪ ptr_span b"
  have va: "IS_VALID(64 word) s2 a" and vb: "IS_VALID(64 word) s2 b"
    using core.root_ptr_valid_ptr_valid[OF rva] core.root_ptr_valid_ptr_valid[OF rvb] by simp_all
  have da: "ptr_span a ∩ sfp s2 p = {}" and db: "ptr_span b ∩ sfp s2 p = {}" using lX by (auto simp: sloc_def)
  have h2: "hdr s2 p f = hdr s p f"
    by (rule hdr_lframe[OF fr2]) (use da db span_sfp[of p s2] in blast)
  have cw: "clause_watches' p r a b ∙ s2 ⦃λres t. heap_typing t = heap_typing s2 ∧
       (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF clause_watches'_typing ms_clause_watches'_spec_w2[OF rep2 wf va vb da db dab]])
  show "(do { ret'_Bool'1 ← clause_watches' p r a b;
              condition (λs. ret'_Bool'1 = 0) (return 0)
                (do { guard (λs. IS_VALID(MsSolver_C) s p);
                      clause ← gets_the (ms_arena_get_const' (sar p) r);
                      lists ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s p)));
                      finally (do { condition (λs. (0::8 word) ≠ 0) (strict_blk p r lists a b) (lazy_blk p lists a b);
                                    guard (λs. IS_VALID(MsClause_C) s clause);
                                    liftE (ctr_blk p clause);
                                    throw 1 }) }) })
        ∙ s2 ⦃λrv t. sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧
                     det_post cs r 0 p rv t ∧ (rv = Result 1 ⟶ hdr t p f = hdr s p f)⦄"
  proof (cases "cwt_ok cs r")
    case False
    have cw0: "clause_watches' p r a b ∙ s2 ⦃λres t. res = Result 0 ∧ sstep s2 p ?X t ∧
         (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r 0 p (Result 0) t⦄"
    proof (rule runs_to_weaken[OF cw])
      fix res t
      assume P: "heap_typing t = heap_typing s2 ∧ (if cwt_ok cs r then res = Result 1 ∧ t = cwt_post s2 r a b cs
        else res = Result 0 ∧ Dead t p ∧ sfp t p = sfp s2 p ∧ lframe (ptr_span p ∪ ptr_span a ∪ ptr_span b) s2 t)"
      have st: "sstep s2 p ?X t"
        by (rule sstepI[where B="{}", of "ptr_span p ∪ ptr_span a ∪ ptr_span b"])
           (use P False span_sfp[of p s2] in ‹auto simp: sfresh_def›)
      show "res = Result 0 ∧ sstep s2 p ?X t ∧ (∀x∈?X. heap_typing t x = heap_typing s2 x) ∧ det_post cs r 0 p (Result 0) t"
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
    have h3: "hdr s3 p f = hdr s p f" using h2 by (simp add: s3_def cwt_post_def)
    have ty3: "heap_typing s3 = heap_typing s2" by (simp add: s3_def cwt_post_def)
    have st3: "sstep s2 p ?X s3" by (rule sstepI[OF f3, where B="{}"]) (use sf3 in ‹auto simp: sfresh_def›)
    have ab: "a ≠ b" using ptr_span_disj_neq dab by blast
    have ha: "heap_w64 s3 a = of_nat A" and hb: "heap_w64 s3 b = of_nat B"
      using ab by (simp_all add: s3_def cwt_post_def A_def B_def)
    have va3: "IS_VALID(64 word) s3 a" and vb3: "IS_VALID(64 word) s3 b" using va vb ty3 by simp_all
    have ty3X: "∀x∈?X. heap_typing s3 x = heap_typing s2 x" using ty3 by simp
    have lX3: "sloc s3 p ?X" using lX ty3 sf3 by (simp add: sloc_def)
    have l01: "0 < length (c_lits (cl cs r))" "1 < length (c_lits (cl cs r))" using okd(3) unfolding clits_def by linarith+
    note CC = clause_cells(4)[OF clause_ptr_w2(1)[OF rep3 wf okd(2)]]
    have xA: "A < 2147483648" using lit_neg_range[OF okd(4)] CC[OF l01(1)] by (simp add: A_def clits_def nat_less_iff)
    have xB: "B < 2147483648" using lit_neg_range[OF okd(5)] CC[OF l01(2)] by (simp add: B_def clits_def nat_less_iff)
    have fin: "sstep s2 p ?X u ∧ (∀x∈?X. heap_typing u x = heap_typing s2 x)" if "sstep s3 p {} u" for u
      using lstep_trans[OF st3 ty3X that lX] by simp
    have G3: "ms_arena_get_const' (sar p) r s3 = Some (cpt s3 (sar p) (ar cs) r)"
      using clause_get_w2(1)[OF rep3 wf, of r] okd(2) by simp
    note LZ = runs_to_partial_runs_to_fuse[OF lazy_blk_hdr[OF rep3, where f=f]
                lazy_blk_spec[OF rep3 okd(6) okd(7) xA xB refl ha hb va3 vb3 lX3]]
    show ?thesis
      supply runs_to_weaken[OF cw1, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all add: solver_rep_valid[OF rep3] G3)
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF LZ])
      subgoal premises P for res u
      proof (cases "res = Result ()")
        case True
        let ?c1 = "mark_dirty B (mark_dirty A cs)"
        have Ru: "solver_rep u p ?c1" and stu: "sstep s3 p {} u" and wu: "wfr p s3 u" and ru: "res = Result ()"
          and hu: "hdr u p f = hdr s3 p f"
          using P True by simp_all
        have c3: "cpt s3 (sar p) (ar cs) r = cpt u (sar p) (ar ?c1) r"
          using wu by (simp add: wfr_def cpt_def)
        have wf1: "arena_wf' (ar ?c1)" and r1: "r ∈ arefs (ar ?c1)" using wf okd(2) by simp_all
        note CB = ctr_blk_spec_w2[OF Ru wf1 r1 c3]
        note CB2 = runs_to_partial_runs_to_fuse[OF ctr_blk_hdr[where f=f] CB(2)]
        have eqe: "?c1⦇ctr := det_ctr ?c1 r⦈ = detach_eff cs r"
          by (simp add: detach_eff_alt A_def B_def det_ctr_def)
        show ?thesis
          apply (simp add: ru)
          apply runs_to_vcg
           apply (rule CB(1))
          apply (rule runs_to_weaken[OF CB2])
          apply clarsimp
          apply runs_to_vcg
          using ok fin[OF sstep_trans[OF stu]] eqe hu h3 by (auto simp: det_post_def)
      next
        case False
        show ?thesis using P ok False fin by (auto simp: det_post_def)
      qed
      done
  qed
qed

lemma ms_solver_remove_clause'_hdr_partial_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)"
  shows "ms_solver_remove_clause' p r ∙ s ?⦃λres t. res = Result 1 ⟶ hdr t p f = hdr s p f⦄"
  unfolding rm_unf heap_w8.assume_with_fresh_stack_ptr_def heap_w8.assume_stack_alloc_def on_exit'_def
  supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_solver_detach_clause'_hdr_w2[OF rep wf, where f=f and r=r]], runs_to_vcg]
    runs_to_partial_weaken[OF ms_solver_locked'_hdr[where f=f], runs_to_vcg]
    runs_to_partial_weaken[OF rm_tail_hdr[where f=f], runs_to_vcg]
  by (runs_to_vcg; use det_post_01 in ‹fastforce simp: heap_w8.stack_ptr_release_def heap_w8.stack_ptr_acquire_def›)

lemma ms_solver_remove_clause'_hdr_w2:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf' (ar cs)" and lr: "length (rsn cs) = nv cs"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. (sstep s p {} t ∧ rm_post cs r p res t) ∧
           (res = Result 1 ⟶ hdr t p f = hdr s p f)⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_remove_clause'_hdr_partial_w2[OF rep wf, where f=f]
        ms_solver_remove_clause'_spec_x[OF rep wf lr]]]) simp


section ‹‹ms_solver_remove_satisfied› under ‹swf››

lemma roots_notR: "swf H R X Z cs ⟹ (¬ lr ⟹ R = {}) ⟹ r ∈ set (roots_of cs lr) ⟹ r ∉ R"
  by (cases lr) (use SW5_R_lrn[OF swfD(6), of H R X Z cs] in ‹auto simp: roots_of_def›)

lemma rs_sat_step_s:
  assumes rep: "solver_rep s p (rset lr V c)" and w: "swf H R X Z (BD Rd c)"
    and rdb: "r ∈ db_refs c" "r ∉ Rd" and rR: "r ∉ R"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
  shows "ms_solver_satisfied' p r out ∙ s ⦃λres t. sstep s p (ptr_span out) t ∧ res = Result 1 ∧
     solver_rep t p (rset lr V c) ∧ heap_w8 t out = (if sat_root c r then 1 else 0) ∧ hdr t p f = hdr s p f⦄"
proof -
  let ?c = "BD Rd c"
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  have aw: "arena_wf' (ar (rset lr V c))" using swf_arena[OF w] by simp
  have ok: "¬ failed c" "r ∈ arefs (ar c)" using swf_cwt_ok[OF w rdb' rR] by (simp_all add: cwt_ok_def)
  have vl: "∀l∈set (clits c r). valid_lit (nv c) l" using SW5_clause(5)[OF swfD(6)[OF w] rdb' rR] by (simp add: BD_cl)
  have sc: "sat_scan (rset lr V c) (clits c r) = Some (sat_root c r)"
  proof -
    have "lbool_eq (lit_value (ass c) l) 0 ⟷ true_lit c l" if "l ∈ set (clits c r)" for l
      using L_VAL(1)[OF swfD(1)[OF w] swfD(2)[OF w], of l] vl that by (simp add: true_lit_def)
    then have "sat_scan c (clits c r) = Some (sat_root c r)"
      using sat_scan_valid[of "clits c r" c] vl by (auto simp: valid_lit_def sat_root_def)
    then show ?thesis using sat_scan_cong[of "rset lr V c" c] by simp
  qed
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_satisfied'_hdr[where f=f]
          ms_solver_satisfied'_spec_w2[OF rep aw vo lo]]])
       (use ok sc in ‹simp add: sat_post_def›)
qed

lemma rs_rm_step_s:
  assumes rep: "solver_rep s p (rset lr V c)" and w: "swf H R X Z (BD Rd c)"
    and rdb: "r ∈ db_refs c" "r ∉ Rd" and rR: "r ∉ R"
    and lk: "locked c r ⟹ lv c (lit_var (clits c r ! 0)) = 0"
  shows "ms_solver_remove_clause' p r ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (rset lr V (remove_eff c r)) ∧
       swf H R X Z (BD (insert r Rd) (remove_eff c r)) ∧ hdr t p f = hdr s p f) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c = "BD Rd c"
  have rdb': "r ∈ db_refs ?c" using rdb by simp
  have aw: "arena_wf' (ar (rset lr V c))" using swf_arena[OF w] by simp
  have lr: "length (rsn (rset lr V c)) = nv (rset lr V c)" using swfD(1)[OF w] by (simp add: W0_def)
  have lkv: "lk_val (rset lr V c) r = locked c r"
    using swf_lk_val[OF w rdb' rR] by (simp add: lk_val_def locked_def true_lit_def BD_cl)
  have e: "rm_eff (rset lr V c) r (lk_val (rset lr V c) r) = rset lr V (remove_eff c r)"
    using lkv by (simp add: rm_eff_rset remove_eff_rm)
  have lk': "locked ?c r ⟹ lv ?c (lit_var (clits ?c r ! 0)) = 0"
    using lk by (simp add: locked_def true_lit_def lv_def BD_cl)
  have e2: "BD (insert r Rd) (remove_eff c r) = BD {r} (remove_eff ?c r)"
    by (simp add: remove_eff_drop BCP_Steps.drop_refs_insert[of r Rd])
  have W: "swf H R X Z (BD (insert r Rd) (remove_eff c r))"
    unfolding e2 by (rule remove_swf_strict[OF w rdb' rR lk'])
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_remove_clause'_hdr_w2[OF rep aw lr, where f=f]])
       (use e W in ‹auto simp: rm_post_def›)
qed

lemma rs_final_s:
  assumes dj: "set (cls cs) ∩ set (lrn cs) = {}"
  shows "rset lr (rs_K cs lr (length (roots_of cs lr))) (rs_c cs lr (length (roots_of cs lr))) =
         remove_satisfied_eff cs lr"
proof -
  let ?R = "rs_removed cs lr" and ?c = "foldl remove_eff cs (rs_removed cs lr)"
  have V: "lrn (remove_satisfied_eff cs True) = filter (λr. ¬ sat_root cs r) (lrn cs)"
    "cls (remove_satisfied_eff cs True) = cls cs"
    "cls (remove_satisfied_eff cs False) = filter (λr. ¬ sat_root cs r) (cls cs)"
    "lrn (remove_satisfied_eff cs False) = lrn cs"
    using dj by (auto simp: remove_satisfied_eff_def rs_removed_def roots_of_def intro!: filter_cong filter_True)
  have R: "rs_R cs lr (length (roots_of cs lr)) = ?R" by (simp add: rs_R_def rs_removed_def)
  have K: "rs_K cs lr (length (roots_of cs lr)) = filter (λr. ¬ sat_root cs r) (roots_of cs lr)"
    by (simp add: rs_K_def)
  have e: "remove_satisfied_eff cs lr = ?c⦇cls := cls (remove_satisfied_eff cs lr), lrn := lrn (remove_satisfied_eff cs lr)⦈"
    by (simp add: remove_satisfied_eff_def remove_all_def BCP_Steps.drop_refs_def)
  show ?thesis
    using V unfolding rs_c_def R K
    by (subst e) (cases lr; simp add: rset_def roots_of_def)
qed

lemma rs_lk_s:
  assumes w: "swf H R X Z cs" and d0: "dl cs = 0" and nu: "r ≠ cref_undef"
  shows "locked (foldl remove_eff cs Rs) r ⟹ lv (foldl remove_eff cs Rs) (lit_var (clits (foldl remove_eff cs Rs) r ! 0)) = 0"
proof -
  assume "locked (foldl remove_eff cs Rs) r"
  then have "locked cs r" by (rule foldl_remove_locked[OF nu])
  then show ?thesis using dl0_lv[OF swfD(3)[OF w] d0] by (auto simp: locked_def true_lit_def)
qed

context
  fixes H :: "64 word" and R X Z :: "32 word set"
begin

definition rs_cpost_s where
  "rs_cpost_s cs lr refs p j r t ≡
     (∀k'. r = Result k' ⟶ unat k' = length (rs_K cs lr (Suc j)) ∧
        solver_rep t p (rset lr (rs_V cs lr (Suc j)) (rs_c cs lr (Suc j))) ∧
        swf H R X Z (BD (set (rs_R cs lr (Suc j))) (rs_c cs lr (Suc j))) ∧
        MsCRefVec_C.data_C (hdr t p (rf lr)) = refs) ∧
     (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)"

lemma rs_cpost_s_frame:
  assumes "rs_cpost_s cs lr refs p j r t" "ptr_span X' ∩ sfp t p = {}" "lframe (ptr_span X') t t'"
  shows "rs_cpost_s cs lr refs p j r t'"
proof -
  have h: "hdr t' p (rf lr) = hdr t p (rf lr)" by (rule hdr_lframe[OF assms(3)]) (use assms(2) span_sfp[of p t] in blast)
  have r: "solver_rep t' p c" if "solver_rep t p c" for c
    using solver_rep_frame[OF that assms(3) assms(2)] by simp
  have d: "Dead t' p" if "Dead t p"
    using Dead_frame[of t p "ptr_span X'" t'] that assms(2,3) by blast
  show ?thesis using assms(1) r d h unfolding rs_cpost_s_def by auto
qed

lemma rs_cell_spec_s:
  fixes i k :: "64 word"
  assumes w: "swf H R X Z cs" and d0: "dl cs = 0" and lrR: "¬ lr ⟹ R = {}"
    and j: "j < length (roots_of cs lr)" and ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)"
    and rep1: "solver_rep s1 p (rset lr (rs_V cs lr j) (rs_c cs lr j))"
    and wfj: "swf H R X Z (BD (set (rs_R cs lr j)) (rs_c cs lr j))"
    and rf1: "MsCRefVec_C.data_C (hdr s1 p (rf lr)) = refs"
    and vo: "IS_VALID(8 word) s1 sp" and lo: "sloc s1 p (ptr_span sp)"
  shows "rs_cell p refs i k sp ∙ s1 ⦃λr t. sstep s1 p (ptr_span sp ∪ {}) t ∧ (∀x∈ptr_span sp. heap_typing t x = heap_typing s1 x) ∧
           (∃cs'. solver_rep t p cs') ∧ rs_cpost_s cs lr refs p j r t⦄"
proof -
  let ?O = "roots_of cs lr" and ?c = "rs_c cs lr j" and ?V = "rs_V cs lr j" and ?R = "rs_R cs lr j"
  let ?r = "?O ! j"
  have Vj: "?V ! j = ?r" by (rule rs_V_nth[OF j])
  have lV: "length ?V = length ?O" by (rule rs_V_len)
  have ui: "uint i = int j" using ij by (simp add: uint_nat)
  have rd1: "IS_VALID(32 word) s1 (refs +⇩p uint i) ∧ heap_w32 s1 (refs +⇩p uint i) = ?r"
    using mcvec_read[OF rep1, of j "rf lr"] j lV Vj rf1 ui by simp
  have dist: "distinct ?O" using swfD(6)[OF w] by (simp add: SW5_def roots_of_def)
  have rin: "?r ∈ set ?O" using j by simp
  have rdb: "?r ∈ db_refs ?c" using roots_db[of ?r cs lr] j by simp
  have rnot: "?r ∉ set ?R" by (rule rs_R_distinct_notin[OF dist j])
  have rR: "?r ∉ R" by (rule roots_notR[OF w lrR rin])
  have nu: "?r ≠ cref_undef" using swf_ref_ne_undef[OF w, of ?r] roots_db[of ?r cs lr] j rR by simp
  have lk: "locked ?c ?r ⟹ lv ?c (lit_var (clits ?c ?r ! 0)) = 0"
    using rs_lk_s[OF w d0 nu, of ?R] by (simp add: rs_c_def)
  note SAT = runs_to_partial_runs_to_fuse[OF ms_solver_satisfied_unchanged_typing
               rs_sat_step_s[OF rep1 wfj rdb rnot rR vo lo, where f="rf lr"]]
  show ?thesis
    unfolding rs_cell_def
    apply runs_to_vcg
    using rd1 apply simp_all
    apply (rule runs_to_weaken[OF SAT])
    subgoal premises P for res t2
    proof -
      have st2: "sstep s1 p (ptr_span sp) t2" and rep2: "solver_rep t2 p (rset lr ?V ?c)" and res: "res = Result 1"
        and hw: "heap_w8 t2 sp = (if sat_root cs ?r then 1 else 0)" and h2: "hdr t2 p (rf lr) = hdr s1 p (rf lr)"
        and ty2: "heap_typing t2 = heap_typing s1"
        using P by (simp_all add: unchanged_typing_on_def equal_on_def fun_eq_iff rs_c_def)
      have rf2: "MsCRefVec_C.data_C (hdr t2 p (rf lr)) = refs" using h2 rf1 by simp
      have rd2: "IS_VALID(32 word) t2 (refs +⇩p uint i) ∧ heap_w32 t2 (refs +⇩p uint i) = ?r"
        using mcvec_read[OF rep2, of j "rf lr"] j lV Vj rf2 ui by simp
      have ty2X: "∀x∈ptr_span sp. heap_typing t2 x = heap_typing s1 x" using ty2 by simp
      show ?thesis
      proof (cases "sat_root cs ?r")
        case True
        note RM = rs_rm_step_s[OF rep2 wfj rdb rnot rR lk, where f="rf lr"]
        have eR: "rs_R cs lr (Suc j) = ?R @ [?r]" "rs_K cs lr (Suc j) = rs_K cs lr j"
          using rs_step[OF j] True by simp_all
        have eV: "rs_V cs lr (Suc j) = ?V" by (simp add: rs_V_def eR)
        have ec: "rs_c cs lr (Suc j) = remove_eff ?c ?r" by (simp add: rs_c_def eR)
        have eS: "set (rs_R cs lr (Suc j)) = insert ?r (set ?R)" using eR by simp
        show ?thesis
          apply (simp add: res)
          apply runs_to_vcg
          using hw True rd2 apply simp_all
          apply (rule runs_to_weaken[OF RM])
           apply assumption
          subgoal premises Q for res3 t3
          proof -
            have st3: "sstep t2 p {} t3" using Q by simp
            note L = lstep_trans[OF st2 ty2X st3 lo]
            show ?thesis
            proof (cases "res3 = Result 1")
              case True
              then show ?thesis
                apply simp
                apply runs_to_vcg
                using Q L h2 rf1 kj eR eV ec eS by (auto simp: rs_cpost_s_def)
            next
              case False
              then have "res3 = Result 0 ∧ Dead t3 p" using Q by auto
              then show ?thesis
                apply simp
                apply runs_to_vcg
                using L by (auto simp: rs_cpost_s_def Dead_def)
            qed
          qed
          done
      next
        case False
        have eR: "rs_R cs lr (Suc j) = ?R" "rs_K cs lr (Suc j) = rs_K cs lr j @ [?r]"
          using rs_step[OF j] False by simp_all
        have kn: "unat k < length ?O" using kj rs_K_len[of cs lr j] j by linarith
        have uk: "uint k = int (unat k)" by (rule uint_nat)
        note W = solver_rep_cvec_set[OF rep2, of "int (unat k)" "rf lr" ?r]
        define t3 where "t3 = heap_w32_update (λh. h(refs +⇩p uint k := ?r)) t2"
        have W': "IS_VALID(32 word) t2 (refs +⇩p uint k) ∧ solver_rep t3 p (rset lr (?V[unat k := ?r]) ?c) ∧ sstep t2 p {} t3"
          using W[unfolded uk[symmetric]] kn lV rf2 by (simp add: t3_def)
        have eV: "?V[unat k := ?r] = rs_V cs lr (Suc j)" using rs_V_upd[OF j False] kj by simp
        have k1: "unat (k + 1) = Suc (unat k)"
          by (rule unat_suc_64[OF kn, of "MsCRefVec_C.size_C (hdr t2 p (rf lr))"]) (use mcvec_size[OF rep2, of "rf lr"] lV in simp)
        note L = lstep_trans[OF st2 ty2X W'[THEN conjunct2, THEN conjunct2] lo]
        have h3: "hdr t3 p (rf lr) = hdr t2 p (rf lr)" by (simp add: t3_def)
        show ?thesis
          apply (simp add: res)
          apply runs_to_vcg
          using hw False rd2 W' apply (simp_all add: upd_self_w32 t3_def[symmetric])
          using L W' eV eR k1 kj h2 h3 rf1 wfj ty2 by (auto simp: rs_cpost_s_def rs_c_def)
      qed
    qed
    done
qed

definition rs_inv_s where
  "rs_inv_s cs lr refs p j t ≡ j ≤ length (roots_of cs lr) ∧
     solver_rep t p (rset lr (rs_V cs lr j) (rs_c cs lr j)) ∧
     swf H R X Z (BD (set (rs_R cs lr j)) (rs_c cs lr j)) ∧
     MsCRefVec_C.data_C (hdr t p (rf lr)) = refs"

lemma rs_body_spec_s:
  fixes i k :: "64 word"
  assumes w: "swf H R X Z cs" and d0: "dl cs = 0" and lrR: "¬ lr ⟹ R = {}"
    and j: "j < length (roots_of cs lr)" and ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)"
    and I: "rs_inv_s cs lr refs p j u"
  shows "rs_body p (cvp p (rf lr)) refs (i, k) ∙ u ⦃λr t. sstep u p {} t ∧
           (∀v. r = Result v ⟶ unat (fst v) = Suc j ∧ unat (snd v) = length (rs_K cs lr (Suc j)) ∧
               rs_inv_s cs lr refs p (Suc j) t) ∧
           (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have rep: "solver_rep u p (rset lr (rs_V cs lr j) (rs_c cs lr j))" using I by (simp add: rs_inv_s_def)
  show ?thesis
    unfolding rs_body_def prod.case
    apply runs_to_vcg
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using A(1) by simp
      have W: "rs_cell p refs i k ptr ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d u) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep u p {} (heap_w8.stack_ptr_release 1 ptr t) ∧ rs_cpost_s cs lr refs p j r (heap_w8.stack_ptr_release 1 ptr t)⦄"
      proof (rule w8_stack_wrapV[OF rep al])
        fix s1 assume r1: "solver_rep s1 p (rset lr (rs_V cs lr j) (rs_c cs lr j))" and "sfp s1 p = sfp u p"
          and v1: "IS_VALID(8 word) s1 ptr" and l1: "sloc s1 p (ptr_span ptr)" and f1: "lframe (ptr_span ptr) u s1"
        have dj: "ptr_span ptr ∩ sfp u p = {}" using l1 ‹sfp s1 p = sfp u p› by (auto simp: sloc_def)
        have h1: "hdr s1 p (rf lr) = hdr u p (rf lr)" by (rule hdr_lframe[OF f1]) (use dj span_sfp[of p u] in blast)
        have rf1: "MsCRefVec_C.data_C (hdr s1 p (rf lr)) = refs" using h1 I by (simp add: rs_inv_s_def)
        have wfj: "swf H R X Z (BD (set (rs_R cs lr j)) (rs_c cs lr j))" using I by (simp add: rs_inv_s_def)
        show "rs_cell p refs i k ptr ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ {}) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
             (∃cs'. solver_rep t p cs') ∧ rs_cpost_s cs lr refs p j r t⦄"
          by (rule rs_cell_spec_s[OF w d0 lrR j ij kj r1 wfj rf1 v1 l1])
      next
        fix r t assume "rs_cpost_s cs lr refs p j r t" "ptr_span ptr ∩ sfp t p = {}" "lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t)"
        then show "rs_cpost_s cs lr refs p j r (heap_w8.stack_ptr_release 1 ptr t)" by (rule rs_cpost_s_frame)
      qed
      have i1: "unat (i + 1) = Suc j"
        using unat_suc_64[of i "length (roots_of cs lr)" "MsCRefVec_C.size_C (hdr u p (rf lr))"] mcvec_size[OF rep, of "rf lr"]
          rs_V_len[of cs lr j] j ij by simp
      show ?thesis
        apply (simp only: One_nat_def[symmetric])
        apply (rule runs_to_weaken[OF W])
        subgoal premises Q for r t
        proof (cases "∃v. r = Result v")
          case True
          then obtain v where Result: "r = Result v" by blast
          let ?t = "heap_w8.stack_ptr_release 1 ptr t"
          have P: "unat v = length (rs_K cs lr (Suc j))" "solver_rep ?t p (rset lr (rs_V cs lr (Suc j)) (rs_c cs lr (Suc j)))"
            "swf H R X Z (BD (set (rs_R cs lr (Suc j))) (rs_c cs lr (Suc j)))" "MsCRefVec_C.data_C (hdr ?t p (rf lr)) = refs"
            using Q Result by (simp_all add: rs_cpost_s_def)
          have vv: "IS_VALID(MsCRefVec_C) ?t (cvp p (rf lr))" by (rule solver_cvp_valid[OF solver_rep_valid[OF P(2)]])
          show ?thesis
            using Q Result
            apply simp
            apply runs_to_vcg
            using vv P i1 j by (simp_all add: rs_inv_s_def)
        next
          case False
          then show ?thesis using Q by (auto simp: rs_cpost_s_def)
        qed
        done
    qed
    done
qed

lemma rs_loop_s:
  fixes lr :: bool
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and d0: "dl cs = 0" and lrR: "¬ lr ⟹ R = {}"
  defines "refs ≡ MsCRefVec_C.data_C (hdr s p (rf lr))" and "n ≡ length (roots_of cs lr)"
  shows "whileLoop (λ(i, kept) s. i < MsCRefVec_C.size_C (hdr s p (rf lr))) (rs_body p (cvp p (rf lr)) refs) (0, 0 :: 64 word) ∙ s
    ⦃λr t. sstep s p {} t ∧ (∀v. r = Result v ⟶ unat (snd v) = length (rs_K cs lr n) ∧ rs_inv_s cs lr refs p n t) ∧
           (∀e :: 8 word. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof (rule runs_to_whileLoop_exn'[where
     I="λr u. sstep s p {} u ∧ (∀v :: 64 word × 64 word. r = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv_s cs lr refs p j u)) ∧
              (∀e :: 8 word. r = Exn e ⟶ e = 0 ∧ Dead u p)" and
     R="measure (λ((i, k), t). n - unat i)"])
  fix ik :: "64 word × 64 word" and u
  assume I: "sstep s p {} u ∧ (∀v. Result ik = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv_s cs lr refs p j u)) ∧
              (∀e :: 8 word. Result ik = Exn e ⟶ e = 0 ∧ Dead u p)"
    and C: "(case ik of (i, kept) ⇒ λs. i < MsCRefVec_C.size_C (hdr s p (rf lr))) u"
  obtain i k where ik: "ik = (i, k)" by (cases ik)
  obtain j where ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)" and inv: "rs_inv_s cs lr refs p j u"
    and st: "sstep s p {} u" using I ik by auto
  have ru: "solver_rep u p (rset lr (rs_V cs lr j) (rs_c cs lr j))" using inv by (simp add: rs_inv_s_def)
  have jn: "j < n" using C ik ij mcvec_size[OF ru, of "rf lr"] rs_V_len[of cs lr j]
    by (simp add: word_less_nat_alt n_def)
  show "rs_body p (cvp p (rf lr)) refs ik ∙ u ⦃λr t. (sstep s p {} t ∧
          (∀v. r = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv_s cs lr refs p j t)) ∧
          (∀e :: 8 word. r = Exn e ⟶ e = 0 ∧ Dead t p)) ∧ (∀b. r = Result b ⟶ ((b, t), ik, u) ∈ measure (λ((i, k), t). n - unat i))⦄"
    unfolding ik
    apply (rule runs_to_weaken[OF rs_body_spec_s[OF w d0 lrR jn[unfolded n_def] ij kj inv]])
    using sstep_trans[OF st] ij jn by auto
next
  show "wf (measure (λ((i, k), t). n - unat i))" by simp
next
  show "sstep s p {} s ∧ (∀v. Result (0, 0) = Result v ⟶ (∃j. unat (fst v) = j ∧ unat (snd v) = length (rs_K cs lr j) ∧ rs_inv_s cs lr refs p j s)) ∧
        (∀e :: 8 word. Result (0::64 word, 0::64 word) = Exn e ⟶ e = 0 ∧ Dead s p)"
    using rep w rs_init by (simp add: rs_inv_s_def refs_def)
next
  fix v :: "64 word × 64 word" and u
  assume I: "sstep s p {} u ∧ (∀v'. Result v = Result v' ⟶ (∃j. unat (fst v') = j ∧ unat (snd v') = length (rs_K cs lr j) ∧ rs_inv_s cs lr refs p j u)) ∧
              (∀e :: 8 word. Result v = Exn e ⟶ e = 0 ∧ Dead u p)"
    and C: "¬ (case v of (i, kept) ⇒ λs. i < MsCRefVec_C.size_C (hdr s p (rf lr))) u"
  obtain i k where v: "v = (i, k)" by (cases v)
  obtain j where ij: "unat i = j" and kj: "unat k = length (rs_K cs lr j)" and inv: "rs_inv_s cs lr refs p j u"
    using I v by auto
  have ru: "solver_rep u p (rset lr (rs_V cs lr j) (rs_c cs lr j))" using inv by (simp add: rs_inv_s_def)
  have "n ≤ j" using C v ij mcvec_size[OF ru, of "rf lr"] rs_V_len[of cs lr j]
    by (simp add: word_less_nat_alt n_def)
  then have "j = n" using inv by (simp add: rs_inv_s_def n_def)
  then show "sstep s p {} u ∧ (∀v'. Result v = Result v' ⟶ unat (snd v') = length (rs_K cs lr n) ∧ rs_inv_s cs lr refs p n u) ∧
              (∀e :: 8 word. Result v = Exn e ⟶ e = 0 ∧ Dead u p)"
    using v kj inv I by simp
next
  fix e :: "8 word" and u
  assume I: "sstep s p {} u ∧ (∀v' :: 64 word × 64 word. Exn e = Result v' ⟶ (∃j. unat (fst v') = j ∧ unat (snd v') = length (rs_K cs lr j) ∧ rs_inv_s cs lr refs p j u)) ∧
              (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p)"
  then show "sstep s p {} u ∧ (∀v' :: 64 word × 64 word. Exn e = Result v' ⟶ unat (snd v') = length (rs_K cs lr n) ∧ rs_inv_s cs lr refs p n u) ∧
              (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead u p)" by simp
qed

text ‹Copy of ‹ms_solver_remove_satisfied'_spec› (Maintain.thy:931) under
  ‹swf›: on the learnts, or on the original clauses when ‹R = {}›.›
theorem ms_solver_remove_satisfied'_swf:
  assumes rep: "solver_rep s p cs" and w: "swf H R X Z cs" and d0: "dl cs = 0" and lrR: "¬ lr ⟹ R = {}"
  shows "ms_solver_remove_satisfied' p (cvp p (rf lr)) ∙ s ⦃λres t. sstep s p {} t ∧
     ((res = Result 1 ∧ solver_rep t p (remove_satisfied_eff cs lr) ∧ swf H R X Z (remove_satisfied_eff cs lr)) ∨
      (res = Result 0 ∧ Dead t p))⦄"
proof -
  have dj: "set (cls cs) ∩ set (lrn cs) = {}" using swfD(6)[OF w] by (simp add: SW5_def)
  have W: "swf H R X Z (remove_satisfied_eff cs lr)" by (rule remove_satisfied_swf[OF w d0 lrR])
  have fin: "(do { guard (λs. IS_VALID(MsCRefVec_C) s (cvp p (rf lr)));
                  modify (heap_MsCRefVec_C_update (λh. h(cvp p (rf lr) := MsCRefVec_C.size_C_update (λ_. k) (h (cvp p (rf lr))))));
                  throw 1 }) ∙ t
        ⦃λr t'. (∀v. r = Result v ⟶ sstep s p {} t' ∧ (Result v = Result 1 ∧ solver_rep t' p (remove_satisfied_eff cs lr) ∧ swf H R X Z (remove_satisfied_eff cs lr) ∨ Result v = Result 0 ∧ Dead t' p)) ∧
                (∀v. r = Exn v ⟶ sstep s p {} t' ∧ (Result v = Result (1::8 word) ∧ solver_rep t' p (remove_satisfied_eff cs lr) ∧ swf H R X Z (remove_satisfied_eff cs lr) ∨ Result v = Result 0 ∧ Dead t' p))⦄"
    if st: "sstep s p {} t" and kn: "unat k = length (rs_K cs lr (length (roots_of cs lr)))"
      and inv: "rs_inv_s cs lr (MsCRefVec_C.data_C (hdr s p (rf lr))) p (length (roots_of cs lr)) t" for t and k :: "64 word"
  proof -
    let ?n = "length (roots_of cs lr)"
    let ?V = "rs_V cs lr ?n" and ?K = "rs_K cs lr ?n" and ?c = "rs_c cs lr ?n"
    have rt: "solver_rep t p (rset lr ?V ?c)" using inv by (simp add: rs_inv_s_def)
    have kl: "length ?K ≤ length ?V" using rs_V_len[of cs lr ?n] rs_K_len[of cs lr ?n] by simp
    note U = solver_rep_cvec_size_upd[OF rt, of "λ_. k" "rf lr"]
    have tk: "take (length ?K) (?V @ xs) = ?K" for xs using kl by (simp add: rs_V_def)
    have U': "solver_rep (heap_MsCRefVec_C_update (λh. h(cvp p (rf lr) := MsCRefVec_C.size_C_update (λ_. k) (h (cvp p (rf lr))))) t) p
                (remove_satisfied_eff cs lr) ∧
              sstep t p {} (heap_MsCRefVec_C_update (λh. h(cvp p (rf lr) := MsCRefVec_C.size_C_update (λ_. k) (h (cvp p (rf lr))))) t)"
      using U kn kl tk rs_final_s[OF dj, of lr] by simp
    show ?thesis
      apply runs_to_vcg
      using solver_cvp_valid[OF solver_rep_valid[OF rt]] U' sstep_trans[OF st] W by auto
  qed
  show ?thesis
    unfolding rs_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule solver_fail'_vcg0[OF rep])
      using rf_ne[of p lr] span_sfp[of p s] by (auto intro!: sstepI[where B="{}"] simp: sfresh_def)
    subgoal by (rule solver_cvp_valid[OF solver_rep_valid[OF rep]])
    subgoal
      apply (rule runs_to_weaken[OF rs_loop_s[OF rep w d0 lrR]])
      using fin by auto
    subgoal by (rule solver_cvp_valid[OF solver_rep_valid[OF rep]])
    subgoal
      apply (rule runs_to_weaken[OF rs_loop_s[OF rep w d0 lrR]])
      using fin by auto
    done
qed

end

section ‹The simplifier scalars survive the maintenance functions›

lemma ms_solver_remove_satisfied'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_remove_satisfied' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_remove_satisfied'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_remove_satisfied'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_remove_satisfied' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_remove_satisfied'_sk]) auto

lemma heap_percolate_down'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding heap_percolate_down'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma heap_percolate_down'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_down'_sk]) auto

lemma ms_heap_build'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_build' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_build'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_build'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_build' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_build'_sk]) auto

lemma ms_solver_rebuild_order_heap'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_solver_rebuild_order_heap' x1 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_solver_rebuild_order_heap'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_rebuild_order_heap'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_solver_rebuild_order_heap' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_rebuild_order_heap'_sk]) auto

section ‹Simplifier-level steps with caller cells›

text ‹‹simp_step› (Simp_Basic) with a set ‹Y› of caller cells that may
  change (the ‹out› cell of ‹ms_solver_simplify›, its ‹conflict› stack cell).›
definition smstep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "smstep q s Y t ≡ ∃B. sfresh s (sr.ssfp s q) B ∧ lframe (sr.ssfp s q ∪ B ∪ Y) s t ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"

lemma smstep_refl[simp]: "smstep q s Y s"
  unfolding smstep_def by (rule exI[of _ "{}"]) (simp add: sfresh_def lframe_refl)

lemma smstep_mono: "smstep q s Y t ⟹ Y ⊆ Y' ⟹ smstep q s Y' t"
  unfolding smstep_def by (blast intro: lframe_mono)

lemma simp_step_smstep: "simp_step q s t ⟹ smstep q s Y t"
  unfolding smstep_def simp_step_def by (blast intro: lframe_mono)

text ‹Cells of the caller: outside the whole simplifier footprint, typed and
  not stack-free.›
definition ssloc :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ addr set ⇒ bool" where
  "ssloc q s X ≡ ∀x∈X. x ∉ sr.ssfp s q ∧ fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"

lemma smstep_trans:
  assumes 1: "smstep q s Y1 t" and 2: "smstep q t Y2 u" and l: "ssloc q t Y1"
  shows "smstep q s (Y1 ∪ Y2) u"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1 ∪ Y1) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: smstep_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q) B2" "lframe (sr.ssfp t q ∪ B2 ∪ Y2) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ B2"
    using 2 by (auto simp: smstep_def)
  let ?B = "B1 ∪ (B2 - Y1)"
  have fr: "lframe (sr.ssfp s q ∪ ?B ∪ (Y1 ∪ Y2)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sr.ssfp s q) ?B"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ ?B"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sr.ssfp s q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and xY: "x ∉ Y1" using x by auto
      have ty: "heap_typing t x = heap_typing s x" using False xY lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sr.ssfp t q" using False b1(3) by blast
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
  have "sr.ssfp u q ⊆ sr.ssfp s q ∪ ?B ∪ Y1" using b1(3) b2(3) by blast
  moreover have "sr.ssfp u q ∩ Y1 ⊆ sr.ssfp s q ∪ ?B"
  proof
    fix x assume "x ∈ sr.ssfp u q ∩ Y1"
    then have "x ∈ sr.ssfp t q ∪ B2" "x ∈ Y1" using b2(3) by auto
    moreover have "(sr.ssfp t q ∪ B2) ∩ Y1 = {}" by (rule frame_sfresh_disj[OF b2(1)]) (use l in ‹auto simp: ssloc_def›)
    ultimately show "x ∈ sr.ssfp s q ∪ ?B" by blast
  qed
  ultimately have "sr.ssfp u q ⊆ sr.ssfp s q ∪ ?B" by blast
  then show ?thesis unfolding smstep_def using fr sf by blast
qed

lemma smstep_trans0: "smstep q s {} t ⟹ smstep q t Y u ⟹ smstep q s Y u"
  using smstep_trans[of q s "{}" t Y u] by (simp add: ssloc_def)

lemma ssloc_sloc: "ssloc q s X ⟹ sloc s (bp q) X"
  using sr.sfp_ssfp[of s q] by (auto simp: ssloc_def sloc_def)

lemma ssloc_sofp: "ssloc q s X ⟹ X ∩ sr.sofp s q = {}"
  using sr.sofp_ssfp[of s q] by (auto simp: ssloc_def)

lemma ssloc_Un: "ssloc q s (X ∪ Y) ⟷ ssloc q s X ∧ ssloc q s Y"
  by (auto simp: ssloc_def)

lemma smstep_out:
  assumes st: "smstep q s Y t" and l: "ssloc q s X"
  shows "X ∩ sr.ssfp t q = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using st by (auto simp: smstep_def)
  have "(sr.ssfp s q ∪ B) ∩ X = {}" by (rule frame_sfresh_disj[OF b(1)]) (use l in ‹auto simp: ssloc_def›)
  then show ?thesis using b(2) by blast
qed

lemma ssloc_step:
  assumes st: "smstep q s Y t" and ty: "∀x∈X. heap_typing t x = heap_typing s x" and l: "ssloc q s X"
  shows "ssloc q t X"
  unfolding ssloc_def
proof
  fix x assume x: "x ∈ X"
  have nf: "x ∉ stack_free (heap_typing s)" and fs: "fst (heap_typing s x)" using l x by (auto simp: ssloc_def)
  have "x ∉ stack_free (heap_typing t)"
    using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x nf by auto
  then show "x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
    using smstep_out[OF st l] x ty fs by auto
qed

text ‹A cell of the caller that is not in ‹Y› is untouched.›
lemma smstep_cell:
  fixes c :: "'a::mem_type ptr"
  assumes st: "smstep q s Y t" and l: "ssloc q s (ptr_span c)" and d: "ptr_span c ∩ Y = {}"
  shows "lframe (- ptr_span c) s t ∧ (∀x∈ptr_span c. heap_typing t x = heap_typing s x) ∧
         (IS_VALID('a) t c ⟷ IS_VALID('a) s c) ∧ ssloc q t (ptr_span c)"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ Y) s t" using st by (auto simp: smstep_def)
  have "(sr.ssfp s q ∪ B) ∩ ptr_span c = {}" by (rule frame_sfresh_disj[OF b(1)]) (use l in ‹auto simp: ssloc_def›)
  then have dj: "ptr_span c ∩ (sr.ssfp s q ∪ B ∪ Y) = {}" using d by blast
  have f: "lframe (- ptr_span c) s t" by (rule lframe_mono[OF b(2)]) (use dj in blast)
  have ty: "∀x∈ptr_span c. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  show ?thesis using f ty lframe_valid[OF b(2) dj] ssloc_step[OF st ty l] by simp
qed

lemma ssloc_w8:
  assumes st: "smstep q s Y t" and l: "ssloc q s (ptr_span (c :: 8 word ptr))" and d: "ptr_span c ∩ Y = {}"
  shows "heap_w8 t c = heap_w8 s c"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ Y) s t" using st by (auto simp: smstep_def)
  have "(sr.ssfp s q ∪ B) ∩ ptr_span c = {}" by (rule frame_sfresh_disj[OF b(1)]) (use l in ‹auto simp: ssloc_def›)
  then have dj: "ptr_span c ∩ (sr.ssfp s q ∪ B ∪ Y) = {}" using d by blast
  show ?thesis using b(2) dj by (auto simp: lframe_def heaps_agree_def Int_commute)
qed

section ‹Lifting base steps to the simplifier›

lemma sstep_smstep:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) Y t" and dY: "Y ∩ sr.sofp s q = {}"
  shows "smstep q s Y t ∧ sr.sofp t q = sr.sofp s q"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ Y) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B" using st by (auto simp: sstep_def)
  have dB: "(sfp s (bp q) ∪ B) ∩ sr.sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use sr.simp_rep_sofp_sfp[OF r] sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in auto)
  have dA: "(sfp s (bp q) ∪ B ∪ Y) ∩ sr.scfp s q c = {}" for c using dB dY sr.scfp_sofp[OF r, of c] by blast
  have scb: "sr.scblk t q c = sr.scblk s q c" for c
    using sr.screp_frame[OF sr.simp_rep_screp[OF r] fr dA] by (simp add: sr.scblk_def)
  have so: "sr.sofp t q = sr.sofp s q" by (simp add: sr.sofp_def scb)
  have "smstep q s Y t"
    unfolding smstep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF fresh sr.sfp_ssfp order_refl])
    show "lframe (sr.ssfp s q ∪ B ∪ Y) s t" by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of s q] in blast)
    show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using so sub by (auto simp: sr.ssfp_def)
  qed
  then show ?thesis using so by simp
qed

lemma rep_after:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) Y t" and dY: "Y ∩ sr.sofp s q = {}"
    and sd: "ssded q s t" and b: "solver_rep t (bp q) c" and hk: "hooks c = hooks (sb ss)"
  shows "sr.simp_rep t q (ss⦇sb := c⦈)"
  using sr.simp_rep_core_step[OF r st b dY sd] sr.simp_rep_ctx[OF r] hk by simp

lemma sskeep_trans: "sskeep q s t ⟹ sskeep q t u ⟹ sskeep q s u"
  by (simp add: sskeep_def ssded_def)

lemma sskeep_ssded: "sskeep q s t ⟹ ssded q s t"
  by (simp add: sskeep_def)

lemma sskeep_sdisj: "sskeep q s t ⟹ sdisj q t"
  by (simp add: sskeep_def)

text ‹A base spec with a ‹sskeep› frame gives a simplifier-level step.›
lemma lift_base:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and B: "f ∙ s ⦃λr t. sstep s (bp q) Y t ∧ P r t⦄"
    and K: "f ∙ s ?⦃λ_ t. sskeep q s t⦄"
    and dY: "Y ∩ sr.sofp s q = {}"
  shows "f ∙ s ⦃λr t. smstep q s Y t ∧ sskeep q s t ∧ sstep s (bp q) Y t ∧ P r t⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF K B]])
     (use sstep_smstep[OF r _ dY] in blast)

section ‹The tail of ‹ms_solver_simplify› on the simplifier›

lemma simp_db_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ simp_db p out ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding simp_db_def
  supply skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_solver_rebuild_order_heap'_W0:
  assumes rep: "solver_rep s p cs" and w0: "W0 cs"
  shows "ms_solver_rebuild_order_heap' p ∙ s ⦃λr t. sstep s p {} t ∧
           ((r = Result 1 ∧ (∃H IX. solver_rep t p (rebuild_eff cs H IX) ∧ rebuild_ok cs H IX)) ∨
            (r = Result 0 ∧ Dead t p))⦄"
proof -
  have nf: "¬ failed cs" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
    and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
    using w0 by (simp_all add: W0_def)
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_rebuild_order_heap'_spec[OF rep na ni ld hd ha]])
       (use nf in ‹auto simp: rebuild_post_def rebuild_eff_def›)
qed

text ‹The outcome of the tail (check_garbage, rebuild_order_heap, the
  ‹simpDB› updates) from the simplifier state ‹ss1›: failure, or the
  collection outcome ‹ss2› (relation ‹GQ› of the collection hypothesis)
  with the rebuilt order heap and the ‹simpDB› counters.›
definition stail_post :: "(sst ⇒ sst ⇒ bool) ⇒ sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "stail_post GQ ss1 q out r v ≡ (r = Result 0 ∧ Dead v (bp q)) ∨
     (r = Result 1 ∧ heap_w8 v out = 1 ∧
      (∃ss2 HH IX. GQ ss1 ss2 ∧ rebuild_ok (sb ss2) HH IX ∧
         sr.simp_rep v q (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)))"

text ‹The collection hypothesis: ‹ms_solver_check_garbage› on the embedded
  base (through the collect hook in simplifier mode) from a simplifier
  state satisfying ‹GP›: a ‹simp_step›, and failure or a state related by
  ‹GQ› (SGC4's ‹ms_solver_check_garbage'_wf› has this shape).›
definition cg_hyp :: "MsSimpSolver_C ptr ⇒ (sst ⇒ bool) ⇒ (sst ⇒ sst ⇒ bool) ⇒ bool" where
  "cg_hyp q GP GQ ≡ ∀u ss1 fr. sr.simp_rep u q ss1 ⟶ sdisj q u ⟶ GP ss1 ⟶
      ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQ ss1 ss2)))⦄"

lemma stail_post_frame:
  assumes P: "stail_post GQ ss1 q out r v" and fr: "lframe A v v'" and d1: "A ∩ sr.ssfp v q = {}" and d2: "A ∩ ptr_span out = {}"
  shows "stail_post GQ ss1 q out r v'"
proof -
  have w: "heap_w8 v' out = heap_w8 v out" using fr d2 by (auto simp: lframe_def heaps_agree_def Int_commute)
  have R: "sr.simp_rep v' q x" if "sr.simp_rep v q x" for x using sr.simp_rep_frame[OF that fr d1] by simp
  have D: "Dead v' (bp q)" if "Dead v (bp q)" using Dead_frame[OF that fr] d1 sr.sfp_ssfp[of v q] by blast
  show ?thesis using P R D w unfolding stail_post_def by metis
qed

lemma simp_tail_spec_s:
  assumes CG: "cg_hyp q GP GQ" and GQW: "⋀ss1 ss2. GQ ss1 ss2 ⟹ W0 (sb ss2)"
    and r: "sr.simp_rep u q ss1" and sd: "sdisj q u" and gp: "GP ss1"
    and lo: "ssloc q u (ptr_span out)" and vo: "IS_VALID(8 word) u out"
  shows "simp_tail (bp q) out ∙ u ⦃λr v. smstep q u (ptr_span out) v ∧ sskeep q u v ∧
           (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧ stail_post GQ ss1 q out r v⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have cellok: "(∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧ ssloc q v (ptr_span out) ∧ IS_VALID(8 word) v out"
    if "smstep q u {} v" for v
    using smstep_cell[OF that lo] vo by simp
  have dead: "smstep q u (ptr_span out) v ∧ sskeep q u v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧
      stail_post GQ ss1 q out (Result 0) v"
    if "smstep q u {} v" "sskeep q u v" "Dead v (bp q)" for v
    using that cellok[OF that(1)] smstep_mono[OF that(1)] by (simp add: stail_post_def)
  have CG': "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQ ss1 ss2)))⦄" for fr
    using CG r sd gp unfolding cg_hyp_def by blast
  show ?thesis
    unfolding simp_tail_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rb])
    apply (rule runs_to_weaken[OF CG'])
    subgoal premises Q for r1 v1
    proof -
      have st1: "smstep q u {} v1" and k1: "sskeep q u v1" using Q simp_step_smstep by blast+
      note C1 = cellok[OF st1]
      consider (d) "r1 = Result 0" "Dead v1 (bp q)"
        | (o) ss2 where "r1 = Result 1" "sr.simp_rep v1 q ss2" "GQ ss1 ss2" using Q by blast
      then show ?thesis
      proof cases
        case d
        then show ?thesis using dead[OF st1 k1] by simp
      next
        case (o ss2)
        note r2 = o(2) and rb2 = sr.simp_rep_base[OF o(2)]
        have sd2: "sdisj q v1" using k1 by (simp add: sskeep_def)
        have w02: "W0 (sb ss2)" by (rule GQW[OF o(3)])
        note RB = lift_base[OF r2 sd2 ms_solver_rebuild_order_heap'_W0[OF rb2 w02] ms_solver_rebuild_order_heap'_sk[OF sskeep_refl[OF sd2]] Int_empty_left]
        show ?thesis
          unfolding o(1)
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF RB])
          subgoal premises U for r2' v2
          proof -
            have st2: "smstep q v1 {} v2" and k2: "sskeep q v1 v2" and ss2: "sstep v1 (bp q) {} v2" using U by simp_all
            have st12: "smstep q u {} v2" by (rule smstep_trans0[OF st1 st2])
            have k12: "sskeep q u v2" by (rule sskeep_trans[OF k1 k2])
            consider (d2) "r2' = Result 0" "Dead v2 (bp q)"
              | (o2) HH IX where "r2' = Result 1" "solver_rep v2 (bp q) (rebuild_eff (sb ss2) HH IX)" "rebuild_ok (sb ss2) HH IX"
              using U by blast
            then show ?thesis
            proof cases
              case d2
              then show ?thesis using dead[OF st12 k12] by simp
            next
              case (o2 HH IX)
              let ?c3 = "rebuild_eff (sb ss2) HH IX"
              have r3: "sr.simp_rep v2 q (ss2⦇sb := ?c3⦈)"
                by (rule rep_after[OF r2 ss2 _ sskeep_ssded[OF k2] o2(2)]) (simp_all add: rebuild_eff_def)
              have sd3: "sdisj q v2" using k2 by (simp add: sskeep_def)
              note C2 = cellok[OF st12]
              note DB = lift_base[OF r3 sd3 simp_db_spec[OF o2(2) ssloc_sloc[OF conjunct1[OF conjunct2[OF C2]]] conjunct2[OF conjunct2[OF C2]]]
                         simp_db_sk[OF sskeep_refl[OF sd3]] ssloc_sofp[OF conjunct1[OF conjunct2[OF C2]]]]
              show ?thesis
                unfolding o2(1)
                apply simp
                apply (rule runs_to_weaken[OF DB])
                subgoal premises V for r3' w
                proof -
                  have st3: "smstep q v2 (ptr_span out) w" and k3: "sskeep q v2 w" and ss3: "sstep v2 (bp q) (ptr_span out) w"
                    and ty3: "∀x∈ptr_span out. heap_typing w x = heap_typing v2 x"
                    using V by simp_all
                  have st: "smstep q u (ptr_span out) w" by (rule smstep_trans0[OF st12 st3])
                  have k: "sskeep q u w" by (rule sskeep_trans[OF k12 k3])
                  have ty: "∀x∈ptr_span out. heap_typing w x = heap_typing u x" using ty3 C2 by simp
                  have P: "stail_post GQ ss1 q out r3' w"
                  proof -
                    consider (d3) "r3' = Result 0" "Dead w (bp q)"
                      | (o3) "r3' = Result 1" "heap_w8 w out = 1" "solver_rep w (bp q) (simpdb_upd ?c3 (length (trail ?c3)))"
                      using V by blast
                    then show ?thesis
                    proof cases
                      case d3 then show ?thesis by (simp add: stail_post_def)
                    next
                      case o3
                      have r4: "sr.simp_rep w q ((ss2⦇sb := ?c3⦈)⦇sb := simpdb_upd ?c3 (length (trail ?c3))⦈)"
                        by (rule rep_after[OF r3 ss3 ssloc_sofp[OF conjunct1[OF conjunct2[OF C2]]] sskeep_ssded[OF k3] o3(3)])
                           (simp add: simpdb_upd_def)
                      have e: "length (trail ?c3) = length (trail (sb ss2))" by (simp add: rebuild_eff_def)
                      show ?thesis unfolding stail_post_def using o3 r4 e o(3) o2(3) by auto
                    qed
                  qed
                  show ?thesis using st k ty P by simp
                qed
                done
            qed
          qed
          done
      qed
    qed
    done
qed

lemma cfp_typing_upd[simp]: "cfp (heap_typing_update g u) p c = cfp u p c"
  by (cases c) (simp_all add: int.fp_def int.blk_def cref.fp_def cref.blk_def
            real.fp_def real.blk_def heap_fp_def wl_fp_def wlist.fp_def wlist.blk_def
            watcher.blk_def arena_fp_def alloc.fp_def alloc.blk_def lblk_def)

lemma sfp_typing_upd[simp]: "sfp (heap_typing_update g u) p = sfp u p"
  by (simp add: sfp_def cblk_def)

lemma scfp_typing_upd[simp]: "sr.scfp (heap_typing_update g u) q c = sr.scfp u q c"
  by (cases c) (simp_all add: int.fp_def int.blk_def cref.fp_def cref.blk_def
            real.fp_def real.blk_def heap_fp_def wl_fp_def wlist.fp_def wlist.blk_def
            watcher.blk_def arena_fp_def alloc.fp_def alloc.blk_def lblk_def occ_fp_def occv.fp_def occv.blk_def queue_fp_def)

lemma scfp_w32_upd[simp]: "sr.scfp (heap_w32_update g u) q c = sr.scfp u q c"
  by (cases c) (simp_all add: int.fp_def int.blk_def cref.fp_def cref.blk_def
            real.fp_def real.blk_def heap_fp_def wl_fp_def wlist.fp_def wlist.blk_def
            watcher.blk_def arena_fp_def alloc.fp_def alloc.blk_def lblk_def occ_fp_def occv.fp_def occv.blk_def queue_fp_def)

lemma ssfp_w32_fold: "sr.ssfp (fold (λi. heap_w32_update (f i)) xs t) q = sr.ssfp t q"
  by (induction xs arbitrary: t) (simp_all add: sr.ssfp_def sr.sofp_def sr.scblk_def)

lemma ssfp_w32_release: "sr.ssfp (heap_w32.stack_ptr_release n ptr t) q = sr.ssfp t q"
  using ssfp_w32_fold[of "λi h. h(ptr +⇩p int i := ZERO(32 word))" "[0..<n]" t q]
  by (simp add: heap_w32.stack_ptr_release_def sr.ssfp_def sr.sofp_def sr.scblk_def)

text ‹Copy of ‹w32_stack_wrapV› (Maintain2.thy:174) on the simplifier.›
lemma w32_stack_wrapS:
  assumes r: "sr.simp_rep s q ss"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(32 word) (heap_typing s)"
    and body: "⋀s1. s1 = heap_w32.stack_ptr_acquire 1 vs ptr d s ⟹ sr.simp_rep s1 q ss ⟹ sr.ssfp s1 q = sr.ssfp s q ⟹ IS_VALID(32 word) s1 ptr ⟹
                root_ptr_valid (heap_typing s1) ptr ⟹ ssloc q s1 (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹
        f ∙ s1 ⦃λr t. smstep q s1 (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ Rr r t⦄"
    and Rst: "⋀r t. Rr r t ⟹ ptr_span ptr ∩ sr.ssfp t q = {} ⟹ lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t) ⟹
                     Rr r (heap_w32.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           smstep q s Y (heap_w32.stack_ptr_release 1 ptr t) ∧ Rr r (heap_w32.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w32.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w32_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
  have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF r fr1 dj0])
  have v1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sr.ssfp s q) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "ssloc q ?s1 (ptr_span ptr)" unfolding ssloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF refl r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1]])
    fix r t
    assume P: "smstep q ?s1 (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧ Rr r t"
    obtain B where b: "sfresh ?s1 (sr.ssfp ?s1 q) B" "lframe (sr.ssfp ?s1 q ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sr.ssfp t q ⊆ sr.ssfp ?s1 q ∪ B"
      using P by (auto simp: smstep_def)
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sr.ssfp ?s1 q ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_w32.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w32_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sr.ssfp t q = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sr.ssfp s q) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have e3: "sr.ssfp ?t3 q = sr.ssfp t q" by (rule ssfp_w32_release)
    have L: "lframe (sr.ssfp s q ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sr.ssfp ?s1 q ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "smstep q s Y ?t3" unfolding smstep_def using L sfB e3 b(3) r1 by blast
    moreover have "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
    ultimately show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ smstep q s Y ?t3 ∧ Rr r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

section ‹The removal part of ‹ms_solver_simplify› on the simplifier›

lemma rse_hooks[simp]: "hooks (remove_satisfied_eff c lr) = hooks c"
  by (simp add: remove_satisfied_eff_def)

lemma seq_cell:
  fixes out :: "8 word ptr"
  assumes st1: "smstep q s {} t" and k1: "sskeep q s t" and lo: "ssloc q s (ptr_span out)"
    and P: "smstep q t (ptr_span out) u ∧ sskeep q t u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x)"
  shows "smstep q s (ptr_span out) u ∧ sskeep q s u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing s x)"
  using smstep_trans0[OF st1] sskeep_trans[OF k1] smstep_cell[OF st1 lo Int_empty_right] P by auto

lemma simp_rm_spec_s:
  assumes CG: "cg_hyp q GP GQ" and GQW: "⋀ss1 ss2. GQ ss1 ss2 ⟹ W0 (sb ss2)"
    and r: "sr.simp_rep t q ss" and w1: "swf H R X Z (sb ss)" and d1: "dl (sb ss) = 0"
    and rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}"
    and sd: "sdisj q t" and lo: "ssloc q t (ptr_span out)" and vo: "IS_VALID(8 word) t out"
    and gp: "GP (ss⦇sb := simp_removed (sb ss)⦈)"
  shows "simp_rm (bp q) out ∙ t ⦃λr u. smstep q t (ptr_span out) u ∧ sskeep q t u ∧
           (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
           ((r = Result 0 ∧ Dead u (bp q)) ∨ stail_post GQ (ss⦇sb := simp_removed (sb ss)⦈) q out r u)⦄"
proof -
  let ?c1 = "sb ss" let ?c2 = "remove_satisfied_eff ?c1 True"
  let ?S = "ss⦇sb := simp_removed (sb ss)⦈"
  note rb = sr.simp_rep_base[OF r]
  have RS1: "ms_solver_remove_satisfied' (bp q) (PTR(MsCRefVec_C) &(bp q→[''learnts_C''])) ∙ t ⦃λres u. sstep t (bp q) {} u ∧
     ((res = Result 1 ∧ solver_rep u (bp q) ?c2 ∧ swf H R X Z ?c2) ∨ (res = Result 0 ∧ Dead u (bp q)))⦄"
    using ms_solver_remove_satisfied'_swf[OF rb w1 d1, of True] by simp
  note L1 = lift_base[OF r sd RS1 ms_solver_remove_satisfied'_sk[OF sskeep_refl[OF sd]] Int_empty_left]
  have cellok: "(∀x∈ptr_span out. heap_typing v x = heap_typing t x) ∧ ssloc q v (ptr_span out) ∧ IS_VALID(8 word) v out"
    if "smstep q t {} v" for v
    using smstep_cell[OF that lo] vo by simp
  have dead: "smstep q t (ptr_span out) v ∧ sskeep q t v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing t x) ∧
      ((Result (0::8 word) = Result 0 ∧ Dead v (bp q)) ∨ stail_post GQ ?S q out (Result 0) v)"
    if "smstep q t {} v" "sskeep q t v" "Dead v (bp q)" for v
    using that cellok[OF that(1)] smstep_mono[OF that(1)] by simp
  have tail: "simp_tail (bp q) out ∙ v ⦃λr u. smstep q t (ptr_span out) u ∧ sskeep q t u ∧
      (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧ ((r = Result 0 ∧ Dead u (bp q)) ∨ stail_post GQ ?S q out r u)⦄"
    if rv: "sr.simp_rep v q ?S" and st: "smstep q t {} v" and k: "sskeep q t v" for v
  proof -
    have lv: "ssloc q v (ptr_span out)" and vv: "IS_VALID(8 word) v out" using cellok[OF st] by simp_all
    have sdv: "sdisj q v" using k by (simp add: sskeep_def)
    show ?thesis
    proof (rule runs_to_weaken[OF simp_tail_spec_s[OF CG GQW rv sdv gp lv vv]])
      fix r u assume P: "smstep q v (ptr_span out) u ∧ sskeep q v u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing v x) ∧
                         stail_post GQ ?S q out r u"
      have "smstep q t (ptr_span out) u ∧ sskeep q t u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x)"
        by (rule seq_cell[OF st k lo]) (use P in simp)
      then show "smstep q t (ptr_span out) u ∧ sskeep q t u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
          ((r = Result 0 ∧ Dead u (bp q)) ∨ stail_post GQ ?S q out r u)" using P by simp
    qed
  qed
  show ?thesis
    unfolding simp_rm_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF L1])
    subgoal premises A for r1 t1
    proof (cases "r1 = Result 0")
      case True
      then have "smstep q t {} t1" "sskeep q t t1" "Dead t1 (bp q)" using A by auto
      then show ?thesis using True dead by (simp; runs_to_vcg; simp)
    next
      case False
      then have r1: "r1 = Result 1" and R1: "solver_rep t1 (bp q) ?c2" and W2: "swf H R X Z ?c2"
        and st1: "smstep q t {} t1" and k1: "sskeep q t t1" and ss1: "sstep t (bp q) {} t1" using A by auto
      have r2: "sr.simp_rep t1 q (ss⦇sb := ?c2⦈)" by (rule rep_after[OF r ss1 _ sskeep_ssded[OF k1] R1]) simp_all
      have rsf: "(remove_satisfied_C (heap_MsSolver_C t1 (bp q)) ≠ 0) = remove_satisfied (cfg ?c1)"
        using solver_rep_scalars_heap[OF R1] by (simp add: scalars_fields_def)
      show ?thesis
      proof (cases "remove_satisfied (cfg ?c1)")
        case False
        have e: "simp_removed ?c1 = ?c2" using False by (simp add: simp_removed_def)
        show ?thesis
          using r1 apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
          subgoal using rsf False by simp
          subgoal by (rule runs_to_weaken[OF tail[OF _ st1 k1]]) (use r2 e in simp_all)
          done
      next
        case True
        let ?c3 = "remove_satisfied_eff ?c2 False"
        have e: "simp_removed ?c1 = ?c3" using True by (simp add: simp_removed_def)
        have R0: "R = {}" by (rule rsR[OF True])
        have d2: "dl ?c2 = 0" using d1 by simp
        have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
        have RS2: "ms_solver_remove_satisfied' (bp q) (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])) ∙ t1 ⦃λres u. sstep t1 (bp q) {} u ∧
           ((res = Result 1 ∧ solver_rep u (bp q) ?c3 ∧ swf H R X Z ?c3) ∨ (res = Result 0 ∧ Dead u (bp q)))⦄"
        proof -
          have e: "PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']) = cvp (bp q) (rf False)"
            by (simp only: base_clauses_ptr rf_def if_False)
          have lr0: "¬ False ⟹ R = {}" using R0 by simp
          show ?thesis unfolding e by (rule ms_solver_remove_satisfied'_swf[OF R1 W2 d2 lr0])
        qed
        note L2 = lift_base[OF r2 sd1 RS2 ms_solver_remove_satisfied'_sk[OF sskeep_refl[OF sd1]] Int_empty_left]
        show ?thesis
          using r1 apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
           prefer 2 subgoal using rsf True by simp
          apply (rule runs_to_weaken[OF L2])
          subgoal premises B for r2' t2
          proof -
            have st2: "smstep q t {} t2" using smstep_trans0[OF st1] B by blast
            have k2: "sskeep q t t2" using sskeep_trans[OF k1] B by blast
            show ?thesis
            proof (cases "r2' = Result 0")
              case True
              then have "Dead t2 (bp q)" using B by auto
              then show ?thesis using True dead[OF st2 k2] by (simp; runs_to_vcg; simp)
            next
              case False
              then have r2': "r2' = Result 1" and R2: "solver_rep t2 (bp q) ?c3" and ss2: "sstep t1 (bp q) {} t2"
                and kk: "sskeep q t1 t2" using B by auto
              have r3: "sr.simp_rep t2 q (ss⦇sb := ?c3⦈)"
                using rep_after[OF r2 ss2 _ sskeep_ssded[OF kk] R2] by simp
              show ?thesis
                using r2' apply simp
                apply runs_to_vcg
                by (rule runs_to_weaken[OF tail[OF _ st2 k2]]) (use r3 e in simp_all)
            qed
          qed
          done
      qed
    qed
    done
qed

section ‹The body of ‹ms_solver_simplify› on the simplifier›

lemma sskeep_frame:
  assumes k: "sskeep q s t" and fr: "lframe A t t'" and d: "A ∩ ptr_span q = {}"
    and g: "ghost'state_'' t' = ghost'state_'' t"
  shows "sskeep q s t'"
proof -
  have "ssded q t t'" by (rule lframe_ssded[OF fr]) (use d in blast)
  then have sd: "ssded q s t'" using k by (simp add: sskeep_def ssded_def)
  have ty: "∀x∈ptr_span q. heap_typing t' x = heap_typing t x" using lframe_typing_out[OF fr] d by blast
  have "root_ptr_valid (heap_typing t') q" using root_ptr_valid_cong[OF _ ty] k by (auto simp: sskeep_def sdisj_def)
  then have "sdisj q t'" using k g by (simp add: sskeep_def sdisj_def)
  then show ?thesis using sd by (simp add: sskeep_def)
qed

lemma ghost_w32_fold[simp]: "ghost'state_'' (fold (λi. heap_w32_update (f i)) xs t) = ghost'state_'' t"
  by (induction xs arbitrary: t) simp_all

lemma ghost_w32_acq[simp]: "ghost'state_'' (heap_w32.stack_ptr_acquire n vs p d s) = ghost'state_'' s"
  by (simp add: heap_w32.stack_ptr_acquire_def)

lemma ghost_w32_rel[simp]: "ghost'state_'' (heap_w32.stack_ptr_release n p s) = ghost'state_'' s"
  by (simp add: heap_w32.stack_ptr_release_def)

lemma sskeep_w8: "sskeep q s t ⟹ sskeep q s (heap_w8_update f t)"
  by (simp add: sskeep_def ssded_def sdisj_def)

lemma sskeep_smap: "sskeep q s t ⟹ sskeep q s (heap_MsSolver_C_map p g t)"
  by (simp add: sskeep_def ssded_def sdisj_def)

text ‹Outcomes of ‹ms_solver_simplify› on the simplifier (as ‹simp_post›,
  Maintain2.thy:397): failure; not ‹ok› at entry; a propagation conflict
  (‹ok := false›); the ‹simpDB› shortcut; the tail outcome after the
  removal of satisfied clauses (‹stail_post›).›
definition ssimp_post :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ (sst ⇒ sst ⇒ bool) ⇒ sst ⇒
    MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ssimp_post H R X Z GQ ss q out r t ≡
     (r = Result 0 ∧ Dead t (bp q)) ∨
     (r = Result 1 ∧ ¬ ok (sb ss) ∧ sr.simp_rep t q ss ∧ heap_w8 t out = 0) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧
        (∃c1 cr qc. spg_post H R X Z (sb ss) c1 cr ∧ SCM H R X Z c1 cr qc ∧ sr.simp_rep t q (ss⦇sb := c1⦇ok := False⦈⦈))) ∨
     (r = Result 1 ∧ heap_w8 t out = 1 ∧
        (∃c1. spg_post H R X Z (sb ss) c1 cref_undef ∧ sr.simp_rep t q (ss⦇sb := c1⦈))) ∨
     (∃c1. spg_post H R X Z (sb ss) c1 cref_undef ∧ stail_post GQ (ss⦇sb := simp_removed c1⦈) q out r t)"

lemma ssimp_post_frame:
  assumes P: "ssimp_post H R X Z GQ ss q out r t" and fr: "lframe A t t'" and d1: "A ∩ sr.ssfp t q = {}"
    and d2: "A ∩ ptr_span out = {}"
  shows "ssimp_post H R X Z GQ ss q out r t'"
proof -
  have w: "heap_w8 t' out = heap_w8 t out" using fr d2 by (auto simp: lframe_def heaps_agree_def Int_commute)
  have Rr: "sr.simp_rep t' q x" if "sr.simp_rep t q x" for x using sr.simp_rep_frame[OF that fr d1] by simp
  have D: "Dead t' (bp q)" if "Dead t (bp q)" using Dead_frame[OF that fr] d1 sr.sfp_ssfp[of t q] by blast
  have T: "stail_post GQ x q out r t'" if "stail_post GQ x q out r t" for x by (rule stail_post_frame[OF that fr d1 d2])
  show ?thesis using P Rr D w T unfolding ssimp_post_def by metis
qed

lemma simp_body_spec_s:
  assumes CG: "cg_hyp q GP GQ" and GQW: "⋀ss1 ss2. GQ ss1 ss2 ⟹ W0 (sb ss2)"
    and r: "sr.simp_rep s1 q ss" and w: "swf H R X Z (sb ss)" and okc: "ok (sb ss)" and d0: "tlim (sb ss) = []"
    and rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" and sd: "sdisj q s1"
    and lc: "ssloc q s1 (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
    and lo: "ssloc q s1 (ptr_span out)" and vo: "IS_VALID(8 word) s1 out"
    and dco: "ptr_span cf ∩ ptr_span out = {}"
    and GPI: "⋀c1. spg_post H R X Z (sb ss) c1 cref_undef ⟹ GP (ss⦇sb := simp_removed c1⦈)"
  shows "simp_body (bp q) out cf ∙ s1 ⦃λr t. smstep q s1 (ptr_span cf ∪ ptr_span out) t ∧ sskeep q s1 t ∧
           (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
           ssimp_post H R X Z GQ ss q out r t⦄"
proof -
  let ?X = "ptr_span cf ∪ ptr_span out" and ?cs = "sb ss"
  note rb = sr.simp_rep_base[OF r]
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  note PG = ms_solver_propagate'_swf_ty0[OF rb w okc ssloc_sloc[OF lc] vc]
  note L = lift_base[OF r sd PG ms_solver_propagate'_sk[OF sskeep_refl[OF sd]] ssloc_sofp[OF lc]]
  define BP where "BP = (λr t. smstep q s1 ?X t ∧ sskeep q s1 t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
                              (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧ ssimp_post H R X Z GQ ss q out r t)"
  show ?thesis
    unfolding simp_body_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF L])
    subgoal premises P for r1 t1
    proof -
      have st1: "smstep q s1 (ptr_span cf) t1" and k1: "sskeep q s1 t1" and ss1: "sstep s1 (bp q) (ptr_span cf) t1"
        and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x" using P by simp_all
      note O1 = smstep_cell[OF st1 lo]
      have lo1: "ssloc q t1 (ptr_span out)" and vo1: "IS_VALID(8 word) t1 out"
        and to1: "∀x∈ptr_span out. heap_typing t1 x = heap_typing s1 x" using O1 dco vo by (auto simp: Int_commute)
      have w8e: "heap_w8 t1 out = heap_w8 s1 out" by (rule ssloc_w8[OF st1 lo]) (use dco in ‹simp add: Int_commute›)
      have lc1: "ssloc q t1 (ptr_span cf)" by (rule ssloc_step[OF st1 tc1 lc])
      have vc1: "IS_VALID(32 word) t1 cf"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rc tc1]] by simp
      have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
      have BPI: "BP r u" if "smstep q t1 (ptr_span out) u" "sskeep q t1 u"
        "∀x∈ptr_span out. heap_typing u x = heap_typing t1 x" "ssimp_post H R X Z GQ ss q out r u" for r u
      proof -
        have "smstep q s1 (ptr_span cf ∪ ptr_span out) u" by (rule smstep_trans[OF st1 that(1) lc1])
        moreover have "∀x∈ptr_span cf. heap_typing u x = heap_typing t1 x"
          using smstep_cell[OF that(1) lc1] dco by blast
        ultimately show ?thesis using that tc1 to1 sskeep_trans[OF k1 that(2)] by (simp add: BP_def)
      qed
      show ?thesis
      proof (cases "r1 = Result 0")
        case True
        then have dd: "Dead t1 (bp q)" using P by simp
        have B: "BP (Result 0) t1" by (rule BPI[OF smstep_refl sskeep_refl[OF sd1]]) (use dd in ‹simp_all add: ssimp_post_def›)
        show ?thesis using True B by (simp add: BP_def; runs_to_vcg; simp)
      next
        case False
        then obtain c1 where r1: "r1 = Result 1" and R1: "solver_rep t1 (bp q) c1"
          and pp: "spg_post H R X Z ?cs c1 (heap_w32 t1 cf)" using P by auto
        have pr: "prel ?cs c1" by (rule spg_postD(1)[OF pp])
        have hk: "hooks c1 = hooks ?cs" using pr by (simp add: prel_def)
        have r1s: "sr.simp_rep t1 q (ss⦇sb := c1⦈)"
          by (rule rep_after[OF r ss1 ssloc_sofp[OF lc] sskeep_ssded[OF k1] R1 hk])
        have main: "(do {
            guard (λs. IS_VALID(32 word) s cf);
            condition (λs. heap_w32 s cf ≠ 0xFFFFFFFF)
              (do {
                 guard (λs. IS_VALID(MsSolver_C) s (bp q));
                 modify (λs. heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp q))) s);
                 guard (λs. IS_VALID(8 word) s out);
                 modify (heap_w8_update (λh. h(out := 0)));
                 return 1
               })
              (do {
                 guard (λs. IS_VALID(MsSolver_C) s (bp q));
                 ret ← gets (λs. 0 ≤ sint (simpDB_assigns_C (heap_MsSolver_C s (bp q))));
                 ret ← gets (λs. ret ∧ MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp q))) =
                                       SCAST(32 signed → 64) (simpDB_assigns_C (heap_MsSolver_C s (bp q))));
                 ret ← condition (λs. ret) (return 1)
                         (gets (λs. if 0 < sint (simpDB_props_C (heap_MsSolver_C s (bp q))) then 1 else (0::int)));
                 condition (λs. ret ≠ 0)
                   (do {
                      guard (λs. IS_VALID(8 word) s out);
                      modify (heap_w8_update (λh. h(out := 1)));
                      return 1
                    })
                   (simp_rm (bp q) out)
               })
          }) ∙ t1 ⦃BP⦄"
        proof (cases "heap_w32 t1 cf = cref_undef")
          case False
          note OK = ok_write_step[OF R1]
          let ?t2 = "heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t1 (bp q))) t1"
          have k2: "sskeep q t1 ?t2" by (rule sskeep_smap[OF sskeep_refl[OF sd1]])
          note S2 = sstep_smstep[OF r1s OK[THEN conjunct2] Int_empty_left]
          have r2: "sr.simp_rep ?t2 q (ss⦇sb := c1⦇ok := False⦈⦈)"
            using rep_after[OF r1s OK[THEN conjunct2] Int_empty_left sskeep_ssded[OF k2] OK[THEN conjunct1]] hk by simp
          note O2 = smstep_cell[OF S2[THEN conjunct1] lo1 Int_empty_right]
          have lo2: "ssloc q ?t2 (ptr_span out)" and vo2: "IS_VALID(8 word) ?t2 out" using O2 vo1 by simp_all
          note W = out_write_step[OF OK[THEN conjunct1] ssloc_sloc[OF lo2], of 0]
          let ?t3 = "heap_w8_update (λh. h(out := 0)) ?t2"
          have k3: "sskeep q t1 ?t3" by (rule sskeep_w8[OF k2])
          have r3: "sr.simp_rep ?t3 q (ss⦇sb := c1⦇ok := False⦈⦈)"
            using rep_after[OF r2 W[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo2] _ W[THEN conjunct1]]
              sskeep_ssded[OF sskeep_w8[OF sskeep_refl[OF sskeep_sdisj[OF k2]]]] by simp
          note S3 = sstep_smstep[OF r2 W[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo2]]
          have st3: "smstep q t1 (ptr_span out) ?t3" by (rule smstep_trans0[OF S2[THEN conjunct1] S3[THEN conjunct1]])
          have ty3: "∀x∈ptr_span out. heap_typing ?t3 x = heap_typing t1 x" using W O2 by simp
          have cm: "∃qc. SCM H R X Z c1 (heap_w32 t1 cf) qc" using spg_postD(3)[OF pp] False by auto
          have B: "BP (Result 1) ?t3"
            by (rule BPI[OF st3 k3 ty3]) (use W r3 pp cm in ‹auto simp: ssimp_post_def›)
          have ne: "heap_w32 t1 cf ≠ 0xFFFFFFFF" using False by (simp add: cref_undef_def)
          show ?thesis
            apply runs_to_vcg
            using vc1 ne solver_rep_valid[OF R1] solver_rep_valid[OF OK[THEN conjunct1]] vo2 B by simp_all
        next
          case True
          have pu: "spg_post H R X Z ?cs c1 cref_undef" using pp True by simp
          have sw1: "swf H R X Z c1" using spg_post_swf(1)[OF pu] by simp
          have d1: "dl c1 = 0" using pr d0 by (simp add: prel_def dl_def)
          have rs1: "remove_satisfied (cfg c1) ⟹ R = {}" using pr rsR by (simp add: prel_def)
          have gp: "GP ((ss⦇sb := c1⦈)⦇sb := simp_removed (sb (ss⦇sb := c1⦈))⦈)" using GPI[OF pu] by simp
          have sw1': "swf H R X Z (sb (ss⦇sb := c1⦈))" and d1': "dl (sb (ss⦇sb := c1⦈)) = 0"
            and rs1': "remove_satisfied (cfg (sb (ss⦇sb := c1⦈))) ⟹ R = {}" using sw1 d1 rs1 by simp_all
          note RM = simp_rm_spec_s[OF CG GQW r1s sw1' d1' rs1' sd1 lo1 vo1 gp]
          have RM': "simp_rm (bp q) out ∙ t1 ⦃BP⦄"
            by (rule runs_to_weaken[OF RM]) (use BPI pu in ‹auto simp: ssimp_post_def›)
          note W = out_write_step[OF R1 ssloc_sloc[OF lo1], of 1]
          let ?t2 = "heap_w8_update (λh. h(out := 1)) t1"
          have k2: "sskeep q t1 ?t2" by (rule sskeep_w8[OF sskeep_refl[OF sd1]])
          have r2: "sr.simp_rep ?t2 q (ss⦇sb := c1⦈)"
            using rep_after[OF r1s W[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo1] sskeep_ssded[OF k2] W[THEN conjunct1]] by simp
          note S2 = sstep_smstep[OF r1s W[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo1]]
          have B: "BP (Result 1) ?t2"
            by (rule BPI[OF S2[THEN conjunct1] k2]) (use W r2 pu in ‹auto simp: ssimp_post_def›)
          have eq: "heap_w32 t1 cf = 0xFFFFFFFF" using True by (simp add: cref_undef_def)
          show ?thesis
            supply RM'[runs_to_vcg]
            apply runs_to_vcg
            using vc1 eq solver_rep_valid[OF R1] vo1 B by simp_all
        qed
        show ?thesis
          using r1 main by (simp add: BP_def)
      qed
    qed
    done
qed

section ‹‹ms_solver_simplify› on the embedded base solver›

text ‹The whole function in the simplifier phase, under ‹swf›, parametric in
  the collection (‹cg_hyp q GP GQ›: ‹check_garbage› through the collect
  hook from a state satisfying ‹GP›, result related by ‹GQ›).  ‹GPI›: the
  state after propagation and removal of satisfied clauses satisfies ‹GP›.
  Configuration: ‹remove_satisfied› is false in the simp phase
  (‹ms_simp_init›); if it is true, no clause may be lazily removed.›
theorem ms_solver_simplify'_simp:
  assumes CG: "cg_hyp q GP GQ" and GQW: "⋀ss1 ss2. GQ ss1 ss2 ⟹ W0 (sb ss2)"
    and r: "sr.simp_rep s q ss" and w: "swf H R X Z (sb ss)"
    and rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" and sd: "sdisj q s"
    and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and GPI: "⋀c1. spg_post H R X Z (sb ss) c1 cref_undef ⟹ GP (ss⦇sb := simp_removed c1⦈)"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_post H R X Z GQ ss q out r t⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have SC: "(MsSolver_C.ok_C (heap_MsSolver_C s (bp q)) ≠ 0) = ok (sb ss)"
    "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = failed (sb ss)"
    using solver_rep_scalars_heap[OF rb] by (simp_all add: scalars_fields_def)
  have TLs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(bp q→[''trail_lim_C''])))) = length (tlim (sb ss))"
    using irep_len[OF solver_rep_ivec[OF rb, of ITrailLim]] by simp
  have FA: "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
            ssimp_post H R X Z GQ ss q out (Result 0) t" if "sskeep q s t" "sfailed q ss s t" for t
  proof -
    have st: "smstep q s {} t" and rt: "sr.simp_rep t q (sfail ss)" using that(2) simp_step_smstep by (auto simp: sfailed_def)
    have "Dead t (bp q)" using DeadI[OF sr.simp_rep_base[OF rt]] by simp
    then show ?thesis using that(1) smstep_mono[OF st] smstep_cell[OF st lo] by (simp add: ssimp_post_def)
  qed
  note W0 = out_write_step[OF rb ssloc_sloc[OF lo], of 0]
  let ?t0 = "heap_w8_update (λh. h(out := 0)) s"
  have N: "smstep q s (ptr_span out) ?t0 ∧ sskeep q s ?t0 ∧ (∀x∈ptr_span out. heap_typing ?t0 x = heap_typing s x) ∧
           sr.simp_rep ?t0 q ss ∧ heap_w8 ?t0 out = 0"
  proof -
    have k: "sskeep q s ?t0" by (rule sskeep_w8[OF sskeep_refl[OF sd]])
    have "sr.simp_rep ?t0 q (ss⦇sb := sb ss⦈)"
      by (rule rep_after[OF r W0[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo] sskeep_ssded[OF k] W0[THEN conjunct1] refl])
    then show ?thesis using sstep_smstep[OF r W0[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo]] k W0 by simp
  qed
  have qnst: "ptr_span q ∩ stack_free (heap_typing s) = {}"
    using sr.simp_rep_stack_disj[OF r] sr.span_ssfp[of q s] by blast
  show ?thesis
    unfolding simp_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal
      by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sd]] solver_fail'_sfailed[OF r]]])
         (use FA in blast)
    subgoal by (rule vo)
    subgoal using N by simp
    subgoal using N SC by (simp add: ssimp_post_def)
    prefer 2
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using A(4) by simp
      have okc: "ok (sb ss)" using A(3) SC by simp
      have d0: "tlim (sb ss) = []" using A(2) TLs by (simp add: unat_eq_zero)
      note sfa = stack_alloc_facts[OF al]
      have dco: "ptr_span ptr ∩ ptr_span out = {}" using sfa(2) lo by (auto simp: ssloc_def)
      have dpq: "ptr_span ptr ∩ ptr_span q = {}" using sfa(2) qnst by blast
      define Rr where "Rr = (λr u. ssimp_post H R X Z GQ ss q out r u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing s x) ∧
                                  sskeep q s u)"
      have W: "simp_body (bp q) out ptr ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
                 smstep q s (ptr_span out) (heap_w32.stack_ptr_release 1 ptr t) ∧ Rr r (heap_w32.stack_ptr_release 1 ptr t)⦄"
      proof (rule w32_stack_wrapS[OF r al])
        fix s1 assume e1: "s1 = heap_w32.stack_ptr_acquire 1 vs ptr d s" and r1: "sr.simp_rep s1 q ss"
          and sf1: "sr.ssfp s1 q = sr.ssfp s q" and "IS_VALID(32 word) s1 ptr"
          and rv1: "root_ptr_valid (heap_typing s1) ptr" and lc1: "ssloc q s1 (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1"
        have k1: "sskeep q s s1" by (rule sskeep_frame[OF sskeep_refl[OF sd] f1 dpq]) (simp add: e1)
        have sd1: "sdisj q s1" using k1 by (simp add: sskeep_def)
        have ty: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x" using lframe_typing_out[OF f1] dco by blast
        have lo1: "ssloc q s1 (ptr_span out)" using lo ty sf1 stack_free_pt[of _ "heap_typing s1" "heap_typing s"]
          by (auto simp: ssloc_def)
        have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1, of out] dco vo by (simp add: Int_commute)
        show "simp_body (bp q) out ptr ∙ s1 ⦃λr t. smstep q s1 (ptr_span ptr ∪ ptr_span out) t ∧
                (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ Rr r t⦄"
          unfolding Rr_def
          by (rule runs_to_weaken[OF simp_body_spec_s[OF CG GQW r1 w okc d0 rsR sd1 lc1 rv1 lo1 vo1 dco GPI]])
             (use ty sskeep_trans[OF k1] in auto)
      next
        fix r t assume a: "Rr r t" "ptr_span ptr ∩ sr.ssfp t q = {}" "lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t)"
        have "∀x∈ptr_span out. heap_typing (heap_w32.stack_ptr_release 1 ptr t) x = heap_typing t x"
          using lframe_typing_out[OF a(3)] dco by blast
        moreover have "sskeep q s (heap_w32.stack_ptr_release 1 ptr t)"
          by (rule sskeep_frame[OF _ a(3) dpq]) (use a(1) in ‹simp_all add: Rr_def›)
        ultimately show "Rr r (heap_w32.stack_ptr_release 1 ptr t)"
          using ssimp_post_frame[OF conjunct1[OF a(1)[unfolded Rr_def]] a(3) a(2) dco] a(1) unfolding Rr_def by simp
      qed
      show ?thesis
        using W by (simp add: Rr_def conj_comms)
    qed
    subgoal using N SC by (simp add: ssimp_post_def)
    done
qed

section ‹‹swf› of the outcomes›

lemma wfc_ctr:
  assumes "wfc c" "dec_vars Kc = dec_vars (ctr c)" "clauses_literals Kc = clauses_literals (ctr c)"
    "learnts_literals Kc = learnts_literals (ctr c)"
  shows "wfc (c⦇ctr := Kc⦈)"
proof -
  have l: "lv (c⦇ctr := Kc⦈) = lv c" by (simp add: lv_def fun_eq_iff)
  have w: "wl_inv n (c⦇ctr := Kc⦈) = wl_inv n c" for n by (simp add: wl_inv_def l clits_def cl_def db_refs_def)
  let ?c = "c⦇ctr := Kc⦈"
  have e: "W0 ?c = W0 c" "W1 ?c = W1 c" "W2 ?c = W2 c" "W3 ?c = W3 c" "W8 ?c = W8 c" "W9 ?c = W9 c"
    by (rule W0_cong W1_cong W2_cong W3_cong W8_cong bcp_W9_cong; simp)+
  have f: "W4 ?c = W4 c" "W6 ?c = W6 c" "W7 ?c = W7 c"
    by (simp_all add: W4_def W6_def W7_def l w clits_def cl_def db_refs_def)
  have g: "W10 ?c" using assms(1-4) by (simp add: wfc_def W10_def clits_def cl_def)
  show ?thesis using assms(1) e f g by (simp add: wfc_def)
qed

lemma wfc_simpdb: "wfc c ⟹ wfc (simpdb_upd c n)"
  unfolding simpdb_upd_def by (rule wfc_ctr) simp_all

lemma swf_wfc: "swf H R X Z c ⟹ wfc (SD R c)"
  using swfD[of H R X Z c] W0_cong[of "SD R c" c] W1_cong[of "SD R c" c] W2_cong[of "SD R c" c]
    W3_cong[of "SD R c" c] W8_cong[of "SD R c" c] bcp_W9_cong[of "SD R c" c]
  by (simp add: wfc_def)

theorem swf_simpdb: "swf H R X Z c ⟹ swf H R X Z (simpdb_upd c n)"
proof -
  assume w: "swf H R X Z c"
  have "SD R (simpdb_upd c n) = simpdb_upd (SD R c) n"
    by (simp add: Simp_State.drop_refs_def simpdb_upd_def)
  then have "wfc (SD R (simpdb_upd c n))" using wfc_simpdb[OF swf_wfc[OF w]] by simp
  then show ?thesis by (rule swf_transfer[OF w]) (simp_all add: simpdb_upd_def)
qed

text ‹The base after the tail outcome is ‹swf› whenever the collection keeps
  some ‹swf›.›
corollary stail_post_swf:
  assumes P: "stail_post GQ ss1 q out (Result 1) v"
    and GQS: "⋀ss2. GQ ss1 ss2 ⟹ swf H R X Z (sb ss2)"
  shows "∃ss3. sr.simp_rep v q ss3 ∧ swf H R X Z (sb ss3) ∧ heap_w8 v out = 1"
proof -
  obtain ss2 HH IX where g: "GQ ss1 ss2" "rebuild_ok (sb ss2) HH IX" and o: "heap_w8 v out = 1"
    and rv: "sr.simp_rep v q (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)"
    using P by (auto simp: stail_post_def)
  have "swf H R X Z (simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2))))"
    by (rule swf_simpdb[OF rebuild_swf[OF GQS[OF g(1)] g(2)]])
  then show ?thesis using rv o by (intro exI[of _ "ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈"]) simp
qed

end
