(* Layer 3 (continued): C-level specifications of ms_solver_reloc_all,
   ms_solver_garbage_collect and ms_solver_check_garbage (c/minisat_gc.c)
   over the AutoCorres2 abstraction, connected to the pure effects of
   Maintain_Steps.thy (gc_reloc, gc_map_ok). *)
theory GC
  imports BCP3 Solver_Arena_Ops
begin

section ‹3.5.3 Garbage collection: relocation state›

subsection ‹The source arena during ‹reloc_all››

text ‹The slots of the clauses in ‹R› carry their relocation (‹ρ›, owner
  ‹own›, the address of the target arena); the others are untouched.›
definition gmk :: "32 word set ⇒ (32 word ⇒ 32 word) ⇒ 64 word ⇒ aslot ⇒ aslot" where
  "gmk R ρ own s = (if s_ref s ∈ R then s⦇s_reloced := True, s_reloc := ρ (s_ref s), s_owner := own⦈ else s)"

definition gc_mark :: "arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ 64 word ⇒ arena_abs" where
  "gc_mark S R ρ own = S⦇a_slots := map (gmk R ρ own) (a_slots S)⦈"

text ‹The target arena ‹T› holds exactly the copies of the clauses in ‹R›.›
definition relinv :: "arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ bool" where
  "relinv S R ρ T ⟷ arena_wf T ∧ ¬ a_xfield T ∧ (∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s) ∧
     inj_on ρ R ∧ ρ ` R = arefs T ∧ (∀r∈R. aclause T (ρ r) = gc_copy (aclause S r))"

lemma gmk_ref[simp]: "s_ref (gmk R ρ own s) = s_ref s" "s_cl (gmk R ρ own s) = s_cl s"
  "s_aw (gmk R ρ own s) = s_aw s" "s_freed (gmk R ρ own s) = s_freed s"
  by (simp_all add: gmk_def)

lemma gc_mark_sel[simp]: "a_words (gc_mark S R ρ own) = a_words S" "a_wasted (gc_mark S R ρ own) = a_wasted S"
  "a_xfield (gc_mark S R ρ own) = a_xfield S" "length (a_slots (gc_mark S R ρ own)) = length (a_slots S)"
  by (simp_all add: gc_mark_def)

lemma gc_mark_map_ref: "map s_ref (a_slots (gc_mark S R ρ own)) = map s_ref (a_slots S)"
  by (simp add: gc_mark_def)

lemma gc_mark_arefs[simp]: "arefs (gc_mark S R ρ own) = arefs S"
  unfolding arefs_def using gc_mark_map_ref[of S R ρ own] by (metis list.set_map)

lemma gc_mark_slots: "a_slots (gc_mark S R ρ own) = map (gmk R ρ own) (a_slots S)"
  by (simp add: gc_mark_def)

lemma gc_mark_aidx[simp]: "aidx (gc_mark S R ρ own) r = aidx S r"
  unfolding aidx_def gc_mark_slots by (rule arg_cong[where f=The]) (auto simp: fun_eq_iff)

lemma gc_mark_wf[simp]: "arena_wf (gc_mark S R ρ own) ⟷ arena_wf S"
  by (simp add: arena_wf_def gc_mark_def comp_def filter_map take_map)

lemma gc_mark_aclause[simp]: "arena_wf S ⟹ r ∈ arefs S ⟹ aclause (gc_mark S R ρ own) r = aclause S r"
  using aidx_props[of S r] by (simp add: aclause_def gc_mark_slots)

lemma gc_mark_aslot:
  "arena_wf S ⟹ r ∈ arefs S ⟹ aslot (gc_mark S R ρ own) r = gmk R ρ own (aslot S r)"
  using aidx_props[of S r] by (simp add: aslot_def gc_mark_slots)

lemma gc_mark_reloced:
  assumes "arena_wf S" "r ∈ arefs S" "∀s∈set (a_slots S). ¬ s_reloced s"
  shows "s_reloced (aslot (gc_mark S R ρ own) r) ⟷ r ∈ R"
    "r ∈ R ⟹ s_reloc (aslot (gc_mark S R ρ own) r) = ρ r ∧ s_owner (aslot (gc_mark S R ρ own) r) = own"
    "s_cl (aslot (gc_mark S R ρ own) r) = aclause S r"
  using aidx_props[OF assms(1,2)] assms(3) nth_mem[of "aidx S r" "a_slots S"]
  unfolding gc_mark_aslot[OF assms(1,2)] by (auto simp: gmk_def aslot_def aclause_def)

lemma gc_mark_cong: "(⋀r. r ∈ R ⟹ ρ r = ρ' r) ⟹ gc_mark S R ρ own = gc_mark S R ρ' own"
  by (auto simp: gc_mark_def gmk_def intro!: map_cong)

lemma gc_mark_step:
  assumes wf: "arena_wf S" and r: "r ∈ arefs S" and nr: "r ∉ R"
  shows "reloc_src (gc_mark S R ρ own) r n own = gc_mark S (insert r R) (ρ(r := n)) own"
proof -
  note A = aidx_props[OF wf r]
  have d: "distinct (map s_ref (a_slots S))" by (rule arena_refs_distinct[OF wf])
  have "(map (gmk R ρ own) (a_slots S))[aidx S r := (gmk R ρ own (a_slots S ! aidx S r))⦇s_reloced := True, s_reloc := n, s_owner := own⦈]
        = map (gmk (insert r R) (ρ(r := n)) own) (a_slots S)"
  proof (rule nth_equalityI)
    fix j assume j: "j < length ((map (gmk R ρ own) (a_slots S))[aidx S r := (gmk R ρ own (a_slots S ! aidx S r))⦇s_reloced := True, s_reloc := n, s_owner := own⦈])"
    then have j': "j < length (a_slots S)" by simp
    show "((map (gmk R ρ own) (a_slots S))[aidx S r := (gmk R ρ own (a_slots S ! aidx S r))⦇s_reloced := True, s_reloc := n, s_owner := own⦈]) ! j
          = map (gmk (insert r R) (ρ(r := n)) own) (a_slots S) ! j"
    proof (cases "j = aidx S r")
      case True then show ?thesis using A nr j' by (simp add: gmk_def)
    next
      case False
      have "s_ref (a_slots S ! j) ≠ r"
        using False A j' d by (metis distinct_map_nth_inj[OF d] ) 
      then show ?thesis using False j' by (simp add: gmk_def)
    qed
  qed simp
  then show ?thesis using A by (simp add: reloc_src_def gc_mark_slots)
qed

subsection ‹The target arena›

lemma reloc_cl_gc_copy: "¬ a_xfield T ⟹ reloc_cl T cv = gc_copy cv"
  by (simp add: reloc_cl_def gc_copy_def new_clause_def alloc_x_def)

lemma reloc_tgt_slots:
  "a_slots (reloc_tgt T cv) = a_slots T @ [(new_slot T (c_lits cv) (c_learnt cv))⦇s_cl := reloc_cl T cv⦈]"
  "a_xfield (reloc_tgt T cv) = a_xfield T"
  by (simp_all add: reloc_tgt_def aalloc_def)

lemma arena_wf_reloc_tgt:
  assumes wf: "arena_wf T" and ok: "alloc_ok T (c_lits cv) (c_learnt cv)"
  shows "arena_wf (reloc_tgt T cv)"
proof -
  let ?A = "aalloc T (c_lits cv) (c_learnt cv)" and ?R = "reloc_tgt T cv"
  let ?N = "new_slot T (c_lits cv) (c_learnt cv)"
  let ?N' = "?N⦇s_cl := reloc_cl T cv⦈"
  have A: "arena_wf ?A" by (rule arena_wf_alloc[OF wf ok])
  have sA: "a_slots ?A = a_slots T @ [?N]" and sR: "a_slots ?R = a_slots T @ [?N']"
    by (simp_all add: aalloc_def reloc_tgt_slots)
  have fA: "a_words ?R = a_words ?A" "a_wasted ?R = a_wasted ?A" "a_xfield ?R = a_xfield ?A"
    by (simp_all add: reloc_tgt_def aalloc_def)
  have cN: "csize (s_cl ?N') = csize (s_cl ?N)" "c_xtra (s_cl ?N') = c_xtra (s_cl ?N)"
    "c_learnt (s_cl ?N') = c_learnt (s_cl ?N)" "c_lits (s_cl ?N') = c_lits (s_cl ?N)"
    "c_absw (s_cl ?N') = c_absw (s_cl ?N)"
    by (simp_all add: new_slot_def reloc_cl_def csize_def new_clause_def)
  have nf: "¬ s_freed ?N" "¬ s_freed ?N'" by (simp_all add: new_slot_def)
  have e1: "map s_aw (a_slots ?R) = map s_aw (a_slots ?A)" "map s_ref (a_slots ?R) = map s_ref (a_slots ?A)"
    by (simp_all add: sA sR)
  have e3: "filter s_freed (a_slots ?R) = filter s_freed (a_slots ?A)" using nf by (simp add: sA sR)
  have e4: "j < length (a_slots ?R) ⟹ s_ref (a_slots ?R ! j) = s_ref (a_slots ?A ! j) ∧ s_aw (a_slots ?R ! j) = s_aw (a_slots ?A ! j) ∧
             csize (s_cl (a_slots ?R ! j)) = csize (s_cl (a_slots ?A ! j))" for j
    using cN by (cases "j < length (a_slots T)") (auto simp: sA sR nth_append new_slot_def)
  have e5: "set (a_slots ?R) = insert ?N' (set (a_slots T))" "set (a_slots ?A) = insert ?N (set (a_slots T))"
    by (simp_all add: sA sR)
  have lR: "length (a_slots ?R) = length (a_slots ?A)" by (simp add: sA sR)
  have t: "sum_list (map s_aw (take j (a_slots ?R))) = sum_list (map s_aw (take j (a_slots ?A)))" for j
    by (simp add: take_map[symmetric] e1(1))
  have w: "sum_list (map s_aw (a_slots ?R)) = sum_list (map s_aw (a_slots ?A))" by (simp add: e1(1))
  have A1: "∀j<length (a_slots ?A). unat (s_ref (a_slots ?A ! j)) = sum_list (map s_aw (take j (a_slots ?A))) ∧
              s_aw (a_slots ?A ! j) = csize (s_cl (a_slots ?A ! j))"
    and A2: "a_words ?A = sum_list (map s_aw (a_slots ?A))" "a_words ?A ≤ 2^32 - 1"
    and A3: "a_wasted ?A = sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots ?A)))" "a_wasted ?A ≤ a_words ?A"
    and A4: "∀s∈set (a_slots ?A). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield ?A)"
    and A5: "∀s∈set (a_slots ?A). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
    and A6: "∀s∈set (a_slots ?A). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
                c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    using A unfolding arena_wf_def by blast+
  have B1: "∀j<length (a_slots ?R). unat (s_ref (a_slots ?R ! j)) = sum_list (map s_aw (take j (a_slots ?R))) ∧
              s_aw (a_slots ?R ! j) = csize (s_cl (a_slots ?R ! j))"
  proof (intro allI impI)
    fix j assume j: "j < length (a_slots ?R)"
    show "unat (s_ref (a_slots ?R ! j)) = sum_list (map s_aw (take j (a_slots ?R))) ∧ s_aw (a_slots ?R ! j) = csize (s_cl (a_slots ?R ! j))"
      using spec[OF A1, of j] j lR e4[OF j] t[of j] by simp
  qed
  have B4: "∀s∈set (a_slots ?R). P (c_xtra (s_cl s)) (c_learnt (s_cl s)) (c_lits (s_cl s)) (c_absw (s_cl s))"
    if "∀s∈set (a_slots ?A). P (c_xtra (s_cl s)) (c_learnt (s_cl s)) (c_lits (s_cl s)) (c_absw (s_cl s))" for P
  proof -
    have "P (c_xtra (s_cl ?N)) (c_learnt (s_cl ?N)) (c_lits (s_cl ?N)) (c_absw (s_cl ?N))"
      "∀s∈set (a_slots T). P (c_xtra (s_cl s)) (c_learnt (s_cl s)) (c_lits (s_cl s)) (c_absw (s_cl s))"
      using that unfolding e5 by blast+
    then show ?thesis unfolding e5 ball_simps using cN[simplified] by simp
  qed
  have B: "∀s∈set (a_slots ?R). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield ?R)"
    "∀s∈set (a_slots ?R). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
    "∀s∈set (a_slots ?R). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
                c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
    by (rule B4[where P="λx l _ _. x = (l ∨ a_xfield ?R)"], use A4 fA in simp)
       (rule B4[where P="λ_ _ ls _. length ls ≤ ms_clause_max_lits"], use A5 in simp,
        rule B4[where P="λx l ls a. x ∧ ¬ l ∧ (∀l∈set ls. 0 ≤ l) ⟶ a = clause_abstraction ls"], use A6 in simp)
  show ?thesis unfolding arena_wf_def
    using B1 B A2 A3 fA w e3 by simp
qed

lemma new_ref_fresh:
  assumes wf: "arena_wf T"
  shows "(of_nat (a_words T) :: 32 word) ∉ arefs T"
proof
  assume "(of_nat (a_words T) :: 32 word) ∈ arefs T"
  then obtain j where j: "j < length (a_slots T)" "s_ref (a_slots T ! j) = of_nat (a_words T)"
    by (auto simp: arefs_def in_set_conv_nth)
  have W: "unat (s_ref (a_slots T ! j)) = sum_list (map s_aw (take j (a_slots T)))"
    "s_aw (a_slots T ! j) = csize (s_cl (a_slots T ! j))" "a_words T = sum_list (map s_aw (a_slots T))"
    "a_words T ≤ 2^32 - 1"
    using wf j(1) by (simp_all add: arena_wf_def)
  have "sum_list (map s_aw (a_slots T)) = sum_list (map s_aw (take j (a_slots T))) + s_aw (a_slots T ! j) +
          sum_list (map s_aw (drop (Suc j) (a_slots T)))"
    using j(1) by (metis add.assoc id_take_nth_drop map_append sum_list_append list.map(2) sum_list.Cons)
  moreover have "0 < s_aw (a_slots T ! j)" using W(2) by (simp add: csize_def)
  ultimately have lt: "unat (s_ref (a_slots T ! j)) < a_words T" using W by linarith
  have "unat (of_nat (a_words T) :: 32 word) = a_words T" using W(4) by (simp add: unat_of_nat_eq)
  then show False using lt j(2) by simp
qed

lemma reloc_tgt_facts:
  assumes wf: "arena_wf T" and ok: "alloc_ok T (c_lits cv) (c_learnt cv)"
  shows "arefs (reloc_tgt T cv) = insert (of_nat (a_words T)) (arefs T)"
    "⋀r. r ∈ arefs T ⟹ aclause (reloc_tgt T cv) r = aclause T r"
    "aclause (reloc_tgt T cv) (of_nat (a_words T)) = reloc_cl T cv"
    "∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s ⟹ ∀s∈set (a_slots (reloc_tgt T cv)). ¬ s_freed s ∧ ¬ s_reloced s"
proof -
  note W = arena_wf_reloc_tgt[OF wf ok]
  show "arefs (reloc_tgt T cv) = insert (of_nat (a_words T)) (arefs T)"
    by (auto simp: arefs_def reloc_tgt_slots new_slot_def)
  show "aclause (reloc_tgt T cv) r = aclause T r" if r: "r ∈ arefs T" for r
  proof -
    obtain s where s: "s ∈ set (a_slots T)" "r = s_ref s" using r by (auto simp: arefs_def)
    have "aclause (reloc_tgt T cv) (s_ref s) = s_cl s" by (rule slot_clause(2)[OF W]) (use s in ‹simp add: reloc_tgt_slots›)
    moreover have "aclause T (s_ref s) = s_cl s" by (rule slot_clause(2)[OF wf s(1)])
    ultimately show ?thesis using s by simp
  qed
  show "aclause (reloc_tgt T cv) (of_nat (a_words T)) = reloc_cl T cv"
    using slot_clause(2)[OF W, of "(new_slot T (c_lits cv) (c_learnt cv))⦇s_cl := reloc_cl T cv⦈"]
    by (simp add: reloc_tgt_slots new_slot_def)
  show "∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s ⟹ ∀s∈set (a_slots (reloc_tgt T cv)). ¬ s_freed s ∧ ¬ s_reloced s"
    by (simp add: reloc_tgt_slots new_slot_def)
qed

lemma relinv_init: "relinv S {} ρ (empty_arena False)"
  using arena_wf_empty[of False] by (simp add: relinv_def empty_arena_def arefs_def)

lemma relinv_step:
  assumes I: "relinv S R ρ T" and r: "r ∉ R"
    and ok: "alloc_ok T (c_lits (aclause S r)) (c_learnt (aclause S r))"
  shows "relinv S (insert r R) (ρ(r := of_nat (a_words T))) (reloc_tgt T (aclause S r))"
proof -
  let ?n = "of_nat (a_words T) :: 32 word"
  have T: "arena_wf T" "¬ a_xfield T" "∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s"
    "inj_on ρ R" "ρ ` R = arefs T" "∀r∈R. aclause T (ρ r) = gc_copy (aclause S r)"
    using I by (simp_all add: relinv_def)
  note F = reloc_tgt_facts[OF T(1) ok]
  have nf: "?n ∉ arefs T" by (rule new_ref_fresh[OF T(1)])
  have im: "(ρ(r := ?n)) ` R = ρ ` R" using r by (auto simp: image_def)
  show ?thesis unfolding relinv_def
  proof (intro conjI)
    show "arena_wf (reloc_tgt T (aclause S r))" by (rule arena_wf_reloc_tgt[OF T(1) ok])
    show "¬ a_xfield (reloc_tgt T (aclause S r))" using T(2) by (simp add: reloc_tgt_slots)
    show "∀s∈set (a_slots (reloc_tgt T (aclause S r))). ¬ s_freed s ∧ ¬ s_reloced s" by (rule F(4)[OF T(3)])
    have inR: "⋀r'. r' ∈ R ⟹ ρ r' ∈ arefs T" using T(5) by blast
    show "inj_on (ρ(r := ?n)) (insert r R)"
    proof (rule inj_onI)
      fix x y assume x: "x ∈ insert r R" and y: "y ∈ insert r R" and e: "(ρ(r := ?n)) x = (ρ(r := ?n)) y"
      show "x = y"
      proof (cases "x = r"; cases "y = r")
        assume "x ≠ r" "y ≠ r"
        then show ?thesis using x y e inj_onD[OF T(4)] by auto
      next
        assume "x = r" "y ≠ r"
        then show ?thesis using y e inR[of y] nf by auto
      next
        assume "x ≠ r" "y = r"
        then show ?thesis using x e inR[of x] nf by auto
      qed simp
    qed
    have "(ρ(r := ?n)) ` insert r R = insert ?n (ρ ` R)" by (simp only: image_insert fun_upd_same im)
    then show "(ρ(r := ?n)) ` insert r R = arefs (reloc_tgt T (aclause S r))"
      using T(5) F(1) by simp
    show "∀r'∈insert r R. aclause (reloc_tgt T (aclause S r)) ((ρ(r := ?n)) r') = gc_copy (aclause S r')"
    proof
      fix r' assume r': "r' ∈ insert r R"
      show "aclause (reloc_tgt T (aclause S r)) ((ρ(r := ?n)) r') = gc_copy (aclause S r')"
      proof (cases "r' = r")
        case True then show ?thesis using F(3) reloc_cl_gc_copy[OF T(2)] by simp
      next
        case False
        then have "r' ∈ R" using r' by simp
        then show ?thesis using False F(2)[OF inR] T(6) by simp
      qed
    qed
  qed
qed

section ‹‹ms_solver_reloc_all››

subsection ‹Program blocks›

definition wl_inner where
  "wl_inner p tgt lsts i watchers ≡
     whileLoop (λj s. j < MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C s (lsts +⇩p uint i))))
       (λj. do {
          guard (λs. IS_VALID(MsWatcher_C) s (watchers +⇩p uint j));
          ret'_Bool'1 ← liftE (ms_arena_reloc' (sar p) (PTR(32 word) &(watchers +⇩p uint j→[''reference_C''])) tgt);
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          liftE (do { guard (λs. IS_VALID(MsWatchList_C) s (lsts +⇩p uint i)); return (j + 1) })
        }) 0"

definition wl_loop where
  "wl_loop p tgt lsts ≡
     whileLoop (λi s. i < MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p)))
       (λi. do {
          guard (λs. IS_VALID(MsWatchList_C) s (lsts +⇩p uint i));
          watchers ← gets (λs. MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C s (lsts +⇩p uint i))));
          j ← wl_inner p tgt lsts i watchers;
          liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); return (i + 1) })
        }) 0"

definition tr_reason where
  "tr_reason p tgt reasons var reason ≡
     unless (reason = 0xFFFFFFFF)
       (do {
          ret'ptr_to_struct_MsClause_C'1 ← gets_the (ms_arena_get_const' (sar p) reason);
          when (ret'ptr_to_struct_MsClause_C'1 = NULL) (liftE (solver_fail' p) >>= throw);
          heap_w8.guard_with_fresh_stack_ptr 1 (λtb. UNIV)
            (λrelocate⇩p. do {
               ret ← gets_the (ms_arena_relocated' (sar p) reason);
               modify (heap_w8_update (λh. h(relocate⇩p := ret)));
               condition (λs. heap_w8 s relocate⇩p = 0)
                 (do { ret'_Bool'1 ← liftE (ms_solver_locked' p reason relocate⇩p); when (ret'_Bool'1 = 0) (throw 0) })
                 skip;
               condition (λs. heap_w8 s relocate⇩p ≠ 0)
                 (do { ret'_Bool'1 ← liftE (ms_arena_reloc' (sar p) (reasons +⇩p uint var) tgt);
                       when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw) })
                 skip
             })
        })"

definition rt_loop where
  "rt_loop p tgt roots v ≡
     whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s v))
       (λi. do {
          guard (λs. IS_VALID(32 word) s (roots +⇩p uint i));
          ret'_Bool'1 ← liftE (ms_arena_reloc' (sar p) (roots +⇩p uint i) tgt);
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); return (i + 1) })
        }) 0"

definition tr_loop where
  "tr_loop p tgt reasons ≡
     whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C'']))))
       (λi. do {
          liftE (do { guard (λs. IS_VALID(MsSolver_C) s p);
                      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint i))) });
          literal ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint i))));
          ret ← liftE (condition (λs. literal < 0) (return (1::int))
                  (do { guard (λs. - INT_MAX - 1 ≤ literal sdiv 2);
                        x ← guard (λs. literal sdiv 2 ≤ INT_MAX);
                        guard (λs. IS_VALID(MsSolver_C) s p);
                        gets (λs. if MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C''])))
                                     ≤ SCAST(32 signed → 64) (word_of_int literal sdiv 2) then 1 else 0) }));
          unless (ret = 0) (liftE (solver_fail' p) >>= throw);
          liftE (do { guard (λs. - INT_MAX - 1 ≤ literal sdiv 2); guard (λ_. literal sdiv 2 ≤ INT_MAX) });
          var ← return (SCAST(32 signed → 64) (word_of_int literal sdiv 2));
          guard (λs. IS_VALID(32 word) s (reasons +⇩p uint var));
          reason ← gets (λs. heap_w32 s (reasons +⇩p uint var));
          tr_reason p tgt reasons var reason;
          liftE (do { guard (λs. IS_VALID(MsSolver_C) s p); return (i + 1) })
        }) 0"

lemmas ra_unf = ms_solver_reloc_all'_def[unfolded heap_MsSolver_C_comp_reads, folded wl_inner_def,
  folded wl_loop_def tr_reason_def rt_loop_def, folded tr_loop_def]

subsection ‹The typing of the target arena struct›

text ‹The target arena of ‹ms_solver_garbage_collect› is a stack local; its
  frame must keep a valid root object at the end.  ‹tkeep a s t›: the typing
  of the struct bytes is unchanged.›
definition tkeep :: "MsArena_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "tkeep a s t ≡ ∀x∈ptr_span a. heap_typing t x = heap_typing s x"

lemma tkeep_refl[simp]: "tkeep a s s"
  by (simp add: tkeep_def)

lemma tkeep_trans: "tkeep a s t ⟹ tkeep a t u ⟹ tkeep a s u"
  by (simp add: tkeep_def)

lemma lframe_tkeep: "lframe A s t ⟹ ptr_span a ∩ A = {} ⟹ tkeep a s t"
  unfolding tkeep_def using lframe_typing_out by blast

lemma tkeep_typing_eq: "heap_typing t = heap_typing s ⟹ tkeep a s t"
  by (simp add: tkeep_def)

lemma tkeep_unchanged: "unchanged_typing_on UNIV s t ⟹ tkeep a s t"
  by (simp add: tkeep_def unchanged_typing_on_def equal_on_def)

lemma ms_arena_release'_spec_tk:
  assumes rep: "arena_rep s a A"
  shows "ms_arena_release' a ∙ s ⦃λr t. arena_rep t a (empty_arena (a_xfield A)) ∧ arena_fp t a = ptr_span a ∧
           lframe (arena_fp s a) s t ∧ (∀x ∈ arena_fp s a - ptr_span a. ¬ fst (heap_typing t x)) ∧ tkeep a s t⦄"
proof -
  let ?n = "length (a_slots A)"
  have cnt: "acount s a = ?n" by (rule arena_rep_count[OF rep])
  have va: "IS_VALID(MsArena_C) s a" by (rule arena_rep_valid[OF rep])
  have nb: "?n < 2 ^ 63" by (rule arena_count_bound[OF rep])
  obtain cs0 where cs0: "alloc.rep s a cs0" using arena_rep_alloc[OF rep] by blast
  define I where "I = (λ(i::64 word) u. unat i ≤ ?n ∧ arena_rep u a (aclear (unat i) A) ∧
      heap_MsArena_C u a = heap_MsArena_C s a ∧ lframe (arena_fp s a) s u ∧
      (∀k<unat i. ∀x∈lblk s a k. ¬ fst (heap_typing u x)) ∧
      (∀k. unat i ≤ k ⟶ k < ?n ⟶ lblk u a k = lblk s a k) ∧ tkeep a s u)"
  have I0: "I 0 s" using rep by (simp add: I_def)
  have step: "⋀i u. I i u ⟹ i < count_C (heap_MsArena_C u a) ⟹
     ms_clause_release' (clause_of (aslots u a +⇩p uint i)) ∙ u
       ⦃λr u'. I (i + 1) u' ∧ unat i < ?n⦄"
  proof -
    fix i u assume Iu: "I i u" and lt: "i < count_C (heap_MsArena_C u a)"
    have ru: "arena_rep u a (aclear (unat i) A)" and hu: "heap_MsArena_C u a = heap_MsArena_C s a"
      and fu: "lframe (arena_fp s a) s u" and un: "∀k<unat i. ∀x∈lblk s a k. ¬ fst (heap_typing u x)"
      and lb: "∀k. unat i ≤ k ⟶ k < ?n ⟶ lblk u a k = lblk s a k"
      using Iu by (simp_all add: I_def)
    have sdu: "tkeep a s u" using Iu by (simp add: I_def)
    define j where "j = unat i"
    have il: "j < ?n" using lt hu cnt by (simp add: word_less_nat_alt j_def)
    have i1: "unat (i + 1) = Suc j" using il nb by (subst unat_add_lem[THEN iffD1]) (simp_all add: j_def)
    have ui: "uint i = int j" by (simp only: j_def uint_nat)
    let ?c = "clause_of (acell u a j)"
    have sr: "slot_rep u (acell u a j) (a_slots (aclear j A) ! j)"
      using arena_rep_slot[OF ru[folded j_def]] il by simp
    have cr: "clause_rep u ?c (s_cl (a_slots (aclear j A) ! j))" using sr by (simp add: slot_rep_def)
    note rel = ms_clause_release'_spec[OF clause_rep_valid[OF cr] clause_rep_lits[OF cr]]
    have ad: "∀k<?n. lblk s a k ∩ alloc.fp s a = {}" and
         pd: "∀k<?n. ∀k'<?n. k ≠ k' ⟶ lblk s a k ∩ lblk s a k' = {}"
      using rep by (simp_all add: arena_rep_def)
    show "ms_clause_release' (clause_of (aslots u a +⇩p uint i)) ∙ u ⦃λr u'. I (i + 1) u' ∧ unat i < ?n⦄"
      unfolding ui
    proof (rule runs_to_weaken[OF rel], elim conjE)
      fix r u'
      assume r': "int.rep u' (lits_of ?c) []" and b': "int.blk u' (lits_of ?c) = {}"
         and vf: "vframe (int.blk u (lits_of ?c)) (lits_of ?c) u u'"
         and ut: "∀x∈int.blk u (lits_of ?c). ¬ fst (heap_typing u' x)"
      have jl: "j < length (a_slots (aclear j A))" using il by simp
      note st = arena_rep_release_slot[OF ru[folded j_def] jl vf r' b']
      have ru': "arena_rep u' a (aclear (Suc j) A)" using st aclear_Suc[of j A] il by simp
      have "unat i ≤ j" by (simp add: j_def)
      then have bi: "int.blk u (lits_of ?c) = lblk s a j" using lb[rule_format, of j] il by (simp add: lblk_def)
      have sp: "ptr_span (lits_of ?c) ⊆ alloc.blk s a"
      proof -
        have "ptr_span (acell u a j) ⊆ alloc.blk s a"
          using arena_cell_span[of j s a] arena_rep_cap[OF rep] il hu by simp
        then show ?thesis using lits_of_clause_of_span[of "acell u a j"] by blast
      qed
      have fr: "lframe (lblk s a j ∪ alloc.blk s a) u u'"
        by (rule lframe_mono[OF vframe_lframe[OF vf]]) (use bi sp in auto)
      have sub: "lblk s a j ∪ alloc.blk s a ⊆ arena_fp s a"
        using lblk_sub_fp[of j s a] cnt il by (auto simp: arena_fp_def alloc.fp_def)
      have fu': "lframe (arena_fp s a) s u'" using lframe_trans[OF fu fr] sub by (auto elim: lframe_mono)
      have dk: "⋀k. k < j ⟹ lblk s a k ∩ (lblk s a j ∪ alloc.blk s a) = {}"
      proof -
        fix k assume k: "k < j"
        have "lblk s a k ∩ lblk s a j = {}" using pd k il by simp
        moreover have "lblk s a k ∩ alloc.blk s a = {}" using ad[rule_format, of k] k il by (auto simp: alloc.fp_def)
        ultimately show "lblk s a k ∩ (lblk s a j ∪ alloc.blk s a) = {}" by blast
      qed
      have un': "∀k<Suc j. ∀x∈lblk s a k. ¬ fst (heap_typing u' x)"
      proof (intro allI impI ballI)
        fix k x assume k: "k < Suc j" and x: "x ∈ lblk s a k"
        show "¬ fst (heap_typing u' x)"
        proof (cases "k = j")
          case True then show ?thesis using ut x bi by simp
        next
          case False
          then have kj: "k < j" using k by simp
          then have "x ∉ lblk s a j ∪ alloc.blk s a" using dk x by blast
          then show ?thesis using lframe_typing_out[OF fr] un kj x by (auto simp: j_def)
        qed
      qed
      have lb': "∀k. Suc j ≤ k ⟶ k < ?n ⟶ lblk u' a k = lblk s a k" using st lb by (auto simp: j_def)
      have sub2: "(lblk s a j ∪ alloc.blk s a) ∩ ptr_span a = {}"
        using ad[rule_format, of j] il alloc.rep_disj[OF cs0] by (auto simp: alloc.fp_def)
      have sdu': "tkeep a s u'" by (rule tkeep_trans[OF sdu lframe_tkeep[OF fr]]) (use sub2 in blast)
      show "I (i + 1) u' ∧ unat i < ?n"
        unfolding I_def using i1 il ru' st hu fu' un' lb' sdu' by (simp add: j_def)
    qed
  qed
  show ?thesis
    unfolding ms_arena_release'_def fold_allocations_L
    apply runs_to_vcg
     apply (rule va)
    apply (rule runs_to_whileLoop[where I="λr u. ∃i. r = Result i ∧ I i u" and R="measure (λ(i, u). ?n - unat i)"])
    subgoal by simp
    subgoal using I0 by simp
    subgoal premises q for i u
    proof -
      have Iu: "I i u" using q by simp
      have hu: "heap_MsArena_C u a = heap_MsArena_C s a" and ru: "arena_rep u a (aclear (unat i) A)"
        and fu: "lframe (arena_fp s a) s u" and un: "∀k<unat i. ∀x∈lblk s a k. ¬ fst (heap_typing u x)"
        and ile: "unat i ≤ ?n" and sdu: "tkeep a s u"
        using Iu by (simp_all add: I_def)
      have ie: "unat i = ?n" using q(1) hu cnt ile by (simp add: word_less_nat_alt)
      obtain cs where cs: "alloc.rep u a cs" using arena_rep_alloc[OF ru] by blast
      have ab: "alloc.blk u a = alloc.blk s a" using hu by (simp add: alloc.blk_def)
      have ad: "∀k<?n. lblk s a k ∩ alloc.fp s a = {}" using rep by (simp add: arena_rep_def)
      have xf: "(extra_clause_field_C (heap_MsArena_C s a) ≠ 0) = a_xfield A" using rep by (simp add: arena_rep_def)
      show ?thesis
        apply (simp only: case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal using arena_rep_valid[OF ru] .
        subgoal by (rule alloc.rep_free_pre[OF cs])
        subgoal by (rule alloc.rep_old_cells[OF cs])
        subgoal for t using alloc.free_step[OF cs] by blast
        subgoal premises p for t
        proof -
          note fs = alloc.free_step[OF cs p]
          have ht: "heap_MsArena_C t a = heap_MsArena_C u a"
            by (rule heap_MsArena_C_lframe[OF fs[THEN conjunct1]]) (use alloc.rep_disj[OF cs] in blast)
          have vt: "IS_VALID(MsArena_C) t a" using fs by simp
          show ?thesis
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF vt]]])
            apply (elim conjE)
            subgoal premises r0 for r' t'
            proof -
              note r = r0(2-4) tkeep_unchanged[OF r0(1)]
              have e: "arena_rep t' a (empty_arena (a_xfield A))" using r(1) ht hu xf by simp
              have f2: "lframe (alloc.blk s a) u t" using fs ab by simp
              have sub: "alloc.blk s a ⊆ arena_fp s a" "ptr_span a ⊆ arena_fp s a"
                by (auto simp: arena_fp_def alloc.fp_def)
              have fr: "lframe (arena_fp s a) s t'"
                using lframe_trans[OF lframe_trans[OF fu f2] r(3)] sub by (auto elim: lframe_mono)
              have ty: "∀x ∈ arena_fp s a - ptr_span a. ¬ fst (heap_typing t' x)"
              proof
                fix x assume x: "x ∈ arena_fp s a - ptr_span a"
                have tt: "heap_typing t' x = heap_typing t x" using lframe_typing_out[OF r(3)] x by simp
                show "¬ fst (heap_typing t' x)"
                proof (cases "x ∈ alloc.blk s a")
                  case True then show ?thesis using fs ab tt by simp
                next
                  case False
                  then obtain k where k: "k < ?n" "x ∈ lblk s a k"
                    using x cnt by (auto simp: arena_fp_def alloc.fp_def)
                  have "heap_typing t x = heap_typing u x" using lframe_typing_out[OF f2] False by simp
                  then show ?thesis using un ie k tt by simp
                qed
              qed
              have sdt: "tkeep a u t" by (rule lframe_tkeep[OF f2]) (use alloc.rep_disj[OF cs0] in blast)
              have sdT: "tkeep a s t'" by (rule tkeep_trans[OF tkeep_trans[OF sdu sdt] r(4)])
              show ?thesis using e r(2) fr ty sdT by simp
            qed
            done
        qed
        done
    qed
    subgoal by simp
    subgoal premises q for i u
    proof -
      have Iu: "I i u" using q by simp
      have hu: "heap_MsArena_C u a = heap_MsArena_C s a" and ru: "arena_rep u a (aclear (unat i) A)"
        using Iu by (simp_all add: I_def)
      have vu: "IS_VALID(MsArena_C) u a" by (rule arena_rep_valid[OF ru])
      have il: "unat i < ?n" using q(1) hu cnt by (simp add: word_less_nat_alt)
      have vc: "IS_VALID(MsAllocation_C) u (aslots u a +⇩p uint i)"
        using arena_cell_valid[OF ru, of "unat i"] arena_rep_cap[OF ru] il by simp
      have i1: "unat (i + 1) = Suc (unat i)" using il nb by (subst unat_add_lem[THEN iffD1]) simp_all
      show ?thesis
        apply runs_to_vcg
        subgoal by (rule vu)
        subgoal by (rule vc)
        apply (rule runs_to_weaken[OF step[OF Iu q(1)]])
        subgoal premises p for r t
        proof -
          have vt: "IS_VALID(MsArena_C) t a" using p by (auto simp: I_def intro: arena_rep_valid)
          show ?thesis
            apply (simp only: runs_to_guard_bind_iff runs_to_yield_iff)
            using vt p i1 il by auto
        qed
        done
    qed
    done
qed


lemma tkeep_arena_map[simp]: "tkeep b s (heap_MsArena_C_map a f s)"
  by (rule tkeep_typing_eq) (simp add: heap_MsArena_C_map_def)

lemma arena_reserve_slot'_tk:
  assumes rep: "arena_rep s a A"
  shows "arena_reserve_slot' a ∙ s ?⦃λr t. tkeep a s t⦄"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have dj: "ptr_span a ∩ alloc.blk s a = {}" using alloc.rep_disj[OF cs] by simp
  have ty: "⋀x. x ∈ ptr_span a ⟹ fst (heap_typing s x)" using arena_rep_valid[OF rep] ptr_valid_typed by blast
  have R: "⋀n q t. alloc.realloc_post (aslots s a) n s q t ⟹ q ≠ NULL ⟹ 0 < n ⟹ tkeep a s t"
    using alloc.realloc_out[OF cs ty dj] lframe_tkeep by blast
  show ?thesis
    unfolding arena_reserve_slot'_def fold_allocations_L
    supply realloc_allocations_L_partial[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp; fail)?›)
    apply (all ‹(solves ‹rule alloc.rep_realloc_pre[OF cs]›)?›)
    apply (all ‹(solves ‹rule alloc.rep_old_cells[OF cs]›)?›)
    apply (all ‹(rule tkeep_trans[OF R tkeep_arena_map] | rule R)›)
    apply (all ‹(assumption | simp)?›)
    using newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"]
    by (simp_all add: word_less_nat_alt word_le_nat_alt not_le)
qed

lemma arena_reserve_slot'_spec_tk:
  assumes rep: "arena_rep s a A"
  shows "arena_reserve_slot' a ∙ s ⦃λr t. tkeep a s t ∧
    ((r = Result 1 ∧ arena_rep t a A ∧ length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C t a)) ∧
       lframe (arena_fp s a ∪ alloc.blk t a) s t ∧ fresh_in s (arena_fp s a) (alloc.blk t a) ∧
       arena_fp t a ⊆ arena_fp s a ∪ alloc.blk t a ∧
       (length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C s a)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF arena_reserve_slot'_tk[OF rep] arena_reserve_slot'_spec[OF rep]])

definition alloc_post_tk where
  "alloc_post_tk s a A ws lt ref r t ≡ alloc_post s a A ws lt ref r t ∧ tkeep a s t"

lemma alloc_body_tk:
  fixes ue :: "8 word" and w :: "32 word" and ptr :: "MsClause_C ptr"
  assumes rep: "arena_rep s a A" and rl: "int.rep s lits ws" and vr: "IS_VALID(32 word) s ref"
  assumes dr: "ptr_span ref ∩ arena_fp s a = {}"
  assumes ue: "ue = of_bool (alloc_x A (lt ≠ 0))"
  assumes wd: "unat w = csize (new_clause (map sint ws) (alloc_x A (lt ≠ 0)) (lt ≠ 0))"
  assumes wb: "a_words A + unat w ≤ 2^32 - 1" and ln: "length ws ≤ ms_clause_max_lits"
  assumes al: "(ptr, d) ∈ stack_allocs (Suc 0) 𝒮 TYPE(MsClause_C) (heap_typing s)"
  shows "ms_clause_create' lits ue lt ptr
       ∙ (heap_MsClause_C.stack_ptr_acquire (Suc 0) vs ptr d s) ⦃λRes v t.
                   condition (λs. v = 0)
                     (do {
                        ret ← ms_clause_release' ptr;
                        return 0
                      })
                     (do {
                        ret'_Bool'1 ← arena_reserve_slot' a;
                        condition (λs. ret'_Bool'1 = 0)
                          (do {
                             ret ← ms_clause_release' ptr;
                             return 0
                           })
                          (do {
                             slot ← unknown;
                             guard (λs. IS_VALID(MsArena_C) s a);
                             guard
                              (λs. IS_VALID(MsAllocation_C) s
                                    (aslots s a +⇩p uint (count_C (heap_MsArena_C s a))));
                             guard (λs. IS_VALID(MsClause_C) s ptr);
                             slot ← gets (λs. clause_C_update (λr. heap_MsClause_C s ptr) slot);
                             slot ←
                               gets
                                (λsa. relocation_owner_C_update (λv. NULL)
                                   (relocation_C_update (λv. 0xFFFFFFFF)
                                   (relocated_C_update (λv. 0)
                                   (freed_C_update (λv. 0)
                                   (allocated_words_C_update (λv. w)
                                   (MsAllocation_C.reference_C_update
                                     (λra. words_C (heap_MsArena_C sa a)) slot))))));
                             modify
                              (λs. heap_MsAllocation_C_map
                                    (aslots s a +⇩p uint (count_C (heap_MsArena_C s a))) (λ_. slot) s);
                             modify
                              (λs. heap_MsArena_C_map a
                                    (λ_. count_C_update (λa. a + 1) (heap_MsArena_C s a)) s);
                             guard (λs. IS_VALID(32 word) s ref);
                             modify (λs. heap_w32_update (λb. b(ref := words_C (heap_MsArena_C s a))) s);
                             modify
                              (λsa. heap_MsArena_C_map a
                                     (λ_. words_C_update (λa. a + w) (heap_MsArena_C sa a)) sa);
                             return 1
                           })
                      })
                   ∙ t ⦃ λr u. (∀i<1. root_ptr_valid (heap_typing u) (ptr +⇩p int i)) ∧
                          alloc_post_tk s a A ws lt ref r (heap_MsClause_C.stack_ptr_release 1 ptr u) ⦄ ⦄"
proof -
  let ?L = "map sint ws" let ?x = "alloc_x A (lt ≠ 0)" let ?cv = "new_clause ?L ?x (lt ≠ 0)"
  let ?s1 = "heap_MsClause_C.stack_ptr_acquire (Suc 0) vs ptr d s"
  have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsClause_C) (heap_typing s)" using al by simp
  note sf = stack_alloc_facts[OF al1]
  have acq: "lframe (ptr_span ptr) s ?s1 ∧ heap_typing ?s1 = d" using clause_stack_acquire[OF al1, of vs] by simp
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d" using acq by simp_all
  have sfd: "ptr_span ptr ⊆ stack_free (heap_typing s)" by (rule sf(2))
  have rvd: "root_ptr_valid d ptr" by (rule sf(3))
  have lstack: "int.fp s lits ∩ stack_free (heap_typing s) = {}" by (rule int.rep_stack_disj[OF rl]) simp_all
  have astack: "arena_fp s a ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rep])
  have rstack: "ptr_span ref ∩ stack_free (heap_typing s) = {}" by (rule ptr_valid_stack_free_disj[OF vr]) simp
  have rl1: "int.rep ?s1 lits ws" using int.rep_frame[OF rl fr1] lstack sfd by blast
  have ar1: "arena_rep ?s1 a A ∧ arena_fp ?s1 a = arena_fp s a" using arena_rep_frame[OF rep fr1] astack sfd by blast
  have vo1: "IS_VALID(MsClause_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF rvd] ty1 by simp
  have dj1: "ptr_span ptr ∩ int.fp ?s1 lits = {}" using int.rep_frame[OF rl fr1] lstack sfd by blast
  have ux: "ue = 0 ∨ ue = 1" using ue by simp
  have rtyped: "∀x∈ptr_span ref. fst (heap_typing s x)" using ptr_valid_typed[OF vr] by blast
  have sf0: "sfresh s {} (ptr_span ptr)" using sfd by (auto simp: sfresh_def)
  have ptyped: "∀x∈ptr_span a. fst (heap_typing s x)" using ptr_valid_typed[OF arena_rep_valid[OF rep]] by blast
  have pstack: "ptr_span a ∩ stack_free (heap_typing s) = {}" using astack arena_span_sub[of a s] by blast
  have pps: "ptr_span a ∩ ptr_span ptr = {}" using pstack sfd by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_clause_create'_spec[OF rl1 vo1 dj1 ux]])
    subgoal premises p for r t2
    proof -
      have uex: "(ue ≠ 0) = ?x" using ue by simp
      consider (ok) "r = Result 1" "create_ok ?L ?x (lt ≠ 0)" "clause_rep t2 ptr ?cv" "int.rep t2 lits ws"
          "tframe (ptr_span ptr) (int.blk t2 (lits_of ptr)) ?s1 t2" "fresh_in ?s1 (ptr_span ptr) (int.blk t2 (lits_of ptr))"
        | (fail) "r = Result 0" "int.rep t2 (lits_of ptr) []" "int.blk t2 (lits_of ptr) = {}" "IS_VALID(MsClause_C) t2 ptr"
          "int.rep t2 lits ws" "tframe (ptr_span ptr) {} ?s1 t2"
        using p uex by auto
      then show ?thesis
      proof cases
        case fail
        have tf2: "lframe (ptr_span ptr) ?s1 t2" "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing ?s1 x"
          using fail(6) by (simp_all add: tframe_def)
        show ?thesis
          unfolding fail(1)
          apply (simp only: case_exception_or_result_Result)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF ms_clause_release'_spec[OF fail(4,2)]])
          subgoal premises q for r t3
          proof -
            have rv: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
            have vf: "vframe {} (lits_of ptr) t2 t3" using q fail(3) by simp
            have l3: "lframe (ptr_span ptr) s t3"
              by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 tf2(1)] vframe_lframe[OF vf]]])
                 (use clause_lits_span[of ptr] in auto)
            have ty3: "∀x∈ptr_span ptr. heap_typing t3 x = d x" using vframe_typing_out[OF vf] tf2(2) ty1 by simp
            have lr: "lframe (ptr_span ptr) s (heap_MsClause_C.stack_ptr_release 1 ptr t3)"
              by (rule clause_stack_release[OF al1 l3]) simp
            have ar: "arena_rep (heap_MsClause_C.stack_ptr_release 1 ptr t3) a A ∧
                      arena_fp (heap_MsClause_C.stack_ptr_release 1 ptr t3) a = arena_fp s a"
              by (rule arena_rep_frame[OF rep lr]) (use astack sfd in blast)
            have sdr: "tkeep a s (heap_MsClause_C.stack_ptr_release 1 ptr t3)" by (rule lframe_tkeep[OF lr]) (use pps in blast)
            show ?thesis unfolding rv alloc_post_tk_def alloc_post_def using ar lr sf0 root_ptr_valid_cong[OF rvd ty3] sdr by auto
          qed
          done
      next
        case ok
        let ?NB = "int.blk t2 (lits_of ptr)"
        have tf2: "lframe (ptr_span ptr ∪ ?NB) ?s1 t2" "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing ?s1 x"
          using ok(5) by (simp_all add: tframe_def)
        have S2: "sfresh s {} (ptr_span ptr ∪ ?NB)"
          by (rule sfresh_step[of "{}" "ptr_span ptr" s ?s1]) (use fr1 sf0 ok(6) in simp_all)
        have l2: "lframe ({} ∪ (ptr_span ptr ∪ ?NB)) s t2"
          using lframe_trans[OF fr1 tf2(1)] by simp
        have ar2: "arena_rep t2 a A ∧ arena_fp t2 a = arena_fp s a ∧ (ptr_span ptr ∪ ?NB) ∩ arena_fp t2 a = {}"
          by (rule arena_rep_frame_sfresh[OF rep l2 S2]) simp
        have pS2: "({} ∪ (ptr_span ptr ∪ ?NB)) ∩ ptr_span a = {}" by (rule frame_sfresh_disj[OF S2]) (use ptyped pstack in auto)
        have sd2: "tkeep a s t2" by (rule lframe_tkeep[OF l2]) (use pS2 in blast)
        show ?thesis
          unfolding ok(1)
          apply (simp only: case_exception_or_result_Result)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF arena_reserve_slot'_spec_tk[OF ar2[THEN conjunct1]]])
          subgoal premises q for r3 t3
          proof -
            have sd23: "tkeep a t2 t3" using q by blast
            have dpn: "ptr_span ptr ∩ ?NB = {}" using ok(3) by (simp add: clause_rep_def)
            have cfp: "clause_fp t2 ptr = ptr_span ptr ∪ ?NB" by (simp add: clause_fp_def)
            consider (rok) "r3 = Result 1" "arena_rep t3 a A" "length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C t3 a))"
                "lframe (arena_fp t2 a ∪ alloc.blk t3 a) t2 t3" "fresh_in t2 (arena_fp t2 a) (alloc.blk t3 a)"
                "arena_fp t3 a ⊆ arena_fp t2 a ∪ alloc.blk t3 a"
              | (rfail) "r3 = Result 0" "t3 = t2"
              using q by blast
            then show ?thesis
            proof cases
              case rfail
              show ?thesis
                unfolding rfail
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF ms_clause_release'_spec[OF clause_rep_valid[OF ok(3)] clause_rep_lits[OF ok(3)]]])
                subgoal premises q2 for r4 t4
                proof -
                  have rv: "r4 = Result ()" by (cases r4) (simp_all add: default_unit_def)
                  have vf: "vframe ?NB (lits_of ptr) t2 t4" using q2 by simp
                  have l4: "lframe (ptr_span ptr ∪ ?NB) s t4"
                    by (rule lframe_mono[OF lframe_trans[OF l2 vframe_lframe[OF vf]]]) (use clause_lits_span[of ptr] in auto)
                  have ty4: "∀x∈ptr_span ptr. heap_typing t4 x = d x"
                  proof
                    fix x assume x: "x ∈ ptr_span ptr"
                    then have xn: "x ∉ ?NB" using dpn by blast
                    show "heap_typing t4 x = d x"
                      using vframe_typing_out[OF vf xn] tf2(2)[rule_format, OF x] ty1 by simp
                  qed
                  have lr: "lframe ({} ∪ (ptr_span ptr ∪ ?NB)) s (heap_MsClause_C.stack_ptr_release 1 ptr t4)"
                    using clause_stack_release[OF al1 l4] by simp
                  have ar: "arena_rep (heap_MsClause_C.stack_ptr_release 1 ptr t4) a A ∧
                            arena_fp (heap_MsClause_C.stack_ptr_release 1 ptr t4) a = arena_fp s a"
                    using arena_rep_frame_sfresh[OF rep lr S2] by simp
                  have sdr: "tkeep a s (heap_MsClause_C.stack_ptr_release 1 ptr t4)" by (rule lframe_tkeep[OF lr]) (use pS2 in blast)
                  show ?thesis unfolding rv alloc_post_tk_def alloc_post_def using ar lr S2 root_ptr_valid_cong[OF rvd ty4] sdr by auto
                qed
                done
            next
              case rok
              let ?AB = "alloc.blk t3 a"
              have af2: "arena_fp t2 a = arena_fp s a" using ar2 by simp
              have c3: "clause_rep t3 ptr ?cv ∧ clause_fp t3 ptr = clause_fp t2 ptr ∧ ?AB ∩ clause_fp t3 ptr = {}"
                by (rule clause_rep_frame_sfresh[OF ok(3) rok(4) fresh_in_sfresh[OF rok(5)]]) (use ar2 cfp in auto)
              have S3: "sfresh s (arena_fp s a) ((ptr_span ptr ∪ ?NB) ∪ ?AB)"
                by (rule sfresh_step[OF _ sfresh_mono[OF S2]]) (use l2 rok(5) af2 in ‹auto elim: lframe_mono simp: fresh_in_def›)
              have l3: "lframe (arena_fp s a ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)) s t3"
                by (rule lframe_mono[OF lframe_trans[OF l2 rok(4)]]) (use af2 in auto)
              have ty3: "∀x∈ptr_span ptr. heap_typing t3 x = d x"
              proof
                fix x assume x: "x ∈ ptr_span ptr"
                have xn: "x ∉ arena_fp t2 a ∪ ?AB" using x c3 ar2 cfp by blast
                show "heap_typing t3 x = d x"
                  using lframe_typing_out[OF rok(4) xn] tf2(2)[rule_format, OF x] ty1 by simp
              qed
              have dis3: "clause_fp t3 ptr ∩ arena_fp t3 a = {}" using c3 ar2 rok(6) cfp by blast
              let ?n = "length (a_slots A)"
              have cnt3: "acount t3 a = ?n" by (rule arena_rep_count[OF rok(2)])
              have uq: "uint (count_C (heap_MsArena_C t3 a)) = int ?n" using cnt3 by (simp only: uint_nat)
              have nb3: "int.blk t3 (lits_of ptr) = ?NB"
                using c3 dpn clause_rep_valid[OF c3[THEN conjunct1]] c3[THEN conjunct1]
                by (auto simp: clause_fp_def clause_rep_def)
              have rdis: "(arena_fp s a ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)) ∩ ptr_span ref = {}"
                by (rule frame_sfresh_disj[OF S3]) (use dr rtyped rstack in auto)
              have vr3: "IS_VALID(32 word) t3 ref" using lframe_valid[OF l3] rdis vr by blast
              have uw3: "unat (words_C (heap_MsArena_C t3 a)) = a_words A" using rok(2) by (simp add: arena_rep_def)
              define slot0 :: MsAllocation_C where "slot0 = undefined"
              define rf where "rf = words_C (heap_MsArena_C t3 a)"
              define t4 where "t4 = heap_MsAllocation_C_map (acell t3 a ?n)
                 (λ_. MsAllocation_C (heap_MsClause_C t3 ptr) rf w 0 0 0xFFFFFFFF NULL) t3"
              define t5 where "t5 = heap_MsArena_C_map a (λ_. count_C_update (λx. x + 1) (heap_MsArena_C t4 a)) t4"
              define t6 where "t6 = heap_w32_update (λb. b(ref := rf)) t5"
              define t7 where "t7 = heap_MsArena_C_map a (λ_. words_C_update (λx. x + w) (heap_MsArena_C t6 a)) t6"
              let ?S = "⦇s_cl = ?cv, s_ref = rf, s_aw = unat w, s_freed = False, s_reloced = False, s_reloc = 0xFFFFFFFF, s_owner = 0⦈"
              have slq: "(λ_. relocation_owner_C_update (λv. NULL) (relocation_C_update (λv. 0xFFFFFFFF)
                 (relocated_C_update (λv. 0) (freed_C_update (λv. 0) (allocated_words_C_update (λv. w)
                 (MsAllocation_C.reference_C_update (λra. rf) (clause_C_update (λr. heap_MsClause_C t3 ptr) slot0)))))))
                 = (λ_::MsAllocation_C. MsAllocation_C (heap_MsClause_C t3 ptr) rf w 0 0 0xFFFFFFFF NULL)"
                by (cases slot0) simp
              have P: "arena_rep t5 a (A⦇a_slots := a_slots A @ [?S]⦈) ∧
                  arena_fp t5 a = arena_fp t3 a ∪ int.blk t3 (lits_of ptr) ∧ lframe (alloc.fp t3 a) t3 t5"
                using arena_rep_push[OF rok(2) rok(3) c3[THEN conjunct1] dis3, of w rf slot0]
                unfolding slq t5_def t4_def by simp
              have d5: "ptr_span ref ∩ arena_fp t5 a = {}" using P rdis rok(6) af2 nb3 by blast
              have l56: "lframe (ptr_span ref) t5 t6" unfolding t6_def by (rule lframe_heap_w32_upd0) simp
              have P6: "arena_rep t6 a (A⦇a_slots := a_slots A @ [?S]⦈) ∧ arena_fp t6 a = arena_fp t5 a"
                by (rule arena_rep_frame[OF P[THEN conjunct1] l56]) (use d5 in blast)
              have h6: "heap_MsArena_C t6 a = count_C_update (λx. x + 1) (heap_MsArena_C t3 a)"
                by (simp add: t6_def t5_def t4_def heap_MsArena_C.read_write_same)
              have P7: "arena_rep t7 a ((A⦇a_slots := a_slots A @ [?S]⦈)⦇a_words := unat (words_C (heap_MsArena_C t6 a) + w),
                   a_wasted := unat (wasted_C (heap_MsArena_C t6 a)), a_xfield := extra_clause_field_C (heap_MsArena_C t6 a) ≠ 0⦈) ∧
                   arena_fp t7 a = arena_fp t6 a"
                using arena_rep_struct_upd[OF P6[THEN conjunct1], of "λ_. words_C_update (λx. x + w) (heap_MsArena_C t6 a)"]
                unfolding t7_def by simp
              have uw7: "unat (words_C (heap_MsArena_C t6 a) + w) = a_words A + unat w"
                using h6 uw3 wb by (simp add: unat_add_lem[THEN iffD1])
              have aeq: "(A⦇a_slots := a_slots A @ [?S]⦈)⦇a_words := unat (words_C (heap_MsArena_C t6 a) + w),
                   a_wasted := unat (wasted_C (heap_MsArena_C t6 a)), a_xfield := extra_clause_field_C (heap_MsArena_C t6 a) ≠ 0⦈
                   = aalloc A ?L (lt ≠ 0)"
              proof -
                have "unat (wasted_C (heap_MsArena_C t3 a)) = a_wasted A"
                     "(extra_clause_field_C (heap_MsArena_C t3 a) ≠ 0) = a_xfield A"
                  using rok(2) by (simp_all add: arena_rep_def)
                moreover have "rf = of_nat (a_words A)" using uw3 by (simp add: rf_def flip: uw3)
                ultimately show ?thesis using uw7 h6 wd by (cases A) (simp add: aalloc_def new_slot_def)
              qed
              have wc: "words_C (count_C_update (λa. a + 1) (heap_MsArena_C t3 a)) = words_C (heap_MsArena_C t3 a)"
                by simp
              have ty7: "heap_typing t7 = heap_typing t3" by (simp add: t7_def t6_def t5_def t4_def)
              have ty7p: "∀x∈ptr_span ptr. heap_typing t7 x = d x" using ty7 ty3 by simp
              have fp7': "arena_fp t7 a ⊆ arena_fp t2 a ∪ ?AB ∪ ?NB"
              proof -
                have "arena_fp t7 a = arena_fp t3 a ∪ ?NB" using P P6 P7 nb3 by simp
                then show ?thesis using rok(6) by blast
              qed
              have fp7: "arena_fp t7 a ⊆ arena_fp s a ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)"
                using fp7' af2 by blast
              have dp7: "ptr_span ptr ∩ arena_fp t7 a = {}"
              proof -
                have "ptr_span ptr ∩ arena_fp t2 a = {}" using ar2 by blast
                moreover have "ptr_span ptr ∩ ?AB = {}" using c3 cfp by blast
                ultimately show ?thesis using fp7' dpn by blast
              qed
              have lrel: "lframe (ptr_span ptr) t7 (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                by (rule clause_stack_release_local[OF al1 ty7p])
              have R: "arena_rep (heap_MsClause_C.stack_ptr_release 1 ptr t7) a (aalloc A ?L (lt ≠ 0)) ∧
                       arena_fp (heap_MsClause_C.stack_ptr_release 1 ptr t7) a = arena_fp t7 a"
                using arena_rep_frame[OF P7[THEN conjunct1] lrel] dp7 aeq by auto
              have l7: "lframe (arena_fp s a ∪ ptr_span ref ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)) s t7"
              proof -
                have "lframe (ptr_span a) t6 t7" unfolding t7_def by (rule lframe_heap_MsArena_C_map0)
                then have "lframe (alloc.fp t3 a ∪ ptr_span ref ∪ ptr_span a) t3 t7"
                  using lframe_trans[OF lframe_trans[OF P[THEN conjunct2, THEN conjunct2] l56]] by blast
                then have "lframe ((arena_fp s a ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)) ∪ (alloc.fp t3 a ∪ ptr_span ref ∪ ptr_span a)) s t7"
                  by (rule lframe_trans[OF l3])
                moreover have "alloc.fp t3 a ⊆ arena_fp s a ∪ ?AB" using alloc_fp_sub[of t3 a] rok(6) af2 by blast
                moreover have "ptr_span a ⊆ arena_fp s a" by (rule arena_span_sub)
                ultimately show ?thesis by (elim lframe_mono) blast
              qed
              have lR: "lframe (arena_fp s a ∪ ptr_span ref ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)) s
                          (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                by (rule clause_stack_release[OF al1 l7]) blast
              have w7: "heap_w32 (heap_MsClause_C.stack_ptr_release 1 ptr t7) ref = of_nat (a_words A)"
                using uw3 by (simp add: heap_MsClause_C.stack_ptr_release_def t7_def t6_def rf_def flip: uw3)
              have aok: "alloc_ok A ?L (lt ≠ 0)" using ln wb wd ok(2) by (simp add: alloc_ok_def)
              have tyr: "∀x∈ptr_span ref. heap_typing (heap_MsClause_C.stack_ptr_release 1 ptr t7) x = heap_typing s x"
              proof
                fix x assume x: "x ∈ ptr_span ref"
                have x1: "x ∉ ptr_span ptr" using x rdis by blast
                have x2: "x ∉ arena_fp s a ∪ ((ptr_span ptr ∪ ?NB) ∪ ?AB)" using x rdis by blast
                show "heap_typing (heap_MsClause_C.stack_ptr_release 1 ptr t7) x = heap_typing s x"
                  using lframe_typing_out[OF lrel x1] ty7 lframe_typing_out[OF l3 x2] by simp
              qed
              have post: "alloc_post s a A ws lt ref (Result 1) (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                unfolding alloc_post_def using aok R w7 tyr lR S3 fp7 by blast
              have sd37: "tkeep a t3 (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                by (rule tkeep_trans[OF tkeep_typing_eq[OF ty7] lframe_tkeep[OF lrel]]) (use pps in blast)
              have sd7: "tkeep a s (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                by (rule tkeep_trans[OF tkeep_trans[OF sd2 sd23] sd37])
              have eq7: "t7 = heap_MsArena_C_map a (λ_. words_C_update (λx. x + w) (count_C_update (λx. x + 1) (heap_MsArena_C t3 a)))
                              (heap_w32_update (λb. b(ref := rf)) t4)"
                unfolding t7_def t6_def t5_def w32_arena_comm heap_MsArena_C.write_comp
                by (rule heap_MsArena_C.write_cong) (simp add: t4_def heap_MsArena_C.read_write_same)
              show ?thesis
                unfolding rok(1)
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                subgoal by (rule arena_rep_valid[OF rok(2)])
                subgoal using arena_cell_valid[OF rok(2) rok(3)] uq by simp
                subgoal by (rule clause_rep_valid[OF c3[THEN conjunct1]])
                subgoal by (rule vr3)
                subgoal by (rule root_ptr_valid_cong[OF rvd ty3])
                subgoal
                  using post sd7 unfolding alloc_post_tk_def eq7 t4_def rf_def
                  by (simp only: alloc_arena_comm w32_arena_comm heap_MsArena_C.read_write_same wc uq One_nat_def)
                done
            qed
          qed
          done
      qed
    qed
    done
qed


lemma ms_arena_alloc'_spec_tk:
  assumes rep: "arena_rep s a A" and rl: "int.rep s lits ws" and vr: "IS_VALID(32 word) s ref"
  assumes dr: "ptr_span ref ∩ arena_fp s a = {}"
  shows "ms_arena_alloc' a lits lt ref ∙ s ⦃λr t.
    ((r = Result 1 ∧ alloc_ok A (map sint ws) (lt ≠ 0) ∧ arena_rep t a (aalloc A (map sint ws) (lt ≠ 0)) ∧
       heap_w32 t ref = of_nat (a_words A) ∧ (∀x∈ptr_span ref. heap_typing t x = heap_typing s x) ∧
       (∃B. lframe (arena_fp s a ∪ ptr_span ref ∪ B) s t ∧ sfresh s (arena_fp s a) B ∧
            arena_fp t a ⊆ arena_fp s a ∪ B)) ∨
    (r = Result 0 ∧ arena_rep t a A ∧ arena_fp t a = arena_fp s a ∧ (∃B. lframe B s t ∧ sfresh s {} B))) ∧ tkeep a s t⦄"
proof -
  have vl: "IS_VALID(MsIntVec_C) s lits" by (rule int.rep_valid[OF rl])
  have len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lits)) = length ws" using int.rep_len[OF rl] by simp
  have uw: "unat (words_C (heap_MsArena_C s a)) = a_words A" and xf: "(extra_clause_field_C (heap_MsArena_C s a) ≠ 0) = a_xfield A"
    using rep by (simp_all add: arena_rep_def)
  have r0: "alloc_post_tk s a A ws lt ref (Result 0) s"
    unfolding alloc_post_tk_def alloc_post_def using rep by (auto intro!: exI[of _ "{}"])
  have main: "ms_arena_alloc' a lits lt ref ∙ s ⦃alloc_post_tk s a A ws lt ref⦄"
    unfolding ms_arena_alloc'_def
    apply (runs_to_vcg (no_unsafe_hyp_subst))
    subgoal by (rule vl)
    subgoal by (rule r0)
    subgoal by (rule arena_rep_valid[OF rep])
    subgoal by (rule arena_rep_valid[OF rep])
    subgoal by (rule r0)
    subgoal premises p for v t va ta d ptr vs
    proof -
      have ax: "alloc_x A (lt ≠ 0)" using p(4) xf by (auto simp: alloc_x_def)
      note aw = alloc_words2[OF len p(1)]
      show ?thesis
        by (rule alloc_body_tk[OF rep rl vr dr _ _ _ aw(3) p(8)])
           (use ax aw words_room[OF p(7)] uw in ‹simp_all add: csize_new›)
    qed
    subgoal using r0 by simp
    subgoal premises p for v t va ta d ptr vs
    proof -
      have ax: "¬ alloc_x A (0 ≠ (0::8 word))" using p(5) xf by (auto simp: alloc_x_def)
      note aw = alloc_words2[OF len p(1)]
      show ?thesis
        by (rule alloc_body_tk[OF rep rl vr dr _ _ _ aw(3) p(9)])
           (use ax aw words_room[OF p(8)] uw in ‹simp_all add: csize_new›)
    qed
    done
  show ?thesis by (rule runs_to_weaken[OF main]) (simp add: alloc_post_tk_def alloc_post_def)
qed




lemma w32_gwfsp_partial:
  assumes "⋀ptr d vs. (ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s) ⟹
     f ptr ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ?⦃λr u. Q r (heap_w32.stack_ptr_release 1 ptr u)⦄"
  shows "heap_w32.guard_with_fresh_stack_ptr 1 I f ∙ s ?⦃Q⦄"
  unfolding heap_w32.guard_with_fresh_stack_ptr_def heap_w32.assume_stack_alloc_def
  apply runs_to_vcg
  subgoal for v d vs
    apply (rule runs_to_partial_weaken[OF assms[of v d vs, unfolded One_nat_def]])
     apply simp
    apply runs_to_vcg
    done
  done

lemma w32_acquire_tkeep:
  assumes al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" and rt: "arena_rep s a A"
  shows "tkeep a s (heap_w32.stack_ptr_acquire 1 vs ptr d s)"
proof -
  note sfa = stack_alloc_facts[OF al]
  have "ptr_span a ∩ ptr_span ptr = {}" using arena_rep_stack_disj[OF rt] arena_span_sub[of a s] sfa(2) by blast
  then show ?thesis using lframe_tkeep w32_stack_acquire[OF al, of vs] by blast
qed

lemma w32_release_tkeep:
  assumes al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" and rt: "arena_rep s a A"
  shows "tkeep a u (heap_w32.stack_ptr_release 1 ptr u)"
proof -
  note sfa = stack_alloc_facts[OF al]
  have "ptr_span a ∩ ptr_span ptr = {}" using arena_rep_stack_disj[OF rt] arena_span_sub[of a s] sfa(2) by blast
  then show ?thesis
    by (auto simp: tkeep_def heap_w32.stack_ptr_release_def stack_releases_def override_on_def)
qed

lemma ms_arena_reloc'_tk:
  assumes rs: "arena_rep s src S" and wfs: "arena_wf S" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
  assumes vr: "IS_VALID(32 word) s ref"
  assumes dst: "src ≠ tgt ⟹ arena_fp s src ∩ arena_fp s tgt = {}"
  assumes dr: "ptr_span ref ∩ (arena_fp s src ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' src ref tgt ∙ s ?⦃λr t. tkeep tgt s t⦄"
proof (cases "src = tgt")
  case True
  then show ?thesis unfolding ms_arena_reloc'_def by runs_to_vcg
next
  case ne: False
  let ?r0 = "heap_w32 s ref"
  have ai: "arena_index' src ?r0 s = Some (if ?r0 ∈ arefs S then of_nat (aidx S ?r0) else 0xFFFFFFFFFFFFFFFF)"
    by (rule arena_index'_spec[OF rs wfs])
  show ?thesis
    unfolding ms_arena_reloc'_def
    supply w32_gwfsp_partial[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (simp add: tkeep_def)
    subgoal premises p for v ptr d vs
    proof -
      have r0: "?r0 ∈ arefs S" using p(3,4) ai by (auto split: if_splits)
      note ix = arena_idx_facts[OF rs wfs r0]
      have v: "v = of_nat (aidx S ?r0)" using p(3) ai r0 by simp
      let ?i = "aidx S ?r0" let ?q = "acell s src (aidx S ?r0)" let ?sl = "a_slots S ! aidx S ?r0"
      let ?cv = "s_cl (a_slots S ! aidx S ?r0)"
      let ?s1 = "heap_w32.stack_ptr_acquire (Suc 0) vs ptr d s"
      have sr: "slot_rep s ?q ?sl" by (rule arena_rep_slot[OF rs ix(4)])
      have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using p(9) by simp
      note sfa = stack_alloc_facts[OF al1]
      have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
        using w32_stack_acquire[OF al1, of vs] by simp_all
      have sfd: "ptr_span ptr ⊆ stack_free (heap_typing s)" by (rule sfa(2))
      have rvd: "root_ptr_valid d ptr" by (rule sfa(3))
      have sstk: "arena_fp s src ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rs])
      have tstk: "arena_fp s tgt ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rt])
      have rt1: "arena_rep ?s1 tgt T ∧ arena_fp ?s1 tgt = arena_fp s tgt"
        by (rule arena_rep_frame[OF rt fr1]) (use tstk sfd in blast)
      have cap: "?i < unat (MsArena_C.capacity_C (heap_MsArena_C s src))"
        using ix(4) arena_rep_cap[OF rs] by simp
      have qfp: "ptr_span ?q ∪ int.blk s (lits_of (clause_of ?q)) ⊆ arena_fp s src"
        using arena_cell_span[OF cap] alloc_fp_sub[of s src] lblk_sub_fp[of ?i s src] ix(4) arena_rep_count[OF rs]
        by (auto simp: alloc.fp_def lblk_def)
      have sr1: "slot_rep ?s1 ?q ?sl"
        using slot_rep_frame[OF sr fr1] qfp sstk sfd by blast
      have cr1: "clause_rep ?s1 (clause_of ?q) ?cv" using sr1 by (simp add: slot_rep_def)
      have rl1: "int.rep ?s1 (PTR(MsIntVec_C) &(?q→[''clause_C'', ''literals_C''])) (map word_of_int (c_lits ?cv))"
        using clause_rep_lits[OF cr1] by simp
      have vp1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF rvd] ty1 by simp
      have dp1: "ptr_span ptr ∩ arena_fp ?s1 tgt = {}" using rt1 tstk sfd by blast
      have uq: "aslots s src +⇩p uint v = ?q" using ix(1) v by simp
      have k1: "tkeep tgt s ?s1" using w32_acquire_tkeep[OF al1 rt, of vs] by simp
      show ?thesis
        unfolding uq
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_arena_alloc'_spec_tk[OF rt1[THEN conjunct1] rl1 vp1 dp1]]])
        subgoal premises q for r2 t2
        proof -
          have k2: "tkeep tgt ?s1 t2" using q by blast
          obtain w where rw: "r2 = Result w" using q by blast
          have kk: "tkeep tgt s t2" by (rule tkeep_trans[OF k1 k2])
          show ?thesis unfolding rw
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            using kk w32_release_tkeep[OF al1 rt] by (auto simp: tkeep_def)
        qed
        done
    qed
    done
qed

subsection ‹Frame of the solver together with the target arena›

text ‹As ‹sstep›, for the footprint of the solver and of the target arena
  ‹a› together (the target's slot table may be reallocated, and freed bytes
  of it may be reused).›
definition gstep :: "MsSolver_C ptr ⇒ MsArena_C ptr ⇒ lifted_globals ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "gstep p a s X t ≡ (∃B. sfresh s (sfp s p ∪ arena_fp s a) B ∧ lframe (sfp s p ∪ arena_fp s a ∪ B ∪ X) s t ∧
                         sfp t p ∪ arena_fp t a ⊆ sfp s p ∪ arena_fp s a ∪ B) ∧ tkeep a s t"

lemma gstep_refl[simp]: "gstep p a s X s"
  unfolding gstep_def by (rule conjI, rule exI[of _ "{}"]) (simp_all add: sfresh_def)

lemma gstep_mono: "gstep p a s X t ⟹ X ⊆ Y ⟹ gstep p a s Y t"
  unfolding gstep_def by (blast intro: lframe_mono)

lemma gstepI:
  assumes "lframe A s t" "A ⊆ sfp s p ∪ arena_fp s a ∪ B ∪ X" "sfresh s (sfp s p ∪ arena_fp s a) B"
    "sfp t p ∪ arena_fp t a ⊆ sfp s p ∪ arena_fp s a ∪ B" "tkeep a s t"
  shows "gstep p a s X t"
  unfolding gstep_def using assms by (blast intro: lframe_mono)

lemma gstep_sstep:
  assumes st: "sstep s p X t" and fa: "arena_fp t a ⊆ arena_fp s a" and rt: "arena_rep s a T"
    and d: "arena_fp s a ∩ sfp s p = {}" and x: "X ∩ ptr_span a = {}"
  shows "gstep p a s X t"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B"
    using st by (auto simp: sstep_def)
  have bd: "B ∩ arena_fp s a = {}" using b(1) arena_rep_typed[OF rt] arena_rep_stack_disj[OF rt] d by (auto simp: sfresh_def)
  have "tkeep a s t" by (rule lframe_tkeep[OF b(2)]) (use bd d x arena_span_sub[of a s] in blast)
  then show ?thesis unfolding gstep_def using b fa by (blast intro: lframe_mono sfresh_mono)
qed

lemma gstep_trans:
  assumes 1: "gstep p a s {} t" and 2: "gstep p a t Y u"
  shows "gstep p a s Y u"
proof -
  let ?F = "λs. sfp s p ∪ arena_fp s a"
  obtain B1 where b1: "sfresh s (?F s) B1" "lframe (?F s ∪ B1) s t" "?F t ⊆ ?F s ∪ B1"
    using 1 by (auto simp: gstep_def)
  obtain B2 where b2: "sfresh t (?F t) B2" "lframe (?F t ∪ B2 ∪ Y) t u" "?F u ⊆ ?F t ∪ B2"
    using 2 by (auto simp: gstep_def)
  have tk: "tkeep a s u" using 1 2 tkeep_trans by (auto simp: gstep_def)
  have fr: "lframe (?F s ∪ (B1 ∪ B2) ∪ Y) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (?F s) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ ?F s ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ?F s ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ ?F t" using False b1(3) by blast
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
  show ?thesis unfolding gstep_def using fr sf b2(3) b1(3) tk by blast
qed

lemma gstep_fail_after:
  assumes 1: "gstep p a s X t" and fr: "lframe (ptr_span p) t u" and e: "sfp u p = sfp t p" and ea: "arena_fp u a = arena_fp t a"
    and pa: "ptr_span p ∩ ptr_span a = {}"
  shows "gstep p a s X u"
proof -
  obtain B where b: "sfresh s (sfp s p ∪ arena_fp s a) B" "lframe (sfp s p ∪ arena_fp s a ∪ B ∪ X) s t"
    "sfp t p ∪ arena_fp t a ⊆ sfp s p ∪ arena_fp s a ∪ B"
    using 1 by (auto simp: gstep_def)
  have "ptr_span p ⊆ sfp s p ∪ arena_fp s a ∪ B" using span_sfp[of p t] b(3) by blast
  then have "lframe (sfp s p ∪ arena_fp s a ∪ B ∪ X) s u" using lframe_trans[OF b(2) fr] lframe_mono by (metis Un_absorb2 sup.coboundedI1)
  moreover have "tkeep a s u"
  proof -
    have t1: "tkeep a s t" using 1 by (simp add: gstep_def)
    have "tkeep a t u" by (rule lframe_tkeep[OF fr]) (use pa in blast)
    then show ?thesis by (rule tkeep_trans[OF t1])
  qed
  ultimately show ?thesis unfolding gstep_def using b e ea by auto
qed

subsection ‹One relocation›

text ‹The relocation state: the solver represents ‹c› whose arena is the
  source arena ‹S0› marked by ‹R›, ‹ρ›; the target arena holds ‹T›.›
definition gst :: "MsSolver_C ptr ⇒ MsArena_C ptr ⇒ arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒
                   cst ⇒ lifted_globals ⇒ bool" where
  "gst p tgt S0 R ρ T c t ≡ solver_rep t p c ∧ ar c = gc_mark S0 R ρ (ptr_val tgt) ∧ arena_rep t tgt T ∧
     relinv S0 R ρ T ∧ arena_fp t tgt ∩ sfp t p = {}"

text ‹The common shape of ‹ms_arena_reloc'_solver_cvec› and ‹_wl›.›
definition rshape where
  "rshape upd p tgt cs T s ref r t ≡
    (r = Result 0 ⟶ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧
                     (∃B. lframe B s t ∧ sfresh s {} B)) ∧
    (r = Result 1 ⟶ heap_w32 s ref ∈ arefs (ar cs) ∧
       ((s_reloced (aslot (ar cs) (heap_w32 s ref)) ∧
           solver_rep t p (upd (s_reloc (aslot (ar cs) (heap_w32 s ref))) cs) ∧
           sstep s p {} t ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt) ∨
        (¬ s_reloced (aslot (ar cs) (heap_w32 s ref)) ∧
           alloc_ok T (c_lits (s_cl (aslot (ar cs) (heap_w32 s ref)))) (c_learnt (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
           arena_rep t tgt (reloc_tgt T (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
           solver_rep t p (upd (of_nat (a_words T))
                             (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (a_words T)) (ptr_val tgt)⦈)) ∧
           sfp t p ⊆ sfp s p ∧ arena_fp t tgt ∩ sfp t p = {} ∧
           (∃B. lframe (sfp s p ∪ arena_fp s tgt ∪ B) s t ∧ sfresh s (arena_fp s tgt) B ∧
                arena_fp t tgt ⊆ arena_fp s tgt ∪ B))))"

lemma reloc_01:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wf (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes vr: "IS_VALID(32 word) s ref" and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
  by (rule runs_to_weaken[OF ms_arena_reloc'_solver[OF rep wfs rt wft dt vr dr]]) (auto split: if_splits)

lemma arena_fresh_disj:
  assumes rt: "arena_rep t a T" and d: "arena_fp t a ∩ sfp t p = {}" and sf: "sfresh t (sfp t p) B"
  shows "B ∩ arena_fp t a = {}"
  using sf arena_rep_typed[OF rt] arena_rep_stack_disj[OF rt] d by (auto simp: sfresh_def)

lemma gc_reloc_step:
  assumes G: "gst p tgt S0 R ρ T c t" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "heap_w32 t ref ∈ arefs S0"
    and H: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃rshape upd p tgt c T t ref⦄"
    and r01: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
    and Kt: "ms_arena_reloc' (sar p) ref tgt ∙ t ?⦃λr u. tkeep tgt t u⦄"
    and ua: "⋀x c. ar (upd x c) = ar c" "⋀x c A. upd x (c⦇ar := A⦈) = (upd x c)⦇ar := A⦈"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr u. gstep p tgt t {} u ∧
     ((r = Result 0 ∧ gst p tgt S0 R ρ T c u) ∨
      (r = Result 1 ∧ (∃ρ' T'. gst p tgt S0 (insert (heap_w32 t ref) R) ρ' T'
                         ((upd (ρ' (heap_w32 t ref)) c)⦇ar := gc_mark S0 (insert (heap_w32 t ref) R) ρ' (ptr_val tgt)⦈) u ∧
                       (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  let ?v = "heap_w32 t ref" and ?own = "ptr_val tgt"
  have g: "solver_rep t p c" "ar c = gc_mark S0 R ρ ?own" "arena_rep t tgt T" "relinv S0 R ρ T"
    "arena_fp t tgt ∩ sfp t p = {}"
    using G by (simp_all add: gst_def)
  have M: "s_reloced (aslot (ar c) ?v) ⟷ ?v ∈ R"
    "?v ∈ R ⟹ s_reloc (aslot (ar c) ?v) = ρ ?v ∧ s_owner (aslot (ar c) ?v) = ?own"
    "s_cl (aslot (ar c) ?v) = aclause S0 ?v"
    using gc_mark_reloced[OF wf0 v nr0] g(2) by simp_all
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF Kt iffD2[OF runs_to_conj, OF conjI[OF H r01]]]])
    subgoal premises P0 for r u
    proof -
      have tk: "tkeep tgt t u" using P0 by blast
      have P: "rshape upd p tgt c T t ref r u" "r = Result 0 ∨ r = Result 1" using P0 by blast+
      consider "r = Result 0" | "r = Result 1" using P by blast
      then show ?thesis
      proof cases
        case 1
        obtain B where b: "lframe B t u" "sfresh t {} B" using P 1 by (auto simp: rshape_def)
        have o: "solver_rep u p c" "sfp u p = sfp t p" "arena_rep u tgt T" "arena_fp u tgt = arena_fp t tgt"
          using P 1 by (simp_all add: rshape_def)
        have "gstep p tgt t {} u"
          by (rule gstepI[OF b(1) _ sfresh_mono[OF b(2)]]) (use o tk in auto)
        moreover have "gst p tgt S0 R ρ T c u" using o g by (simp add: gst_def)
        ultimately show ?thesis using 1 by blast
      next
        case 2
        note P1 = P[unfolded rshape_def 2, simplified]
        show ?thesis
        proof (cases "?v ∈ R")
          case True
          have o: "solver_rep u p (upd (ρ ?v) c)" "sstep t p {} u" "arena_rep u tgt T" "arena_fp u tgt = arena_fp t tgt"
            using P1 M(1) M(2)[OF True] True by auto
          obtain B where b: "sfresh t (sfp t p) B" "lframe (sfp t p ∪ B) t u" "sfp u p ⊆ sfp t p ∪ B"
            using o(2) by (auto simp: sstep_def)
          have bd: "B ∩ arena_fp t tgt = {}" by (rule arena_fresh_disj[OF g(3,5) b(1)])
          have dj: "arena_fp u tgt ∩ sfp u p = {}" using b(3) bd g(5) o(4) by blast
          have e: "gc_mark S0 (insert ?v R) ρ ?own = ar (upd (ρ ?v) c)"
            using True g(2) ua(1)[of "ρ ?v" c] by (simp add: insert_absorb)
          have cc: "(upd (ρ ?v) c)⦇ar := gc_mark S0 (insert ?v R) ρ ?own⦈ = upd (ρ ?v) c"
            by (simp only: e) simp
          have "gst p tgt S0 (insert ?v R) ρ T ((upd (ρ ?v) c)⦇ar := gc_mark S0 (insert ?v R) ρ ?own⦈) u"
            unfolding cc using o g dj True ua(1) by (simp add: gst_def insert_absorb)
          moreover have "gstep p tgt t {} u" by (rule gstep_sstep[OF o(2) _ g(3) g(5)]) (use o in simp_all)
          ultimately show ?thesis using 2 by blast
        next
          case False
          let ?n = "of_nat (a_words T) :: 32 word"
          let ?T' = "reloc_tgt T (aclause S0 ?v)"
          have o: "alloc_ok T (c_lits (aclause S0 ?v)) (c_learnt (aclause S0 ?v))" "arena_rep u tgt ?T'"
            "solver_rep u p (upd ?n (c⦇ar := reloc_src (ar c) ?v ?n ?own⦈))"
            "sfp u p ⊆ sfp t p" "arena_fp u tgt ∩ sfp u p = {}"
            using P1 M(1,3) False by auto
          obtain B where b: "lframe (sfp t p ∪ arena_fp t tgt ∪ B) t u" "sfresh t (arena_fp t tgt) B"
              "arena_fp u tgt ⊆ arena_fp t tgt ∪ B"
            using P1 M(1) False by auto
          have src: "reloc_src (ar c) ?v ?n ?own = gc_mark S0 (insert ?v R) (ρ(?v := ?n)) ?own"
            unfolding g(2) by (rule gc_mark_step[OF wf0 v False])
          have ri: "relinv S0 (insert ?v R) (ρ(?v := ?n)) ?T'" by (rule relinv_step[OF g(4) False o(1)])
          have "gst p tgt S0 (insert ?v R) (ρ(?v := ?n)) ?T'
                  ((upd ((ρ(?v := ?n)) ?v) c)⦇ar := gc_mark S0 (insert ?v R) (ρ(?v := ?n)) ?own⦈) u"
            using o(2,3,5) ri ua src by (simp add: gst_def)
          moreover have "gstep p tgt t {} u"
            by (rule gstepI[OF b(1) _ sfresh_mono[OF b(2)]]) (use o(4) b(3) tk in auto)
          moreover have "∀x∈R. (ρ(?v := ?n)) x = ρ x" using False by auto
          ultimately show ?thesis using 2 by blast
        qed
      qed
    qed
    done
qed

lemma gc_cvec_read:
  assumes rep: "solver_rep s p cs" and k: "k < length (cget f cs)"
  shows "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int k) ∧
         heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int k) = cget f cs ! k ∧
         unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p f))) = length (cget f cs)"
proof -
  have cr: "cref.rep s (cvp p f) (cget f cs)" by (rule solver_rep_cvec[OF rep])
  show ?thesis using cref.rep_cell_valid[OF cr, of k] cref.rep_cell_val[OF cr, of k] cref.rep_cap[OF cr]
      cref.rep_len[OF cr] k by simp
qed

lemma cupd_ar[simp]: "ar (cupd f g c) = ar c" "cupd f g (c⦇ar := A⦈) = (cupd f g c)⦇ar := A⦈"
  by (cases f; simp)+

lemma cget_ar[simp]: "cget f (c⦇ar := A⦈) = cget f c"
  by (cases f; simp)

text ‹What a relocation touches: the source slot table, the target arena,
  fresh bytes, and finally the cell ‹*ref› (a ‹heap_w32› write).›
definition rkeep :: "MsSolver_C ptr ⇒ MsArena_C ptr ⇒ 32 word ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "rkeep p tgt ref s t ≡ ∃u A B x. (t = u ∨ t = heap_w32_update (λh. h(ref := x)) u) ∧ lframe A s u ∧
     A ⊆ alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B ∧ sfresh s (arena_fp s tgt) B"

lemma reloc_keep:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wf (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes vr: "IS_VALID(32 word) s ref" and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr t. rkeep p tgt ref s t⦄"
proof -
  have k0: "rkeep p tgt ref s s"
    unfolding rkeep_def by (rule exI[of _ s], rule exI[of _ "{}"], rule exI[of _ "{}"]) (simp add: sfresh_def)
  have k1: "rkeep p tgt ref s (heap_w32_update (λh. h(ref := x)) s)" for x
    unfolding rkeep_def by (rule exI[of _ s], rule exI[of _ "{}"], rule exI[of _ "{}"]) (auto simp: sfresh_def)
  have k2: "rkeep p tgt ref s (heap_w32_update (λh. h(ref := x)) u)"
    if "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u" "sfresh s (arena_fp s tgt) B" for x u B
    unfolding rkeep_def using that by blast
  have k3: "rkeep p tgt ref s t" if "lframe B s t" "sfresh s {} B" for t B
    unfolding rkeep_def using that sfresh_mono[OF that(2), of "arena_fp s tgt" B] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_reloc'_solver[OF rep wfs rt wft dt vr dr]])
    subgoal premises P for r t
    proof (cases "heap_w32 s ref ∈ arefs (ar cs)")
      case False then show ?thesis using P k0 by simp
    next
      case True
      show ?thesis
      proof (cases "s_reloced (aslot (ar cs) (heap_w32 s ref))")
        case True': True
        then show ?thesis using P True k0 k1 by (auto split: if_splits)
      next
        case False
        then have "(∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
                     (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧ sfresh s (arena_fp s tgt) B)) ∨
                   (∃B. lframe B s t ∧ sfresh s {} B)"
          using P True by blast
        then show ?thesis using k2 k3 by blast
      qed
    qed
    done
qed

lemma reloc_tk_solver:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wf (ar cs)" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
    and dt: "arena_fp s tgt ∩ sfp s p = {}" and vr: "IS_VALID(32 word) s ref"
    and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ?⦃λr u. tkeep tgt s u⦄"
  by (rule ms_arena_reloc'_tk[OF solver_rep_arena[OF rep] wfs rt wft vr _ dr]) (use dt solver_arena_fp_sfp[of s p] in blast)

lemma rkeep_region:
  assumes k: "rkeep p tgt ref s t" and rep: "solver_rep s p c" and dt: "arena_fp s tgt ∩ sfp s p = {}"
    and Y: "Y ⊆ sfp s p" "Y ∩ alloc.blk s (sar p) = {}"
  obtains u A x where "t = u ∨ t = heap_w32_update (λh. h(ref := x)) u" "lframe A s u" "Y ∩ A = {}"
proof -
  obtain u A B x where o: "t = u ∨ t = heap_w32_update (λh. h(ref := x)) u" "lframe A s u"
      "A ⊆ alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B" "sfresh s (arena_fp s tgt) B"
    using k by (auto simp: rkeep_def)
  have "(arena_fp s tgt ∪ B) ∩ sfp s p = {}" by (rule reloc_region_sfp[OF rep dt o(4)])
  then have "Y ∩ A = {}" using o(3) Y by blast
  then show ?thesis using that o(1,2) by blast
qed

lemma rkeep_heaps:
  assumes k: "rkeep p tgt ref s t" and rep: "solver_rep s p c" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  shows "ptr_span q ⊆ sfp s p ⟹ ptr_span q ∩ alloc.blk s (sar p) = {} ⟹ heap_MsCRefVec_C t q = heap_MsCRefVec_C s q"
    "ptr_span w ⊆ sfp s p ⟹ ptr_span w ∩ alloc.blk s (sar p) = {} ⟹ heap_MsWatchListVec_C t w = heap_MsWatchListVec_C s w"
    "ptr_span e ⊆ sfp s p ⟹ ptr_span e ∩ alloc.blk s (sar p) = {} ⟹ heap_MsWatcherVec_C t e = heap_MsWatcherVec_C s e"
proof -
  show "heap_MsCRefVec_C t q = heap_MsCRefVec_C s q" if "ptr_span q ⊆ sfp s p" "ptr_span q ∩ alloc.blk s (sar p) = {}"
  proof (rule rkeep_region[OF k rep dt that])
    fix u A x assume "t = u ∨ t = heap_w32_update (λh. h(ref := x)) u" "lframe A s u" "ptr_span q ∩ A = {}"
    then show ?thesis using heap_MsCRefVec_C_lframe'[of A s u q] by auto
  qed
  show "heap_MsWatchListVec_C t w = heap_MsWatchListVec_C s w" if "ptr_span w ⊆ sfp s p" "ptr_span w ∩ alloc.blk s (sar p) = {}"
  proof (rule rkeep_region[OF k rep dt that])
    fix u A x assume "t = u ∨ t = heap_w32_update (λh. h(ref := x)) u" "lframe A s u" "ptr_span w ∩ A = {}"
    then show ?thesis using heap_MsWatchListVec_C_lframe[of A s u w] by auto
  qed
  show "heap_MsWatcherVec_C t e = heap_MsWatcherVec_C s e" if "ptr_span e ⊆ sfp s p" "ptr_span e ∩ alloc.blk s (sar p) = {}"
  proof (rule rkeep_region[OF k rep dt that])
    fix u A x assume "t = u ∨ t = heap_w32_update (λh. h(ref := x)) u" "lframe A s u" "ptr_span e ∩ A = {}"
    then show ?thesis using heap_MsWatcherVec_C_lframe'[of A s u e] by auto
  qed
qed

text ‹The slot table of the solver arena avoids the struct and the other components.›
lemma alloc_blk_disj:
  assumes rep: "solver_rep s p cs"
  shows "ptr_span p ∩ alloc.blk s (sar p) = {}" "c ≠ CAr ⟹ cfp s p c ∩ alloc.blk s (sar p) = {}"
proof -
  obtain c0 where c0: "alloc.rep s (sar p) c0" using arena_rep_alloc[OF solver_rep_arena[OF rep]] by blast
  have ab: "alloc.blk s (sar p) ⊆ arena_fp s (sar p) - ptr_span (sar p)"
    using alloc.rep_disj[OF c0] by (auto simp: arena_fp_def alloc.fp_def)
  show "ptr_span p ∩ alloc.blk s (sar p) = {}" using ab solver_arena_inner[OF rep] by blast
  show "cfp s p c ∩ alloc.blk s (sar p) = {}" if "c ≠ CAr"
    using ab solver_rep_cfp_disj[OF rep that] by auto
qed

text ‹Relocation of ‹reasons[k]›, ‹learnts[k]› or ‹clauses[k]›.›
lemma gc_reloc_cvec:
  assumes G: "gst p tgt S0 R ρ T c t" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and k: "k < length (cget f c)" and v: "cget f c ! k ∈ arefs S0"
  shows "ms_arena_reloc' (sar p) (MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) +⇩p int k) tgt ∙ t
     ⦃λr u. gstep p tgt t {} u ∧ rkeep p tgt (MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) +⇩p int k) t u ∧
       ((r = Result 0 ∧ gst p tgt S0 R ρ T c u) ∨
        (r = Result 1 ∧ (∃ρ' T'. gst p tgt S0 (insert (cget f c ! k) R) ρ' T'
             ((cupd f (λxs. xs[k := ρ' (cget f c ! k)]) c)⦇ar := gc_mark S0 (insert (cget f c ! k) R) ρ' (ptr_val tgt)⦈) u ∧
           (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  let ?ref = "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) +⇩p int k"
  have g: "solver_rep t p c" "ar c = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep t tgt T" "relinv S0 R ρ T"
    "arena_fp t tgt ∩ sfp t p = {}"
    using G by (simp_all add: gst_def)
  have wfc: "arena_wf (ar c)" using g(2) wf0 by simp
  have wft: "arena_wf T" using g(4) by (simp add: relinv_def)
  note RD = gc_cvec_read[OF g(1) k]
  have hv: "heap_w32 t ?ref = cget f c ! k" using RD by simp
  have k': "0 ≤ int k" "nat (int k) < length (cget f c)" using k by simp_all
  note C = ms_arena_reloc'_solver_cvec[OF g(1) wfc g(3) wft g(5) k']
  have H: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ⦃rshape (λx c. cupd f (λxs. xs[k := x]) c) p tgt c T t ?ref⦄"
    using C unfolding rshape_def by simp
  have cr: "cref.rep t (cvp p f) (cget f c)" by (rule solver_rep_cvec[OF g(1)])
  have cap: "k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (cvp p f)))"
    using cref.rep_cap[OF cr] k by simp
  have rsp: "ptr_span ?ref ⊆ cref.blk t (cvp p f)" using cref.rep_cell_span[OF cap] by simp
  have rb: "cref.blk t (cvp p f) ⊆ cfp t p (CC f)" by (auto simp: cref.fp_def)
  have rs: "ptr_span ?ref ⊆ sfp t p" using rsp rb cfp_sfp[of t p "CC f"] by blast
  have dr: "ptr_span ?ref ∩ (arena_fp t (sar p) ∪ arena_fp t tgt) = {}"
    using rsp rb solver_rep_cfp_disj[OF g(1), of "CC f" CAr] rs g(5) by auto
  have R01: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
    by (rule reloc_01[OF g(1) wfc g(3) wft g(5) _ dr]) (use RD in simp)
  have K: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ⦃λr u. rkeep p tgt ?ref t u⦄"
    by (rule reloc_keep[OF g(1) wfc g(3) wft g(5) _ dr]) (use RD in simp)
  have KT: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ?⦃λr u. tkeep tgt t u⦄"
    by (rule reloc_tk_solver[OF g(1) wfc g(3) wft g(5) _ dr]) (use RD in simp)
  show ?thesis
    by (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI[OF gc_reloc_step[OF G wf0 nr0 v[folded hv] H R01 KT] K]], unfolded hv])
       simp_all
qed

text ‹Relocation of the reference of watcher ‹k› of list ‹i›.›
lemma gc_reloc_wl:
  assumes G: "gst p tgt S0 R ρ T c t" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and i: "i < length (cst.wl c)" and k: "k < length (fst (cst.wl c ! i))"
    and v: "wref (fst (cst.wl c ! i) ! k) ∈ arefs S0"
  defines "ref ≡ PTR(32 word) &((MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent t (swl p) i)) +⇩p int k)→[''reference_C''])"
  defines "upd ≡ λv c. c⦇cst.wl := (cst.wl c)[i := ((fst (cst.wl c ! i))[k := (v, wblk (fst (cst.wl c ! i) ! k))],
                                                    snd (cst.wl c ! i))]⦈"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ t
     ⦃λr u. gstep p tgt t {} u ∧ rkeep p tgt ref t u ∧
       ((r = Result 0 ∧ gst p tgt S0 R ρ T c u) ∨
        (r = Result 1 ∧ (∃ρ' T'. gst p tgt S0 (insert (wref (fst (cst.wl c ! i) ! k)) R) ρ' T'
             ((upd (ρ' (wref (fst (cst.wl c ! i) ! k))) c)⦇ar := gc_mark S0 (insert (wref (fst (cst.wl c ! i) ! k)) R) ρ' (ptr_val tgt)⦈) u ∧
           (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  have g: "solver_rep t p c" "ar c = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep t tgt T" "relinv S0 R ρ T"
    "arena_fp t tgt ∩ sfp t p = {}"
    using G by (simp_all add: gst_def)
  have wfc: "arena_wf (ar c)" using g(2) wf0 by simp
  have wft: "arena_wf T" using g(4) by (simp add: relinv_def)
  let ?e = "ent t (swl p) i"
  let ?q = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C t ?e) +⇩p int k"
  note W = wl_read[OF g(1) i]
  have hv: "heap_w32 t ref = wref (fst (cst.wl c ! i) ! k)"
    using arg_cong[OF W(7)[OF k], of MsWatcher_C.reference_C] unfolding ref_def
    by (simp add: wenc_def heap_MsWatcher_C_def)
  note C = ms_arena_reloc'_solver_wl[OF g(1) wfc g(3) wft g(5) i k]
  have H: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃rshape upd p tgt c T t ref⦄"
    using C unfolding rshape_def ref_def upd_def by simp
  have r: "wl_rep t (swl p) (cst.wl c)" by (rule solver_rep_wl[OF g(1)])
  note wr = wl_rep_entry[OF r i, THEN conjunct1]
  have cap: "k < unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t ?e))" using watcher.rep_cap[OF wr] k by simp
  have qb: "ptr_span ?q ⊆ watcher.blk t ?e" using watcher.rep_cell_span[OF cap] by simp
  have wfp: "watcher.blk t ?e ⊆ cfp t p CWl" using wl_ent_fp[OF r i] by (auto simp: watcher.fp_def)
  have rsp: "ptr_span ref ⊆ cfp t p CWl" using watcher_ref_span[of ?q] qb wfp by (simp add: ref_def)
  have rs: "ptr_span ref ⊆ sfp t p" using rsp cfp_sfp[of t p CWl] by blast
  have dr: "ptr_span ref ∩ (arena_fp t (sar p) ∪ arena_fp t tgt) = {}"
    using rsp solver_rep_cfp_disj[OF g(1), of CWl CAr] rs g(5) by auto
  have vr: "IS_VALID(32 word) t ref" using solver_rep_wl_ref_write[OF g(1) i k] by (simp add: ref_def)
  have R01: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
    by (rule reloc_01[OF g(1) wfc g(3) wft g(5) vr dr])
  have ua: "⋀x c. ar (upd x c) = ar c" "⋀x c A. upd x (c⦇ar := A⦈) = (upd x c)⦇ar := A⦈"
    by (simp_all add: upd_def)
  have K: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr u. rkeep p tgt ref t u⦄"
    by (rule reloc_keep[OF g(1) wfc g(3) wft g(5) vr dr])
  show ?thesis
    by (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI[OF gc_reloc_step[OF G wf0 nr0 v[folded hv] H R01 reloc_tk_solver[OF g(1) wfc g(3) wft g(5) vr dr] ua] K]], unfolded hv])
       blast
qed

subsection ‹Failure›

definition gdead :: "MsSolver_C ptr ⇒ MsArena_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "gdead p tgt s u ≡ Dead u p ∧ (∃T. arena_rep u tgt T) ∧ arena_fp u tgt ∩ sfp u p = {} ∧ gstep p tgt s {} u"

lemma gc_fail:
  assumes G: "gst p tgt S0 R ρ T c t" and st: "gstep p tgt s {} t"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ gdead p tgt s u⦄"
proof -
  have g: "solver_rep t p c" "arena_rep t tgt T" "arena_fp t tgt ∩ sfp t p = {}" using G by (simp_all add: gst_def)
  show ?thesis
  proof (rule runs_to_weaken[OF solver_fail'_spec[OF g(1)]], elim conjE)
    fix r u assume o: "r = Result 0" "solver_rep u p (c⦇failed := True⦈)" "sfp u p = sfp t p" "Dead u p"
      "lframe (ptr_span p) t u"
    have d: "ptr_span p ∩ arena_fp t tgt = {}" using g(3) span_sfp[of p t] by blast
    note A = arena_rep_frame[OF g(2) o(5) d]
    have "gstep p tgt s {} u" by (rule gstep_fail_after[OF st o(5) o(3)]) (use A d arena_span_sub[of tgt t] in auto)
    then show "r = Result 0 ∧ gdead p tgt s u" using o A g(3) by (auto simp: gdead_def)
  qed
qed

lemma gc_fail_vcg:
  "gst p tgt S0 R ρ T c t ⟹ gstep p tgt s {} t ⟹ (⋀u. gdead p tgt s u ⟹ Q (Result 0) u) ⟹ solver_fail' p ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF gc_fail]) auto

subsection ‹The loops over ‹learnts› and ‹clauses››

lemma cvp_struct: "ptr_span (cvp p f) ⊆ ptr_span p"
  using fspan_sub[of p "CC f"] by simp

lemma reloc_list_step:
  assumes "i < length L" "∀x∈set (take i L). ρ'' x = ρ' x"
  shows "(map ρ' (take i L) @ drop i L)[i := ρ'' (L ! i)] = map ρ'' (take (Suc i) L) @ drop (Suc i) L"
proof -
  have "map ρ' (take i L) = map ρ'' (take i L)" using assms(2) by simp
  then show ?thesis using assms(1)
    by (simp add: list_update_append take_Suc_conv_app_nth Cons_nth_drop_Suc[symmetric])
qed

lemma cupd_cupd[simp]: "cupd f g (cupd f h c) = cupd f (g ∘ h) c" "cget f (cupd f g c) = g (cget f c)"
  by (cases f; simp)+

lemma rt_loop_spec:
  assumes G: "gst p tgt S0 R ρ T c u0" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and L: "set (cget f c) ⊆ arefs S0"
    and rt: "roots = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp p f))"
  shows "rt_loop p tgt roots (cvp p f) ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀i. r = Result i ⟶ (∃R' ρ' T'. gst p tgt S0 R' ρ' T'
          ((cupd f (λ_. map ρ' (cget f c)) c)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ set (cget f c) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u))⦄"
proof -
  let ?L = "cget f c" and ?own = "ptr_val tgt"
  let ?ci = "λρ' R' i. (cupd f (λ_. map ρ' (take i ?L) @ drop i ?L) c)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(i::64 word) u. ∃R' ρ' T'. gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u ∧ unat i ≤ length ?L ∧
     R' = R ∪ set (take (unat i) ?L) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p f)) = roots"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gst_def)
    then show ?thesis unfolding I_def using G rt by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  show ?thesis
    unfolding rt_loop_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ I i u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(i::64 word, u). length ?L - unat i)"])
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where i: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ set (take (unat i) ?L)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p f)) = roots"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat i)"
      have rep: "solver_rep u p ?c" using i(1) by (simp add: gst_def)
      have cg: "cget f ?c = map ρ' (take (unat i) ?L) @ drop (unat i) ?L" by simp
      have lc: "length (cget f ?c) = length ?L" by (simp add: cg)
      have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p f))) = length ?L"
        using cref.rep_len[OF solver_rep_cvec[OF rep, of f]] lc by simp
      have lt: "unat i < length ?L" using P(2) sz by (simp add: word_less_nat_alt)
      have ki: "cget f ?c ! unat i = ?L ! unat i" using lt by (simp add: cg nth_append)
      note RD = gc_cvec_read[OF rep, of "unat i" f, unfolded lc, OF lt, unfolded ki]
      have v: "?L ! unat i ∈ arefs S0" using L lt by auto
      have i1: "unat (i + 1) = Suc (unat i)"
        using unat_suc_64[OF lt, of "MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p f))"] sz by simp
      have M: "length ?L - unat (i + 1) < length ?L - unat i" using i1 lt by simp
      have dt: "arena_fp u tgt ∩ sfp u p = {}" using i(1) by (simp add: gst_def)
      have qs: "ptr_span (cvp p f) ⊆ sfp u p" "ptr_span (cvp p f) ∩ alloc.blk u (sar p) = {}"
        using cvp_struct[of p f] span_sfp[of p u] alloc_blk_disj(1)[OF rep] by blast+
      have lt': "unat i < length (cget f ?c)" using lt lc by simp
      have v': "cget f ?c ! unat i ∈ arefs S0" using v ki by simp
      note C = gc_reloc_cvec[OF i(1) wf0 nr0 lt' v', unfolded ki]
      show ?thesis
        apply (simp only: i(6)[symmetric] uint_nat)
        apply runs_to_vcg
        subgoal using RD by simp
        apply (rule runs_to_weaken[OF C])
        subgoal premises Q for r t
        proof -
          have k: "rkeep p tgt (MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p f)) +⇩p int (unat i)) u t"
            and gs: "gstep p tgt u {} t" using Q by blast+
          have dk: "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) = roots"
            using rkeep_heaps(1)[OF k rep dt qs] i(6) by simp
          have gs0: "gstep p tgt u0 {} t" by (rule gstep_trans[OF i(5) gs])
          consider (z) "r = Result 0" "gst p tgt S0 R' ρ' T' ?c t"
            | (o) ρ'' T'' where "r = Result 1" "gst p tgt S0 (insert (?L ! unat i) R') ρ'' T''
                 ((cupd f (λxs. xs[unat i := ρ'' (?L ! unat i)]) ?c)⦇ar := gc_mark S0 (insert (?L ! unat i) R') ρ'' ?own⦈) t"
                 "∀x∈R'. ρ'' x = ρ' x"
            using Q by blast
          then show ?thesis
          proof cases
            case z
            show ?thesis using z(1)
              supply gc_fail_vcg[OF z(2) gs0, runs_to_vcg]
              apply simp
              by runs_to_vcg
          next
            case o
            have ag: "∀x∈set (take (unat i) ?L). ρ'' x = ρ' x" using o(3) i(3) by auto
            have eq: "(cupd f (λxs. xs[unat i := ρ'' (?L ! unat i)]) ?c)⦇ar := gc_mark S0 (insert (?L ! unat i) R') ρ'' ?own⦈
                      = ?ci ρ'' (insert (?L ! unat i) R') (Suc (unat i))"
              using reloc_list_step[OF lt ag] by (simp add: comp_def)
            have tk: "insert (?L ! unat i) R' = R ∪ set (take (Suc (unat i)) ?L)"
              using i(3) lt by (auto simp: take_Suc_conv_app_nth)
            have "I (i + 1) t" unfolding I_def i1
              using o(2)[unfolded eq] tk lt o(3) i(3,4) gs0 dk
              by (intro exI[of _ "insert (?L ! unat i) R'"] exI[of _ ρ''] exI[of _ T'']) auto
            moreover have "IS_VALID(MsSolver_C) t p" using o(2) by (auto simp: gst_def intro: solver_rep_valid)
            ultimately show ?thesis using o(1) M
              apply simp
              by runs_to_vcg
          qed
        qed
        done
    qed
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where i: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ set (take (unat i) ?L)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat i))" using i(1) by (simp add: gst_def)
      have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p f))) = length ?L"
        using cref.rep_len[OF solver_rep_cvec[OF rep, of f]] by simp
      have e: "unat i = length ?L" using P(2) sz i(2) by (auto simp: word_less_nat_alt)
      have tk: "take (unat i) ?L = ?L" "drop (unat i) ?L = []" using e by simp_all
      show ?thesis using i tk by (simp, blast)
    qed
    subgoal using I0 by simp
    subgoal by simp
    subgoal using I0 by simp
    done
qed

end
