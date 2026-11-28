(* ms_heap_build (c/minisat_heap.c): two address-taken MsIntVec locals,
   two copies, the index reset and placement loops, two moves onto the heap's
   field vectors, the percolate-down loop and the failure cleanup.

   Main result: ms_heap_build'_spec.  For heap_rep s h (HS, IX), a key vector
   int.rep s ns ws disjoint from the heap, heap_cmp_ok s h n and |IX| <= n:
   - less = NULL: r = 0 and t = s;
   - otherwise (build_ok) the comparator fields and heap_cmp_ok are kept and
     either r = 1, the keys map sint ws are distinct and in [0, |IX|) (bok),
     heap_rep t h (HS', IX') with mset HS' = mset (map sint ws) and
     |IX'| = |IX|, and the changes lie in heap_fp s h plus a region of stack
     bytes and bytes untyped in s (sfresh); or r = 0, the heap representation,
     footprint and fields are unchanged, and the changes lie in such a region.
   Deviations from the suggested statement, following the C code:
   - keys are bounded by |IX| (new_indices.size), not by n (|IX| <= n);
   - r = 1 implies bok, but not conversely: either copy may fail to allocate;
   - ns must not overlap the heap's footprint (no ns = &heap->heap);
   - the frame is sfresh (stack-aware), because the locals live on the stack;
     the vector corollary needs struct and element sizes above one byte.
   The heap order is not claimed (Stage A, as in Heap.thy). *)
theory Heap_Build
  imports Heap_Ops2 Arena_Rep
begin

section ‹Address-taken ‹MsIntVec› locals›

text ‹The generic stack-frame facts of ‹Arena.thy› (section "Address-taken
  locals"), restated here for ‹MsIntVec_C› locals so that this theory need
  not import ‹Arena›.›

lemma hb_stack_alloc_facts:
  fixes p :: "'a::mem_type ptr"
  assumes al: "(p, d') ∈ stack_allocs 1 S TYPE('a) d"
  shows "typing_frame (ptr_span p) d d'" "ptr_span p ⊆ stack_free d" "root_ptr_valid d' p"
        "∀x ∈ ptr_span p. stack_byte_typing x = d x"
proof -
  from al have sf: "{ptr_val p ..+ 1 * size_of TYPE('a)} ⊆ stack_free d" and rv: "root_ptr_valid d' (p +⇩p int 0)"
    and dd: "d' = fold (λi. ptr_force_type (p +⇩p int i)) [0..<1] d"
    by (auto elim!: stack_allocs_cases)
  have d'eq: "d' = ptr_force_type p d" using dd by simp
  show sp: "ptr_span p ⊆ stack_free d" using sf by simp
  show rvp: "root_ptr_valid d' p" using rv by simp
  have inv: "stack_releases 1 p d' = d" by (rule stack_releases_stack_allocs_inverse[OF al])
  show "∀x ∈ ptr_span p. stack_byte_typing x = d x"
  proof
    fix x assume "x ∈ ptr_span p"
    then show "stack_byte_typing x = d x" using fun_cong[OF inv, of x] by (simp add: stack_releases_def)
  qed
  show "typing_frame (ptr_span p) d d'"
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ ptr_span p" then show "d' x = d x" by (simp add: d'eq ptr_force_type_split)
  next
    fix r a
    assume v: "valid_root_footprint d a r ∨ valid_root_footprint d' a r"
       and c: "∃x ∈ {a ..+ size_td r}. d' x ≠ d x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "d' x ≠ d x" by blast
    have xp: "x ∈ ptr_span p" using x(2) by (auto simp: d'eq ptr_force_type_split split: if_splits)
    from v show "{a ..+ size_td r} ⊆ ptr_span p"
    proof
      assume v1: "valid_root_footprint d a r"
      have sb: "valid_root_footprint d x (typ_uinfo_t TYPE(stack_byte))"
        using sp xp by (auto simp: stack_free_def root_ptr_valid_def)
      have "x ∈ {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}" by (rule intvl_self) (simp add: size_of_tag[symmetric])
      then have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}" using x(1) by (auto simp: disjnt_def)
      then have "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)" using valid_root_footprint_disjnt_or_eq[OF v1 sb] by blast
      moreover have "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
      ultimately show ?thesis using xp by (simp add: intvl_def)
    next
      assume v2: "valid_root_footprint d' a r"
      have pr: "valid_root_footprint d' (ptr_val p) (typ_uinfo_t TYPE('a))" using rvp by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE('a))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE('a)" using valid_root_footprint_disjnt_or_eq[OF v2 pr] by blast
      then show ?thesis by (simp add: size_of_tag)
    qed
  qed
qed

lemma hb_stack_release_typing_frame:
  fixes p :: "'a::mem_type ptr"
  assumes inv: "∀x ∈ ptr_span p. stack_byte_typing x = d x" and sf: "ptr_span p ⊆ stack_free d"
  assumes tf: "typing_frame A d e" and sub: "ptr_span p ⊆ A"
  shows "typing_frame A d (stack_releases 1 p e)"
proof -
  let ?f = "stack_releases 1 p e"
  have fx: "⋀x. ?f x = (if x ∈ ptr_span p then d x else e x)"
    using inv by (simp add: stack_releases_def override_on_def)
  show ?thesis
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ A" then show "?f x = d x" using fx tf sub by (auto simp: typing_frame_def)
  next
    fix r a
    assume v: "valid_root_footprint d a r ∨ valid_root_footprint ?f a r"
       and c: "∃x ∈ {a ..+ size_td r}. ?f x ≠ d x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "?f x ≠ d x" by blast
    have xn: "x ∉ ptr_span p" and ex: "e x ≠ d x" using x(2) fx by (auto split: if_splits)
    from v show "{a ..+ size_td r} ⊆ A"
    proof
      assume "valid_root_footprint d a r"
      then show ?thesis using tf x(1) ex by (auto simp: typing_frame_def)
    next
      assume v2: "valid_root_footprint ?f a r"
      show ?thesis
      proof (cases "{a ..+ size_td r} ∩ ptr_span p = {}")
        case True
        have "∀y∈{a ..+ size_td r}. e y = ?f y" using True fx by auto
        then have "valid_root_footprint e a r" by (rule valid_root_footprint_cong[OF v2])
        then show ?thesis using tf x(1) ex by (auto simp: typing_frame_def)
      next
        case False
        then obtain y where y: "y ∈ {a ..+ size_td r}" "y ∈ ptr_span p" by blast
        have sb: "valid_root_footprint d y (typ_uinfo_t TYPE(stack_byte))"
          using sf y(2) by (auto simp: stack_free_def root_ptr_valid_def)
        have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
        have "valid_root_footprint ?f y (typ_uinfo_t TYPE(stack_byte))"
          using valid_root_footprint_cong[OF sb, of ?f] fx y(2) sz1 by (simp add: intvl_def)
        moreover have "¬ disjnt {a ..+ size_td r} {y ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
          using y(1) sz1 by (auto simp: disjnt_def intvl_def)
        ultimately have "a = y ∧ r = typ_uinfo_t TYPE(stack_byte)" using valid_root_footprint_disjnt_or_eq[OF v2] by blast
        then have "{a ..+ size_td r} ⊆ ptr_span p" using y(2) sz1 by (simp add: intvl_def)
        then show ?thesis using sub by blast
      qed
    qed
  qed
qed

lemma hb_root_ptr_valid_cong:
  fixes p :: "'a::mem_type ptr"
  assumes "root_ptr_valid d p" "∀x∈ptr_span p. d' x = d x"
  shows "root_ptr_valid d' p"
proof -
  have "valid_root_footprint d (ptr_val p) (typ_uinfo_t TYPE('a))" "c_guard p"
    using assms(1) by (simp_all add: root_ptr_valid_def)
  moreover have "∀x ∈ {ptr_val p ..+ size_td (typ_uinfo_t TYPE('a))}. d' x = d x"
    using assms(2) by (simp add: size_of_tag)
  ultimately show ?thesis using valid_root_footprint_cong by (simp add: root_ptr_valid_def)
qed

lemma hb_stack_free_cong:
  assumes "d' x = d x"
  shows "(x ∈ stack_free d') = (x ∈ stack_free d)"
proof -
  have sp: "ptr_span (PTR(stack_byte) x) = {x}" by (simp add: intvl_def)
  show ?thesis using hb_root_ptr_valid_cong[of d "PTR(stack_byte) x" d'] hb_root_ptr_valid_cong[of d' "PTR(stack_byte) x" d] assms sp
    by (auto simp: stack_free_def)
qed

lemma ivec_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsIntVec_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsIntVec_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsIntVec_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = hb_stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" using f(1) by (simp add: lframe_def heaps_agree_def)
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsIntVec_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    by (rule lframe_heap_MsIntVec_C_upd0) simp
  ultimately have "lframe (ptr_span p) s (heap_MsIntVec_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_MsIntVec_C.stack_ptr_acquire_def)
qed

lemma ivec_stack_release:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsIntVec_C) (heap_typing s)"
  assumes fr: "lframe A s u" and sub: "ptr_span p ⊆ A"
  shows "lframe A s (heap_MsIntVec_C.stack_ptr_release 1 p u)"
proof -
  note f = hb_stack_alloc_facts[OF al]
  let ?u' = "heap_MsIntVec_C_update (λh. h(p := ZERO(MsIntVec_C))) u"
  have f0: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsIntVec_C_upd0) simp
  have f1: "lframe A s ?u'" using lframe_trans[OF fr f0] sub by (auto elim: lframe_mono)
  have tf: "typing_frame A (heap_typing s) (stack_releases 1 p (heap_typing ?u'))"
    by (rule hb_stack_release_typing_frame[OF f(4) f(2) lframe_typing[OF f1] sub])
  have "heap_MsIntVec_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈"
    by (simp add: heap_MsIntVec_C.stack_ptr_release_def)
  moreover have "lframe A s (?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈)"
    using f1 tf by (simp add: lframe_def heaps_agree_def)
  ultimately show ?thesis by simp
qed



section ‹Vector operations keep the typing outside the vector's block›

text ‹The specifications of ‹Vectors.thy› frame the vector's struct, but say
  nothing about its typing.  The stack locals must stay root objects until
  they are released, so partial-correctness lemmas show that reallocation and
  freeing change the typing only inside the vector's old and new blocks; they
  are fused with the total specifications.›

definition tyeq :: "addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "tyeq X s t ≡ ∀x∈X. heap_typing t x = heap_typing s x"

lemma tyeq_refl[simp]: "tyeq X s s"
  by (simp add: tyeq_def)

lemma tyeq_trans: "tyeq X s t ⟹ tyeq X t u ⟹ tyeq X s u"
  by (simp add: tyeq_def)

lemma tyeq_lframe: "lframe A s t ⟹ X ∩ A = {} ⟹ tyeq X s t"
  using lframe_typing_out by (fastforce simp: tyeq_def)

lemma ty_realloc:
  assumes rep: "int.rep s v xs" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ int.blk s v = {}"
      and post: "int.realloc_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) n s q t" and q: "q ≠ NULL" and n: "0 < n"
  shows "tyeq X s t"
proof -
  let ?p = "MsIntVec_C.data_C (heap_MsIntVec_C s v)"
  let ?NB = "{ptr_val q ..+ n * size_of TYPE(32 signed word)}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (icap s v) * size_of TYPE(32 signed word)"
    by (rule int.rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = int.blk s v" by (simp add: osz int.blk_def)
  have P: "lframe (int.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
          "∀x ∈ ?NB. x ∈ int.blk s v ∨ ¬ fst (heap_typing s x)"
    using post q unfolding int.realloc_post_def Let_def ob by blast+
  have qin: "ptr_val q ∈ ?NB" using n by (auto simp: intvl_def intro!: exI[of _ 0])
  have pin: "?p ≠ NULL ⟹ ptr_val ?p ∈ int.blk s v" by (rule int.rep_data_in_blk[OF rep])
  have "X ∩ (int.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) = {}"
  proof -
    { fix x assume x: "x ∈ X"
      have "x ∉ int.blk s v" using x dj by blast
      moreover have "x ∉ ?NB" using x X P(2) ‹x ∉ int.blk s v› by blast
      moreover have "x ≠ ptr_val q" using qin ‹x ∉ ?NB› by blast
      moreover have "?p ≠ NULL ⟹ x ≠ ptr_val ?p" using pin ‹x ∉ int.blk s v› by blast
      ultimately have "x ∉ int.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}" by auto }
    then show ?thesis by blast
  qed
  then show ?thesis by (rule tyeq_lframe[OF P(1)])
qed

lemma ms_vec_reserve'_ty:
  assumes rep: "int.rep s v xs" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  supply realloc_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def; fail)?›)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p
    by (rule ty_realloc[OF rep X dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "tyeq X s t"
      apply (rule ty_realloc[OF rep X dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: tyeq_def)
  qed
  done

lemma ms_vec_reserve'_ty_vcg:
  "int.rep s v xs ⟹ ∀x∈X. fst (heap_typing s x) ⟹ X ∩ int.blk s v = {} ⟹
   (⋀r t. tyeq X s t ⟹ Q r t) ⟹ ms_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_ty]) auto

lemma ms_vec_copy'_ty:
  assumes rd: "int.rep s dst ys" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ int.blk s dst = {}"
  shows "ms_vec_copy' src dst ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_vec_copy'_def
  supply ms_vec_reserve'_ty_vcg[OF rd X dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def; fail)?›)
  apply (rule runs_to_partial_whileLoop[where I="λ_ u. tyeq X s u"])
     apply (simp_all add: tyeq_def)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: tyeq_def)?›)
  done

lemma ms_vec_clear'_ty:
  assumes rep: "int.rep s v xs" and dj: "X ∩ int.blk s v = {}"
  shows "ms_vec_clear' v d ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_vec_clear'_def fold_ints_L
  supply free_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def; fail)?›)
  subgoal by (rule int.rep_free_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p for t
  proof -
    let ?p = "MsIntVec_C.data_C (heap_MsIntVec_C s v)"
    have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = int.blk s v"
      by (simp add: int.rep_old_size[OF rep] int.blk_def)
    have fr: "lframe (int.blk s v ∪ (if ?p = NULL then {} else {ptr_val ?p}))
                (heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. 0) (h v))) s) t"
      using p(3) ob unfolding int.free_post_def Let_def by simp
    have "X ∩ (int.blk s v ∪ (if ?p = NULL then {} else {ptr_val ?p})) = {}"
      using dj int.rep_data_in_blk[OF rep] by auto
    then have "tyeq X (heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. 0) (h v))) s) t"
      by (rule tyeq_lframe[OF fr])
    then show ?thesis by (simp add: tyeq_def)
  qed
  done

lemma ms_vec_clear'_ty_vcg:
  "int.rep s v xs ⟹ X ∩ int.blk s v = {} ⟹ (⋀r t. tyeq X s t ⟹ Q r t) ⟹ ms_vec_clear' v d ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_ty]) auto

lemma ms_vec_move'_ty:
  assumes rd: "int.rep s dst ys" and dj: "X ∩ int.blk s dst = {}"
  shows "ms_vec_move' src dst ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_vec_move'_def ms_vec_init'_def
  supply ms_vec_clear'_ty_vcg[OF rd dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def)?›)
  done



lemma ms_vec_init'_typ: "ms_vec_init' v ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_vec_init'_def by runs_to_vcg

lemma ms_vec_init'_spec_ty:
  "IS_VALID(MsIntVec_C) s v ⟹
   ms_vec_init' v ∙ s ⦃λr t. heap_typing t = heap_typing s ∧ int.rep t v [] ∧ int.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_init'_typ ms_vec_init'_spec])

lemma ms_vec_copy'_spec_ty:
  assumes rs: "int.rep s src xs" and rd: "int.rep s dst ys"
      and dis: "src ≠ dst ⟹ int.fp s src ∩ int.fp s dst = {}"
      and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ int.blk s dst = {}"
  shows "ms_vec_copy' src dst ∙ s ⦃λr t. tyeq X s t ∧
     (if src = dst then r = Result 1 ∧ t = s
      else (r = Result 1 ∧ int.rep t dst xs ∧ int.rep t src xs ∧ int.fp t src = int.fp s src ∧
             lframe (int.fp s dst ∪ int.blk t dst) s t ∧ fresh_in s (int.fp s dst) (int.blk t dst)) ∨
           (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_copy'_ty[OF rd X dj] ms_vec_copy'_spec[OF rs rd dis]])

lemma ms_vec_clear'_spec_ty:
  assumes rep: "int.rep s v xs" and dj: "X ∩ int.blk s v = {}"
  shows "ms_vec_clear' v d ∙ s ⦃λr t. tyeq X s t ∧
     (if d = 0 then int.rep t v [] ∧ int.blk t v = int.blk s v ∧ lframe (ptr_span v) s t
      else int.rep t v [] ∧ int.blk t v = {} ∧ lframe (int.fp s v) s t ∧
           (∀x ∈ int.blk s v. ¬ fst (heap_typing t x)) ∧
           (MsIntVec_C.data_C (heap_MsIntVec_C s v) ≠ NULL ⟶
              ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v))) = None))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_clear'_ty[OF rep dj] ms_vec_clear'_spec[OF rep]])

lemma ms_vec_move'_spec_ded_ty:
  assumes rs: "int.rep s src xs" and rd: "int.rep s dst ys"
      and dis: "src ≠ dst ⟹ int.fp s src ∩ int.fp s dst = {}" and dj: "ptr_span h ∩ int.blk s dst = {}"
      and djx: "X ∩ int.blk s dst = {}"
  shows "ms_vec_move' src dst ∙ s ⦃λr t. tyeq X s t ∧ ded_eq h s t ∧
     (if src = dst then t = s
      else int.rep t dst xs ∧ int.rep t src [] ∧ int.blk t src = {} ∧ int.blk t dst = int.blk s src ∧
           lframe (int.fp s src ∪ int.fp s dst) s t ∧
           (∀x ∈ int.blk s dst. ¬ fst (heap_typing t x)) ∧
           (idata s dst ≠ NULL ⟶ ghost'state_'' t (ptr_val (idata s dst)) = None))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_move'_ty[OF rd djx] ms_vec_move'_spec_ded[OF rs rd dis dj]])


section ‹Frames relative to the caller's state›

lemma hb_sfresh_step:
  assumes "lframe (F ∪ B) s t" "sfresh s F B" "fresh_in t (F ∪ B) B'"
  shows "sfresh s F (B ∪ B')"
  using assms lframe_typing_out[OF assms(1)] by (fastforce simp: sfresh_def fresh_in_def)

lemma heap_rep_typed: "heap_rep s h X ⟹ ∀x∈heap_fp s h. fst (heap_typing s x)"
  using hraw_typed by (auto simp: heap_rep_def)

lemma heap_rep_stack_disj:
  assumes hr: "heap_rep s h X"
  shows "heap_fp s h ∩ stack_free (heap_typing s) = {}"
proof -
  have r: "hraw s h (fst X) (snd X)" using hr by (simp add: heap_rep_def)
  have "ptr_span h ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj) (use r in ‹simp_all add: hraw_def›)
  moreover have "int.fp s (hh h) ∩ stack_free (heap_typing s) = {}"
    by (rule int.rep_stack_disj[of s "hh h" "wl (fst X)"]) (use r in ‹simp_all add: hraw_def›)
  moreover have "int.fp s (hi h) ∩ stack_free (heap_typing s) = {}"
    by (rule int.rep_stack_disj[of s "hi h" "wl (snd X)"]) (use r in ‹simp_all add: hraw_def›)
  ultimately show ?thesis by (auto simp: heap_fp_def int.fp_def)
qed

lemma heap_rep_frame_sfresh:
  assumes r: "heap_rep s h X" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
      and dis: "F ∩ heap_fp s h = {}"
  shows "heap_rep t h X ∧ heap_fp t h = heap_fp s h ∧ hfields t h = hfields s h ∧ B ∩ heap_fp t h = {}"
proof -
  have "(F ∪ B) ∩ heap_fp s h = {}"
    by (rule frame_sfresh_disj[OF fresh dis]) (use heap_rep_typed[OF r] heap_rep_stack_disj[OF r] in auto)
  then show ?thesis using heap_rep_frame[OF r fr] by auto
qed

text ‹‹heap_cmp_ok_frame› with stack bytes among the new region.›
lemma heap_cmp_ok_frame_sfresh:
  assumes c: "heap_cmp_ok s h n" and fr: "lframe (heap_fp s h ∪ B) s t" and fresh: "sfresh s (heap_fp s h) B"
  assumes hf: "hfields t h = hfields s h"
  assumes fp: "heap_fp t h ⊆ heap_fp s h ∪ B"
  shows "heap_cmp_ok t h n"
proof -
  obtain p acts where f: "hfields s h = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
      and v: "IS_VALID(MsSolver_C) s p" and rep: "real.rep s (sact p) acts" and n: "n ≤ length acts"
      and dis: "real.fp s (sact p) ∩ heap_fp s h = {}"
    using c by (auto simp: heap_cmp_ok_def var_order_ok_def)
  have A: "(heap_fp s h ∪ B) ∩ real.fp s (sact p) = {}"
    by (rule frame_sfresh_disj[OF fresh]) (use dis real.rep_typed[OF rep] real.rep_stack_disj[OF rep] in auto)
  note rf = real.rep_frame[OF rep fr A]
  have ne: "ptr_val (sact p) ∈ ptr_span (sact p)" by (rule ptr_span_self)
  have "¬ ptr_span p ⊆ heap_fp s h ∪ B"
    using A sact_span[of p] ne by (auto simp: real.fp_def)
  then have v': "IS_VALID(MsSolver_C) t p" using lframe_valid_notin[OF fr _ v] by blast
  have "real.fp t (sact p) ∩ heap_fp t h = {}" using rf A fp by auto
  then show ?thesis using rf v' n f hf by (auto simp: heap_cmp_ok_def var_order_ok_def)
qed

lemma heap_moved_refl: "heap_rep s h (HS, IX) ⟹ heap_moved s h HS IX s"
  unfolding heap_moved_def by (intro exI conjI) (assumption | rule refl lframe_refl lg_w32_self)+



section ‹State predicates of the body›

text ‹‹s› is the caller's state (before the two locals are allocated);
  ‹p1› is the local ‹new_heap›, ‹p2› the local ‹new_indices›.  Static
  hypotheses on ‹s›: the heap and the key vector ‹ns›, disjoint.›
definition bpre :: "lifted_globals ⇒ MsHeap_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ int list ⇒ int list ⇒ bool" where
  "bpre s h ns ws HS IX ≡ heap_rep s h (HS, IX) ∧ int.rep s ns ws ∧ int.fp s ns ∩ heap_fp s h = {}"

text ‹Before the moves: both locals represent ‹X1›, ‹X2›; heap and ‹ns›
  unchanged; every change since ‹s› lies in a region ‹B› of stack bytes and
  bytes untyped in ‹s›, which contains both locals' footprints.›
definition bw :: "lifted_globals ⇒ MsHeap_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ int list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ 32 word list ⇒ lifted_globals ⇒ bool" where
  "bw s h ns ws HS IX p1 p2 X1 X2 u ≡
     int.rep u p1 X1 ∧ int.rep u p2 X2 ∧ int.fp u p1 ∩ int.fp u p2 = {} ∧
     heap_rep u h (HS, IX) ∧ heap_fp u h = heap_fp s h ∧ hfields u h = hfields s h ∧
     int.rep u ns ws ∧ int.fp u ns = int.fp s ns ∧
     root_ptr_valid (heap_typing u) p1 ∧ root_ptr_valid (heap_typing u) p2 ∧
     (∃B. lframe B s u ∧ sfresh s {} B ∧ int.fp u p1 ∪ int.fp u p2 ⊆ B)"

definition bwe :: "lifted_globals ⇒ MsHeap_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ int list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "bwe s h ns ws HS IX p1 p2 u ≡ ∃X1 X2. bw s h ns ws HS IX p1 p2 X1 X2 u"

lemma bwe_intro: "bw s h ns ws HS IX p1 p2 X1 X2 u ⟹ bwe s h ns ws HS IX p1 p2 u"
  unfolding bwe_def by blast

lemma bw_swap: "bw s h ns ws HS IX p1 p2 X1 X2 u = bw s h ns ws HS IX p2 p1 X2 X1 u"
  unfolding bw_def by (auto simp: Un_commute Int_commute)

lemma bwe_swap: "bwe s h ns ws HS IX p1 p2 u = bwe s h ns ws HS IX p2 p1 u"
  unfolding bwe_def using bw_swap by blast

lemma bpre_disj:
  assumes pre: "bpre s h ns ws HS IX" and fresh: "sfresh s {} B"
  shows "B ∩ (heap_fp s h ∪ int.fp s ns) = {}"
proof -
  have hr: "heap_rep s h (HS, IX)" and rn: "int.rep s ns ws" using pre by (auto simp: bpre_def)
  have "({} ∪ B) ∩ (heap_fp s h ∪ int.fp s ns) = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use heap_rep_typed[OF hr] int.rep_typed[OF rn] heap_rep_stack_disj[OF hr] int.rep_stack_disj[OF rn] in auto)
  then show ?thesis by simp
qed

lemma bw_facts:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 X2 u"
  shows "(int.fp u p1 ∪ int.fp u p2) ∩ (heap_fp u h ∪ int.fp u ns) = {}"
        "int.rep u p1 X1" "int.rep u p2 X2" "int.fp u p1 ∩ int.fp u p2 = {}" "heap_rep u h (HS, IX)"
        "int.rep u ns ws" "IS_VALID(MsIntVec_C) u p1" "IS_VALID(MsIntVec_C) u p2"
        "∀x∈ptr_span p1 ∪ ptr_span p2. fst (heap_typing u x)"
proof -
  obtain B where B: "sfresh s {} B" "int.fp u p1 ∪ int.fp u p2 ⊆ B" using w by (auto simp: bw_def)
  show "(int.fp u p1 ∪ int.fp u p2) ∩ (heap_fp u h ∪ int.fp u ns) = {}"
    using bpre_disj[OF pre B(1)] B(2) w by (auto simp: bw_def)
  show "int.rep u p1 X1" "int.rep u p2 X2" "int.fp u p1 ∩ int.fp u p2 = {}" "heap_rep u h (HS, IX)" "int.rep u ns ws"
    using w by (simp_all add: bw_def)
  show "IS_VALID(MsIntVec_C) u p1" "IS_VALID(MsIntVec_C) u p2"
    using w by (auto simp: bw_def intro: core.root_ptr_valid_ptr_valid)
  have "root_ptr_valid (heap_typing u) p1" "root_ptr_valid (heap_typing u) p2" using w by (simp_all add: bw_def)
  then show "∀x∈ptr_span p1 ∪ ptr_span p2. fst (heap_typing u x)"
    using root_ptr_valid_typed[of "heap_typing u" p1] root_ptr_valid_typed[of "heap_typing u" p2] by blast
qed

text ‹Any operation on ‹p1› confined to its footprint and a fresh block.›
lemma bw_step1:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 X2 u"
      and r: "int.rep t p1 Y1" and fr: "lframe (int.fp u p1 ∪ N) u t" and fresh: "fresh_in u (int.fp u p1) N"
      and nb: "int.blk t p1 ⊆ int.fp u p1 ∪ N" and ty: "tyeq (ptr_span p1 ∪ ptr_span p2) u t"
  shows "bw s h ns ws HS IX p1 p2 Y1 X2 t"
proof -
  obtain B where B: "lframe B s u" "sfresh s {} B" "int.fp u p1 ∪ int.fp u p2 ⊆ B"
    using w unfolding bw_def by blast
  have r2: "int.rep u p2 X2" and d12: "int.fp u p1 ∩ int.fp u p2 = {}"
    and hr: "heap_rep u h (HS, IX)" and hfp: "heap_fp u h = heap_fp s h" and hf: "hfields u h = hfields s h"
    and rn: "int.rep u ns ws" and nfp: "int.fp u ns = int.fp s ns"
    and v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
    using w unfolding bw_def by blast+
  have D: "B ∩ (heap_fp s h ∪ int.fp s ns) = {}" by (rule bpre_disj[OF pre B(2)])
  have Dh: "int.fp u p1 ∩ heap_fp u h = {}" using D B(3) hfp by blast
  have Dn: "int.fp u p1 ∩ int.fp u ns = {}" using D B(3) nfp by blast
  note f2 = int.rep_frame_fresh[OF r2 fr fresh d12]
  note fh = heap_rep_frame_fresh[OF hr fr fresh Dh]
  note fn = int.rep_frame_fresh[OF rn fr fresh Dn]
  have L: "lframe (B ∪ N) s t" using lframe_trans[OF B(1) fr] B(3) by (auto elim: lframe_mono)
  have S: "sfresh s {} (B ∪ N)"
    by (rule hb_sfresh_step[of "{}" B s u]) (use B fresh in ‹auto simp: fresh_in_def›)
  have sub: "int.fp t p1 ∪ int.fp t p2 ⊆ B ∪ N" using nb f2 B(3) by (auto simp: int.fp_def)
  have d': "int.fp t p1 ∩ int.fp t p2 = {}" using nb f2 d12 by (auto simp: int.fp_def)
  have rv: "root_ptr_valid (heap_typing t) p1" "root_ptr_valid (heap_typing t) p2"
    using hb_root_ptr_valid_cong[OF v1] hb_root_ptr_valid_cong[OF v2] ty by (auto simp: tyeq_def)
  show ?thesis unfolding bw_def
    apply (intro conjI exI[of _ "B ∪ N"])
    using r f2 d' fh hfp hf fn nfp rv L S sub by simp_all
qed

lemma bw_step2:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 X2 u"
      and r: "int.rep t p2 Y2" and fr: "lframe (int.fp u p2 ∪ N) u t" and fresh: "fresh_in u (int.fp u p2) N"
      and nb: "int.blk t p2 ⊆ int.fp u p2 ∪ N" and ty: "tyeq (ptr_span p1 ∪ ptr_span p2) u t"
  shows "bw s h ns ws HS IX p1 p2 X1 Y2 t"
proof -
  have w': "bw s h ns ws HS IX p2 p1 X2 X1 u" using w unfolding bw_swap[of s h ns ws HS IX p1 p2 X1 X2 u] .
  have ty': "tyeq (ptr_span p2 ∪ ptr_span p1) u t" using ty by (simp add: Un_commute)
  show ?thesis unfolding bw_swap[of s h ns ws HS IX p1 p2 X1 Y2 t] by (rule bw_step1[OF pre w' r fr fresh nb ty'])
qed



section ‹Steps of the body before the moves›

text ‹After the two stack allocations, before the two ‹ms_vec_init› calls.›
definition b0 :: "lifted_globals ⇒ MsHeap_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ int list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "b0 s h ns ws HS IX p1 p2 u ≡
     heap_rep u h (HS, IX) ∧ heap_fp u h = heap_fp s h ∧ hfields u h = hfields s h ∧
     int.rep u ns ws ∧ int.fp u ns = int.fp s ns ∧
     root_ptr_valid (heap_typing u) p1 ∧ root_ptr_valid (heap_typing u) p2 ∧ ptr_span p1 ∩ ptr_span p2 = {} ∧
     lframe (ptr_span p1 ∪ ptr_span p2) s u ∧ sfresh s {} (ptr_span p1 ∪ ptr_span p2)"

lemma ms_vec_init'_vcg_ty:
  "IS_VALID(MsIntVec_C) s v ⟹
   (⋀t. heap_typing t = heap_typing s ⟹ int.rep t v [] ⟹ int.blk t v = {} ⟹ lframe (ptr_span v) s t ⟹ Q (Result ()) t) ⟹
   ms_vec_init' v ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_vec_init'_spec_ty]) auto

lemma b0_frame:
  assumes pre: "bpre s h ns ws HS IX" and b: "b0 s h ns ws HS IX p1 p2 u"
      and fr: "lframe (ptr_span p) u t" and ty: "heap_typing t = heap_typing u" and p: "p = p1 ∨ p = p2"
  shows "b0 s h ns ws HS IX p1 p2 t"
proof -
  have hr: "heap_rep u h (HS, IX)" and hfp: "heap_fp u h = heap_fp s h" and rn: "int.rep u ns ws"
      and nfp: "int.fp u ns = int.fp s ns" and S: "sfresh s {} (ptr_span p1 ∪ ptr_span p2)"
      and L: "lframe (ptr_span p1 ∪ ptr_span p2) s u"
    using b by (auto simp: b0_def)
  have D: "(ptr_span p1 ∪ ptr_span p2) ∩ (heap_fp s h ∪ int.fp s ns) = {}" by (rule bpre_disj[OF pre S])
  have sp: "ptr_span p ⊆ ptr_span p1 ∪ ptr_span p2" using p by auto
  note fh = heap_rep_frame[OF hr fr] and fn = int.rep_frame[OF rn fr]
  have "lframe (ptr_span p1 ∪ ptr_span p2) s t" using lframe_trans[OF L fr] sp by (simp add: Un_absorb2)
  then show ?thesis using b fh fn D sp hfp nfp ty unfolding b0_def by auto
qed

lemma init1_vcg:
  assumes pre: "bpre s h ns ws HS IX" and b: "b0 s h ns ws HS IX p1 p2 u"
      and Q: "⋀t. b0 s h ns ws HS IX p1 p2 t ⟹ int.rep t p1 [] ⟹ int.blk t p1 = {} ⟹ Q (Result ()) t"
  shows "ms_vec_init' p1 ∙ u ⦃Q⦄"
proof (rule ms_vec_init'_vcg_ty)
  show "IS_VALID(MsIntVec_C) u p1" using b by (auto simp: b0_def intro: core.root_ptr_valid_ptr_valid)
  fix t assume "heap_typing t = heap_typing u" "int.rep t p1 []" "int.blk t p1 = {}" "lframe (ptr_span p1) u t"
  then show "Q (Result ()) t" using Q b0_frame[OF pre b] by blast
qed

lemma init2_vcg:
  assumes pre: "bpre s h ns ws HS IX" and b: "b0 s h ns ws HS IX p1 p2 u"
      and r1: "int.rep u p1 []" and b1: "int.blk u p1 = {}"
      and Q: "⋀t. bw s h ns ws HS IX p1 p2 [] [] t ⟹ Q (Result ()) t"
  shows "ms_vec_init' p2 ∙ u ⦃Q⦄"
proof (rule ms_vec_init'_vcg_ty)
  show "IS_VALID(MsIntVec_C) u p2" using b by (auto simp: b0_def intro: core.root_ptr_valid_ptr_valid)
  fix t assume t: "heap_typing t = heap_typing u" "int.rep t p2 []" "int.blk t p2 = {}" "lframe (ptr_span p2) u t"
  have bt: "b0 s h ns ws HS IX p1 p2 t" by (rule b0_frame[OF pre b t(4) t(1)]) simp
  have d: "ptr_span p1 ∩ ptr_span p2 = {}" using b by (simp add: b0_def)
  have r1': "int.rep t p1 [] ∧ int.blk t p1 = {}"
    using int.rep_frame[OF r1 t(4)] d b1 by (auto simp: int.fp_def)
  have "bw s h ns ws HS IX p1 p2 [] [] t"
    unfolding bw_def
    apply (intro conjI exI[of _ "ptr_span p1 ∪ ptr_span p2"])
    using bt r1' t d by (auto simp: b0_def int.fp_def)
  then show "Q (Result ()) t" by (rule Q)
qed

lemma copy1_vcg:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 X2 u"
      and ok: "⋀t. bw s h ns ws HS IX p1 p2 ws X2 t ⟹ Q (Result 1) t" and fl: "Q (Result 0) u"
  shows "ms_vec_copy' ns p1 ∙ u ⦃Q⦄"
proof -
  note f = bw_facts[OF pre w]
  have dis: "int.fp u ns ∩ int.fp u p1 = {}" using f(1) by blast
  have ne: "ns ≠ p1" using dis ptr_span_disj_neq[of ns p1] by (auto simp: int.fp_def)
  have dj: "(ptr_span p1 ∪ ptr_span p2) ∩ int.blk u p1 = {}"
    using int.rep_disj[OF f(2)] f(4) by (auto simp: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_copy'_spec_ty[OF f(6) f(2) _ f(9) dj]])
     apply (rule dis)
    subgoal for r t
      using ne fl ok bw_step1[OF pre w, of t ws "int.blk t p1"] by (auto simp: int.fp_def)
    done
qed

lemma copy2_vcg:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 X2 u"
      and ok: "⋀t. bw s h ns ws HS IX p1 p2 X1 (wl IX) t ⟹ Q (Result 1) t" and fl: "Q (Result 0) u"
  shows "ms_vec_copy' (hi h) p2 ∙ u ⦃Q⦄"
proof -
  note f = bw_facts[OF pre w]
  have raw: "hraw u h HS IX" using f(5) by (simp add: heap_rep_pair)
  have ri: "int.rep u (hi h) (wl IX)" using raw by (simp add: hraw_def)
  have dis: "int.fp u (hi h) ∩ int.fp u p2 = {}" using f(1) hraw_fp(2)[OF raw] by blast
  have ne: "hi h ≠ p2" using dis ptr_span_disj_neq[of "hi h" p2] by (auto simp: int.fp_def)
  have dj: "(ptr_span p1 ∪ ptr_span p2) ∩ int.blk u p2 = {}"
    using int.rep_disj[OF f(3)] f(4) by (auto simp: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_copy'_spec_ty[OF ri f(3) _ f(9) dj]])
     apply (rule dis)
    subgoal for r t
      using ne fl ok bw_step2[OF pre w, of t "wl IX" "int.blk t p2"] by (auto simp: int.fp_def)
    done
qed

lemma clear1_vcg:
  assumes pre: "bpre s h ns ws HS IX" and w: "bwe s h ns ws HS IX p1 p2 u"
      and Q: "⋀t. bwe s h ns ws HS IX p1 p2 t ⟹ Q (Result ()) t"
  shows "ms_vec_clear' p1 1 ∙ u ⦃Q⦄"
proof -
  obtain X1 X2 where w': "bw s h ns ws HS IX p1 p2 X1 X2 u" using w by (auto simp: bwe_def)
  note f = bw_facts[OF pre w']
  have dj: "(ptr_span p1 ∪ ptr_span p2) ∩ int.blk u p1 = {}"
    using int.rep_disj[OF f(2)] f(4) by (auto simp: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_clear'_spec_ty[OF f(2) dj]])
    apply (simp only: simp_thms one_neq_zero if_False)
    apply (elim conjE)
    subgoal premises c for r t
    proof -
      have rr: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
      have "bw s h ns ws HS IX p1 p2 [] X2 t"
        by (rule bw_step1[OF pre w' c(2) _ _ _ c(1), of "{}"]) (use c in ‹simp_all add: fresh_in_def›)
      then show ?thesis unfolding rr by (rule Q[OF bwe_intro])
    qed
    done
qed

lemma clear2_vcg:
  assumes pre: "bpre s h ns ws HS IX" and w: "bwe s h ns ws HS IX p1 p2 u"
      and Q: "⋀t. bwe s h ns ws HS IX p1 p2 t ⟹ Q (Result ()) t"
  shows "ms_vec_clear' p2 1 ∙ u ⦃Q⦄"
proof -
  obtain X1 X2 where w': "bw s h ns ws HS IX p1 p2 X1 X2 u" using w by (auto simp: bwe_def)
  note f = bw_facts[OF pre w']
  have dj: "(ptr_span p1 ∪ ptr_span p2) ∩ int.blk u p2 = {}"
    using int.rep_disj[OF f(3)] f(4) by (auto simp: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_clear'_spec_ty[OF f(3) dj]])
    apply (simp only: simp_thms one_neq_zero if_False)
    apply (elim conjE)
    subgoal premises c for r t
    proof -
      have rr: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
      have "bw s h ns ws HS IX p1 p2 X1 [] t"
        by (rule bw_step2[OF pre w' c(2) _ _ _ c(1), of "{}"]) (use c in ‹simp_all add: fresh_in_def›)
      then show ?thesis unfolding rr by (rule Q[OF bwe_intro])
    qed
    done
qed



section ‹Loop 1: reset the copied indices›

lemma int_set_cell:
  fixes y :: "32 word"
  assumes rep: "int.rep s v xs" and k: "k < length xs"
  defines "t ≡ heap_w32_update (λa. a(icell (idata s v) k := y)) s"
  shows "int.rep t v (xs[k := y]) ∧ int.blk t v = int.blk s v ∧ lframe (int.blk s v) s t ∧ heap_typing t = heap_typing s"
proof -
  have c: "k < unat (icap s v)" using int.rep_cap[OF rep] k by simp
  have fr: "lframe (int.blk s v) s t"
    unfolding t_def by (rule lframe_heap_w32_upd[where v="icell (idata s v) k"]) (use int.rep_cell_span[OF c] in ‹auto simp: fun_upd_apply›)
  have r1: "int.rep t v (xs[k := y]) ∧ int.blk t v = int.blk s v"
    by (rule int.rep_set_cell[OF rep, THEN conjunct1, THEN conjI])
       (use k int.cell_cc_neq[OF rep, of _ k] int.rep_cap[OF rep] in ‹auto simp: t_def fun_upd_apply int.blk_def›)
  show ?thesis using r1 fr by (simp add: t_def)
qed

definition l1_inv where
  "l1_inv s h ns ws HS IX p1 p2 X1 j v ≡
     unat j ≤ length HS ∧ bw s h ns ws HS IX p1 p2 X1 (wl (clr HS IX (unat j))) v"

lemma loop1:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 (wl IX) u"
  shows "(whileLoop (λi s. i < MsIntVec_C.size_C (heap_C (heap_MsHeap_C s h)))
           (λi. do {
                 guard (λs. IS_VALID(MsIntVec_C) s p2);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i)));
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p
                           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i))))));
                 modify (λs. heap_w32_update
                        (λa. a(PTR_COERCE(32 signed word → 32 word)
                                (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p
                                 sint (a (PTR_COERCE(32 signed word → 32 word)
                                     (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i)))) := - 1)) s);
                 return (i + 1)
               }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ u
         ⦃λr v. ∃j. r = Result j ∧ bw s h ns ws HS IX p1 p2 X1 (wl (replicate (length IX) (-1))) v⦄"
proof (rule runs_to_whileLoop_res'[where I="l1_inv s h ns ws HS IX p1 p2 X1" and R="measure (λ(j, s). length HS - unat j)"])
  have ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using pre by (auto simp: bpre_def heap_rep_pair)
  show "wf (measure (λ(j, s). length HS - unat j))" by simp
  show "l1_inv s h ns ws HS IX p1 p2 X1 0 u" using w by (simp add: l1_inv_def clr_0)
  fix j :: "64 word" and v
  assume inv: "l1_inv s h ns ws HS IX p1 p2 X1 j v"
  have jl: "unat j ≤ length HS" and wv: "bw s h ns ws HS IX p1 p2 X1 (wl (clr HS IX (unat j))) v"
    using inv by (auto simp: l1_inv_def)
  note f = bw_facts[OF pre wv]
  have raw: "hraw v h HS IX" using f(5) by (simp add: heap_rep_pair)
  have len: "unat (isize v (hh h)) = length HS" using raw int.rep_len[of v "hh h" "wl HS"] by (simp add: hraw_def)
  have lc: "length (clr HS IX (unat j)) = length IX" by (simp add: clr_def)
  { assume "¬ j < MsIntVec_C.size_C (heap_C (heap_MsHeap_C v h))"
    then have "unat j = length HS" using len jl by (simp add: word_less_nat_alt)
    then show "∃j'. Result j = Result j' ∧ bw s h ns ws HS IX p1 p2 X1 (wl (replicate (length IX) (-1))) v"
      using wv clr_all[OF ok] by simp }
  assume c: "j < MsIntVec_C.size_C (heap_C (heap_MsHeap_C v h))"
  have jl': "unat j < length HS" using c len by (simp add: word_less_nat_alt)
  have km: "HS ! unat j ∈ set HS" using jl' by simp
  have kb: "0 ≤ HS ! unat j" "nat (HS ! unat j) < length IX" using ok km by (auto simp: heap_keys_ok_def)
  have cj: "IS_VALID(32 word) v (PTR_COERCE(32 signed word → 32 word) (idata v (hh h) +⇩p uint j))"
    using hraw_heap_cell[OF raw, of "uint j"] jl' by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have hv: "heap_w32 v (PTR_COERCE(32 signed word → 32 word) (idata v (hh h) +⇩p uint j)) = word_of_int (HS ! unat j)"
    using hraw_heap_w[OF raw, of "uint j"] jl' by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have rg: "- (2^31) ≤ HS ! unat j ∧ HS ! unat j < 2^31" using heap_keys_range[OF ok lb] km by blast
  have e: "HS ! unat j = int (nat (HS ! unat j))" using kb by simp
  have kc: "nat (HS ! unat j) < length (wl (clr HS IX (unat j)))" using kb lc by simp
  have ci: "IS_VALID(32 word) v (PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p HS ! unat j))"
    using int.rep_cell_valid[OF f(3), of "nat (HS ! unat j)"] int.rep_cap[OF f(3)] kc by (subst e) simp
  define v1 where "v1 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p HS ! unat j) := word_of_int (-1))) v"
  have v1': "v1 = heap_w32_update (λa. a(icell (idata v p2) (nat (HS ! unat j)) := word_of_int (-1))) v"
    using kb(1) by (simp add: v1_def)
  note sc = int_set_cell[OF f(3) kc, of "word_of_int (-1)", folded v1']
  have cl: "(wl (clr HS IX (unat j)))[nat (HS ! unat j) := word_of_int (-1)] = wl (clr HS IX (Suc (unat j)))"
    using clr_step[OF jl' kb] by (simp add: map_update)
  have w1: "bw s h ns ws HS IX p1 p2 X1 (wl (clr HS IX (Suc (unat j)))) v1"
    by (rule bw_step2[OF pre wv, of v1 _ "{}"]) (use sc cl in ‹auto simp: fresh_in_def tyeq_def int.fp_def elim: lframe_mono›)
  have j1: "unat (j + 1) = Suc (unat j)"
    using jl' ok by (intro unat_plus1_small) (auto simp: heap_keys_ok_def ms_int_max_def)
  have inv': "l1_inv s h ns ws HS IX p1 p2 X1 (j + 1) v1" using w1 j1 jl' by (simp add: l1_inv_def)
  have eq: "heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p
                 sint (a (PTR_COERCE(32 signed word → 32 word) (idata v (hh h) +⇩p uint j)))) := - 1)) v = v1"
    using hv rg by (simp add: v1_def sint_wi)
  show "(do {
                 guard (λs. IS_VALID(MsIntVec_C) s p2);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint j)));
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p
                           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint j))))));
                 modify (λs. heap_w32_update
                        (λa. a(PTR_COERCE(32 signed word → 32 word)
                                (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p
                                 sint (a (PTR_COERCE(32 signed word → 32 word)
                                     (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint j)))) := - 1)) s);
                 return (j + 1)
               }) ∙ v ⦃λr t. ∀b. r = Result b ⟶ l1_inv s h ns ws HS IX p1 p2 X1 b t ∧
                        ((b, t), (j, v)) ∈ measure (λ(j, s). length HS - unat j)⦄"
    apply runs_to_vcg
    subgoal by (rule f(8))
    subgoal using cj by simp
    subgoal using ci hv rg by (simp add: sint_wi)
    subgoal using inv' eq by simp
    subgoal using j1 jl' by simp
    done
qed

lemma loop1_vcg:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 X1 (wl IX) u"
      and Q: "⋀j v. bw s h ns ws HS IX p1 p2 X1 (wl (replicate (length IX) (-1))) v ⟹ Q (Result j) v"
  shows "(whileLoop (λi s. i < MsIntVec_C.size_C (heap_C (heap_MsHeap_C s h)))
           (λi. do {
                 guard (λs. IS_VALID(MsIntVec_C) s p2);
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i)));
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p
                           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i))))));
                 modify (λs. heap_w32_update
                        (λa. a(PTR_COERCE(32 signed word → 32 word)
                                (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p
                                 sint (a (PTR_COERCE(32 signed word → 32 word)
                                     (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i)))) := - 1)) s);
                 return (i + 1)
               }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ u ⦃Q⦄"
  by (rule runs_to_weaken[OF loop1[OF pre w]]) (auto intro: Q)



section ‹Loop 2: place the keys›

definition bok :: "32 word list ⇒ int list ⇒ bool" where
  "bok ws IX ≡ distinct (map sint ws) ∧ (∀k∈set (map sint ws). 0 ≤ k ∧ k < int (length IX))"

definition bl2 :: "lifted_globals ⇒ MsHeap_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ int list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "bl2 s h ns ws HS IX p1 p2 v ≡ ∃J. bw s h ns ws HS IX p1 p2 ws (wl J) v ∧
     heap_keys_ok (map sint ws) J ∧ length J = length IX"

definition l2_inv where
  "l2_inv s h ns ws HS IX p1 p2 i v ≡ unat i ≤ length ws ∧
     (∃J. bw s h ns ws HS IX p1 p2 ws (wl J) v ∧ heap_keys_ok (take (unat i) (map sint ws)) J ∧ length J = length IX)"

lemma keys_card:
  assumes ok: "heap_keys_ok HS J" and k: "0 ≤ k" "nat k < length J" "k ∉ set HS"
  shows "length HS < length J"
proof -
  have d: "distinct HS" using ok by (simp add: heap_keys_ok_def)
  have sub: "insert k (set HS) ⊆ int ` {..<length J}"
  proof
    fix x assume "x ∈ insert k (set HS)"
    then have "0 ≤ x ∧ nat x < length J" using ok k by (auto simp: heap_keys_ok_def)
    then show "x ∈ int ` {..<length J}" by (auto intro!: image_eqI[of _ int "nat x"])
  qed
  have "card (insert k (set HS)) ≤ card (int ` {..<length J})" by (rule card_mono[OF _ sub]) simp
  also have "… = length J" by (simp add: card_image)
  finally show ?thesis using k(3) d by (simp add: distinct_card)
qed

lemma loop2:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 ws (wl (replicate (length IX) (-1))) u"
  shows "(whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s p1))
           (λi. do {
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p1) +⇩p uint i)));
                 key ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p1) +⇩p uint i))));
                 ret ← liftE (do {
                          guard (λs. ¬ key < 0 ⟶ IS_VALID(MsIntVec_C) s p2);
                          gets (λs. if key < 0 ∨ MsIntVec_C.size_C (heap_MsIntVec_C s p2) ≤ SCAST(32 signed → 64) (word_of_int key)
                                    then (1::int) else 0)
                        });
                 ret ← liftE (condition (λs. ret ≠ 0)
                          (return ret)
                          (do {
                             x ← guard (λs. IS_VALID(MsIntVec_C) s p2);
                             guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                                      (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key)));
                             gets (λs. if uint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                                         (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key))) ≤ INT_MAX
                                       then (1::int) else 0)
                           }));
                 unless (ret = 0) (throw (Inr ()));
                 liftE (do {
                    guard (λs. IS_VALID(MsIntVec_C) s p2);
                    guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key)));
                    modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key) := UCAST(64 → 32) i)) s);
                    return (i + 1)
                  })
               }) 0) ∙ u
         ⦃λr v. (∀j. r = Result j ⟶ bl2 s h ns ws HS IX p1 p2 v ∧ bok ws IX) ∧
                (∀e. r = Exn e ⟶ e = Inr () ∧ bwe s h ns ws HS IX p1 p2 v ∧ ¬ bok ws IX)⦄"
  apply (rule runs_to_whileLoop_exn'[where R="measure (λ(i, s). length ws - unat i)" and
        I="λr v. (∀i. r = Result i ⟶ l2_inv s h ns ws HS IX p1 p2 i v) ∧
                 (∀e. r = Exn e ⟶ e = Inr () ∧ bwe s h ns ws HS IX p1 p2 v ∧ ¬ bok ws IX)"])
  subgoal premises p for i v
  proof -
    have li: "l2_inv s h ns ws HS IX p1 p2 i v" using p(1) by simp
    obtain J where il: "unat i ≤ length ws" and wv: "bw s h ns ws HS IX p1 p2 ws (wl J) v"
        and okJ: "heap_keys_ok (take (unat i) (map sint ws)) J" and lJ: "length J = length IX"
      using li unfolding l2_inv_def by blast
    note f = bw_facts[OF pre wv]
    have len: "unat (isize v p1) = length ws" using int.rep_len[OF f(2)] by simp
    have il': "unat i < length ws" using p(2) len by (simp add: word_less_nat_alt)
    have ci: "IS_VALID(32 word) v (PTR_COERCE(32 signed word → 32 word) (idata v p1 +⇩p uint i))"
      by (rule int_cell_valid_w[OF f(2)]) (use int.rep_cap[OF f(2)] il' in simp)
    have kv: "heap_w32 v (PTR_COERCE(32 signed word → 32 word) (idata v p1 +⇩p uint i)) = ws ! unat i"
      by (rule int_cell_val_w[OF f(2) il'])
    have lb: "length IX ≤ ms_int_max - 1" using pre by (simp add: bpre_def heap_rep_pair)
    define K where "K = sint (ws ! unat i)"
    have kr: "- (2^31) ≤ K ∧ K < 2^31"
      using sint_ge[of "ws ! unat i"] sint_lt[of "ws ! unat i"] by (simp add: K_def)
    have kin: "K ∈ set (map sint ws)" using il' by (simp add: K_def)
    have kn: "K = map sint ws ! unat i" using il' by (simp add: K_def)
    have szp2: "unat (isize v p2) = length IX" using int.rep_len[OF f(3)] lJ by simp
    have C1: "0 ≤ K ⟹ (isize v p2 ≤ SCAST(32 signed → 64) (word_of_int K)) ⟷ length IX ≤ nat K"
      using kr by (simp add: scast_wi word_le_nat_alt wi64_unat szp2)
    have sc: "SCAST(32 → 64) (ws ! unat i) = (word_of_int K :: 64 word)" unfolding K_def by (rule scast_eq)
    have C1': "0 ≤ K ⟹ (isize v p2 ≤ word_of_int K) ⟷ length IX ≤ nat K"
      using kr by (simp add: word_le_nat_alt wi64_unat szp2)
    have C1'': "0 ≤ K ⟹ (isize v p2 ≤ SCAST(32 → 64) (ws ! unat i)) ⟷ length IX ≤ nat K"
      using C1' by (simp only: sc)
    have ce: "0 ≤ K ⟹ K = int (nat K)" by simp
    have CK: "0 ≤ K ⟹ nat K < length IX ⟹
              IS_VALID(32 word) v (PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p K)) ∧
              heap_w32 v (PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p K)) = word_of_int (J ! nat K)"
    proof -
      assume k: "0 ≤ K" "nat K < length IX"
      have c: "nat K < unat (icap v p2)" using int.rep_cap[OF f(3)] lJ k by simp
      show ?thesis
        using int.rep_cell_valid[OF f(3) c] int.rep_cell_val[OF f(3), of "nat K"] k lJ by (subst (1 2) ce) simp_all
    qed
    have jb: "∀x∈set J. -1 ≤ x ∧ x < 2^31"
      using heap_keys_ok_bounds(2)[OF okJ] okJ by (fastforce simp: heap_keys_ok_def ms_int_max_def)
    have CV: "0 ≤ K ⟹ nat K < length IX ⟹
              (uint (heap_w32 v (PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p K))) ≤ INT_MAX) ⟷ 0 ≤ J ! nat K"
      using CK jb uint_wi_le[of "J ! nat K"] lJ by (auto simp: INT_MAX_def)
    have bK: "bok ws IX ⟹ 0 ≤ K ∧ K < int (length IX)" unfolding bok_def using kin by blast
    have F1: "K < 0 ⟹ ¬ bok ws IX" using bK by auto
    have F1': "0 ≤ K ⟹ length IX ≤ nat K ⟹ ¬ bok ws IX" using bK by auto
    have F2: "0 ≤ K ⟹ nat K < length IX ⟹ 0 ≤ J ! nat K ⟹ ¬ bok ws IX"
    proof
      assume k: "0 ≤ K" "nat K < length IX" "0 ≤ J ! nat K" and b: "bok ws IX"
      have "K ∈ set (take (unat i) (map sint ws))" using heap_keys_ok_contains[OF okJ, of K] k lJ by simp
      then obtain j where j: "j < unat i" "map sint ws ! j = K" using il' by (auto simp: in_set_conv_nth)
      have d: "distinct (map sint ws)" using b by (simp add: bok_def)
      have "map sint ws ! j = map sint ws ! unat i" using j(2) kn by simp
      then have "j = unat i" using nth_eq_iff_index_eq[OF d, of j "unat i"] j(1) il' by simp
      then show False using j(1) by simp
    qed
    have i1: "unat (i + 1) = Suc (unat i)"
    proof -
      have "unat i + unat (1::64 word) < 2 ^ LENGTH(64)" using il' len unat_lt2p[of "isize v p1"] by simp
      then show ?thesis by (subst unat_add_lem[THEN iffD1]) simp_all
    qed
    have M: "length ws - unat (i + 1) < length ws - unat i" using i1 il' by simp
    have ST: "0 ≤ K ⟹ nat K < length IX ⟹ ¬ 0 ≤ J ! nat K ⟹
              l2_inv s h ns ws HS IX p1 p2 (i + 1)
                (heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p K) := UCAST(64 → 32) i)) v)"
    proof -
      assume k: "0 ≤ K" "nat K < length IX" "¬ 0 ≤ J ! nat K"
      have nk: "K ∉ set (take (unat i) (map sint ws))" using heap_keys_ok_contains[OF okJ, of K] k lJ by simp
      have lt: "length (take (unat i) (map sint ws)) < length J" by (rule keys_card[OF okJ k(1) _ nk]) (use k lJ in simp)
      have ltu: "unat i < length IX" using lt lJ il' by simp
      have ok': "heap_keys_ok (take (unat i) (map sint ws) @ [K]) (J[nat K := int (length (take (unat i) (map sint ws)))])"
        by (rule heap_keys_ok_snoc[OF okJ k(1) _ nk]) (use k lJ lt lb in simp_all)
      have tk: "take (unat (i + 1)) (map sint ws) = take (unat i) (map sint ws) @ [K]"
        using i1 il' kn by (simp add: take_Suc_conv_app_nth)
      define v1 where "v1 = heap_w32_update (λa. a(icell (idata v p2) (nat K) := word_of_int (int (unat i)))) v"
      have v1e: "heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata v p2 +⇩p K) := UCAST(64 → 32) i)) v = v1"
        unfolding v1_def ucast_64_wi nat_0_le[OF k(1)] by (rule refl)
      have kc: "nat K < length (wl J)" using k lJ by simp
      note sc = int_set_cell[OF f(3) kc, of "word_of_int (int (unat i))", folded v1_def]
      have w1: "bw s h ns ws HS IX p1 p2 ws (wl (J[nat K := int (unat i)])) v1"
        by (rule bw_step2[OF pre wv, of v1 _ "{}"]) (use sc in ‹auto simp: fresh_in_def tyeq_def int.fp_def map_update elim: lframe_mono›)
      show ?thesis unfolding v1e l2_inv_def
        using w1 ok' tk i1 il' lJ by (intro conjI exI[of _ "J[nat K := int (unat i)]"]) simp_all
    qed
    have BW: "bwe s h ns ws HS IX p1 p2 v" by (rule bwe_intro[OF wv])
    show ?thesis
      apply runs_to_vcg
      apply (all ‹(simp only: kv K_def[symmetric])?›)
      apply (all ‹(use BW F1 F1' F2 M ST CK f(8) ci in ‹auto simp: sc C1 C1' CV›; fail)?›)
      apply (all ‹(cases "K < 0"; use F1 F1' F2 ST C1'' CV in ‹simp add: not_less›; fail)?›)
      done
  qed
  subgoal premises p for i v
  proof -
    obtain J where il: "unat i ≤ length ws" and wv: "bw s h ns ws HS IX p1 p2 ws (wl J) v"
        and okJ: "heap_keys_ok (take (unat i) (map sint ws)) J" and lJ: "length J = length IX"
      using p(1) unfolding l2_inv_def by auto
    have len: "unat (isize v p1) = length ws" using int.rep_len[OF bw_facts(2)[OF pre wv]] by simp
    have "unat i = length ws" using p(2) il len by (simp add: word_less_nat_alt)
    then have ok: "heap_keys_ok (map sint ws) J" using okJ by simp
    have "bok ws IX" using ok lJ by (auto simp: bok_def heap_keys_ok_def)
    then show ?thesis using wv ok lJ by (auto simp: bl2_def)
  qed
  subgoal by simp
  subgoal by simp
  subgoal unfolding l2_inv_def
    using w heap_keys_ok_empty[of "length IX"] by (auto intro!: exI[of _ "replicate (length IX) (-1)"])
  done


lemma loop2_vcg:
  assumes pre: "bpre s h ns ws HS IX" and w: "bw s h ns ws HS IX p1 p2 ws (wl (replicate (length IX) (-1))) u"
      and ok: "⋀j v. bl2 s h ns ws HS IX p1 p2 v ⟹ bok ws IX ⟹ Q (Result j) v"
      and fl: "⋀v. bwe s h ns ws HS IX p1 p2 v ⟹ ¬ bok ws IX ⟹ Q (Exn (Inr ())) v"
  shows "(whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s p1))
           (λi. do {
                 guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p1) +⇩p uint i)));
                 key ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                          (MsIntVec_C.data_C (heap_MsIntVec_C s p1) +⇩p uint i))));
                 ret ← liftE (do {
                          guard (λs. ¬ key < 0 ⟶ IS_VALID(MsIntVec_C) s p2);
                          gets (λs. if key < 0 ∨ MsIntVec_C.size_C (heap_MsIntVec_C s p2) ≤ SCAST(32 signed → 64) (word_of_int key)
                                    then (1::int) else 0)
                        });
                 ret ← liftE (condition (λs. ret ≠ 0)
                          (return ret)
                          (do {
                             x ← guard (λs. IS_VALID(MsIntVec_C) s p2);
                             guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                                      (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key)));
                             gets (λs. if uint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                                         (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key))) ≤ INT_MAX
                                       then (1::int) else 0)
                           }));
                 unless (ret = 0) (throw (Inr ()));
                 liftE (do {
                    guard (λs. IS_VALID(MsIntVec_C) s p2);
                    guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key)));
                    modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s p2) +⇩p key) := UCAST(64 → 32) i)) s);
                    return (i + 1)
                  })
               }) 0) ∙ u ⦃Q⦄"
  apply (rule runs_to_weaken[OF loop2[OF pre w]])
  subgoal for r v
    apply (cases r)
     apply (rename_tac e, case_tac e)
      apply (simp add: default_option_def)
     apply (use fl in ‹auto simp: Exn_def›)[1]
    apply (auto intro: ok)
    done
  done


section ‹The two moves onto the heap's field vectors›

definition bm1 :: "lifted_globals ⇒ MsHeap_C ptr ⇒ 32 word list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "bm1 s h ws IX p1 p2 u ≡ ∃J. hraw u h (map sint ws) IX ∧ int.rep u p2 (wl J) ∧
     heap_keys_ok (map sint ws) J ∧ length J = length IX ∧ hfields u h = hfields s h ∧
     root_ptr_valid (heap_typing u) p1 ∧ root_ptr_valid (heap_typing u) p2 ∧
     int.fp u p2 ∩ heap_fp u h = {} ∧ (ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {} ∧ ptr_span p1 ∩ int.fp u p2 = {} ∧
     (∃B. lframe (heap_fp s h ∪ B) s u ∧ sfresh s (heap_fp s h) B ∧
          heap_fp u h ∪ int.fp u p2 ∪ ptr_span p1 ⊆ heap_fp s h ∪ B)"

definition bm2 :: "lifted_globals ⇒ MsHeap_C ptr ⇒ 32 word list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "bm2 s h ws IX p1 p2 u ≡ ∃J. heap_rep u h (map sint ws, J) ∧ length J = length IX ∧ hfields u h = hfields s h ∧
     root_ptr_valid (heap_typing u) p1 ∧ root_ptr_valid (heap_typing u) p2 ∧
     (ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {} ∧
     (∃B. lframe (heap_fp s h ∪ B) s u ∧ sfresh s (heap_fp s h) B ∧
          heap_fp u h ∪ ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B)"

text ‹After the percolation loop.›
definition bfin :: "lifted_globals ⇒ MsHeap_C ptr ⇒ 32 word list ⇒ int list ⇒
                  MsIntVec_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "bfin s h ws IX p1 p2 u ≡ ∃HS' IX'. heap_rep u h (HS', IX') ∧ mset HS' = mset (map sint ws) ∧
     length IX' = length IX ∧ hfields u h = hfields s h ∧
     root_ptr_valid (heap_typing u) p1 ∧ root_ptr_valid (heap_typing u) p2 ∧
     (ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {} ∧
     (∃B. lframe (heap_fp s h ∪ B) s u ∧ sfresh s (heap_fp s h) B ∧
          heap_fp u h ∪ ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B)"

lemma wl_sint: "wl (map sint ws) = (ws :: 32 word list)"
  by (induct ws) simp_all

lemma sint_range32: "∀k∈set (map sint (ws :: 32 word list)). - (2^31) ≤ k ∧ k < 2^31"
proof
  fix k assume "k ∈ set (map sint ws)"
  then obtain w :: "32 word" where "k = sint w" by auto
  then show "- (2^31) ≤ k ∧ k < 2^31" using sint_ge[of w] sint_lt[of w] by simp
qed

lemma hraw_fields_disj:
  assumes r: "hraw u h H I"
  shows "int.fp u (hh h) ∩ int.fp u (hi h) = {}" "ptr_val (hi h) ∈ heap_fp u h" "ptr_val (hh h) ∈ heap_fp u h"
        "ptr_val (hi h) ∉ int.fp u (hh h)" "ptr_val (hh h) ∉ int.fp u (hi h)"
        "ptr_val (hi h) ∈ ptr_span h" "ptr_val (hh h) ∈ ptr_span h"
  using r hh_hi_disj[of h] hh_span[of h] hi_span[of h] ptr_span_self[of "hi h"] ptr_span_self[of "hh h"]
  by (auto simp: hraw_def int.fp_def heap_fp_def)

lemma fp_blk: "int.blk u v ⊆ int.fp u v" by (auto simp: int.fp_def)
lemma fp_span: "ptr_span v ⊆ int.fp u v" by (auto simp: int.fp_def)
lemma hfp_span: "ptr_span h ⊆ heap_fp u h" by (auto simp: heap_fp_def)

lemma move1_vcg:
  assumes pre: "bpre s h ns ws HS IX" and b: "bl2 s h ns ws HS IX p1 p2 u"
      and Q: "⋀t. bm1 s h ws IX p1 p2 t ⟹ Q (Result ()) t"
  shows "ms_vec_move' p1 (hh h) ∙ u ⦃Q⦄"
proof -
  obtain J where w: "bw s h ns ws HS IX p1 p2 ws (wl J) u" and okJ: "heap_keys_ok (map sint ws) J"
      and lJ: "length J = length IX"
    using b by (auto simp: bl2_def)
  note f = bw_facts[OF pre w]
  obtain B where B: "lframe B s u" "sfresh s {} B" "int.fp u p1 ∪ int.fp u p2 ⊆ B"
    using w unfolding bw_def by blast
  have hfp: "heap_fp u h = heap_fp s h" and hf: "hfields u h = hfields s h"
      and v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
    using w by (auto simp: bw_def)
  have raw: "hraw u h HS IX" using f(5) by (simp add: heap_rep_pair)
  have rh: "int.rep u (hh h) (wl HS)" and ri: "int.rep u (hi h) (wl IX)" and vh: "IS_VALID(MsHeap_C) u h"
      and rb: "int.blk u (hh h) ∩ int.blk u (hi h) = {}" "ptr_span h ∩ int.blk u (hi h) = {}"
      and rg: "∀k ∈ set HS ∪ set IX. - (2^31) ≤ k ∧ k < 2^31"
    using raw by (auto simp: hraw_def)
  note hd = hraw_fields_disj[OF raw] and hfps = hraw_fp[OF raw]
  have D: "int.fp u p1 ∩ heap_fp u h = {}" "int.fp u p2 ∩ heap_fp u h = {}" using f(1) by blast+
  have dis: "int.fp u p1 ∩ int.fp u (hh h) = {}" using D(1) hfps(1) by blast
  have ne: "p1 ≠ hh h" using dis ptr_span_disj_neq[of p1 "hh h"] by (auto simp: int.fp_def)
  have dj: "ptr_span h ∩ int.blk u (hh h) = {}" using raw by (simp add: hraw_def)
  have djx: "(ptr_span p1 ∪ ptr_span p2) ∩ int.blk u (hh h) = {}"
    using D hfps(1) fp_blk[where u=u and v=p1] fp_span[where u=u and v=p1] fp_blk[where u=u and v=p2] fp_span[where u=u and v=p2] fp_blk[where u=u and v="hh h"] fp_span[where u=u and v="hh h"] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_move'_spec_ded_ty[OF f(2) rh _ dj djx]])
     apply (rule dis)
    apply (simp only: ne if_False)
    apply (elim conjE)
    subgoal premises c for r t
    proof -
      have rr: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
      have A1: "(int.fp u p1 ∪ int.fp u (hh h)) ∩ int.fp u (hi h) = {}" using D(1) hfps hd(1) by blast
      note fi = int.rep_frame[OF ri c(7) A1]
      have A2: "(int.fp u p1 ∪ int.fp u (hh h)) ∩ int.fp u p2 = {}" using D(2) f(4) hfps(1) by blast
      note f2 = int.rep_frame[OF f(3) c(7) A2]
      have "ptr_val (hi h) ∉ int.fp u p1 ∪ int.fp u (hh h)" using hd(2,4) D(1) by blast
      then have nin: "¬ ptr_span h ⊆ int.fp u p1 ∪ int.fp u (hh h)" using hd(6) by blast
      have vt: "IS_VALID(MsHeap_C) t h" by (rule lframe_valid_notin[OF c(7) nin vh])
      have b1: "int.blk u p1 ⊆ int.fp u p1" by (rule fp_blk)
      have rt: "hraw t h (map sint ws) IX"
        unfolding hraw_def
      proof (intro conjI)
        show "IS_VALID(MsHeap_C) t h" by (rule vt)
        show "int.rep t (hh h) (wl (map sint ws))" using c(3) by (simp only: wl_sint)
        show "int.rep t (hi h) (wl IX)" using fi by blast
        show "int.blk t (hh h) ∩ int.blk t (hi h) = {}"
          using c(6) fi D(1) b1 hfps(2) fp_blk[where u=u and v="hi h"] fp_span[where u=u and v="hi h"] by blast
        show "ptr_span h ∩ int.blk t (hh h) = {}" using c(6) D(1) b1 hfp_span[where h=h and u=u] by blast
        show "ptr_span h ∩ int.blk t (hi h) = {}" using fi rb(2) by simp
        show "∀k∈set (map sint ws) ∪ set IX. - (2 ^ 31) ≤ k ∧ k < 2 ^ 31" using sint_range32[of ws] rg by blast
      qed
      have hft: "hfields t h = hfields s h" using ded_eq_hfields[OF c(2)] hf by simp
      have rv: "root_ptr_valid (heap_typing t) p1" "root_ptr_valid (heap_typing t) p2"
        using hb_root_ptr_valid_cong[OF v1] hb_root_ptr_valid_cong[OF v2] c(1) by (auto simp: tyeq_def)
      have fpt: "heap_fp t h = ptr_span h ∪ int.blk u p1 ∪ int.blk u (hi h)"
        using c(6) fi by (simp add: heap_fp_def)
      have hfpu: "heap_fp u h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk u (hi h)" by (simp add: heap_fp_def)
      have d2: "int.fp t p2 ∩ heap_fp t h = {}"
        using fpt hfpu f2 D(2) f(4) b1 by blast
      have ds: "(ptr_span p1 ∪ ptr_span p2) ∩ heap_fp t h = {}"
        using fpt hfpu D f(4) int.rep_disj[OF f(2)] fp_blk[where u=u and v=p1] fp_span[where u=u and v=p1] fp_blk[where u=u and v=p2] fp_span[where u=u and v=p2] by blast
      have d1: "ptr_span p1 ∩ int.fp t p2 = {}" using f2 f(4) fp_blk[where u=u and v=p1] fp_span[where u=u and v=p1] by blast
      have L: "lframe (heap_fp s h ∪ B) s t"
        by (rule lframe_mono[OF lframe_trans[OF B(1) c(7)]]) (use B(3) hfps(1) hfp in blast)
      have S: "sfresh s (heap_fp s h) B" using sfresh_mono[OF B(2)] by blast
      have sub: "heap_fp t h ∪ int.fp t p2 ∪ ptr_span p1 ⊆ heap_fp s h ∪ B"
        using fpt hfpu f2 B(3) hfp b1 fp_blk[where u=u and v=p1] fp_span[where u=u and v=p1] by blast
      have "bm1 s h ws IX p1 p2 t"
        unfolding bm1_def
        apply (intro exI[of _ J] conjI exI[of _ B])
        using rt f2 okJ lJ hft rv d2 ds d1 L S sub by simp_all
      then show ?thesis unfolding rr by (rule Q)
    qed
    done
qed

lemma move2_vcg:
  assumes pre: "bpre s h ns ws HS IX" and b: "bm1 s h ws IX p1 p2 u"
      and Q: "⋀t. bm2 s h ws IX p1 p2 t ⟹ Q (Result ()) t"
  shows "ms_vec_move' p2 (hi h) ∙ u ⦃Q⦄"
proof -
  obtain J B where raw: "hraw u h (map sint ws) IX" and r2: "int.rep u p2 (wl J)"
      and okJ: "heap_keys_ok (map sint ws) J" and lJ: "length J = length IX" and hf: "hfields u h = hfields s h"
      and v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
      and d2: "int.fp u p2 ∩ heap_fp u h = {}" and ds: "(ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {}"
      and d1: "ptr_span p1 ∩ int.fp u p2 = {}"
      and L: "lframe (heap_fp s h ∪ B) s u" and S: "sfresh s (heap_fp s h) B"
      and sub: "heap_fp u h ∪ int.fp u p2 ∪ ptr_span p1 ⊆ heap_fp s h ∪ B"
    using b unfolding bm1_def by blast
  have lb: "length IX ≤ ms_int_max - 1" using pre by (simp add: bpre_def heap_rep_pair)
  have rh: "int.rep u (hh h) (wl (map sint ws))" and ri: "int.rep u (hi h) (wl IX)" and vh: "IS_VALID(MsHeap_C) u h"
      and rb: "ptr_span h ∩ int.blk u (hh h) = {}"
    using raw by (auto simp: hraw_def)
  note hd = hraw_fields_disj[OF raw] and hfps = hraw_fp[OF raw]
  have dis: "int.fp u p2 ∩ int.fp u (hi h) = {}" using d2 hfps(2) by blast
  have ne: "p2 ≠ hi h" using dis ptr_span_disj_neq[of p2 "hi h"] by (auto simp: int.fp_def)
  have dj: "ptr_span h ∩ int.blk u (hi h) = {}" using raw by (simp add: hraw_def)
  have djx: "(ptr_span p1 ∪ ptr_span p2) ∩ int.blk u (hi h) = {}"
    using ds hfps(2) fp_blk[where u=u and v="hi h"] fp_span[where u=u and v="hi h"] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_move'_spec_ded_ty[OF r2 ri _ dj djx]])
     apply (rule dis)
    apply (simp only: ne if_False)
    apply (elim conjE)
    subgoal premises c for r t
    proof -
      have rr: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
      have A1: "(int.fp u p2 ∪ int.fp u (hi h)) ∩ int.fp u (hh h) = {}" using d2 hfps(1) hd(1) by blast
      note fh = int.rep_frame[OF rh c(7) A1]
      have "ptr_val (hh h) ∉ int.fp u p2 ∪ int.fp u (hi h)" using hd(3,5) d2 by blast
      then have nin: "¬ ptr_span h ⊆ int.fp u p2 ∪ int.fp u (hi h)" using hd(7) by blast
      have vt: "IS_VALID(MsHeap_C) t h" by (rule lframe_valid_notin[OF c(7) nin vh])
      have jr: "∀k∈set J. - (2^31) ≤ k ∧ k < 2^31"
        using heap_keys_range[OF okJ] lJ lb by auto
      have b2: "int.blk u p2 ⊆ int.fp u p2" by (rule fp_blk)
      have rt: "hraw t h (map sint ws) J"
        unfolding hraw_def
      proof (intro conjI)
        show "IS_VALID(MsHeap_C) t h" by (rule vt)
        show "int.rep t (hh h) (wl (map sint ws))" using fh by blast
        show "int.rep t (hi h) (wl J)" using c(3) .
        show "int.blk t (hh h) ∩ int.blk t (hi h) = {}"
          using c(6) fh d2 b2 hfps(1) fp_blk[where u=u and v="hh h"] fp_span[where u=u and v="hh h"] by blast
        show "ptr_span h ∩ int.blk t (hh h) = {}" using fh rb by simp
        show "ptr_span h ∩ int.blk t (hi h) = {}" using c(6) d2 b2 hfp_span[where h=h and u=u] by blast
        show "∀k∈set (map sint ws) ∪ set J. - (2 ^ 31) ≤ k ∧ k < 2 ^ 31" using sint_range32[of ws] jr by blast
      qed
      have hrt: "heap_rep t h (map sint ws, J)" using rt okJ lJ lb by (simp add: heap_rep_pair)
      have hft: "hfields t h = hfields s h" using ded_eq_hfields[OF c(2)] hf by simp
      have rv: "root_ptr_valid (heap_typing t) p1" "root_ptr_valid (heap_typing t) p2"
        using hb_root_ptr_valid_cong[OF v1] hb_root_ptr_valid_cong[OF v2] c(1) by (auto simp: tyeq_def)
      have fpt: "heap_fp t h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk u p2"
        using c(6) fh by (simp add: heap_fp_def)
      have hfpu: "heap_fp u h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk u (hi h)" by (simp add: heap_fp_def)
      have ds': "(ptr_span p1 ∪ ptr_span p2) ∩ heap_fp t h = {}"
        using fpt hfpu ds d1 int.rep_disj[OF r2] b2 by blast
      have L': "lframe (heap_fp s h ∪ B) s t"
        by (rule lframe_mono[OF lframe_trans[OF L c(7)]]) (use sub hfps(2) in blast)
      have sub': "heap_fp t h ∪ ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B"
        using fpt hfpu sub b2 fp_blk[where u=u and v=p2] fp_span[where u=u and v=p2] by blast
      have "bm2 s h ws IX p1 p2 t"
        unfolding bm2_def
        apply (intro exI[of _ J] conjI exI[of _ B])
        using hrt lJ hft rv ds' L' S sub' by simp_all
      then show ?thesis unfolding rr by (rule Q)
    qed
    done
qed


section ‹The percolation loop›

lemma perc_loop_vcg:
  assumes cmp: "heap_cmp_ok s h n" and nIX: "length IX ≤ n" and b: "bm2 s h ws IX p1 p2 u"
      and i0: "i0 = MsIntVec_C.size_C (heap_C (heap_MsHeap_C u h)) div 2"
      and Q: "⋀j t. bfin s h ws IX p1 p2 t ⟹ Q (Result j) t"
  shows "(whileLoop (λi s. 0 < i) (λi. do { ret ← heap_percolate_down' h (i - 1); return (i - 1) }) i0
          :: (unit, 64 word, lifted_globals) spec_monad) ∙ u ⦃Q⦄"
proof -
  obtain J B where hr: "heap_rep u h (map sint ws, J)" and lJ: "length J = length IX" and hf: "hfields u h = hfields s h"
      and v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
      and ds: "(ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {}"
      and L: "lframe (heap_fp s h ∪ B) s u" and S: "sfresh s (heap_fp s h) B"
      and sub: "heap_fp u h ∪ ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B"
    using b unfolding bm2_def by blast
  have cu: "heap_cmp_ok u h n" by (rule heap_cmp_ok_frame_sfresh[OF cmp L S hf]) (use sub in blast)
  have nJ: "length J ≤ n" using lJ nIX by simp
  have len: "unat (MsIntVec_C.size_C (heap_C (heap_MsHeap_C u h))) = length ws"
    using hr int.rep_len[of u "hh h" "wl (map sint ws)"] by (simp add: heap_rep_pair hraw_def)
  have ui0: "unat i0 ≤ length ws div 2" using i0 len by (simp add: unat_div)
  show ?thesis
  proof (rule runs_to_whileLoop_res'[where I="λi v. heap_moved u h (map sint ws) J v ∧ unat i ≤ length ws div 2"
                                       and R="measure (λ(i, s). unat i)"])
    show "wf (measure (λ(i, s). unat (i :: 64 word)))" by simp
    show "heap_moved u h (map sint ws) J u ∧ unat i0 ≤ length ws div 2" using heap_moved_refl[OF hr] ui0 by simp
  next
    fix i :: "64 word" and v
    assume c: "¬ 0 < i" and inv: "heap_moved u h (map sint ws) J v ∧ unat i ≤ length ws div 2"
    obtain HS' IX' f where r: "heap_rep v h (HS', IX')" "mset HS' = mset (map sint ws)" "length IX' = length J"
        and vf: "v = heap_w32_update f u" and fr: "lframe (int.blk u (hh h) ∪ int.blk u (hi h)) u v"
      using inv unfolding heap_moved_def by blast
    have fpv: "heap_fp v h = heap_fp u h" by (simp add: vf heap_fp_def int.blk_def)
    have hfv: "hfields v h = hfields s h" using hf by (simp add: vf hfields_def)
    have Lv: "lframe (heap_fp s h ∪ B) s v"
      by (rule lframe_mono[OF lframe_trans[OF L fr]]) (use sub in ‹auto simp: heap_fp_def›)
    have "bfin s h ws IX p1 p2 v"
      unfolding bfin_def
      apply (rule exI[of _ HS'], rule exI[of _ IX'], intro conjI exI[of _ B])
      using r lJ hfv v1 v2 ds fpv Lv S sub by (simp_all add: vf)
    then show "Q (Result i) v" by (rule Q)
  next
    fix i :: "64 word" and v
    assume c: "0 < i" and inv: "heap_moved u h (map sint ws) J v ∧ unat i ≤ length ws div 2"
    have m: "heap_moved u h (map sint ws) J v" and il: "unat i ≤ length ws div 2" using inv by simp_all
    have i0': "unat i ≠ 0" using c by (simp add: unat_gt_0)
    have um: "unat (i - 1) = unat i - 1" using c by (simp add: unat_minus_one word_neq_0_conv)
    have ex: "∃HS1 IX1. heap_rep v h (HS1, IX1) ∧ mset HS1 = mset (map sint ws) ∧ length IX1 = length J ∧
                         unat (i - 1) < length HS1"
    proof -
      obtain HS1 IX1 where r: "heap_rep v h (HS1, IX1)" "mset HS1 = mset (map sint ws)" "length IX1 = length J"
        using m unfolding heap_moved_def by blast
      have l: "length HS1 = length ws" using mset_eq_length[OF r(2)] by simp
      have "unat (i - 1) < length HS1" using l um il i0' by linarith
      then show ?thesis using r by (intro exI[of _ HS1, OF exI[of _ IX1]]) simp
    qed
    show "(do { ret ← heap_percolate_down' h (i - 1); return (i - 1) }) ∙ v
          ⦃λr t. ∀b. r = Result b ⟶ (heap_moved u h (map sint ws) J t ∧ unat b ≤ length ws div 2) ∧
                   ((b, t), (i, v)) ∈ measure (λ(i, s). unat i)⦄"
      apply (rule runs_to_bind[OF perc_down_moved_vcg[OF m hr cu nJ ex]])
      subgoal for r w
        apply (cases r)
         apply (simp add: default_unit_def)
        using um il i0' by simp
      done
  qed
qed



section ‹Stack frames of the two locals›

text ‹A stack local ‹p› of the caller's state ‹s›: its bytes are stack-free
  in ‹s›, with the typing that ‹stack_releases› restores.›
definition stk :: "lifted_globals ⇒ MsIntVec_C ptr ⇒ bool" where
  "stk s p ≡ (∀x∈ptr_span p. stack_byte_typing x = heap_typing s x) ∧ ptr_span p ⊆ stack_free (heap_typing s)"

lemma ivec_stack_release_stk:
  assumes st: "stk s p" and fr: "lframe A s u" and sub: "ptr_span p ⊆ A"
  shows "lframe A s (heap_MsIntVec_C.stack_ptr_release 1 p u)"
proof -
  have inv: "∀x ∈ ptr_span p. stack_byte_typing x = heap_typing s x" and sf: "ptr_span p ⊆ stack_free (heap_typing s)"
    using st by (simp_all add: stk_def)
  let ?u' = "heap_MsIntVec_C_update (λh. h(p := ZERO(MsIntVec_C))) u"
  have f0: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsIntVec_C_upd0) simp
  have f1: "lframe A s ?u'" using lframe_trans[OF fr f0] sub by (auto elim: lframe_mono)
  have tf: "typing_frame A (heap_typing s) (stack_releases 1 p (heap_typing ?u'))"
    by (rule hb_stack_release_typing_frame[OF inv sf lframe_typing[OF f1] sub])
  have "heap_MsIntVec_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈"
    by (simp add: heap_MsIntVec_C.stack_ptr_release_def)
  moreover have "lframe A s (?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈)"
    using f1 tf by (simp add: lframe_def heaps_agree_def)
  ultimately show ?thesis by simp
qed

lemma ivec_stack_release_local:
  assumes st: "stk s0 p" and rv: "root_ptr_valid (heap_typing u) p"
  shows "lframe (ptr_span p) u (heap_MsIntVec_C.stack_ptr_release 1 p u)"
proof -
  have inv: "∀x ∈ ptr_span p. stack_byte_typing x = heap_typing s0 x" and sf: "ptr_span p ⊆ stack_free (heap_typing s0)"
    using st by (simp_all add: stk_def)
  let ?u' = "heap_MsIntVec_C_update (λh. h(p := ZERO(MsIntVec_C))) u"
  have f1: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsIntVec_C_upd0) simp
  let ?f = "stack_releases 1 p (heap_typing u)"
  have fx: "⋀x. ?f x = (if x ∈ ptr_span p then heap_typing s0 x else heap_typing u x)"
    using inv by (simp add: stack_releases_def override_on_def)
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsIntVec_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsIntVec_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsIntVec_C)"
        using valid_root_footprint_disjnt_or_eq[OF v1 pr] by blast
      then show ?thesis by (simp add: size_of_tag)
    next
      assume v2: "valid_root_footprint ?f a r"
      have sb: "valid_root_footprint (heap_typing s0) x (typ_uinfo_t TYPE(stack_byte))"
        using sf xp by (auto simp: stack_free_def root_ptr_valid_def)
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
    using tf by (simp add: lframe_def heaps_agree_def)
  then have L: "lframe (ptr_span p) u (?u'⦇heap_typing := ?f⦈)" using lframe_trans[OF f1] by fastforce
  have e1: "heap_typing_update (stack_releases 1 p) ?u' = ?u'⦇heap_typing := ?f⦈"
  proof -
    have "heap_typing_update g X = X⦇heap_typing := g (heap_typing X)⦈" for g X by (cases X) simp
    from this[of "stack_releases 1 p" ?u'] show ?thesis by simp
  qed
  have e2: "heap_MsIntVec_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsIntVec_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

text ‹The stack facts after the two allocations.›
lemma stack_setup:
  assumes pre: "bpre s h ns ws HS IX"
      and al1: "(p1, d1) ∈ stack_allocs 1 S1 TYPE(MsIntVec_C) (heap_typing s)"
      and al2: "(p2, d2) ∈ stack_allocs 1 S2 TYPE(MsIntVec_C) (heap_typing (heap_MsIntVec_C.stack_ptr_acquire 1 vs1 p1 d1 s))"
  shows "b0 s h ns ws HS IX p1 p2 (heap_MsIntVec_C.stack_ptr_acquire 1 vs2 p2 d2 (heap_MsIntVec_C.stack_ptr_acquire 1 vs1 p1 d1 s))"
        "stk s p1" "stk s p2" "ptr_span p1 ∩ ptr_span p2 = {}"
proof -
  let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs1 p1 d1 s"
  let ?s2 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs2 p2 d2 ?s1"
  note f1 = hb_stack_alloc_facts[OF al1] and a1 = ivec_stack_acquire[OF al1, of vs1]
  have al2': "(p2, d2) ∈ stack_allocs 1 S2 TYPE(MsIntVec_C) d1" using al2 a1 by simp
  note f2 = hb_stack_alloc_facts[OF al2'] and a2 = ivec_stack_acquire[OF al2, of vs2]
  have d1s: "⋀x. x ∉ ptr_span p1 ⟹ d1 x = heap_typing s x" using f1(1) by (simp add: typing_frame_def)
  have d21: "⋀x. x ∉ ptr_span p2 ⟹ d2 x = d1 x" using f2(1) by (simp add: typing_frame_def)
  have "ptr_span p1 ∩ stack_free d1 = {}" by (rule root_ptr_valid_stack_free_disj[OF f1(3)]) simp
  then show dj: "ptr_span p1 ∩ ptr_span p2 = {}" using f2(2) by blast
  show st1: "stk s p1" using f1(2,4) by (simp add: stk_def)
  have "∀x∈ptr_span p2. stack_byte_typing x = heap_typing s x"
  proof
    fix x assume x: "x ∈ ptr_span p2"
    then have "x ∉ ptr_span p1" using dj by blast
    then show "stack_byte_typing x = heap_typing s x" using f2(4) x d1s by simp
  qed
  moreover have "ptr_span p2 ⊆ stack_free (heap_typing s)"
  proof
    fix x assume x: "x ∈ ptr_span p2"
    then have "x ∉ ptr_span p1" using dj by blast
    moreover have "x ∈ stack_free d1" using f2(2) x by blast
    ultimately show "x ∈ stack_free (heap_typing s)" using hb_stack_free_cong[of d1 x "heap_typing s"] d1s by simp
  qed
  ultimately show st2: "stk s p2" by (simp add: stk_def)
  have ty2: "heap_typing ?s2 = d2" using a2 by simp
  have r2: "root_ptr_valid (heap_typing ?s2) p2" using f2(3) ty2 by simp
  have r1: "root_ptr_valid (heap_typing ?s2) p1"
  proof (rule hb_root_ptr_valid_cong[OF f1(3)])
    show "∀x∈ptr_span p1. heap_typing ?s2 x = d1 x"
    proof
      fix x assume "x ∈ ptr_span p1"
      then have "x ∉ ptr_span p2" using dj by blast
      then show "heap_typing ?s2 x = d1 x" using ty2 d21 by simp
    qed
  qed
  have L: "lframe (ptr_span p1 ∪ ptr_span p2) s ?s2" using lframe_trans[OF a1[THEN conjunct1] a2[THEN conjunct1]] .
  have S: "sfresh s {} (ptr_span p1 ∪ ptr_span p2)" using st1 st2 by (auto simp: stk_def sfresh_def)
  have D: "(ptr_span p1 ∪ ptr_span p2) ∩ (heap_fp s h ∪ int.fp s ns) = {}" by (rule bpre_disj[OF pre S])
  have hr: "heap_rep s h (HS, IX)" and rn: "int.rep s ns ws" using pre by (simp_all add: bpre_def)
  note fh = heap_rep_frame[OF hr L] and fn = int.rep_frame[OF rn L]
  show "b0 s h ns ws HS IX p1 p2 ?s2"
    unfolding b0_def using fh fn D r1 r2 dj L S by blast
qed

section ‹The two exits›

definition build_ok :: "lifted_globals ⇒ MsHeap_C ptr ⇒ 32 word list ⇒ int list ⇒ int list ⇒ nat ⇒
                        (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "build_ok s h ws HS IX n r t ≡
     hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧
     ((r = Result 1 ∧ bok ws IX ∧
         (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset (map sint ws) ∧ length IX' = length IX) ∧
         (∃B. lframe (heap_fp s h ∪ B) s t ∧ sfresh s (heap_fp s h) B ∧ heap_fp t h ⊆ heap_fp s h ∪ B)) ∨
      (r = Result 0 ∧ heap_rep t h (HS, IX) ∧ heap_fp t h = heap_fp s h ∧ (∃B. lframe B s t ∧ sfresh s {} B)))"

lemma leaf_frame:
  assumes st1: "stk s p1" and st2: "stk s p2" and dj: "ptr_span p1 ∩ ptr_span p2 = {}"
      and rv1: "root_ptr_valid (heap_typing u) p1" and rv2: "root_ptr_valid (heap_typing u) p2"
      and fr: "lframe A s u" and sub: "ptr_span p1 ∪ ptr_span p2 ⊆ A"
  shows "root_ptr_valid (heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) p1"
        "lframe A s (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u))"
        "lframe (ptr_span p1 ∪ ptr_span p2) u
           (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u))"
proof -
  let ?u2 = "heap_MsIntVec_C.stack_ptr_release 1 p2 u"
  have l2: "lframe (ptr_span p2) u ?u2" by (rule ivec_stack_release_local[OF st2 rv2])
  show rv1': "root_ptr_valid (heap_typing ?u2) p1"
    using hb_root_ptr_valid_cong[OF rv1] lframe_typing_out[OF l2] dj by blast
  have l1: "lframe (ptr_span p1) ?u2 (heap_MsIntVec_C.stack_ptr_release 1 p1 ?u2)"
    by (rule ivec_stack_release_local[OF st1 rv1'])
  show "lframe (ptr_span p1 ∪ ptr_span p2) u (heap_MsIntVec_C.stack_ptr_release 1 p1 ?u2)"
    using lframe_trans[OF l2 l1] by (simp add: Un_commute)
  show "lframe A s (heap_MsIntVec_C.stack_ptr_release 1 p1 ?u2)"
    by (rule ivec_stack_release_stk[OF st1 ivec_stack_release_stk[OF st2 fr]]) (use sub in blast)+
qed

lemma succ_leaf:
  assumes cmp: "heap_cmp_ok s h n" and st1: "stk s p1" and st2: "stk s p2" and dj: "ptr_span p1 ∩ ptr_span p2 = {}"
      and b: "bfin s h ws IX p1 p2 u" and ok: "bok ws IX"
  shows "root_ptr_valid (heap_typing u) p2 ∧ root_ptr_valid (heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) p1 ∧
         build_ok s h ws HS IX n (Result 1)
           (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u))"
proof -
  obtain HS' IX' B where hr: "heap_rep u h (HS', IX')" and ms: "mset HS' = mset (map sint ws)"
      and lI: "length IX' = length IX" and hf: "hfields u h = hfields s h"
      and v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
      and ds: "(ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {}"
      and L: "lframe (heap_fp s h ∪ B) s u" and S: "sfresh s (heap_fp s h) B"
      and sub: "heap_fp u h ∪ ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B"
    using b unfolding bfin_def by blast
  let ?t = "heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u)"
  note lf = leaf_frame[OF st1 st2 dj v1 v2 L]
  have sub2: "ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B" using sub by blast
  note ht = heap_rep_frame[OF hr lf(3)[OF sub2]]
  have ht': "heap_rep ?t h (HS', IX')" "heap_fp ?t h = heap_fp u h" "hfields ?t h = hfields u h"
    using ht ds by (auto simp: Int_commute)
  have Lt: "lframe (heap_fp s h ∪ B) s ?t" by (rule lf(2)[OF sub2])
  have fpt: "heap_fp ?t h ⊆ heap_fp s h ∪ B" using ht'(2) sub by blast
  have hft: "hfields ?t h = hfields s h" using ht'(3) hf by simp
  have ct: "heap_cmp_ok ?t h n" by (rule heap_cmp_ok_frame_sfresh[OF cmp Lt S hft fpt])
  show ?thesis
    unfolding build_ok_def using v2 lf(1)[OF sub2] hft ct ok ht'(1) ms lI Lt S fpt by blast
qed

lemma fail_leaf:
  assumes pre: "bpre s h ns ws HS IX" and cmp: "heap_cmp_ok s h n"
      and st1: "stk s p1" and st2: "stk s p2" and dj: "ptr_span p1 ∩ ptr_span p2 = {}"
      and b: "bwe s h ns ws HS IX p1 p2 u"
  shows "root_ptr_valid (heap_typing u) p2 ∧ root_ptr_valid (heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) p1 ∧
         build_ok s h ws HS IX n (Result 0)
           (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u))"
proof -
  obtain X1 X2 where w: "bw s h ns ws HS IX p1 p2 X1 X2 u" using b by (auto simp: bwe_def)
  obtain B where B: "lframe B s u" "sfresh s {} B" "int.fp u p1 ∪ int.fp u p2 ⊆ B"
    using w unfolding bw_def by blast
  have hr: "heap_rep u h (HS, IX)" and hfp: "heap_fp u h = heap_fp s h" and hf: "hfields u h = hfields s h"
      and v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
    using w by (auto simp: bw_def)
  have D: "B ∩ (heap_fp s h ∪ int.fp s ns) = {}" by (rule bpre_disj[OF pre B(2)])
  have sub2: "ptr_span p1 ∪ ptr_span p2 ⊆ B" using B(3) fp_span[where u=u and v=p1] fp_span[where u=u and v=p2] by blast
  let ?t = "heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u)"
  note lf = leaf_frame[OF st1 st2 dj v1 v2 B(1) sub2]
  have ds: "(ptr_span p1 ∪ ptr_span p2) ∩ heap_fp u h = {}" using D sub2 hfp by blast
  note ht = heap_rep_frame[OF hr lf(3)]
  have ht': "heap_rep ?t h (HS, IX)" "heap_fp ?t h = heap_fp s h" "hfields ?t h = hfields s h"
    using ht ds hfp hf by (auto simp: Int_commute)
  have Lt: "lframe (heap_fp s h ∪ B) s ?t" using lf(2) by (auto elim: lframe_mono)
  have St: "sfresh s (heap_fp s h) B" using sfresh_mono[OF B(2)] by blast
  have ct: "heap_cmp_ok ?t h n" by (rule heap_cmp_ok_frame_sfresh[OF cmp Lt St ht'(3)]) (use ht'(2) in blast)
  show ?thesis
    unfolding build_ok_def using v2 lf(1) ht' ct lf(2) B(2) by blast
qed



section ‹‹ms_heap_build››

lemma bw_valid_h: "bpre s h ns ws HS IX ⟹ bw s h ns ws HS IX p1 p2 X1 X2 u ⟹ IS_VALID(MsHeap_C) u h"
  using bw_facts(5) by (fastforce simp: heap_rep_pair hraw_def)

lemma bm2_valid_h: "bm2 s h ws IX p1 p2 u ⟹ IS_VALID(MsHeap_C) u h"
  by (auto simp: bm2_def heap_rep_pair hraw_def)

lemma hb_guard_bind: "P s ⟹ g () ∙ s ⦃Q⦄ ⟹ (guard P >>= g) ∙ s ⦃Q⦄"
  by (simp add: runs_to_guard_bind_iff)

theorem ms_heap_build'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and rn: "int.rep s ns ws" and dn: "int.fp s ns ∩ heap_fp s h = {}"
      and cmp: "heap_cmp_ok s h n" and nIX: "length IX ≤ n"
  shows "ms_heap_build' h ns ∙ s ⦃λr t. if fst (hfields s h) = NULL then r = Result 0 ∧ t = s
                                         else build_ok s h ws HS IX n r t⦄"
proof -
  have pre: "bpre s h ns ws HS IX" using hr rn dn by (simp add: bpre_def)
  have vh: "IS_VALID(MsHeap_C) s h" using hr by (simp add: heap_rep_pair hraw_def)
  show ?thesis
    unfolding ms_heap_build'_def
    apply (rule hb_guard_bind)
     apply (rule vh)
    apply (rule runs_to_condition)
     apply (simp add: hfields_def)
    apply (rule runs_to_weaken[where Q="λr t. build_ok s h ws HS IX n r t"])
     prefer 2 apply (simp add: hfields_def)
    apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
    apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises a for d1 p1 vs1 d2 p2 vs2
    proof -
      note ss = stack_setup[OF pre a(2) a(7)]
      note SL = succ_leaf[OF cmp ss(2) ss(3) ss(4), unfolded One_nat_def]
      note FL = fail_leaf[OF pre cmp ss(2) ss(3) ss(4), unfolded One_nat_def]
      show ?thesis
        supply init1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               init2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               copy1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2 and ?X1.0="[]" and ?X2.0="[]", runs_to_vcg]
               copy2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2 and ?X1.0=ws and ?X2.0="[]", runs_to_vcg]
               loop1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2 and ?X1.0=ws, runs_to_vcg]
               loop2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               move1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               move2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               perc_loop_vcg[OF cmp nIX, where ?p1.0=p1 and ?p2.0=p2 and ws=ws, runs_to_vcg]
               clear1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               clear2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(rule ss(1)[unfolded One_nat_def])?›)
        apply (all ‹(rule bwe_intro, assumption)?›)
        apply (all ‹(erule bw_valid_h[OF pre] bm2_valid_h bw_facts(7)[OF pre])?›)
        apply (all ‹(erule SL[THEN conjunct1] SL[THEN conjunct2, THEN conjunct1] SL[THEN conjunct2, THEN conjunct2],
                     assumption)?›)
        apply (all ‹(erule FL[THEN conjunct1] FL[THEN conjunct2, THEN conjunct1] FL[THEN conjunct2, THEN conjunct2])?›)
        done
    qed
    done
qed


section ‹Preservation of disjoint vectors and heaps›

text ‹Every outcome of ‹ms_heap_build› changes memory only inside the heap's
  old footprint and a region of stack bytes and bytes untyped in ‹s›.  So any
  vector (of an instance whose struct and element sizes exceed one byte; this
  holds for all five instances, and ‹ns› itself is such a vector) and any
  other heap whose footprint avoids the heap's survives.›

lemma build_post_frame:
  assumes "if C then r = Result 0 ∧ t = s else build_ok s h ws HS IX n r t"
  shows "∃B. lframe (heap_fp s h ∪ B) s t ∧ sfresh s (heap_fp s h) B"
proof (cases C)
  case True then show ?thesis using assms by (auto intro!: exI[of _ "{}"])
next
  case False
  then have b: "build_ok s h ws HS IX n r t" using assms by simp
  show ?thesis
  proof (cases "r = Result 1")
    case True then show ?thesis using b by (auto simp: build_ok_def)
  next
    case False
    then obtain B where "lframe B s t" "sfresh s {} B" using b by (auto simp: build_ok_def)
    then show ?thesis by (intro exI[of _ B] conjI) (auto elim: lframe_mono sfresh_mono)
  qed
qed

context vec_inst
begin

lemma ms_heap_build'_other:
  assumes a: "heap_rep s h (HS, IX)" "int.rep s ns ws" "int.fp s ns ∩ heap_fp s h = {}"
             "heap_cmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
      and sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  shows "ms_heap_build' h ns ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have w2: "heap_fp s h ∩ fp s w = {}" using w(2) by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_heap_build'_spec[OF a]])
    subgoal for r t
      using build_post_frame[of "fst (hfields s h) = NULL" r t s h ws HS IX n] rep_frame_sfresh[OF w(1) _ _ w2 sz]
      by blast
    done
qed

end

lemma ms_heap_build'_other_heap:
  assumes a: "heap_rep s h (HS, IX)" "int.rep s ns ws" "int.fp s ns ∩ heap_fp s h = {}"
             "heap_cmp_ok s h n" "length IX ≤ n"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}"
  shows "ms_heap_build' h ns ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_build'_spec[OF a]])
  subgoal for r t
    using build_post_frame[of "fst (hfields s h) = NULL" r t s h ws HS IX n] heap_rep_frame_sfresh[OF o(1) _ _ o(2)]
    by blast
  done


end
