theory Arena_Rep
  imports Vectors "../theories/Implication_Graph"
begin

section ‹Stack-free bytes›

text ‹AutoCorres2 allocates address-taken locals (‹MsClause clause› in
  ‹ms_arena_alloc›, ‹MsCRef relocated› in ‹ms_arena_reloc›) in stack-free
  bytes, which are typed as ‹stack_byte› roots.  Such bytes belong to no
  object of a larger type, so no footprint of a representation predicate
  meets them.  ‹sfresh s F B›: every byte of ‹B› is in ‹F›, untyped, or
  stack-free in ‹s› (‹fresh_in› extended by the stack).›

lemma ptr_valid_stack_free_disj:
  fixes p :: "'a::mem_type ptr"
  assumes v: "PTR_VALID('a) d p" and sz: "1 < size_of TYPE('a)"
  shows "ptr_span p ∩ stack_free d = {}"
proof (rule ccontr)
  assume "ptr_span p ∩ stack_free d ≠ {}"
  then obtain x where x: "x ∈ ptr_span p" "x ∈ stack_free d" by blast
  obtain r a where r: "valid_root_footprint d a r" "ptr_span p ⊆ {a ..+ size_td r}"
    by (rule ptr_valid_witness[OF v]) blast
  have sb: "valid_root_footprint d x (typ_uinfo_t TYPE(stack_byte))"
    using x(2) by (simp add: stack_free_def root_ptr_valid_def)
  have "x ∈ {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
    by (rule intvl_self) (simp add: size_of_tag[symmetric])
  then have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
    using x(1) r(2) by (auto simp: disjnt_def)
  then have ar: "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)"
    using valid_root_footprint_disjnt_or_eq[OF r(1) sb] by blast
  have "size_td (typ_uinfo_t TYPE(stack_byte)) = 1"
    by (simp add: size_of_tag[symmetric])
  then have sub: "ptr_span p ⊆ {x}" using r(2) ar by (simp add: intvl_def)
  have p1: "ptr_val p + of_nat 1 ∈ ptr_span p"
    by (rule intvlI) (use sz in simp)
  have "ptr_val p ∈ {x}" using sub ptr_span_self[of p] by blast
  moreover have "ptr_val p + 1 ∈ {x}" using sub p1 by auto
  ultimately show False by simp
qed

lemma root_ptr_valid_stack_free_disj:
  fixes p :: "'a::mem_type ptr"
  shows "root_ptr_valid d p ⟹ 1 < size_of TYPE('a) ⟹ ptr_span p ∩ stack_free d = {}"
  by (rule ptr_valid_stack_free_disj) (auto intro: core.root_ptr_valid_ptr_valid)

definition sfresh :: "lifted_globals ⇒ addr set ⇒ addr set ⇒ bool" where
  "sfresh s F B ≡ ∀x ∈ B. x ∈ F ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"

lemma fresh_in_sfresh: "fresh_in s F B ⟹ sfresh s F B"
  by (auto simp: fresh_in_def sfresh_def)

lemma sfresh_mono: "sfresh s F B ⟹ F ⊆ F' ⟹ B' ⊆ B ⟹ sfresh s F' B'"
  by (auto simp: sfresh_def)

lemma sfresh_Un: "sfresh s F B ⟹ sfresh s F B' ⟹ sfresh s F (B ∪ B')"
  by (auto simp: sfresh_def)

lemma sfresh_empty[simp]: "sfresh s F {}"
  by (simp add: sfresh_def)

lemma sfresh_self: "B ⊆ F ⟹ sfresh s F B"
  by (auto simp: sfresh_def)

text ‹Frame of a footprint that is typed and avoids stack bytes.›
lemma frame_sfresh_disj:
  assumes "sfresh s F B" "F ∩ X = {}" "∀x∈X. fst (heap_typing s x)"
          "X ∩ stack_free (heap_typing s) = {}"
  shows "(F ∪ B) ∩ X = {}"
  using assms by (auto simp: sfresh_def)

context vec_inst
begin

lemma rep_stack_disj:
  assumes rep: "rep s v xs" and sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  shows "fp s v ∩ stack_free (heap_typing s) = {}"
proof -
  have "ptr_span v ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj[OF rep_valid[OF rep] sz(1)])
  moreover have "blk s v ∩ stack_free (heap_typing s) = {}"
  proof -
    { fix x assume x: "x ∈ blk s v" "x ∈ stack_free (heap_typing s)"
      then obtain i where i: "i < unat (vcap s v)" "x ∈ ptr_span (vdata s v +⇩p int i)"
        unfolding blk_def using blk_in_cell by blast
      have "ptr_span (vdata s v +⇩p int i) ∩ stack_free (heap_typing s) = {}"
        by (rule root_ptr_valid_stack_free_disj[OF _ sz(2)]) (use rep_cells[OF rep] i in blast)
      then have False using i x by blast }
    then show ?thesis by blast
  qed
  ultimately show ?thesis by (auto simp: fp_def)
qed

lemma rep_frame_sfresh:
  assumes rep: "rep s w ys" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
  assumes dis: "F ∩ fp s w = {}" and sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  shows "rep t w ys ∧ fp t w = fp s w ∧ B ∩ fp t w = {}"
proof -
  have A: "(F ∪ B) ∩ fp s w = {}"
    by (rule frame_sfresh_disj[OF fresh dis]) (use rep_typed[OF rep] rep_stack_disj[OF rep sz] in auto)
  show ?thesis using rep_frame[OF rep fr A] A by auto
qed

text ‹A vector struct copied to another (valid) place still owns the same
  block, provided the block itself was not touched.›
lemma rep_move:
  assumes rep: "rep s v xs" and fr: "lframe A s t" and dis: "A ∩ blk s v = {}"
  assumes valid: "IS_VALID('v) t v'" and vw: "vdata t v' = vdata s v" "vsize t v' = vsize s v" "vcap t v' = vcap s v"
  assumes dj: "ptr_span v' ∩ blk s v = {}"
  shows "rep t v' xs ∧ blk t v' = blk s v"
proof -
  have blk: "blk t v' = blk s v" by (simp add: blk_def vw)
  have cells: "⋀i. i < unat (vcap s v) ⟹ ptr_span (vdata s v +⇩p int i) ∩ A = {}"
    using dis rep_cell_span by fastforce
  have root: "⋀i. i < unat (vcap s v) ⟹ root_ptr_valid (heap_typing t) (vdata s v +⇩p int i)"
  proof -
    fix i assume i: "i < unat (vcap s v)"
    have "∀a ∈ ptr_span (vdata s v +⇩p int i). heap_typing t a = heap_typing s a"
      using cells[OF i] lframe_typing_out[OF fr] by blast
    then show "root_ptr_valid (heap_typing t) (vdata s v +⇩p int i)"
      using root_ptr_valid_frame rep_cells[OF rep] i by blast
  qed
  have vals: "⋀i. i < length xs ⟹ cval t (cc (vdata s v +⇩p int i)) = xs ! i"
  proof -
    fix i assume i: "i < length xs"
    then have "i < unat (vcap s v)" using rep_cap[OF rep] by simp
    then have "ptr_span (cc (vdata s v +⇩p int i)) ∩ A = {}" using cells by (simp add: span_cc)
    then show "cval t (cc (vdata s v +⇩p int i)) = xs ! i"
      using cval_frame[OF fr] rep_cell_val[OF rep i] by simp
  qed
  have gh: "vdata s v ≠ NULL ⟹ ghost'state_'' t (ptr_val (vdata s v)) = ghost'state_'' s (ptr_val (vdata s v))"
  proof -
    assume "vdata s v ≠ NULL"
    then have "ptr_val (vdata s v) ∉ A" using rep_data_in_blk[OF rep] dis by auto
    then show ?thesis using fr by (simp add: lframe_def)
  qed
  have B: "if vdata t v' = NULL then vcap t v' = 0
           else 0 < unat (vcap t v') ∧
                ghost'state_'' t (ptr_val (vdata t v')) = Some (unat (vcap t v') * size_of TYPE('e)) ∧
                (∀i < unat (vcap t v'). root_ptr_valid (heap_typing t) (vdata t v' +⇩p int i))"
  proof (cases "vdata s v = NULL")
    case True then show ?thesis using rep unfolding vw by (simp add: rep_def)
  next
    case False then show ?thesis using rep root gh unfolding vw by (simp add: rep_def)
  qed
  have "rep t v' xs"
    unfolding rep_def
    using valid B rep_len[OF rep] rep_cap[OF rep] rep_bound[OF rep] vals dj
    unfolding vw blk by simp
  then show ?thesis using blk by simp
qed

end

section ‹Derived heaps of the arena structs›

lemma arena_slots_span:
  "ptr_span (PTR(MsAllocation_C ptr) &(p→[''slots_C''])) ⊆ ptr_span (p::MsArena_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsAllocation_C ptr" and p=p and f="[''slots_C'']"]
  by simp

lemma alloc_clause_span:
  "ptr_span (PTR(MsClause_C) &(p→[''clause_C''])) ⊆ ptr_span (p::MsAllocation_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsClause_C" and p=p and f="[''clause_C'']"]
  by simp

lemma clause_lits_span:
  "ptr_span (PTR(MsIntVec_C) &(p→[''literals_C''])) ⊆ ptr_span (p::MsClause_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsIntVec_C" and p=p and f="[''literals_C'']"]
  by simp

lemma heap_MsArena_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsArena_C t p = heap_MsArena_C s p"
proof -
  have "ptr_span (PTR(MsAllocation_C ptr) &(p→[''slots_C''])) ∩ A = {}"
    using arena_slots_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsArena_C_def lframe_def heaps_agree_def)
qed

lemma heap_MsClause_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsClause_C t p = heap_MsClause_C s p"
proof -
  have "ptr_span (PTR(MsIntVec_C) &(p→[''literals_C''])) ∩ A = {}"
    using clause_lits_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsClause_C_def lframe_def heaps_agree_def)
qed

lemma heap_MsAllocation_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsAllocation_C t p = heap_MsAllocation_C s p"
proof -
  have "ptr_span (PTR(MsClause_C) &(p→[''clause_C''])) ∩ A = {}"
    using alloc_clause_span[of p] assms(2) by blast
  then show ?thesis
    using assms heap_MsClause_C_lframe[OF assms(1)]
    by (simp add: heap_MsAllocation_C_def lframe_def heaps_agree_def)
qed

lemma lframe_heap_MsArena_C_map0: "lframe (ptr_span p) s (heap_MsArena_C_map p f s)"
  unfolding heap_MsArena_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF arena_slots_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma lframe_heap_MsArena_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsArena_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsArena_C_map0])

lemma lframe_heap_MsClause_C_map0: "lframe (ptr_span p) s (heap_MsClause_C_map p f s)"
  unfolding heap_MsClause_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF clause_lits_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma lframe_heap_MsClause_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsClause_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsClause_C_map0])

lemma lframe_dedicated_alloc0:
  "lframe (ptr_span p) s (dedicated_heap_MsAllocation_C_update (upd_fun p g) s)"
  unfolding lframe_def heaps_agree_def
  using ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma lframe_heap_MsAllocation_C_map0: "lframe (ptr_span p) s (heap_MsAllocation_C_map p f s)"
  unfolding heap_MsAllocation_C_map_def
  by (rule lframe_mono[OF lframe_trans[OF lframe_dedicated_alloc0 lframe_heap_MsClause_C_map0]])
     (use alloc_clause_span[of p] in auto)

lemma lframe_heap_MsAllocation_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsAllocation_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsAllocation_C_map0])

section ‹The slot table as a vector›

interpretation alloc: vec_inst
  "λs a. slots_C (heap_MsArena_C s a)" "λs a. count_C (heap_MsArena_C s a)"
  "λs a. MsArena_C.capacity_C (heap_MsArena_C s a)" heap_MsAllocation_C "λq. q"
  apply unfold_locales
  subgoal by (simp add: heap_MsArena_C_lframe)
  subgoal by (erule (1) heap_MsAllocation_C_lframe)
  subgoal by (erule heap_MsAllocation_C.read_commutes)
  by simp_all

definition realloc_allocations_L :: "MsAllocation_C ptr ⇒ 64 word ⇒ (unit, MsAllocation_C ptr, lifted_globals) spec_monad" where
  "realloc_allocations_L p n ≡ exec_concrete lift_global_heap (ms_realloc_allocations' p n)"
definition free_allocations_L :: "MsAllocation_C ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_allocations_L p ≡ exec_concrete lift_global_heap (ms_free_allocations' p)"

lemmas fold_allocations_L = realloc_allocations_L_def[symmetric] free_allocations_L_def[symmetric]

lemma realloc_allocations_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ alloc.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_allocations_L p n ∙ s ⦃Q⦄"
  unfolding realloc_allocations_L_def ms_realloc_allocations'_def
  by (rule alloc.realloc_lifted) (auto simp: alloc.realloc_post_def)

lemma free_allocations_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. alloc.free_post p s t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ⦃Q⦄"
  unfolding free_allocations_L_def ms_free_allocations'_def by (rule alloc.free_lifted)

section ‹Clauses›

abbreviation lits_of :: "MsClause_C ptr ⇒ MsIntVec_C ptr" where
  "lits_of c ≡ PTR(MsIntVec_C) &(c→[''literals_C''])"

abbreviation clause_of :: "MsAllocation_C ptr ⇒ MsClause_C ptr" where
  "clause_of q ≡ PTR(MsClause_C) &(q→[''clause_C''])"

text ‹Literal values fit in a C ‹int›.›
definition lits_ok :: "int list ⇒ bool" where
  "lits_ok ls ≡ ∀l∈set ls. - 2147483648 ≤ l ∧ l ≤ 2147483647"

text ‹‹clause_rep s c K› (INVARIANTS.md 1.3).  The literal vector stores the
  32-bit words of the literals.  ‹learnt› is only tested (‹≠ 0›), and
  ‹ms_arena_reloc› copies the stored byte, so it is represented by
  ‹≠ 0›; ‹has_extra› is cast to ‹uint32_t› in ‹ms_arena_free›, so it is
  exactly 0 or 1.›
definition clause_fields :: "MsClause_C ⇒ cval ⇒ bool" where
  "clause_fields x cv ≡
     (learnt_C x ≠ 0) = c_learnt cv ∧ has_extra_C x = (if c_xtra cv then 1 else 0) ∧
     mark_C x = c_mark cv ∧
     MsRealF_C.bits_C (MsClause_C'extra_C'struct.activity_C (extra_C x)) = c_act cv ∧
     abstraction_C (extra_C x) = c_absw cv"

definition clause_rep :: "lifted_globals ⇒ MsClause_C ptr ⇒ cval ⇒ bool" where
  "clause_rep s c cv ≡
     IS_VALID(MsClause_C) s c ∧ int.rep s (lits_of c) (map word_of_int (c_lits cv)) ∧ lits_ok (c_lits cv) ∧
     ptr_span c ∩ int.blk s (lits_of c) = {} ∧ clause_fields (heap_MsClause_C s c) cv"

definition clause_fp :: "lifted_globals ⇒ MsClause_C ptr ⇒ addr set" where
  "clause_fp s c ≡ ptr_span c ∪ int.blk s (lits_of c)"

lemma clause_rep_valid: "clause_rep s c cv ⟹ IS_VALID(MsClause_C) s c"
  by (simp add: clause_rep_def)

lemma clause_rep_lits: "clause_rep s c cv ⟹ int.rep s (lits_of c) (map word_of_int (c_lits cv))"
  by (simp add: clause_rep_def)

lemma int_fp_lits_sub: "int.fp s (lits_of c) ⊆ clause_fp s c"
  using clause_lits_span[of c] by (auto simp: int.fp_def clause_fp_def)

lemma clause_rep_frame:
  assumes rep: "clause_rep s c cv" and fr: "lframe A s t" and dis: "A ∩ clause_fp s c = {}"
  shows "clause_rep t c cv ∧ clause_fp t c = clause_fp s c ∧ int.blk t (lits_of c) = int.blk s (lits_of c)"
proof -
  have sc: "ptr_span c ∩ A = {}" using dis by (auto simp: clause_fp_def)
  have dl: "A ∩ int.fp s (lits_of c) = {}" using dis int_fp_lits_sub[of s c] by blast
  note r = int.rep_frame[OF clause_rep_lits[OF rep] fr dl]
  have v: "IS_VALID(MsClause_C) t c" using lframe_valid[OF fr sc] clause_rep_valid[OF rep] by simp
  have h: "heap_MsClause_C t c = heap_MsClause_C s c" by (rule heap_MsClause_C_lframe[OF fr sc])
  show ?thesis using rep r v h by (simp add: clause_rep_def clause_fp_def)
qed

lemma clause_rep_typed: "clause_rep s c cv ⟹ x ∈ clause_fp s c ⟹ fst (heap_typing s x)"
  using int.rep_typed[OF clause_rep_lits] ptr_valid_typed[OF clause_rep_valid]
  by (fastforce simp: clause_fp_def int.fp_def)

lemma clause_rep_stack_disj: "clause_rep s c cv ⟹ clause_fp s c ∩ stack_free (heap_typing s) = {}"
  using int.rep_stack_disj[OF clause_rep_lits] ptr_valid_stack_free_disj[OF clause_rep_valid]
  by (fastforce simp: clause_fp_def int.fp_def)

lemma clause_rep_frame_sfresh:
  assumes rep: "clause_rep s c cv" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
  assumes dis: "F ∩ clause_fp s c = {}"
  shows "clause_rep t c cv ∧ clause_fp t c = clause_fp s c ∧ B ∩ clause_fp t c = {}"
proof -
  have A: "(F ∪ B) ∩ clause_fp s c = {}"
    by (rule frame_sfresh_disj[OF fresh dis])
       (use clause_rep_typed[OF rep] clause_rep_stack_disj[OF rep] in auto)
  show ?thesis using clause_rep_frame[OF rep fr A] A by auto
qed

section ‹Slots and the arena (INVARIANTS.md 1.4)›

definition slot_fields :: "MsAllocation_C ⇒ aslot ⇒ bool" where
  "slot_fields x S ≡
     MsAllocation_C.reference_C x = s_ref S ∧ unat (allocated_words_C x) = s_aw S ∧
     (freed_C x ≠ 0) = s_freed S ∧ (relocated_C x ≠ 0) = s_reloced S ∧
     relocation_C x = s_reloc S ∧ ptr_val (relocation_owner_C x) = s_owner S"

definition slot_rep :: "lifted_globals ⇒ MsAllocation_C ptr ⇒ aslot ⇒ bool" where
  "slot_rep s q S ≡ clause_rep s (clause_of q) (s_cl S) ∧ slot_fields (heap_MsAllocation_C s q) S"

abbreviation aslots :: "lifted_globals ⇒ MsArena_C ptr ⇒ MsAllocation_C ptr" where
  "aslots s a ≡ slots_C (heap_MsArena_C s a)"

abbreviation acount :: "lifted_globals ⇒ MsArena_C ptr ⇒ nat" where
  "acount s a ≡ unat (count_C (heap_MsArena_C s a))"

abbreviation acell :: "lifted_globals ⇒ MsArena_C ptr ⇒ nat ⇒ MsAllocation_C ptr" where
  "acell s a j ≡ aslots s a +⇩p int j"

text ‹Literal block owned by slot ‹j›.›
definition lblk :: "lifted_globals ⇒ MsArena_C ptr ⇒ nat ⇒ addr set" where
  "lblk s a j ≡ int.blk s (lits_of (clause_of (acell s a j)))"

definition arena_fp :: "lifted_globals ⇒ MsArena_C ptr ⇒ addr set" where
  "arena_fp s a ≡ alloc.fp s a ∪ (⋃j<acount s a. lblk s a j)"

text ‹‹arena_rep s a A›: the slot table is an ‹MsAllocation› vector (struct
  at ‹a›, block of ‹capacity› root cells owned through the ghost table), the
  first ‹count› cells represent the slots of ‹A›, every slot's clause owns
  its literal block, and the literal blocks are pairwise disjoint and
  disjoint from the struct and the table.›
definition arena_rep :: "lifted_globals ⇒ MsArena_C ptr ⇒ arena_abs ⇒ bool" where
  "arena_rep s a A ≡
     (∃cs. alloc.rep s a cs) ∧ acount s a = length (a_slots A) ∧
     unat (words_C (heap_MsArena_C s a)) = a_words A ∧
     unat (wasted_C (heap_MsArena_C s a)) = a_wasted A ∧
     (extra_clause_field_C (heap_MsArena_C s a) ≠ 0) = a_xfield A ∧
     (∀j<length (a_slots A). slot_rep s (acell s a j) (a_slots A ! j)) ∧
     (∀j<length (a_slots A). lblk s a j ∩ alloc.fp s a = {}) ∧
     (∀j<length (a_slots A). ∀k<length (a_slots A). j ≠ k ⟶ lblk s a j ∩ lblk s a k = {})"

lemma arena_rep_alloc: "arena_rep s a A ⟹ ∃cs. alloc.rep s a cs"
  by (simp add: arena_rep_def)

lemma arena_rep_count: "arena_rep s a A ⟹ acount s a = length (a_slots A)"
  by (simp add: arena_rep_def)

lemma arena_rep_slot: "arena_rep s a A ⟹ j < length (a_slots A) ⟹ slot_rep s (acell s a j) (a_slots A ! j)"
  by (simp add: arena_rep_def)

lemma arena_rep_valid: "arena_rep s a A ⟹ IS_VALID(MsArena_C) s a"
  using alloc.rep_valid by (auto simp: arena_rep_def)

lemma arena_rep_cap: "arena_rep s a A ⟹ length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))"
  using alloc.rep_cap alloc.rep_len by (fastforce simp: arena_rep_def)

lemma arena_cell_valid:
  "arena_rep s a A ⟹ j < unat (MsArena_C.capacity_C (heap_MsArena_C s a)) ⟹ IS_VALID(MsAllocation_C) s (acell s a j)"
  using alloc.rep_cell_valid by (fastforce simp: arena_rep_def)

lemma arena_cell_span:
  "j < unat (MsArena_C.capacity_C (heap_MsArena_C s a)) ⟹ ptr_span (acell s a j) ⊆ alloc.blk s a"
  by (rule alloc.rep_cell_span)

lemma lblk_sub_fp: "j < acount s a ⟹ lblk s a j ⊆ arena_fp s a"
  by (auto simp: arena_fp_def)

lemma alloc_fp_sub: "alloc.fp s a ⊆ arena_fp s a"
  by (auto simp: arena_fp_def)

lemma arena_span_sub: "ptr_span a ⊆ arena_fp s a"
  by (auto simp: arena_fp_def alloc.fp_def)

lemma slot_clause_fp:
  assumes "arena_rep s a A" "j < length (a_slots A)"
  shows "clause_fp s (clause_of (acell s a j)) ⊆ arena_fp s a"
proof -
  have c: "j < unat (MsArena_C.capacity_C (heap_MsArena_C s a))" using assms arena_rep_cap by fastforce
  have "ptr_span (clause_of (acell s a j)) ⊆ alloc.fp s a"
    using alloc_clause_span[of "acell s a j"] arena_cell_span[OF c] by (auto simp: alloc.fp_def)
  moreover have "int.blk s (lits_of (clause_of (acell s a j))) ⊆ arena_fp s a"
    using lblk_sub_fp[of j s a] assms arena_rep_count by (fastforce simp: lblk_def)
  ultimately show ?thesis using alloc_fp_sub[of s a] by (auto simp: clause_fp_def)
qed

lemma arena_rep_typed:
  assumes rep: "arena_rep s a A" and x: "x ∈ arena_fp s a"
  shows "fst (heap_typing s x)"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  show ?thesis
  proof (cases "x ∈ alloc.fp s a")
    case True then show ?thesis using alloc.rep_typed[OF cs] by blast
  next
    case False
    then obtain j where j: "j < length (a_slots A)" "x ∈ lblk s a j"
      using x arena_rep_count[OF rep] by (auto simp: arena_fp_def)
    have "x ∈ clause_fp s (clause_of (acell s a j))" using j(2) by (simp add: lblk_def clause_fp_def)
    then show ?thesis using clause_rep_typed arena_rep_slot[OF rep j(1)] by (auto simp: slot_rep_def)
  qed
qed

lemma arena_rep_stack_disj:
  assumes rep: "arena_rep s a A"
  shows "arena_fp s a ∩ stack_free (heap_typing s) = {}"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have "alloc.fp s a ∩ stack_free (heap_typing s) = {}" by (rule alloc.rep_stack_disj[OF cs]) simp_all
  moreover have "lblk s a j ∩ stack_free (heap_typing s) = {}" if "j < length (a_slots A)" for j
    using clause_rep_stack_disj arena_rep_slot[OF rep that]
    by (fastforce simp: slot_rep_def lblk_def clause_fp_def)
  ultimately show ?thesis using arena_rep_count[OF rep] by (fastforce simp: arena_fp_def)
qed

lemma slot_rep_frame:
  assumes rep: "slot_rep s q S" and fr: "lframe A s t"
  assumes dis: "A ∩ (ptr_span q ∪ int.blk s (lits_of (clause_of q))) = {}"
  shows "slot_rep t q S ∧ int.blk t (lits_of (clause_of q)) = int.blk s (lits_of (clause_of q))"
proof -
  have sq: "ptr_span q ∩ A = {}" using dis by blast
  have "A ∩ clause_fp s (clause_of q) = {}"
    using dis alloc_clause_span[of q] by (auto simp: clause_fp_def)
  note c = clause_rep_frame[OF conjunct1[OF rep[unfolded slot_rep_def]] fr this]
  have h: "heap_MsAllocation_C t q = heap_MsAllocation_C s q" by (rule heap_MsAllocation_C_lframe[OF fr sq])
  show ?thesis using rep c h by (simp add: slot_rep_def)
qed

lemma arena_rep_frame:
  assumes rep: "arena_rep s a A" and fr: "lframe X s t" and dis: "X ∩ arena_fp s a = {}"
  shows "arena_rep t a A ∧ arena_fp t a = arena_fp s a"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have da: "X ∩ alloc.fp s a = {}" using dis alloc_fp_sub[of s a] by blast
  note ar = alloc.rep_frame[OF cs fr da]
  have sa: "ptr_span a ∩ X = {}" using da by (auto simp: alloc.fp_def)
  have h: "heap_MsArena_C t a = heap_MsArena_C s a" by (rule heap_MsArena_C_lframe[OF fr sa])
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have sl: "slot_rep t (acell s a j) (a_slots A ! j) ∧ lblk t a j = lblk s a j" if j: "j < length (a_slots A)" for j
  proof -
    have "X ∩ (ptr_span (acell s a j) ∪ int.blk s (lits_of (clause_of (acell s a j)))) = {}"
      using da arena_cell_span[of j s a] cap j dis lblk_sub_fp[of j s a] arena_rep_count[OF rep]
      by (fastforce simp: alloc.fp_def lblk_def)
    note r = slot_rep_frame[OF arena_rep_slot[OF rep j] fr this]
    then show ?thesis using h by (simp add: lblk_def)
  qed
  have "arena_rep t a A"
    unfolding arena_rep_def
    using ar rep sl h by (auto simp: arena_rep_def)
  moreover have "arena_fp t a = arena_fp s a"
    using ar sl h arena_rep_count[OF rep] by (auto simp: arena_fp_def)
  ultimately show ?thesis by simp
qed

lemma arena_rep_frame_sfresh:
  assumes rep: "arena_rep s a A" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
  assumes dis: "F ∩ arena_fp s a = {}"
  shows "arena_rep t a A ∧ arena_fp t a = arena_fp s a ∧ B ∩ arena_fp t a = {}"
proof -
  have X: "(F ∪ B) ∩ arena_fp s a = {}"
    by (rule frame_sfresh_disj[OF fresh dis]) (use arena_rep_typed[OF rep] arena_rep_stack_disj[OF rep] in auto)
  show ?thesis using arena_rep_frame[OF rep fr X] X by auto
qed

section ‹Clause pointers (‹cpt›)›

definition cpt :: "lifted_globals ⇒ MsArena_C ptr ⇒ arena_abs ⇒ 32 word ⇒ MsClause_C ptr" where
  "cpt s a A r ≡ clause_of (acell s a (aidx A r))"

lemma arena_rep_cpt:
  assumes "arena_rep s a A" "arena_wf A" "r ∈ arefs A"
  shows "clause_rep s (cpt s a A r) (aclause A r)" "clause_fp s (cpt s a A r) ⊆ arena_fp s a"
  using arena_rep_slot[OF assms(1) aidx_props(1)[OF assms(2,3)]]
        slot_clause_fp[OF assms(1) aidx_props(1)[OF assms(2,3)]]
  by (auto simp: cpt_def aclause_def slot_rep_def)

end
