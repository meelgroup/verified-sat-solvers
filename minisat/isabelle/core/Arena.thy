theory Arena
  imports Arena_Rep
begin

section ‹Clause-level helpers›

lemma valid_lits: "IS_VALID(MsClause_C) s c ⟹ IS_VALID(MsIntVec_C) s (PTR(MsIntVec_C) &(c→[''literals_C'']))"
  apply (erule core.ptr_valid_addressable_field_field_lvalue)
  apply (simp add: core.addressable_field_exec)
  done

lemma valid_clause: "IS_VALID(MsAllocation_C) s q ⟹ IS_VALID(MsClause_C) s (PTR(MsClause_C) &(q→[''clause_C'']))"
  apply (erule core.ptr_valid_addressable_field_field_lvalue)
  apply (simp add: core.addressable_field_exec)
  done

lemma clause_map_simps[simp]:
  "heap_w32 (heap_MsClause_C_map c f s) = heap_w32 s"
  "heap_typing (heap_MsClause_C_map c f s) = heap_typing s"
  "ghost'state_'' (heap_MsClause_C_map c f s) = ghost'state_'' s"
  by (simp_all add: heap_MsClause_C_map_def)

lemma clause_map_ivec[simp]:
  "heap_MsIntVec_C (heap_MsClause_C_map c f s) =
     (heap_MsIntVec_C s)(lits_of c := literals_C (f (heap_MsClause_C s c)))"
  by (simp add: heap_MsClause_C_map_def) (simp add: fun_eq_iff)

lemma int_rep_cong:
  "heap_MsIntVec_C t = heap_MsIntVec_C s ⟹ heap_w32 t = heap_w32 s ⟹ heap_typing t = heap_typing s ⟹
   ghost'state_'' t = ghost'state_'' s ⟹ int.rep t v xs = int.rep s v xs ∧ int.blk t v = int.blk s v"
  by (simp add: int.rep_def int.blk_def)

lemma lits_heap: "literals_C (heap_MsClause_C s c) = heap_MsIntVec_C s (lits_of c)"
  by (simp add: heap_MsClause_C_def)

lemma clause_rep_map:
  assumes rep: "clause_rep s c cv"
  assumes l: "literals_C (f (heap_MsClause_C s c)) = literals_C (heap_MsClause_C s c)"
  assumes fl: "clause_fields (f (heap_MsClause_C s c)) cv'" and ls: "c_lits cv' = c_lits cv"
  shows "clause_rep (heap_MsClause_C_map c f s) c cv' ∧
         clause_fp (heap_MsClause_C_map c f s) c = clause_fp s c ∧
         int.blk (heap_MsClause_C_map c f s) (lits_of c) = int.blk s (lits_of c)"
proof -
  let ?t = "heap_MsClause_C_map c f s"
  have h: "heap_MsIntVec_C ?t = heap_MsIntVec_C s" using l by (simp add: lits_heap)
  note cg = int_rep_cong[OF h, simplified]
  have "heap_MsClause_C ?t c = f (heap_MsClause_C s c)" by (simp add: heap_MsClause_C.read_write_same)
  then show ?thesis using rep fl ls cg by (simp add: clause_rep_def clause_fp_def)
qed

lemma Result_eq_Exception: "Result a = Exception e ⟷ e = default ∧ a = undefined"
  by (metis Exception_eq_Result)

section ‹Clause functions›

definition calc_ok :: "int list ⇒ bool" where
  "calc_ok ls ≡ ls = [-2] ∨ (∀l∈set ls. 0 ≤ l)"

definition absw_of :: "int list ⇒ 32 word" where
  "absw_of ls ≡ if ls = [-2] then 0x80000000 else clause_abstraction ls"

lemma sint_woi:
  "- 2147483648 ≤ l ⟹ l ≤ 2147483647 ⟹ sint (word_of_int l :: 32 word) = l"
  by (simp add: sint_of_int_eq)

lemma unat_woi: "0 ≤ l ⟹ l ≤ 2147483647 ⟹ unat (word_of_int l :: 32 word) = nat l"
  by (simp add: unat_of_int)

lemma and1F: "unat (x AND (0x1F::32 word)) = unat x mod 32"
proof -
  have "(x AND (0x1F::32 word)) = x mod 32" using word_mod_2p_is_mask[of 5 x] by (simp add: mask_def)
  then show ?thesis by (simp add: unat_mod)
qed

lemma abs_bit:
  assumes "0 ≤ l" "l ≤ 2147483647"
  shows "(2::32 word) ^ unat (((word_of_int l :: 32 word) >> 1) AND 0x1F) = push_bit (nat l div 2 mod 32) 1"
proof -
  have "unat (((word_of_int l :: 32 word) >> 1) AND 0x1F) = nat l div 2 mod 32"
  proof -
    have "unat ((word_of_int l :: 32 word) >> 1) = nat l div 2" by (simp add: shiftr_div_2n' unat_woi[OF assms])
    then show ?thesis using and1F[of "(word_of_int l :: 32 word) >> 1"] by simp
  qed
  then show ?thesis by (simp add: push_bit_of_1)
qed

lemma and_1F_lt: "(x::32 word) AND 0x1F < 0x20"
  by (rule le_less_trans[OF word_and_le1]) simp

lemma clause_abstraction_snoc:
  "clause_abstraction (xs @ [x]) = clause_abstraction xs OR push_bit (nat x div 2 mod 32) 1"
  by (simp add: clause_abstraction_def)

text ‹Facts about the literal vector of a represented clause.›
lemma clause_cells:
  assumes rep: "clause_rep s c cv"
  shows "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) = length (c_lits cv)"
    "⋀i. i < length (c_lits cv) ⟹ IS_VALID(32 word) s
          (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p int i))"
    "⋀i. i < length (c_lits cv) ⟹ heap_w32 s
          (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p int i)) =
          word_of_int (c_lits cv ! i)"
    "⋀i. i < length (c_lits cv) ⟹ - 2147483648 ≤ c_lits cv ! i ∧ c_lits cv ! i ≤ 2147483647"
proof -
  have r: "int.rep s (lits_of c) (map word_of_int (c_lits cv))" and ok: "lits_ok (c_lits cv)"
    using rep by (simp_all add: clause_rep_def)
  show "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s c))) = length (c_lits cv)"
    using int.rep_len[OF r] by (simp add: lits_heap)
  fix i assume i: "i < length (c_lits cv)"
  show "IS_VALID(32 word) s
          (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p int i))"
    using int.rep_cell_valid[OF r, of i] int.rep_cap[OF r] i by (simp add: lits_heap)
  show "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s c)) +⇩p int i)) =
          word_of_int (c_lits cv ! i)"
    using int.rep_cell_val[OF r, of i] i by (simp add: lits_heap)
  show "- 2147483648 ≤ c_lits cv ! i ∧ c_lits cv ! i ≤ 2147483647"
    using ok i by (auto simp: lits_ok_def)
qed

lemma word_of_int_eq_m2:
  "- 2147483648 ≤ l ⟹ l ≤ 2147483647 ⟹ ((word_of_int l :: 32 word) = 0xFFFFFFFE) = (l = -2)"
proof
  assume l: "- 2147483648 ≤ l" "l ≤ 2147483647" "(word_of_int l :: 32 word) = 0xFFFFFFFE"
  have "sint (word_of_int l :: 32 word) = sint (0xFFFFFFFE :: 32 word)" using l(3) by simp
  then show "l = -2" using sint_woi[OF l(1,2)] by simp
next
  assume "l = -2" then show "(word_of_int l :: 32 word) = 0xFFFFFFFE" by simp
qed

lemma absw_map:
  assumes rep: "clause_rep s c cv"
  shows "clause_rep (heap_MsClause_C_map c (λ_. extra_C_update (abstraction_C_update (λ_. w)) (heap_MsClause_C s c)) s) c
           (cv⦇c_absw := w⦈)"
    "heap_MsClause_C_map c (λ_. extra_C_update (abstraction_C_update (λ_. w)) (heap_MsClause_C s c)) s =
     heap_MsClause_C_map c (extra_C_update (abstraction_C_update (λ_. w))) s"
proof -
  have "clause_fields (heap_MsClause_C s c) cv" using rep by (simp add: clause_rep_def)
  then show "clause_rep (heap_MsClause_C_map c (λ_. extra_C_update (abstraction_C_update (λ_. w)) (heap_MsClause_C s c)) s) c
           (cv⦇c_absw := w⦈)"
    using clause_rep_map[OF rep] by (simp add: clause_fields_def)
  show "heap_MsClause_C_map c (λ_. extra_C_update (abstraction_C_update (λ_. w)) (heap_MsClause_C s c)) s =
     heap_MsClause_C_map c (extra_C_update (abstraction_C_update (λ_. w))) s"
    by (rule heap_MsClause_C.write_cong) simp
qed

lemma ms_clause_calc_abstraction'_spec:
  assumes rep: "clause_rep s c cv"
  shows "ms_clause_calc_abstraction' c ∙ s ⦃λr t.
    if c_xtra cv ∧ ¬ c_learnt cv ∧ calc_ok (c_lits cv)
    then r = Result 1 ∧
         t = heap_MsClause_C_map c (extra_C_update (abstraction_C_update (λ_. absw_of (c_lits cv)))) s ∧
         clause_rep t c (cv⦇c_absw := absw_of (c_lits cv)⦈)
    else r = Result 0 ∧ t = s⦄"
proof -
  let ?ls = "c_lits cv"
  let ?x = "heap_MsClause_C s c"
  let ?d = "MsIntVec_C.data_C (literals_C ?x)"
  let ?n = "MsIntVec_C.size_C (literals_C ?x)"
  note cc = clause_cells[OF rep]
  have fl: "clause_fields ?x cv" using rep by (simp add: clause_rep_def)
  have ex: "(has_extra_C ?x = 0) = (¬ c_xtra cv)" "(learnt_C ?x ≠ 0) = c_learnt cv"
    using fl by (auto simp: clause_fields_def)
  have n: "unat ?n = length ?ls" by (rule cc(1))
  have cellw: "⋀w. unat w < length ?ls ⟹
      heap_w32 s (PTR_COERCE(32 signed word → 32 word) (?d +⇩p uint w)) = word_of_int (?ls ! unat w)"
    using cc(3) by (simp only: uint_nat)
  have validw: "⋀w. unat w < length ?ls ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (?d +⇩p uint w))"
    using cc(2) by (simp only: uint_nat)
  have rng: "⋀w. unat w < length ?ls ⟹ - 2147483648 ≤ ?ls ! unat w ∧ ?ls ! unat w ≤ 2147483647"
    using cc(4) by simp
  have n1: "(?n = 1) = (length ?ls = 1)" using n by (simp add: word_unat_eq_iff)
  have unit: "(?n = 1 ∧ heap_w32 s (PTR_COERCE(32 signed word → 32 word) ?d) = 0xFFFFFFFE) = (?ls = [-2])"
  proof
    assume a: "?n = 1 ∧ heap_w32 s (PTR_COERCE(32 signed word → 32 word) ?d) = 0xFFFFFFFE"
    then have l1: "length ?ls = 1" using n1 by simp
    then have "word_of_int (?ls ! 0) = (0xFFFFFFFE :: 32 word)" using a cc(3)[of 0] by simp
    then have "?ls ! 0 = -2" using word_of_int_eq_m2 cc(4)[of 0] l1 by simp
    then show "?ls = [-2]" using l1 by (cases ?ls) auto
  next
    assume "?ls = [-2]"
    then show "?n = 1 ∧ heap_w32 s (PTR_COERCE(32 signed word → 32 word) ?d) = 0xFFFFFFFE"
      using n1 cc(3)[of 0] by simp
  qed
  have v0: "?n = 1 ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) ?d)"
    using cc(2)[of 0] n1 by simp
  let ?cell = "λi. PTR_COERCE(32 signed word → 32 word) (?d +⇩p uint i)"
  have neg: "⋀i :: 64 word. unat i < length ?ls ⟹ sint (heap_w32 s (?cell i)) < 0 ⟹ ∃l∈set ?ls. l < 0"
    using cellw rng sint_woi by (metis nth_mem)
  have step: "⋀i :: 64 word. unat i < length ?ls ⟹ ¬ sint (heap_w32 s (?cell i)) < 0 ⟹
     0 ≤ ?ls ! unat i ∧ unat (i + 1) = Suc (unat i) ∧
     clause_abstraction (take (unat i) ?ls) OR 2 ^ unat ((heap_w32 s (?cell i) >> 1) AND 0x1F) =
     clause_abstraction (take (unat (i + 1)) ?ls)"
  proof -
    fix i :: "64 word" assume il: "unat i < length ?ls" and q: "¬ sint (heap_w32 s (?cell i)) < 0"
    have i1: "unat (i + 1) = Suc (unat i)"
      using il n unat_lt2p[of ?n] by (subst unat_add_lem[THEN iffD1]) simp_all
    have nn: "0 ≤ ?ls ! unat i" using q cellw[OF il] rng[OF il] sint_woi by force
    have tk: "take (Suc (unat i)) ?ls = take (unat i) ?ls @ [?ls ! unat i]"
      using il by (simp add: take_Suc_conv_app_nth)
    show "0 ≤ ?ls ! unat i ∧ unat (i + 1) = Suc (unat i) ∧
     clause_abstraction (take (unat i) ?ls) OR 2 ^ unat ((heap_w32 s (?cell i) >> 1) AND 0x1F) =
     clause_abstraction (take (unat (i + 1)) ?ls)"
      using nn i1 tk cellw[OF il] abs_bit[OF nn] rng[OF il] by (simp add: clause_abstraction_snoc)
  qed
  show ?thesis
    unfolding ms_clause_calc_abstraction'_def
    apply runs_to_vcg
    subgoal using rep by (simp add: clause_rep_def)
    subgoal using ex by simp
    subgoal using ex by simp
    subgoal using v0 by simp
    subgoal using unit absw_map(2)[OF rep] by (simp add: absw_of_def)
    subgoal using unit absw_map(1)[OF rep] by (simp add: absw_of_def)
    subgoal using ex by simp
    subgoal using ex by simp
    subgoal using unit by (simp add: calc_ok_def)
    subgoal premises p
    proof -
      have px: "c_xtra cv ∧ ¬ c_learnt cv ∧ ?ls ≠ [-2]" using p(1) p(2) p(3) ex unit by blast
      show ?thesis
      apply (rule runs_to_weaken[where Q="λr t. t = s ∧
          ((∃i. r = Result (clause_abstraction ?ls, i)) ∧ (∀l∈set ?ls. 0 ≤ l) ∨
           r = Exn 0 ∧ (∃l∈set ?ls. l < 0))"])
       prefer 2
       apply (elim conjE disjE exE)
        apply (simp only: Result_eq_Result Result_neq_Exn simp_thms all_simps prod.case)
        apply (simp only: runs_to_bind_iff runs_to_modify_iff runs_to_yield_iff)
        subgoal premises q
        proof -
          have ab: "absw_of ?ls = clause_abstraction ?ls" using px by (simp add: absw_of_def)
          have co: "c_xtra cv ∧ ¬ c_learnt cv ∧ calc_ok ?ls" using px q(2) by (simp add: calc_ok_def)
          show ?thesis
            unfolding ab
            using co absw_map[OF rep, of "clause_abstraction ?ls"]
            by (auto simp only: Exn_neq_Result Exn_eq_Exn Result_eq_Result Result_eq_Exception)
        qed
       subgoal premises q
       proof -
         have nc: "calc_ok ?ls = False" using px q(3) by (force simp: calc_ok_def)
         show ?thesis using q(1,2)
           by (auto simp only: nc simp_thms Exn_neq_Result Exn_eq_Exn Result_eq_Result)
       qed
      apply (rule runs_to_whileLoop[where R="measure (λ((a, i), t). length ?ls - unat i)" and
          I="λr t. t = s ∧ ((∃a i. r = Result (a, i) ∧ unat i ≤ length ?ls ∧ (∀k<unat i. 0 ≤ ?ls ! k) ∧
                                   a = clause_abstraction (take (unat i) ?ls)) ∨
                             (r = Exn 0 ∧ (∃l∈set ?ls. l < 0)))"])
      subgoal by simp
      subgoal by (simp add: clause_abstraction_def)
      subgoal premises q for v t
      proof -
        obtain i where vi: "v = (clause_abstraction (take (unat i) ?ls), i)" and t: "t = s"
            and al: "∀k<unat i. 0 ≤ ?ls ! k"
          using q(2) by auto
        have "unat i = length ?ls" using q(1) q(2) n vi by (auto simp: word_less_nat_alt)
        then show ?thesis using al t vi by (auto simp: in_set_conv_nth)
      qed
      subgoal for e t by auto
      subgoal for v t
        apply (elim conjE exE disjE; simp)
        apply runs_to_vcg
        subgoal for i using validw n by (simp add: word_less_nat_alt)
        subgoal for i using neg n by (simp add: word_less_nat_alt)
        subgoal for i using validw n by (simp add: word_less_nat_alt)
        subgoal for i by (rule and_1F_lt)
        subgoal for i using step[of i] n by (simp add: word_less_nat_alt)
        subgoal for i using step[of i] n by (simp add: word_less_nat_alt)
        subgoal for i k using step[of i] n by (auto simp: word_less_nat_alt less_Suc_eq)
        subgoal for i using step[of i] n by (simp add: word_less_nat_alt)
        done
      done
    qed
    done
qed

section ‹Fine frames for operations on an embedded ‹MsIntVec››

text ‹‹vframe A v s t›: apart from the ‹MsIntVec› struct value at ‹v›, the
  state ‹t› differs from ‹s› only inside ‹A›.  Unlike ‹lframe (A ∪ ptr_span v)›,
  this keeps the sibling fields of a struct that contains the vector (the
  scalar fields of an ‹MsClause›, the other fields of an ‹MsAllocation› slot).›
definition vframe :: "addr set ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "vframe A v s t ≡ lframe A s (heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C s v)) t)"

lemma ivec_restore: "heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C t v)) t = t"
  by (cases t) simp

lemma vframe_refl[simp]: "vframe A v s s"
  by (simp add: vframe_def ivec_restore)

lemma vframe_lframe:
  assumes "vframe A v s t" shows "lframe (A ∪ ptr_span v) s t"
proof -
  let ?u = "heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C s v)) t"
  have "t = heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C t v)) ?u" by (cases t) simp
  moreover have "lframe (ptr_span v) ?u (heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C t v)) ?u)"
    by (rule lframe_heap_MsIntVec_C_upd0) simp
  ultimately have "lframe (ptr_span v) ?u t" by (simp add: comp_def ivec_restore)
  then show ?thesis using lframe_trans assms unfolding vframe_def by blast
qed

lemma vframe_ivec_upd: "vframe {} v s (heap_MsIntVec_C_update (λh. h(v := g h)) s)"
  by (simp add: vframe_def comp_def ivec_restore)

lemma lframe_vframe: "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ vframe A v s t"
proof -
  assume fr: "lframe A s t" and d: "ptr_span v ∩ A = {}"
  have "heap_MsIntVec_C t v = heap_MsIntVec_C s v" using fr d by (simp add: lframe_def heaps_agree_def)
  then have "heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C s v)) t = t" using ivec_restore[of v t] by simp
  then show ?thesis using fr by (simp add: vframe_def)
qed

lemma vframe_trans:
  assumes f: "vframe A v s t" and g: "vframe B v t u" shows "vframe (A ∪ B) v s u"
proof -
  let ?r = "λx. heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C s v)) x"
  have f': "lframe A s (?r t)" using f by (simp add: vframe_def)
  have "lframe B t (heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C t v)) u)" using g by (simp add: vframe_def)
  then have "lframe B (?r t) (?r u)"
    unfolding lframe_def heaps_agree_def typing_frame_def by (cases t; cases u) auto
  then show ?thesis using lframe_trans[OF f'] by (simp add: vframe_def)
qed

lemma vframe_heap_clause:
  assumes f: "vframe A (lits_of c) s t" and d: "ptr_span c ∩ A = {}"
  shows "heap_MsClause_C t c = (heap_MsClause_C s c)⦇literals_C := heap_MsIntVec_C t (lits_of c)⦈"
    "IS_VALID(MsClause_C) t c = IS_VALID(MsClause_C) s c"
proof -
  let ?u = "heap_MsIntVec_C_update (λh. h(lits_of c := heap_MsIntVec_C s (lits_of c))) t"
  have fr: "lframe A s ?u" using f by (simp add: vframe_def)
  have "dedicated_heap_MsClause_C ?u c = dedicated_heap_MsClause_C s c"
    using fr d by (simp add: lframe_def heaps_agree_def)
  then show "heap_MsClause_C t c = (heap_MsClause_C s c)⦇literals_C := heap_MsIntVec_C t (lits_of c)⦈"
    by (simp add: heap_MsClause_C_def)
  have "IS_VALID(MsClause_C) ?u c = IS_VALID(MsClause_C) s c" using lframe_valid[OF fr] d by blast
  then show "IS_VALID(MsClause_C) t c = IS_VALID(MsClause_C) s c" by simp
qed

lemma ms_vec_clear'_fine:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then int.rep t v [] ∧ int.blk t v = int.blk s v ∧ vframe {} v s t
     else int.rep t v [] ∧ int.blk t v = {} ∧ vframe (int.blk s v) v s t ∧
          (∀x ∈ int.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsIntVec_C.data_C (heap_MsIntVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. 0) (h v))) s"
  have r1: "int.rep ?s1 v [] ∧ int.blk ?s1 v = int.blk s v ∧ int.fp ?s1 v = int.fp s v"
    using int.rep_truncate[OF rep, of ?s1 0] by simp
  have fr1: "vframe {} v s ?s1" by (rule vframe_ivec_upd)
  have fs: "⋀t. int.free_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) ?s1 t ⟹
     lframe (int.blk s v) ?s1 t ∧ heap_MsIntVec_C t v = heap_MsIntVec_C ?s1 v ∧
     IS_VALID(MsIntVec_C) t v ∧ (∀x∈int.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsIntVec_C.data_C (heap_MsIntVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v))) = None)"
  proof -
    fix t assume "int.free_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) ?s1 t"
    then have "int.free_post (MsIntVec_C.data_C (heap_MsIntVec_C ?s1 v)) ?s1 t" by simp
    note f = int.free_step[OF r1[THEN conjunct1] this]
    have "heap_MsIntVec_C t v = heap_MsIntVec_C ?s1 v"
      using f int.rep_disj[OF r1[THEN conjunct1]] r1 by (simp add: lframe_def heaps_agree_def Int_commute)
    then show "?thesis t" using f r1 by simp
  qed
  have dj: "ptr_span v ∩ int.blk s v = {}" by (rule int.rep_disj[OF rep])
  show ?thesis
  unfolding ms_vec_clear'_def fold_ints_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using int.rep_free_pre[of ?s1 v "[]"] r1 by simp
  subgoal using int.rep_old_cells[of ?s1 v "[]"] r1 by simp
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs intro!: int.rep_empty[THEN conjunct1])
  subgoal by (simp add: int.blk_def)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (int.blk s v) ?s1 t" using fs prems by blast
    have v2: "vframe (int.blk s v) v ?s1 t" by (rule lframe_vframe[OF fr2]) (use dj in blast)
    have v3: "vframe {} v t (heap_MsIntVec_C_update
           ((λh. h(v := MsIntVec_C.capacity_C_update (λ_. 0) (h v))) ∘ (λh. h(v := MsIntVec_C.data_C_update (λ_. NULL) (h v)))) t)"
      by (simp add: vframe_def comp_def ivec_restore)
    show ?thesis using vframe_trans[OF vframe_trans[OF fr1 v2] v3] by simp
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed

lemma ms_clause_release'_spec:
  assumes v: "IS_VALID(MsClause_C) s c" and rep: "int.rep s (lits_of c) ws"
  shows "ms_clause_release' c ∙ s ⦃λr t. int.rep t (lits_of c) [] ∧ int.blk t (lits_of c) = {} ∧
     vframe (int.blk s (lits_of c)) (lits_of c) s t ∧ (∀x ∈ int.blk s (lits_of c). ¬ fst (heap_typing t x)) ∧
     (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of c)) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s (lits_of c)))) = None)⦄"
  unfolding ms_clause_release'_def
  apply runs_to_vcg
   apply (rule v)
  apply (rule runs_to_weaken[OF ms_vec_clear'_fine[OF rep, of 1]])
  apply simp
  done

section ‹Arena: auxiliary facts›

definition empty_arena :: "bool ⇒ arena_abs" where
  "empty_arena x ≡ ⦇a_slots = [], a_words = 0, a_wasted = 0, a_xfield = x⦈"

lemma arena_wf_empty: "arena_wf (empty_arena x)"
  by (simp add: arena_wf_def empty_arena_def)

lemma arena_map_simps[simp]:
  "heap_typing (heap_MsArena_C_map a f s) = heap_typing s"
  "ghost'state_'' (heap_MsArena_C_map a f s) = ghost'state_'' s"
  by (simp_all add: heap_MsArena_C_map_def)

lemma arena_rep_emptyI:
  assumes "IS_VALID(MsArena_C) t a" "slots_C (heap_MsArena_C t a) = NULL" "count_C (heap_MsArena_C t a) = 0"
    "MsArena_C.capacity_C (heap_MsArena_C t a) = 0" "words_C (heap_MsArena_C t a) = 0"
    "wasted_C (heap_MsArena_C t a) = 0"
  shows "arena_rep t a (empty_arena (extra_clause_field_C (heap_MsArena_C t a) ≠ 0)) ∧ arena_fp t a = ptr_span a"
proof -
  have r: "alloc.rep t a [] ∧ alloc.blk t a = {}" by (rule alloc.rep_empty) (use assms in simp_all)
  then show ?thesis using assms
    by (auto simp: arena_rep_def empty_arena_def arena_fp_def alloc.fp_def)
qed

lemma ms_arena_init'_spec:
  assumes v: "IS_VALID(MsArena_C) s a"
  shows "ms_arena_init' a x ∙ s ⦃λr t. arena_rep t a (empty_arena (x ≠ 0)) ∧ arena_fp t a = ptr_span a ∧
                                     lframe (ptr_span a) s t⦄"
  unfolding ms_arena_init'_def
  apply runs_to_vcg
     apply (rule v)
    apply (simp_all add: heap_MsArena_C.read_write_same)
    subgoal using arena_rep_emptyI[of "heap_MsArena_C_map a (λ_. MsArena_C NULL 0 0 0 0 x) s" a] v
      by (simp add: heap_MsArena_C.read_write_same)
   subgoal using arena_rep_emptyI[of "heap_MsArena_C_map a (λ_. MsArena_C NULL 0 0 0 0 x) s" a] v
     by (simp add: heap_MsArena_C.read_write_same)
  using lframe_heap_MsArena_C_map0[where p=a and s=s] by simp

text ‹References of a well-formed arena are strictly increasing, so a slot
  index is determined by its reference.›
lemma aidx_eq:
  assumes "arena_wf A" "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
  shows "aidx A r = j"
proof -
  have r: "r ∈ arefs A" using assms by (auto simp: arefs_def)
  note p = aidx_props[OF assms(1) r]
  show ?thesis
  proof (rule ccontr)
    assume ne: "aidx A r ≠ j"
    then show False
      using arena_ref_mono[OF assms(1), of "aidx A r" j] arena_ref_mono[OF assms(1), of j "aidx A r"]
            p assms(2,3) by (cases "aidx A r < j") auto
  qed
qed

lemma arena_slot_ref:
  "arena_rep s a A ⟹ j < length (a_slots A) ⟹
   MsAllocation_C.reference_C (heap_MsAllocation_C s (acell s a j)) = s_ref (a_slots A ! j)"
  using arena_rep_slot by (simp add: slot_rep_def slot_fields_def)

lemma unat_mid:
  fixes lo hi :: "64 word"
  assumes "lo < hi"
  shows "unat (lo + (hi - lo) div 2) = unat lo + (unat hi - unat lo) div 2"
proof -
  have d: "unat (hi - lo) = unat hi - unat lo" using assms by (simp add: unat_sub order_less_imp_le)
  have "unat lo + unat ((hi - lo) div 2) < 2 ^ 64"
    using d unat_lt2p[of hi] assms by (simp add: unat_div word_less_nat_alt)
  then show ?thesis using d by (simp add: unat_add_lem[THEN iffD1] unat_div)
qed

lemma arena_index'_spec:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A"
  shows "arena_index' a r s = Some (if r ∈ arefs A then of_nat (aidx A r) else 0xFFFFFFFFFFFFFFFF)"
proof -
  let ?n = "length (a_slots A)"
  let ?R = "λk. s_ref (a_slots A ! k)"
  have cnt: "unat (count_C (heap_MsArena_C s a)) = ?n" using arena_rep_count[OF rep] by simp
  have cap: "?n ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have va: "IS_VALID(MsArena_C) s a" by (rule arena_rep_valid[OF rep])
  have vc: "⋀w::64 word. unat w < ?n ⟹ IS_VALID(MsAllocation_C) s (aslots s a +⇩p uint w)"
    using arena_cell_valid[OF rep] cap by (simp only: uint_nat)
  have rc: "⋀w::64 word. unat w < ?n ⟹
      MsAllocation_C.reference_C (heap_MsAllocation_C s (aslots s a +⇩p uint w)) = ?R (unat w)"
    using arena_slot_ref[OF rep] by (simp only: uint_nat)
  have mono: "⋀j k. j < k ⟹ k < ?n ⟹ unat (?R j) < unat (?R k)" by (rule arena_ref_mono[OF wf])
  have nlt: "?n < 2 ^ 64" using cnt unat_lt2p[of "count_C (heap_MsArena_C s a)"] by simp
  define I where "I = (λ(hi::64 word, lo::64 word) (t::lifted_globals). t = s ∧ lo ≤ hi ∧ unat hi ≤ ?n ∧
       (∀k<unat lo. unat (?R k) < unat r) ∧ (∀k. unat hi ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)))"
  define v0 where "v0 = (if r ∈ arefs A then of_nat (aidx A r) else (0xFFFFFFFFFFFFFFFF :: 64 word))"
  have fin: "⋀hi lo. I (hi, lo) s ⟹ ¬ lo < hi ⟹
      (if lo < count_C (heap_MsArena_C s a) ∧
          MsAllocation_C.reference_C (heap_MsAllocation_C s (aslots s a +⇩p uint lo)) = r
       then lo else 0xFFFFFFFFFFFFFFFF) = v0"
  proof -
    fix hi lo assume i: "I (hi, lo) s" and nl: "¬ lo < hi"
    have lh: "lo = hi" using i nl by (simp add: I_def)
    have lt: "(lo < count_C (heap_MsArena_C s a)) = (unat lo < ?n)" using cnt by (simp add: word_less_nat_alt)
    show "?thesis hi lo"
    proof (cases "unat lo < ?n ∧ ?R (unat lo) = r")
      case True
      then have "r ∈ arefs A" by (auto simp: arefs_def)
      moreover have "aidx A r = unat lo" using aidx_eq[OF wf] True by blast
      ultimately show ?thesis using True lt rc[of lo] by (simp add: v0_def)
    next
      case False
      have "r ∉ arefs A"
      proof
        assume "r ∈ arefs A"
        then obtain j where j: "j < ?n" "?R j = r" by (auto simp: arefs_def in_set_conv_nth)
        have "¬ j < unat lo" using i j lh by (auto simp: I_def)
        moreover have "unat r ≤ unat (?R (unat lo))" if "unat lo < ?n" using i lh that by (auto simp: I_def)
        ultimately show False using False j mono[of "unat lo" j]
          by (cases "j = unat lo") fastforce+
      qed
      then show ?thesis using False lt rc[of lo] by (auto simp: v0_def)
    qed
  qed
  have "gets_the (arena_index' a r) ∙ s ⦃λx t. x = Result v0⦄"
    unfolding arena_index'_def
    apply (simp only: TypeStrengthen.gets_the_obind TypeStrengthen.gets_the_oguard TypeStrengthen.gets_the_ogets
                      Refines_Spec.gets_the_ocondition Refines_Spec.gets_the_oreturn gets_the_whileLoop[symmetric]
                      prod.case_distrib[where h=gets_the])
    apply runs_to_vcg
     apply (rule va)
    apply (rule runs_to_whileLoop[where I="λr t. ∃v. r = Result v ∧ I v t" and
                                        R="measure (λ((hi, lo), t). unat hi - unat lo)"])
    subgoal by simp
    subgoal using cnt by (simp add: I_def)
    subgoal premises q for v t
    proof -
      obtain hi lo where v: "v = (hi, lo)" by (cases v)
      have i: "I (hi, lo) t" and nl: "¬ lo < hi" using q v by auto
      have ts: "t = s" using i by (simp add: I_def)
      have lh: "lo = hi" using i nl by (simp add: I_def)
      have hn: "unat hi ≤ ?n" using i by (simp add: I_def)
      show ?thesis
        unfolding v ts
        apply (simp only: prod.case Result_eq_Result simp_thms all_simps Result_eq_Exception)
        apply (rule conjI)
         apply runs_to_vcg
         using va vc[of lo] cnt lh hn fin[of hi lo] i nl ts apply (auto simp: word_less_nat_alt)
        done
    qed
    subgoal by simp
    subgoal premises q for v t
    proof -
      obtain hi lo where v: "v = (hi, lo)" by (cases v)
      have i: "I (hi, lo) t" and lt: "lo < hi" using q v by auto
      have ts: "t = s" using i by (simp add: I_def)
      have hn: "unat hi ≤ ?n" and lo_r: "∀k<unat lo. unat (?R k) < unat r"
        and hi_r: "∀k. unat hi ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)" using i by (auto simp: I_def)
      let ?m = "lo + (hi - lo) div 2"
      have um: "unat ?m = unat lo + (unat hi - unat lo) div 2" by (rule unat_mid[OF lt])
      have ult: "unat lo < unat hi" using lt by (simp add: word_less_nat_alt)
      have mh: "unat ?m < unat hi" using um ult by simp
      have mn: "unat ?m < ?n" using mh hn by simp
      have m1: "unat (?m + 1) = Suc (unat ?m)"
        using mh unat_lt2p[of hi] by (subst unat_add_lem[THEN iffD1]) simp_all
      have case1: "unat (?R (unat ?m)) < unat r ⟹ I (hi, ?m + 1) s"
      proof -
        assume c: "unat (?R (unat ?m)) < unat r"
        have "∀k<unat (?m + 1). unat (?R k) < unat r"
        proof (intro allI impI)
          fix k assume "k < unat (?m + 1)"
          then have k: "k ≤ unat ?m" using m1 by simp
          show "unat (?R k) < unat r"
          proof (cases "k = unat ?m")
            case True then show ?thesis using c by simp
          next
            case False then have "k < unat ?m" using k by simp
            then show ?thesis using mono[of k "unat ?m"] mn c by simp
          qed
        qed
        then show ?thesis unfolding I_def using hn hi_r m1 mh by (simp add: word_le_nat_alt)
      qed
      have case2: "¬ unat (?R (unat ?m)) < unat r ⟹ I (?m, lo) s"
      proof -
        assume c: "¬ unat (?R (unat ?m)) < unat r"
        have "∀k. unat ?m ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)"
        proof (intro allI impI)
          fix k assume k: "unat ?m ≤ k" "k < ?n"
          show "unat r ≤ unat (?R k)"
          proof (cases "k = unat ?m")
            case True then show ?thesis using c by simp
          next
            case False then have "unat ?m < k" using k by simp
            then show ?thesis using mono[of "unat ?m" k] k c by simp
          qed
        qed
        then show ?thesis unfolding I_def using lo_r um mn by (simp add: word_le_nat_alt)
      qed
      have dec: "unat hi - Suc (unat lo + (unat hi - unat lo) div 2) < unat hi - unat lo"
        using ult mh um by linarith
      show ?thesis
        unfolding v ts
        apply (simp only: prod.case)
        apply runs_to_vcg
        using va vc[of ?m] mn case1 case2 rc[of ?m] m1 mh um ult dec
        by (auto simp: word_less_nat_alt)
    qed
    done
  then show ?thesis by (simp add: runs_to_gets_the_iff v0_def)
qed

lemma uint_of_nat64: "k < 2 ^ 64 ⟹ uint (word_of_nat k :: 64 word) = int k"
  by (metis uint_nat unat_of_nat_eq len64)

lemma of_nat64_ne_max: "k < 2 ^ 63 ⟹ (word_of_nat k :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF"
proof
  assume k: "k < 2 ^ 63" and e: "(word_of_nat k :: 64 word) = 0xFFFFFFFFFFFFFFFF"
  have "unat (word_of_nat k :: 64 word) = k" using k by (simp add: unat_of_nat_eq)
  then show False using e k by simp
qed

lemma arena_count_bound: "arena_rep s a A ⟹ length (a_slots A) < 2 ^ 63"
proof -
  assume rep: "arena_rep s a A"
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have "unat (MsArena_C.capacity_C (heap_MsArena_C s a)) * size_of TYPE(MsAllocation_C) ≤ addr_card"
    by (rule alloc.rep_bound[OF cs])
  then have "unat (MsArena_C.capacity_C (heap_MsArena_C s a)) < 2 ^ 63" by (simp add: addr_card)
  then show ?thesis using arena_rep_cap[OF rep] by simp
qed

lemma arena_idx_facts:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A" and r: "r ∈ arefs A"
  shows "uint (word_of_nat (aidx A r) :: 64 word) = int (aidx A r)"
        "(word_of_nat (aidx A r) :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF"
        "IS_VALID(MsAllocation_C) s (acell s a (aidx A r))"
        "aidx A r < length (a_slots A)"
proof -
  have i: "aidx A r < length (a_slots A)" by (rule aidx_props(1)[OF wf r])
  have b: "aidx A r < 2 ^ 63" using i arena_count_bound[OF rep] by simp
  show "uint (word_of_nat (aidx A r) :: 64 word) = int (aidx A r)" using b by (simp add: uint_of_nat64)
  show "(word_of_nat (aidx A r) :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF" using b by (rule of_nat64_ne_max)
  show "IS_VALID(MsAllocation_C) s (acell s a (aidx A r))"
    using arena_cell_valid[OF rep] arena_rep_cap[OF rep] i by simp
  show "aidx A r < length (a_slots A)" by (rule i)
qed

lemma ms_arena_get'_spec:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A"
  shows "ms_arena_get' a r s = Some (if r ∈ arefs A then cpt s a A r else NULL)"
  using arena_idx_facts[OF rep wf] arena_rep_valid[OF rep]
  by (auto simp: ms_arena_get'_def arena_index'_spec[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def cpt_def)

lemma ms_arena_get_const'_spec:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A"
  shows "ms_arena_get_const' a r s = Some (if r ∈ arefs A then cpt s a A r else NULL)"
  using arena_idx_facts[OF rep wf] arena_rep_valid[OF rep]
  by (auto simp: ms_arena_get_const'_def arena_index'_spec[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def cpt_def)

lemma arena_slot_fields:
  "arena_rep s a A ⟹ j < length (a_slots A) ⟹ slot_fields (heap_MsAllocation_C s (acell s a j)) (a_slots A ! j)"
  using arena_rep_slot by (simp add: slot_rep_def)

lemma ms_arena_relocated'_spec:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A"
  shows "ms_arena_relocated' a r s =
           Some (if r ∈ arefs A ∧ s_reloced (a_slots A ! aidx A r) then 1 else 0)"
  using arena_idx_facts[OF rep wf] arena_rep_valid[OF rep] arena_slot_fields[OF rep, of "aidx A r"]
  by (auto simp: ms_arena_relocated'_def arena_index'_spec[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def slot_fields_def)

section ‹Updates of the arena struct and of single slots›

lemma arena_map_other[simp]:
  "heap_MsAllocation_C (heap_MsArena_C_map a f s) = heap_MsAllocation_C s"
  "heap_MsClause_C (heap_MsArena_C_map a f s) = heap_MsClause_C s"
  "heap_MsIntVec_C (heap_MsArena_C_map a f s) = heap_MsIntVec_C s"
  "heap_w32 (heap_MsArena_C_map a f s) = heap_w32 s"
  by (simp_all add: heap_MsArena_C_map_def heap_MsAllocation_C_def[abs_def] heap_MsClause_C_def[abs_def])

lemma alloc_map_other[simp]:
  "heap_MsArena_C (heap_MsAllocation_C_map q f s) = heap_MsArena_C s"
  "heap_typing (heap_MsAllocation_C_map q f s) = heap_typing s"
  "ghost'state_'' (heap_MsAllocation_C_map q f s) = ghost'state_'' s"
  "heap_w32 (heap_MsAllocation_C_map q f s) = heap_w32 s"
  by (simp_all add: heap_MsAllocation_C_map_def heap_MsClause_C_map_def heap_MsArena_C_def[abs_def])

lemma arena_rep_struct_upd:
  assumes rep: "arena_rep s a A"
  assumes f: "slots_C (f (heap_MsArena_C s a)) = aslots s a"
             "count_C (f (heap_MsArena_C s a)) = count_C (heap_MsArena_C s a)"
             "MsArena_C.capacity_C (f (heap_MsArena_C s a)) = MsArena_C.capacity_C (heap_MsArena_C s a)"
  shows "arena_rep (heap_MsArena_C_map a f s) a
           (A⦇a_words := unat (words_C (f (heap_MsArena_C s a))),
              a_wasted := unat (wasted_C (f (heap_MsArena_C s a))),
              a_xfield := extra_clause_field_C (f (heap_MsArena_C s a)) ≠ 0⦈) ∧
         arena_fp (heap_MsArena_C_map a f s) a = arena_fp s a"
proof -
  let ?t = "heap_MsArena_C_map a f s"
  have h: "heap_MsArena_C ?t a = f (heap_MsArena_C s a)" by (simp add: heap_MsArena_C.read_write_same)
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have ar: "alloc.rep ?t a cs ∧ alloc.blk ?t a = alloc.blk s a ∧ alloc.fp ?t a = alloc.fp s a"
    by (rule alloc.rep_update[OF cs]) (use h f alloc.rep_len[OF cs] alloc.rep_cap[OF cs] alloc.rep_cell_val[OF cs] in simp_all)
  have cg: "⋀v xs. int.rep ?t v xs = int.rep s v xs ∧ int.blk ?t v = int.blk s v"
    by (rule int_rep_cong) simp_all
  have sl: "⋀q S. slot_rep ?t q S = slot_rep s q S"
    by (simp add: slot_rep_def clause_rep_def cg)
  have lb: "⋀j. lblk ?t a j = lblk s a j" by (simp add: lblk_def h f cg)
  show ?thesis
    using rep ar h f sl lb unfolding arena_rep_def arena_fp_def by (auto simp: lb)
qed

lemma dedicated_alloc_simps[simp]:
  "heap_MsArena_C (dedicated_heap_MsAllocation_C_update g s) = heap_MsArena_C s"
  "heap_MsClause_C (dedicated_heap_MsAllocation_C_update g s) = heap_MsClause_C s"
  "heap_MsIntVec_C (dedicated_heap_MsAllocation_C_update g s) = heap_MsIntVec_C s"
  "heap_w32 (dedicated_heap_MsAllocation_C_update g s) = heap_w32 s"
  "heap_typing (dedicated_heap_MsAllocation_C_update g s) = heap_typing s"
  "ghost'state_'' (dedicated_heap_MsAllocation_C_update g s) = ghost'state_'' s"
  by (simp_all add: heap_MsArena_C_def[abs_def] heap_MsClause_C_def[abs_def])

lemma alloc_map_scalar:
  assumes cl: "clause_C (f (heap_MsAllocation_C s q)) = clause_C (heap_MsAllocation_C s q)"
  shows "heap_MsAllocation_C_map q f s =
           dedicated_heap_MsAllocation_C_update
             (upd_fun q (λold. merge_addressable_fields old (f (heap_MsAllocation_C s q)))) s"
proof -
  let ?s' = "dedicated_heap_MsAllocation_C_update
               (upd_fun q (λold. merge_addressable_fields old (f (heap_MsAllocation_C s q)))) s"
  have "clause_C (f (heap_MsAllocation_C s q)) = heap_MsClause_C ?s' (clause_of q)"
    using cl by (simp add: heap_MsAllocation_C_def)
  then show ?thesis
    unfolding heap_MsAllocation_C_map_def
    by (simp only:) (rule heap_MsClause_C.write_same, simp)
qed

lemma arena_rep_slot_upd:
  assumes rep: "arena_rep s a A" and j: "j < length (a_slots A)"
  assumes cl: "clause_C (f (heap_MsAllocation_C s (acell s a j))) = clause_C (heap_MsAllocation_C s (acell s a j))"
  assumes sf: "slot_fields (f (heap_MsAllocation_C s (acell s a j))) S'" and sc: "s_cl S' = s_cl (a_slots A ! j)"
  shows "arena_rep (heap_MsAllocation_C_map (acell s a j) f s) a (A⦇a_slots := (a_slots A)[j := S']⦈) ∧
         arena_fp (heap_MsAllocation_C_map (acell s a j) f s) a = arena_fp s a"
proof -
  let ?q = "acell s a j"
  let ?u = "heap_MsAllocation_C_map ?q f s"
  let ?t = "dedicated_heap_MsAllocation_C_update
             (upd_fun ?q (λold. merge_addressable_fields old (f (heap_MsAllocation_C s ?q)))) s"
  have teq: "?u = ?t"
    by (rule alloc_map_scalar[where f=f and s=s and q="?q", OF cl])
  have ha: "heap_MsArena_C ?t a = heap_MsArena_C s a" by simp
  have hq: "heap_MsAllocation_C ?t ?q = f (heap_MsAllocation_C s ?q)"
    using heap_MsAllocation_C.read_write_same[of ?q f s] teq by simp
  have ho: "⋀p. p ≠ ?q ⟹ heap_MsAllocation_C ?t p = heap_MsAllocation_C s p"
    by (simp add: heap_MsAllocation_C_def upd_fun_def)
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have len: "length cs = length (a_slots A)" using alloc.rep_len[OF cs] arena_rep_count[OF rep] by simp
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have ar: "alloc.rep ?t a (cs[j := f (heap_MsAllocation_C s ?q)]) ∧ alloc.blk ?t a = alloc.blk s a ∧
            alloc.fp ?t a = alloc.fp s a"
    by (rule alloc.rep_set_cell[OF cs]) (use j len hq ho alloc.cell_cc_neq[OF cs, of _ j] cap in auto)
  have cg: "⋀v xs. int.rep ?t v xs = int.rep s v xs ∧ int.blk ?t v = int.blk s v"
    by (rule int_rep_cong) simp_all
  have crep: "⋀c cv. clause_rep ?t c cv = clause_rep s c cv"
    by (simp add: clause_rep_def cg)
  have sl: "⋀k. k < length (a_slots A) ⟹
      slot_rep ?t (acell s a k) ((a_slots A)[j := S'] ! k)"
  proof -
    fix k assume k: "k < length (a_slots A)"
    show "slot_rep ?t (acell s a k) ((a_slots A)[j := S'] ! k)"
    proof (cases "k = j")
      case True
      then show ?thesis using arena_rep_slot[OF rep j] sf sc hq j by (simp add: slot_rep_def crep)
    next
      case False
      then have "acell s a k ≠ ?q" using alloc.cell_cc_neq[OF cs, of k j] k j cap by auto
      then show ?thesis using arena_rep_slot[OF rep k] False ho by (simp add: slot_rep_def crep)
    qed
  qed
  have lb: "⋀k. lblk ?t a k = lblk s a k" by (simp add: lblk_def ha cg)
  show ?thesis
    unfolding teq using rep ar ha sl lb unfolding arena_rep_def arena_fp_def by (auto simp: lb)
qed

section ‹‹ms_arena_free››

definition free_ok :: "arena_abs ⇒ 32 word ⇒ bool" where
  "free_ok A r ≡ r ∈ arefs A ∧ ¬ s_freed (a_slots A ! aidx A r) ∧ ¬ s_reloced (a_slots A ! aidx A r) ∧
                 csize (aclause A r) ≤ a_words A - a_wasted A"

definition afree :: "arena_abs ⇒ 32 word ⇒ arena_abs" where
  "afree A r ≡ A⦇a_slots := (a_slots A)[aidx A r := (a_slots A ! aidx A r)⦇s_freed := True⦈],
                a_wasted := a_wasted A + csize (aclause A r)⦈"

lemma sum_filter_upd:
  fixes f :: "'a ⇒ nat"
  shows "i < length xs ⟹ ¬ P (xs ! i) ⟹ P y ⟹ f y = f (xs ! i) ⟹
   sum_list (map f (filter P (xs[i := y]))) = sum_list (map f (filter P xs)) + f (xs ! i)"
proof (induct xs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case by (cases i) (auto simp: add.commute add.left_commute)
qed

lemma arena_wf_free:
  assumes wf: "arena_wf A" and ok: "free_ok A r"
  shows "arena_wf (afree A r)"
proof -
  let ?i = "aidx A r" let ?S = "a_slots A ! ?i" let ?S' = "?S⦇s_freed := True⦈"
  have r: "r ∈ arefs A" using ok by (simp add: free_ok_def)
  note ip = aidx_props[OF wf r]
  have aw: "map s_aw ((a_slots A)[?i := ?S']) = map s_aw (a_slots A)"
    apply (rule nth_equalityI)
     apply simp
    subgoal for k by (cases "k = aidx A r") auto
    done
  have awt: "⋀j. map s_aw (take j ((a_slots A)[?i := ?S'])) = map s_aw (take j (a_slots A))"
    by (metis aw take_map)
  have ws: "sum_list (map (csize ∘ s_cl) (filter s_freed ((a_slots A)[?i := ?S']))) =
            sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A))) + csize (s_cl ?S)"
    using sum_filter_upd[of ?i "a_slots A" s_freed ?S' "csize ∘ s_cl"] ip ok by (simp add: free_ok_def)
  have st: "set ((a_slots A)[?i := ?S']) ⊆ insert ?S' (set (a_slots A))" by (rule set_update_subset_insert)
  have "?S ∈ set (a_slots A)" using ip by simp
  then show ?thesis
    using wf ok st ws awt aw ip
    unfolding arena_wf_def afree_def free_ok_def aclause_def
    by (auto simp: nth_list_update split: if_splits)
qed

lemma csize_le: "arena_wf A ⟹ j < length (a_slots A) ⟹ csize (s_cl (a_slots A ! j)) ≤ a_words A"
proof -
  assume wf: "arena_wf A" and j: "j < length (a_slots A)"
  have "s_aw (a_slots A ! j) = csize (s_cl (a_slots A ! j))" using wf j by (simp add: arena_wf_def)
  moreover have "s_aw (a_slots A ! j) ≤ sum_list (map s_aw (a_slots A))"
    using j by (metis elem_le_sum_list length_map nth_map)
  ultimately show ?thesis using wf by (simp add: arena_wf_def)
qed

lemma free_facts:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A" and r: "r ∈ arefs A"
  defines "i ≡ aidx A r" and "q ≡ acell s a (aidx A r)"
  shows "clause_rep s (clause_of q) (aclause A r)"
    "(freed_C (heap_MsAllocation_C s q) ≠ 0) = s_freed (a_slots A ! i)"
    "(relocated_C (heap_MsAllocation_C s q) ≠ 0) = s_reloced (a_slots A ! i)"
    "1 + UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q)))) +
       UCAST(8 → 32) (has_extra_C (heap_MsClause_C s (clause_of q))) = (of_nat (csize (aclause A r)) :: 32 word)"
    "(words_C (heap_MsArena_C s a) - wasted_C (heap_MsArena_C s a) < of_nat (csize (aclause A r))) =
       (a_words A - a_wasted A < csize (aclause A r))"
    "csize (aclause A r) ≤ a_words A - a_wasted A ⟹
       unat (wasted_C (heap_MsArena_C s a) + of_nat (csize (aclause A r))) = a_wasted A + csize (aclause A r)"
proof -
  note ip = aidx_props[OF wf r]
  have sr: "slot_rep s q (a_slots A ! i)" using arena_rep_slot[OF rep ip(1)] by (simp add: q_def i_def)
  show cr: "clause_rep s (clause_of q) (aclause A r)" using sr by (simp add: slot_rep_def aclause_def i_def)
  show "(freed_C (heap_MsAllocation_C s q) ≠ 0) = s_freed (a_slots A ! i)"
       "(relocated_C (heap_MsAllocation_C s q) ≠ 0) = s_reloced (a_slots A ! i)"
    using sr by (simp_all add: slot_rep_def slot_fields_def)
  let ?cv = "aclause A r"
  have len: "length (c_lits ?cv) ≤ ms_clause_max_lits"
    using wf ip by (auto simp: arena_wf_def aclause_def)
  have sz: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q)))) = length (c_lits ?cv)"
    by (rule clause_cells(1)[OF cr])
  have he: "has_extra_C (heap_MsClause_C s (clause_of q)) = (if c_xtra ?cv then 1 else 0)"
    using cr by (simp add: clause_rep_def clause_fields_def)
  have cs: "csize ?cv < 2 ^ 32" using len by (simp add: csize_def ms_clause_max_lits_def)
  have u1: "unat (UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q))))) = length (c_lits ?cv)"
    using sz len by (simp add: unat_ucast_less_no_overflow_simp ms_clause_max_lits_def unat_ucast)
  show w: "1 + UCAST(64 → 32) (MsIntVec_C.size_C (literals_C (heap_MsClause_C s (clause_of q)))) +
       UCAST(8 → 32) (has_extra_C (heap_MsClause_C s (clause_of q))) = (of_nat (csize ?cv) :: 32 word)"
    apply (rule word_unat.Rep_eqD)
    using u1 he cs len by (simp add: csize_def unat_of_nat_eq unat_word_ariths ms_clause_max_lits_def)
  have wl: "a_wasted A ≤ a_words A" "a_words A ≤ 2 ^ 32 - 1" using wf by (simp_all add: arena_wf_def)
  have uw: "unat (words_C (heap_MsArena_C s a)) = a_words A" "unat (wasted_C (heap_MsArena_C s a)) = a_wasted A"
    using rep by (simp_all add: arena_rep_def)
  have "unat (words_C (heap_MsArena_C s a) - wasted_C (heap_MsArena_C s a)) = a_words A - a_wasted A"
    using uw wl by (simp add: unat_sub word_le_nat_alt)
  then show "(words_C (heap_MsArena_C s a) - wasted_C (heap_MsArena_C s a) < of_nat (csize ?cv)) =
       (a_words A - a_wasted A < csize ?cv)"
    using cs by (simp add: word_less_nat_alt unat_of_nat_eq)
  show "csize ?cv ≤ a_words A - a_wasted A ⟹
        unat (wasted_C (heap_MsArena_C s a) + of_nat (csize ?cv)) = a_wasted A + csize ?cv"
    using uw wl cs by (subst unat_add_lem[THEN iffD1]) (simp_all add: unat_of_nat_eq)
qed

lemma ms_arena_free'_spec:
  assumes rep: "arena_rep s a A" and wf: "arena_wf A"
  shows "ms_arena_free' a r ∙ s ⦃λres t.
     if free_ok A r
     then res = Result 1 ∧ arena_rep t a (afree A r) ∧ arena_fp t a = arena_fp s a ∧ lframe (alloc.fp s a) s t
     else res = Result 0 ∧ t = s⦄"
proof (cases "r ∈ arefs A")
  case False
  then show ?thesis
    unfolding ms_arena_free'_def
    supply arena_index'_spec[OF rep wf, simp]
    by runs_to_vcg (simp_all add: free_ok_def)
next
  case True
  let ?i = "aidx A r" let ?q = "acell s a (aidx A r)" let ?S = "a_slots A ! aidx A r"
  let ?cv = "aclause A r" let ?w = "of_nat (csize (aclause A r)) :: 32 word"
  note ff = free_facts[OF rep wf True]
  note ix = arena_idx_facts[OF rep wf True]
  let ?s1 = "heap_MsArena_C_map a (λ_. wasted_C_update (λx. x + ?w) (heap_MsArena_C s a)) s"
  let ?t = "heap_MsAllocation_C_map ?q (λ_. freed_C_update (λ_. 1) (heap_MsAllocation_C ?s1 ?q)) ?s1"
  have succ: "free_ok A r ⟹ arena_rep ?t a (afree A r) ∧ arena_fp ?t a = arena_fp s a ∧ lframe (alloc.fp s a) s ?t"
  proof -
    assume ok: "free_ok A r"
    have le: "csize ?cv ≤ a_words A - a_wasted A" using ok by (simp add: free_ok_def)
    note s1 = arena_rep_struct_upd[OF rep, where f="λ_. wasted_C_update (λx. x + ?w) (heap_MsArena_C s a)"]
    have A1: "A⦇a_words := unat (words_C (heap_MsArena_C s a)), a_wasted := a_wasted A + csize ?cv,
               a_xfield := extra_clause_field_C (heap_MsArena_C s a) ≠ 0⦈ = A⦇a_wasted := a_wasted A + csize ?cv⦈"
      using rep by (simp add: arena_rep_def)
    have r1: "arena_rep ?s1 a (A⦇a_wasted := a_wasted A + csize ?cv⦈) ∧ arena_fp ?s1 a = arena_fp s a"
      using s1 ff(6)[OF le] A1 by simp
    have sl1: "aslots ?s1 a = aslots s a" by (simp add: heap_MsArena_C.read_write_same)
    have h1: "heap_MsAllocation_C ?s1 ?q = heap_MsAllocation_C s ?q" by simp
    have sf: "slot_fields (freed_C_update (λ_. 1) (heap_MsAllocation_C s ?q)) (?S⦇s_freed := True⦈)"
      using arena_slot_fields[OF rep ix(4)] by (simp add: slot_fields_def)
    note s2 = arena_rep_slot_upd[OF conjunct1[OF r1], of ?i "λ_. freed_C_update (λ_. 1) (heap_MsAllocation_C s ?q)"
                                 "?S⦇s_freed := True⦈", simplified sl1 h1]
    have sw: "A⦇a_wasted := a_wasted A + csize ?cv, a_slots := (a_slots A)[?i := ?S⦇s_freed := True⦈]⦈ = afree A r"
      by (cases A) (simp add: afree_def)
    have r2: "arena_rep ?t a (afree A r) ∧ arena_fp ?t a = arena_fp s a"
      using s2 sf ix(4) r1 sl1 h1 sw by (simp add: aclause_def)
    have f1: "lframe (ptr_span a) s ?s1" by (rule lframe_heap_MsArena_C_map0)
    have f2: "lframe (ptr_span ?q) ?s1 ?t" by (rule lframe_heap_MsAllocation_C_map0)
    have sp: "ptr_span ?q ⊆ alloc.blk s a"
      by (rule arena_cell_span) (use arena_rep_cap[OF rep] ix(4) in simp)
    have "lframe (alloc.fp s a) s ?t"
      by (rule lframe_mono[OF lframe_trans[OF f1 f2]]) (use sp in ‹auto simp: alloc.fp_def›)
    then show ?thesis using r2 by simp
  qed
  show ?thesis
    unfolding ms_arena_free'_def
    supply arena_index'_spec[OF rep wf, simp]
    apply runs_to_vcg
    using True ix ff succ arena_rep_valid[OF rep] clause_rep_valid[OF ff(1)]
    apply (auto simp: free_ok_def heap_MsArena_C.read_write_same)
    done
qed

section ‹‹ms_arena_release››

definition clear_slot :: "aslot ⇒ aslot" where
  "clear_slot S ≡ S⦇s_cl := (s_cl S)⦇c_lits := []⦈⦈"

lemma ivec_upd_other_rep:
  "w ≠ v ⟹ int.rep (heap_MsIntVec_C_update (λh. h(v := x)) u) w xs = int.rep u w xs ∧
            int.blk (heap_MsIntVec_C_update (λh. h(v := x)) u) w = int.blk u w"
  by (simp add: int.rep_def int.blk_def)

lemma ivec_upd_alloc[simp]:
  "heap_MsArena_C (heap_MsIntVec_C_update g u) = heap_MsArena_C u"
  "heap_typing (heap_MsIntVec_C_update g u) = heap_typing u"
  "ghost'state_'' (heap_MsIntVec_C_update g u) = ghost'state_'' u"
  "heap_w32 (heap_MsIntVec_C_update g u) = heap_w32 u"
  by (simp_all add: heap_MsArena_C_def[abs_def])

lemma lits_of_clause_of_span:
  "ptr_span (lits_of (clause_of q)) ⊆ ptr_span (q::MsAllocation_C ptr)"
  using clause_lits_span[of "clause_of q"] alloc_clause_span[of q] by blast

lemma lits_of_clause_of_inj:
  assumes "ptr_span (q::MsAllocation_C ptr) ∩ ptr_span q' = {}"
  shows "lits_of (clause_of q) ≠ lits_of (clause_of q')"
proof
  assume e: "lits_of (clause_of q) = lits_of (clause_of q')"
  have "ptr_val (lits_of (clause_of q)) ∈ ptr_span q"
    using lits_of_clause_of_span[of q] ptr_span_self[of "lits_of (clause_of q)"] by blast
  moreover have "ptr_val (lits_of (clause_of q')) ∈ ptr_span q'"
    using lits_of_clause_of_span[of q'] ptr_span_self[of "lits_of (clause_of q')"] by blast
  then have "ptr_val (lits_of (clause_of q)) ∈ ptr_span q'" by (subst e)
  ultimately show False using assms by blast
qed

lemma arena_rep_release_slot:
  assumes rep: "arena_rep u a B" and k: "k < length (a_slots B)"
  defines "v ≡ lits_of (clause_of (acell u a k))"
  assumes fr: "vframe (int.blk u v) v u u'" and r': "int.rep u' v []" and b': "int.blk u' v = {}"
  shows "arena_rep u' a (B⦇a_slots := (a_slots B)[k := clear_slot (a_slots B ! k)]⦈) ∧
         heap_MsArena_C u' a = heap_MsArena_C u a ∧ lblk u' a k = {} ∧
         (∀j<length (a_slots B). j ≠ k ⟶ lblk u' a j = lblk u a j)"
proof -
  let ?n = "length (a_slots B)"
  let ?q = "λj. acell u a j"
  let ?u2 = "heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C u v)) u'"
  have fr2: "lframe (int.blk u v) u ?u2" using fr by (simp add: vframe_def)
  have u'eq: "u' = heap_MsIntVec_C_update (λh. h(v := heap_MsIntVec_C u' v)) ?u2"
    by (cases u') simp
  obtain cs where cs: "alloc.rep u a cs" using arena_rep_alloc[OF rep] by blast
  have cap: "?n ≤ unat (MsArena_C.capacity_C (heap_MsArena_C u a))" by (rule arena_rep_cap[OF rep])
  have bk: "int.blk u v = lblk u a k" by (simp add: lblk_def v_def)
  have dA: "int.blk u v ∩ alloc.fp u a = {}" using rep k bk by (simp add: arena_rep_def)
  have dL: "⋀j. j < ?n ⟹ j ≠ k ⟹ int.blk u v ∩ lblk u a j = {}" using rep k bk by (simp add: arena_rep_def)
  note ar2 = alloc.rep_frame[OF cs fr2 dA]
  have ha2: "heap_MsArena_C ?u2 a = heap_MsArena_C u a"
    by (rule heap_MsArena_C_lframe[OF fr2]) (use dA in ‹auto simp: alloc.fp_def›)
  have ha: "heap_MsArena_C u' a = heap_MsArena_C u a" using ha2 by (subst u'eq) simp
  have cellsp: "⋀j. j < ?n ⟹ ptr_span (?q j) ⊆ alloc.blk u a"
  proof -
    fix j assume j: "j < ?n" show "ptr_span (?q j) ⊆ alloc.blk u a" by (rule arena_cell_span) (use j cap in simp)
  qed
  have cdisj: "⋀j. j < ?n ⟹ j ≠ k ⟹ ptr_span (?q j) ∩ ptr_span (?q k) = {}"
  proof -
    fix j assume j: "j < ?n" "j ≠ k"
    show "ptr_span (?q j) ∩ ptr_span (?q k) = {}"
      by (rule root_cells_disj[OF alloc.rep_cells[OF cs] alloc.rep_bound[OF cs]]) (use j k cap in simp_all)
  qed
  have vne: "⋀j. j < ?n ⟹ j ≠ k ⟹ lits_of (clause_of (?q j)) ≠ v"
    unfolding v_def using cdisj lits_of_clause_of_inj by blast
  have other2: "⋀j. j < ?n ⟹ j ≠ k ⟹ slot_rep ?u2 (?q j) (a_slots B ! j) ∧ lblk ?u2 a j = lblk u a j"
  proof -
    fix j assume j: "j < ?n" "j ≠ k"
    have "int.blk u v ∩ (ptr_span (?q j) ∪ int.blk u (lits_of (clause_of (?q j)))) = {}"
      using dA cellsp[OF j(1)] dL[OF j] by (auto simp: alloc.fp_def lblk_def)
    note sr = slot_rep_frame[OF arena_rep_slot[OF rep j(1)] fr2 this]
    then show "slot_rep ?u2 (?q j) (a_slots B ! j) ∧ lblk ?u2 a j = lblk u a j" using ha2 by (simp add: lblk_def)
  qed
  have cg: "⋀w xs. w ≠ v ⟹ int.rep u' w xs = int.rep ?u2 w xs ∧ int.blk u' w = int.blk ?u2 w"
    by (simp add: int.rep_def int.blk_def)
  have hc: "⋀j. j < ?n ⟹ j ≠ k ⟹ heap_MsClause_C u' (clause_of (?q j)) = heap_MsClause_C ?u2 (clause_of (?q j))"
    using vne by (simp add: heap_MsClause_C_def)
  have hal: "⋀j. j < ?n ⟹ j ≠ k ⟹ heap_MsAllocation_C u' (?q j) = heap_MsAllocation_C ?u2 (?q j)"
    using hc by (simp add: heap_MsAllocation_C_def)
  have other: "⋀j. j < ?n ⟹ j ≠ k ⟹ slot_rep u' (?q j) (a_slots B ! j) ∧ lblk u' a j = lblk u a j"
  proof -
    fix j assume j: "j < ?n" "j ≠ k"
    have "slot_rep ?u2 (?q j) (a_slots B ! j)" "lblk ?u2 a j = lblk u a j" using other2[OF j] by simp_all
    then show "slot_rep u' (?q j) (a_slots B ! j) ∧ lblk u' a j = lblk u a j"
      using cg[OF vne[OF j]] hc[OF j] hal[OF j] ha ha2
      unfolding slot_rep_def clause_rep_def lblk_def by simp
  qed
  have sk: "slot_rep u (?q k) (a_slots B ! k)" by (rule arena_rep_slot[OF rep k])
  have dk: "ptr_span (clause_of (?q k)) ∩ int.blk u v = {}"
    using sk by (simp add: slot_rep_def clause_rep_def v_def)
  note hck = vframe_heap_clause[OF fr[unfolded v_def] dk[unfolded v_def]]
  have dq: "ptr_span (?q k) ∩ int.blk u v = {}" using dA cellsp[OF k] by (auto simp: alloc.fp_def)
  have dedk: "dedicated_heap_MsAllocation_C u' (?q k) = dedicated_heap_MsAllocation_C u (?q k)"
  proof -
    have "dedicated_heap_MsAllocation_C ?u2 (?q k) = dedicated_heap_MsAllocation_C u (?q k)"
      using fr2 dq by (simp add: lframe_def heaps_agree_def Int_commute)
    then show ?thesis by (subst u'eq) simp
  qed
  have slk: "slot_rep u' (?q k) (clear_slot (a_slots B ! k))"
  proof -
    have cf: "clause_fields (heap_MsClause_C u (clause_of (?q k))) (s_cl (a_slots B ! k))"
      using sk by (simp add: slot_rep_def clause_rep_def)
    have crep: "clause_rep u' (clause_of (?q k)) ((s_cl (a_slots B ! k))⦇c_lits := []⦈)"
      using hck r' b' cf sk unfolding v_def
      by (simp add: clause_rep_def slot_rep_def lits_ok_def clause_fields_def)
    have "slot_fields (heap_MsAllocation_C u' (?q k)) (a_slots B ! k)"
      using sk dedk by (simp add: slot_rep_def heap_MsAllocation_C_def slot_fields_def)
    then show ?thesis using crep by (simp add: slot_rep_def clear_slot_def slot_fields_def)
  qed
  have lbk: "lblk u' a k = {}" using b' ha by (simp add: lblk_def v_def)
  define cs' where "cs' = map (λj. heap_MsAllocation_C u' (?q j)) [0..<?n]"
  have ar': "alloc.rep u' a cs'"
  proof -
    have "alloc.rep u' a cs' ∧ alloc.blk u' a = alloc.blk ?u2 a ∧ alloc.fp u' a = alloc.fp ?u2 a"
      apply (rule alloc.rep_update[OF ar2[THEN conjunct1]])
      using ha ha2 alloc.rep_len[OF cs] arena_rep_count[OF rep] cap ar2
      by (simp_all add: cs'_def)
    then show ?thesis by simp
  qed
  have afp: "alloc.fp u' a = alloc.fp u a" using ha by (simp add: alloc.fp_def alloc.blk_def)
  have lbs: "⋀j. j < ?n ⟹ lblk u' a j ⊆ lblk u a j" using other lbk by (metis empty_subsetI order_refl)
  have ad: "∀j<?n. lblk u a j ∩ alloc.fp u a = {}" and
       pd: "∀j<?n. ∀j'<?n. j ≠ j' ⟶ lblk u a j ∩ lblk u a j' = {}"
    using rep by (simp_all add: arena_rep_def)
  have d1: "∀j<?n. lblk u' a j ∩ alloc.fp u' a = {}"
  proof (intro allI impI)
    fix j assume "j < ?n" then show "lblk u' a j ∩ alloc.fp u' a = {}" using lbs[of j] ad afp by blast
  qed
  have d2: "∀j<?n. ∀j'<?n. j ≠ j' ⟶ lblk u' a j ∩ lblk u' a j' = {}"
  proof (intro allI impI)
    fix j j' assume "j < ?n" "j' < ?n" "j ≠ j'"
    then show "lblk u' a j ∩ lblk u' a j' = {}" using lbs[of j] lbs[of j'] pd by blast
  qed
  have sl: "∀j<?n. slot_rep u' (acell u' a j) ((a_slots B)[k := clear_slot (a_slots B ! k)] ! j)"
  proof (intro allI impI)
    fix j assume j: "j < ?n"
    show "slot_rep u' (acell u' a j) ((a_slots B)[k := clear_slot (a_slots B ! k)] ! j)"
      using other[OF j] slk ha j by (cases "j = k") simp_all
  qed
  show ?thesis
    unfolding arena_rep_def
    using ar' ha rep sl d1 d2 lbk other ha by (auto simp: arena_rep_def)
qed

definition aclear :: "nat ⇒ arena_abs ⇒ arena_abs" where
  "aclear i A ≡ A⦇a_slots := map clear_slot (take i (a_slots A)) @ drop i (a_slots A)⦈"

lemma aclear_0[simp]: "aclear 0 A = A"
  by (simp add: aclear_def)

lemma aclear_len[simp]: "length (a_slots (aclear i A)) = length (a_slots A)"
  by (simp add: aclear_def)

lemma aclear_nth: "i < length (a_slots A) ⟹ a_slots (aclear i A) ! i = a_slots A ! i"
  by (simp add: aclear_def nth_append)

lemma aclear_Suc:
  assumes "i < length (a_slots A)"
  shows "(aclear i A)⦇a_slots := (a_slots (aclear i A))[i := clear_slot (a_slots (aclear i A) ! i)]⦈ = aclear (Suc i) A"
proof -
  have d: "drop i (a_slots A) = a_slots A ! i # drop (Suc i) (a_slots A)"
    by (rule Cons_nth_drop_Suc[symmetric]) (rule assms)
  show ?thesis
    unfolding aclear_nth[OF assms]
    using assms by (simp add: aclear_def take_Suc_conv_app_nth list_update_append min_def d)
qed

lemma aclear_fields[simp]:
  "a_words (aclear i A) = a_words A" "a_wasted (aclear i A) = a_wasted A" "a_xfield (aclear i A) = a_xfield A"
  by (simp_all add: aclear_def)

lemma ms_arena_release'_spec:
  assumes rep: "arena_rep s a A"
  shows "ms_arena_release' a ∙ s ⦃λr t. arena_rep t a (empty_arena (a_xfield A)) ∧ arena_fp t a = ptr_span a ∧
           lframe (arena_fp s a) s t ∧ (∀x ∈ arena_fp s a - ptr_span a. ¬ fst (heap_typing t x))⦄"
proof -
  let ?n = "length (a_slots A)"
  have cnt: "acount s a = ?n" by (rule arena_rep_count[OF rep])
  have va: "IS_VALID(MsArena_C) s a" by (rule arena_rep_valid[OF rep])
  have nb: "?n < 2 ^ 63" by (rule arena_count_bound[OF rep])
  define I where "I = (λ(i::64 word) u. unat i ≤ ?n ∧ arena_rep u a (aclear (unat i) A) ∧
      heap_MsArena_C u a = heap_MsArena_C s a ∧ lframe (arena_fp s a) s u ∧
      (∀k<unat i. ∀x∈lblk s a k. ¬ fst (heap_typing u x)) ∧
      (∀k. unat i ≤ k ⟶ k < ?n ⟶ lblk u a k = lblk s a k))"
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
      show "I (i + 1) u' ∧ unat i < ?n"
        unfolding I_def using i1 il ru' st hu fu' un' lb' by (simp add: j_def)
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
        and ile: "unat i ≤ ?n"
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
            apply (rule runs_to_weaken[OF ms_arena_init'_spec[OF vt]])
            apply (elim conjE)
            subgoal premises r for r' t'
            proof -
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
              show ?thesis using e r(2) fr ty by simp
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

section ‹‹ms_arena_move››

lemma arena_rep_copy_struct:
  assumes rep: "arena_rep u src A" and vd: "IS_VALID(MsArena_C) u dst"
  assumes dis: "ptr_span dst ∩ arena_fp u src = {}"
  defines "u2 ≡ heap_MsArena_C_map dst (λ_. heap_MsArena_C u src) u"
  shows "arena_rep u2 dst A ∧ arena_fp u2 dst = ptr_span dst ∪ (arena_fp u src - ptr_span src)"
proof -
  have fr: "lframe (ptr_span dst) u u2" unfolding u2_def by (rule lframe_heap_MsArena_C_map0)
  have hd: "heap_MsArena_C u2 dst = heap_MsArena_C u src" by (simp add: u2_def heap_MsArena_C.read_write_same)
  obtain cs where cs: "alloc.rep u src cs" using arena_rep_alloc[OF rep] by blast
  have db: "ptr_span dst ∩ alloc.blk u src = {}" using dis by (auto simp: arena_fp_def alloc.fp_def)
  have vd2: "IS_VALID(MsArena_C) u2 dst" using vd by (simp add: u2_def)
  have ar: "alloc.rep u2 dst cs ∧ alloc.blk u2 dst = alloc.blk u src"
    by (rule alloc.rep_move[OF cs fr]) (use db vd2 hd in auto)
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C u src))" by (rule arena_rep_cap[OF rep])
  have sl: "⋀j. j < length (a_slots A) ⟹ slot_rep u2 (acell u src j) (a_slots A ! j) ∧ lblk u2 src j = lblk u src j"
  proof -
    fix j assume j: "j < length (a_slots A)"
    have "ptr_span dst ∩ (ptr_span (acell u src j) ∪ int.blk u (lits_of (clause_of (acell u src j)))) = {}"
      using dis arena_cell_span[of j u src] cap j lblk_sub_fp[of j u src] arena_rep_count[OF rep]
      by (auto simp: arena_fp_def alloc.fp_def lblk_def)
    note r = slot_rep_frame[OF arena_rep_slot[OF rep j] fr this]
    have hs: "heap_MsArena_C u2 src = heap_MsArena_C u src"
      by (rule heap_MsArena_C_lframe[OF fr]) (use dis in ‹auto simp: arena_fp_def alloc.fp_def›)
    show "slot_rep u2 (acell u src j) (a_slots A ! j) ∧ lblk u2 src j = lblk u src j"
      using r hs by (simp add: lblk_def)
  qed
  have lb: "⋀j. lblk u2 dst j = lblk u2 src j"
  proof -
    have hs: "heap_MsArena_C u2 src = heap_MsArena_C u src"
      by (rule heap_MsArena_C_lframe[OF fr]) (use dis in ‹auto simp: arena_fp_def alloc.fp_def›)
    show "⋀j. lblk u2 dst j = lblk u2 src j" by (simp add: lblk_def hd hs)
  qed
  have afp: "alloc.fp u2 dst = ptr_span dst ∪ alloc.blk u src" using ar by (simp add: alloc.fp_def)
  have ad: "∀j<length (a_slots A). lblk u src j ∩ alloc.fp u src = {}" and
       pd: "∀j<length (a_slots A). ∀k<length (a_slots A). j ≠ k ⟶ lblk u src j ∩ lblk u src k = {}"
    using rep by (simp_all add: arena_rep_def)
  have ld: "∀j<length (a_slots A). lblk u src j ∩ ptr_span dst = {}"
  proof (intro allI impI)
    fix j assume j: "j < length (a_slots A)"
    have "lblk u src j ⊆ arena_fp u src" using lblk_sub_fp[of j u src] arena_rep_count[OF rep] j by simp
    then show "lblk u src j ∩ ptr_span dst = {}" using dis by blast
  qed
  have "arena_rep u2 dst A"
    unfolding arena_rep_def
  proof (intro conjI)
    show "∃cs. alloc.rep u2 dst cs" using ar by blast
    show "acount u2 dst = length (a_slots A)" using hd arena_rep_count[OF rep] by simp
    show "unat (words_C (heap_MsArena_C u2 dst)) = a_words A" using hd rep by (simp add: arena_rep_def)
    show "unat (wasted_C (heap_MsArena_C u2 dst)) = a_wasted A" using hd rep by (simp add: arena_rep_def)
    show "(extra_clause_field_C (heap_MsArena_C u2 dst) ≠ 0) = a_xfield A" using hd rep by (simp add: arena_rep_def)
    show "∀j<length (a_slots A). slot_rep u2 (acell u2 dst j) (a_slots A ! j)" using sl hd by simp
    show "∀j<length (a_slots A). lblk u2 dst j ∩ alloc.fp u2 dst = {}"
      using lb sl ad ld afp by (auto simp: alloc.fp_def)
    show "∀j<length (a_slots A). ∀k<length (a_slots A). j ≠ k ⟶ lblk u2 dst j ∩ lblk u2 dst k = {}"
      using lb sl pd by simp
  qed
  moreover have "arena_fp u2 dst = ptr_span dst ∪ (arena_fp u src - ptr_span src)"
  proof -
    have "ptr_span src ∩ alloc.blk u src = {}" using alloc.rep_disj[OF cs] by simp
    moreover have "∀j<length (a_slots A). ptr_span src ∩ lblk u src j = {}" using ad by (auto simp: alloc.fp_def)
    ultimately show ?thesis
      using afp lb sl hd arena_rep_count[OF rep] by (auto simp: arena_fp_def alloc.fp_def)
  qed
  ultimately show ?thesis by simp
qed

lemma ms_arena_move'_spec:
  assumes rs: "arena_rep s src A" and rd: "arena_rep s dst B"
  assumes dis: "src ≠ dst ⟹ arena_fp s src ∩ arena_fp s dst = {}"
  shows "ms_arena_move' src dst ∙ s ⦃λr t.
     if src = dst then t = s
     else arena_rep t dst A ∧ arena_rep t src (empty_arena (a_xfield A)) ∧
          arena_fp t dst = ptr_span dst ∪ (arena_fp s src - ptr_span src) ∧ arena_fp t src = ptr_span src ∧
          lframe (arena_fp s src ∪ arena_fp s dst) s t ∧
          (∀x ∈ arena_fp s dst - ptr_span dst. ¬ fst (heap_typing t x))⦄"
proof (cases "src = dst")
  case True then show ?thesis unfolding ms_arena_move'_def by runs_to_vcg
next
  case False
  note d = dis[OF False]
  show ?thesis
    unfolding ms_arena_move'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_arena_release'_spec[OF rd]])
    subgoal premises p0 for r u
    proof -
      have p: "arena_rep u dst (empty_arena (a_xfield B))" "arena_fp u dst = ptr_span dst"
              "lframe (arena_fp s dst) s u" "∀x∈arena_fp s dst - ptr_span dst. ¬ fst (heap_typing u x)"
        using p0 by auto
      have rv: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
      have ru: "arena_rep u src A ∧ arena_fp u src = arena_fp s src"
        by (rule arena_rep_frame[OF rs p(3)]) (use d in blast)
      have vsrc: "IS_VALID(MsArena_C) u src" using arena_rep_valid ru by blast
      have vdst: "IS_VALID(MsArena_C) u dst" using arena_rep_valid p(1) by blast
      have sd: "ptr_span dst ∩ arena_fp u src = {}" using ru d arena_span_sub[of dst s] by blast
      note cp = arena_rep_copy_struct[OF conjunct1[OF ru] vdst sd]
      let ?u2 = "heap_MsArena_C_map dst (λ_. heap_MsArena_C u src) u"
      have vsrc2: "IS_VALID(MsArena_C) ?u2 src" using vsrc by simp
      have f2: "lframe (ptr_span dst) u ?u2" by (rule lframe_heap_MsArena_C_map0)
      have hs: "heap_MsArena_C ?u2 src = heap_MsArena_C u src"
        by (rule heap_MsArena_C_lframe[OF f2]) (use sd arena_span_sub[of src u] in blast)
      have xf: "(extra_clause_field_C (heap_MsArena_C u src) ≠ 0) = a_xfield A"
        using ru by (simp add: arena_rep_def)
      show ?thesis
        unfolding rv
        apply (simp only: case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal by (rule vdst)
        subgoal by (rule vsrc)
        apply (rule runs_to_weaken[OF ms_arena_init'_spec[OF vsrc2]])
        apply (elim conjE)
        subgoal premises q for r' t
        proof -
          have spd: "ptr_span src ∩ arena_fp ?u2 dst = {}"
          proof -
            have "ptr_span src ∩ ptr_span dst = {}" using d arena_span_sub[of src s] arena_span_sub[of dst s] by blast
            then show ?thesis using cp by blast
          qed
          have rd2: "arena_rep t dst A ∧ arena_fp t dst = arena_fp ?u2 dst"
            by (rule arena_rep_frame[OF conjunct1[OF cp] q(3)]) (use spd in blast)
          have fr: "lframe (arena_fp s src ∪ arena_fp s dst) s t"
          proof -
            have "lframe (arena_fp s dst ∪ ptr_span dst ∪ ptr_span src) s t"
              using lframe_trans[OF lframe_trans[OF p(3) f2] q(3)] by simp
            then show ?thesis
              by (rule lframe_mono) (use arena_span_sub[of src s] arena_span_sub[of dst s] in blast)
          qed
          have ty: "∀x ∈ arena_fp s dst - ptr_span dst. ¬ fst (heap_typing t x)"
          proof
            fix x assume x: "x ∈ arena_fp s dst - ptr_span dst"
            have "x ∉ ptr_span src" using x d arena_span_sub[of src s] by blast
            then have "heap_typing t x = heap_typing u x"
              using lframe_typing_out[OF q(3)] lframe_typing_out[OF f2] x by simp
            then show "¬ fst (heap_typing t x)" using p(4) x by simp
          qed
          show ?thesis using rd2 cp q(1,2) xf hs ru fr ty False by simp
        qed
        done
    qed
    done
qed


section ‹Fine specs of ‹ms_vec_reserve› and ‹ms_vec_copy››

lemma int_reserve_vframe:
  assumes rep: "int.rep s v xs" and q: "q ≠ NULL"
  assumes post: "int.realloc_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) (unat c) s q t" and c: "0 < unat c"
  shows "vframe (int.blk s v ∪ {ptr_val q ..+ unat c * size_of TYPE(32 signed word)}) v s
           (heap_MsIntVec_C_update ((λh. h(v := MsIntVec_C.capacity_C_update (λ_. c) (h v))) ∘
                                    (λh. h(v := MsIntVec_C.data_C_update (λ_. q) (h v)))) t)"
proof -
  let ?p = "MsIntVec_C.data_C (heap_MsIntVec_C s v)"
  let ?OB = "int.blk s v" let ?NB = "{ptr_val q ..+ unat c * size_of TYPE(32 signed word)}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) * size_of TYPE(32 signed word)"
    by (rule int.rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = ?OB" by (simp add: osz int.blk_def)
  have P: "lframe (?OB ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
          "∀x ∈ ?NB. x ∈ ?OB ∨ ¬ fst (heap_typing s x)"
    using post q unfolding int.realloc_post_def Let_def ob by blast+
  have q_in: "ptr_val q ∈ ?NB" using c by (auto simp: intvl_def intro!: exI[of _ 0])
  have p_in: "?p ≠ NULL ⟹ ptr_val ?p ∈ ?OB" by (rule int.rep_data_in_blk[OF rep])
  have fr: "lframe (?OB ∪ ?NB) s t" using P(1) by (rule lframe_mono) (use q_in p_in in auto)
  have sv_ob: "ptr_span v ∩ ?OB = {}" by (rule int.rep_disj[OF rep])
  have sv_nb: "ptr_span v ∩ ?NB = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span v" "x ∈ ?NB"
      have "fst (heap_typing s x)" using int.rep_typed[OF rep] x by (auto simp: int.fp_def)
      then have False using P(2) x sv_ob by blast }
    then show ?thesis by blast
  qed
  have v1: "vframe (?OB ∪ ?NB) v s t" by (rule lframe_vframe[OF fr]) (use sv_ob sv_nb in blast)
  have v2: "vframe {} v t (heap_MsIntVec_C_update ((λh. h(v := MsIntVec_C.capacity_C_update (λ_. c) (h v))) ∘
                                    (λh. h(v := MsIntVec_C.data_C_update (λ_. q) (h v)))) t)"
    by (simp add: vframe_def comp_def ivec_restore)
  show ?thesis using vframe_trans[OF v1 v2] by simp
qed

lemma ms_vec_reserve'_fine:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ int.rep t v xs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v)) ∧
       vframe (int.blk s v ∪ int.blk t v) v s t ∧ fresh_in s (int.fp s v) (int.blk t v) ∧
       (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def int.fp_def)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p
  proof -
    note ok = int_reserve_ok[OF rep p(1-3,8) p(13,14)]
    have pos: "⋀c. unat mc ≤ unat c ⟹ 0 < unat c" using ok by simp
    show ?thesis using int_reserve_vframe[OF rep p(13) p(14) pos] ok by (simp add: int.blk_def)
  qed
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done


lemma ms_vec_copy'_fine:
  assumes rs: "int.rep s src xs" and rd: "int.rep s dst ys" and dis: "int.fp s src ∩ int.fp s dst = {}"
  shows "ms_vec_copy' src dst ∙ s ⦃λr t.
    (r = Result 1 ∧ int.rep t dst xs ∧ int.rep t src xs ∧ vframe (int.blk s dst ∪ int.blk t dst) dst s t ∧
       fresh_in s (int.fp s dst) (int.blk t dst)) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  have sd: "src ≠ dst" using dis ptr_span_self[of src] by (auto simp: int.fp_def)
  let ?n = "length xs"
  have ns: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s src)) = ?n" using int.rep_len[OF rs] by simp
  have c1: "((1::8 word) = 0) = False" by simp
  have succ: "⋀t1. int.rep t1 dst ys ⟹ unat (MsIntVec_C.size_C (heap_MsIntVec_C s src)) ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 dst)) ⟹
      vframe (int.blk s dst ∪ int.blk t1 dst) dst s t1 ⟹ fresh_in s (int.fp s dst) (int.blk t1 dst) ⟹
      do {
          guard (λs. IS_VALID(MsIntVec_C) s src);
          i ← whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s src))
                (λi. do {
                      guard (λs. IS_VALID(MsIntVec_C) s dst);
                      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_MsIntVec_C s dst) +⇩p uint i)));
                      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_MsIntVec_C s src) +⇩p uint i)));
                      modify (λs. heap_w32_update
                             (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s dst) +⇩p uint i) :=
                                    a (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s src) +⇩p uint i)))) s);
                      return (i + 1)
                    }) 0;
          guard (λs. IS_VALID(MsIntVec_C) s dst);
          modify (heap_MsIntVec_C_update (λa. a(dst := MsIntVec_C.size_C_update (λb. MsIntVec_C.size_C (a src)) (a dst))));
          return 1
        } ∙ t1 ⦃λr t. (r = Result 1 ∧ int.rep t dst xs ∧ int.rep t src xs ∧ vframe (int.blk s dst ∪ int.blk t dst) dst s t ∧
       fresh_in s (int.fp s dst) (int.blk t dst)) ∨ (r = Result 0 ∧ t = s)⦄"
  proof -
    fix t1
    assume r1: "int.rep t1 dst ys"
       and cp: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s src)) ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 dst))"
       and v1: "vframe (int.blk s dst ∪ int.blk t1 dst) dst s t1" and fr1: "fresh_in s (int.fp s dst) (int.blk t1 dst)"
    have l1: "lframe (int.blk s dst ∪ int.blk t1 dst ∪ ptr_span dst) s t1" using vframe_lframe[OF v1] by simp
    have dsrc: "(int.blk s dst ∪ int.blk t1 dst ∪ ptr_span dst) ∩ int.fp s src = {}"
      using dis fr1 int.rep_typed[OF rs] by (auto simp: fresh_in_def int.fp_def)
    note rs1 = int.rep_frame[OF rs l1 dsrc]
    have bd: "int.blk t1 dst ∩ int.fp t1 src = {}" using dsrc rs1 by blast
    have cap: "?n ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 dst))" using cp ns by simp
    have ns1: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t1 src)) = ?n" using rs1 ns by simp
    let ?d = "MsIntVec_C.data_C (heap_MsIntVec_C t1 dst)" let ?sr = "MsIntVec_C.data_C (heap_MsIntVec_C t1 src)"
    define J where "J = (λ(i::64 word) u. unat i ≤ ?n ∧ (∃h. u = heap_w32_update (λ_. h) t1) ∧
        (∀k<unat i. heap_w32 u (icell ?d k) = xs ! k) ∧ lframe (int.blk t1 dst) t1 u)"
    have scell: "⋀k. k < ?n ⟹ ptr_span (icell ?sr k) ∩ int.blk t1 dst = {}"
    proof -
      fix k assume "k < ?n"
      then have "ptr_span (icell ?sr k) ⊆ int.fp t1 src"
        using int.rep_cell_span[of k t1 src] int.rep_cap[OF rs1[THEN conjunct1]] by (auto simp: int.fp_def)
      then show "ptr_span (icell ?sr k) ∩ int.blk t1 dst = {}" using bd by blast
    qed
    have sval: "⋀k u. k < ?n ⟹ lframe (int.blk t1 dst) t1 u ⟹ heap_w32 u (icell ?sr k) = xs ! k"
    proof -
      fix k u assume k: "k < ?n" and f: "lframe (int.blk t1 dst) t1 u"
      have "heap_w32 u (icell ?sr k) = heap_w32 t1 (icell ?sr k)"
        using f scell[OF k] by (simp add: lframe_def heaps_agree_def Int_commute)
      then show "heap_w32 u (icell ?sr k) = xs ! k" using int.rep_cell_val[OF rs1[THEN conjunct1]] k by simp
    qed
    show "?thesis t1"
      apply runs_to_vcg
      subgoal using rs1 int.rep_valid by blast
      apply (rule runs_to_whileLoop[where I="λr u. ∃i. r = Result i ∧ J i u" and R="measure (λ(i, u). ?n - unat i)"])
      subgoal by simp
      subgoal by (auto simp: J_def intro!: exI[of _ "heap_w32 t1"])
      subgoal premises q for i u
      proof -
        have j: "J i u" using q by simp
        obtain h where uh: "u = heap_w32_update (λ_. h) t1" using j by (auto simp: J_def)
        have hv: "heap_MsIntVec_C u = heap_MsIntVec_C t1" using uh by simp
        have ie: "unat i = ?n" using q(1) j hv ns1 by (auto simp: J_def word_less_nat_alt)
        let ?t = "heap_MsIntVec_C_update (λa. a(dst := MsIntVec_C.size_C_update (λb. MsIntVec_C.size_C (a src)) (a dst))) u"
        have rd': "int.rep ?t dst xs ∧ int.blk ?t dst = int.blk t1 dst ∧ int.fp ?t dst = int.fp t1 dst"
          apply (rule int.rep_update[OF r1])
          using uh j ie ns1 cap sd by (auto simp: J_def fun_upd_apply)
        have rs': "int.rep ?t src xs"
        proof -
          have "int.rep u src xs" using rs1 int.rep_frame[OF rs1[THEN conjunct1], of "int.blk t1 dst" u] j bd
            by (auto simp: J_def Int_commute)
          then show ?thesis using sd by (simp add: int.rep_def int.blk_def)
        qed
        have vf: "vframe (int.blk s dst ∪ int.blk ?t dst) dst s ?t"
        proof -
          have "vframe (int.blk t1 dst) dst t1 u"
            by (rule lframe_vframe) (use j int.rep_disj[OF r1] in ‹auto simp: J_def›)
          moreover have "vframe {} dst u ?t" by (simp add: vframe_def comp_def ivec_restore)
          ultimately show ?thesis using vframe_trans[OF vframe_trans[OF v1]] rd' by fastforce
        qed
        show ?thesis
          apply (rule conjI)
           apply (simp only: Result_eq_Result simp_thms all_simps)
           apply runs_to_vcg
           subgoal using int.rep_valid[OF r1] uh by simp
           using rd' rs' vf fr1 apply simp
          apply simp
          done
      qed
      subgoal by simp
      subgoal premises q for i u
      proof -
        have j: "J i u" using q by simp
        obtain h where uh: "u = heap_w32_update (λ_. h) t1" using j by (auto simp: J_def)
        have hv: "heap_MsIntVec_C u = heap_MsIntVec_C t1" using uh by simp
        have il: "unat i < ?n" using q(1) hv ns1 by (simp add: word_less_nat_alt)
        have i1: "unat (i + 1) = Suc (unat i)"
          using il int.rep_bound[OF r1] cap unat_lt2p[of i] by (subst unat_add_lem[THEN iffD1]) (simp_all add: addr_card)
        have ui: "uint i = int (unat i)" by (simp only: uint_nat)
        have dv: "IS_VALID(32 word) u (icell ?d (unat i))"
          using int.rep_cell_valid[OF r1, of "unat i"] il cap uh by simp
        have sv: "IS_VALID(32 word) u (icell ?sr (unat i))"
          using int.rep_cell_valid[OF rs1[THEN conjunct1], of "unat i"] il int.rep_cap[OF rs1[THEN conjunct1]] uh by simp
        have sx: "heap_w32 u (icell ?sr (unat i)) = xs ! unat i" using sval[OF il, of u] j by (auto simp: J_def)
        let ?u' = "heap_w32_update (λa. a(icell ?d (unat i) := a (icell ?sr (unat i)))) u"
        have j': "J (i + 1) ?u'"
          unfolding J_def
        proof (intro conjI)
          show "unat (i + 1) ≤ ?n" using i1 il by simp
          show "∃h. ?u' = heap_w32_update (λ_. h) t1" by (rule exI[of _ "heap_w32 ?u'"]) (simp add: uh)
          show "∀k<unat (i + 1). heap_w32 ?u' (icell ?d k) = xs ! k"
          proof (intro allI impI)
            fix k assume "k < unat (i + 1)"
            then have k: "k < Suc (unat i)" using i1 by simp
            show "heap_w32 ?u' (icell ?d k) = xs ! k"
            proof (cases "k = unat i")
              case True then show ?thesis using sx by simp
            next
              case False
              then have "icell ?d k ≠ icell ?d (unat i)"
                using int.cell_cc_neq[OF r1, of k "unat i"] k il cap by simp
              then show ?thesis using j k False by (auto simp: J_def)
            qed
          qed
          have "lframe (int.blk t1 dst) u ?u'"
            by (rule lframe_heap_w32_upd[where v="icell ?d (unat i)"])
               (use int.rep_cell_span[of "unat i" t1 dst] il cap in ‹auto simp: fun_upd_apply›)
          then show "lframe (int.blk t1 dst) t1 ?u'" using lframe_trans j by (fastforce simp: J_def)
        qed
        show ?thesis
          unfolding ui
          apply runs_to_vcg
          subgoal using int.rep_valid[OF r1] uh by simp
          subgoal using dv hv by simp
          subgoal using sv hv by simp
          subgoal using j' hv by simp
          subgoal using i1 il by simp
          done
      qed
      done
  qed
  show ?thesis
    unfolding ms_vec_copy'_def
    apply (simp only: sd simp_thms condition_False)
    apply runs_to_vcg
    subgoal by (rule int.rep_valid[OF rs])
    apply (rule runs_to_weaken[OF ms_vec_reserve'_fine[OF rd]])
    apply (elim disjE conjE)
     apply hypsubst_thin
     apply (simp only: case_exception_or_result_Result c1 condition_False)
     apply (rule succ; assumption)
    apply hypsubst_thin
    apply (simp only: case_exception_or_result_Result)
    apply runs_to_vcg
    done
qed


section ‹‹ms_clause_create››

text ‹‹tframe A B s t›: ‹t› differs from ‹s› only inside ‹A ∪ B›, and the
  typing of ‹A› is unchanged (used for the stack-allocated clause of
  ‹ms_arena_alloc›, whose root object must survive the call).›
definition tframe :: "addr set ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "tframe A B s t ≡ lframe (A ∪ B) s t ∧ (∀x∈A. heap_typing t x = heap_typing s x)"

lemma vframe_typing_out: "vframe A v s t ⟹ x ∉ A ⟹ heap_typing t x = heap_typing s x"
  unfolding vframe_def by (drule lframe_typing_out) simp_all

definition create_ok :: "int list ⇒ bool ⇒ bool ⇒ bool" where
  "create_ok L x lr ≡ ∀l∈set L. 0 ≤ l ∨ (x ∧ ¬ lr ∧ length L = 1 ∧ l = -2)"

definition new_clause :: "int list ⇒ bool ⇒ bool ⇒ cval" where
  "new_clause L x lr ≡ ⦇c_lits = L, c_learnt = lr, c_xtra = x, c_mark = 0, c_act = 0,
                        c_absw = (if x ∧ ¬ lr then absw_of L else 0)⦈"

lemma create_ok_calc: "create_ok L True False ⟹ calc_ok L"
  by (cases L) (auto simp: create_ok_def calc_ok_def)

lemma lits_ok_sint: "lits_ok (map sint (ws :: 32 word list))"
  unfolding lits_ok_def
proof (clarsimp)
  fix w :: "32 word"
  show "- 2147483648 ≤ sint w ∧ sint w ≤ 2147483647" using sint_ge[of w] sint_lt[of w] by simp
qed

lemma woi_sint_map: "map word_of_int (map sint ws) = (ws :: 32 word list)"
  by (induct ws) simp_all

lemma woi_sint_comp: "map (word_of_int ∘ sint) ws = (ws :: 32 word list)"
  by (induct ws) simp_all

lemma ms_clause_create'_spec:
  assumes rl: "int.rep s lits ws" and vo: "IS_VALID(MsClause_C) s out"
  assumes dj: "ptr_span out ∩ int.fp s lits = {}" and ux: "use_extra = 0 ∨ use_extra = 1"
  shows "ms_clause_create' lits use_extra lt out ∙ s ⦃λr t.
    (r = Result 1 ∧ create_ok (map sint ws) (use_extra ≠ 0) (lt ≠ 0) ∧
       clause_rep t out (new_clause (map sint ws) (use_extra ≠ 0) (lt ≠ 0)) ∧ int.rep t lits ws ∧
       tframe (ptr_span out) (int.blk t (lits_of out)) s t ∧ fresh_in s (ptr_span out) (int.blk t (lits_of out))) ∨
    (r = Result 0 ∧ int.rep t (lits_of out) [] ∧ int.blk t (lits_of out) = {} ∧ IS_VALID(MsClause_C) t out ∧
       int.rep t lits ws ∧ tframe (ptr_span out) {} s t)⦄"
proof -
  let ?v = "lits_of out"
  let ?L = "map sint ws" let ?x = "use_extra ≠ 0" let ?lr = "lt ≠ 0"
  let ?n = "length ws"
  define P where "P = (λu. heap_typing u = heap_typing s ∧ ghost'state_'' u = ghost'state_'' s ∧
      heap_w32 u = heap_w32 s ∧ heap_MsIntVec_C u = (heap_MsIntVec_C s)(?v := MsIntVec_C NULL 0 0) ∧
      learnt_C (heap_MsClause_C u out) = lt ∧ has_extra_C (heap_MsClause_C u out) = use_extra ∧
      mark_C (heap_MsClause_C u out) = 0 ∧ abstraction_C (extra_C (heap_MsClause_C u out)) = 0 ∧
      MsRealF_C.bits_C (MsClause_C'extra_C'struct.activity_C (extra_C (heap_MsClause_C u out))) = 0 ∧
      lframe (ptr_span out) s u)"
  have gen: "⋀f Q u0. (⋀u. P u ⟹ f ∙ u ⦃Q⦄) ⟹ P u0 ⟹ f ∙ u0 ⦃Q⦄" by blast
  have svdis: "ptr_span ?v ∩ int.fp s lits = {}" using dj clause_lits_span[of out] by blast
  have vne: "lits ≠ ?v"
  proof
    assume "lits = ?v"
    then show False using svdis ptr_span_self[of ?v] by (auto simp: int.fp_def)
  qed
  have Pf: "⋀u. P u ⟹ int.rep u lits ws ∧ int.fp u lits = int.fp s lits ∧ int.rep u ?v [] ∧
                       int.blk u ?v = {} ∧ IS_VALID(MsClause_C) u out"
  proof -
    fix u assume p: "P u"
    have hv: "heap_MsIntVec_C u lits = heap_MsIntVec_C s lits" using p vne by (simp add: P_def)
    have r1: "int.rep u lits ws" using rl p hv by (simp add: P_def int.rep_def int.blk_def)
    have b1: "int.fp u lits = int.fp s lits" using p hv by (simp add: P_def int.fp_def int.blk_def)
    have vu: "IS_VALID(MsClause_C) u out" using vo p by (simp add: P_def)
    have r2: "int.rep u ?v [] ∧ int.blk u ?v = {}"
      by (rule int.rep_empty) (use p valid_lits[OF vu] in ‹simp_all add: P_def›)
    show "int.rep u lits ws ∧ int.fp u lits = int.fp s lits ∧ int.rep u ?v [] ∧
          int.blk u ?v = {} ∧ IS_VALID(MsClause_C) u out" using r1 b1 vu r2 by simp
  qed
  show ?thesis
    unfolding ms_clause_create'_def ms_vec_init'_def
    apply runs_to_vcg
    subgoal by (rule vo)
    subgoal by (rule valid_lits[OF vo])
    subgoal by (rule int.rep_valid[OF rl])
    apply (rule gen)
     prefer 2
     subgoal unfolding P_def
       apply (simp add: heap_MsClause_C.read_write_same)
       apply (rule conjI)
        apply (simp add: lits_heap fun_eq_iff)
       apply (rule lframe_mono[OF lframe_trans[OF lframe_heap_MsIntVec_C_upd0[where v="lits_of out"] lframe_heap_MsClause_C_map0]])
        apply (simp add: comp_def)
       using clause_lits_span[of out] by auto
    subgoal premises p for u
    proof -
      note pf = Pf[OF p]
      have r1: "int.rep u lits ws" and r2: "int.rep u ?v []" and b2: "int.blk u ?v = {}"
        and vu: "IS_VALID(MsClause_C) u out" and fpl: "int.fp u lits = int.fp s lits" using pf by simp_all
      have lfu: "lframe (ptr_span out) s u" and ty: "heap_typing u = heap_typing s" using p by (simp_all add: P_def)
      have tfu: "tframe (ptr_span out) {} s u" using lfu ty by (simp add: tframe_def)
      have fl: "learnt_C (heap_MsClause_C u out) = lt" "has_extra_C (heap_MsClause_C u out) = use_extra"
        "mark_C (heap_MsClause_C u out) = 0" "abstraction_C (extra_C (heap_MsClause_C u out)) = 0"
        "MsRealF_C.bits_C (MsClause_C'extra_C'struct.activity_C (extra_C (heap_MsClause_C u out))) = 0"
        using p by (simp_all add: P_def)
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u lits)) = ?n" using int.rep_len[OF r1] by simp
      have cap: "?n ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u lits))" using int.rep_cap[OF r1] by simp
      have dis: "int.fp u lits ∩ int.fp u ?v = {}"
        using svdis fpl b2 by (auto simp: int.fp_def)
      define okk where "okk k ⟷ 0 ≤ sint (ws ! k) ∨ (?x ∧ ¬ ?lr ∧ ?n = 1 ∧ sint (ws ! k) = -2)" for k
      have cok: "create_ok ?L ?x ?lr ⟷ (∀k<?n. okk k)"
        by (simp add: create_ok_def okk_def all_set_conv_all_nth)
      have m2: "⋀w::32 word. (w = 0xFFFFFFFE) = (sint w = -2)"
      proof -
        fix w :: "32 word"
        have "sint (0xFFFFFFFE :: 32 word) = -2" by simp
        then show "(w = 0xFFFFFFFE) = (sint w = -2)" by (metis word_sint.Rep_inject)
      qed
      have cellv: "⋀w::64 word. unat w < ?n ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (heap_MsIntVec_C u lits) +⇩p uint w))"
        using int_cell_valid_w[OF r1] cap by (meson less_le_trans)
      have cellx: "⋀w::64 word. unat w < ?n ⟹ heap_w32 u (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (heap_MsIntVec_C u lits) +⇩p uint w)) = ws ! unat w"
        using int_cell_val_w[OF r1] by blast
      have n1: "(MsIntVec_C.size_C (heap_MsIntVec_C u lits) = 1) = (?n = 1)" using sz by (simp add: word_unat_eq_iff)
      have nb: "?n < 2 ^ 64" using sz unat_lt2p[of "MsIntVec_C.size_C (heap_MsIntVec_C u lits)"] by simp
      have hx: "has_extra_C (heap_MsClause_C u out) = (if ?x then 1 else 0)" using fl(2) ux by auto
      text ‹State after a successful copy.›
      have after: "⋀t3. int.rep t3 ?v ws ⟹ int.rep t3 lits ws ⟹ vframe (int.blk u ?v ∪ int.blk t3 ?v) ?v u t3 ⟹
          fresh_in u (int.fp u ?v) (int.blk t3 ?v) ⟹
          clause_rep t3 out ((new_clause ?L ?x ?lr)⦇c_absw := 0⦈) ∧
          tframe (ptr_span out) (int.blk t3 ?v) s t3 ∧ fresh_in s (ptr_span out) (int.blk t3 ?v)"
      proof -
        fix t3 assume a1: "int.rep t3 ?v ws" and a2: "int.rep t3 lits ws"
          and a3: "vframe (int.blk u ?v ∪ int.blk t3 ?v) ?v u t3" and a4: "fresh_in u (int.fp u ?v) (int.blk t3 ?v)"
        have v3: "vframe (int.blk t3 ?v) ?v u t3" using a3 b2 by simp
        have dout: "ptr_span out ∩ int.blk t3 ?v = {}"
        proof -
          { fix x assume x: "x ∈ ptr_span out" "x ∈ int.blk t3 ?v"
            have "fst (heap_typing u x)" using ptr_valid_typed[OF vu] x(1) by blast
            then have "x ∈ int.fp u ?v" using a4 x(2) by (auto simp: fresh_in_def)
            then have "x ∈ ptr_span ?v" using b2 by (simp add: int.fp_def)
            then have False using int.rep_disj[OF a1] x(2) by blast }
          then show ?thesis by blast
        qed
        note hc = vframe_heap_clause[OF v3 dout]
        have cr: "clause_rep t3 out ((new_clause ?L ?x ?lr)⦇c_absw := 0⦈)"
          unfolding clause_rep_def clause_fields_def new_clause_def
          using hc vu a1 dout fl hx lits_ok_sint[of ws] by (simp add: woi_sint_comp)
        have l3: "lframe (int.blk t3 ?v ∪ ptr_span ?v) u t3" using vframe_lframe[OF v3] by simp
        have fr: "lframe (ptr_span out ∪ int.blk t3 ?v) s t3"
          using lframe_trans[OF lfu l3] clause_lits_span[of out] by (auto elim: lframe_mono)
        have fs: "fresh_in s (ptr_span out) (int.blk t3 ?v)"
        proof (unfold fresh_in_def, intro ballI)
          fix x assume x: "x ∈ int.blk t3 ?v"
          show "x ∈ ptr_span out ∨ ¬ fst (heap_typing s x)"
          proof (cases "x ∈ ptr_span out")
            case False
            then have "heap_typing u x = heap_typing s x" using lframe_typing_out[OF lfu] by simp
            moreover have "x ∈ int.fp u ?v ∨ ¬ fst (heap_typing u x)" using a4 x by (simp add: fresh_in_def)
            ultimately show ?thesis using False b2 clause_lits_span[of out] by (auto simp: int.fp_def)
          qed simp
        qed
        have tyo: "∀x∈ptr_span out. heap_typing t3 x = heap_typing s x"
          using vframe_typing_out[OF v3] dout ty by auto
        show "clause_rep t3 out ((new_clause ?L ?x ?lr)⦇c_absw := 0⦈) ∧
          tframe (ptr_span out) (int.blk t3 ?v) s t3 ∧ fresh_in s (ptr_span out) (int.blk t3 ?v)"
          using cr fr fs tyo by (simp add: tframe_def)
      qed
      show ?thesis
        apply (rule runs_to_whileLoop[where R="measure (λ(i, t). ?n - unat i)" and
           I="λr t. t = u ∧ ((∃i. r = Result i ∧ unat i ≤ ?n ∧ (∀k<unat i. okk k)) ∨
                              (r = Exn 0 ∧ ¬ create_ok ?L ?x ?lr))"])
        subgoal by simp
        subgoal by simp
        subgoal premises q for i t
        proof -
          have tu: "t = u" and il: "unat i ≤ ?n" and ok: "∀k<unat i. okk k" using q(2) by auto
          have ie: "unat i = ?n" using q(1) il sz tu by (simp add: word_less_nat_alt)
          have co: "create_ok ?L ?x ?lr" using ok ie cok by simp
          show ?thesis
            unfolding tu
            apply (rule conjI)
             apply (simp only: Result_eq_Result simp_thms all_simps)
             apply runs_to_vcg
             apply (rule runs_to_weaken[OF ms_vec_copy'_fine[OF r1 r2 dis]])
             apply (elim disjE conjE)
              subgoal premises c for r t3
              proof -
                note af = after[OF c(2) c(3) c(4) c(5)]
                let ?cv0 = "(new_clause ?L ?x ?lr)⦇c_absw := 0⦈"
                have crep: "clause_rep t3 out ?cv0" using af by simp
                have fr3: "lframe (ptr_span out ∪ int.blk t3 ?v) s t3" and fs3: "fresh_in s (ptr_span out) (int.blk t3 ?v)"
                  and ty3: "∀x∈ptr_span out. heap_typing t3 x = heap_typing s x"
                  using af by (simp_all add: tframe_def)
                have r3: "int.rep t3 lits ws" by (rule c(3))
                have keep: "⋀f cv'. literals_C (f (heap_MsClause_C t3 out)) = literals_C (heap_MsClause_C t3 out) ⟹
                    clause_fields (f (heap_MsClause_C t3 out)) cv' ⟹ c_lits cv' = c_lits ?cv0 ⟹
                    clause_rep (heap_MsClause_C_map out f t3) out cv' ∧
                    int.blk (heap_MsClause_C_map out f t3) ?v = int.blk t3 ?v ∧
                    int.rep (heap_MsClause_C_map out f t3) lits ws ∧
                    tframe (ptr_span out) (int.blk t3 ?v) s (heap_MsClause_C_map out f t3)"
                proof -
                  fix f cv' assume l: "literals_C (f (heap_MsClause_C t3 out)) = literals_C (heap_MsClause_C t3 out)"
                    and cf: "clause_fields (f (heap_MsClause_C t3 out)) cv'" and cl: "c_lits cv' = c_lits ?cv0"
                  note cm = clause_rep_map[where f=f, OF crep l cf cl]
                  have hv: "heap_MsIntVec_C (heap_MsClause_C_map out f t3) = heap_MsIntVec_C t3"
                    using l by (simp add: lits_heap)
                  have "int.rep (heap_MsClause_C_map out f t3) lits ws" using r3 hv by (simp add: int.rep_def int.blk_def)
                  moreover have "lframe (ptr_span out ∪ int.blk t3 ?v) s (heap_MsClause_C_map out f t3)"
                    using lframe_trans[OF fr3 lframe_heap_MsClause_C_map0[of out t3 f]] by (auto elim: lframe_mono)
                  ultimately show "clause_rep (heap_MsClause_C_map out f t3) out cv' ∧
                    int.blk (heap_MsClause_C_map out f t3) ?v = int.blk t3 ?v ∧
                    int.rep (heap_MsClause_C_map out f t3) lits ws ∧
                    tframe (ptr_span out) (int.blk t3 ?v) s (heap_MsClause_C_map out f t3)" using cm ty3 by (simp add: tframe_def)
                qed
                have cf0: "clause_fields (heap_MsClause_C t3 out) ?cv0" using crep by (simp add: clause_rep_def)
                note k1 = keep[of "λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update (λa. MsRealF_C 0))
                                        (heap_MsClause_C t3 out)" ?cv0, simplified]
                have c1': "((1::8 word) = 0) = False" by simp
                have ncx: "¬ ?x ∨ ?lr ⟹ new_clause ?L ?x ?lr = ?cv0" by (auto simp: new_clause_def)
                have nc1: "new_clause ?L True False = ?cv0⦇c_absw := absw_of ?L⦈" if "?x" "¬ ?lr"
                  using that by (simp add: new_clause_def)
                show ?thesis
                  unfolding c(1)
                  apply (simp only: case_exception_or_result_Result Result_eq_Result simp_thms all_simps Result_neq_Exn)
                  apply runs_to_vcg
                  subgoal using clause_rep_valid[OF crep] .
                  subgoal using co by simp
                  subgoal using k1 cf0 by (simp add: clause_fields_def new_clause_def)
                  subgoal using k1 cf0 by (simp add: clause_fields_def new_clause_def)
                  subgoal using k1 cf0 by (simp add: clause_fields_def new_clause_def)
                  subgoal using k1 cf0 fs3 by (simp add: clause_fields_def new_clause_def)
                  subgoal premises e
                    apply (rule runs_to_weaken[OF ms_clause_calc_abstraction'_spec[OF crep]])
                    subgoal premises g for r t
                    proof -
                      have cond: "c_xtra ?cv0 ∧ ¬ c_learnt ?cv0 ∧ calc_ok (c_lits ?cv0)"
                        using e co create_ok_calc[of ?L] by (simp add: new_clause_def)
                      then have rr: "r = Result 1" and
                        tt: "t = heap_MsClause_C_map out (extra_C_update (abstraction_C_update (λ_. absw_of ?L))) t3"
                        using g by (simp_all add: new_clause_def)
                      note k2 = keep[of "extra_C_update (abstraction_C_update (λ_. absw_of ?L))" "?cv0⦇c_absw := absw_of ?L⦈"]
                      have k2': "clause_rep t out (?cv0⦇c_absw := absw_of ?L⦈) ∧ int.blk t ?v = int.blk t3 ?v ∧
                                 int.rep t lits ws ∧ tframe (ptr_span out) (int.blk t3 ?v) s t"
                        unfolding tt by (rule k2) (use cf0 in ‹simp_all add: clause_fields_def›)
                      have eq: "?cv0⦇c_absw := absw_of ?L⦈ = new_clause ?L ?x ?lr" using e by (simp add: new_clause_def)
                      have ct: "clause_rep t out (new_clause ?L ?x ?lr)" using k2' by (simp only: eq)
                      have bt: "int.blk t ?v = int.blk t3 ?v" and rt: "int.rep t lits ws"
                        and ft: "tframe (ptr_span out) (int.blk t3 ?v) s t" using k2' by simp_all
                      show ?thesis
                        unfolding rr
                        apply (simp only: Result_eq_Result simp_thms all_simps Result_neq_Exn runs_to_yield_iff)
                        using ct bt rt ft co fs3 by simp
                    qed
                    done
                  subgoal using co by simp
                  subgoal using crep ncx by simp
                  subgoal using r3 .
                  subgoal using af by simp
                  subgoal using fs3 by simp
                  done
              qed
             subgoal premises c for r t
               unfolding c(1) c(2)
               apply (simp only: Result_eq_Result simp_thms all_simps Result_neq_Exn)
               apply runs_to_vcg
               using pf tfu by auto
            apply (simp only: Result_neq_Exn simp_thms all_simps)
            done
        qed
        subgoal premises q for e t
        proof -
          have tu: "t = u" and e0: "Exception e = Exn 0" using q by (auto simp: Exception_eq_Result)
          have es: "e = Some 0" using e0 by (simp add: Exn_def)
          show ?thesis
            unfolding es tu Exn_def[symmetric]
            apply (intro conjI allI impI)
              apply (simp only: Exn_neq_Result)
             apply (simp only: Exn_neq_Result)
            using pf tfu by auto
        qed
        subgoal premises q for i t
        proof -
          have tu: "t = u" and il: "unat i ≤ ?n" and ok: "∀k<unat i. okk k" using q(2) by auto
          have ilt: "unat i < ?n" using q(1) sz tu by (simp add: word_less_nat_alt)
          have i1: "unat (i + 1) = Suc (unat i)" using ilt nb by (subst unat_add_lem[THEN iffD1]) simp_all
          have bad: "sint (ws ! unat i) < 0 ⟹ ¬ (?x ∧ ¬ ?lr ∧ ?n = 1 ∧ sint (ws ! unat i) = -2) ⟹
                      ¬ create_ok ?L ?x ?lr"
            using cok ilt by (auto simp: okk_def)
          have good: "¬ (sint (ws ! unat i) < 0 ∧ ¬ (?x ∧ ¬ ?lr ∧ ?n = 1 ∧ sint (ws ! unat i) = -2)) ⟹
                       ∀k<Suc (unat i). okk k"
            using ok by (auto simp: okk_def less_Suc_eq)
          show ?thesis
            unfolding tu
            apply runs_to_vcg
            using cellv[OF ilt] cellx[OF ilt] n1 m2 bad good i1 ilt
            by (auto simp: liftE_def)
        qed
        done
    qed
    done
qed


section ‹‹arena_reserve_slot››

lemma alloc_lits_heap:
  "literals_C (clause_C (heap_MsAllocation_C s q)) = heap_MsIntVec_C s (lits_of (clause_of q))"
  "clause_C (heap_MsAllocation_C s q) = heap_MsClause_C s (clause_of q)"
  by (simp_all add: heap_MsAllocation_C_def heap_MsClause_C_def)

lemma arena_rep_realloc:
  assumes rep: "arena_rep s a A" and q: "q ≠ NULL"
  assumes post: "alloc.realloc_post (aslots s a) (unat c) s q t1"
  assumes c: "length (a_slots A) ≤ unat c" "0 < unat c"
  defines "t' ≡ heap_MsArena_C_map a (λ_. MsArena_C.capacity_C_update (λ_. c)
                   (heap_MsArena_C (heap_MsArena_C_map a (λ_. slots_C_update (λ_. q) (heap_MsArena_C t1 a)) t1) a))
                   (heap_MsArena_C_map a (λ_. slots_C_update (λ_. q) (heap_MsArena_C t1 a)) t1)"
  shows "IS_VALID(MsArena_C) t1 a ∧ arena_rep t' a A ∧
         lframe (arena_fp s a ∪ alloc.blk t' a) s t' ∧ fresh_in s (arena_fp s a) (alloc.blk t' a) ∧
         arena_fp t' a ⊆ arena_fp s a ∪ alloc.blk t' a ∧ unat (MsArena_C.capacity_C (heap_MsArena_C t' a)) = unat c"
proof -
  let ?n = "length (a_slots A)" let ?NB = "{ptr_val q ..+ unat c * size_of TYPE(MsAllocation_C)}"
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have len: "length cs = ?n" using alloc.rep_len[OF cs] arena_rep_count[OF rep] by simp
  let ?t1' = "heap_MsArena_C_map a (λ_. slots_C_update (λ_. q) (heap_MsArena_C t1 a)) t1"
  have u1: "lframe (ptr_span a) t1 t'"
    unfolding t'_def by (rule lframe_mono[OF lframe_trans[OF lframe_heap_MsArena_C_map0 lframe_heap_MsArena_C_map0]]) simp
  have ht: "heap_MsArena_C t' a = (heap_MsArena_C t1 a)⦇slots_C := q, MsArena_C.capacity_C := c⦈"
    by (simp add: t'_def heap_MsArena_C.read_write_same)
  note st = alloc.realloc_step[OF cs post q, unfolded len, OF c u1]
  have st': "IS_VALID(MsArena_C) t1 a ∧ alloc.rep t' a cs ∧ alloc.blk t' a = ?NB ∧
         lframe (alloc.fp s a ∪ ?NB) s t' ∧ fresh_in s (alloc.fp s a) ?NB"
    by (rule st) (simp_all add: t'_def heap_MsArena_C.read_write_same)
  have P: "∀i < unat c. (i + 1) * size_of TYPE(MsAllocation_C) ≤ old_size (ghost'state_'' s) (aslots s a) ⟶
              IS_VALID(MsAllocation_C) s (aslots s a +⇩p int i) ⟶
              heap_MsAllocation_C t1 (q +⇩p int i) = heap_MsAllocation_C s (aslots s a +⇩p int i)"
          "∀i < unat c. root_ptr_valid (heap_typing t1) (q +⇩p int i)"
          "lframe ({ptr_val (aslots s a) ..+ old_size (ghost'state_'' s) (aslots s a)} ∪ ?NB ∪
                   (if aslots s a = NULL then {} else {ptr_val (aslots s a)}) ∪ {ptr_val q}) s t1"
          "∀x ∈ ?NB. x ∈ {ptr_val (aslots s a) ..+ old_size (ghost'state_'' s) (aslots s a)} ∨ ¬ fst (heap_typing s x)"
    using post q unfolding alloc.realloc_post_def Let_def by blast+
  have osz: "old_size (ghost'state_'' s) (aslots s a) = unat (MsArena_C.capacity_C (heap_MsArena_C s a)) * size_of TYPE(MsAllocation_C)"
    by (rule alloc.rep_old_size[OF cs])
  have cap: "?n ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have hc: "⋀j. j < ?n ⟹ heap_MsAllocation_C t' (q +⇩p int j) = heap_MsAllocation_C s (acell s a j)"
  proof -
    fix j assume j: "j < ?n"
    have "(j + 1) * size_of TYPE(MsAllocation_C) ≤ old_size (ghost'state_'' s) (aslots s a)"
      using j cap osz by (simp add: mult_le_mono1)
    then have "heap_MsAllocation_C t1 (q +⇩p int j) = heap_MsAllocation_C s (acell s a j)"
      using P(1) arena_cell_valid[OF rep, of j] j c cap by simp
    then show "heap_MsAllocation_C t' (q +⇩p int j) = heap_MsAllocation_C s (acell s a j)" by (simp add: t'_def)
  qed
  have vt: "⋀j. j < ?n ⟹ IS_VALID(MsAllocation_C) t' (q +⇩p int j)"
    using P(2) c by (auto simp: t'_def intro: core.root_ptr_valid_ptr_valid)
  have fr1: "lframe (alloc.fp s a ∪ ?NB) s t'" and fresh: "fresh_in s (alloc.fp s a) ?NB" using st' by simp_all
  have nbsp: "⋀j. j < ?n ⟹ ptr_span (q +⇩p int j) ⊆ ?NB"
  proof -
    fix j assume "j < ?n" then show "ptr_span (q +⇩p int j) ⊆ ?NB" using cell_span_sub[of j "unat c" q] c by simp
  qed
  have ad: "∀j<?n. lblk s a j ∩ alloc.fp s a = {}" and
       pd: "∀j<?n. ∀k<?n. j ≠ k ⟶ lblk s a j ∩ lblk s a k = {}"
    using rep by (simp_all add: arena_rep_def)
  have lnb: "⋀j. j < ?n ⟹ lblk s a j ∩ ?NB = {}"
  proof -
    fix j assume j: "j < ?n"
    { fix x assume x: "x ∈ lblk s a j" "x ∈ ?NB"
      have "fst (heap_typing s x)" using arena_rep_typed[OF rep] lblk_sub_fp[of j s a] arena_rep_count[OF rep] j x(1) by auto
      then have "x ∈ alloc.fp s a" using fresh x(2) by (auto simp: fresh_in_def)
      then have False using ad j x(1) by blast }
    then show "lblk s a j ∩ ?NB = {}" by blast
  qed
  have sl: "⋀j. j < ?n ⟹ slot_rep t' (q +⇩p int j) (a_slots A ! j) ∧ lblk t' a j = lblk s a j"
  proof -
    fix j assume j: "j < ?n"
    let ?p = "acell s a j" let ?q = "q +⇩p int j"
    have sr: "slot_rep s ?p (a_slots A ! j)" by (rule arena_rep_slot[OF rep j])
    have cr: "clause_rep s (clause_of ?p) (s_cl (a_slots A ! j))" using sr by (simp add: slot_rep_def)
    have h: "heap_MsAllocation_C t' ?q = heap_MsAllocation_C s ?p" by (rule hc[OF j])
    have vc: "IS_VALID(MsClause_C) t' (clause_of ?q)" by (rule valid_clause[OF vt[OF j]])
    have vl: "IS_VALID(MsIntVec_C) t' (lits_of (clause_of ?q))" by (rule valid_lits[OF vc])
    have bl: "int.blk s (lits_of (clause_of ?p)) = lblk s a j" by (simp add: lblk_def)
    have sq: "ptr_span (clause_of ?q) ⊆ ?NB" using alloc_clause_span[of ?q] nbsp[OF j] by blast
    have sv: "ptr_span (lits_of (clause_of ?q)) ⊆ ?NB" using clause_lits_span[of "clause_of ?q"] sq by blast
    have dX: "(alloc.fp s a ∪ ?NB) ∩ int.blk s (lits_of (clause_of ?p)) = {}" using ad lnb j bl by blast
    have hv: "heap_MsIntVec_C t' (lits_of (clause_of ?q)) = heap_MsIntVec_C s (lits_of (clause_of ?p))"
      using h alloc_lits_heap(1)[of t' ?q] alloc_lits_heap(1)[of s ?p] by simp
    note mv = int.rep_move[OF clause_rep_lits[OF cr] fr1 dX vl, simplified hv]
    have rl: "int.rep t' (lits_of (clause_of ?q)) (map word_of_int (c_lits (s_cl (a_slots A ! j)))) ∧
              int.blk t' (lits_of (clause_of ?q)) = lblk s a j"
      using mv sv lnb[OF j] bl by blast
    have hcl: "heap_MsClause_C t' (clause_of ?q) = heap_MsClause_C s (clause_of ?p)"
      using h alloc_lits_heap(2)[of t' ?q] alloc_lits_heap(2)[of s ?p] by simp
    have crep: "clause_rep t' (clause_of ?q) (s_cl (a_slots A ! j))"
      using cr rl vc hcl sq lnb[OF j] by (auto simp: clause_rep_def)
    have "slot_rep t' ?q (a_slots A ! j)" using crep sr h by (simp add: slot_rep_def)
    moreover have "lblk t' a j = lblk s a j" using rl ht by (simp add: lblk_def)
    ultimately show "slot_rep t' ?q (a_slots A ! j) ∧ lblk t' a j = lblk s a j" by simp
  qed
  have ha1: "heap_MsArena_C t1 a = heap_MsArena_C s a"
  proof -
    have "ptr_span a ∩ alloc.blk s a = {}" using alloc.rep_disj[OF cs] by simp
    moreover have "ptr_span a ∩ ?NB = {}"
      using P(4) osz alloc.rep_typed[OF cs] alloc.rep_disj[OF cs] by (fastforce simp: alloc.fp_def alloc.blk_def)
    moreover have "aslots s a ≠ NULL ⟹ ptr_val (aslots s a) ∈ alloc.blk s a" by (rule alloc.rep_data_in_blk[OF cs])
    moreover have "ptr_val q ∈ ?NB" using c by (auto simp: intvl_def intro!: exI[of _ 0])
    ultimately have "ptr_span a ∩ ({ptr_val (aslots s a) ..+ old_size (ghost'state_'' s) (aslots s a)} ∪ ?NB ∪
                   (if aslots s a = NULL then {} else {ptr_val (aslots s a)}) ∪ {ptr_val q}) = {}"
      using osz by (auto simp: alloc.blk_def)
    then show ?thesis by (rule heap_MsArena_C_lframe[OF P(3), simplified Int_commute])
  qed
  have afp: "alloc.fp t' a = ptr_span a ∪ ?NB" using st' by (simp add: alloc.fp_def)
  have "arena_rep t' a A"
    unfolding arena_rep_def
  proof (intro conjI)
    show "∃cs. alloc.rep t' a cs" using st' by blast
    show "acount t' a = ?n" using ht ha1 arena_rep_count[OF rep] by simp
    show "unat (words_C (heap_MsArena_C t' a)) = a_words A" using ht ha1 rep by (simp add: arena_rep_def)
    show "unat (wasted_C (heap_MsArena_C t' a)) = a_wasted A" using ht ha1 rep by (simp add: arena_rep_def)
    show "(extra_clause_field_C (heap_MsArena_C t' a) ≠ 0) = a_xfield A" using ht ha1 rep by (simp add: arena_rep_def)
    show "∀j<?n. slot_rep t' (acell t' a j) (a_slots A ! j)" using sl ht by simp
    show "∀j<?n. lblk t' a j ∩ alloc.fp t' a = {}"
    proof (intro allI impI)
      fix j assume j: "j < ?n"
      have "lblk s a j ∩ ptr_span a = {}" using ad j by (auto simp: alloc.fp_def)
      then show "lblk t' a j ∩ alloc.fp t' a = {}" using sl[OF j] lnb[OF j] afp by blast
    qed
    show "∀j<?n. ∀k<?n. j ≠ k ⟶ lblk t' a j ∩ lblk t' a k = {}" using sl pd by simp
  qed
  moreover have "arena_fp t' a ⊆ arena_fp s a ∪ alloc.blk t' a"
    using afp sl ht ha1 arena_rep_count[OF rep] st' by (auto simp: arena_fp_def alloc.fp_def)
  moreover have "lframe (arena_fp s a ∪ alloc.blk t' a) s t'"
    using fr1 st' alloc_fp_sub[of s a] by (auto elim: lframe_mono)
  moreover have "fresh_in s (arena_fp s a) (alloc.blk t' a)"
    using fresh st' alloc_fp_sub[of s a] by (auto simp: fresh_in_def)
  ultimately show ?thesis using st' ht by simp
qed


lemma newcap_gt:
  fixes cap L :: "64 word"
  assumes "¬ L ≤ cap"
  shows "unat cap < unat (if L - cap < cap div 2 + 1 then L else cap + (cap div 2 + 1))"
proof (cases "L - cap < cap div 2 + 1")
  case True then show ?thesis using assms by (simp add: word_less_nat_alt not_le)
next
  case False
  have cl: "cap < L" using assms by (simp add: not_le)
  have d: "unat (L - cap) = unat L - unat cap" using cl by (simp add: unat_sub order_less_imp_le)
  have a1: "unat (cap div 2 + 1) = unat cap div 2 + 1"
  proof -
    have "unat cap div 2 + 1 < 2 ^ 64" using unat_lt2p[of cap] by simp
    then show ?thesis by (simp add: unat_div unat_add_lem[THEN iffD1])
  qed
  have "unat (cap div 2 + 1) ≤ unat L - unat cap" using False d by (simp add: word_less_nat_alt not_less)
  then have "unat (cap + (cap div 2 + 1)) = unat cap + unat (cap div 2 + 1)"
    using unat_lt2p[of L] cl by (subst unat_add_lem[THEN iffD1]) (simp_all add: word_less_nat_alt)
  then show ?thesis using False a1 by simp
qed

lemma arena_reserve_slot'_spec:
  assumes rep: "arena_rep s a A"
  shows "arena_reserve_slot' a ∙ s ⦃λr t.
    (r = Result 1 ∧ arena_rep t a A ∧ length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C t a)) ∧
       lframe (arena_fp s a ∪ alloc.blk t a) s t ∧ fresh_in s (arena_fp s a) (alloc.blk t a) ∧
       arena_fp t a ⊆ arena_fp s a ∪ alloc.blk t a ∧
       (length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C s a)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have cnt: "acount s a = length (a_slots A)" by (rule arena_rep_count[OF rep])
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  show ?thesis
    unfolding arena_reserve_slot'_def fold_allocations_L
    apply (runs_to_vcg (no_unsafe_hyp_subst))
    subgoal by (rule arena_rep_valid[OF rep])
    subgoal by (rule rep)
    subgoal using cnt by (simp add: word_less_nat_alt)
    subgoal by (auto simp: fresh_in_def arena_fp_def alloc.fp_def)
    subgoal by (rule alloc.rep_realloc_pre[OF cs])
    subgoal by (rule alloc.rep_old_cells[OF cs])
    apply (all ‹(solves ‹rule alloc.rep_realloc_pre[OF cs]›)?›)
    apply (all ‹(solves ‹rule alloc.rep_old_cells[OF cs]›)?›)
    apply (all ‹(solves ‹simp›)?›)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta q taa
      using arena_rep_realloc[OF rep, of q "0x3FFFFFFFFFFFFFF" taa] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    subgoal for v t va ta vaa taa q taaa
      using arena_rep_realloc[OF rep, of q "MsArena_C.capacity_C (heap_MsArena_C s a) + (MsArena_C.capacity_C (heap_MsArena_C s a) div 2 + 1)" taaa]
            newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"] cnt cap
      by (simp add: word_less_nat_alt word_le_nat_alt not_le)
    done
qed


section ‹Address-taken locals (stack frames)›

lemma stack_alloc_facts:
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

lemma stack_release_typing_frame:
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

lemma lframe_typing_upd:
  "typing_frame A (heap_typing s) d ⟹ lframe A s (s⦇heap_typing := d⦈)"
  by (simp add: lframe_def heaps_agree_def)

lemma clause_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsClause_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsClause_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsClause_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have l0: "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  have "lframe (ptr_span p) s (heap_MsClause_C_map p (λ_. vs ! 0) (s⦇heap_typing := d⦈))"
    using lframe_trans[OF l0 lframe_heap_MsClause_C_map0[of p "s⦇heap_typing := d⦈" "λ_. vs ! 0"]] by simp
  then show ?thesis by (simp add: heap_MsClause_C.stack_ptr_acquire_def)
qed

lemma clause_stack_release:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsClause_C) (heap_typing s)"
  assumes fr: "lframe A s u" and sub: "ptr_span p ⊆ A"
  shows "lframe A s (heap_MsClause_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsClause_C_map p (λ_. ZERO(MsClause_C)) u"
  have f1: "lframe A s ?u'" using lframe_trans[OF fr lframe_heap_MsClause_C_map0[of p u "λ_. ZERO(MsClause_C)"]] sub
    by (simp add: Un_absorb2)
  have tf: "typing_frame A (heap_typing s) (stack_releases 1 p (heap_typing ?u'))"
    by (rule stack_release_typing_frame[OF f(4) f(2) lframe_typing[OF f1] sub])
  have "heap_MsClause_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈"
    by (simp add: heap_MsClause_C.stack_ptr_release_def)
  moreover have "lframe A s (?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈)"
    using f1 tf by (simp add: lframe_def heaps_agree_def)
  ultimately show ?thesis by simp
qed


section ‹Appending a slot›

lemma alloc_map_ivec:
  "heap_MsIntVec_C (heap_MsAllocation_C_map q f s) =
     (heap_MsIntVec_C s)(lits_of (clause_of q) := literals_C (clause_C (f (heap_MsAllocation_C s q))))"
  by (simp add: heap_MsAllocation_C_map_def heap_MsClause_C_map_def fun_eq_iff)

lemma arena_rep_push:
  fixes w rf :: "32 word" and slot0 :: MsAllocation_C
  assumes rep: "arena_rep t a A" and lt: "length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C t a))"
  assumes cr: "clause_rep t c cv" and dis: "clause_fp t c ∩ arena_fp t a = {}"
  defines "q ≡ acell t a (length (a_slots A))"
  defines "t4 ≡ heap_MsAllocation_C_map q (λ_. relocation_owner_C_update (λv. NULL) (relocation_C_update (λv. 0xFFFFFFFF)
                 (relocated_C_update (λv. 0) (freed_C_update (λv. 0) (allocated_words_C_update (λv. w)
                 (MsAllocation_C.reference_C_update (λra. rf) (clause_C_update (λr. heap_MsClause_C t c) slot0))))))) t"
  defines "t5 ≡ heap_MsArena_C_map a (λ_. count_C_update (λx. x + 1) (heap_MsArena_C t4 a)) t4"
  shows "arena_rep t5 a (A⦇a_slots := a_slots A @ [⦇s_cl = cv, s_ref = rf, s_aw = unat w, s_freed = False,
            s_reloced = False, s_reloc = 0xFFFFFFFF, s_owner = 0⦈]⦈) ∧
         arena_fp t5 a = arena_fp t a ∪ int.blk t (lits_of c) ∧ lframe (alloc.fp t a) t t5"
proof -
  let ?n = "length (a_slots A)"
  let ?S = "⦇s_cl = cv, s_ref = rf, s_aw = unat w, s_freed = False, s_reloced = False, s_reloc = 0xFFFFFFFF, s_owner = 0⦈"
  obtain cs where cs: "alloc.rep t a cs" using arena_rep_alloc[OF rep] by blast
  have cnt: "acount t a = ?n" by (rule arena_rep_count[OF rep])
  have nb: "?n < 2 ^ 63" by (rule arena_count_bound[OF rep])
  have vq: "IS_VALID(MsAllocation_C) t q" unfolding q_def by (rule arena_cell_valid[OF rep lt])
  have spq: "ptr_span q ⊆ alloc.blk t a" unfolding q_def by (rule arena_cell_span[OF lt])
  have ha4: "heap_MsArena_C t4 a = heap_MsArena_C t a" by (simp add: t4_def)
  have hq: "heap_MsAllocation_C t4 q = relocation_owner_C_update (λv. NULL) (relocation_C_update (λv. 0xFFFFFFFF)
                 (relocated_C_update (λv. 0) (freed_C_update (λv. 0) (allocated_words_C_update (λv. w)
                 (MsAllocation_C.reference_C_update (λra. rf) (clause_C_update (λr. heap_MsClause_C t c) slot0))))))"
    by (simp add: t4_def heap_MsAllocation_C.read_write_same)
  have cap: "?n ≤ unat (MsArena_C.capacity_C (heap_MsArena_C t a))" using lt by simp
  have cdisj: "⋀j. j < ?n ⟹ ptr_span (acell t a j) ∩ ptr_span q = {}"
  proof -
    fix j assume j: "j < ?n"
    show "ptr_span (acell t a j) ∩ ptr_span q = {}"
      unfolding q_def by (rule root_cells_disj[OF alloc.rep_cells[OF cs] alloc.rep_bound[OF cs]]) (use j lt in simp_all)
  qed
  have ho: "⋀j. j < ?n ⟹ heap_MsAllocation_C t4 (acell t a j) = heap_MsAllocation_C t (acell t a j)"
    unfolding t4_def using cdisj by (auto intro!: heap_MsAllocation_C.read_write_other simp: disjnt_def Int_commute)
  have hv4: "heap_MsIntVec_C t4 = (heap_MsIntVec_C t)(lits_of (clause_of q) := heap_MsIntVec_C t (lits_of c))"
    by (simp add: t4_def alloc_map_ivec lits_heap)
  have tw: "heap_typing t4 = heap_typing t" "ghost'state_'' t4 = ghost'state_'' t" "heap_w32 t4 = heap_w32 t"
    by (simp_all add: t4_def)
  have ha5: "heap_MsArena_C t5 a = count_C_update (λx. x + 1) (heap_MsArena_C t a)"
    by (simp add: t5_def heap_MsArena_C.read_write_same ha4)
  have tw5: "heap_typing t5 = heap_typing t" "ghost'state_'' t5 = ghost'state_'' t" "heap_w32 t5 = heap_w32 t"
       "heap_MsIntVec_C t5 = heap_MsIntVec_C t4" "heap_MsAllocation_C t5 = heap_MsAllocation_C t4"
       "heap_MsClause_C t5 = heap_MsClause_C t4"
    by (simp_all add: t5_def tw)
  have c1: "unat (count_C (heap_MsArena_C t a) + 1) = Suc ?n"
    using cnt nb by (subst unat_add_lem[THEN iffD1]) simp_all
  have cg5: "⋀v xs. int.rep t5 v xs = int.rep t4 v xs ∧ int.blk t5 v = int.blk t4 v"
    by (rule int_rep_cong) (simp_all add: tw5 tw)
  have vt5: "⋀p::MsClause_C ptr. IS_VALID(MsClause_C) t5 p = IS_VALID(MsClause_C) t4 p" using tw5 tw by simp
  have sl5: "aslots t5 a = aslots t a" using ha5 by simp
  text ‹The new slot.›
  have bc: "int.blk t (lits_of c) ∩ alloc.fp t a = {}" using dis by (auto simp: clause_fp_def arena_fp_def)
  have dlit: "∀j<?n. lits_of (clause_of (acell t a j)) ≠ lits_of (clause_of q)"
    using cdisj lits_of_clause_of_inj by blast
  have vcq: "IS_VALID(MsClause_C) t4 (clause_of q)" using valid_clause[OF vq] tw by simp
  have vlq: "IS_VALID(MsIntVec_C) t4 (lits_of (clause_of q))" by (rule valid_lits[OF vcq])
  have fr4: "lframe (ptr_span q) t t4" unfolding t4_def by (rule lframe_heap_MsAllocation_C_map0)
  have spl: "ptr_span (lits_of (clause_of q)) ⊆ ptr_span q" by (rule lits_of_clause_of_span)
  have spc: "ptr_span (clause_of q) ⊆ ptr_span q" by (rule alloc_clause_span)
  have dq: "ptr_span q ∩ int.blk t (lits_of c) = {}" using bc spq by (auto simp: alloc.fp_def)
  have mv: "int.rep t4 (lits_of (clause_of q)) (map word_of_int (c_lits cv)) ∧
            int.blk t4 (lits_of (clause_of q)) = int.blk t (lits_of c)"
    by (rule int.rep_move[OF clause_rep_lits[OF cr] fr4]) (use dq vlq hv4 spl in auto)
  have hcq: "heap_MsClause_C t4 (clause_of q) = heap_MsClause_C t c"
    using hq alloc_lits_heap(2)[of t4 q] by simp
  have crq: "clause_rep t4 (clause_of q) cv"
    using cr mv vcq hcq dq spc by (auto simp: clause_rep_def)
  have sq: "slot_rep t5 (acell t5 a ?n) ?S"
    using crq hq tw5 sl5 cg5 vt5 unfolding slot_rep_def slot_fields_def q_def clause_rep_def by simp
  have so: "⋀j. j < ?n ⟹ slot_rep t5 (acell t5 a j) (a_slots A ! j) ∧ lblk t5 a j = lblk t a j"
  proof -
    fix j assume j: "j < ?n"
    have hvj: "heap_MsIntVec_C t4 (lits_of (clause_of (acell t a j))) = heap_MsIntVec_C t (lits_of (clause_of (acell t a j)))"
      using hv4 dlit j by simp
    have cg: "⋀xs. int.rep t4 (lits_of (clause_of (acell t a j))) xs = int.rep t (lits_of (clause_of (acell t a j))) xs ∧
                    int.blk t4 (lits_of (clause_of (acell t a j))) = int.blk t (lits_of (clause_of (acell t a j)))"
      using hvj tw by (simp add: int.rep_def int.blk_def)
    have hc: "heap_MsClause_C t4 (clause_of (acell t a j)) = heap_MsClause_C t (clause_of (acell t a j))"
      using ho[OF j] alloc_lits_heap(2)[of t4 "acell t a j"] alloc_lits_heap(2)[of t "acell t a j"] by simp
    show "slot_rep t5 (acell t5 a j) (a_slots A ! j) ∧ lblk t5 a j = lblk t a j"
      using arena_rep_slot[OF rep j] cg cg5 hc ho[OF j] tw tw5 sl5 vt5
      unfolding slot_rep_def clause_rep_def lblk_def by simp
  qed
  have lbn: "lblk t5 a ?n = int.blk t (lits_of c)" using mv cg5 sl5 unfolding lblk_def q_def by simp
  have ar5: "alloc.rep t5 a (map (λi. heap_MsAllocation_C t5 (acell t a i)) [0..<Suc ?n]) ∧
             alloc.blk t5 a = alloc.blk t a ∧ alloc.fp t5 a = alloc.fp t a"
    by (rule alloc.rep_update[OF cs]) (use tw5 tw ha5 c1 lt in ‹auto simp: nth_append less_Suc_eq›)
  have ad: "∀j<?n. lblk t a j ∩ alloc.fp t a = {}" and
       pd: "∀j<?n. ∀k<?n. j ≠ k ⟶ lblk t a j ∩ lblk t a k = {}"
    using rep by (simp_all add: arena_rep_def)
  have bl: "∀j<?n. int.blk t (lits_of c) ∩ lblk t a j = {}"
  proof (intro allI impI)
    fix j assume j: "j < ?n"
    have "lblk t a j ⊆ arena_fp t a" using lblk_sub_fp[of j t a] cnt j by simp
    moreover have "int.blk t (lits_of c) ⊆ clause_fp t c" by (auto simp: clause_fp_def)
    ultimately show "int.blk t (lits_of c) ∩ lblk t a j = {}" using dis by blast
  qed
  have "arena_rep t5 a (A⦇a_slots := a_slots A @ [?S]⦈)"
    unfolding arena_rep_def
  proof (intro conjI)
    show "∃cs. alloc.rep t5 a cs" using ar5 by blast
    show "acount t5 a = length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈))" using ha5 c1 by simp
    show "unat (words_C (heap_MsArena_C t5 a)) = a_words (A⦇a_slots := a_slots A @ [?S]⦈)"
      using ha5 rep by (simp add: arena_rep_def)
    show "unat (wasted_C (heap_MsArena_C t5 a)) = a_wasted (A⦇a_slots := a_slots A @ [?S]⦈)"
      using ha5 rep by (simp add: arena_rep_def)
    show "(extra_clause_field_C (heap_MsArena_C t5 a) ≠ 0) = a_xfield (A⦇a_slots := a_slots A @ [?S]⦈)"
      using ha5 rep by (simp add: arena_rep_def)
    show "∀j<length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈)).
            slot_rep t5 (acell t5 a j) (a_slots (A⦇a_slots := a_slots A @ [?S]⦈) ! j)"
      using so sq by (auto simp: nth_append less_Suc_eq)
    show "∀j<length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈)).
            lblk t5 a j ∩ alloc.fp t5 a = {}"
      using so lbn ad bc ar5 by (auto simp: less_Suc_eq)
    show "∀j<length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈)).
            ∀k<length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈)). j ≠ k ⟶ lblk t5 a j ∩ lblk t5 a k = {}"
    proof (intro allI impI)
      fix j k assume j: "j < length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈))"
        and k: "k < length (a_slots (A⦇a_slots := a_slots A @ [?S]⦈))" and jk: "j ≠ k"
      have j': "j < ?n ∨ j = ?n" and k': "k < ?n ∨ k = ?n" using j k by auto
      show "lblk t5 a j ∩ lblk t5 a k = {}"
      proof (cases "j < ?n")
        case True
        show ?thesis
        proof (cases "k < ?n")
          case True' : True
          then show ?thesis using ‹j < ?n› pd[rule_format, of j k] jk so by simp
        next
          case False then have "k = ?n" using k' by simp
          then show ?thesis using ‹j < ?n› bl[rule_format, of j] so lbn by blast
        qed
      next
        case False then have jn: "j = ?n" using j' by simp
        then have "k < ?n" using k' jk by auto
        then show ?thesis using jn bl[rule_format, of k] so lbn by blast
      qed
    qed
  qed
  moreover have "arena_fp t5 a = arena_fp t a ∪ int.blk t (lits_of c)"
    using ar5 so lbn ha5 c1 cnt by (auto simp: arena_fp_def less_Suc_eq)
  moreover have "lframe (alloc.fp t a) t t5"
  proof -
    have l45: "lframe (ptr_span a) t4 t5" unfolding t5_def by (rule lframe_heap_MsArena_C_map0)
    show ?thesis by (rule lframe_mono[OF lframe_trans[OF fr4 l45]]) (use spq in ‹auto simp: alloc.fp_def›)
  qed
  ultimately show ?thesis by simp
qed



section ‹‹ms_arena_alloc››

definition alloc_x :: "arena_abs ⇒ bool ⇒ bool" where
  "alloc_x A lr ≡ lr ∨ a_xfield A"

definition alloc_ok :: "arena_abs ⇒ int list ⇒ bool ⇒ bool" where
  "alloc_ok A L lr ≡ length L ≤ ms_clause_max_lits ∧
     a_words A + csize (new_clause L (alloc_x A lr) lr) ≤ 2^32 - 1 ∧ create_ok L (alloc_x A lr) lr"

definition new_slot :: "arena_abs ⇒ int list ⇒ bool ⇒ aslot" where
  "new_slot A L lr ≡ ⦇s_cl = new_clause L (alloc_x A lr) lr, s_ref = of_nat (a_words A),
      s_aw = csize (new_clause L (alloc_x A lr) lr), s_freed = False, s_reloced = False,
      s_reloc = 0xFFFFFFFF, s_owner = 0⦈"

definition aalloc :: "arena_abs ⇒ int list ⇒ bool ⇒ arena_abs" where
  "aalloc A L lr ≡ A⦇a_slots := a_slots A @ [new_slot A L lr],
                     a_words := a_words A + csize (new_clause L (alloc_x A lr) lr)⦈"

lemma csize_new: "csize (new_clause L x lr) = 1 + length L + (if x then 1 else 0)"
  by (simp add: csize_def new_clause_def)

lemma arena_wf_alloc:
  assumes wf: "arena_wf A" and ok: "alloc_ok A L lr"
  shows "arena_wf (aalloc A L lr)"
proof -
  let ?cv = "new_clause L (alloc_x A lr) lr"
  let ?S = "new_slot A L lr"
  have wa: "a_words A = sum_list (map s_aw (a_slots A))" "a_wasted A ≤ a_words A"
    "a_wasted A = sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots A)))"
    using wf by (simp_all add: arena_wf_def)
  have bnd: "a_words A + csize ?cv ≤ 2^32 - 1" using ok by (simp add: alloc_ok_def)
  have ur: "unat (s_ref ?S) = a_words A" using bnd by (simp add: new_slot_def unat_of_nat_eq)
  have abs: "c_xtra ?cv ∧ ¬ c_learnt ?cv ∧ (∀l∈set (c_lits ?cv). 0 ≤ l) ⟶ c_absw ?cv = clause_abstraction (c_lits ?cv)"
    by (auto simp: new_clause_def absw_of_def)
  have len: "length (c_lits ?cv) ≤ ms_clause_max_lits" using ok by (simp add: alloc_ok_def new_clause_def)
  have xt: "c_xtra ?cv = (c_learnt ?cv ∨ a_xfield A)" by (simp add: new_clause_def alloc_x_def)
  show ?thesis
    unfolding arena_wf_def
  proof (intro conjI)
    show "∀j<length (a_slots (aalloc A L lr)).
        unat (s_ref (a_slots (aalloc A L lr) ! j)) = sum_list (map s_aw (take j (a_slots (aalloc A L lr)))) ∧
        s_aw (a_slots (aalloc A L lr) ! j) = csize (s_cl (a_slots (aalloc A L lr) ! j))"
      using wf ur wa(1) by (auto simp: arena_wf_def aalloc_def nth_append less_Suc_eq new_slot_def)
    show "a_words (aalloc A L lr) = sum_list (map s_aw (a_slots (aalloc A L lr)))"
      using wa by (simp add: aalloc_def new_slot_def)
    show "a_words (aalloc A L lr) ≤ 2 ^ 32 - 1" using bnd by (simp add: aalloc_def)
    show "a_wasted (aalloc A L lr) = sum_list (map (csize ∘ s_cl) (filter s_freed (a_slots (aalloc A L lr))))"
      using wa by (simp add: aalloc_def new_slot_def)
    show "a_wasted (aalloc A L lr) ≤ a_words (aalloc A L lr)" using wa by (simp add: aalloc_def)
    show "∀s∈set (a_slots (aalloc A L lr)). c_xtra (s_cl s) = (c_learnt (s_cl s) ∨ a_xfield (aalloc A L lr))"
      using wf xt by (auto simp: arena_wf_def aalloc_def new_slot_def)
    show "∀s∈set (a_slots (aalloc A L lr)). length (c_lits (s_cl s)) ≤ ms_clause_max_lits"
      using wf len by (auto simp: arena_wf_def aalloc_def new_slot_def)
    show "∀s∈set (a_slots (aalloc A L lr)). c_xtra (s_cl s) ∧ ¬ c_learnt (s_cl s) ∧ (∀l∈set (c_lits (s_cl s)). 0 ≤ l) ⟶
           c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s))"
      using wf abs by (auto simp: arena_wf_def aalloc_def new_slot_def)
  qed
qed

lemma alloc_words:
  fixes sz :: "64 word" and lt :: "8 word"
  assumes n: "unat sz = n" and sm: "¬ 0x7FFFFFF < sz"
  shows "unat (1 + UCAST(64 → 32) sz + (if x then UCAST(8 → 32) 1 else UCAST(8 → 32) 0)) = 1 + n + (if x then 1 else 0)"
proof -
  have nl: "n ≤ 0x7FFFFFF" using n sm by (simp add: word_less_nat_alt not_less)
  have u: "unat (UCAST(64 → 32) sz) = n" using n nl by (simp add: unat_ucast unat_ucast_less_no_overflow_simp)
  show ?thesis using u nl by (cases x) (simp_all add: unat_word_ariths)
qed

lemma root_ptr_valid_cong:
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

lemma clause_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsClause_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsClause_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsClause_C_map p (λ_. ZERO(MsClause_C)) u"
  have f1: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsClause_C_map0)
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsClause_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsClause_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsClause_C)"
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
    from this[of "stack_releases 1 p" ?u'] show ?thesis by (simp only: clause_map_simps)
  qed
  have e2: "heap_MsClause_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsClause_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma sfresh_step:
  assumes "lframe (F ∪ B) s t" "sfresh s F B" "fresh_in t (F ∪ B) B'"
  shows "sfresh s F (B ∪ B')"
  using assms lframe_typing_out[OF assms(1)] by (fastforce simp: sfresh_def fresh_in_def)

lemma alloc_arena_comm:
  "heap_MsAllocation_C_map q f (heap_MsArena_C_map a g s) = heap_MsArena_C_map a g (heap_MsAllocation_C_map q f s)"
proof -
  have r1: "heap_MsAllocation_C (heap_MsArena_C_map a g s) q = heap_MsAllocation_C s q" by simp
  have r2: "heap_MsArena_C (heap_MsAllocation_C_map q f s) a = heap_MsArena_C s a" by simp
  have r3: "heap_MsClause_C (dedicated_heap_MsAllocation_C_update h (heap_MsArena_C_map a g s)) =
            heap_MsClause_C (dedicated_heap_MsAllocation_C_update h s)" for h
    by (simp add: heap_MsClause_C_def[abs_def] heap_MsArena_C_map_def)
  have upd_comm: "⋀F1 F2 F3 F4 F5 (x::lifted_globals).
     heap_MsIntVec_C_update F1 (dedicated_heap_MsClause_C_update F2 (dedicated_heap_MsAllocation_C_update F3
       (heap_MsAllocation_C'ptr_update F4 (dedicated_heap_MsArena_C_update F5 x)))) =
     heap_MsAllocation_C'ptr_update F4 (dedicated_heap_MsArena_C_update F5
       (heap_MsIntVec_C_update F1 (dedicated_heap_MsClause_C_update F2 (dedicated_heap_MsAllocation_C_update F3 x))))"
    by (case_tac x) simp
  show ?thesis
    unfolding heap_MsAllocation_C_map_def heap_MsClause_C_map_def r1
    apply (subst (2) heap_MsArena_C_map_def)
    apply (subst (1) heap_MsArena_C_map_def)
    apply (simp only: r2[unfolded heap_MsAllocation_C_map_def heap_MsClause_C_map_def] r3)
    apply (rule upd_comm)
    done
qed

lemma w32_arena_comm:
  "heap_w32_update h (heap_MsArena_C_map a g s) = heap_MsArena_C_map a g (heap_w32_update h s)"
  unfolding heap_MsArena_C_map_def by (cases s) (simp add: heap_MsArena_C_def)

definition alloc_post where
  "alloc_post s a A ws lt ref r t ≡
    (r = Result (1::8 word) ∧ alloc_ok A (map sint ws) (lt ≠ (0::8 word)) ∧
       arena_rep t a (aalloc A (map sint ws) (lt ≠ 0)) ∧
       heap_w32 t ref = of_nat (a_words A) ∧ (∀x∈ptr_span ref. heap_typing t x = heap_typing s x) ∧
       (∃B. lframe (arena_fp s a ∪ ptr_span ref ∪ B) s t ∧ sfresh s (arena_fp s a) B ∧
            arena_fp t a ⊆ arena_fp s a ∪ B)) ∨
    (r = Result 0 ∧ arena_rep t a A ∧ arena_fp t a = arena_fp s a ∧ (∃B. lframe B s t ∧ sfresh s {} B))"

lemma alloc_body:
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
                          alloc_post s a A ws lt ref r (heap_MsClause_C.stack_ptr_release 1 ptr u) ⦄ ⦄"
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
            show ?thesis unfolding rv alloc_post_def using ar lr sf0 root_ptr_valid_cong[OF rvd ty3] by auto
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
        show ?thesis
          unfolding ok(1)
          apply (simp only: case_exception_or_result_Result)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF arena_reserve_slot'_spec[OF ar2[THEN conjunct1]]])
          subgoal premises q for r3 t3
          proof -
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
                  show ?thesis unfolding rv alloc_post_def using ar lr S2 root_ptr_valid_cong[OF rvd ty4] by auto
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
                  using post unfolding eq7 t4_def rf_def
                  by (simp only: alloc_arena_comm w32_arena_comm heap_MsArena_C.read_write_same wc uq One_nat_def)
                done
            qed
          qed
          done
      qed
    qed
    done
qed


lemma alloc_words2:
  fixes sz :: "64 word"
  assumes n: "unat sz = n" and sm: "¬ 0x7FFFFFF < sz"
  shows "unat (2 + UCAST(64 → 32) sz) = n + 2" "unat (1 + UCAST(64 → 32) sz) = n + 1" "n ≤ ms_clause_max_lits"
proof -
  have nl: "n ≤ 0x7FFFFFF" using n sm by (simp add: word_less_nat_alt not_less)
  have u: "unat (UCAST(64 → 32) sz) = n" using n nl by (simp add: unat_ucast unat_ucast_less_no_overflow_simp)
  show "unat (2 + UCAST(64 → 32) sz) = n + 2" "unat (1 + UCAST(64 → 32) sz) = n + 1"
    using u nl by (simp_all add: unat_word_ariths)
  show "n ≤ ms_clause_max_lits" using nl by (simp add: ms_clause_max_lits_def)
qed

lemma words_room:
  fixes wc w :: "32 word"
  assumes "¬ 0xFFFFFFFF - wc < w"
  shows "unat wc + unat w ≤ 2^32 - 1"
proof -
  have "unat w ≤ unat (0xFFFFFFFF - wc)" using assms by (simp add: word_le_nat_alt[symmetric] not_less)
  moreover have "unat (0xFFFFFFFF - wc) = 4294967295 - unat wc" by unat_arith simp
  moreover have "unat wc ≤ 4294967295" using unat_lt2p[of wc] by simp
  ultimately show ?thesis by simp
qed

lemma ms_arena_alloc'_spec:
  assumes rep: "arena_rep s a A" and rl: "int.rep s lits ws" and vr: "IS_VALID(32 word) s ref"
  assumes dr: "ptr_span ref ∩ arena_fp s a = {}"
  shows "ms_arena_alloc' a lits lt ref ∙ s ⦃λr t.
    (r = Result 1 ∧ alloc_ok A (map sint ws) (lt ≠ 0) ∧ arena_rep t a (aalloc A (map sint ws) (lt ≠ 0)) ∧
       heap_w32 t ref = of_nat (a_words A) ∧ (∀x∈ptr_span ref. heap_typing t x = heap_typing s x) ∧
       (∃B. lframe (arena_fp s a ∪ ptr_span ref ∪ B) s t ∧ sfresh s (arena_fp s a) B ∧
            arena_fp t a ⊆ arena_fp s a ∪ B)) ∨
    (r = Result 0 ∧ arena_rep t a A ∧ arena_fp t a = arena_fp s a ∧ (∃B. lframe B s t ∧ sfresh s {} B))⦄"
proof -
  have vl: "IS_VALID(MsIntVec_C) s lits" by (rule int.rep_valid[OF rl])
  have len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lits)) = length ws" using int.rep_len[OF rl] by simp
  have uw: "unat (words_C (heap_MsArena_C s a)) = a_words A" and xf: "(extra_clause_field_C (heap_MsArena_C s a) ≠ 0) = a_xfield A"
    using rep by (simp_all add: arena_rep_def)
  have r0: "alloc_post s a A ws lt ref (Result 0) s"
    unfolding alloc_post_def using rep by (auto intro!: exI[of _ "{}"])
  have main: "ms_arena_alloc' a lits lt ref ∙ s ⦃alloc_post s a A ws lt ref⦄"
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
        by (rule alloc_body[OF rep rl vr dr _ _ _ aw(3) p(8)])
           (use ax aw words_room[OF p(7)] uw in ‹simp_all add: csize_new›)
    qed
    subgoal using r0 by simp
    subgoal premises p for v t va ta d ptr vs
    proof -
      have ax: "¬ alloc_x A (0 ≠ (0::8 word))" using p(5) xf by (auto simp: alloc_x_def)
      note aw = alloc_words2[OF len p(1)]
      show ?thesis
        by (rule alloc_body[OF rep rl vr dr _ _ _ aw(3) p(9)])
           (use ax aw words_room[OF p(8)] uw in ‹simp_all add: csize_new›)
    qed
    done
  show ?thesis by (rule runs_to_weaken[OF main]) (simp add: alloc_post_def)
qed



section ‹‹ms_arena_reloc››

lemma clause_map_arena[simp]:
  "heap_MsArena_C (heap_MsClause_C_map c f s) = heap_MsArena_C s"
  by (simp add: heap_MsClause_C_map_def heap_MsArena_C_def[abs_def])

lemma clause_map_dedicated_alloc[simp]:
  "dedicated_heap_MsAllocation_C (heap_MsClause_C_map c f s) = dedicated_heap_MsAllocation_C s"
  by (simp add: heap_MsClause_C_map_def)

lemma alloc_from_clause:
  "heap_MsAllocation_C t p = clause_C_update (λ_. heap_MsClause_C t (clause_of p)) (heap_MsAllocation_C t p)"
  by (simp add: alloc_lits_heap(2)[symmetric])

lemma alloc_eqI:
  assumes "dedicated_heap_MsAllocation_C t p = dedicated_heap_MsAllocation_C s p"
  shows "heap_MsAllocation_C t p = clause_C_update (λ_. heap_MsClause_C t (clause_of p)) (heap_MsAllocation_C s p)"
  using assms by (simp add: heap_MsAllocation_C_def heap_MsClause_C_def)

lemma arena_rep_clause_upd:
  assumes rep: "arena_rep s a A" and j: "j < length (a_slots A)"
  assumes l: "literals_C (f (heap_MsClause_C s (clause_of (acell s a j)))) = literals_C (heap_MsClause_C s (clause_of (acell s a j)))"
  assumes fl: "clause_fields (f (heap_MsClause_C s (clause_of (acell s a j)))) cv'"
  assumes ls: "c_lits cv' = c_lits (s_cl (a_slots A ! j))"
  shows "arena_rep (heap_MsClause_C_map (clause_of (acell s a j)) f s) a
           (A⦇a_slots := (a_slots A)[j := (a_slots A ! j)⦇s_cl := cv'⦈]⦈) ∧
         arena_fp (heap_MsClause_C_map (clause_of (acell s a j)) f s) a = arena_fp s a"
proof -
  let ?q = "acell s a j" let ?c = "clause_of (acell s a j)"
  let ?u = "heap_MsClause_C_map ?c f s"
  let ?S' = "(a_slots A ! j)⦇s_cl := cv'⦈"
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have len: "length cs = length (a_slots A)" using alloc.rep_len[OF cs] arena_rep_count[OF rep] by simp
  have cap: "length (a_slots A) ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have hv: "heap_MsIntVec_C ?u = heap_MsIntVec_C s" using l lits_heap[of s ?c] by simp
  have cg: "⋀v xs. int.rep ?u v xs = int.rep s v xs ∧ int.blk ?u v = int.blk s v"
    by (rule int_rep_cong[OF hv]) simp_all
  have ha: "heap_MsArena_C ?u = heap_MsArena_C s" by simp
  have hcq: "heap_MsClause_C ?u ?c = f (heap_MsClause_C s ?c)" by (rule heap_MsClause_C.read_write_same)
  have cdisj: "⋀k. k < length (a_slots A) ⟹ k ≠ j ⟹ ptr_span (acell s a k) ∩ ptr_span ?q = {}"
    by (rule root_cells_disj[OF alloc.rep_cells[OF cs] alloc.rep_bound[OF cs]]) (use j cap in simp_all)
  have hco: "⋀k. k < length (a_slots A) ⟹ k ≠ j ⟹
      heap_MsClause_C ?u (clause_of (acell s a k)) = heap_MsClause_C s (clause_of (acell s a k))"
  proof -
    fix k assume k: "k < length (a_slots A)" "k ≠ j"
    have "ptr_span (clause_of (acell s a k)) ∩ ptr_span ?c = {}"
      using cdisj[OF k] alloc_clause_span[of "acell s a k"] alloc_clause_span[of ?q] by blast
    then show "heap_MsClause_C ?u (clause_of (acell s a k)) = heap_MsClause_C s (clause_of (acell s a k))"
      by (intro heap_MsClause_C.read_write_other) (simp add: disjnt_def Int_commute)
  qed
  have cr: "clause_rep s ?c (s_cl (a_slots A ! j))" using arena_rep_slot[OF rep j] by (simp add: slot_rep_def)
  have crn: "clause_rep ?u ?c cv'" using clause_rep_map[where f=f, OF cr l fl ls] by simp
  have hq: "heap_MsAllocation_C ?u ?q = clause_C_update (λ_. f (heap_MsClause_C s ?c)) (heap_MsAllocation_C s ?q)"
    using alloc_eqI[of ?u ?q s] hcq by simp
  have ho: "⋀k. k < length (a_slots A) ⟹ k ≠ j ⟹
      heap_MsAllocation_C ?u (acell s a k) = heap_MsAllocation_C s (acell s a k)"
  proof -
    fix k assume k: "k < length (a_slots A)" "k ≠ j"
    have "heap_MsAllocation_C ?u (acell s a k) =
          clause_C_update (λ_. heap_MsClause_C ?u (clause_of (acell s a k))) (heap_MsAllocation_C s (acell s a k))"
      by (rule alloc_eqI) simp
    also have "… = clause_C_update (λ_. heap_MsClause_C s (clause_of (acell s a k))) (heap_MsAllocation_C s (acell s a k))"
      using hco[OF k] by simp
    also have "… = heap_MsAllocation_C s (acell s a k)" by (rule alloc_from_clause[symmetric])
    finally show "heap_MsAllocation_C ?u (acell s a k) = heap_MsAllocation_C s (acell s a k)" .
  qed
  have ar: "alloc.rep ?u a (cs[j := heap_MsAllocation_C ?u ?q]) ∧ alloc.blk ?u a = alloc.blk s a ∧
            alloc.fp ?u a = alloc.fp s a"
    by (rule alloc.rep_set_cell[OF cs]) (use j len ho alloc.cell_cc_neq[OF cs, of _ j] cap in auto)
  have sl: "⋀k. k < length (a_slots A) ⟹ slot_rep ?u (acell s a k) ((a_slots A)[j := ?S'] ! k)"
  proof -
    fix k assume k: "k < length (a_slots A)"
    show "slot_rep ?u (acell s a k) ((a_slots A)[j := ?S'] ! k)"
    proof (cases "k = j")
      case True
      have "slot_fields (heap_MsAllocation_C ?u ?q) ?S'"
        using arena_slot_fields[OF rep j] hq by (simp add: slot_fields_def)
      then show ?thesis using True crn j by (simp add: slot_rep_def)
    next
      case False
      have "clause_rep ?u (clause_of (acell s a k)) (s_cl (a_slots A ! k))"
        using arena_rep_slot[OF rep k] hco[OF k False] cg by (simp add: slot_rep_def clause_rep_def)
      then show ?thesis using arena_slot_fields[OF rep k] ho[OF k False] False by (simp add: slot_rep_def)
    qed
  qed
  have lb: "⋀k. lblk ?u a k = lblk s a k" by (simp add: lblk_def ha cg)
  show ?thesis
    using rep ar ha sl lb j unfolding arena_rep_def arena_fp_def by (auto simp: lb)
qed

definition reloc_cl :: "arena_abs ⇒ cval ⇒ cval" where
  "reloc_cl T cv ≡ (new_clause (c_lits cv) (alloc_x T (c_learnt cv)) (c_learnt cv))
                     ⦇c_mark := c_mark cv, c_act := (if c_learnt cv then c_act cv else 0)⦈"

definition reloc_tgt :: "arena_abs ⇒ cval ⇒ arena_abs" where
  "reloc_tgt T cv ≡ (aalloc T (c_lits cv) (c_learnt cv))
     ⦇a_slots := a_slots T @ [(new_slot T (c_lits cv) (c_learnt cv))⦇s_cl := reloc_cl T cv⦈]⦈"

definition reloc_src :: "arena_abs ⇒ 32 word ⇒ 32 word ⇒ 64 word ⇒ arena_abs" where
  "reloc_src S r nr own ≡ S⦇a_slots := (a_slots S)[aidx S r :=
       (a_slots S ! aidx S r)⦇s_reloced := True, s_reloc := nr, s_owner := own⦈]⦈"


lemma w32_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(32 word) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_w32.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_w32.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_w32_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    by (rule lframe_heap_w32_upd0) simp
  ultimately have "lframe (ptr_span p) s (heap_w32_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_w32.stack_ptr_acquire_def)
qed

lemma w32_stack_release:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(32 word) (heap_typing s)"
  assumes fr: "lframe A s u" and sub: "ptr_span p ⊆ A"
  shows "lframe A s (heap_w32.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_w32_update (λh. h(p := ZERO(32 word))) u"
  have f0: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_w32_upd0) simp
  have f1: "lframe A s ?u'" using lframe_trans[OF fr f0] sub by (auto elim: lframe_mono)
  have tf: "typing_frame A (heap_typing s) (stack_releases 1 p (heap_typing ?u'))"
    by (rule stack_release_typing_frame[OF f(4) f(2) lframe_typing[OF f1] sub])
  have "heap_w32.stack_ptr_release 1 p u = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈"
    by (simp add: heap_w32.stack_ptr_release_def)
  moreover have "lframe A s (?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈)"
    using f1 tf by (simp add: lframe_def heaps_agree_def)
  ultimately show ?thesis by simp
qed

lemma cond_modify_skip: "condition C (modify f) skip = modify (λs. if C s then f s else s)"
  by (rule spec_monad_ext) (simp add: run_condition run_modify)

lemma stack_free_cong:
  assumes "d' x = d x"
  shows "(x ∈ stack_free d') = (x ∈ stack_free d)"
proof -
  have sz: "size_of TYPE(stack_byte) = 1" by simp
  have sp: "ptr_span (PTR(stack_byte) x) = {x}" by (simp add: intvl_def)
  show ?thesis using root_ptr_valid_cong[of d "PTR(stack_byte) x" d'] root_ptr_valid_cong[of d' "PTR(stack_byte) x" d] assms sp
    by (auto simp: stack_free_def)
qed

lemma sfresh_back:
  assumes fr: "lframe A s t" and ft: "sfresh t F B" and fa: "sfresh s F A"
  shows "sfresh s F (A ∪ B)"
  unfolding sfresh_def
proof
  fix x assume x: "x ∈ A ∪ B"
  show "x ∈ F ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
  proof (cases "x ∈ A")
    case True then show ?thesis using fa by (auto simp: sfresh_def)
  next
    case False
    then have xb: "x ∈ B" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF fr] by auto
    then show ?thesis using ft stack_free_cong[where d'="heap_typing t" and d="heap_typing s", OF ty] by (auto simp: sfresh_def)
  qed
qed

lemma sint_woi_map: "lits_ok L ⟹ map sint (map word_of_int L :: 32 word list) = L"
  by (induct L) (auto simp: lits_ok_def sint_woi)

lemma w32_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(32 word) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_w32.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_w32_update (λh. h(p := ZERO(32 word))) u"
  have f1: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_w32_upd0) simp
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(32 word))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(32 word))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(32 word)"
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
  have e2: "heap_w32.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_w32.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma rt_guard_bind: "P s ⟹ g () ∙ s ⦃Q⦄ ⟹ (guard P >>= g) ∙ s ⦃Q⦄"
  by (simp add: runs_to_guard_bind_iff)

lemma rt_modify_bind: "(⋀t. t = f s ⟹ g () ∙ t ⦃Q⦄) ⟹ (modify f >>= g) ∙ s ⦃Q⦄"
  by (simp add: runs_to_bind_iff runs_to_modify_iff)

lemma rt_return: "Q (Result v) s ⟹ return v ∙ s ⦃Q⦄"
  by simp

definition aslot :: "arena_abs ⇒ 32 word ⇒ aslot" where
  "aslot A r ≡ a_slots A ! aidx A r"

definition reloc_post where
  "reloc_post s src S tgt T ref r t ≡
     (src = tgt ∨ heap_w32 s ref ∉ arefs S ⟶ r = Result (0::8 word) ∧ t = s) ∧
     (src ≠ tgt ∧ heap_w32 s ref ∈ arefs S ∧ s_reloced (aslot S (heap_w32 s ref)) ⟶
        (if s_owner (aslot S (heap_w32 s ref)) = ptr_val tgt ∧ s_reloc (aslot S (heap_w32 s ref)) ∈ arefs T
         then r = Result 1 ∧ t = heap_w32_update (λh. h(ref := s_reloc (aslot S (heap_w32 s ref)))) s
         else r = Result 0 ∧ t = s)) ∧
     (src ≠ tgt ∧ heap_w32 s ref ∈ arefs S ∧ ¬ s_reloced (aslot S (heap_w32 s ref)) ⟶
        (r = Result 1 ∧ alloc_ok T (c_lits (s_cl (aslot S (heap_w32 s ref)))) (c_learnt (s_cl (aslot S (heap_w32 s ref)))) ∧
           arena_rep t tgt (reloc_tgt T (s_cl (aslot S (heap_w32 s ref)))) ∧
           arena_rep t src (reloc_src S (heap_w32 s ref) (of_nat (a_words T)) (ptr_val tgt)) ∧
           heap_w32 t ref = of_nat (a_words T) ∧ arena_fp t src = arena_fp s src ∧
           (∃B. lframe (arena_fp s src ∪ arena_fp s tgt ∪ ptr_span ref ∪ B) s t ∧
                sfresh s (arena_fp s tgt) B ∧ arena_fp t tgt ⊆ arena_fp s tgt ∪ B)) ∨
        (r = Result 0 ∧ arena_rep t src S ∧ arena_rep t tgt T ∧ arena_fp t src = arena_fp s src ∧
           arena_fp t tgt = arena_fp s tgt ∧ (∃B. lframe B s t ∧ sfresh s {} B)))"

lemma ms_arena_reloc'_spec:
  assumes rs: "arena_rep s src S" and wfs: "arena_wf S" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
  assumes vr: "IS_VALID(32 word) s ref"
  assumes dst: "src ≠ tgt ⟹ arena_fp s src ∩ arena_fp s tgt = {}"
  assumes dr: "ptr_span ref ∩ (arena_fp s src ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' src ref tgt ∙ s ⦃reloc_post s src S tgt T ref⦄"
proof (cases "src = tgt")
  case True
  then show ?thesis unfolding ms_arena_reloc'_def by runs_to_vcg (simp add: reloc_post_def)
next
  case ne: False
  let ?r0 = "heap_w32 s ref"
  have ai: "arena_index' src ?r0 s = Some (if ?r0 ∈ arefs S then of_nat (aidx S ?r0) else 0xFFFFFFFFFFFFFFFF)"
    by (rule arena_index'_spec[OF rs wfs])
  show ?thesis
  proof (cases "?r0 ∈ arefs S")
    case False
    then show ?thesis unfolding ms_arena_reloc'_def
      apply runs_to_vcg
      subgoal using ne by simp
      subgoal by (rule vr)
      apply (rule exI, rule conjI, rule ai)
      apply (simp only: if_not_P[OF False])
      apply runs_to_vcg
      apply (simp add: reloc_post_def ne False)
      done
  next
    case True
    note ix = arena_idx_facts[OF rs wfs True]
    let ?i = "aidx S ?r0" let ?q = "acell s src (aidx S ?r0)" let ?sl = "a_slots S ! aidx S ?r0"
    let ?cv = "s_cl (a_slots S ! aidx S ?r0)"
    have sr: "slot_rep s ?q ?sl" by (rule arena_rep_slot[OF rs ix(4)])
    have sf: "slot_fields (heap_MsAllocation_C s ?q) ?sl" using sr by (simp add: slot_rep_def)
    have asl: "aslot S ?r0 = ?sl" by (simp add: aslot_def)
    have pv: "⋀p q :: MsArena_C ptr. (ptr_val p = ptr_val q) = (p = q)" by (case_tac p, case_tac q) simp
    have cpt_nn: "⋀r. r ∈ arefs T ⟹ cpt s tgt T r ≠ NULL"
      using arena_rep_cpt(1)[OF rt wft] clause_rep_valid core.ptr_valid.ptr_valid_c_guard c_guard_NULL by blast
    show ?thesis unfolding ms_arena_reloc'_def cond_modify_skip
      apply runs_to_vcg
      subgoal using ne by simp
      subgoal by (rule vr)
      apply (rule exI, rule conjI, rule ai)
      apply (simp only: if_P[OF True] ix(2) if_False)
      apply runs_to_vcg
      apply (simp_all only: ix(1))
      subgoal by (rule arena_rep_valid[OF rs])
      subgoal by (rule ix(3))
      subgoal by (rule ix(3))
      subgoal using sf pv[of _ tgt] by (auto simp: reloc_post_def asl True ne slot_fields_def)
      subgoal
        apply (rule exI[of _ "if s_reloc ?sl ∈ arefs T then cpt s tgt T (s_reloc ?sl) else NULL"])
        using sf cpt_nn ms_arena_get_const'_spec[OF rt wft, of "s_reloc ?sl"]
        apply (cases "s_reloc ?sl ∈ arefs T")
         apply (simp_all add: slot_fields_def)
         apply runs_to_vcg
         apply (simp add: reloc_post_def asl True ne pv)
        apply runs_to_vcg
        apply (simp add: reloc_post_def asl True ne pv)
        done
      subgoal premises p for d ptr vs
      proof -
        let ?s1 = "heap_w32.stack_ptr_acquire (Suc 0) vs ptr d s"
        let ?L = "c_lits ?cv" let ?lr = "c_learnt ?cv"
        have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using p(3) by simp
        note sfa = stack_alloc_facts[OF al1]
        have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
          using w32_stack_acquire[OF al1, of vs] by simp_all
        have sfd: "ptr_span ptr ⊆ stack_free (heap_typing s)" by (rule sfa(2))
        have rvd: "root_ptr_valid d ptr" by (rule sfa(3))
        have nre: "¬ s_reloced ?sl" using p(2) sf by (simp add: slot_fields_def)
        have sstk: "arena_fp s src ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rs])
        have tstk: "arena_fp s tgt ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rt])
        have rs1: "arena_rep ?s1 src S ∧ arena_fp ?s1 src = arena_fp s src"
          by (rule arena_rep_frame[OF rs fr1]) (use sstk sfd in blast)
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
        have rl1: "int.rep ?s1 (PTR(MsIntVec_C) &(?q→[''clause_C'', ''literals_C''])) (map word_of_int ?L)"
          using clause_rep_lits[OF cr1] by simp
        have lok: "lits_ok ?L" using cr1 by (simp add: clause_rep_def)
        have lr: "(learnt_C (clause_C (heap_MsAllocation_C ?s1 ?q)) ≠ 0) = ?lr"
          using cr1 alloc_lits_heap(2)[of ?s1 ?q] by (simp add: clause_rep_def clause_fields_def)
        have vp1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF rvd] ty1 by simp
        have dp1: "ptr_span ptr ∩ arena_fp ?s1 tgt = {}" using rt1 tstk sfd by blast
        have sf0: "sfresh s {} (ptr_span ptr)" using sfd by (auto simp: sfresh_def)
        have ptyp: "∀x∈ptr_span ptr. fst (heap_typing ?s1 x)" using root_ptr_valid_typed[OF rvd] ty1 by simp
        have pstk: "ptr_span ptr ∩ stack_free (heap_typing ?s1) = {}"
          using root_ptr_valid_stack_free_disj[OF rvd] ty1 by simp
        show ?thesis
          apply (rule runs_to_weaken[OF ms_arena_alloc'_spec[OF rt1[THEN conjunct1] rl1 vp1 dp1]])
          subgoal premises q for r2 t2
          proof -
            consider (ok) B where "r2 = Result 1" "alloc_ok T ?L ?lr" "arena_rep t2 tgt (aalloc T ?L ?lr)"
                "heap_w32 t2 ptr = of_nat (a_words T)" "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing ?s1 x"
                "lframe (arena_fp ?s1 tgt ∪ ptr_span ptr ∪ B) ?s1 t2" "sfresh ?s1 (arena_fp ?s1 tgt) B"
                "arena_fp t2 tgt ⊆ arena_fp ?s1 tgt ∪ B"
              | (fail) B where "r2 = Result 0" "arena_rep t2 tgt T" "arena_fp t2 tgt = arena_fp ?s1 tgt"
                "lframe B ?s1 t2" "sfresh ?s1 {} B"
              using q sint_woi_map[OF lok] lr by auto
            then show ?thesis
            proof cases
              case fail
              have sfB: "sfresh s {} (ptr_span ptr ∪ B)" by (rule sfresh_back[OF fr1 fail(5) sf0])
              have lB: "lframe (ptr_span ptr ∪ B) s t2" by (rule lframe_trans[OF fr1 fail(4)])
              have dB: "({} ∪ B) ∩ ptr_span ptr = {}" by (rule frame_sfresh_disj[OF fail(5)]) (use ptyp pstk in auto)
              have ty2: "∀x∈ptr_span ptr. heap_typing t2 x = d x"
                using lframe_typing_out[OF fail(4)] dB ty1 by auto
              have lR: "lframe ({} ∪ (ptr_span ptr ∪ B)) s (heap_w32.stack_ptr_release 1 ptr t2)"
                using w32_stack_release[OF al1 lB] by simp
              have aS: "arena_rep (heap_w32.stack_ptr_release 1 ptr t2) src S ∧
                        arena_fp (heap_w32.stack_ptr_release 1 ptr t2) src = arena_fp s src"
                using arena_rep_frame_sfresh[OF rs lR sfB] by simp
              have aT: "arena_rep (heap_w32.stack_ptr_release 1 ptr t2) tgt T ∧
                        arena_fp (heap_w32.stack_ptr_release 1 ptr t2) tgt = arena_fp s tgt"
                using arena_rep_frame_sfresh[OF rt lR sfB] by simp
              show ?thesis
                unfolding fail(1)
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                using root_ptr_valid_cong[OF rvd ty2] aS aT lR sfB
                by (auto simp: reloc_post_def asl True ne nre)
            next
              case ok
              let ?T1 = "aalloc T ?L ?lr" let ?n = "length (a_slots T)" let ?rr = "of_nat (a_words T) :: 32 word"
              let ?ns = "new_slot T ?L ?lr" let ?ncl = "new_clause ?L (alloc_x T ?lr) ?lr"
              have wfT1: "arena_wf ?T1" by (rule arena_wf_alloc[OF wft ok(2)])
              have nlt: "?n < length (a_slots ?T1)" by (simp add: aalloc_def)
              have nth1: "a_slots ?T1 ! ?n = ?ns" by (simp add: aalloc_def)
              have sref: "s_ref (a_slots ?T1 ! ?n) = ?rr" using nth1 by (simp add: new_slot_def)
              have aix: "aidx ?T1 ?rr = ?n" by (rule aidx_eq[OF wfT1 nlt sref])
              have rin: "?rr ∈ arefs ?T1" using nlt sref unfolding arefs_def by (metis nth_mem image_eqI)
              define c where "c = clause_of (acell t2 tgt ?n)"
              have get: "ms_arena_get' tgt (heap_w32 t2 ptr) t2 = Some c"
                using ms_arena_get'_spec[OF ok(3) wfT1, of ?rr] ok(4) rin aix by (simp add: cpt_def c_def)
              have ty2: "∀x∈ptr_span ptr. heap_typing t2 x = d x" using ok(5) ty1 by simp
              have vp2: "IS_VALID(32 word) t2 ptr"
                using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rvd ty2]] by simp
              have afs1: "arena_fp ?s1 tgt = arena_fp s tgt" "arena_fp ?s1 src = arena_fp s src" using rt1 rs1 by simp_all
              have lf2: "lframe ((arena_fp ?s1 tgt ∪ ptr_span ptr) ∪ B) ?s1 t2" using ok(6) by (simp add: Un_assoc)
              have sfF: "sfresh ?s1 (arena_fp ?s1 tgt ∪ ptr_span ptr) B" by (rule sfresh_mono[OF ok(7)]) auto
              have dsrc: "(arena_fp ?s1 tgt ∪ ptr_span ptr) ∩ arena_fp ?s1 src = {}"
                using dst[OF ne] sstk sfd afs1 by blast
              have rs2: "arena_rep t2 src S ∧ arena_fp t2 src = arena_fp ?s1 src ∧ B ∩ arena_fp t2 src = {}"
                by (rule arena_rep_frame_sfresh[OF rs1[THEN conjunct1] lf2 sfF]) (use dsrc in blast)
              obtain cs0 where cs0: "alloc.rep s src cs0" using arena_rep_alloc[OF rs] by blast
              have l02: "lframe (ptr_span ptr ∪ ((arena_fp ?s1 tgt ∪ ptr_span ptr) ∪ B)) s t2"
                by (rule lframe_trans[OF fr1 lf2])
              have d02: "(ptr_span ptr ∪ ((arena_fp ?s1 tgt ∪ ptr_span ptr) ∪ B)) ∩ alloc.fp s src = {}"
                using dsrc rs2 afs1 sstk sfd alloc_fp_sub[of s src] by blast
              have sl2: "aslots t2 src = aslots s src"
                using alloc.rep_frame[OF cs0 l02 d02] by simp
              have sr2: "slot_rep t2 ?q ?sl" using arena_rep_slot[OF rs2[THEN conjunct1] ix(4)] sl2 by simp
              have cap2: "?i < unat (MsArena_C.capacity_C (heap_MsArena_C t2 src))"
                using ix(4) arena_rep_cap[OF rs2[THEN conjunct1]] by simp
              have vq2: "IS_VALID(MsAllocation_C) t2 ?q" using arena_cell_valid[OF rs2[THEN conjunct1] cap2] sl2 by simp
              have srn: "slot_rep t2 (acell t2 tgt ?n) ?ns" using arena_rep_slot[OF ok(3) nlt] nth1 by simp
              have crn: "clause_rep t2 c ?ncl" using srn by (simp add: slot_rep_def c_def new_slot_def)
              have vc2: "IS_VALID(MsClause_C) t2 c" by (rule clause_rep_valid[OF crn])
              show ?thesis
                unfolding ok(1)
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                subgoal by (rule vp2)
                apply (rule exI[of _ c], rule conjI, rule get)
                apply (rule rt_guard_bind, rule vc2)
                apply (rule rt_guard_bind, rule vq2)
                apply (rule rt_modify_bind)+
                subgoal premises e for u1 u2 u3 u4 u5
                proof -
                  let ?m = "c_mark ?cv" let ?a = "c_act ?cv"
                  let ?T1m = "?T1⦇a_slots := (a_slots ?T1)[?n := ?ns⦇s_cl := ?ncl⦇c_mark := ?m⦈⦈]⦈"
                  have crq2: "clause_rep t2 (clause_of ?q) ?cv" using sr2 by (simp add: slot_rep_def)
                  have mk: "mark_C (clause_C (heap_MsAllocation_C t2 ?q)) = ?m"
                    using crq2 alloc_lits_heap(2)[of t2 ?q] by (simp add: clause_rep_def clause_fields_def)
                  have fl1: "clause_fields (mark_C_update (λra. ?m) (heap_MsClause_C t2 c)) (?ncl⦇c_mark := ?m⦈)"
                    using crn by (simp add: clause_rep_def clause_fields_def)
                  have e1: "u1 = heap_MsClause_C_map c (λ_. mark_C_update (λra. ?m) (heap_MsClause_C t2 c)) t2"
                    using e(1) mk by simp
                  have cu1: "arena_rep u1 tgt ?T1m ∧ arena_fp u1 tgt = arena_fp t2 tgt"
                    using arena_rep_clause_upd[OF ok(3) nlt, of "λ_. mark_C_update (λra. ?m) (heap_MsClause_C t2 c)"
                            "?ncl⦇c_mark := ?m⦈"] fl1 nth1
                    unfolding e1 by (simp add: c_def new_slot_def)
                  have capn: "?n < unat (MsArena_C.capacity_C (heap_MsArena_C t2 tgt))"
                    using nlt arena_rep_cap[OF ok(3)] by simp
                  have sc: "ptr_span c ⊆ arena_fp t2 tgt"
                    using alloc_clause_span[of "acell t2 tgt ?n"] arena_cell_span[OF capn] alloc_fp_sub[of t2 tgt]
                    by (auto simp: c_def alloc.fp_def)
                  have tB: "arena_fp t2 tgt ⊆ arena_fp s tgt ∪ B" using ok(8) afs1 by simp
                  have dsB: "(arena_fp s tgt ∪ B) ∩ arena_fp s src = {}" using dst[OF ne] rs2 afs1 by blast
                  have l1: "lframe (ptr_span c) t2 u1" unfolding e1 by (rule lframe_heap_MsClause_C_map0)
                  have rsu1: "arena_rep u1 src S ∧ arena_fp u1 src = arena_fp s src"
                    using arena_rep_frame[OF rs2[THEN conjunct1] l1] sc tB dsB rs2 afs1 by blast
                  have hu1c: "heap_MsClause_C u1 c = mark_C_update (λra. ?m) (heap_MsClause_C t2 c)"
                    unfolding e1 by (rule heap_MsClause_C.read_write_same)
                  have lrn: "(learnt_C (heap_MsClause_C u1 c) ≠ 0) = ?lr"
                    using crn hu1c by (simp add: clause_rep_def clause_fields_def new_clause_def)
                  have sl_u1: "aslots u1 src = aslots s src" using sl2 unfolding e1 by simp
                  have sru1: "slot_rep u1 ?q ?sl" using arena_rep_slot[OF rsu1[THEN conjunct1] ix(4)] sl_u1 by simp
                  have act: "MsRealF_C.bits_C (MsClause_C'extra_C'struct.activity_C (extra_C (clause_C (heap_MsAllocation_C u1 ?q)))) = ?a"
                    using sru1 alloc_lits_heap(2)[of u1 ?q] by (simp add: slot_rep_def clause_rep_def clause_fields_def)
                  have tu1: "aslots u1 tgt = aslots t2 tgt" unfolding e1 by simp
                  have cu2: "arena_rep u2 tgt (reloc_tgt T ?cv) ∧ arena_fp u2 tgt = arena_fp t2 tgt ∧ lframe (ptr_span c) u1 u2"
                  proof (cases ?lr)
                    case True
                    let ?f = "λ_. extra_C_update (MsClause_C'extra_C'struct.activity_C_update
                                (λa. MsClause_C'extra_C'struct.activity_C (extra_C (clause_C (heap_MsAllocation_C u1 ?q)))))
                                (heap_MsClause_C u1 c)"
                    have e2: "u2 = heap_MsClause_C_map c ?f u1" using e(2) lrn True by simp
                    have nlt': "?n < length (a_slots ?T1m)" using nlt by simp
                    have fl2: "clause_fields (?f (heap_MsClause_C u1 c)) (?ncl⦇c_mark := ?m, c_act := ?a⦈)"
                      using fl1 hu1c act by (simp add: clause_fields_def)
                    have "arena_rep u2 tgt (?T1m⦇a_slots := (a_slots ?T1m)[?n := (a_slots ?T1m ! ?n)⦇s_cl := ?ncl⦇c_mark := ?m, c_act := ?a⦈⦈]⦈) ∧
                          arena_fp u2 tgt = arena_fp u1 tgt"
                      using arena_rep_clause_upd[OF cu1[THEN conjunct1] nlt', of ?f "?ncl⦇c_mark := ?m, c_act := ?a⦈"] fl2 nlt
                      unfolding e2 by (simp add: c_def tu1)
                    moreover have "?T1m⦇a_slots := (a_slots ?T1m)[?n := (a_slots ?T1m ! ?n)⦇s_cl := ?ncl⦇c_mark := ?m, c_act := ?a⦈⦈]⦈ =
                                   reloc_tgt T ?cv"
                      using True nth1 by (simp add: reloc_tgt_def reloc_cl_def aalloc_def)
                    moreover have "lframe (ptr_span c) u1 u2" unfolding e2 by (rule lframe_heap_MsClause_C_map0)
                    ultimately show ?thesis using cu1 by simp
                  next
                    case False
                    have e2: "u2 = u1" using e(2) lrn False by simp
                    have "?T1m = reloc_tgt T ?cv"
                      using False by (simp add: reloc_tgt_def reloc_cl_def aalloc_def new_clause_def)
                    then show ?thesis using cu1 e2 by (simp add: lframe_def heaps_agree_def typing_frame_def)
                  qed
                  have rsu2: "arena_rep u2 src S ∧ arena_fp u2 src = arena_fp s src"
                    using arena_rep_frame[OF rsu1[THEN conjunct1] cu2[THEN conjunct2, THEN conjunct2]] sc tB dsB rsu1 by blast
                  have hu: "heap_w32 u1 = heap_w32 t2" "heap_w32 u2 = heap_w32 u1" "heap_w32 u3 = heap_w32 u2"
                           "heap_w32 u4 = heap_w32 u3" "heap_w32 u5 = heap_w32 u4"
                           "heap_typing u1 = heap_typing t2" "heap_typing u2 = heap_typing u1" "heap_typing u3 = heap_typing u2"
                           "heap_typing u4 = heap_typing u3" "heap_typing u5 = heap_typing u4"
                           "heap_MsArena_C u2 = heap_MsArena_C u1" "heap_MsArena_C u3 = heap_MsArena_C u2"
                           "heap_MsArena_C u4 = heap_MsArena_C u3"
                    by (simp_all add: e1 e(2) e(3) e(4) e(5) split: if_split)
                  have qeq: "acell u2 src ?i = ?q" "acell u3 src ?i = ?q" "acell u4 src ?i = ?q"
                    using sl_u1 hu e1 by simp_all
                  have sf2: "slot_fields (heap_MsAllocation_C u2 ?q) ?sl"
                    using arena_slot_fields[OF rsu2[THEN conjunct1] ix(4)] qeq by simp
                  have P3: "arena_rep u3 src (S⦇a_slots := (a_slots S)[?i := ?sl⦇s_reloced := True⦈]⦈) ∧ arena_fp u3 src = arena_fp u2 src"
                    using arena_rep_slot_upd[OF rsu2[THEN conjunct1] ix(4),
                            of "λ_. relocated_C_update (λ_. 1) (heap_MsAllocation_C u2 ?q)" "?sl⦇s_reloced := True⦈"] sf2 qeq
                    unfolding e(3) by (simp add: slot_fields_def)
                  have il: "?i < length (a_slots (S⦇a_slots := (a_slots S)[?i := x]⦈))" for x using ix(4) by simp
                  have sf3: "slot_fields (heap_MsAllocation_C u3 ?q) (?sl⦇s_reloced := True⦈)"
                    using arena_slot_fields[OF P3[THEN conjunct1] il] qeq ix(4) by simp
                  have w3: "heap_w32 u3 ptr = ?rr" using hu ok(4) by simp
                  have P4: "arena_rep u4 src (S⦇a_slots := (a_slots S)[?i := ?sl⦇s_reloced := True, s_reloc := ?rr⦈]⦈) ∧
                            arena_fp u4 src = arena_fp u3 src"
                    using arena_rep_slot_upd[OF P3[THEN conjunct1] il,
                            of "λ_. relocation_C_update (λr. heap_w32 u3 ptr) (heap_MsAllocation_C u3 ?q)"
                               "?sl⦇s_reloced := True, s_reloc := ?rr⦈"] sf3 qeq w3
                    unfolding e(4) using ix(4) by (simp add: slot_fields_def)
                  have sf4: "slot_fields (heap_MsAllocation_C u4 ?q) (?sl⦇s_reloced := True, s_reloc := ?rr⦈)"
                    using arena_slot_fields[OF P4[THEN conjunct1] il] qeq ix(4) by simp
                  have P5: "arena_rep u5 src (S⦇a_slots := (a_slots S)[?i := ?sl⦇s_reloced := True, s_reloc := ?rr, s_owner := ptr_val tgt⦈]⦈) ∧
                            arena_fp u5 src = arena_fp u4 src"
                    using arena_rep_slot_upd[OF P4[THEN conjunct1] il,
                            of "λ_. relocation_owner_C_update (λ_. tgt) (heap_MsAllocation_C u4 ?q)"
                               "?sl⦇s_reloced := True, s_reloc := ?rr, s_owner := ptr_val tgt⦈"] sf4 qeq
                    unfolding e(5) using ix(4) by (simp add: slot_fields_def)
                  have S5: "S⦇a_slots := (a_slots S)[?i := ?sl⦇s_reloced := True, s_reloc := ?rr, s_owner := ptr_val tgt⦈]⦈ =
                            reloc_src S ?r0 ?rr (ptr_val tgt)" by (simp add: reloc_src_def)
                  have l25: "lframe (ptr_span ?q) u2 u5"
                  proof -
                    have a1: "lframe (ptr_span ?q) u2 u3" unfolding e(3) by (rule lframe_heap_MsAllocation_C_map0)
                    have a2: "lframe (ptr_span ?q) u3 u4" unfolding e(4) by (rule lframe_heap_MsAllocation_C_map0)
                    have a3: "lframe (ptr_span ?q) u4 u5" unfolding e(5) by (rule lframe_heap_MsAllocation_C_map0)
                    have "lframe (ptr_span ?q ∪ ptr_span ?q ∪ ptr_span ?q) u2 u5"
                      by (rule lframe_trans[OF lframe_trans[OF a1 a2] a3])
                    then show ?thesis by simp
                  qed
                  have qs: "ptr_span ?q ⊆ arena_fp s src" using qfp by blast
                  have cu5: "arena_rep u5 tgt (reloc_tgt T ?cv) ∧ arena_fp u5 tgt = arena_fp t2 tgt"
                    using arena_rep_frame[OF cu2[THEN conjunct1] l25] cu2 qs tB dsB by blast
                  have pnr: "ptr_span ref ∩ ptr_span ptr = {}"
                    using ptr_valid_stack_free_disj[OF vr] sfd by auto
                  have vr1: "IS_VALID(32 word) ?s1 ref" using lframe_valid[OF fr1] pnr vr by blast
                  have refd: "(arena_fp ?s1 tgt ∪ B) ∩ ptr_span ref = {}"
                    by (rule frame_sfresh_disj[OF ok(7)])
                       (use dr afs1 ptr_valid_typed[OF vr1] ptr_valid_stack_free_disj[OF vr1] in auto)
                  have vr2: "IS_VALID(32 word) t2 ref" using lframe_valid[OF ok(6)] refd pnr vr1 by blast
                  have vr5: "IS_VALID(32 word) u5 ref" using vr2 hu by simp
                  have fin: "(∀i<1. root_ptr_valid (heap_typing u6) (ptr +⇩p int i)) ∧
                             reloc_post s src S tgt T ref (Result 1) (heap_w32.stack_ptr_release 1 ptr u6)"
                    if e6: "u6 = heap_w32_update (λa. a(ref := a ptr)) u5" for u6
                  proof -
                    have pr: "ptr ≠ ref" using pnr intvl_self[of 4 "ptr_val ref"] by auto
                    have l56: "lframe (ptr_span ref) u5 u6" unfolding e6 by (rule lframe_heap_w32_upd0) simp
                    have ty6: "∀x∈ptr_span ptr. heap_typing u6 x = d x" using e6 hu ty2 by simp
                    have dref_t: "ptr_span ref ∩ arena_fp u5 tgt = {}" using cu5 tB refd afs1 by blast
                    have fs5: "arena_fp u5 src = arena_fp s src" using P5 P4 P3 rsu2 by simp
                    have dref_s: "ptr_span ref ∩ arena_fp u5 src = {}" using fs5 dr by blast
                    have R6t: "arena_rep u6 tgt (reloc_tgt T ?cv) ∧ arena_fp u6 tgt = arena_fp u5 tgt"
                      by (rule arena_rep_frame[OF cu5[THEN conjunct1] l56]) (use dref_t in blast)
                    have R6s: "arena_rep u6 src (reloc_src S ?r0 ?rr (ptr_val tgt)) ∧ arena_fp u6 src = arena_fp u5 src"
                      by (rule arena_rep_frame[OF P5[THEN conjunct1, unfolded S5] l56]) (use dref_s in blast)
                    have lrel: "lframe (ptr_span ptr) u6 (heap_w32.stack_ptr_release 1 ptr u6)"
                      by (rule w32_stack_release_local[OF al1 ty6])
                    have pB: "(arena_fp ?s1 tgt ∪ B) ∩ ptr_span ptr = {}"
                      by (rule frame_sfresh_disj[OF ok(7)]) (use dp1 ptyp pstk in auto)
                    have dpt: "ptr_span ptr ∩ arena_fp u6 tgt = {}" using R6t cu5 tB pB afs1 by blast
                    have dps: "ptr_span ptr ∩ arena_fp u6 src = {}" using R6s fs5 sstk sfd by blast
                    have Rt: "arena_rep (heap_w32.stack_ptr_release 1 ptr u6) tgt (reloc_tgt T ?cv) ∧
                              arena_fp (heap_w32.stack_ptr_release 1 ptr u6) tgt = arena_fp u6 tgt"
                      by (rule arena_rep_frame[OF R6t[THEN conjunct1] lrel]) (use dpt in blast)
                    have Rs: "arena_rep (heap_w32.stack_ptr_release 1 ptr u6) src (reloc_src S ?r0 ?rr (ptr_val tgt)) ∧
                              arena_fp (heap_w32.stack_ptr_release 1 ptr u6) src = arena_fp u6 src"
                      by (rule arena_rep_frame[OF R6s[THEN conjunct1] lrel]) (use dps in blast)
                    have wref: "heap_w32 (heap_w32.stack_ptr_release 1 ptr u6) ref = ?rr"
                      using pr hu ok(4) by (simp add: e6 heap_w32.stack_ptr_release_def)
                    have lall: "lframe (arena_fp s src ∪ arena_fp s tgt ∪ ptr_span ref ∪ (ptr_span ptr ∪ B)) s u6"
                    proof -
                      have "lframe (ptr_span ptr ∪ ((arena_fp ?s1 tgt ∪ ptr_span ptr) ∪ B) ∪ ptr_span c ∪ ptr_span c ∪
                                    ptr_span ?q ∪ ptr_span ref) s u6"
                        using lframe_trans[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF l02 l1]
                                cu2[THEN conjunct2, THEN conjunct2]] l25] l56] .
                      then show ?thesis by (rule lframe_mono) (use afs1 sc tB qs in blast)
                    qed
                    have lR: "lframe (arena_fp s src ∪ arena_fp s tgt ∪ ptr_span ref ∪ (ptr_span ptr ∪ B)) s
                                (heap_w32.stack_ptr_release 1 ptr u6)"
                      by (rule w32_stack_release[OF al1 lall]) blast
                    have sfB: "sfresh s (arena_fp s tgt) (ptr_span ptr ∪ B)"
                      by (rule sfresh_back[OF fr1]) (use ok(7) afs1 sfd in ‹auto simp: sfresh_def›)
                    have fpt: "arena_fp (heap_w32.stack_ptr_release 1 ptr u6) tgt ⊆ arena_fp s tgt ∪ (ptr_span ptr ∪ B)"
                      using Rt R6t cu5 tB by blast
                    have fps: "arena_fp (heap_w32.stack_ptr_release 1 ptr u6) src = arena_fp s src"
                      using Rs R6s P5 P4 P3 rsu2 by simp
                    show ?thesis
                      using root_ptr_valid_cong[OF rvd ty6] ok(2) Rt Rs wref fps lR sfB fpt
                      unfolding reloc_post_def asl by (simp add: True ne nre) blast
                  qed
                  show ?thesis
                    apply (rule rt_guard_bind, rule vr5)
                    apply (rule rt_modify_bind)
                    apply (rule rt_return)
                    apply (erule fin)
                    done
                qed
                done
            qed
          qed
          done
      qed
      done
  qed
qed

end
