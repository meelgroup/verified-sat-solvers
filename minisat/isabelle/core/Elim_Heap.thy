(* The simplifier's elimination heap (c/minisat_simp.c: elim_heap, comparator
   simp_var_elim_order; isabelle/SIMP_PLAN.md WP2).

   - elim_cost / elim_less: the C cost comparison as a pure function of the
     n_occ contents (uint64 product of the two literal counts, unsigned <);
     simp_var_elim_order'_spec: guards hold and the result is elim_less,
     state unchanged, when 2·(key+1) ≤ |n_occ| (the guards are IS_VALID of
     cells, i.e. below the capacity, so "only if" fails in general).
   - Dispatch: heap_percolate_{up,down}.heap.less.𝒫/𝒫1/𝒫2 is
     map_of_default ⊤ [(core.solver_var_order, …), (core.simp_var_elim_order, …)].
     A lookup at the second entry needs the two function addresses distinct.
     That is the C parser's locale assumption core_global_addresses; here it is
     the explicit named premise elim_fn_distinct, a conjunct of ecmp_ok
     (TRUST item: distinct, non-NULL function addresses).
   - ecmp_ok s h n: the comparator hypothesis of the elimination heap
     (hfields = (core.simp_var_elim_order, q), q valid, n_occ of q an irep of
     length ≥ 2n, its footprint (struct + block) disjoint from heap_fp).
     Read footprint of the comparator = int.fp s (n_occ q) (plus validity of
     the MsSimpSolver_C struct q).
   - locale heap_cmp: the heap specs of Heap/Heap_Ops/Heap_Ops2 re-proved
     over an abstract comparator hypothesis (the original proofs only use the
     comparator through the three dispatch rules and the frame rule); the
     interpretation elim: heap_cmp ecmp_ok gives the elimination-heap specs.
     Like the solver-comparator specs these are Stage A: key multiset and
     index map; the heap order is not claimed. *)
theory Elim_Heap
  imports "MiniSat_AC2.Heap_Ops2" "MiniSat_AC2.Solver_Field_Ops"
begin

section ‹The comparator ‹simp_var_elim_order››

abbreviation enocc :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr" where
  "enocc q ≡ PTR(MsIntVec_C) &(q→[''n_occ_C''])"

lemma enocc_span: "ptr_span (enocc q) ⊆ ptr_span q"
  using field_lvalue_ptr_span_root_contained[where 'b="MsIntVec_C" and p=q and f="[''n_occ_C'']"] by simp

lemma heap_MsSimpSolver_C_n_occ[simp]:
  "n_occ_C (heap_MsSimpSolver_C s q) = heap_MsIntVec_C s (enocc q)"
  by (simp add: heap_MsSimpSolver_C_def)

text ‹The cost of variable ‹x›: ‹(uint64_t)n_occ[2x] * (uint64_t)n_occ[2x+1]›.›
definition elim_cost :: "int list ⇒ int ⇒ 64 word" where
  "elim_cost nocc x ≡ word_of_int (nocc ! (2 * nat x)) * word_of_int (nocc ! (2 * nat x + 1))"

definition elim_less :: "int list ⇒ int ⇒ int ⇒ bool" where
  "elim_less nocc x y ≡ elim_cost nocc x < elim_cost nocc y"

text ‹For non-negative counts (the simplifier's invariant) the cost is the
  plain product (no wrap-around).›
lemma elim_cost_nat:
  assumes "0 ≤ a" "a < 2^31" "0 ≤ b" "b < 2^31"
      "nocc ! (2 * nat x) = a" "nocc ! (2 * nat x + 1) = b"
  shows "unat (elim_cost nocc x) = nat a * nat b"
proof -
  have bd: "nat a * nat b < 2^62"
  proof -
    have "nat a < 2^31" "nat b < 2^31" using assms by simp_all
    then have "nat a * nat b < 2^31 * 2^31" by (intro mult_strict_mono) simp_all
    then show ?thesis by simp
  qed
  have e: "elim_cost nocc x = of_nat (nat a * nat b)"
  proof -
    have "(word_of_int a :: 64 word) = of_nat (nat a)" "(word_of_int b :: 64 word) = of_nat (nat b)"
      using assms(1,3) by (metis nat_0_le of_int_of_nat_eq)+
    then show ?thesis by (simp only: elim_cost_def assms(5,6) of_nat_mult)
  qed
  have "nat a * nat b < 2^LENGTH(64)" using bd by simp
  then show ?thesis by (simp only: e unat_of_nat_eq)
qed

lemma ucast_s32_wi': "UCAST(32 → 32 signed) (word_of_int x :: 32 word) = (word_of_int x :: 32 signed word)"
  by (rule word_eqI) (auto simp: bit_simps)

lemma eidx_conv:
  assumes "0 ≤ x" "x < 2^31"
  shows "uint (2 * SCAST(32 signed → 64) (word_of_int x :: 32 signed word)) = 2 * x"
        "uint (2 * SCAST(32 signed → 64) (word_of_int x :: 32 signed word) + 1) = 2 * x + 1"
proof -
  have e: "SCAST(32 signed → 64) (word_of_int x :: 32 signed word) = word_of_int x"
    by (rule scast_wi) (use assms in simp_all)
  have "(2 * word_of_int x :: 64 word) = word_of_int (2 * x)" by simp
  moreover have "(2 * word_of_int x + 1 :: 64 word) = word_of_int (2 * x + 1)" by simp
  ultimately show "uint (2 * SCAST(32 signed → 64) (word_of_int x :: 32 signed word)) = 2 * x"
        "uint (2 * SCAST(32 signed → 64) (word_of_int x :: 32 signed word) + 1) = 2 * x + 1"
    using assms by (simp_all only: e uint_word_of_int) simp_all
qed

text ‹The comparator's precondition: valid struct, ‹n_occ› represented and
  holding both literal counts of every key below ‹n›.›
definition elim_order_ok :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ nat ⇒ bool" where
  "elim_order_ok s q n ≡ IS_VALID(MsSimpSolver_C) s q ∧ n < 2^31 ∧ (∃nocc. irep s (enocc q) nocc ∧ 2 * n ≤ length nocc)"

lemma enocc_cell:
  assumes r: "irep s (enocc q) nocc" and i: "i < length nocc"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (enocc q) +⇩p int i)) ∧
         SCAST(32 signed → 64) (UCAST(32 → 32 signed)
           (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (enocc q) +⇩p int i)))) =
         (word_of_int (nocc ! i) :: 64 word)"
proof -
  have rep: "int.rep s (enocc q) (wl nocc)" using r by (rule irep_rep)
  have c: "i < unat (icap s (enocc q))" using int.rep_cap[OF rep] i by simp
  have rg: "- (2^31) ≤ nocc ! i" "nocc ! i < 2^31" using r i by (auto simp: irep_def irange_def)
  show ?thesis
    using int.rep_cell_valid[OF rep c] int.rep_cell_val[OF rep, of i] i rg
    by (simp add: ucast_s32_wi' scast_wi)
qed

lemma simp_var_elim_order'_spec:
  assumes ok: "elim_order_ok s q n" and x: "0 ≤ x" "x < int n" and y: "0 ≤ y" "y < int n"
  shows "∃nocc. irep s (enocc q) nocc ∧ 2 * n ≤ length nocc ∧
           simp_var_elim_order' (PTR_COERCE(MsSimpSolver_C → unit) q) x y s =
             Some (if elim_less nocc x y then 1 else 0)"
proof -
  obtain nocc where v: "IS_VALID(MsSimpSolver_C) s q" and r: "irep s (enocc q) nocc" and n: "2 * n ≤ length nocc"
      and n31: "n < 2^31"
    using ok by (auto simp: elim_order_ok_def)
  have x31: "x < 2^31" "y < 2^31" using x y n31 by simp_all
  note ix = eidx_conv[OF x(1) x31(1)] and iy = eidx_conv[OF y(1) x31(2)]
  have ex: "2 * x = int (2 * nat x)" "2 * x + 1 = int (2 * nat x + 1)"
       "2 * y = int (2 * nat y)" "2 * y + 1 = int (2 * nat y + 1)" using x y by simp_all
  have l: "2 * nat x < length nocc" "2 * nat x + 1 < length nocc"
          "2 * nat y < length nocc" "2 * nat y + 1 < length nocc" using x y n by linarith+
  note c = enocc_cell[OF r l(1)] enocc_cell[OF r l(2)] enocc_cell[OF r l(3)] enocc_cell[OF r l(4)]
  note c' = c[unfolded ex[symmetric]]
  show ?thesis
    apply (rule exI[of _ nocc])
    using r n v c'
    by (simp add: simp_var_elim_order'_def ix iy elim_less_def elim_cost_def oguard_def ogets_def obind_def)
qed

section ‹Distinct comparator addresses (trust item)›

text ‹The dispatch constants list ‹core.solver_var_order› first; a lookup
  of ‹core.simp_var_elim_order› needs the two addresses distinct.  No
  unconditional theorem exists: it is part of the C parser's locale
  assumption ‹core_global_addresses› (distinct, non-NULL function addresses
  — a compiler/linker fact, recorded in TRUST.md).  We keep it as the
  explicit named premise ‹elim_fn_distinct›.›
definition elim_fn_distinct :: bool where
  "elim_fn_distinct ≡ core.solver_var_order ≠ core.simp_var_elim_order"

lemma (in core_global_addresses) elim_fn_distinct: "elim_fn_distinct"
  using solver_var_order_simp_var_elim_order_all_distinct by (simp add: elim_fn_distinct_def)

text ‹Likewise ‹heap->less ≠ NULL› after ‹ms_heap_init› needs the address
  of ‹simp_var_elim_order› non-NULL (also from ‹core_global_addresses›).›
definition elim_fn_nonnull :: bool where
  "elim_fn_nonnull ≡ core.simp_var_elim_order ≠ NULL"

lemma (in core_global_addresses) elim_fn_nonnull: "elim_fn_nonnull"
  by (simp add: elim_fn_nonnull_def c_fnptr_not_NULL)

section ‹The comparator hypothesis of the elimination heap›

text ‹‹heap->less = simp_var_elim_order›, ‹heap->context = q›, ‹q›'s
  ‹n_occ› long enough for keys below ‹n› and its footprint (the read
  footprint of the comparator) disjoint from the heap.›
definition ecmp_ok :: "lifted_globals ⇒ MsHeap_C ptr ⇒ nat ⇒ bool" where
  "ecmp_ok s h n ≡ elim_fn_distinct ∧ (∃q.
     hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q) ∧
     elim_order_ok s q n ∧ int.fp s (enocc q) ∩ heap_fp s h = {})"

lemma ecmp_okI:
  "elim_fn_distinct ⟹ hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q) ⟹
   IS_VALID(MsSimpSolver_C) s q ⟹ n < 2^31 ⟹ irep s (enocc q) nocc ⟹ 2 * n ≤ length nocc ⟹
   int.fp s (enocc q) ∩ heap_fp s h = {} ⟹ ecmp_ok s h n"
  by (auto simp: ecmp_ok_def elim_order_ok_def)

lemma ecmp_ok_mono: "ecmp_ok s h n ⟹ m ≤ n ⟹ ecmp_ok s h m"
  by (fastforce simp: ecmp_ok_def elim_order_ok_def)

text ‹The exact comparator call, for each of the three dispatch constants.›
lemma ecmp_call_gen:
  assumes c: "ecmp_ok s h n" and x: "0 ≤ x" "x < int n" and y: "0 ≤ y" "y < int n"
      and P: "P = map_of_default ⊤ [(core.solver_var_order, solver_var_order'),
                 (core.simp_var_elim_order, λc x y. gets_the (simp_var_elim_order' c x y))]"
  obtains q nocc where "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    "irep s (enocc q) nocc" "2 * n ≤ length nocc"
    "P (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s
       ⦃λr t. t = s ∧ r = Result (if elim_less nocc x y then 1 else 0)⦄"
proof -
  obtain q where d: "elim_fn_distinct" and f: "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      and ok: "elim_order_ok s q n"
    using c by (auto simp: ecmp_ok_def)
  obtain nocc where r: "irep s (enocc q) nocc" "2 * n ≤ length nocc"
      and e: "simp_var_elim_order' (PTR_COERCE(MsSimpSolver_C → unit) q) x y s = Some (if elim_less nocc x y then 1 else 0)"
    using simp_var_elim_order'_spec[OF ok x y] by blast
  have "P (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y =
        gets_the (simp_var_elim_order' (PTR_COERCE(MsSimpSolver_C → unit) q) x y)"
    using f d by (simp add: P hfields_def elim_fn_distinct_def map_of_default_def)
  then show ?thesis using that[OF f r] e by (simp add: runs_to_gets_the_iff)
qed

lemma ecmp_up_call:
  assumes "ecmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n"
  obtains q nocc where "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    "irep s (enocc q) nocc" "2 * n ≤ length nocc"
    "heap_percolate_up.heap.less.𝒫 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s
       ⦃λr t. t = s ∧ r = Result (if elim_less nocc x y then 1 else 0)⦄"
  by (rule ecmp_call_gen[OF assms meta_eq_to_obj_eq[OF heap_percolate_up.heap.less.𝒫_def]])

lemma ecmp_down_call:
  assumes "ecmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n"
  obtains q nocc where "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    "irep s (enocc q) nocc" "2 * n ≤ length nocc"
    "heap_percolate_down.heap.less.𝒫1 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s
       ⦃λr t. t = s ∧ r = Result (if elim_less nocc x y then 1 else 0)⦄"
  by (rule ecmp_call_gen[OF assms meta_eq_to_obj_eq[OF heap_percolate_down.heap.less.𝒫1_def]])

lemma ecmp_down2_call:
  assumes "ecmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n"
  obtains q nocc where "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
    "irep s (enocc q) nocc" "2 * n ≤ length nocc"
    "heap_percolate_down.heap.less.𝒫2 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s
       ⦃λr t. t = s ∧ r = Result (if elim_less nocc x y then 1 else 0)⦄"
  by (rule ecmp_call_gen[OF assms meta_eq_to_obj_eq[OF heap_percolate_down.heap.less.𝒫2_def]])

text ‹The weak forms used by the heap proofs.›
lemma elim_less_up_vcg:
  assumes "ecmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n" "⋀b. Q (Result b) s"
  shows "heap_percolate_up.heap.less.𝒫 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
  by (rule ecmp_up_call[OF assms(1-5)]) (erule runs_to_weaken, use assms(6) in auto)

lemma elim_less_down_vcg:
  assumes "ecmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n" "⋀b. Q (Result b) s"
  shows "heap_percolate_down.heap.less.𝒫1 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
  by (rule ecmp_down_call[OF assms(1-5)]) (erule runs_to_weaken, use assms(6) in auto)

lemma elim_less_down2_vcg:
  assumes "ecmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n" "⋀b. Q (Result b) s"
  shows "heap_percolate_down.heap.less.𝒫2 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
  by (rule ecmp_down2_call[OF assms(1-5)]) (erule runs_to_weaken, use assms(6) in auto)

text ‹Preservation by an effect confined to the heap's old footprint and
  fresh blocks that keeps the comparator fields (cf. ‹heap_cmp_ok_frame›).›
lemma ecmp_ok_frame:
  assumes c: "ecmp_ok s h n" and fr: "lframe (heap_fp s h ∪ B) s t" and fresh: "fresh_in s (heap_fp s h) B"
  assumes hf: "hfields t h = hfields s h" and hv: "IS_VALID(MsHeap_C) s h"
  assumes fp: "heap_fp t h ⊆ heap_fp s h ∪ B"
  shows "ecmp_ok t h n"
proof -
  obtain q nocc where d: "elim_fn_distinct"
      and f: "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      and v: "IS_VALID(MsSimpSolver_C) s q" and n31: "n < 2^31" and rep: "irep s (enocc q) nocc"
      and n: "2 * n ≤ length nocc" and dis: "int.fp s (enocc q) ∩ heap_fp s h = {}"
    using c by (auto simp: ecmp_ok_def elim_order_ok_def)
  have A: "(heap_fp s h ∪ B) ∩ int.fp s (enocc q) = {}"
    using dis fresh int.rep_typed[OF irep_rep[OF rep]] by (auto simp: fresh_in_def)
  note rf = irep_frame[OF rep fr A]
  have ne: "ptr_val (enocc q) ∈ ptr_span (enocc q)" by (rule ptr_span_self)
  have "¬ ptr_span q ⊆ heap_fp s h ∪ B"
    using A enocc_span[of q] ne by (auto simp: int.fp_def)
  then have v': "IS_VALID(MsSimpSolver_C) t q" using lframe_valid_notin[OF fr _ v] by blast
  have "int.fp t (enocc q) ∩ heap_fp t h = {}" using rf A fp by auto
  then show ?thesis using rf v' n n31 f hf d by (auto intro!: ecmp_okI)
qed

section ‹The heap specifications over an abstract comparator hypothesis›

text ‹The proofs of ‹Heap›, ‹Heap_Ops› and ‹Heap_Ops2› use ‹heap_cmp_ok›
  only through the three dispatch rules and the frame rule.  Here they are
  repeated (copied with ‹heap_cmp_ok› replaced by the parameter ‹hc›; the
  copies carry the suffix ‹_c›) for any ‹hc› with these four properties.›
locale heap_cmp =
  fixes hc :: "lifted_globals ⇒ MsHeap_C ptr ⇒ nat ⇒ bool"
  assumes hc_up: "hc s h n ⟹ 0 ≤ x ⟹ x < int n ⟹ 0 ≤ y ⟹ y < int n ⟹ (⋀b. Q (Result b) s) ⟹
      heap_percolate_up.heap.less.𝒫 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
    and hc_down: "hc s h n ⟹ 0 ≤ x ⟹ x < int n ⟹ 0 ≤ y ⟹ y < int n ⟹ (⋀b. Q (Result b) s) ⟹
      heap_percolate_down.heap.less.𝒫1 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
    and hc_down2: "hc s h n ⟹ 0 ≤ x ⟹ x < int n ⟹ 0 ≤ y ⟹ y < int n ⟹ (⋀b. Q (Result b) s) ⟹
      heap_percolate_down.heap.less.𝒫2 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
    and hc_frame: "hc s h n ⟹ lframe (heap_fp s h ∪ B) s t ⟹ fresh_in s (heap_fp s h) B ⟹
      hfields t h = hfields s h ⟹ IS_VALID(MsHeap_C) s h ⟹ heap_fp t h ⊆ heap_fp s h ∪ B ⟹ hc t h n"
begin

lemma hc_w32:
  assumes c: "hc s h n" and r: "hraw s h H I" and fr: "lframe (heap_fp s h) s (heap_w32_update f s)"
  shows "hc (heap_w32_update f s) h n"
proof (rule hc_frame[OF c, where B="{}"])
  show "lframe (heap_fp s h ∪ {}) s (heap_w32_update f s)" using fr by simp
  show "IS_VALID(MsHeap_C) s h" using r by (simp add: hraw_def)
  show "heap_fp (heap_w32_update f s) h ⊆ heap_fp s h ∪ {}" by (simp add: heap_fp_def int.blk_def)
qed (simp_all add: fresh_in_def hfields_def)

subsection ‹From ‹Heap.thy››

lemma heap_percolate_up'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and i: "unat i < length HS"
      and cmp: "hc s h n" and n: "length IX ≤ n"
  shows "heap_percolate_up' h i ∙ s ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧
           length IX' = length IX ∧ (∃f. t = heap_w32_update f s) ∧
           lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have xv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i)) ∧
            sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i))) = HS ! unat i"
    using hraw_heap_cell[OF raw, of "uint i"] i by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  show ?thesis
    unfolding heap_percolate_up'_def
    apply (simp only: heap_MsHeap_C_fields)
    apply runs_to_vcg
    subgoal using raw by (simp add: hraw_def)
    subgoal using xv by simp
    apply (simp only: xv[THEN conjunct2])
    apply (rule runs_to_whileLoop_exn[where I="λr u. ∃j. (r = Result j ∨ r = Exn j) ∧ perc_st s h HS IX (HS ! unat i) j u"
                                        and R="measure (λ(j, s). unat j)"])
    subgoal by simp
    subgoal
      apply (rule exI[of _ i], simp add: perc_st_def)
      apply (rule exI[of _ HS], rule exI[of _ IX])
      using perc_inv_init[OF ok i] raw lg_w32_self[of s] by blast
    subgoal premises p for a u by (rule perc_exit[OF p(2) ok lb])
    subgoal premises p for a u by (rule perc_exit[OF p(1) ok lb])
    subgoal premises p for a u
    proof -
      have sta: "perc_st s h HS IX (HS ! unat i) a u" using p(2) by (auto simp: Exn_def)
      obtain H I f where r: "hraw u h H I" and pi: "perc_inv HS IX (HS ! unat i) H I (unat a)"
          and uf: "u = heap_w32_update f s" and fr: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"
        using sta by (auto simp: perc_st_def)
      note b = perc_bounds[OF ok lb pi]
      let ?q = "(a - 1) div 2"
      have a0: "unat a ≠ 0" using p(1) by (simp add: unat_eq_zero)
      have qa: "unat ?q < unat a"
        using a0 by (simp add: unat_div unat_minus_one p(1))
      have al: "unat a < length H" using b by simp
      have ql: "unat ?q < length H" using qa al by simp
      have cq: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint ?q)) ∧
                sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint ?q))) = H ! unat ?q"
        using hraw_heap_cell[OF r, of "uint ?q"] ql by (simp only: nat_uint_eq uint_ge_0 simp_thms)
      have ca: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a))"
        using hraw_heap_cell[OF r, of "uint a"] al by (simp only: nat_uint_eq uint_ge_0 simp_thms)
      have hqm: "H ! unat ?q ∈ set HS" using b(5)[OF ql] qa by (metis less_irrefl)
      have xm: "HS ! unat i ∈ set HS" using i by simp
      have kq: "0 ≤ H ! unat ?q" "nat (H ! unat ?q) < length IX" "H ! unat ?q < 2^31" using b(6)[OF hqm] by auto
      have kx: "0 ≤ HS ! unat i" "nat (HS ! unat i) < length IX" using b(6)[OF xm] by auto
      have ciq: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p (H ! unat ?q)))"
        using hraw_idx_cell[OF r, of "H ! unat ?q"] kq b(2) by simp
      have cmpu: "hc u h n"
        unfolding uf by (rule hc_w32[OF cmp raw]) (use fr uf in ‹auto simp: heap_fp_def elim!: lframe_mono›)
      show ?thesis
        supply hc_up[where n=n, runs_to_vcg]
        apply runs_to_vcg
        subgoal using cq by simp
        subgoal by (rule cmpu)
        subgoal using kx by simp
        subgoal using kx n by linarith
        subgoal using cq kq by simp
        subgoal using cq kq n by simp
        subgoal by (rule sta)
        subgoal using ca by simp
        subgoal using cq by simp
        subgoal using cq ciq by simp
        subgoal
        proof -
          let ?ca = "PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a)"
          let ?cq = "PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint ?q)"
          let ?ci = "PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p (H ! unat ?q))"
          have hv: "heap_w32 u ?cq = word_of_int (H ! unat ?q)"
            using hraw_heap_w[OF r, of "uint ?q"] ql by (simp only: nat_uint_eq uint_ge_0 simp_thms)
          define u1 where "u1 = heap_w32_update (λb. b(?ca := word_of_int (H ! unat ?q))) u"
          define u2 where "u2 = heap_w32_update (λb. b(PTR_COERCE(32 signed word → 32 word) (idata u1 (hi h) +⇩p (H ! unat ?q)) :=
                                                       UCAST(64 → 32) a)) u1"
          have s1: "hraw u1 h (H[unat a := H ! unat ?q]) I ∧ heap_fp u1 h = heap_fp u h ∧ lframe (int.blk u (hh h)) u u1"
            using hraw_set_heap[OF r, of "uint a" "H ! unat ?q"] al kq unfolding u1_def
            by (simp only: nat_uint_eq uint_ge_0 simp_thms)
          have ar: "- (2^31) ≤ int (unat a)" "int (unat a) < 2^31"
          proof -
            have "int (unat a) < int (length HS)" using b(3) by (simp only: of_nat_less_iff)
            then show "- (2^31) ≤ int (unat a)" "int (unat a) < 2^31" using b(7) by linarith+
          qed
          have s2: "hraw u2 h (H[unat a := H ! unat ?q]) (I[nat (H ! unat ?q) := int (unat a)]) ∧
                    heap_fp u2 h = heap_fp u1 h ∧ lframe (int.blk u1 (hi h)) u1 u2"
            using hraw_set_idx[OF s1[THEN conjunct1], of "H ! unat ?q" "int (unat a)"] kq b(2) ar
            unfolding u2_def ucast_64_wi by simp
          have pi2: "perc_inv HS IX (HS ! unat i) (H[unat a := H ! unat ?q]) (I[nat (H ! unat ?q) := int (unat a)]) (unat ?q)"
            by (rule perc_inv_step[OF pi ql]) (use qa in ‹metis less_irrefl›)
          have eq: "heap_w32_update
             ((λb. b(PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p sint (b ?cq)) := UCAST(64 → 32) a)) ∘
              (λb. b(?ca := b ?cq))) u = u2"
            using hv kq by (simp add: u2_def u1_def comp_def fun_upd_apply sint_wi)
          have blks: "int.blk u (hh h) = int.blk s (hh h)" "int.blk u1 (hi h) = int.blk s (hi h)"
            by (simp_all add: uf u1_def int.blk_def)
          have fr2: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u2"
            by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr s1[THEN conjunct2, THEN conjunct2]] s2[THEN conjunct2, THEN conjunct2]]])
               (use blks in auto)
          have w: "∃f. u2 = heap_w32_update f s"
            by (rule exI[of _ "λ_. heap_w32 u2"]) (simp add: u2_def u1_def uf)
          show ?thesis
            unfolding eq perc_st_def using s2 pi2 w fr2 by blast
        qed
        subgoal using qa by simp
        done
    qed
    done
qed

lemma heap_percolate_down'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and i: "unat i < length HS"
      and cmp: "hc s h n" and n: "length IX ≤ n"
  shows "heap_percolate_down' h i ∙ s ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧
           length IX' = length IX ∧ (∃f. t = heap_w32_update f s) ∧
           lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have xv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i)) ∧
            sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i))) = HS ! unat i"
    using hraw_heap_cell[OF raw, of "uint i"] i by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  show ?thesis
    unfolding heap_percolate_down'_def
    apply (simp only: heap_MsHeap_C_fields)
    apply runs_to_vcg
    subgoal using raw by (simp add: hraw_def)
    subgoal using xv by simp
    apply (simp only: xv[THEN conjunct2])
    apply (rule runs_to_whileLoop_exn[where I="λr u. ∃j. (r = Result j ∨ r = Exn j) ∧ perc_st s h HS IX (HS ! unat i) j u"
                                        and R="measure (λ(j, s). length HS - unat j)"])
    subgoal by simp
    subgoal
      apply (rule exI[of _ i], simp add: perc_st_def)
      apply (rule exI[of _ HS], rule exI[of _ IX])
      using perc_inv_init[OF ok i] raw lg_w32_self[of s] by blast
    subgoal premises p for a u by (rule perc_exit[OF p(2) ok lb])
    subgoal premises p for a u by (rule perc_exit[OF p(1) ok lb])
    subgoal premises p for a u
    proof -
      have sta: "perc_st s h HS IX (HS ! unat i) a u" using p(2) by (auto simp: Exn_def)
      obtain H I f where r: "hraw u h H I" and pi: "perc_inv HS IX (HS ! unat i) H I (unat a)"
          and uf: "u = heap_w32_update f s" and fr: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"
        using sta by (auto simp: perc_st_def)
      note b = perc_bounds[OF ok lb pi]
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))) = length HS"
        using int.rep_len[of u "hh h" "wl H"] r b(1) by (simp add: hraw_def)
      have a31: "unat a < 2^31"
      proof -
        have "length HS < 2^31" using b(7) by simp
        then show ?thesis using b(3) by simp
      qed
      note uc = unat_child[OF a31]
      have l1: "unat (a * 2 + 1) < length HS" using p(1) sz by (simp add: word_less_nat_alt)
      have xm: "HS ! unat i ∈ set HS" using i by simp
      have kb: "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ k < int n" using b(6) n by force
      have cmpu: "hc u h n"
        unfolding uf by (rule hc_w32[OF cmp raw]) (use fr uf in ‹auto simp: heap_fp_def elim!: lframe_mono›)
      have alc: "unat a < unat (a * 2 + 1)" "unat a < unat (a * 2 + 2)" using uc by simp_all
      note stL = down_step[OF sta ok lb l1 alc(1)]
      have stR: "a * 2 + 2 < MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)) ⟹ unat (a * 2 + 2) < length HS"
        using sz by (simp add: word_less_nat_alt)
      note stR' = down_step[OF sta ok lb _ alc(2)]
      have hvu: "IS_VALID(MsHeap_C) u h" using r by (simp add: hraw_def)
      show ?thesis
        supply hc_down[where n=n, runs_to_vcg] hc_down2[where n=n, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(insert stL stR stR' cmpu sta kb xm uc sz hvu; simp add: word_less_nat_alt; fail)?›)
        using l1 alc(1) by linarith
    qed
    done
qed

lemma heap_percolate_up'_vcg_c:
  "heap_rep s h (HS, IX) ⟹ unat i < length HS ⟹ hc s h n ⟹ length IX ≤ n ⟹
   (⋀r t. heap_moved s h HS IX t ⟹ Q r t) ⟹ heap_percolate_up' h i ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF heap_percolate_up'_spec_c]) (auto simp: heap_moved_def)

lemma heap_percolate_down'_vcg_c:
  "heap_rep s h (HS, IX) ⟹ unat i < length HS ⟹ hc s h n ⟹ length IX ≤ n ⟹
   (⋀r t. heap_moved s h HS IX t ⟹ Q r t) ⟹ heap_percolate_down' h i ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF heap_percolate_down'_spec_c]) (auto simp: heap_moved_def)

lemma ms_heap_decrease'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "key < 2^31" and cmp: "hc s h n" and n: "length IX ≤ n"
  shows "ms_heap_decrease' h key ∙ s ⦃λr t. if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
                                          else r = Result 0 ∧ t = s⦄"
  unfolding ms_heap_decrease'_def
  supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
         heap_percolate_up'_vcg_c[where HS=HS and IX=IX and n=n, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(insert hr k cmp n idx_read[OF hr], (auto simp: heap_rep_pair hraw_def)[1])›)
  done

lemma ms_heap_increase'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "key < 2^31" and cmp: "hc s h n" and n: "length IX ≤ n"
  shows "ms_heap_increase' h key ∙ s ⦃λr t. if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
                                          else r = Result 0 ∧ t = s⦄"
  unfolding ms_heap_increase'_def
  supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
         heap_percolate_down'_vcg_c[where HS=HS and IX=IX and n=n, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(insert hr k cmp n idx_read[OF hr], (auto simp: heap_rep_pair hraw_def)[1])›)
  done

subsection ‹From ‹Heap_Ops.thy››

lemma ms_heap_remove_min'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and cmp: "hc s h n" and n: "length IX ≤ n"
  assumes out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t.
     if HS = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = HS ! 0 ∧
          (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS - {#HS ! 0#} ∧ length IX' = length IX) ∧
          hfields t h = hfields s h ∧ heap_fp t h = heap_fp s h ∧ lframe (heap_fp s h ∪ ptr_span out) s t⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  have len: "unat (isize s (hh h)) = length HS" using raw int.rep_len[of s "hh h" "wl HS"] by (simp add: hraw_def)
  show ?thesis
  proof (cases "HS = []")
    case True
    then have "isize s (hh h) = 0" using len by (simp add: unat_eq_zero)
    then show ?thesis unfolding ms_heap_remove_min'_def using v True by runs_to_vcg simp_all
  next
    case ne: False
    note rm = rm_state[OF hr ne]
    note rr = conjunct1[OF rm] conjunct1[OF conjunct2[OF rm]] conjunct1[OF conjunct2[OF conjunct2[OF rm]]]
              conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF rm]]]]
    let ?HS4 = "take (length HS - 1) (HS[0 := last HS])" and ?IX4 = "IX[nat (last HS) := 0, nat (HS ! 0) := -1]"
    have nz: "isize s (hh h) ≠ 0" using len ne by (metis length_0_conv unat_0)
    have ul: "uint (isize s (hh h) - 1) = int (length HS - 1)"
      using len nz by (simp add: uint_nat unat_minus_one)
    have rg: "∀k∈set HS ∪ set IX. - (2^31) ≤ k ∧ k < 2^31" by (rule heap_keys_range[OF ok lb])
    have kb: "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ nat k < length IX" using ok by (auto simp: heap_keys_ok_def)
    have lm: "last HS ∈ set HS" "HS ! 0 ∈ set HS" using ne by auto
    have c0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p 0))"
      using hraw_heap_cell[OF raw, of 0] ne by simp
    have cl: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p int (length HS - 1))) ∧
              sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p int (length HS - 1)))) = last HS"
      using hraw_heap_cell[OF raw, of "int (length HS - 1)"] ne by (simp add: last_conv_nth)
    have il: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p last HS))"
      using hraw_idx_cell[OF raw, of "last HS"] kb[OF lm(1)] by simp
    have i0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p HS ! 0))"
      using hraw_idx_cell[OF raw, of "HS ! 0"] kb[OF lm(2)] by simp
    have cmp4: "hc (heap_w32_update
              ((λa. a(PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p
                        sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)))))) := - 1)) ∘
               ((λa. a(PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p
                         sint (a (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)))))) := 0)) ∘
                (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))) :=
                         a (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p
                              uint (MsIntVec_C.size_C (heap_MsIntVec_C s (hh h)) - 1)))))))
              (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsHeap_C s h)) s)) h n"
      apply (rule hc_frame[OF cmp _ _ rr(2) v, where B="{}"])
        apply (simp only: Un_empty_right, rule rr(4))
       apply (simp only: fresh_in_def ball_empty)
      apply (subst rr(3), rule Un_upper1)
      done
    have od: "ptr_span (PTR_COERCE(32 signed word → 32 word) out) ∩ heap_fp s h = {}"
      using out[OF ne] by simp
    note ko = heap_keys_ok_remove0[OF ok ne]
    note B2 = rm_out[OF rr(1) rr(2) rr(3) rr(4) out[OF ne, THEN conjunct1] od,
       of "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))))"]
    show ?thesis
      unfolding ms_heap_remove_min'_def
      supply heap_percolate_down'_vcg_c[where HS="?HS4" and IX="?IX4" and n=n, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(insert rm cmp4 c0 cl il i0 len nz ul n ne, simp; fail)?›)
      apply (all ‹(rule v rr(1))?›)
      apply (all ‹(drule rm_after[OF _ rr(2,3,4) out[OF ne, THEN conjunct1] od,
                     where v="heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))))"])?›)
      apply (all ‹(insert B2 ko rm len nz ne out, simp; fail)?›)
      apply (all ‹(rule rr(1)[simplified])?›)
      apply (all ‹(insert rm, simp add: word_less_nat_alt; fail)?›)
      apply (subst split_w32)
      apply (rule exI[of _ "take (length HS - Suc 0) (HS[0 := last HS])"], rule exI[of _ "IX[nat (last HS) := 0, nat (HS ! 0) := - 1]"])
      apply (intro conjI)
        apply (rule B2[THEN conjunct1, unfolded One_nat_def])
       apply (rule ko[THEN conjunct2, THEN conjunct1, unfolded One_nat_def])
      apply (rule ko[THEN conjunct2, THEN conjunct2])
      done
  qed
qed

lemma ins_grow_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and de: "ded_eq h s t"
      and cmp: "hc s h n"
      and post: "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length (wl IX) then t = s
                 else int.rep t (hi h) (wl IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (wl IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
  defines "IX1 ≡ IX @ replicate (nat key + 1 - length IX) (-1)"
  shows "hraw t h HS IX1 ∧ heap_keys_ok HS IX1 ∧ length IX1 = max (length IX) (nat key + 1) ∧
         length IX1 ≤ ms_int_max - 1 ∧ hfields t h = hfields s h ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         hc t h n ∧ heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h)"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have un: "unat (SCAST(32 signed → 64) (word_of_int key) + 1) = nat key + 1"
  proof -
    have "unat (word_of_int key :: 64 word) = nat key" using k by (intro wi64_unat) simp_all
    then show ?thesis using k by (simp add: scast_wi unat_plus1_small)
  qed
  have ok1: "heap_keys_ok HS IX1" unfolding IX1_def by (rule heap_keys_ok_grow[OF ok])
  have l1: "length IX1 = max (length IX) (nat key + 1)" by (simp add: IX1_def)
  have lb1: "length IX1 ≤ ms_int_max - 1" using l1 lb k by (simp add: ms_int_max_def)
  have hf: "hfields t h = hfields s h" by (rule ded_eq_hfields[OF de])
  show ?thesis
  proof (cases "nat key + 1 ≤ length IX")
    case True
    then have ts: "t = s" using post un by simp
    have "IX1 = IX" using True by (simp add: IX1_def)
    then show ?thesis using ts raw ok lb l1 cmp by (simp add: heap_fp_def)
  next
    case False
    have rt: "int.rep t (hi h) (wl IX1)" and fr: "lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t"
         and fresh: "fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
      using post un False by (auto simp: IX1_def ucast_s32_wi)
    have rg: "∀k∈set IX1. - (2^31) ≤ k ∧ k < 2^31" using heap_keys_range[OF ok1 lb1] by simp
    note op = hraw_hi_op[OF raw rt fr fresh rg]
    have fsub: "int.fp s (hi h) ⊆ heap_fp s h" using hraw_fp(2)[OF raw] .
    have fr': "lframe (heap_fp s h ∪ int.blk t (hi h)) s t" by (rule lframe_mono[OF fr]) (use fsub in auto)
    have fr2: "lframe (heap_fp s h ∪ heap_fp t h) s t" by (rule lframe_mono[OF fr]) (use fsub op in ‹auto simp: heap_fp_def›)
    have cmpt: "hc t h n"
      apply (rule hc_frame[OF cmp fr' fresh_mono2[OF fresh fsub] hf])
      subgoal using raw by (simp add: hraw_def)
      subgoal using op[THEN conjunct2, THEN conjunct2] by (auto simp: heap_fp_def)
      done
    show ?thesis using op ok1 l1 lb1 hf fr2 cmpt by simp
  qed
qed

lemma ins_res_c:
  assumes r: "hraw t h HS I" and ok: "heap_keys_ok HS I" and lb: "length I ≤ ms_int_max - 1"
      and de: "ded_eq h t u" and cmp: "hc t h n"
      and rt: "int.rep u (hh h) (wl HS)" and fr: "lframe (int.fp t (hh h) ∪ int.blk u (hh h)) t u"
      and fresh: "fresh_in t (int.fp t (hh h)) (int.blk u (hh h))"
  shows "hraw u h HS I ∧ hfields u h = hfields t h ∧ lframe (heap_fp t h ∪ heap_fp u h) t u ∧
         hc u h n ∧ heap_fp u h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk t (hi h)"
proof -
  have rg: "∀k∈set HS. - (2^31) ≤ k ∧ k < 2^31" using heap_keys_range[OF ok lb] by simp
  note op = hraw_hh_op[OF r rt fr fresh rg]
  have hf: "hfields u h = hfields t h" by (rule ded_eq_hfields[OF de])
  have fsub: "int.fp t (hh h) ⊆ heap_fp t h" using hraw_fp(1)[OF r] .
  have fr': "lframe (heap_fp t h ∪ int.blk u (hh h)) t u" by (rule lframe_mono[OF fr]) (use fsub in auto)
  have fr2: "lframe (heap_fp t h ∪ heap_fp u h) t u" by (rule lframe_mono[OF fr]) (use fsub op in ‹auto simp: heap_fp_def›)
  have cmpu: "hc u h n"
    apply (rule hc_frame[OF cmp fr' fresh_mono2[OF fresh fsub] hf])
    subgoal using r by (simp add: hraw_def)
    subgoal using op[THEN conjunct2, THEN conjunct2] by (auto simp: heap_fp_def)
    done
  show ?thesis using op hf fr2 cmpu by simp
qed

lemma ins_grow_all_c:
  fixes v :: "8 word"
  assumes post: "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length IX then Result v = Result 1 ∧ t = s
                 else Result v = Result 1 ∧ int.rep t (hi h) (map word_of_int IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (map word_of_int IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h)) ∨
                      Result v = Result 0 ∧ t = s"
      and hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and de: "ded_eq h s t"
      and cmp: "hc s h n"
  shows "∃I. hraw t h HS I ∧ heap_keys_ok HS I ∧ length IX ≤ length I ∧ length I ≤ max (length IX) (nat key + 1) ∧
             length I ≤ ms_int_max - 1 ∧ hfields t h = hfields s h ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
             hc t h n ∧ heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h) ∧
             (v ≠ 0 ⟶ I = IX @ replicate (nat key + 1 - length IX) (-1))"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  show ?thesis
  proof (cases "v ≠ 0")
    case True
    have post': "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length (wl IX) then t = s
                 else int.rep t (hi h) (wl IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (wl IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
      using post True by (auto split: if_splits)
    note g = ins_grow_c[OF hr k de cmp post']
    show ?thesis using g by (intro exI[of _ "IX @ replicate (nat key + 1 - length IX) (-1)"]) auto
  next
    case False
    then have v0: "v = 0" by simp
    have "t = s"
    proof (cases "unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length IX")
      case True then show ?thesis using post v0 by simp
    next
      case False
      have z: "(0::8 word) ≠ 1" by simp
      show ?thesis using post v0 False z by auto
    qed
    then show ?thesis
      using raw ok lb cmp v0 by (intro exI[of _ IX]) (auto simp: heap_fp_def)
  qed
qed

subsection ‹From ‹Heap_Ops2.thy››

definition ins_ok_c :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ int ⇒ nat ⇒ lifted_globals ⇒ bool" where
  "ins_ok_c s h HS IX key n t ≡ hraw t h HS (ins_ix IX key) ∧ hfields t h = hfields s h ∧
     lframe (heap_fp s h ∪ heap_fp t h) s t ∧ fresh_in s (heap_fp s h) (heap_fp t h) ∧ hc t h n ∧
     heap_fp t h ⊆ heap_fp s h ∪ int.blk t (hi h)"

definition ins_rok_c :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ int ⇒ nat ⇒ lifted_globals ⇒ bool" where
  "ins_rok_c s h HS IX key n u ≡ hraw u h HS (ins_ix IX key) ∧ hfields u h = hfields s h ∧
     lframe (heap_fp s h ∪ heap_fp u h) s u ∧ fresh_in s (heap_fp s h) (heap_fp u h) ∧ hc u h n ∧
     length HS < unat (icap u (hh h))"

lemma ins_grow_vcg_c:
  fixes key :: int and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and cmp: "hc s h n"
      and Q1: "⋀(v :: 8 word) t. v ≠ 0 ⟹ ins_ok_c s h HS IX key n t ⟹ Q (Result v) t"
      and Q0: "Q (Result 0) s"
  shows "ms_vec_grow_to' (hi h) (SCAST(32 signed → 64) (word_of_int key) + 1) (- 1) ∙ s ⦃Q⦄"
proof -
  have raw: "hraw s h HS IX" using hr by (simp add: heap_rep_pair)
  show ?thesis
  proof (rule ms_vec_grow_to'_vcg_ded[where xs="wl IX" and h=h])
    show "int.rep s (hi h) (wl IX)" "IS_VALID(MsHeap_C) s h" "ptr_span h ∩ int.blk s (hi h) = {}"
      using raw by (simp_all add: hraw_def)
    fix r :: "(unit, 8 word) exception_or_result" and t
    assume de: "ded_eq h s t"
       and post: "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length (wl IX) then r = Result 1 ∧ t = s
                  else (r = Result 1 ∧ int.rep t (hi h) (wl IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (wl IX)) (UCAST(32 signed → 32) (word_of_int (- 1)))) ∧
                        lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h))) ∨
                       (r = Result 0 ∧ t = s)"
    obtain v :: "8 word" where rv: "r = Result v" using post by (auto split: if_splits)
    have post': "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length IX then Result v = (Result 1 :: (unit, 8 word) exception_or_result) ∧ t = s
                 else Result v = (Result 1 :: (unit, 8 word) exception_or_result) ∧ int.rep t (hi h) (map word_of_int IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (map word_of_int IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h)) ∨
                      Result v = (Result 0 :: (unit, 8 word) exception_or_result) ∧ t = s"
      using post[unfolded rv] by (simp only: length_map)
    obtain I where g: "hraw t h HS I" "hfields t h = hfields s h" "lframe (heap_fp s h ∪ heap_fp t h) s t"
        "hc t h n" "heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h)"
        "v ≠ 0 ⟶ I = ins_ix IX key"
      using ins_grow_all_c[OF post' hr k de cmp] unfolding ins_ix_def by blast
    have t0: "v = 0 ⟶ t = s" using post[unfolded rv] by (auto split: if_splits)
    have fresh: "fresh_in s (heap_fp s h) (heap_fp t h)"
    proof (cases "t = s")
      case True then show ?thesis by (simp add: fresh_refl)
    next
      case False
      then have fr: "fresh_in s (int.fp s (hi h)) (int.blk t (hi h))" using post by (auto split: if_splits)
      have sub: "int.fp s (hi h) ⊆ heap_fp s h" by (rule hraw_fp(2)[OF raw])
      show ?thesis unfolding g(5) using fr sub by (auto simp: fresh_in_def heap_fp_def)
    qed
    have sub2: "heap_fp t h ⊆ heap_fp s h ∪ int.blk t (hi h)" unfolding g(5) by (auto simp: heap_fp_def)
    show "Q r t"
    proof (cases "v = 0")
      case True then show ?thesis using t0 Q0 rv by simp
    next
      case False
      have "ins_ok_c s h HS IX key n t" using g False fresh sub2 by (simp add: ins_ok_c_def)
      then show ?thesis using Q1[OF False] rv by simp
    qed
  qed
qed

lemma ins_ok_facts_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and g: "ins_ok_c s h HS IX key n t"
  shows "hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         fresh_in s (heap_fp s h) (heap_fp t h) ∧ IS_VALID(MsHeap_C) t h ∧
         (∃IX'. heap_rep t h (HS, IX') ∧ length IX ≤ length IX' ∧ length IX' ≤ max (length IX) (Suc (nat key)))"
proof -
  note ix = ins_ix_facts[OF hr k]
  have r: "hraw t h HS (ins_ix IX key)" using g by (simp add: ins_ok_c_def)
  have "heap_rep t h (HS, ins_ix IX key)" unfolding heap_rep_pair using r ix by blast
  then show ?thesis using g ix r by (auto simp: ins_ok_c_def hraw_def intro!: exI[of _ "ins_ix IX key"])
qed

lemma ins_res_vcg_c:
  fixes Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and l: "length HS < 2147483646"
      and g: "ins_ok_c s h HS IX key n t"
      and Q1: "⋀(w :: 8 word) u. w ≠ 0 ⟹ ins_rok_c s h HS IX key n u ⟹ Q (Result w) u"
      and Q0: "Q (Result 0) t"
  shows "ms_vec_reserve' (hh h) (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ∙ t ⦃Q⦄"
proof -
  note ix = ins_ix_facts[OF hr k]
  have r: "hraw t h HS (ins_ix IX key)" and hf: "hfields t h = hfields s h"
     and fr1: "lframe (heap_fp s h ∪ heap_fp t h) s t" and fs1: "fresh_in s (heap_fp s h) (heap_fp t h)"
     and cmp: "hc t h n" and sb1: "heap_fp t h ⊆ heap_fp s h ∪ int.blk t (hi h)"
    using g by (simp_all add: ins_ok_c_def)
  have rh: "int.rep t (hh h) (wl HS)" and v: "IS_VALID(MsHeap_C) t h" and dj: "ptr_span h ∩ int.blk t (hh h) = {}"
    using r by (simp_all add: hraw_def)
  have len: "unat (isize t (hh h)) = length HS" using int.rep_len[OF rh] by simp
  have su: "unat (isize t (hh h) + 1) = Suc (length HS)"
    using len l by (subst unat_plus1_small) simp_all
  show ?thesis
  proof (rule ms_vec_reserve'_vcg_ded[where xs="wl HS" and h=h, OF rh v dj])
    fix r :: "(unit, 8 word) exception_or_result" and u
    assume de: "ded_eq h t u"
       and post: "(r = Result 1 ∧ int.rep u (hh h) (wl HS) ∧
                    unat (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ≤ unat (icap u (hh h)) ∧
                    lframe (int.fp t (hh h) ∪ int.blk u (hh h)) t u ∧ fresh_in t (int.fp t (hh h)) (int.blk u (hh h)) ∧
                    (unat (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ≤ unat (icap t (hh h)) ⟶ u = t)) ∨
                  (r = Result 0 ∧ u = t)"
    show "Q r u"
    proof (cases "r = Result 0")
      case True
      then have "u = t" using post by auto
      then show ?thesis using True Q0 by simp
    next
      case False
      then have r1: "r = Result 1" and rt: "int.rep u (hh h) (wl HS)"
          and cp: "unat (isize t (hh h) + 1) ≤ unat (icap u (hh h))"
          and fr: "lframe (int.fp t (hh h) ∪ int.blk u (hh h)) t u"
          and fs: "fresh_in t (int.fp t (hh h)) (int.blk u (hh h))"
        using post by auto
      note o = ins_res_c[OF r ix[THEN conjunct1] ix[THEN conjunct2, THEN conjunct2, THEN conjunct1] de cmp rt fr fs]
      have fpu: "heap_fp u h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk t (hi h)" using o by simp
      have fs2: "fresh_in t (heap_fp t h) (heap_fp u h)"
        using fs hraw_fp(1)[OF r] unfolding fpu by (auto simp: fresh_in_def heap_fp_def)
      have frs: "lframe (heap_fp s h ∪ heap_fp u h) s u"
        by (rule lframe_mono[OF lframe_trans[OF fr1 o[THEN conjunct2, THEN conjunct2, THEN conjunct1]]])
           (use sb1 fpu in auto)
      have fss: "fresh_in s (heap_fp s h) (heap_fp u h)" by (rule fresh_chain[OF fs1 fr1 fs2])
      have "ins_rok_c s h HS IX key n u"
        unfolding ins_rok_c_def using o hf frs fss cp su by simp
      then show ?thesis using r1 Q1[of 1 u] by simp
    qed
  qed
qed

lemma ins_tail_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" "key ∉ set HS"
      and l: "length HS < 2147483646" and g: "ins_rok_c s h HS IX key n u"
  defines "S3 ≡ heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C u h)) u)"
  shows "heap_rep S3 h (HS @ [key], (ins_ix IX key)[nat key := int (length HS)]) ∧ hfields S3 h = hfields s h ∧
         lframe (heap_fp s h ∪ heap_fp S3 h) s S3 ∧ fresh_in s (heap_fp s h) (heap_fp S3 h) ∧ hc S3 h n ∧
         IS_VALID(MsHeap_C) u h ∧
         IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key)) ∧
         IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))))"
proof -
  note ix = ins_ix_facts[OF hr k(1,2)]
  have r: "hraw u h HS (ins_ix IX key)" and hf: "hfields u h = hfields s h"
     and fr1: "lframe (heap_fp s h ∪ heap_fp u h) s u" and fs1: "fresh_in s (heap_fp s h) (heap_fp u h)"
     and cmp: "hc u h n" and cap: "length HS < unat (icap u (hh h))"
    using g by (simp_all add: ins_rok_c_def)
  have l': "length HS < ms_int_max - 1" using l by (simp add: ms_int_max_def)
  note st = ins_state[OF r ix[THEN conjunct1] ix[THEN conjunct2, THEN conjunct2, THEN conjunct1]
                       k(1) ix[THEN conjunct2, THEN conjunct2, THEN conjunct2] k(3) l' cap]
  have v: "IS_VALID(MsHeap_C) u h" and rh: "int.rep u (hh h) (wl HS)" using r by (simp_all add: hraw_def)
  have len: "unat (isize u (hh h)) = length HS" using int.rep_len[OF rh] by simp
  have ci: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p key))"
    using hraw_idx_cell[OF r, of key] k(1) ix by simp
  have ch: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint (isize u (hh h))))"
  proof -
    have "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p int (length HS)))"
      using int.rep_cell_valid[OF rh, of "length HS"] cap by simp
    then show ?thesis using len by (simp add: uint_nat)
  qed
  have e: "S3 = heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C u h)) u)"
    by (simp add: S3_def)
  have st': "heap_rep S3 h (HS @ [key], (ins_ix IX key)[nat key := int (length HS)]) ∧ hfields S3 h = hfields u h ∧
             heap_fp S3 h = heap_fp u h ∧ lframe (heap_fp u h) u S3"
    unfolding e by (rule st)
  have frs: "lframe (heap_fp s h ∪ heap_fp S3 h) s S3"
    using lframe_trans[OF fr1 st'[THEN conjunct2, THEN conjunct2, THEN conjunct2]] st' by (simp add: sup_assoc)
  have cmp3: "hc S3 h n"
    apply (rule hc_frame[OF cmp _ _ _ v, where B="{}"])
    using st' by (simp_all add: fresh_in_def)
  show ?thesis using st' hf frs fs1 cmp3 v ci ch by simp
qed

lemma ins_fin_c:
  assumes m: "heap_moved S h H I t" and hr: "heap_rep S h (H, I)" and hf: "hfields S h = hfields s h"
      and fr: "lframe (heap_fp s h ∪ heap_fp S h) s S" and fs: "fresh_in s (heap_fp s h) (heap_fp S h)"
      and cmp: "hc S h n"
  shows "(∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset H ∧ length IX' = length I) ∧
         hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         fresh_in s (heap_fp s h) (heap_fp t h)"
proof -
  obtain f where tf: "t = heap_w32_update f S" and f1: "lframe (int.blk S (hh h) ∪ int.blk S (hi h)) S t"
    using m by (auto simp: heap_moved_def)
  have raw: "hraw S h H I" using hr by (simp add: heap_rep_pair)
  have hft: "hfields t h = hfields S h" by (simp add: tf hfields_def)
  have fpt: "heap_fp t h = heap_fp S h" by (simp add: tf heap_fp_def int.blk_def)
  have f2: "lframe (heap_fp S h) S t" by (rule lframe_mono[OF f1]) (auto simp: heap_fp_def)
  have cmpt: "hc t h n" unfolding tf by (rule hc_w32[OF cmp raw]) (use f2 tf in simp)
  have frt: "lframe (heap_fp s h ∪ heap_fp t h) s t"
    using lframe_trans[OF fr f2] fpt by (simp add: sup_assoc)
  show ?thesis using m hft hf cmpt frt fs fpt by (auto simp: heap_moved_def)
qed

lemma ins_done_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" "key ∉ set HS"
      and l: "length HS < 2147483646" and g: "ins_rok_c s h HS IX key n u"
  defines "S3 ≡ heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C u h)) u)"
  assumes m: "heap_moved S3 h (HS @ [key]) ((ins_ix IX key)[nat key := int (length HS)]) t"
  shows "hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         fresh_in s (heap_fp s h) (heap_fp t h) ∧
         (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = add_mset key (mset HS) ∧ length IX' = max (length IX) (Suc (nat key)))"
proof -
  note T = ins_tail_c[OF hr k l g, folded S3_def]
  note F = ins_fin_c[OF m T[THEN conjunct1] T[THEN conjunct2, THEN conjunct1] T[THEN conjunct2, THEN conjunct2, THEN conjunct1]
                      T[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
                      T[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]]
  note ix = ins_ix_facts[OF hr k(1,2)]
  show ?thesis using F ix by auto
qed

lemma ins_ptr_facts_c:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646"
      and l: "length HS < 2147483646" and g: "ins_rok_c s h HS IX key n u"
  shows "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) ≠
         PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))) = length HS"
proof -
  note ix = ins_ix_facts[OF hr k]
  have r: "hraw u h HS (ins_ix IX key)" and cap: "length HS < unat (icap u (hh h))"
    using g by (simp_all add: ins_rok_c_def)
  have rh: "int.rep u (hh h) (wl HS)" and ri: "int.rep u (hi h) (wl (ins_ix IX key))"
    using r by (simp_all add: hraw_def)
  show len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))) = length HS" using int.rep_len[OF rh] by simp
  have s1: "ptr_span (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p int (length HS))) ⊆ int.blk u (hh h)"
    using int.rep_cell_span[of "length HS" u "hh h"] cap by simp
  have s2: "ptr_span (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p int (nat key))) ⊆ int.blk u (hi h)"
    using int.rep_cell_span[of "nat key" u "hi h"] int.rep_cap[OF ri] ix by simp
  have dj: "int.blk u (hh h) ∩ int.blk u (hi h) = {}" using r by (simp add: hraw_def)
  have ne: "PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p int (nat key)) ≠
            PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p int (length HS))"
    using s1 s2 dj ptr_span_self by fastforce
  show "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) ≠
         PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))"
    using ne k len by (simp add: uint_nat)
qed

lemma ms_heap_insert'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and kr: "key < 2^31" and cmp: "hc s h n"
      and n: "length IX ≤ n" and kn: "key < int n"
  shows "ms_heap_insert' h key ∙ s ⦃λr t.
     if key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set HS ∨ 2147483646 ≤ length HS ∨ fst (hfields s h) = NULL
     then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧
          ((r = Result 1 ∧ (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS + {#key#} ∧
                                      length IX' = max (length IX) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX'. heap_rep t h (HS, IX') ∧ length IX ≤ length IX' ∧
                                  length IX' ≤ max (length IX) (nat key + 1))))⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  have len: "unat (isize s (hh h)) = length HS" using raw int.rep_len[of s "hh h" "wl HS"] by (simp add: hraw_def)
  show ?thesis
  proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set HS ∨ 2147483646 ≤ length HS ∨ fst (hfields s h) = NULL")
    case True
    show ?thesis
      unfolding ms_heap_insert'_def if_P[OF True]
      supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(rule hr kr[simplified] v)?›)
      apply (rule FalseE)
      using True len by (simp add: INT_MAX_def hfields_def word_le_nat_alt split: if_splits)
  next
    case False
    then have k: "0 ≤ key" "key < 2147483646" "key ∉ set HS" "length HS < 2147483646" "fst (hfields s h) ≠ NULL"
      by auto
    show ?thesis
      unfolding ms_heap_insert'_def if_not_P[OF False]
      supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
             ins_grow_vcg_c[OF hr k(1,2) cmp, runs_to_vcg]
             ins_res_vcg_c[OF hr k(1,2,4), where n=n, runs_to_vcg]
             heap_percolate_up'_vcg_c[where HS="HS @ [key]" and IX="(ins_ix IX key)[nat key := int (length HS)]" and n=n, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(rule hr kr[simplified] v cmp fresh_refl ins_post0[OF hr]; fail)?›)
      apply (all ‹(drule ins_ok_facts_c[OF hr k(1,2)], simp; fail)?›)
      apply (all ‹(drule (1) ins_done_c[OF hr k(1,2,3,4)], blast)?›)
      apply (all ‹(drule ins_tail_c[OF hr k(1,2,3,4)], elim conjE, assumption)?›)
      apply (all ‹(use ins_ix_facts[OF hr k(1,2)] n kn in simp; fail)?›)
      apply (all ‹(simp (no_asm) add: hmap_vec, drule ins_tail_c[OF hr k(1,2,3,4)], elim conjE, assumption)?›)
      apply (all ‹(frule ins_ptr_facts_c(1)[OF hr k(1,2,4)], simp add: hmap_vec; fail)?›)
      apply (all ‹(frule ins_ptr_facts_c(2)[OF hr k(1,2,4)], use k(4) in ‹simp add: scast_ucast_small›; fail)?›)
      apply (all ‹(simp add: hmap_vec; fail)?›)
      done
  qed
qed

lemma perc_down_moved_vcg_c:
  assumes m: "heap_moved s h HS IX t" and hr: "heap_rep s h (HS, IX)" and cmp: "hc s h n"
      and n: "length IX ≤ n"
      and i: "∃HS1 IX1. heap_rep t h (HS1, IX1) ∧ mset HS1 = mset HS ∧ length IX1 = length IX ∧ unat i < length HS1"
      and Q: "⋀r u. heap_moved s h HS IX u ⟹ Q r u"
  shows "heap_percolate_down' h i ∙ t ⦃Q⦄"
proof -
  obtain HS1 IX1 where r: "heap_rep t h (HS1, IX1)" "mset HS1 = mset HS" "length IX1 = length IX" "unat i < length HS1"
    using i by blast
  obtain f where tf: "t = heap_w32_update f s" and f1: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t"
    using m by (auto simp: heap_moved_def)
  have raw: "hraw s h HS IX" using hr by (simp add: heap_rep_pair)
  have cmpt: "hc t h n"
    unfolding tf by (rule hc_w32[OF cmp raw]) (use f1 tf in ‹auto simp: heap_fp_def elim!: lframe_mono›)
  show ?thesis
    apply (rule heap_percolate_down'_vcg_c[OF r(1) r(4) cmpt])
    subgoal using n r(3) by simp
    subgoal for r' u by (rule Q, rule heap_moved_trans[OF m _ r(2,3)])
    done
qed

lemma ms_heap_update'_spec_c:
  assumes hr: "heap_rep s h (HS, IX)" and kr: "key < 2^31" and cmp: "hc s h n"
      and n: "length IX ≤ n" and kn: "key < int n"
  shows "ms_heap_update' h key ∙ s ⦃λr t.
     if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
     else if key < 0 ∨ 2147483646 ≤ key ∨ 2147483646 ≤ length HS ∨ fst (hfields s h) = NULL
     then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧
          ((r = Result 1 ∧ (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS + {#key#} ∧
                                      length IX' = max (length IX) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX'. heap_rep t h (HS, IX') ∧ length IX ≤ length IX' ∧
                                  length IX' ≤ max (length IX) (nat key + 1))))⦄"
proof (cases "key ∈ set HS")
  case False
  show ?thesis
    unfolding ms_heap_update'_def if_not_P[OF False]
    supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule hr kr[simplified])?›)
    apply (all ‹(erule notE[OF False])?›)
    apply (rule runs_to_weaken[OF ms_heap_insert'_spec_c[OF hr kr cmp n kn]])
    using False by (auto split: if_splits)
next
  case True
  have v: "IS_VALID(MsHeap_C) s h" using hr by (simp add: heap_rep_pair hraw_def)
  note ir = idx_read[OF hr True]
  show ?thesis
    unfolding ms_heap_update'_def if_P[OF True]
    supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
           heap_percolate_up'_vcg_c[where HS=HS and IX=IX and n=n, runs_to_vcg]
           perc_down_moved_vcg_c[where s=s and HS=HS and IX=IX and n=n, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule hr kr[simplified] cmp n)?›)
    apply (all ‹(erule notE, rule True)?›)
    apply (all ‹(use True v ir in simp; fail)?›)
    apply (all ‹(drule idx_read_moved[OF _ True], simp; fail)?›)
    done
qed

lemma ins_post_frame_c:
  assumes "if C then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧ P"
  shows "lframe (heap_fp s h ∪ heap_fp t h) s t ∧ fresh_in s (heap_fp s h) (heap_fp t h)"
  using assms by (cases C) (auto simp: fresh_in_def)

lemma upd_post_frame_c:
  assumes "if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
     else if C then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ hc t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧ P"
  shows "lframe (heap_fp s h ∪ heap_fp t h) s t ∧ fresh_in s (heap_fp s h) (heap_fp t h)"
proof (cases "key ∈ set HS")
  case True
  then have m: "heap_moved s h HS IX t" using assms by simp
  have fr: "lframe (heap_fp s h) s t" by (rule heap_moved_frame[OF m])
  obtain f where tf: "t = heap_w32_update f s" using m by (auto simp: heap_moved_def)
  have fp: "heap_fp t h = heap_fp s h" by (simp add: tf heap_fp_def int.blk_def)
  show ?thesis using fr fp by (simp add: fresh_refl)
next
  case False
  then show ?thesis using ins_post_frame_c[of C r t s h n P] assms by simp
qed

lemma ms_heap_remove_min'_other_heap_c:
  assumes a: "heap_rep s h (HS, IX)" "hc s h n" "length IX ≤ n"
      and out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}" "ptr_span out ∩ heap_fp s h' = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_remove_min'_spec_c[OF a out]])
   apply assumption
  subgoal premises p for r t
  proof (cases "HS = []")
    case True then show ?thesis using o(1) p by simp
  next
    case False
    have fr: "lframe (heap_fp s h ∪ ptr_span out) s t" using p False by simp
    show ?thesis by (rule heap_rep_frame[OF o(1) fr]) (use o(2,3) in auto)
  qed
  done

lemma ms_heap_insert'_other_heap_c:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "hc s h n" "length IX ≤ n" "key < int n"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}"
  shows "ms_heap_insert' h key ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_insert'_spec_c[OF a]])
  subgoal for r t
    using heap_frame_fresh_other_heap[OF o(1) ins_post_frame_c[THEN conjunct1] ins_post_frame_c[THEN conjunct2] o(2)] by blast
  done

lemma ms_heap_update'_other_heap_c:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "hc s h n" "length IX ≤ n" "key < int n"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}"
  shows "ms_heap_update' h key ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_update'_spec_c[OF a]])
  subgoal for r t
    using heap_frame_fresh_other_heap[OF o(1) upd_post_frame_c[THEN conjunct1] upd_post_frame_c[THEN conjunct2] o(2)] by blast
  done

end

section ‹Instances›

text ‹The solver comparator satisfies the locale (sanity check of the
  generalisation; the frozen heap theories keep their own copies).›
interpretation solv: heap_cmp heap_cmp_ok
  apply unfold_locales
  subgoal by (rule heap_less_up_vcg)
  subgoal by (rule heap_less_down_vcg)
  subgoal by (rule heap_less_down2_vcg)
  subgoal by (rule heap_cmp_ok_frame)
  done

interpretation elim: heap_cmp ecmp_ok
  apply unfold_locales
  subgoal by (rule elim_less_up_vcg)
  subgoal by (rule elim_less_down_vcg)
  subgoal by (rule elim_less_down2_vcg)
  subgoal by (rule ecmp_ok_frame)
  done

context vec_inst
begin

subsection ‹From ‹Heap.thy››

lemma heap_percolate_up'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "unat i < length HS" "ecmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "heap_percolate_up' h i ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule elim.heap_percolate_up'_vcg_c[OF a]) (rule heap_op_other[OF w(1) heap_moved_frame w(2)])

lemma heap_percolate_down'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "unat i < length HS" "ecmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "heap_percolate_down' h i ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule elim.heap_percolate_down'_vcg_c[OF a]) (rule heap_op_other[OF w(1) heap_moved_frame w(2)])

lemma ms_heap_decrease'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "ecmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_decrease' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF elim.ms_heap_decrease'_spec_c[OF a]])
  subgoal for r t
    using heap_op_other[OF w(1) heap_moved_frame[of s h HS IX t] w(2)] w(1) by (cases "key ∈ set HS") auto
  done

lemma ms_heap_increase'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "ecmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_increase' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF elim.ms_heap_increase'_spec_c[OF a]])
  subgoal for r t
    using heap_op_other[OF w(1) heap_moved_frame[of s h HS IX t] w(2)] w(1) by (cases "key ∈ set HS") auto
  done

subsection ‹From ‹Heap_Ops2.thy››

lemma ms_heap_remove_min'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "ecmp_ok s h n" "length IX ≤ n"
      and out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}" "fp s w ∩ ptr_span out = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF elim.ms_heap_remove_min'_spec_c[OF a out]])
   apply assumption
  subgoal premises p for r t
  proof (cases "HS = []")
    case True then show ?thesis using w(1) p by simp
  next
    case False
    have fr: "lframe (heap_fp s h ∪ ptr_span out) s t" using p False by simp
    show ?thesis using rep_frame[OF w(1) fr] w(2,3) by (auto simp: Int_commute)
  qed
  done

lemma ms_heap_insert'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "ecmp_ok s h n" "length IX ≤ n" "key < int n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_insert' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF elim.ms_heap_insert'_spec_c[OF a]])
  subgoal for r t
    using heap_op_other_fresh[OF w(1) elim.ins_post_frame_c[THEN conjunct1] elim.ins_post_frame_c[THEN conjunct2] w(2)] by blast
  done

lemma ms_heap_update'_other_elim:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "ecmp_ok s h n" "length IX ≤ n" "key < int n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_update' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF elim.ms_heap_update'_spec_c[OF a]])
  subgoal for r t
    using heap_op_other_fresh[OF w(1) elim.upd_post_frame_c[THEN conjunct1] elim.upd_post_frame_c[THEN conjunct2] w(2)] by blast
  done

end



section ‹Elimination-heap specifications›

subsection ‹Read footprint of the comparator and a general frame›

definition ecmp_ctx :: "lifted_globals ⇒ MsHeap_C ptr ⇒ MsSimpSolver_C ptr" where
  "ecmp_ctx s h ≡ PTR_COERCE(unit → MsSimpSolver_C) (snd (hfields s h))"

text ‹What the comparator reads: the ‹n_occ› vector of the context (its
  struct bytes and its block); in addition the context struct must stay
  valid.›
definition ecmp_fp :: "lifted_globals ⇒ MsHeap_C ptr ⇒ addr set" where
  "ecmp_fp s h ≡ int.fp s (enocc (ecmp_ctx s h))"

lemma ecmp_okD:
  assumes "ecmp_ok s h n"
  shows "elim_fn_distinct ∧
         hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) (ecmp_ctx s h)) ∧
         elim_order_ok s (ecmp_ctx s h) n ∧ ecmp_fp s h ∩ heap_fp s h = {}"
proof -
  obtain q where "elim_fn_distinct" "hfields s h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      "elim_order_ok s q n" "int.fp s (enocc q) ∩ heap_fp s h = {}"
    using assms by (auto simp: ecmp_ok_def)
  moreover have "ecmp_ctx s h = q" using calculation(2) by (cases q) (simp add: ecmp_ctx_def)
  ultimately show ?thesis by (simp add: ecmp_fp_def)
qed

lemma elim_order_ok_frame:
  assumes ok: "elim_order_ok s q n" and fr: "lframe A s t" and d: "A ∩ int.fp s (enocc q) = {}"
  shows "elim_order_ok t q n ∧ int.fp t (enocc q) = int.fp s (enocc q)"
proof -
  obtain nocc where v: "IS_VALID(MsSimpSolver_C) s q" and n31: "n < 2^31" and rep: "irep s (enocc q) nocc"
      and n: "2 * n ≤ length nocc"
    using ok by (auto simp: elim_order_ok_def)
  note rf = irep_frame[OF rep fr d]
  have ne: "ptr_val (enocc q) ∈ ptr_span (enocc q)" by (rule ptr_span_self)
  have "¬ ptr_span q ⊆ A" using d enocc_span[of q] ne by (auto simp: int.fp_def)
  then have "IS_VALID(MsSimpSolver_C) t q" using lframe_valid_notin[OF fr _ v] by blast
  then show ?thesis using rf n n31 by (auto simp: elim_order_ok_def)
qed

text ‹Any effect disjoint from the comparator's read footprint that keeps the
  comparator fields and keeps the heap footprint away from it preserves
  ‹ecmp_ok›.  (Writes to the ‹n_occ› cells themselves are not covered: they
  change the order, and need a separate rule.)›
lemma ecmp_ok_frame_disj:
  assumes c: "ecmp_ok s h n" and fr: "lframe A s t" and d: "A ∩ ecmp_fp s h = {}"
      and hf: "hfields t h = hfields s h" and fp: "heap_fp t h ∩ ecmp_fp s h = {}"
  shows "ecmp_ok t h n ∧ ecmp_fp t h = ecmp_fp s h"
proof -
  note D = ecmp_okD[OF c]
  have ctx: "ecmp_ctx t h = ecmp_ctx s h" using hf by (simp add: ecmp_ctx_def)
  note F = elim_order_ok_frame[of s "ecmp_ctx s h" n A t] 
  have o: "elim_order_ok t (ecmp_ctx s h) n ∧ int.fp t (enocc (ecmp_ctx s h)) = ecmp_fp s h"
    using F D fr d by (simp add: ecmp_fp_def)
  have e: "ecmp_fp t h = ecmp_fp s h" using o ctx by (simp add: ecmp_fp_def)
  have "ecmp_ok t h n"
    unfolding ecmp_ok_def
    using D o hf fp e ctx by (auto simp: ecmp_fp_def Int_commute)
  then show ?thesis using e by simp
qed

subsection ‹‹ms_heap_init› with the elimination comparator›

lemma ms_heap_init'_ecmp:
  assumes v: "IS_VALID(MsHeap_C) s h" and d: "elim_fn_distinct" and nn: "elim_fn_nonnull" and ok: "elim_order_ok s q n"
      and dj: "int.fp s (enocc q) ∩ ptr_span h = {}"
  shows "ms_heap_init' h core.simp_var_elim_order (PTR_COERCE(MsSimpSolver_C → unit) q) ∙ s
           ⦃λr t. r = Result 1 ∧ heap_rep t h ([], []) ∧ ecmp_ok t h n ∧
                  hfields t h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q) ∧
                  heap_fp t h = ptr_span h ∧ lframe (ptr_span h) s t⦄"
proof -
  have E: "ecmp_ok t h n" if hf: "hfields t h = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
     and fp: "heap_fp t h = ptr_span h" and fr: "lframe (ptr_span h) s t" for t
  proof -
    have o: "elim_order_ok t q n ∧ int.fp t (enocc q) = int.fp s (enocc q)"
      by (rule elim_order_ok_frame[OF ok fr]) (use dj in blast)
    then show ?thesis unfolding ecmp_ok_def using d hf fp dj by (auto simp: Int_commute)
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF ms_heap_init'_spec[OF v]])
    subgoal for r t using E[of t] nn by (simp add: elim_fn_nonnull_def)
    done
qed

subsection ‹‹ms_heap_clear› keeps the comparator fields›

lemma ms_heap_clear'_hfields:
  assumes hr: "heap_rep s h (HS, IX)"
  shows "ms_heap_clear' h d ∙ s ⦃λr t. hfields t h = hfields s h⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  show ?thesis
    unfolding ms_heap_clear'_def
    apply runs_to_vcg
    subgoal by (rule v)
    apply (rule runs_to_weaken[OF clr_loop[OF hr]])
    apply (elim exE conjE)
    subgoal premises p for r u j
    proof -
      obtain f where uf: "u = heap_w32_update f s" and ru: "hraw u h HS (clr HS IX (unat j))"
        using p(3) by (auto simp: clr_inv_def)
      have rh: "int.rep u (hh h) (wl HS)" using ru by (simp add: hraw_def)
      have dj: "ptr_span h ∩ int.blk u (hh h) = {}" using ru by (simp add: hraw_def)
      have hu: "hfields u h = hfields s h" by (simp add: uf hfields_def)
      show ?thesis
        unfolding p(1)
        apply simp
        apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_clear'_ded[OF rh dj] ms_vec_clear'_spec[OF rh, of d]]])
        using hu by (simp add: ded_eq_def hfields_def)
    qed
    done
qed

lemma ms_heap_clear'_espec:
  assumes hr: "heap_rep s h (HS, IX)" and cmp: "ecmp_ok s h n"
  shows "ms_heap_clear' h d ∙ s ⦃λr t. heap_rep t h ([], replicate (length IX) (-1)) ∧
           hfields t h = hfields s h ∧ ecmp_ok t h n ∧ ecmp_fp t h = ecmp_fp s h ∧
           lframe (heap_fp s h) s t ∧ heap_fp t h ⊆ heap_fp s h ∧
           (d ≠ 0 ⟶ (∀x∈int.blk s (hh h). ¬ fst (heap_typing t x)))⦄"
proof -
  have D: "ecmp_fp s h ∩ heap_fp s h = {}" using ecmp_okD[OF cmp] by simp
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_heap_clear'_spec[OF hr] ms_heap_clear'_hfields[OF hr]]]])
    subgoal for r t
    proof (elim conjE)
      assume a: "heap_rep t h ([], replicate (length IX) (-1))" "lframe (heap_fp s h) s t" "heap_fp t h ⊆ heap_fp s h"
        "d ≠ 0 ⟶ (∀x∈int.blk s (hh h). ¬ fst (heap_typing t x))" and hf: "hfields t h = hfields s h"
      have "ecmp_ok t h n ∧ ecmp_fp t h = ecmp_fp s h"
        by (rule ecmp_ok_frame_disj[OF cmp a(2) _ hf]) (use D a(3) in auto)
      then show ?thesis using a hf by simp
    qed
    done
qed

subsection ‹‹ms_heap_remove_min››

text ‹The output cell must lie outside the comparator's read footprint.›
lemma ms_heap_remove_min'_espec:
  assumes hr: "heap_rep s h (HS, IX)" and cmp: "ecmp_ok s h n" and n: "length IX ≤ n"
  assumes out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
      and od: "HS ≠ [] ⟹ ptr_span out ∩ ecmp_fp s h = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t.
     if HS = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = HS ! 0 ∧
          (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS - {#HS ! 0#} ∧ length IX' = length IX) ∧
          hfields t h = hfields s h ∧ heap_fp t h = heap_fp s h ∧ lframe (heap_fp s h ∪ ptr_span out) s t ∧
          ecmp_ok t h n ∧ ecmp_fp t h = ecmp_fp s h⦄"
proof (cases "HS = []")
  case True
  show ?thesis
    apply (rule runs_to_weaken[OF elim.ms_heap_remove_min'_spec_c[OF hr cmp n out]])
    using ‹HS = []› by simp_all
next
  case False
  have D: "ecmp_fp s h ∩ heap_fp s h = {}" using ecmp_okD[OF cmp] by simp
  have F: "ecmp_ok t h n ∧ ecmp_fp t h = ecmp_fp s h"
    if "hfields t h = hfields s h" "heap_fp t h = heap_fp s h" "lframe (heap_fp s h ∪ ptr_span out) s t" for t
    by (rule ecmp_ok_frame_disj[OF cmp that(3) _ that(1)]) (use D od[OF False] that(2) in auto)
  show ?thesis
    apply (rule runs_to_weaken[OF elim.ms_heap_remove_min'_spec_c[OF hr cmp n out]])
    subgoal by simp
    apply (simp only: if_not_P[OF ‹HS ≠ []›])
    apply (elim conjE)
    apply (frule F, assumption, assumption)
    apply (elim conjE)
    apply (intro conjI)
    apply (assumption | rule refl TrueI)+
    done
qed

subsection ‹User-facing names›

text ‹Operations that call the comparator (from the interpretation ‹elim›);
  ‹ms_heap_contains'_spec›, ‹ms_heap_get'_spec›, ‹ms_heap_release'_spec›
  and ‹ms_heap_clear'_spec› of the heap theories do not depend on the
  comparator and apply as they stand.›
lemmas ms_heap_insert'_espec = elim.ms_heap_insert'_spec_c
lemmas ms_heap_update'_espec = elim.ms_heap_update'_spec_c
lemmas ms_heap_increase'_espec = elim.ms_heap_increase'_spec_c
lemmas ms_heap_decrease'_espec = elim.ms_heap_decrease'_spec_c
lemmas heap_percolate_up'_espec = elim.heap_percolate_up'_spec_c
lemmas heap_percolate_down'_espec = elim.heap_percolate_down'_spec_c
lemmas ms_heap_insert'_other_heap_e = elim.ms_heap_insert'_other_heap_c
lemmas ms_heap_update'_other_heap_e = elim.ms_heap_update'_other_heap_c
lemmas ms_heap_remove_min'_other_heap_e = elim.ms_heap_remove_min'_other_heap_c

end
