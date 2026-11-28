(* Layer 0: literal and lifted-Boolean primitives of c/minisat_types.c
   (isabelle/INVARIANTS.md 1.2, 3.0.1), stated over the AutoCorres2
   abstraction of the core TU (Core_Abs.thy) and related to the C literal
   encoding of CNF.thy and to the lbool notions of Solver_State.thy. *)
theory Prims
  imports Vectors "../theories/Solver_State"
begin

unbundle bit_operations_syntax

section ‹Word arithmetic›

lemma sint_word_of_int_32:
  "- (2^31) ≤ k ⟹ k < 2^31 ⟹ sint (word_of_int k :: 32 signed word) = k"
  by (rule sint_of_int_eq) simp_all

lemma sint_word_of_int_32u:
  "- (2^31) ≤ k ⟹ k < 2^31 ⟹ sint (word_of_int k :: 32 word) = k"
  by (rule sint_of_int_eq) simp_all

lemma int_xor_1: "(k::int) XOR 1 = (if odd k then k - 1 else k + 1)"
  by (cases "odd k") (auto simp: xor_one_eq elim!: oddE evenE)

lemma sint_xor_gen: "sint ((x::'a::len word) XOR y) = sint x XOR sint y"
  by (rule bit_eqI) (auto simp: bit_simps)

lemma sint_xor_1: "sint ((x::32 signed word) XOR 1) = lit_neg (sint x)"
  by (simp add: lit_neg_def int_xor_1 sint_xor_gen)

section ‹Literals (‹MsLit›)›

text ‹A C literal ‹MsLit› is read as the integer ‹sint (x_C p)› of CNF.thy's
  encoding ‹2·var + sign›.›

abbreviation lit_of :: "MsLit_C ⇒ int" where
  "lit_of p ≡ sint (x_C p)"

text ‹‹ms_mk_lit›: the range check excludes signed overflow; the guards of the
  abstraction (‹2 * var + sign ≤ INT_MAX› etc.) are discharged by it.›
lemma ms_mk_lit'_spec:
  assumes sg: "sign ≤ 1"
  assumes out: "0 ≤ var ⟹ var ≤ (2147483647 - uint sign) div 2 ⟹ IS_VALID(MsLit_C) s out"
  shows "ms_mk_lit' var sign out ∙ s ⦃λr t.
     if 0 ≤ var ∧ var ≤ (2147483647 - uint sign) div 2
     then r = Result 1 ∧ t = heap_MsLit_C_update (λh. h(out := MsLit_C (word_of_int (mk_lit (nat var) (sign ≠ 0))))) s ∧
          lit_of (heap_MsLit_C t out) = mk_lit (nat var) (sign ≠ 0) ∧ lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s⦄"
proof -
  have u: "sign = 0 ∨ sign = 1" using sg by (simp add: word_le_1)
  have fr: "⋀v. lframe (ptr_span out) s (heap_MsLit_C_update (λh. h(out := v)) s)"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ out] by auto
  have w: "⋀b. 0 ≤ var ⟹ var ≤ 1073741823 ⟹ 2 * word_of_int var + (if b then 1 else 0) =
             (word_of_int (mk_lit (nat var) b) :: 32 signed word)"
    by (simp add: mk_lit_def)
  have l: "⋀b. 0 ≤ var ⟹ var ≤ 1073741823 ⟹ sint (word_of_int (mk_lit (nat var) b) :: 32 signed word) = mk_lit (nat var) b"
    by (rule sint_word_of_int_32) (auto simp: mk_lit_def)
  have sd: "(INT_MAX - uint sign) sdiv 2 = 1073741823" "(2147483647 - uint sign) div 2 = 1073741823"
    using u by (auto simp: INT_MAX_def sdiv_int_def)
  have uc: "UCAST(8 → 32 signed) sign = (if sign ≠ 0 then 1 else 0)" "uint sign ≤ 1"
    using u by auto
  show ?thesis
    unfolding ms_mk_lit'_def sd uc(1)
    apply runs_to_vcg
    apply (all ‹(simp only: INT_MAX_def; linarith)?›)
    using uc(2) w[of True] w[of False] l[of True] l[of False]
    apply (simp_all add: INT_MAX_def out fr[simplified])
    using uint_ge_0[of sign] by linarith
qed

text ‹The remaining literal functions are pure (no state, no guard except
  ‹ms_lit_var›).›

lemma ms_lit_neg'_spec: "lit_of (ms_lit_neg' p) = lit_neg (lit_of p)"
  by (simp add: ms_lit_neg'_def sint_xor_1)

lemma ms_lit_neg'_raw: "x_C (ms_lit_neg' p) = x_C p XOR 1"
  by (simp add: ms_lit_neg'_def)

lemma ms_lit_xor'_spec:
  "b ≤ 1 ⟹ lit_of (ms_lit_xor' p b) = (if b = 0 then lit_of p else lit_neg (lit_of p))"
  by (auto simp: ms_lit_xor'_def word_le_1 sint_xor_1)

lemma ms_lit_equal'_spec: "ms_lit_equal' p q = (if lit_of p = lit_of q then 1 else 0)"
  by (simp add: ms_lit_equal'_def word_sint.Rep_inject)

lemma ms_lit_less'_spec: "ms_lit_less' p q = (if lit_of p < lit_of q then 1 else 0)"
  by (simp add: ms_lit_less'_def)

lemma ms_lit_sign'_spec: "ms_lit_sign' p = (if lit_sign (lit_of p) then 1 else 0)"
  by (simp add: ms_lit_sign'_def lit_sign_def and_one_eq odd_iff_mod_2_eq_one)

text ‹‹ms_lit_var› shifts right; the abstraction guards the shift with
  ‹0 ≤ x› (INVARIANTS.md 3.0.1: every core call passes a non-negative literal).›
lemma ms_lit_var'_spec:
  assumes nn: "0 ≤ lit_of p" shows "ms_lit_var' p s = Some (int (lit_var (lit_of p)))"
proof -
  have "sint (x_C p >> 1) = sint (x_C p) >> 1"
    by (rule sint_shiftr_nonneg) (use nn in ‹simp_all add: word_sle_def›)
  also have "… = sint (x_C p) div 2"
    by (simp add: shiftr_def drop_bit_eq_div)
  finally show ?thesis using nn by (simp add: ms_lit_var'_def lit_var_def)
qed

lemma ms_lit_var'_fail: "¬ 0 ≤ lit_of p ⟹ ms_lit_var' p s = None"
  by (simp add: ms_lit_var'_def)

lemma ms_lit_to_int'_spec: "ms_lit_to_int' p = lit_of p"
  by (simp add: ms_lit_to_int'_def)

lemma ms_lit_from_int'_spec:
  "- 2147483648 ≤ k ⟹ k ≤ 2147483647 ⟹ lit_of (ms_lit_from_int' k) = k"
  by (simp add: ms_lit_from_int'_def sint_word_of_int_32)

section ‹Lifted Booleans (‹MsLbool›)›

text ‹‹lbv›: 0 is true, 1 is false, 2 and 3 are undef (INVARIANTS.md 1.2).›
definition lbv :: "8 word ⇒ bool option" where
  "lbv a = (if a = 0 then Some True else if a = 1 then Some False else None)"

text ‹Strong Kleene conjunction and disjunction.›
definition kand :: "bool option ⇒ bool option ⇒ bool option" where
  "kand x y = (if x = Some False ∨ y = Some False then Some False
               else if x = Some True ∧ y = Some True then Some True else None)"

definition kor :: "bool option ⇒ bool option ⇒ bool option" where
  "kor x y = (if x = Some True ∨ y = Some True then Some True
              else if x = Some False ∧ y = Some False then Some False else None)"

abbreviation lb_of :: "MsLbool_C ⇒ 8 word" where
  "lb_of a ≡ MsLbool_C.value_C a"

lemma ms_lbool_from_bool'_spec:
  "lb_of (ms_lbool_from_bool' b) = (if b ≠ 0 then 0 else 1) ∧ lbv (lb_of (ms_lbool_from_bool' b)) = Some (b ≠ 0)"
  by (simp add: ms_lbool_from_bool'_def lbv_def)

lemma word8_le3:
  assumes "(a::8 word) ≤ 3" shows "a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3"
proof -
  have "unat a ≤ 3" using assms by (simp add: word_le_nat_alt)
  then have "unat a = 0 ∨ unat a = 1 ∨ unat a = 2 ∨ unat a = 3" by auto
  then show ?thesis
    by (simp add: word_unat_eq_iff)
qed

lemma and2_int: "((k::int) AND 2 = 0) ⟷ ¬ bit k 1"
  using and_exp_eq_0_iff_not_bit[of k 1] by simp

lemma and2_word: "((w::'a::len word) AND 2 = 0) ⟷ ¬ bit w 1"
  using and_exp_eq_0_iff_not_bit[of w 1] by simp

lemma ms_lbool_equal'_spec:
  "ms_lbool_equal' a b = (if lbool_eq (lb_of a) (lb_of b) then 1 else 0)"
  by (auto simp: ms_lbool_equal'_def lbool_eq_def and.assoc[symmetric] and2_int and2_word
                  bit_and_iff bit_uint_iff or_eq_0_iff)

lemma ms_lbool_xor'_spec:
  "lb_of (ms_lbool_xor' a b) = lb_of a XOR ucast b"
  by (simp add: ms_lbool_xor'_def) (rule bit_eqI; auto simp: bit_simps)

text ‹The value of a literal under the assignment vector (‹ms_solver_value›:
  ‹ms_lbool_xor(assigns[var p], ms_lit_sign(p))›) is Solver_State's ‹lit_value›.›
lemma ms_lbool_xor'_lit_value:
  "lb_of (ms_lbool_xor' (MsLbool_C (word_of_int (A ! lit_var (lit_of p)))) (ms_lit_sign' p)) =
   lit_value A (lit_of p)"
  by (simp add: ms_lbool_xor'_spec ms_lit_sign'_spec lit_value_def)

text ‹‹ms_lbool_and›/‹ms_lbool_or› look up a 2-bit entry of a 32-bit table.
  The abstraction guards the shift amount ‹2a + 8b < 32›, which holds for
  ‹a, b ≤ 3›.›
definition lb_and_tbl :: "8 word ⇒ 8 word ⇒ 8 word" where
  "lb_and_tbl x y = UCAST(32 → 8) ((0xF7F755F4 >> unat (UCAST(8 → 32) x * 2 OR (UCAST(8 → 32) y << 3))) AND 3)"

definition lb_or_tbl :: "8 word ⇒ 8 word ⇒ 8 word" where
  "lb_or_tbl x y = UCAST(32 → 8) ((0xFCFCF400 >> unat (UCAST(8 → 32) x * 2 OR (UCAST(8 → 32) y << 3))) AND 3)"

lemma lb_tbl_guard:
  assumes "(x::8 word) ≤ 3" "(y::8 word) ≤ 3"
  shows "UCAST(8 → 32) x * 2 OR (UCAST(8 → 32) y << 3) < 0x20"
  using word8_le3[OF assms(1)] word8_le3[OF assms(2)] by (elim disjE; simp)

lemma lb_and_tbl_kleene:
  assumes "x ≤ 3" "y ≤ 3"
  shows "lb_and_tbl x y ≤ 3 ∧ lbv (lb_and_tbl x y) = kand (lbv x) (lbv y)"
  using word8_le3[OF assms(1)] word8_le3[OF assms(2)] by (elim disjE; simp add: lb_and_tbl_def lbv_def kand_def)

lemma lb_or_tbl_kleene:
  assumes "x ≤ 3" "y ≤ 3"
  shows "lb_or_tbl x y ≤ 3 ∧ lbv (lb_or_tbl x y) = kor (lbv x) (lbv y)"
  using word8_le3[OF assms(1)] word8_le3[OF assms(2)] by (elim disjE; simp add: lb_or_tbl_def lbv_def kor_def)

lemma ms_lbool_and'_spec:
  "lb_of a ≤ 3 ⟹ lb_of b ≤ 3 ⟹
   ms_lbool_and' a b s = Some (MsLbool_C (lb_and_tbl (lb_of a) (lb_of b))) ∧
   lb_and_tbl (lb_of a) (lb_of b) ≤ 3 ∧
   lbv (lb_and_tbl (lb_of a) (lb_of b)) = kand (lbv (lb_of a)) (lbv (lb_of b))"
  using lb_tbl_guard[of "lb_of a" "lb_of b"] lb_and_tbl_kleene[of "lb_of a" "lb_of b"]
  by (simp add: ms_lbool_and'_def lb_and_tbl_def)

lemma ms_lbool_or'_spec:
  "lb_of a ≤ 3 ⟹ lb_of b ≤ 3 ⟹
   ms_lbool_or' a b s = Some (MsLbool_C (lb_or_tbl (lb_of a) (lb_of b))) ∧
   lb_or_tbl (lb_of a) (lb_of b) ≤ 3 ∧
   lbv (lb_or_tbl (lb_of a) (lb_of b)) = kor (lbv (lb_of a)) (lbv (lb_of b))"
  using lb_tbl_guard[of "lb_of a" "lb_of b"] lb_or_tbl_kleene[of "lb_of a" "lb_of b"]
  by (simp add: ms_lbool_or'_def lb_or_tbl_def)

end
