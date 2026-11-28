(* Pure model of the simplifier's model-extension stack (c/minisat_simp.c,
   simp_record_literal, simp_record_clause, ms_simp_extend_model, ms_simp_merge;
   source simp/SimpSolver.cc mkElimClause, extendModel, merge).
   isabelle/SIMP_PLAN.md, "Pure layer".

   elimclauses is modelled as the 32 word list of its words, independent of
   the container that stores them. The functions below follow the C code
   word for word: ext_cur is the loop of ms_simp_extend_model with its cursor,
   rec_clause/rec_unit are the words pushed by the two record functions,
   merge is ms_simp_merge. The C-level specs (WP5, Simp_Extend, Simp_Elim)
   refine them; nothing here is assumed about the C code.

   The model vector holds the C values 0 (true), 1 (false), 2 (undef); the
   induced total assignment is asg M (undef reads as false).

   This theory imports no AutoCorres theory. *)
theory Simp_Model
  imports "MiniSat_AC2.Solver_State"
begin

unbundle bit_operations_syntax

section ‹The words written by the record functions›

text ‹‹simp_record_literal› (C lines 597-604): the literal word, then the
  length 1.›
definition rec_unit :: "lit ⇒ 32 word list" where
  "rec_unit l = [word_of_int l, 1]"

text ‹The pivot index of ‹simp_record_clause›: the last position whose
  variable is the pivot variable (the loop overwrites ‹pivot›).›
definition piv_idx :: "var ⇒ lit list ⇒ nat" where
  "piv_idx v C = (case filter (λi. lit_var (C ! i) = v) [0..<length C] of
                    [] ⇒ 0 | is ⇒ last is)"

text ‹‹simp_record_clause› (C lines 607-625): push the literal words, swap
  the pivot word with the first word (‹words[pivot] = words[first];
  words[first] = temp›), push the length.›
definition rec_clause :: "var ⇒ lit list ⇒ 32 word list" where
  "rec_clause v C =
     (let W = map word_of_int C; i = piv_idx v C in W[i := W ! 0, 0 := W ! i] @ [of_nat (length C)])"

text ‹The same record as a literal list (pivot literal first) and its
  encoding.›
definition rec_lits :: "var ⇒ lit list ⇒ lit list" where
  "rec_lits v C = (let i = piv_idx v C in C[i := C ! 0, 0 := C ! i])"

definition enc_rec :: "lit list ⇒ 32 word list" where
  "enc_rec R = map word_of_int R @ [of_nat (length R)]"

lemma rec_unit_enc: "rec_unit l = enc_rec [l]"
  by (simp add: rec_unit_def enc_rec_def)

lemma piv_idx_lt: "C ≠ [] ⟹ piv_idx v C < length C"
proof -
  assume "C ≠ []"
  moreover have "last is < length C" if "filter (λi. lit_var (C ! i) = v) [0..<length C] = is" "is ≠ []" for "is"
  proof -
    have "last is ∈ set (filter (λi. lit_var (C ! i) = v) [0..<length C])"
      using last_in_set[OF that(2)] that(1) by simp
    then show ?thesis by simp
  qed
  ultimately show ?thesis
    by (auto simp: piv_idx_def split: list.split)
qed

lemma piv_idx_var:
  assumes "∃i<length C. lit_var (C ! i) = v"
  shows "lit_var (C ! piv_idx v C) = v"
proof -
  let ?is = "filter (λi. lit_var (C ! i) = v) [0..<length C]"
  have ne: "?is ≠ []" using assms by (auto simp: filter_empty_conv)
  have "last ?is ∈ set ?is" using last_in_set[OF ne] .
  then have "lit_var (C ! last ?is) = v" by simp
  moreover have "piv_idx v C = last ?is" using ne by (simp add: piv_idx_def split: list.split)
  ultimately show ?thesis by simp
qed

lemma rec_clause_enc: "rec_clause v C = enc_rec (rec_lits v C)"
proof (cases "C = []")
  case True then show ?thesis by (simp add: rec_clause_def rec_lits_def enc_rec_def)
next
  case False
  have i: "piv_idx v C < length C" using piv_idx_lt[OF False] .
  have "map word_of_int (C[piv_idx v C := C ! 0, 0 := C ! piv_idx v C]) =
        (map word_of_int C)[piv_idx v C := map word_of_int C ! 0, 0 := map word_of_int C ! piv_idx v C]"
    using i False by (simp add: map_update)
  then show ?thesis unfolding rec_clause_def rec_lits_def enc_rec_def Let_def
    by (simp only: length_list_update) (rule arg_cong[where f = "λx. x @ _"], rule sym)
qed

section ‹‹ms_simp_extend_model› (C lines 732-758)›

text ‹The test of line 748 on a literal word: ‹(uint8_t)model[w/2] XOR (w AND 1)›
  equals ‹MS_FALSE› (1) under ‹ms_lbool_equal›.›
definition lfalse :: "int list ⇒ 32 word ⇒ bool" where
  "lfalse M w ⟷
     lbool_eq (word_of_int (M ! unat (w div 2)) XOR (if w AND 1 ≠ 0 then 1 else 0)) 1"

text ‹The loop with its cursor ‹c›. The record ending at ‹c› has length
  ‹n = W[c-1]› and starts at ‹s = c-1-n›; its non-pivot words
  ‹W[s+1..c-2]› are scanned (the C scans them downwards and stops at the
  first non-false one; only the conjunction matters); if all are false the
  pivot variable ‹W[s]/2› gets ‹W[s] AND 1›. A malformed length makes the
  C fail; the pure function stops there (excluded by ‹ewf›).›
function ext_cur :: "32 word list ⇒ nat ⇒ int list ⇒ int list" where
  "ext_cur W c M =
     (if c = 0 then M else
      if unat (W ! (c - 1)) = 0 ∨ c - 1 < unat (W ! (c - 1)) then M else
      ext_cur W (c - 1 - unat (W ! (c - 1)))
        (if ∀i∈{c - unat (W ! (c - 1))..<c - 1}. lfalse M (W ! i)
         then M[unat (W ! (c - 1 - unat (W ! (c - 1))) div 2) :=
                  uint (W ! (c - 1 - unat (W ! (c - 1))) AND 1)]
         else M))"
  by pat_completeness auto
termination by (relation "measure (λ(W, c, M). c)") auto

declare ext_cur.simps [simp del]

definition ext :: "32 word list ⇒ int list ⇒ int list" where
  "ext W M = ext_cur W (length W) M"

text ‹One record at the literal level.›
definition mfalse :: "int list ⇒ lit ⇒ bool" where
  "mfalse M l ⟷ lbool_eq (lit_value M l) 1"

definition ext_rec :: "lit list ⇒ int list ⇒ int list" where
  "ext_rec R M =
     (if ∀l∈set (tl R). mfalse M l
      then M[lit_var (hd R) := (if lit_sign (hd R) then 1 else 0)] else M)"

subsection ‹Literal words›

text ‹Record words are literals in ‹[0, 2^31)› (‹literal > INT_MAX› fails
  in the C).›
definition wlit :: "lit ⇒ bool" where
  "wlit l ⟷ 0 ≤ l ∧ l ≤ 2147483647"

lemma unat_wlit: "wlit l ⟹ unat (word_of_int l :: 32 word) = nat l"
  by (simp add: wlit_def unat_eq_nat_uint uint_word_of_int_eq take_bit_int_eq_self)

lemma odd_wlit: "wlit l ⟹ odd (word_of_int l :: 32 word) ⟷ odd l"
  using even_of_int_iff by auto

lemma wlit_var: "wlit l ⟹ unat (word_of_int l div 2 :: 32 word) = lit_var l"
  by (simp add: unat_div unat_wlit lit_var_def nat_div_distrib wlit_def)

lemma wlit_and1: "wlit l ⟹ (word_of_int l AND 1 :: 32 word) ≠ 0 ⟷ lit_sign l"
  by (simp add: and_one_eq mod_2_eq_odd odd_wlit lit_sign_def)

lemma wlit_uint_and1: "wlit l ⟹ uint (word_of_int l AND 1 :: 32 word) = (if lit_sign l then 1 else 0)"
  by (simp add: and_one_eq mod_2_eq_odd odd_wlit lit_sign_def)

lemma lfalse_wlit: "wlit l ⟹ lfalse M (word_of_int l) ⟷ mfalse M l"
  by (simp add: lfalse_def mfalse_def lit_value_def wlit_var wlit_and1)

subsection ‹Well-formed records and stacks›

text ‹A record: non-empty, its length fits the length word, every literal
  is a literal word of a variable below the model size ‹n›.›
definition rwf :: "nat ⇒ lit list ⇒ bool" where
  "rwf n R ⟷ R ≠ [] ∧ length R < 2 ^ 32 ∧ (∀l∈set R. wlit l ∧ lit_var l < n)"

text ‹A well-formed stack is a concatenation of well-formed records
  (pushed in this order).›
definition ewf_recs :: "nat ⇒ 32 word list ⇒ lit list list ⇒ bool" where
  "ewf_recs n E Rs ⟷ E = concat (map enc_rec Rs) ∧ (∀R∈set Rs. rwf n R)"

definition ewf :: "nat ⇒ 32 word list ⇒ bool" where
  "ewf n E ⟷ (∃Rs. ewf_recs n E Rs)"

lemma ext_cur_prefix: "c ≤ length W ⟹ ext_cur (W @ X) c M = ext_cur W c M"
proof (induction W c M rule: ext_cur.induct)
  case (1 W c M)
  have nth: "i < c ⟹ (W @ X) ! i = W ! i" for i using "1.prems" by (simp add: nth_append)
  show ?case
  proof (cases "c = 0")
    case True then show ?thesis by (simp add: ext_cur.simps)
  next
    case False
    then have e: "(W @ X) ! (c - 1) = W ! (c - 1)" by (simp add: nth)
    have e2: "(W @ X) ! (c - 1 - unat (W ! (c - 1))) = W ! (c - 1 - unat (W ! (c - 1)))"
      using False by (simp add: nth)
    have b: "(∀i∈{c - unat (W ! (c - 1))..<c - 1}. lfalse M ((W @ X) ! i)) ⟷
             (∀i∈{c - unat (W ! (c - 1))..<c - 1}. lfalse M (W ! i))"
      by (rule ball_cong) (auto simp: nth)
    show ?thesis
    proof (cases "unat (W ! (c - 1)) = 0 ∨ c - 1 < unat (W ! (c - 1))")
      case True
      have t: "(unat (W ! (c - 1)) = 0 ∨ c - 1 < unat (W ! (c - 1))) = True" "(c = 0) = False"
        using True False by simp_all
      show ?thesis by (subst (1 2) ext_cur.simps) (simp only: e t if_True if_False)
    next
      case P: False
      have "c - 1 - unat (W ! (c - 1)) ≤ length W" using "1.prems" by simp
      note ih = "1.IH"[OF False P this]
      have c0: "(c = 0) = False" and p0: "(unat (W ! (c - 1)) = 0 ∨ c - 1 < unat (W ! (c - 1))) = False"
        using False P by simp_all
      show ?thesis
        by (subst (1 2) ext_cur.simps) (simp only: e e2 b ih c0 p0 if_False)
    qed
  qed
qed

lemma ball_tl_nth:
  "(∀i∈{a + 1..<a + length R}. P (R ! (i - a))) ⟷ (∀l∈set (tl R). P l)"
proof
  assume H: "∀i∈{a + 1..<a + length R}. P (R ! (i - a))"
  show "∀l∈set (tl R). P l"
  proof
    fix l assume "l ∈ set (tl R)"
    then obtain j where j: "j < length (tl R)" "l = tl R ! j" by (auto simp: in_set_conv_nth)
    then have "a + Suc j ∈ {a + 1..<a + length R}" by auto
    with H have "P (R ! (a + Suc j - a))" by blast
    with j show "P l" by (simp add: nth_tl)
  qed
next
  assume H: "∀l∈set (tl R). P l"
  show "∀i∈{a + 1..<a + length R}. P (R ! (i - a))"
  proof
    fix i assume i: "i ∈ {a + 1..<a + length R}"
    then have "tl R ! (i - a - 1) ∈ set (tl R)" by (auto intro!: nth_mem)
    moreover have "tl R ! (i - a - 1) = R ! (i - a)"
    proof -
      have "Suc (i - a - 1) = i - a" "i - a - 1 < length (tl R)" using i by auto
      then show ?thesis by (metis nth_tl)
    qed
    ultimately show "P (R ! (i - a))" using H by simp
  qed
qed

lemma ext_cur_snoc_rec:
  assumes r: "rwf n R"
  shows "ext_cur (W @ enc_rec R) (length W + length R + 1) M = ext_cur W (length W) (ext_rec R M)"
proof -
  let ?W = "W @ enc_rec R" and ?c = "length W + length R + 1"
  have ne: "R ≠ []" and len: "length R < 2 ^ 32" and lits: "∀l∈set R. wlit l ∧ lit_var l < n"
    using r by (auto simp: rwf_def)
  have last: "?W ! (?c - 1) = of_nat (length R)"
    by (simp add: enc_rec_def nth_append)
  have un: "unat (of_nat (length R) :: 32 word) = length R"
    using len by (simp add: unat_of_nat)
  have first: "?W ! length W = word_of_int (hd R)"
    using ne by (simp add: enc_rec_def nth_append hd_conv_nth)
  have hw: "wlit (hd R)" using lits ne by simp
  have mid: "?W ! i = word_of_int (R ! (i - length W))"
    if "i ∈ {length W + 1..<length W + length R}" for i
  proof -
    have "i - length W < length R" "¬ i < length W" using that by auto
    then show ?thesis by (simp add: enc_rec_def nth_append)
  qed
  have "set (tl R) ⊆ set R" by (cases R) auto
  then have tlw: "∀l∈set (tl R). wlit l" using lits by auto
  have cond: "(∀i∈{?c - length R..<?c - 1}. lfalse M (?W ! i)) ⟷ (∀l∈set (tl R). mfalse M l)"
  proof -
    have "(∀i∈{?c - length R..<?c - 1}. lfalse M (?W ! i)) ⟷
          (∀i∈{length W + 1..<length W + length R}. lfalse M (word_of_int (R ! (i - length W))))"
      using mid by (auto simp del: atLeastLessThan_iff)
    also have "… ⟷ (∀l∈set (tl R). lfalse M (word_of_int l))"
      by (rule ball_tl_nth)
    also have "… ⟷ (∀l∈set (tl R). mfalse M l)"
      using tlw lfalse_wlit by auto
    finally show ?thesis .
  qed
  have upd: "M[unat (word_of_int (hd R) div 2 :: 32 word) := uint (word_of_int (hd R) AND 1 :: 32 word)] =
             M[lit_var (hd R) := (if lit_sign (hd R) then 1 else 0)]"
    using hw by (simp add: wlit_var wlit_uint_and1)
  have nz: "(length W + length R + 1 = 0) = False" by simp
  have bad: "(length R = 0 ∨ length W + length R + 1 - 1 < length R) = False" using ne by simp
  have s: "length W + length R + 1 - 1 - length R = length W" by simp
  have "ext_cur ?W ?c M = ext_cur ?W (length W) (ext_rec R M)"
    by (subst ext_cur.simps) (simp only: last un nz bad s cond first upd if_False ext_rec_def)
  also have "… = ext_cur W (length W) (ext_rec R M)"
    by (rule ext_cur_prefix) simp
  finally show ?thesis .
qed

lemma ext_Nil [simp]: "ext [] M = M"
  by (simp add: ext_def ext_cur.simps)

lemma ext_append_recs:
  "∀R∈set Rs. rwf n R ⟹ ext (W @ concat (map enc_rec Rs)) M = ext W (foldr ext_rec Rs M)"
proof (induction Rs arbitrary: M rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc R Rs)
  have r: "rwf n R" using snoc.prems by simp
  have "ext (W @ concat (map enc_rec (Rs @ [R]))) M =
        ext_cur ((W @ concat (map enc_rec Rs)) @ enc_rec R)
                (length (W @ concat (map enc_rec Rs)) + length R + 1) M"
    by (simp add: ext_def enc_rec_def add.assoc)
  also have "… = ext (W @ concat (map enc_rec Rs)) (ext_rec R M)"
    by (simp only: ext_cur_snoc_rec[OF r] ext_def)
  also have "… = ext W (foldr ext_rec (Rs @ [R]) M)"
    using snoc by simp
  finally show ?case .
qed

theorem ext_recs: "ewf_recs n E Rs ⟹ ext E M = foldr ext_rec Rs M"
  using ext_append_recs[of Rs n "[]" M] by (simp add: ewf_recs_def)

lemma ewf_recs_append:
  "ewf_recs n E Rs ⟹ ewf_recs n E' Rs' ⟹ ewf_recs n (E @ E') (Rs @ Rs')"
  by (auto simp: ewf_recs_def)

lemma ewf_append: "ewf n E ⟹ ewf n E' ⟹ ewf n (E @ E')"
  unfolding ewf_def using ewf_recs_append by blast

text ‹Composition, respecting the scan direction: the records pushed later
  (‹R›) are applied first.›
theorem ext_append: "ewf n E ⟹ ewf n R ⟹ ext (E @ R) M = ext E (ext R M)"
proof -
  assume "ewf n E" "ewf n R"
  then obtain Es Rs where e: "ewf_recs n E Es" and r: "ewf_recs n R Rs" by (auto simp: ewf_def)
  have "ext (E @ R) M = foldr ext_rec (Es @ Rs) M" using ext_recs[OF ewf_recs_append[OF e r]] .
  also have "… = ext E (ext R M)" by (simp add: ext_recs[OF e] ext_recs[OF r])
  finally show ?thesis .
qed

section ‹What ‹ext› changes›

text ‹The total assignment induced by a model vector (value 0 is true;
  undef and out-of-range read as false).›
definition asg :: "int list ⇒ assignment" where
  "asg M v ⟷ v < length M ∧ M ! v = 0"

definition rpiv :: "lit list list ⇒ var set" where
  "rpiv Rs = (λR. lit_var (hd R)) ` set Rs"

lemma length_ext_rec [simp]: "length (ext_rec R M) = length M"
  by (simp add: ext_rec_def)

lemma ext_rec_other: "u ≠ lit_var (hd R) ⟹ ext_rec R M ! u = M ! u"
  by (simp add: ext_rec_def)

lemma length_foldr_ext_rec [simp]: "length (foldr ext_rec Rs M) = length M"
  by (induction Rs) simp_all

lemma foldr_ext_rec_other: "u ∉ rpiv Rs ⟹ foldr ext_rec Rs M ! u = M ! u"
  by (induction Rs) (simp_all add: rpiv_def ext_rec_other)

theorem length_ext: "ewf_recs n E Rs ⟹ length (ext E M) = length M"
  by (simp add: ext_recs)

text ‹Only pivot variables change.›
theorem ext_other: "ewf_recs n E Rs ⟹ u ∉ rpiv Rs ⟹ ext E M ! u = M ! u"
  by (simp add: ext_recs foldr_ext_rec_other)

lemma ext_rec_01: "M ! u ∈ {0, 1} ⟹ ext_rec R M ! u ∈ {0, 1}"
  unfolding ext_rec_def
  by (cases "lit_var (hd R) = u"; cases "u < length M") (auto simp: nth_list_update_neq list_update_beyond)

lemma ext_rec_unit: "lit_var x < length M ⟹ ext_rec [x] M ! lit_var x ∈ {0, 1}"
  by (simp add: ext_rec_def)

text ‹Totality on pivots that have a unit record.›
theorem ext_total_unit:
  assumes "ewf_recs n E Rs" "[x] ∈ set Rs" "lit_var x < length M"
  shows "ext E M ! lit_var x ∈ {0, 1}"
proof -
  have "foldr ext_rec Rs M ! lit_var x ∈ {0, 1}" using assms(2)
  proof (induction Rs)
    case (Cons R Rs)
    show ?case
    proof (cases "R = [x]")
      case True
      then show ?thesis using assms(3) ext_rec_unit[of x "foldr ext_rec Rs M"] by simp
    next
      case False
      then have "foldr ext_rec Rs M ! lit_var x ∈ {0, 1}" using Cons by simp
      then show ?thesis using ext_rec_01[of "foldr ext_rec Rs M" "lit_var x" R] by simp
    qed
  qed simp
  then show ?thesis by (simp add: ext_recs[OF assms(1)])
qed

lemma asg_upd_other: "u ≠ v ⟹ asg (M[v := b]) u = asg M u"
  by (simp add: asg_def)

lemma lit_true_upd_other: "lit_var l ≠ v ⟹ lit_true (asg (M[v := b])) l ⟷ lit_true (asg M) l"
  by (simp add: lit_true_def asg_upd_other)

lemma lit_true_upd_same:
  "lit_var l = v ⟹ v < length M ⟹ lit_true (asg (M[v := (if lit_sign l then 1 else 0)])) l"
  by (simp add: lit_true_def asg_def)

lemma mfalse_iff:
  assumes "lit_var l < length M" "M ! lit_var l ∈ {0, 1}"
  shows "mfalse M l ⟷ ¬ lit_true (asg M) l"
  using assms by (auto simp: mfalse_def lit_value_def lbool_eq_def lit_true_def asg_def)

lemma wlit_neg: "wlit l ⟹ wlit (lit_neg l)"
  by (auto simp: wlit_def lit_neg_def) presburger

section ‹The record of a clause›

lemma distinct_var_eq:
  "distinct (map lit_var C) ⟹ x ∈ set C ⟹ y ∈ set C ⟹ lit_var x = lit_var y ⟹ x = y"
  by (metis distinct_map inj_onD)

lemma rec_lits_props:
  assumes p: "p ∈ set C" and d: "distinct (map lit_var C)"
  shows "hd (rec_lits (lit_var p) C) = p" "set (tl (rec_lits (lit_var p) C)) = set C - {p}"
        "set (rec_lits (lit_var p) C) = set C" "length (rec_lits (lit_var p) C) = length C"
proof -
  let ?v = "lit_var p"
  let ?i = "piv_idx ?v C"
  have ne: "C ≠ []" using p by auto
  have i: "?i < length C" using piv_idx_lt[OF ne] .
  have "∃i<length C. lit_var (C ! i) = ?v" using p by (auto simp: in_set_conv_nth)
  then have "lit_var (C ! ?i) = ?v" by (rule piv_idx_var)
  then have ci: "C ! ?i = p" using distinct_var_eq[OF d nth_mem[OF i] p] by simp
  have r: "rec_lits ?v C = C[?i := C ! 0, 0 := C ! ?i]" by (simp add: rec_lits_def Let_def)
  have dC: "distinct C" using d by (simp add: distinct_map)
  have i0: "0 < length C" using ne by simp
  have dR: "distinct (rec_lits ?v C)" unfolding r using distinct_swap[OF i i0] dC by simp
  show sR: "set (rec_lits ?v C) = set C" unfolding r using set_swap[OF i i0] by simp
  show "length (rec_lits ?v C) = length C" unfolding r by simp
  have hd: "hd (rec_lits ?v C) = p"
    using ne i ci by (simp add: r hd_conv_nth nth_list_update)
  then show "hd (rec_lits ?v C) = p" .
  have neR: "rec_lits ?v C ≠ []" using sR ne by auto
  have "rec_lits ?v C = p # tl (rec_lits ?v C)" using hd neR by (metis list.collapse)
  with dR sR show "set (tl (rec_lits ?v C)) = set C - {p}"
    by (metis Diff_insert_absorb distinct.simps(2) list.simps(15))
qed

section ‹Correctness of the elimination records›

text ‹The central lemma. Variable ‹v› is eliminated; ‹S› are the clauses
  recorded (each contains the pivot literal ‹p›), ‹Q› the clauses of the
  other side (each contains ‹lit_neg p›). ‹ms_simp_eliminate_var› pushes
  the records of ‹S› (lines 667-668), then the default unit ‹lit_neg p›
  (line 669). If ‹M› is defined (0/1) on all other variables of these clauses
  and satisfies every resolvent on ‹p›, then the default unit followed by
  the reverse scan of the records changes only ‹v›, to a defined value, and
  every clause of ‹S› and ‹Q› holds afterwards.›
theorem ext_elim_sat:
  assumes v: "lit_var p = v" "v < length M" "wlit p"
    and S: "∀C∈set S. p ∈ set C ∧ distinct (map lit_var C) ∧ rwf (length M) C"
    and Q: "∀D∈set Q. lit_neg p ∈ set D ∧ distinct (map lit_var D)"
    and def: "∀C∈set S ∪ set Q. ∀l∈set C. lit_var l ≠ v ⟶ lit_var l < length M ∧ M ! lit_var l ∈ {0, 1}"
    and res: "∀C∈set S. ∀D∈set Q. clause_true (asg M) (resolve p C D)"
  shows "∃b∈{0, 1}. ext (concat (map (rec_clause v) S) @ rec_unit (lit_neg p)) M = M[v := b] ∧
           (∀C∈set S ∪ set Q. clause_true (asg (M[v := b])) C)"
proof -
  let ?Rs = "map (rec_lits v) S @ [[lit_neg p]]"
  define sp where "sp = (if lit_sign p then 1 else 0 :: int)"
  define b0 where "b0 = (if lit_sign (lit_neg p) then 1 else 0 :: int)"
  have sp01: "sp ∈ {0, 1}" and b01: "b0 ∈ {0, 1}" by (simp_all add: sp_def b0_def)
  have rl: "C ∈ set S ⟹ hd (rec_lits v C) = p ∧ set (tl (rec_lits v C)) = set C - {p} ∧
              set (rec_lits v C) = set C ∧ length (rec_lits v C) = length C" for C
    using S rec_lits_props[of p C] v(1) by auto
  have rwfR: "∀R∈set ?Rs. rwf (length M) R"
  proof
    fix R assume "R ∈ set ?Rs"
    then consider (c) C where "C ∈ set S" "R = rec_lits v C" | (u) "R = [lit_neg p]" by auto
    then show "rwf (length M) R"
    proof cases
      case c
      then have "rwf (length M) C" using S by simp
      then show ?thesis using rl[OF c(1)] c(2) by (auto simp: rwf_def)
    next
      case u
      then show ?thesis using v wlit_neg[OF v(3)] by (simp add: rwf_def)
    qed
  qed
  have enc: "concat (map (rec_clause v) S) @ rec_unit (lit_neg p) = concat (map enc_rec ?Rs)"
  proof -
    have "rec_clause v = (λC. enc_rec (rec_lits v C))" by (simp add: fun_eq_iff rec_clause_enc)
    then show ?thesis by (simp add: rec_unit_enc comp_def)
  qed
  have e: "ewf_recs (length M) (concat (map (rec_clause v) S) @ rec_unit (lit_neg p)) ?Rs"
    using enc rwfR by (simp add: ewf_recs_def)
  have u0: "ext_rec [lit_neg p] M = M[v := b0]" using v(1) by (simp add: ext_rec_def b0_def)
  have ext_eq: "ext (concat (map (rec_clause v) S) @ rec_unit (lit_neg p)) M =
                foldr ext_rec (map (rec_lits v) S) (M[v := b0])"
    using ext_recs[OF e] u0 by simp
  have neg_true: "lit_true (asg (M[v := b0])) (lit_neg p)"
    using lit_true_upd_same[of "lit_neg p" v M] v unfolding b0_def by simp
  have p_true: "lit_true (asg (M[v := sp])) p" using lit_true_upd_same[of p v M] v unfolding sp_def by simp
  have other_var: "C ∈ set S ∪ set Q ⟹ l ∈ set C ⟹ l ≠ p ⟹ l ≠ lit_neg p ⟹ lit_var l ≠ v" for C l
  proof
    assume C: "C ∈ set S ∪ set Q" "l ∈ set C" "l ≠ p" "l ≠ lit_neg p" "lit_var l = v"
    show False
    proof (cases "C ∈ set S")
      case True then show False using S C distinct_var_eq[of C l p] v(1) by auto
    next
      case False then show False using Q C distinct_var_eq[of C l "lit_neg p"] v(1) by auto
    qed
  qed
  have claim: "set T ⊆ set S ⟹ ∃b∈{0, 1}. foldr ext_rec (map (rec_lits v) T) (M[v := b0]) = M[v := b] ∧
                 (∀C∈set T. clause_true (asg (M[v := b])) C) ∧ (∀D∈set Q. clause_true (asg (M[v := b])) D)" for T
  proof (induction T)
    case Nil
    have "∀D∈set Q. clause_true (asg (M[v := b0])) D"
      using Q neg_true unfolding clause_true_def by blast
    then show ?case using b01 by (intro bexI[of _ b0]) auto
  next
    case (Cons C T)
    then have C: "C ∈ set S" and T: "set T ⊆ set S" by auto
    from Cons.IH[OF T] obtain b where b: "b ∈ {0, 1}"
      and eq: "foldr ext_rec (map (rec_lits v) T) (M[v := b0]) = M[v := b]"
      and sT: "∀C∈set T. clause_true (asg (M[v := b])) C"
      and sO: "∀D∈set Q. clause_true (asg (M[v := b])) D" by blast
    have hdR: "hd (rec_lits v C) = p" and tlR: "set (tl (rec_lits v C)) = set C - {p}" using rl[OF C] by auto
    have pC: "p ∈ set C" using S C by simp
    have vl: "l ∈ set C - {p} ⟹ lit_var l ≠ v" for l
      using S C distinct_var_eq[of C l p] v(1) by auto
    have mf: "l ∈ set C - {p} ⟹ mfalse (M[v := b]) l ⟷ ¬ lit_true (asg M) l" for l
    proof -
      assume l: "l ∈ set C - {p}"
      have "lit_var l < length M ∧ M ! lit_var l ∈ {0, 1}" using def C l vl[OF l] by auto
      then have "mfalse (M[v := b]) l ⟷ ¬ lit_true (asg (M[v := b])) l"
        using vl[OF l] by (intro mfalse_iff) simp_all
      then show ?thesis using lit_true_upd_other[OF vl[OF l]] by simp
    qed
    have step: "ext_rec (rec_lits v C) (M[v := b]) =
                (if ∀l∈set C - {p}. mfalse (M[v := b]) l then M[v := sp] else M[v := b])"
      using hdR tlR v(1) unfolding sp_def by (simp add: ext_rec_def)
    show ?case
    proof (cases "∀l∈set C - {p}. ¬ lit_true (asg M) l")
      case allf: True
      have r: "ext_rec (rec_lits v C) (M[v := b]) = M[v := sp]" using step allf mf by simp
      have sC: "∀C'∈set (C # T). clause_true (asg (M[v := sp])) C'"
        using pC p_true T S by (auto simp: clause_true_def)
      have "clause_true (asg (M[v := sp])) D" if D: "D ∈ set Q" for D
      proof -
        obtain x where x: "x ∈ set (resolve p C D)" "lit_true (asg M) x"
          using res C D by (auto simp: clause_true_def)
        have "x ∈ set D" "x ≠ lit_neg p" using x allf by (auto simp: resolve_def)
        moreover have "x ≠ p"
        proof
          assume "x = p"
          then have "lit_var (lit_neg p) = lit_var x" by simp
          with ‹x ∈ set D› Q D have "x = lit_neg p" using distinct_var_eq[of D x "lit_neg p"] by auto
          with ‹x ≠ lit_neg p› show False by simp
        qed
        ultimately have "lit_var x ≠ v" using other_var[of D x] D by auto
        then show ?thesis
          unfolding clause_true_def using lit_true_upd_other[of x v M sp] x(2) ‹x ∈ set D› by blast
      qed
      then show ?thesis using r sC eq sp01 by (intro bexI[of _ sp]) auto
    next
      case False
      then obtain l where l: "l ∈ set C - {p}" "lit_true (asg M) l" by auto
      have r: "ext_rec (rec_lits v C) (M[v := b]) = M[v := b]" using step mf l by auto
      have "clause_true (asg (M[v := b])) C"
        using l lit_true_upd_other[OF vl[OF l(1)]] by (auto simp: clause_true_def)
      then show ?thesis using r eq sT sO b by (intro bexI[of _ b]) auto
    qed
  qed
  from claim[of S] obtain b where "b ∈ {0, 1}"
    "foldr ext_rec (map (rec_lits v) S) (M[v := b0]) = M[v := b]"
    "∀C∈set S. clause_true (asg (M[v := b])) C" "∀D∈set Q. clause_true (asg (M[v := b])) D"
    by blast
  then show ?thesis using ext_eq by (intro bexI[of _ b]) auto
qed

section ‹‹ms_simp_merge› (C lines 534-564)›

text ‹The inner scan of line 547: the first literal of ‹large› on the
  variable of ‹l› decides: its complement means tautology (‹None›),
  otherwise a duplicate (‹Some True›); no such literal: ‹Some False›.›
fun mscan :: "lit ⇒ lit list ⇒ bool option" where
  "mscan l [] = Some False"
| "mscan l (x # xs) =
     (if lit_var x = lit_var l then (if x = lit_neg l then None else Some True) else mscan l xs)"

text ‹The loop of lines 542-556 over ‹small›, with the result prefix ‹acc›.›
fun mfold :: "var ⇒ lit list ⇒ lit list ⇒ lit list ⇒ lit list option" where
  "mfold v lg acc [] = Some acc"
| "mfold v lg acc (l # ls) =
     (if lit_var l = v then mfold v lg acc ls else
      (case mscan l lg of None ⇒ None
       | Some True ⇒ mfold v lg acc ls
       | Some False ⇒ mfold v lg (acc @ [l]) ls))"

definition mlarge :: "lit list ⇒ lit list ⇒ lit list" where
  "mlarge ps qs = (if length ps < length qs then qs else ps)"

definition msmall :: "lit list ⇒ lit list ⇒ lit list" where
  "msmall ps qs = (if length ps < length qs then ps else qs)"

text ‹‹None›: ‹*out = false› (tautology); ‹Some r›: ‹*out = true›
  and ‹result = r› (lines 557-561 append the non-pivot literals of
  ‹large›).›
definition merge :: "var ⇒ lit list ⇒ lit list ⇒ lit list option" where
  "merge v ps qs =
     (case mfold v (mlarge ps qs) [] (msmall ps qs) of None ⇒ None
      | Some r ⇒ Some (r @ filter (λl. lit_var l ≠ v) (mlarge ps qs)))"

text ‹‹ms_simp_merge_size› (lines 566-594): ‹|large| - 1› plus the kept
  literals of ‹small›.›
definition merge_size :: "var ⇒ lit list ⇒ lit list ⇒ int option" where
  "merge_size v ps qs =
     map_option (λr. int (length (mlarge ps qs)) - 1 + int (length r))
       (mfold v (mlarge ps qs) [] (msmall ps qs))"

lemma lit_same_var:
  "lit_ok x ⟹ lit_ok l ⟹ lit_var x = lit_var l ⟹ x = l ∨ x = lit_neg l"
  by (cases "lit_sign x = lit_sign l") (auto simp: lit_eq_iff)

lemma mscan_eq:
  assumes "distinct (map lit_var lg)" "∀x∈set lg. lit_ok x" "lit_ok l"
  shows "mscan l lg = (if lit_neg l ∈ set lg then None else if l ∈ set lg then Some True else Some False)"
  using assms
proof (induction lg)
  case (Cons x xs)
  show ?case
  proof (cases "lit_var x = lit_var l")
    case True
    then have "x = l ∨ x = lit_neg l" using lit_same_var Cons.prems by auto
    moreover have "lit_var y ≠ lit_var l" if "y ∈ set xs" for y
      using Cons.prems(1) True that by (auto simp: image_iff)
    ultimately have xl: "x = l ∨ x = lit_neg l" and nx: "lit_neg l ∉ set xs" "l ∉ set xs"
      by (metis lit_var_neg)+
    show ?thesis
    proof (cases "x = l")
      case True
      have "l ≠ lit_neg l" using lit_neg_ne[of l] by (rule not_sym)
      then show ?thesis using nx True by auto
    next
      case False
      then show ?thesis using xl nx by auto
    qed
  next
    case False
    then have "x ≠ l" "x ≠ lit_neg l" by auto
    then show ?thesis using False Cons by simp
  qed
qed simp

lemma mfold_eq:
  assumes "distinct (map lit_var lg)" "∀x∈set lg. lit_ok x" "∀x∈set sm. lit_ok x"
  shows "mfold v lg acc sm =
           (if ∃l∈set sm. lit_var l ≠ v ∧ lit_neg l ∈ set lg then None
            else Some (acc @ filter (λl. lit_var l ≠ v ∧ l ∉ set lg) sm))"
  using assms(3)
proof (induction sm arbitrary: acc)
  case (Cons l ls)
  have lo: "lit_ok l" using Cons.prems by simp
  show ?case using Cons.IH[of acc] Cons.IH[of "acc @ [l]"] Cons.prems mscan_eq[OF assms(1,2) lo]
    by auto
qed simp

text ‹The resolvent on ‹v› as a literal set.›
definition rset :: "var ⇒ lit list ⇒ lit list ⇒ lit set" where
  "rset v ps qs = {l. (l ∈ set ps ∨ l ∈ set qs) ∧ lit_var l ≠ v}"

definition taut :: "lit set ⇒ bool" where
  "taut L ⟷ (∃l∈L. lit_neg l ∈ L)"

lemma taut_true: "taut (set C) ⟹ clause_true σ C"
  unfolding taut_def clause_true_def by (metis lit_true_neg)

lemma merge_props:
  assumes d: "distinct (map lit_var ps)" "distinct (map lit_var qs)"
    and ok: "∀x∈set ps. lit_ok x" "∀x∈set qs. lit_ok x"
  shows "merge v ps qs = None ⟷ taut (rset v ps qs)"
    and "merge v ps qs = Some r ⟹ set r = rset v ps qs"
proof -
  let ?lg = "mlarge ps qs" and ?sm = "msmall ps qs"
  have dl: "distinct (map lit_var ?lg)" and okl: "∀x∈set ?lg. lit_ok x" and oks: "∀x∈set ?sm. lit_ok x"
    and ds: "distinct (map lit_var ?sm)"
    using d ok by (auto simp: mlarge_def msmall_def)
  have u: "set ?lg ∪ set ?sm = set ps ∪ set qs" by (auto simp: mlarge_def msmall_def)
  note mf = mfold_eq[OF dl okl oks, of v "[]"]
  have tt: "taut (rset v ps qs) ⟷ (∃l∈set ?sm. lit_var l ≠ v ∧ lit_neg l ∈ set ?lg)"
  proof
    assume "taut (rset v ps qs)"
    then obtain l where l: "l ∈ set ps ∪ set qs" "lit_var l ≠ v" "lit_neg l ∈ set ps ∪ set qs"
      by (auto simp: taut_def rset_def)
    have same: "¬ (l ∈ set C ∧ lit_neg l ∈ set C)" if "distinct (map lit_var C)" for C
      using distinct_var_eq[OF that, of l "lit_neg l"] lit_neg_ne[of l] by auto
    have "(l ∈ set ?sm ∧ lit_neg l ∈ set ?lg) ∨ (lit_neg l ∈ set ?sm ∧ l ∈ set ?lg)"
      using l u same[OF dl] same[OF ds] by blast
    then show "∃l∈set ?sm. lit_var l ≠ v ∧ lit_neg l ∈ set ?lg"
    proof (elim disjE)
      assume a: "l ∈ set ?sm ∧ lit_neg l ∈ set ?lg"
      show ?thesis by (rule bexI[of _ l]) (use a l(2) in auto)
    next
      assume b: "lit_neg l ∈ set ?sm ∧ l ∈ set ?lg"
      show ?thesis by (rule bexI[of _ "lit_neg l"]) (use b l(2) in auto)
    qed
  next
    assume "∃l∈set ?sm. lit_var l ≠ v ∧ lit_neg l ∈ set ?lg"
    then obtain l where l: "l ∈ set ?sm" "lit_var l ≠ v" "lit_neg l ∈ set ?lg" by blast
    then have "l ∈ rset v ps qs" "lit_neg l ∈ rset v ps qs" using u by (auto simp: rset_def)
    then show "taut (rset v ps qs)" unfolding taut_def by blast
  qed
  show "merge v ps qs = None ⟷ taut (rset v ps qs)"
    using mf tt by (simp add: merge_def split: if_splits)
  show "set r = rset v ps qs" if "merge v ps qs = Some r"
  proof -
    have "r = filter (λl. lit_var l ≠ v ∧ l ∉ set ?lg) ?sm @ filter (λl. lit_var l ≠ v) ?lg"
      using that mf by (auto simp: merge_def split: if_splits)
    then show ?thesis using u by (auto simp: rset_def)
  qed
qed

text ‹For clauses with distinct variables containing ‹p› resp.
  ‹lit_neg p›, ‹rset› is the literal set of ‹resolve p›.›
lemma rset_resolve:
  assumes "p ∈ set C" "lit_neg p ∈ set D" "distinct (map lit_var C)" "distinct (map lit_var D)"
  shows "set (resolve p C D) = rset (lit_var p) C D"
proof -
  have f1: "x ∈ set C ⟹ lit_var x = lit_var p ⟹ x = p" for x using distinct_var_eq assms(1,3) by blast
  have f2: "x ∈ set D ⟹ lit_var x = lit_var p ⟹ x = lit_neg p" for x
    using distinct_var_eq[of D x "lit_neg p"] assms(2,4) by simp
  have r: "set (resolve p C D) = {x ∈ set C. x ≠ p} ∪ {x ∈ set D. x ≠ lit_neg p}"
    by (auto simp: resolve_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x ∈ set (resolve p C D)"
    then have "(x ∈ set C ∧ x ≠ p) ∨ (x ∈ set D ∧ x ≠ lit_neg p)" using r by blast
    then have "x ∈ set C ∨ x ∈ set D" "lit_var x ≠ lit_var p" using f1 f2 by blast+
    then show "x ∈ rset (lit_var p) C D" by (simp add: rset_def)
  next
    fix x assume "x ∈ rset (lit_var p) C D"
    then have x: "x ∈ set C ∨ x ∈ set D" "lit_var x ≠ lit_var p" by (auto simp: rset_def)
    then have "x ≠ p" "x ≠ lit_neg p" by auto
    then show "x ∈ set (resolve p C D)" using x(1) r by blast
  qed
qed

text ‹So the clauses added by elimination (the non-tautological merges)
  together with tautology make every resolvent true.›
lemma merge_resolve_true:
  assumes "p ∈ set C" "lit_neg p ∈ set D" "distinct (map lit_var C)" "distinct (map lit_var D)"
    and "∀x∈set C. lit_ok x" "∀x∈set D. lit_ok x"
    and "∀r. merge (lit_var p) C D = Some r ⟶ clause_true σ r"
  shows "clause_true σ (resolve p C D)"
proof (cases "merge (lit_var p) C D")
  case None
  then have "taut (set (resolve p C D))"
    using merge_props(1)[OF assms(3,4,5,6)] rset_resolve[OF assms(1-4)] by simp
  then show ?thesis by (rule taut_true)
next
  case (Some r)
  then have "set r = set (resolve p C D)"
    using merge_props(2)[OF assms(3,4,5,6)] rset_resolve[OF assms(1-4)] by simp
  then show ?thesis using assms(7) Some clause_true_set_cong by metis
qed

text ‹The swapped call order (‹S› are the negative clauses: the C merges
  ‹positive[i]› with ‹negative[j]›, i.e. ‹D› with ‹C›).›
lemma rset_sym: "rset v ps qs = rset v qs ps"
  by (auto simp: rset_def)

lemma merge_resolve_true_swap:
  assumes "p ∈ set C" "lit_neg p ∈ set D" "distinct (map lit_var C)" "distinct (map lit_var D)"
    and "∀x∈set C. lit_ok x" "∀x∈set D. lit_ok x"
    and "∀r. merge (lit_var p) D C = Some r ⟶ clause_true σ r"
  shows "clause_true σ (resolve p C D)"
proof (cases "merge (lit_var p) D C")
  case None
  then have "taut (set (resolve p C D))"
    using merge_props(1)[OF assms(4,3,6,5)] rset_resolve[OF assms(1-4)] rset_sym by metis
  then show ?thesis by (rule taut_true)
next
  case (Some r)
  then have "set r = set (resolve p C D)"
    using merge_props(2)[OF assms(4,3,6,5)] rset_resolve[OF assms(1-4)] rset_sym by metis
  then show ?thesis using assms(7) Some clause_true_set_cong by metis
qed

section ‹The records pushed by one elimination›

lemma elim_recs:
  assumes v: "lit_var p = v" "wlit p" "v < n"
    and S: "∀C∈set S. p ∈ set C ∧ distinct (map lit_var C) ∧ rwf n C"
  shows "ewf_recs n (concat (map (rec_clause v) S) @ rec_unit (lit_neg p)) (map (rec_lits v) S @ [[lit_neg p]])"
    and "rpiv (map (rec_lits v) S @ [[lit_neg p]]) = {v}"
proof -
  have rl: "C ∈ set S ⟹ hd (rec_lits v C) = p ∧ set (rec_lits v C) = set C ∧ length (rec_lits v C) = length C" for C
    using S rec_lits_props[of p C] v(1) by auto
  have "rec_clause v = (λC. enc_rec (rec_lits v C))" by (simp add: fun_eq_iff rec_clause_enc)
  then have enc: "concat (map (rec_clause v) S) @ rec_unit (lit_neg p) =
                  concat (map enc_rec (map (rec_lits v) S @ [[lit_neg p]]))"
    by (simp add: rec_unit_enc comp_def)
  have "rwf n R" if R: "R ∈ set (map (rec_lits v) S @ [[lit_neg p]])" for R
  proof -
    from R consider (c) C where "C ∈ set S" "R = rec_lits v C" | (u) "R = [lit_neg p]" by auto
    then show ?thesis
    proof cases
      case c
      then have "rwf n C" using S by simp
      then show ?thesis using rl[OF c(1)] c(2) by (auto simp: rwf_def)
    next
      case u
      then show ?thesis using v wlit_neg[OF v(2)] by (simp add: rwf_def)
    qed
  qed
  then show "ewf_recs n (concat (map (rec_clause v) S) @ rec_unit (lit_neg p)) (map (rec_lits v) S @ [[lit_neg p]])"
    using enc by (simp add: ewf_recs_def)
  show "rpiv (map (rec_lits v) S @ [[lit_neg p]]) = {v}"
    using rl v(1) by (auto simp: rpiv_def)
qed

end
