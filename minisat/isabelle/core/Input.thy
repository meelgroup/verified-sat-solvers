(* Layer 6: C-level specification of ms_solver_add_clause (core.c) and its
   static helpers literal_selection_sort / literal_sort over the AutoCorres2
   abstraction, connected to the pure account theories/Input_Steps.thy
   (inp_norm, inp_add, inp_add_API). The caller's literal vector lies outside
   the solver; frames are joint over the solver and that vector (astep of
   Analyze2). *)
theory Input
  imports Propagate3 BCP2 Analyze2
begin

section ‹The literal array›

text ‹The ‹int› cells ‹array[0..n)› of the sort helpers, as 32-bit words
  (compared by ‹sint›).›
abbreviation cell :: "32 signed word ptr ⇒ int ⇒ 32 word ptr" where
  "cell a k ≡ PTR_COERCE(32 signed word → 32 word) (a +⇩p k)"

definition arr :: "lifted_globals ⇒ 32 signed word ptr ⇒ nat ⇒ 32 word list" where
  "arr s a n = map (λk. heap_w32 s (cell a (int k))) [0..<n]"

definition aok :: "lifted_globals ⇒ 32 signed word ptr ⇒ nat ⇒ bool" where
  "aok s a n ⟷ n * 4 ≤ addr_card ∧ (∀k<n. IS_VALID(32 word) s (cell a (int k)))"

text ‹Only the cells ‹array[0..n)› change (by ‹heap_w32› writes).›
definition wupd :: "32 signed word ptr ⇒ nat ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "wupd a n s t ⟷ (∃h. t = heap_w32_update (λ_. h) s ∧ (∀q. (∀k<n. q ≠ cell a (int k)) ⟶ h q = heap_w32 s q))"

definition asorted :: "32 word list ⇒ bool" where
  "asorted ws ⟷ sorted (map sint ws)"

lemma arr_len [simp]: "length (arr s a n) = n"
  by (simp add: arr_def)

lemma arr_nth: "k < n ⟹ arr s a n ! k = heap_w32 s (cell a (int k))"
  by (simp add: arr_def)

lemma cell_read:
  assumes "aok s a n" "0 ≤ k" "nat k < n"
  shows "IS_VALID(32 word) s (cell a k) ∧ heap_w32 s (cell a k) = arr s a n ! nat k"
  using assms by (auto simp: aok_def arr_nth)

lemma cell_inj:
  assumes "aok s a n" "j < n" "k < n" "cell a (int j) = cell a (int k)"
  shows "j = k"
proof -
  have "ptr_val (a +⇩p int j) = ptr_val (a +⇩p int k)" using arg_cong[OF assms(4), of ptr_val] by simp
  then show ?thesis using cell_val_inj[of j n k a] assms(1-3) by (simp add: aok_def)
qed

lemma aok_w32 [simp]: "aok (heap_w32_update f s) a n = aok s a n"
  by (simp add: aok_def)

lemma arr_write:
  assumes "aok s a n" "i < n"
  shows "arr (heap_w32_update (λh. h(cell a (int i) := w)) s) a n = (arr s a n)[i := w]"
  by (rule nth_equalityI) (use assms cell_inj[OF assms(1) _ assms(2)] in ‹auto simp: arr_nth nth_list_update›)

lemma wupd_refl [simp]: "wupd a n s s"
  unfolding wupd_def by (rule exI[of _ "heap_w32 s"]) simp

lemma wupd_trans: "wupd a n s t ⟹ wupd a n t u ⟹ wupd a n s u"
  unfolding wupd_def by (elim exE conjE) (rule exI, auto)

lemma wupd_write: "i < n ⟹ wupd a n s (heap_w32_update (λh. h(cell a (int i) := w)) s)"
  unfolding wupd_def by (rule exI[of _ "(heap_w32 s)(cell a (int i) := w)"]) auto

lemma wupd_aok: "wupd a n s t ⟹ aok t a m = aok s a m"
  by (auto simp: wupd_def)

lemma wupd_typing: "wupd a n s t ⟹ heap_typing t = heap_typing s"
  by (auto simp: wupd_def)

lemma cell_read_w:
  assumes "aok s a n" "unat (k::64 word) < n"
  shows "IS_VALID(32 word) s (cell a (uint k)) ∧ heap_w32 s (cell a (uint k)) = arr s a n ! unat k"
  using cell_read[OF assms(1), of "uint k"] assms(2) by (simp only: nat_uint_eq uint_ge_0 simp_thms)

lemma arr_write_w:
  assumes "aok s a n" "unat (k::64 word) < n"
  shows "arr (heap_w32_update (λh. h(cell a (uint k) := w)) s) a n = (arr s a n)[unat k := w]"
  using arr_write[OF assms] by (simp only: uint_nat)

lemma wupd_write_w:
  "unat (k::64 word) < n ⟹ wupd a n s (heap_w32_update (λh. h(cell a (uint k) := w)) s)"
  unfolding uint_nat by (rule wupd_write)

lemma w32_upd_self: "heap_w32_update (λb. b(x := b y)) t = heap_w32_update (λh. h(x := heap_w32 t y)) t"
  by simp

lemma ucast_sint_id: "UCAST(32 signed → 32) (word_of_int (sint (w::32 word))) = w"
  by (simp add: ucast_s32_wi)

section ‹‹literal_selection_sort››

text ‹Pure facts of one selection step.›
definition sel_inv :: "32 word list ⇒ 32 word list ⇒ nat ⇒ bool" where
  "sel_inv xs0 xs i ⟷ length xs = length xs0 ∧ mset xs = mset xs0 ∧ asorted (take i xs) ∧
     (∀k<i. ∀m. i ≤ m ∧ m < length xs ⟶ sint (xs ! k) ≤ sint (xs ! m))"

lemma sel_inv_init: "sel_inv xs xs 0"
  by (simp add: sel_inv_def asorted_def)

lemma sel_inv_step:
  assumes I: "sel_inv xs0 xs i" and b: "i ≤ b" "b < length xs" "i < length xs"
    and mn: "∀m. i ≤ m ∧ m < length xs ⟶ sint (xs ! b) ≤ sint (xs ! m)"
  shows "sel_inv xs0 (xs[i := xs ! b, b := xs ! i]) (Suc i)"
proof -
  let ?ys = "xs[i := xs ! b, b := xs ! i]"
  have len: "length ?ys = length xs" by simp
  have ms: "mset ?ys = mset xs"
  proof (cases "i = b")
    case True then show ?thesis by simp
  next
    case False
    then show ?thesis using b by (simp add: mset_swap)
  qed
  have yi: "?ys ! i = xs ! b" using b by (cases "i = b") auto
  have yk: "?ys ! k = xs ! k" if "k < i" for k using that b by auto
  have ym: "∃m'. i ≤ m' ∧ m' < length xs ∧ ?ys ! m = xs ! m'" if "Suc i ≤ m" "m < length xs" for m
    using that b by (cases "m = b") (auto intro: exI[of _ i] exI[of _ m])
  have tk: "take (Suc i) ?ys = take i xs @ [xs ! b]"
    using b yk yi by (simp add: take_Suc_conv_app_nth)
  have s1: "asorted (take (Suc i) ?ys)"
    unfolding tk asorted_def using I mn b(1,2)
    by (auto simp: sel_inv_def asorted_def sorted_append in_set_conv_nth)
  have s2: "∀k<Suc i. ∀m. Suc i ≤ m ∧ m < length ?ys ⟶ sint (?ys ! k) ≤ sint (?ys ! m)"
  proof (intro allI impI)
    fix k m assume k: "k < Suc i" and m: "Suc i ≤ m ∧ m < length ?ys"
    obtain m' where m': "i ≤ m'" "m' < length xs" "?ys ! m = xs ! m'" using ym m by auto
    show "sint (?ys ! k) ≤ sint (?ys ! m)"
    proof (cases "k = i")
      case True then show ?thesis using yi m' mn by simp
    next
      case False
      then have "k < i" using k by simp
      then show ?thesis using yk m' I by (simp add: sel_inv_def)
    qed
  qed
  show ?thesis using I len ms s1 s2 by (simp add: sel_inv_def)
qed

lemma sel_inv_exit:
  assumes "sel_inv xs0 xs i" "length xs ≤ Suc i"
  shows "asorted xs ∧ mset xs = mset xs0"
proof (cases "i < length xs")
  case True
  then have e: "length xs = Suc i" using assms(2) by simp
  have xe: "xs = take i xs @ [xs ! i]" using e by (metis lessI take_Suc_conv_app_nth take_all order_refl)
  have le: "∀x∈set (take i xs). sint x ≤ sint (xs ! i)"
    using assms(1) True by (auto simp: sel_inv_def in_set_conv_nth)
  have st: "sorted (map sint (take i xs))" using assms(1) by (simp add: sel_inv_def asorted_def)
  have "asorted (take i xs @ [xs ! i])"
    unfolding asorted_def using st le by (simp add: sorted_append)
  then have "asorted xs" using xe by simp
  then show ?thesis using assms(1) by (simp add: sel_inv_def)
next
  case False
  then show ?thesis using assms(1) by (simp add: sel_inv_def)
qed

lemma literal_selection_sort'_spec:
  assumes ok: "aok s a (unat nw)"
  shows "literal_selection_sort' a nw ∙ s ⦃λr t. r = Result () ∧ wupd a (unat nw) s t ∧
     asorted (arr t a (unat nw)) ∧ mset (arr t a (unat nw)) = mset (arr s a (unat nw))⦄"
proof -
  let ?n = "unat nw"
  let ?orig = "arr s a ?n"
  have nb: "?n ≤ 2^62" using ok by (simp add: aok_def addr_card)
  have inc: "unat (k + 1) = Suc (unat k)" if "unat k < ?n" for k :: "64 word"
    by (rule unat_inc64) (use that nb in simp)
  show ?thesis
  unfolding literal_selection_sort'_def
  apply runs_to_vcg
  apply (rule runs_to_whileLoop_res'[where
      I="λi t. wupd a ?n s t ∧ (unat i = 0 ∨ unat i < ?n) ∧ sel_inv ?orig (arr t a ?n) (unat i)" and
      R="measure (λ(i, t). ?n - unat i)"])
     apply simp
    apply (simp add: sel_inv_init)
  subgoal premises P for i t
  proof -
    have I: "sel_inv ?orig (arr t a ?n) (unat i)" "wupd a ?n s t" "unat i = 0 ∨ unat i < ?n" using P(2) by auto
    have le: "?n ≤ Suc (unat i)"
    proof (cases "unat i < ?n")
      case True
      then show ?thesis using P(1) inc[OF True] by (simp add: word_less_nat_alt)
    next
      case False then show ?thesis by simp
    qed
    note E = sel_inv_exit[OF I(1)] 
    show ?thesis apply simp apply runs_to_vcg using E le I(2) by simp_all
  qed
  subgoal premises P for i t
  proof -
    have I: "sel_inv ?orig (arr t a ?n) (unat i)" "wupd a ?n s t" "unat i = 0 ∨ unat i < ?n" using P(2) by auto
    have okt: "aok t a ?n" using wupd_aok[OF I(2)] ok by simp
    let ?xs = "arr t a ?n"
    have il: "unat i < ?n" using I(3) P(1) by (auto simp: word_less_nat_alt)
    have i1: "unat (i + 1) = Suc (unat i)" by (rule inc[OF il])
    have i2: "Suc (unat i) < ?n" using P(1) i1 by (simp add: word_less_nat_alt)
    show ?thesis
      apply runs_to_vcg
      apply (rule runs_to_whileLoop_res'[where
          I="λ(b, j) u. u = t ∧ unat i ≤ unat b ∧ unat b < unat j ∧ unat j ≤ ?n ∧
                        (∀m. unat i ≤ m ∧ m < unat j ⟶ sint (?xs ! unat b) ≤ sint (?xs ! m))" and
          R="measure (λ((b, j), u). ?n - unat j)"])
         apply simp
        subgoal using i1 i2 by clarsimp (metis order_antisym less_Suc_eq_le order_refl)
       subgoal premises Q for bj u
       proof -
         obtain b j where bj: "bj = (b, j)" by (cases bj)
         have J: "u = t" "unat i ≤ unat b" "unat b < unat j" "unat j ≤ ?n"
           "∀m. unat i ≤ m ∧ m < unat j ⟶ sint (?xs ! unat b) ≤ sint (?xs ! m)" using Q(2) bj by auto
         have jn: "unat j = ?n" using Q(1) J(4) bj by (simp add: word_less_nat_alt)
         have bl: "unat b < ?n" using J jn by simp
         note ri = cell_read_w[OF okt il] and rb = cell_read_w[OF okt bl]
         define t1 where "t1 = heap_w32_update (λh. h(cell a (uint i) := ?xs ! unat b)) t"
         define t2 where "t2 = heap_w32_update (λh. h(cell a (uint b) := ?xs ! unat i)) t1"
         have e: "heap_w32_update ((λh. h(cell a (uint b) := heap_w32 t (cell a (uint i)))) ∘
                    (λc. c(cell a (uint i) := c (cell a (uint b))))) t = t2"
           unfolding t2_def t1_def using ri rb by (simp add: comp_def)
         have ok1: "aok t1 a ?n" using okt by (simp add: t1_def)
         have a2: "arr t2 a ?n = ?xs[unat i := ?xs ! unat b, unat b := ?xs ! unat i]"
           unfolding t2_def arr_write_w[OF ok1 bl] unfolding t1_def arr_write_w[OF okt il] by simp
         have w2: "wupd a ?n s t2"
           unfolding t2_def using wupd_trans[OF wupd_trans[OF I(2) wupd_write_w[OF il]] wupd_write_w[OF bl]]
           by (simp add: t1_def)
         have si: "sel_inv ?orig (arr t2 a ?n) (Suc (unat i))"
           unfolding a2 by (rule sel_inv_step[OF I(1) J(2)]) (use bl il J(5) jn in simp_all)
         show ?thesis
           unfolding bj J(1) apply simp apply runs_to_vcg
           using ri rb e a2 w2 si i1 i2 il by (simp_all add: word_less_nat_alt)
       qed
      subgoal premises Q for bj u
      proof -
         obtain b j where bj: "bj = (b, j)" by (cases bj)
         have J: "u = t" "unat i ≤ unat b" "unat b < unat j" "unat j ≤ ?n"
           "∀m. unat i ≤ m ∧ m < unat j ⟶ sint (?xs ! unat b) ≤ sint (?xs ! m)" using Q(2) bj by auto
         have jl: "unat j < ?n" using Q(1) bj by (simp add: word_less_nat_alt)
         have bl: "unat b < ?n" using J jl by simp
         have j1: "unat (j + 1) = Suc (unat j)" by (rule inc[OF jl])
         note rj = cell_read_w[OF okt jl] and rb = cell_read_w[OF okt bl]
         have mj: "∀m. unat i ≤ m ∧ m < Suc (unat j) ⟶ sint (?xs ! unat j) ≤ sint (?xs ! m)"
           if "sint (?xs ! unat j) < sint (?xs ! unat b)"
           using J(5) that by (auto simp: less_Suc_eq)
         have mb: "∀m. unat i ≤ m ∧ m < Suc (unat j) ⟶ sint (?xs ! unat b) ≤ sint (?xs ! m)"
           if "¬ sint (?xs ! unat j) < sint (?xs ! unat b)"
           using J(5) that by (auto simp: less_Suc_eq)
         show ?thesis
           unfolding bj J(1) apply simp apply runs_to_vcg
           using rj rb mj mb j1 jl J(2,3) by (auto simp: word_less_nat_alt)
      qed
      done
  qed
  done
qed

section ‹‹literal_sort››

subsection ‹Sub-arrays›

lemma ptr_add_add_int: "(a +⇩p x) +⇩p y = (a :: 32 signed word ptr) +⇩p (x + y)"
  by (simp add: ptr_add_def algebra_simps)

lemma arr_sub:
  assumes "off + m ≤ n"
  shows "arr s (a +⇩p int off) m = take m (drop off (arr s a n))"
  by (rule nth_equalityI) (use assms in ‹auto simp: arr_nth ptr_add_add_int add.commute›)

lemma aok_sub:
  assumes "aok s a n" "off + m ≤ n"
  shows "aok s (a +⇩p int off) m"
  using assms by (auto simp: aok_def ptr_add_add_int simp flip: of_nat_add)

lemma wupd_sub:
  assumes w: "wupd (a +⇩p int off) m s t" and ok: "aok s a n" and b: "off + m ≤ n"
  shows "wupd a n s t ∧ arr t a n = take off (arr s a n) @ arr t (a +⇩p int off) m @ drop (off + m) (arr s a n)"
proof -
  obtain h where t: "t = heap_w32_update (λ_. h) s" and h: "∀q. (∀k<m. q ≠ cell (a +⇩p int off) (int k)) ⟶ h q = heap_w32 s q"
    using w by (auto simp: wupd_def)
  have cs: "cell (a +⇩p int off) (int k) = cell a (int (off + k))" for k by (simp add: ptr_add_add_int)
  have w1: "wupd a n s t"
    unfolding wupd_def t
  proof (rule exI[of _ h], intro conjI allI impI)
    fix q assume q: "∀k<n. q ≠ cell a (int k)"
    show "h q = heap_w32 s q" using h q b cs by (metis add_less_cancel_left order_less_le_trans)
  qed simp
  have out: "heap_w32 t (cell a (int k)) = heap_w32 s (cell a (int k))" if "k < n" "¬ (off ≤ k ∧ k < off + m)" for k
  proof -
    have "cell a (int k) ≠ cell (a +⇩p int off) (int k')" if "k' < m" for k'
    proof
      assume "cell a (int k) = cell (a +⇩p int off) (int k')"
      then have "cell a (int k) = cell a (int (off + k'))" by (simp add: cs)
      then have "k = off + k'" using cell_inj[OF ok] ‹k < n› b ‹k' < m› by simp
      then show False using ‹¬ (off ≤ k ∧ k < off + m)› ‹k' < m› by simp
    qed
    then show ?thesis using h t by simp
  qed
  have "arr t a n = take off (arr s a n) @ arr t (a +⇩p int off) m @ drop (off + m) (arr s a n)"
  proof (rule nth_equalityI)
    show "length (arr t a n) = length (take off (arr s a n) @ arr t (a +⇩p int off) m @ drop (off + m) (arr s a n))"
      using b by simp
    fix k assume k: "k < length (arr t a n)"
    then have kn: "k < n" by simp
    consider "k < off" | "off ≤ k ∧ k < off + m" | "off + m ≤ k" by linarith
    then show "arr t a n ! k = (take off (arr s a n) @ arr t (a +⇩p int off) m @ drop (off + m) (arr s a n)) ! k"
    proof cases
      case 1 then show ?thesis using kn b out[OF kn] by (simp add: nth_append arr_nth)
    next
      case 2
      then have "k - off < m" by arith
      then show ?thesis using 2 kn b by (simp add: nth_append arr_nth ptr_add_add_int)
    next
      case 3
      then have "¬ k < off" "¬ k - off < m" "off + m + (k - off - m) = k" by arith+
      then show ?thesis using kn b out[OF kn] by (simp add: nth_append arr_nth)
    qed
  qed
  then show ?thesis using w1 by simp
qed

subsection ‹The quicksort invariant›

lemma asorted_append:
  "asorted (xs @ ys) ⟷ asorted xs ∧ asorted ys ∧ (∀x∈set xs. ∀y∈set ys. sint x ≤ sint y)"
  by (auto simp: asorted_def sorted_append)

text ‹The array is ‹L @ C @ R›: the sorted outer parts and the current
  segment ‹C›, everything in ‹L› below everything right of it, everything
  left of ‹R› below ‹R›.›
definition qsd :: "32 word list ⇒ 32 word list ⇒ 32 word list ⇒ 32 word list ⇒ bool" where
  "qsd xs0 L C R ⟷ mset (L @ C @ R) = mset xs0 ∧ asorted L ∧ asorted R ∧
     (∀x∈set L. ∀y∈set C ∪ set R. sint x ≤ sint y) ∧ (∀x∈set L ∪ set C. ∀y∈set R. sint x ≤ sint y)"

lemma qsd_init: "qsd xs [] xs []"
  by (simp add: qsd_def asorted_def)

lemma qsd_perm: "qsd xs0 L C R ⟹ mset C' = mset C ⟹ qsd xs0 L C' R"
  unfolding qsd_def by (metis mset_append mset_eq_setD)

lemma qsd_left:
  assumes q: "qsd xs0 L (C1 @ C2) R" and p: "∀x∈set C1. ∀y∈set C2. sint x ≤ sint y"
    and s: "asorted C1'" "mset C1' = mset C1"
  shows "qsd xs0 (L @ C1') C2 R"
proof -
  have e: "set C1' = set C1" using s(2) by (metis mset_eq_setD)
  show ?thesis using q p s e unfolding qsd_def asorted_append by (auto simp: union_assoc)
qed

lemma qsd_right:
  assumes q: "qsd xs0 L (C1 @ C2) R" and p: "∀x∈set C1. ∀y∈set C2. sint x ≤ sint y"
    and s: "asorted C2'" "mset C2' = mset C2"
  shows "qsd xs0 L C1 (C2' @ R)"
proof -
  have e: "set C2' = set C2" using s(2) by (metis mset_eq_setD)
  show ?thesis using q p s e unfolding qsd_def asorted_append by (auto simp: union_assoc)
qed

lemma qsd_exit:
  assumes q: "qsd xs0 L C R" and s: "asorted C'" "mset C' = mset C"
  shows "asorted (L @ C' @ R) ∧ mset (L @ C' @ R) = mset xs0"
proof -
  have e: "set C' = set C" using s(2) by (metis mset_eq_setD)
  show ?thesis using q s e unfolding qsd_def asorted_append by auto
qed

subsection ‹The recursive sort›

lemma seg_update:
  assumes e: "arr u a N = L @ C @ R" and l: "length L = off" "length C = M"
    and ok: "aok u a N" and w: "wupd (a +⇩p int off) M u u'"
  shows "wupd a N u u' ∧ arr u' a N = L @ arr u' (a +⇩p int off) M @ R"
proof -
  have b: "off + M ≤ N" using arg_cong[OF e, of length] l by simp
  note W = wupd_sub[OF w ok b]
  have "take off (arr u a N) = L" "drop (off + M) (arr u a N) = R" using e l by simp_all
  then show ?thesis using W by simp
qed

lemma seg_arr:
  assumes "arr u a N = L @ C @ R" "length L = off" "length C = M"
  shows "arr u (a +⇩p int off) M = C"
proof -
  have b: "off + M ≤ N" using arg_cong[OF assms(1), of length] assms(2,3) by simp
  show ?thesis using arr_sub[OF b, of u a] assms by simp
qed

lemma seg_aok:
  assumes "arr u a N = L @ C @ R" "length L = off" "length C = M" "aok u a N"
  shows "aok u (a +⇩p int off) M"
proof -
  have b: "off + M ≤ N" using arg_cong[OF assms(1), of length] assms(2,3) by simp
  show ?thesis by (rule aok_sub[OF assms(4) b])
qed

lemma qs_base:
  assumes e: "arr u a N = L @ C @ R" and l: "length L = off" "length C = M" and q: "qsd xo L C R"
    and ok: "aok u a N" and w: "wupd (a +⇩p int off) M u t" and ms: "mset (arr t (a +⇩p int off) M) = mset C"
  shows "wupd a N u t ∧ arr t a N = L @ arr t (a +⇩p int off) M @ R ∧ qsd xo L (arr t (a +⇩p int off) M) R ∧
         aok t a N"
  using seg_update[OF e l ok w] qsd_perm[OF q ms] wupd_aok[of a N u t N] ok by simp

lemma qs_left:
  assumes e: "arr t a N = L @ C1 @ R" and l: "length L = off" "length C1 = M" and q: "qsd xo L C1 R"
    and ok: "aok t a N" and pt: "∀x∈set (take k C1). ∀y∈set (drop k C1). sint x ≤ sint y" and k: "k ≤ M"
    and w: "wupd (a +⇩p int off) k t t2"
    and so: "asorted (arr t2 (a +⇩p int off) k)" "mset (arr t2 (a +⇩p int off) k) = mset (arr t (a +⇩p int off) k)"
  shows "wupd a N t t2 ∧ arr t2 a N = (L @ arr t2 (a +⇩p int off) k) @ drop k C1 @ R ∧
         qsd xo (L @ arr t2 (a +⇩p int off) k) (drop k C1) R"
proof -
  let ?b = "a +⇩p int off"
  have okb: "aok t ?b M" by (rule seg_aok[OF e l ok])
  have Cb: "arr t ?b M = C1" by (rule seg_arr[OF e l])
  have e0: "arr t ?b M = [] @ C1 @ []" using Cb by simp
  have w0: "wupd (?b +⇩p int 0) k t t2" using w by simp
  have k0: "0 + k ≤ M" using k by simp
  note S = wupd_sub[OF w0 okb k0]
  have bk: "arr t ?b k = take k C1" using arr_sub[OF k0, of t ?b] Cb by simp
  have a2: "arr t2 ?b M = arr t2 ?b k @ drop k C1" using S Cb by simp
  have wb: "wupd ?b M t t2" using S by simp
  note T = seg_update[OF e l ok wb]
  have q1: "qsd xo L (take k C1 @ drop k C1) R" using q by simp
  have Q: "qsd xo (L @ arr t2 ?b k) (drop k C1) R"
    by (rule qsd_left[OF q1 pt so(1)]) (use so(2) bk in simp)
  show ?thesis using T a2 Q by simp
qed

lemma qs_right:
  assumes e: "arr t a N = L @ C1 @ R" and l: "length L = off" "length C1 = M" and q: "qsd xo L C1 R"
    and ok: "aok t a N" and pt: "∀x∈set (take k C1). ∀y∈set (drop k C1). sint x ≤ sint y" and k: "k ≤ M"
    and w: "wupd (a +⇩p int (off + k)) (M - k) t t2"
    and so: "asorted (arr t2 (a +⇩p int (off + k)) (M - k))"
      "mset (arr t2 (a +⇩p int (off + k)) (M - k)) = mset (arr t (a +⇩p int (off + k)) (M - k))"
  shows "wupd a N t t2 ∧ arr t2 a N = L @ take k C1 @ (arr t2 (a +⇩p int (off + k)) (M - k) @ R) ∧
         qsd xo L (take k C1) (arr t2 (a +⇩p int (off + k)) (M - k) @ R)"
proof -
  let ?b = "a +⇩p int off"
  have okb: "aok t ?b M" by (rule seg_aok[OF e l ok])
  have Cb: "arr t ?b M = C1" by (rule seg_arr[OF e l])
  have pk: "?b +⇩p int k = a +⇩p int (off + k)" by (simp add: ptr_add_add_int)
  have w0: "wupd (?b +⇩p int k) (M - k) t t2" using w pk by simp
  have k0: "k + (M - k) ≤ M" using k by simp
  note S = wupd_sub[OF w0 okb k0]
  have bk: "arr t (a +⇩p int (off + k)) (M - k) = drop k C1" using arr_sub[OF k0, of t ?b] Cb pk k l(2) by simp
  have a2: "arr t2 ?b M = take k C1 @ arr t2 (a +⇩p int (off + k)) (M - k)" using S Cb pk k l(2) by simp
  have wb: "wupd ?b M t t2" using S by simp
  note T = seg_update[OF e l ok wb]
  have q1: "qsd xo L (take k C1 @ drop k C1) R" using q by simp
  have Q: "qsd xo L (take k C1) (arr t2 (a +⇩p int (off + k)) (M - k) @ R)"
    by (rule qsd_right[OF q1 pt so(1)]) (use so(2) bk in simp)
  show ?thesis using T a2 Q by simp
qed

lemma qs_any:
  assumes e: "arr t a N = L @ C1 @ R" and l: "length L = off" "length C1 = M" and q: "qsd xo L C1 R"
    and ok: "aok t a N" and k: "k0 + k ≤ M"
    and w: "wupd (a +⇩p int (off + k0)) k t t2"
    and ms: "mset (arr t2 (a +⇩p int (off + k0)) k) = mset (arr t (a +⇩p int (off + k0)) k)"
  shows "wupd a N t t2 ∧ mset (arr t2 a N) = mset xo"
proof -
  let ?b = "a +⇩p int off"
  have okb: "aok t ?b M" by (rule seg_aok[OF e l ok])
  have Cb: "arr t ?b M = C1" by (rule seg_arr[OF e l])
  have pk: "?b +⇩p int k0 = a +⇩p int (off + k0)" by (simp add: ptr_add_add_int)
  have w0: "wupd (?b +⇩p int k0) k t t2" using w pk by simp
  note S = wupd_sub[OF w0 okb k]
  have bk: "arr t (a +⇩p int (off + k0)) k = take k (drop k0 C1)" using arr_sub[OF k, of t ?b] Cb pk by simp
  have a2: "arr t2 ?b M = take k0 C1 @ arr t2 (a +⇩p int (off + k0)) k @ drop (k0 + k) C1" using S Cb pk by simp
  have m2: "mset (arr t2 ?b M) = mset C1"
  proof -
    have "C1 = take k0 C1 @ take k (drop k0 C1) @ drop (k0 + k) C1"
      by (metis append_take_drop_id drop_drop add.commute)
    then show ?thesis using a2 ms bk by (metis mset_append)
  qed
  have wb: "wupd ?b M t t2" using S by simp
  note T = seg_update[OF e l ok wb]
  show ?thesis using T m2 q by (simp add: qsd_def)
qed

lemma part_split:
  assumes "∀x<k. sint (xs ! x) ≤ p" "∀x. k ≤ x ∧ x < length xs ⟶ p ≤ sint (xs ! x)"
  shows "∀x∈set (take k xs). ∀y∈set (drop k xs). sint x ≤ sint y"
proof (intro ballI)
  fix x y assume x: "x ∈ set (take k xs)" and y: "y ∈ set (drop k xs)"
  obtain i where i: "i < length (take k xs)" "x = take k xs ! i" using x by (auto simp: in_set_conv_nth)
  obtain j where j: "j < length (drop k xs)" "y = drop k xs ! j" using y by (auto simp: in_set_conv_nth)
  have "sint x ≤ p" using assms(1) i by simp
  moreover have "p ≤ sint y" using assms(2)[rule_format, of "k + j"] j by simp
  ultimately show "sint x ≤ sint y" by simp
qed

subsection ‹The partition scans›

lemma iscan:
  fixes i m :: "64 word" and r :: "32 signed word"
  assumes okt: "aok t b (unat m)" and i: "unat i ≤ unat m" and mb: "unat m ≤ 2^62"
    and lo: "∀x<unat i. sint (arr t b (unat m) ! x) ≤ p"
    and r: "(r ≠ 0) = (i < m ∧ sint (arr t b (unat m) ! unat i) < p)"
  shows "(whileLoop (λ(i, ret) s. ret ≠ 0)
      (λ(i, ret). do {
            x ← guard (λs. i + 1 < m ⟶ IS_VALID(32 word) s (cell b (uint (i + 1))));
            ret ← gets (λs. i + 1 < m ∧ sint (heap_w32 s (cell b (uint (i + 1)))) < p);
            return (i + 1, if ret then 1 else 0)
          }) (i, r) :: (64 word × 32 signed word, lifted_globals) res_monad) ∙ t
    ⦃λres t'. ∃i' r'. res = Result (i', r') ∧ t' = t ∧ r' = 0 ∧ unat i ≤ unat i' ∧ unat i' ≤ unat m ∧
        (∀x<unat i'. sint (arr t b (unat m) ! x) ≤ p) ∧ (i' < m ⟶ p ≤ sint (arr t b (unat m) ! unat i'))⦄"
proof -
  let ?M = "unat m" and ?X = "arr t b (unat m)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where
        I="λ(i', r') t'. t' = t ∧ unat i ≤ unat i' ∧ unat i' ≤ ?M ∧ (∀x<unat i'. sint (?X ! x) ≤ p) ∧
                         (r' ≠ 0) = (i' < m ∧ sint (?X ! unat i') < p)" and
        R="measure (λ((i', r'), t'). ?M - unat i')"])
       apply simp
      subgoal using i lo r by simp
     subgoal for ir t' by (cases ir) (auto simp: word_less_nat_alt not_less)
    subgoal premises P for ir t'
    proof -
      obtain i' r' where ir: "ir = (i', r')" by (cases ir)
      have J: "t' = t" "unat i ≤ unat i'" "unat i' ≤ ?M" "∀x<unat i'. sint (?X ! x) ≤ p"
        "i' < m" "sint (?X ! unat i') < p" using P ir by (simp_all add: word_less_nat_alt)
      have il: "unat i' < ?M" using J(5) by (simp add: word_less_nat_alt)
      have i1: "unat (i' + 1) = Suc (unat i')" by (rule unat_inc64) (use il mb in simp)
      have lo': "∀x<Suc (unat i'). sint (?X ! x) ≤ p" using J(4) J(6) by (auto simp: less_Suc_eq)
      show ?thesis
        unfolding ir J(1) apply simp apply runs_to_vcg
        using cell_read_w[OF okt, of "i' + 1"] i1 il J(2) lo' by (auto simp: word_less_nat_alt)
    qed
    done
qed

lemma jscan:
  fixes j m :: "64 word"
  assumes okt: "aok t b (unat m)" and j: "0 < unat j" "unat j ≤ unat m"
    and hi: "∀x. unat j ≤ x ∧ x < unat m ⟶ p ≤ sint (arr t b (unat m) ! x)"
  shows "(whileLoop (λj s. p < sint (heap_w32 s (cell b (uint j))))
      (λj. do {
            when (j = 0) (throw (Inl 0));
            liftE (do {
                guard (λs. IS_VALID(32 word) s (cell b (uint (j - 1))));
                return (j - 1)
              })
          }) (j - 1) :: (8 word + 64 word, 64 word, lifted_globals) exn_monad) ∙ t
    ⦃λres t'. t' = t ∧ ((∃j'. res = Result j' ∧ unat j' < unat j ∧ sint (arr t b (unat m) ! unat j') ≤ p ∧
         (∀x. unat j' < x ∧ x < unat m ⟶ p ≤ sint (arr t b (unat m) ! x))) ∨ res = Exn (Inl 0))⦄"
proof -
  let ?M = "unat m" and ?X = "arr t b (unat m)"
  have j1: "unat (j - 1) = unat j - 1" using j by (simp add: unat_minus_one unat_gt_0)
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where
        I="λr t'. t' = t ∧ (∀j'. r = Result j' ⟶ unat j' < unat j ∧
                         (∀x. unat j' < x ∧ x < ?M ⟶ p ≤ sint (?X ! x))) ∧ (∀e. r = Exn e ⟶ e = Inl 0)" and
        R="measure (λ(j', t'). unat j')"])
        apply simp
       subgoal using j hi j1 by auto
      subgoal for j' t' using cell_read_w[OF okt, of j'] j by (auto simp: not_less)
     subgoal by auto
    subgoal premises P for j' t'
    proof -
      have J: "t' = t" "unat j' < unat j" "∀x. unat j' < x ∧ x < ?M ⟶ p ≤ sint (?X ! x)"
        "p < sint (heap_w32 t (cell b (uint j')))" using P by auto
      have jl: "unat j' < ?M" using J(2) j by simp
      note rj = cell_read_w[OF okt jl]
      show ?thesis
      proof (cases "j' = 0")
        case True then show ?thesis unfolding J(1) by runs_to_vcg simp_all
      next
        case False
        have j1': "unat (j' - 1) = unat j' - 1" using False by (simp add: unat_minus_one)
        have jl1: "unat (j' - 1) < ?M" using j1' jl by simp
        have j0: "0 < unat j'" using False by (simp add: unat_gt_0)
        have pj: "p ≤ sint (?X ! unat j')" using J(4) rj by simp
        have hi': "∀x. unat (j' - 1) < x ∧ x < ?M ⟶ p ≤ sint (?X ! x)"
        proof (intro allI impI)
          fix x assume x: "unat (j' - 1) < x ∧ x < ?M"
          then have "unat j' ≤ x" using j1' j0 by linarith
          then consider "x = unat j'" | "unat j' < x" by linarith
          then show "p ≤ sint (?X ! x)" by cases (use pj J(3) x in auto)
        qed
        show ?thesis unfolding J(1) apply runs_to_vcg
          using False cell_read_w[OF okt jl1] j1' J(2) hi' j0 by auto
      qed
    qed
    done
qed

lemma swap_state:
  fixes i j :: "64 word"
  assumes ok: "aok t b M" and il: "unat i < M" and jl: "unat j < M"
  defines "t2 ≡ heap_w32_update ((λh. h(cell b (uint j) := heap_w32 t (cell b (uint i)))) ∘
                  (λc. c(cell b (uint i) := c (cell b (uint j))))) t"
  shows "arr t2 b M = (arr t b M)[unat i := arr t b M ! unat j, unat j := arr t b M ! unat i] ∧ wupd b M t t2"
proof -
  let ?xs = "arr t b M"
  note ri = cell_read_w[OF ok il] and rj = cell_read_w[OF ok jl]
  define t1 where "t1 = heap_w32_update (λh. h(cell b (uint i) := ?xs ! unat j)) t"
  define t3 where "t3 = heap_w32_update (λh. h(cell b (uint j) := ?xs ! unat i)) t1"
  have e: "t2 = t3" unfolding t2_def t3_def t1_def using ri rj by (simp add: comp_def)
  have ok1: "aok t1 b M" using ok by (simp add: t1_def)
  have a3: "arr t3 b M = ?xs[unat i := ?xs ! unat j, unat j := ?xs ! unat i]"
    unfolding t3_def arr_write_w[OF ok1 jl] unfolding t1_def arr_write_w[OF ok il] by simp
  have w3: "wupd b M t t3"
    unfolding t3_def using wupd_trans[OF wupd_write_w[OF il] wupd_write_w[OF jl]] by (simp add: t1_def)
  show ?thesis using e a3 w3 by simp
qed

lemma part_swap:
  assumes ij: "i < j" "j < length X" and lo: "∀x<i. sint (X ! x) ≤ p" and xj: "sint (X ! j) ≤ p"
    and xi: "p ≤ sint (X ! i)" and hi: "∀x. j < x ∧ x < length X ⟶ p ≤ sint (X ! x)"
  shows "(∀x<Suc i. sint (X[i := X ! j, j := X ! i] ! x) ≤ p) ∧
         (∀x. j ≤ x ∧ x < length X ⟶ p ≤ sint (X[i := X ! j, j := X ! i] ! x)) ∧
         mset (X[i := X ! j, j := X ! i]) = mset X"
proof (intro conjI allI impI)
  fix x assume x: "x < Suc i"
  show "sint (X[i := X ! j, j := X ! i] ! x) ≤ p"
  proof (cases "x = i")
    case True then show ?thesis using ij xj by simp
  next
    case False then show ?thesis using ij x lo by (simp add: nth_list_update)
  qed
next
  fix x assume x: "j ≤ x ∧ x < length X"
  show "p ≤ sint (X[i := X ! j, j := X ! i] ! x)"
  proof (cases "x = j")
    case True then show ?thesis using ij xi by simp
  next
    case False then show ?thesis using ij x hi by (simp add: nth_list_update)
  qed
next
  show "mset (X[i := X ! j, j := X ! i]) = mset X" using ij by (simp add: mset_swap)
qed

definition sort_post :: "32 signed word ptr ⇒ nat ⇒ lifted_globals ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sort_post a n s r t ⟷ wupd a n s t ∧ mset (arr t a n) = mset (arr s a n) ∧
     (r = Result 0 ∨ (r = Result 1 ∧ asorted (arr t a n)))"

lemma literal_sort'_spec:
  "aok s a (unat nw) ⟹ literal_sort' a nw ∙ s ⦃sort_post a (unat nw) s⦄"
proof (induction "unat nw" arbitrary: a nw s rule: less_induct)
  case less
  let ?N = "unat nw"
  let ?orig = "arr s a ?N"
  have nb: "?N ≤ 2^62" using less(2) by (simp add: aok_def addr_card)
  define OI where "OI = (λ(r :: (8 word option, 32 signed word ptr × 64 word) exception_or_result) u.
      (∀b m. r = Result (b, m) ⟶ (∃off L C R. b = a +⇩p int off ∧ length L = off ∧ length C = unat m ∧
          arr u a ?N = L @ C @ R ∧ qsd ?orig L C R ∧ wupd a ?N s u)) ∧
      (∀e. r = Exn e ⟶ e = 0 ∧ wupd a ?N s u ∧ mset (arr u a ?N) = mset ?orig))"
  have OIr: "OI (Result (b', m')) ta"
    if "b' = a +⇩p int off'" "length L' = off'" "length C' = unat m'" "arr ta a ?N = L' @ C' @ R'"
       "qsd ?orig L' C' R'" "wupd a ?N s ta" for b' m' ta off' L' C' R'
    unfolding OI_def using that by simp blast
  have OIe: "OI (Exn 0) ta" if "wupd a ?N s ta" "mset (arr ta a ?N) = mset ?orig" for ta
    unfolding OI_def using that by simp
  show ?case
    apply (subst literal_sort'.simps)
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I=OI and R="measure (λ((b, m), u). unat m)"])
        apply simp
       subgoal unfolding OI_def using qsd_init[of ?orig]
         apply simp
         apply (rule exI[of _ 0], simp)
         apply (rule exI[of _ ?orig], simp)
         done
      subgoal premises P for bm u
      proof -
        obtain b m where bm: "bm = (b, m)" by (cases bm)
        obtain off L C R where O: "b = a +⇩p int off" "length L = off" "length C = unat m"
            "arr u a ?N = L @ C @ R" "qsd ?orig L C R" "wupd a ?N s u"
          using P(2) bm unfolding OI_def by blast
        have oku: "aok u a ?N" using wupd_aok[OF O(6)] less(2) by simp
        have okC: "aok u b (unat m)" unfolding O(1) by (rule seg_aok[OF O(4) O(2,3) oku])
        have Ce: "arr u b (unat m) = C" unfolding O(1) by (rule seg_arr[OF O(4) O(2,3)])
        show ?thesis
          unfolding bm
          supply runs_to_weaken[OF literal_selection_sort'_spec[OF okC], runs_to_vcg]
          apply simp
          apply runs_to_vcg
          subgoal premises Q for t
          proof -
            have W: "wupd a ?N u t ∧ arr t a ?N = L @ arr t (a +⇩p int off) (unat m) @ R"
              by (rule seg_update[OF O(4) O(2,3) oku]) (use Q O(1) in simp)
            have E: "asorted (L @ arr t b (unat m) @ R) ∧ mset (L @ arr t b (unat m) @ R) = mset ?orig"
              by (rule qsd_exit[OF O(5)]) (use Q Ce in simp_all)
            show ?thesis using W E wupd_trans[OF O(6)] O(1) by (simp add: sort_post_def)
          qed
          done
      qed
     subgoal for e u unfolding OI_def by (auto simp: sort_post_def)
    subgoal premises P for bm u
    proof -
      obtain b m where bm: "bm = (b, m)" by (cases bm)
      obtain off L C R where O: "b = a +⇩p int off" "length L = off" "length C = unat m"
          "arr u a ?N = L @ C @ R" "qsd ?orig L C R" "wupd a ?N s u"
        using P(2) bm unfolding OI_def by blast
      let ?M = "unat m"
      have m15: "15 < ?M" using P(1) bm by (simp add: word_less_nat_alt)
      have oku: "aok u a ?N" using wupd_aok[OF O(6)] less(2) by simp
      have okC: "aok u b ?M" unfolding O(1) by (rule seg_aok[OF O(4) O(2,3) oku])
      have Ce: "arr u b ?M = C" unfolding O(1) by (rule seg_arr[OF O(4) O(2,3)])
      have MN: "?M ≤ ?N" using arg_cong[OF O(4), of length] O(3) by simp
      have mb: "?M ≤ 2^62" using MN nb by simp
      have md: "unat (m div 2) < ?M" using m15 by (simp add: unat_div)
      note rp = cell_read_w[OF okC md]
      let ?pv = "sint (heap_w32 u (cell b (uint (m div 2))))"
      define base where "base = (λt. wupd b ?M u t ∧ mset (arr t b ?M) = mset C)"
      define part where "part = (λk t. (∀x<k. sint (arr t b ?M ! x) ≤ ?pv) ∧
                                       (∀x. k ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (arr t b ?M ! x)))"
      show ?thesis
        unfolding bm
        apply simp
        apply runs_to_vcg
        subgoal using rp by simp
        apply (rule runs_to_whileLoop_exn[where
            I="λr t. (∀i j. r = Result (i, j) ⟶ base t ∧ unat i ≤ unat j ∧ unat j ≤ ?M ∧
                        (∀x<unat i. sint (arr t b ?M ! x) ≤ ?pv) ∧
                        (∀x. unat j ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (arr t b ?M ! x))) ∧
                     (∀e. r = Exn e ⟶ (case e of Inl z ⇒ z = 0 ∧ base t | Inr i ⇒ base t ∧ unat i ≤ ?M ∧ part (unat i) t))"
            and R="measure (λ((i, j), t). unat j)"])
            apply simp
           subgoal using Ce by (simp add: base_def)
          apply simp
         subgoal premises Q for e t
         proof (cases e)
           case (Inl z)
           have z: "z = 0" "base t" using Q Inl by simp_all
           have T: "wupd a ?N u t ∧ arr t a ?N = L @ arr t b ?M @ R ∧ qsd ?orig L (arr t b ?M) R ∧ aok t a ?N"
             unfolding O(1) by (rule qs_base[OF O(4) O(2,3) O(5) oku]) (use z(2) O(1) in ‹simp_all add: base_def›)
           have ms: "mset (arr t a ?N) = mset ?orig" using T by (simp add: qsd_def)
           show ?thesis using Inl z wupd_trans[OF O(6)] T ms by (simp add: OI_def)
         next
           case (Inr i)
           have z: "base t" "unat i ≤ ?M" "part (unat i) t" using Q Inr by simp_all
           have T: "wupd a ?N u t ∧ arr t a ?N = L @ arr t b ?M @ R ∧ qsd ?orig L (arr t b ?M) R ∧ aok t a ?N"
             unfolding O(1) by (rule qs_base[OF O(4) O(2,3) O(5) oku]) (use z(1) O(1) in ‹simp_all add: base_def›)
           have pt: "∀x∈set (take (unat i) (arr t b ?M)). ∀y∈set (drop (unat i) (arr t b ?M)). sint x ≤ sint y"
             by (rule part_split[where p="?pv"]) (use z(3) in ‹simp_all add: part_def›)
           show ?thesis
           proof (cases "i = 0 ∨ m ≤ i")
             case True
             have ms: "mset (arr t a ?N) = mset ?orig" using T by (simp add: qsd_def)
             show ?thesis using Inr True wupd_trans[OF O(6)] T ms by (simp add: OI_def)
           next
             case False
             then have i0: "0 < unat i" "unat i < ?M" by (simp_all add: unat_gt_0 word_less_nat_alt word_not_le)
             have ims: "unat (m - i) = ?M - unat i" using False by (simp add: unat_sub word_not_le order_less_imp_le)
             have Te: "arr t a ?N = L @ arr t b ?M @ R" "qsd ?orig L (arr t b ?M) R" "aok t a ?N" using T by simp_all
             have okb: "aok t b ?M" unfolding O(1) by (rule seg_aok[OF Te(1)[unfolded O(1)] O(2) arr_len Te(3)])
             have IH1: "literal_sort' b i ∙ t ⦃sort_post b (unat i) t⦄"
               by (rule less(1)) (use i0 MN aok_sub[OF okb, of 0 "unat i"] in simp_all)
             have IH2: "literal_sort' (b +⇩p uint i) (m - i) ∙ t ⦃sort_post (b +⇩p uint i) (unat (m - i)) t⦄"
             proof (rule less(1))
               have bi: "b +⇩p uint i = b +⇩p int (unat i)" by (simp only: uint_nat)
               have ok2': "aok t (b +⇩p int (unat i)) (?M - unat i)" by (rule aok_sub[OF okb]) (use i0 in simp)
               show "aok t (b +⇩p uint i) (unat (m - i))" using ok2' unfolding ims bi .
               show "unat (m - i) < unat nw" using i0 MN ims by simp
             qed
             show ?thesis
               using False unfolding Inr
               supply runs_to_weaken[OF IH1, runs_to_vcg] runs_to_weaken[OF IH2, runs_to_vcg]
               apply simp
               apply runs_to_vcg
             proof -
               have bi': "b +⇩p uint i = a +⇩p int (off + unat i)" using O(1) by (simp only: uint_nat ptr_add_add_int of_nat_add)
               have wT: "wupd a ?N s t" using wupd_trans[OF O(6)] T by simp
               have Te1: "arr t a ?N = L @ arr t (a +⇩p int off) ?M @ R" using Te(1) O(1) by simp
               have Te2: "qsd ?orig L (arr t (a +⇩p int off) ?M) R" using Te(2) O(1) by simp
               have pt': "∀x∈set (take (unat i) (arr t (a +⇩p int off) ?M)). ∀y∈set (drop (unat i) (arr t (a +⇩p int off) ?M)). sint x ≤ sint y"
                 using pt O(1) by simp
               have il: "unat i ≤ ?M" using i0 by simp
               show "OI (Exn 0) ta" if "sort_post b (unat i) t (Result v) ta" for v ta
               proof -
                 have w: "wupd (a +⇩p int (off + 0)) (unat i) t ta"
                   "mset (arr ta (a +⇩p int (off + 0)) (unat i)) = mset (arr t (a +⇩p int (off + 0)) (unat i))"
                   using that O(1) by (simp_all add: sort_post_def)
                 note A = qs_any[OF Te1 O(2) arr_len Te2 Te(3) _ w] 
                 show ?thesis using A il wupd_trans[OF wT] by (intro OIe) simp_all
               qed
               show "OI (Result (b +⇩p uint i, m - i)) ta" if "sort_post b (unat i) t (Result v) ta" "v ≠ 0" for v ta
               proof -
                 have w: "wupd (a +⇩p int off) (unat i) t ta" "asorted (arr ta (a +⇩p int off) (unat i))"
                   "mset (arr ta (a +⇩p int off) (unat i)) = mset (arr t (a +⇩p int off) (unat i))"
                   using that O(1) by (auto simp: sort_post_def)
                 note A = qs_left[OF Te1 O(2) arr_len Te2 Te(3) pt' il w]
                 show ?thesis
                   by (rule OIr[OF bi' _ _ conjunct1[OF conjunct2[OF A]] conjunct2[OF conjunct2[OF A]]])
                      (use O(2) ims wupd_trans[OF wT] A in simp_all)
               qed
               show "unat (m - i) < unat m" using ims i0 by simp
               show "OI (Exn 0) ta" if "sort_post (b +⇩p uint i) (unat (m - i)) t (Result v) ta" for v ta
               proof -
                 have w: "wupd (a +⇩p int (off + unat i)) (?M - unat i) t ta"
                   "mset (arr ta (a +⇩p int (off + unat i)) (?M - unat i)) = mset (arr t (a +⇩p int (off + unat i)) (?M - unat i))"
                   using that bi' ims by (simp_all add: sort_post_def)
                 note A = qs_any[OF Te1 O(2) arr_len Te2 Te(3) _ w]
                 show ?thesis using A il wupd_trans[OF wT] by (intro OIe) simp_all
               qed
               show "OI (Result (b, i)) ta" if "sort_post (b +⇩p uint i) (unat (m - i)) t (Result v) ta" "v ≠ 0" for v ta
               proof -
                 have w: "wupd (a +⇩p int (off + unat i)) (?M - unat i) t ta"
                   "asorted (arr ta (a +⇩p int (off + unat i)) (?M - unat i))"
                   "mset (arr ta (a +⇩p int (off + unat i)) (?M - unat i)) = mset (arr t (a +⇩p int (off + unat i)) (?M - unat i))"
                   using that bi' ims by (auto simp: sort_post_def)
                 note A = qs_right[OF Te1 O(2) arr_len Te2 Te(3) pt' il w]
                 show ?thesis
                   by (rule OIr[OF O(1) O(2) _ conjunct1[OF conjunct2[OF A]] conjunct2[OF conjunct2[OF A]]])
                      (use il wupd_trans[OF wT] A in simp_all)
               qed
               show "unat i < unat m" using i0 by simp
             qed
           qed
         qed
        subgoal premises Q for ij t
        proof -
          obtain i j where ij: "ij = (i, j)" by (cases ij)
          let ?X = "arr t b ?M"
          have Pi: "base t" "unat i ≤ unat j" "unat j ≤ ?M" "∀x<unat i. sint (?X ! x) ≤ ?pv"
            "∀x. unat j ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)" using Q(2) ij by simp_all
          have okt: "aok t b ?M" using wupd_aok[of b ?M u t ?M] Pi(1) okC by (simp add: base_def)
          have iM: "unat i ≤ ?M" using Pi(2,3) by simp
          show ?thesis
            unfolding ij apply simp
            apply runs_to_vcg
            subgoal using cell_read_w[OF okt, of i] by (simp add: word_less_nat_alt)
            subgoal premises R
              apply (rule runs_to_whileLoop_res'[where
                  I="λ(i', r') t'. t' = t ∧ unat i ≤ unat i' ∧ unat i' ≤ ?M ∧ (∀x<unat i'. sint (?X ! x) ≤ ?pv) ∧
                                   (r' ≠ 0) = (i' < m ∧ sint (?X ! unat i') < ?pv)" and
                  R="measure (λ((i', r'), t'). ?M - unat i')"])
                 apply simp
                subgoal using R iM Pi(4) cell_read_w[OF okt, of i] by (auto simp: word_less_nat_alt)
               subgoal premises S for ir t'
               proof -
                 obtain i' r' where ir: "ir = (i', r')" by (cases ir)
                 have S': "t' = t" "unat i ≤ unat i'" "unat i' ≤ ?M" "∀x<unat i'. sint (?X ! x) ≤ ?pv"
                   "i' < m ⟶ ?pv ≤ sint (?X ! unat i')" using S ir by auto
                 have bt: "base t" by (rule Pi(1))
                 have jM: "unat j ≤ ?M" by (rule Pi(3))
                 show ?thesis
                   unfolding ir S'(1) apply simp
                   apply runs_to_vcg
                     subgoal using bt by simp
                    subgoal premises J1
                    proof -
                      have "0 < unat j" using J1 by (simp add: unat_gt_0)
                      then show ?thesis using cell_read_w[OF okt, of "j - 1"] jM J1 by (simp add: unat_minus_one)
                    qed
                   subgoal premises J0
                     apply (rule runs_to_whileLoop_exn[where
                         I="λr t'. t' = t ∧ (∀j'. r = Result j' ⟶ unat j' < unat j ∧
                                  (∀x. unat j' < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x))) ∧ (∀e. r = Exn e ⟶ e = Inl 0)" and
                         R="measure (λ(j', t'). unat j')"])
                         apply simp
                        subgoal
                        proof -
                          have j0: "0 < unat j" using J0 by (simp add: unat_gt_0)
                          then show ?thesis using J0 Pi(5) by (auto simp: unat_minus_one)
                        qed
                       subgoal premises T for j' t''
                       proof -
                         have T': "t'' = t" "unat j' < unat j" "∀x. unat j' < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                           using T by auto
                         have jl': "unat j' < ?M" using T'(2) jM by simp
                         note rj = cell_read_w[OF okt jl']
                         have xj: "sint (?X ! unat j') ≤ ?pv" using T(1) rj T'(1) by simp
                         have il': "i' < m ⟹ unat i' < ?M" by (simp add: word_less_nat_alt)
                         have pt: "part (unat i') t" if "j' ≤ i'" "i' < m"
                         proof -
                           have "∀x. unat i' ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                           proof (intro allI impI)
                             fix x assume x: "unat i' ≤ x ∧ x < ?M"
                             consider "x = unat i'" | "unat i' < x" using x by linarith
                             then show "?pv ≤ sint (?X ! x)"
                               by cases (use S'(5) that T'(3) x in ‹auto simp: word_le_nat_alt›)
                           qed
                           then show ?thesis using S'(4) by (simp add: part_def)
                         qed
                         have sw: "base t2 ∧ unat (i' + 1) ≤ unat j' ∧ unat j' ≤ ?M ∧
                               (∀x<unat (i' + 1). sint (arr t2 b ?M ! x) ≤ ?pv) ∧
                               (∀x. unat j' ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (arr t2 b ?M ! x))"
                           if lt: "¬ j' ≤ i'" "i' < m" and t2: "t2 = heap_w32_update ((λh. h(cell b (uint j') := heap_w32 t (cell b (uint i')))) ∘
                                    (λc. c(cell b (uint i') := c (cell b (uint j'))))) t" for t2
                         proof -
                           have ij: "unat i' < unat j'" using lt(1) by (simp add: word_le_nat_alt)
                           note SW = swap_state[OF okt il'[OF lt(2)] jl', folded t2]
                           note PS = part_swap[OF ij, of ?X ?pv, simplified, OF jl' S'(4) xj S'(5)[rule_format, OF lt(2)] T'(3)]
                           have i1: "unat (i' + 1) = Suc (unat i')" by (rule unat_inc64) (use jl' ij mb in simp)
                           show ?thesis using SW PS Pi(1) i1 ij jl' wupd_trans[of b ?M u t t2]
                             by (simp add: base_def)
                         qed
                         show ?thesis
                           unfolding T'(1) apply simp apply runs_to_vcg
                           using bt pt sw[OF _ _ refl] il' jl' cell_read_w[OF okt jl'] T'(2) S'(3)
                           by (auto simp: word_not_le dest: cell_read_w[OF okt, of i', THEN conjunct1])
                       qed
                      subgoal using bt by auto
                     subgoal premises P for j' t'
                     proof -
                       have J: "t' = t" "unat j' < unat j" "∀x. unat j' < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                         "?pv < sint (heap_w32 t (cell b (uint j')))" using P by auto
                       have jl: "unat j' < ?M" using J(2) jM by simp
                       note rj = cell_read_w[OF okt jl]
                       show ?thesis
                       proof (cases "j' = 0")
                         case True then show ?thesis unfolding J(1) by runs_to_vcg simp_all
                       next
                         case False
                         have j1': "unat (j' - 1) = unat j' - 1" using False by (simp add: unat_minus_one)
                         have jl1: "unat (j' - 1) < ?M" using j1' jl by simp
                         have j0: "0 < unat j'" using False by (simp add: unat_gt_0)
                         have pj: "?pv ≤ sint (?X ! unat j')" using J(4) rj by simp
                         have hi': "∀x. unat (j' - 1) < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                         proof (intro allI impI)
                           fix x assume x: "unat (j' - 1) < x ∧ x < ?M"
                           then have "unat j' ≤ x" using j1' j0 by linarith
                           then consider "x = unat j'" | "unat j' < x" by linarith
                           then show "?pv ≤ sint (?X ! x)" by cases (use pj J(3) x in auto)
                         qed
                         show ?thesis unfolding J(1) apply runs_to_vcg
                           using False cell_read_w[OF okt jl1] j1' J(2) hi' j0 by auto
                       qed
                     qed
                   done
                 done
               qed
              subgoal premises S for ir t'
              proof -
                obtain i' r' where ir: "ir = (i', r')" by (cases ir)
                have J: "t' = t" "unat i ≤ unat i'" "unat i' ≤ ?M" "∀x<unat i'. sint (?X ! x) ≤ ?pv"
                  "i' < m" "sint (?X ! unat i') < ?pv" using S ir by (simp_all add: word_less_nat_alt)
                have il: "unat i' < ?M" using J(5) by (simp add: word_less_nat_alt)
                have i1: "unat (i' + 1) = Suc (unat i')" by (rule unat_inc64) (use il mb in simp)
                have lo': "∀x<Suc (unat i'). sint (?X ! x) ≤ ?pv" using J(4) J(6) by (auto simp: less_Suc_eq)
                show ?thesis
                  unfolding ir J(1) apply simp apply runs_to_vcg
                  using cell_read_w[OF okt, of "i' + 1"] i1 il J(2) lo' by (auto simp: word_less_nat_alt)
              qed
              done
            subgoal premises R
              apply (rule runs_to_whileLoop_res'[where
                  I="λ(i', r') t'. t' = t ∧ unat i ≤ unat i' ∧ unat i' ≤ ?M ∧ (∀x<unat i'. sint (?X ! x) ≤ ?pv) ∧
                                   (r' ≠ 0) = (i' < m ∧ sint (?X ! unat i') < ?pv)" and
                  R="measure (λ((i', r'), t'). ?M - unat i')"])
                 apply simp
                subgoal using R iM Pi(4) cell_read_w[OF okt, of i] by (auto simp: word_less_nat_alt)
               subgoal premises S for ir t'
               proof -
                 obtain i' r' where ir: "ir = (i', r')" by (cases ir)
                 have S': "t' = t" "unat i ≤ unat i'" "unat i' ≤ ?M" "∀x<unat i'. sint (?X ! x) ≤ ?pv"
                   "i' < m ⟶ ?pv ≤ sint (?X ! unat i')" using S ir by auto
                 have bt: "base t" by (rule Pi(1))
                 have jM: "unat j ≤ ?M" by (rule Pi(3))
                 show ?thesis
                   unfolding ir S'(1) apply simp
                   apply runs_to_vcg
                     subgoal using bt by simp
                    subgoal premises J1
                    proof -
                      have "0 < unat j" using J1 by (simp add: unat_gt_0)
                      then show ?thesis using cell_read_w[OF okt, of "j - 1"] jM J1 by (simp add: unat_minus_one)
                    qed
                   subgoal premises J0
                     apply (rule runs_to_whileLoop_exn[where
                         I="λr t'. t' = t ∧ (∀j'. r = Result j' ⟶ unat j' < unat j ∧
                                  (∀x. unat j' < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x))) ∧ (∀e. r = Exn e ⟶ e = Inl 0)" and
                         R="measure (λ(j', t'). unat j')"])
                         apply simp
                        subgoal
                        proof -
                          have j0: "0 < unat j" using J0 by (simp add: unat_gt_0)
                          then show ?thesis using J0 Pi(5) by (auto simp: unat_minus_one)
                        qed
                       subgoal premises T for j' t''
                       proof -
                         have T': "t'' = t" "unat j' < unat j" "∀x. unat j' < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                           using T by auto
                         have jl': "unat j' < ?M" using T'(2) jM by simp
                         note rj = cell_read_w[OF okt jl']
                         have xj: "sint (?X ! unat j') ≤ ?pv" using T(1) rj T'(1) by simp
                         have il': "i' < m ⟹ unat i' < ?M" by (simp add: word_less_nat_alt)
                         have pt: "part (unat i') t" if "j' ≤ i'" "i' < m"
                         proof -
                           have "∀x. unat i' ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                           proof (intro allI impI)
                             fix x assume x: "unat i' ≤ x ∧ x < ?M"
                             consider "x = unat i'" | "unat i' < x" using x by linarith
                             then show "?pv ≤ sint (?X ! x)"
                               by cases (use S'(5) that T'(3) x in ‹auto simp: word_le_nat_alt›)
                           qed
                           then show ?thesis using S'(4) by (simp add: part_def)
                         qed
                         have sw: "base t2 ∧ unat (i' + 1) ≤ unat j' ∧ unat j' ≤ ?M ∧
                               (∀x<unat (i' + 1). sint (arr t2 b ?M ! x) ≤ ?pv) ∧
                               (∀x. unat j' ≤ x ∧ x < ?M ⟶ ?pv ≤ sint (arr t2 b ?M ! x))"
                           if lt: "¬ j' ≤ i'" "i' < m" and t2: "t2 = heap_w32_update ((λh. h(cell b (uint j') := heap_w32 t (cell b (uint i')))) ∘
                                    (λc. c(cell b (uint i') := c (cell b (uint j'))))) t" for t2
                         proof -
                           have ij: "unat i' < unat j'" using lt(1) by (simp add: word_le_nat_alt)
                           note SW = swap_state[OF okt il'[OF lt(2)] jl', folded t2]
                           note PS = part_swap[OF ij, of ?X ?pv, simplified, OF jl' S'(4) xj S'(5)[rule_format, OF lt(2)] T'(3)]
                           have i1: "unat (i' + 1) = Suc (unat i')" by (rule unat_inc64) (use jl' ij mb in simp)
                           show ?thesis using SW PS Pi(1) i1 ij jl' wupd_trans[of b ?M u t t2]
                             by (simp add: base_def)
                         qed
                         show ?thesis
                           unfolding T'(1) apply simp apply runs_to_vcg
                           using bt pt sw[OF _ _ refl] il' jl' cell_read_w[OF okt jl'] T'(2) S'(3)
                           by (auto simp: word_not_le dest: cell_read_w[OF okt, of i', THEN conjunct1])
                       qed
                      subgoal using bt by auto
                     subgoal premises P for j' t'
                     proof -
                       have J: "t' = t" "unat j' < unat j" "∀x. unat j' < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                         "?pv < sint (heap_w32 t (cell b (uint j')))" using P by auto
                       have jl: "unat j' < ?M" using J(2) jM by simp
                       note rj = cell_read_w[OF okt jl]
                       show ?thesis
                       proof (cases "j' = 0")
                         case True then show ?thesis unfolding J(1) by runs_to_vcg simp_all
                       next
                         case False
                         have j1': "unat (j' - 1) = unat j' - 1" using False by (simp add: unat_minus_one)
                         have jl1: "unat (j' - 1) < ?M" using j1' jl by simp
                         have j0: "0 < unat j'" using False by (simp add: unat_gt_0)
                         have pj: "?pv ≤ sint (?X ! unat j')" using J(4) rj by simp
                         have hi': "∀x. unat (j' - 1) < x ∧ x < ?M ⟶ ?pv ≤ sint (?X ! x)"
                         proof (intro allI impI)
                           fix x assume x: "unat (j' - 1) < x ∧ x < ?M"
                           then have "unat j' ≤ x" using j1' j0 by linarith
                           then consider "x = unat j'" | "unat j' < x" by linarith
                           then show "?pv ≤ sint (?X ! x)" by cases (use pj J(3) x in auto)
                         qed
                         show ?thesis unfolding J(1) apply runs_to_vcg
                           using False cell_read_w[OF okt jl1] j1' J(2) hi' j0 by auto
                       qed
                     qed
                   done
                 done
               qed
              subgoal premises S for ir t'
              proof -
                obtain i' r' where ir: "ir = (i', r')" by (cases ir)
                have J: "t' = t" "unat i ≤ unat i'" "unat i' ≤ ?M" "∀x<unat i'. sint (?X ! x) ≤ ?pv"
                  "i' < m" "sint (?X ! unat i') < ?pv" using S ir by (simp_all add: word_less_nat_alt)
                have il: "unat i' < ?M" using J(5) by (simp add: word_less_nat_alt)
                have i1: "unat (i' + 1) = Suc (unat i')" by (rule unat_inc64) (use il mb in simp)
                have lo': "∀x<Suc (unat i'). sint (?X ! x) ≤ ?pv" using J(4) J(6) by (auto simp: less_Suc_eq)
                show ?thesis
                  unfolding ir J(1) apply simp apply runs_to_vcg
                  using cell_read_w[OF okt, of "i' + 1"] i1 il J(2) lo' by (auto simp: word_less_nat_alt)
              qed
              done
            done
        qed
        done
    qed
    done
qed

section ‹Allocation of the stored clause›

lemma slot_at:
  assumes "arena_wf B" "s ∈ set (a_slots B)"
  shows "a_slots B ! aidx B (s_ref s) = s"
proof -
  obtain j where j: "j < length (a_slots B)" "s = a_slots B ! j" using assms(2) by (auto simp: in_set_conv_nth)
  have r: "s_ref s ∈ arefs B" using assms(2) by (simp add: arefs_def)
  note A = aidx_props[OF assms(1) r]
  have "aidx B (s_ref s) = j"
    using distinct_map_nth_inj[OF arena_refs_distinct[OF assms(1)] A(1) j(1)] A(2) j(2) by simp
  then show ?thesis using j(2) by simp
qed

lemma new_ref_fresh':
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

lemma inp_alloc_aalloc:
  assumes wf: "arena_wf A" and ok: "Arena.alloc_ok A Ks False"
  shows "inp_alloc_ok A (aalloc A Ks False) (of_nat (a_words A)) Ks"
proof -
  let ?A = "aalloc A Ks False" and ?S = "new_slot A Ks False" and ?r = "of_nat (a_words A) :: 32 word"
  have W: "arena_wf ?A" by (rule arena_wf_alloc[OF wf ok])
  have sl: "a_slots ?A = a_slots A @ [?S]" by (simp add: aalloc_def)
  have Sin: "?S ∈ set (a_slots ?A)" using sl by simp
  have Sr: "s_ref ?S = ?r" by (simp add: new_slot_def)
  have Sat: "a_slots ?A ! aidx ?A ?r = ?S" using slot_at[OF W Sin] Sr by simp
  have cS: "aclause ?A ?r = new_clause Ks (alloc_x A False) False" using Sat by (simp add: aclause_def new_slot_def)
  have ar: "arefs ?A = insert ?r (arefs A)" using sl Sr by (auto simp: arefs_def)
  have old: "aclause ?A r' = aclause A r' ∧ alive ?A r' = alive A r'" if r': "r' ∈ arefs A" for r'
  proof -
    obtain t where t: "t ∈ set (a_slots A)" "r' = s_ref t" using r' by (auto simp: arefs_def)
    have tA: "t ∈ set (a_slots ?A)" using t(1) sl by simp
    have e1: "a_slots ?A ! aidx ?A r' = t" using slot_at[OF W tA] t(2) by simp
    have e2: "a_slots A ! aidx A r' = t" using slot_at[OF wf t(1)] t(2) by simp
    have "r' ∈ arefs ?A" using ar r' by simp
    then show ?thesis using e1 e2 r' by (simp add: aclause_def alive_def)
  qed
  show ?thesis
    unfolding inp_alloc_ok_def
    using W new_ref_fresh'[OF wf] ar old cS Sat sl
    by (auto simp: aalloc_def alive_def new_clause_def new_slot_def)
qed

section ‹The caller's literal vector and the sort›

abbreviation ldata :: "lifted_globals ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr" where
  "ldata s v ≡ MsIntVec_C.data_C (heap_MsIntVec_C s v)"

lemma irep_aok:
  assumes ir: "irep s v L"
  shows "aok s (ldata s v) (length L)"
proof -
  have r: "int.rep s v (map word_of_int L)" using ir by (simp add: irep_def)
  have l: "length L ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))" using int.rep_cap[OF r] by simp
  have b: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) * 4 ≤ addr_card" using int.rep_bound[OF r] by simp
  show ?thesis unfolding aok_def using l b int.rep_cell_valid[OF r] by (auto intro: order_trans)
qed

lemma irep_arr:
  assumes ir: "irep s v L"
  shows "arr s (ldata s v) (length L) = map word_of_int L" "map sint (arr s (ldata s v) (length L)) = L"
proof -
  have r: "int.rep s v (map word_of_int L)" and rg: "irange L" using ir by (simp_all add: irep_def)
  show a: "arr s (ldata s v) (length L) = map word_of_int L"
    by (rule nth_equalityI) (use int.rep_cell_val[OF r] in ‹simp_all add: arr_nth›)
  have "sint (word_of_int x :: 32 word) = x" if "x ∈ set L" for x
    using rg that by (auto simp: irange_def intro!: sint_of_int_eq)
  then show "map sint (arr s (ldata s v) (length L)) = L" unfolding a by (simp add: map_idI)
qed

lemma irep_wupd:
  assumes ir: "irep s v L" and w: "wupd (ldata s v) (length L) s t"
    and ms: "mset (arr t (ldata s v) (length L)) = mset (arr s (ldata s v) (length L))"
  shows "irep t v (map sint (arr t (ldata s v) (length L))) ∧ int.fp t v = int.fp s v ∧ ldata t v = ldata s v ∧
         mset (map sint (arr t (ldata s v) (length L))) = mset L"
proof -
  have r: "int.rep s v (map word_of_int L)" and rg: "irange L" using ir by (simp_all add: irep_def)
  obtain h where t: "t = heap_w32_update (λ_. h) s" using w by (auto simp: wupd_def)
  let ?W = "arr t (ldata s v) (length L)"
  have st: "heap_MsIntVec_C t = heap_MsIntVec_C s" using t by simp
  have ms': "mset (map sint ?W) = mset L" using ms irep_arr(2)[OF ir] by (metis mset_map)
  have sl: "set (map sint ?W) = set L" using ms' by (metis set_mset_mset)
  have rg': "irange (map sint ?W)" using rg sl by (simp add: irange_def)
  have wi: "map word_of_int (map sint ?W) = ?W" by (simp add: map_idI)
  have R: "int.rep t v ?W ∧ int.blk t v = int.blk s v ∧ int.fp t v = int.fp s v"
    by (rule int.rep_update[OF r]) (use t st int.rep_len[OF r] int.rep_cap[OF r] in ‹simp_all add: arr_nth›)
  show ?thesis using R rg' wi st ms' by (simp add: irep_def)
qed

end
