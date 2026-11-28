(* MsRefQueue (c/minisat_queue.c): the ring-buffer reference queue, the CRef
   specialization of mtl/Queue.h.  SIMP_PLAN WP2.
   queue_rep s q xs relates the struct at q (buffer vector, first, end) to the
   list xs of queued references, oldest first.  The buffer's logical size n is
   the ring size; the cell at end is always unused (|xs| < n).  The released /
   never-allocated state (n = 0, first = end = 0) is also represented, by []. *)
theory Queue
  imports "MiniSat_AC2.Vectors_Extra" "MiniSat_AC2.Arena" "MiniSat_AC2.Heap_Rep"
begin

section ‹Ring arithmetic›

text ‹‹qlen n f e›: number of queued elements (‹ms_queue_size›); ‹qidx n f i›:
  buffer position of the ‹i›-th element (‹queue_index›).›
definition qlen :: "nat ⇒ nat ⇒ nat ⇒ nat" where
  "qlen n f e ≡ if f ≤ e then e - f else n - f + e"

definition qidx :: "nat ⇒ nat ⇒ nat ⇒ nat" where
  "qidx n f i ≡ if i < n - f then f + i else i - (n - f)"

definition qinv :: "nat ⇒ nat ⇒ nat ⇒ bool" where
  "qinv n f e ≡ if n = 0 then f = 0 ∧ e = 0 else f < n ∧ e < n"

definition qlist :: "'a list ⇒ nat ⇒ nat ⇒ 'a list" where
  "qlist B f e ≡ map (λi. B ! qidx (length B) f i) [0..<qlen (length B) f e]"

lemma qlen_lt: "qinv n f e ⟹ 0 < n ⟹ qlen n f e < n"
  by (auto simp: qinv_def qlen_def)

lemma qlen_zero: "qinv 0 f e ⟹ qlen 0 f e = 0"
  by (simp add: qinv_def qlen_def)

lemma qlen_le: "qinv n f e ⟹ qlen n f e ≤ n"
  by (cases "n = 0") (auto simp: qlen_zero dest: qlen_lt)

lemma qidx_lt: "f < n ⟹ i < n ⟹ qidx n f i < n"
  by (auto simp: qidx_def)

lemma qidx_inj: "f < n ⟹ i < n ⟹ j < n ⟹ qidx n f i = qidx n f j ⟹ i = j"
  by (auto simp: qidx_def split: if_splits)

lemma length_qlist[simp]: "length (qlist B f e) = qlen (length B) f e"
  by (simp add: qlist_def)

lemma nth_qlist: "i < qlen (length B) f e ⟹ qlist B f e ! i = B ! qidx (length B) f i"
  by (simp add: qlist_def)

lemma qlist_nil_iff: "qinv n f e ⟹ n = length B ⟹ qlist B f e = [] ⟷ f = e"
  by (auto simp: qlist_def qlen_def qinv_def split: if_splits)

lemma qlist_set:
  assumes "qinv (length B) f e" "i < qlen (length B) f e"
  shows "qlist (B[qidx (length B) f i := v]) f e = (qlist B f e)[i := v]"
proof -
  let ?n = "length B"
  have n: "0 < ?n" using assms by (cases "?n = 0") (auto simp: qlen_zero)
  have l: "qlen ?n f e < ?n" using qlen_lt[OF assms(1) n] .
  have f: "f < ?n" using assms(1) n by (simp add: qinv_def)
  show ?thesis
  proof (rule nth_equalityI)
    show "length (qlist (B[qidx ?n f i := v]) f e) = length ((qlist B f e)[i := v])" by simp
  next
    fix j assume j: "j < length (qlist (B[qidx ?n f i := v]) f e)"
    then have j': "j < qlen ?n f e" by simp
    show "qlist (B[qidx ?n f i := v]) f e ! j = (qlist B f e)[i := v] ! j"
    proof (cases "j = i")
      case True then show ?thesis using j' qidx_lt[OF f, of i] l by (simp add: nth_qlist)
    next
      case False
      then have "qidx ?n f j ≠ qidx ?n f i" using qidx_inj[OF f, of j i] j' assms(2) l by auto
      then show ?thesis using j' False by (simp add: nth_qlist)
    qed
  qed
qed

lemma qlist_pop:
  assumes inv: "qinv (length B) f e" and ne: "f ≠ e"
  shows "qinv (length B) (if Suc f = length B then 0 else Suc f) e ∧
         qlist B (if Suc f = length B then 0 else Suc f) e = tl (qlist B f e)"
proof -
  let ?n = "length B" let ?f' = "if Suc f = ?n then 0 else Suc f"
  have n: "0 < ?n" using inv ne by (auto simp: qinv_def)
  have fe: "f < ?n" "e < ?n" using inv n by (auto simp: qinv_def)
  have i': "qinv ?n ?f' e" using fe by (auto simp: qinv_def)
  have len: "qlen ?n ?f' e = qlen ?n f e - 1" using fe ne by (auto simp: qlen_def)
  have pos: "0 < qlen ?n f e" using fe ne by (auto simp: qlen_def)
  have ix: "⋀j. j < qlen ?n ?f' e ⟹ qidx ?n ?f' j = qidx ?n f (Suc j)"
    using fe ne by (auto simp: qidx_def qlen_def)
  have "qlist B ?f' e = tl (qlist B f e)"
  proof (rule nth_equalityI)
    show "length (qlist B ?f' e) = length (tl (qlist B f e))" using len by simp
  next
    fix j assume "j < length (qlist B ?f' e)"
    then have j: "j < qlen ?n ?f' e" by simp
    then show "qlist B ?f' e ! j = tl (qlist B f e) ! j"
      using len pos ix[OF j] by (simp add: nth_qlist nth_tl)
  qed
  then show ?thesis using i' by simp
qed

lemma qlist_push:
  assumes inv: "qinv (length B) f e" and n: "0 < length B"
  assumes nx: "nx = (if Suc e = length B then 0 else Suc e)" "nx ≠ f"
  shows "qinv (length B) f nx ∧ e < length B ∧ qlist (B[e := v]) f nx = qlist B f e @ [v]"
proof -
  let ?n = "length B"
  have fe: "f < ?n" "e < ?n" using inv n by (auto simp: qinv_def)
  have i': "qinv ?n f nx" using fe nx by (auto simp: qinv_def)
  have len: "qlen ?n f nx = Suc (qlen ?n f e)" using fe nx by (auto simp: qlen_def)
  have l: "qlen ?n f e < ?n" by (rule qlen_lt[OF inv n])
  have last: "qidx ?n f (qlen ?n f e) = e" using fe by (auto simp: qidx_def qlen_def)
  have ix: "⋀j. j < Suc (qlen ?n f e) ⟹ qidx ?n f j = qidx ?n f j" by simp
  have "qlist (B[e := v]) f nx = qlist B f e @ [v]"
  proof (rule nth_equalityI)
    show "length (qlist (B[e := v]) f nx) = length (qlist B f e @ [v])" using len by simp
  next
    fix j assume "j < length (qlist (B[e := v]) f nx)"
    then have j: "j < Suc (qlen ?n f e)" using len by simp
    show "qlist (B[e := v]) f nx ! j = (qlist B f e @ [v]) ! j"
    proof (cases "j = qlen ?n f e")
      case True then show ?thesis using len last fe by (simp add: nth_qlist nth_append)
    next
      case False
      then have jl: "j < qlen ?n f e" using j by simp
      have "qidx ?n f j ≠ e" using qidx_inj[OF fe(1), of j "qlen ?n f e"] jl l last by auto
      then show ?thesis using jl len by (simp add: nth_qlist nth_append)
    qed
  qed
  then show ?thesis using i' fe by simp
qed

lemma qlist_full:
  assumes "qinv n f e" "0 < n" "(if Suc e = n then 0 else Suc e) = f"
  shows "qlen n f e = n - 1"
  using assms by (auto simp: qinv_def qlen_def split: if_splits)

lemma qlist_grown:
  assumes "Suc (length xs) < length B'" "∀j ≤ length xs. B' ! j = (xs @ [v]) ! j"
  shows "qinv (length B') 0 (Suc (length xs)) ∧ qlist B' 0 (Suc (length xs)) = xs @ [v]"
proof -
  have "qlist B' 0 (Suc (length xs)) = xs @ [v]"
  proof (rule nth_equalityI)
    show "length (qlist B' 0 (Suc (length xs))) = length (xs @ [v])" by (simp add: qlen_def)
  next
    fix i assume "i < length (qlist B' 0 (Suc (length xs)))"
    then have i: "i ≤ length xs" by (simp add: qlen_def)
    then have "qlist B' 0 (Suc (length xs)) ! i = B' ! i"
      using assms(1) by (subst nth_qlist) (simp_all add: qlen_def qidx_def)
    then show "qlist B' 0 (Suc (length xs)) ! i = (xs @ [v]) ! i" using assms(2) i by simp
  qed
  moreover have "B' ≠ []" using assms(1) by auto
  ultimately show ?thesis using assms by (simp add: qinv_def)
qed

lemma qlist_00[simp]: "qlist B 0 0 = []"
  by (simp add: qlist_def qlen_def)

lemma qinv_00[simp]: "qinv n 0 0"
  by (simp add: qinv_def)

text ‹Word-level forms of the C expressions.›
lemma qsize_word:
  fixes sz fi en :: "64 word"
  assumes "qinv (unat sz) (unat fi) (unat en)"
  shows "unat (if fi ≤ en then en - fi else sz - fi + en) = qlen (unat sz) (unat fi) (unat en)"
proof (cases "fi ≤ en")
  case True then show ?thesis by (simp add: unat_sub qlen_def word_le_nat_alt)
next
  case False
  then have fe: "unat en < unat fi" by (simp add: word_le_nat_alt)
  have fs: "unat fi < unat sz" using assms fe by (auto simp: qinv_def split: if_splits)
  have d: "unat (sz - fi) = unat sz - unat fi" using fs by (simp add: unat_sub word_le_nat_alt)
  have "unat (sz - fi + en) = unat sz - unat fi + unat en"
    using d fs fe unat_lt2p[of sz] by (subst unat_add_lem[THEN iffD1]) simp_all
  then show ?thesis using False fe by (simp add: qlen_def word_le_nat_alt)
qed

lemma qidx_word:
  fixes sz fi i :: "64 word"
  assumes "unat fi < unat sz"
  shows "unat (if i < sz - fi then fi + i else i - (sz - fi)) = qidx (unat sz) (unat fi) (unat i)"
proof -
  have d: "unat (sz - fi) = unat sz - unat fi" using assms by (simp add: unat_sub word_le_nat_alt)
  show ?thesis
  proof (cases "i < sz - fi")
    case True
    then have "unat i < unat sz - unat fi" using d by (simp add: word_less_nat_alt)
    moreover have "unat (fi + i) = unat fi + unat i"
      using calculation assms unat_lt2p[of sz] by (subst unat_add_lem[THEN iffD1]) simp_all
    ultimately show ?thesis using True by (simp add: qidx_def)
  next
    case False
    then have "¬ unat i < unat sz - unat fi" using d by (simp add: word_less_nat_alt)
    moreover have "unat (i - (sz - fi)) = unat i - (unat sz - unat fi)"
      using calculation d by (simp add: unat_sub word_le_nat_alt)
    ultimately show ?thesis using False by (simp add: qidx_def)
  qed
qed


section ‹The ‹MsRefQueue› struct›

abbreviation qb :: "MsRefQueue_C ptr ⇒ MsCRefVec_C ptr" where
  "qb q ≡ PTR(MsCRefVec_C) &(q→[''buffer_C''])"

abbreviation (input) qfirst :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 64 word" where
  "qfirst s q ≡ first_C (dedicated_heap_MsRefQueue_C s q)"
abbreviation (input) qend :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 64 word" where
  "qend s q ≡ end_C (dedicated_heap_MsRefQueue_C s q)"
abbreviation (input) qdata :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word ptr" where
  "qdata s q ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (qb q))"
abbreviation (input) qsize :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 64 word" where
  "qsize s q ≡ MsCRefVec_C.size_C (heap_MsCRefVec_C s (qb q))"
abbreviation (input) qcap :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 64 word" where
  "qcap s q ≡ MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (qb q))"

lemma qb_span: "ptr_span (qb q) ⊆ ptr_span q"
  using field_lvalue_ptr_span_root_contained[where 'b="MsCRefVec_C" and p=q and f="[''buffer_C'']"] by simp

lemma qb_valid: "IS_VALID(MsRefQueue_C) s q ⟹ IS_VALID(MsCRefVec_C) s (qb q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma heap_MsRefQueue_C_fields[simp]:
  "buffer_C (heap_MsRefQueue_C s q) = heap_MsCRefVec_C s (qb q)"
  "first_C (heap_MsRefQueue_C s q) = first_C (dedicated_heap_MsRefQueue_C s q)"
  "end_C (heap_MsRefQueue_C s q) = end_C (dedicated_heap_MsRefQueue_C s q)"
  by (simp_all add: heap_MsRefQueue_C_def)

lemma qmap_simps[simp]:
  "heap_MsCRefVec_C (heap_MsRefQueue_C_map q f s) = (heap_MsCRefVec_C s)(qb q := buffer_C (f (heap_MsRefQueue_C s q)))"
  "first_C (dedicated_heap_MsRefQueue_C (heap_MsRefQueue_C_map q f s) q) = first_C (f (heap_MsRefQueue_C s q))"
  "end_C (dedicated_heap_MsRefQueue_C (heap_MsRefQueue_C_map q f s) q) = end_C (f (heap_MsRefQueue_C s q))"
  "heap_typing (heap_MsRefQueue_C_map q f s) = heap_typing s"
  "ghost'state_'' (heap_MsRefQueue_C_map q f s) = ghost'state_'' s"
  "heap_w32 (heap_MsRefQueue_C_map q f s) = heap_w32 s"
proof -
  have e: "heap_MsRefQueue_C (heap_MsRefQueue_C_map q f s) q = f (heap_MsRefQueue_C s q)"
    by (rule heap_MsRefQueue_C.read_write_same)
  show "heap_MsCRefVec_C (heap_MsRefQueue_C_map q f s) = (heap_MsCRefVec_C s)(qb q := buffer_C (f (heap_MsRefQueue_C s q)))"
    by (simp add: heap_MsRefQueue_C_map_def fun_eq_iff del: heap_MsRefQueue_C_fields)
  show "first_C (dedicated_heap_MsRefQueue_C (heap_MsRefQueue_C_map q f s) q) = first_C (f (heap_MsRefQueue_C s q))"
    by (metis e heap_MsRefQueue_C_fields(2))
  show "end_C (dedicated_heap_MsRefQueue_C (heap_MsRefQueue_C_map q f s) q) = end_C (f (heap_MsRefQueue_C s q))"
    by (metis e heap_MsRefQueue_C_fields(3))
qed (simp_all add: heap_MsRefQueue_C_map_def)

lemma lframe_qmap0: "lframe (ptr_span q) s (heap_MsRefQueue_C_map q f s)"
  unfolding heap_MsRefQueue_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF qb_span[of q]] ptr_span_disj_neq[of _ q]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma lframe_qmap: "ptr_span q ⊆ A ⟹ lframe A s (heap_MsRefQueue_C_map q f s)"
  by (rule lframe_mono[OF lframe_qmap0])

lemma qded_lframe:
  "lframe A s t ⟹ ptr_span q ∩ A = {} ⟹ dedicated_heap_MsRefQueue_C t q = dedicated_heap_MsRefQueue_C s q"
  by (simp add: lframe_def heaps_agree_def)

section ‹Representation›

text ‹‹qraw s q B›: the struct is valid, its buffer represents the ring ‹B›
  (‹|B| = buffer.size›), the cursors are in range, and the struct does not
  overlap the buffer block.›
definition qraw :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word list ⇒ bool" where
  "qraw s q B ≡ IS_VALID(MsRefQueue_C) s q ∧ cref.rep s (qb q) B ∧
     qinv (length B) (unat (qfirst s q)) (unat (qend s q)) ∧ ptr_span q ∩ cref.blk s (qb q) = {}"

definition queue_rep :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word list ⇒ bool" where
  "queue_rep s q xs ≡ ∃B. qraw s q B ∧ xs = qlist B (unat (qfirst s q)) (unat (qend s q))"

definition queue_fp :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ addr set" where
  "queue_fp s q ≡ ptr_span q ∪ cref.blk s (qb q)"

lemma queue_repE:
  assumes "queue_rep s q xs"
  obtains B where "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))"
  using assms by (auto simp: queue_rep_def)

lemma qraw_valid: "qraw s q B ⟹ IS_VALID(MsRefQueue_C) s q"
  by (simp add: qraw_def)

lemma qraw_vec: "qraw s q B ⟹ cref.rep s (qb q) B"
  by (simp add: qraw_def)

lemma qraw_inv: "qraw s q B ⟹ qinv (length B) (unat (qfirst s q)) (unat (qend s q))"
  by (simp add: qraw_def)

lemma qraw_len: "qraw s q B ⟹ length B = unat (qsize s q)"
  using cref.rep_len[OF qraw_vec] by simp

lemma qraw_bound: "qraw s q B ⟹ length B ≤ 2^62"
proof -
  assume r: "qraw s q B"
  have "unat (qcap s q) * 4 ≤ 2^64" using cref.rep_bound[OF qraw_vec[OF r]] by (simp add: addr_card)
  moreover have "length B ≤ unat (qcap s q)" using cref.rep_cap[OF qraw_vec[OF r]] by simp
  ultimately show "length B ≤ 2^62" by simp
qed

lemma queue_fp_vec: "cref.fp s (qb q) ⊆ queue_fp s q"
  using qb_span[of q] by (auto simp: queue_fp_def cref.fp_def)

lemma qraw_typed: "qraw s q B ⟹ x ∈ queue_fp s q ⟹ fst (heap_typing s x)"
  using ptr_valid_typed[OF qraw_valid] cref.rep_typed[OF qraw_vec]
  by (auto simp: queue_fp_def cref.fp_def)

lemma qraw_stack_disj: "qraw s q B ⟹ queue_fp s q ∩ stack_free (heap_typing s) = {}"
proof -
  assume r: "qraw s q B"
  have "ptr_span q ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj[OF qraw_valid[OF r]]) simp
  moreover have "cref.fp s (qb q) ∩ stack_free (heap_typing s) = {}"
    by (rule cref.rep_stack_disj[OF qraw_vec[OF r]]) simp_all
  ultimately show ?thesis by (auto simp: queue_fp_def cref.fp_def)
qed

lemma qraw_frame:
  assumes r: "qraw s q B" and fr: "lframe A s t" and dis: "A ∩ queue_fp s q = {}"
  shows "qraw t q B ∧ queue_fp t q = queue_fp s q ∧
         dedicated_heap_MsRefQueue_C t q = dedicated_heap_MsRefQueue_C s q"
proof -
  have d1: "A ∩ cref.fp s (qb q) = {}" using dis queue_fp_vec[of s q] by blast
  note v = cref.rep_frame[OF qraw_vec[OF r] fr d1]
  have sp: "ptr_span q ∩ A = {}" using dis by (auto simp: queue_fp_def)
  have ded: "dedicated_heap_MsRefQueue_C t q = dedicated_heap_MsRefQueue_C s q" by (rule qded_lframe[OF fr sp])
  have val: "IS_VALID(MsRefQueue_C) t q" using lframe_valid[OF fr sp] qraw_valid[OF r] by simp
  show ?thesis using v ded val r by (simp add: qraw_def queue_fp_def)
qed

lemma queue_rep_frame:
  assumes r: "queue_rep s q xs" and fr: "lframe A s t" and dis: "A ∩ queue_fp s q = {}"
  shows "queue_rep t q xs ∧ queue_fp t q = queue_fp s q"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  note f = qraw_frame[OF B(1) fr dis]
  show ?thesis using f B(2) by (auto simp: queue_rep_def)
qed

lemma queue_rep_frame_sfresh:
  assumes r: "queue_rep s q xs" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
  assumes dis: "F ∩ queue_fp s q = {}"
  shows "queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧ B ∩ queue_fp t q = {}"
proof -
  obtain R where R: "qraw s q R" using r by (rule queue_repE)
  have A: "(F ∪ B) ∩ queue_fp s q = {}"
    by (rule frame_sfresh_disj[OF fresh dis]) (use qraw_typed[OF R] qraw_stack_disj[OF R] in auto)
  show ?thesis using queue_rep_frame[OF r fr A] A by auto
qed



section ‹Readers: ‹queue_index›, ‹ms_queue_size››

lemma unat_eq_of_nat_w: "unat (w::64 word) = k ⟹ w = of_nat k"
  by auto

lemma queue_index'_spec:
  assumes r: "qraw s q B" and n: "0 < length B"
  shows "queue_index' q i s = Some (of_nat (qidx (length B) (unat (qfirst s q)) (unat i)))"
proof -
  have f: "unat (qfirst s q) < unat (qsize s q)" using qraw_inv[OF r] n qraw_len[OF r] by (simp add: qinv_def)
  have "queue_index' q i s = Some (if i < qsize s q - qfirst s q then qfirst s q + i else i - (qsize s q - qfirst s q))"
    using qraw_valid[OF r] by (simp add: queue_index'_def obind_def oguard_def ogets_def ocondition_def oreturn_def K_def)
  then show ?thesis using qidx_word[OF f, of i] qraw_len[OF r] unat_eq_of_nat_w by metis
qed



lemma uint_of_nat64: "k < 2^64 ⟹ uint (word_of_nat k :: 64 word) = int k"
proof -
  assume k: "k < 2^64"
  have "unat (word_of_nat k :: 64 word) = k" using k by (simp add: unat_of_nat_eq)
  then show ?thesis by (metis uint_nat)
qed

lemma ms_queue_size'_spec:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_size' q s = Some (of_nat (length xs))"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  have "ms_queue_size' q s = Some (if qfirst s q ≤ qend s q then qend s q - qfirst s q else qsize s q - qfirst s q + qend s q)"
    using qraw_valid[OF B(1)] by (simp add: ms_queue_size'_def obind_def oguard_def ogets_def ocondition_def oreturn_def K_def)
  moreover have "unat (if qfirst s q ≤ qend s q then qend s q - qfirst s q else qsize s q - qfirst s q + qend s q) = length xs"
    using qsize_word[of "qsize s q" "qfirst s q" "qend s q"] qraw_inv[OF B(1)] qraw_len[OF B(1)] B(2) by simp
  ultimately show ?thesis using unat_eq_of_nat_w by metis
qed

lemma queue_size_vcg:
  "queue_rep s q xs ⟹ Q (Result (of_nat (length xs))) s ⟹ gets_the (ms_queue_size' q) ∙ s ⦃Q⦄"
  by (simp add: runs_to_gets_the_iff ms_queue_size'_spec)

lemma queue_index_vcg:
  "qraw s q B ⟹ 0 < length B ⟹ Q (Result (of_nat (qidx (length B) (unat (qfirst s q)) (unat i)))) s ⟹
   gets_the (queue_index' q i) ∙ s ⦃Q⦄"
  by (simp add: runs_to_gets_the_iff queue_index'_spec)

text ‹Facts about the ‹i›-th queued element.›
lemma queue_elem:
  assumes r: "qraw s q B" and xs: "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" and i: "i < length xs"
  defines "k ≡ qidx (length B) (unat (qfirst s q)) i"
  shows "0 < length B" "k < length B" "k < unat (qcap s q)" "B ! k = xs ! i"
        "length xs < 2^62" "uint (word_of_nat k :: 64 word) = int k"
proof -
  have inv: "qinv (length B) (unat (qfirst s q)) (unat (qend s q))" by (rule qraw_inv[OF r])
  show n: "0 < length B" using i xs inv qlen_zero by (cases "length B = 0") auto
  have f: "unat (qfirst s q) < length B" using inv n by (simp add: qinv_def)
  have l: "length xs < length B" using qlen_lt[OF inv n] xs by simp
  show kn: "k < length B" unfolding k_def by (rule qidx_lt[OF f]) (use i l in simp)
  show "k < unat (qcap s q)" using kn cref.rep_cap[OF qraw_vec[OF r]] by simp
  show "B ! k = xs ! i" using i xs by (simp add: k_def nth_qlist)
  show "length xs < 2^62" using l qraw_bound[OF r] by simp
  show "uint (word_of_nat k :: 64 word) = int k" by (rule uint_of_nat64) (use kn qraw_bound[OF r] in simp)
qed

lemma queue_len_bound:
  assumes r: "qraw s q B"
  shows "length (qlist B (unat (qfirst s q)) (unat (qend s q))) < 2^62"
proof (cases "length B = 0")
  case True then show ?thesis using qlen_zero qraw_inv[OF r] by simp
next
  case False then show ?thesis using qlen_lt[OF qraw_inv[OF r]] qraw_bound[OF r] by fastforce
qed

lemma size_word_le: "n < 2^62 ⟹ (word_of_nat n ≤ (i::64 word)) = (n ≤ unat i)"
  by (simp add: word_le_nat_alt unat_of_nat_eq)

section ‹‹ms_queue_get›, ‹ms_queue_peek››

lemma ms_queue_get'_spec:
  assumes r: "queue_rep s q xs"
  assumes out: "unat i < length xs ⟹ IS_VALID(32 word) s out ∧ ptr_span out ∩ queue_fp s q = {}"
  shows "ms_queue_get' q i out ∙ s ⦃λr t.
     if unat i < length xs
     then r = Result 1 ∧ heap_w32 t out = xs ! unat i ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧
          lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s⦄"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  have le: "(word_of_nat (length xs) ≤ i) = (length xs ≤ unat i)"
    by (rule size_word_le) (use queue_len_bound[OF B(1)] B(2) in simp)
  have FR: "⋀f. lframe (ptr_span out) s (heap_w32_update (λa. a(out := f a)) s)"
    by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  show ?thesis
    unfolding ms_queue_get'_def
    supply queue_size_vcg[OF r, runs_to_vcg] queue_index_vcg[OF B(1), runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp only: le not_le)?›)
    subgoal premises p using queue_elem(1)[OF B p] by auto
    subgoal premises p using out p by auto
    subgoal by (rule qraw_valid[OF B(1)])
    subgoal premises p using queue_elem(3,6)[OF B p] cref.rep_cell_valid[OF qraw_vec[OF B(1)]] by simp
    subgoal premises p using queue_elem(2,4,6)[OF B p(2)] cref.rep_cell_val[OF qraw_vec[OF B(1)]] by simp
    subgoal premises p using queue_rep_frame[OF r FR] out p(2) by (auto simp: Int_commute)
    subgoal premises p using queue_rep_frame[OF r FR] out p(2) by (auto simp: Int_commute)
    subgoal using FR by simp
    done
qed



lemma ms_queue_peek'_spec:
  assumes r: "queue_rep s q xs"
  assumes out: "xs ≠ [] ⟹ IS_VALID(32 word) s out ∧ ptr_span out ∩ queue_fp s q = {}"
  shows "ms_queue_peek' q out ∙ s ⦃λr t.
     if xs ≠ []
     then r = Result 1 ∧ heap_w32 t out = hd xs ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧
          lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s⦄"
  unfolding ms_queue_peek'_def
  by (rule runs_to_weaken[OF ms_queue_get'_spec[OF r, of 0 out]]) (use out in ‹auto simp: hd_conv_nth›)

section ‹‹ms_queue_set››

lemma queue_set_cell:
  fixes v :: "32 word"
  assumes B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" and i: "i < length xs"
  defines "k ≡ qidx (length B) (unat (qfirst s q)) i"
  defines "t ≡ heap_w32_update (λh. h(qdata s q +⇩p int k := v)) s"
  shows "queue_rep t q (xs[i := v]) ∧ queue_fp t q = queue_fp s q ∧ lframe (cref.blk s (qb q)) s t"
proof -
  note e = queue_elem[OF B i]
  have rv: "cref.rep s (qb q) B" by (rule qraw_vec[OF B(1)])
  have kc: "k < unat (qcap s q)" "k < length B" using e by (simp_all add: k_def)
  have c: "cref.rep t (qb q) (B[k := v]) ∧ cref.blk t (qb q) = cref.blk s (qb q) ∧ cref.fp t (qb q) = cref.fp s (qb q)"
    by (rule cref.rep_set_cell[OF rv kc(2)])
       (use cref.cell_cc_neq[OF rv _ kc(1)] cref.rep_cap[OF rv] in ‹auto simp: t_def fun_upd_apply›)
  have fr: "lframe (cref.blk s (qb q)) s t" unfolding t_def
    by (rule lframe_heap_w32_upd[where v="qdata s q +⇩p int k"])
       (use cref.rep_cell_span[OF kc(1)] in ‹auto simp: fun_upd_apply›)
  have ded: "dedicated_heap_MsRefQueue_C t q = dedicated_heap_MsRefQueue_C s q" by (simp add: t_def)
  have "qraw t q (B[k := v])" using B(1) c ded by (simp add: qraw_def t_def)
  moreover have "qlist (B[k := v]) (unat (qfirst s q)) (unat (qend s q)) = xs[i := v]"
    unfolding k_def B(2) by (rule qlist_set) (use qraw_inv[OF B(1)] i B(2) in simp_all)
  ultimately show ?thesis using fr c ded by (auto simp: queue_rep_def queue_fp_def)
qed

lemma ms_queue_set'_spec:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_set' q i v ∙ s ⦃λr t.
     if unat i < length xs
     then r = Result 1 ∧ queue_rep t q (xs[unat i := v]) ∧ queue_fp t q = queue_fp s q ∧
          lframe (cref.blk s (qb q)) s t
     else r = Result 0 ∧ t = s⦄"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  have le: "(word_of_nat (length xs) ≤ i) = (length xs ≤ unat i)"
    by (rule size_word_le) (use queue_len_bound[OF B(1)] B(2) in simp)
  show ?thesis
    unfolding ms_queue_set'_def
    supply queue_size_vcg[OF r, runs_to_vcg] queue_index_vcg[OF B(1), runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp only: le not_le)?›)
    subgoal premises p using queue_elem(1)[OF B p] by auto
    subgoal by (rule qraw_valid[OF B(1)])
    subgoal premises p using queue_elem(3,6)[OF B p] cref.rep_cell_valid[OF qraw_vec[OF B(1)]] by simp
    subgoal premises p using queue_elem(6)[OF B p(2)] queue_set_cell[OF B p(2), of v] by simp
    subgoal premises p using queue_elem(6)[OF B p(2)] queue_set_cell[OF B p(2), of v] by simp
    subgoal premises p using queue_elem(6)[OF B p(2)] queue_set_cell[OF B p(2), of v] by simp
    done
qed

section ‹‹ms_queue_pop››

lemma qraw_cong:
  assumes r: "qraw s q B"
  assumes h: "heap_MsCRefVec_C t = heap_MsCRefVec_C s" "heap_typing t = heap_typing s"
             "ghost'state_'' t = ghost'state_'' s" "heap_w32 t = heap_w32 s"
  assumes inv: "qinv (length B) (unat (qfirst t q)) (unat (qend t q))"
  shows "qraw t q B ∧ queue_fp t q = queue_fp s q"
proof -
  have "cref.rep t (qb q) B = cref.rep s (qb q) B" "cref.blk t (qb q) = cref.blk s (qb q)"
    using h by (simp_all add: cref.rep_def cref.blk_def)
  then show ?thesis using r h inv by (simp add: qraw_def queue_fp_def)
qed

lemma pop_post:
  assumes B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" and ne: "xs ≠ []"
  assumes F: "buffer_C (F (heap_MsRefQueue_C s q)) = heap_MsCRefVec_C s (qb q)"
             "end_C (F (heap_MsRefQueue_C s q)) = qend s q"
             "unat (first_C (F (heap_MsRefQueue_C s q))) =
                (if Suc (unat (qfirst s q)) = length B then 0 else Suc (unat (qfirst s q)))"
  shows "queue_rep (heap_MsRefQueue_C_map q F s) q (tl xs) ∧ queue_fp (heap_MsRefQueue_C_map q F s) q = queue_fp s q"
proof -
  let ?t = "heap_MsRefQueue_C_map q F s"
  have fe: "unat (qfirst s q) ≠ unat (qend s q)"
    using qlist_nil_iff[OF qraw_inv[OF B(1)] refl] B(2) ne by simp
  note P = qlist_pop[OF qraw_inv[OF B(1)] fe]
  have "qraw ?t q B ∧ queue_fp ?t q = queue_fp s q"
    by (rule qraw_cong[OF B(1)]) (use F P in simp_all)
  then show ?thesis using P F B(2) by (auto simp: queue_rep_def)
qed

lemma ms_queue_pop'_spec:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_pop' q ∙ s ⦃λr t.
     if xs = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ queue_rep t q (tl xs) ∧ queue_fp t q = queue_fp s q ∧ lframe (ptr_span q) s t⦄"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  have u: "unat (word_of_nat (length xs) :: 64 word) = length xs"
    using queue_len_bound[OF B(1)] B(2) by (simp add: unat_of_nat_eq)
  have z: "(word_of_nat (length xs) = (0::64 word)) = (xs = [])"
  proof
    assume "word_of_nat (length xs) = (0::64 word)" then show "xs = []" using u by simp
  qed simp
  have f1: "(qfirst s q + 1 = qsize s q) = (Suc (unat (qfirst s q)) = length B)"
          "unat (qfirst s q + 1) = Suc (unat (qfirst s q))"
  proof -
    have fl: "unat (qfirst s q) < 2^62"
      using qraw_inv[OF B(1)] qraw_bound[OF B(1)] by (auto simp: qinv_def split: if_splits)
    show u: "unat (qfirst s q + 1) = Suc (unat (qfirst s q))"
      using fl by (subst unat_add_lem[THEN iffD1]) simp_all
    show "(qfirst s q + 1 = qsize s q) = (Suc (unat (qfirst s q)) = length B)"
      using u qraw_len[OF B(1)] by (metis word_unat.Rep_inject)
  qed
  show ?thesis
    unfolding ms_queue_pop'_def
    supply queue_size_vcg[OF r, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp only: z)?›)
    subgoal by (rule qraw_valid[OF B(1)])
    subgoal by simp
    subgoal premises p by (rule pop_post[OF B p(3), THEN conjunct1]) (use p(2) f1 in simp_all)
    subgoal premises p by (rule pop_post[OF B p(3), THEN conjunct2]) (use p(2) f1 in simp_all)
    subgoal by (rule lframe_qmap) simp
    subgoal by simp
    subgoal premises p by (rule pop_post[OF B p(3), THEN conjunct1]) (use p(2) f1 in simp_all)
    subgoal premises p by (rule pop_post[OF B p(3), THEN conjunct2]) (use p(2) f1 in simp_all)
    subgoal by (rule lframe_qmap) simp
    done
qed



section ‹Typing preservation by the vector operations›

text ‹Bytes typed before and outside the old block keep their typing: the
  new block of a ‹realloc› consists of untyped (or old-block) bytes.›
definition tkeep :: "addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "tkeep A s t ≡ ∀x. x ∉ A ⟶ fst (heap_typing s x) ⟶ heap_typing t x = heap_typing s x"

lemma tkeep_refl[simp]: "tkeep A s s"
  by (simp add: tkeep_def)

lemma tkeep_lframe: "lframe A s t ⟹ tkeep A s t"
  by (simp add: tkeep_def lframe_typing_out)

text ‹‹vstep s v t›: the typing of typed bytes outside the vector's old
  block and the cursors of every valid queue struct disjoint from that block
  are unchanged.›
definition vstep :: "lifted_globals ⇒ MsCRefVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "vstep s v t ≡ tkeep (cref.blk s v) s t ∧
     (∀p. IS_VALID(MsRefQueue_C) s p ⟶ ptr_span p ∩ cref.blk s v = {} ⟶
          dedicated_heap_MsRefQueue_C t p = dedicated_heap_MsRefQueue_C s p)"

lemma vstep_refl[simp]: "vstep s v s"
  by (simp add: vstep_def)

lemma vstep_untyped:
  assumes L: "lframe (cref.blk s v ∪ {x. ¬ fst (heap_typing s x)}) s t"
  shows "vstep s v t"
  unfolding vstep_def
proof (intro conjI allI impI)
  show "tkeep (cref.blk s v) s t" unfolding tkeep_def using lframe_typing_out[OF L] by blast
next
  fix p :: "MsRefQueue_C ptr" assume v: "IS_VALID(MsRefQueue_C) s p" and d: "ptr_span p ∩ cref.blk s v = {}"
  have "ptr_span p ∩ (cref.blk s v ∪ {x. ¬ fst (heap_typing s x)}) = {}" using d ptr_valid_typed[OF v] by blast
  then show "dedicated_heap_MsRefQueue_C t p = dedicated_heap_MsRefQueue_C s p" by (rule qded_lframe[OF L])
qed

lemma realloc_post_frame:
  assumes rep: "cref.rep s v xs" and post: "cref.realloc_post (MsCRefVec_C.data_C (heap_MsCRefVec_C s v)) n s q t"
  assumes n: "0 < n"
  shows "lframe (cref.blk s v ∪ {x. ¬ fst (heap_typing s x)}) s t"
proof (cases "q = NULL")
  case True then show ?thesis using post by (simp add: cref.realloc_post_def)
next
  case False
  let ?p = "MsCRefVec_C.data_C (heap_MsCRefVec_C s v)"
  let ?NB = "{ptr_val q ..+ n * size_of TYPE(32 word)}"
  have L: "lframe (cref.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
   and F: "∀x ∈ ?NB. x ∈ cref.blk s v ∨ ¬ fst (heap_typing s x)"
    using post False cref.rep_old_size[OF rep] by (simp_all add: cref.realloc_post_def Let_def cref.blk_def)
  have q: "ptr_val q ∈ ?NB" using n by (simp add: intvl_self)
  have pb: "?p ≠ NULL ⟹ ptr_val ?p ∈ cref.blk s v" by (rule cref.rep_data_in_blk[OF rep])
  show ?thesis by (rule lframe_mono[OF L]) (use F q pb in auto)
qed

lemma cref_reserve_vstep:
  assumes rep: "cref.rep s v xs"
  shows "ms_cref_vec_reserve' v mc ∙ s ⦃λr t. vstep s v t⦄"
  unfolding ms_cref_vec_reserve'_def fold_crefs_L if_less_max limit_cref
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule cref.rep_valid[OF rep])
  subgoal by (rule cref.rep_realloc_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p for va t vaa ta vaaa taa vaaaa taaa q u
  proof -
    note ar = reserve_arith[OF p(1-3) max.cobounded2 p(8)]
    have "vstep s v u" by (rule vstep_untyped[OF realloc_post_frame[OF rep p(14)]]) (use ar in simp)
    then show ?thesis by (simp add: vstep_def tkeep_def)
  qed
  done

section ‹Vector operation contracts in ‹runs_to_vcg› form›

lemma cref_init_heaps:
  "IS_VALID(MsCRefVec_C) s v ⟹ ms_cref_vec_init' v ∙ s ⦃λr t. heap_typing t = heap_typing s ∧ ghost'state_'' t = ghost'state_'' s ∧
                                  heap_w32 t = heap_w32 s⦄"
  unfolding ms_cref_vec_init'_def by (runs_to_vcg; simp_all)

lemma cref_init_vcg:
  assumes v: "IS_VALID(MsCRefVec_C) s v"
  assumes Q: "⋀r t. cref.rep t v [] ⟹ cref.blk t v = {} ⟹ lframe (ptr_span v) s t ⟹
                 heap_typing t = heap_typing s ⟹ ghost'state_'' t = ghost'state_'' s ⟹ heap_w32 t = heap_w32 s ⟹
                 Q r t"
  shows "ms_cref_vec_init' v ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_cref_vec_init'_spec[OF v] cref_init_heaps[OF v]]]])
     (use Q in auto)

lemma cref_init_res: "IS_VALID(MsCRefVec_C) s v ⟹ ms_cref_vec_init' v ∙ s ⦃λr t. r = Result ()⦄"
  unfolding ms_cref_vec_init'_def by (runs_to_vcg; simp_all)

lemma cref_init_vcgR:
  assumes v: "IS_VALID(MsCRefVec_C) s v"
  assumes Q: "⋀t. cref.rep t v [] ⟹ cref.blk t v = {} ⟹ lframe (ptr_span v) s t ⟹
                 heap_typing t = heap_typing s ⟹ ghost'state_'' t = ghost'state_'' s ⟹ heap_w32 t = heap_w32 s ⟹
                 Q (Result ()) t"
  shows "ms_cref_vec_init' v ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF cref_init_vcg[OF v, of "λr t. cref.rep t v [] ∧
        cref.blk t v = {} ∧ lframe (ptr_span v) s t ∧ heap_typing t = heap_typing s ∧
        ghost'state_'' t = ghost'state_'' s ∧ heap_w32 t = heap_w32 s"] cref_init_res[OF v]]]])
     (use Q in auto)

lemma cref_reserve_vcg2:
  assumes rep: "cref.rep s v xs"
  assumes ok: "⋀t. cref.rep t v xs ⟹ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t v)) ⟹
                  lframe (cref.fp s v ∪ cref.blk t v) s t ⟹ fresh_in s (cref.fp s v) (cref.blk t v) ⟹
                  vstep s v t ⟹ Q (Result 1) t"
  assumes fail: "Q (Result 0) s"
  shows "ms_cref_vec_reserve' v mc ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2,
        OF conjI[OF ms_cref_vec_reserve'_spec[OF rep] cref_reserve_vstep[OF rep]]]])
     (use ok fail in auto)

section ‹‹ms_queue_release››

lemma qraw_cursor_map:
  assumes c: "cref.rep t (qb q) B" "IS_VALID(MsRefQueue_C) t q" "ptr_span q ∩ cref.blk t (qb q) = {}"
  assumes F: "buffer_C (F (heap_MsRefQueue_C t q)) = heap_MsCRefVec_C t (qb q)"
             "qinv (length B) (unat (first_C (F (heap_MsRefQueue_C t q)))) (unat (end_C (F (heap_MsRefQueue_C t q))))"
  shows "qraw (heap_MsRefQueue_C_map q F t) q B ∧ queue_fp (heap_MsRefQueue_C_map q F t) q = queue_fp t q"
proof -
  let ?u = "heap_MsRefQueue_C_map q F t"
  have h: "heap_MsCRefVec_C ?u = heap_MsCRefVec_C t" using F(1) by simp
  have "cref.rep ?u (qb q) B = cref.rep t (qb q) B" "cref.blk ?u (qb q) = cref.blk t (qb q)"
    using h by (simp_all add: cref.rep_def cref.blk_def)
  then show ?thesis using c F by (simp add: qraw_def queue_fp_def)
qed

lemma queue_rep_nil: "qraw s q [] ⟹ queue_rep s q []"
  using qraw_inv[of s q "[]"] by (auto simp: queue_rep_def qinv_def)

lemma q_notin_qb: "ptr_span q ∩ X = {} ⟹ ¬ ptr_span q ⊆ ptr_span (qb q) ∪ X"
proof -
  assume X: "ptr_span q ∩ X = {}"
  have a: "ptr_val q + 24 ∈ ptr_span q" by (simp add: intvl_def) (rule exI[of _ 24], simp)
  have b: "ptr_val q + 24 ∉ {ptr_val q ..+ 24}"
  proof
    assume "ptr_val q + 24 ∈ {ptr_val q..+24}"
    then obtain k where k: "k < 24" "ptr_val q + 24 = ptr_val q + of_nat k" by (auto simp: intvl_def)
    then have "(of_nat k :: addr) = 24" by simp
    then have "unat (of_nat k :: addr) = 24" by simp
    then show False using k(1) by (simp add: unat_of_nat_eq)
  qed
  have "ptr_span (qb q) = {ptr_val q ..+ 24}" by (simp add: field_lvalue_def)
  then show ?thesis using a b X by blast
qed

lemma cref_clear1_vcg:
  assumes rep: "cref.rep s v xs"
  assumes Q: "⋀r t. cref.rep t v [] ⟹ cref.blk t v = {} ⟹ lframe (cref.fp s v) s t ⟹
                 (∀x∈cref.blk s v. ¬ fst (heap_typing t x)) ⟹ Q r t"
  shows "ms_cref_vec_clear' v 1 ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_cref_vec_clear'_spec[OF rep, of 1]]) (use Q in simp)

lemma ms_queue_release'_spec:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_release' q ∙ s ⦃λr t. queue_rep t q [] ∧ queue_fp t q = ptr_span q ∧ lframe (queue_fp s q) s t ∧
           (∀x ∈ cref.blk s (qb q). ¬ fst (heap_typing t x))⦄"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  have v: "IS_VALID(MsRefQueue_C) s q" by (rule qraw_valid[OF B(1)])
  have nin: "¬ ptr_span q ⊆ cref.fp s (qb q)"
    using q_notin_qb[of q "cref.blk s (qb q)"] B(1) by (simp add: qraw_def cref.fp_def)
  show ?thesis
    unfolding ms_queue_release'_def
    supply cref_clear1_vcg[OF qraw_vec[OF B(1)], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule v)
    subgoal by (rule lframe_valid_notin[OF _ nin v])
    subgoal premises p
      by (rule queue_rep_nil, rule qraw_cursor_map[THEN conjunct1])
         (use p lframe_valid_notin[OF p(3) nin v] in simp_all)
    subgoal premises p
      using qraw_cursor_map[THEN conjunct2] p lframe_valid_notin[OF p(3) nin v] by (simp add: queue_fp_def)
    subgoal premises p
      by (rule lframe_mono[OF lframe_trans[OF p(3) lframe_qmap0]]) (use queue_fp_vec[of s q] in ‹auto simp: queue_fp_def›)
    subgoal by simp
    done
qed



section ‹‹ms_queue_init››

definition init_post :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ ('e::default, 8 word) exception_or_result ⇒
                         lifted_globals ⇒ bool" where
  "init_post s q r t ≡ (r = Result 0 ∨ r = Result 1) ∧ queue_rep t q [] ∧
     lframe (queue_fp t q) s t ∧ fresh_in s (ptr_span q) (queue_fp t q) ∧ tkeep {} s t ∧
     (r = Result 0 ⟶ queue_fp t q = ptr_span q)"

lemma init_t2:
  assumes c: "cref.rep t (qb q) []" "cref.blk t (qb q) = {}" "lframe A s t" "A ⊆ ptr_span q"
             "heap_typing t = heap_typing s"
  defines "t2 ≡ heap_MsRefQueue_C_map q (λ_. first_C_update (λ_. 0) (heap_MsRefQueue_C
                  (heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. 0) (heap_MsRefQueue_C t q)) t) q)) t"
  shows "cref.rep t2 (qb q) [] ∧ cref.blk t2 (qb q) = {} ∧ heap_typing t2 = heap_typing s ∧
         lframe (ptr_span q) s t2 ∧ qfirst t2 q = 0 ∧ qend t2 q = 0 ∧ cref.fp t2 (qb q) = ptr_span (qb q)"
proof -
  have h: "heap_MsCRefVec_C t2 = heap_MsCRefVec_C t" "heap_typing t2 = heap_typing t"
          "ghost'state_'' t2 = ghost'state_'' t" "heap_w32 t2 = heap_w32 t"
    by (simp_all add: t2_def)
  have "cref.rep t2 (qb q) [] = cref.rep t (qb q) []" "cref.blk t2 (qb q) = cref.blk t (qb q)"
    using h by (simp_all add: cref.rep_def cref.blk_def)
  moreover have "lframe (ptr_span q) s t2"
    unfolding t2_def by (rule lframe_mono[OF lframe_trans[OF c(3) lframe_qmap0]]) (use c(4) in blast)
  ultimately show ?thesis using c h by (simp add: t2_def cref.fp_def)
qed

lemma init_fail:
  assumes v: "IS_VALID(MsRefQueue_C) s q"
  assumes c: "cref.rep t (qb q) []" "cref.blk t (qb q) = {}" "lframe A s t" "A ⊆ ptr_span q"
             "heap_typing t = heap_typing s"
  defines "t2 ≡ heap_MsRefQueue_C_map q (λ_. first_C_update (λ_. 0) (heap_MsRefQueue_C
                  (heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. 0) (heap_MsRefQueue_C t q)) t) q)) t"
  shows "init_post s q (Result 0) t2"
proof -
  note T = init_t2[OF c, folded t2_def]
  have "qraw t2 q []" using T v by (simp add: qraw_def)
  then show ?thesis using T by (simp add: init_post_def queue_rep_nil queue_fp_def fresh_in_def tkeep_def)
qed

lemma init_ok:
  assumes v: "IS_VALID(MsRefQueue_C) s q"
  assumes c: "cref.rep t (qb q) []" "cref.blk t (qb q) = {}" "lframe A s t" "A ⊆ ptr_span q"
             "heap_typing t = heap_typing s"
  defines "t2 ≡ heap_MsRefQueue_C_map q (λ_. first_C_update (λ_. 0) (heap_MsRefQueue_C
                  (heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. 0) (heap_MsRefQueue_C t q)) t) q)) t"
  assumes ta: "cref.rep ta (qb q) []" "Suc 0 ≤ unat (qcap ta q)"
              "lframe (cref.fp t2 (qb q) ∪ cref.blk ta (qb q)) t2 ta"
              "fresh_in t2 (cref.fp t2 (qb q)) (cref.blk ta (qb q))" "vstep t2 (qb q) ta"
  defines "u ≡ heap_MsRefQueue_C_map q (λ_. buffer_C_update (MsCRefVec_C.size_C_update (λa. 1))
                 (heap_MsRefQueue_C ta q)) ta"
  shows "IS_VALID(MsRefQueue_C) ta q ∧ init_post s q (Result 1) u"
proof -
  note T = init_t2[OF c, folded t2_def]
  have vt2: "IS_VALID(MsRefQueue_C) t2 q" using v T by simp
  have dj: "ptr_span q ∩ cref.blk ta (qb q) = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span q" "x ∈ cref.blk ta (qb q)"
      have "fst (heap_typing t2 x)" using ptr_valid_typed[OF vt2] x(1) by blast
      then have "x ∈ cref.fp t2 (qb q)" using ta(4) x(2) by (auto simp: fresh_in_def)
      then have "x ∈ ptr_span (qb q)" using T by simp
      then have False using cref.rep_disj[OF ta(1)] x(2) by blast }
    then show ?thesis by blast
  qed
  have vta: "IS_VALID(MsRefQueue_C) ta q"
    by (rule lframe_valid_notin[OF ta(3) _ vt2]) (use q_notin_qb[OF dj] T in simp)
  have ded: "dedicated_heap_MsRefQueue_C ta q = dedicated_heap_MsRefQueue_C t2 q"
    using ta(5) vt2 T by (simp add: vstep_def)
  have tk: "tkeep {} t2 ta" using ta(5) T by (simp add: vstep_def)
  let ?w = "heap_w32 ta (qdata ta q +⇩p int 0)"
  have r1: "cref.rep u (qb q) [?w] ∧ cref.blk u (qb q) = cref.blk ta (qb q) ∧ cref.fp u (qb q) = cref.fp ta (qb q)"
    by (rule cref.rep_update[OF ta(1)]) (use ta(2) in ‹simp_all add: u_def›)
  have qr: "qraw u q [?w]" using r1 vta dj ded T by (simp add: qraw_def u_def qinv_def)
  have fpu: "queue_fp u q = ptr_span q ∪ cref.blk ta (qb q)" using r1 by (simp add: queue_fp_def)
  have fr: "lframe (queue_fp u q) s u"
    unfolding u_def
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF T[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] ta(3)] lframe_qmap0]])
       (use fpu T qb_span[of q] in ‹auto simp: u_def›)
  have fresh: "fresh_in s (ptr_span q) (queue_fp u q)"
    using fpu ta(4) T qb_span[of q] by (auto simp: fresh_in_def)
  have "tkeep {} s u" using tk T by (simp add: tkeep_def u_def)
  moreover have "qfirst u q = 0" "qend u q = 0" using ded T by (simp_all add: u_def)
  moreover have "queue_rep u q []" unfolding queue_rep_def
    by (rule exI[of _ "[?w]"]) (use qr calculation(2,3) in simp)
  ultimately show ?thesis using vta fr fresh by (simp add: init_post_def)
qed

lemma ms_queue_init'_spec0:
  assumes v: "IS_VALID(MsRefQueue_C) s q"
  shows "ms_queue_init' q ∙ s ⦃init_post s q⦄"
  unfolding ms_queue_init'_def
  supply cref_init_vcg[runs_to_vcg] cref_reserve_vcg2[where xs="[]", runs_to_vcg]
  apply runs_to_vcg
  subgoal by (rule v)
  subgoal by (rule qb_valid[OF v])
  subgoal premises p using init_t2[OF p(1,2,3) _ p(4)] qb_span[of q] by simp
  subgoal premises p by (rule init_ok[OF v p(1,2,3) _ p(4) p(7-11), THEN conjunct1]) (use qb_span[of q] in simp)
  subgoal premises p by (rule init_ok[OF v p(1,2,3) _ p(4) p(7-11), THEN conjunct2]) (use qb_span[of q] in simp)
  subgoal premises p using init_fail[OF v p(1,2,3) _ p(4)] qb_span[of q] by simp
  done

lemma ms_queue_init'_spec:
  assumes v: "IS_VALID(MsRefQueue_C) s q"
  shows "ms_queue_init' q ∙ s ⦃λr t. (r = Result 0 ∨ r = Result 1) ∧ queue_rep t q [] ∧
     lframe (queue_fp t q) s t ∧ fresh_in s (ptr_span q) (queue_fp t q) ∧ tkeep {} s t ∧
     (r = Result 0 ⟶ queue_fp t q = ptr_span q)⦄"
  using ms_queue_init'_spec0[OF v] unfolding init_post_def .



section ‹Stack-allocated queue structs›

lemma rq_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsRefQueue_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsRefQueue_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsRefQueue_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have l0: "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  have "lframe (ptr_span p) s (heap_MsRefQueue_C_map p (λ_. vs ! 0) (s⦇heap_typing := d⦈))"
    using lframe_trans[OF l0 lframe_qmap0[of p "s⦇heap_typing := d⦈" "λ_. vs ! 0"]] by simp
  then show ?thesis by (simp add: heap_MsRefQueue_C.stack_ptr_acquire_def)
qed

lemma heap_typing_update_rec: "heap_typing_update g X = X⦇heap_typing := g (heap_typing X)⦈"
  by (cases X) simp

lemma rq_stack_release:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsRefQueue_C) (heap_typing s)"
  assumes fr: "lframe A s u" and sub: "ptr_span p ⊆ A"
  shows "lframe A s (heap_MsRefQueue_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsRefQueue_C_map p (λ_. ZERO(MsRefQueue_C)) u"
  have f1: "lframe A s ?u'" using lframe_trans[OF fr lframe_qmap0[of p u "λ_. ZERO(MsRefQueue_C)"]] sub
    by (simp add: Un_absorb2)
  have tf: "typing_frame A (heap_typing s) (stack_releases 1 p (heap_typing ?u'))"
    by (rule stack_release_typing_frame[OF f(4) f(2) lframe_typing[OF f1] sub])
  have "heap_MsRefQueue_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsRefQueue_C.stack_ptr_release_def)
  also have "… = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈" by (rule heap_typing_update_rec)
  finally have "heap_MsRefQueue_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈" .
  moreover have "lframe A s (?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈)"
    using f1 tf by (simp add: lframe_def heaps_agree_def)
  ultimately show ?thesis by simp
qed

lemma rq_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsRefQueue_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsRefQueue_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsRefQueue_C_map p (λ_. ZERO(MsRefQueue_C)) u"
  have f1: "lframe (ptr_span p) u ?u'" by (rule lframe_qmap0)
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsRefQueue_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsRefQueue_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsRefQueue_C)"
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
  have "heap_MsRefQueue_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsRefQueue_C.stack_ptr_release_def)
  also have "… = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈" by (rule heap_typing_update_rec)
  finally have "heap_MsRefQueue_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := ?f⦈" by simp
  then show ?thesis using L by simp
qed

section ‹‹ms_queue_clear››

definition clear_post :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word list ⇒ ('e::default, 8 word) exception_or_result ⇒
                          lifted_globals ⇒ bool" where
  "clear_post s q xs r t ≡
     (r = Result 1 ∧ queue_rep t q [] ∧
        (∃B. lframe (queue_fp s q ∪ B) s t ∧ sfresh s (queue_fp s q) B ∧ queue_fp t q ⊆ queue_fp s q ∪ B)) ∨
     (r = Result 0 ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧ (∃B. lframe B s t ∧ sfresh s {} B))"

lemma clear_keep:
  assumes B: "qraw s q B" and cap: "0 < qcap s q"
  assumes t: "heap_MsCRefVec_C t = (heap_MsCRefVec_C s)(qb q := MsCRefVec_C.size_C_update (λ_. 1) (heap_MsCRefVec_C s (qb q)))"
     "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s" "heap_w32 t = heap_w32 s"
     "qfirst t q = 0" "qend t q = 0" "lframe (ptr_span q) s t"
  shows "clear_post s q xs (Result 1) t"
proof -
  let ?w = "heap_w32 s (qdata s q +⇩p int 0)"
  have c1: "0 < unat (qcap s q)" using cap by (simp add: unat_gt_0)
  have r1: "cref.rep t (qb q) [?w] ∧ cref.blk t (qb q) = cref.blk s (qb q) ∧ cref.fp t (qb q) = cref.fp s (qb q)"
    by (rule cref.rep_update[OF qraw_vec[OF B]]) (use t c1 in simp_all)
  have qr: "qraw t q [?w]" using r1 B t by (simp add: qraw_def qinv_def)
  have rep: "queue_rep t q []" unfolding queue_rep_def by (rule exI[of _ "[?w]"]) (use qr t in simp)
  have "queue_fp t q = queue_fp s q" using r1 by (simp add: queue_fp_def)
  then show ?thesis unfolding clear_post_def using rep t(7)
    by (auto intro!: exI[of _ "{}"] elim: lframe_mono simp: queue_fp_def)
qed

lemma release_vcg:
  assumes r: "queue_rep s q xs"
  assumes Q: "⋀r t. queue_rep t q [] ⟹ queue_fp t q = ptr_span q ⟹ lframe (queue_fp s q) s t ⟹ Q r t"
  shows "ms_queue_release' q ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_queue_release'_spec[OF r]]) (use Q in auto)

text ‹Copying a vector struct to another (valid) struct location.›
lemma cref_rep_move:
  assumes rep: "cref.rep s v xs" and val: "IS_VALID(MsCRefVec_C) t w"
  assumes h: "heap_MsCRefVec_C t w = heap_MsCRefVec_C s v" "heap_typing t = heap_typing s"
             "ghost'state_'' t = ghost'state_'' s" "heap_w32 t = heap_w32 s"
  assumes dj: "ptr_span w ∩ cref.blk s v = {}"
  shows "cref.rep t w xs ∧ cref.blk t w = cref.blk s v"
  using rep val h dj by (simp add: cref.rep_def cref.blk_def)

lemma ms_queue_clear'_spec0:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_clear' q d ∙ s ⦃clear_post s q xs⦄"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  show ?thesis
    unfolding ms_queue_clear'_def
    apply runs_to_vcg
    subgoal by (rule qraw_valid[OF B(1)])
    subgoal by (rule clear_keep[OF B(1)]; (rule lframe_qmap0)?; simp)
    subgoal premises p for da ptr vs
    proof -
      let ?s1 = "heap_MsRefQueue_C.stack_ptr_acquire (Suc 0) vs ptr da s"
      have al1: "(ptr, da) ∈ stack_allocs 1 𝒮 TYPE(MsRefQueue_C) (heap_typing s)" using p(2) by simp
      note sf = stack_alloc_facts[OF al1]
      have acq: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = da" using rq_stack_acquire[OF al1, of vs] by simp_all
      have qst: "queue_fp s q ∩ stack_free (heap_typing s) = {}" by (rule qraw_stack_disj[OF B(1)])
      have dq: "ptr_span ptr ∩ queue_fp s q = {}" using qst sf(2) by blast
      have r1: "queue_rep ?s1 q xs ∧ queue_fp ?s1 q = queue_fp s q" by (rule queue_rep_frame[OF r acq(1) dq])
      have vp: "IS_VALID(MsRefQueue_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sf(3)] acq(2) by simp
      have tyd: "∀x∈ptr_span ptr. fst (da x)" using root_ptr_valid_typed[OF sf(3)] by blast
      have tys: "⋀x. x ∉ ptr_span ptr ⟹ da x = heap_typing s x" using sf(1) by (simp add: typing_frame_def)
      have sfr: "sfresh s {} (ptr_span ptr)" using sf(2) by (auto simp: sfresh_def)
      show ?thesis
        apply (rule runs_to_weaken[OF ms_queue_init'_spec0[OF vp]])
        subgoal premises ip for rr t1
        proof -
          have rr: "rr = Result 0 ∨ rr = Result 1" and qp: "queue_rep t1 ptr []"
           and lf: "lframe (queue_fp t1 ptr) ?s1 t1" and fr: "fresh_in ?s1 (ptr_span ptr) (queue_fp t1 ptr)"
           and tk: "tkeep {} ?s1 t1" and f0: "rr = Result 0 ⟹ queue_fp t1 ptr = ptr_span ptr"
            using ip by (simp_all add: init_post_def)
          have ty1: "∀x∈ptr_span ptr. heap_typing t1 x = da x" using tk acq(2) tyd by (simp add: tkeep_def)
          have NBd: "queue_fp t1 ptr ∩ queue_fp s q = {}"
          proof -
            { fix x assume x: "x ∈ queue_fp t1 ptr" "x ∈ queue_fp s q"
              have xn: "x ∉ ptr_span ptr" using x(2) dq by blast
              have "fst (heap_typing s x)" by (rule qraw_typed[OF B(1) x(2)])
              then have "fst (heap_typing ?s1 x)" using tys[OF xn] acq(2) by simp
              then have False using fr x(1) xn by (auto simp: fresh_in_def) }
            then show ?thesis by blast
          qed
          have r2: "queue_rep t1 q xs ∧ queue_fp t1 q = queue_fp s q"
            using queue_rep_frame[OF r1[THEN conjunct1] lf] NBd r1 by auto
          have L1: "lframe (ptr_span ptr ∪ queue_fp t1 ptr) s t1" by (rule lframe_trans[OF acq(1) lf])
          from rr show ?thesis
          proof
            assume r0: "rr = Result 0"
            have L1': "lframe (ptr_span ptr) s t1" using L1 f0[OF r0] by simp
            have lr: "lframe (ptr_span ptr) s (heap_MsRefQueue_C.stack_ptr_release 1 ptr t1)"
              by (rule rq_stack_release[OF al1 L1' subset_refl])
            have qr: "queue_rep (heap_MsRefQueue_C.stack_ptr_release 1 ptr t1) q xs ∧
                      queue_fp (heap_MsRefQueue_C.stack_ptr_release 1 ptr t1) q = queue_fp s q"
              by (rule queue_rep_frame[OF r lr dq])
            have cp: "clear_post s q xs (Result 0) (heap_MsRefQueue_C.stack_ptr_release 1 ptr t1)"
              unfolding clear_post_def using qr lr sfr by blast
            have rv: "root_ptr_valid (heap_typing t1) ptr" using root_ptr_valid_cong[OF sf(3)] ty1 by simp
            show ?thesis
              unfolding r0
              apply (simp only: case_exception_or_result_Result)
              apply runs_to_vcg
              using cp rv by simp_all
          next
            assume r1': "rr = Result 1"
            obtain Bf where Bf: "qraw t1 ptr Bf" "[] = qlist Bf (unat (qfirst t1 ptr)) (unat (qend t1 ptr))"
              using qp by (rule queue_repE)
            have P: "⋀t2. queue_rep t2 q [] ⟹ lframe (queue_fp t1 q) t1 t2 ⟹
                IS_VALID(MsRefQueue_C) t2 ptr ∧ root_ptr_valid (heap_typing t2) ptr ∧
                clear_post s q xs (Result 1)
                  (heap_MsRefQueue_C.stack_ptr_release 1 ptr (heap_MsRefQueue_C_map q (λa. heap_MsRefQueue_C t2 ptr) t2))"
            proof -
              fix t2 assume q2: "queue_rep t2 q []" and L2: "lframe (queue_fp t1 q) t1 t2"
              have L2': "lframe (queue_fp s q) t1 t2" using L2 r2 by simp
              have dis: "queue_fp s q ∩ queue_fp t1 ptr = {}" using NBd by blast
              note f2 = qraw_frame[OF Bf(1) L2' dis]
              have vq2: "IS_VALID(MsRefQueue_C) t2 q" using q2 by (auto simp: queue_rep_def qraw_def)
              let ?u = "heap_MsRefQueue_C_map q (λa. heap_MsRefQueue_C t2 ptr) t2"
              have vqu: "IS_VALID(MsRefQueue_C) ?u q" using vq2 by simp
              have bsub: "cref.blk t2 (qb ptr) ⊆ queue_fp t1 ptr" using f2 by (auto simp: queue_fp_def)
              have dj: "ptr_span (qb q) ∩ cref.blk t2 (qb ptr) = {}"
                using bsub NBd qb_span[of q] by (auto simp: queue_fp_def)
              have mv: "cref.rep ?u (qb q) Bf ∧ cref.blk ?u (qb q) = cref.blk t2 (qb ptr)"
                by (rule cref_rep_move[OF qraw_vec[OF f2[THEN conjunct1]] qb_valid[OF vqu]]) (use dj in simp_all)
              have dj2: "ptr_span q ∩ cref.blk t2 (qb ptr) = {}" using bsub NBd by (auto simp: queue_fp_def)
              have cur: "qfirst ?u q = qfirst t1 ptr" "qend ?u q = qend t1 ptr" using f2 by simp_all
              have qru: "qraw ?u q Bf" using mv vqu dj2 cur qraw_inv[OF Bf(1)] by (simp add: qraw_def)
              have repu: "queue_rep ?u q []" unfolding queue_rep_def using qru cur Bf(2) by auto
              have fpu: "queue_fp ?u q = ptr_span q ∪ cref.blk t2 (qb ptr)" using mv by (simp add: queue_fp_def)
              have ty2: "∀x∈ptr_span ptr. heap_typing t2 x = da x"
              proof
                fix x assume x: "x ∈ ptr_span ptr"
                then have "x ∉ queue_fp s q" using dq by blast
                then show "heap_typing t2 x = da x" using lframe_typing_out[OF L2'] ty1 x by simp
              qed
              have tyu: "∀x∈ptr_span ptr. heap_typing ?u x = da x" using ty2 by simp
              have lloc: "lframe (ptr_span ptr) ?u (heap_MsRefQueue_C.stack_ptr_release 1 ptr ?u)"
                by (rule rq_stack_release_local[OF al1 tyu])
              have dpu: "ptr_span ptr ∩ queue_fp ?u q = {}"
                using fpu dq f2 by (auto simp: queue_fp_def qraw_def)
              have qF: "queue_rep (heap_MsRefQueue_C.stack_ptr_release 1 ptr ?u) q [] ∧
                        queue_fp (heap_MsRefQueue_C.stack_ptr_release 1 ptr ?u) q = queue_fp ?u q"
                by (rule queue_rep_frame[OF repu lloc dpu])
              have Lu: "lframe (queue_fp s q ∪ (ptr_span ptr ∪ queue_fp t1 ptr)) s ?u"
                by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF L1 L2'] lframe_qmap0]])
                   (auto simp: queue_fp_def)
              have LF: "lframe (queue_fp s q ∪ (ptr_span ptr ∪ queue_fp t1 ptr)) s
                          (heap_MsRefQueue_C.stack_ptr_release 1 ptr ?u)"
                by (rule rq_stack_release[OF al1 Lu]) blast
              have sfq: "sfresh s (queue_fp s q) (ptr_span ptr ∪ queue_fp t1 ptr)"
                using sf(2) fr tys acq(2) by (fastforce simp: sfresh_def fresh_in_def)
              have fpF: "queue_fp (heap_MsRefQueue_C.stack_ptr_release 1 ptr ?u) q ⊆
                         queue_fp s q ∪ (ptr_span ptr ∪ queue_fp t1 ptr)"
                using qF fpu bsub by (auto simp: queue_fp_def)
              have cp: "clear_post s q xs (Result 1) (heap_MsRefQueue_C.stack_ptr_release 1 ptr ?u)"
                unfolding clear_post_def using qF LF sfq fpF by blast
              have vp2: "IS_VALID(MsRefQueue_C) t2 ptr" using f2 by (simp add: qraw_def)
              have rv2: "root_ptr_valid (heap_typing t2) ptr" using root_ptr_valid_cong[OF sf(3)] ty2 by simp
              show "IS_VALID(MsRefQueue_C) t2 ptr ∧ root_ptr_valid (heap_typing t2) ptr ∧
                clear_post s q xs (Result 1)
                  (heap_MsRefQueue_C.stack_ptr_release 1 ptr (heap_MsRefQueue_C_map q (λa. heap_MsRefQueue_C t2 ptr) t2))"
                using vp2 rv2 cp by simp
            qed
            show ?thesis
              unfolding r1'
              apply (simp only: case_exception_or_result_Result)
              supply release_vcg[OF r2[THEN conjunct1], runs_to_vcg]
              apply runs_to_vcg
              subgoal premises p2 for t2 using p2(1) by (auto simp: queue_rep_def qraw_def)
              subgoal premises p2 for t2 by (rule P[OF p2(1,3), THEN conjunct1])
              subgoal premises p2 for t2 by (rule P[OF p2(1,3), THEN conjunct2, THEN conjunct1])
              subgoal premises p2 for t2
                unfolding One_nat_def[symmetric] by (rule P[OF p2(1,3), THEN conjunct2, THEN conjunct2])
              done
          qed
        qed
        done
    qed
    done
qed


lemma ms_queue_clear'_spec:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_clear' q d ∙ s ⦃λr t.
     (r = Result 1 ∧ queue_rep t q [] ∧
        (∃B. lframe (queue_fp s q ∪ B) s t ∧ sfresh s (queue_fp s q) B ∧ queue_fp t q ⊆ queue_fp s q ∪ B)) ∨
     (r = Result 0 ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧ (∃B. lframe B s t ∧ sfresh s {} B))⦄"
  using ms_queue_clear'_spec0[OF r] unfolding clear_post_def .


section ‹‹ms_queue_insert››

text ‹Stack-allocated ‹MsCRefVec› (the local ‹buffer› of ‹ms_queue_insert›).›
lemma cv_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsCRefVec_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsCRefVec_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsCRefVec_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have l0: "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsCRefVec_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    by (rule lframe_heap_MsCRefVec_C_upd0) simp
  from lframe_trans[OF l0 this] show ?thesis by (simp add: heap_MsCRefVec_C.stack_ptr_acquire_def)
qed

lemma cv_stack_release:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsCRefVec_C) (heap_typing s)"
  assumes fr: "lframe A s u" and sub: "ptr_span p ⊆ A"
  shows "lframe A s (heap_MsCRefVec_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsCRefVec_C_update (λh. h(p := ZERO(MsCRefVec_C))) u"
  have f0: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsCRefVec_C_upd0) simp
  have f1: "lframe A s ?u'" using lframe_trans[OF fr f0] sub by (simp add: Un_absorb2)
  have tf: "typing_frame A (heap_typing s) (stack_releases 1 p (heap_typing ?u'))"
    by (rule stack_release_typing_frame[OF f(4) f(2) lframe_typing[OF f1] sub])
  have "heap_MsCRefVec_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsCRefVec_C.stack_ptr_release_def)
  also have "… = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈" by (rule heap_typing_update_rec)
  finally have e: "heap_MsCRefVec_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈" .
  have "lframe A s (?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈)"
    using f1 tf by (simp add: lframe_def heaps_agree_def)
  then show ?thesis using e by simp
qed

lemma cv_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsCRefVec_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsCRefVec_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsCRefVec_C_update (λh. h(p := ZERO(MsCRefVec_C))) u"
  have f1: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsCRefVec_C_upd0) simp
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsCRefVec_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsCRefVec_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsCRefVec_C)"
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
  have "heap_MsCRefVec_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsCRefVec_C.stack_ptr_release_def)
  also have "… = ?u'⦇heap_typing := stack_releases 1 p (heap_typing ?u')⦈" by (rule heap_typing_update_rec)
  finally have "heap_MsCRefVec_C.stack_ptr_release 1 p u = ?u'⦇heap_typing := ?f⦈" by simp
  then show ?thesis using L by simp
qed

text ‹The ring successor, folded so that the VCG does not split on it.›
definition nwrap :: "64 word ⇒ 64 word ⇒ 64 word" where
  "nwrap n x ≡ if x = n then 0 else x"

text ‹Copy loop of the growth path (lines 82-83): cells ‹[0, i)› of the new
  block hold the first ‹i› queued references.›
definition gl_inv ::
  "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word list ⇒ 32 word ptr ⇒ 32 word list ⇒ addr set ⇒ 64 word ⇒
   lifted_globals ⇒ bool" where
  "gl_inv t3 q B data xs NB i u ≡
     unat i ≤ length xs ∧ (∃h. u = heap_w32_update (λ_. h) t3) ∧ qraw u q B ∧ queue_fp u q = queue_fp t3 q ∧
     dedicated_heap_MsRefQueue_C u q = dedicated_heap_MsRefQueue_C t3 q ∧
     (∀j < unat i. heap_w32 u (data +⇩p int j) = xs ! j) ∧ lframe NB t3 u"

lemma grow_loop:
  assumes B: "qraw t3 q B" "xs = qlist B (unat (qfirst t3 q)) (unat (qend t3 q))"
  assumes D1: "∀j<length xs. IS_VALID(32 word) t3 (data +⇩p int j)"
      and D2: "∀j<length xs. ptr_span (data +⇩p int j) ⊆ NB"
      and D3: "NB ∩ queue_fp t3 q = {}"
      and D4: "∀j k. j < length xs ⟶ k < length xs ⟶ j ≠ k ⟶ data +⇩p int j ≠ data +⇩p int k"
  shows "(whileLoop (λi s. i < word_of_nat (length xs))
           (λi. do {
                 ret'unsigned_long'1 ← gets_the (queue_index' q i);
                 guard (λs. IS_VALID(32 word) s (data +⇩p uint i));
                 guard (λs. IS_VALID(MsRefQueue_C) s q);
                 guard (λs. IS_VALID(32 word) s
                        (MsCRefVec_C.data_C (buffer_C (heap_MsRefQueue_C s q)) +⇩p uint ret'unsigned_long'1));
                 modify (λs. heap_w32_update
                        (λa. a(data +⇩p uint i :=
                                 a (MsCRefVec_C.data_C (buffer_C (heap_MsRefQueue_C s q)) +⇩p
                                    uint ret'unsigned_long'1))) s);
                 return (i + 1)
               }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ t3
         ⦃λr u. ∃i. r = Result i ∧ unat i = length xs ∧ gl_inv t3 q B data xs NB i u⦄"
proof (rule runs_to_whileLoop_res'[where I="gl_inv t3 q B data xs NB" and R="measure (λ(i, s). length xs - unat i)"])
  have lb: "length xs < 2^62" using queue_len_bound[OF B(1)] B(2) by simp
  have ul: "unat (word_of_nat (length xs) :: 64 word) = length xs" using lb by (simp add: unat_of_nat_eq)
  show "wf (measure (λ(i, s). length xs - unat i))" by simp
  show "gl_inv t3 q B data xs NB 0 t3"
    using B(1) by (auto simp: gl_inv_def intro!: exI[of _ "heap_w32 t3"])
  fix i u
  assume c: "¬ i < word_of_nat (length xs)" and inv: "gl_inv t3 q B data xs NB i u"
  then show "∃j. Result i = Result j ∧ unat j = length xs ∧ gl_inv t3 q B data xs NB j u"
    using ul by (auto simp: gl_inv_def word_less_nat_alt)
next
  have lb: "length xs < 2^62" using queue_len_bound[OF B(1)] B(2) by simp
  have ul: "unat (word_of_nat (length xs) :: 64 word) = length xs" using lb by (simp add: unat_of_nat_eq)
  fix i u
  assume c: "i < word_of_nat (length xs)" and inv: "gl_inv t3 q B data xs NB i u"
  have il: "unat i < length xs" using c ul by (simp add: word_less_nat_alt)
  obtain h where u: "u = heap_w32_update (λ_. h) t3" using inv by (auto simp: gl_inv_def)
  have qu: "qraw u q B" and fpu: "queue_fp u q = queue_fp t3 q"
   and dd: "dedicated_heap_MsRefQueue_C u q = dedicated_heap_MsRefQueue_C t3 q"
   and lu: "lframe NB t3 u" and cells: "∀j < unat i. heap_w32 u (data +⇩p int j) = xs ! j"
    using inv by (simp_all add: gl_inv_def)
  have Bu: "xs = qlist B (unat (qfirst u q)) (unat (qend u q))" using B(2) dd by simp
  note e = queue_elem[OF qu Bu il]
  let ?k = "qidx (length B) (unat (qfirst u q)) (unat i)"
  have i1: "unat (i + 1) = Suc (unat i)" using il lb by (subst unat_add_lem[THEN iffD1]) simp_all
  have vsrc: "IS_VALID(32 word) u (qdata u q +⇩p int ?k)" using cref.rep_cell_valid[OF qraw_vec[OF qu] e(3)] .
  have val: "heap_w32 u (qdata u q +⇩p int ?k) = xs ! unat i" using cref.rep_cell_val[OF qraw_vec[OF qu] e(2)] e(4) by simp
  let ?c = "data +⇩p int (unat i)"
  let ?u' = "heap_w32_update (λa. a(?c := xs ! unat i)) u"
  have vdst: "IS_VALID(32 word) u ?c" using D1[rule_format, OF il] u by simp
  have fr: "lframe (ptr_span ?c) u ?u'" by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have csub: "ptr_span ?c ⊆ NB" using D2[rule_format, OF il] by simp
  have f2: "qraw ?u' q B ∧ queue_fp ?u' q = queue_fp u q ∧
            dedicated_heap_MsRefQueue_C ?u' q = dedicated_heap_MsRefQueue_C u q"
    by (rule qraw_frame[OF qu fr]) (use csub D3 fpu in blast)
  have inv': "gl_inv t3 q B data xs NB (i + 1) ?u'"
    unfolding gl_inv_def
  proof (intro conjI)
    show "unat (i + 1) ≤ length xs" using i1 il by simp
    show "∃h. ?u' = heap_w32_update (λ_. h) t3" by (rule exI[of _ "(heap_w32 u)(?c := xs ! unat i)"]) (simp add: u)
    show "qraw ?u' q B" using f2 by simp
    show "queue_fp ?u' q = queue_fp t3 q" using f2 fpu by simp
    show "dedicated_heap_MsRefQueue_C ?u' q = dedicated_heap_MsRefQueue_C t3 q" using f2 dd by simp
    from lframe_trans[OF lu lframe_mono[OF fr csub]] show "lframe NB t3 ?u'" by simp
    show "∀j < unat (i + 1). heap_w32 ?u' (data +⇩p int j) = xs ! j"
    proof (intro allI impI)
      fix j assume j: "j < unat (i + 1)"
      show "heap_w32 ?u' (data +⇩p int j) = xs ! j"
      proof (cases "j = unat i")
        case True then show ?thesis by simp
      next
        case False
        then have "data +⇩p int j ≠ ?c" using D4[rule_format, of j "unat i"] j i1 il by simp
        then show ?thesis using cells j i1 False by (simp add: fun_upd_apply)
      qed
    qed
  qed
  have dq: "qdata u q = qdata t3 q" using u by simp
  show "(do {
                 ret'unsigned_long'1 ← gets_the (queue_index' q i);
                 guard (λs. IS_VALID(32 word) s (data +⇩p uint i));
                 guard (λs. IS_VALID(MsRefQueue_C) s q);
                 guard (λs. IS_VALID(32 word) s
                        (MsCRefVec_C.data_C (buffer_C (heap_MsRefQueue_C s q)) +⇩p uint ret'unsigned_long'1));
                 modify (λs. heap_w32_update
                        (λa. a(data +⇩p uint i :=
                                 a (MsCRefVec_C.data_C (buffer_C (heap_MsRefQueue_C s q)) +⇩p
                                    uint ret'unsigned_long'1))) s);
                 return (i + 1)
               }) ∙ u ⦃λr s'. ∀b. r = Result b ⟶ gl_inv t3 q B data xs NB b s' ∧
                ((b, s'), (i, u)) ∈ measure (λ(i, s). length xs - unat i)⦄"
    supply queue_index_vcg[OF qu, runs_to_vcg]
    apply runs_to_vcg
    subgoal using e(1) by auto
    subgoal using vdst by simp
    subgoal by (rule qraw_valid[OF qu])
    subgoal using vsrc e(6) by simp
    subgoal
      apply (simp only: heap_w32_upd_read)
      using inv' val e(6) by simp
    subgoal using i1 il by simp
    done
qed

definition insert_post :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word list ⇒ 32 word ⇒
                           ('e::default, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "insert_post s q xs v r t ≡
     (r = Result 1 ∧ queue_rep t q (xs @ [v]) ∧
        (∃B. lframe (queue_fp s q ∪ B) s t ∧ sfresh s (queue_fp s q) B ∧ queue_fp t q ⊆ queue_fp s q ∪ B)) ∨
     (r = Result 0 ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧ (∃B. lframe B s t ∧ sfresh s {} B))"

lemma insert_post_fail: "queue_rep s q xs ⟹ insert_post s q xs v (Result 0) s"
  unfolding insert_post_def by (auto intro!: exI[of _ "{}"])

lemma insert_nogrow:
  fixes NX :: "64 word" and v :: "32 word"
  assumes B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" and n: "qsize s q ≠ 0"
  assumes nx: "unat NX = (if Suc (unat (qend s q)) = length B then 0 else Suc (unat (qend s q)))"
              "unat NX ≠ unat (qfirst s q)"
  defines "T ≡ heap_w32_update (λa. a(qdata s q +⇩p uint (qend s q) := v))
                 (heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. NX) (heap_MsRefQueue_C s q)) s)"
  shows "IS_VALID(32 word) s (qdata s q +⇩p uint (qend s q)) ∧ insert_post s q xs v (Result 1) T"
proof -
  let ?n = "length B" let ?e = "unat (qend s q)" let ?f = "unat (qfirst s q)"
  have N: "0 < ?n" using n qraw_len[OF B(1)] by (simp add: unat_gt_0)
  note P = qlist_push[OF qraw_inv[OF B(1)] N nx(1) nx(2)]
  have rv: "cref.rep s (qb q) B" by (rule qraw_vec[OF B(1)])
  have ec: "?e < unat (qcap s q)" using P[THEN conjunct2, THEN conjunct1] cref.rep_cap[OF rv] by linarith
  let ?s' = "heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. NX) (heap_MsRefQueue_C s q)) s"
  have h': "heap_MsCRefVec_C ?s' = heap_MsCRefVec_C s" "heap_typing ?s' = heap_typing s"
           "ghost'state_'' ?s' = ghost'state_'' s" "heap_w32 ?s' = heap_w32 s" by simp_all
  have rv': "cref.rep ?s' (qb q) B" using rv h' by (simp add: cref.rep_def cref.blk_def)
  have c: "cref.rep T (qb q) (B[?e := v]) ∧ cref.blk T (qb q) = cref.blk ?s' (qb q) ∧ cref.fp T (qb q) = cref.fp ?s' (qb q)"
  proof (rule cref.rep_set_cell[OF rv' P[THEN conjunct2, THEN conjunct1]])
    have cellT: "heap_w32 T = (heap_w32 s)(qdata s q +⇩p int ?e := v)" by (simp add: T_def fun_eq_iff)
    show "heap_w32 T (qdata ?s' q +⇩p int ?e) = v" using cellT h' by simp
    show "⋀j. j < length B ⟹ j ≠ ?e ⟹ heap_w32 T (qdata ?s' q +⇩p int j) = heap_w32 ?s' (qdata ?s' q +⇩p int j)"
    proof -
      fix j assume j: "j < length B" "j ≠ ?e"
      have "qdata s q +⇩p int j ≠ qdata s q +⇩p int ?e"
        using cref.cell_cc_neq[OF rv, of j ?e] j cref.rep_cap[OF rv] ec by simp
      then show "heap_w32 T (qdata ?s' q +⇩p int j) = heap_w32 ?s' (qdata ?s' q +⇩p int j)" using cellT h' by simp
    qed
  qed (simp_all add: T_def)
  have bl: "cref.blk ?s' (qb q) = cref.blk s (qb q)" using h' by (simp add: cref.blk_def)
  have qr: "qraw T q (B[?e := v])" using c bl B(1) P by (simp add: qraw_def T_def)
  have rep: "queue_rep T q (xs @ [v])" unfolding queue_rep_def
    by (rule exI[of _ "B[?e := v]"]) (use qr P B(2) in ‹simp add: T_def›)
  have fr: "lframe (queue_fp s q) s T"
  proof -
    have "lframe (cref.blk s (qb q)) ?s' T" unfolding T_def
      by (rule lframe_heap_w32_upd[where v="qdata s q +⇩p uint (qend s q)"]) (use cref.rep_cell_span[OF ec] in ‹auto simp: fun_upd_apply›)
    from lframe_trans[OF lframe_qmap0 this] show ?thesis by (rule lframe_mono) (auto simp: queue_fp_def)
  qed
  have fp: "queue_fp T q = queue_fp s q" using c bl by (simp add: queue_fp_def)
  have v: "IS_VALID(32 word) s (qdata s q +⇩p uint (qend s q))" using cref.rep_cell_valid[OF rv ec] by simp
  show ?thesis unfolding insert_post_def using v rep fr fp by (auto intro!: exI[of _ "{}"])
qed

lemma ms_queue_insert'_spec0:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_insert' q v ∙ s ⦃insert_post s q xs v⦄"
proof -
  obtain B where B: "qraw s q B" "xs = qlist B (unat (qfirst s q)) (unat (qend s q))" using r by (rule queue_repE)
  have eb: "unat (qend s q + 1) = Suc (unat (qend s q))"
           "(qend s q + 1 = qsize s q) = (Suc (unat (qend s q)) = length B)"
           "(qend s q + 1 = qfirst s q) = (Suc (unat (qend s q)) = unat (qfirst s q))"
           "(qfirst s q = 0) = (unat (qfirst s q) = 0)"
  proof -
    have el: "unat (qend s q) < 2^62"
      using qraw_inv[OF B(1)] qraw_bound[OF B(1)] by (auto simp: qinv_def split: if_splits)
    show u: "unat (qend s q + 1) = Suc (unat (qend s q))"
      using el by (subst unat_add_lem[THEN iffD1]) simp_all
    show "(qend s q + 1 = qsize s q) = (Suc (unat (qend s q)) = length B)"
      using u qraw_len[OF B(1)] by (metis word_unat.Rep_inject)
    show "(qend s q + 1 = qfirst s q) = (Suc (unat (qend s q)) = unat (qfirst s q))"
      using u by (metis word_unat.Rep_inject)
    show "(qfirst s q = 0) = (unat (qfirst s q) = 0)" by (simp add: unat_eq_zero)
  qed
  have nw: "unat (nwrap (qsize s q) (qend s q + 1)) =
              (if Suc (unat (qend s q)) = length B then 0 else Suc (unat (qend s q)))"
           "(nwrap (qsize s q) (qend s q + 1) = qfirst s q) =
              (unat (nwrap (qsize s q) (qend s q + 1)) = unat (qfirst s q))"
    subgoal using eb(1,2) by (simp add: nwrap_def)
    subgoal by (rule word_unat.Rep_inject[symmetric])
    done
  show ?thesis
    unfolding ms_queue_insert'_def nwrap_def[symmetric]
    apply runs_to_vcg
    subgoal by (rule qraw_valid[OF B(1)])
    subgoal by (rule insert_post_fail[OF r])
    subgoal premises p
      by (rule insert_nogrow[OF B p(1), where NX="nwrap (qsize s q) (qend s q + 1)", THEN conjunct1])
         (use p nw in simp_all)
    subgoal premises p
      by (rule insert_nogrow[OF B p(1), where NX="nwrap (qsize s q) (qend s q + 1)", THEN conjunct2])
         (use p nw in simp_all)
    subgoal by (rule insert_post_fail[OF r])
    subgoal premises p for d ptr vs
    proof -
      let ?n = "qsize s q" let ?N = "length B"
      let ?s1 = "heap_MsCRefVec_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsCRefVec_C) (heap_typing s)" using p(4) by simp
      note sf = stack_alloc_facts[OF al1]
      have acq: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using cv_stack_acquire[OF al1, of vs] by simp_all
      have qst: "queue_fp s q ∩ stack_free (heap_typing s) = {}" by (rule qraw_stack_disj[OF B(1)])
      have dq: "ptr_span ptr ∩ queue_fp s q = {}" using qst sf(2) by blast
      have vp: "IS_VALID(MsCRefVec_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sf(3)] acq(2) by simp
      have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sf(3)] by blast
      have tys: "⋀x. x ∉ ptr_span ptr ⟹ d x = heap_typing s x" using sf(1) by (simp add: typing_frame_def)
      have sfr: "sfresh s {} (ptr_span ptr)" using sf(2) by (auto simp: sfresh_def)
      have N0: "0 < ?N" using p(1) qraw_len[OF B(1)] by (simp add: unat_gt_0)
      have Nb: "?N ≤ 2^62" by (rule qraw_bound[OF B(1)])
      have fl: "(if Suc (unat (qend s q)) = ?N then 0 else Suc (unat (qend s q))) = unat (qfirst s q)"
        using nw(2) p(2) unfolding nw(1) by simp
      have full: "length xs = ?N - 1"
        using qlist_full[OF qraw_inv[OF B(1)] N0 fl] B(2) by simp
      have uN: "unat ?n = ?N" using qraw_len[OF B(1)] by simp
      have ux: "unat (?n div 2 + ?n mod 2) = ?N div 2 + ?N mod 2"
      proof -
        have "unat (?n div 2) = ?N div 2" using uN by (simp add: unat_div)
        moreover have "unat (?n mod 2) = ?N mod 2" using uN by (simp add: unat_mod)
        ultimately show ?thesis using Nb by (subst unat_add_lem[THEN iffD1]) simp_all
      qed
      have uM: "unat (?n + (?n div 2 + ?n mod 2)) = ?N + (?N div 2 + ?N mod 2)"
        using ux uN Nb by (subst unat_add_lem[THEN iffD1]) simp_all
      have NM: "?N < ?N + (?N div 2 + ?N mod 2)" using N0 by presburger
      text ‹The queue survives the stack allocation.›
      have r1: "qraw ?s1 q B ∧ queue_fp ?s1 q = queue_fp s q ∧
                dedicated_heap_MsRefQueue_C ?s1 q = dedicated_heap_MsRefQueue_C s q"
        by (rule qraw_frame[OF B(1) acq(1) dq])
      text ‹Failure of the reservation.›
      have FAIL: "⋀t1 A. lframe A ?s1 t1 ⟹ A ⊆ ptr_span ptr ⟹ heap_typing t1 = heap_typing ?s1 ⟹
                     root_ptr_valid (heap_typing t1) ptr ∧
                     insert_post s q xs v (Result 0) (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr t1)"
      proof -
        fix t1 A assume l1: "lframe A ?s1 t1" and A: "A ⊆ ptr_span ptr" and ty1: "heap_typing t1 = heap_typing ?s1"
        have L: "lframe (ptr_span ptr) s t1" using lframe_trans[OF acq(1) lframe_mono[OF l1 A]] by simp
        have lr: "lframe (ptr_span ptr) s (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr t1)"
          using cv_stack_release[OF al1 L subset_refl] by simp
        have qr: "queue_rep (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr t1) q xs ∧
                  queue_fp (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr t1) q = queue_fp s q"
          by (rule queue_rep_frame[OF r lr dq])
        show "root_ptr_valid (heap_typing t1) ptr ∧
              insert_post s q xs v (Result 0) (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr t1)"
          using sf(3) ty1 acq(2) qr lr sfr unfolding insert_post_def by auto
      qed
      text ‹The reservation of the new block.›
      have CH: "⋀t1 t2 A. lframe A ?s1 t1 ⟹ A ⊆ ptr_span ptr ⟹ heap_typing t1 = heap_typing ?s1 ⟹
           cref.blk t1 ptr = {} ⟹ cref.rep t2 ptr [] ⟹ lframe (cref.fp t1 ptr ∪ cref.blk t2 ptr) t1 t2 ⟹
           fresh_in t1 (cref.fp t1 ptr) (cref.blk t2 ptr) ⟹ vstep t1 ptr t2 ⟹
           qraw t2 q B ∧ queue_fp t2 q = queue_fp s q ∧
           dedicated_heap_MsRefQueue_C t2 q = dedicated_heap_MsRefQueue_C s q ∧
           cref.blk t2 ptr ∩ queue_fp s q = {} ∧ ptr_span ptr ∩ cref.blk t2 ptr = {} ∧
           lframe (ptr_span ptr ∪ cref.blk t2 ptr) s t2 ∧ sfresh s (queue_fp s q) (ptr_span ptr ∪ cref.blk t2 ptr) ∧
           (∀x∈ptr_span ptr. heap_typing t2 x = d x)"
      proof -
        fix t1 t2 A
        assume l1: "lframe A ?s1 t1" and A: "A ⊆ ptr_span ptr" and ty1: "heap_typing t1 = heap_typing ?s1"
           and b1: "cref.blk t1 ptr = {}" and rp2: "cref.rep t2 ptr []"
           and l2: "lframe (cref.fp t1 ptr ∪ cref.blk t2 ptr) t1 t2"
           and fr2: "fresh_in t1 (cref.fp t1 ptr) (cref.blk t2 ptr)" and vs2: "vstep t1 ptr t2"
        have fp1: "cref.fp t1 ptr = ptr_span ptr" using b1 by (simp add: cref.fp_def)
        have L1: "lframe (ptr_span ptr) ?s1 t1" by (rule lframe_mono[OF l1 A])
        have f1: "qraw t1 q B ∧ queue_fp t1 q = queue_fp s q ∧
                  dedicated_heap_MsRefQueue_C t1 q = dedicated_heap_MsRefQueue_C s q"
          using qraw_frame[OF r1[THEN conjunct1] L1] r1 dq by auto
        have NBd: "cref.blk t2 ptr ∩ queue_fp s q = {}"
        proof -
          { fix x assume x: "x ∈ cref.blk t2 ptr" "x ∈ queue_fp s q"
            have xn: "x ∉ ptr_span ptr" using x(2) dq by blast
            have "fst (heap_typing s x)" by (rule qraw_typed[OF B(1) x(2)])
            then have "fst (heap_typing t1 x)" using tys[OF xn] acq(2) ty1 by simp
            then have False using fr2 x(1) xn fp1 by (auto simp: fresh_in_def) }
          then show ?thesis by blast
        qed
        have f2: "qraw t2 q B ∧ queue_fp t2 q = queue_fp t1 q ∧
                  dedicated_heap_MsRefQueue_C t2 q = dedicated_heap_MsRefQueue_C t1 q"
          by (rule qraw_frame[OF f1[THEN conjunct1] l2]) (use f1 fp1 NBd dq in blast)
        have dj: "ptr_span ptr ∩ cref.blk t2 ptr = {}" by (rule cref.rep_disj[OF rp2])
        have L2: "lframe (ptr_span ptr ∪ cref.blk t2 ptr) s t2"
          using lframe_trans[OF lframe_trans[OF acq(1) L1] l2] fp1 by simp
        have sfq: "sfresh s (queue_fp s q) (ptr_span ptr ∪ cref.blk t2 ptr)"
          using sf(2) fr2 fp1 tys acq(2) ty1 by (fastforce simp: sfresh_def fresh_in_def)
        have ty2: "∀x∈ptr_span ptr. heap_typing t2 x = d x"
          using vs2 b1 ty1 acq(2) tyd by (simp add: vstep_def tkeep_def)
        show "qraw t2 q B ∧ queue_fp t2 q = queue_fp s q ∧
           dedicated_heap_MsRefQueue_C t2 q = dedicated_heap_MsRefQueue_C s q ∧
           cref.blk t2 ptr ∩ queue_fp s q = {} ∧ ptr_span ptr ∩ cref.blk t2 ptr = {} ∧
           lframe (ptr_span ptr ∪ cref.blk t2 ptr) s t2 ∧ sfresh s (queue_fp s q) (ptr_span ptr ∪ cref.blk t2 ptr) ∧
           (∀x∈ptr_span ptr. heap_typing t2 x = d x)"
          using f1 f2 NBd dj L2 sfq ty2 by simp
      qed
      show ?thesis
        apply (rule cref_init_vcgR[OF vp])
        apply (simp only: case_exception_or_result_Result)
        supply cref_reserve_vcg2[where xs="[]", runs_to_vcg] queue_size_vcg[where q=q and xs=xs, runs_to_vcg]
        apply runs_to_vcg
        subgoal by (rule cref.rep_valid)
        prefer 3
        subgoal premises pp for t by (rule FAIL[OF pp(3) _ pp(4), THEN conjunct1]) simp
        prefer 3
        subgoal premises pp for t by (rule FAIL[OF pp(3) _ pp(4), THEN conjunct2]) simp
        subgoal premises pp for t1 t2
        proof -
          note C = CH[OF pp(3) _ pp(4) pp(2) pp(7) pp(9) pp(10) pp(11), simplified]
          let ?t3 = "heap_MsCRefVec_C_update (λh. h(ptr := MsCRefVec_C.size_C_update
                       (λ_. ?n + (?n div 2 + ?n mod 2)) (h ptr))) t2"
          have l3: "lframe (ptr_span ptr) t2 ?t3" by (rule lframe_heap_MsCRefVec_C_upd0) simp
          have f3: "qraw ?t3 q B ∧ queue_fp ?t3 q = queue_fp t2 q ∧
                    dedicated_heap_MsRefQueue_C ?t3 q = dedicated_heap_MsRefQueue_C t2 q"
            by (rule qraw_frame[OF C[THEN conjunct1] l3]) (use C dq in auto)
          show ?thesis unfolding queue_rep_def using f3 C B(2) by auto
        qed
        subgoal premises pp for t1 t2
        proof -
          note C = CH[OF pp(3) _ pp(4) pp(2) pp(7) pp(9) pp(10) pp(11), simplified]
          let ?t3 = "heap_MsCRefVec_C_update (λh. h(ptr := MsCRefVec_C.size_C_update
                       (λ_. ?n + (?n div 2 + ?n mod 2)) (h ptr))) t2"
          let ?data = "MsCRefVec_C.data_C (heap_MsCRefVec_C t2 ptr)"
          let ?NB = "cref.blk t2 ptr"
          have l3: "lframe (ptr_span ptr) t2 ?t3" by (rule lframe_heap_MsCRefVec_C_upd0) simp
          have f3: "qraw ?t3 q B ∧ queue_fp ?t3 q = queue_fp t2 q ∧
                    dedicated_heap_MsRefQueue_C ?t3 q = dedicated_heap_MsRefQueue_C t2 q"
            by (rule qraw_frame[OF C[THEN conjunct1] l3]) (use C dq in auto)
          have cap: "?N + (?N div 2 + ?N mod 2) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t2 ptr))"
            using pp(8) uM by simp
          have lM: "length xs < ?N + (?N div 2 + ?N mod 2)" using full N0 by arith
          have D1: "∀j<length xs. IS_VALID(32 word) ?t3 (?data +⇩p int j)"
            using cref.rep_cell_valid[OF pp(7)] cap lM by simp
          have D2: "∀j<length xs. ptr_span (?data +⇩p int j) ⊆ ?NB"
            using cref.rep_cell_span[of _ t2 ptr] cap lM by simp
          have D3: "?NB ∩ queue_fp ?t3 q = {}" using f3 C by auto
          have D4: "∀j k. j < length xs ⟶ k < length xs ⟶ j ≠ k ⟶ ?data +⇩p int j ≠ ?data +⇩p int k"
            using cref.cell_cc_neq[OF pp(7)] cap lM by simp
          have xs3: "xs = qlist B (unat (qfirst ?t3 q)) (unat (qend ?t3 q))" using f3 C B(2) by simp
          let ?M = "?N + (?N div 2 + ?N mod 2)"
          let ?c = "?data +⇩p uint (word_of_nat (length xs) :: 64 word)"
          have uc: "uint (word_of_nat (length xs) :: 64 word) = int (length xs)"
            by (rule uint_of_nat64) (use full Nb in simp)
          have rp2: "cref.rep t2 ptr []" by (rule pp(7))
          have ty3: "heap_typing ?t3 = heap_typing t2" "ghost'state_'' ?t3 = ghost'state_'' t2" by simp_all
          have fq: "queue_fp ?t3 q = queue_fp s q" using f3 C by simp
          have Dq: "(ptr_span ptr ∪ ?NB) ∩ queue_fp s q = {}" using dq C by blast
          have csp: "ptr_span ?c ⊆ ?NB" using cref.rep_cell_span[of "length xs" t2 ptr] cap lM uc by simp
          text ‹After the copy loop: the cell write.›
          have AFT: "⋀va u. unat va = length xs ⟹ gl_inv ?t3 q B ?data xs ?NB va u ⟹
              IS_VALID(32 word) u ?c ∧
              qraw (heap_w32_update (λh. h(?c := v)) u) q B ∧
              queue_fp (heap_w32_update (λh. h(?c := v)) u) q = queue_fp s q ∧
              lframe (queue_fp s q ∪ (ptr_span ptr ∪ ?NB)) s (heap_w32_update (λh. h(?c := v)) u) ∧
              heap_typing (heap_w32_update (λh. h(?c := v)) u) = heap_typing t2 ∧
              cref.rep (heap_w32_update (λh. h(?c := v)) u) ptr
                (map (λj. heap_w32 (heap_w32_update (λh. h(?c := v)) u) (?data +⇩p int j)) [0..<?M]) ∧
              cref.blk (heap_w32_update (λh. h(?c := v)) u) ptr = ?NB ∧
              (∀j ≤ length xs. heap_w32 (heap_w32_update (λh. h(?c := v)) u) (?data +⇩p int j) = (xs @ [v]) ! j)"
          proof -
            fix va u assume ul: "unat va = length xs" and gi: "gl_inv ?t3 q B ?data xs ?NB va u"
            obtain h where u: "u = heap_w32_update (λ_. h) ?t3" using gi by (auto simp: gl_inv_def)
            have qu: "qraw u q B" and fpu: "queue_fp u q = queue_fp ?t3 q" and lu: "lframe ?NB ?t3 u"
             and cells: "∀j < unat va. heap_w32 u (?data +⇩p int j) = xs ! j" and vl: "unat va ≤ length xs"
              using gi by (simp_all add: gl_inv_def)
            let ?u5 = "heap_w32_update (λh. h(?c := v)) u"
            have vc: "IS_VALID(32 word) u ?c" using cref.rep_cell_valid[OF rp2, of "length xs"] cap lM uc u by simp
            have l5: "lframe (ptr_span ?c) u ?u5" by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
            have f5: "qraw ?u5 q B ∧ queue_fp ?u5 q = queue_fp u q ∧
                      dedicated_heap_MsRefQueue_C ?u5 q = dedicated_heap_MsRefQueue_C u q"
              by (rule qraw_frame[OF qu l5]) (use csp Dq fpu fq in blast)
            have L5: "lframe (queue_fp s q ∪ (ptr_span ptr ∪ ?NB)) s ?u5"
              by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF
                    C[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] l3] lu] l5]])
                 (use csp in auto)
            have ty5: "heap_typing ?u5 = heap_typing t2" using u by simp
            have r5: "cref.rep ?u5 ptr (map (λj. heap_w32 ?u5 (?data +⇩p int j)) [0..<?M]) ∧
                      cref.blk ?u5 ptr = cref.blk t2 ptr ∧ cref.fp ?u5 ptr = cref.fp t2 ptr"
              by (rule cref.rep_update[OF rp2]) (use u uM cap in simp_all)
            have vals: "∀j ≤ length xs. heap_w32 ?u5 (?data +⇩p int j) = (xs @ [v]) ! j"
            proof (intro allI impI)
              fix j assume j: "j ≤ length xs"
              show "heap_w32 ?u5 (?data +⇩p int j) = (xs @ [v]) ! j"
              proof (cases "j = length xs")
                case True then show ?thesis using uc by simp
              next
                case False
                then have jl: "j < length xs" using j by simp
                have "?data +⇩p int j ≠ ?data +⇩p int (length xs)"
                  using cref.cell_cc_neq[OF rp2, of j "length xs"] cap lM jl by simp
                then show ?thesis using cells jl ul uc by (simp add: nth_append)
              qed
            qed
            show "IS_VALID(32 word) u ?c ∧ qraw ?u5 q B ∧ queue_fp ?u5 q = queue_fp s q ∧
              lframe (queue_fp s q ∪ (ptr_span ptr ∪ ?NB)) s ?u5 ∧ heap_typing ?u5 = heap_typing t2 ∧
              cref.rep ?u5 ptr (map (λj. heap_w32 ?u5 (?data +⇩p int j)) [0..<?M]) ∧
              cref.blk ?u5 ptr = ?NB ∧ (∀j ≤ length xs. heap_w32 ?u5 (?data +⇩p int j) = (xs @ [v]) ! j)"
              using vc f5 fpu fq L5 ty5 r5 vals by simp
          qed
          have FIN: "⋀va u u6. unat va = length xs ⟹ gl_inv ?t3 q B ?data xs ?NB va u ⟹
              lframe (cref.fp (heap_w32_update (λh. h(?c := v)) u) (qb q)) (heap_w32_update (λh. h(?c := v)) u) u6 ⟹
              IS_VALID(MsCRefVec_C) u6 ptr ∧ IS_VALID(MsRefQueue_C) u6 q ∧ root_ptr_valid (heap_typing u6) ptr ∧
              insert_post s q xs v (Result 1) (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr
                (heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. ?n)
                  (heap_MsRefQueue_C (heap_MsRefQueue_C_map q (λ_. first_C_update (λ_. 0)
                    (heap_MsRefQueue_C (heap_MsRefQueue_C_map q (λ_. buffer_C_update
                      (λr. heap_MsCRefVec_C u6 ptr) (heap_MsRefQueue_C u6 q)) u6) q)) u6) q)) u6))"
          proof -
            fix va u u6
            assume ul: "unat va = length xs" and gi: "gl_inv ?t3 q B ?data xs ?NB va u"
            let ?u5 = "heap_w32_update (λh. h(?c := v)) u"
            assume l6: "lframe (cref.fp ?u5 (qb q)) ?u5 u6"
            note A = AFT[OF ul gi]
            let ?B' = "map (λj. heap_w32 ?u5 (?data +⇩p int j)) [0..<?M]"
            have q5: "qraw ?u5 q B" and fp5: "queue_fp ?u5 q = queue_fp s q"
             and L5: "lframe (queue_fp s q ∪ (ptr_span ptr ∪ ?NB)) s ?u5"
             and ty5: "heap_typing ?u5 = heap_typing t2" and r5: "cref.rep ?u5 ptr ?B'"
             and b5: "cref.blk ?u5 ptr = ?NB" and vals: "∀j ≤ length xs. heap_w32 ?u5 (?data +⇩p int j) = (xs @ [v]) ! j"
              using A by simp_all
            have cfp: "cref.fp ?u5 (qb q) ⊆ queue_fp s q" using queue_fp_vec[of ?u5 q] fp5 by simp
            have rep6: "cref.rep u6 ptr ?B' ∧ cref.fp u6 ptr = cref.fp ?u5 ptr ∧ cref.blk u6 ptr = cref.blk ?u5 ptr"
              using cref.rep_frame[OF r5 l6] cfp Dq b5 by (auto simp: cref.fp_def)
            have vq5: "IS_VALID(MsRefQueue_C) ?u5 q" by (rule qraw_valid[OF q5])
            have nin: "¬ ptr_span q ⊆ cref.fp ?u5 (qb q)"
              using q_notin_qb[of q "cref.blk ?u5 (qb q)"] q5 by (simp add: qraw_def cref.fp_def)
            have vq6: "IS_VALID(MsRefQueue_C) u6 q" by (rule lframe_valid_notin[OF l6 nin vq5])
            have ty6: "∀x∈ptr_span ptr. heap_typing u6 x = d x"
            proof
              fix x assume x: "x ∈ ptr_span ptr"
              then have "x ∉ cref.fp ?u5 (qb q)" using cfp dq by blast
              then have "heap_typing u6 x = heap_typing ?u5 x" by (rule lframe_typing_out[OF l6])
              then show "heap_typing u6 x = d x" using ty5 C x by simp
            qed
            let ?U = "heap_MsRefQueue_C_map q (λ_. end_C_update (λ_. ?n)
                  (heap_MsRefQueue_C (heap_MsRefQueue_C_map q (λ_. first_C_update (λ_. 0)
                    (heap_MsRefQueue_C (heap_MsRefQueue_C_map q (λ_. buffer_C_update
                      (λr. heap_MsCRefVec_C u6 ptr) (heap_MsRefQueue_C u6 q)) u6) q)) u6) q)) u6"
            have hU: "heap_MsCRefVec_C ?U (qb q) = heap_MsCRefVec_C u6 ptr" "heap_typing ?U = heap_typing u6"
                     "ghost'state_'' ?U = ghost'state_'' u6" "heap_w32 ?U = heap_w32 u6"
                     "qfirst ?U q = 0" "qend ?U q = ?n" by simp_all
            have vqU: "IS_VALID(MsRefQueue_C) ?U q" using vq6 hU by simp
            have djq: "ptr_span (qb q) ∩ ?NB = {}" using C qb_span[of q] by (auto simp: queue_fp_def)
            have repU: "cref.rep ?U (qb q) ?B' ∧ cref.blk ?U (qb q) = cref.blk u6 ptr"
              by (rule cref_rep_move[OF rep6[THEN conjunct1] qb_valid[OF vqU]]) (use hU djq rep6 b5 in simp_all)
            have gr: "qinv (length ?B') 0 (Suc (length xs)) ∧ qlist ?B' 0 (Suc (length xs)) = xs @ [v]"
            proof (rule qlist_grown)
              show "Suc (length xs) < length ?B'" using full NM N0 by simp
              show "∀j ≤ length xs. ?B' ! j = (xs @ [v]) ! j"
              proof (intro allI impI)
                fix j assume j: "j ≤ length xs"
                then have jM: "j < ?M" using lM by simp
                have e1: "?B' ! j = heap_w32 ?u5 (?data +⇩p int ([0..<?M] ! j))" by (rule nth_map) (use jM in simp)
                have e2: "[0..<?M] ! j = j" using jM by simp
                show "?B' ! j = (xs @ [v]) ! j" using e1 e2 vals j by metis
              qed
            qed
            have sN: "Suc (length xs) = unat ?n" using full N0 uN by simp
            have qrU: "qraw ?U q ?B'"
              using repU vqU gr sN hU rep6 b5 C by (auto simp: qraw_def queue_fp_def)
            have repU': "queue_rep ?U q (xs @ [v])"
              unfolding queue_rep_def by (rule exI[of _ ?B']) (use qrU gr sN hU in simp)
            have fpU: "queue_fp ?U q = ptr_span q ∪ ?NB" using repU rep6 b5 by (simp add: queue_fp_def)
            have lU: "lframe (ptr_span q) u6 ?U" by (rule lframe_qmap0)
            have tyU: "∀x∈ptr_span ptr. heap_typing ?U x = d x" using ty6 hU by simp
            have lloc: "lframe (ptr_span ptr) ?U (heap_MsCRefVec_C.stack_ptr_release 1 ptr ?U)"
              by (rule cv_stack_release_local[OF al1 tyU])
            have dpu: "ptr_span ptr ∩ queue_fp ?U q = {}" using fpU dq C by (auto simp: queue_fp_def)
            have qF: "queue_rep (heap_MsCRefVec_C.stack_ptr_release 1 ptr ?U) q (xs @ [v]) ∧
                      queue_fp (heap_MsCRefVec_C.stack_ptr_release 1 ptr ?U) q = queue_fp ?U q"
              by (rule queue_rep_frame[OF repU' lloc dpu])
            have LU: "lframe (queue_fp s q ∪ (ptr_span ptr ∪ ?NB)) s ?U"
              by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF L5 l6] lU]])
                 (use cfp in ‹auto simp: queue_fp_def›)
            have LF: "lframe (queue_fp s q ∪ (ptr_span ptr ∪ ?NB)) s (heap_MsCRefVec_C.stack_ptr_release 1 ptr ?U)"
              by (rule cv_stack_release[OF al1 LU]) blast
            have post: "insert_post s q xs v (Result 1) (heap_MsCRefVec_C.stack_ptr_release 1 ptr ?U)"
              unfolding insert_post_def using qF LF C fpU by (auto simp: queue_fp_def)
            have rv6: "root_ptr_valid (heap_typing u6) ptr" using root_ptr_valid_cong[OF sf(3)] ty6 by simp
            show "IS_VALID(MsCRefVec_C) u6 ptr ∧ IS_VALID(MsRefQueue_C) u6 q ∧ root_ptr_valid (heap_typing u6) ptr ∧
              insert_post s q xs v (Result 1) (heap_MsCRefVec_C.stack_ptr_release (Suc 0) ptr ?U)"
              using cref.rep_valid[OF rep6[THEN conjunct1]] vq6 rv6 post by simp
          qed
          show ?thesis
            apply (rule runs_to_weaken[OF grow_loop[OF f3[THEN conjunct1] xs3 D1 D2 D3 D4]])
            apply clarsimp
            supply cref_clear1_vcg[where xs=B, runs_to_vcg]
            apply runs_to_vcg
            subgoal premises pq for va u by (rule AFT[OF pq(1,2), THEN conjunct1])
            subgoal premises pq for va u by (rule qraw_vec[OF AFT[OF pq(1,2), THEN conjunct2, THEN conjunct1]])
            subgoal premises pq for va u u6 by (rule FIN[OF pq(1,2,5), THEN conjunct1])
            subgoal premises pq for va u u6 by (rule FIN[OF pq(1,2,5), THEN conjunct2, THEN conjunct1])
            subgoal premises pq for va u u6 by (rule FIN[OF pq(1,2,5), THEN conjunct2, THEN conjunct2, THEN conjunct1])
            subgoal premises pq for va u u6 by (rule FIN[OF pq(1,2,5), THEN conjunct2, THEN conjunct2, THEN conjunct2])
            done
        qed
        done
    qed
    done
qed


lemma ms_queue_insert'_spec:
  assumes r: "queue_rep s q xs"
  shows "ms_queue_insert' q v ∙ s ⦃λr t.
     (r = Result 1 ∧ queue_rep t q (xs @ [v]) ∧
        (∃B. lframe (queue_fp s q ∪ B) s t ∧ sfresh s (queue_fp s q) B ∧ queue_fp t q ⊆ queue_fp s q ∪ B)) ∨
     (r = Result 0 ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧ (∃B. lframe B s t ∧ sfresh s {} B))⦄"
  using ms_queue_insert'_spec0[OF r] unfolding insert_post_def .


section ‹Preservation of disjoint vectors and queues›

lemma queue_post_alloc:
  assumes r: "queue_rep s q' ys" and dis: "F ∩ queue_fp s q' = {}"
  assumes P: "(∃B. lframe (F ∪ B) s t ∧ sfresh s F B) ∨ (∃B. lframe B s t ∧ sfresh s {} B)"
  shows "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'"
  using P
proof
  assume "∃B. lframe (F ∪ B) s t ∧ sfresh s F B"
  then obtain B where "lframe (F ∪ B) s t" "sfresh s F B" by blast
  then show ?thesis using queue_rep_frame_sfresh[OF r _ _ dis] by blast
next
  assume "∃B. lframe B s t ∧ sfresh s {} B"
  then obtain B where "lframe ({} ∪ B) s t" "sfresh s {} B" by auto
  then show ?thesis using queue_rep_frame_sfresh[OF r, of "{}" B t] by simp
qed

context vec_inst
begin

lemma rep_post_alloc:
  assumes rw: "rep s w ys" and dis: "F ∩ fp s w = {}"
  assumes sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  assumes P: "(∃B. lframe (F ∪ B) s t ∧ sfresh s F B) ∨ (∃B. lframe B s t ∧ sfresh s {} B)"
  shows "rep t w ys ∧ fp t w = fp s w"
  using P
proof
  assume "∃B. lframe (F ∪ B) s t ∧ sfresh s F B"
  then obtain B where "lframe (F ∪ B) s t" "sfresh s F B" by blast
  then show ?thesis using rep_frame_sfresh[OF rw _ _ dis sz] by blast
next
  assume "∃B. lframe B s t ∧ sfresh s {} B"
  then obtain B where "lframe ({} ∪ B) s t" "sfresh s {} B" by auto
  then show ?thesis using rep_frame_sfresh[OF rw _ _ _ sz, of "{}" B t] by simp
qed

lemma ms_queue_init'_other:
  assumes v: "IS_VALID(MsRefQueue_C) s q" and rw: "rep s w ys" and dis: "ptr_span q ∩ fp s w = {}"
  assumes sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  shows "ms_queue_init' q ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof (rule runs_to_weaken[OF ms_queue_init'_spec[OF v]])
  fix r t assume p: "(r = Result 0 ∨ r = Result 1) ∧ queue_rep t q [] ∧ lframe (queue_fp t q) s t ∧
     fresh_in s (ptr_span q) (queue_fp t q) ∧ tkeep {} s t ∧ (r = Result 0 ⟶ queue_fp t q = ptr_span q)"
  have "lframe (ptr_span q ∪ queue_fp t q) s t" using p by (auto elim: lframe_mono)
  moreover have "sfresh s (ptr_span q) (queue_fp t q)" using p by (simp add: fresh_in_sfresh)
  ultimately show "rep t w ys ∧ fp t w = fp s w" by (intro rep_post_alloc[OF rw dis sz]) blast
qed

lemma rep_post_frame:
  assumes rw: "rep s w ys" and P: "t = s ∨ (lframe A s t ∧ A ∩ fp s w = {})"
  shows "rep t w ys ∧ fp t w = fp s w"
  using P
proof
  assume "lframe A s t ∧ A ∩ fp s w = {}"
  then show ?thesis using rep_frame[OF rw] by blast
qed (use rw in simp)

lemma ms_queue_get'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys"
  assumes out: "unat i < length xs ⟹ IS_VALID(32 word) s out ∧ ptr_span out ∩ queue_fp s q = {} ∧
                                        ptr_span out ∩ fp s w = {}"
  shows "ms_queue_get' q i out ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof (rule runs_to_weaken[OF ms_queue_get'_spec[OF rq]])
  fix r t assume p: "if unat i < length xs
     then r = Result 1 ∧ heap_w32 t out = xs ! unat i ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧
          lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s"
  show "rep t w ys ∧ fp t w = fp s w"
  proof (rule rep_post_frame[OF rw, where A="ptr_span out"])
    show "t = s ∨ (lframe (ptr_span out) s t ∧ ptr_span out ∩ fp s w = {})"
      using p out by (cases "unat i < length xs") simp_all
  qed
qed (use out in blast)

lemma ms_queue_peek'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys"
  assumes out: "xs ≠ [] ⟹ IS_VALID(32 word) s out ∧ ptr_span out ∩ queue_fp s q = {} ∧ ptr_span out ∩ fp s w = {}"
  shows "ms_queue_peek' q out ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof (rule runs_to_weaken[OF ms_queue_peek'_spec[OF rq]])
  fix r t assume p: "if xs ≠ []
     then r = Result 1 ∧ heap_w32 t out = hd xs ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧
          lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s"
  show "rep t w ys ∧ fp t w = fp s w"
  proof (rule rep_post_frame[OF rw, where A="ptr_span out"])
    show "t = s ∨ (lframe (ptr_span out) s t ∧ ptr_span out ∩ fp s w = {})"
      using p out by (cases "xs ≠ []") simp_all
  qed
qed (use out in blast)

lemma ms_queue_set'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys" and dis: "queue_fp s q ∩ fp s w = {}"
  shows "ms_queue_set' q i x ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof (rule runs_to_weaken[OF ms_queue_set'_spec[OF rq]])
  have d: "cref.blk s (qb q) ∩ fp s w = {}" using dis by (auto simp: queue_fp_def)
  fix r t assume p: "if unat i < length xs
     then r = Result 1 ∧ queue_rep t q (xs[unat i := x]) ∧ queue_fp t q = queue_fp s q ∧
          lframe (cref.blk s (qb q)) s t
     else r = Result 0 ∧ t = s"
  show "rep t w ys ∧ fp t w = fp s w"
  proof (rule rep_post_frame[OF rw, where A="cref.blk s (qb q)"])
    show "t = s ∨ (lframe (cref.blk s (qb q)) s t ∧ cref.blk s (qb q) ∩ fp s w = {})"
      using p d by (cases "unat i < length xs") simp_all
  qed
qed

lemma ms_queue_pop'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys" and dis: "queue_fp s q ∩ fp s w = {}"
  shows "ms_queue_pop' q ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof (rule runs_to_weaken[OF ms_queue_pop'_spec[OF rq]])
  have d: "ptr_span q ∩ fp s w = {}" using dis by (auto simp: queue_fp_def)
  fix r t assume p: "if xs = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ queue_rep t q (tl xs) ∧ queue_fp t q = queue_fp s q ∧ lframe (ptr_span q) s t"
  show "rep t w ys ∧ fp t w = fp s w"
  proof (rule rep_post_frame[OF rw, where A="ptr_span q"])
    show "t = s ∨ (lframe (ptr_span q) s t ∧ ptr_span q ∩ fp s w = {})"
      using p d by (cases "xs = []") simp_all
  qed
qed

lemma ms_queue_release'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys" and dis: "queue_fp s q ∩ fp s w = {}"
  shows "ms_queue_release' q ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule runs_to_weaken[OF ms_queue_release'_spec[OF rq]]) (use rep_frame[OF rw _ dis] in blast)

lemma ms_queue_clear'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys" and dis: "queue_fp s q ∩ fp s w = {}"
  assumes sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  shows "ms_queue_clear' q d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule runs_to_weaken[OF ms_queue_clear'_spec[OF rq]]) (rule rep_post_alloc[OF rw dis sz]; blast)

lemma ms_queue_insert'_other:
  assumes rq: "queue_rep s q xs" and rw: "rep s w ys" and dis: "queue_fp s q ∩ fp s w = {}"
  assumes sz: "1 < size_of TYPE('v)" "1 < size_of TYPE('e)"
  shows "ms_queue_insert' q x ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule runs_to_weaken[OF ms_queue_insert'_spec[OF rq]]) (rule rep_post_alloc[OF rw dis sz]; blast)

end

text ‹Another queue with a disjoint footprint is preserved.›
lemma ms_queue_init'_other_queue:
  assumes v: "IS_VALID(MsRefQueue_C) s q" and r2: "queue_rep s q' ys" and dis: "ptr_span q ∩ queue_fp s q' = {}"
  shows "ms_queue_init' q ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
proof (rule runs_to_weaken[OF ms_queue_init'_spec[OF v]])
  fix r t assume p: "(r = Result 0 ∨ r = Result 1) ∧ queue_rep t q [] ∧ lframe (queue_fp t q) s t ∧
     fresh_in s (ptr_span q) (queue_fp t q) ∧ tkeep {} s t ∧ (r = Result 0 ⟶ queue_fp t q = ptr_span q)"
  have "lframe (ptr_span q ∪ queue_fp t q) s t" using p by (auto elim: lframe_mono)
  moreover have "sfresh s (ptr_span q) (queue_fp t q)" using p by (simp add: fresh_in_sfresh)
  ultimately show "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'" by (intro queue_post_alloc[OF r2 dis]) blast
qed

lemma queue_post_frame:
  assumes r2: "queue_rep s q' ys" and P: "t = s ∨ (lframe A s t ∧ A ∩ queue_fp s q' = {})"
  shows "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'"
  using P
proof
  assume "lframe A s t ∧ A ∩ queue_fp s q' = {}"
  then show ?thesis using queue_rep_frame[OF r2] by blast
qed (use r2 in simp)

lemma ms_queue_get'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys"
  assumes out: "unat i < length xs ⟹ IS_VALID(32 word) s out ∧ ptr_span out ∩ queue_fp s q = {} ∧
                                        ptr_span out ∩ queue_fp s q' = {}"
  shows "ms_queue_get' q i out ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
proof (rule runs_to_weaken[OF ms_queue_get'_spec[OF rq]])
  fix r t assume p: "if unat i < length xs
     then r = Result 1 ∧ heap_w32 t out = xs ! unat i ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧
          lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s"
  show "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'"
  proof (rule queue_post_frame[OF r2, where A="ptr_span out"])
    show "t = s ∨ (lframe (ptr_span out) s t ∧ ptr_span out ∩ queue_fp s q' = {})"
      using p out by (cases "unat i < length xs") simp_all
  qed
qed (use out in blast)

lemma ms_queue_peek'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys"
  assumes out: "xs ≠ [] ⟹ IS_VALID(32 word) s out ∧ ptr_span out ∩ queue_fp s q = {} ∧
                            ptr_span out ∩ queue_fp s q' = {}"
  shows "ms_queue_peek' q out ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
proof (rule runs_to_weaken[OF ms_queue_peek'_spec[OF rq]])
  fix r t assume p: "if xs ≠ []
     then r = Result 1 ∧ heap_w32 t out = hd xs ∧ queue_rep t q xs ∧ queue_fp t q = queue_fp s q ∧
          lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s"
  show "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'"
  proof (rule queue_post_frame[OF r2, where A="ptr_span out"])
    show "t = s ∨ (lframe (ptr_span out) s t ∧ ptr_span out ∩ queue_fp s q' = {})"
      using p out by (cases "xs ≠ []") simp_all
  qed
qed (use out in blast)

lemma ms_queue_set'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys" and dis: "queue_fp s q ∩ queue_fp s q' = {}"
  shows "ms_queue_set' q i x ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
proof (rule runs_to_weaken[OF ms_queue_set'_spec[OF rq]])
  have d: "cref.blk s (qb q) ∩ queue_fp s q' = {}" using dis by (auto simp: queue_fp_def)
  fix r t assume p: "if unat i < length xs
     then r = Result 1 ∧ queue_rep t q (xs[unat i := x]) ∧ queue_fp t q = queue_fp s q ∧
          lframe (cref.blk s (qb q)) s t
     else r = Result 0 ∧ t = s"
  show "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'"
  proof (rule queue_post_frame[OF r2, where A="cref.blk s (qb q)"])
    show "t = s ∨ (lframe (cref.blk s (qb q)) s t ∧ cref.blk s (qb q) ∩ queue_fp s q' = {})"
      using p d by (cases "unat i < length xs") simp_all
  qed
qed

lemma ms_queue_pop'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys" and dis: "queue_fp s q ∩ queue_fp s q' = {}"
  shows "ms_queue_pop' q ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
proof (rule runs_to_weaken[OF ms_queue_pop'_spec[OF rq]])
  have d: "ptr_span q ∩ queue_fp s q' = {}" using dis by (auto simp: queue_fp_def)
  fix r t assume p: "if xs = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ queue_rep t q (tl xs) ∧ queue_fp t q = queue_fp s q ∧ lframe (ptr_span q) s t"
  show "queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'"
  proof (rule queue_post_frame[OF r2, where A="ptr_span q"])
    show "t = s ∨ (lframe (ptr_span q) s t ∧ ptr_span q ∩ queue_fp s q' = {})"
      using p d by (cases "xs = []") simp_all
  qed
qed

lemma ms_queue_release'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys" and dis: "queue_fp s q ∩ queue_fp s q' = {}"
  shows "ms_queue_release' q ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
  by (rule runs_to_weaken[OF ms_queue_release'_spec[OF rq]]) (use queue_rep_frame[OF r2 _ dis] in blast)

lemma ms_queue_clear'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys" and dis: "queue_fp s q ∩ queue_fp s q' = {}"
  shows "ms_queue_clear' q d ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
  by (rule runs_to_weaken[OF ms_queue_clear'_spec[OF rq]]) (rule queue_post_alloc[OF r2 dis]; blast)

lemma ms_queue_insert'_other_queue:
  assumes rq: "queue_rep s q xs" and r2: "queue_rep s q' ys" and dis: "queue_fp s q ∩ queue_fp s q' = {}"
  shows "ms_queue_insert' q x ∙ s ⦃λr t. queue_rep t q' ys ∧ queue_fp t q' = queue_fp s q'⦄"
  by (rule runs_to_weaken[OF ms_queue_insert'_spec[OF rq]]) (rule queue_post_alloc[OF r2 dis]; blast)

end
