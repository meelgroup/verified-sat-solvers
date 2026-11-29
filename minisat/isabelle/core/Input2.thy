(* Layer 6 (continued): C-level specification of ms_solver_add_clause
   (core.c) over the AutoCorres2 abstraction: range loop, normalisation loop
   against inp_norm (Input_Steps), the four cases, and the composition with
   inp_add / inp_add_API. Builds on Input.thy (sort, array model). *)
theory Input2
  imports Input Maintain2
begin

section ‹Steps on the caller's literal vector›

lemma wupd_lframe:
  assumes w: "wupd a n s t" and sub: "∀k<n. ptr_span (cell a (int k)) ⊆ A"
  shows "lframe A s t"
proof -
  obtain h where t: "t = heap_w32_update (λ_. h) s" and h: "∀q. (∀k<n. q ≠ cell a (int k)) ⟶ h q = heap_w32 s q"
    using w by (auto simp: wupd_def)
  have hq: "h q = heap_w32 s q" if dq: "ptr_span q ∩ A = {}" for q
  proof -
    have "q ≠ cell a (int k)" if k: "k < n" for k
    proof
      assume "q = cell a (int k)"
      then have "ptr_span q ⊆ A" using sub k by simp
      then show False using dq mem_type_self[of q] by blast
    qed
    then show ?thesis using h by blast
  qed
  show ?thesis unfolding t lframe_def heaps_agree_def using hq by auto
qed

lemma ldata_cell_blk:
  assumes ir: "irep s v L" and k: "k < length L"
  shows "ptr_span (cell (ldata s v) (int k)) ⊆ int.fp s v"
proof -
  have "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))" using int.rep_cap[OF irep_rep[OF ir]] k by simp
  then have "ptr_span (ldata s v +⇩p int k) ⊆ int.blk s v" by (rule int.rep_cell_span)
  then show ?thesis by (auto simp: int.fp_def)
qed

text ‹The joint state: the solver represents ‹c›, the separated vector holds ‹W›.›
definition jrep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ cst ⇒ int list ⇒ bool" where
  "jrep u p lp c W ≡ solver_rep u p c ∧ irep u lp W ∧ lsep u p lp"

text ‹A run of ‹literal_sort› on the vector cells.›
lemma jrep_wupd:
  assumes jr: "jrep u p lp c W" and w: "wupd (ldata u lp) (length W) u t"
    and ms: "mset (arr t (ldata u lp) (length W)) = mset (arr u (ldata u lp) (length W))"
  shows "jrep t p lp c (map sint (arr t (ldata u lp) (length W))) ∧ astep u p lp {} t ∧ ldata t lp = ldata u lp ∧
         sfp t p = sfp u p ∧ int.fp t lp = int.fp u lp ∧ mset (map sint (arr t (ldata u lp) (length W))) = mset W"
proof -
  have rep: "solver_rep u p c" and ir: "irep u lp W" and ls: "lsep u p lp" using jr by (simp_all add: jrep_def)
  note I = irep_wupd[OF ir w ms]
  have fr: "lframe (int.fp u lp ∪ {}) u t" by (rule wupd_lframe[OF w]) (use ldata_cell_blk[OF ir] in simp)
  have ns: "int.fp t lp ∩ stack_free (heap_typing t) = {}"
    using int_blk_not_stack[OF irep_rep[OF I[THEN conjunct1]]] .
  have tyw: "∀x∈ptr_span lp. heap_typing t x = heap_typing u x" using w by (auto simp: wupd_def)
  note L = lstep_solver[OF rep ls ir fr _ I[THEN conjunct1] _ ns tyw]
  have "solver_rep t p c ∧ sfp t p = sfp u p ∧ lsep t p lp ∧ astep u p lp {} t"
    by (rule L) (use I in ‹simp_all add: fresh_in_def›)
  then show ?thesis using I by (simp add: jrep_def)
qed

text ‹One cell write ‹literals->data[k] = w›.›
lemma jrep_cell_write:
  fixes w :: "32 word"
  assumes jr: "jrep u p lp c W" and k: "k < length W"
  defines "t ≡ heap_w32_update (λh. h(cell (ldata u lp) (int k) := w)) u"
  shows "jrep t p lp c (W[k := sint w]) ∧ astep u p lp {} t ∧ ldata t lp = ldata u lp ∧
         sfp t p = sfp u p ∧ int.fp t lp = int.fp u lp ∧ IS_VALID(32 word) u (cell (ldata u lp) (int k))"
proof -
  have rep: "solver_rep u p c" and ir: "irep u lp W" and ls: "lsep u p lp" using jr by (simp_all add: jrep_def)
  note r = irep_rep[OF ir]
  have cap: "k < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u lp))" using int.rep_cap[OF r] k by simp
  have wv: "map word_of_int (W[k := sint w]) = (map word_of_int W)[k := w]" by (simp add: map_update)
  have R: "int.rep t lp ((map word_of_int W)[k := w]) ∧ int.blk t lp = int.blk u lp ∧ int.fp t lp = int.fp u lp"
  proof (rule int.rep_update[OF r])
    show "∀i<length ((map word_of_int W)[k := w]). heap_w32 t (cell (ldata u lp) (int i)) = (map word_of_int W)[k := w] ! i"
    proof (intro allI impI)
      fix i assume i: "i < length ((map word_of_int W)[k := w])"
      show "heap_w32 t (cell (ldata u lp) (int i)) = (map word_of_int W)[k := w] ! i"
      proof (cases "i = k")
        case True then show ?thesis using k by (simp add: t_def)
      next
        case False
        have ic: "i < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u lp))" using int.rep_cap[OF r] i by simp
        have "cell (ldata u lp) (int i) ≠ cell (ldata u lp) (int k)" by (rule int.cell_cc_neq[OF r ic cap False])
        then show ?thesis using int.rep_cell_val[OF r, of i] i False by (simp add: t_def)
      qed
    qed
  qed (use k int.rep_len[OF r] int.rep_cap[OF r] in ‹simp_all add: t_def›)
  have rg: "irange (W[k := sint w])"
    using conjunct2[OF ir[unfolded irep_def]] sint_ge[of w] sint_lt[of w] by (auto simp: irange_def dest: set_update_subset_insert[THEN subsetD])
  have ir': "irep t lp (W[k := sint w])" using R rg wv by (simp add: irep_def)
  have fr: "lframe (int.fp u lp ∪ {}) u t"
    unfolding t_def by (rule lframe_heap_w32_upd) (use ldata_cell_blk[OF ir k] in auto)
  have ns: "int.fp t lp ∩ stack_free (heap_typing t) = {}" using int_blk_not_stack[OF R[THEN conjunct1]] .
  have L: "solver_rep t p c ∧ sfp t p = sfp u p ∧ lsep t p lp ∧ astep u p lp {} t"
    by (rule lstep_solver[OF rep ls ir fr _ ir' _ ns]) (use R in ‹simp_all add: fresh_in_def t_def›)
  have v: "IS_VALID(32 word) u (cell (ldata u lp) (int k))" using int.rep_cell_valid[OF r cap] by simp
  show ?thesis using L ir' R v by (simp add: jrep_def t_def)
qed

section ‹Folding ‹ms_solver_add_clause'››

definition ac_rbody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 64 word ⇒ (8 word, 64 word, lifted_globals) exn_monad" where
  "ac_rbody p lp i ≡ do {
      guard (λs. IS_VALID(32 word) s (cell (ldata s lp) (uint i)));
      ret ← gets (λs. sint (heap_w32 s (cell (ldata s lp) (uint i))) < 0);
      ret ← liftE (condition (λs. ret) (return 1)
             (do {
                guard (λs. IS_VALID(32 word) s (cell (ldata s lp) (uint i)));
                guard (λs. - INT_MAX - 1 ≤ sint (heap_w32 s (cell (ldata s lp) (uint i))) sdiv 2);
                guard (λs. sint (heap_w32 s (cell (ldata s lp) (uint i))) sdiv 2 ≤ INT_MAX);
                gets (λs. if MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p))
                             ≤ SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 s (cell (ldata s lp) (uint i))) sdiv 2)
                          then (1::int) else 0)
             }));
      unless (ret = 0) (liftE (solver_fail' p) >>= throw);
      return (i + 1)
   }"

definition ac_vbody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ int ⇒ 64 word ⇒ int ⇒ MsLbool_C ptr ⇒
    (8 word, 64 word × int, lifted_globals) exn_monad" where
  "ac_vbody p lp acc literal j previous vp ≡ do {
      l ← return (ms_lit_from_int' literal);
      b ← liftE (ms_solver_value' p l vp);
      when (b = 0) (liftE (solver_fail' p) >>= throw);
      a ← gets (λs. heap_MsLbool_C s vp);
      b ← return (ms_lbool_equal' a (MsLbool_C 0));
      condition (λs. b = 0 ⟶ literal = previous XOR 1)
        (do {
           guard (λs. IS_VALID(8 word) s acc);
           modify (heap_w8_update (λh. h(acc := 1)));
           throw 1
         })
        (liftE (do {
           a ← gets (λs. heap_MsLbool_C s vp);
           b ← return (ms_lbool_equal' a (MsLbool_C 1));
           condition (λs. b = 0 ∧ literal ≠ previous)
             (do {
                guard (λs. IS_VALID(32 word) s (cell (ldata s lp) (uint j)));
                modify (λs. heap_w32_update (λh. h(cell (ldata s lp) (uint j) := UCAST(32 signed → 32) (word_of_int literal))) s);
                return (j + 1, literal)
              })
             (return (j, previous))
         }))
   }"

definition ac_nbody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ 64 word × 64 word × int ⇒
    (8 word, 64 word × 64 word × int, lifted_globals) exn_monad" where
  "ac_nbody p lp acc ≡ λ(i, j, previous). do {
      guard (λs. IS_VALID(32 word) s (cell (ldata s lp) (uint i)));
      literal ← gets (λs. sint (heap_w32 s (cell (ldata s lp) (uint i))));
      (j, previous) ← heap_MsLbool_C.assume_with_fresh_stack_ptr 1 (λt. UNIV) (ac_vbody p lp acc literal j previous);
      return (i + 1, j, previous)
   }"

definition ac_unit :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "ac_unit p lp ≡ do {
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (ldata s lp)));
      x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))));
      l ← return (ms_lit_from_int' x);
      b ← liftE (ms_solver_unchecked_enqueue' p l 0xFFFFFFFF);
      when (b = 0) (throw 0);
      heap_w32.guard_with_fresh_stack_ptr 1 (λta. UNIV)
        (λcp. do {
           b ← liftE (ms_solver_propagate' p cp);
           when (b = 0) (throw 0);
           liftE (do {
              x ← guard (λs. IS_VALID(32 word) s cp);
              guard (λs. IS_VALID(MsSolver_C) s p);
              modify (λs. heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update
                  (λr. if heap_w32 s cp = 0xFFFFFFFF then 1 else 0) (heap_MsSolver_C s p)) s)
           })
        })
   }"

definition ac_long :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "ac_long p lp ≡ heap_w32.guard_with_fresh_stack_ptr 1 (λt. UNIV)
     (λrp. do {
        b ← liftE (ms_arena_alloc' (sar p) lp 0 rp);
        ret ← liftE (condition (λs. b = 0) (return (1::int))
               (do {
                  guard (λs. IS_VALID(32 word) s rp);
                  x ← gets (λs. heap_w32 s rp);
                  b2 ← ms_cref_vec_push' (PTR(MsCRefVec_C) &(p→[''clauses_C''])) x;
                  return (if b2 = 0 then 1 else 0)
                }));
        unless (ret = 0) (liftE (solver_fail' p) >>= throw);
        guard (λs. IS_VALID(32 word) s rp);
        r ← gets (λs. heap_w32 s rp);
        b ← liftE (ms_solver_attach_clause' p r);
        when (b = 0) (throw 0)
     })"

lemmas ac_fold = ms_solver_add_clause'_def[folded ac_rbody_def ac_vbody_def, folded ac_nbody_def ac_unit_def ac_long_def]

section ‹Range check (lines 2628-2630)›

lemma sdiv2_nonneg:
  assumes "0 ≤ x" "x < 2^31"
  shows "UCAST(32 → 32 signed) (word_of_int x :: 32 word) sdiv 2 = word_of_int (x div 2)"
    "sint (word_of_int x :: 32 word) sdiv 2 = x div 2"
proof -
  have sx: "sint (word_of_int x :: 32 word) = x" by (rule sint_of_int_eq) (use assms in simp_all)
  have su: "sint (UCAST(32 → 32 signed) (word_of_int x :: 32 word)) = x"
    using sx by (simp add: sint_ucast_eq_uint ucast_s32_wi)
  show "sint (word_of_int x :: 32 word) sdiv 2 = x div 2" using sx assms(1) by (simp add: sdiv_int_def sgn_if)
  show "UCAST(32 → 32 signed) (word_of_int x :: 32 word) sdiv 2 = word_of_int (x div 2)"
    unfolding sdiv_word_def using su assms(1) by (simp add: sdiv_int_def sgn_if)
qed

lemma jrep_cell_rd:
  assumes jr: "jrep s p lp cs C" and k: "unat (i::64 word) < length C"
  shows "IS_VALID(32 word) s (cell (ldata s lp) (uint i)) ∧ heap_w32 s (cell (ldata s lp) (uint i)) = word_of_int (C ! unat i) ∧
         sint (heap_w32 s (cell (ldata s lp) (uint i))) = C ! unat i ∧ - (2^31) ≤ C ! unat i ∧ C ! unat i < 2^31 ∧
         sint (word_of_int (C ! unat i) :: 32 word) = C ! unat i"
proof -
  have ir: "irep s lp C" using jr by (simp add: jrep_def)
  note R = cell_read_w[OF irep_aok[OF ir] k]
  have a: "arr s (ldata s lp) (length C) ! unat i = word_of_int (C ! unat i)" using irep_arr(1)[OF ir] k by simp
  have rg: "- (2^31) ≤ C ! unat i ∧ C ! unat i < 2^31" using conjunct2[OF ir[unfolded irep_def]] k by (auto simp: irange_def)
  show ?thesis using R a rg irange_sint[OF conjunct2[OF ir[unfolded irep_def]] k] by simp
qed

lemma ac_range_spec:
  assumes jr: "jrep s p lp cs C" and nf: "¬ failed cs"
  shows "whileLoop (λi s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) (ac_rbody p lp) 0 ∙ s
    ⦃λr t. (∀i. r = Result i ⟶ t = s ∧ (∀l∈set C. valid_lit (nv cs) l)) ∧
           (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p ∧ sstep s p {} t)⦄"
proof -
  have rep: "solver_rep s p cs" and ir: "irep s lp C" using jr by (simp_all add: jrep_def)
  have len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)) = length C" using irep_len[OF ir] by simp
  have sz: "unat (MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p))) = nv cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] solver_rep_nv[OF rep] by simp
  define I where "I = (λ(r :: (8 word option, 64 word) exception_or_result) t.
      (∀i. r = Result i ⟶ t = s ∧ unat i ≤ length C ∧ (∀k<unat i. valid_lit (nv cs) (C ! k))) ∧
      (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p ∧ sstep s p {} t))"
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ(i, t). length C - unat i)"])
    show "wf (measure (λ(i, t). length C - unat i))" by simp
  next
    show "I (Result 0) s" by (simp add: I_def)
  next
    fix e t assume "I (Exn e) t"
    then show "(∀i. Exn e = Result i ⟶ t = s ∧ (∀l∈set C. valid_lit (nv cs) l)) ∧
               (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ Dead t p ∧ sstep s p {} t)" by (simp add: I_def)
  next
    fix i t assume P: "I (Result i) t" "¬ i < MsIntVec_C.size_C (heap_MsIntVec_C t lp)"
    then have ts: "t = s" and il: "unat i ≤ length C" and vk: "∀k<unat i. valid_lit (nv cs) (C ! k)" by (simp_all add: I_def)
    have "length C ≤ unat i" using P(2) ts len by (simp add: word_less_nat_alt)
    then show "(∀i'. Result i = Result i' ⟶ t = s ∧ (∀l∈set C. valid_lit (nv cs) l)) ∧
               (∀e. Result i = Exn e ⟶ e = 0 ∧ Dead t p ∧ sstep s p {} t)"
      using ts vk by (auto simp: in_set_conv_nth)
  next
    fix i t assume P: "I (Result i) t" "i < MsIntVec_C.size_C (heap_MsIntVec_C t lp)"
    then have ts: "t = s" and vk: "∀k<unat i. valid_lit (nv cs) (C ! k)" by (simp_all add: I_def)
    have k: "unat i < length C" using P(2) ts len by (simp add: word_less_nat_alt)
    note RD = jrep_cell_rd[OF jr k]
    let ?x = "C ! unat i"
    have hv: "heap_w32 s (cell (ldata s lp) (uint i)) = word_of_int ?x" and sx: "sint (word_of_int ?x :: 32 word) = ?x"
      using RD by simp_all
    have cb: "length C * 4 ≤ addr_card"
      using int.rep_cap[OF irep_rep[OF ir]] int.rep_bound[OF irep_rep[OF ir]] by simp
    have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_inc64) (use k cb in ‹simp add: addr_card›)
    show "ac_rbody p lp i ∙ t ⦃λr u. I r u ∧ (∀b. r = Result b ⟶ ((b, u), (i, t)) ∈ measure (λ(i, t). length C - unat i))⦄"
    proof (cases "?x < 0")
      case True
      show ?thesis unfolding ac_rbody_def ts
        apply runs_to_vcg
        apply (simp_all only: hv sx True simp_thms if_True)
        using RD apply simp
        apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
        apply (simp add: I_def)
        done
    next
      case F: False
      have r: "0 ≤ ?x" "?x < 2^31" using RD F by simp_all
      have x2a: "0 ≤ ?x div 2" using r(1) by simp
      have x2b: "?x div 2 < 2^31" using r by presburger
      have x2c: "- INT_MAX - 1 ≤ ?x div 2" using r unfolding INT_MAX_def by presburger
      have x2d: "?x div 2 ≤ INT_MAX" using x2b unfolding INT_MAX_def by simp
      note x2 = x2a x2b x2c x2d
      have dv: "UCAST(32 → 32 signed) (word_of_int ?x :: 32 word) sdiv 2 = word_of_int (?x div 2)"
        and dv2: "sint (word_of_int ?x :: 32 word) sdiv 2 = ?x div 2"
        using RD F sdiv2_nonneg[of ?x] by simp_all
      have dv3: "?x sdiv 2 = ?x div 2" using dv2 sx by simp
      have cmp: "(MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p)) ≤ SCAST(32 signed → 64) (word_of_int (?x div 2)))
                 ⟷ nv cs ≤ lit_var ?x"
        using size_le_scast[OF x2(1,2), of "MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p))"] sz
        by (simp add: lit_var_def)
      show ?thesis
      proof (cases "nv cs ≤ lit_var ?x")
        case True
        show ?thesis unfolding ac_rbody_def ts
          apply runs_to_vcg
          using RD F dv dv2 dv3 cmp True x2 apply (simp_all add: hv sx)
          apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
          apply (simp add: I_def)
          done
      next
        case F2: False
        have "valid_lit (nv cs) ?x" using F F2 by (simp add: valid_lit_def)
        then have vk': "∀k<unat (i + 1). valid_lit (nv cs) (C ! k)" using vk i1 less_Suc_eq by auto
        show ?thesis unfolding ac_rbody_def ts
          apply runs_to_vcg
          using RD F dv dv2 dv3 cmp F2 x2 apply (simp_all add: hv sx)
          using vk' i1 k by (simp_all add: I_def)
      qed
    qed
  qed
qed

section ‹The ‹MsLbool› stack cell of the normalisation loop (joint frame)›

lemma int_hdr_lframe: "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ heap_MsIntVec_C t v = heap_MsIntVec_C s v"
  by (simp add: lframe_def heaps_agree_def)

lemma afp_disj:
  "jrep s p lp c W ⟹ A ∩ afp s p lp = {} ⟹ A ∩ sfp s p = {} ∧ A ∩ int.fp s lp = {} ∧ ptr_span lp ∩ A = {}"
  by (auto simp: afp_def int.fp_def)

lemma jrep_frame:
  assumes jr: "jrep s p lp c W" and fr: "lframe A s t" and dj: "A ∩ afp s p lp = {}"
  shows "jrep t p lp c W ∧ afp t p lp = afp s p lp ∧ ldata t lp = ldata s lp"
proof -
  have rep: "solver_rep s p c" and ir: "irep s lp W" and ls: "lsep s p lp" using jr by (simp_all add: jrep_def)
  note D = afp_disj[OF jr dj]
  note R = solver_rep_frame[OF rep fr D[THEN conjunct1]]
  note I = irep_frame[OF ir fr D[THEN conjunct2, THEN conjunct1]]
  have ty: "∀x∈int.fp s lp. heap_typing t x = heap_typing s x" using lframe_typing_out[OF fr] D by blast
  have "int.fp t lp ∩ stack_free (heap_typing t) = {}"
    using ls I ty stack_free_cong[of "heap_typing t" _ "heap_typing s"] by (auto simp: lsep_def)
  then have "lsep t p lp" using ls I R by (simp add: lsep_def)
  moreover have "ldata t lp = ldata s lp" using int_hdr_lframe[OF fr] D by simp
  ultimately show ?thesis using R I by (simp add: jrep_def afp_def)
qed

lemma afp_frame2:
  assumes "solver_rep t p c" "irep t lp W" "lframe A t u" "A ∩ afp t p lp = {}"
  shows "afp u p lp = afp t p lp"
proof -
  have "A ∩ sfp t p = {}" "A ∩ int.fp t lp = {}" using assms(4) by (auto simp: afp_def)
  then show ?thesis using solver_rep_frame[OF assms(1,3)] irep_frame[OF assms(2,3)] by (simp add: afp_def)
qed

lemma lbool_stack_wrapJ:
  assumes jr: "jrep s p lp c W"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsLbool_C) (heap_typing s)"
    and body: "⋀s1. jrep s1 p lp c W ⟹ afp s1 p lp = afp s p lp ⟹ ldata s1 lp = ldata s lp ⟹
                IS_VALID(MsLbool_C) s1 ptr ⟹ xsep s1 p lp (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹
                ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. astep s1 p lp (ptr_span ptr ∪ Y r) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃c' W'. solver_rep t p c' ∧ irep t lp W') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ afp t p lp = {} ⟹
                     lframe (ptr_span ptr) t (heap_MsLbool_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           astep s p lp (Y r) (heap_MsLbool_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsLbool_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s"
  have rep: "solver_rep s p c" and ls: "lsep s p lp" using jr by (simp_all add: jrep_def)
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using lbool_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ afp s p lp = {}"
    using solver_rep_stack_disj[OF rep] sfa(2) ls by (auto simp: afp_def lsep_def)
  note A1 = jrep_frame[OF jr fr1 dj0]
  have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (afp s p lp) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "xsep ?s1 p lp (ptr_span ptr)" unfolding xsep_def ty1 using tyd nsf dj0 A1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF A1[THEN conjunct1] A1[THEN conjunct2, THEN conjunct1]
                                         A1[THEN conjunct2, THEN conjunct2] v1 xl1 fr1 sfs]])
    fix r t
    assume P: "astep ?s1 p lp (ptr_span ptr ∪ Y r) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃c' W'. solver_rep t p c' ∧ irep t lp W') ∧ R r t"
    obtain B where b: "sfresh ?s1 (afp ?s1 p lp) B" "lframe (afp ?s1 p lp ∪ B ∪ (ptr_span ptr ∪ Y r)) ?s1 t"
        "afp t p lp ⊆ afp ?s1 p lp ∪ B"
      using P by (auto simp: astep_def)
    obtain c' W' where rt: "solver_rep t p c'" and it: "irep t lp W'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ afp ?s1 p lp ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 A1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule lbool_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ afp t p lp = {}" using b(3) Bdj dj0 A1 by blast
    have sfB: "sfresh s (afp s p lp) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) A1 in simp)
    have a3: "afp ?t3 p lp = afp t p lp" by (rule afp_frame2[OF rt it lr djt])
    have L: "lframe (afp s p lp ∪ (ptr_span ptr ∪ B) ∪ Y r) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (afp ?s1 p lp ∪ B ∪ (ptr_span ptr ∪ Y r)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use A1 in auto)
    qed
    have "astep s p lp (Y r) ?t3" unfolding astep_def
      using L sfB a3 b(3) A1 astep_cell_extra[OF rep fr1 dj0 P[THEN conjunct1] rt lr djt] by blast
    then show "astep s p lp (Y r) ?t3 ∧ R r ?t3" using Rst[OF _ djt lr] P by simp
  qed
qed

section ‹One step of the normalisation loop›

abbreviation aT :: "cst ⇒ lit ⇒ bool" where "aT cs ≡ λl. lbool_eq (lit_value (ass cs) l) 0"
abbreviation aF :: "cst ⇒ lit ⇒ bool" where "aF cs ≡ λl. lbool_eq (lit_value (ass cs) l) 1"

lemma astep_lframe:
  assumes "lframe A s t" "A ⊆ afp s p lp ∪ X" "afp t p lp ⊆ afp s p lp" "A ∩ afp s p lp = {}" "jrep t p lp c W"
  shows "astep s p lp X t"
proof -
  have "∀x∈ptr_span lp. heap_typing t x = heap_typing s x"
    using lframe_typing_out[OF assms(1)] assms(4) by (auto simp: afp_def int.fp_def)
  moreover have "lvok t p lp" using assms(5) by (auto simp: jrep_def lvok_def)
  ultimately show ?thesis by (intro astepI[OF assms(1), where B="{}"]) (use assms(2,3) in ‹auto simp: sfresh_def›)
qed

lemma xsep_cong: "heap_typing t = heap_typing s ⟹ afp t p lp = afp s p lp ⟹ xsep t p lp X = xsep s p lp X"
  by (simp add: xsep_def)

definition yacc :: "8 word ptr ⇒ (8 word option, 'a) exception_or_result ⇒ addr set" where
  "yacc acc r = (if (∃e. r = Exn e) then ptr_span acc else {})"

text ‹The body on the ‹MsLbool› cell ‹vp›: the value test, the early exit
  writing ‹*accepted = 1›, the kept-literal write ‹literals->data[j]›.›
definition vb_post :: "cst ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ 32 signed word ptr ⇒ int ⇒ 64 word ⇒ int ⇒ int list ⇒
    (8 word option, 64 word × int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "vb_post cs p lp acc a x j prev W r t ⟷ ldata t lp = a ∧
     (if aT cs x ∨ x = lit_neg prev then r = Exn 1 ∧ jrep t p lp cs W ∧ heap_w8 t acc = 1
      else if ¬ aF cs x ∧ x ≠ prev then r = Result (j + 1, x) ∧ jrep t p lp cs (W[unat j := x])
      else r = Result (j, prev) ∧ jrep t p lp cs W)"

lemma vb_post_frame:
  assumes P: "vb_post cs p lp acc a x j prev W r t" and fr: "lframe X t t'" and d: "X ∩ afp t p lp = {}"
    and da: "X ∩ ptr_span acc = {}"
  shows "vb_post cs p lp acc a x j prev W r t'"
proof -
  have J: "jrep t' p lp cs W'" if "jrep t p lp cs W'" for W' using jrep_frame[OF that fr d] by simp
  have dl: "ptr_span lp ∩ X = {}" using d unfolding afp_def int.fp_def by blast
  have L: "ldata t' lp = ldata t lp" using int_hdr_lframe[OF fr dl] by simp
  have A: "heap_w8 t' acc = heap_w8 t acc" using fr da by (simp add: lframe_def heaps_agree_def Int_commute)
  show ?thesis using P J L A unfolding vb_post_def by (simp split: if_splits)
qed

lemma ac_vbody_spec:
  assumes jr: "jrep s1 p lp cs W" and nf: "¬ failed cs" and vx: "valid_lit (nv cs) x" and xr: "x < 2^31"
    and vp: "IS_VALID(MsLbool_C) s1 vp" and xv: "xsep s1 p lp (ptr_span vp)"
    and va: "IS_VALID(8 word) s1 acc" and xa: "xsep s1 p lp (ptr_span acc)" and dva: "ptr_span vp ∩ ptr_span acc = {}"
    and j: "unat j < length W"
  shows "ac_vbody p lp acc x j prev vp ∙ s1 ⦃λr t. astep s1 p lp (ptr_span vp ∪ yacc acc r) t ∧
     (∀y∈ptr_span vp. heap_typing t y = heap_typing s1 y) ∧ (∃c' W'. solver_rep t p c' ∧ irep t lp W') ∧
     vb_post cs p lp acc (ldata s1 lp) x j prev W r t⦄"
proof -
  have rep: "solver_rep s1 p cs" using jr by (simp add: jrep_def)
  let ?X = "ptr_span vp ∪ ptr_span acc"
  have xr0: "0 ≤ x" "lit_var x < nv cs" using vx by (simp_all add: valid_lit_def)
  have la: "lit_of (ms_lit_from_int' x) = x" by (rule ms_lit_from_int'_spec) (use xr0 xr in simp_all)
  let ?v = "lit_value (ass cs) x"
  let ?t1 = "heap_MsLbool_C_update (λh. h(vp := MsLbool_C ?v)) s1"
  have V: "ms_solver_value' p (ms_lit_from_int' x) vp ∙ s1 ⦃λr t. r = Result 1 ∧ t = ?t1⦄"
    by (rule runs_to_weaken[OF ms_solver_value'_spec[OF rep]]) (use la xr0 nf vp in auto)
  have dvp: "ptr_span vp ∩ afp s1 p lp = {}" using xv by (auto simp: xsep_def)
  have dac: "ptr_span acc ∩ afp s1 p lp = {}" using xa by (auto simp: xsep_def)
  have f1: "lframe (ptr_span vp) s1 ?t1" by (rule lframe_heap_MsLbool_C_upd0) simp
  note J1 = jrep_frame[OF jr f1 dvp]
  have ty1: "heap_typing ?t1 = heap_typing s1" by simp
  have st1: "astep s1 p lp ?X ?t1" by (rule astep_lframe[OF f1 _ _ dvp J1[THEN conjunct1]]) (use J1 in auto)
  have st1': "astep s1 p lp (ptr_span vp) ?t1" by (rule astep_lframe[OF f1 _ _ dvp J1[THEN conjunct1]]) (use J1 in auto)
  have xs1': "xsep ?t1 p lp (ptr_span vp)" using xsep_cong[OF ty1 J1[THEN conjunct2, THEN conjunct1]] xv by simp
  have xs0: "xsep s1 p lp ?X" using xv xa by (auto simp: xsep_def)
  have xs1: "xsep ?t1 p lp ?X" using xsep_cong[OF ty1 J1[THEN conjunct2, THEN conjunct1]] xs0 by simp
  have eqT: "ms_lbool_equal' (MsLbool_C ?v) (MsLbool_C 0) = (if aT cs x then 1 else 0)"
    and eqF: "ms_lbool_equal' (MsLbool_C ?v) (MsLbool_C 1) = (if aF cs x then 1 else 0)"
    by (simp_all add: ms_lbool_equal'_spec)
  have xn: "prev XOR 1 = lit_neg prev" by (rule xor1_lit_neg)
  show ?thesis
  proof (cases "aT cs x ∨ x = lit_neg prev")
    case True
    let ?t2 = "heap_w8_update (λh. h(acc := 1)) ?t1"
    have f2: "lframe (ptr_span acc) ?t1 ?t2" by (rule lframe_heap_w8_upd0) simp
    have d2: "ptr_span acc ∩ afp ?t1 p lp = {}" using dac J1 by simp
    note J2 = jrep_frame[OF J1[THEN conjunct1] f2 d2]
    have st2: "astep ?t1 p lp ?X ?t2" by (rule astep_lframe[OF f2 _ _ d2 J2[THEN conjunct1]]) (use J2 in auto)
    have st: "astep s1 p lp ?X ?t2" by (rule astep_trans_x[OF st1 st2 subset_refl xs1])
    show ?thesis
      unfolding ac_vbody_def
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF V])
      apply simp
      apply runs_to_vcg
      using True eqT xn va st J1 J2 rep by (auto simp: vb_post_def jrep_def yacc_def)
  next
    case F: False
    show ?thesis
    proof (cases "¬ aF cs x ∧ x ≠ prev")
      case True
      let ?w = "UCAST(32 signed → 32) (word_of_int x)"
      have sw: "sint ?w = x" using xr0 xr ucast_s32_wi[of x] by (simp add: sint_of_int_eq)
      note CW = jrep_cell_write[OF J1[THEN conjunct1] j, of ?w, folded uint_nat]
      have st2: "astep s1 p lp (ptr_span vp) (heap_w32_update (λh. h(cell (ldata s1 lp) (uint j) := ?w)) ?t1)"
        by (rule astep_trans_x[OF st1' _ empty_subsetI xs1']) (use CW in simp)
      show ?thesis
        unfolding ac_vbody_def
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF V])
        apply simp
        apply runs_to_vcg
        using F True eqT eqF xn st2 CW J1 sw by (auto simp: vb_post_def jrep_def yacc_def)
    next
      case F2: False
      show ?thesis
        unfolding ac_vbody_def
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF V])
        apply simp
        apply runs_to_vcg
        using F F2 eqT eqF xn st1' J1 by (auto simp: vb_post_def jrep_def yacc_def)
    qed
  qed
qed

section ‹The normalisation loop (lines 2633-2643) against ‹inp_norm››

lemma jrep_len_bound: "jrep u p lp c W ⟹ length W ≤ 2^62"
proof -
  assume "jrep u p lp c W"
  then have r: "int.rep u lp (map word_of_int W)" by (simp add: jrep_def irep_def)
  have "length W * 4 ≤ addr_card" using int.rep_cap[OF r] int.rep_bound[OF r] by simp
  then show ?thesis by (simp add: addr_card)
qed

definition ninv :: "cst ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 signed word ptr ⇒ int list ⇒ lifted_globals ⇒
    64 word × 64 word × int ⇒ lifted_globals ⇒ bool" where
  "ninv cs p lp a Cs s0 ijp u ⟷ (case ijp of (i, j, prev) ⇒ ∃W K. jrep u p lp cs W ∧ ldata u lp = a ∧
     length W = length Cs ∧ unat i ≤ length Cs ∧ unat j = length K ∧ length K ≤ unat i ∧ take (length K) W = K ∧
     drop (unat i) W = drop (unat i) Cs ∧
     inp_norm (aT cs) (aF cs) (-2) [] Cs = inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs) ∧
     astep s0 p lp {} u)"

lemma ac_nbody_spec:
  assumes N: "ninv cs p lp a Cs s0 (i, j, prev) u" and lt: "unat i < length Cs" and nf: "¬ failed cs"
    and vC: "∀l∈set Cs. valid_lit (nv cs) l" and xa0: "xsep s0 p lp (ptr_span acc)" and va0: "IS_VALID(8 word) s0 acc"
  shows "ac_nbody p lp acc (i, j, prev) ∙ u ⦃λr t.
     (∀b. r = Result b ⟶ ninv cs p lp a Cs s0 b t ∧ unat (fst b) = Suc (unat i)) ∧
     (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t)⦄"
proof -
  obtain W K where jr: "jrep u p lp cs W" and ld: "ldata u lp = a" and lW: "length W = length Cs"
    and jk: "unat j = length K" and ki: "length K ≤ unat i" and tk: "take (length K) W = K"
    and dr: "drop (unat i) W = drop (unat i) Cs"
    and nm: "inp_norm (aT cs) (aF cs) (-2) [] Cs = inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs)"
    and st0: "astep s0 p lp {} u"
    using N by (auto simp: ninv_def)
  let ?x = "Cs ! unat i"
  have lt': "unat i < length W" using lt lW by simp
  have wx: "W ! unat i = ?x" using dr lt' lt by (metis Cons_nth_drop_Suc nth_Cons_0)
  note RD = jrep_cell_rd[OF jr lt']
  have xr: "?x < 2^31" using RD wx by simp
  have vx: "valid_lit (nv cs) ?x" using vC lt by simp
  have xau: "xsep u p lp (ptr_span acc)" using xsep_step[OF st0 xa0] by blast
  have vau: "IS_VALID(8 word) u acc" by (rule xsep_valid[OF st0 xa0 subset_refl va0])
  have jW: "unat j < length W" using jk ki lt' by simp
  have bnd: "length W ≤ 2^62" by (rule jrep_len_bound[OF jr])
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_inc64) (use lt' bnd in simp)
  have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_inc64) (use jW bnd in simp)
  have dC: "drop (unat i) Cs = ?x # drop (Suc (unat i)) Cs" using lt by (simp add: Cons_nth_drop_Suc)
  have nsf: "ptr_span acc ∩ stack_free (heap_typing u) = {}" using xau by (auto simp: xsep_def)
  let ?Q = "λr t. (∀b. r = Result b ⟶ ninv cs p lp a Cs s0 b t ∧ unat (fst b) = Suc (unat i)) ∧
     (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t)"
  show ?thesis
    unfolding ac_nbody_def prod.case
    apply runs_to_vcg
    subgoal using RD by simp
    subgoal premises A for d vp vs
    proof -
      have al: "(vp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)" using A by simp
      note sfa = stack_alloc_facts[OF al]
      have dva: "ptr_span vp ∩ ptr_span acc = {}" using sfa(2) nsf by blast
      have lit: "sint (heap_w32 u (cell (ldata u lp) (uint i))) = ?x" using RD wx by simp
      show ?thesis
        unfolding lit One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF lbool_stack_wrapJ[OF jr al, where Y="yacc acc" and
                 R="vb_post cs p lp acc (ldata u lp) ?x j prev W"]])
        subgoal premises B for s1
        proof -
          have jr1: "jrep s1 p lp cs W" and af1: "afp s1 p lp = afp u p lp" and ld1: "ldata s1 lp = ldata u lp"
            and v1: "IS_VALID(MsLbool_C) s1 vp" and xv1: "xsep s1 p lp (ptr_span vp)"
            and f1: "lframe (ptr_span vp) u s1" using B by simp_all
          have ty: "∀y∈ptr_span acc. heap_typing s1 y = heap_typing u y" using lframe_typing_out[OF f1] dva by blast
          have xa1: "xsep s1 p lp (ptr_span acc)"
            unfolding xsep_def using xau ty af1 stack_free_cong[of "heap_typing s1" _ "heap_typing u"]
            by (auto simp: xsep_def)
          have va1: "IS_VALID(8 word) s1 acc" using lframe_valid[OF f1, where p=acc] dva vau by (simp add: Int_commute)
          show ?thesis
            apply (rule runs_to_weaken[OF ac_vbody_spec[OF jr1 nf vx xr v1 xv1 va1 xa1 dva jW]])
            using ld1 by simp
        qed
        subgoal for r t
          apply (erule vb_post_frame) apply assumption
          using dva by (auto simp: Int_commute)
        subgoal premises Q for r t
        proof -
          let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 vp t"
          have st3: "astep u p lp (yacc acc r) ?t3" and vb: "vb_post cs p lp acc (ldata u lp) ?x j prev W r ?t3"
            using Q by simp_all
          have ld3: "ldata ?t3 lp = a" using vb ld by (simp add: vb_post_def)
          have nmx: "inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs) =
              (if aT cs ?x ∨ ?x = lit_neg prev then None
               else if ¬ aF cs ?x ∧ ?x ≠ prev then inp_norm (aT cs) (aF cs) ?x (K @ [?x]) (drop (Suc (unat i)) Cs)
               else inp_norm (aT cs) (aF cs) prev K (drop (Suc (unat i)) Cs))"
            unfolding dC by simp
          have dW: "drop (Suc (unat i)) W = drop (Suc (unat i)) Cs"
          proof -
            have "drop 1 (drop (unat i) W) = drop 1 (drop (unat i) Cs)" using dr by simp
            then show ?thesis by simp
          qed
          show ?thesis
          proof (cases "aT cs ?x ∨ ?x = lit_neg prev")
            case True
            then have r: "r = Exn 1" and j3: "jrep ?t3 p lp cs W" and h: "heap_w8 ?t3 acc = 1"
              using vb by (simp_all add: vb_post_def)
            have "astep s0 p lp (ptr_span acc) ?t3" using astep_trans[OF st0] st3 r by (simp add: yacc_def)
            then show ?thesis using r j3 h nm nmx True by auto
          next
            case F: False
            show ?thesis
            proof (cases "¬ aF cs ?x ∧ ?x ≠ prev")
              case True
              then have r: "r = Result (j + 1, ?x)" and j3: "jrep ?t3 p lp cs (W[unat j := ?x])"
                using vb F by (simp_all add: vb_post_def)
              have st: "astep s0 p lp {} ?t3" using astep_trans[OF st0] st3 r by (simp add: yacc_def)
              have tk3: "take (Suc (length K)) (W[unat j := ?x]) = K @ [?x]"
                using tk jW jk by (simp add: take_Suc_conv_app_nth)
              have dr3: "drop (Suc (unat i)) (W[unat j := ?x]) = drop (Suc (unat i)) Cs"
                using dW jk ki by simp
              have N3: "ninv cs p lp a Cs s0 (i + 1, j + 1, ?x) ?t3"
                unfolding ninv_def prod.case
                by (intro exI[of _ "W[unat j := ?x]"] exI[of _ "K @ [?x]"])
                   (use j3 ld3 lW i1 lt j1 jk ki tk3 dr3 nm nmx F True st in simp)
              show ?thesis using r N3 i1 by simp
            next
              case F2: False
              then have r: "r = Result (j, prev)" and j3: "jrep ?t3 p lp cs W"
                using vb F by (simp_all add: vb_post_def)
              have st: "astep s0 p lp {} ?t3" using astep_trans[OF st0] st3 r by (simp add: yacc_def)
              have N3: "ninv cs p lp a Cs s0 (i + 1, j, prev) ?t3"
                unfolding ninv_def prod.case
                by (intro exI[of _ W] exI[of _ K])
                   (use j3 ld3 lW i1 lt jk ki tk dW nm nmx F F2 st in simp)
              show ?thesis using r N3 i1 by simp
            qed
          qed
        qed
        done
    qed
    done
qed

definition nl_res :: "cst ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ int list ⇒ lifted_globals ⇒
    (8 word option, 64 word × 64 word × int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "nl_res cs p lp acc Cs s0 r t ⟷
     (∀i j prev. r = Result (i, j, prev) ⟶ (∃K W. inp_norm (aT cs) (aF cs) (-2) [] Cs = Some K ∧ unat j = length K ∧
        jrep t p lp cs W ∧ ldata t lp = ldata s0 lp ∧ length W = length Cs ∧ take (length K) W = K ∧
        astep s0 p lp {} t)) ∧
     (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t)"

lemma ac_nloop_spec:
  assumes jr: "jrep s0 p lp cs Cs" and nf: "¬ failed cs" and vC: "∀l∈set Cs. valid_lit (nv cs) l"
    and xa0: "xsep s0 p lp (ptr_span acc)" and va0: "IS_VALID(8 word) s0 acc"
  shows "whileLoop (λ(i, j, previous) s. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) (ac_nbody p lp acc) (0, 0, - 2) ∙ s0
     ⦃nl_res cs p lp acc Cs s0⦄"
proof -
  define I where "I = (λ(r :: (8 word option, 64 word × 64 word × int) exception_or_result) t.
      (∀b. r = Result b ⟶ ninv cs p lp (ldata s0 lp) Cs s0 b t) ∧
      (∀e. r = Exn e ⟶ e = 1 ∧ (∃W. jrep t p lp cs W) ∧ inp_norm (aT cs) (aF cs) (-2) [] Cs = None ∧
        heap_w8 t acc = 1 ∧ astep s0 p lp (ptr_span acc) t))"
  have szW: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t lp)) = length W" if "jrep t p lp c W" for t c W
    using irep_len[of t lp W] that by (simp add: jrep_def)
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where I=I and R="measure (λ(b, t). length Cs - unat (fst b))"])
    show "wf (measure (λ(b, t). length Cs - unat (fst b)))" by simp
  next
    show "I (Result (0, 0, - 2)) s0"
    proof -
      have "ninv cs p lp (ldata s0 lp) Cs s0 (0, 0, - 2) s0"
        unfolding ninv_def prod.case by (intro exI[of _ Cs] exI[of _ "[]"]) (use jr in simp)
      then show ?thesis by (simp add: I_def)
    qed
  next
    fix e t assume "I (Exn e) t" then show "nl_res cs p lp acc Cs s0 (Exn e) t" by (simp add: I_def nl_res_def)
  next
    fix b t assume P: "I (Result b) t" "¬ (case b of (i, j, previous) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) t"
    obtain i j prev where b: "b = (i, j, prev)" by (cases b)
    obtain W K where jt: "jrep t p lp cs W" and ld: "ldata t lp = ldata s0 lp" and lW: "length W = length Cs"
      and il: "unat i ≤ length Cs" and jk: "unat j = length K" and tk: "take (length K) W = K"
      and nm: "inp_norm (aT cs) (aF cs) (-2) [] Cs = inp_norm (aT cs) (aF cs) prev K (drop (unat i) Cs)"
      and st: "astep s0 p lp {} t"
      using P(1) b by (auto simp: I_def ninv_def)
    have "length Cs ≤ unat i" using P(2) b szW[OF jt] lW by (simp add: word_less_nat_alt)
    then have "drop (unat i) Cs = []" by simp
    then have "inp_norm (aT cs) (aF cs) (-2) [] Cs = Some K" using nm by simp
    then show "nl_res cs p lp acc Cs s0 (Result b) t"
      unfolding nl_res_def using b jk jt ld lW tk st by simp blast
  next
    fix b t assume P: "I (Result b) t" "(case b of (i, j, previous) ⇒ λs. i < MsIntVec_C.size_C (heap_MsIntVec_C s lp)) t"
    obtain i j prev where b: "b = (i, j, prev)" by (cases b)
    have N: "ninv cs p lp (ldata s0 lp) Cs s0 (i, j, prev) t" using P(1) b by (simp add: I_def)
    obtain W where jt: "jrep t p lp cs W" and lW: "length W = length Cs" using N by (auto simp: ninv_def)
    have lt: "unat i < length Cs" using P(2) b szW[OF jt] lW by (simp add: word_less_nat_alt)
    show "ac_nbody p lp acc b ∙ t ⦃λr u. I r u ∧ (∀b'. r = Result b' ⟶ ((b', u), (b, t)) ∈ measure (λ(b, t). length Cs - unat (fst b)))⦄"
      unfolding b
      apply (rule runs_to_weaken[OF ac_nbody_spec[OF N lt nf vC xa0 va0]])
      using lt by (auto simp: I_def)
  qed
qed

section ‹The unit case (lines 2648-2653)›

lemma ok_write_gen:
  fixes v :: "8 word"
  assumes rep: "solver_rep t p c"
  defines "t' ≡ heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. v) (heap_MsSolver_C t p)) t"
  shows "solver_rep t' p (c⦇ok := v ≠ 0⦈) ∧ sstep t p {} t'"
proof -
  have R: "solver_rep t' p (c⦇ok := v ≠ 0⦈) ∧ sfp t' p = sfp t p"
    unfolding t'_def
    by (rule solver_rep_scalar_write[OF rep])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: addr_eq_def scalars_fields_def›)
  have eq: "t' = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (MsSolver_C.ok_C_update (λ_. v) (heap_MsSolver_C t p)))) t"
    unfolding t'_def by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span p) t t'"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  have "sstep t p {} t'" by (rule sstepI[OF fr, where B="{}"]) (use R span_sfp[of p t] in ‹auto simp: sfresh_def›)
  then show ?thesis using R by simp
qed

lemma CM_cr_ne: "CM c cr qc ⟹ cr ≠ 0xFFFFFFFF"
  using CMD[of c cr qc] W5_db_ref_ne_undef[OF solver_wf_m7D(6)[OF CMD(1)], of c cr qc]
  by (auto simp: cref_undef_def)

lemma PO_ok: "PO c ⟹ ok c"
  by (simp add: PO_def)

text ‹The two outcomes of the unit case: propagation (‹pg_rel›) from the
  enqueued state, then ‹ok := (conflict == CREF_UNDEF)›.›
definition unit_res :: "cst ⇒ lit ⇒ cst ⇒ bool" where
  "unit_res cs l c' ⟷ (∃c''. pg_rel (enq cs l cref_undef) c'' ∧
       ((PO c'' ∧ qh c'' = length (trail c'') ∧ c' = c'') ∨ ((∃cr qc. CM c'' cr qc) ∧ c' = c''⦇ok := False⦈)))"

definition ac_ubody :: "MsSolver_C ptr ⇒ 32 word ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "ac_ubody p cp ≡ do {
      b ← liftE (ms_solver_propagate' p cp);
      when (b = 0) (throw 0);
      liftE (do {
         x ← guard (λs. IS_VALID(32 word) s cp);
         guard (λs. IS_VALID(MsSolver_C) s p);
         modify (λs. heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update
             (λr. if heap_w32 s cp = 0xFFFFFFFF then 1 else 0) (heap_MsSolver_C s p)) s)
      })
   }"

lemmas ac_unit_fold = ac_unit_def[folded ac_ubody_def]

definition ub_post :: "cst ⇒ MsSolver_C ptr ⇒ (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ub_post c1 p r t ⟷ (r = Result () ∧ (∃c' c''. solver_rep t p c' ∧ pg_rel c1 c'' ∧
       ((PO c'' ∧ qh c'' = length (trail c'') ∧ c' = c'') ∨ ((∃cr qc. CM c'' cr qc) ∧ c' = c''⦇ok := False⦈)))) ∨
     (r = Exn 0 ∧ Dead t p)"

lemma ub_post_frame: "ub_post c1 p r t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ ub_post c1 p r t'"
  unfolding ub_post_def using solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] by blast

lemma ac_ubody_spec:
  assumes rep: "solver_rep s1 p c1" and wf: "solver_wf c1" and okc: "ok c1"
    and lc: "sloc s1 p (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
  shows "ac_ubody p cf ∙ s1 ⦃λr t. sstep s1 p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
           (∃c. solver_rep t p c) ∧ ub_post c1 p r t⦄"
proof -
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  show ?thesis
    unfolding ac_ubody_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_solver_propagate'_spec_ty[OF rep wf okc lc vc]])
    subgoal premises P for r1 t1
    proof -
      have st1: "sstep s1 p (ptr_span cf) t1" and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x"
        using P by simp_all
      have lc1: "sloc t1 p (ptr_span cf)" by (rule pg_sloc_step[OF st1 tc1 lc])
      have vc1: "IS_VALID(32 word) t1 cf"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rc tc1]] by simp
      show ?thesis
      proof (cases "r1 = Result 0")
        case True
        then have dd: "Dead t1 p" using P by simp
        show ?thesis using True dd st1 tc1 by (simp; runs_to_vcg; auto simp: ub_post_def Dead_def)
      next
        case False
        then obtain c' where r1: "r1 = Result 1" and R1: "solver_rep t1 p c'" and pp: "pg_post c1 c' (heap_w32 t1 cf)"
          using P by auto
        let ?v = "if heap_w32 t1 cf = 0xFFFFFFFF then 1 else (0::8 word)"
        note OW = ok_write_gen[OF R1, of ?v]
        let ?t2 = "heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. ?v) (heap_MsSolver_C t1 p)) t1"
        have st2: "sstep s1 p (ptr_span cf) ?t2" by (rule sstep_trans_sloc[OF st1 _ empty_subsetI lc1]) (use OW in simp)
        have ty2: "heap_typing ?t2 = heap_typing t1" by simp
        note D = pg_postD[OF pp]
        have ub: "ub_post c1 p (Result ()) ?t2"
        proof (cases "heap_w32 t1 cf = cref_undef ∧ PO c' ∧ qh c' = length (trail c')")
          case True
          have "c'⦇ok := ?v ≠ 0⦈ = c'" using True PO_ok[of c'] by (simp add: cref_undef_def)
          then show ?thesis using OW True pp unfolding ub_post_def pg_rel_def by (intro disjI1 conjI refl exI[of _ c'] exI[of _ c']) auto
        next
          case F: False
          then obtain qc where cm: "CM c' (heap_w32 t1 cf) qc" using D(2) by blast
          have "?v = 0" using CM_cr_ne[OF cm] by simp
          then have "solver_rep ?t2 p (c'⦇ok := False⦈)" using OW by simp
          then show ?thesis unfolding ub_post_def pg_rel_def using cm pp by blast
        qed
        show ?thesis
          unfolding r1 apply simp
          apply runs_to_vcg
          using vc1 solver_rep_valid[OF R1] st2 ty2 tc1 ub OW by auto
      qed
    qed
    done
qed

lemma ac_unit_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and okc: "ok cs" and pre: "enq_pre cs l"
    and d0: "tlim cs = []" and c0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))"
      "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))) = l"
  shows "ac_unit p lp ∙ s ⦃λr t. sstep s p {} t ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ unit_res cs l c')) ∨ (r = Exn 0 ∧ Dead t p))⦄"
proof -
  note W = solver_wfD[OF wf]
  have w0: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs" using W(1) by (simp_all add: W0_def)
  have aw: "arena_wf (ar cs)" using W(6) by (simp add: W5_def)
  have ro: "reason_ok cs l cref_undef" using d0 by (simp add: reason_ok_def dl_def)
  have lr: "- 2147483648 ≤ l" "l ≤ 2147483647"
    using c0(2) sint_ge[of "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))"]
      sint_lt[of "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))"] by simp_all
  have la: "lit_of (ms_lit_from_int' l) = l" by (rule ms_lit_from_int'_spec[OF lr])
  let ?c1 = "enq cs l cref_undef"
  have wf1: "solver_wf ?c1" by (rule enq_wf[OF wf pre ro])
  have ok1: "ok ?c1" using okc by simp
  have uo: "uenq_ok cs (ms_lit_from_int' l) 0xFFFFFFFF"
    using wf_uenq_ok[OF wf, of "ms_lit_from_int' l" cref_undef] pre ro la by (simp add: cref_undef_def)
  have V: "ms_solver_unchecked_enqueue' p (ms_lit_from_int' l) 0xFFFFFFFF ∙ s ⦃λr t. sstep s p {} t ∧
              r = Result 1 ∧ solver_rep t p ?c1⦄"
    by (rule runs_to_weaken[OF ms_solver_unchecked_enqueue'_spec[OF rep w0 aw wf_dl_small[OF wf]]])
       (use uo la in ‹simp add: cref_undef_def›)
  define R where "R = (λ(r :: (8 word option, unit) exception_or_result) t.
      (r = Result () ∧ (∃c'. solver_rep t p c' ∧ unit_res cs l c')) ∨ (r = Exn 0 ∧ Dead t p))"
  have Rfr: "R r t'" if "R r t" "lframe X t t'" "X ∩ sfp t p = {}" for r t t' X
    using that solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] unfolding R_def by blast
  show ?thesis
    unfolding ac_unit_fold
    apply runs_to_vcg
    subgoal using c0 by simp
    apply (simp only: c0(2))
    apply (rule runs_to_weaken[OF V])
    apply clarsimp
    subgoal premises A for t1
    proof -
      have st1: "sstep s p {} t1" and r1: "solver_rep t1 p ?c1" using A by simp_all
      show ?thesis
        apply runs_to_vcg
        subgoal premises B for d ptr vs
        proof -
          have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing t1)" using B by simp
          show ?thesis
            unfolding One_nat_def[symmetric]
            apply (rule runs_to_weaken[OF w32_stack_wrapV[OF r1 al, where Y="{}" and R="ub_post ?c1 p"]])
            subgoal for s1 by (rule runs_to_weaken[OF ac_ubody_spec[OF _ wf1 ok1]]) auto
            subgoal for r t by (erule ub_post_frame) auto
            subgoal for r t
              using sstep_trans[OF st1, of "{}"] by (auto simp: ub_post_def unit_res_def)
            done
        qed
        done
    qed
    done
qed

section ‹The long case (lines 2655-2658)›

definition ac_lbody :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 32 word ptr ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "ac_lbody p lp rp ≡ do {
      b ← liftE (ms_arena_alloc' (sar p) lp 0 rp);
      ret ← liftE (condition (λs. b = 0) (return (1::int))
             (do {
                guard (λs. IS_VALID(32 word) s rp);
                x ← gets (λs. heap_w32 s rp);
                b2 ← ms_cref_vec_push' (PTR(MsCRefVec_C) &(p→[''clauses_C''])) x;
                return (if b2 = 0 then 1 else 0)
              }));
      unless (ret = 0) (liftE (solver_fail' p) >>= throw);
      guard (λs. IS_VALID(32 word) s rp);
      r ← gets (λs. heap_w32 s rp);
      b ← liftE (ms_solver_attach_clause' p r);
      when (b = 0) (throw 0)
   }"

lemmas ac_long_fold = ac_long_def[folded ac_lbody_def]

lemma irange_map_sint: "irange Ks ⟹ map sint (map word_of_int Ks :: 32 word list) = Ks"
  by (induct Ks) (auto simp: irange_def intro: sint_of_int_eq)

definition lb_post :: "cst ⇒ lit list ⇒ MsSolver_C ptr ⇒ (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "lb_post cs Ks p r t ⟷ (r = Result () ∧ (∃A' rr. inp_alloc_ok (ar cs) A' rr Ks ∧ solver_rep t p (attach_eff (inp_push cs A' rr) rr))) ∨
     (r = Exn 0 ∧ Dead t p)"

lemma lb_post_frame: "lb_post cs Ks p r t ⟹ lframe X t t' ⟹ X ∩ sfp t p = {} ⟹ lb_post cs Ks p r t'"
  unfolding lb_post_def using solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] by blast

lemma cupd_push_eq: "cupd CClauses (λxs. xs @ [r]) (cs⦇ar := A'⦈) = inp_push cs A' r"
  by (simp add: inp_push_def)

lemma ac_lbody_spec:
  assumes rep: "solver_rep s1 p cs" and wf: "solver_wf cs" and ir: "irep s1 lp Ks"
    and Ks: "2 ≤ length Ks" "distinct (map lit_var Ks)" "∀l∈set Ks. valid_lit (nv cs) l"
    and lc: "sloc s1 p (ptr_span rp)" and rc: "root_ptr_valid (heap_typing s1) rp"
  shows "ac_lbody p lp rp ∙ s1 ⦃λr t. sstep s1 p (ptr_span rp) t ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing s1 x) ∧
           (∃c. solver_rep t p c) ∧ lb_post cs Ks p r t⦄"
proof -
  have vr: "IS_VALID(32 word) s1 rp" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  have dr: "ptr_span rp ∩ sfp s1 p = {}" using lc by (auto simp: sloc_def)
  have rl: "int.rep s1 lp (map word_of_int Ks)" using ir by (simp add: irep_def)
  have ms: "map sint (map word_of_int Ks :: 32 word list) = Ks"
    using ir irange_map_sint[of Ks] by (simp only: irep_def)
  have aw: "arena_wf (ar cs)" using solver_wfD(6)[OF wf] by (simp add: W5_def)
  let ?A' = "aalloc (ar cs) Ks False" and ?rr = "of_nat (length (a_slots (ar cs))) :: 32 word"
  have AL: "ms_arena_alloc' (sar p) lp 0 rp ∙ s1 ⦃λr t.
     (r = Result 1 ∧ Arena.alloc_ok (ar cs) Ks False ∧ solver_rep t p (cs⦇ar := ?A'⦈) ∧
        heap_w32 t rp = ?rr ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing s1 x) ∧ sstep s1 p (ptr_span rp) t) ∨
     (r = Result 0 ∧ solver_rep t p cs ∧ sstep s1 p {} t)⦄"
    by (rule runs_to_weaken[OF ms_arena_alloc'_solver[OF rep rl vr dr, of 0]]) (use ms in auto)
  show ?thesis
    unfolding ac_lbody_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF AL])
    subgoal premises P for r1 t1
    proof -
      consider (ok) "r1 = Result 1" "Arena.alloc_ok (ar cs) Ks False" "solver_rep t1 p (cs⦇ar := ?A'⦈)"
          "heap_w32 t1 rp = ?rr" "∀x∈ptr_span rp. heap_typing t1 x = heap_typing s1 x" "sstep s1 p (ptr_span rp) t1"
        | (fail) "r1 = Result 0" "solver_rep t1 p cs" "sstep s1 p {} t1"
        using P by blast
      then show ?thesis
      proof cases
        case fail
        have st: "sstep s1 p (ptr_span rp) t1" using fail(3) by (rule sstep_mono) simp
        have ty: "∀x∈ptr_span rp. heap_typing t1 x = heap_typing s1 x"
          by (rule sstep_typing_out[OF fail(3) lc]) simp
        have lc1: "sloc t1 p (ptr_span rp)" by (rule pg_sloc_step[OF st ty lc])
        show ?thesis
          unfolding fail(1)
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF solver_fail'_solver[OF fail(2), of "{}"]])
          subgoal for r u
            using sstep_trans_sloc[OF st _ empty_subsetI lc1, of u] sstep_typing_out[of t1 p "{}" u "ptr_span rp"] lc1 ty
            by (auto simp: lb_post_def Dead_def)
          done
      next
        case ok
        have al: "inp_alloc_ok (ar cs) ?A' ?rr Ks" by (rule inp_alloc_aalloc[OF aw ok(2)])
        have pre: "attach_pre (inp_push cs ?A' ?rr) ?rr" by (rule inp_push_attach_pre[OF wf al Ks])
        have lc1: "sloc t1 p (ptr_span rp)" by (rule pg_sloc_step[OF ok(6) ok(5) lc])
        have vr1: "IS_VALID(32 word) t1 rp"
          using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rc ok(5)]] by simp
        note PU = ms_cref_vec_push'_solver[OF ok(3), of CClauses ?rr, simplified cupd_push_eq cvname.simps]
        show ?thesis
          unfolding ok(1)
          apply simp
          apply runs_to_vcg
          subgoal by (rule vr1)
          apply (simp only: ok(4))
          apply (rule runs_to_weaken[OF PU])
          subgoal premises Q for r2 t2
          proof -
            consider (pok) "r2 = Result 1" "solver_rep t2 p (inp_push cs ?A' ?rr)" "sstep t1 p {} t2"
              | (pfail) "r2 = Result 0" "t2 = t1" using Q by blast
            then show ?thesis
            proof cases
              case pfail
              show ?thesis
                unfolding pfail
                apply simp
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF solver_fail'_solver[OF ok(3), of "{}"]])
                subgoal for r u
                  using sstep_trans_sloc[OF ok(6) _ empty_subsetI lc1, of u] sstep_typing_out[of t1 p "{}" u "ptr_span rp"] lc1 ok(5)
                  by (auto simp: lb_post_def Dead_def)
                done
            next
              case pok
              have st2: "sstep s1 p (ptr_span rp) t2" by (rule sstep_trans_sloc[OF ok(6) pok(3) empty_subsetI lc1])
              have ty2: "∀x∈ptr_span rp. heap_typing t2 x = heap_typing s1 x"
                using sstep_typing_out[OF pok(3) lc1] ok(5) by simp
              have lc2: "sloc t2 p (ptr_span rp)" by (rule pg_sloc_step[OF st2 ty2 lc])
              have vr2: "IS_VALID(32 word) t2 rp"
                using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rc ty2]] by simp
              have h2: "heap_w32 t2 rp = ?rr"
              proof -
                obtain B where b: "sfresh t1 (sfp t1 p) B" "lframe (sfp t1 p ∪ B ∪ {}) t1 t2"
                  using pok(3) by (auto simp: sstep_def)
                have "ptr_span rp ∩ (sfp t1 p ∪ B ∪ {}) = {}" using lc1 b(1) by (auto simp: sloc_def sfresh_def)
                then show ?thesis using b(2) ok(4) by (simp add: lframe_def heaps_agree_def Int_commute)
              qed
              show ?thesis
                unfolding pok(1)
                apply simp
                apply runs_to_vcg
                subgoal by (rule vr2)
                apply (simp only: h2)
                apply (rule runs_to_weaken[OF ms_solver_attach_clause'_wf[OF pok(2) pre]])
                subgoal for r3 t3
                  using sstep_trans_sloc[OF st2 _ empty_subsetI lc2, of t3] sstep_typing_out[of t2 p "{}" t3 "ptr_span rp"] lc2 ty2 al
                  by (auto simp: lb_post_def Dead_def; runs_to_vcg; auto)
                done
            qed
          qed
          done
      qed
    qed
    done
qed

lemma ac_long_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ir: "irep s lp Ks"
    and Ks: "2 ≤ length Ks" "distinct (map lit_var Ks)" "∀l∈set Ks. valid_lit (nv cs) l"
    and ls: "lsep s p lp"
  shows "ac_long p lp ∙ s ⦃λr t. sstep s p {} t ∧ lb_post cs Ks p r t⦄"
  unfolding ac_long_fold
  apply runs_to_vcg
  subgoal premises B for d ptr vs
  proof -
    have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using B by simp
    note sfa = stack_alloc_facts[OF al]
    have dl: "ptr_span ptr ∩ int.fp s lp = {}" using sfa(2) ls by (auto simp: lsep_def)
    show ?thesis
      unfolding One_nat_def[symmetric]
      apply (rule runs_to_weaken[OF w32_stack_wrapV[OF rep al, where Y="{}" and R="lb_post cs Ks p"]])
      subgoal premises C for s1
      proof -
        have f1: "lframe (ptr_span ptr) s s1" using C by simp
        have ir1: "irep s1 lp Ks" using irep_frame[OF ir f1] dl by (simp add: Int_commute)
        show ?thesis by (rule runs_to_weaken[OF ac_lbody_spec[OF _ wf ir1 Ks]]) (use C in auto)
      qed
      subgoal for r t by (erule lb_post_frame) auto
      subgoal for r t by simp
      done
  qed
  done

section ‹The whole function›

definition ac_tail :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ 64 word ⇒ (8 word, 8 word, lifted_globals) exn_monad" where
  "ac_tail p lp acc j ≡ do {
      modify (heap_MsIntVec_C_update (λh. h(lp := MsIntVec_C.size_C_update (λ_. j) (h lp))));
      condition (λs. j = 0)
        (modify (λs. heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s p)) s))
        (condition (λs. j = 1) (ac_unit p lp) (ac_long p lp));
      liftE (do { guard (λs. IS_VALID(8 word) s acc); guard (λs. IS_VALID(MsSolver_C) s p) });
      modify (λs. heap_w8_update (λh. h(acc := MsSolver_C.ok_C (heap_MsSolver_C s p))) s);
      throw 1
   }"

lemmas ac_fold2 = ac_fold[folded ac_tail_def]

lemma jrep_size_write:
  assumes jr: "jrep u p lp c W" and k: "unat kw ≤ length W"
  defines "t ≡ heap_MsIntVec_C_update (λh. h(lp := MsIntVec_C.size_C_update (λ_. kw) (h lp))) u"
  shows "jrep t p lp c (take (unat kw) W) ∧ astep u p lp {} t ∧ ldata t lp = ldata u lp"
proof -
  have rep: "solver_rep u p c" and ir: "irep u lp W" and ls: "lsep u p lp" using jr by (simp_all add: jrep_def)
  note r = irep_rep[OF ir]
  have S: "int.rep t lp (take (unat kw) (map word_of_int W)) ∧ int.blk t lp = int.blk u lp ∧ int.fp t lp = int.fp u lp"
    by (rule int.rep_truncate[OF r]) (use k in ‹simp_all add: t_def›)
  have ir': "irep t lp (take (unat kw) W)"
    using S ir by (auto simp: irep_def take_map irange_def dest: in_set_takeD)
  have fr0: "lframe (int.fp u lp ∪ {}) u t"
    unfolding t_def by (rule lframe_mono[OF lframe_heap_MsIntVec_C_upd0]) (auto simp: int.fp_def)
  have A: "solver_rep t p c ∧ sfp t p = sfp u p ∧ lsep t p lp ∧ astep u p lp {} t"
    by (rule lstep_solver[OF rep ls ir fr0 _ ir' _ int_blk_not_stack[OF S[THEN conjunct1]]])
       (use S in ‹simp_all add: fresh_in_def t_def›)
  then show ?thesis using ir' by (simp add: jrep_def t_def)
qed

text ‹Facts of the kept list from Input_Steps (W0, W1 and the range check).›
lemma norm_facts:
  assumes wf: "solver_wf cs" and inp: "inp_in cs C Cs" and n: "inp_normC cs Cs = Some Ks"
  shows "distinct (map lit_var Ks)" "sorted_wrt (<) Ks" "set Ks ⊆ set C"
    "∀l∈set Ks. valid_lit (nv cs) l ∧ ¬ true_lit cs l ∧ ¬ false_lit cs l"
    "∀l∈set Ks. enq_pre cs l"
proof -
  note W = solver_wfD[OF wf]
  have n': "inp_normT cs Cs = Some Ks" using n inp_normC_T[OF W(1,2) inp_in_Cs(2)[OF inp]] by simp
  note N = inp_normT_props(3)[OF W(1,2) inp n']
  show "distinct (map lit_var Ks)" "sorted_wrt (<) Ks" "set Ks ⊆ set C"
    "∀l∈set Ks. valid_lit (nv cs) l ∧ ¬ true_lit cs l ∧ ¬ false_lit cs l" using N by simp_all
  show "∀l∈set Ks. enq_pre cs l"
    using N assigned_lit_cases[OF W(1,2)] by (auto simp: enq_pre_def)
qed

definition ac_cases :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 64 word ⇒ (8 word, unit, lifted_globals) exn_monad" where
  "ac_cases p lp j ≡ condition (λs. j = 0)
           (modify (λs. heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s p)) s))
           (condition (λs. j = 1) (ac_unit p lp) (ac_long p lp))"

lemmas ac_tail_fold = ac_tail_def[folded ac_cases_def]

definition case_post :: "cst ⇒ int list ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒
    (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "case_post cs C p lp u r t ⟷ astep u p lp {} t ∧
     ((r = Result () ∧ (∃cs' W'. jrep t p lp cs' W' ∧ inp_add pg_rel cs C cs')) ∨ (r = Exn 0 ∧ Dead t p))"

lemma ac_case_spec:
  assumes jr: "jrep u p lp cs Ks" and wf: "solver_wf cs" and okc: "ok cs" and d0: "tlim cs = []"
    and inp: "inp_in cs C Cs" and nK: "inp_normC cs Cs = Some Ks" and jk: "unat j = length Ks"
  shows "ac_cases p lp j ∙ u ⦃case_post cs C p lp u⦄"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u lp Ks" and ls: "lsep u p lp" using jr by (simp_all add: jrep_def)
  note NF = norm_facts[OF wf inp nK]
  have lift: "jrep t p lp c' Ks ∧ astep u p lp {} t" if "sstep u p {} t" "solver_rep t p c'" for t c'
    using sstep_astep[OF rep ir ls that(1)] that(2) by (simp add: jrep_def)
  have liftD: "astep u p lp {} t" if "sstep u p {} t" for t
    using sstep_astep[OF rep ir ls that] by simp
  show ?thesis
  proof (cases "j = 0")
    case True
    then have K0: "Ks = []" using jk by (simp add: unat_eq_zero)
    note OW = ok_write_gen[OF rep, of 0]
    show ?thesis
      unfolding ac_cases_def
      apply runs_to_vcg
      using True OW lift[of _ "cs⦇ok := False⦈"] inp_add.empty[OF okc inp, of pg_rel] nK K0
      by (auto simp: case_post_def)
  next
    case F0: False
    show ?thesis
    proof (cases "j = 1")
      case True
      have "length Ks = 1" using jk True by simp
      then obtain l where K1: "Ks = [l]" by (auto simp: length_Suc_conv)
      have pre: "enq_pre cs l" using NF(5) K1 by simp
      note RD = jrep_cell_rd[OF jr, of 0]
      have c0: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (ldata u lp))"
        "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (ldata u lp))) = l" using RD K1 by simp_all
      show ?thesis
        unfolding ac_cases_def
        apply (simp add: F0 True)
        apply (rule runs_to_weaken[OF ac_unit_spec[OF rep wf okc pre d0 c0]])
        subgoal for r t
        proof (elim conjE disjE exE)
          fix c' assume st: "sstep u p {} t" and r: "r = Result ()" and rt: "solver_rep t p c'" and ur: "unit_res cs l c'"
          obtain c'' where pr: "pg_rel (enq cs l cref_undef) c''"
            and md: "(PO c'' ∧ qh c'' = length (trail c'') ∧ c' = c'') ∨ ((∃cr qc. CM c'' cr qc) ∧ c' = c''⦇ok := False⦈)"
            using ur by (auto simp: unit_res_def)
          have ia: "inp_add pg_rel cs C c'"
            using md inp_add.unit[where P=pg_rel, OF okc inp nK[unfolded K1] pr]
              inp_add.unit_confl[where P=pg_rel, OF okc inp nK[unfolded K1] pr] by blast
          show ?thesis using lift[OF st rt] r ia by (auto simp: case_post_def)
        next
          assume st: "sstep u p {} t" and r: "r = Exn 0" and dd: "Dead t p"
          show ?thesis using liftD[OF st] r dd by (simp add: case_post_def)
        qed
        done
    next
      case F1: False
      have u0: "unat j ≠ 0" using F0 by (simp add: unat_eq_zero)
      have u1: "unat j ≠ 1" using F1 by (simp add: unat_eq_1)
      have K2: "2 ≤ length Ks" using jk u0 u1 by linarith
      have Kv: "∀l∈set Ks. valid_lit (nv cs) l" using NF(4) by simp
      show ?thesis
        unfolding ac_cases_def
        apply (simp add: F0 F1)
        apply (rule runs_to_weaken[OF ac_long_spec[OF rep wf ir K2 NF(1) Kv ls]])
        subgoal premises P for r t
        proof -
          have st: "sstep u p {} t" and lb: "lb_post cs Ks p r t" using P by simp_all
          show ?thesis using lb unfolding lb_post_def
          proof (elim disjE conjE exE)
            fix A' rr assume r: "r = Result ()" and al: "inp_alloc_ok (ar cs) A' rr Ks"
              and rt: "solver_rep t p (attach_eff (inp_push cs A' rr) rr)"
            show ?thesis using lift[OF st rt] r inp_add.long[where P=pg_rel, OF okc inp nK K2 al]
              by (auto simp: case_post_def)
          next
            assume "r = Exn 0" "Dead t p" then show ?thesis using liftD[OF st] by (simp add: case_post_def)
          qed
        qed
        done
    qed
  qed
qed

lemma ac_tail_spec:
  assumes jr: "jrep u p lp cs W" and wf: "solver_wf cs" and okc: "ok cs" and d0: "tlim cs = []"
    and inp: "inp_in cs C Cs" and nK: "inp_normC cs Cs = Some Ks" and jk: "unat j = length Ks"
    and kw: "length Ks ≤ length W" and tk: "take (length Ks) W = Ks"
    and xa: "xsep u p lp (ptr_span acc)" and va: "IS_VALID(8 word) u acc"
  shows "ac_tail p lp acc j ∙ u ⦃λr t. astep u p lp (ptr_span acc) t ∧
     ((r = Exn 1 ∧ (∃cs' W'. jrep t p lp cs' W' ∧ inp_add pg_rel cs C cs' ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Exn 0 ∧ Dead t p))⦄"
proof -
  let ?t1 = "heap_MsIntVec_C_update (λh. h(lp := MsIntVec_C.size_C_update (λ_. j) (h lp))) u"
  note SW = jrep_size_write[OF jr, of j]
  have SW': "jrep ?t1 p lp cs Ks ∧ astep u p lp {} ?t1" using SW jk kw tk by simp
  note CS = ac_case_spec[OF SW'[THEN conjunct1] wf okc d0 inp nK jk]
  have st1: "astep u p lp {} ?t1" using SW' by simp
  show ?thesis
    unfolding ac_tail_fold
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF CS])
    subgoal premises P for r t2
    proof -
      have st2: "astep u p lp {} t2" using P st1 astep_trans[OF st1, of "{}" t2] by (simp add: case_post_def)
      have xa2: "xsep t2 p lp (ptr_span acc)" using xsep_step[OF st2 xa] by blast
      have va2: "IS_VALID(8 word) t2 acc" by (rule xsep_valid[OF st2 xa subset_refl va])
      consider (ok) cs' W' where "r = Result ()" "jrep t2 p lp cs' W'" "inp_add pg_rel cs C cs'"
        | (dead) "r = Exn 0" "Dead t2 p" using P by (auto simp: case_post_def)
      then show ?thesis
      proof cases
        case ok
        have rep2: "solver_rep t2 p cs'" using ok(2) by (simp add: jrep_def)
        let ?v = "MsSolver_C.ok_C (heap_MsSolver_C t2 p)"
        let ?t3 = "heap_w8_update (λh. h(acc := ?v)) t2"
        have f3: "lframe (ptr_span acc) t2 ?t3" by (rule lframe_heap_w8_upd0) simp
        have d3: "ptr_span acc ∩ afp t2 p lp = {}" using xa2 by (auto simp: xsep_def)
        note J3 = jrep_frame[OF ok(2) f3 d3]
        have st3: "astep t2 p lp (ptr_span acc) ?t3" by (rule astep_lframe[OF f3 _ _ d3 J3[THEN conjunct1]]) (use J3 in auto)
        have st: "astep u p lp (ptr_span acc) ?t3" by (rule astep_trans[OF st2 st3])
        have okv: "(?v ≠ 0) = ok cs'" using solver_rep_scalars_heap[OF rep2] by (simp add: scalars_fields_def)
        show ?thesis
          unfolding ok(1)
          apply simp
          apply runs_to_vcg
          using va2 solver_rep_valid[OF rep2] st J3 ok(3) okv by auto
      next
        case dead
        then show ?thesis using astep_mono[OF st2, of "ptr_span acc"] by simp
      qed
    qed
    done
qed

lemma Exn_Result_False: "Exn e = Result v ⟹ P"
  by (simp add: Exn_def)

lemma exr_cases:
  fixes r :: "('e option, 'a) exception_or_result"
  obtains (Exn) e where "r = Exn e" | (Result) v where "r = Result v"
proof (cases r)
  case (Exception x)
  then show ?thesis using that(1) by (cases x) (auto simp: Exn_def default_option_def)
next
  case (Result v)
  then show ?thesis using that(2) by simp
qed

text ‹‹ms_solver_add_clause› on a well-formed solver and a caller vector
  ‹literals› (holding ‹C›) separated from the solver; ‹*accepted› is a caller
  cell outside both.  A normal return (1) is a step ‹inp_add pg_rel› of
  Input_Steps (not ok / satisfied / empty / unit / unit conflict / long) and
  ‹*accepted› is the resulting ‹ok›; the vector then holds some list (the
  normalised clause, except on the early accept).  Every other outcome is a
  release-only state (‹Dead›): a failed or non-root entry, a bad literal, a
  sort failure (impossible but checked), allocation failure, or a failure
  inside enqueue/propagate/attach.›
theorem ms_solver_add_clause'_spec:
  assumes jr: "jrep s p lp cs C" and wf: "solver_wf cs"
    and xa: "xsep s p lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc"
  shows "ms_solver_add_clause' p lp acc ∙ s ⦃λr t. astep s p lp (ptr_span acc) t ∧
     ((r = Result 1 ∧ (∃cs' W. jrep t p lp cs' W ∧ inp_add pg_rel cs C cs' ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have rep: "solver_rep s p cs" and ir: "irep s lp C" and ls: "lsep s p lp" using jr by (simp_all add: jrep_def)
  have SC: "(MsSolver_C.ok_C (heap_MsSolver_C s p) ≠ 0) = ok cs" "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp_all add: scalars_fields_def)
  have TLs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = length (tlim cs)"
    using irep_len[OF solver_rep_ivec[OF rep, of ITrailLim]] by simp
  show ?thesis
    unfolding ac_fold2
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
      using sstep_astep[OF rep ir ls] astep_mono by blast
    subgoal by (rule va)
    subgoal
    proof -
      have f: "lframe (ptr_span acc) s (heap_w8_update (λh. h(acc := 0)) s)" by (rule lframe_heap_w8_upd0) simp
      have d: "ptr_span acc ∩ afp s p lp = {}" using xa by (auto simp: xsep_def)
      show ?thesis by (rule astep_lframe[OF f _ _ d jrep_frame[OF jr f d, THEN conjunct1]]) (use jrep_frame[OF jr f d] in auto)
    qed
    subgoal premises P
    proof -
      have f: "lframe (ptr_span acc) s (heap_w8_update (λh. h(acc := 0)) s)" by (rule lframe_heap_w8_upd0) simp
      have d: "ptr_span acc ∩ afp s p lp = {}" using xa by (auto simp: xsep_def)
      have nok: "¬ ok cs" using P(3) SC by simp
      show ?thesis using jrep_frame[OF jr f d] inp_add.not_ok[OF nok, of pg_rel C] nok by blast
    qed
    subgoal by (rule int.rep_valid[OF irep_rep[OF ir]])
    subgoal premises P
    proof -
      have nf: "¬ failed cs" using P(1) SC by simp
      have d0: "tlim cs = []" using P(2) TLs by (simp add: unat_eq_zero)
      have okc: "ok cs" using P(3) SC by simp
      have lenC: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)) = length C" using irep_len[OF ir] by simp
      have aok0: "aok s (ldata s lp) (unat (MsIntVec_C.size_C (heap_MsIntVec_C s lp)))"
        using irep_aok[OF ir] lenC by simp
      show ?thesis
        apply (rule runs_to_weaken[OF ac_range_spec[OF jr nf]])
        subgoal premises Q for r t
        proof (cases r rule: exr_cases)
          case (Exn e)
          then have e0: "e = 0" and dd: "Dead t p" and st: "sstep s p {} t" using Q by simp_all
          have "astep s p lp {} t" using sstep_astep[OF rep ir ls st] by simp
          then have "astep s p lp (ptr_span acc) t" by (rule astep_mono) simp
          then show ?thesis
            apply (intro conjI allI impI)
            subgoal for v by (rule Exn_Result_False[of e v]) (use Exn in simp)
            using Exn e0 dd by simp_all
        next
          case (Result i)
          then have ts: "t = s" and vC: "∀l∈set C. valid_lit (nv cs) l" using Q by simp_all
          show ?thesis
            unfolding Result ts
            apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF literal_sort'_spec[OF aok0]])
            unfolding lenC
            subgoal premises S for r1 t1
            proof -
              let ?a = "ldata s lp"
              let ?Cs = "map sint (arr t1 ?a (length C))"
              have wu: "wupd ?a (length C) s t1" and ms: "mset (arr t1 ?a (length C)) = mset (arr s ?a (length C))"
                and rr: "r1 = Result 0 ∨ (r1 = Result 1 ∧ asorted (arr t1 ?a (length C)))"
                using S by (simp_all add: sort_post_def)
              note JW = jrep_wupd[OF jr wu ms]
              have jt: "jrep t1 p lp cs ?Cs" and st1: "astep s p lp {} t1" and ld1: "ldata t1 lp = ?a"
                and msC: "mset ?Cs = mset C" using JW by simp_all
              have rep1: "solver_rep t1 p cs" and ir1: "irep t1 lp ?Cs" and ls1: "lsep t1 p lp"
                using jt by (simp_all add: jrep_def)
              have xa1: "xsep t1 p lp (ptr_span acc)" using xsep_step[OF st1 xa] by blast
              have va1: "IS_VALID(8 word) t1 acc" by (rule xsep_valid[OF st1 xa subset_refl va])
              show ?thesis
              proof (cases "r1 = Result 0")
                case True
                show ?thesis
                  unfolding True
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep1, of "{}"]])
                  subgoal premises F for r u
                  proof -
                    have "astep t1 p lp {} u" using sstep_astep[OF rep1 ir1 ls1, of "{}" u] F by simp
                    then have "astep s p lp (ptr_span acc) u" by (rule astep_mono[OF astep_trans[OF st1]]) simp
                    then show ?thesis using F by simp
                  qed
                  done
              next
                case False
                then have r1: "r1 = Result 1" and srt: "asorted (arr t1 ?a (length C))" using rr by simp_all
                have setC: "set ?Cs = set C" using msC by (metis set_mset_mset)
                have inp: "inp_in cs C ?Cs" using vC msC srt by (simp add: inp_in_def asorted_def)
                have vCs: "∀l∈set ?Cs. valid_lit (nv cs) l" using vC setC by simp
                show ?thesis
                  unfolding r1
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF ac_nloop_spec[OF jt nf vCs xa1 va1]])
                  subgoal premises N for r2 t2
                  proof (cases r2 rule: exr_cases)
                    case (Exn e)
                    then obtain W where e1: "e = 1" and j2: "jrep t2 p lp cs W" and nn: "inp_normC cs ?Cs = None"
                      and h2: "heap_w8 t2 acc = 1" and st2: "astep t1 p lp (ptr_span acc) t2"
                      using N by (auto simp: nl_res_def inp_normC_def)
                    have st: "astep s p lp (ptr_span acc) t2" by (rule astep_trans[OF st1 st2])
                    show ?thesis using Exn e1 j2 h2 st inp_add.sat[OF okc inp nn, of pg_rel] okc by auto
                  next
                    case (Result b)
                    obtain i j prev where b: "b = (i, j, prev)" by (cases b)
                    obtain Ks W where nK: "inp_normC cs ?Cs = Some Ks" and jk: "unat j = length Ks"
                      and j2: "jrep t2 p lp cs W" and lW: "length W = length ?Cs" and tk: "take (length Ks) W = Ks"
                      and st2: "astep t1 p lp {} t2"
                      using N Result b by (auto simp: nl_res_def inp_normC_def)
                    have kw: "length Ks ≤ length W" using tk by (metis length_take min.absorb_iff2 min.commute)
                    have xa2: "xsep t2 p lp (ptr_span acc)" using xsep_step[OF st2 xa1] by blast
                    have va2: "IS_VALID(8 word) t2 acc" by (rule xsep_valid[OF st2 xa1 subset_refl va1])
                    have st12: "astep s p lp {} t2" by (rule astep_trans[OF st1 st2])
                    show ?thesis
                      unfolding Result b
                      apply simp
                      apply (rule runs_to_weaken[OF ac_tail_spec[OF j2 wf okc d0 inp nK jk kw tk xa2 va2]])
                      using astep_trans[OF st12] by auto
                  qed
                  done
              qed
            qed
            done
        qed
        done
    qed
    done
qed

section ‹Composition with Input_Steps›

text ‹From an ‹API› state: the input formula grows by ‹C› (‹inp_add_API› with
  the C-level propagate relation, ‹pg_rel_inp_prop_ok›), a cleared ‹ok› means
  the extended formula is unsatisfiable, and an ‹inp_reach› state steps by
  the ‹add› rule.  ‹dv› (the clause's variables are decision variables) is the
  precondition of ‹inp_add_API› (finding A4/E5).›
corollary ms_solver_add_clause'_API:
  assumes jr: "jrep s p lp cs C" and api: "API F0 cs" and dv: "∀l∈set C. dec cs ! lit_var l = 1"
    and xa: "xsep s p lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc"
  shows "ms_solver_add_clause' p lp acc ∙ s ⦃λr t. astep s p lp (ptr_span acc) t ∧
     ((r = Result 1 ∧ (∃cs' W. jrep t p lp cs' W ∧ inp_add pg_rel cs C cs' ∧ API (F0 @ [C]) cs' ∧
         (heap_w8 t acc ≠ 0 ⟷ ok cs') ∧ (¬ ok cs' ⟶ ¬ satisfiable (F0 @ [C])) ∧
         (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [C]) Api cs'))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have wf: "solver_wf cs" by (rule inp_APID(1)[OF api])
  have K: "API (F0 @ [C]) cs' ∧ (¬ ok cs' ⟶ ¬ satisfiable (F0 @ [C])) ∧
           (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [C]) Api cs')"
    if st: "inp_add pg_rel cs C cs'" for cs'
    using inp_add_API[OF pg_rel_inp_prop_ok st api dv] inp_add_unsat[OF pg_rel_inp_prop_ok st api dv]
      inp_reach.add[of pg_rel F0 cs C cs', OF _ st dv] by blast
  show ?thesis
    by (rule runs_to_weaken[OF ms_solver_add_clause'_spec[OF jr wf xa va]]) (use K in blast)
qed

end
