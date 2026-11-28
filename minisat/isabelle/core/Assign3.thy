(* Layer 2: C-level specifications of ms_solver_var_bump,
   ms_solver_pick_branch_lit (with solver_random) and ms_solver_new_var
   (c/minisat_assign.c, isabelle/INVARIANTS.md 3.2.2, 3.2.5, 3.2.13, 3.2.15). *)
theory Assign3
  imports Assign Solver_Field_Ops2
begin

section ‹3.2.13 ‹ms_solver_var_bump››

lemma solver_nv_size:
  "solver_rep s p cs ⟹ unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))) = nv cs"
  using int.rep_len[OF solver_rep_ivec_rep[of s p cs IAssigns, THEN conjunct1]] solver_rep_nv[of s p cs] by simp

definition bump_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "bump_inv s1 p cs1 i u ≡ unat i ≤ nv cs1 ∧
     (∃A. solver_rep u p (cs1⦇act := A⦈) ∧ length A = length (act cs1)) ∧
     sstep s1 p {} u ∧ heap_MsRealVec_C u (sact p) = heap_MsRealVec_C s1 (sact p)"

lemma bump_loop:
  assumes rep: "solver_rep s1 p cs1" and na: "nv cs1 ≤ length (act cs1)"
    and a: "a = MsRealVec_C.data_C (heap_MsRealVec_C s1 (sact p))"
  shows "(whileLoop (λi s. i < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p)))
           (λi. do {
               guard (λs. IS_VALID(MsReal_C) s (a +⇩p uint i));
               x ← gets (λs. heap_MsReal_C s (a +⇩p uint i));
               y ← ms_real_mul' x (MsReal_C 0x2B2BFF2EE48E0530);
               modify (heap_MsReal_C_update (λh. h(a +⇩p uint i := y)));
               return (i + 1) }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ s1
         ⦃λr u. ∃i. r = Result i ∧ bump_inv s1 p cs1 i u⦄"
proof (rule runs_to_whileLoop_res'[where I="bump_inv s1 p cs1" and R="measure (λ(i, u). nv cs1 - unat i)"])
  show "wf (measure (λ(i::64 word, u::lifted_globals). nv cs1 - unat i))" by simp
  show "bump_inv s1 p cs1 0 s1" using rep unfolding bump_inv_def by (intro conjI exI[of _ "act cs1"]) simp_all
  fix i u
  assume inv: "bump_inv s1 p cs1 i u"
  { assume "¬ i < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C u p))"
    then show "∃i'. Result i = Result i' ∧ bump_inv s1 p cs1 i' u" using inv by blast }
  assume c: "i < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C u p))"
  obtain A where rA: "solver_rep u p (cs1⦇act := A⦈)" "length A = length (act cs1)"
      and st0: "sstep s1 p {} u" and ev: "heap_MsRealVec_C u (sact p) = heap_MsRealVec_C s1 (sact p)"
    using inv by (auto simp: bump_inv_def)
  have il: "unat i < nv cs1" using c solver_nv_size[OF rA(1)] by (simp add: word_less_nat_alt)
  have i1: "unat (i + 1) = Suc (unat i)"
    by (rule unat_Suc2) (use c word_order.extremum[of "MsIntVec_C.size_C (assigns_C (heap_MsSolver_C u p))"] in ‹auto›)
  have k: "0 ≤ uint i" "nat (uint i) < length (act (cs1⦇act := A⦈))" using il na rA(2) by (simp_all add: unat_def[symmetric])
  have au: "a = MsRealVec_C.data_C (heap_MsRealVec_C u (sact p))" using a ev by simp
  note st = solver_rep_act_set[OF rA(1) k, unfolded au[symmetric]]
  have post: "bump_inv s1 p cs1 (i + 1) (heap_MsReal_C_update (λh. h(a +⇩p uint i := y)) u) ∧
              nv cs1 - unat (i + 1) < nv cs1 - unat i" for y
  proof -
    have r: "solver_rep (heap_MsReal_C_update (λh. h(a +⇩p uint i := y)) u) p (cs1⦇act := A[nat (uint i) := MsReal_C.bits_C y]⦈)"
      and s2: "sstep u p {} (heap_MsReal_C_update (λh. h(a +⇩p uint i := y)) u)"
      using st[of y] by simp_all
    show ?thesis unfolding bump_inv_def using i1 il r rA(2) sstep_trans[OF st0 s2] ev by auto
  qed
  show "(do {
               guard (λs. IS_VALID(MsReal_C) s (a +⇩p uint i));
               x ← gets (λs. heap_MsReal_C s (a +⇩p uint i));
               y ← ms_real_mul' x (MsReal_C 0x2B2BFF2EE48E0530);
               modify (heap_MsReal_C_update (λh. h(a +⇩p uint i := y)));
               return (i + 1) }) ∙ u
        ⦃λr t. ∀b. r = Result b ⟶ bump_inv s1 p cs1 b t ∧ ((b, t), i, u) ∈ measure (λ(i, u). nv cs1 - unat i)⦄"
    apply runs_to_vcg
    using st post by simp_all
qed


definition bump_rescale :: "MsSolver_C ptr ⇒ MsReal_C ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "bump_rescale p a ≡ do {
     i ← (whileLoop (λi s. i < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p)))
           (λi. do {
               guard (λs. IS_VALID(MsReal_C) s (a +⇩p uint i));
               x ← gets (λs. heap_MsReal_C s (a +⇩p uint i));
               y ← ms_real_mul' x (MsReal_C 0x2B2BFF2EE48E0530);
               modify (heap_MsReal_C_update (λh. h(a +⇩p uint i := y)));
               return (i + 1) }) 0 :: (unit, 64 word, lifted_globals) spec_monad);
     x ← gets (λs. var_inc_C (heap_MsSolver_C s p));
     y ← ms_real_mul' x (MsReal_C 0x2B2BFF2EE48E0530);
     modify (λs. heap_MsSolver_C_map p (λ_. var_inc_C_update (λ_. y) (heap_MsSolver_C s p)) s)
   }"

definition bump_dec :: "MsSolver_C ptr ⇒ int ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "bump_dec p v ≡ do {
     c ← gets_the (ms_heap_contains' (shp p) v);
     condition (λs. c ≠ 0) (ms_heap_decrease' (shp p) v) (return 1)
   }"

definition bump_tail :: "MsSolver_C ptr ⇒ int ⇒ MsReal_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "bump_tail p v a ≡ do {
     x ← gets (λs. heap_MsReal_C s (a +⇩p v));
     b ← ms_real_gt' x (MsReal_C 0x54B249AD2594C37D);
     unless (b = 0) (bump_rescale p a);
     bump_dec p v
   }"

lemma bump_fold: "ms_solver_var_bump' p v inc =
  do {
    guard (λs. IS_VALID(MsSolver_C) s p);
    ret ← gets (λs. failed_C (heap_MsSolver_C s p) ≠ 0);
    ret ← return (ret ∨ v < 0);
    ret ← condition (λs. ret) (return (1::int))
            (gets (λs. if MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p)) ≤ SCAST(32 signed → 64) (word_of_int v)
                       then (1::int) else 0));
    condition (λs. ret ≠ 0) (solver_fail' p)
      (do {
         a ← gets (λs. MsRealVec_C.data_C (MsSolver_C.activity_C (heap_MsSolver_C s p)));
         guard (λs. IS_VALID(MsReal_C) s (a +⇩p v));
         x ← gets (λs. heap_MsReal_C s (a +⇩p v));
         y ← ms_real_add' x inc;
         modify (heap_MsReal_C_update (λh. h(a +⇩p v := y)));
         bump_tail p v a
       })
  }"
  unfolding ms_solver_var_bump'_def bump_tail_def bump_rescale_def bump_dec_def by (rule refl)

lemma bump_inc_post:
  fixes y :: MsReal_C
  assumes "bump_inv s1 p cs1 i u"
  defines "t ≡ heap_MsSolver_C_map p (λ_. var_inc_C_update (λ_. y) (heap_MsSolver_C u p)) u"
  shows "(∃A vi. solver_rep t p (cs1⦇act := A, cfg := (cfg cs1)⦇var_inc := vi⦈⦈) ∧ length A = length (act cs1)) ∧
         sstep s1 p {} t"
proof -
  obtain A where rA: "solver_rep u p (cs1⦇act := A⦈)" "length A = length (act cs1)" and st: "sstep s1 p {} u"
    using assms(1) by (auto simp: bump_inv_def)
  note w = solver_rep_var_inc_write[OF rA(1), of y "{}", folded t_def]
  show ?thesis using w rA(2) sstep_trans[OF st] by auto
qed

lemma bump_rescale_spec:
  assumes rep: "solver_rep s1 p cs1" and na: "nv cs1 ≤ length (act cs1)"
    and a: "a = MsRealVec_C.data_C (heap_MsRealVec_C s1 (sact p))"
  shows "bump_rescale p a ∙ s1 ⦃λr u. r = Result () ∧
           (∃A vi. solver_rep u p (cs1⦇act := A, cfg := (cfg cs1)⦇var_inc := vi⦈⦈) ∧ length A = length (act cs1)) ∧
           sstep s1 p {} u⦄"
  unfolding bump_rescale_def
  supply runs_to_weaken[OF bump_loop[OF rep na a], runs_to_vcg]
  apply runs_to_vcg
  using bump_inc_post by blast+


lemma bump_dec_spec:
  assumes rep: "solver_rep u p cs2" and k: "v < 2^31"
    and na: "nv cs2 ≤ length (act cs2)" and lh: "length (hix cs2) ≤ nv cs2"
  shows "bump_dec p v ∙ u ⦃λr t. r = Result 1 ∧
           (∃H IX. heap_keys_ok H IX ∧ length IX = length (hix cs2) ∧ set H = set (hp cs2) ∧
                   solver_rep t p (cs2⦇hp := H, hix := IX⦈)) ∧ sstep u p {} t⦄"
proof -
  have keys: "heap_keys_ok (hp cs2) (hix cs2)" by (rule solver_keys_ok[OF rep])
  show ?thesis unfolding bump_dec_def
    supply contains_vcg[OF rep k, runs_to_vcg] runs_to_weaken[OF ms_heap_decrease'_solver[OF rep k na lh], runs_to_vcg]
    apply runs_to_vcg
       apply simp
      apply (simp, elim conjE exE)
    subgoal premises P for t HS IX
      using solver_keys_ok[OF P(3)] arg_cong[OF P(4), of set_mset] P(3,5) by auto
     apply simp
    using rep keys by (intro exI[of _ "hp cs2"] exI[of _ "hix cs2"]) simp
qed

lemma cst_eq_triv:
  "⋀H IX. cs⦇act := act cs, cfg := (cfg cs)⦇var_inc := var_inc (cfg cs)⦈, hp := H, hix := IX⦈ = cs⦇hp := H, hix := IX⦈"
  by simp

lemma bump_tail_spec:
  assumes rep: "solver_rep s1 p cs1" and k: "v < 2^31"
    and na: "nv cs1 ≤ length (act cs1)" and lh: "length (hix cs1) ≤ nv cs1"
    and a: "a = MsRealVec_C.data_C (heap_MsRealVec_C s1 (sact p))"
  shows "bump_tail p v a ∙ s1 ⦃λr t. r = Result 1 ∧
           (∃A vi H IX. length A = length (act cs1) ∧ heap_keys_ok H IX ∧ length IX = length (hix cs1) ∧
                        set H = set (hp cs1) ∧
                        solver_rep t p (cs1⦇act := A, cfg := (cfg cs1)⦇var_inc := vi⦈, hp := H, hix := IX⦈)) ∧
           sstep s1 p {} t⦄"
  unfolding bump_tail_def
  supply runs_to_weaken[OF bump_rescale_spec[OF rep na a], runs_to_vcg]
  apply runs_to_vcg
  subgoal premises P for b u A vi
  proof -
    have r2: "solver_rep u p (cs1⦇act := A, cfg := (cfg cs1)⦇var_inc := vi⦈⦈)" by (rule P)
    show ?thesis
      apply (rule runs_to_weaken[OF bump_dec_spec[OF r2 k]])
      using na lh P apply simp_all
      using sstep_trans[OF P(2)] by blast
  qed
  apply (rule runs_to_weaken[OF bump_dec_spec[OF rep k na lh]])
  using cst_eq_triv[where cs=cs1] by metis

lemma ms_solver_var_bump'_spec:
  assumes rep: "solver_rep s p cs" and vb: "v < 2^31"
    and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) ≤ nv cs"
  shows "ms_solver_var_bump' p v inc ∙ s ⦃λr t.
     if failed cs ∨ v < 0 ∨ nv cs ≤ nat v
     then r = Result 0 ∧ Dead t p ∧ solver_rep t p (cs⦇failed := True⦈) ∧ sstep s p {} t
     else r = Result 1 ∧ (∃A vi H IX. bump_ok cs A H IX ∧ solver_rep t p (bump cs A vi H IX)) ∧ sstep s p {} t⦄"
proof (cases "failed cs ∨ v < 0 ∨ nv cs ≤ nat v")
  case True
  show ?thesis unfolding ms_solver_var_bump'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] apply simp
    using True solver_failed_read[OF rep] solver_var_check[OF rep _ vb]
    by (auto intro!: runs_to_weaken[OF solver_fail'_solver[OF rep]])
next
  case False
  have k: "0 ≤ v" "nat v < length (act cs)" using False na by auto
  have nf: "failed_C (heap_MsSolver_C s p) = 0" using False solver_failed_read[OF rep] by auto
  have nc: "¬ MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C'']))) ≤ SCAST(32 signed → 64) (word_of_int v)"
    using False solver_var_check[OF rep k(1) vb] by simp
  have r0: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  note st1 = solver_rep_act_set[OF rep k]
  show ?thesis unfolding bump_fold
    apply runs_to_vcg
    using r0 nf nc k st1 apply simp_all
    subgoal for y
      apply (rule runs_to_weaken[OF bump_tail_spec[OF st1[of y, THEN conjunct2, THEN conjunct1] vb]])
      using na lh False sstep_trans[OF st1[of y, THEN conjunct2, THEN conjunct2]]
      by (auto simp: bump_ok_def bump_def)
    done
qed

corollary ms_solver_var_bump'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and vb: "v < 2^31" and ai: "AINV F0 cs"
  shows "ms_solver_var_bump' p v inc ∙ s ⦃λr t.
     if v < 0 ∨ nv cs ≤ nat v then r = Result 0 ∧ Dead t p ∧ sstep s p {} t
     else r = Result 1 ∧
          (∃A vi H IX. solver_rep t p (bump cs A vi H IX) ∧ solver_wf (bump cs A vi H IX) ∧
                       AINV F0 (bump cs A vi H IX) ∧ α (bump cs A vi H IX) = α cs) ∧ sstep s p {} t⦄"
proof -
  have w0: "nv cs ≤ length (act cs)" "length (hix cs) ≤ nv cs"
    using solver_wfD(1)[OF wf] by (simp_all add: W0_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_var_bump'_spec[OF rep vb w0]])
    using wf_not_failed[OF wf] bump_wf[OF wf] bump_AINV[of F0 cs] bump_alpha[of cs] ai
    by (auto split: if_splits) blast
qed

section ‹Local cells outside the solver footprint›

definition xloc :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ bool" where
  "xloc s p X ≡ ∀x∈X. x ∉ sfp s p ∧ fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"

lemma xloc_step:
  assumes st: "sstep s p X t" and l: "xloc s p Y" and ty: "∀x∈Y. heap_typing t x = heap_typing s x"
  shows "xloc t p Y"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "sfp t p ⊆ sfp s p ∪ B" using st by (auto simp: sstep_def)
  show ?thesis unfolding xloc_def
  proof
    fix x assume x: "x ∈ Y"
    have l1: "x ∉ sfp s p" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xloc_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(2) l1 ty x by auto
  qed
qed

lemma fail_xloc:
  assumes rep: "solver_rep t p cs'" and st: "sstep s p X t" and ty: "∀x∈X. heap_typing t x = heap_typing s x"
    and l: "xloc s p X"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ Dead u p ∧ (∃c. solver_rep u p c) ∧ sstep s p X u ∧
                                  (∀x∈X. heap_typing u x = heap_typing s x)⦄"
proof (rule runs_to_weaken[OF solver_fail'_solver[OF rep, of "{}"]])
  fix r u assume P: "r = Result 0 ∧ solver_rep u p (cs'⦇failed := True⦈) ∧ Dead u p ∧ sstep t p {} u"
  have lt: "xloc t p X" by (rule xloc_step[OF st l ty])
  have "sstep s p X u ∧ (∀x∈X. heap_typing u x = heap_typing t x)"
    by (rule sstep_trans_local[OF st]) (use P lt in ‹auto simp: xloc_def›)
  then show "r = Result 0 ∧ Dead u p ∧ (∃c. solver_rep u p c) ∧ sstep s p X u ∧ (∀x∈X. heap_typing u x = heap_typing s x)"
    using P ty by auto
qed

lemma real_cell_write:
  fixes c :: "MsReal_C ptr" and y :: MsReal_C
  assumes rep: "solver_rep s p cs" and dj: "ptr_span c ∩ sfp s p = {}"
  defines "t ≡ heap_MsReal_C_update (λh. h(c := y)) s"
  shows "solver_rep t p cs ∧ sfp t p = sfp s p ∧ sstep s p (ptr_span c) t ∧ heap_typing t = heap_typing s"
proof -
  have fr: "lframe (ptr_span c) s t" unfolding t_def by (rule lframe_heap_MsReal_C_upd0) (simp add: fun_upd_apply)
  have r: "solver_rep t p cs ∧ sfp t p = sfp s p" by (rule solver_rep_frame[OF rep fr dj])
  have "sstep s p (ptr_span c) t" by (rule sstepI[OF fr, where B="{}"]) (use r in ‹auto simp: sfresh_def›)
  then show ?thesis using r by (simp add: t_def)
qed

section ‹3.2.2 ‹solver_random››

definition rnd_post :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ MsReal_C ptr ⇒ (unit, 8 word) exception_or_result ⇒
                        lifted_globals ⇒ bool" where
  "rnd_post s p cs c r t ≡ sstep s p (ptr_span c) t ∧ (∀x∈ptr_span c. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃sd. solver_rep t p (cs⦇cfg := (cfg cs)⦇random_seed := sd⦈⦈))) ∨
      (r = Result 0 ∧ Dead t p ∧ (∃c. solver_rep t p c)))"

lemma solver_random'_spec:
  assumes rep: "solver_rep s p cs" and v: "IS_VALID(MsReal_C) s c" and l: "xloc s p (ptr_span c)"
  shows "solver_random' p c ∙ s ⦃rnd_post s p cs c⦄"
proof -
  have dj: "ptr_span c ∩ sfp s p = {}" using l by (auto simp: xloc_def)
  have F0: "solver_fail' p ∙ t ⦃rnd_post s p cs c⦄"
    if "solver_rep t p cs'" "sstep s p (ptr_span c) t" "heap_typing t = heap_typing s" for t cs'
    by (rule runs_to_weaken[OF fail_xloc[OF that(1,2) _ l]]) (use that(3) in ‹auto simp: rnd_post_def›)
  let ?s1 = "λy. heap_MsSolver_C_map p (λ_. random_seed_C_update (λ_. y) (heap_MsSolver_C s p)) s"
  let ?c1 = "λy. cs⦇cfg := (cfg cs)⦇random_seed := MsReal_C.bits_C y⦈⦈"
  have S1: "solver_rep (?s1 y) p (?c1 y) ∧ sstep s p (ptr_span c) (?s1 y) ∧ heap_typing (?s1 y) = heap_typing s" for y
    using solver_rep_random_seed_write[OF rep, of y "ptr_span c"] by simp
  have S1': "sstep s p {} (?s1 y)" for y using solver_rep_random_seed_write[OF rep, of y "{}"] by simp
  have S3: "solver_rep (heap_MsReal_C_update (λh. h(c := z)) (?s1 y)) p (?c1 y) ∧
            sstep s p (ptr_span c) (heap_MsReal_C_update (λh. h(c := z)) (?s1 y)) ∧
            heap_typing (heap_MsReal_C_update (λh. h(c := z)) (?s1 y)) = heap_typing s" for y z
  proof -
    have d1: "ptr_span c ∩ sfp (?s1 y) p = {}"
      using xloc_step[OF S1'[of y] l] S1[of y] by (auto simp: xloc_def)
    note w = real_cell_write[OF S1[of y, THEN conjunct1] d1, of z]
    show ?thesis using w S1[of y] sstep_trans[OF S1'[of y]] by auto
  qed
  have F00: "solver_fail' p ∙ s ⦃rnd_post s p cs c⦄" by (rule F0[OF rep sstep_refl refl])
  have F1: "solver_fail' p ∙ (?s1 y) ⦃rnd_post s p cs c⦄" for y using S1[of y] by (blast intro: F0)
  have F3: "solver_fail' p ∙ (heap_MsReal_C_update (λh. h(c := z)) (?s1 y)) ⦃rnd_post s p cs c⦄" for y z
    using S3[of z y] by (blast intro: F0)
  have R3: "rnd_post s p cs c (Result 1) (heap_MsReal_C_update (λh. h(c := z)) (?s1 y))" for y z
    using S3[of z y] by (auto simp: rnd_post_def)
  show ?thesis unfolding solver_random'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] v F00 F1 F3 R3 by (simp_all add: heap_MsSolver_C.read_write_same)
qed

section ‹Address-taken ‹MsReal› and ‹MsIntSlot› locals›

lemma real_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsReal_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsReal_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsReal_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsReal_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_MsReal_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_MsReal_C.stack_ptr_acquire_def)
qed

lemma real_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsReal_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsReal_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsReal_C_update (λh. h(p := ZERO(MsReal_C))) u"
  have f1: "lframe (ptr_span p) u ?u'"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsReal_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsReal_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsReal_C)"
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
  have e2: "heap_MsReal_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsReal_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma real_stack_wrapY:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsReal_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsReal_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                xloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsReal_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsReal_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsReal_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           sstep s p Y (heap_MsReal_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsReal_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsReal_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using real_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsReal_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "xloc ?s1 p (ptr_span ptr)" unfolding xloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_MsReal_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule real_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    then show "sstep s p Y ?t3 ∧ R r ?t3" using Rst[OF _ djt lr] P by blast
  qed
qed


lemma slot_val_span:
  "ptr_span (PTR_COERCE(32 signed word → 32 word) (PTR(32 signed word) &(p→[''value_C'']))) = ptr_span (p :: MsIntSlot_C ptr)"
  by (simp add: field_lvalue_def)

lemma slot_map_lframe: "lframe (ptr_span p) s (heap_MsIntSlot_C_map p f s)"
  unfolding heap_MsIntSlot_C_map_def slot_val_span[symmetric]
  by (rule lframe_heap_w32_upd0) simp

lemma slot_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsIntSlot_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsIntSlot_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsIntSlot_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsIntSlot_C_map p (λ_. vs ! 0) (s⦇heap_typing := d⦈))"
    by (rule slot_map_lframe)
  ultimately have "lframe (ptr_span p) s (heap_MsIntSlot_C_map p (λ_. vs ! 0) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_MsIntSlot_C.stack_ptr_acquire_def)
qed

lemma slot_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsIntSlot_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsIntSlot_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsIntSlot_C_map p (λ_. ZERO(MsIntSlot_C)) u"
  have f1: "lframe (ptr_span p) u ?u'"
    by (rule slot_map_lframe)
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsIntSlot_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsIntSlot_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsIntSlot_C)"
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
  have e2: "heap_MsIntSlot_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsIntSlot_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma slot_stack_wrapY:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsIntSlot_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsIntSlot_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                xloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsIntSlot_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsIntSlot_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsIntSlot_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t.
           sstep s p Y (heap_MsIntSlot_C.stack_ptr_release 1 ptr t) ∧ R r (heap_MsIntSlot_C.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_MsIntSlot_C.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using slot_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(MsIntSlot_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "xloc ?s1 p (ptr_span ptr)" unfolding xloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_MsIntSlot_C.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule slot_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    then show "sstep s p Y ?t3 ∧ R r ?t3" using Rst[OF _ djt lr] P by blast
  qed
qed



section ‹3.2.15 ‹ms_solver_pick_branch_lit››

lemma slot_val_valid:
  "IS_VALID(MsIntSlot_C) s q ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (PTR(32 signed word) &(q→[''value_C''])))"
  by (simp, rule core.ptr_valid_addressable_field_field_lvalue, assumption, simp add: addressable_field_exec)

abbreviation nxp :: "MsIntSlot_C ptr ⇒ 32 signed word ptr" where
  "nxp nx ≡ PTR(32 signed word) &(nx→[''value_C''])"

abbreviation nxv :: "lifted_globals ⇒ MsIntSlot_C ptr ⇒ int" where
  "nxv u nx ≡ sint (MsIntSlot_C.value_C (heap_MsIntSlot_C u nx))"

abbreviation ivcell :: "lifted_globals ⇒ MsSolver_C ptr ⇒ ivf ⇒ int ⇒ 32 word ptr" where
  "ivcell u p f k ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p f)) +⇩p k)"

lemma sstep_trans_xloc:
  assumes 1: "sstep s p X t" and 2: "sstep t p Y u" and sub: "Y ⊆ X" and loc: "xloc t p X"
  shows "sstep s p X u"
proof -
  obtain B1 where b1: "sfresh s (sfp s p) B1" "lframe (sfp s p ∪ B1 ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B1"
    using 1 by (auto simp: sstep_def)
  obtain B2 where b2: "sfresh t (sfp t p) B2" "lframe (sfp t p ∪ B2 ∪ Y) t u" "sfp u p ⊆ sfp t p ∪ B2"
    using 2 by (auto simp: sstep_def)
  have dX: "X ∩ B2 = {}" using b2(1) loc by (auto simp: sfresh_def xloc_def)
  have fr: "lframe (sfp s p ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) sub in blast)
  have sf: "sfresh s (sfp s p) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sfp s p ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sfp s p ∪ B1 ∪ X")
      case True
      moreover have "x ∉ X ∨ x ∈ B1" using x dX by blast
      ultimately show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sfp t p" using False b1(3) by blast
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
  show ?thesis unfolding sstep_def using fr sf b2(3) b1(3) by blast
qed

lemma sstep_xloc_typing:
  assumes st: "sstep t p {} u" and l: "xloc t p X"
  shows "∀x∈X. heap_typing u x = heap_typing t x"
proof -
  obtain B where b: "sfresh t (sfp t p) B" "lframe (sfp t p ∪ B ∪ {}) t u" using st by (auto simp: sstep_def)
  have "X ∩ (sfp t p ∪ B) = {}" using b(1) l by (auto simp: sfresh_def xloc_def)
  then show ?thesis using lframe_typing_out[OF b(2)] by blast
qed

lemma heap_percolate_down'_ty: "heap_percolate_down' h i ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding heap_percolate_down'_def
  apply runs_to_vcg
  apply (rule runs_to_partial_whileLoop_exn[where I="λ_ u. heap_typing u = heap_typing s"])
     apply (all ‹clarsimp?›)
     apply (all ‹(runs_to_vcg)?›)
     apply (simp_all)?
  done

lemma ms_heap_remove_min'_ty: "ms_heap_remove_min' h out ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_heap_remove_min'_def
  supply runs_to_partial_weaken[OF heap_percolate_down'_ty, runs_to_vcg]
  apply runs_to_vcg
  apply (simp_all add: heap_MsHeap_C_map_def)?
  done

lemma ms_heap_get'_ty: "ms_heap_get' h i out ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_heap_get'_def ms_vec_get'_def
  apply runs_to_vcg
  apply (simp_all)?
  done

lemma nxv_heap: "nxv u nx = sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (nxp nx)))"
  by (simp add: heap_MsIntSlot_C_def)

definition pk_test where
  "pk_test p nx ≡ do {
     ret ← gets (λs. MsIntSlot_C.value_C (heap_MsIntSlot_C s nx) = - 1);
     x ← guard (λs. ¬ ret ⟶ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))));
     ret ← gets (λs. ret ∨ heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) ≠ 2);
     condition (λs. ¬ (¬ ret ∨ False))
       (return (if ret then (1::int) else 0))
       (do {
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))));
          gets (λs. if heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) = 0
                    then (1::int) else 0)
        })
   }"

definition pk_rnd2 where
  "pk_rnd2 p nx rq r ≡ do {
     when (r = 0) (throw 0);
     x ← gets (λs. MsIntVec_C.size_C (heap_C (order_heap_C (heap_MsSolver_C s p))));
     f ← liftE (ms_real_from_size' x);
     a ← gets (λs. heap_MsReal_C s rq);
     m ← liftE (ms_real_mul' a f);
     idx ← liftE (ms_real_to_size' m);
     ret ← liftE (condition (λs. MsRealSize_C.ok_C idx = 0) (return (1::int))
             (do { b ← ms_heap_get' (shp p) (MsRealSize_C.value_C idx) (nxp nx); return (if b = 0 then (1::int) else 0) }));
     unless (ret = 0) (liftE (solver_fail' p) >>= throw);
     liftE (do {
       guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))));
       ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) = 2);
       x ← guard (λs. ret ⟶ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))));
       ret ← gets (λs. ret ∧ heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) ≠ 0);
       unless (¬ ret ∨ False) (modify (λs. heap_MsSolver_C_map p (λ_. rnd_decisions_C_update (λa. a + 1) (heap_MsSolver_C s p)) s))
     })
   }"

definition pk_rnd where
  "pk_rnd p nx rq ≡ do { r ← liftE (solver_random' p rq); pk_rnd2 p nx rq r }"

definition pk_pre where
  "pk_pre p nx ≡ do {
     ret ← gets (λs. MsIntSlot_C.value_C (heap_MsIntSlot_C s nx) = - 1);
     ret ← liftE (do { guard (λs. ¬ ret ⟶ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx))))); gets (λs. if ret ∨ heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) ≠ 2 then (1::int) else 0) });
     liftE (condition (λs. ret ≠ 0) (return ret)
       (do { guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx))))); gets (λs. if heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) = 0 then (1::int) else 0) }))
   }"

definition pk_loop where
  "pk_loop p nx ≡ λret. do {
     condition (λs. MsIntVec_C.size_C (heap_C (order_heap_C (heap_MsSolver_C s p))) = 0)
       (do { modify (heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C (- 1))); throw (Inr ()) })
       skip;
     b ← liftE (ms_heap_remove_min' (shp p) (nxp nx));
     when (b = 0) (do { ret ← liftE (solver_fail' p); throw (Inl ret) });
     liftE (pk_test p nx)
   }"

definition pk_fin where
  "pk_fin p out nx rq ≡ do {
     condition (λs. MsIntSlot_C.value_C (heap_MsIntSlot_C s nx) = - 1)
       (do { guard (λs. IS_VALID(MsLit_C) s out); modify (heap_MsLit_C_update (λh. h(out := MsLit_C 0xFFFFFFFE))); throw 1 })
       skip;
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (polarity_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))));
     sign ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (polarity_C (heap_MsSolver_C s p)) +⇩p sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)))) ≠ 0);
     sign ← condition (λs. rnd_pol_C (heap_MsSolver_C s p) ≠ 0)
       (do { r ← liftE (solver_random' p rq); when (r = 0) (throw 0);
             liftE (do { a ← gets (λs. heap_MsReal_C s rq); c ← ms_real_lt' a (MsReal_C 0x3FE0000000000000); return (if uint c ≠ 0 then 1 else 0) }) })
       (return (if sign then 1 else 0));
     var ← gets (λs. sint (MsIntSlot_C.value_C (heap_MsIntSlot_C s nx)));
     r ← liftE (ms_mk_lit' var sign out);
     when (r = 0) (liftE (solver_fail' p) >>= throw);
     throw 1
   }"

definition pk_try where
  "pk_try p nx r ≡ try (do { r ← whileLoop (λret s. ret ≠ 0) (pk_loop p nx) r; skip })"

definition pk_tail where
  "pk_tail p out nx rq ≡ do {
     r ← pk_pre p nx;
     pk_try p nx r;
     pk_fin p out nx rq
   }"

definition pk_main where
  "pk_main p out nx rq ret ≡ do { when ret (pk_rnd p nx rq); pk_tail p out nx rq }"

definition pk_body2 where
  "pk_body2 p out nx rq r ≡ do {
     condition (λs. r = 0) (return 0)
       (do { a ← gets (λs. heap_MsReal_C s rq); b ← gets (λs. random_var_freq_C (heap_MsSolver_C s p));
             c ← ms_real_lt' a b;
             ret ← gets (λs. c ≠ 0 ∧ MsIntVec_C.size_C (heap_C (order_heap_C (heap_MsSolver_C s p))) ≠ 0);
             finally (pk_main p out nx rq ret) })
   }"

definition pk_body where
  "pk_body p out nx rq ≡ do { r ← solver_random' p rq; pk_body2 p out nx rq r }"

definition pk_inner where
  "pk_inner p out nx ≡ heap_MsReal_C.assume_with_fresh_stack_ptr 1 (λt. UNIV) (λrq. pk_body p out nx rq)"

definition pk_cells where
  "pk_cells p out ≡ heap_MsIntSlot_C.assume_with_fresh_stack_ptr 1 (λt. UNIV) (λnx. do {
          modify (heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C (- 1)));
          pk_inner p out nx })"

lemma pk_fold: "ms_solver_pick_branch_lit' p out = do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     condition (λs. failed_C (heap_MsSolver_C s p) ≠ 0) (return 0) (pk_cells p out)
   }"
  unfolding ms_solver_pick_branch_lit'_def pk_cells_def pk_inner_def pk_body_def pk_body2_def pk_main_def pk_tail_def pk_try_def pk_fin_def pk_loop_def pk_pre_def pk_rnd_def pk_rnd2_def pk_test_def
  by (simp only: bind_assoc)


lemma nxp_span: "ptr_span (nxp nx) = ptr_span nx"
  by (simp add: field_lvalue_def)

lemma lframe_nxv: "lframe A u t ⟹ ptr_span nx ∩ A = {} ⟹ nxv t nx = nxv u nx"
  unfolding nxv_heap lframe_def heaps_agree_def using slot_val_span[of nx] by auto

lemma lframe_lit: "lframe A u t ⟹ ptr_span out ∩ A = {} ⟹ heap_MsLit_C t out = heap_MsLit_C u out"
  unfolding heap_MsLit_C_def lframe_def heaps_agree_def by (auto simp: field_lvalue_def)

lemma sstep_lframe_xloc:
  assumes "sstep u p Y t" "xloc u p X"
  shows "∃A. lframe A u t ∧ X ∩ A ⊆ Y"
proof -
  obtain B where b: "sfresh u (sfp u p) B" "lframe (sfp u p ∪ B ∪ Y) u t" using assms(1) by (auto simp: sstep_def)
  have "X ∩ (sfp u p ∪ B) = {}" using b(1) assms(2) by (auto simp: sfresh_def xloc_def)
  then show ?thesis using b(2) by blast
qed

lemma solver_heap_size:
  "solver_rep s p cs ⟹ unat (MsIntVec_C.size_C (heap_C (order_heap_C (heap_MsSolver_C s p)))) = length (hp cs)"
  using solver_rep_heap[of s p cs] int.rep_len[of s "hh (shp p)" "wl (hp cs)"] by (auto simp: heap_rep_pair hraw_def)

lemma nxv_map: "nxv (heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C v) u) nx = sint v"
  by (simp add: heap_MsIntSlot_C_map_def heap_MsIntSlot_C_def)

lemma w32_sint_eq: "((w::32 word) = 2) ⟷ sint w = 2" "((w::32 word) = 0) ⟷ sint w = 0"
  using word_sint.Rep_inject[of w 2] word_sint.Rep_inject[of w 0] by simp_all

locale pkc =
  fixes s2 :: lifted_globals and p :: "MsSolver_C ptr" and cs :: cst
    and nx :: "MsIntSlot_C ptr" and rq :: "MsReal_C ptr" and out :: "MsLit_C ptr"
  assumes xl: "xloc s2 p (ptr_span rq ∪ ptr_span nx ∪ ptr_span out)"
    and rvn: "root_ptr_valid (heap_typing s2) nx" and rvr: "root_ptr_valid (heap_typing s2) rq"
    and rvo: "root_ptr_valid (heap_typing s2) out"
    and dj1: "ptr_span rq ∩ ptr_span nx = {}" and dj2: "ptr_span out ∩ (ptr_span rq ∪ ptr_span nx) = {}"
    and nf: "¬ failed cs"
    and ln: "length (hix cs) = nv cs" "nv cs ≤ length (act cs)" "length (dec cs) = nv cs" "length (pol cs) = nv cs"
    and nvb: "nv cs < 2^30"
begin

abbreviation Z where "Z ≡ ptr_span rq ∪ ptr_span nx ∪ ptr_span out"

definition rej :: "nat ⇒ bool" where "rej k ≡ ass cs ! k ≠ 2 ∨ dec cs ! k = 0"

definition okH :: "lifted_globals ⇒ int list ⇒ int list ⇒ 64 word ⇒ 64 word ⇒ bool" where
  "okH u H IX rd sd ≡ solver_rep u p (pick cs H IX rd sd) ∧ heap_keys_ok H IX ∧ length IX = length (hix cs) ∧
     set H ⊆ set (hp cs) ∧ (∀k. int k ∈ set (hp cs) - set H ⟶ rej k ∨ int k = nxv u nx) ∧
     (nxv u nx = -1 ∨ (0 ≤ nxv u nx ∧ nxv u nx < int (nv cs)))"

definition frm :: "lifted_globals ⇒ bool" where
  "frm u ≡ sstep s2 p Z u ∧ (∀x∈Z. heap_typing u x = heap_typing s2 x)"

lemma frm_xloc: "frm u ⟹ xloc u p Z"
  unfolding frm_def by (rule xloc_step[OF _ xl]) auto

lemma frm_valid:
  assumes "frm u"
  shows "IS_VALID(MsIntSlot_C) u nx" "IS_VALID(MsReal_C) u rq" "IS_VALID(MsLit_C) u out"
    "root_ptr_valid (heap_typing u) nx" "root_ptr_valid (heap_typing u) rq" "root_ptr_valid (heap_typing u) out"
proof -
  have ty: "∀x∈Z. heap_typing u x = heap_typing s2 x" using assms by (simp add: frm_def)
  show r1: "root_ptr_valid (heap_typing u) nx" by (rule root_ptr_valid_cong[OF rvn]) (use ty in auto)
  show r2: "root_ptr_valid (heap_typing u) rq" by (rule root_ptr_valid_cong[OF rvr]) (use ty in auto)
  show r3: "root_ptr_valid (heap_typing u) out" by (rule root_ptr_valid_cong[OF rvo]) (use ty in auto)
  show "IS_VALID(MsIntSlot_C) u nx" "IS_VALID(MsReal_C) u rq" "IS_VALID(MsLit_C) u out"
    using core.root_ptr_valid_ptr_valid[OF r1] core.root_ptr_valid_ptr_valid[OF r2] core.root_ptr_valid_ptr_valid[OF r3]
    by simp_all
qed

lemma frm_step:
  assumes f: "frm u" and st: "sstep u p Y t" and Y: "Y ⊆ Z" and ty: "∀x∈Z. heap_typing t x = heap_typing u x"
  shows "frm t"
  using sstep_trans_xloc[OF _ st Y frm_xloc[OF f]] f ty by (auto simp: frm_def)

lemma frm_step0:
  assumes f: "frm u" and st: "sstep u p {} t"
  shows "frm t"
  by (rule frm_step[OF f st]) (use sstep_xloc_typing[OF st frm_xloc[OF f]] in auto)

lemma read_ad:
  assumes r: "solver_rep u p (pick cs H IX rd sd)" and k: "0 ≤ k" "k < int (nv cs)"
  shows "IS_VALID(32 word) u (ivcell u p IAssigns k) ∧ (heap_w32 u (ivcell u p IAssigns k) = 2 ⟷ ass cs ! nat k = 2)"
        "IS_VALID(32 word) u (ivcell u p IDecision k) ∧ (heap_w32 u (ivcell u p IDecision k) = 0 ⟷ dec cs ! nat k = 0)"
        "IS_VALID(32 word) u (ivcell u p IPolarity k) ∧ (heap_w32 u (ivcell u p IPolarity k) = 0 ⟷ pol cs ! nat k = 0)"
proof -
  have nvp: "nv (pick cs H IX rd sd) = nv cs" by (simp add: pick_def)
  have la: "nat k < length (iget IAssigns (pick cs H IX rd sd))" using k solver_rep_nv[OF r] nvp by simp
  have ld: "nat k < length (iget IDecision (pick cs H IX rd sd))" using k ln by (simp add: pick_def)
  have lp: "nat k < length (iget IPolarity (pick cs H IX rd sd))" using k ln by (simp add: pick_def)
  note a = solver_ivec_read[OF r k(1) la] and d = solver_ivec_read[OF r k(1) ld] and q = solver_ivec_read[OF r k(1) lp]
  show "IS_VALID(32 word) u (ivcell u p IAssigns k) ∧ (heap_w32 u (ivcell u p IAssigns k) = 2 ⟷ ass cs ! nat k = 2)"
    apply (subst w32_sint_eq) using a[THEN conjunct1] a[THEN conjunct2, THEN conjunct2] by (simp add: pick_def)
  show "IS_VALID(32 word) u (ivcell u p IDecision k) ∧ (heap_w32 u (ivcell u p IDecision k) = 0 ⟷ dec cs ! nat k = 0)"
    apply (subst w32_sint_eq) using d[THEN conjunct1] d[THEN conjunct2, THEN conjunct2] by (simp add: pick_def)
  show "IS_VALID(32 word) u (ivcell u p IPolarity k) ∧ (heap_w32 u (ivcell u p IPolarity k) = 0 ⟷ pol cs ! nat k = 0)"
    apply (subst w32_sint_eq) using q[THEN conjunct1] q[THEN conjunct2, THEN conjunct2] by (simp add: pick_def)
qed

lemma test_spec:
  assumes ok: "okH u H IX rd sd"
  shows "pk_test p nx ∙ u ⦃λr t. t = u ∧ r = Result (if nxv u nx = -1 ∨ rej (nat (nxv u nx)) then 1 else 0)⦄"
proof -
  have r: "solver_rep u p (pick cs H IX rd sd)" using ok by (simp add: okH_def)
  show ?thesis
  proof (cases "nxv u nx = -1")
    case True
    then show ?thesis unfolding pk_test_def by runs_to_vcg simp_all
  next
    case False
    then have k: "0 ≤ nxv u nx" "nxv u nx < int (nv cs)" using ok by (auto simp: okH_def)
    note R = read_ad[OF r k]
    show ?thesis unfolding pk_test_def
      apply runs_to_vcg
      using R False by (auto simp: rej_def)
  qed
qed


lemma pre_spec:
  assumes ok: "okH u H IX rd sd"
  shows "pk_pre p nx ∙ u ⦃λr t. t = u ∧ r = Result (if nxv u nx = -1 ∨ rej (nat (nxv u nx)) then 1 else 0)⦄"
proof -
  have r: "solver_rep u p (pick cs H IX rd sd)" using ok by (simp add: okH_def)
  show ?thesis
  proof (cases "nxv u nx = -1")
    case True
    then show ?thesis unfolding pk_pre_def by runs_to_vcg simp_all
  next
    case False
    then have k: "0 ≤ nxv u nx" "nxv u nx < int (nv cs)" using ok by (auto simp: okH_def)
    note R = read_ad[OF r k]
    show ?thesis unfolding pk_pre_def
      apply runs_to_vcg
      using R False by (auto simp: rej_def)
  qed
qed

definition hsz :: "lifted_globals ⇒ nat" where
  "hsz u ≡ unat (MsIntVec_C.size_C (heap_C (order_heap_C (heap_MsSolver_C u p))))"

definition lI :: "int ⇒ lifted_globals ⇒ bool" where
  "lI r u ≡ frm u ∧ (∃H IX rd sd. okH u H IX rd sd) ∧ (r ≠ 0 ⟷ nxv u nx = -1 ∨ rej (nat (nxv u nx)))"

definition brk :: "lifted_globals ⇒ bool" where
  "brk u ≡ frm u ∧ nxv u nx = -1 ∧ (∃IX rd sd. okH u [] IX rd sd)"

lemma frm_cell:
  assumes f: "frm u" and st: "sstep u p Y t" and Y: "Y ⊆ Z" and ty: "∀x∈Y. heap_typing t x = heap_typing u x"
  shows "frm t"
proof -
  obtain A where A: "lframe A u t" "Z ∩ A ⊆ Y" using sstep_lframe_xloc[OF st frm_xloc[OF f]] by blast
  have "∀x∈Z. heap_typing t x = heap_typing u x" using ty lframe_typing_out[OF A(1)] A(2) by blast
  then show ?thesis by (rule frm_step[OF f st Y])
qed

lemma nx_keep:
  assumes f: "frm u" and st: "sstep u p Y t" and d: "ptr_span nx ∩ Y = {}"
  shows "nxv t nx = nxv u nx"
proof -
  obtain A where A: "lframe A u t" "Z ∩ A ⊆ Y" using sstep_lframe_xloc[OF st frm_xloc[OF f]] by blast
  show ?thesis by (rule lframe_nxv[OF A(1)]) (use A(2) d in blast)
qed

lemma slot_write:
  assumes f: "frm u" and r: "solver_rep u p c"
  shows "solver_rep (heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C v) u) p c ∧ frm (heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C v) u) ∧
         nxv (heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C v) u) nx = sint v"
proof -
  let ?t = "heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C v) u"
  have fr: "lframe (ptr_span nx) u ?t" by (rule slot_map_lframe)
  have dj: "ptr_span nx ∩ sfp u p = {}" using frm_xloc[OF f] by (auto simp: xloc_def)
  have rt: "solver_rep ?t p c ∧ sfp ?t p = sfp u p" by (rule solver_rep_frame[OF r fr dj])
  have st: "sstep u p (ptr_span nx) ?t" by (rule sstepI[OF fr, where B="{}"]) (use rt in ‹auto simp: sfresh_def›)
  have "frm ?t" by (rule frm_step[OF f st]) (auto simp: heap_MsIntSlot_C_map_def)
  moreover have "nxv ?t nx = sint v" by (simp add: heap_MsIntSlot_C_map_def heap_MsIntSlot_C_def)
  ultimately show ?thesis using rt by simp
qed

lemma keys_range: "okH u H IX rd sd ⟹ k ∈ set H ⟹ 0 ≤ k ∧ k < int (nv cs)"
proof -
  assume ok: "okH u H IX rd sd" and k: "k ∈ set H"
  have "heap_keys_ok H IX" "length IX = nv cs" using ok ln by (auto simp: okH_def)
  then show ?thesis using heap_keys_ok_contains[of H IX k] k by auto
qed

lemma loop_spec:
  assumes inv: "lI r u" and c: "r ≠ 0"
  shows "pk_loop p nx r ∙ u ⦃λres t. (∀b. res = Result b ⟶ lI b t ∧ hsz t < hsz u) ∧
            (∀e. res = Exn e ⟶ (e = Inr () ∧ brk t) ∨ (∃e'. e = Inl e' ∧ e' = 0 ∧ frm t ∧ Dead t p))⦄"
proof -
  obtain H IX rd sd where ok: "okH u H IX rd sd" and f: "frm u" and cc: "nxv u nx = -1 ∨ rej (nat (nxv u nx))"
    using inv c by (auto simp: lI_def)
  let ?c = "pick cs H IX rd sd"
  have r: "solver_rep u p ?c" using ok by (simp add: okH_def)
  have hs: "hsz u = length H" using solver_heap_size[OF r] by (simp add: hsz_def pick_def)
  have hs0: "(MsIntVec_C.size_C (heap_C (order_heap_C (heap_MsSolver_C u p))) = 0) ⟷ H = []"
    using hs unfolding hsz_def by (metis length_0_conv unat_eq_zero)
  have remk: "∀k. int k ∈ set (hp cs) - set H ⟶ rej k"
  proof (intro allI impI)
    fix k assume k: "int k ∈ set (hp cs) - set H"
    then have "rej k ∨ int k = nxv u nx" using ok by (auto simp: okH_def)
    then show "rej k"
    proof
      assume e: "int k = nxv u nx"
      then have "rej (nat (nxv u nx))" using cc by auto
      then show ?thesis using e by (metis nat_int)
    qed
  qed
  show ?thesis
  proof (cases "H = []")
    case True
    let ?t = "heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C (- 1)) u"
    have w: "solver_rep ?t p ?c ∧ frm ?t ∧ nxv ?t nx = -1" using slot_write[OF f r, of "-1"] by simp
    have b: "brk ?t" unfolding brk_def okH_def using w ok True remk by (auto simp: okH_def)
    show ?thesis unfolding pk_loop_def
      apply runs_to_vcg
      using hs0 True b by simp_all
  next
    case False
    have na: "nv ?c ≤ length (act ?c)" "length (hix ?c) ≤ nv ?c" using ln ok by (simp_all add: pick_def okH_def)
    have ov: "hp ?c ≠ [] ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (nxp nx)) ∧ ptr_span (nxp nx) ∩ sfp u p = {}"
    proof -
      have "ptr_span (nxp nx) ∩ sfp u p = {}" using frm_xloc[OF f] unfolding nxp_span by (auto simp: xloc_def)
      then show "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (nxp nx)) ∧ ptr_span (nxp nx) ∩ sfp u p = {}"
        using slot_val_valid[OF frm_valid(1)[OF f]] by simp
    qed
    note RM = runs_to_partial_runs_to_fuse[OF ms_heap_remove_min'_ty ms_heap_remove_min'_solver[OF r na ov]]
    have hpc: "hp ?c = H" by (simp add: pick_def)
    have RM2: "ms_heap_remove_min' (shp p) (nxp nx) ∙ u ⦃λr t. r = Result 1 ∧ frm t ∧
                 (∃HS IX'. okH t HS IX' rd sd ∧ hsz t < hsz u)⦄"
    proof (rule runs_to_weaken[OF RM])
      fix res t
      assume P: "heap_typing t = heap_typing u ∧
        (if hp ?c = [] then res = Result 0 ∧ t = u
         else res = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (nxp nx))) = hp ?c ! 0 ∧
              (∃HS IX. solver_rep t p (?c⦇hp := HS, hix := IX⦈) ∧ mset HS = mset (hp ?c) - {#hp ?c ! 0#} ∧
                       length IX = length (hix ?c)) ∧ sstep u p (ptr_span (nxp nx)) t)"
      then obtain HS IX' where ty: "heap_typing t = heap_typing u" and rs: "res = Result 1"
          and nv1: "nxv t nx = H ! 0" and rt: "solver_rep t p (?c⦇hp := HS, hix := IX'⦈)"
          and ms: "mset HS = mset H - {#H ! 0#}" and li: "length IX' = length (hix ?c)"
          and st: "sstep u p (ptr_span (nxp nx)) t"
        using False hpc by (auto simp: nxv_heap)
      have ft: "frm t" by (rule frm_step[OF f st[unfolded nxp_span]]) (use ty in auto)
      have eq: "?c⦇hp := HS, hix := IX'⦈ = pick cs HS IX' rd sd" by (simp add: pick_def)
      have h0: "H ! 0 ∈ set H" using False by simp
      have sub: "set HS ⊆ set H" using arg_cong[OF ms, of set_mset] by (auto dest: in_diffD)
      have rem: "k ∈ set H ⟹ k ∉ set HS ⟹ k = H ! 0" for k
        using arg_cong[OF ms, of "λM. count M k"] count_mset_0_iff[of HS k] count_mset_0_iff[of H k]
        by (auto split: if_splits)
      have lHS: "length HS < length H" using arg_cong[OF ms, of size] h0 False by (simp add: size_Diff_submset)
      have okt: "okH t HS IX' rd sd"
        unfolding okH_def
      proof (intro conjI allI impI)
        show "solver_rep t p (pick cs HS IX' rd sd)" using rt eq by simp
        show "heap_keys_ok HS IX'" using solver_keys_ok[OF rt] by simp
        show "length IX' = length (hix cs)" using li ok by (simp add: pick_def okH_def)
        show "set HS ⊆ set (hp cs)" using sub ok by (auto simp: okH_def)
        fix k assume k: "int k ∈ set (hp cs) - set HS"
        show "rej k ∨ int k = nxv t nx"
        proof (cases "int k ∈ set H")
          case True then show ?thesis using rem[of "int k"] k nv1 by auto
        next
          case False then show ?thesis using remk k by auto
        qed
      next
        show "nxv t nx = - 1 ∨ 0 ≤ nxv t nx ∧ nxv t nx < int (nv cs)" using keys_range[OF ok h0] nv1 by simp
      qed
      have "hsz t = length HS" using solver_heap_size[OF rt] by (simp add: hsz_def)
      then show "res = Result 1 ∧ frm t ∧ (∃HS IX'. okH t HS IX' rd sd ∧ hsz t < hsz u)"
        using rs ft okt lHS hs by auto
    qed
    show ?thesis unfolding pk_loop_def
      supply runs_to_weaken[OF RM2, runs_to_vcg]
      apply runs_to_vcg
      using hs0 False apply simp_all
      subgoal for t HS IX'
        apply (rule runs_to_weaken[OF test_spec, of t HS IX' rd sd])
         apply simp
        by (auto simp: lI_def)
      done
  qed
qed


definition aft :: "lifted_globals ⇒ bool" where
  "aft u ≡ frm u ∧ (∃H IX rd sd. okH u H IX rd sd ∧ (nxv u nx = -1 ⟶ H = []) ∧
                                  (nxv u nx ≠ -1 ⟶ ¬ rej (nat (nxv u nx))))"

lemma try_loop_spec:
  assumes i0: "lI r0 u"
  shows "pk_try p nx r0 ∙ u ⦃λres t. (res = Result () ∧ aft t) ∨ (res = Exn 0 ∧ frm t ∧ Dead t p)⦄"
  unfolding pk_try_def
  apply runs_to_vcg
  apply (rule runs_to_whileLoop_exn'[where
           I="λr t. (∀a. r = Result a ⟶ lI a t) ∧
                    (∀e. r = Exn e ⟶ (e = Inr () ∧ brk t) ∨ (∃e'. e = Inl e' ∧ e' = 0 ∧ frm t ∧ Dead t p))" and
           R="measure (λ(a, t). hsz t)"])
  subgoal by (rule runs_to_weaken[OF loop_spec]) auto
  subgoal by runs_to_vcg (auto simp: lI_def aft_def unnest_exn_def)
  subgoal by runs_to_vcg (auto simp: brk_def aft_def unnest_exn_def)
  subgoal by simp
  using i0 by simp


lemma fail_frm:
  assumes f: "frm u" and r: "solver_rep u p c"
  shows "solver_fail' p ∙ u ⦃λr t. r = Result 0 ∧ frm t ∧ Dead t p⦄"
  by (rule runs_to_weaken[OF solver_fail'_solver[OF r, of "{}"]]) (use frm_step0[OF f] in blast)

lemma heap_get_nx:
  assumes f: "frm u" and r: "solver_rep u p c"
  shows "ms_heap_get' (shp p) i (nxp nx) ∙ u ⦃λres t.
           if unat i < length (hp c) then res = Result 1 ∧ nxv t nx = hp c ! unat i ∧ solver_rep t p c ∧ frm t
           else res = Result 0 ∧ t = u⦄"
proof -
  have d: "ptr_span (nxp nx) ∩ sfp u p = {}" using frm_xloc[OF f] unfolding nxp_span by (auto simp: xloc_def)
  have hf: "heap_fp u (shp p) ⊆ sfp u p" using cfp_sfp[of u p CHp] by simp
  have ov: "unat i < length (hp c) ⟹ IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (nxp nx)) ∧
              ptr_span (nxp nx) ∩ heap_fp u (shp p) = {}"
    using slot_val_valid[OF frm_valid(1)[OF f]] d hf by auto
  note G = runs_to_partial_runs_to_fuse[OF ms_heap_get'_ty ms_heap_get'_spec[OF solver_rep_heap[OF r] ov]]
  show ?thesis
  proof (rule runs_to_weaken[OF G])
    fix res t
    assume P: "heap_typing t = heap_typing u ∧
      (if unat i < length (hp c)
       then res = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (nxp nx))) = hp c ! unat i ∧
            heap_rep t (shp p) (hp c, hix c) ∧ heap_fp t (shp p) = heap_fp u (shp p) ∧ hfields t (shp p) = hfields u (shp p) ∧
            lframe (ptr_span (nxp nx)) u t
       else res = Result 0 ∧ t = u)"
    show "if unat i < length (hp c) then res = Result 1 ∧ nxv t nx = hp c ! unat i ∧ solver_rep t p c ∧ frm t
          else res = Result 0 ∧ t = u"
    proof (cases "unat i < length (hp c)")
      case True
      then have fr: "lframe (ptr_span (nxp nx)) u t" and ty: "heap_typing t = heap_typing u"
        and v: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (nxp nx))) = hp c ! unat i" and rs: "res = Result 1"
        using P by auto
      have rt: "solver_rep t p c ∧ sfp t p = sfp u p" by (rule solver_rep_frame[OF r fr d])
      have st: "sstep u p (ptr_span (nxp nx)) t" by (rule sstepI[OF fr, where B="{}"]) (use rt in ‹auto simp: sfresh_def›)
      have "frm t" by (rule frm_step[OF f st[unfolded nxp_span]]) (use ty in auto)
      then show ?thesis using True rt v rs by (simp add: nxv_heap)
    next
      case False then show ?thesis using P by simp
    qed
  qed
qed

lemma when_cond: "when c f = condition (λ_. c) f (return ())"
  by (cases c) simp_all

lemma pick_seed: "(pick cs H IX rd sd)⦇cfg := (cfg (pick cs H IX rd sd))⦇random_seed := x⦈⦈ = pick cs H IX rd x"
  by (simp add: pick_def)

lemma rnd_spec:
  assumes f: "frm u" and ok: "okH u H IX rd sd" and sr: "∀k. int k ∈ set (hp cs) - set H ⟶ rej k"
  shows "pk_rnd p nx rq ∙ u ⦃λres t. (res = Result () ∧ frm t ∧
             (∃H' IX' rd' sd'. okH t H' IX' rd' sd' ∧ (∀k. int k ∈ set (hp cs) - set H' ⟶ rej k))) ∨
           (res = Exn 0 ∧ frm t ∧ Dead t p)⦄"
proof -
  let ?c = "pick cs H IX rd sd"
  have r: "solver_rep u p ?c" using ok by (simp add: okH_def)
  have xr: "xloc u p (ptr_span rq)" using frm_xloc[OF f] by (auto simp: xloc_def)
  note RS = solver_random'_spec[OF r frm_valid(2)[OF f] xr]
  have RD0: "frm t ∧ Dead t p" if "rnd_post u p ?c rq (Result 0) t" for t
    using that frm_cell[OF f, of "ptr_span rq" t] by (auto simp: rnd_post_def)
  have RD1: "∃sd'. solver_rep t p (pick cs H IX rd sd') ∧ frm t ∧ nxv t nx = nxv u nx"
    if "rnd_post u p ?c rq (Result b) t" "b ≠ 0" for t b
  proof -
    have st: "sstep u p (ptr_span rq) t" and ty: "∀x∈ptr_span rq. heap_typing t x = heap_typing u x"
      and sd: "∃sd'. solver_rep t p (?c⦇cfg := (cfg ?c)⦇random_seed := sd'⦈⦈)"
      using that by (auto simp: rnd_post_def)
    have "frm t" by (rule frm_cell[OF f st _ ty]) auto
    moreover have "nxv t nx = nxv u nx" by (rule nx_keep[OF f st]) (use dj1 in blast)
    ultimately show ?thesis using sd pick_seed by metis
  qed
  have R2: "pk_rnd2 p nx rq b ∙ t ⦃λres t. (res = Result () ∧ frm t ∧
             (∃H' IX' rd' sd'. okH t H' IX' rd' sd' ∧ (∀k. int k ∈ set (hp cs) - set H' ⟶ rej k))) ∨
           (res = Exn 0 ∧ frm t ∧ Dead t p)⦄" if rp: "rnd_post u p ?c rq (Result b) t" for b t
  proof (cases "b = 0")
    case True
    then show ?thesis unfolding pk_rnd2_def using RD0 rp by runs_to_vcg simp_all
  next
    case False
    obtain sd' where r1: "solver_rep t p (pick cs H IX rd sd')" and f1: "frm t" and n1: "nxv t nx = nxv u nx"
      using RD1[OF rp False] by blast
    show ?thesis unfolding pk_rnd2_def when_cond
      apply runs_to_vcg
      using False apply simp_all
      subgoal by (rule runs_to_weaken[OF fail_frm[OF f1 r1]]) simp
      apply (rule runs_to_weaken[OF heap_get_nx[OF f1 r1]])
      subgoal premises P for i res ta
      proof (cases "unat (MsRealSize_C.value_C i) < length H")
        case F: False
        have "res = Result 0" "ta = t" using P(3) F by (simp_all add: pick_def)
        then show ?thesis
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF fail_frm[OF f1 r1]])
          by simp
      next
        case T: True
        let ?k = "unat (MsRealSize_C.value_C i)"
        have rs: "res = Result 1" and nv2: "nxv ta nx = H ! ?k" and r2: "solver_rep ta p (pick cs H IX rd sd')"
          and f2: "frm ta"
          using P(3) T by (simp_all add: pick_def)
        have hk: "H ! ?k ∈ set H" using T by simp
        note kr = keys_range[OF ok hk, folded nv2]
        note R = read_ad[OF r2 kr[THEN conjunct1] kr[THEN conjunct2]]
        have ok2: "okH ta H IX rd' sd'" if "solver_rep ta p (pick cs H IX rd' sd')" for rd' sd'
          using that ok nv2 kr sr by (simp add: okH_def)
        let ?t3 = "heap_MsSolver_C_map p (λ_. rnd_decisions_C_update (λa. a + 1) (heap_MsSolver_C ta p)) ta"
        have e3: "(pick cs H IX rd sd')⦇ctr := (ctr (pick cs H IX rd sd'))⦇rnd_decisions := rnd_decisions (ctr (pick cs H IX rd sd')) + 1⦈⦈ =
                  pick cs H IX (rd + 1) sd'"
          by (rule cst.equality) (simp_all add: pick_def)
        have w: "solver_rep ?t3 p (pick cs H IX (rd + 1) sd') ∧ sstep ta p {} ?t3"
          using solver_rep_rnd_decisions_write[OF r2, of "λa. a + 1" "{}"] by (simp only: e3)
        have f3: "frm ?t3" by (rule frm_step0[OF f2]) (use w in blast)
        have n3: "nxv ?t3 nx = nxv ta nx" by (rule nx_keep[OF f2]) (use w in auto)
        have ok3: "okH ?t3 H IX (rd + 1) sd'" using w ok2[OF r2] n3 by (simp add: okH_def)
        have Q2: "∃H' IX' rd' sd'. okH ta H' IX' rd' sd' ∧ (∀k. int k ∈ set (hp cs) - set H' ⟶ rej k)"
          using ok2[OF r2] sr by blast
        have Q3: "∃H' IX' rd' sd'. okH ?t3 H' IX' rd' sd' ∧ (∀k. int k ∈ set (hp cs) - set H' ⟶ rej k)"
          using ok3 sr by blast
        show ?thesis
          using rs apply simp
          apply runs_to_vcg
          using R[simplified] f2 f3 Q2 Q3 by blast+
      qed
      done
  qed
  show ?thesis unfolding pk_rnd_def
    supply runs_to_weaken[OF RS, runs_to_vcg]
    apply runs_to_vcg
    subgoal for b t by (rule runs_to_weaken[OF R2]) auto
    done
qed


definition fin :: "8 word ⇒ lifted_globals ⇒ bool" where
  "fin v t ≡ frm t ∧ (∃c. solver_rep t p c) ∧
     ((v = 1 ∧ (∃H IX rd sd. solver_rep t p (pick cs H IX rd sd) ∧
         ((heap_MsLit_C t out = MsLit_C 0xFFFFFFFE ∧ H = [] ∧ pick_heap cs None H IX) ∨
          (∃x sg. lit_of (heap_MsLit_C t out) = mk_lit x sg ∧ x < nv cs ∧ ass cs ! x = 2 ∧ dec cs ! x ≠ 0 ∧
                  pick_heap cs (Some x) H IX)))) ∨
      (v = 0 ∧ Dead t p))"

lemma lit_write:
  assumes f: "frm u" and r: "solver_rep u p c"
  shows "solver_rep (heap_MsLit_C_update (λh. h(out := y)) u) p c ∧ frm (heap_MsLit_C_update (λh. h(out := y)) u)"
proof -
  let ?t = "heap_MsLit_C_update (λh. h(out := y)) u"
  have fr: "lframe (ptr_span out) u ?t"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ out] by auto
  have dj: "ptr_span out ∩ sfp u p = {}" using frm_xloc[OF f] by (auto simp: xloc_def)
  have rt: "solver_rep ?t p c ∧ sfp ?t p = sfp u p" by (rule solver_rep_frame[OF r fr dj])
  have st: "sstep u p (ptr_span out) ?t" by (rule sstepI[OF fr, where B="{}"]) (use rt in ‹auto simp: sfresh_def›)
  have "frm ?t" by (rule frm_step[OF f st]) auto
  then show ?thesis using rt by simp
qed

lemma fin_spec:
  assumes a: "aft u"
  shows "pk_fin p out nx rq ∙ u ⦃λres t. ∃v. res = Exn v ∧ fin v t⦄"
proof -
  obtain H IX rd sd where f: "frm u" and ok: "okH u H IX rd sd" and e1: "nxv u nx = -1 ⟶ H = []"
      and e2: "nxv u nx ≠ -1 ⟶ ¬ rej (nat (nxv u nx))"
    using a by (auto simp: aft_def)
  let ?c = "pick cs H IX rd sd"
  have r: "solver_rep u p ?c" using ok by (simp add: okH_def)
  have pk: "pick_heap cs vo H IX" if "∀k. int k ∈ set (hp cs) - set H ⟶ rej k ∨ vo = Some k" for vo
    using ok that by (auto simp: okH_def pick_heap_def rej_def)
  show ?thesis
  proof (cases "nxv u nx = -1")
    case True
    let ?t = "heap_MsLit_C_update (λh. h(out := MsLit_C 0xFFFFFFFE)) u"
    have w: "solver_rep ?t p ?c ∧ frm ?t" by (rule lit_write[OF f r])
    have pn: "pick_heap cs None H IX" by (rule pk) (use ok True in ‹auto simp: okH_def›)
    have "fin 1 ?t" unfolding fin_def using w pn True e1 by auto
    then show ?thesis unfolding pk_fin_def
      apply runs_to_vcg
      using True frm_valid(3)[OF f] by (simp_all add: nxv_heap[symmetric])
  next
    case False
    then have k: "0 ≤ nxv u nx" "nxv u nx < int (nv cs)" and nr: "¬ rej (nat (nxv u nx))"
      using ok e2 by (auto simp: okH_def)
    note R = read_ad[OF r k]
    have MK: "ms_mk_lit' kv sg out ∙ t ⦃λr t'. r = Result 1 ∧
                t' = heap_MsLit_C_update (λh. h(out := MsLit_C (word_of_int (mk_lit (nat (nxv u nx)) (sg ≠ 0))))) t ∧
                lit_of (heap_MsLit_C t' out) = mk_lit (nat (nxv u nx)) (sg ≠ 0)⦄"
      if kk: "kv = nxv u nx" and sg1: "sg ≤ 1" and ft: "frm t" for kv sg t
    proof -
      have u1: "uint sg ≤ 1" using sg1 by (simp add: word_le_def)
      have rg: "0 ≤ nxv u nx ∧ nxv u nx ≤ (2147483647 - uint sg) div 2" using k nvb u1 by simp
      show ?thesis unfolding kk
        by (rule runs_to_weaken[OF ms_mk_lit'_spec[OF sg1]]) (use rg frm_valid(3)[OF ft] in auto)
    qed
    have xr: "xloc u p (ptr_span rq)" using frm_xloc[OF f] by (auto simp: xloc_def)
    note RS = solver_random'_spec[OF r frm_valid(2)[OF f] xr]
    have RD0: "fin 0 t" if "rnd_post u p ?c rq (Result b) t" "b = 0" for t b
      using that frm_cell[OF f, of "ptr_span rq" t] by (auto simp: rnd_post_def fin_def Dead_def)
    have RD1: "∃sd'. solver_rep t p (pick cs H IX rd sd') ∧ frm t ∧ nxv t nx = nxv u nx"
      if "rnd_post u p ?c rq (Result b) t" "b ≠ 0" for t b
    proof -
      have st: "sstep u p (ptr_span rq) t" and ty: "∀x∈ptr_span rq. heap_typing t x = heap_typing u x"
        and sd: "∃sd'. solver_rep t p (?c⦇cfg := (cfg ?c)⦇random_seed := sd'⦈⦈)"
        using that by (auto simp: rnd_post_def)
      have "frm t" by (rule frm_cell[OF f st _ ty]) auto
      moreover have "nxv t nx = nxv u nx" by (rule nx_keep[OF f st]) (use dj1 in blast)
      ultimately show ?thesis using sd pick_seed by metis
    qed
    have FIN: "fin 1 t" if "solver_rep t p (pick cs H IX rd sd')" "frm t" "lit_of (heap_MsLit_C t out) = mk_lit (nat (nxv u nx)) b" for t b sd'
    proof -
      have ps: "pick_heap cs (Some (nat (nxv u nx))) H IX"
      proof (rule pk, intro allI impI)
        fix kk assume "int kk ∈ set (hp cs) - set H"
        then have "rej kk ∨ int kk = nxv u nx" using ok by (auto simp: okH_def)
        then show "rej kk ∨ Some (nat (nxv u nx)) = Some kk" by auto
      qed
      have "nat (nxv u nx) < nv cs" "ass cs ! nat (nxv u nx) = 2" "dec cs ! nat (nxv u nx) ≠ 0"
        using k nr by (auto simp: rej_def)
      then show ?thesis unfolding fin_def using that ps by blast
    qed
    have LW: "solver_rep (heap_MsLit_C_update (λh. h(out := y)) t) p c ∧ frm (heap_MsLit_C_update (λh. h(out := y)) t)"
      if "frm t" "solver_rep t p c" for y t c
      by (rule lit_write[OF that])
    have CONT: "ms_mk_lit' kv sg out ∙ t ⦃λr t'. r = Result 1 ∧ fin 1 t'⦄"
      if "kv = nxv u nx" "sg ≤ 1" "frm t" "solver_rep t p (pick cs H IX rd sd')" for kv sg t sd'
      apply (rule runs_to_weaken[OF MK[OF that(1-3)]])
      apply (elim conjE, intro conjI, assumption)
      apply hypsubst
      apply (rule FIN[where sd'=sd'])
      using LW[OF that(3,4)] by blast+
    have RC: "(r = Result 0 ∧ fin 0 t) ∨ (r = Result 1 ∧ (∃sd'. solver_rep t p (pick cs H IX rd sd') ∧ frm t ∧ nxv t nx = nxv u nx))"
      if rp: "rnd_post u p ?c rq r t" for r t
    proof -
      have "r = Result 0 ∨ r = Result 1" using rp by (auto simp: rnd_post_def)
      then show ?thesis
      proof
        assume "r = Result 0" then show ?thesis using RD0[where t=t and b=0] rp by simp
      next
        assume "r = Result 1" then show ?thesis using RD1[where t=t and b=1] rp by simp
      qed
    qed
    show ?thesis unfolding pk_fin_def when_cond
      apply runs_to_vcg
      using False R[simplified] apply simp_all
      apply (all ‹(rule runs_to_weaken[OF RS], drule RC, elim disjE exE conjE; hypsubst; simp?)?›)
      apply (all ‹runs_to_vcg?›)
      apply (all ‹(simp; fail)?›)
      apply (all ‹rule runs_to_weaken[OF CONT]›)
      apply (all ‹(simp; fail)?›)
      apply (all ‹(assumption | rule f r)?›)
      apply (all ‹clarsimp›)
      apply (all ‹runs_to_vcg›)
      done
  qed
qed


lemma fin0: "frm t ⟹ Dead t p ⟹ fin 0 t"
  by (auto simp: fin_def Dead_def)

lemma sint_m1: "(sint (x::32 signed word) = -1) ⟷ x = -1"
  using word_sint.Rep_inject[of x "-1"] by simp

lemma tail_spec:
  assumes f: "frm u" and ok: "okH u H IX rd sd"
  shows "pk_tail p out nx rq ∙ u ⦃λres t. ∃v. res = Exn v ∧ fin v t⦄"
proof -
  have TRY: "pk_try p nx r0 ∙ u ⦃λr t. (∀v. r = Result v ⟶ pk_fin p out nx rq ∙ t ⦃λres t. ∃v::8 word. res = Exn v ∧ fin v t⦄) ∧
                                     (∀e. r = Exn e ⟶ (∃v::8 word. Exn e = Exn v ∧ fin v t))⦄"
    if l: "lI r0 u" for r0
    apply (rule runs_to_weaken[OF try_loop_spec[OF l]])
    apply (elim disjE conjE)
     apply simp
     apply (rule runs_to_weaken[OF fin_spec], assumption, simp)
    using fin0 by simp
  have lI: "lI (if nxv u nx = -1 ∨ rej (nat (nxv u nx)) then 1 else 0) u"
    using f ok by (auto simp: lI_def)
  show ?thesis
    unfolding pk_tail_def
    supply runs_to_weaken[OF pre_spec[OF ok], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹rule TRY›)
    using lI by (auto simp: sint_m1)
qed

lemma main_spec:
  assumes f: "frm u" and ok: "okH u H IX rd sd" and sr: "∀k. int k ∈ set (hp cs) - set H ⟶ rej k"
  shows "pk_main p out nx rq ret ∙ u ⦃λres t. ∃v. res = Exn v ∧ fin v t⦄"
proof (cases ret)
  case True
  show ?thesis unfolding pk_main_def
    supply runs_to_weaken[OF rnd_spec[OF f ok sr], runs_to_vcg]
    apply runs_to_vcg
    using True apply simp_all
    subgoal by (rule runs_to_weaken[OF tail_spec], assumption, assumption, simp)
    using fin0 by simp
next
  case False
  show ?thesis unfolding pk_main_def
    apply runs_to_vcg
    using False apply simp
    by (rule runs_to_weaken[OF tail_spec[OF f ok]]) simp
qed


lemma body_spec_any:
  assumes f: "frm u" and r: "solver_rep u p cs" and n1: "nxv u nx = -1"
  shows "pk_body p out nx rq ∙ u ⦃λres t. ∃v. res = Result v ∧ fin v t⦄"
proof -
  have e0: "pick cs (hp cs) (hix cs) (rnd_decisions (ctr cs)) (random_seed (cfg cs)) = cs"
    by (rule cst.equality) (simp_all add: pick_def)
  have r0: "solver_rep u p (pick cs (hp cs) (hix cs) (rnd_decisions (ctr cs)) (random_seed (cfg cs)))" using r e0 by simp
  have xr: "xloc u p (ptr_span rq)" using frm_xloc[OF f] by (auto simp: xloc_def)
  note RS = solver_random'_spec[OF r frm_valid(2)[OF f] xr]
  have B2: "pk_body2 p out nx rq b ∙ t ⦃λres t. ∃v. res = Result v ∧ fin v t⦄" if rp: "rnd_post u p cs rq (Result b) t" for b t
  proof -
    have st: "sstep u p (ptr_span rq) t" and ty: "∀x∈ptr_span rq. heap_typing t x = heap_typing u x"
      using rp by (auto simp: rnd_post_def)
    have ft: "frm t" by (rule frm_cell[OF f st _ ty]) auto
    show ?thesis
    proof (cases "b = 0")
      case True
      then have "Dead t p" using rp by (auto simp: rnd_post_def)
      then show ?thesis unfolding pk_body2_def using True fin0[OF ft] by runs_to_vcg simp_all
    next
      case False
      obtain sd' where rt: "solver_rep t p (cs⦇cfg := (cfg cs)⦇random_seed := sd'⦈⦈)" using rp False by (auto simp: rnd_post_def)
      have nt: "nxv t nx = -1" using nx_keep[OF f st] dj1 n1 by auto
      have e1: "cs⦇cfg := (cfg cs)⦇random_seed := sd'⦈⦈ = pick cs (hp cs) (hix cs) (rnd_decisions (ctr cs)) sd'"
        by (rule cst.equality) (simp_all add: pick_def)
      have okt: "okH t (hp cs) (hix cs) (rnd_decisions (ctr cs)) sd'"
        using rt e1 nt solver_keys_ok[OF r] by (simp add: okH_def)
      show ?thesis unfolding pk_body2_def
        apply runs_to_vcg
        using False apply simp_all
        by (rule runs_to_weaken[OF main_spec[OF ft okt]]) (auto simp: unite_def)
    qed
  qed
  show ?thesis unfolding pk_body_def
    supply runs_to_weaken[OF RS, runs_to_vcg]
    apply runs_to_vcg
    subgoal for b t by (rule runs_to_weaken[OF B2]) auto
    done
qed

text ‹Old interface, kept for downstream users: the ‹rnd_pol› premise is no longer used.›
lemma body_spec:
  assumes f: "frm u" and r: "solver_rep u p cs" and n1: "nxv u nx = -1" and np: "¬ rnd_pol (cfg cs)"
  shows "pk_body p out nx rq ∙ u ⦃λres t. ∃v. res = Result v ∧ fin v t⦄"
  by (rule body_spec_any[OF f r n1])

end

definition pk_post :: "cst ⇒ MsSolver_C ptr ⇒ MsLit_C ptr ⇒ 8 word ⇒ lifted_globals ⇒ bool" where
  "pk_post cs p out v t ≡
     (v = 1 ∧ (∃H IX rd sd. solver_rep t p (pick cs H IX rd sd) ∧
         ((heap_MsLit_C t out = MsLit_C 0xFFFFFFFE ∧ H = [] ∧ pick_heap cs None H IX) ∨
          (∃x sg. lit_of (heap_MsLit_C t out) = mk_lit x sg ∧ x < nv cs ∧ ass cs ! x = 2 ∧ dec cs ! x ≠ 0 ∧
                  pick_heap cs (Some x) H IX)))) ∨
     (v = 0 ∧ Dead t p)"

lemma pk_post_frame:
  assumes P: "pk_post cs p out v t" and fr: "lframe A t t'" and d: "A ∩ sfp t p = {}" and o: "ptr_span out ∩ A = {}"
  shows "pk_post cs p out v t'"
proof -
  have L: "heap_MsLit_C t' out = heap_MsLit_C t out" by (rule lframe_lit[OF fr o])
  have R: "solver_rep t p c ⟹ solver_rep t' p c" for c using solver_rep_frame[OF _ fr d] by blast
  show ?thesis using P Dead_frame[OF _ fr d] unfolding pk_post_def L by (blast dest: R)
qed

lemma pk_post_rep: "pk_post cs p out v t ⟹ ∃c. solver_rep t p c"
  by (auto simp: pk_post_def Dead_def)

lemma (in pkc) fin_post: "fin v t ⟹ pk_post cs p out v t"
  unfolding fin_def pk_post_def by blast

lemma xloc_frame:
  assumes x: "xloc s p X" and fr: "lframe A s t" and d: "X ∩ A = {}" and e: "sfp t p = sfp s p"
  shows "xloc t p X ∧ (∀x∈X. heap_typing t x = heap_typing s x)"
proof -
  have ty: "∀x∈X. heap_typing t x = heap_typing s x" using lframe_typing_out[OF fr] d by blast
  have "xloc t p X" unfolding xloc_def
  proof
    fix x assume xX: "x ∈ X"
    then have "x ∉ sfp s p" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using x by (auto simp: xloc_def)
    then show "x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using e ty xX stack_free_pt[of x "heap_typing t" "heap_typing s"] by auto
  qed
  then show ?thesis using ty by blast
qed

lemma sstep_pre_modify:
  assumes st: "sstep s1' p X t" and fr: "lframe A s1 s1'" and A: "A ⊆ X"
    and ty: "heap_typing s1' = heap_typing s1" and e: "sfp s1' p = sfp s1 p"
  shows "sstep s1 p X t"
proof -
  obtain B where b: "sfresh s1' (sfp s1' p) B" "lframe (sfp s1' p ∪ B ∪ X) s1' t" "sfp t p ⊆ sfp s1' p ∪ B"
    using st by (auto simp: sstep_def)
  have "lframe (A ∪ (sfp s1' p ∪ B ∪ X)) s1 t" by (rule lframe_trans[OF fr b(2)])
  then have "lframe (sfp s1 p ∪ B ∪ X) s1 t" by (rule lframe_mono) (use A e in auto)
  moreover have "sfresh s1 (sfp s1 p) B" using b(1) ty e by (simp add: sfresh_def)
  ultimately show ?thesis unfolding sstep_def using b(3) e by blast
qed

lemma typing_keep:
  assumes "∀x∈X. heap_typing t x = heap_typing s1 x" "lframe A t t'" "A ∩ X = {}"
  shows "∀x∈X. heap_typing t' x = heap_typing s1 x"
proof
  fix x assume x: "x ∈ X"
  then have "x ∉ A" using assms(3) by blast
  then show "heap_typing t' x = heap_typing s1 x" using lframe_typing_out[OF assms(2)] assms(1) x by simp
qed

lemma disj_stack_free: "X ∩ stack_free d = {} ⟹ Y ⊆ stack_free d ⟹ X ∩ Y = {}"
  by blast

lemma xloc_not_sf: "xloc s p X ⟹ X ∩ stack_free (heap_typing s) = {}"
  by (auto simp: xloc_def)



text ‹The C-level contract of ‹ms_solver_pick_branch_lit›, for every configuration
  (including ‹rnd_pol›: the C port normalises the opaque float comparison
  ‹ms_real_lt› to a 0/1 sign before ‹ms_mk_lit›).›
lemma ms_solver_pick_branch_lit'_spec_any:
  assumes rep: "solver_rep s p cs"
    and ln: "length (hix cs) = nv cs" "nv cs ≤ length (act cs)" "length (dec cs) = nv cs" "length (pol cs) = nv cs"
    and nvb: "nv cs < 2^30"
    and ro: "root_ptr_valid (heap_typing s) out" and xo: "xloc s p (ptr_span out)"
  shows "ms_solver_pick_branch_lit' p out ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else sstep s p (ptr_span out) t ∧ (∃v. r = Result v ∧ pk_post cs p out v t)⦄"
proof (cases "failed cs")
  case True
  show ?thesis unfolding pk_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] True by simp_all
next
  case False
  let ?R = "λr t. ∃v. r = Result v ∧ pk_post cs p out v t"
  have osf: "ptr_span out ∩ stack_free (heap_typing s) = {}" by (rule xloc_not_sf[OF xo])
  show ?thesis unfolding pk_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] False apply simp_all
    unfolding pk_cells_def
    apply (rule MsIntSlot_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises P0 for d nx vs
    proof -
      have al: "(nx, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing s)" using P0 by blast
      have don0: "ptr_span out ∩ ptr_span nx = {}" using disj_stack_free[OF osf stack_alloc_facts(2)[OF al]] .
      show ?thesis
      apply (rule runs_to_weaken[OF slot_stack_wrapY[OF rep al, where Y="ptr_span out" and R="?R"]])
        defer
        subgoal for r t
          apply (elim exE conjE)
          subgoal for v
            apply (intro exI[of _ v] conjI, assumption)
            apply (rule pk_post_frame[where A="ptr_span nx"], assumption+)
            by (rule don0)
          done
       apply simp
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p cs" and sf1: "sfp s1 p = sfp s p" and xl1: "xloc s1 p (ptr_span nx)"
          and fr1: "lframe (ptr_span nx) s s1" and sfs: "ptr_span nx ⊆ stack_free (heap_typing s)"
          and rv1: "root_ptr_valid (heap_typing s1) nx"
          using P by simp_all
        have don: "ptr_span out ∩ ptr_span nx = {}" by (rule don0)
        have xo1: "xloc s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing s1 x = heap_typing s x)"
          by (rule xloc_frame[OF xo fr1 don sf1])
        let ?s1 = "heap_MsIntSlot_C_map nx (λ_. MsIntSlot_C (- 1)) s1"
        have frm1: "lframe (ptr_span nx) s1 ?s1" by (rule slot_map_lframe)
        have dn1: "ptr_span nx ∩ sfp s1 p = {}" using xl1 by (auto simp: xloc_def)
        have r1': "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s1 p" by (rule solver_rep_frame[OF r1 frm1 dn1])
        have ty1': "heap_typing ?s1 = heap_typing s1" by (simp add: heap_MsIntSlot_C_map_def)
        have nv1': "nxv ?s1 nx = -1" using nxv_map[of nx "-1" s1] by simp
        let ?R2 = "λr t. (∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x) ∧ ?R r t"
        show ?thesis
          apply runs_to_vcg
          unfolding pk_inner_def
          apply (rule MsReal_C.runs_to_with_fresh_stack_ptr(1))
          subgoal premises P1 for d' rq vs'
          proof -
            have al': "(rq, d') ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing ?s1)" using P1 by blast
            have sfs2: "ptr_span rq ⊆ stack_free (heap_typing s1)" using stack_alloc_facts(2)[OF al'] ty1' by simp
            have dnr: "ptr_span nx ∩ ptr_span rq = {}" by (rule disj_stack_free[OF xloc_not_sf[OF xl1] sfs2])
            have dor: "ptr_span out ∩ ptr_span rq = {}" by (rule disj_stack_free[OF xloc_not_sf[OF xo1[THEN conjunct1]] sfs2])
            have xs1: "xloc ?s1 p (ptr_span nx ∪ ptr_span out)"
              using xl1 xo1 ty1' r1' by (auto simp: xloc_def)
            show ?thesis
            apply (rule runs_to_weaken[OF real_stack_wrapY[OF r1'[THEN conjunct1] al', where Y="ptr_span nx ∪ ptr_span out" and R="?R2"]])
              defer
              subgoal for r t
                apply (elim exE conjE)
                subgoal for v
                  apply (intro conjI)
                   apply (rule typing_keep, assumption, assumption) using dnr apply (simp add: Int_commute)
                  apply (intro exI[of _ v] conjI, assumption)
                  apply (rule pk_post_frame[where A="ptr_span rq"], assumption+)
                  by (rule dor)
                done
             subgoal for r t
               apply (elim conjE exE)
               apply (intro conjI)
                  apply (rule sstep_pre_modify[OF _ frm1 _ ty1' r1'[THEN conjunct2]], assumption, blast)
                 apply blast
                using pk_post_rep apply blast
               by blast
            subgoal premises P2 for s2
            proof -
              have r2: "solver_rep s2 p cs" and sf2: "sfp s2 p = sfp ?s1 p" and rv2: "root_ptr_valid (heap_typing s2) rq"
                and xl2: "xloc s2 p (ptr_span rq)" and fr2: "lframe (ptr_span rq) ?s1 s2"
                using P2 by simp_all
              have xs2: "xloc s2 p (ptr_span nx ∪ ptr_span out) ∧ (∀x∈ptr_span nx ∪ ptr_span out. heap_typing s2 x = heap_typing ?s1 x)"
                by (rule xloc_frame[OF xs1 fr2 _ sf2]) (use dnr dor in blast)
              have tyn: "∀x∈ptr_span nx. heap_typing s2 x = heap_typing s1 x" using xs2 ty1' by simp
              have tyo: "∀x∈ptr_span out. heap_typing s2 x = heap_typing s x" using xs2 ty1' xo1 by simp
              have L: "pkc s2 p cs nx rq out"
              proof
                show "xloc s2 p (ptr_span rq ∪ ptr_span nx ∪ ptr_span out)" using xl2 xs2 by (auto simp: xloc_def)
                show "root_ptr_valid (heap_typing s2) nx" by (rule root_ptr_valid_cong[OF rv1]) (use tyn in simp)
                show "root_ptr_valid (heap_typing s2) rq" by (rule rv2)
                show "root_ptr_valid (heap_typing s2) out" by (rule root_ptr_valid_cong[OF ro]) (use tyo in simp)
                show "ptr_span rq ∩ ptr_span nx = {}" using dnr by blast
                show "ptr_span out ∩ (ptr_span rq ∪ ptr_span nx) = {}" using dor don by blast
              qed (use False ln nvb in simp_all)
              have n2: "nxv s2 nx = -1" using lframe_nxv[OF fr2] dnr nv1' by (simp add: Int_commute)
              have f2: "pkc.frm s2 p nx rq out s2" by (simp add: pkc.frm_def[OF L])
              show ?thesis
                apply (rule runs_to_weaken[OF pkc.body_spec_any[OF L f2 r2 n2]])
                apply (elim exE conjE)
                subgoal for r t v
                  using pkc.fin_post[OF L, of v t] tyn
                  by (auto simp: pkc.fin_def[OF L] pkc.frm_def[OF L] Un_assoc)
                done
            qed
            done
          qed
          done
      qed
      done
    qed
    done
qed

text ‹Old interface (premise ‹np› unused; kept for downstream users).›
corollary ms_solver_pick_branch_lit'_spec:
  assumes rep: "solver_rep s p cs"
    and ln: "length (hix cs) = nv cs" "nv cs ≤ length (act cs)" "length (dec cs) = nv cs" "length (pol cs) = nv cs"
    and nvb: "nv cs < 2^30" and np: "¬ rnd_pol (cfg cs)"
    and ro: "root_ptr_valid (heap_typing s) out" and xo: "xloc s p (ptr_span out)"
  shows "ms_solver_pick_branch_lit' p out ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else sstep s p (ptr_span out) t ∧ (∃v. r = Result v ∧ pk_post cs p out v t)⦄"
  by (rule ms_solver_pick_branch_lit'_spec_any[OF rep ln nvb ro xo])


corollary ms_solver_pick_branch_lit'_wf_any:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ai: "AINV F0 cs"
    and ro: "root_ptr_valid (heap_typing s) out" and xo: "xloc s p (ptr_span out)"
  shows "ms_solver_pick_branch_lit' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
     ((r = Result 1 ∧ (∃H IX rd sd. solver_rep t p (pick cs H IX rd sd) ∧
          α (pick cs H IX rd sd) = α cs ∧ AINV F0 (pick cs H IX rd sd) ∧
          ((heap_MsLit_C t out = MsLit_C 0xFFFFFFFE ∧ solver_wf (pick cs H IX rd sd) ∧
            (∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v)) ∨
           (∃x sg. lit_of (heap_MsLit_C t out) = mk_lit x sg ∧ x < nv cs ∧ ass cs ! x = 2 ∧ dec cs ! x ≠ 0 ∧
                   pick_heap cs (Some x) H IX)))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have w0: "length (hix cs) = nv cs" "nv cs ≤ length (act cs)" "length (dec cs) = nv cs" "length (pol cs) = nv cs"
    using solver_wfD(1)[OF wf] by (simp_all add: W0_def)
  have nvb: "nv cs < 2^30" using wf_nv_small[OF wf] by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_pick_branch_lit'_spec_any[OF rep w0 nvb ro xo]])
    using wf_not_failed[OF wf] apply simp
    apply (elim conjE exE)
    subgoal for v t
    proof -
      have A: "α (pick cs H IX rd sd) = α cs ∧ AINV F0 (pick cs H IX rd sd)" for H IX rd sd
        using pick_alpha[of cs] pick_AINV[of F0 cs] ai by simp
      have N: "solver_wf (pick cs [] IX rd sd) ∧ (∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v)"
        if "pick_heap cs None [] IX" for IX rd sd
        using pick_none_wf[OF wf that] pick_none_all_assigned[OF wf that] by blast
      assume "pk_post cs p out v t"
      then show ?thesis unfolding pk_post_def using A N by blast
    qed
    done
qed

text ‹Old interface (premise ‹np› unused; kept for downstream users).›
corollary ms_solver_pick_branch_lit'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and np: "¬ rnd_pol (cfg cs)" and ai: "AINV F0 cs"
    and ro: "root_ptr_valid (heap_typing s) out" and xo: "xloc s p (ptr_span out)"
  shows "ms_solver_pick_branch_lit' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
     ((r = Result 1 ∧ (∃H IX rd sd. solver_rep t p (pick cs H IX rd sd) ∧
          α (pick cs H IX rd sd) = α cs ∧ AINV F0 (pick cs H IX rd sd) ∧
          ((heap_MsLit_C t out = MsLit_C 0xFFFFFFFE ∧ solver_wf (pick cs H IX rd sd) ∧
            (∀v<nv cs. dec cs ! v = 1 ⟶ assigned cs v)) ∨
           (∃x sg. lit_of (heap_MsLit_C t out) = mk_lit x sg ∧ x < nv cs ∧ ass cs ! x = 2 ∧ dec cs ! x ≠ 0 ∧
                   pick_heap cs (Some x) H IX)))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
  by (rule ms_solver_pick_branch_lit'_wf_any[OF rep wf ai ro xo])

end
