(* Layer 2: C-level specification of ms_solver_new_var
   (c/minisat_assign.c, isabelle/INVARIANTS.md 3.2.5). *)
theory Assign4
  imports Assign3
begin

section ‹3.2.5 ‹ms_solver_new_var›: the body in named blocks›

definition nv_vecs :: "MsSolver_C ptr ⇒ MsIntVec_C ptr[5]" where
  "nv_vecs p ≡
     fupdate 4 (λ_. PTR(MsIntVec_C) &(p→[''levels_C'']))
      (fupdate 3 (λ_. PTR(MsIntVec_C) &(p→[''seen_C'']))
        (fupdate 2 (λ_. PTR(MsIntVec_C) &(p→[''decision_C'']))
          (fupdate 1 (λ_. PTR(MsIntVec_C) &(p→[''polarity_C'']))
            (fupdate 0 (λ_. PTR(MsIntVec_C) &(p→[''assigns_C''])) (ARRAY _. NULL)))))"

definition nv_res5 where
  "nv_res5 p vectors n ≡
     whileLoop (λi s. i < word_of_nat (size_of TYPE(MsIntVec_C ptr[5])) div word_of_nat (size_of TYPE(MsIntVec_C ptr)))
       (λi. do {
          guard (λ_. i < 5);
          ret'_Bool'1 ← liftE (ms_vec_reserve' (vectors.[unat i]) (n + 1));
          when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
          return (i + 1)
        }) (0::64 word)"

definition nv_rest where
  "nv_rest p n ≡ do {
     ret'_Bool'1 ← liftE (ms_vec_reserve' (PTR(MsIntVec_C) &(p→[''trail_C''])) (n + 1));
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return (1::int))
              (do { ret'_Bool'2 ← ms_vec_reserve' (PTR(MsIntVec_C) &(p→[''order_heap_C'', ''heap_C''])) (n + 1);
                    return (if ret'_Bool'2 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
              (do { ret'_Bool'3 ← ms_vec_grow_to' (PTR(MsIntVec_C) &(p→[''order_heap_C'', ''indices_C''])) (n + 1) (- 1);
                    return (if ret'_Bool'3 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
              (do { ret'_Bool'4 ← ms_cref_vec_reserve' (PTR(MsCRefVec_C) &(p→[''reasons_C''])) (n + 1);
                    return (if ret'_Bool'4 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
              (do { ret'_Bool'5 ← ms_real_vec_reserve' (sact p) (n + 1);
                    return (if ret'_Bool'5 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
              (do { ret'_Bool'6 ← ms_watch_list_vec_reserve' (swl p) (2 * n + 2);
                    return (if ret'_Bool'6 = 0 then 1 else 0) }));
     unless (ret = 0) (liftE (solver_fail' p) >>= throw)
   }"

definition nv_rnd where
  "nv_rnd p a ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     condition (λs. rnd_init_act_C (heap_MsSolver_C s p) ≠ 0)
       (do {
          ret'_Bool'1 ← liftE (solver_random' p a);
          when (ret'_Bool'1 = 0) (throw (0::8 word));
          liftE (do {
            x ← gets (λs. heap_MsReal_C s a);
            ret ← ms_real_mul' x (MsReal_C 0x3EE4F8B588E368F1);
            modify (heap_MsReal_C_update (λh. h(a := ret)))
          })
        })
       skip
   }"

definition nv_wloop :: "MsWatchList_C ptr ⇒ 64 word ⇒ (unit, 64 word, lifted_globals) spec_monad" where
  "nv_wloop watches n ≡
     whileLoop (λi s. i < 2 * n + 2)
       (λi. do {
          guard (λs. IS_VALID(MsWatchList_C) s (watches +⇩p uint i));
          ret ← ms_watcher_vec_init' (PTR(MsWatcherVec_C) &(watches +⇩p uint i→[''entries_C'']));
          modify (λs. heap_MsWatchList_C_map (watches +⇩p uint i)
                        (λ_. MsWatchList_C.dirty_C_update (λ_. 0) (heap_MsWatchList_C s (watches +⇩p uint i))) s);
          return (i + 1)
        }) (2 * n)"

definition nv_winit where
  "nv_winit p n ≡ do {
     watches ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s p)));
     i ← liftE (nv_wloop watches n);
     modify (λs. heap_MsSolver_C_map p
                   (λ_. watches_C_update (MsWatchListVec_C.size_C_update (λa. 2 * n + 2)) (heap_MsSolver_C s p)) s)
   }"

definition nv_elems where
  "nv_elems p sg n ap ≡ do {
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p uint n)));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s p)) +⇩p uint n) := 2)) s);
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (polarity_C (heap_MsSolver_C s p)) +⇩p uint n)));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (polarity_C (heap_MsSolver_C s p)) +⇩p uint n) := UCAST(8 → 32) sg)) s);
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p uint n)));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s p)) +⇩p uint n) := 0)) s);
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p uint n)));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (levels_C (heap_MsSolver_C s p)) +⇩p uint n) := 0)) s);
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p uint n)));
     modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (seen_C (heap_MsSolver_C s p)) +⇩p uint n) := 0)) s);
     guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p uint n));
     modify (λs. heap_w32_update (λa. a(MsCRefVec_C.data_C (reasons_C (heap_MsSolver_C s p)) +⇩p uint n := 0xFFFFFFFF)) s);
     guard (λs. IS_VALID(MsReal_C) s (MsRealVec_C.data_C (MsSolver_C.activity_C (heap_MsSolver_C s p)) +⇩p uint n));
     modify (λs. heap_MsReal_C_update (λa. a(MsRealVec_C.data_C (MsSolver_C.activity_C (heap_MsSolver_C s p)) +⇩p uint n := a ap)) s)
   }"

definition nv_sizes where
  "nv_sizes p vectors n ≡ do {
     i ← liftE (whileLoop (λi s. i < word_of_nat (size_of TYPE(MsIntVec_C ptr[5])) div word_of_nat (size_of TYPE(MsIntVec_C ptr)))
            (λi. do {
               x ← guard (λs. IS_VALID(MsIntVec_C) s (vectors.[unat i]));
               guard (λs. i < 5);
               modify (heap_MsIntVec_C_update (λh. h(vectors.[unat i] := MsIntVec_C.size_C_update (λ_. n + 1) (h (vectors.[unat i])))));
               return (i + 1)
             }) (0::64 word));
     modify (λs. heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update (MsRealVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C s p)) s);
     modify (λs. heap_MsSolver_C_map p (λ_. reasons_C_update (MsCRefVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C s p)) s)
   }"

definition nv_fin where
  "nv_fin p e out n ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_set_decision_var' p (sint (UCAST(64 → 32 signed) n)) e);
     when (ret'_Bool'1 = 0) (throw (0::8 word));
     guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out));
     modify (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) out := UCAST(64 → 32) n)));
     throw 1
   }"

lemma nv_fold: "ms_solver_new_var' p sg e out = do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     condition (λs. failed_C (heap_MsSolver_C s p) ≠ 0) (return 0)
       (do {
          n ← gets (λs. MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p)));
          condition (λs. 0x3FFFFFFF ≤ n) (solver_fail' p)
            (do {
               vectors ← return (nv_vecs p);
               finally (do {
                 i ← nv_res5 p vectors n;
                 nv_rest p n;
                 heap_MsReal_C.guard_with_fresh_stack_ptr 1 (λt. {[MsReal_C 0]})
                   (λa. do { nv_rnd p a; nv_winit p n; nv_elems p sg n a; nv_sizes p vectors n; nv_fin p e out n })
               })
             })
        })
   }"
  unfolding ms_solver_new_var'_def nv_vecs_def nv_res5_def nv_rest_def nv_rnd_def nv_winit_def nv_wloop_def
    nv_elems_def nv_sizes_def nv_fin_def
  by (simp only: bind_assoc)

lemma nv_vecs_nth: "k < 5 ⟹ nv_vecs p .[k] = ivp p ([IAssigns, IPolarity, IDecision, ISeen, ILevels] ! k)"
proof -
  assume "k < 5"
  then have "k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4" by linarith
  then show ?thesis by (elim disjE) (simp_all add: nv_vecs_def fupdate_def)
qed

lemma nv_five: "word_of_nat (size_of TYPE(MsIntVec_C ptr[5])) div word_of_nat (size_of TYPE(MsIntVec_C ptr)) = (5::64 word)"
  by simp

lemma nv_hh: "PTR(MsIntVec_C) &(p→[''order_heap_C'', ''heap_C'']) = hh (shp p)"
  by (simp add: field_lvalue_def)

lemma nv_hi: "PTR(MsIntVec_C) &(p→[''order_heap_C'', ''indices_C'']) = hi (shp p)"
  by (simp add: field_lvalue_def)

section ‹Frames confined to one component of the solver›

definition pfr :: "MsSolver_C ptr ⇒ comp ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "pfr p c s t ≡ ∃A. lframe A s t ∧ A ∩ ptr_span p ⊆ fspan p c"

lemma frame_in_comp:
  assumes rep: "solver_rep s p cs" and F: "F ⊆ cfp s p c" and fr: "fresh_in s F B"
  shows "(F ∪ B) ∩ ptr_span p ⊆ fspan p c"
proof
  fix x assume x: "x ∈ (F ∪ B) ∩ ptr_span p"
  have ty: "fst (heap_typing s x)" using x solver_rep_valid[OF rep] ptr_valid_typed by blast
  have "x ∈ F" using x ty fr by (auto simp: fresh_in_def)
  then show "x ∈ fspan p c" using x F OWN_cfp_span[OF solver_rep_OWN[OF rep], of c] by blast
qed

lemma pfrI:
  assumes rep: "solver_rep s p cs" and F: "F ⊆ cfp s p c" and fr: "fresh_in s F B" and l: "lframe (F ∪ B) s t"
  shows "pfr p c s t"
  unfolding pfr_def using frame_in_comp[OF rep F fr] l by blast

lemma pfr_disj:
  assumes "pfr p c s t" "c ≠ c'"
  shows "∃A. lframe A s t ∧ fspan p c' ∩ A = {}"
proof -
  obtain A where a: "lframe A s t" "A ∩ ptr_span p ⊆ fspan p c" using assms(1) by (auto simp: pfr_def)
  have "fspan p c' ∩ A = {}" using a(2) fspan_sub[of p c'] fspan_disj[OF assms(2), of p] by blast
  then show ?thesis using a(1) by blast
qed

lemma pfr_ivec: "pfr p c s t ⟹ c ≠ CI f ⟹ heap_MsIntVec_C t (ivp p f) = heap_MsIntVec_C s (ivp p f)"
  using pfr_disj[of p c s t "CI f"] by (auto simp: lframe_def heaps_agree_def)

lemma pfr_cvec: "pfr p c s t ⟹ c ≠ CC f ⟹ heap_MsCRefVec_C t (cvp p f) = heap_MsCRefVec_C s (cvp p f)"
  using pfr_disj[of p c s t "CC f"] by (auto simp: lframe_def heaps_agree_def)

lemma pfr_act: "pfr p c s t ⟹ c ≠ CAct ⟹ heap_MsRealVec_C t (sact p) = heap_MsRealVec_C s (sact p)"
  using pfr_disj[of p c s t CAct] by (auto simp: lframe_def heaps_agree_def)

lemma pfr_wlv: "pfr p c s t ⟹ c ≠ CWl ⟹ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)"
  using pfr_disj[of p c s t CWl] heap_MsWatchListVec_C_lframe by fastforce


section ‹Reserves at solver level, with their component frame›

lemma ivec_reserve:
  assumes rep: "solver_rep s p cs" and f: "f ≠ ITrail"
  shows "ms_vec_reserve' (ivp p f) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p f))) ∧
      sstep s p {} t ∧ pfr p (CI f) s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of f]
  have B: "ms_vec_reserve' (ivp p f) mc ∙ s ⦃λr t. r = Result 1 ⟶ pfr p (CI f) s t⦄"
    by (rule runs_to_weaken[OF ms_vec_reserve'_spec_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep] solver_rep_ivec_dj[OF rep]]])
       (auto intro!: pfrI[OF rep, of "int.fp s (ivp p f)" "CI f"])
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_vec_reserve'_solver[OF rep f] B]]]) auto
qed

lemma trail_reserve:
  assumes rep: "solver_rep s p cs"
  shows "ms_vec_reserve' (ivp p ITrail) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (cs⦇tcap := unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail)))⦈) ∧
      unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) ∧
      sstep s p {} t ∧ pfr p (CI ITrail) s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  note ir = solver_rep_ivec_rep[OF rep, of ITrail]
  have B: "ms_vec_reserve' (ivp p ITrail) mc ∙ s ⦃λr t. r = Result 1 ⟶ pfr p (CI ITrail) s t⦄"
    by (rule runs_to_weaken[OF ms_vec_reserve'_spec_sd[OF ir[THEN conjunct1] solver_rep_valid[OF rep] solver_rep_ivec_dj[OF rep]]])
       (auto intro!: pfrI[OF rep, of "int.fp s (ivp p ITrail)" "CI ITrail"])
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_vec_reserve'_solver_trail[OF rep] B]]]) auto
qed

lemma cvec_reserve:
  assumes rep: "solver_rep s p cs"
  shows "ms_cref_vec_reserve' (cvp p f) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (cvp p f))) ∧
      sstep s p {} t ∧ pfr p (CC f) s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  have B: "ms_cref_vec_reserve' (cvp p f) mc ∙ s ⦃λr t. r = Result 1 ⟶ pfr p (CC f) s t⦄"
    by (rule runs_to_weaken[OF ms_cref_vec_reserve'_spec_sd[OF solver_rep_cvec[OF rep] solver_rep_valid[OF rep] solver_rep_cvec_dj[OF rep]]])
       (auto intro!: pfrI[OF rep, of "cref.fp s (cvp p f)" "CC f"])
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_cref_vec_reserve'_solver[OF rep] B]]]) auto
qed

lemma act_reserve:
  assumes rep: "solver_rep s p cs"
  shows "ms_real_vec_reserve' (sact p) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t (sact p))) ∧
      sstep s p {} t ∧ pfr p CAct s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  have B: "ms_real_vec_reserve' (sact p) mc ∙ s ⦃λr t. r = Result 1 ⟶ pfr p CAct s t⦄"
    by (rule runs_to_weaken[OF ms_real_vec_reserve'_spec_sd[OF solver_rep_act[OF rep] solver_rep_valid[OF rep] solver_rep_act_dj[OF rep]]])
       (auto intro!: pfrI[OF rep, of "real.fp s (sact p)" CAct])
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_real_vec_reserve'_solver[OF rep] B]]]) auto
qed

lemma wl_reserve:
  assumes rep: "solver_rep s p cs"
  shows "ms_watch_list_vec_reserve' (swl p) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧
      unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t (swl p))) ∧
      sstep s p {} t ∧ pfr p CWl s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  obtain Ls where ls: "wlist.rep s (swl p) Ls" using wl_rep_wlist[OF solver_rep_wl[OF rep]] by blast
  have F: "wlist.fp s (swl p) ⊆ cfp s p CWl" by (auto simp: wl_fp_def)
  have B: "ms_watch_list_vec_reserve' (swl p) mc ∙ s ⦃λr t. r = Result 1 ⟶ pfr p CWl s t⦄"
    by (rule runs_to_weaken[OF ms_watch_list_vec_reserve'_spec_sd[OF ls solver_rep_valid[OF rep] solver_rep_wl_dj[OF rep]]])
       (auto intro!: pfrI[OF rep F])
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF ms_watch_list_vec_reserve'_solver[OF rep] B]]]) auto
qed


lemma hh_reserve:
  assumes rep: "solver_rep s p cs" and na: "nv cs ≤ length (act cs)"
  shows "ms_vec_reserve' (hh (shp p)) mc ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p cs ∧ sstep s p {} t ∧ pfr p CHp s t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  let ?h = "shp p"
  have hr: "heap_rep s ?h (hp cs, hix cs)" by (rule solver_rep_heap[OF rep])
  have raw: "hraw s ?h (hp cs) (hix cs)" and ok: "heap_keys_ok (hp cs) (hix cs)" and lb: "length (hix cs) ≤ ms_int_max - 1"
    using hr by (simp_all add: heap_rep_pair)
  have rh: "int.rep s (hh ?h) (wl (hp cs))" and hv: "IS_VALID(MsHeap_C) s ?h" and dh: "ptr_span ?h ∩ int.blk s (hh ?h) = {}"
    using raw by (simp_all add: hraw_def)
  have dp: "ptr_span p ∩ int.blk s (hh ?h) = {}"
    using heap_step_sd_pre[OF rep lframe_refl fresh_refl raw] by simp
  have cmp: "heap_cmp_ok s ?h (nv cs)" by (rule solver_rep_heap_cmp_ok[OF rep na])
  have T: "ms_vec_reserve' (hh ?h) mc ∙ s ⦃λr t. ded_eq ?h s t ∧
     ((r = Result 1 ∧ int.rep t (hh ?h) (wl (hp cs)) ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (hh ?h))) ∧
       lframe (int.fp s (hh ?h) ∪ int.blk t (hh ?h)) s t ∧ fresh_in s (int.fp s (hh ?h)) (int.blk t (hh ?h)) ∧
       (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s (hh ?h))) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
    by (rule ms_vec_reserve'_vcg_ded[OF rh hv dh]) simp
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_reserve'_sd[OF rh solver_rep_valid[OF rep] dp] T]])
    subgoal premises P for r t
    proof (cases "r = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      have de: "ded_eq ?h s t" and sd: "sd_eq p s t" and rt: "int.rep t (hh ?h) (wl (hp cs))"
        and fr: "lframe (int.fp s (hh ?h) ∪ int.blk t (hh ?h)) s t" and fs: "fresh_in s (int.fp s (hh ?h)) (int.blk t (hh ?h))"
        using P True by auto
      note o = ins_res[OF raw ok lb de cmp rt fr fs]
      have nr: "heap_rep t ?h (hp cs, hix cs)" using o ok lb by (simp add: heap_rep_pair)
      have fs2: "fresh_in s (heap_fp s ?h) (heap_fp t ?h)"
        using fs hraw_fp[OF raw] o by (auto simp: fresh_in_def heap_fp_def int.fp_def)
      have st: "solver_rep t p (cs⦇hp := hp cs, hix := hix cs⦈) ∧ sstep s p {} t"
        by (rule solver_rep_heap_step[OF rep o[THEN conjunct2, THEN conjunct2, THEN conjunct1] _ fs2 _ nr _ sd, where X="{}"])
           (use o in auto)
      have pf: "pfr p CHp s t" by (rule pfrI[OF rep _ fs2]) (use o in auto)
      show ?thesis using True st pf by simp
    qed
    done
qed

lemma hi_grow:
  assumes rep: "solver_rep s p cs" and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) = nv cs"
    and nb: "nv cs < 2147483645" and n: "unat n = nv cs"
  shows "ms_vec_grow_to' (hi (shp p)) (n + 1) (- 1) ∙ s ⦃λr t.
     ∃v. r = Result v ∧ (v ≠ 0 ⟶ solver_rep t p (cs⦇hix := hix cs @ [-1]⦈) ∧ sstep s p {} t ∧ pfr p CHp s t) ∧
         (v = 0 ⟶ t = s)⦄"
proof -
  let ?h = "shp p" and ?k = "int (nv cs)"
  have hr: "heap_rep s ?h (hp cs, hix cs)" by (rule solver_rep_heap[OF rep])
  have raw: "hraw s ?h (hp cs) (hix cs)" using hr by (simp add: heap_rep_pair)
  have ri: "int.rep s (hi ?h) (wl (hix cs))" using raw by (simp add: hraw_def)
  have dp: "ptr_span p ∩ int.blk s (hi ?h) = {}"
    using heap_step_sd_pre[OF rep lframe_refl fresh_refl raw] by simp
  have cmp: "heap_cmp_ok s ?h (nv cs)" by (rule solver_rep_heap_cmp_ok[OF rep na])
  have k: "0 ≤ ?k" "?k < 2147483646" using nb by simp_all
  have ne: "SCAST(32 signed → 64) (word_of_int ?k) + 1 = n + 1"
  proof -
    have e1: "SCAST(32 signed → 64) (word_of_int ?k) = (word_of_int ?k :: 64 word)" by (rule scast_wi) (use nb in simp_all)
    show ?thesis unfolding e1 by (simp add: n[symmetric])
  qed
  have T: "ms_vec_grow_to' (hi ?h) (SCAST(32 signed → 64) (word_of_int ?k) + 1) (- 1) ∙ s
             ⦃λr t. ∃v. r = Result v ∧ (v ≠ 0 ⟶ ins_ok s ?h (hp cs) (hix cs) ?k (nv cs) t) ∧ (v = 0 ⟶ t = s)⦄"
    by (rule ins_grow_vcg[OF hr k cmp]) auto
  have ix: "ins_ix (hix cs) ?k = hix cs @ [-1]" using lh by (simp add: ins_ix_def)
  note ixf = ins_ix_facts[OF hr k]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_grow_to'_sd[OF ri solver_rep_valid[OF rep] dp] T[unfolded ne]]])
    subgoal premises P for r t
    proof -
      obtain v where rv: "r = Result v" and g: "v ≠ 0 ⟶ ins_ok s ?h (hp cs) (hix cs) ?k (nv cs) t" and z: "v = 0 ⟶ t = s"
        and sd: "sd_eq p s t" using P by blast
      have "v ≠ 0 ⟹ solver_rep t p (cs⦇hix := hix cs @ [-1]⦈) ∧ sstep s p {} t ∧ pfr p CHp s t"
      proof -
        assume v: "v ≠ 0"
        have o: "hraw t ?h (hp cs) (hix cs @ [-1])" "hfields t ?h = hfields s ?h"
          "lframe (heap_fp s ?h ∪ heap_fp t ?h) s t" "fresh_in s (heap_fp s ?h) (heap_fp t ?h)"
          using g v ix by (simp_all add: ins_ok_def)
        have nr: "heap_rep t ?h (hp cs, hix cs @ [-1])" using o(1) ixf ix by (simp add: heap_rep_pair)
        have st: "solver_rep t p (cs⦇hp := hp cs, hix := hix cs @ [-1]⦈) ∧ sstep s p {} t"
          by (rule solver_rep_heap_step[OF rep o(3) _ o(4) _ nr _ sd o(2), where X="{}"]) auto
        have pf: "pfr p CHp s t" by (rule pfrI[OF rep _ o(4) o(3)]) simp
        show ?thesis using st pf by simp
      qed
      then show ?thesis using rv z by blast
    qed
    done
qed


section ‹Reserve phase (lines 133-146)›

abbreviation vfs :: "ivf list" where "vfs ≡ [IAssigns, IPolarity, IDecision, ISeen, ILevels]"

lemma vfs_not_trail: "k < 5 ⟹ vfs ! k ≠ ITrail"
  by (auto simp: less_Suc_eq numeral_eq_Suc)

abbreviation icapv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ ivf ⇒ nat" where
  "icapv t p f ≡ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p f)))"

lemma caps_step:
  assumes pf: "pfr p (CI (vfs ! j)) u t" and j: "j < 5" and c: "∀k<j. m ≤ icapv u p (vfs ! k)"
    and m: "m ≤ icapv t p (vfs ! j)"
  shows "∀k<Suc j. m ≤ icapv t p (vfs ! k)"
proof (intro allI impI)
  fix k assume k: "k < Suc j"
  show "m ≤ icapv t p (vfs ! k)"
  proof (cases "k = j")
    case False
    then have kj: "k < j" using k by simp
    have "vfs ! j ≠ vfs ! k" using kj j by (auto simp: less_Suc_eq numeral_eq_Suc)
    then show ?thesis using pfr_ivec[OF pf] c kj by simp
  qed (use m in simp)
qed

lemma nv_res5_spec:
  assumes rep: "solver_rep s p cs"
  shows "nv_res5 p (nv_vecs p) n ∙ s ⦃λr t. sstep s p {} t ∧
     (∀i. r = Result i ⟶ solver_rep t p cs ∧ (∀k<5. unat (n + 1) ≤ icapv t p (vfs ! k))) ∧
     (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
  unfolding nv_res5_def nv_five
  apply (rule runs_to_whileLoop_exn'[where
     I="λr t. sstep s p {} t ∧
              (∀i. r = Result i ⟶ unat i ≤ 5 ∧ solver_rep t p cs ∧ (∀k<unat i. unat (n + 1) ≤ icapv t p (vfs ! k))) ∧
              (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)"
     and R="measure (λ(i, t). 5 - unat i)"])
  subgoal premises P for i u
  proof -
    have st: "sstep s p {} u" and ru: "solver_rep u p cs" and cp: "∀k<unat i. unat (n + 1) ≤ icapv u p (vfs ! k)"
      using P by auto
    have il: "unat i < 5" using P(2) by (simp add: word_less_nat_alt)
    have vi: "nv_vecs p .[unat i] = ivp p (vfs ! unat i)" by (rule nv_vecs_nth[OF il])
    have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_Suc2) (use il in ‹auto simp: unat_minus_one_word›)
    show ?thesis
      unfolding vi
      apply runs_to_vcg
      subgoal using P by simp
      apply (rule runs_to_weaken[OF ivec_reserve[OF ru vfs_not_trail[OF il]]])
      apply (elim disjE conjE)
       apply simp
       apply runs_to_vcg
       subgoal for t using sstep_trans[OF st] caps_step[OF _ il cp] i1 il by auto
      apply simp
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF ru, where X="{}"]])
      apply clarsimp
      apply runs_to_vcg
      using st by (auto intro: sstep_trans)
  qed
  subgoal premises Q for a t
  proof -
    have "unat a = 5" using Q by (simp add: word_less_nat_alt)
    then show ?thesis using Q by simp
  qed
  subgoal by simp
  subgoal by simp
  using rep by simp


definition rcaps :: "lifted_globals ⇒ MsSolver_C ptr ⇒ nat ⇒ bool" where
  "rcaps t p m ≡ (∀k<5. m ≤ icapv t p (vfs ! k)) ∧
     m ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (cvp p CReasons))) ∧
     m ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t (sact p))) ∧
     2 * m ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t (swl p)))"

lemma vfs_comp: "k < 5 ⟹ CI (vfs ! k) ≠ CI ITrail ∧ CI (vfs ! k) ≠ CHp ∧ CI (vfs ! k) ≠ CC CReasons ∧ CI (vfs ! k) ≠ CAct ∧ CI (vfs ! k) ≠ CWl"
  using vfs_not_trail by auto

lemma ci_ne: "k < 5 ⟹ CI ITrail ≠ CI (vfs ! k)" "CHp ≠ CI f" "CC g ≠ CI f" "CAct ≠ CI f" "CWl ≠ CI f"
  using vfs_not_trail[of k] by auto

lemma caps5_pfr: "pfr p c u t ⟹ (⋀k. k < 5 ⟹ c ≠ CI (vfs ! k)) ⟹ ∀k<5. m ≤ icapv u p (vfs ! k) ⟹ ∀k<5. m ≤ icapv t p (vfs ! k)"
  using pfr_ivec by metis

lemma nv_rest_spec:
  assumes rep: "solver_rep s p cs" and na: "nv cs ≤ length (act cs)" and lh: "length (hix cs) = nv cs"
    and nb: "nv cs < 1073741823" and n: "unat n = nv cs" and c5: "∀k<5. Suc (nv cs) ≤ icapv s p (vfs ! k)"
  shows "nv_rest p n ∙ s ⦃λr t. sstep s p {} t ∧
     (r = Result () ⟶ (∃tc. Suc (nv cs) ≤ tc ∧ solver_rep t p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)) ∧ rcaps t p (Suc (nv cs))) ∧
     (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have n1: "unat (n + 1) = Suc (nv cs)" by (subst unat_Suc2) (use n nb in ‹auto simp: unat_minus_one_word›)
  show ?thesis
    unfolding nv_rest_def nv_hh nv_hi
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF trail_reserve[OF rep, unfolded ivname.simps]])
    apply (elim disjE conjE)
     prefer 2
     subgoal (* trail reserve failed *)
       apply simp
       apply runs_to_vcg
       apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"]])
       by clarsimp
    subgoal premises P1 for r t1
    proof -
      define tc where "tc = unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t1 (ivp p ITrail)))"
      let ?c1 = "cs⦇tcap := tc⦈"
      have r1: "solver_rep t1 p ?c1" and tc: "Suc (nv cs) ≤ tc" and st1: "sstep s p {} t1"
        using P1 n1 by (simp_all add: tc_def)
      have c51: "∀k<5. Suc (nv cs) ≤ icapv t1 p (vfs ! k)"
        by (rule caps5_pfr[OF P1(5) ci_ne(1) c5])
      have na1: "nv ?c1 ≤ length (act ?c1)" using na by simp
      show ?thesis
        apply (simp add: P1(1))
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF hh_reserve[OF r1 na1, folded nv_hh]])
        apply (elim disjE conjE)
         prefer 2
      subgoal
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF solver_fail'_solver[OF r1, where X="{}"]])
        using st1 by (clarsimp; auto intro: sstep_trans)
        subgoal premises P2 for r2 t2
        proof -
          have r2: "solver_rep t2 p ?c1" and st2: "sstep s p {} t2" using P2 st1 by (auto intro: sstep_trans)
          have c52: "∀k<5. Suc (nv cs) ≤ icapv t2 p (vfs ! k)"
            by (rule caps5_pfr[OF P2(4) ci_ne(2) c51])
          have lh2: "length (hix ?c1) = nv ?c1" "nv ?c1 < 2147483645" "unat n = nv ?c1" using lh nb n by simp_all
          show ?thesis
            apply (simp add: P2(1))
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF hi_grow[OF r2 na1 lh2, folded nv_hi]])
            apply (elim exE conjE)
            subgoal premises P3 for r3 t3 v3
            proof (cases "v3 = 0")
              case True
              have t3: "t3 = t2" using P3(3) True by simp
              show ?thesis
                apply (simp add: P3(1) True t3)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF solver_fail'_solver[OF r2, where X="{}"]])
                using st2 by (clarsimp; auto intro: sstep_trans)
            next
              case False
              let ?c2 = "cs⦇tcap := tc, hix := hix cs @ [-1]⦈"
              have r3: "solver_rep t3 p ?c2" and st3: "sstep s p {} t3" and pf3: "pfr p CHp t2 t3"
                using P3(2) False st2 by (auto intro: sstep_trans)
              have c53: "∀k<5. Suc (nv cs) ≤ icapv t3 p (vfs ! k)" by (rule caps5_pfr[OF pf3 ci_ne(2) c52])
              show ?thesis
                apply (simp add: P3(1) False)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF cvec_reserve[OF r3, of CReasons, unfolded cvname.simps]])
                apply (elim disjE conjE)
                 prefer 2
                 subgoal
                   apply simp
                   apply runs_to_vcg
                   apply (rule runs_to_weaken[OF solver_fail'_solver[OF r3, where X="{}"]])
                   using st3 by (clarsimp; auto intro: sstep_trans)
                subgoal premises P4 for r4 t4
                proof -
                  have r4: "solver_rep t4 p ?c2" and st4: "sstep s p {} t4" using P4 st3 by (auto intro: sstep_trans)
                  have c54: "∀k<5. Suc (nv cs) ≤ icapv t4 p (vfs ! k)" by (rule caps5_pfr[OF P4(5) ci_ne(3) c53])
                  have rc4: "Suc (nv cs) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t4 (cvp p CReasons)))"
                    using P4(3) n1 by simp
                  show ?thesis
                    apply (simp add: P4(1))
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF act_reserve[OF r4]])
                    apply (elim disjE conjE)
                     prefer 2
                     subgoal
                       apply simp
                       apply runs_to_vcg
                       apply (rule runs_to_weaken[OF solver_fail'_solver[OF r4, where X="{}"]])
                       using st4 by (clarsimp; auto intro: sstep_trans)
                    subgoal premises P5 for r5 t5
                    proof -
                      have r5: "solver_rep t5 p ?c2" and st5: "sstep s p {} t5" using P5 st4 by (auto intro: sstep_trans)
                      have c55: "∀k<5. Suc (nv cs) ≤ icapv t5 p (vfs ! k)" by (rule caps5_pfr[OF P5(5) ci_ne(4) c54])
                      have rc5: "Suc (nv cs) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t5 (cvp p CReasons)))"
                        using rc4 pfr_cvec[OF P5(5), of CReasons, unfolded cvname.simps] by simp
                      have ra5: "Suc (nv cs) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t5 (sact p)))"
                        using P5(3) n1 by simp
                      have w2: "unat (2 * n + 2) = 2 * Suc (nv cs)" using n nb by (simp add: unat_word_ariths)
                      show ?thesis
                        apply (simp add: P5(1))
                        apply runs_to_vcg
                        apply (rule runs_to_weaken[OF wl_reserve[OF r5]])
                        apply (elim disjE conjE)
                         prefer 2
                         subgoal
                           apply simp
                           apply runs_to_vcg
                           apply (rule runs_to_weaken[OF solver_fail'_solver[OF r5, where X="{}"]])
                           using st5 by (clarsimp; auto intro: sstep_trans)
                        subgoal premises P6 for r6 t6
                        proof -
                          have r6: "solver_rep t6 p ?c2" and st6: "sstep s p {} t6" using P6 st5 by (auto intro: sstep_trans)
                          have "rcaps t6 p (Suc (nv cs))"
                            unfolding rcaps_def using caps5_pfr[OF P6(5) ci_ne(5) c55] rc5 ra5 P6(3) w2
                              pfr_cvec[OF P6(5), of CReasons, unfolded cvname.simps] pfr_act[OF P6(5)] by simp
                          then show ?thesis
                            apply (simp add: P6(1))
                            apply runs_to_vcg
                            using r6 st6 tc by auto
                        qed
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
    done
qed


section ‹The random initial activity (lines 147-152)›

lemma rcaps_cong:
  "heap_MsIntVec_C t = heap_MsIntVec_C s ⟹ heap_MsCRefVec_C t = heap_MsCRefVec_C s ⟹
   heap_MsRealVec_C t = heap_MsRealVec_C s ⟹ heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ⟹
   rcaps t p m = rcaps s p m"
  by (simp add: rcaps_def)

lemma addr_eq_refl: "addr_eq x x"
  by (simp add: addr_eq_def)

lemma addr_eq_seed: "addr_eq (random_seed_C_update g x) y = addr_eq x y"
  by (simp add: addr_eq_def)

lemma addr_eq_ded: "addr_eq (heap_MsSolver_C (dedicated_heap_MsSolver_C_update f s) p) (heap_MsSolver_C s p)"
  by (simp add: addr_eq_def heap_MsSolver_C_def heap_MsArena_C_def heap_MsHeap_C_def heap_MsWatchListVec_C_def)

lemma solver_random'_vh:
  assumes v: "IS_VALID(MsSolver_C) s p" "IS_VALID(MsReal_C) s c"
  shows "solver_random' p c ∙ s ⦃λr t. r = Result 1 ⟶ heap_MsIntVec_C t = heap_MsIntVec_C s ∧
     heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧ heap_MsRealVec_C t = heap_MsRealVec_C s ∧
     heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)⦄"
  unfolding solver_random'_def solver_fail'_def
  apply runs_to_vcg
  using v apply (simp_all add: heap_MsSolver_C_map_keep addr_eq_refl addr_eq_seed addr_eq_ded heap_MsWatchListVec_C_def)
  done


lemma nv_rnd_spec:
  assumes rep: "solver_rep s p c" and v: "IS_VALID(MsReal_C) s a" and l: "xloc s p (ptr_span a)" and rc: "rcaps s p m"
  shows "nv_rnd p a ∙ s ⦃λr t. sstep s p (ptr_span a) t ∧ (∀x∈ptr_span a. heap_typing t x = heap_typing s x) ∧
     (r = Result () ⟶ (∃sd. solver_rep t p (c⦇cfg := (cfg c)⦇random_seed := sd⦈⦈)) ∧ rcaps t p m) ∧
     (∀e. r = Exn e ⟶ e = 0 ∧ Dead t p)⦄"
proof -
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  show ?thesis
    unfolding nv_rnd_def
    apply runs_to_vcg
    subgoal by (rule vp)
    subgoal
      apply (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF solver_random'_spec[OF rep v l] solver_random'_vh[OF vp v]]]])
      subgoal premises P for r t
      proof -
        have rp: "rnd_post s p c a r t" and vh: "r = Result 1 ⟶ heap_MsIntVec_C t = heap_MsIntVec_C s ∧
            heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧ heap_MsRealVec_C t = heap_MsRealVec_C s ∧
            heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)" using P by auto
        have st: "sstep s p (ptr_span a) t" and ty: "∀x∈ptr_span a. heap_typing t x = heap_typing s x"
          using rp by (simp_all add: rnd_post_def)
        consider (ok) sd where "r = Result 1" "solver_rep t p (c⦇cfg := (cfg c)⦇random_seed := sd⦈⦈)"
          | (bad) "r = Result 0" "Dead t p"
          using rp unfolding rnd_post_def by blast
        then show ?thesis
        proof cases
          case bad
          show ?thesis
            apply (simp add: bad(1))
            apply runs_to_vcg
            using st ty bad by auto
        next
          case ok
          have rc1: "rcaps t p m" using rc vh ok(1) rcaps_cong[of t s p m] by simp
          have xl: "xloc t p (ptr_span a)" by (rule xloc_step[OF st l ty])
          have dj: "ptr_span a ∩ sfp t p = {}" using xl by (auto simp: xloc_def)
          note w = real_cell_write[OF ok(2) dj]
          have rc2: "rcaps (heap_MsReal_C_update (λh. h(a := y)) t) p m" for y
            using rc1 rcaps_cong[of "heap_MsReal_C_update (λh. h(a := y)) t" t p m] by (simp add: heap_MsWatchListVec_C_def)
          show ?thesis
            apply (simp add: ok(1))
            apply runs_to_vcg
            using w sstep_trans_xloc[OF st _ subset_refl xl] ty rc2 ok(2) by auto
        qed
      qed
      done
    subgoal using rep by (intro exI[of _ "random_seed (cfg c)"]) simp
    subgoal by (rule rc)
    done
qed


section ‹The two new watch lists (lines 153-158)›

definition wspare :: "lifted_globals ⇒ MsSolver_C ptr ⇒ nat ⇒ bool" where
  "wspare u p k ≡ MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) k)) = NULL ∧
      MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent u (swl p) k)) = 0 ∧
      MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C u (ent u (swl p) k)) = 0 ∧
      MsWatchList_C.dirty_C (heap_MsWatchList_C u (wdata u (swl p) +⇩p int k)) = 0"

lemma wcells_ne:
  assumes rep: "solver_rep s p cs"
    and k: "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
           "j < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))" "k ≠ j"
  shows "wdata s (swl p) +⇩p int k ≠ wdata s (swl p) +⇩p int j ∧ ent s (swl p) k ≠ ent s (swl p) j"
proof -
  obtain Ls where ls: "wlist.rep s (swl p) Ls" using wl_rep_wlist[OF solver_rep_wl[OF rep]] by blast
  have d: "ptr_span (wdata s (swl p) +⇩p int k) ∩ ptr_span (wdata s (swl p) +⇩p int j) = {}"
    by (rule root_cells_disj[OF wlist.rep_cells[OF ls] wlist.rep_bound[OF ls] k])
  have e: "ptr_span (ent s (swl p) k) ∩ ptr_span (ent s (swl p) j) = {}" using d wlist_entries_span by blast
  show ?thesis using d e by (metis Int_absorb empty_iff ptr_span_self)
qed

lemma winit_step:
  assumes rep: "solver_rep s p cs"
      and k: "wsize s (swl p) ≤ k" "k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  shows "ms_watcher_vec_init' (ent s (swl p) k) ∙ s ⦃λr t. solver_rep t p cs ∧ sstep s p {} t ∧
     heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p) ∧
     MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent s (swl p) k)) = NULL ∧
     MsWatcherVec_C.size_C (heap_MsWatcherVec_C t (ent s (swl p) k)) = 0 ∧
     MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t (ent s (swl p) k)) = 0 ∧
     (∀q. q ≠ ent s (swl p) k ⟶ heap_MsWatcherVec_C t q = heap_MsWatcherVec_C s q) ∧
     (∀c. MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = MsWatchList_C.dirty_C (heap_MsWatchList_C s c)) ∧
     heap_MsIntVec_C t = heap_MsIntVec_C s ∧ heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧
     heap_MsRealVec_C t = heap_MsRealVec_C s⦄"
proof -
  let ?c = "wdata s (swl p) +⇩p int k" let ?e = "ent s (swl p) k"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  obtain Ls where ls: "wlist.rep s (swl p) Ls" using wl_rep_wlist[OF r] by blast
  have rc: "root_ptr_valid (heap_typing s) ?c" using wlist.rep_cells[OF ls] k by simp
  have "IS_VALID(MsWatchList_C) s ?c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  then have v: "IS_VALID(MsWatcherVec_C) s ?e"
    by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
  show ?thesis
    unfolding ms_watcher_vec_init'_def
    apply runs_to_vcg
    subgoal by (rule v)
    subgoal by (rule solver_rep_wvec_upd_spare[OF rep k, THEN conjunct1]) (simp add: fun_upd_apply)
    subgoal by (rule solver_rep_wvec_upd_spare[OF rep k, THEN conjunct2]) (simp add: fun_upd_apply)
    subgoal by (simp add: heap_MsWatchList_C_def)
    done
qed


lemma dirty_map_other:
  "c' ≠ c ⟹ MsWatchList_C.dirty_C (heap_MsWatchList_C (heap_MsWatchList_C_map c f s) c') = MsWatchList_C.dirty_C (heap_MsWatchList_C s c')"
  by (simp add: heap_MsWatchList_C_map_def heap_MsWatchList_C_def upd_fun_def)

lemma wl_map_vh:
  "heap_MsIntVec_C (heap_MsWatchList_C_map c f s) = heap_MsIntVec_C s"
  "heap_MsCRefVec_C (heap_MsWatchList_C_map c f s) = heap_MsCRefVec_C s"
  "heap_MsRealVec_C (heap_MsWatchList_C_map c f s) = heap_MsRealVec_C s"
  by (simp_all add: heap_MsWatchList_C_map_def)

definition winv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ nat ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "winv s p c N i u ≡ 2 * N ≤ unat i ∧ unat i ≤ 2 * Suc N ∧ solver_rep u p c ∧ sstep s p {} u ∧
     heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C s (swl p) ∧
     (∀k. 2 * N ≤ k ∧ k < unat i ⟶ wspare u p k) ∧
     heap_MsIntVec_C u = heap_MsIntVec_C s ∧ heap_MsCRefVec_C u = heap_MsCRefVec_C s ∧
     heap_MsRealVec_C u = heap_MsRealVec_C s"

lemma nv_wloop_spec:
  assumes rep: "solver_rep s p c" and lw: "length (cst.wl c) = 2 * N" and n: "unat n = N" and nb: "N < 1073741823"
    and cap: "2 * Suc N ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  shows "nv_wloop (wdata s (swl p)) n ∙ s ⦃λr u. ∃i. r = Result i ∧ winv s p c N i u ∧ unat i = 2 * Suc N⦄"
proof -
  have u2: "unat (2 * n + 2) = 2 * Suc N" and u0: "unat (2 * n) = 2 * N" using n nb by (simp_all add: unat_word_ariths)
  show ?thesis
    unfolding nv_wloop_def
    apply (rule runs_to_whileLoop_res'[where I="winv s p c N" and R="measure (λ(i, u). 2 * Suc N - unat i)"])
    subgoal by simp
    subgoal using rep u0 by (auto simp: winv_def)
    subgoal for i u using u2 by (auto simp: winv_def word_less_nat_alt)
    subgoal premises P for i u
    proof -
      have inv: "winv s p c N i u" and ci: "i < 2 * n + 2" using P by auto
      let ?k = "unat i"
      have kb: "2 * N ≤ ?k" "?k < 2 * Suc N" using inv ci u2 by (auto simp: winv_def word_less_nat_alt)
      have ru: "solver_rep u p c" and stu: "sstep s p {} u" and wv: "heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C s (swl p)"
        and sp: "∀k. 2 * N ≤ k ∧ k < ?k ⟶ wspare u p k"
        and vh: "heap_MsIntVec_C u = heap_MsIntVec_C s" "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsRealVec_C u = heap_MsRealVec_C s"
        using inv by (simp_all add: winv_def)
      have ws: "wsize u (swl p) = 2 * N" using wl_rep_len[OF solver_rep_wl[OF ru]] lw by simp
      have kc: "?k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C u (swl p)))" using kb cap wv by simp
      have ui: "uint i = int ?k" by (rule uint_nat)
      have i1: "unat (i + 1) = Suc ?k" by (rule unat_Suc2) (use kb nb in ‹auto simp: unat_minus_one_word›)
      show ?thesis
        unfolding ui wv[symmetric]
        apply runs_to_vcg
        subgoal
        proof -
          obtain Ls where ls: "wlist.rep u (swl p) Ls" using wl_rep_wlist[OF solver_rep_wl[OF ru]] by blast
          have "root_ptr_valid (heap_typing u) (wdata u (swl p) +⇩p uint i)" using wlist.rep_cells[OF ls] kc unfolding ui by blast
          then show ?thesis by (rule core.root_ptr_valid_ptr_valid)
        qed
        apply (rule runs_to_weaken[OF winit_step[OF ru _ kc]])
        subgoal using ws kb by simp
        subgoal premises Q for r t
        proof -
          let ?e = "ent u (swl p) ?k" and ?c = "wdata u (swl p) +⇩p int ?k"
          have rt: "solver_rep t p c" and st1: "sstep u p {} t"
            and wv1: "heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C u (swl p)"
            and e: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C t ?e) = NULL"
                   "MsWatcherVec_C.size_C (heap_MsWatcherVec_C t ?e) = 0"
                   "MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t ?e) = 0"
            and oth: "∀q. q ≠ ?e ⟶ heap_MsWatcherVec_C t q = heap_MsWatcherVec_C u q"
            and dt: "∀c. MsWatchList_C.dirty_C (heap_MsWatchList_C t c) = MsWatchList_C.dirty_C (heap_MsWatchList_C u c)"
            and vh1: "heap_MsIntVec_C t = heap_MsIntVec_C u" "heap_MsCRefVec_C t = heap_MsCRefVec_C u"
                     "heap_MsRealVec_C t = heap_MsRealVec_C u"
            using Q by simp_all
          have kt: "wsize t (swl p) ≤ ?k" "?k < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t (swl p)))"
            using ws kb kc wv1 by simp_all
          note dw = solver_rep_wl_spare_dirty_write[OF rt kt, of 0, unfolded wv1]
          let ?t = "heap_MsWatchList_C_map ?c (λ_. MsWatchList_C.dirty_C_update (λ_. 0) (heap_MsWatchList_C t ?c)) t"
          have r2: "solver_rep ?t p c" and st2: "sstep t p {} ?t" and wv2: "heap_MsWatchListVec_C ?t (swl p) = heap_MsWatchListVec_C u (swl p)"
            and hv2: "heap_MsWatcherVec_C ?t = heap_MsWatcherVec_C t" and d2: "MsWatchList_C.dirty_C (heap_MsWatchList_C ?t ?c) = 0"
            using dw wv1 by simp_all
          have spare: "wspare ?t p k'" if k': "2 * N ≤ k'" "k' < Suc ?k" for k'
          proof (cases "k' = ?k")
            case True
            then show ?thesis using e hv2 d2 wv2 by (simp add: wspare_def)
          next
            case False
            have kk: "k' < ?k" using k' False by simp
            have k'c: "k' < unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C u (swl p)))" using kk kc by simp
            note ne = wcells_ne[OF ru k'c kc False]
            have "wspare u p k'" using sp k'(1) kk by blast
            then show ?thesis
              using ne oth hv2 wv2 dt dirty_map_other[of "wdata u (swl p) +⇩p int k'" ?c] by (simp add: wspare_def)
          qed
          have eqc: "wdata s (swl p) +⇩p uint i = ?c" using wv unfolding ui by simp
          show ?thesis
            unfolding eqc
            apply clarsimp
            apply runs_to_vcg
            unfolding winv_def
            using kb i1 r2 sstep_trans[OF stu sstep_trans[OF st1 st2]] wv2 wv spare vh vh1 wl_map_vh by auto
        qed
        done
    qed
    done
qed


lemma nv_winit_spec:
  assumes rep: "solver_rep s p c" and lw: "length (cst.wl c) = 2 * N" and n: "unat n = N" and nb: "N < 1073741823"
    and cap: "2 * Suc N ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s (swl p)))"
  shows "nv_winit p n ∙ s ⦃λr t. r = Result () ∧ solver_rep t p (c⦇cst.wl := cst.wl c @ [([], False), ([], False)]⦈) ∧
     sstep s p {} t ∧ heap_MsIntVec_C t = heap_MsIntVec_C s ∧ heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧
     heap_MsRealVec_C t = heap_MsRealVec_C s⦄"
proof -
  have u2: "unat (2 * n + 2) = 2 * Suc N" using n nb by (simp add: unat_word_ariths)
  show ?thesis
    unfolding nv_winit_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF nv_wloop_spec[OF rep lw n nb cap]])
    subgoal premises P for r u
    proof -
      obtain i where ri: "r = Result i" and inv: "winv s p c N i u" and iu: "unat i = 2 * Suc N" using P by blast
      have ru: "solver_rep u p c" and stu: "sstep s p {} u" and wv: "heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C s (swl p)"
        and sp: "∀k. 2 * N ≤ k ∧ k < 2 * Suc N ⟶ wspare u p k"
        and vh: "heap_MsIntVec_C u = heap_MsIntVec_C s" "heap_MsCRefVec_C u = heap_MsCRefVec_C s" "heap_MsRealVec_C u = heap_MsRealVec_C s"
        using inv iu by (simp_all add: winv_def)
      have m: "length (cst.wl c) ≤ unat (2 * n + 2)"
              "unat (2 * n + 2) ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C u (swl p)))"
        using lw u2 cap wv by simp_all
      have spare: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) k)) = NULL ∧
          MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent u (swl p) k)) = 0 ∧
          MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C u (ent u (swl p) k)) = 0 ∧
          MsWatchList_C.dirty_C (heap_MsWatchList_C u (wdata u (swl p) +⇩p int k)) = 0"
        if "length (cst.wl c) ≤ k" "k < unat (2 * n + 2)" for k
        using sp that lw u2 by (simp add: wspare_def)
      note ext = solver_rep_wl_size_ext[OF ru m spare]
      have rp: "replicate (unat (2 * n + 2) - length (cst.wl c)) ([], False) = [([], False), ([], False)]"
        using u2 lw by (simp add: numeral_2_eq_2)
      have vh2: "heap_MsIntVec_C (heap_MsSolver_C_map p (λ_. watches_C_update g (heap_MsSolver_C u p)) u) = heap_MsIntVec_C u"
        "heap_MsCRefVec_C (heap_MsSolver_C_map p (λ_. watches_C_update g (heap_MsSolver_C u p)) u) = heap_MsCRefVec_C u"
        "heap_MsRealVec_C (heap_MsSolver_C_map p (λ_. watches_C_update g (heap_MsSolver_C u p)) u) = heap_MsRealVec_C u" for g
        by (simp_all add: solver_map_wlv heap_MsWatchListVec_C_map_def)
      show ?thesis
        apply (simp add: ri)
        apply runs_to_vcg
        using ext[unfolded rp] sstep_trans[OF stu] vh vh2 by auto
    qed
    done
qed


section ‹The new entries and sizes (lines 159-167)›

lemma cell_ne: "ptr_val a ∈ X ⟹ ptr_val b ∈ Y ⟹ X ∩ Y = {} ⟹ a ≠ b"
  by blast

lemma icell_in:
  assumes rep: "solver_rep s p c" and k: "N < icapv s p f"
  shows "ptr_val (ivcell s p f (int N)) ∈ cfp s p (CI f)"
proof -
  have "ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s (ivp p f)) +⇩p int N) ∈ int.blk s (ivp p f)"
    using int.rep_cell_span[OF k] ptr_span_self by blast
  then show ?thesis by (simp add: int.fp_def)
qed

lemma rcell_in:
  assumes rep: "solver_rep s p c" and k: "N < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p f)))"
  shows "ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int N) ∈ cfp s p (CC f)"
proof -
  have "ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p int N) ∈ cref.blk s (cvp p f)"
    using cref.rep_cell_span[OF k] ptr_span_self by blast
  then show ?thesis by (simp add: cref.fp_def)
qed

definition nvE :: "lifted_globals ⇒ MsSolver_C ptr ⇒ 8 word ⇒ 64 word ⇒ MsReal_C ptr ⇒ lifted_globals" where
  "nvE s p sg n ap ≡
     heap_MsReal_C_update (λa. a(MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n := a ap))
      (heap_w32_update (λa. a(MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n := 0xFFFFFFFF))
       (heap_w32_update (λa. a(ivcell s p ISeen (uint n) := 0))
        (heap_w32_update (λa. a(ivcell s p ILevels (uint n) := 0))
         (heap_w32_update (λa. a(ivcell s p IDecision (uint n) := 0))
          (heap_w32_update (λa. a(ivcell s p IPolarity (uint n) := UCAST(8 → 32) sg))
           (heap_w32_update (λa. a(ivcell s p IAssigns (uint n) := 2)) s))))))"

lemma nv_elems_wp:
  assumes v: "IS_VALID(32 word) s (ivcell s p IAssigns (uint n))" "IS_VALID(32 word) s (ivcell s p IPolarity (uint n))"
     "IS_VALID(32 word) s (ivcell s p IDecision (uint n))" "IS_VALID(32 word) s (ivcell s p ILevels (uint n))"
     "IS_VALID(32 word) s (ivcell s p ISeen (uint n))"
     "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n)"
     "IS_VALID(MsReal_C) s (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n)"
    and Q: "Q (Result ()) (nvE s p sg n ap)"
  shows "nv_elems p sg n ap ∙ s ⦃Q⦄"
  unfolding nv_elems_def
  apply runs_to_vcg
  using v apply simp_all
  using Q by (simp add: nvE_def comp_def)

lemma ispare_w:
  fixes y :: "32 word"
  assumes r: "solver_rep u p c" and h: "heap_MsIntVec_C u = heap_MsIntVec_C s" and l: "length (iget f c) ≤ N"
    and k: "N < icapv s p f" and n: "unat n = N"
  shows "IS_VALID(32 word) u (ivcell s p f (uint n)) ∧
         solver_rep (heap_w32_update (λa. a(ivcell s p f (uint n) := y)) u) p c ∧
         sstep u p {} (heap_w32_update (λa. a(ivcell s p f (uint n) := y)) u)"
proof -
  have un: "uint n = int N" using n by (simp add: uint_nat)
  show ?thesis
    using solver_rep_ivec_spare[OF r, where k="uint n" and f=f and y=y] l k h un by simp
qed

lemma cspare_w:
  fixes y :: "32 word"
  assumes r: "solver_rep u p c" and h: "heap_MsCRefVec_C u = heap_MsCRefVec_C s" and l: "length (cget f c) ≤ N"
    and k: "N < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p f)))" and n: "unat n = N"
  shows "IS_VALID(32 word) u (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p uint n) ∧
         solver_rep (heap_w32_update (λa. a(MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p uint n := y)) u) p c ∧
         sstep u p {} (heap_w32_update (λa. a(MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p uint n := y)) u)"
proof -
  have un: "uint n = int N" using n by (simp add: uint_nat)
  show ?thesis
    using solver_rep_cvec_spare[OF r, where k="uint n" and f=f and y=y] l k h un by simp
qed

lemma aspare_w:
  fixes y :: MsReal_C
  assumes r: "solver_rep u p c" and h: "heap_MsRealVec_C u = heap_MsRealVec_C s" and l: "length (act c) ≤ N"
    and k: "N < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))" and n: "unat n = N"
  shows "IS_VALID(MsReal_C) u (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n) ∧
         solver_rep (heap_MsReal_C_update (λa. a(MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n := y)) u) p c ∧
         sstep u p {} (heap_MsReal_C_update (λa. a(MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n := y)) u)"
proof -
  have un: "uint n = int N" using n by (simp add: uint_nat)
  show ?thesis
    using solver_rep_act_spare[OF r, where k="uint n" and y=y] l k h un by simp
qed

lemma nv_elems_spec:
  fixes n :: "64 word"
  assumes rep: "solver_rep s p c" and n: "unat n = nv c"
    and ln: "length (pol c) = nv c" "length (dec c) = nv c" "length (lvl c) = nv c" "length (seen c) = nv c"
            "length (rsn c) = nv c" "length (act c) = nv c"
    and c5: "∀k<5. Suc (nv c) ≤ icapv s p (vfs ! k)"
    and cr: "Suc (nv c) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p CReasons)))"
    and ca: "Suc (nv c) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))"
  shows "nv_elems p sg n ap ∙ s ⦃λr t. r = Result () ∧ solver_rep t p c ∧ sstep s p {} t ∧
      heap_MsIntVec_C t = heap_MsIntVec_C s ∧ heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧
      heap_MsRealVec_C t = heap_MsRealVec_C s ∧
      heap_w32 t (ivcell s p IAssigns (uint n)) = 2 ∧ heap_w32 t (ivcell s p IPolarity (uint n)) = UCAST(8 → 32) sg ∧
      heap_w32 t (ivcell s p IDecision (uint n)) = 0 ∧ heap_w32 t (ivcell s p ILevels (uint n)) = 0 ∧
      heap_w32 t (ivcell s p ISeen (uint n)) = 0 ∧
      heap_w32 t (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n) = 0xFFFFFFFF ∧
      heap_MsReal_C t (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n) = heap_MsReal_C s ap⦄"
proof -
  let ?N = "nv c"
  have un: "uint n = int ?N" using n by (simp add: uint_nat)
  have cA: "?N < icapv s p IAssigns" and cP: "?N < icapv s p IPolarity" and cD: "?N < icapv s p IDecision"
    and cL: "?N < icapv s p ILevels" and cS: "?N < icapv s p ISeen"
    using c5 spec[OF c5, of 0] spec[OF c5, of 1] spec[OF c5, of 2] spec[OF c5, of 3] spec[OF c5, of 4]
    by (simp_all add: numeral_eq_Suc)
  have inA: "ptr_val (ivcell s p IAssigns (uint n)) ∈ cfp s p (CI IAssigns)" using icell_in[OF rep cA] un by simp
  have inP: "ptr_val (ivcell s p IPolarity (uint n)) ∈ cfp s p (CI IPolarity)" using icell_in[OF rep cP] un by simp
  have inD: "ptr_val (ivcell s p IDecision (uint n)) ∈ cfp s p (CI IDecision)" using icell_in[OF rep cD] un by simp
  have inL: "ptr_val (ivcell s p ILevels (uint n)) ∈ cfp s p (CI ILevels)" using icell_in[OF rep cL] un by simp
  have inS: "ptr_val (ivcell s p ISeen (uint n)) ∈ cfp s p (CI ISeen)" using icell_in[OF rep cS] un by simp
  have inR: "ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n) ∈ cfp s p (CC CReasons)"
    using rcell_in[OF rep, of ?N CReasons] cr un by simp
  have ne_AP: "ivcell s p IAssigns (uint n) ≠ ivcell s p IPolarity (uint n)"
    by (rule cell_ne[OF inA inP solver_rep_cfp_disj[OF rep]]) simp
  have ne_AD: "ivcell s p IAssigns (uint n) ≠ ivcell s p IDecision (uint n)"
    by (rule cell_ne[OF inA inD solver_rep_cfp_disj[OF rep]]) simp
  have ne_AL: "ivcell s p IAssigns (uint n) ≠ ivcell s p ILevels (uint n)"
    by (rule cell_ne[OF inA inL solver_rep_cfp_disj[OF rep]]) simp
  have ne_AS: "ivcell s p IAssigns (uint n) ≠ ivcell s p ISeen (uint n)"
    by (rule cell_ne[OF inA inS solver_rep_cfp_disj[OF rep]]) simp
  have ne_AR: "ivcell s p IAssigns (uint n) ≠ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n"
    by (rule cell_ne[OF inA inR solver_rep_cfp_disj[OF rep]]) simp
  have ne_PD: "ivcell s p IPolarity (uint n) ≠ ivcell s p IDecision (uint n)"
    by (rule cell_ne[OF inP inD solver_rep_cfp_disj[OF rep]]) simp
  have ne_PL: "ivcell s p IPolarity (uint n) ≠ ivcell s p ILevels (uint n)"
    by (rule cell_ne[OF inP inL solver_rep_cfp_disj[OF rep]]) simp
  have ne_PS: "ivcell s p IPolarity (uint n) ≠ ivcell s p ISeen (uint n)"
    by (rule cell_ne[OF inP inS solver_rep_cfp_disj[OF rep]]) simp
  have ne_PR: "ivcell s p IPolarity (uint n) ≠ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n"
    by (rule cell_ne[OF inP inR solver_rep_cfp_disj[OF rep]]) simp
  have ne_DL: "ivcell s p IDecision (uint n) ≠ ivcell s p ILevels (uint n)"
    by (rule cell_ne[OF inD inL solver_rep_cfp_disj[OF rep]]) simp
  have ne_DS: "ivcell s p IDecision (uint n) ≠ ivcell s p ISeen (uint n)"
    by (rule cell_ne[OF inD inS solver_rep_cfp_disj[OF rep]]) simp
  have ne_DR: "ivcell s p IDecision (uint n) ≠ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n"
    by (rule cell_ne[OF inD inR solver_rep_cfp_disj[OF rep]]) simp
  have ne_LS: "ivcell s p ILevels (uint n) ≠ ivcell s p ISeen (uint n)"
    by (rule cell_ne[OF inL inS solver_rep_cfp_disj[OF rep]]) simp
  have ne_LR: "ivcell s p ILevels (uint n) ≠ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n"
    by (rule cell_ne[OF inL inR solver_rep_cfp_disj[OF rep]]) simp
  have ne_SR: "ivcell s p ISeen (uint n) ≠ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n"
    by (rule cell_ne[OF inS inR solver_rep_cfp_disj[OF rep]]) simp
  show ?thesis
  proof (rule nv_elems_wp)
    define u1 where "u1 = heap_w32_update (λa. a(ivcell s p IAssigns (uint n) := 2)) s"
    define u2 where "u2 = heap_w32_update (λa. a(ivcell s p IPolarity (uint n) := UCAST(8 → 32) sg)) u1"
    define u3 where "u3 = heap_w32_update (λa. a(ivcell s p IDecision (uint n) := 0)) u2"
    define u4 where "u4 = heap_w32_update (λa. a(ivcell s p ILevels (uint n) := 0)) u3"
    define u5 where "u5 = heap_w32_update (λa. a(ivcell s p ISeen (uint n) := 0)) u4"
    define u6 where "u6 = heap_w32_update (λa. a(MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n := 0xFFFFFFFF)) u5"
    define u7 where "u7 = heap_MsReal_C_update (λa. a(MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n := a ap)) u6"
    have e7: "nvE s p sg n ap = u7" unfolding nvE_def u1_def u2_def u3_def u4_def u5_def u6_def u7_def ..
    have h: "heap_MsIntVec_C u1 = heap_MsIntVec_C s" "heap_MsIntVec_C u2 = heap_MsIntVec_C s"
      "heap_MsIntVec_C u3 = heap_MsIntVec_C s" "heap_MsIntVec_C u4 = heap_MsIntVec_C s"
      "heap_MsCRefVec_C u5 = heap_MsCRefVec_C s" "heap_MsRealVec_C u6 = heap_MsRealVec_C s"
      by (simp_all add: u1_def u2_def u3_def u4_def u5_def u6_def)
    have la: "length (iget IAssigns c) ≤ ?N" using solver_rep_nv[OF rep] by simp
    have li: "length (iget IPolarity c) ≤ ?N" "length (iget IDecision c) ≤ ?N" "length (iget ILevels c) ≤ ?N"
      "length (iget ISeen c) ≤ ?N" using ln by simp_all
    note w1 = ispare_w[OF rep refl la cA n, of 2, folded u1_def]
    note w2 = ispare_w[OF w1[THEN conjunct2, THEN conjunct1] h(1) li(1) cP n, of "UCAST(8 → 32) sg", folded u2_def]
    note w3 = ispare_w[OF w2[THEN conjunct2, THEN conjunct1] h(2) li(2) cD n, of 0, folded u3_def]
    note w4 = ispare_w[OF w3[THEN conjunct2, THEN conjunct1] h(3) li(3) cL n, of 0, folded u4_def]
    note w5 = ispare_w[OF w4[THEN conjunct2, THEN conjunct1] h(4) li(4) cS n, of 0, folded u5_def]
    have lr: "length (cget CReasons c) ≤ ?N" "?N < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p CReasons)))"
      using ln cr by simp_all
    note w6 = cspare_w[OF w5[THEN conjunct2, THEN conjunct1] h(5) lr n, where y="0xFFFFFFFF", folded u6_def]
    have lact: "length (act c) ≤ ?N" "?N < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))" using ln ca by simp_all
    note w7 = aspare_w[OF w6[THEN conjunct2, THEN conjunct1] h(6) lact n, where y="heap_MsReal_C u6 ap"]
    have e7': "heap_MsReal_C_update (λa. a(MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n := heap_MsReal_C u6 ap)) u6 = u7"
      unfolding u7_def by (cases u6) simp
    note w7 = w7[unfolded e7']
    have v0: "IS_VALID(32 word) s x = IS_VALID(32 word) u x" "IS_VALID(MsReal_C) s y = IS_VALID(MsReal_C) u y"
      if "u ∈ {u1, u2, u3, u4, u5, u6}" for u x y
      using that by (auto simp: u1_def u2_def u3_def u4_def u5_def u6_def)
    show "IS_VALID(32 word) s (ivcell s p IAssigns (uint n))" using w1 by simp
    show "IS_VALID(32 word) s (ivcell s p IPolarity (uint n))" using w2 v0(1)[of u1] by simp
    show "IS_VALID(32 word) s (ivcell s p IDecision (uint n))" using w3 v0(1)[of u2] by simp
    show "IS_VALID(32 word) s (ivcell s p ILevels (uint n))" using w4 v0(1)[of u3] by simp
    show "IS_VALID(32 word) s (ivcell s p ISeen (uint n))" using w5 v0(1)[of u4] by simp
    show "IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n)"
      using w6 v0(1)[of u5] by simp
    show "IS_VALID(MsReal_C) s (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n)"
      using w7 v0(2)[of u6] by simp
    have st: "sstep s p {} u7"
      using w1 w2 w3 w4 w5 w6 w7 by (meson sstep_trans)
    have vals: "heap_w32 u7 (ivcell s p IAssigns (uint n)) = 2" "heap_w32 u7 (ivcell s p IPolarity (uint n)) = UCAST(8 → 32) sg"
      "heap_w32 u7 (ivcell s p IDecision (uint n)) = 0" "heap_w32 u7 (ivcell s p ILevels (uint n)) = 0"
      "heap_w32 u7 (ivcell s p ISeen (uint n)) = 0"
      "heap_w32 u7 (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n) = 0xFFFFFFFF"
      "heap_MsReal_C u7 (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n) = heap_MsReal_C s ap"
      unfolding u7_def u6_def u5_def u4_def u3_def u2_def u1_def
      using ne_AP ne_AD ne_AL ne_AS ne_AR ne_PD ne_PL ne_PS ne_PR ne_DL ne_DS ne_DR ne_LS ne_LR ne_SR
      by (simp_all add: fun_upd_apply)
    have vh: "heap_MsIntVec_C u7 = heap_MsIntVec_C s" "heap_MsCRefVec_C u7 = heap_MsCRefVec_C s"
      "heap_MsRealVec_C u7 = heap_MsRealVec_C s"
      by (simp_all add: u1_def u2_def u3_def u4_def u5_def u6_def u7_def)
    show "Result () = Result () ∧ solver_rep (nvE s p sg n ap) p c ∧ sstep s p {} (nvE s p sg n ap) ∧
      heap_MsIntVec_C (nvE s p sg n ap) = heap_MsIntVec_C s ∧ heap_MsCRefVec_C (nvE s p sg n ap) = heap_MsCRefVec_C s ∧
      heap_MsRealVec_C (nvE s p sg n ap) = heap_MsRealVec_C s ∧
      heap_w32 (nvE s p sg n ap) (ivcell s p IAssigns (uint n)) = 2 ∧
      heap_w32 (nvE s p sg n ap) (ivcell s p IPolarity (uint n)) = UCAST(8 → 32) sg ∧
      heap_w32 (nvE s p sg n ap) (ivcell s p IDecision (uint n)) = 0 ∧
      heap_w32 (nvE s p sg n ap) (ivcell s p ILevels (uint n)) = 0 ∧
      heap_w32 (nvE s p sg n ap) (ivcell s p ISeen (uint n)) = 0 ∧
      heap_w32 (nvE s p sg n ap) (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n) = 0xFFFFFFFF ∧
      heap_MsReal_C (nvE s p sg n ap) (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n) = heap_MsReal_C s ap"
      unfolding e7 using w7 st vals vh by simp
  qed
qed


definition nvx :: "nat ⇒ cst ⇒ int ⇒ cst" where
  "nvx k c sv ≡ c⦇nv := if 0 < k then Suc (nv c) else nv c, ass := if 0 < k then ass c @ [2] else ass c,
     pol := if 1 < k then pol c @ [sv] else pol c, dec := if 2 < k then dec c @ [0] else dec c,
     seen := if 3 < k then seen c @ [0] else seen c, lvl := if 4 < k then lvl c @ [0] else lvl c⦈"

definition nvval :: "8 word ⇒ nat ⇒ 32 word" where
  "nvval sg k ≡ if k = 1 then UCAST(8 → 32) sg else if k = 0 then 2 else 0"

lemma size_step:
  fixes n :: "64 word"
  assumes r: "solver_rep u p (nvx k c (sint (UCAST(8 → 32) sg)))" and k: "k < 5" and n: "unat n = nv c"
    and nb: "nv c < 1073741823"
    and ln: "length (ass c) = nv c" "length (pol c) = nv c" "length (dec c) = nv c" "length (lvl c) = nv c"
            "length (seen c) = nv c"
    and hv: "heap_MsIntVec_C u (ivp p (vfs ! k)) = heap_MsIntVec_C s (ivp p (vfs ! k))"
    and cp: "Suc (nv c) ≤ icapv s p (vfs ! k)"
    and hw: "heap_w32 u (ivcell s p (vfs ! k) (uint n)) = nvval sg k"
  shows "solver_rep (heap_MsIntVec_C_update (λh. h(ivp p (vfs ! k) := MsIntVec_C.size_C_update (λ_. n + 1) (h (ivp p (vfs ! k))))) u)
           p (nvx (Suc k) c (sint (UCAST(8 → 32) sg))) ∧
         sstep u p {} (heap_MsIntVec_C_update (λh. h(ivp p (vfs ! k) := MsIntVec_C.size_C_update (λ_. n + 1) (h (ivp p (vfs ! k))))) u)"
proof -
  let ?N = "nv c"
  have un: "uint n = int ?N" using n by (simp add: uint_nat)
  have n1: "unat (n + 1) = Suc ?N" by (subst unat_Suc2) (use n nb in ‹auto simp: unat_minus_one_word›)
  have "k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4" using k by linarith
  then show ?thesis
  proof (elim disjE)
    assume kk: "k = 0"
    show ?thesis
      using solver_rep_assigns_size_upd[OF r, of "λ_. n + 1"] hv hw cp n1 un ln kk solver_rep_nv[OF r]
      by (cases c) (simp add: nvx_def nvval_def)
  next
    assume kk: "k = 1"
    show ?thesis
      using solver_rep_ivec_size_upd[OF r, of IPolarity "λ_. n + 1"] hv hw cp n1 un ln kk solver_rep_nv[OF r]
      by (cases c) (simp add: nvx_def nvval_def)
  next
    assume kk: "k = 2"
    show ?thesis
      using solver_rep_ivec_size_upd[OF r, of IDecision "λ_. n + 1"] hv hw cp n1 un ln kk solver_rep_nv[OF r]
      by (cases c) (simp add: nvx_def nvval_def)
  next
    assume kk: "k = 3"
    show ?thesis
      using solver_rep_ivec_size_upd[OF r, of ISeen "λ_. n + 1"] hv hw cp n1 un ln kk solver_rep_nv[OF r]
      by (cases c) (simp add: nvx_def nvval_def)
  next
    assume kk: "k = 4"
    show ?thesis
      using solver_rep_ivec_size_upd[OF r, of ILevels "λ_. n + 1"] hv hw cp n1 un ln kk solver_rep_nv[OF r]
      by (cases c) (simp add: nvx_def nvval_def)
  qed
qed


definition szI :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ int ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "szI s p c sv i u ≡ unat i ≤ 5 ∧ solver_rep u p (nvx (unat i) c sv) ∧ sstep s p {} u ∧
     (∀j. unat i ≤ j ∧ j < 5 ⟶ heap_MsIntVec_C u (ivp p (vfs ! j)) = heap_MsIntVec_C s (ivp p (vfs ! j))) ∧
     heap_w32 u = heap_w32 s ∧ heap_MsReal_C u = heap_MsReal_C s ∧ heap_MsCRefVec_C u = heap_MsCRefVec_C s ∧
     heap_MsRealVec_C u = heap_MsRealVec_C s"

lemma rsn_upd_take:
  "length (rsn X) = N ⟹ rsn_update (λxs. take (Suc N) xs @ take (Suc N - length xs) [y]) X = X⦇rsn := rsn X @ [y]⦈"
  by (cases X) simp

lemma hiv_other: "q ≠ v ⟹ heap_MsIntVec_C (heap_MsIntVec_C_update (λh. h(v := g h)) u) q = heap_MsIntVec_C u q"
  by simp

lemma ivp_ne: "f ≠ g ⟹ ivp p f ≠ ivp p g"
  using fspan_disj[of "CI f" "CI g" p] ptr_span_self[of "ivp p f"] ptr_span_self[of "ivp p g"] by auto

lemma vfs_ne: "j < 5 ⟹ k < 5 ⟹ j ≠ k ⟹ vfs ! j ≠ vfs ! k"
  by (auto simp: less_Suc_eq numeral_eq_Suc)

lemma nv_sizes_spec:
  fixes n :: "64 word"
  assumes rep: "solver_rep s p c" and n: "unat n = nv c" and nb: "nv c < 1073741823"
    and ln: "length (pol c) = nv c" "length (dec c) = nv c" "length (lvl c) = nv c" "length (seen c) = nv c"
            "length (rsn c) = nv c" "length (act c) = nv c"
    and c5: "∀k<5. Suc (nv c) ≤ icapv s p (vfs ! k)"
    and cr: "Suc (nv c) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p CReasons)))"
    and ca: "Suc (nv c) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))"
    and hw: "∀k<5. heap_w32 s (ivcell s p (vfs ! k) (uint n)) = nvval sg k"
    and hr: "heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p CReasons)) +⇩p uint n) = 0xFFFFFFFF"
    and ha: "heap_MsReal_C s (MsRealVec_C.data_C (heap_MsRealVec_C s (sact p)) +⇩p uint n) = av"
  shows "nv_sizes p (nv_vecs p) n ∙ s ⦃λr t. r = Result () ∧ sstep s p {} t ∧
      solver_rep t p ((nvx 5 c (sint (UCAST(8 → 32) sg)))⦇rsn := rsn c @ [0xFFFFFFFF], act := act c @ [MsReal_C.bits_C av]⦈)⦄"
proof -
  let ?sv = "sint (UCAST(8 → 32) sg)"
  show ?thesis
    unfolding nv_sizes_def nv_five
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_res'[where I="szI s p c ?sv" and R="measure (λ(i, u). 5 - unat i)"])
    subgoal by simp
    subgoal using rep by (simp add: szI_def nvx_def)
    defer
    subgoal premises P for i u
    proof -
      have inv: "szI s p c ?sv i u" and ci: "i < 5" using P by auto
      let ?k = "unat i"
      have k5: "?k < 5" using ci by (simp add: word_less_nat_alt)
      have ru: "solver_rep u p (nvx ?k c ?sv)" and stu: "sstep s p {} u"
        and hv: "∀j. ?k ≤ j ∧ j < 5 ⟶ heap_MsIntVec_C u (ivp p (vfs ! j)) = heap_MsIntVec_C s (ivp p (vfs ! j))"
        and hw2: "heap_w32 u = heap_w32 s" and oth: "heap_MsReal_C u = heap_MsReal_C s" "heap_MsCRefVec_C u = heap_MsCRefVec_C s"
          "heap_MsRealVec_C u = heap_MsRealVec_C s"
        using inv by (simp_all add: szI_def)
      have la: "length (ass c) = nv c" using solver_rep_nv[OF rep] by simp
      have hvk: "heap_MsIntVec_C u (ivp p (vfs ! ?k)) = heap_MsIntVec_C s (ivp p (vfs ! ?k))" using hv k5 by blast
      have hwk: "heap_w32 u (ivcell s p (vfs ! ?k) (uint n)) = nvval sg ?k" using hw k5 hw2 by simp
      note st = size_step[OF ru k5 n nb la ln(1-4) hvk spec[OF c5, of ?k, THEN mp, OF k5] hwk]
      have i1: "unat (i + 1) = Suc ?k" by (rule unat_Suc2) (use k5 in ‹auto simp: unat_minus_one_word›)
      have vk: "IS_VALID(MsIntVec_C) u (ivp p (vfs ! ?k))" by (rule solver_ivp_valid[OF solver_rep_valid[OF ru]])
      show ?thesis
        unfolding nv_vecs_nth[OF k5]
        apply runs_to_vcg
        subgoal by (rule vk)
        subgoal by (rule ci)
        subgoal
          unfolding szI_def i1
        proof (intro conjI allI impI)
          fix j assume j: "Suc ?k ≤ j ∧ j < 5"
          have ne: "ivp p (vfs ! j) ≠ ivp p (vfs ! ?k)" by (rule ivp_ne, rule vfs_ne) (use j k5 in auto)
          have hj: "heap_MsIntVec_C u (ivp p (vfs ! j)) = heap_MsIntVec_C s (ivp p (vfs ! j))"
            by (rule hv[rule_format, OF conjI[OF Suc_leD[OF conjunct1[OF j]] conjunct2[OF j]]])
          show "heap_MsIntVec_C (heap_MsIntVec_C_update (λh. h(ivp p (vfs ! ?k) := MsIntVec_C.size_C_update (λ_. n + 1) (h (ivp p (vfs ! ?k))))) u)
                  (ivp p (vfs ! j)) = heap_MsIntVec_C s (ivp p (vfs ! j))"
            by (rule trans[OF hiv_other[OF ne] hj])
        qed (use st sstep_trans[OF stu] hw2 oth k5 in simp_all)
        subgoal using i1 k5 by simp
        done
    qed
    subgoal premises P for i u
    proof -
      have inv: "szI s p c ?sv i u" and ci: "¬ i < 5" using P by auto
      have i5: "unat i = 5" using inv ci by (simp add: szI_def word_less_nat_alt)
      let ?X = "nvx 5 c ?sv" and ?N = "nv c"
      have r5: "solver_rep u p ?X" and stu: "sstep s p {} u" and hw2: "heap_w32 u = heap_w32 s"
        and oth: "heap_MsReal_C u = heap_MsReal_C s" "heap_MsCRefVec_C u = heap_MsCRefVec_C s"
          "heap_MsRealVec_C u = heap_MsRealVec_C s"
        using inv i5 by (simp_all add: szI_def)
      have un: "uint n = int ?N" using n by (simp add: uint_nat)
      have n1: "unat (n + 1) = Suc ?N" by (subst unat_Suc2) (use n nb in ‹auto simp: unat_minus_one_word›)
      have lx: "length (act ?X) = ?N" "length (rsn ?X) = ?N" using ln by (simp_all add: nvx_def)
      note A = solver_rep_act_size_map[OF r5, of "λa. n + 1"]
      have A': "solver_rep (heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update (MsRealVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C u p)) u) p
                  (?X⦇act := act ?X @ [MsReal_C.bits_C av]⦈) ∧
                sstep u p {} (heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update (MsRealVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C u p)) u)"
        using A n1 lx ca oth ha un by simp
      let ?u6 = "heap_MsSolver_C_map p (λ_. MsSolver_C.activity_C_update (MsRealVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C u p)) u"
      have h6: "heap_MsCRefVec_C ?u6 = heap_MsCRefVec_C s" "heap_w32 ?u6 = heap_w32 s"
        using oth hw2 by (simp_all add: solver_map_act)
      note B = solver_rep_cvec_size_map[OF A'[THEN conjunct1], where f=CReasons and g="λa. n + 1", unfolded csfld.simps]
      have B': "solver_rep (heap_MsSolver_C_map p (λ_. reasons_C_update (MsCRefVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C ?u6 p)) ?u6) p
                  (?X⦇act := act ?X @ [MsReal_C.bits_C av], rsn := rsn ?X @ [0xFFFFFFFF]⦈) ∧
                sstep ?u6 p {} (heap_MsSolver_C_map p (λ_. reasons_C_update (MsCRefVec_C.size_C_update (λa. n + 1)) (heap_MsSolver_C ?u6 p)) ?u6)"
        using B n1 lx cr h6 hr un by (simp add: rsn_upd_take)
      have eqX: "?X⦇act := act ?X @ [MsReal_C.bits_C av], rsn := rsn ?X @ [0xFFFFFFFF]⦈ =
                 ?X⦇rsn := rsn c @ [0xFFFFFFFF], act := act c @ [MsReal_C.bits_C av]⦈"
        by (cases c) (simp add: nvx_def)
      show ?thesis
        apply clarsimp
        apply runs_to_vcg
        using B'[unfolded eqX] sstep_trans[OF stu sstep_trans[OF A'[THEN conjunct2]]] by auto
    qed
    done
qed


section ‹The decision flag and the result (lines 168-171)›

lemma sint_ucast_64_s32:
  assumes "unat j < 2^31" shows "sint (UCAST(64 → 32 signed) j) = int (unat j)"
proof -
  have u: "UCAST(32 signed → 32) (UCAST(64 → 32 signed) j) = UCAST(64 → 32) j" by (rule word_eqI) (simp add: bit_simps)
  show ?thesis using sint_ucast_s32_32[of "UCAST(64 → 32 signed) j"] sint_ucast_64_32[OF assms] unfolding u by simp
qed


abbreviation outp :: "32 signed word ptr ⇒ 32 word ptr" where
  "outp out ≡ PTR_COERCE(32 signed word → 32 word) out"

lemma out_write:
  assumes r: "solver_rep t p c" and xo: "xloc t p (ptr_span (outp out))"
  shows "solver_rep (heap_w32_update (λh. h(outp out := y)) t) p c ∧
         sstep t p (ptr_span (outp out)) (heap_w32_update (λh. h(outp out := y)) t) ∧
         heap_typing (heap_w32_update (λh. h(outp out := y)) t) = heap_typing t"
proof -
  let ?t = "heap_w32_update (λh. h(outp out := y)) t"
  have fr: "lframe (ptr_span (outp out)) t ?t" by (rule lframe_heap_w32_upd0) simp
  have dj: "ptr_span (outp out) ∩ sfp t p = {}" using xo by (auto simp: xloc_def)
  have rt: "solver_rep ?t p c ∧ sfp ?t p = sfp t p" by (rule solver_rep_frame[OF r fr dj])
  have st: "sstep t p (ptr_span (outp out)) ?t" by (rule sstepI[OF fr, where B="{}"]) (use rt in ‹auto simp: sfresh_def›)
  show ?thesis using rt st by simp
qed

lemma nv_fin_spec:
  fixes n :: "64 word" and out :: "32 signed word ptr"
  assumes rep: "solver_rep s p c" and nf: "¬ failed c" and eb: "e ≤ 1" and n: "unat n = N" and Nb: "N < 1073741823"
    and nvc: "nv c = Suc N"
    and ld: "length (dec c) = nv c" "nv c ≤ length (act c)" "length (hix c) = nv c"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and xo: "xloc s p (ptr_span (outp out))"
  shows "nv_fin p e out n ∙ s ⦃λr t. sstep s p (ptr_span (outp out)) t ∧
      (∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x) ∧
      ((r = Exn 1 ∧ heap_w32 t (outp out) = UCAST(64 → 32) n ∧
        (∃H IX. set_dec_heap c N (e ≠ 0) H IX ∧ solver_rep t p (set_dec c N (e ≠ 0) H IX))) ∨
       (r = Exn 0 ∧ Dead t p))⦄"
proof -
  have v: "sint (UCAST(64 → 32 signed) n) = int N" using sint_ucast_64_s32[of n] n Nb by simp
  have vb: "int N < 2^31" using Nb by simp
  show ?thesis
    unfolding nv_fin_def v
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_solver_set_decision_var'_spec[OF rep eb vb ld]])
    using nf nvc apply simp
    apply (elim disjE conjE exE)
    subgoal premises P for r t H IX
    proof -
      have rt: "solver_rep t p (set_dec c N (e ≠ 0) H IX)" and st: "sstep s p {} t" using P by simp_all
      have ty: "∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x" by (rule sstep_xloc_typing[OF st xo])
      have xt: "xloc t p (ptr_span (outp out))" by (rule xloc_step[OF st xo ty])
      have vt: "IS_VALID(32 word) t (outp out)"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF ro ty]] by simp
      note w = out_write[OF rt xt, of "UCAST(64 → 32) n"]
      show ?thesis
        apply (simp add: P(3))
        apply runs_to_vcg
        using vt w sstep_trans[OF st] ty P by auto
    qed
    subgoal premises P for r t
    proof -
      have st: "sstep s p {} t" and d: "Dead t p" and r0: "r = 0" using P by simp_all
      have st': "sstep s p (ptr_span (outp out)) t" by (rule sstep_mono[OF st]) simp
      have ty: "∀x∈ptr_span (outp out). heap_typing t x = heap_typing s x" by (rule sstep_xloc_typing[OF st xo])
      show ?thesis
        apply (simp add: r0)
        apply runs_to_vcg
        using st' ty d by simp
    qed
    done
qed


section ‹The body after the reserves›

definition zf :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "zf s1 p Z u ≡ sstep s1 p Z u ∧ (∀x∈Z. heap_typing u x = heap_typing s1 x)"

lemma zf_refl: "zf s1 p Z s1"
  by (simp add: zf_def)

lemma sstep_typing_out:
  assumes st: "sstep t p X u" and l: "xloc t p Y"
  shows "∀x∈Y - X. heap_typing u x = heap_typing t x"
proof -
  obtain B where b: "sfresh t (sfp t p) B" "lframe (sfp t p ∪ B ∪ X) t u" using st by (auto simp: sstep_def)
  have "(Y - X) ∩ (sfp t p ∪ B ∪ X) = {}" using b(1) l by (auto simp: sfresh_def xloc_def)
  then show ?thesis using lframe_typing_out[OF b(2)] by blast
qed

lemma zf_xloc: "xloc s1 p Z ⟹ zf s1 p Z u ⟹ xloc u p Z"
  unfolding zf_def by (rule xloc_step) auto

lemma zf_step:
  assumes l: "xloc s1 p Z" and z: "zf s1 p Z u" and st: "sstep u p Y t" and Y: "Y ⊆ Z"
    and ty: "∀x∈Y. heap_typing t x = heap_typing u x"
  shows "zf s1 p Z t"
proof -
  have zu: "sstep s1 p Z u" "∀x∈Z. heap_typing u x = heap_typing s1 x" using z by (simp_all add: zf_def)
  have lu: "xloc u p Z" by (rule zf_xloc[OF l z])
  have "sstep s1 p Z t" by (rule sstep_trans_xloc[OF zu(1) st Y lu])
  moreover have "∀x∈Z. heap_typing t x = heap_typing s1 x"
  proof
    fix x assume x: "x ∈ Z"
    show "heap_typing t x = heap_typing s1 x"
    proof (cases "x ∈ Y")
      case True then show ?thesis using ty zu(2) x by simp
    next
      case False then show ?thesis using sstep_typing_out[OF st lu] zu(2) x by force
    qed
  qed
  ultimately show ?thesis by (simp add: zf_def)
qed

lemma zf_step0: "xloc s1 p Z ⟹ zf s1 p Z u ⟹ sstep u p {} t ⟹ zf s1 p Z t"
  by (rule zf_step) auto

definition nv_lens :: "cst ⇒ bool" where
  "nv_lens cs ≡ length (pol cs) = nv cs ∧ length (dec cs) = nv cs ∧ length (seen cs) = nv cs ∧
     length (lvl cs) = nv cs ∧ length (rsn cs) = nv cs ∧ length (act cs) = nv cs ∧ length (hix cs) = nv cs ∧
     length (cst.wl cs) = 2 * nv cs"

definition nvR :: "cst ⇒ MsSolver_C ptr ⇒ 8 word ⇒ 8 word ⇒ 32 signed word ptr ⇒ 64 word ⇒
                   (8 word option, 'r) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "nvR cs p sg e out n r t ≡
     (r = Exn 1 ∧ heap_w32 t (outp out) = UCAST(64 → 32) n ∧
      (∃a tc sd H IX. new_var_ok cs (e ≠ 0) tc H IX ∧ solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX))) ∨
     (r = Exn 0 ∧ Dead t p)"

lemma new_var_raw_eq:
  assumes sg: "sg ≤ 1" and ln: "nv_lens cs"
  shows "(nvx 5 (cs⦇tcap := tc, hix := hix cs @ [-1], cfg := (cfg cs)⦇random_seed := sd⦈,
                    cst.wl := cst.wl cs @ [([], False), ([], False)]⦈) (sint (UCAST(8 → 32) sg)))
           ⦇rsn := rsn cs @ [0xFFFFFFFF], act := act cs @ [a]⦈ =
         new_var_raw cs (sg ≠ 0) a tc sd"
  using sint_ucast_bool[OF sg] by (cases cs) (simp add: nvx_def new_var_raw_def cref_undef_def)


lemma nv_body_spec:
  fixes n :: "64 word" and out :: "32 signed word ptr"
  assumes rep: "solver_rep s1 p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)" and rc: "rcaps s1 p (Suc (nv cs))"
    and nf: "¬ failed cs" and ln: "nv_lens cs" and n: "unat n = nv cs" and nb: "nv cs < 1073741823"
    and sg: "sg ≤ 1" and eb: "e ≤ 1" and tc: "Suc (nv cs) ≤ tc"
    and va: "IS_VALID(MsReal_C) s1 a" and xz: "xloc s1 p (ptr_span a ∪ ptr_span (outp out))"
    and ro: "root_ptr_valid (heap_typing s1) (outp out)"
  shows "do { nv_rnd p a; nv_winit p n; nv_elems p sg n a; nv_sizes p (nv_vecs p) n; nv_fin p e out n } ∙ s1
           ⦃λr t. zf s1 p (ptr_span a ∪ ptr_span (outp out)) t ∧ (∃c. solver_rep t p c) ∧ nvR cs p sg e out n r t⦄"
proof -
  let ?Z = "ptr_span a ∪ ptr_span (outp out)" and ?N = "nv cs"
  let ?c2 = "cs⦇tcap := tc, hix := hix cs @ [-1]⦈"
  have L: "length (pol cs) = ?N" "length (dec cs) = ?N" "length (seen cs) = ?N" "length (lvl cs) = ?N"
    "length (rsn cs) = ?N" "length (act cs) = ?N" "length (hix cs) = ?N" "length (cst.wl cs) = 2 * ?N"
    using ln by (simp_all add: nv_lens_def)
  have xa: "xloc s1 p (ptr_span a)" using xz by (auto simp: xloc_def)
  have dead_ok: "zf s1 p ?Z t ∧ (∃c. solver_rep t p c) ∧ nvR cs p sg e out n (Exn 0) t" if "zf s1 p ?Z t" "Dead t p" for t
    using that by (auto simp: nvR_def Dead_def)
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF nv_rnd_spec[OF rep va xa rc]])
    subgoal premises P1 for r t1
    proof -
      have z1: "zf s1 p ?Z t1" by (rule zf_step[OF xz zf_refl]) (use P1 in auto)
      show ?thesis
      proof (cases r)
        case (Exception x)
        then show ?thesis using P1 z1 dead_ok by auto
      next
        case (Result u)
        obtain sd where r1: "solver_rep t1 p (?c2⦇cfg := (cfg ?c2)⦇random_seed := sd⦈⦈)" and rc1: "rcaps t1 p (Suc ?N)"
          using P1 Result by auto
        let ?c3 = "?c2⦇cfg := (cfg ?c2)⦇random_seed := sd⦈⦈"
        have lw: "length (cst.wl ?c3) = 2 * ?N" using L by simp
        have cap1: "2 * Suc ?N ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t1 (swl p)))"
          using rc1 by (simp add: rcaps_def)
        show ?thesis
          apply (simp add: Result)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF nv_winit_spec[OF r1 lw n nb cap1]])
          subgoal premises P2 for r2 t2
          proof -
            let ?c4 = "?c3⦇cst.wl := cst.wl ?c3 @ [([], False), ([], False)]⦈"
            have r2: "solver_rep t2 p ?c4" and st2: "sstep t1 p {} t2"
              and vh2: "heap_MsIntVec_C t2 = heap_MsIntVec_C t1" "heap_MsCRefVec_C t2 = heap_MsCRefVec_C t1"
                "heap_MsRealVec_C t2 = heap_MsRealVec_C t1"
              using P2 by simp_all
            have z2: "zf s1 p ?Z t2" by (rule zf_step0[OF xz z1 st2])
            have n4: "unat n = nv ?c4" using n by simp
            have l4: "length (pol ?c4) = nv ?c4" "length (dec ?c4) = nv ?c4" "length (lvl ?c4) = nv ?c4"
              "length (seen ?c4) = nv ?c4" "length (rsn ?c4) = nv ?c4" "length (act ?c4) = nv ?c4" using L by simp_all
            have cc: "∀k<5. Suc (nv ?c4) ≤ icapv t2 p (vfs ! k)"
              "Suc (nv ?c4) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t2 (cvp p CReasons)))"
              "Suc (nv ?c4) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t2 (sact p)))"
              using rc1 vh2 by (simp_all add: rcaps_def)
            show ?thesis
              apply (simp add: P2)
              apply runs_to_vcg
              apply (rule runs_to_weaken[OF nv_elems_spec[OF r2 n4 l4 cc, of sg a]])
              subgoal premises P3 for r3 t3
              proof -
                have r3: "solver_rep t3 p ?c4" and st3: "sstep t2 p {} t3"
                  and vh3: "heap_MsIntVec_C t3 = heap_MsIntVec_C t2" "heap_MsCRefVec_C t3 = heap_MsCRefVec_C t2"
                    "heap_MsRealVec_C t3 = heap_MsRealVec_C t2"
                  using P3 by simp_all
                have z3: "zf s1 p ?Z t3" by (rule zf_step0[OF xz z2 st3])
                have cc3: "∀k<5. Suc (nv ?c4) ≤ icapv t3 p (vfs ! k)"
                  "Suc (nv ?c4) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t3 (cvp p CReasons)))"
                  "Suc (nv ?c4) ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t3 (sact p)))"
                  using cc vh3 by simp_all
                have hw: "∀k<5. heap_w32 t3 (ivcell t3 p (vfs ! k) (uint n)) = nvval sg k"
                proof (intro allI impI)
                  fix k :: nat assume k: "k < 5"
                  then have "k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4" by linarith
                  then show "heap_w32 t3 (ivcell t3 p (vfs ! k) (uint n)) = nvval sg k"
                    using P3 vh3 by (elim disjE) (simp_all add: nvval_def)
                qed
                have hr: "heap_w32 t3 (MsCRefVec_C.data_C (heap_MsCRefVec_C t3 (cvp p CReasons)) +⇩p uint n) = 0xFFFFFFFF"
                  using P3 vh3 by simp
                have ha: "heap_MsReal_C t3 (MsRealVec_C.data_C (heap_MsRealVec_C t3 (sact p)) +⇩p uint n) = heap_MsReal_C t2 a"
                  using P3 vh3 by simp
                have nb4: "nv ?c4 < 1073741823" using nb by simp
                show ?thesis
                  apply (simp add: P3)
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF nv_sizes_spec[OF r3 n4 nb4 l4 cc3 hw hr ha]])
                  subgoal premises P4 for r4 t4
                  proof -
                    let ?av = "MsReal_C.bits_C (heap_MsReal_C t2 a)"
                    let ?raw = "new_var_raw cs (sg ≠ 0) ?av tc sd"
                    have e5: "(nvx 5 ?c4 (sint (UCAST(8 → 32) sg)))⦇rsn := rsn ?c4 @ [0xFFFFFFFF], act := act ?c4 @ [?av]⦈ = ?raw"
                      using new_var_raw_eq[OF sg ln, where tc=tc and sd=sd and a="?av"] by simp
                    have r4: "solver_rep t4 p ?raw" and st4: "sstep t3 p {} t4" using P4 e5 by simp_all
                    have z4: "zf s1 p ?Z t4" by (rule zf_step0[OF xz z3 st4])
                    have ty4: "∀x∈?Z. heap_typing t4 x = heap_typing s1 x" using z4 by (simp add: zf_def)
                    have ro4: "root_ptr_valid (heap_typing t4) (outp out)" by (rule root_ptr_valid_cong[OF ro]) (use ty4 in auto)
                    have xo4: "xloc t4 p (ptr_span (outp out))" using zf_xloc[OF xz z4] by (auto simp: xloc_def)
                    have f4: "¬ failed ?raw" "nv ?raw = Suc ?N" "length (dec ?raw) = nv ?raw" "nv ?raw ≤ length (act ?raw)"
                      "length (hix ?raw) = nv ?raw"
                      using nf L by (simp_all add: new_var_raw_def)
                    show ?thesis
                      apply (simp add: P4)
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF nv_fin_spec[OF r4 f4(1) eb n nb f4(2-5) ro4 xo4]])
                      subgoal premises P5 for r5 t5
                      proof -
                        have z5: "zf s1 p ?Z t5" by (rule zf_step[OF xz z4]) (use P5 in auto)
                        have ok: "new_var_ok cs (e ≠ 0) tc H IX" if "set_dec_heap ?raw ?N (e ≠ 0) H IX" for H IX
                          using that tc by (simp add: new_var_ok_def set_dec_heap_def new_var_raw_def)
                        show ?thesis
                        proof (cases "r5 = Exn 0")
                          case True then show ?thesis using P5 z5 by (auto simp: nvR_def Dead_def)
                        next
                          case False
                          then obtain H IX where o: "r5 = Exn 1" "heap_w32 t5 (outp out) = UCAST(64 → 32) n"
                            "set_dec_heap ?raw ?N (e ≠ 0) H IX" "solver_rep t5 p (set_dec ?raw ?N (e ≠ 0) H IX)"
                            using P5 by auto
                          have "nvR cs p sg e out n r5 t5" unfolding nvR_def new_var_def using o ok[OF o(3)] by blast
                          then show ?thesis using z5 o(4) by auto
                        qed
                      qed
                      done
                  qed
                  done
              qed
              done
          qed
          done
      qed
    qed
    done
qed


lemma ucast_64_32_nat: "unat (n :: 64 word) = N ⟹ UCAST(64 → 32) n = (of_nat N :: 32 word)"
  by (metis ucast_nat_def)

lemma rcaps_lframe:
  assumes rc: "rcaps s p m" and fr: "lframe A s t" and d: "A ∩ ptr_span p = {}"
  shows "rcaps t p m"
proof -
  have pf: "pfr p CAr s t" unfolding pfr_def using fr d by blast
  show ?thesis using rc pfr_ivec[OF pf] pfr_cvec[OF pf, of CReasons, unfolded cvname.simps] pfr_act[OF pf] pfr_wlv[OF pf]
    by (simp add: rcaps_def)
qed

lemma nvR_frame:
  assumes R: "nvR cs p sg e out n r t" and fr: "lframe A t t'" and d: "A ∩ sfp t p = {}"
    and o: "ptr_span (outp out) ∩ A = {}"
  shows "nvR cs p sg e out n r t'"
proof -
  have w: "heap_w32 t' (outp out) = heap_w32 t (outp out)" using fr o by (simp add: lframe_def heaps_agree_def)
  have r: "solver_rep t p c ⟹ solver_rep t' p c" for c using solver_rep_frame[OF _ fr d] by blast
  consider (ok) a tc sd H IX where "r = Exn 1" "heap_w32 t (outp out) = UCAST(64 → 32) n"
      "new_var_ok cs (e ≠ 0) tc H IX" "solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX)"
    | (bad) "r = Exn 0" "Dead t p"
    using R unfolding nvR_def by blast
  then show ?thesis
  proof cases
    case ok
    have rt: "solver_rep t' p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX)" by (rule r[OF ok(4)])
    have wt: "heap_w32 t' (outp out) = UCAST(64 → 32) n" using ok(2) w by simp
    show ?thesis unfolding nvR_def using ok(1,3) rt wt by blast
  next
    case bad
    then show ?thesis unfolding nvR_def using Dead_frame[OF _ fr d] by blast
  qed
qed

lemma real_stack_wrapV:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(MsReal_C) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(MsReal_C) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                xloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_MsReal_C.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_MsReal_C.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_MsReal_C.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. root_ptr_valid (heap_typing t) ptr ∧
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
    have rvt: "root_ptr_valid (heap_typing t) ptr" by (rule root_ptr_valid_cong[OF rv1]) (use P in auto)
    then show "root_ptr_valid (heap_typing t) ptr ∧ sstep s p Y ?t3 ∧ R r ?t3" using Rst[OF _ djt lr] P ‹sstep s p Y ?t3› by blast
  qed
qed

section ‹3.2.5 The C-level contract of ‹ms_solver_new_var››

lemma ms_solver_new_var'_spec:
  fixes out :: "32 signed word ptr"
  assumes rep: "solver_rep s p cs" and ln: "nv_lens cs" and sg: "sg ≤ 1" and eb: "e ≤ 1"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and xo: "xloc s p (ptr_span (outp out))"
  shows "ms_solver_new_var' p sg e out ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else sstep s p (ptr_span (outp out)) t ∧
       ((r = Result 1 ∧ nv cs < 1073741823 ∧ heap_w32 t (outp out) = of_nat (nv cs) ∧
         (∃a tc sd H IX. new_var_ok cs (e ≠ 0) tc H IX ∧ solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX))) ∨
        (r = Result 0 ∧ Dead t p))⦄"
proof (cases "failed cs")
  case True
  show ?thesis unfolding nv_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] True by simp_all
next
  case False
  have nsz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (ivp p IAssigns))) = nv cs" by (rule solver_nv_size[OF rep])
  show ?thesis unfolding nv_fold
    apply runs_to_vcg
    using solver_rep_valid[OF rep] solver_failed_read[OF rep] False apply simp_all
    subgoal
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"]])
      using sstep_mono[OF _ empty_subsetI] by blast
    subgoal premises P
    proof -
      let ?n = "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''assigns_C''])))"
      let ?N = "nv cs" and ?O = "ptr_span (outp out)"
      have n: "unat ?n = ?N" using nsz by simp
      have nb: "?N < 1073741823" using P(2) n by (simp add: word_le_nat_alt)
      have n1: "unat (?n + 1) = Suc ?N" by (subst unat_Suc2) (use n nb in ‹auto simp: unat_minus_one_word›)
      have L: "nv cs ≤ length (act cs)" "length (hix cs) = nv cs" using ln by (simp_all add: nv_lens_def)
      have fin_dead: "sstep s p ?O t ∧ (r = Result 1 ∧ ?N < 1073741823 ∧ heap_w32 t (outp out) = of_nat ?N ∧ X ∨ r = Result 0 ∧ Dead t p)"
        if "sstep s p {} t" "Dead t p" "r = Result 0" for t r X
        using that sstep_mono[OF _ empty_subsetI] by blast
      show ?thesis
        apply (rule runs_to_weaken[OF nv_res5_spec[OF rep, of ?n]])
        subgoal premises Q for r t1
        proof (cases r)
          case (Exception x)
          then show ?thesis using Q sstep_mono[OF _ empty_subsetI] by (cases x) auto
        next
          case (Result i)
          have r1: "solver_rep t1 p cs" and st1: "sstep s p {} t1" and c51: "∀k<5. Suc ?N ≤ icapv t1 p (vfs ! k)"
            using Q Result n1 by auto
          show ?thesis
            apply (simp add: Result)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF nv_rest_spec[OF r1 L nb n c51]])
            subgoal premises R for r t2
            proof (cases r)
              case (Exception x)
              then show ?thesis using R sstep_trans[OF st1] sstep_mono[OF _ empty_subsetI] by (cases x) auto
            next
              case (Result u)
              obtain tc where tc: "Suc ?N ≤ tc" and r2: "solver_rep t2 p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)"
                using R Result by auto
              have rc2: "rcaps t2 p (Suc ?N)" and st2: "sstep s p {} t2" using R Result sstep_trans[OF st1] by auto
              show ?thesis
                apply (simp add: Result)
                apply (rule MsReal_C.runs_to_guard_with_fresh_stack_ptr)
                subgoal premises P0 for d a vs
                proof -
                  have al: "(a, d) ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing t2)" using P0 by (simp add: One_nat_def)
                  have ty2: "∀x∈?O. heap_typing t2 x = heap_typing s x" by (rule sstep_xloc_typing[OF st2 xo])
                  have xo2: "xloc t2 p ?O" by (rule xloc_step[OF st2 xo ty2])
                  have dor: "?O ∩ ptr_span a = {}"
                    by (rule disj_stack_free[OF xloc_not_sf[OF xo2]]) (use stack_alloc_facts(2)[OF al] in simp)
                  have ro2: "root_ptr_valid (heap_typing t2) (outp out)" by (rule root_ptr_valid_cong[OF ro]) (use ty2 in auto)
                  have uc: "UCAST(64 → 32) ?n = of_nat ?N" by (rule ucast_64_32_nat[OF n])
                  show ?thesis
                    apply (rule runs_to_weaken[OF real_stack_wrapV[OF r2 al, where Y="?O" and R="nvR cs p sg e out ?n", unfolded One_nat_def]])
                    defer
                    subgoal for r t using nvR_frame dor by blast
                    subgoal premises I for r t
                    proof -
                      let ?t = "heap_MsReal_C.stack_ptr_release (Suc 0) a t"
                      have rv: "root_ptr_valid (heap_typing t) a" and st': "sstep t2 p ?O ?t" and R: "nvR cs p sg e out ?n r ?t"
                        using I by simp_all
                      have s': "sstep s p ?O ?t" by (rule sstep_trans[OF st2 st'])
                      consider (ok) "r = Exn 1" "heap_w32 ?t (outp out) = UCAST(64 → 32) ?n"
                          "∃a tc sd H IX. new_var_ok cs (e ≠ 0) tc H IX ∧ solver_rep ?t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX)"
                        | (bad) "r = Exn 0" "Dead ?t p"
                        using R unfolding nvR_def by blast
                      then show ?thesis
                      proof cases
                        case ok then show ?thesis using rv s' nb uc by simp
                      next
                        case bad then show ?thesis using rv s' by simp
                      qed
                    qed
                    subgoal premises B for s1
                    proof -
                      have r1: "solver_rep s1 p (cs⦇tcap := tc, hix := hix cs @ [-1]⦈)" and sf1: "sfp s1 p = sfp t2 p"
                        and va: "IS_VALID(MsReal_C) s1 a" and xa: "xloc s1 p (ptr_span a)" and fr1: "lframe (ptr_span a) t2 s1"
                        using B by simp_all
                      have da: "ptr_span a ∩ ptr_span p = {}" using xa solver_rep_valid[OF r1] by (auto simp: xloc_def sfp_def)
                      have rc1: "rcaps s1 p (Suc ?N)" by (rule rcaps_lframe[OF rc2 fr1 da])
                      have xo1: "xloc s1 p ?O ∧ (∀x∈?O. heap_typing s1 x = heap_typing t2 x)"
                        by (rule xloc_frame[OF xo2 fr1 dor sf1])
                      have xz: "xloc s1 p (ptr_span a ∪ ?O)" using xa xo1 by (auto simp: xloc_def)
                      have ro1: "root_ptr_valid (heap_typing s1) (outp out)" by (rule root_ptr_valid_cong[OF ro2]) (use xo1 in auto)
                      show ?thesis
                        apply (rule runs_to_weaken[OF nv_body_spec[OF r1 rc1 False ln n nb sg eb tc va xz ro1]])
                        by (auto simp: zf_def Un_commute)
                    qed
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


text ‹With the invariant. Erratum E1 (INVARIANTS.md): at ‹nv = (INT_MAX-1) div 2 - 1›
  the C code succeeds but W0 fails for the result, so ‹solver_wf› of the new state
  is stated under ‹Suc nv < (INT_MAX-1) div 2› (the hypothesis of ‹new_var_wf›).›
corollary ms_solver_new_var'_wf:
  fixes out :: "32 signed word ptr"
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs" and ai: "AINV F0 cs" and sg: "sg ≤ 1" and eb: "e ≤ 1"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and xo: "xloc s p (ptr_span (outp out))"
  shows "ms_solver_new_var' p sg e out ∙ s ⦃λr t. sstep s p (ptr_span (outp out)) t ∧
     ((r = Result 1 ∧ heap_w32 t (outp out) = of_nat (nv cs) ∧
       (∃a tc sd H IX. let c' = new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX in
          solver_rep t p c' ∧ new_var_ok cs (e ≠ 0) tc H IX ∧ nv c' = Suc (nv cs) ∧
          α c' = α cs ∧ AINV F0 c' ∧ (ASM cs ⟶ ASM c') ∧ (DC cs ⟶ DC c') ∧
          (Suc (nv cs) < (ms_int_max - 1) div 2 ⟶ solver_wf c'))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have ln: "nv_lens cs" using solver_wfD(1)[OF wf] by (simp add: W0_def nv_lens_def)
  have nf: "¬ failed cs" by (rule wf_not_failed[OF wf])
  have P: "let c' = new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX in
          solver_rep t p c' ∧ new_var_ok cs (e ≠ 0) tc H IX ∧ nv c' = Suc (nv cs) ∧
          α c' = α cs ∧ AINV F0 c' ∧ (ASM cs ⟶ ASM c') ∧ (DC cs ⟶ DC c') ∧
          (Suc (nv cs) < (ms_int_max - 1) div 2 ⟶ solver_wf c')"
    if "new_var_ok cs (e ≠ 0) tc H IX" "solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX)" for a tc sd H IX t
    using that new_var_alpha[of cs] new_var_AINV[of F0 cs] ai new_var_ASM[OF wf] new_var_DC[OF wf]
      new_var_wf[OF wf _ that(1)]
    by (simp add: Let_def new_var_def set_dec_def new_var_raw_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_new_var'_spec[OF rep ln sg eb ro xo]])
    subgoal premises Q for r t
    proof -
      have st: "sstep s p (ptr_span (outp out)) t"
        and D: "(r = Result 1 ∧ nv cs < 1073741823 ∧ heap_w32 t (outp out) = of_nat (nv cs) ∧
                 (∃a tc sd H IX. new_var_ok cs (e ≠ 0) tc H IX ∧ solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX))) ∨
                (r = Result 0 ∧ Dead t p)"
        using Q nf by simp_all
      from D show ?thesis
      proof (elim disjE conjE exE)
        fix a tc sd H IX
        assume r1: "r = Result 1" and w: "heap_w32 t (outp out) = of_nat (nv cs)"
          and ok: "new_var_ok cs (e ≠ 0) tc H IX" and rt: "solver_rep t p (new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX)"
        have E: "∃a tc sd H IX. let c' = new_var cs (sg ≠ 0) (e ≠ 0) a tc sd H IX in
          solver_rep t p c' ∧ new_var_ok cs (e ≠ 0) tc H IX ∧ nv c' = Suc (nv cs) ∧
          α c' = α cs ∧ AINV F0 c' ∧ (ASM cs ⟶ ASM c') ∧ (DC cs ⟶ DC c') ∧
          (Suc (nv cs) < (ms_int_max - 1) div 2 ⟶ solver_wf c')"
          by (rule exI[of _ a], rule exI[of _ tc], rule exI[of _ sd], rule exI[of _ H], rule exI[of _ IX]) (rule P[OF ok rt])
        show ?thesis using st r1 w E by blast
      next
        assume "r = Result 0" "Dead t p"
        then show ?thesis using st by blast
      qed
    qed
    done
qed

end
