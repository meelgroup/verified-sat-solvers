theory Solver_Arena_Ops
  imports Solver_Field_Ops2
begin

section ‹The dedicated solver heap under arena operations›

lemma realloc_allocations_L_partial:
  "realloc_pre (ghost'state_'' s) q ⟹ old_cells (heap_typing s) q (old_size (ghost'state_'' s) q) ⟹
   Q (Result NULL) s ⟹ (⋀q' t. q' ≠ NULL ⟹ alloc.realloc_post q (unat n) s q' t ⟹ Q (Result q') t) ⟹
   realloc_allocations_L q n ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule realloc_allocations_L_vcg)

lemma sd_eq_arena_map[simp]: "sd_eq p s (heap_MsArena_C_map a f s)"
  by (simp add: sd_eq_def heap_MsArena_C_map_def)

lemma arena_reserve_slot'_sd:
  assumes rep: "arena_rep s a A" and pv: "IS_VALID(MsSolver_C) s p"
      and pa: "ptr_span p ∩ (arena_fp s a - ptr_span a) = {}"
  shows "arena_reserve_slot' a ∙ s ?⦃λr t. sd_eq p s t⦄"
proof -
  obtain cs where cs: "alloc.rep s a cs" using arena_rep_alloc[OF rep] by blast
  have dj: "ptr_span p ∩ alloc.blk s a = {}"
    using pa alloc.rep_disj[OF cs] by (auto simp: arena_fp_def alloc.fp_def)
  have R: "⋀n q t. alloc.realloc_post (aslots s a) n s q t ⟹ q ≠ NULL ⟹ 0 < n ⟹ sd_eq p s t"
    by (rule alloc.realloc_sd[OF cs pv dj])
  show ?thesis
    unfolding arena_reserve_slot'_def fold_allocations_L
    supply realloc_allocations_L_partial[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp; fail)?›)
    apply (all ‹(solves ‹rule alloc.rep_realloc_pre[OF cs]›)?›)
    apply (all ‹(solves ‹rule alloc.rep_old_cells[OF cs]›)?›)
    apply (all ‹(rule sd_eq_trans[OF R sd_eq_arena_map] | rule R)›)
    apply (all ‹(assumption | simp)?›)
    using newcap_gt[of "0x3FFFFFFFFFFFFFF" "MsArena_C.capacity_C (heap_MsArena_C s a)"]
    by (simp_all add: word_less_nat_alt word_le_nat_alt not_le)
qed

lemma arena_reserve_slot'_spec_sd:
  assumes rep: "arena_rep s a A" and pv: "IS_VALID(MsSolver_C) s p"
      and pa: "ptr_span p ∩ (arena_fp s a - ptr_span a) = {}"
  shows "arena_reserve_slot' a ∙ s ⦃λr t. sd_eq p s t ∧
    ((r = Result 1 ∧ arena_rep t a A ∧ length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C t a)) ∧
       lframe (arena_fp s a ∪ alloc.blk t a) s t ∧ fresh_in s (arena_fp s a) (alloc.blk t a) ∧
       arena_fp t a ⊆ arena_fp s a ∪ alloc.blk t a ∧
       (length (a_slots A) < unat (MsArena_C.capacity_C (heap_MsArena_C s a)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF arena_reserve_slot'_sd[OF rep pv pa] arena_reserve_slot'_spec[OF rep]])

subsection ‹‹ms_arena_alloc› (the proof of ‹ms_arena_alloc'_spec›, tracking the dedicated heap)›

definition alloc_post_sd where
  "alloc_post_sd p s a A ws lt ref r t ≡ alloc_post s a A ws lt ref r t ∧ sd_eq p s t"

lemma alloc_body_sd:
  fixes ue :: "8 word" and w :: "32 word" and ptr :: "MsClause_C ptr" and p :: "MsSolver_C ptr"
  assumes rep: "arena_rep s a A" and rl: "int.rep s lits ws" and vr: "IS_VALID(32 word) s ref"
  assumes dr: "ptr_span ref ∩ arena_fp s a = {}"
  assumes ue: "ue = of_bool (alloc_x A (lt ≠ 0))"
  assumes wd: "unat w = csize (new_clause (map sint ws) (alloc_x A (lt ≠ 0)) (lt ≠ 0))"
  assumes wb: "a_words A + unat w ≤ 2^32 - 1" and ln: "length ws ≤ ms_clause_max_lits"
  assumes al: "(ptr, d) ∈ stack_allocs (Suc 0) 𝒮 TYPE(MsClause_C) (heap_typing s)"
  assumes pv: "IS_VALID(MsSolver_C) s p" and pa: "ptr_span p ∩ (arena_fp s a - ptr_span a) = {}"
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
                                     (λra. UCAST(64 → 32) (count_C (heap_MsArena_C sa a))) slot))))));
                             modify
                              (λs. heap_MsAllocation_C_map
                                    (aslots s a +⇩p uint (count_C (heap_MsArena_C s a))) (λ_. slot) s);
                             modify
                              (λs. heap_MsArena_C_map a
                                    (λ_. count_C_update (λa. a + 1) (heap_MsArena_C s a)) s);
                             guard (λs. IS_VALID(32 word) s ref);
                             modify (heap_w32_update (λb. b(ref := MsAllocation_C.reference_C slot)));
                             modify
                              (λsa. heap_MsArena_C_map a
                                     (λ_. words_C_update (λa. a + w) (heap_MsArena_C sa a)) sa);
                             return 1
                           })
                      })
                   ∙ t ⦃ λr u. (∀i<1. root_ptr_valid (heap_typing u) (ptr +⇩p int i)) ∧
                          alloc_post_sd p s a A ws lt ref r (heap_MsClause_C.stack_ptr_release 1 ptr u) ⦄ ⦄"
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
  have ptyped: "∀x∈ptr_span p. fst (heap_typing s x)" using ptr_valid_typed[OF pv] by blast
  have pstack: "ptr_span p ∩ stack_free (heap_typing s) = {}" by (rule ptr_valid_stack_free_disj[OF pv]) simp
  have pps: "ptr_span p ∩ ptr_span ptr = {}" using pstack sfd by blast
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
            have sdr: "sd_eq p s (heap_MsClause_C.stack_ptr_release 1 ptr t3)" by (rule lframe_sd_eq[OF lr]) (use pps in blast)
            show ?thesis unfolding rv alloc_post_sd_def alloc_post_def using ar lr sf0 root_ptr_valid_cong[OF rvd ty3] sdr by auto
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
        have pS2: "({} ∪ (ptr_span ptr ∪ ?NB)) ∩ ptr_span p = {}" by (rule frame_sfresh_disj[OF S2]) (use ptyped pstack in auto)
        have sd2: "sd_eq p s t2" by (rule lframe_sd_eq[OF l2]) (use pS2 in blast)
        have pv2: "IS_VALID(MsSolver_C) t2 p" using lframe_valid[OF l2] pS2 pv by blast
        have pa2: "ptr_span p ∩ (arena_fp t2 a - ptr_span a) = {}" using pa ar2 by simp
        show ?thesis
          unfolding ok(1)
          apply (simp only: case_exception_or_result_Result)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF arena_reserve_slot'_spec_sd[OF ar2[THEN conjunct1] pv2 pa2]])
          subgoal premises q for r3 t3
          proof -
            have sd23: "sd_eq p t2 t3" using q by blast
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
                  have sdr: "sd_eq p s (heap_MsClause_C.stack_ptr_release 1 ptr t4)" by (rule lframe_sd_eq[OF lr]) (use pS2 in blast)
                  show ?thesis unfolding rv alloc_post_sd_def alloc_post_def using ar lr S2 root_ptr_valid_cong[OF rvd ty4] sdr by auto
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
              define rf where "rf = UCAST(64 → 32) (count_C (heap_MsArena_C t3 a))"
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
                moreover have "rf = of_nat (length (a_slots A))" using cnt3 by (simp add: rf_def ucast_nat_def flip: cnt3)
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
              have w7: "heap_w32 (heap_MsClause_C.stack_ptr_release 1 ptr t7) ref = of_nat (length (a_slots A))"
                using cnt3 by (simp add: heap_MsClause_C.stack_ptr_release_def t7_def t6_def rf_def ucast_nat_def flip: cnt3)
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
              have sd37: "sd_eq p t3 (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                by (simp add: sd_eq_def t7_def t6_def t5_def t4_def heap_MsClause_C.stack_ptr_release_def
                              heap_MsArena_C_map_def heap_MsAllocation_C_map_def heap_MsClause_C_map_def)
              have sd7: "sd_eq p s (heap_MsClause_C.stack_ptr_release 1 ptr t7)"
                by (rule sd_eq_trans[OF sd_eq_trans[OF sd2 sd23] sd37])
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
                  using post sd7 unfolding alloc_post_sd_def eq7 t4_def rf_def
                  by (simp only: alloc_arena_comm w32_arena_comm heap_MsArena_C.read_write_same wc uq One_nat_def allocation_ref_update)
                done
            qed
          qed
          done
      qed
    qed
    done
qed


lemma ms_arena_alloc'_spec_sd:
  assumes rep: "arena_rep s a A" and rl: "int.rep s lits ws" and vr: "IS_VALID(32 word) s ref"
  assumes dr: "ptr_span ref ∩ arena_fp s a = {}"
  assumes pv: "IS_VALID(MsSolver_C) s p" and pa: "ptr_span p ∩ (arena_fp s a - ptr_span a) = {}"
  shows "ms_arena_alloc' a lits lt ref ∙ s ⦃λr t.
    ((r = Result 1 ∧ alloc_ok A (map sint ws) (lt ≠ 0) ∧ arena_rep t a (aalloc A (map sint ws) (lt ≠ 0)) ∧
       heap_w32 t ref = of_nat (length (a_slots A)) ∧ (∀x∈ptr_span ref. heap_typing t x = heap_typing s x) ∧
       (∃B. lframe (arena_fp s a ∪ ptr_span ref ∪ B) s t ∧ sfresh s (arena_fp s a) B ∧
            arena_fp t a ⊆ arena_fp s a ∪ B)) ∨
    (r = Result 0 ∧ arena_rep t a A ∧ arena_fp t a = arena_fp s a ∧ (∃B. lframe B s t ∧ sfresh s {} B))) ∧ sd_eq p s t⦄"
proof -
  have vl: "IS_VALID(MsIntVec_C) s lits" by (rule int.rep_valid[OF rl])
  have len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s lits)) = length ws" using int.rep_len[OF rl] by simp
  have uw: "unat (words_C (heap_MsArena_C s a)) = a_words A" and xf: "(extra_clause_field_C (heap_MsArena_C s a) ≠ 0) = a_xfield A"
    using rep by (simp_all add: arena_rep_def)
  have r0: "alloc_post_sd p s a A ws lt ref (Result 0) s"
    unfolding alloc_post_sd_def alloc_post_def using rep by (auto intro!: exI[of _ "{}"])
  have main: "ms_arena_alloc' a lits lt ref ∙ s ⦃alloc_post_sd p s a A ws lt ref⦄"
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
        by (rule alloc_body_sd[OF rep rl vr dr _ _ _ aw(3) p(8) pv pa])
           (use ax aw words_room[OF p(7)] uw in ‹simp_all add: csize_new›)
    qed
    subgoal using r0 by simp
    subgoal premises p for v t va ta d ptr vs
    proof -
      have ax: "¬ alloc_x A (0 ≠ (0::8 word))" using p(5) xf by (auto simp: alloc_x_def)
      note aw = alloc_words2[OF len p(1)]
      show ?thesis
        by (rule alloc_body_sd[OF rep rl vr dr _ _ _ aw(3) p(9) pv pa])
           (use ax aw words_room[OF p(8)] uw in ‹simp_all add: csize_new›)
    qed
    done
  show ?thesis by (rule runs_to_weaken[OF main]) (simp add: alloc_post_sd_def alloc_post_def)
qed




subsection ‹‹ms_arena_reloc› (the proof of ‹ms_arena_reloc'_spec›, with a finer frame)›

text ‹As ‹reloc_post›, plus, for a fresh relocation: the final state is the
  write of ‹*ref› over a state ‹u› whose frame touches only the source slot
  table (not the source arena struct), the target footprint and fresh bytes.›
definition reloc_post2 where
  "reloc_post2 s src S tgt T ref r t ≡
     (src = tgt ∨ heap_w32 s ref ∉ arefs S ⟶ r = Result (0::8 word) ∧ t = s) ∧
     (src ≠ tgt ∧ heap_w32 s ref ∈ arefs S ∧ s_reloced (aslot S (heap_w32 s ref)) ⟶
        (if s_owner (aslot S (heap_w32 s ref)) = ptr_val tgt ∧ s_reloc (aslot S (heap_w32 s ref)) ∈ arefs T
         then r = Result 1 ∧ t = heap_w32_update (λh. h(ref := s_reloc (aslot S (heap_w32 s ref)))) s
         else r = Result 0 ∧ t = s)) ∧
     (src ≠ tgt ∧ heap_w32 s ref ∈ arefs S ∧ ¬ s_reloced (aslot S (heap_w32 s ref)) ⟶
        (r = Result 1 ∧ alloc_ok T (c_lits (s_cl (aslot S (heap_w32 s ref)))) (c_learnt (s_cl (aslot S (heap_w32 s ref)))) ∧
           arena_rep t tgt (reloc_tgt T (s_cl (aslot S (heap_w32 s ref)))) ∧
           arena_rep t src (reloc_src S (heap_w32 s ref) (of_nat (length (a_slots T))) (ptr_val tgt)) ∧
           heap_w32 t ref = of_nat (length (a_slots T)) ∧ arena_fp t src = arena_fp s src ∧
           (∃B. lframe (arena_fp s src ∪ arena_fp s tgt ∪ ptr_span ref ∪ B) s t ∧
                sfresh s (arena_fp s tgt) B ∧ arena_fp t tgt ⊆ arena_fp s tgt ∪ B) ∧
           (∃u. t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u ∧
                arena_rep u tgt (reloc_tgt T (s_cl (aslot S (heap_w32 s ref)))) ∧
                arena_rep u src (reloc_src S (heap_w32 s ref) (of_nat (length (a_slots T))) (ptr_val tgt)) ∧
                arena_fp u src = arena_fp s src ∧
                (∃B. lframe (alloc.blk s src ∪ arena_fp s tgt ∪ B) s u ∧
                     sfresh s (arena_fp s tgt) B ∧ arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
        (r = Result 0 ∧ arena_rep t src S ∧ arena_rep t tgt T ∧ arena_fp t src = arena_fp s src ∧
           arena_fp t tgt = arena_fp s tgt ∧ (∃B. lframe B s t ∧ sfresh s {} B)))"

lemma ms_arena_reloc'_spec2:
  assumes rs: "arena_rep s src S" and wfs: "arena_wf S" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
  assumes vr: "IS_VALID(32 word) s ref"
  assumes dst: "src ≠ tgt ⟹ arena_fp s src ∩ arena_fp s tgt = {}"
  assumes dr: "ptr_span ref ∩ (arena_fp s src ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' src ref tgt ∙ s ⦃reloc_post2 s src S tgt T ref⦄"
proof (cases "src = tgt")
  case True
  then show ?thesis unfolding ms_arena_reloc'_def by runs_to_vcg (simp add: reloc_post2_def)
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
      apply (simp add: reloc_post2_def ne False)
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
      subgoal using sf pv[of _ tgt] by (auto simp: reloc_post2_def asl True ne slot_fields_def)
      subgoal
        apply (rule exI[of _ "if s_reloc ?sl ∈ arefs T then cpt s tgt T (s_reloc ?sl) else NULL"])
        using sf cpt_nn ms_arena_get_const'_spec[OF rt wft, of "s_reloc ?sl"]
        apply (cases "s_reloc ?sl ∈ arefs T")
         apply (simp_all add: slot_fields_def)
         apply runs_to_vcg
         apply (simp add: reloc_post2_def asl True ne pv)
        apply runs_to_vcg
        apply (simp add: reloc_post2_def asl True ne pv)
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
        have qb: "ptr_span ?q ⊆ alloc.blk s src" using arena_cell_span[OF cap] .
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
                "heap_w32 t2 ptr = of_nat (length (a_slots T))" "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing ?s1 x"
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
                by (auto simp: reloc_post2_def asl True ne nre)
            next
              case ok
              let ?T1 = "aalloc T ?L ?lr" let ?n = "length (a_slots T)" let ?rr = "of_nat (length (a_slots T)) :: 32 word"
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
                             reloc_post2 s src S tgt T ref (Result 1) (heap_w32.stack_ptr_release 1 ptr u6)"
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
                    have ty5: "∀x∈ptr_span ptr. heap_typing u5 x = d x" using hu ty2 by simp
                    have lrel5: "lframe (ptr_span ptr) u5 (heap_w32.stack_ptr_release 1 ptr u5)"
                      by (rule w32_stack_release_local[OF al1 ty5])
                    have dpt5: "ptr_span ptr ∩ arena_fp u5 tgt = {}" using cu5 tB pB afs1 by blast
                    have dps5: "ptr_span ptr ∩ arena_fp u5 src = {}" using fs5 sstk sfd by blast
                    have Ut: "arena_rep (heap_w32.stack_ptr_release 1 ptr u5) tgt (reloc_tgt T ?cv) ∧
                              arena_fp (heap_w32.stack_ptr_release 1 ptr u5) tgt = arena_fp u5 tgt"
                      by (rule arena_rep_frame[OF cu5[THEN conjunct1] lrel5]) (use dpt5 in blast)
                    have Us: "arena_rep (heap_w32.stack_ptr_release 1 ptr u5) src (reloc_src S ?r0 ?rr (ptr_val tgt)) ∧
                              arena_fp (heap_w32.stack_ptr_release 1 ptr u5) src = arena_fp u5 src"
                      by (rule arena_rep_frame[OF P5[THEN conjunct1, unfolded S5] lrel5]) (use dps5 in blast)
                    have l05: "lframe (alloc.blk s src ∪ arena_fp s tgt ∪ (ptr_span ptr ∪ B)) s u5"
                    proof -
                      have "lframe (ptr_span ptr ∪ ((arena_fp ?s1 tgt ∪ ptr_span ptr) ∪ B) ∪ ptr_span c ∪ ptr_span c ∪
                                    ptr_span ?q) s u5"
                        using lframe_trans[OF lframe_trans[OF lframe_trans[OF l02 l1]
                                cu2[THEN conjunct2, THEN conjunct2]] l25] .
                      then show ?thesis by (rule lframe_mono) (use afs1 sc tB qb in blast)
                    qed
                    have lU: "lframe (alloc.blk s src ∪ arena_fp s tgt ∪ (ptr_span ptr ∪ B)) s
                                (heap_w32.stack_ptr_release 1 ptr u5)"
                      by (rule w32_stack_release[OF al1 l05]) blast
                    have eqR: "heap_w32.stack_ptr_release 1 ptr u6 =
                               heap_w32_update (λh. h(ref := ?rr)) (heap_w32.stack_ptr_release 1 ptr u5)"
                      using pr hu ok(4) by (simp add: e6 heap_w32.stack_ptr_release_def fun_upd_twist)
                    have fptU: "arena_fp (heap_w32.stack_ptr_release 1 ptr u5) tgt ⊆ arena_fp s tgt ∪ (ptr_span ptr ∪ B)"
                      using Ut cu5 tB by blast
                    have fpsU: "arena_fp (heap_w32.stack_ptr_release 1 ptr u5) src = arena_fp s src" using Us fs5 by simp
                    have EX: "∃u. heap_w32.stack_ptr_release 1 ptr u6 = heap_w32_update (λh. h(ref := ?rr)) u ∧
                                arena_rep u tgt (reloc_tgt T ?cv) ∧ arena_rep u src (reloc_src S ?r0 ?rr (ptr_val tgt)) ∧
                                arena_fp u src = arena_fp s src ∧
                                (∃B. lframe (alloc.blk s src ∪ arena_fp s tgt ∪ B) s u ∧
                                     sfresh s (arena_fp s tgt) B ∧ arena_fp u tgt ⊆ arena_fp s tgt ∪ B)"
                      using eqR Ut Us fpsU lU sfB fptU by blast
                    show ?thesis
                      using root_ptr_valid_cong[OF rvd ty6] ok(2) Rt Rs wref fps lR sfB fpt EX
                      unfolding reloc_post2_def asl by (simp add: True ne nre) blast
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


subsection ‹Writes of ‹watchers[j].reference››

text ‹‹watchers[j].reference = v› (‹&watchers[j].reference› is the ‹ref›
  argument of ‹ms_arena_reloc› in ‹ms_solver_reloc_all›), for a cell of list
  ‹i› below its size.›
lemma solver_rep_wl_ref_write:
  fixes v :: "32 word"
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)" and k: "k < length (fst (cst.wl cs ! i))"
  defines "q ≡ MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k"
  defines "t ≡ heap_w32_update (λh. h(PTR(32 word) &(q→[''reference_C'']) := v)) s"
  shows "IS_VALID(32 word) s (PTR(32 word) &(q→[''reference_C''])) ∧
         solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ((fst (cst.wl cs ! i))[k := (v, wblk (fst (cst.wl cs ! i) ! k))],
                                                       snd (cst.wl cs ! i))]⦈) ∧
         sstep s p {} t"
proof -
  let ?e = "ent s (swl p) i" let ?ws = "fst (cst.wl cs ! i)"
  let ?d = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s ?e)"
  let ?cap = "unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s ?e))"
  let ?y = "MsWatcher_C.reference_C_update (λ_. v) (heap_MsWatcher_C s q)"
  let ?w' = "(v, wblk (?ws ! k))"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note wr = we[THEN conjunct1]
  have cap: "k < ?cap" using watcher.rep_cap[OF wr] k by simp
  have cv: "IS_VALID(MsWatcher_C) s q" using watcher.rep_cell_valid[OF wr cap] by (simp add: q_def)
  have rv: "IS_VALID(32 word) s (PTR(32 word) &(q→[''reference_C'']))"
    using cv by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
  have csp: "ptr_span q ⊆ watcher.blk s ?e" using watcher.rep_cell_span[OF cap] by (simp add: q_def)
  have hv: "heap_MsWatcherVec_C t = heap_MsWatcherVec_C s" by (simp add: t_def)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s" by (simp_all add: t_def)
  have fr0: "lframe (ptr_span q) s t"
    unfolding t_def by (rule lframe_mono[OF lframe_heap_w32_upd0 watcher_ref_span]) simp
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?d +⇩p int j)" by (rule watcher.rep_cells[OF wr])
  have bound: "?cap * size_of TYPE(MsWatcher_C) ≤ addr_card" by (rule watcher.rep_bound[OF wr])
  have oth: "heap_MsWatcher_C t (?d +⇩p int j) = heap_MsWatcher_C s (?d +⇩p int j)"
    if "j < length (map wenc ?ws)" "j ≠ k" for j
  proof -
    have j: "j < ?cap" using that watcher.rep_cap[OF wr] by simp
    have "ptr_span (?d +⇩p int j) ∩ ptr_span q = {}"
      using root_cells_disj[OF cells bound j cap that(2)] by (simp add: q_def)
    then show ?thesis by (rule heap_MsWatcher_C_lframe[OF fr0])
  qed
  have yq: "heap_MsWatcher_C t q = ?y" by (simp add: t_def heap_MsWatcher_C_def)
  have nr: "watcher.rep t ?e ((map wenc ?ws)[k := ?y])"
    by (rule watcher.rep_set_cell[OF wr _ ty, THEN conjunct1]) (use k oth yq in ‹simp_all add: hv q_def›)
  have qv: "heap_MsWatcher_C s q = wenc (?ws ! k)"
    using watcher.rep_cell_val[OF wr, of k] k by (simp add: q_def)
  have yw: "?y = wenc ?w'" using qv by (simp add: wenc_def)
  have nr': "watcher.rep t ?e (map wenc (?ws[k := ?w']))" using nr yw by (simp add: map_update)
  have wra: "wrange (?ws[k := ?w'])"
    using we[THEN conjunct2] k by (auto simp: wrange_def dest: subsetD[OF set_update_subset_insert])
  have dt: "heap_MsWatchList_C t (wdata s (swl p) +⇩p int i) = heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)"
    by (simp add: t_def heap_MsWatchList_C_def)
  have H3: "(MsWatchList_C.dirty_C (heap_MsWatchList_C s (wdata s (swl p) +⇩p int i)) ≠ 0) = snd (cst.wl cs ! i)"
    by (rule wl_rep_dirty[OF r i])
  have sd: "sd_eq p s t" by (simp add: sd_eq_def t_def)
  have "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := (?ws[k := ?w'], snd (cst.wl cs ! i))]⦈) ∧ sstep s p {} t"
    by (rule solver_rep_entry_local[OF rep i fr0 _ nr' wra _ ty(2) _ sd])
       (use csp dt H3 in ‹auto simp: watcher.fp_def watcher.blk_def hv›)
  then show ?thesis using rv by simp
qed

section ‹Solver-level specifications›

lemma solver_arena_inner: "solver_rep s p cs ⟹ ptr_span p ∩ (arena_fp s (sar p) - ptr_span (sar p)) = {}"
  using solver_rep_cblk_span[of s p cs CAr] by (simp add: cblk_def)

lemma solver_arena_fp_sfp: "arena_fp s (sar p) ⊆ sfp s p"
  using cfp_sfp[of s p CAr] by simp

subsection ‹‹ms_arena_alloc(&solver->arena, lits, learnt, ref)››

text ‹‹lits› is any integer vector (‹&solver->add_tmp› in ‹add_clause›, the
  stack-local ‹learned› in ‹search›); it is only read.  ‹ref› is the caller's
  out cell, outside the solver footprint (a stack local in both callers).›
lemma ms_arena_alloc'_solver:
  assumes rep: "solver_rep s p cs" and rl: "int.rep s lits ws" and vr: "IS_VALID(32 word) s ref"
  assumes dr: "ptr_span ref ∩ sfp s p = {}"
  shows "ms_arena_alloc' (sar p) lits lt ref ∙ s ⦃λr t.
     (r = Result 1 ∧ alloc_ok (ar cs) (map sint ws) (lt ≠ 0) ∧
        solver_rep t p (cs⦇ar := aalloc (ar cs) (map sint ws) (lt ≠ 0)⦈) ∧
        heap_w32 t ref = of_nat (length (a_slots (ar cs))) ∧ (∀x∈ptr_span ref. heap_typing t x = heap_typing s x) ∧
        sstep s p (ptr_span ref) t) ∨
     (r = Result 0 ∧ solver_rep t p cs ∧ sfp t p = sfp s p ∧ (∃B. lframe B s t ∧ sfresh s {} B) ∧
        sstep s p {} t)⦄"
proof -
  note ar = solver_rep_arena[OF rep]
  have fps: "arena_fp s (sar p) ⊆ sfp s p" by (rule solver_arena_fp_sfp)
  have dr': "ptr_span ref ∩ arena_fp s (sar p) = {}" using dr fps by blast
  have ty: "∀x∈sfp s p. fst (heap_typing s x)" using solver_rep_typed[OF rep] by blast
  have st: "sfp s p ∩ stack_free (heap_typing s) = {}" by (rule solver_rep_stack_disj[OF rep])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_alloc'_spec_sd[OF ar rl vr dr' solver_rep_valid[OF rep] solver_arena_inner[OF rep]]])
    subgoal premises P for r t
    proof -
      have sd: "sd_eq p s t" using P by blast
      consider (ok) B where "r = Result 1" "alloc_ok (ar cs) (map sint ws) (lt ≠ 0)"
            "arena_rep t (sar p) (aalloc (ar cs) (map sint ws) (lt ≠ 0))"
            "heap_w32 t ref = of_nat (length (a_slots (ar cs)))" "∀x∈ptr_span ref. heap_typing t x = heap_typing s x"
            "lframe (arena_fp s (sar p) ∪ ptr_span ref ∪ B) s t" "sfresh s (arena_fp s (sar p)) B"
            "arena_fp t (sar p) ⊆ arena_fp s (sar p) ∪ B"
        | (fail) B where "r = Result 0" "lframe B s t" "sfresh s {} B"
        using P by blast
      then show ?thesis
      proof cases
        case ok
        have res: "solver_rep t p (cs⦇ar := aalloc (ar cs) (map sint ws) (lt ≠ 0)⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
          by (rule solver_rep_upd_arena[OF rep ok(6) _ ok(7) dr _ ok(8) sd_eq_sded[OF sd]])
             (use ok(3) in auto)
        have sf: "sfresh s (sfp s p) B" by (rule sfresh_mono[OF ok(7) fps subset_refl])
        have "sstep s p (ptr_span ref) t"
          by (rule sstepI[OF ok(6) _ sf]) (use fps res in auto)
        then show ?thesis using ok res by blast
      next
        case fail
        have d: "({} ∪ B) ∩ sfp s p = {}" by (rule frame_sfresh_disj[OF fail(3)]) (use ty st in auto)
        have fr: "solver_rep t p cs ∧ sfp t p = sfp s p"
          by (rule solver_rep_frame[OF rep fail(2)]) (use d in blast)
        have "sstep s p {} t"
          by (rule sstepI[OF fail(2) _ sfresh_mono[OF fail(3)]]) (use fr in auto)
        then show ?thesis using fail fr by blast
      qed
    qed
    done
qed

subsection ‹‹ms_arena_reloc(&solver->arena, ref, target)››

text ‹Garbage collection: the source is the solver arena, the target ‹tgt› the
  stack-local ‹MsArena› of ‹ms_solver_garbage_collect› (footprint outside the
  solver).  ‹ref› is a cell of the solver (a watcher reference, ‹reasons[v]›,
  ‹learnts[i]›, ‹clauses[i]›) outside both arena footprints.  For a fresh
  relocation the result is the write of ‹*ref› over a state ‹u› in which the
  solver represents ‹cs⦇ar := reloc_src …⦈›; the cell-write lemmas
  (‹solver_rep_wl_ref_write›, ‹solver_rep_cvec_set›) then give the solver after
  the write (corollaries below).›
lemma ms_arena_reloc'_solver:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wf (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes vr: "IS_VALID(32 word) s ref" and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr t.
    (heap_w32 s ref ∉ arefs (ar cs) ⟶ r = Result 0 ∧ t = s) ∧
    (heap_w32 s ref ∈ arefs (ar cs) ∧ s_reloced (aslot (ar cs) (heap_w32 s ref)) ⟶
       (if s_owner (aslot (ar cs) (heap_w32 s ref)) = ptr_val tgt ∧ s_reloc (aslot (ar cs) (heap_w32 s ref)) ∈ arefs T
        then r = Result 1 ∧ t = heap_w32_update (λh. h(ref := s_reloc (aslot (ar cs) (heap_w32 s ref)))) s
        else r = Result 0 ∧ t = s)) ∧
    (heap_w32 s ref ∈ arefs (ar cs) ∧ ¬ s_reloced (aslot (ar cs) (heap_w32 s ref)) ⟶
       (r = Result 1 ∧
          alloc_ok T (c_lits (s_cl (aslot (ar cs) (heap_w32 s ref)))) (c_learnt (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
          arena_rep t tgt (reloc_tgt T (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
          (∃u. t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u ∧
               solver_rep u p (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (length (a_slots T))) (ptr_val tgt)⦈) ∧
               arena_rep u tgt (reloc_tgt T (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
               sfp u p ⊆ sfp s p ∧ arena_fp u tgt ∩ sfp u p = {} ∧
               (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧ sfresh s (arena_fp s tgt) B ∧
                    arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
       (r = Result 0 ∧ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧
          (∃B. lframe B s t ∧ sfresh s {} B)))⦄"
proof -
  note ar = solver_rep_arena[OF rep]
  have fps: "arena_fp s (sar p) ⊆ sfp s p" by (rule solver_arena_fp_sfp)
  have ty: "∀x∈sfp s p. fst (heap_typing s x)" using solver_rep_typed[OF rep] by blast
  have st: "sfp s p ∩ stack_free (heap_typing s) = {}" by (rule solver_rep_stack_disj[OF rep])
  have ne: "sar p ≠ tgt"
  proof
    assume e: "sar p = tgt"
    have "ptr_span (sar p) ⊆ sfp s p" using fspan_sub[of p CAr] span_sfp[of p s] by auto
    moreover have "ptr_span tgt ⊆ arena_fp s tgt" by (rule arena_span_sub)
    ultimately show False using e dt ptr_span_self[of tgt] by blast
  qed
  have dst: "arena_fp s (sar p) ∩ arena_fp s tgt = {}" using fps dt by blast
  obtain c0 where c0: "alloc.rep s (sar p) c0" using arena_rep_alloc[OF ar] by blast
  have ab: "alloc.blk s (sar p) ⊆ arena_fp s (sar p) - ptr_span (sar p)"
    using alloc.rep_disj[OF c0] by (auto simp: arena_fp_def alloc.fp_def)
  have pin: "ptr_span p ∩ (arena_fp s (sar p) - ptr_span (sar p)) = {}" by (rule solver_arena_inner[OF rep])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_reloc'_spec2[OF ar wfs rt wft vr _ dr]])
     apply (use dst in blast)
    subgoal premises P for r t
    proof -
      note D = P[unfolded reloc_post2_def]
      let ?R = "heap_w32 s ref" let ?sl = "aslot (ar cs) (heap_w32 s ref)"
      show ?thesis
      proof (rule conjI[OF impI conjI[OF impI impI]])
        assume "?R ∉ arefs (ar cs)" then show "r = Result 0 ∧ t = s" using D by blast
      next
        assume "?R ∈ arefs (ar cs) ∧ s_reloced ?sl"
        then show "if s_owner ?sl = ptr_val tgt ∧ s_reloc ?sl ∈ arefs T
                   then r = Result 1 ∧ t = heap_w32_update (λh. h(ref := s_reloc ?sl)) s else r = Result 0 ∧ t = s"
          using D ne by blast
      next
        assume a: "?R ∈ arefs (ar cs) ∧ ¬ s_reloced ?sl"
        have D3: "(r = Result 1 ∧ alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl)) ∧
                     arena_rep t tgt (reloc_tgt T (s_cl ?sl)) ∧
                     (∃u. t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u ∧
                          arena_rep u tgt (reloc_tgt T (s_cl ?sl)) ∧
                          arena_rep u (sar p) (reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)) ∧
                          arena_fp u (sar p) = arena_fp s (sar p) ∧
                          (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧
                               sfresh s (arena_fp s tgt) B ∧ arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
                  (r = Result 0 ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧ (∃B. lframe B s t ∧ sfresh s {} B))"
          using D ne a by blast
        then show "(r = Result 1 ∧ alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl)) ∧
             arena_rep t tgt (reloc_tgt T (s_cl ?sl)) ∧
             (∃u. t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u ∧
                  solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈) ∧
                  arena_rep u tgt (reloc_tgt T (s_cl ?sl)) ∧
                  sfp u p ⊆ sfp s p ∧ arena_fp u tgt ∩ sfp u p = {} ∧
                  (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧ sfresh s (arena_fp s tgt) B ∧
                       arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
          (r = Result 0 ∧ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧
             (∃B. lframe B s t ∧ sfresh s {} B))"
        proof (elim disjE conjE exE)
          fix u Bn
          assume r1: "r = Result 1" and ok: "alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl))"
             and at: "arena_rep t tgt (reloc_tgt T (s_cl ?sl))"
             and tu: "t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u"
             and ut: "arena_rep u tgt (reloc_tgt T (s_cl ?sl))"
             and us: "arena_rep u (sar p) (reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt))"
             and uf: "arena_fp u (sar p) = arena_fp s (sar p)"
             and fr: "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) s u"
             and sf: "sfresh s (arena_fp s tgt) Bn" and tf: "arena_fp u tgt ⊆ arena_fp s tgt ∪ Bn"
          have sdB: "(arena_fp s tgt ∪ Bn) ∩ sfp s p = {}" by (rule frame_sfresh_disj[OF sf]) (use dt ty st in auto)
          have pd: "ptr_span p ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) = {}"
            using ab pin sdB span_sfp[of p s] by blast
          have sd: "sd_eq p s u" by (rule lframe_sd_eq[OF fr pd])
          have res: "solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈) ∧
                     sfp u p ⊆ sfp s p ∪ {}"
            by (rule solver_rep_upd_arena[where B="{}" and X="arena_fp s tgt ∪ Bn", OF rep fr _ _ _ us _ sd_eq_sded[OF sd]])
               (use ab sdB uf in auto)
          have "arena_fp u tgt ∩ sfp u p = {}" using res tf sdB by blast
          then show ?thesis using r1 ok at tu ut res fr sf tf by blast
        next
          fix Bf
          assume r0: "r = Result 0" and at: "arena_rep t tgt T" and af: "arena_fp t tgt = arena_fp s tgt"
             and fr: "lframe Bf s t" and sf: "sfresh s {} Bf"
          have d: "({} ∪ Bf) ∩ sfp s p = {}" by (rule frame_sfresh_disj[OF sf]) (use ty st in auto)
          have "solver_rep t p cs ∧ sfp t p = sfp s p" by (rule solver_rep_frame[OF rep fr]) (use d in blast)
          then show ?thesis using r0 at af fr sf by blast
        qed
      qed
    qed
    done
qed

subsection ‹‹ms_arena_init›, ‹ms_arena_release›, ‹ms_arena_move››

lemma ms_arena_init'_sd: "ms_arena_init' a x ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_arena_init'_def by (runs_to_vcg; simp add: sd_eq_def heap_MsArena_C_map_def)

lemma ms_arena_init'_spec_sd:
  assumes v: "IS_VALID(MsArena_C) s a"
  shows "ms_arena_init' a x ∙ s ⦃λr t. arena_rep t a (empty_arena (x ≠ 0)) ∧ arena_fp t a = ptr_span a ∧
                                     lframe (ptr_span a) s t ∧ sd_eq p s t⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_arena_init'_sd ms_arena_init'_spec[OF v]]]) auto

text ‹The proof of ‹ms_arena_release'_spec›, tracking the dedicated heap.›
lemma ms_arena_release'_spec_sd:
  assumes rep: "arena_rep s a A" and pa: "ptr_span p ∩ (arena_fp s a - ptr_span a) = {}"
  shows "ms_arena_release' a ∙ s ⦃λr t. arena_rep t a (empty_arena (a_xfield A)) ∧ arena_fp t a = ptr_span a ∧
           lframe (arena_fp s a) s t ∧ (∀x ∈ arena_fp s a - ptr_span a. ¬ fst (heap_typing t x)) ∧ sd_eq p s t⦄"
proof -
  let ?n = "length (a_slots A)"
  have cnt: "acount s a = ?n" by (rule arena_rep_count[OF rep])
  have va: "IS_VALID(MsArena_C) s a" by (rule arena_rep_valid[OF rep])
  have nb: "?n < 2 ^ 63" by (rule arena_count_bound[OF rep])
  obtain cs0 where cs0: "alloc.rep s a cs0" using arena_rep_alloc[OF rep] by blast
  define I where "I = (λ(i::64 word) u. unat i ≤ ?n ∧ arena_rep u a (aclear (unat i) A) ∧
      heap_MsArena_C u a = heap_MsArena_C s a ∧ lframe (arena_fp s a) s u ∧
      (∀k<unat i. ∀x∈lblk s a k. ¬ fst (heap_typing u x)) ∧
      (∀k. unat i ≤ k ⟶ k < ?n ⟶ lblk u a k = lblk s a k) ∧ sd_eq p s u)"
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
    have sdu: "sd_eq p s u" using Iu by (simp add: I_def)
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
      have sub2: "(lblk s a j ∪ alloc.blk s a) ∩ ptr_span a = {}"
        using ad[rule_format, of j] il alloc.rep_disj[OF cs0] by (auto simp: alloc.fp_def)
      have "ptr_span p ∩ (lblk s a j ∪ alloc.blk s a) = {}" using sub sub2 pa by blast
      then have sdu': "sd_eq p s u'" by (rule sd_eq_trans[OF sdu lframe_sd_eq[OF fr]])
      show "I (i + 1) u' ∧ unat i < ?n"
        unfolding I_def using i1 il ru' st hu fu' un' lb' sdu' by (simp add: j_def)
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
        and ile: "unat i ≤ ?n" and sdu: "sd_eq p s u"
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
            apply (rule runs_to_weaken[OF ms_arena_init'_spec_sd[OF vt, where p=p]])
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
              have "ptr_span p ∩ alloc.blk s a = {}" using pa alloc.rep_disj[OF cs0] sub by blast
              then have sdt: "sd_eq p u t" by (rule lframe_sd_eq[OF f2])
              have sdT: "sd_eq p s t'" by (rule sd_eq_trans[OF sd_eq_trans[OF sdu sdt] r(4)])
              show ?thesis using e r(2) fr ty sdT by simp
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


lemma ms_arena_release'_sd_vcg:
  "arena_rep s a A ⟹ ptr_span p ∩ (arena_fp s a - ptr_span a) = {} ⟹ (⋀r t. sd_eq p s t ⟹ Q r t) ⟹
   ms_arena_release' a ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to, rule runs_to_weaken[OF ms_arena_release'_spec_sd]) auto

lemma ms_arena_init'_sd_vcg: "(⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_arena_init' a x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_init'_sd]) auto

lemma ms_arena_move'_sd:
  assumes rd: "arena_rep s dst B" and pa: "ptr_span p ∩ (arena_fp s dst - ptr_span dst) = {}"
  shows "ms_arena_move' src dst ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_arena_move'_def
  supply ms_arena_release'_sd_vcg[OF rd pa, runs_to_vcg] ms_arena_init'_sd_vcg[where p=p, runs_to_vcg]
  by runs_to_vcg (auto simp: sd_eq_def heap_MsArena_C_map_def)

lemma ms_arena_move'_spec_sd:
  assumes rs: "arena_rep s src A" and rd: "arena_rep s dst B"
  assumes dis: "src ≠ dst ⟹ arena_fp s src ∩ arena_fp s dst = {}"
  assumes pa: "ptr_span p ∩ (arena_fp s dst - ptr_span dst) = {}"
  shows "ms_arena_move' src dst ∙ s ⦃λr t. sd_eq p s t ∧
     (if src = dst then t = s
      else arena_rep t dst A ∧ arena_rep t src (empty_arena (a_xfield A)) ∧
          arena_fp t dst = ptr_span dst ∪ (arena_fp s src - ptr_span src) ∧ arena_fp t src = ptr_span src ∧
          lframe (arena_fp s src ∪ arena_fp s dst) s t ∧
          (∀x ∈ arena_fp s dst - ptr_span dst. ¬ fst (heap_typing t x)))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_arena_move'_sd[OF rd pa] ms_arena_move'_spec[OF rs rd dis]])

subsection ‹Taking over typed (non-fresh) bytes›

text ‹‹solver_rep_upd› with ‹sfresh› weakened: the new bytes ‹B› may be typed
  (‹ms_arena_move› hands the blocks of a stack-local arena to the solver), they
  only must not meet the rest of the solver footprint.›
lemma solver_rep_upd':
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ cfp s p c ∪ B ∪ X" and fresh: "∀x∈B. x ∈ sfp s p ⟶ x ∈ cfp s p c"
  assumes X: "X ∩ sfp s p = {}"
  assumes new: "crep t p c cs'" and nfp: "cfp t p c ⊆ cfp s p c ∪ B"
  assumes ded: "sded p s t"
  assumes oth: "⋀c' u. c' ≠ c ⟹ crep u p c' cs' = crep u p c' cs"
  assumes sc: "scal_eq cs cs'" and nv: "nv cs' = length (ass cs')"
  assumes tc1: "c = CI ITrail ⟹ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs'"
  assumes tc2: "c ≠ CI ITrail ⟹ tcap cs' = tcap cs"
  assumes hf: "c = CHp ⟹ hfields t (shp p) = hfields s (shp p)"
  shows "solver_rep t p cs' ∧ sfp t p ⊆ sfp s p ∪ B"
proof -
  let ?F = "cfp s p c"
  have own: "OWN s p" by (rule solver_rep_OWN[OF rep])
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have Fs: "?F ⊆ sfp s p" by (rule cfp_sfp)
  have ty: "⋀x. x ∈ sfp s p ⟹ fst (heap_typing s x)" by (rule solver_rep_typed[OF rep])
  have st: "sfp s p ∩ stack_free (heap_typing s) = {}" by (rule solver_rep_stack_disj[OF rep])
  text ‹Bytes of the solver outside ‹F› are not in ‹A›.›
  have outA: "⋀x. x ∈ sfp s p ⟹ x ∉ ?F ⟹ x ∉ A"
  proof
    fix x assume x: "x ∈ sfp s p" "x ∉ ?F" "x ∈ A"
    then have "x ∈ B ∨ x ∈ X" using A by blast
    then show False
    proof
      assume "x ∈ B"
      then show False using fresh x by blast
    next
      assume "x ∈ X" then show False using X x by blast
    qed
  qed
  have dis: "⋀c'. c' ≠ c ⟹ A ∩ cfp s p c' = {}"
    using outA OWN_cfp_disj[OF own] cfp_sfp by blast
  have fr': "⋀c'. c' ≠ c ⟹ crep t p c' cs ∧ cfp t p c' = cfp s p c'"
    using crep_frame[OF solver_rep_crep[OF rep] fr dis] by blast
  have cb': "⋀c'. c' ≠ c ⟹ cblk t p c' = cblk s p c'"
    using fr' by (simp add: cblk_def)
  have crep_t: "crep t p c' cs'" for c'
  proof (cases "c' = c")
    case True then show ?thesis using new by simp
  next
    case False then show ?thesis using fr'[OF False] oth[OF False] by simp
  qed
  text ‹Sub-spans of the struct avoiding the field of ‹c›.›
  have inner: "⋀Y. Y ⊆ ptr_span p ⟹ Y ∩ fspan p c = {} ⟹ Y ∩ A = {}"
  proof -
    fix Y assume Y: "Y ⊆ ptr_span p" "Y ∩ fspan p c = {}"
    have "Y ∩ ?F = {}" by (rule OWN_inner_disj[OF own Y])
    then show "Y ∩ A = {}" using outA Y(1) span_sfp[of p s] by blast
  qed
  have pv: "ptr_val p ∉ A"
    using inner[of "{ptr_val p}"] ptr_span_self[of p] ptr_val_notin_fspan[of p c] by blast
  have "¬ ptr_span p ⊆ A" using pv ptr_span_self[of p] by blast
  then have vp': "IS_VALID(MsSolver_C) t p" by (rule lframe_valid_notin[OF fr _ vp])
  have pe: "heap_MsReal_C t (spe p) = heap_MsReal_C s (spe p)"
  proof -
    have "ptr_span (spe p) ∩ A = {}"
      using inner[OF spe_sub] fspan_spe_disj[of p c] by blast
    then show ?thesis using fr by (auto simp: lframe_def heaps_agree_def)
  qed
  have scal: "scalars_rep t p cs'"
    using solver_rep_scalars[OF rep] ded pe scalars_fields_cong[OF _ sc]
    by (simp add: scalars_rep_def sded_def)
  have hft: "hfields t (shp p) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
  proof (cases "c = CHp")
    case True then show ?thesis using hf solver_rep_hfields[OF rep] by simp
  next
    case False
    have "ptr_span (shp p) ∩ fspan p c = {}" using fspan_disj[OF False, of p] by (auto simp: Int_commute)
    then have "ptr_span (shp p) ∩ A = {}" by (intro inner) (use fspan_sub[of p CHp] in simp)
    then have "dedicated_heap_MsHeap_C t (shp p) = dedicated_heap_MsHeap_C s (shp p)"
      using fr by (auto simp: lframe_def heaps_agree_def)
    then show ?thesis using solver_rep_hfields[OF rep] by (simp add: hfields_def)
  qed
  have tct: "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp p ITrail))) = tcap cs'"
  proof (cases "c = CI ITrail")
    case True then show ?thesis using tc1 by simp
  next
    case False
    have "ptr_span (ivp p ITrail) ∩ fspan p c = {}"
      using fspan_disj[of "CI ITrail" c p] False by auto
    then have "ptr_span (ivp p ITrail) ∩ A = {}" by (intro inner) (use fspan_sub[of p "CI ITrail"] in simp)
    then have "heap_MsIntVec_C t (ivp p ITrail) = heap_MsIntVec_C s (ivp p ITrail)"
      using fr by (auto simp: lframe_def heaps_agree_def)
    then show ?thesis using solver_rep_tcap[OF rep] tc2[OF False] by simp
  qed
  text ‹Ownership in ‹t›.›
  have cbc: "cblk t p c ⊆ cblk s p c ∪ B"
    using nfp by (auto simp: cblk_def)
  have Bout: "⋀x. x ∈ B ⟹ x ∉ ?F ⟹ x ∉ sfp s p"
    using fresh by blast
  have own_t: "OWN t p"
    unfolding OWN_def
  proof (intro conjI allI impI)
    fix c' show "cblk t p c' ∩ ptr_span p = {}"
    proof (cases "c' = c")
      case True
      { fix x assume x: "x ∈ cblk t p c" "x ∈ ptr_span p"
        have xf: "x ∉ fspan p c" using x(1) by (simp add: cblk_def)
        have "x ∈ cblk s p c ∪ B" using x(1) cbc by blast
        then have False
        proof
          assume "x ∈ cblk s p c" then show False using x(2) OWN_cblk_span[OF own] by blast
        next
          assume "x ∈ B"
          moreover have "x ∉ ?F" using xf x(2) OWN_cfp_span[OF own, of c] by blast
          ultimately show False using Bout x(2) span_sfp by blast
        qed }
      then show ?thesis using True by blast
    next
      case False then show ?thesis using cb' OWN_cblk_span[OF own] by simp
    qed
  next
    fix c1 c2 :: comp assume ne: "c1 ≠ c2"
    show "cblk t p c1 ∩ cblk t p c2 = {}"
    proof (cases "c1 = c ∨ c2 = c")
      case False then show ?thesis using cb' own ne by (simp add: OWN_def)
    next
      case True
      have k: "⋀c'. c' ≠ c ⟹ cblk t p c ∩ cblk t p c' = {}"
      proof -
        fix c' assume c': "c' ≠ c"
        have "(?F ∪ B) ∩ cfp s p c' = {}"
          using OWN_cfp_disj[OF own c'[symmetric]] Bout cfp_sfp by blast
        moreover have "cblk t p c ⊆ ?F ∪ B" using cbc by (auto simp: cblk_def)
        moreover have "cblk t p c' ⊆ cfp s p c'" using cb'[OF c'] by (auto simp: cblk_def)
        ultimately show "cblk t p c ∩ cblk t p c' = {}" by blast
      qed
      show ?thesis using True ne k[of c2] k[of c1] by (auto simp: Int_commute)
    qed
  qed
  have "solver_rep t p cs'"
    unfolding solver_rep_def using vp' crep_t own_t scal nv tct hft by blast
  moreover have "sfp t p ⊆ sfp s p ∪ B"
  proof -
    { fix c' have "cblk t p c' ⊆ sfp s p ∪ B"
        using cbc cb'[of c'] cblk_sfp[of s p] by (cases "c' = c") auto }
    then show ?thesis by (auto simp: sfp_def)
  qed
  ultimately show ?thesis by blast
qed

lemma solver_rep_upd_arena':
  assumes rep: "solver_rep s p cs"
  assumes fr: "lframe A s t" and A: "A ⊆ arena_fp s (sar p) ∪ B ∪ X"
  assumes fresh: "∀x∈B. x ∈ sfp s p ⟶ x ∈ arena_fp s (sar p)" and X: "X ∩ sfp s p = {}"
  assumes new: "arena_rep t (sar p) AR" and nb: "arena_fp t (sar p) ⊆ arena_fp s (sar p) ∪ B"
  assumes ded: "sded p s t"
  shows "solver_rep t p (cs⦇ar := AR⦈) ∧ sfp t p ⊆ sfp s p ∪ B"
proof (rule solver_rep_upd'[OF rep fr _ _ X _ _ ded, of CAr B])
  show "crep u p c' (cs⦇ar := AR⦈) = crep u p c' cs" if "c' ≠ CAr" for c' u
    using that by (cases c') auto
qed (use A fresh new nb solver_rep_nv[OF rep] in ‹auto simp: scal_eq_def›)

subsection ‹‹ms_arena_move(target, &solver->arena)››

text ‹End of ‹ms_solver_garbage_collect›: the stack-local target arena ‹src›
  (footprint outside the solver) replaces the solver arena.›
lemma ms_arena_move'_solver:
  assumes rep: "solver_rep s p cs" and rs: "arena_rep s src A" and ds: "arena_fp s src ∩ sfp s p = {}"
  shows "ms_arena_move' src (sar p) ∙ s ⦃λr t.
     solver_rep t p (cs⦇ar := A⦈) ∧ arena_rep t src (empty_arena (a_xfield A)) ∧ arena_fp t src = ptr_span src ∧
     lframe (sfp s p ∪ arena_fp s src) s t ∧ sfp t p ⊆ sfp s p ∪ (arena_fp s src - ptr_span src) ∧
     (∀x ∈ arena_fp s (sar p) - ptr_span (sar p). ¬ fst (heap_typing t x))⦄"
proof -
  note ar = solver_rep_arena[OF rep]
  have fps: "arena_fp s (sar p) ⊆ sfp s p" by (rule solver_arena_fp_sfp)
  have ne: "src ≠ sar p"
  proof
    assume e: "src = sar p"
    have "ptr_span (sar p) ⊆ sfp s p" using fspan_sub[of p CAr] span_sfp[of p s] by auto
    moreover have "ptr_span src ⊆ arena_fp s src" by (rule arena_span_sub)
    ultimately show False using e ds ptr_span_self[of src] by blast
  qed
  have dis: "arena_fp s src ∩ arena_fp s (sar p) = {}" using ds fps by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_move'_spec_sd[OF rs ar _ solver_arena_inner[OF rep]]])
     apply (rule dis)
    subgoal premises P for r t
    proof -
      have o: "sd_eq p s t" "arena_rep t (sar p) A" "arena_rep t src (empty_arena (a_xfield A))"
              "arena_fp t (sar p) = ptr_span (sar p) ∪ (arena_fp s src - ptr_span src)" "arena_fp t src = ptr_span src"
              "lframe (arena_fp s src ∪ arena_fp s (sar p)) s t"
              "∀x ∈ arena_fp s (sar p) - ptr_span (sar p). ¬ fst (heap_typing t x)"
        using P ne by auto
      have sp: "ptr_span (sar p) ⊆ arena_fp s (sar p)" by (rule arena_span_sub)
      have res: "solver_rep t p (cs⦇ar := A⦈) ∧ sfp t p ⊆ sfp s p ∪ (arena_fp s src - ptr_span src)"
        by (rule solver_rep_upd_arena'[where X="arena_fp s src", OF rep o(6) _ _ _ o(2) _ sd_eq_sded[OF o(1)]])
           (use ds o(4) sp in auto)
      have "lframe (sfp s p ∪ arena_fp s src) s t" by (rule lframe_mono[OF o(6)]) (use fps in blast)
      then show ?thesis using res o by blast
    qed
    done
qed

subsection ‹Relocating a reference held in ‹reasons›, ‹learnts› or ‹clauses››

lemma cfp_heap_w32_update[simp]: "cfp (heap_w32_update g u) p c = cfp u p c"
  by (cases c) (simp_all add: int.fp_def int.blk_def cref.fp_def cref.blk_def
            real.fp_def real.blk_def heap_fp_def wl_fp_def wlist.fp_def wlist.blk_def
            watcher.blk_def arena_fp_def alloc.fp_def alloc.blk_def lblk_def)

lemma sfp_heap_w32_update[simp]: "sfp (heap_w32_update g u) p = sfp u p"
  by (simp add: sfp_def cblk_def)

lemma arena_fp_heap_w32_update[simp]: "arena_fp (heap_w32_update g u) a = arena_fp u a"
  by (simp add: arena_fp_def alloc.fp_def alloc.blk_def lblk_def int.blk_def)

lemma heap_MsWatcherVec_C_lframe':
  "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ heap_MsWatcherVec_C t v = heap_MsWatcherVec_C s v"
  by (simp add: lframe_def heaps_agree_def)

lemma heap_MsCRefVec_C_lframe':
  "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ heap_MsCRefVec_C t v = heap_MsCRefVec_C s v"
  by (simp add: lframe_def heaps_agree_def)

lemma reloc_region_sfp:
  assumes rep: "solver_rep s p cs" and dt: "arena_fp s tgt ∩ sfp s p = {}" and sf: "sfresh s (arena_fp s tgt) B"
  shows "(arena_fp s tgt ∪ B) ∩ sfp s p = {}"
  by (rule frame_sfresh_disj[OF sf dt]) (use solver_rep_typed[OF rep] solver_rep_stack_disj[OF rep] in auto)

text ‹The region written by a fresh relocation (before ‹*ref›) avoids the
  solver struct.›
lemma reloc_region_struct:
  assumes rep: "solver_rep s p cs" and dt: "arena_fp s tgt ∩ sfp s p = {}" and sf: "sfresh s (arena_fp s tgt) B"
  shows "ptr_span p ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) = {}"
proof -
  obtain c0 where c0: "alloc.rep s (sar p) c0" using arena_rep_alloc[OF solver_rep_arena[OF rep]] by blast
  have ab: "alloc.blk s (sar p) ⊆ arena_fp s (sar p) - ptr_span (sar p)"
    using alloc.rep_disj[OF c0] by (auto simp: arena_fp_def alloc.fp_def)
  have "(arena_fp s tgt ∪ B) ∩ sfp s p = {}"
    by (rule frame_sfresh_disj[OF sf dt]) (use solver_rep_typed[OF rep] solver_rep_stack_disj[OF rep] in auto)
  then show ?thesis using ab solver_arena_inner[OF rep] span_sfp[of p s] by blast
qed

lemma ms_arena_reloc'_solver_cvec:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wf (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes k: "0 ≤ k" "nat k < length (cget f cs)"
  defines "ref ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (cvp p f)) +⇩p k"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr t.
    (r = Result 0 ⟶ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧
                     (∃B. lframe B s t ∧ sfresh s {} B)) ∧
    (r = Result 1 ⟶ heap_w32 s ref ∈ arefs (ar cs) ∧
       ((s_reloced (aslot (ar cs) (heap_w32 s ref)) ∧
           solver_rep t p (cupd f (λxs. xs[nat k := s_reloc (aslot (ar cs) (heap_w32 s ref))]) cs) ∧
           sstep s p {} t ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt) ∨
        (¬ s_reloced (aslot (ar cs) (heap_w32 s ref)) ∧
           alloc_ok T (c_lits (s_cl (aslot (ar cs) (heap_w32 s ref)))) (c_learnt (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
           arena_rep t tgt (reloc_tgt T (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
           solver_rep t p (cupd f (λxs. xs[nat k := of_nat (length (a_slots T))])
                             (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (length (a_slots T))) (ptr_val tgt)⦈)) ∧
           sfp t p ⊆ sfp s p ∧ arena_fp t tgt ∩ sfp t p = {} ∧
           (∃B. lframe (sfp s p ∪ arena_fp s tgt ∪ B) s t ∧ sfresh s (arena_fp s tgt) B ∧
                arena_fp t tgt ⊆ arena_fp s tgt ∪ B))))⦄"
proof -
  note cr = solver_rep_cvec[OF rep, of f]
  have kk: "int (nat k) = k" using k by simp
  have cap: "nat k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (cvp p f)))"
    using cref.rep_cap[OF cr] k by simp
  have rsp: "ptr_span ref ⊆ cref.blk s (cvp p f)"
    using cref.rep_cell_span[OF cap] kk by (simp add: ref_def)
  have rb: "cref.blk s (cvp p f) ⊆ cfp s p (CC f)" by (auto simp: cref.fp_def)
  have rs: "ptr_span ref ⊆ sfp s p" using rsp rb cfp_sfp[of s p "CC f"] by blast
  have dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
    using rsp rb solver_rep_cfp_disj[OF rep, of "CC f" CAr] rs dt by auto
  have vr: "IS_VALID(32 word) s ref" using solver_rep_cvec_set[OF rep k] by (simp add: ref_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_reloc'_solver[OF rep wfs rt wft dt vr dr]])
    subgoal premises P for r t
    proof -
      let ?R = "heap_w32 s ref" let ?sl = "aslot (ar cs) (heap_w32 s ref)"
      have t0: "r = Result 0 ⟹ t = s ⟹ ?thesis"
        using rep rt by (auto intro!: exI[of _ "{}"])
      show ?thesis
      proof (cases "?R ∈ arefs (ar cs)")
        case False then show ?thesis using conjunct1[OF P] t0 by blast
      next
        case Rin: True
        show ?thesis
        proof (cases "s_reloced ?sl")
          case True
          show ?thesis
          proof (cases "s_owner ?sl = ptr_val tgt ∧ s_reloc ?sl ∈ arefs T")
            case False then show ?thesis using conjunct1[OF conjunct2[OF P]] t0 Rin True by auto
          next
            case ok: True
            have r1: "r = Result 1" and tt: "t = heap_w32_update (λh. h(ref := s_reloc ?sl)) s"
              using conjunct1[OF conjunct2[OF P]] Rin True ok by auto
            note cs1 = solver_rep_cvec_set[OF rep k, of "s_reloc ?sl", folded ref_def, folded tt]
            have lf: "lframe (ptr_span ref) s t" unfolding tt by (rule lframe_heap_w32_upd0) simp
            have "arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt"
              by (rule arena_rep_frame[OF rt lf]) (use dr in blast)
            then show ?thesis using r1 Rin True cs1 by auto
          qed
        next
          case nre: False
          have D: "(r = Result 1 ∧ alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl)) ∧
                     arena_rep t tgt (reloc_tgt T (s_cl ?sl)) ∧
                     (∃u. t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u ∧
                          solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈) ∧
                          arena_rep u tgt (reloc_tgt T (s_cl ?sl)) ∧
                          sfp u p ⊆ sfp s p ∧ arena_fp u tgt ∩ sfp u p = {} ∧
                          (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧ sfresh s (arena_fp s tgt) B ∧
                               arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
                  (r = Result 0 ∧ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧
                     arena_fp t tgt = arena_fp s tgt ∧ (∃B. lframe B s t ∧ sfresh s {} B))"
            using conjunct2[OF conjunct2[OF P]] Rin nre by blast
          then show ?thesis
          proof (elim disjE conjE exE)
            fix u Bn
            assume r1: "r = Result 1" and ok: "alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl))"
               and at: "arena_rep t tgt (reloc_tgt T (s_cl ?sl))"
               and tu: "t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u"
               and ru: "solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈)"
               and su: "sfp u p ⊆ sfp s p" and du: "arena_fp u tgt ∩ sfp u p = {}"
               and fr: "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) s u"
               and sf: "sfresh s (arena_fp s tgt) Bn" and tf: "arena_fp u tgt ⊆ arena_fp s tgt ∪ Bn"
            have pd: "ptr_span p ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) = {}"
              by (rule reloc_region_struct[OF rep dt sf])
            have "ptr_span (cvp p f) ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) = {}"
              using pd fspan_sub[of p "CC f"] by auto
            then have hv: "heap_MsCRefVec_C u (cvp p f) = heap_MsCRefVec_C s (cvp p f)"
              by (rule heap_MsCRefVec_C_lframe'[OF fr])
            have k': "0 ≤ k" "nat k < length (cget f (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈))"
              using k by simp_all
            note cs1 = solver_rep_cvec_set[OF ru k', of "of_nat (length (a_slots T))", unfolded hv, folded ref_def, folded tu]
            have abl: "alloc.blk s (sar p) ⊆ sfp s p" using solver_arena_fp_sfp[of s p] by (auto simp: arena_fp_def alloc.fp_def)
            have lw: "lframe (ptr_span ref) u t" unfolding tu by (rule lframe_heap_w32_upd0) simp
            have lt: "lframe (sfp s p ∪ arena_fp s tgt ∪ Bn) s t"
              by (rule lframe_mono[OF lframe_trans[OF fr lw]]) (use abl rs in blast)
            show ?thesis using r1 Rin nre ok at cs1 su du sf tf lt by (auto simp: tu)
          next
            fix Bf
            assume "r = Result 0" "solver_rep t p cs" "sfp t p = sfp s p" "arena_rep t tgt T"
                   "arena_fp t tgt = arena_fp s tgt" "lframe Bf s t" "sfresh s {} Bf"
            then show ?thesis by auto
          qed
        qed
      qed
    qed
    done
qed

subsection ‹Relocating a watcher reference›

lemma ms_arena_reloc'_solver_wl:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wf (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes i: "i < length (cst.wl cs)" and k: "k < length (fst (cst.wl cs ! i))"
  defines "ref ≡ PTR(32 word) &((MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) i)) +⇩p int k)→[''reference_C''])"
  defines "upd ≡ λv c. c⦇cst.wl := (cst.wl c)[i := ((fst (cst.wl c ! i))[k := (v, wblk (fst (cst.wl c ! i) ! k))],
                                                    snd (cst.wl c ! i))]⦈"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr t.
    (r = Result 0 ⟶ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧
                     (∃B. lframe B s t ∧ sfresh s {} B)) ∧
    (r = Result 1 ⟶ heap_w32 s ref ∈ arefs (ar cs) ∧
       ((s_reloced (aslot (ar cs) (heap_w32 s ref)) ∧
           solver_rep t p (upd (s_reloc (aslot (ar cs) (heap_w32 s ref))) cs) ∧
           sstep s p {} t ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt) ∨
        (¬ s_reloced (aslot (ar cs) (heap_w32 s ref)) ∧
           alloc_ok T (c_lits (s_cl (aslot (ar cs) (heap_w32 s ref)))) (c_learnt (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
           arena_rep t tgt (reloc_tgt T (s_cl (aslot (ar cs) (heap_w32 s ref)))) ∧
           solver_rep t p (upd (of_nat (length (a_slots T)))
                             (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (length (a_slots T))) (ptr_val tgt)⦈)) ∧
           sfp t p ⊆ sfp s p ∧ arena_fp t tgt ∩ sfp t p = {} ∧
           (∃B. lframe (sfp s p ∪ arena_fp s tgt ∪ B) s t ∧ sfresh s (arena_fp s tgt) B ∧
                arena_fp t tgt ⊆ arena_fp s tgt ∪ B))))⦄"
proof -
  let ?e = "ent s (swl p) i"
  let ?q = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s ?e) +⇩p int k"
  have r: "wl_rep s (swl p) (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note wr = wl_rep_entry[OF r i, THEN conjunct1]
  have cap: "k < unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s ?e))" using watcher.rep_cap[OF wr] k by simp
  have qb: "ptr_span ?q ⊆ watcher.blk s ?e" using watcher.rep_cell_span[OF cap] by simp
  have wfp: "watcher.blk s ?e ⊆ cfp s p CWl" using wl_ent_fp[OF r i] by (auto simp: watcher.fp_def)
  have rsp: "ptr_span ref ⊆ cfp s p CWl" using watcher_ref_span[of ?q] qb wfp by (simp add: ref_def)
  have rs: "ptr_span ref ⊆ sfp s p" using rsp cfp_sfp[of s p CWl] by blast
  have dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
    using rsp solver_rep_cfp_disj[OF rep, of CWl CAr] rs dt by auto
  have vr: "IS_VALID(32 word) s ref" using solver_rep_wl_ref_write[OF rep i k] by (simp add: ref_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_reloc'_solver[OF rep wfs rt wft dt vr dr]])
    subgoal premises P for r t
    proof -
      let ?R = "heap_w32 s ref" let ?sl = "aslot (ar cs) (heap_w32 s ref)"
      have t0: "r = Result 0 ⟹ t = s ⟹ ?thesis"
        using rep rt by (auto intro!: exI[of _ "{}"])
      show ?thesis
      proof (cases "?R ∈ arefs (ar cs)")
        case False then show ?thesis using conjunct1[OF P] t0 by blast
      next
        case Rin: True
        show ?thesis
        proof (cases "s_reloced ?sl")
          case True
          show ?thesis
          proof (cases "s_owner ?sl = ptr_val tgt ∧ s_reloc ?sl ∈ arefs T")
            case False then show ?thesis using conjunct1[OF conjunct2[OF P]] t0 Rin True by auto
          next
            case ok: True
            have r1: "r = Result 1" and tt: "t = heap_w32_update (λh. h(ref := s_reloc ?sl)) s"
              using conjunct1[OF conjunct2[OF P]] Rin True ok by auto
            note w1 = solver_rep_wl_ref_write[OF rep i k, of "s_reloc ?sl", folded ref_def, folded tt]
            have lf: "lframe (ptr_span ref) s t" unfolding tt by (rule lframe_heap_w32_upd0) simp
            have "arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt"
              by (rule arena_rep_frame[OF rt lf]) (use dr in blast)
            then show ?thesis using r1 Rin True w1 by (auto simp: upd_def)
          qed
        next
          case nre: False
          have D: "(r = Result 1 ∧ alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl)) ∧
                     arena_rep t tgt (reloc_tgt T (s_cl ?sl)) ∧
                     (∃u. t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u ∧
                          solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈) ∧
                          arena_rep u tgt (reloc_tgt T (s_cl ?sl)) ∧
                          sfp u p ⊆ sfp s p ∧ arena_fp u tgt ∩ sfp u p = {} ∧
                          (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧ sfresh s (arena_fp s tgt) B ∧
                               arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
                  (r = Result 0 ∧ solver_rep t p cs ∧ sfp t p = sfp s p ∧ arena_rep t tgt T ∧
                     arena_fp t tgt = arena_fp s tgt ∧ (∃B. lframe B s t ∧ sfresh s {} B))"
            using conjunct2[OF conjunct2[OF P]] Rin nre by blast
          then show ?thesis
          proof (elim disjE conjE exE)
            fix u Bn
            assume r1: "r = Result 1" and ok: "alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl))"
               and at: "arena_rep t tgt (reloc_tgt T (s_cl ?sl))"
               and tu: "t = heap_w32_update (λh. h(ref := of_nat (length (a_slots T)))) u"
               and ru: "solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈)"
               and su: "sfp u p ⊆ sfp s p" and du: "arena_fp u tgt ∩ sfp u p = {}"
               and fr: "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) s u"
               and sf: "sfresh s (arena_fp s tgt) Bn" and tf: "arena_fp u tgt ⊆ arena_fp s tgt ∪ Bn"
            let ?G = "alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn"
            have pd: "ptr_span p ∩ ?G = {}" by (rule reloc_region_struct[OF rep dt sf])
            have sdB: "(arena_fp s tgt ∪ Bn) ∩ sfp s p = {}" by (rule reloc_region_sfp[OF rep dt sf])
            have abl: "alloc.blk s (sar p) ⊆ cfp s p CAr" by (auto simp: arena_fp_def alloc.fp_def)
            have gw: "?G ∩ cfp s p CWl = {}"
              using abl solver_rep_cfp_disj[OF rep, of CWl CAr] sdB cfp_sfp[of s p CWl] by blast
            have hw: "heap_MsWatchListVec_C u (swl p) = heap_MsWatchListVec_C s (swl p)"
              by (rule heap_MsWatchListVec_C_lframe[OF fr]) (use pd fspan_sub[of p CWl] in auto)
            have eu: "ent u (swl p) i = ?e" using hw by simp
            have "ptr_span ?e ⊆ cfp s p CWl"
              using ent_span_blk[of i s "swl p"] wl_rep_cap[OF r] i by (auto simp: wl_fp_def wlist.fp_def)
            then have "ptr_span ?e ∩ ?G = {}" using gw by blast
            then have hv: "heap_MsWatcherVec_C u ?e = heap_MsWatcherVec_C s ?e"
              by (rule heap_MsWatcherVec_C_lframe'[OF fr])
            have i': "i < length (cst.wl (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈))"
                 and k': "k < length (fst (cst.wl (cs⦇ar := reloc_src (ar cs) ?R (of_nat (length (a_slots T))) (ptr_val tgt)⦈) ! i))"
              using i k by simp_all
            note w1 = solver_rep_wl_ref_write[OF ru i' k', of "of_nat (length (a_slots T))", unfolded eu hv, folded ref_def, folded tu]
            have lw: "lframe (ptr_span ref) u t" unfolding tu by (rule lframe_heap_w32_upd0) simp
            have abs: "alloc.blk s (sar p) ⊆ sfp s p" using abl cfp_sfp[of s p CAr] by blast
            have lt: "lframe (sfp s p ∪ arena_fp s tgt ∪ Bn) s t"
              by (rule lframe_mono[OF lframe_trans[OF fr lw]]) (use abs rs in blast)
            show ?thesis using r1 Rin nre ok at w1 su du sf tf lt by (auto simp: tu upd_def)
          next
            fix Bf
            assume "r = Result 0" "solver_rep t p cs" "sfp t p = sfp s p" "arena_rep t tgt T"
                   "arena_fp t tgt = arena_fp s tgt" "lframe Bf s t" "sfresh s {} Bf"
            then show ?thesis by auto
          qed
        qed
      qed
    qed
    done
qed

end
