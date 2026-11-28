(* C-level representation of the simplifier's occurrence table
   (MsOccurrenceVec of MsOccurrence = { MsCRefVec refs; bool dirty }),
   isabelle/SIMP_PLAN.md WP2.

   - occv: the vec_inst interpretation for MsOccurrenceVec (cells
     MsOccurrence_C; struct and cell heaps are derived, the data field of the
     vector and the refs field of a cell are addressable), allocator wrappers,
     ms_occurrence_vec_{init,reserve,clear}'_spec, and preservation of any
     disjoint vector (<v>.ms_occurrence_vec_{reserve,clear}'_other for every
     vec_inst interpretation <v>).
   - occ_rep s w OC (OC :: (32 word list × bool) list): outer vector + the refs
     MsCRefVec of every entry (cref.rep) + dirty flag; inner blocks pairwise
     disjoint and disjoint from the outer footprint.  Footprint occ_fp.
     This is the pattern of wl_rep (Solver_Rep) with watcher := cref.
   - The four frame_rep properties of Simp_Rep (occ_rep_frame, occ_rep_span,
     occ_rep_typed, occ_rep_stack_disj; bundled as occ_frame_rep_props, so
     "interpretation frame_rep occ_rep occ_fp" is by unfold_locales), entry
     access, entry update (occ_rep_upd_entry), relocation by reserve
     (ms_occurrence_vec_reserve'_occ), clear (ms_occurrence_vec_clear'_occ),
     direct writes (dirty flag, refs cell, refs size), the new entry of
     ms_simp_new_var (ms_cref_vec_init'_occ_spare, occ_rep_spare_dirty_write,
     occ_rep_extend) and cref push/reserve/clear on one entry
     (ms_cref_vec_{push,reserve,clear}'_occ). *)
theory Occ_Vec
  imports "MiniSat_AC2.Solver_Field_Ops"
begin

section ‹Derived heaps of ‹MsOccurrenceVec› and ‹MsOccurrence››

lemma occvec_data_span:
  "ptr_span (PTR(MsOccurrence_C ptr) &(p→[''data_C''])) ⊆ ptr_span (p::MsOccurrenceVec_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsOccurrence_C ptr" and p=p and f="[''data_C'']"]
  by simp

lemma occ_refs_span:
  "ptr_span (PTR(MsCRefVec_C) &(p→[''refs_C''])) ⊆ ptr_span (p::MsOccurrence_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsCRefVec_C" and p=p and f="[''refs_C'']"]
  by simp

lemma lframe_heap_MsOccurrenceVec_C_map0: "lframe (ptr_span p) s (heap_MsOccurrenceVec_C_map p f s)"
  unfolding heap_MsOccurrenceVec_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF occvec_data_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def)

lemma lframe_heap_MsOccurrenceVec_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsOccurrenceVec_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsOccurrenceVec_C_map0])

lemma lframe_heap_MsOccurrence_C_map0: "lframe (ptr_span p) s (heap_MsOccurrence_C_map p f s)"
  unfolding heap_MsOccurrence_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF occ_refs_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def)

lemma lframe_heap_MsOccurrence_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsOccurrence_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsOccurrence_C_map0])

lemma heap_MsOccurrenceVec_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsOccurrenceVec_C t p = heap_MsOccurrenceVec_C s p"
proof -
  have "ptr_span (PTR(MsOccurrence_C ptr) &(p→[''data_C''])) ∩ A = {}"
    using occvec_data_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsOccurrenceVec_C_def lframe_def heaps_agree_def)
qed

lemma heap_MsOccurrence_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsOccurrence_C t p = heap_MsOccurrence_C s p"
proof -
  have "ptr_span (PTR(MsCRefVec_C) &(p→[''refs_C''])) ∩ A = {}"
    using occ_refs_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsOccurrence_C_def lframe_def heaps_agree_def)
qed

section ‹The vector interpretation›

interpretation occv: vec_inst
  "λs v. MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s v)" "λs v. MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C s v)"
  "λs v. MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v)" heap_MsOccurrence_C "λq. q"
  apply unfold_locales
  subgoal by (simp add: heap_MsOccurrenceVec_C_lframe)
  subgoal by (erule (1) heap_MsOccurrence_C_lframe)
  subgoal by (erule heap_MsOccurrence_C.read_commutes)
  by simp_all

definition realloc_occurrences_L :: "MsOccurrence_C ptr ⇒ 64 word ⇒ (unit, MsOccurrence_C ptr, lifted_globals) spec_monad" where
  "realloc_occurrences_L p n ≡ exec_concrete lift_global_heap (ms_realloc_occurrences' p n)"
definition free_occurrences_L :: "MsOccurrence_C ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_occurrences_L p ≡ exec_concrete lift_global_heap (ms_free_occurrences' p)"

lemmas fold_occurrences_L = realloc_occurrences_L_def[symmetric] free_occurrences_L_def[symmetric]

lemma realloc_occurrences_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ occv.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_occurrences_L p n ∙ s ⦃Q⦄"
  unfolding realloc_occurrences_L_def ms_realloc_occurrences'_def
  by (rule occv.realloc_lifted) (auto simp: occv.realloc_post_def)

lemma free_occurrences_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. occv.free_post p s t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ⦃Q⦄"
  unfolding free_occurrences_L_def ms_free_occurrences'_def by (rule occv.free_lifted)

lemma lframe_occvec_map2:
  "lframe (ptr_span v) s (heap_MsOccurrenceVec_C_map v g (heap_MsOccurrenceVec_C_map v f s))"
  by (rule lframe_mono[OF lframe_trans[OF lframe_heap_MsOccurrenceVec_C_map0 lframe_heap_MsOccurrenceVec_C_map0]]) simp

section ‹Specifications of the outer vector operations›

lemma ms_occurrence_vec_init'_spec:
  "IS_VALID(MsOccurrenceVec_C) s v ⟹
   ms_occurrence_vec_init' v ∙ s ⦃λr t. occv.rep t v [] ∧ occv.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  unfolding ms_occurrence_vec_init'_def
  apply runs_to_vcg
    apply (simp add: occv.rep_def occv.blk_def heap_MsOccurrenceVec_C.read_write_same)
   apply (simp add: occv.blk_def heap_MsOccurrenceVec_C.read_write_same)
  apply (rule lframe_heap_MsOccurrenceVec_C_map[where p=v])
  apply simp
  done

lemma limit_occ: "(if 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsOccurrence_C)) < (0x7FFFFFFE :: 64 word)
     then 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsOccurrence_C)) AND 0xFFFFFFFFFFFFFFFE
     else 0x7FFFFFFE) = 0x7FFFFFFE"
  by simp

lemma occ_reserve_ok:
  assumes rep: "occv.rep s v xs"
  assumes a: "¬ mc ≤ MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v)" "¬ 0x7FFFFFFE < mc"
             "¬ 0x7FFFFFFE < MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v)"
             "¬ 0x7FFFFFFE - MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v) <
                max geo (mc - MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "occv.realloc_post (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s v))
     (unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v) +
            max geo (mc - MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "t1 ≡ heap_MsOccurrenceVec_C_map v (λ_. MsOccurrenceVec_C.data_C_update (λ_. q) (heap_MsOccurrenceVec_C t v)) t"
  defines "t' ≡ heap_MsOccurrenceVec_C_map v (λ_. MsOccurrenceVec_C.capacity_C_update
     (λ_. MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v) +
            max geo (mc - MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))
     (heap_MsOccurrenceVec_C t1 v)) t1"
  shows "IS_VALID(MsOccurrenceVec_C) t v ∧ occv.rep t' v xs ∧
         unat mc ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C t' v)) ∧
         lframe (occv.fp s v ∪ occv.blk t' v) s t' ∧ fresh_in s (occv.fp s v) (occv.blk t' v) ∧
         ¬ unat mc ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v))"
proof (rule occv.reserve_success[OF rep a q post])
  show "lframe (ptr_span v) t t'" unfolding t'_def t1_def by (rule lframe_occvec_map2)
qed (simp_all add: t'_def t1_def heap_MsOccurrenceVec_C.read_write_same)

lemma ms_occurrence_vec_reserve'_spec:
  assumes rep: "occv.rep s v xs"
  shows "ms_occurrence_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ occv.rep t v xs ∧ unat mc ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C t v)) ∧
       lframe (occv.fp s v ∪ occv.blk t v) s t ∧ fresh_in s (occv.fp s v) (occv.blk t v) ∧
       (unat mc ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_occurrence_vec_reserve'_def fold_occurrences_L if_less_max limit_occ
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule occv.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def occv.fp_def)
  subgoal by (rule occv.rep_realloc_pre[OF rep])
  subgoal by (rule occv.rep_old_cells[OF rep])
  subgoal premises p using occ_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using occ_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using occ_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using occ_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using occ_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using occ_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

lemma ms_occurrence_vec_clear'_spec:
  assumes rep: "occv.rep s v xs"
  shows "ms_occurrence_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then occv.rep t v [] ∧ occv.blk t v = occv.blk s v ∧ lframe (ptr_span v) s t
     else occv.rep t v [] ∧ occv.blk t v = {} ∧ lframe (occv.fp s v) s t ∧
          (∀x ∈ occv.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsOccurrenceVec_C_map v (λ_. MsOccurrenceVec_C.size_C_update (λ_. 0) (heap_MsOccurrenceVec_C s v)) s"
  have r1: "occv.rep ?s1 v [] ∧ occv.blk ?s1 v = occv.blk s v ∧ occv.fp ?s1 v = occv.fp s v"
    using occv.rep_truncate[OF rep, of ?s1 0] by (simp add: heap_MsOccurrenceVec_C.read_write_same)
  have fr1: "lframe (ptr_span v) s ?s1" by (rule lframe_heap_MsOccurrenceVec_C_map0)
  have fs: "⋀t. occv.free_post (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C ?s1 v)) ?s1 t ⟹
     lframe (occv.blk s v) ?s1 t ∧ heap_MsOccurrenceVec_C t v = heap_MsOccurrenceVec_C ?s1 v ∧
     IS_VALID(MsOccurrenceVec_C) t v ∧ (∀x∈occv.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s v))) = None)"
  proof -
    fix t assume "occv.free_post (MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C ?s1 v)) ?s1 t"
    note f = occv.free_step[OF r1[THEN conjunct1] this]
    have dj: "ptr_span v ∩ occv.blk ?s1 v = {}" by (rule occv.rep_disj[OF r1[THEN conjunct1]])
    have "heap_MsOccurrenceVec_C t v = heap_MsOccurrenceVec_C ?s1 v"
      by (rule heap_MsOccurrenceVec_C_lframe[OF f[THEN conjunct1]]) (use dj in blast)
    then show "?thesis t" using f r1 by (simp add: heap_MsOccurrenceVec_C.read_write_same)
  qed
  show ?thesis
  unfolding ms_occurrence_vec_clear'_def fold_occurrences_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule occv.rep_valid[OF rep])
  subgoal using occv.rep_free_pre[of ?s1 v "[]"] r1 by (simp add: heap_MsOccurrenceVec_C.read_write_same)
  subgoal using occv.rep_old_cells[of ?s1 v "[]"] r1 by (simp add: heap_MsOccurrenceVec_C.read_write_same)
  subgoal by (auto dest!: fs)
  subgoal apply (drule fs) by (auto intro!: occv.rep_empty[THEN conjunct1] simp: heap_MsOccurrenceVec_C.read_write_same)
  subgoal by (simp add: occv.blk_def heap_MsOccurrenceVec_C.read_write_same)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (occv.blk s v) ?s1 t" using fs prems by blast
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] lframe_heap_MsOccurrenceVec_C_map0]]) (auto simp: occv.fp_def)
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed

text ‹Preservation of any disjoint vector (of any ‹vec_inst› type).›
context vec_inst
begin

lemma ms_occurrence_vec_reserve'_other:
  assumes rv: "occv.rep s v xs" and rw: "rep s w ys" and dis: "occv.fp s v ∩ fp s w = {}"
  shows "ms_occurrence_vec_reserve' v mc ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ occv.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ occv.fp s v" by (simp add: occv.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_occurrence_vec_reserve'_spec[OF rv, of mc]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: occv.fp_def)
qed

lemma ms_occurrence_vec_clear'_other:
  assumes rv: "occv.rep s v xs" and rw: "rep s w ys" and dis: "occv.fp s v ∩ fp s w = {}"
  shows "ms_occurrence_vec_clear' v d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have sv: "ptr_span v ⊆ occv.fp s v" by (simp add: occv.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_occurrence_vec_clear'_spec[OF rv, of d]])
    apply (simp split: if_splits)
     apply (elim conjE)
     apply (drule rep_frame[OF rw]; use sv dis in ‹auto simp: Int_commute›)
    apply (elim conjE)
    apply (drule rep_frame[OF rw]; use dis in ‹auto simp: Int_commute›)
    done
qed

end

section ‹The occurrence table›

abbreviation odata :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ MsOccurrence_C ptr" where
  "odata s w ≡ MsOccurrenceVec_C.data_C (heap_MsOccurrenceVec_C s w)"
abbreviation osize :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ nat" where
  "osize s w ≡ unat (MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C s w))"
abbreviation ocap :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ nat" where
  "ocap s w ≡ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s w))"

text ‹‹&occurs[i].refs›.›
abbreviation oref :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ nat ⇒ MsCRefVec_C ptr" where
  "oref s w i ≡ PTR(MsCRefVec_C) &((odata s w +⇩p int i)→[''refs_C''])"

text ‹‹occ_rep s w OC›: the ‹MsOccurrenceVec› at ‹w› has ‹|OC|› entries; entry ‹i›
  has dirty flag ‹snd (OC!i)› and its ‹refs› vector represents ‹fst (OC!i)›; the
  ‹refs› blocks are pairwise disjoint and disjoint from the outer vector
  (struct and block).  Same shape as ‹wl_rep›.›
definition occ_rep :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ (32 word list × bool) list ⇒ bool" where
  "occ_rep s w OC ≡
     (∃Ls. occv.rep s w Ls ∧ length Ls = length OC ∧
           (∀i<length OC. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (OC ! i))) ∧
     (∀i<length OC. cref.rep s (oref s w i) (fst (OC ! i))) ∧
     (∀i<length OC. cref.blk s (oref s w i) ∩ occv.fp s w = {}) ∧
     (∀i<length OC. ∀j<length OC. i ≠ j ⟶ cref.blk s (oref s w i) ∩ cref.blk s (oref s w j) = {})"

definition occ_fp :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ addr set" where
  "occ_fp s w ≡ occv.fp s w ∪ (⋃i<osize s w. cref.blk s (oref s w i))"

lemma occ_rep_occv: "occ_rep s w OC ⟹ ∃Ls. occv.rep s w Ls ∧ length Ls = length OC"
  by (auto simp: occ_rep_def)

lemma occ_rep_len: "occ_rep s w OC ⟹ osize s w = length OC"
  using occv.rep_len by (fastforce simp: occ_rep_def)

lemma occ_rep_cap: "occ_rep s w OC ⟹ length OC ≤ ocap s w"
  using occv.rep_cap by (fastforce simp: occ_rep_def)

lemma occ_rep_valid: "occ_rep s w OC ⟹ IS_VALID(MsOccurrenceVec_C) s w"
  using occv.rep_valid by (fastforce simp: occ_rep_def)

lemma occ_rep_entry: "occ_rep s w OC ⟹ i < length OC ⟹ cref.rep s (oref s w i) (fst (OC ! i))"
  by (simp add: occ_rep_def)

lemma occ_rep_dirty:
  "occ_rep s w OC ⟹ i < length OC ⟹ (MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s w +⇩p int i)) ≠ 0) = snd (OC ! i)"
  by (auto simp: occ_rep_def dest!: occv.rep_cell_val[where i=i])

lemma occ_rep_refs_size:
  "occ_rep s w OC ⟹ i < length OC ⟹
   unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (oref s w i))) = length (fst (OC ! i))"
  using cref.rep_len[OF occ_rep_entry] by simp

lemma occ_rep_refs_val:
  "occ_rep s w OC ⟹ i < length OC ⟹ k < length (fst (OC ! i)) ⟹
   heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s w i)) +⇩p int k) = fst (OC ! i) ! k"
  using cref.rep_cell_val[OF occ_rep_entry] by simp

lemma occ_cell_valid:
  "occ_rep s w OC ⟹ i < ocap s w ⟹ IS_VALID(MsOccurrence_C) s (odata s w +⇩p int i)"
  using occv.rep_cell_valid by (fastforce simp: occ_rep_def)

lemma oref_valid:
  assumes "occ_rep s w OC" "i < ocap s w"
  shows "IS_VALID(MsCRefVec_C) s (oref s w i)"
  by (rule core.ptr_valid_addressable_field_field_lvalue[OF occ_cell_valid[OF assms]])
     (simp_all add: addressable_field_exec)

lemma oref_span_blk:
  assumes "i < ocap s w"
  shows "ptr_span (oref s w i) ⊆ occv.blk s w"
  using occ_refs_span[of "odata s w +⇩p int i"] occv.rep_cell_span[OF assms] by simp

lemma occ_fp_span: "ptr_span w ⊆ occ_fp s w"
  by (auto simp: occ_fp_def occv.fp_def)

lemma occ_fp_occv: "occv.fp s w ⊆ occ_fp s w"
  by (auto simp: occ_fp_def)

lemma occ_ent_fp:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  shows "cref.fp s (oref s w i) ⊆ occ_fp s w"
proof -
  have "ptr_span (oref s w i) ⊆ occv.blk s w"
    by (rule oref_span_blk) (use occ_rep_cap[OF r] i in simp)
  then show ?thesis using occ_rep_len[OF r] i by (auto simp: cref.fp_def occ_fp_def occv.fp_def)
qed

subsection ‹The four ‹frame_rep› properties (Simp_Rep)›

lemma occ_rep_frame:
  assumes r: "occ_rep s w OC" and fr: "lframe A s t" and dis: "A ∩ occ_fp s w = {}"
  shows "occ_rep t w OC ∧ occ_fp t w = occ_fp s w"
proof -
  obtain Ls where ls: "occv.rep s w Ls" "length Ls = length OC"
      "∀i<length OC. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (OC ! i)"
    using r by (auto simp: occ_rep_def)
  have d0: "A ∩ occv.fp s w = {}" using dis by (auto simp: occ_fp_def)
  note wf = occv.rep_frame[OF ls(1) fr d0]
  have eq_ent: "⋀i. oref t w i = oref s w i" using wf by simp
  have ef: "⋀i. i < length OC ⟹ cref.rep t (oref s w i) (fst (OC ! i)) ∧
              cref.fp t (oref s w i) = cref.fp s (oref s w i) ∧
              cref.blk t (oref s w i) = cref.blk s (oref s w i)"
  proof -
    fix i assume i: "i < length OC"
    have "A ∩ cref.fp s (oref s w i) = {}" using dis occ_ent_fp[OF r i] by blast
    note x = cref.rep_frame[OF occ_rep_entry[OF r i] fr this]
    then show "?thesis i" by (simp add: cref.blk_def)
  qed
  have "occ_rep t w OC"
    unfolding occ_rep_def eq_ent
    using wf ls ef r by (auto simp: occ_rep_def)
  moreover have "occ_fp t w = occ_fp s w"
    using wf ef ls occ_rep_len[OF r] by (auto simp: occ_fp_def eq_ent)
  ultimately show ?thesis by simp
qed

lemma occ_rep_span: "occ_rep s w OC ⟹ ptr_span w ⊆ occ_fp s w"
  by (rule occ_fp_span)

lemma occ_rep_typed:
  assumes r: "occ_rep s w OC" and x: "x ∈ occ_fp s w"
  shows "fst (heap_typing s x)"
proof -
  obtain Ls where ls: "occv.rep s w Ls" using r by (auto simp: occ_rep_def)
  show ?thesis
  proof (cases "x ∈ occv.fp s w")
    case True then show ?thesis using occv.rep_typed[OF ls] by blast
  next
    case False
    then obtain i where i: "i < length OC" "x ∈ cref.blk s (oref s w i)"
      using x occ_rep_len[OF r] by (auto simp: occ_fp_def)
    then show ?thesis using cref.rep_typed[OF occ_rep_entry[OF r i(1)]]
      by (auto simp: cref.fp_def)
  qed
qed

lemma occ_rep_stack_disj:
  assumes r: "occ_rep s w OC"
  shows "occ_fp s w ∩ stack_free (heap_typing s) = {}"
proof -
  obtain Ls where ls: "occv.rep s w Ls" using r by (auto simp: occ_rep_def)
  have "occv.fp s w ∩ stack_free (heap_typing s) = {}" by (rule occv.rep_stack_disj[OF ls]) simp_all
  moreover have "cref.blk s (oref s w i) ∩ stack_free (heap_typing s) = {}" if "i < length OC" for i
    using cref.rep_stack_disj[OF occ_rep_entry[OF r that]]
    by (auto simp: cref.fp_def)
  ultimately show ?thesis using occ_rep_len[OF r] by (fastforce simp: occ_fp_def)
qed

text ‹The four properties exactly as the assumptions of ‹Simp_Rep.frame_rep›
  (with ‹rep = occ_rep›, ‹fp = occ_fp›).›
lemma occ_frame_rep_props:
  "(⋀s v x A t. occ_rep s v x ⟹ lframe A s t ⟹ A ∩ occ_fp s v = {} ⟹ occ_rep t v x ∧ occ_fp t v = occ_fp s v)"
  "(⋀s v x. occ_rep s v x ⟹ ptr_span v ⊆ occ_fp s v)"
  "(⋀s v x a. occ_rep s v x ⟹ a ∈ occ_fp s v ⟹ fst (heap_typing s a))"
  "(⋀s v x. occ_rep s v x ⟹ occ_fp s v ∩ stack_free (heap_typing s) = {})"
  by (rule occ_rep_frame occ_rep_span occ_rep_typed occ_rep_stack_disj; assumption)+


subsection ‹Updating the refs of one entry›

text ‹The ‹dirty› byte of an ‹MsOccurrence› lies outside its ‹refs›.›
lemma occ_dirty_byte:
  "ptr_val c + 24 ∈ ptr_span (c::MsOccurrence_C ptr) ∧
   ptr_val c + 24 ∉ ptr_span (PTR(MsCRefVec_C) &(c→[''refs_C'']))"
proof -
  have e: "ptr_span (PTR(MsCRefVec_C) &(c→[''refs_C''])) = {ptr_val c + of_nat 0 ..+ 24}"
    by (simp add: field_lvalue_def)
  have c: "ptr_span c = {ptr_val c ..+ 32}" by simp
  have x: "ptr_val c + 24 ∈ {ptr_val c + of_nat 24 ..+ 1}" using intvl_self[of 1 "ptr_val c + 24"] by simp
  have "{ptr_val c + of_nat 24 ..+ 1} ⊆ {ptr_val c ..+ 32}" by (rule intvl_off_sub) simp
  moreover have "{ptr_val c + of_nat 0 ..+ 24} ∩ {ptr_val c + of_nat 24 ..+ 1} = {}"
    by (rule intvl_off_disj) (simp_all add: addr_card)
  ultimately show ?thesis using x e c by blast
qed

text ‹A cref-vector operation on the refs of entry ‹i› (effect within the refs
  footprint, new bytes ‹B› fresh, plus an external region ‹X›).  The ghost
  table at the base of the entry array (inside the refs struct when ‹i = 0›)
  and the ‹dirty› byte (dedicated heap of the cell) are explicit premises.›
lemma occ_rep_upd_entry:
  fixes w :: "MsOccurrenceVec_C ptr" and s :: lifted_globals and i :: nat
  defines "c ≡ odata s w +⇩p int i"
  defines "e ≡ oref s w i"
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  assumes fr: "lframe A s t" and A: "A ⊆ cref.fp s e ∪ B ∪ X"
  assumes fresh: "sfresh s (cref.fp s e) B" and X: "X ∩ occ_fp s w = {}"
  assumes new: "cref.rep t e ws"
  assumes nb: "cref.blk t e ⊆ cref.blk s e ∪ B"
  assumes gh: "ghost'state_'' t (ptr_val (odata s w)) = ghost'state_'' s (ptr_val (odata s w))"
  assumes dirty: "(MsOccurrence_C.dirty_C (heap_MsOccurrence_C t c) ≠ 0) = b"
  shows "occ_rep t w (OC[i := (ws, b)]) ∧ occ_fp t w ⊆ occ_fp s w ∪ B"
proof -
  obtain Ls where ls: "occv.rep s w Ls" "length Ls = length OC"
      "∀j<length OC. (MsOccurrence_C.dirty_C (Ls ! j) ≠ 0) = snd (OC ! j)"
    using r by (auto simp: occ_rep_def)
  let ?cap = "unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s w))"
  let ?cell = "λj. odata s w +⇩p int j"
  have icap: "i < ?cap" using occ_rep_cap[OF r] i by simp
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?cell j)" by (rule occv.rep_cells[OF ls(1)])
  have bound: "?cap * size_of TYPE(MsOccurrence_C) ≤ addr_card" by (rule occv.rep_bound[OF ls(1)])
  have cdisj: "ptr_span (?cell j) ∩ ptr_span (?cell k) = {}" if "j < ?cap" "k < ?cap" "j ≠ k" for j k
    using root_cells_disj[OF cells bound that] .
  have cblk: "ptr_span (?cell j) ⊆ occv.blk s w" if "j < ?cap" for j
    using occv.rep_cell_span[OF that] .
  have es: "ptr_span e ⊆ ptr_span c" unfolding e_def c_def by (rule occ_refs_span)
  have esj: "ptr_span (oref s w j) ⊆ ptr_span (?cell j)" for j by (rule occ_refs_span)
  have wdisj: "cref.blk s (oref s w j) ∩ occv.fp s w = {}" if "j < length OC" for j
    using r that by (simp add: occ_rep_def)
  have edisj: "cref.blk s (oref s w j) ∩ cref.blk s (oref s w k) = {}"
    if "j < length OC" "k < length OC" "j ≠ k" for j k
    using r that by (simp add: occ_rep_def)
  have ty: "⋀x. x ∈ occ_fp s w ⟹ fst (heap_typing s x)" by (rule occ_rep_typed[OF r])
  have st: "occ_fp s w ∩ stack_free (heap_typing s) = {}" by (rule occ_rep_stack_disj[OF r])
  have wlfp: "occv.fp s w ⊆ occ_fp s w" by (auto simp: occ_fp_def)
  have len: "osize s w = length OC" by (rule occ_rep_len[OF r])
  have blkfp: "cref.blk s (oref s w j) ⊆ occ_fp s w" if "j < length OC" for j
    using that len by (auto simp: occ_fp_def)
  have efpi: "ptr_span e ⊆ occv.fp s w" using es cblk[OF icap] by (auto simp: c_def occv.fp_def)
  text ‹Parts of the old footprint outside the entries footprint avoid the
    whole changed region.›
  have out: "Y ∩ (cref.fp s e ∪ B ∪ X) = {}" if "Y ⊆ occ_fp s w" "Y ∩ cref.fp s e = {}" for Y
  proof -
    { fix x assume x: "x ∈ Y" "x ∈ B"
      then have "x ∈ cref.fp s e ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
        using fresh by (auto simp: sfresh_def)
      then have False using x that ty st by blast }
    then show ?thesis using that X by blast
  qed
  have outA: "Y ∩ A = {}" if "Y ⊆ occ_fp s w" "Y ∩ cref.fp s e = {}" for Y
    using out[OF that] A by blast
  have spw: "ptr_span w ∩ A = {}"
  proof (rule outA)
    show "ptr_span w ⊆ occ_fp s w" by (rule occ_fp_span)
    have "ptr_span w ∩ occv.blk s w = {}" by (rule occv.rep_disj[OF ls(1)])
    then show "ptr_span w ∩ cref.fp s e = {}"
      using es cblk[OF icap] wdisj[OF i] by (auto simp: cref.fp_def e_def c_def occv.fp_def)
  qed
  have hw: "heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w"
    by (rule heap_MsOccurrenceVec_C_lframe[OF fr spw])
  have vw: "IS_VALID(MsOccurrenceVec_C) t w" using lframe_valid[OF fr spw] occv.rep_valid[OF ls(1)] by simp
  have cj: "ptr_span (?cell j) ∩ A = {}" if j: "j < ?cap" "j ≠ i" for j
  proof (rule outA)
    show "ptr_span (?cell j) ⊆ occ_fp s w" using cblk[OF j(1)] wlfp by (auto simp: occv.fp_def)
    show "ptr_span (?cell j) ∩ cref.fp s e = {}"
      using cdisj[OF j(1) icap j(2)] es cblk[OF j(1)] wdisj[OF i]
      by (auto simp: cref.fp_def e_def c_def occv.fp_def)
  qed
  have notsub: "¬ ptr_span (?cell j) ⊆ A" if j: "j < ?cap" for j
  proof (cases "j = i")
    case True
    have db: "ptr_val c + 24 ∈ ptr_span c" "ptr_val c + 24 ∉ ptr_span e"
      using occ_dirty_byte[of c] by (simp_all add: e_def c_def)
    have "{ptr_val c + 24} ∩ A = {}"
    proof (rule outA)
      show "{ptr_val c + 24} ⊆ occ_fp s w" using db(1) cblk[OF icap] wlfp by (auto simp: c_def occv.fp_def)
      show "{ptr_val c + 24} ∩ cref.fp s e = {}"
        using db cblk[OF icap] wdisj[OF i] by (auto simp: cref.fp_def e_def c_def occv.fp_def)
    qed
    then show ?thesis using db(1) True by (auto simp: c_def)
  next
    case False then show ?thesis using cj[OF j False] ptr_span_self[of "?cell j"] by blast
  qed
  have roots: "∀j<?cap. root_ptr_valid (heap_typing t) (?cell j)"
    using root_ptr_valid_frame_notin[OF lframe_typing[OF fr] notsub] cells by blast
  have dn: "odata s w ≠ NULL" using ls(1) icap by (auto simp: occv.rep_def split: if_splits)
  let ?Ls' = "Ls[i := heap_MsOccurrence_C t c]"
  have vals: "heap_MsOccurrence_C t (?cell j) = ?Ls' ! j" if "j < length ?Ls'" for j
  proof (cases "j = i")
    case True then show ?thesis using i ls(2) by (simp add: c_def)
  next
    case False
    have j: "j < ?cap" using that occv.rep_cap[OF ls(1)] by simp
    have "heap_MsOccurrence_C t (?cell j) = heap_MsOccurrence_C s (?cell j)"
      by (rule heap_MsOccurrence_C_lframe[OF fr cj[OF j False]])
    then show ?thesis using False that occv.rep_cell_val[OF ls(1), of j] by simp
  qed
  have rt: "occv.rep t w ?Ls'"
    using ls(1) vw dn gh roots vals unfolding occv.rep_def occv.blk_def hw
    by (auto split: if_splits)
  have blkw: "occv.blk t w = occv.blk s w" and fpw: "occv.fp t w = occv.fp s w"
    by (simp_all add: occv.blk_def occv.fp_def hw)
  have eq_ent: "oref t w j = oref s w j" for j by (simp add: hw)
  have oth: "cref.rep t (oref s w j) ((fst (OC ! j))) ∧
             cref.blk t (oref s w j) = cref.blk s (oref s w j)"
    if j: "j < length OC" "j ≠ i" for j
  proof -
    have jc: "j < ?cap" using j(1) occ_rep_cap[OF r] by simp
    have "cref.blk s (oref s w j) ∩ A = {}"
    proof (rule outA)
      show "cref.blk s (oref s w j) ⊆ occ_fp s w" by (rule blkfp[OF j(1)])
      show "cref.blk s (oref s w j) ∩ cref.fp s e = {}"
        using edisj[OF j(1) i j(2)] wdisj[OF j(1)] efpi by (auto simp: cref.fp_def e_def)
    qed
    moreover have "ptr_span (oref s w j) ∩ A = {}" using cj[OF jc j(2)] esj[of j] by blast
    ultimately have "A ∩ cref.fp s (oref s w j) = {}" by (auto simp: cref.fp_def)
    note f = cref.rep_frame[OF occ_rep_entry[OF r j(1)] fr this]
    then show ?thesis by (simp add: cref.blk_def)
  qed
  have newd: "cref.blk t e ∩ occv.fp s w = {}"
  proof -
    { fix x assume x: "x ∈ cref.blk t e" "x ∈ occv.fp s w"
      have "x ∈ cref.blk s e ∨ x ∈ B" using x(1) nb by blast
      then have False
      proof
        assume "x ∈ cref.blk s e" then show False using x(2) wdisj[OF i] by (auto simp: e_def)
      next
        assume xb: "x ∈ B"
        have "x ∈ occ_fp s w" using x(2) wlfp by blast
        then have "x ∈ cref.fp s e" using xb fresh ty st by (auto simp: sfresh_def)
        moreover have "x ∉ cref.blk s e" using x(2) wdisj[OF i] by (auto simp: e_def)
        ultimately have "x ∈ ptr_span e" by (auto simp: cref.fp_def)
        then show False using x(1) cref.rep_disj[OF new(1)] by blast
      qed }
    then show ?thesis by blast
  qed
  have newj: "cref.blk t e ∩ cref.blk s (oref s w j) = {}" if j: "j < length OC" "j ≠ i" for j
  proof -
    have "cref.blk s (oref s w j) ∩ (cref.fp s e ∪ B ∪ X) = {}"
    proof (rule out)
      show "cref.blk s (oref s w j) ⊆ occ_fp s w" by (rule blkfp[OF j(1)])
      show "cref.blk s (oref s w j) ∩ cref.fp s e = {}"
        using edisj[OF j(1) i j(2)] wdisj[OF j(1)] efpi by (auto simp: cref.fp_def e_def)
    qed
    then show ?thesis using nb by (auto simp: cref.fp_def)
  qed
  let ?OC' = "OC[i := (ws, b)]"
  have "occ_rep t w ?OC'"
    unfolding occ_rep_def eq_ent fpw
  proof (intro conjI allI impI)
    show "∃Ls. occv.rep t w Ls ∧ length Ls = length ?OC' ∧
               (∀j<length ?OC'. (MsOccurrence_C.dirty_C (Ls ! j) ≠ 0) = snd (?OC' ! j))"
      using rt ls dirty i by (intro exI[of _ ?Ls']) (auto simp: nth_list_update)
  next
    fix j assume j: "j < length ?OC'"
    show "cref.rep t (oref s w j) ((fst (?OC' ! j)))"
      using new(1) oth[of j] j by (cases "j = i") (simp_all add: e_def)
    show "cref.blk t (oref s w j) ∩ occv.fp s w = {}"
      using newd oth[of j] wdisj[of j] j by (cases "j = i") (simp_all add: e_def)
  next
    fix j k assume j: "j < length ?OC'" and k: "k < length ?OC'" and jk: "j ≠ k"
    show "cref.blk t (oref s w j) ∩ cref.blk t (oref s w k) = {}"
    proof (cases "j = i ∨ k = i")
      case False then show ?thesis using oth[of j] oth[of k] edisj[of j k] j k jk by simp
    next
      case True
      then show ?thesis
        using newj[of k] newj[of j] oth[of j] oth[of k] j k jk by (auto simp: e_def Int_commute)
    qed
  qed
  moreover have "occ_fp t w ⊆ occ_fp s w ∪ B"
  proof -
    have "cref.blk t (oref t w j) ⊆ occ_fp s w ∪ B" if "j < osize t w" for j
    proof -
      have j: "j < length OC" using that hw len by simp
      show ?thesis
      proof (cases "j = i")
        case True then show ?thesis using nb blkfp[OF i] by (auto simp: eq_ent e_def)
      next
        case False then show ?thesis using oth[OF j False] blkfp[OF j] by (auto simp: eq_ent)
      qed
    qed
    then show ?thesis using fpw wlfp by (auto simp: occ_fp_def)
  qed
  ultimately show ?thesis by blast
qed


subsection ‹Relocation of the entry array (reserve)›

lemma cref_rep_move:
  assumes r: "cref.rep s v xs" and hv: "heap_MsCRefVec_C t v' = heap_MsCRefVec_C s v"
      and vv: "IS_VALID(MsCRefVec_C) t v'" and fr: "lframe A s t" and dis: "A ∩ cref.blk s v = {}"
      and dv: "ptr_span v' ∩ cref.blk s v = {}"
  shows "cref.rep t v' xs ∧ cref.blk t v' = cref.blk s v"
  by (rule cref.rep_move[OF r fr dis vv _ _ _ dv]) (simp_all add: hv)

lemma cref_rep_cong:
  assumes "heap_MsCRefVec_C t v = heap_MsCRefVec_C s v" "heap_w32 t = heap_w32 s"
          "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  shows "cref.rep t v xs = cref.rep s v xs ∧ cref.blk t v = cref.blk s v"
  using assms by (simp add: cref.rep_def cref.blk_def)

lemma occ_rep_move:
  assumes r: "occ_rep s w OC"
  assumes nr: "⋀Ls. occv.rep s w Ls ⟹ occv.rep t w Ls"
  assumes fr: "lframe (occv.fp s w ∪ occv.blk t w) s t" and fs: "fresh_in s (occv.fp s w) (occv.blk t w)"
  assumes sp: "ptr_span w ∩ occv.blk t w = {}"
  shows "occ_rep t w OC ∧ occ_fp t w ⊆ occ_fp s w ∪ occv.blk t w"
proof -
  obtain Ls where ls: "occv.rep s w Ls" "length Ls = length OC"
      "∀i<length OC. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (OC ! i)"
    using r by (auto simp: occ_rep_def)
  have lt: "occv.rep t w Ls" by (rule nr[OF ls(1)])
  let ?A = "occv.fp s w ∪ occv.blk t w"
  have szs: "osize t w = osize s w" using occv.rep_len[OF lt] occv.rep_len[OF ls(1)] by simp
  have capt: "length OC ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C t w))"
    using occv.rep_cap[OF lt] ls(2) by simp
  have bdis: "cref.blk s (oref s w i) ∩ ?A = {}" if i: "i < length OC" for i
  proof -
    have d1: "cref.blk s (oref s w i) ∩ occv.fp s w = {}" using r i by (simp add: occ_rep_def)
    have ty: "∀x∈cref.blk s (oref s w i). fst (heap_typing s x)"
      using cref.rep_typed[OF occ_rep_entry[OF r i]] by (auto simp: cref.fp_def)
    have "cref.blk s (oref s w i) ∩ occv.blk t w = {}" using fs d1 ty by (auto simp: fresh_in_def)
    then show ?thesis using d1 by blast
  qed
  have ent_t: "ptr_span (oref t w i) ⊆ occv.blk t w" if "i < length OC" for i
    by (rule oref_span_blk) (use capt that in simp)
  have ev: "heap_MsCRefVec_C t (oref t w i) = heap_MsCRefVec_C s (oref s w i)" if i: "i < length OC" for i
  proof -
    have "heap_MsOccurrence_C t (odata t w +⇩p int i) = heap_MsOccurrence_C s (odata s w +⇩p int i)"
      using occv.rep_cell_val[OF lt, of i] occv.rep_cell_val[OF ls(1), of i] ls(2) i by simp
    then have "refs_C (heap_MsOccurrence_C t (odata t w +⇩p int i)) =
               refs_C (heap_MsOccurrence_C s (odata s w +⇩p int i))" by simp
    then show ?thesis by (simp add: heap_MsOccurrence_C_def)
  qed
  have evalid: "IS_VALID(MsCRefVec_C) t (oref t w i)" if i: "i < length OC" for i
  proof -
    have "root_ptr_valid (heap_typing t) (odata t w +⇩p int i)"
      using occv.rep_cells[OF lt] capt i by simp
    then have "IS_VALID(MsOccurrence_C) t (odata t w +⇩p int i)" by (rule core.root_ptr_valid_ptr_valid)
    then show ?thesis
      by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
  qed
  have em: "cref.rep t (oref t w i) ((fst (OC ! i))) ∧ cref.blk t (oref t w i) = cref.blk s (oref s w i)"
    if i: "i < length OC" for i
    by (rule cref_rep_move[OF occ_rep_entry[OF r i] ev[OF i] evalid[OF i] fr])
       (use bdis[OF i] ent_t[OF i] in blast)+
  have wl: "occ_rep t w OC"
    unfolding occ_rep_def
  proof (intro conjI allI impI)
    show "∃Ls. occv.rep t w Ls ∧ length Ls = length OC ∧ (∀i<length OC. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (OC ! i))"
      using lt ls by blast
  next
    fix i assume i: "i < length OC"
    show "cref.rep t (oref t w i) ((fst (OC ! i)))" using em[OF i] by simp
    show "cref.blk t (oref t w i) ∩ occv.fp t w = {}"
      using em[OF i] bdis[OF i] sp by (auto simp: occv.fp_def)
  next
    fix i j assume "i < length OC" "j < length OC" "i ≠ j"
    then show "cref.blk t (oref t w i) ∩ cref.blk t (oref t w j) = {}"
      using em r by (simp add: occ_rep_def)
  qed
  have "occ_fp t w ⊆ occ_fp s w ∪ occv.blk t w"
    using em szs occ_rep_len[OF r] by (auto simp: occ_fp_def occv.fp_def)
  then show ?thesis using wl by simp
qed

lemma occv_rep_unique:
  assumes a: "occv.rep s w Ls" and b: "occv.rep s w Ls'"
  shows "Ls' = Ls"
  by (rule nth_equalityI)
     (use occv.rep_len[OF a] occv.rep_len[OF b] occv.rep_cell_val[OF a] occv.rep_cell_val[OF b] in auto)

lemma occ_rep_spare:
  assumes r: "occ_rep s w OC" and k: "length OC ≤ k" "k < unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s w))"
  assumes fr: "lframe A s t" and A: "A ⊆ ptr_span (odata s w +⇩p int k)"
  assumes ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  shows "occ_rep t w OC ∧ occ_fp t w = occ_fp s w ∧ heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w"
proof -
  obtain Ls where ls: "occv.rep s w Ls" "length Ls = length OC"
      "∀i<length OC. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (OC ! i)"
    using r by (auto simp: occ_rep_def)
  let ?cap = "unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s w))"
  let ?c = "λj. odata s w +⇩p int j"
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?c j)" by (rule occv.rep_cells[OF ls(1)])
  have bound: "?cap * size_of TYPE(MsOccurrence_C) ≤ addr_card" by (rule occv.rep_bound[OF ls(1)])
  have ck: "ptr_span (?c k) ⊆ occv.blk s w" by (rule occv.rep_cell_span[OF k(2)])
  have wsp: "ptr_span w ∩ A = {}" using occv.rep_disj[OF ls(1)] ck A by blast
  have hw: "heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w" by (rule heap_MsOccurrenceVec_C_lframe[OF fr wsp])
  have cj: "ptr_span (?c j) ∩ A = {}" if "j < length OC" for j
  proof -
    have "j < ?cap" "j ≠ k" using that k occ_rep_cap[OF r] by auto
    then show ?thesis using root_cells_disj[OF cells bound _ k(2)] A by blast
  qed
  have lt: "occv.rep t w Ls ∧ occv.blk t w = occv.blk s w ∧ occv.fp t w = occv.fp s w"
    by (rule occv.rep_update[OF ls(1) ty]) (use hw ls occv.rep_len[OF ls(1)] occv.rep_cap[OF ls(1)]
          occv.rep_cell_val[OF ls(1)] cj heap_MsOccurrence_C_lframe[OF fr] in auto)
  have edis: "A ∩ cref.fp s (oref s w j) = {}" if j: "j < length OC" for j
  proof -
    have "ptr_span (oref s w j) ⊆ ptr_span (?c j)" by (rule occ_refs_span)
    moreover have "cref.blk s (oref s w j) ∩ occv.fp s w = {}" using r j by (simp add: occ_rep_def)
    ultimately show ?thesis using cj[OF j] ck A by (auto simp: cref.fp_def occv.fp_def)
  qed
  have ef: "cref.rep t (oref s w j) ((fst (OC ! j))) ∧ cref.fp t (oref s w j) = cref.fp s (oref s w j) ∧
            cref.blk t (oref s w j) = cref.blk s (oref s w j)" if j: "j < length OC" for j
    using cref.rep_frame[OF occ_rep_entry[OF r j] fr edis[OF j]] by simp
  have eq_ent: "⋀j. oref t w j = oref s w j" using hw by simp
  have "occ_rep t w OC"
    unfolding occ_rep_def eq_ent using lt ls ef r by (auto simp: occ_rep_def)
  moreover have "occ_fp t w = occ_fp s w"
    using lt ef hw occ_rep_len[OF r] by (auto simp: occ_fp_def eq_ent)
  ultimately show ?thesis using hw by simp
qed

lemma occ_rep_extend:
  fixes M :: "64 word"
  assumes r: "occ_rep s w OC" and m: "length OC ≤ unat M" "unat M ≤ unat (MsOccurrenceVec_C.capacity_C (heap_MsOccurrenceVec_C s w))"
  assumes spare: "⋀k. length OC ≤ k ⟹ k < unat M ⟹
      MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s w k)) = NULL ∧
      MsCRefVec_C.size_C (heap_MsCRefVec_C s (oref s w k)) = 0 ∧
      MsCRefVec_C.capacity_C (heap_MsCRefVec_C s (oref s w k)) = 0 ∧
      MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s w +⇩p int k)) = 0"
  defines "t ≡ heap_MsOccurrenceVec_C_map w (λ_. MsOccurrenceVec_C.size_C_update (λ_. M) (heap_MsOccurrenceVec_C s w)) s"
  shows "occ_rep t w (OC @ replicate (unat M - length OC) ([], False)) ∧ occ_fp t w = occ_fp s w"
proof -
  obtain Ls where ls: "occv.rep s w Ls" "length Ls = length OC"
      "∀i<length OC. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (OC ! i)"
    using r by (auto simp: occ_rep_def)
  let ?n = "length OC" let ?OC' = "OC @ replicate (unat M - length OC) ([], False)"
  let ?c = "λj. odata s w +⇩p int j"
  let ?ys = "Ls @ map (λj. heap_MsOccurrence_C s (?c j)) [?n..<unat M]"
  have hw: "heap_MsOccurrenceVec_C t w = MsOccurrenceVec_C.size_C_update (λ_. M) (heap_MsOccurrenceVec_C s w)"
    by (simp add: t_def heap_MsOccurrenceVec_C.read_write_same)
  have hl: "heap_MsOccurrence_C t = heap_MsOccurrence_C s"
    by (simp add: t_def heap_MsOccurrenceVec_C_map_def heap_MsOccurrence_C_def[abs_def])
  have hv: "heap_MsCRefVec_C t = heap_MsCRefVec_C s" by (simp add: t_def heap_MsOccurrenceVec_C_map_def)
  have hc: "heap_w32 t = heap_w32 s"
    by (simp add: t_def heap_MsOccurrenceVec_C_map_def fun_eq_iff)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsOccurrenceVec_C_map_def)
  have lt: "occv.rep t w ?ys ∧ occv.blk t w = occv.blk s w ∧ occv.fp t w = occv.fp s w"
    by (rule occv.rep_update[OF ls(1) ty]) 
       (use hw hl m ls(2) occv.rep_cell_val[OF ls(1)] in ‹auto simp: nth_append›)
  have eq_ent: "⋀j. oref t w j = oref s w j" using hw by simp
  have len': "length ?OC' = unat M" using m by simp
  have old: "cref.rep t (oref s w i) ((fst (OC ! i))) ∧ cref.blk t (oref s w i) = cref.blk s (oref s w i)"
    if "i < ?n" for i
    using cref_rep_cong[OF hv[THEN fun_cong] hc ty, of "oref s w i"] occ_rep_entry[OF r that] by simp
  have new: "cref.rep t (oref s w i) [] ∧ cref.blk t (oref s w i) = {}" if "?n ≤ i" "i < unat M" for i
  proof -
    have rc: "root_ptr_valid (heap_typing t) (?c i)" using occv.rep_cells[OF ls(1)] m that ty by simp
    have "IS_VALID(MsOccurrence_C) t (?c i)" by (rule core.root_ptr_valid_ptr_valid[OF rc])
    then have v: "IS_VALID(MsCRefVec_C) t (oref s w i)"
      by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)
    show ?thesis by (rule cref.rep_empty[OF v]) (use spare[OF that] hv in simp_all)
  qed
  have wl: "occ_rep t w ?OC'"
    unfolding occ_rep_def eq_ent
  proof (intro conjI allI impI)
    show "∃Ls. occv.rep t w Ls ∧ length Ls = length ?OC' ∧ (∀i<length ?OC'. (MsOccurrence_C.dirty_C (Ls ! i) ≠ 0) = snd (?OC' ! i))"
      using lt ls m spare by (intro exI[of _ ?ys]) (auto simp: nth_append)
  next
    fix i assume i: "i < length ?OC'"
    show "cref.rep t (oref s w i) ((fst (?OC' ! i)))"
      using old new i len' by (cases "i < ?n") (auto simp: nth_append)
    show "cref.blk t (oref s w i) ∩ occv.fp t w = {}"
      using old new i len' lt r by (cases "i < ?n") (auto simp: occ_rep_def)
  next
    fix i j assume "i < length ?OC'" "j < length ?OC'" "i ≠ j"
    then show "cref.blk t (oref s w i) ∩ cref.blk t (oref s w j) = {}"
      using old new len' r by (cases "i < ?n"; cases "j < ?n") (auto simp: occ_rep_def)
  qed
  have u: "(⋃i<unat M. cref.blk t (oref s w i)) = (⋃i<?n. cref.blk s (oref s w i))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x ∈ (⋃i<unat M. cref.blk t (oref s w i))"
    then obtain i where i: "i < unat M" "x ∈ cref.blk t (oref s w i)" by blast
    then have "i < ?n" using new[of i] by (cases "i < ?n") auto
    then show "x ∈ (⋃i<?n. cref.blk s (oref s w i))" using i old by blast
  next
    fix x assume "x ∈ (⋃i<?n. cref.blk s (oref s w i))"
    then obtain i where i: "i < ?n" "x ∈ cref.blk s (oref s w i)" by blast
    then show "x ∈ (⋃i<unat M. cref.blk t (oref s w i))"
      using old[OF i(1)] m(1) by (intro UN_I[of i]) auto
  qed
  have "occ_fp t w = occ_fp s w"
    using u lt hw occ_rep_len[OF r] by (simp add: occ_fp_def eq_ent)
  then show ?thesis using wl by simp
qed

text ‹‹ms_occurrence_vec_reserve(&occurs, mc)› on the whole table: the entry
  structs (with their embedded refs vectors) move to the new block.›
lemma ms_occurrence_vec_reserve'_occ:
  assumes r: "occ_rep s w OC"
  shows "ms_occurrence_vec_reserve' w mc ∙ s ⦃λres t.
     (res = Result 1 ∧ occ_rep t w OC ∧ unat mc ≤ ocap t w ∧
      lframe (occv.fp s w ∪ occv.blk t w) s t ∧ fresh_in s (occv.fp s w) (occv.blk t w) ∧
      occ_fp t w ⊆ occ_fp s w ∪ occv.blk t w ∧ (unat mc ≤ ocap s w ⟶ t = s)) ∨
     (res = Result 0 ∧ t = s)⦄"
proof -
  obtain Ls where ls: "occv.rep s w Ls" using occ_rep_occv[OF r] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_occurrence_vec_reserve'_spec[OF ls]])
    subgoal premises P for res t
    proof (cases "res = Result 1")
      case False then show ?thesis using P by auto
    next
      case True
      have o: "occv.rep t w Ls" "unat mc ≤ ocap t w"
              "lframe (occv.fp s w ∪ occv.blk t w) s t" "fresh_in s (occv.fp s w) (occv.blk t w)"
              "unat mc ≤ ocap s w ⟶ t = s"
        using P True by auto
      have nr: "⋀Ls'. occv.rep s w Ls' ⟹ occv.rep t w Ls'" using o(1) occv_rep_unique[OF ls] by blast
      note m = occ_rep_move[OF r nr o(3) o(4) occv.rep_disj[OF o(1)]]
      show ?thesis using True m o by simp
    qed
    done
qed


subsection ‹Direct writes into one entry›

lemma lframe_heap_MsOccurrence_C_map_ref:
  "lframe (ptr_span (PTR(MsCRefVec_C) &(c→[''refs_C'']))) s (heap_MsOccurrence_C_map c f s)"
  unfolding heap_MsOccurrence_C_map_def lframe_def heaps_agree_def
  using ptr_span_self[of "PTR(MsCRefVec_C) &(c→[''refs_C''])"] occ_refs_span[of c]
        ptr_span_disj_neq[of _ "PTR(MsCRefVec_C) &(c→[''refs_C''])"]
  by (auto simp: upd_fun_def)

text ‹An effect confined to the refs vector of entry ‹i› (struct or block).›
lemma occ_rep_entry_local:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  assumes fr: "lframe A s t" and A: "A ⊆ cref.fp s (oref s w i)"
  assumes new: "cref.rep t (oref s w i) ws"
  assumes nb: "cref.blk t (oref s w i) ⊆ cref.blk s (oref s w i)"
  assumes gh: "ghost'state_'' t = ghost'state_'' s"
  assumes dirty: "(MsOccurrence_C.dirty_C (heap_MsOccurrence_C t (odata s w +⇩p int i)) ≠ 0) = b"
  shows "occ_rep t w (OC[i := (ws, b)]) ∧ occ_fp t w ⊆ occ_fp s w"
proof -
  have "occ_rep t w (OC[i := (ws, b)]) ∧ occ_fp t w ⊆ occ_fp s w ∪ {}"
    by (rule occ_rep_upd_entry[where B="{}" and X="{}", OF r i fr _ _ _ new _ _ dirty]) (use A nb gh in auto)
  then show ?thesis by simp
qed

text ‹‹occurs[i].dirty = v›.›
lemma occ_rep_dirty_write:
  fixes v :: "8 word"
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  defines "c ≡ odata s w +⇩p int i"
  defines "t ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. v) (heap_MsOccurrence_C s c)) s"
  shows "occ_rep t w (OC[i := (fst (OC ! i), v ≠ 0)]) ∧ occ_fp t w ⊆ occ_fp s w ∧
         lframe (ptr_span (oref s w i)) s t ∧ heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w ∧
         heap_MsCRefVec_C t = heap_MsCRefVec_C s"
proof -
  let ?e = "oref s w i"
  note we = occ_rep_entry[OF r i]
  have hv: "heap_MsCRefVec_C t = heap_MsCRefVec_C s"
    by (simp add: t_def c_def heap_MsOccurrence_C_map_def heap_MsOccurrence_C_def)
  have hw: "heap_w32 t = heap_w32 s"
    by (simp add: t_def heap_MsOccurrence_C_map_def)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsOccurrence_C_map_def)
  note rc = cref_rep_cong[OF _ hw ty, of ?e, unfolded hv, simplified]
  have fr: "lframe (ptr_span ?e) s t"
    unfolding t_def c_def by (rule lframe_heap_MsOccurrence_C_map_ref)
  have dt: "MsOccurrence_C.dirty_C (heap_MsOccurrence_C t c) = v"
    by (simp add: t_def heap_MsOccurrence_C.read_write_same)
  have wd: "heap_MsOccurrenceVec_C t = heap_MsOccurrenceVec_C s"
    by (simp add: t_def heap_MsOccurrence_C_map_def heap_MsOccurrenceVec_C_def[abs_def])
  have "occ_rep t w (OC[i := (fst (OC ! i), v ≠ 0)]) ∧ occ_fp t w ⊆ occ_fp s w"
    by (rule occ_rep_entry_local[OF r i fr _ _ _ ty(2)])
       (use we rc dt in ‹auto simp: cref.fp_def c_def›)
  then show ?thesis using wd hv fr by simp
qed

text ‹‹occurs[i].refs.data[k] = y› for a cell below the size.›
lemma occ_rep_cell_write:
  fixes y :: "32 word"
  assumes r: "occ_rep s w OC" and i: "i < length OC" and k: "k < length (fst (OC ! i))"
  defines "q ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s w i)) +⇩p int k"
  defines "t ≡ heap_w32_update (λh. h(q := y)) s"
  shows "IS_VALID(32 word) s q ∧ occ_rep t w (OC[i := ((fst (OC ! i))[k := y], snd (OC ! i))]) ∧
         occ_fp t w ⊆ occ_fp s w ∧ lframe (ptr_span q) s t ∧ ptr_span q ⊆ occ_fp s w ∧
         heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w ∧ heap_MsCRefVec_C t = heap_MsCRefVec_C s"
proof -
  let ?e = "oref s w i" let ?ws = "fst (OC ! i)"
  let ?d = "MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e)"
  let ?cap = "unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s ?e))"
  note wr = occ_rep_entry[OF r i]
  have cap: "k < ?cap" using cref.rep_cap[OF wr] k by simp
  have cv: "IS_VALID(32 word) s q" using cref.rep_cell_valid[OF wr cap] by (simp add: q_def)
  have csp: "ptr_span q ⊆ cref.blk s ?e" using cref.rep_cell_span[OF cap] by (simp add: q_def)
  have hv: "heap_MsCRefVec_C t = heap_MsCRefVec_C s" by (simp add: t_def)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def)
  have fr0: "lframe (ptr_span q) s t" unfolding t_def
    by (rule lframe_heap_w32_upd0) simp
  have cells: "∀j<?cap. root_ptr_valid (heap_typing s) (?d +⇩p int j)" by (rule cref.rep_cells[OF wr])
  have bound: "?cap * size_of TYPE(32 word) ≤ addr_card" by (rule cref.rep_bound[OF wr])
  have oth: "heap_w32 t (?d +⇩p int j) = heap_w32 s (?d +⇩p int j)"
    if "j < length ?ws" "j ≠ k" for j
  proof -
    have j: "j < ?cap" using that cref.rep_cap[OF wr] by simp
    have "ptr_span (?d +⇩p int j) ∩ ptr_span q = {}"
      using root_cells_disj[OF cells bound j cap that(2)] by (simp add: q_def)
    then have "?d +⇩p int j ≠ q" by (rule ptr_span_disj_neq)
    then show ?thesis by (simp add: t_def)
  qed
  have nr: "cref.rep t ?e (?ws[k := y])"
    by (rule cref.rep_set_cell[OF wr _ ty, THEN conjunct1])
       (use k oth in ‹simp_all add: hv t_def q_def›)
  have dt: "heap_MsOccurrence_C t (odata s w +⇩p int i) = heap_MsOccurrence_C s (odata s w +⇩p int i)"
    by (simp add: t_def heap_MsOccurrence_C_def)
  have wd: "heap_MsOccurrenceVec_C t = heap_MsOccurrenceVec_C s"
    by (simp add: t_def heap_MsOccurrenceVec_C_def[abs_def])
  have "occ_rep t w (OC[i := (?ws[k := y], snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w"
    by (rule occ_rep_entry_local[OF r i fr0 _ nr _ ty(2)])
       (use csp dt occ_rep_dirty[OF r i] in ‹auto simp: cref.fp_def cref.blk_def hv›)
  moreover have "ptr_span q ⊆ occ_fp s w" using csp occ_ent_fp[OF r i] by (auto simp: cref.fp_def)
  ultimately show ?thesis using wd hv cv fr0 by simp
qed

text ‹‹occurs[i].refs.size = g size› (shrinking entry ‹i›).›
lemma occ_rep_size_write:
  fixes g :: "64 word ⇒ 64 word"
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  defines "e ≡ oref s w i"
  defines "n ≡ unat (g (MsCRefVec_C.size_C (heap_MsCRefVec_C s e)))"
  defines "t ≡ heap_MsCRefVec_C_update (λh. h(e := MsCRefVec_C.size_C_update g (h e))) s"
  assumes k: "n ≤ length (fst (OC ! i))"
  shows "occ_rep t w (OC[i := (take n (fst (OC ! i)), snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w ∧
         lframe (ptr_span e) s t ∧ ptr_span e ⊆ occ_fp s w ∧ heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w ∧
         MsCRefVec_C.data_C (heap_MsCRefVec_C t e) = MsCRefVec_C.data_C (heap_MsCRefVec_C s e)"
proof -
  let ?ws = "fst (OC ! i)"
  note wr = occ_rep_entry[OF r i]
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def)
  have fr: "lframe (ptr_span e) s t"
    unfolding t_def by (rule lframe_heap_MsCRefVec_C_upd0) simp
  have nr: "cref.rep t e (take n ?ws) ∧ cref.blk t e = cref.blk s e"
    by (rule cref.rep_truncate[OF wr[folded e_def] ty, THEN conjunct1, THEN conjI])
       (use k in ‹simp_all add: t_def n_def cref.blk_def›)
  have dt: "MsOccurrence_C.dirty_C (heap_MsOccurrence_C t (odata s w +⇩p int i)) =
            MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s w +⇩p int i))"
    by (simp add: t_def heap_MsOccurrence_C_def)
  have wd: "heap_MsOccurrenceVec_C t = heap_MsOccurrenceVec_C s"
    by (simp add: t_def heap_MsOccurrenceVec_C_def[abs_def])
  have "occ_rep t w (OC[i := (take n ?ws, snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w"
    by (rule occ_rep_entry_local[OF r i fr[unfolded e_def] _ _ _ ty(2)])
       (use nr dt occ_rep_dirty[OF r i] in ‹auto simp: cref.fp_def e_def›)
  moreover have "ptr_span e ⊆ occ_fp s w" using occ_ent_fp[OF r i] by (auto simp: cref.fp_def e_def)
  ultimately show ?thesis using wd fr by (simp add: t_def)
qed


subsection ‹New entries (‹ms_simp_new_var›)›

text ‹‹ms_cref_vec_init(&occurs[k].refs)› for a spare cell ‹k›.›
lemma ms_cref_vec_init'_occ_spare:
  assumes r: "occ_rep s w OC" and k: "length OC ≤ k" "k < ocap s w"
  shows "ms_cref_vec_init' (oref s w k) ∙ s ⦃λres t. occ_rep t w OC ∧ occ_fp t w = occ_fp s w ∧
     heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w ∧ lframe (ptr_span (oref s w k)) s t ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s w k)) = NULL ∧
     MsCRefVec_C.size_C (heap_MsCRefVec_C t (oref s w k)) = 0 ∧
     MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (oref s w k)) = 0 ∧
     MsOccurrence_C.dirty_C (heap_MsOccurrence_C t (odata s w +⇩p int k)) =
       MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s w +⇩p int k))⦄"
proof -
  let ?e = "oref s w k"
  have v: "IS_VALID(MsCRefVec_C) s ?e" by (rule oref_valid[OF r k(2)])
  have sp: "ptr_span ?e ⊆ ptr_span (odata s w +⇩p int k)" by (rule occ_refs_span)
  have post: "occ_rep (heap_MsCRefVec_C_update F s) w OC ∧
              occ_fp (heap_MsCRefVec_C_update F s) w = occ_fp s w ∧
              MsOccurrence_C.dirty_C (heap_MsOccurrence_C (heap_MsCRefVec_C_update F s) (odata s w +⇩p int k)) =
                MsOccurrence_C.dirty_C (heap_MsOccurrence_C s (odata s w +⇩p int k))"
    if f: "⋀q. q ≠ ?e ⟹ F (heap_MsCRefVec_C s) q = heap_MsCRefVec_C s q" for F
  proof -
    have fr: "lframe (ptr_span ?e) s (heap_MsCRefVec_C_update F s)"
      by (rule lframe_heap_MsCRefVec_C_upd0) (rule f)
    show ?thesis using occ_rep_spare[OF r k fr sp] by (simp add: heap_MsOccurrence_C_def)
  qed
  show ?thesis
    unfolding ms_cref_vec_init'_def
    apply runs_to_vcg
    subgoal by (rule v)
    subgoal by (rule post[THEN conjunct1]) simp
    subgoal by (rule post[THEN conjunct2, THEN conjunct1]) simp
    subgoal by (rule lframe_heap_MsCRefVec_C_upd[where v="?e"]) simp_all
    subgoal by (rule post[THEN conjunct2, THEN conjunct2]) simp
    done
qed

text ‹‹occurs[k].dirty = v› for a spare cell ‹k›.›
lemma occ_rep_spare_dirty_write:
  fixes v :: "8 word"
  assumes r: "occ_rep s w OC" and k: "length OC ≤ k" "k < ocap s w"
  defines "c ≡ odata s w +⇩p int k"
  defines "t ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. v) (heap_MsOccurrence_C s c)) s"
  shows "occ_rep t w OC ∧ occ_fp t w = occ_fp s w ∧ heap_MsOccurrenceVec_C t w = heap_MsOccurrenceVec_C s w ∧
         lframe (ptr_span (oref s w k)) s t ∧
         heap_MsCRefVec_C t = heap_MsCRefVec_C s ∧ MsOccurrence_C.dirty_C (heap_MsOccurrence_C t c) = v"
proof -
  have hv: "heap_MsCRefVec_C t = heap_MsCRefVec_C s"
    by (simp add: t_def c_def heap_MsOccurrence_C_map_def heap_MsOccurrence_C_def)
  have fr: "lframe (ptr_span (oref s w k)) s t"
    unfolding t_def c_def by (rule lframe_heap_MsOccurrence_C_map_ref)
  have ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
    by (simp_all add: t_def heap_MsOccurrence_C_map_def)
  have dt: "MsOccurrence_C.dirty_C (heap_MsOccurrence_C t c) = v"
    by (simp add: t_def heap_MsOccurrence_C.read_write_same)
  show ?thesis
    using occ_rep_spare[OF r k fr occ_refs_span ty] hv dt fr by simp
qed

subsection ‹Clearing the table›

lemma occ_rep_nil: "occv.rep s w [] ⟹ occ_rep s w []"
  by (auto simp: occ_rep_def)

lemma occ_fp_no_blocks:
  "occ_rep s w OC ⟹ (∀i<length OC. cref.blk s (oref s w i) = {}) ⟹ occ_fp s w = occv.fp s w"
  using occ_rep_len by (fastforce simp: occ_fp_def)

text ‹‹ms_occurrence_vec_clear(&occurs, d)›.  The refs blocks of the entries
  are not freed by this function; the C code frees them first (release loop of
  ‹ms_simp_release› and of the ‹turn_off› cleanup), after which
  ‹occ_fp_no_blocks› applies.›
lemma ms_occurrence_vec_clear'_occ:
  assumes r: "occ_rep s w OC"
  shows "ms_occurrence_vec_clear' w d ∙ s ⦃λres t. occ_rep t w [] ∧
     (if d = 0 then lframe (ptr_span w) s t ∧ occ_fp t w = occv.fp s w
      else lframe (occv.fp s w) s t ∧ occ_fp t w = ptr_span w ∧
           (∀x ∈ occv.blk s w. ¬ fst (heap_typing t x)))⦄"
proof -
  obtain Ls where ls: "occv.rep s w Ls" using occ_rep_occv[OF r] by blast
  have fp0: "occ_fp t w = occv.fp t w" if "occv.rep t w []" for t
    using occv.rep_len[OF that] by (simp add: occ_fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_occurrence_vec_clear'_spec[OF ls, of d]])
    subgoal for res t
      using fp0[of t] occ_rep_nil[of t w] by (auto simp: occv.fp_def split: if_splits)
    done
qed


section ‹Cref-vector operations on the refs of one entry›

text ‹What the ‹MsCRefVec› operations on ‹&occurs[i].refs› additionally
  preserve (premises of ‹occ_rep_upd_entry›): the dedicated heap of the cell
  ‹c› (its ‹dirty› flag) and the ghost table at the base address ‹a› of the
  entry array.  Pattern of ‹went› (Solver_Field_Ops).›
definition oent :: "MsOccurrence_C ptr ⇒ addr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "oent c a s t ≡ dedicated_heap_MsOccurrence_C t c = dedicated_heap_MsOccurrence_C s c ∧
                  ghost'state_'' t a = ghost'state_'' s a"

lemma lframe_oent: "lframe R s t ⟹ (ptr_span c ∪ {a}) ∩ R = {} ⟹ oent c a s t"
  by (auto simp: oent_def lframe_def heaps_agree_def)

lemma oent_refl[simp]: "oent c a s s"
  by (simp add: oent_def)

lemma oent_dirty:
  "oent c a s t ⟹ MsOccurrence_C.dirty_C (heap_MsOccurrence_C t c) = MsOccurrence_C.dirty_C (heap_MsOccurrence_C s c)"
  by (simp add: oent_def heap_MsOccurrence_C_def)

lemma ms_cref_vec_reserve'_oent:
  assumes rep: "cref.rep s v xs"
      and ty: "⋀x. x ∈ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
      and dj: "(ptr_span c ∪ {a}) ∩ cref.blk s v = {}"
  shows "ms_cref_vec_reserve' v mc ∙ s ?⦃λr t. oent c a s t⦄"
  unfolding ms_cref_vec_reserve'_def fold_crefs_L if_less_max limit_cref
  supply realloc_crefs_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: oent_def; fail)?›)
  subgoal by (rule cref.rep_realloc_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p
    apply (rule exE[OF cref.realloc_out[OF rep ty dj p(7) p(6)
             le_less_trans[OF zero_le less_le_trans[OF reserve_arith(3)[OF p(2,3,4) max.cobounded2 p(5)]
                                                    reserve_arith(2)[OF p(2,3,4) max.cobounded2 p(5)]]]]])
     apply assumption
    apply (erule conjE)
    apply (erule (1) lframe_oent)
    done
  subgoal premises p for q t
  proof -
    obtain R where "lframe R s t" "(ptr_span c ∪ {a}) ∩ R = {}"
      using cref.realloc_out[OF rep ty dj p(7) p(6)
             le_less_trans[OF zero_le less_le_trans[OF reserve_arith(3)[OF p(2,3,4) max.cobounded2 p(5)]
                                                    reserve_arith(2)[OF p(2,3,4) max.cobounded2 p(5)]]]]
      by blast
    then have "oent c a s t" by (rule lframe_oent)
    then show ?thesis by (simp add: oent_def)
  qed
  done

lemma ms_cref_vec_reserve'_oent_vcg:
  "cref.rep s v xs ⟹ (⋀x. x ∈ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)) ⟹
   (ptr_span c ∪ {a}) ∩ cref.blk s v = {} ⟹
   (⋀r t. oent c a s t ⟹ Q r t) ⟹ ms_cref_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_oent]) auto

lemma ms_cref_vec_push'_oent:
  assumes rep: "cref.rep s v xs"
      and ty: "⋀x. x ∈ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
      and dj: "(ptr_span c ∪ {a}) ∩ cref.blk s v = {}"
  shows "ms_cref_vec_push' v x ∙ s ?⦃λr t. oent c a s t⦄"
  unfolding ms_cref_vec_push'_def
  supply ms_cref_vec_reserve'_oent_vcg[OF rep ty dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: oent_def)?›)
  done

lemma ms_cref_vec_clear'_oent:
  assumes rep: "cref.rep s v xs"
      and dj: "(ptr_span c ∪ {a}) ∩ cref.blk s v = {}"
  shows "ms_cref_vec_clear' v d ∙ s ?⦃λr t. oent c a s t⦄"
proof -
  let ?q = "MsCRefVec_C.data_C (heap_MsCRefVec_C s v)"
  have ob: "{ptr_val ?q ..+ old_size (ghost'state_'' s) ?q} = cref.blk s v"
    using cref.rep_old_size[OF rep] by (simp add: cref.blk_def)
  have qin: "?q ≠ NULL ⟹ ptr_val ?q ∈ cref.blk s v" by (rule cref.rep_data_in_blk[OF rep])
  have Y: "(ptr_span c ∪ {a}) ∩ ({ptr_val ?q ..+ old_size (ghost'state_'' s) ?q} ∪
             (if ?q = NULL then {} else {ptr_val ?q})) = {}"
    using dj qin unfolding ob by auto
  show ?thesis
    unfolding ms_cref_vec_clear'_def fold_crefs_L
    supply free_crefs_L_partial[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp add: oent_def; fail)?›)
    subgoal by (rule cref.rep_free_pre[OF rep])
    subgoal by (rule cref.rep_old_cells[OF rep])
    subgoal premises p for t
    proof -
      note fp = p(3)[unfolded cref.free_post_def Let_def]
      have "oent c a (heap_MsCRefVec_C_update (λh. h(v := MsCRefVec_C.size_C_update (λ_. 0) (h v))) s) t"
        by (rule lframe_oent[OF fp[THEN conjunct1]]) (use Y in simp)
      then show ?thesis by (simp add: oent_def)
    qed
    done
qed


text ‹The hypotheses of the ‹oent› lemmas for entry ‹i›.›
lemma occ_entry_hyps:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  defines "c ≡ odata s w +⇩p int i" and "a ≡ ptr_val (odata s w)"
  shows "(⋀x. x ∈ ptr_span c ∪ {a} ⟹ fst (heap_typing s x))"
    and "(ptr_span c ∪ {a}) ∩ cref.blk s (oref s w i) = {}"
    and "ptr_span c ∪ {a} ⊆ occv.fp s w"
proof -
  obtain Ls where ls: "occv.rep s w Ls" using occ_rep_occv[OF r] by blast
  have icap: "i < ocap s w" using occ_rep_cap[OF r] i by simp
  have cells: "∀j<ocap s w. root_ptr_valid (heap_typing s) (odata s w +⇩p int j)" by (rule occv.rep_cells[OF ls])
  have c0: "a ∈ ptr_span (odata s w +⇩p int 0)" using ptr_span_self[of "odata s w"] by (simp add: a_def)
  have cblk: "ptr_span (odata s w +⇩p int j) ⊆ occv.blk s w" if "j < ocap s w" for j
    using occv.rep_cell_span[OF that] .
  have wd: "cref.blk s (oref s w i) ∩ occv.fp s w = {}" using r i by (simp add: occ_rep_def)
  have r0: "root_ptr_valid (heap_typing s) (odata s w +⇩p int 0)" using cells[rule_format, of 0] icap by simp
  have rc: "root_ptr_valid (heap_typing s) c" using cells icap by (simp add: c_def)
  show "⋀x. x ∈ ptr_span c ∪ {a} ⟹ fst (heap_typing s x)"
    using root_ptr_valid_typed[OF rc] root_ptr_valid_typed[OF r0 c0] by blast
  show b3: "ptr_span c ∪ {a} ⊆ occv.fp s w"
    using cblk[OF icap] cblk[of 0] icap c0 by (auto simp: c_def occv.fp_def)
  show "(ptr_span c ∪ {a}) ∩ cref.blk s (oref s w i) = {}"
    using b3 wd by blast
qed

text ‹Composition: a cref-vector operation on entry ‹i› with the standard
  vector post-condition and ‹oent›.›
lemma occ_rep_entry_op:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  assumes oe: "oent (odata s w +⇩p int i) (ptr_val (odata s w)) s t"
  assumes fr: "lframe (cref.fp s (oref s w i) ∪ cref.blk t (oref s w i)) s t"
      and fs: "fresh_in s (cref.fp s (oref s w i)) (cref.blk t (oref s w i))"
      and new: "cref.rep t (oref s w i) ws"
  shows "occ_rep t w (OC[i := (ws, snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w ∪ cref.blk t (oref s w i)"
  by (rule occ_rep_upd_entry[where B="cref.blk t (oref s w i)" and X="{}", OF r i fr _ fresh_in_sfresh[OF fs] _ new])
     (use oe oent_dirty[OF oe] occ_rep_dirty[OF r i] in ‹auto simp: oent_def›)

text ‹‹ms_cref_vec_push(&occurs[i].refs, x)›.›
lemma ms_cref_vec_push'_occ:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  shows "ms_cref_vec_push' (oref s w i) x ∙ s ⦃λres t.
     (res = Result 1 ∧ occ_rep t w (OC[i := (fst (OC ! i) @ [x], snd (OC ! i))]) ∧
      lframe (cref.fp s (oref s w i) ∪ cref.blk t (oref s w i)) s t ∧
      fresh_in s (cref.fp s (oref s w i)) (cref.blk t (oref s w i)) ∧
      occ_fp t w ⊆ occ_fp s w ∪ cref.blk t (oref s w i)) ∨ (res = Result 0 ∧ t = s)⦄"
proof -
  note we = occ_rep_entry[OF r i]
  note H = occ_entry_hyps[OF r i]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_push'_oent[OF we H(1,2)]
                                                                 ms_cref_vec_push'_spec[OF we]]])
    subgoal by simp
    subgoal premises P for res t
      using P occ_rep_entry_op[OF r i, where t=t and ws="fst (OC ! i) @ [x]"] by auto
    done
qed

text ‹‹ms_cref_vec_reserve(&occurs[i].refs, mc)›.›
lemma ms_cref_vec_reserve'_occ:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  shows "ms_cref_vec_reserve' (oref s w i) mc ∙ s ⦃λres t.
     (res = Result 1 ∧ occ_rep t w OC ∧
      unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (oref s w i))) ∧
      lframe (cref.fp s (oref s w i) ∪ cref.blk t (oref s w i)) s t ∧
      fresh_in s (cref.fp s (oref s w i)) (cref.blk t (oref s w i)) ∧
      occ_fp t w ⊆ occ_fp s w ∪ cref.blk t (oref s w i)) ∨ (res = Result 0 ∧ t = s)⦄"
proof -
  note we = occ_rep_entry[OF r i]
  note H = occ_entry_hyps[OF r i]
  have same: "OC[i := (fst (OC ! i), snd (OC ! i))] = OC" by simp
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_reserve'_oent[OF we H(1,2)]
                                                                 ms_cref_vec_reserve'_spec[OF we]]])
    subgoal by simp
    subgoal premises P for res t
      using P occ_rep_entry_op[OF r i, where t=t and ws="fst (OC ! i)", unfolded same] by auto
    done
qed

text ‹‹ms_cref_vec_clear(&occurs[i].refs, d)›; with ‹d ≠ 0› (the release
  loop) the refs block of the entry is freed.›
lemma ms_cref_vec_clear'_occ:
  assumes r: "occ_rep s w OC" and i: "i < length OC"
  shows "ms_cref_vec_clear' (oref s w i) d ∙ s ⦃λres t.
     occ_rep t w (OC[i := ([], snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w ∧
     lframe (cref.fp s (oref s w i)) s t ∧
     (if d = 0 then cref.blk t (oref s w i) = cref.blk s (oref s w i)
      else cref.blk t (oref s w i) = {} ∧ (∀x ∈ cref.blk s (oref s w i). ¬ fst (heap_typing t x)))⦄"
proof -
  let ?e = "oref s w i"
  note we = occ_rep_entry[OF r i]
  note H = occ_entry_hyps[OF r i]
  have bfp: "cref.blk s ?e ⊆ cref.fp s ?e" "ptr_span ?e ⊆ cref.fp s ?e" by (auto simp: cref.fp_def)
  have bo: "cref.blk s ?e ⊆ occ_fp s w" using occ_ent_fp[OF r i] by (auto simp: cref.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_cref_vec_clear'_oent[OF we H(2)]
                                                                 ms_cref_vec_clear'_spec[OF we]]])
    subgoal for res t
    proof (cases "d = 0")
      case True
      assume P: "oent (odata s w +⇩p int i) (ptr_val (odata s w)) s t ∧
        (if d = 0 then cref.rep t ?e [] ∧ cref.blk t ?e = cref.blk s ?e ∧ lframe (ptr_span ?e) s t
         else cref.rep t ?e [] ∧ cref.blk t ?e = {} ∧ lframe (cref.fp s ?e) s t ∧
              (∀x ∈ cref.blk s ?e. ¬ fst (heap_typing t x)) ∧
              (MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e) ≠ NULL ⟶
                 ghost'state_'' t (ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e))) = None))"
      then have p: "oent (odata s w +⇩p int i) (ptr_val (odata s w)) s t" "cref.rep t ?e []"
          "cref.blk t ?e = cref.blk s ?e" "lframe (ptr_span ?e) s t" using True by auto
      have fr: "lframe (cref.fp s ?e) s t" by (rule lframe_mono[OF p(4) bfp(2)])
      have "occ_rep t w (OC[i := ([], snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w ∪ cref.blk t ?e"
        by (rule occ_rep_entry_op[OF r i p(1) _ _ p(2)])
           (use fr p(3) bfp in ‹auto simp: fresh_in_def intro: lframe_mono›)
      then show ?thesis using True p(3) fr bo by auto
    next
      case False
      assume P: "oent (odata s w +⇩p int i) (ptr_val (odata s w)) s t ∧
        (if d = 0 then cref.rep t ?e [] ∧ cref.blk t ?e = cref.blk s ?e ∧ lframe (ptr_span ?e) s t
         else cref.rep t ?e [] ∧ cref.blk t ?e = {} ∧ lframe (cref.fp s ?e) s t ∧
              (∀x ∈ cref.blk s ?e. ¬ fst (heap_typing t x)) ∧
              (MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e) ≠ NULL ⟶
                 ghost'state_'' t (ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s ?e))) = None))"
      then have p: "oent (odata s w +⇩p int i) (ptr_val (odata s w)) s t" "cref.rep t ?e []"
          "cref.blk t ?e = {}" "lframe (cref.fp s ?e) s t" "∀x ∈ cref.blk s ?e. ¬ fst (heap_typing t x)"
        using False by auto
      have "occ_rep t w (OC[i := ([], snd (OC ! i))]) ∧ occ_fp t w ⊆ occ_fp s w ∪ cref.blk t ?e"
        by (rule occ_rep_entry_op[OF r i p(1) _ _ p(2)]) (use p(3,4) in ‹auto simp: fresh_in_def›)
      then show ?thesis using False p by auto
    qed
    done
qed

end
