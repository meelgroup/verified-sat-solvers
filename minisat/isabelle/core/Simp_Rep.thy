(* Representation of the MsSimpSolver struct (c/minisat_simp.h) by the
   heap-free record sst of theories/Simp_Steps (isabelle/SIMP_PLAN.md WP3).

   simp_rep s q ss:
     - the base solver &q->base (bp q, offset 0) represents sb ss
       (solver_rep of Solver_Rep, unchanged);
     - the five MsIntVec fields (frozen, eliminated, touched, n_occ,
       dirty_occ), elimclauses (MsCRefVec of words), the elimination heap
       (heap_rep, comparator simp_var_elim_order with context q), the
       occurrence vector and the subsumption queue.  The last two are
       parameters (locale simp_reps): their representation predicates come
       from Occ_Vec.thy / Queue.thy (WP2).  Only the frame properties of
       frame_rep are assumed of them; an interpretation discharges these;
     - bwdsub_tmpunit (an addressable 32-bit word);
     - the non-addressable scalars, read from dedicated_heap_MsSimpSolver_C.
   Footprint ssfp = sfp of the base ∪ ptr_span q ∪ the simp blocks;
   sofp (simp-only) = the struct bytes after the base ∪ the simp blocks.

   R2 (SIMP_SURVEY.md): ptr_span (bp q) ⊆ ptr_span q, so a core operation on
   the base, framed by sstep s (bp q) X t, says nothing about
   dedicated_heap_MsSimpSolver_C at q (the simplifier scalars).  Everything
   else of the simplifier is preserved by the frame (simp_rep_core_step).
   The scalars need the separate premise ssded q s t; it holds for every
   state update except a write of dedicated_heap_MsSimpSolver_C (simp add:
   ssded_def), which no core function performs, so each core function gets
   a partial-correctness lemma f' ∙ s ?⦃λ_ t. ssded q s t⦄ by runs_to_vcg
   (pilot: ms_vec_push'_ssded).  R3: a simplifier write of a base scalar via
   heap_MsSimpSolver_C_map q is a heap_MsSolver_C_map write of bp q plus a
   dedicated update that keeps the simp scalars (simp_map_base_scalar,
   simp_rep_base_scalar_write). *)
theory Simp_Rep
  imports "MiniSat_AC2.Solver_Field_Ops" "../theories/Simp_State"
begin

section ‹Frame properties of a representation predicate›

locale frame_rep =
  fixes rep :: "lifted_globals ⇒ 'p::mem_type ptr ⇒ 'a ⇒ bool"
    and fp :: "lifted_globals ⇒ 'p ptr ⇒ addr set"
  assumes frame: "rep s v x ⟹ lframe A s t ⟹ A ∩ fp s v = {} ⟹ rep t v x ∧ fp t v = fp s v"
    and span: "rep s v x ⟹ ptr_span v ⊆ fp s v"
    and typed: "rep s v x ⟹ a ∈ fp s v ⟹ fst (heap_typing s a)"
    and stack: "rep s v x ⟹ fp s v ∩ stack_free (heap_typing s) = {}"

text ‹The existing component representations have these properties.›
interpretation irep_fr: frame_rep irep int.fp
  apply unfold_locales
  subgoal by (rule irep_frame)
  subgoal by (simp add: int.fp_def)
  subgoal by (rule int.rep_typed[OF irep_rep])
  subgoal for s v x using int.rep_stack_disj[OF irep_rep, of s v x] by simp
  done

interpretation cref_fr: frame_rep cref.rep cref.fp
  apply unfold_locales
  subgoal for s v x A t using cref.rep_frame[of s v x A t] by simp
  subgoal by (simp add: cref.fp_def)
  subgoal by (rule cref.rep_typed)
  subgoal for s v x using cref.rep_stack_disj[of s v x] by simp
  done

interpretation heap_fr: frame_rep heap_rep heap_fp
  apply unfold_locales
  subgoal for s v x A t using heap_rep_frame[of s v x A t] by simp
  subgoal by (auto simp: heap_fp_def)
  subgoal by (rule heap_rep_typed)
  subgoal by (rule heap_rep_stack_disj)
  done

section ‹Field pointers and layout›

abbreviation bp :: "MsSimpSolver_C ptr ⇒ MsSolver_C ptr" where
  "bp q ≡ PTR(MsSolver_C) &(q→[''base_C''])"

datatype sivf = SFrozen | SElim | STouched | SNocc | SDirty

fun sivname :: "sivf ⇒ char list" where
  "sivname SFrozen = ''frozen_C''"
| "sivname SElim = ''eliminated_C''"
| "sivname STouched = ''touched_C''"
| "sivname SNocc = ''n_occ_C''"
| "sivname SDirty = ''dirty_occ_C''"

fun siget :: "sivf ⇒ sst ⇒ int list" where
  "siget SFrozen = s_frozen"
| "siget SElim = s_elim"
| "siget STouched = s_touched"
| "siget SNocc = s_nocc"
| "siget SDirty = s_dirty_occ"

lemma siget_sb[simp]: "siget f (ss⦇sb := x⦈) = siget f ss"
  by (cases f) simp_all

abbreviation sivp :: "MsSimpSolver_C ptr ⇒ sivf ⇒ MsIntVec_C ptr" where
  "sivp q f ≡ PTR(MsIntVec_C) &(q→[sivname f])"
abbreviation socc :: "MsSimpSolver_C ptr ⇒ MsOccurrenceVec_C ptr" where
  "socc q ≡ PTR(MsOccurrenceVec_C) &(q→[''occurs_C''])"
abbreviation secl :: "MsSimpSolver_C ptr ⇒ MsCRefVec_C ptr" where
  "secl q ≡ PTR(MsCRefVec_C) &(q→[''elimclauses_C''])"
abbreviation sque :: "MsSimpSolver_C ptr ⇒ MsRefQueue_C ptr" where
  "sque q ≡ PTR(MsRefQueue_C) &(q→[''subsumption_C''])"
abbreviation seh :: "MsSimpSolver_C ptr ⇒ MsHeap_C ptr" where
  "seh q ≡ PTR(MsHeap_C) &(q→[''elim_heap_C''])"
abbreviation stu :: "MsSimpSolver_C ptr ⇒ 32 word ptr" where
  "stu q ≡ PTR(32 word) &(q→[''bwdsub_tmpunit_C''])"

text ‹The owned simplifier sub-objects.›
datatype scomp = SV sivf | SOcc | SEcl | SQue | SEh

fun soff :: "scomp ⇒ nat" where
  "soff (SV SFrozen) = 872"
| "soff (SV SElim) = 896"
| "soff (SV STouched) = 920"
| "soff (SV SNocc) = 944"
| "soff (SV SDirty) = 968"
| "soff SOcc = 992"
| "soff SEcl = 1016"
| "soff SQue = 1040"
| "soff SEh = 1080"

fun ssz :: "scomp ⇒ nat" where
  "ssz SQue = 40"
| "ssz SEh = 64"
| "ssz _ = 24"

definition scomps :: "scomp list" where
  "scomps = [SV SFrozen, SV SElim, SV STouched, SV SNocc, SV SDirty, SOcc, SEcl, SQue, SEh]"

lemma scomps_all: "c ∈ set scomps"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) (simp_all add: scomps_def)
qed (simp_all add: scomps_def)

lemma soff_disj_all:
  "∀c∈set scomps. ∀c'∈set scomps. c ≠ c' ⟶ soff c + ssz c ≤ soff c' ∨ soff c' + ssz c' ≤ soff c"
  by (simp add: scomps_def)

lemma soff_disj: "c ≠ c' ⟹ soff c + ssz c ≤ soff c' ∨ soff c' + ssz c' ≤ soff c"
  using soff_disj_all scomps_all by blast

lemma soff_bounds_all: "∀c∈set scomps. 872 ≤ soff c ∧ soff c + ssz c ≤ 1144"
  by (simp add: scomps_def)

lemma soff_bounds: "872 ≤ soff c" "soff c + ssz c ≤ 1144"
  using soff_bounds_all scomps_all by blast+

fun sfspan :: "MsSimpSolver_C ptr ⇒ scomp ⇒ addr set" where
  "sfspan q (SV f) = ptr_span (sivp q f)"
| "sfspan q SOcc = ptr_span (socc q)"
| "sfspan q SEcl = ptr_span (secl q)"
| "sfspan q SQue = ptr_span (sque q)"
| "sfspan q SEh = ptr_span (seh q)"

lemma sfspan_eq: "sfspan q c = {ptr_val q + of_nat (soff c) ..+ ssz c}"
proof (cases c)
  case (SV f) then show ?thesis by (cases f) (simp_all add: field_lvalue_def)
qed (simp_all add: field_lvalue_def)

lemma simp_size: "size_of TYPE(MsSimpSolver_C) = 1200"
  by simp

lemma bp_val: "ptr_val (bp q) = ptr_val q"
  by (simp add: field_lvalue_def)

lemma bp_span_eq: "ptr_span (bp q) = {ptr_val q + of_nat 0 ..+ 872}"
  by (simp add: field_lvalue_def)

lemma stu_span_eq: "ptr_span (stu q) = {ptr_val q + of_nat 1144 ..+ 4}"
  by (simp add: field_lvalue_def)

lemma sfspan_disj: "c ≠ c' ⟹ sfspan q c ∩ sfspan q c' = {}"
proof -
  assume ne: "c ≠ c'"
  have b: "soff c + ssz c ≤ 1144" "soff c' + ssz c' ≤ 1144" by (rule soff_bounds)+
  from soff_disj[OF ne] show ?thesis
  proof
    assume "soff c + ssz c ≤ soff c'"
    then show ?thesis unfolding sfspan_eq by (rule intvl_off_disj) (use b in ‹simp add: addr_card›)
  next
    assume "soff c' + ssz c' ≤ soff c"
    then show ?thesis unfolding sfspan_eq
      by (subst Int_commute, rule intvl_off_disj) (use b in ‹simp add: addr_card›)
  qed
qed

lemma sfspan_bp_disj: "sfspan q c ∩ ptr_span (bp q) = {}"
  unfolding sfspan_eq bp_span_eq
  by (subst Int_commute, rule intvl_off_disj) (use soff_bounds[of c] in ‹simp_all add: addr_card›)

lemma stu_bp_disj: "ptr_span (stu q) ∩ ptr_span (bp q) = {}"
  unfolding stu_span_eq bp_span_eq
  by (subst Int_commute, rule intvl_off_disj) (simp_all add: addr_card)

lemma sfspan_stu_disj: "sfspan q c ∩ ptr_span (stu q) = {}"
  unfolding sfspan_eq stu_span_eq
  by (rule intvl_off_disj) (use soff_bounds[of c] in ‹simp_all add: addr_card›)

lemma sfspan_sub: "sfspan q c ⊆ ptr_span q"
proof -
  have "{ptr_val q + of_nat (soff c) ..+ ssz c} ⊆ {ptr_val q ..+ 1200}"
    using intvl_off_sub[of "soff c" "ssz c" 1200 "ptr_val q"] soff_bounds[of c] by simp
  then show ?thesis unfolding sfspan_eq by simp
qed

lemma bp_span_sub: "ptr_span (bp q) ⊆ ptr_span q"
proof -
  have "{ptr_val q + of_nat 0 ..+ 872} ⊆ {ptr_val q ..+ 1200}"
    using intvl_off_sub[of 0 872 1200 "ptr_val q"] by simp
  then show ?thesis unfolding bp_span_eq by simp
qed

lemma stu_span_sub: "ptr_span (stu q) ⊆ ptr_span q"
proof -
  have "{ptr_val q + of_nat 1144 ..+ 4} ⊆ {ptr_val q ..+ 1200}"
    using intvl_off_sub[of 1144 4 1200 "ptr_val q"] by simp
  then show ?thesis unfolding stu_span_eq by simp
qed

subsection ‹Validity of the field pointers (survey R3)›

lemma simp_bp_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsSolver_C) s (bp q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma simp_sivp_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsIntVec_C) s (sivp q f)"
  by (cases f; simp; rule core.ptr_valid_addressable_field_field_lvalue; simp add: addressable_field_exec)

lemma simp_socc_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsOccurrenceVec_C) s (socc q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma simp_secl_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsCRefVec_C) s (secl q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma simp_sque_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsRefQueue_C) s (sque q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma simp_seh_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsHeap_C) s (seh q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma simp_stu_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(32 word) s (stu q)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

text ‹Reads of the base through the derived simplifier heap (survey R3).›
lemma simp_heap_base: "base_C (heap_MsSimpSolver_C s q) = heap_MsSolver_C s (bp q)"
  by (simp add: heap_MsSimpSolver_C_def)

section ‹Scalars›

definition simp_scalars :: "MsSimpSolver_C ⇒ sst ⇒ bool" where
  "simp_scalars x ss ≡
     sint (MsSimpSolver_C.elimorder_C x) = s_elimorder ss ∧
     sint (MsSimpSolver_C.bwdsub_assigns_C x) = s_bwd_assigns ss ∧
     sint (MsSimpSolver_C.n_touched_C x) = s_ntouched ss ∧
     sint (MsSimpSolver_C.grow_C x) = s_grow ss ∧
     sint (MsSimpSolver_C.clause_lim_C x) = s_clause_lim ss ∧
     sint (MsSimpSolver_C.subsumption_lim_C x) = s_subsumption_lim ss ∧
     sint (MsSimpSolver_C.merges_C x) = s_merges ss ∧
     sint (MsSimpSolver_C.asymm_lits_C x) = s_asymm_lits ss ∧
     sint (MsSimpSolver_C.eliminated_vars_C x) = s_elim_vars ss ∧
     MsReal_C.bits_C (MsSimpSolver_C.simp_garbage_frac_C x) = s_garbage_frac ss ∧
     (MsSimpSolver_C.use_simplification_C x ≠ 0) = s_use_simp ss ∧
     (MsSimpSolver_C.use_asymm_C x ≠ 0) = s_use_asymm ss ∧
     (MsSimpSolver_C.use_rcheck_C x ≠ 0) = s_use_rcheck ss ∧
     (MsSimpSolver_C.use_elim_C x ≠ 0) = s_use_elim ss"

text ‹The simplifier scalars of the struct at ‹q› are unchanged.›
definition ssded :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "ssded q s t ≡ ∀ss. simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss =
                      simp_scalars (dedicated_heap_MsSimpSolver_C s q) ss"

lemma ssdedI: "dedicated_heap_MsSimpSolver_C t q = dedicated_heap_MsSimpSolver_C s q ⟹ ssded q s t"
  by (simp add: ssded_def)

lemma ssded_refl[simp]: "ssded q s s"
  by (simp add: ssded_def)

lemma ssded_trans: "ssded q s t ⟹ ssded q t u ⟹ ssded q s u"
  by (simp add: ssded_def)

lemma simp_scalars_heap:
  "simp_scalars (heap_MsSimpSolver_C s q) ss = simp_scalars (dedicated_heap_MsSimpSolver_C s q) ss"
  by (simp add: simp_scalars_def heap_MsSimpSolver_C_def)

lemma lframe_ssded: "lframe A s t ⟹ ptr_span q ∩ A = {} ⟹ ssded q s t"
  by (simp add: lframe_def heaps_agree_def ssded_def)

section ‹Components›

text ‹The occurrence vector and the subsumption queue are represented by
  parameters (WP2 supplies them); only their frame properties are used.›
locale simp_reps =
  occ: frame_rep orep ofp + que: frame_rep qrep qfp
  for orep :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ (32 word list × bool) list ⇒ bool"
    and ofp :: "lifted_globals ⇒ MsOccurrenceVec_C ptr ⇒ addr set"
    and qrep :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ 32 word list ⇒ bool"
    and qfp :: "lifted_globals ⇒ MsRefQueue_C ptr ⇒ addr set"
begin

fun screp :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ scomp ⇒ sst ⇒ bool" where
  "screp s q (SV f) ss = irep s (sivp q f) (siget f ss)"
| "screp s q SOcc ss = orep s (socc q) (s_occ ss)"
| "screp s q SEcl ss = cref.rep s (secl q) (s_ecl ss)"
| "screp s q SQue ss = qrep s (sque q) (s_queue ss)"
| "screp s q SEh ss = heap_rep s (seh q) (s_eheap ss, s_eix ss)"

fun scfp :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ scomp ⇒ addr set" where
  "scfp s q (SV f) = int.fp s (sivp q f)"
| "scfp s q SOcc = ofp s (socc q)"
| "scfp s q SEcl = cref.fp s (secl q)"
| "scfp s q SQue = qfp s (sque q)"
| "scfp s q SEh = heap_fp s (seh q)"

definition scblk :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ scomp ⇒ addr set" where
  "scblk s q c ≡ scfp s q c - sfspan q c"

lemma screp_span:
  assumes r: "screp s q c ss"
  shows "sfspan q c ⊆ scfp s q c"
proof (cases c)
  case (SV f) with r show ?thesis by (simp only: screp.simps scfp.simps sfspan.simps) (rule irep_fr.span)
next
  case SOcc with r show ?thesis by (simp only: screp.simps scfp.simps sfspan.simps) (rule occ.span)
next
  case SEcl with r show ?thesis by (simp only: screp.simps scfp.simps sfspan.simps) (rule cref_fr.span)
next
  case SQue with r show ?thesis by (simp only: screp.simps scfp.simps sfspan.simps) (rule que.span)
next
  case SEh with r show ?thesis by (simp only: screp.simps scfp.simps sfspan.simps) (rule heap_fr.span)
qed

lemma screp_split: "screp s q c ss ⟹ scfp s q c = sfspan q c ∪ scblk s q c"
  using screp_span[of s q c ss] by (auto simp: scblk_def)

lemma screp_frame:
  assumes r: "screp s q c ss" and fr: "lframe A s t" and dis: "A ∩ scfp s q c = {}"
  shows "screp t q c ss ∧ scfp t q c = scfp s q c"
proof (cases c)
  case (SV f) then show ?thesis using irep_fr.frame[OF _ fr] r dis by simp
next
  case SOcc then show ?thesis using occ.frame[OF _ fr] r dis by simp
next
  case SEcl then show ?thesis using cref_fr.frame[OF _ fr] r dis by simp
next
  case SQue then show ?thesis using que.frame[OF _ fr] r dis by simp
next
  case SEh then show ?thesis using heap_fr.frame[OF _ fr] r dis by simp
qed

lemma screp_typed:
  assumes r: "screp s q c ss" and x: "x ∈ scfp s q c"
  shows "fst (heap_typing s x)"
proof (cases c)
  case (SV f) then show ?thesis using irep_fr.typed r x by simp
next
  case SOcc then show ?thesis using occ.typed r x by simp
next
  case SEcl then show ?thesis using cref_fr.typed r x by simp
next
  case SQue then show ?thesis using que.typed r x by simp
next
  case SEh then show ?thesis using heap_fr.typed r x by simp
qed

lemma screp_stack:
  assumes r: "screp s q c ss"
  shows "scfp s q c ∩ stack_free (heap_typing s) = {}"
proof (cases c)
  case (SV f) then show ?thesis using irep_fr.stack r by simp
next
  case SOcc then show ?thesis using occ.stack r by simp
next
  case SEcl then show ?thesis using cref_fr.stack r by simp
next
  case SQue then show ?thesis using que.stack r by simp
next
  case SEh then show ?thesis using heap_fr.stack r by simp
qed

section ‹‹simp_rep››

text ‹Ownership: the simplifier blocks are pairwise disjoint, outside the
  struct and outside the base footprint; the base blocks are outside the
  whole simplifier struct (not only outside the base struct).›
definition SOWN :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ bool" where
  "SOWN s q ≡ (∀c. scblk s q c ∩ ptr_span q = {}) ∧
              (∀c c'. c ≠ c' ⟶ scblk s q c ∩ scblk s q c' = {}) ∧
              (∀c. scblk s q c ∩ sfp s (bp q) = {}) ∧
              (∀c. cblk s (bp q) c ∩ ptr_span q = {})"

text ‹Simplifier-only footprint, and the whole footprint.›
definition sofp :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ addr set" where
  "sofp s q ≡ (ptr_span q - ptr_span (bp q)) ∪ (⋃c. scblk s q c)"

definition ssfp :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ addr set" where
  "ssfp s q ≡ sfp s (bp q) ∪ sofp s q"

definition simp_rep :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ bool" where
  "simp_rep s q ss ≡
     IS_VALID(MsSimpSolver_C) s q ∧ solver_rep s (bp q) (sb ss) ∧ (∀c. screp s q c ss) ∧
     SOWN s q ∧ heap_w32 s (stu q) = s_tmpunit ss ∧
     simp_scalars (dedicated_heap_MsSimpSolver_C s q) ss ∧
     hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q) ∧
     (coll_hook (hooks (sb ss)) ≠ 0 ⟶ coll_ctx (hooks (sb ss)) = ptr_val q)"

text ‹The release-only state.›
definition SDead :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ bool" where
  "SDead s q ≡ ∃ss. simp_rep s q ss ∧ failed (sb ss)"

lemma SDeadI: "simp_rep s q ss ⟹ failed (sb ss) ⟹ SDead s q"
  by (auto simp: SDead_def)

subsection ‹Basic facts›

lemma simp_rep_valid: "simp_rep s q ss ⟹ IS_VALID(MsSimpSolver_C) s q"
  by (simp add: simp_rep_def)

lemma simp_rep_base: "simp_rep s q ss ⟹ solver_rep s (bp q) (sb ss)"
  by (simp add: simp_rep_def)

lemma simp_rep_screp: "simp_rep s q ss ⟹ screp s q c ss"
  by (simp add: simp_rep_def)

lemma simp_rep_SOWN: "simp_rep s q ss ⟹ SOWN s q"
  by (simp add: simp_rep_def)

lemma simp_rep_tmpunit: "simp_rep s q ss ⟹ heap_w32 s (stu q) = s_tmpunit ss"
  by (simp add: simp_rep_def)

lemma simp_rep_scalars: "simp_rep s q ss ⟹ simp_scalars (dedicated_heap_MsSimpSolver_C s q) ss"
  by (simp add: simp_rep_def)

lemma simp_rep_scalars_heap: "simp_rep s q ss ⟹ simp_scalars (heap_MsSimpSolver_C s q) ss"
  by (simp add: simp_rep_def simp_scalars_heap)

lemma simp_rep_hfields:
  "simp_rep s q ss ⟹ hfields s (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
  by (simp add: simp_rep_def)

lemma simp_rep_ctx: "simp_rep s q ss ⟹ coll_hook (hooks (sb ss)) ≠ 0 ⟹ coll_ctx (hooks (sb ss)) = ptr_val q"
  by (simp add: simp_rep_def)

lemma simp_rep_ivec: "simp_rep s q ss ⟹ irep s (sivp q f) (siget f ss)"
  using simp_rep_screp[of s q ss "SV f"] by simp

lemma simp_rep_occ: "simp_rep s q ss ⟹ orep s (socc q) (s_occ ss)"
  using simp_rep_screp[of s q ss SOcc] by simp

lemma simp_rep_ecl: "simp_rep s q ss ⟹ cref.rep s (secl q) (s_ecl ss)"
  using simp_rep_screp[of s q ss SEcl] by simp

lemma simp_rep_queue: "simp_rep s q ss ⟹ qrep s (sque q) (s_queue ss)"
  using simp_rep_screp[of s q ss SQue] by simp

lemma simp_rep_eheap: "simp_rep s q ss ⟹ heap_rep s (seh q) (s_eheap ss, s_eix ss)"
  using simp_rep_screp[of s q ss SEh] by simp

lemma sfspan_sofp: "sfspan q c ⊆ sofp s q"
  using sfspan_sub[of q c] sfspan_bp_disj[of q c] by (auto simp: sofp_def)

lemma stu_sofp: "ptr_span (stu q) ⊆ sofp s q"
  using stu_span_sub[of q] stu_bp_disj[of q] by (auto simp: sofp_def)

lemma scblk_sofp: "scblk s q c ⊆ sofp s q"
  by (auto simp: sofp_def)

lemma scfp_sofp: "simp_rep s q ss ⟹ scfp s q c ⊆ sofp s q"
  using screp_split[OF simp_rep_screp] sfspan_sofp scblk_sofp by blast

lemma span_ssfp: "ptr_span q ⊆ ssfp s q"
  using span_sfp[of "bp q" s] by (auto simp: ssfp_def sofp_def)

lemma sofp_ssfp: "sofp s q ⊆ ssfp s q" and sfp_ssfp: "sfp s (bp q) ⊆ ssfp s q"
  by (auto simp: ssfp_def)

text ‹The two halves of the footprint are disjoint.›
lemma simp_rep_sofp_sfp: "simp_rep s q ss ⟹ sofp s q ∩ sfp s (bp q) = {}"
  using simp_rep_SOWN[of s q ss]
  unfolding SOWN_def sofp_def sfp_def by blast

lemma simp_rep_typed:
  assumes r: "simp_rep s q ss" and x: "x ∈ ssfp s q"
  shows "fst (heap_typing s x)"
proof -
  have "x ∈ sfp s (bp q) ∨ x ∈ ptr_span q ∨ (∃c. x ∈ scblk s q c)"
    using x by (auto simp: ssfp_def sofp_def)
  then show ?thesis
  proof (elim disjE exE)
    assume "x ∈ sfp s (bp q)" then show ?thesis by (rule solver_rep_typed[OF simp_rep_base[OF r]])
  next
    assume "x ∈ ptr_span q" then show ?thesis using simp_rep_valid[OF r] ptr_valid_typed by blast
  next
    fix c assume "x ∈ scblk s q c"
    then show ?thesis using screp_typed[OF simp_rep_screp[OF r]] by (auto simp: scblk_def)
  qed
qed

lemma simp_rep_stack_disj:
  assumes r: "simp_rep s q ss"
  shows "ssfp s q ∩ stack_free (heap_typing s) = {}"
proof -
  have "ptr_span q ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj[OF simp_rep_valid[OF r]]) simp
  moreover have "sfp s (bp q) ∩ stack_free (heap_typing s) = {}"
    by (rule solver_rep_stack_disj[OF simp_rep_base[OF r]])
  moreover have "scblk s q c ∩ stack_free (heap_typing s) = {}" for c
    using screp_stack[OF simp_rep_screp[OF r], of c] by (auto simp: scblk_def)
  ultimately show ?thesis by (auto simp: ssfp_def sofp_def)
qed

end

section ‹Frames›

context simp_reps
begin

lemma heap_w32_frame: "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ heap_w32 t v = heap_w32 s v"
  by (simp add: lframe_def heaps_agree_def)

lemma hfields_frame: "lframe A s t ⟹ ptr_span h ∩ A = {} ⟹ hfields t h = hfields s h"
  by (simp add: lframe_def heaps_agree_def hfields_def)

lemma ded_simp_frame:
  "lframe A s t ⟹ ptr_span q ∩ A = {} ⟹ dedicated_heap_MsSimpSolver_C t q = dedicated_heap_MsSimpSolver_C s q"
  by (simp add: lframe_def heaps_agree_def)

text ‹The simplifier-only part survives a change ‹lframe A› that avoids it,
  provided the base is represented in ‹t›, the base blocks of ‹t› avoid the
  simplifier-only footprint, and the simplifier scalars are unchanged
  (‹ssded›).  This is the common core of the two frame lemmas below.›
lemma simp_rep_keep:
  assumes r: "simp_rep s q ss" and fr: "lframe A s t" and dA: "A ∩ sofp s q = {}"
    and b: "solver_rep t (bp q) cs'" and bd: "sfp t (bp q) ∩ sofp s q = {}"
    and sd: "ssded q s t"
    and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  shows "simp_rep t q (ss⦇sb := cs'⦈) ∧ sofp t q = sofp s q"
proof -
  have dc: "A ∩ scfp s q c = {}" for c using dA scfp_sofp[OF r, of c] by blast
  note cf = screp_frame[OF simp_rep_screp[OF r] fr dc]
  have scb: "scblk t q c = scblk s q c" for c using cf[of c] by (simp add: scblk_def)
  have so: "sofp t q = sofp s q" by (simp add: sofp_def scb)
  have stu_d: "ptr_span (stu q) ∩ A = {}" using dA stu_sofp[of q s] by blast
  have seh_d: "ptr_span (seh q) ∩ A = {}" using dA sfspan_sofp[of q SEh s] by auto
  have nsub: "¬ ptr_span q ⊆ A"
  proof
    assume "ptr_span q ⊆ A"
    then have "ptr_span (stu q) ⊆ A" using stu_span_sub[of q] by blast
    moreover have "ptr_span (stu q) ≠ {}" using ptr_span_self[of "stu q"] by blast
    ultimately show False using stu_d by blast
  qed
  have v: "IS_VALID(MsSimpSolver_C) t q"
    by (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] nsub simp_rep_valid[OF r]])
  have own_b: "cblk t (bp q) c ∩ ptr_span q = {}" for c
  proof -
    have "cblk t (bp q) c ∩ ptr_span (bp q) = {}" by (rule OWN_cblk_span[OF solver_rep_OWN[OF b]])
    moreover have "cblk t (bp q) c ∩ (ptr_span q - ptr_span (bp q)) = {}"
      using bd cblk_sfp[of t "bp q" c] by (auto simp: sofp_def)
    ultimately show ?thesis by blast
  qed
  have "simp_rep t q (ss⦇sb := cs'⦈)"
    unfolding simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" by (rule v)
    show "solver_rep t (bp q) (sb (ss⦇sb := cs'⦈))" using b by simp
    show "screp t q c (ss⦇sb := cs'⦈)" for c
      using cf[of c] by (cases c) simp_all
    show "SOWN t q"
      unfolding SOWN_def
    proof (intro conjI allI impI)
      show "scblk t q c ∩ ptr_span q = {}" for c
        using simp_rep_SOWN[OF r] by (simp add: SOWN_def scb)
      show "scblk t q c ∩ scblk t q c' = {}" if "c ≠ c'" for c c'
        using simp_rep_SOWN[OF r] that by (simp add: SOWN_def scb)
      show "scblk t q c ∩ sfp t (bp q) = {}" for c
        using bd scblk_sofp[of s q c] by (auto simp: scb)
      show "cblk t (bp q) c ∩ ptr_span q = {}" for c by (rule own_b)
    qed
    show "heap_w32 t (stu q) = s_tmpunit (ss⦇sb := cs'⦈)"
      using simp_rep_tmpunit[OF r] heap_w32_frame[OF fr stu_d] by simp
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) (ss⦇sb := cs'⦈)"
    proof -
      have "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss"
        using simp_rep_scalars[OF r] sd by (simp add: ssded_def)
      then show ?thesis by (simp add: simp_scalars_def)
    qed
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using simp_rep_hfields[OF r] hfields_frame[OF fr seh_d] by simp
    show "coll_hook (hooks (sb (ss⦇sb := cs'⦈))) ≠ 0 ⟶ coll_ctx (hooks (sb (ss⦇sb := cs'⦈))) = ptr_val q"
      using hk by simp
  qed
  then show ?thesis using so by simp
qed

text ‹Frame: a change outside the whole footprint keeps everything.›
theorem simp_rep_frame:
  assumes r: "simp_rep s q ss" and fr: "lframe A s t" and dis: "A ∩ ssfp s q = {}"
  shows "simp_rep t q ss ∧ ssfp t q = ssfp s q"
proof -
  note rb = simp_rep_base[OF r]
  have db: "A ∩ sfp s (bp q) = {}" using dis by (auto simp: ssfp_def)
  note bf = solver_rep_frame[OF rb fr db]
  have dq: "ptr_span q ∩ A = {}" using dis span_ssfp[of q s] by blast
  have k: "simp_rep t q (ss⦇sb := sb ss⦈) ∧ sofp t q = sofp s q"
  proof (rule simp_rep_keep[OF r fr _ conjunct1[OF bf]])
    show "A ∩ sofp s q = {}" using dis by (auto simp: ssfp_def)
    show "sfp t (bp q) ∩ sofp s q = {}" using bf simp_rep_sofp_sfp[OF r] by auto
    show "ssded q s t" by (rule lframe_ssded[OF fr dq])
    show "coll_hook (hooks (sb ss)) ≠ 0 ⟶ coll_ctx (hooks (sb ss)) = ptr_val q"
      using simp_rep_ctx[OF r] by blast
  qed
  then show ?thesis using bf by (simp add: ssfp_def)
qed

lemma simp_rep_frame_sfresh:
  assumes r: "simp_rep s q ss" and fr: "lframe (F ∪ B) s t" and fresh: "sfresh s F B"
  assumes dis: "F ∩ ssfp s q = {}"
  shows "simp_rep t q ss ∧ ssfp t q = ssfp s q ∧ B ∩ ssfp t q = {}"
proof -
  have "(F ∪ B) ∩ ssfp s q = {}"
    by (rule frame_sfresh_disj[OF fresh dis])
       (use simp_rep_typed[OF r] simp_rep_stack_disj[OF r] in auto)
  then show ?thesis using simp_rep_frame[OF r fr] by auto
qed

lemma SDead_frame: "SDead s q ⟹ lframe A s t ⟹ A ∩ ssfp s q = {} ⟹ SDead t q"
  unfolding SDead_def using simp_rep_frame by blast

text ‹R2: a core operation on the base (‹sstep› on ‹bp q›, external region
  ‹X› outside the simplifier-only footprint) keeps the simplifier-only
  part.  The simplifier scalars live in the dedicated heap at ‹q›, whose span
  meets the base footprint, so the frame cannot give them: ‹ssded q s t› is
  a separate premise (see the ‹_ssded› lemmas below).›
theorem simp_rep_core_step:
  assumes r: "simp_rep s q ss" and st: "sstep s (bp q) X t" and b: "solver_rep t (bp q) cs'"
    and dX: "X ∩ sofp s q = {}" and sd: "ssded q s t"
    and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  shows "simp_rep t q (ss⦇sb := cs'⦈) ∧ sofp t q = sofp s q ∧ ssfp t q ⊆ ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ X) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  note dsf = simp_rep_sofp_sfp[OF r]
  have dB: "(sfp s (bp q) ∪ B) ∩ sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use dsf simp_rep_typed[OF r] simp_rep_stack_disj[OF r] sofp_ssfp[of s q] in auto)
  have dA: "(sfp s (bp q) ∪ B ∪ X) ∩ sofp s q = {}" using dB dX by blast
  have bd: "sfp t (bp q) ∩ sofp s q = {}" using sub dB by blast
  note k = simp_rep_keep[OF r fr dA b bd sd hk]
  moreover have "ssfp t q ⊆ ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
    using k by (auto simp: ssfp_def)
  ultimately show ?thesis by simp
qed

end

section ‹The simplifier scalars survive core operations (R2, pilot)›

text ‹Every state update other than a write of
  ‹dedicated_heap_MsSimpSolver_C› gives ‹ssded› by ‹simp add: ssded_def›; the
  allocator primitives (opaque, specified by a frame) give it because the
  blocks they touch avoid the struct.  The lemmas below do this for the
  integer-vector primitives, as ‹Solver_Field_Ops› does for ‹sd_eq›.  WP4
  must give each core function used on ‹bp q› such a lemma (or a fused
  spec), composing these.›

context vec_inst
begin

lemma realloc_ssded:
  assumes rep: "rep s v xs" and pv: "IS_VALID(MsSimpSolver_C) s q" and dj: "ptr_span q ∩ blk s v = {}"
      and post: "realloc_post (vdata s v) n s r t" and r: "r ≠ NULL" and n: "0 < n"
  shows "ssded q s t"
proof -
  let ?p = "vdata s v"
  let ?NB = "{ptr_val r ..+ n * size_of TYPE('e)}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (vcap s v) * size_of TYPE('e)"
    by (rule rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = blk s v" by (simp add: osz blk_def)
  have P: "lframe (blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val r}) s t"
          "∀x ∈ ?NB. x ∈ blk s v ∨ ¬ fst (heap_typing s x)"
    using post r unfolding realloc_post_def Let_def ob by blast+
  have rin: "ptr_val r ∈ ?NB" using n by (auto simp: intvl_def intro!: exI[of _ 0])
  have pin: "?p ≠ NULL ⟹ ptr_val ?p ∈ blk s v" by (rule rep_data_in_blk[OF rep])
  have ty: "⋀x. x ∈ ptr_span q ⟹ fst (heap_typing s x)" using pv ptr_valid_typed by blast
  have "ptr_span q ∩ (blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val r}) = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span q"
      have "x ∉ blk s v" using x dj by blast
      moreover have "x ∉ ?NB" using x ty P(2) ‹x ∉ blk s v› by blast
      moreover have "x ≠ ptr_val r" using rin ‹x ∉ ?NB› by blast
      moreover have "?p ≠ NULL ⟹ x ≠ ptr_val ?p" using pin ‹x ∉ blk s v› by blast
      ultimately have "x ∉ blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val r}" by auto }
    then show ?thesis by blast
  qed
  then show ?thesis by (rule lframe_ssded[OF P(1)])
qed

lemma free_post_ssded:
  assumes fp: "free_post r s t" and dj: "ptr_span q ∩ {ptr_val r ..+ old_size (ghost'state_'' s) r} = {}"
      and rn: "r ≠ NULL ⟹ ptr_val r ∉ ptr_span q"
  shows "ssded q s t"
proof (rule lframe_ssded)
  show "lframe ({ptr_val r ..+ old_size (ghost'state_'' s) r} ∪ (if r = NULL then {} else {ptr_val r})) s t"
    using fp by (simp add: free_post_def Let_def)
  show "ptr_span q ∩ ({ptr_val r ..+ old_size (ghost'state_'' s) r} ∪ (if r = NULL then {} else {ptr_val r})) = {}"
    using dj rn by auto
qed

end

lemma ms_vec_reserve'_ssded:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSimpSolver_C) s q" and dj: "ptr_span q ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ?⦃λr t. ssded q s t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  supply realloc_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ssded_def; fail)?›)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p
    by (rule int.realloc_ssded[OF rep pv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for r t
  proof -
    have "ssded q s t"
      apply (rule int.realloc_ssded[OF rep pv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: ssded_def)
  qed
  done

lemma ms_vec_reserve'_ssded_vcg:
  "int.rep s v xs ⟹ IS_VALID(MsSimpSolver_C) s q ⟹ ptr_span q ∩ int.blk s v = {} ⟹
   (⋀r t. ssded q s t ⟹ Q r t) ⟹ ms_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_ssded]) auto

lemma ms_vec_push'_ssded:
  assumes rep: "int.rep s v xs" and pv: "IS_VALID(MsSimpSolver_C) s q" and dj: "ptr_span q ∩ int.blk s v = {}"
  shows "ms_vec_push' v x ∙ s ?⦃λr t. ssded q s t⦄"
  unfolding ms_vec_push'_def
  supply ms_vec_reserve'_ssded_vcg[OF rep pv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ssded_def)?›)
  done

lemma ms_vec_clear'_ssded:
  assumes rep: "int.rep s v xs" and dj: "ptr_span q ∩ int.blk s v = {}"
  shows "ms_vec_clear' v d ∙ s ?⦃λr t. ssded q s t⦄"
  unfolding ms_vec_clear'_def fold_ints_L
  supply free_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ssded_def; fail)?›)
  subgoal by (rule int.rep_free_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p for t
    using int.free_post_ssded[OF p(3)] int.blk_free_hyps[OF rep dj] by (simp add: ssded_def)
  done

lemma ms_vec_pop'_ssded: "ms_vec_pop' v out ∙ s ?⦃λr t. ssded q s t⦄"
  unfolding ms_vec_pop'_def by runs_to_vcg (simp_all add: ssded_def)

lemma ms_vec_shrink'_ssded: "ms_vec_shrink' v n ∙ s ?⦃λr t. ssded q s t⦄"
  unfolding ms_vec_shrink'_def by runs_to_vcg (simp_all add: ssded_def)

text ‹For the base vectors the disjointness premise comes from ‹simp_rep›.›
lemma (in simp_reps) simp_rep_base_ivec_dj:
  "simp_rep s q ss ⟹ ptr_span q ∩ int.blk s (ivp (bp q) f) = {}"
  using int_blk_cblk[OF solver_rep_ivec_rep[OF simp_rep_base, THEN conjunct1]]
        simp_rep_SOWN[of s q ss] by (fastforce simp: SOWN_def)

lemma (in simp_reps) simp_rep_simp_ivec_dj:
  "simp_rep s q ss ⟹ ptr_span q ∩ int.blk s (sivp q f) = {}"
proof -
  assume r: "simp_rep s q ss"
  have "int.blk s (sivp q f) ⊆ scblk s q (SV f)"
    using int.rep_disj[OF irep_rep[OF simp_rep_ivec[OF r]]] sfspan_sub[of q "SV f"]
    by (auto simp: scblk_def int.fp_def)
  then show ?thesis using simp_rep_SOWN[OF r] by (auto simp: SOWN_def)
qed

section ‹Writes through the simplifier struct (R3)›

text ‹A value of the struct that keeps every addressable field.›
definition saddr_eq :: "MsSimpSolver_C ⇒ MsSimpSolver_C ⇒ bool" where
  "saddr_eq x y ≡ base_C x = base_C y ∧ frozen_C x = frozen_C y ∧ eliminated_C x = eliminated_C y ∧
     touched_C x = touched_C y ∧ n_occ_C x = n_occ_C y ∧ dirty_occ_C x = dirty_occ_C y ∧
     occurs_C x = occurs_C y ∧ elimclauses_C x = elimclauses_C y ∧ subsumption_C x = subsumption_C y ∧
     elim_heap_C x = elim_heap_C y ∧ bwdsub_tmpunit_C x = bwdsub_tmpunit_C y"

lemma upd_triv_w32: "heap_w32 u p = v ⟹ heap_w32_update (λh. h(p := v)) u = u"
  by (cases u) auto

lemma ded_simp_reads[simp]:
  "heap_MsSolver_C (dedicated_heap_MsSimpSolver_C_update f s) = heap_MsSolver_C s"
  "heap_MsHeap_C (dedicated_heap_MsSimpSolver_C_update f s) = heap_MsHeap_C s"
  "heap_MsRefQueue_C (dedicated_heap_MsSimpSolver_C_update f s) = heap_MsRefQueue_C s"
  "heap_MsOccurrenceVec_C (dedicated_heap_MsSimpSolver_C_update f s) = heap_MsOccurrenceVec_C s"
  by (simp_all add: fun_eq_iff heap_MsSolver_C_def heap_MsHeap_C_def heap_MsRefQueue_C_def
                    heap_MsOccurrenceVec_C_def heap_MsArena_C_def heap_MsWatchListVec_C_def)

lemma ded_solver_reads[simp]:
  "heap_MsHeap_C (dedicated_heap_MsSolver_C_update f s) = heap_MsHeap_C s"
  "heap_MsRefQueue_C (dedicated_heap_MsSolver_C_update f s) = heap_MsRefQueue_C s"
  "heap_MsOccurrenceVec_C (dedicated_heap_MsSolver_C_update f s) = heap_MsOccurrenceVec_C s"
  by (simp_all add: fun_eq_iff heap_MsHeap_C_def heap_MsRefQueue_C_def heap_MsOccurrenceVec_C_def)

lemma simp_heap_reads[simp]:
  "frozen_C (heap_MsSimpSolver_C s q) = heap_MsIntVec_C s (sivp q SFrozen)"
  "eliminated_C (heap_MsSimpSolver_C s q) = heap_MsIntVec_C s (sivp q SElim)"
  "touched_C (heap_MsSimpSolver_C s q) = heap_MsIntVec_C s (sivp q STouched)"
  "n_occ_C (heap_MsSimpSolver_C s q) = heap_MsIntVec_C s (sivp q SNocc)"
  "dirty_occ_C (heap_MsSimpSolver_C s q) = heap_MsIntVec_C s (sivp q SDirty)"
  "occurs_C (heap_MsSimpSolver_C s q) = heap_MsOccurrenceVec_C s (socc q)"
  "elimclauses_C (heap_MsSimpSolver_C s q) = heap_MsCRefVec_C s (secl q)"
  "subsumption_C (heap_MsSimpSolver_C s q) = heap_MsRefQueue_C s (sque q)"
  "elim_heap_C (heap_MsSimpSolver_C s q) = heap_MsHeap_C s (seh q)"
  "bwdsub_tmpunit_C (heap_MsSimpSolver_C s q) = heap_w32 s (stu q)"
  by (simp_all add: heap_MsSimpSolver_C_def)

text ‹A write of simplifier scalars only changes the dedicated heap.›
lemma heap_MsSimpSolver_C_map_keep:
  assumes "saddr_eq x (heap_MsSimpSolver_C s q)"
  shows "heap_MsSimpSolver_C_map q (λ_. x) s =
         dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old x)) s"
  using assms unfolding heap_MsSimpSolver_C_map_def saddr_eq_def
  by (simp add: simp_heap_base upd_triv upd_triv_w32 heap_MsSolver_C.write_same heap_MsHeap_C.write_same
                heap_MsRefQueue_C.write_same heap_MsOccurrenceVec_C.write_same)

text ‹R3: a write of base scalars through the simplifier struct
  (‹solver->base.f = v›, e.g. ‹remove_satisfied›, ‹collect_hook›,
  ‹collect_context› in ‹ms_simp_init'›) is the corresponding write of the base
  struct, after a dedicated update of the simplifier struct.  (Writes of a
  field of an addressable base field, such as ‹base.arena.extra_clause_field›,
  are not covered: ‹addr_eq› fails for them.)›
lemma simp_map_base_scalar:
  assumes ae: "addr_eq (g (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
  shows "heap_MsSimpSolver_C_map q (λ_. base_C_update g (heap_MsSimpSolver_C s q)) s =
         heap_MsSolver_C_map (bp q) (λ_. g (heap_MsSolver_C s (bp q)))
           (dedicated_heap_MsSimpSolver_C_update
              (upd_fun q (λold. merge_addressable_fields old (base_C_update g (heap_MsSimpSolver_C s q)))) s)"
proof -
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update
               (upd_fun q (λold. merge_addressable_fields old (base_C_update g (heap_MsSimpSolver_C s q)))) s"
  have ae0: "addr_eq (g (heap_MsSolver_C s (bp q))) (heap_MsSolver_C ?s0 (bp q))" using ae by simp
  note k = heap_MsSolver_C_map_keep[OF ae0]
  show ?thesis
    unfolding heap_MsSimpSolver_C_map_def
    by (simp add: simp_heap_base k upd_triv upd_triv_w32 heap_MsHeap_C.write_same
                  heap_MsRefQueue_C.write_same heap_MsOccurrenceVec_C.write_same)
qed

lemma lframe_ded_simp0:
  "lframe {ptr_val q} s (dedicated_heap_MsSimpSolver_C_update (upd_fun q g) s)"
  unfolding lframe_def heaps_agree_def
  using ptr_span_self[of q] by (auto simp: upd_fun_def)

text ‹A dedicated update of the simplifier struct keeps the base.›
lemma solver_rep_ded_simp:
  assumes rep: "solver_rep s (bp q) cs" and t: "t = dedicated_heap_MsSimpSolver_C_update (upd_fun q g) s"
  shows "solver_rep t (bp q) cs ∧ sfp t (bp q) = sfp s (bp q) ∧ (∀c. cblk t (bp q) c = cblk s (bp q) c)"
proof -
  have fr: "lframe {ptr_val q} s t" unfolding t by (rule lframe_ded_simp0)
  have dis: "{ptr_val q} ∩ cfp s (bp q) c = {}" for c
    using ptr_val_notin_fspan[of "bp q" c] OWN_cblk_span[OF solver_rep_OWN[OF rep], of c]
          ptr_span_self[of "bp q"] bp_val[of q] by (auto simp: cfp_split)
  note cf = crep_frame[OF solver_rep_crep[OF rep] fr dis]
  have cb: "cblk t (bp q) c = cblk s (bp q) c" for c using cf by (simp add: cblk_def)
  have "solver_rep t (bp q) cs"
    unfolding solver_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSolver_C) t (bp q)" using solver_rep_valid[OF rep] by (simp add: t)
    show "crep t (bp q) c cs" for c using cf by simp
    show "OWN t (bp q)" using solver_rep_OWN[OF rep] by (simp add: OWN_def cb)
    show "scalars_rep t (bp q) cs" using solver_rep_scalars[OF rep] by (simp add: scalars_rep_def t)
    show "nv cs = length (ass cs)" by (rule solver_rep_nv[OF rep])
    show "unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t (ivp (bp q) ITrail))) = tcap cs"
      using solver_rep_tcap[OF rep] by (simp add: t)
    show "hfields t (shp (bp q)) = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) (bp q))"
      using solver_rep_hfields[OF rep] by (simp add: t hfields_def)
  qed
  then show ?thesis by (simp add: sfp_def cb)
qed

context simp_reps
begin

lemma simp_rep_qval_sofp: "simp_rep s q ss ⟹ ptr_val q ∉ sofp s q"
proof
  assume r: "simp_rep s q ss" and x: "ptr_val q ∈ sofp s q"
  have pb: "ptr_val q ∈ ptr_span (bp q)" using ptr_span_self[of "bp q"] bp_val[of q] by simp
  have pq: "ptr_val q ∈ ptr_span q" by (rule ptr_span_self)
  have "scblk s q c ∩ ptr_span q = {}" for c using simp_rep_SOWN[OF r] by (simp add: SOWN_def)
  then show False using x pb pq by (auto simp: sofp_def)
qed

text ‹A dedicated update of the simplifier struct with new scalars.›
lemma simp_rep_ded_upd:
  assumes r: "simp_rep s q ss" and t: "t = dedicated_heap_MsSimpSolver_C_update (upd_fun q g) s"
    and sc: "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss'"
    and b: "sb ss' = sb ss" and oth: "⋀c u. screp u q c ss' = screp u q c ss"
    and tu: "s_tmpunit ss' = s_tmpunit ss"
  shows "simp_rep t q ss' ∧ ssfp t q = ssfp s q"
proof -
  have fr: "lframe {ptr_val q} s t" unfolding t by (rule lframe_ded_simp0)
  note bs = solver_rep_ded_simp[OF simp_rep_base[OF r] t]
  have dc: "{ptr_val q} ∩ scfp s q c = {}" for c
    using simp_rep_qval_sofp[OF r] scfp_sofp[OF r, of c] by blast
  note cf = screp_frame[OF simp_rep_screp[OF r] fr dc]
  have scb: "scblk t q c = scblk s q c" for c using cf[of c] by (simp add: scblk_def)
  have so: "sofp t q = sofp s q" by (simp add: sofp_def scb)
  have "simp_rep t q ss'"
    unfolding simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" using simp_rep_valid[OF r] by (simp add: t)
    show "solver_rep t (bp q) (sb ss')" using bs b by simp
    show "screp t q c ss'" for c using cf[of c] oth by simp
    show "SOWN t q" using simp_rep_SOWN[OF r] bs by (simp add: SOWN_def scb)
    show "heap_w32 t (stu q) = s_tmpunit ss'" using simp_rep_tmpunit[OF r] tu by (simp add: t)
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ss'" by (rule sc)
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using simp_rep_hfields[OF r] by (simp add: t hfields_def)
    show "coll_hook (hooks (sb ss')) ≠ 0 ⟶ coll_ctx (hooks (sb ss')) = ptr_val q"
      using simp_rep_ctx[OF r] b by simp
  qed
  then show ?thesis using bs so by (simp add: ssfp_def)
qed

text ‹A write of simplifier scalars (‹solver->n_touched = v›, ...).›
theorem simp_rep_scalar_write:
  assumes r: "simp_rep s q ss" and ae: "saddr_eq x (heap_MsSimpSolver_C s q)"
    and sc: "simp_scalars x ss'"
    and b: "sb ss' = sb ss" and oth: "⋀c u. screp u q c ss' = screp u q c ss"
    and tu: "s_tmpunit ss' = s_tmpunit ss"
  shows "simp_rep (heap_MsSimpSolver_C_map q (λ_. x) s) q ss' ∧
         ssfp (heap_MsSimpSolver_C_map q (λ_. x) s) q = ssfp s q"
proof -
  note eq = heap_MsSimpSolver_C_map_keep[OF ae]
  have rd: "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. x) s) q = x"
    by (rule heap_MsSimpSolver_C.read_write_same)
  have sc': "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. x) s) q) ss'"
    using sc rd simp_scalars_heap[of "heap_MsSimpSolver_C_map q (λ_. x) s" q ss'] by simp
  show ?thesis
    unfolding eq by (rule simp_rep_ded_upd[OF r refl sc'[unfolded eq] b oth tu])
qed

text ‹R3: a write of base scalars through the simplifier struct.›
theorem simp_rep_base_scalar_write:
  assumes r: "simp_rep s q ss"
    and ae: "addr_eq (g (heap_MsSolver_C s (bp q))) (heap_MsSolver_C s (bp q))"
    and sc: "scalars_fields (g (heap_MsSolver_C s (bp q))) (heap_MsReal_C s (spe (bp q))) cs'"
    and oth: "⋀c u. crep u (bp q) c cs' = crep u (bp q) c (sb ss)"
    and nv: "nv cs' = length (ass cs')" and tc: "tcap cs' = tcap (sb ss)"
    and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  shows "simp_rep (heap_MsSimpSolver_C_map q (λ_. base_C_update g (heap_MsSimpSolver_C s q)) s) q
                  (ss⦇sb := cs'⦈) ∧
         ssfp (heap_MsSimpSolver_C_map q (λ_. base_C_update g (heap_MsSimpSolver_C s q)) s) q = ssfp s q"
proof -
  let ?X = "base_C_update g (heap_MsSimpSolver_C s q)"
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old ?X)) s"
  let ?x = "g (heap_MsSolver_C s (bp q))"
  let ?t = "heap_MsSolver_C_map (bp q) (λ_. ?x) ?s0"
  have eq: "heap_MsSimpSolver_C_map q (λ_. ?X) s = ?t" by (rule simp_map_base_scalar[of g s q, OF ae])
  have ae0: "addr_eq ?x (heap_MsSolver_C ?s0 (bp q))" using ae by simp
  note k = heap_MsSolver_C_map_keep[OF ae0]
  have dd: "dedicated_heap_MsSimpSolver_C ?t q = dedicated_heap_MsSimpSolver_C ?s0 q"
    unfolding k by simp
  have sc0: "simp_scalars (dedicated_heap_MsSimpSolver_C ?s0 q) ss"
  proof -
    have "heap_MsSimpSolver_C ?t q = ?X"
      using heap_MsSimpSolver_C.read_write_same[of q "λ_. ?X" s] eq by simp
    then have "simp_scalars (dedicated_heap_MsSimpSolver_C ?t q) ss = simp_scalars ?X ss"
      using simp_scalars_heap[of ?t q ss] by simp
    also have "… = simp_scalars (heap_MsSimpSolver_C s q) ss" by (simp add: simp_scalars_def)
    finally show ?thesis using simp_rep_scalars_heap[OF r] dd by simp
  qed
  have r0: "simp_rep ?s0 q ss ∧ ssfp ?s0 q = ssfp s q"
    by (rule simp_rep_ded_upd[OF r refl sc0 refl _ refl]) simp
  have b0: "solver_rep ?s0 (bp q) (sb ss)" using simp_rep_base r0 by blast
  have sc': "scalars_fields ?x (heap_MsReal_C ?s0 (spe (bp q))) cs'" using sc by simp
  note bw = solver_rep_scalar_write[OF b0 ae0 sc' oth nv tc]
  have fr: "lframe {ptr_val q} ?s0 ?t"
    unfolding k by (rule lframe_ded_solver0[of "bp q" ?s0, unfolded bp_val])
  have dA: "{ptr_val q} ∩ sofp ?s0 q = {}" using simp_rep_qval_sofp r0 by blast
  have bd: "sfp ?t (bp q) ∩ sofp ?s0 q = {}" using bw simp_rep_sofp_sfp r0 by auto
  have sd: "ssded q ?s0 ?t" by (rule ssdedI[OF dd])
  note kp = simp_rep_keep[OF conjunct1[OF r0] fr dA conjunct1[OF bw] bd sd hk]
  have "ssfp ?t q = ssfp ?s0 q" using kp bw by (simp add: ssfp_def)
  then show ?thesis using kp r0 eq by simp
qed

end

end
