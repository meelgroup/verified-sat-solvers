(* SIMP_PLAN WP4 class (c), SGC part 3: the simplifier's relocation
   ms_simp_reloc_all with simplification on (occurrence lists, subsumption
   queue including zombies -- finding K2 --, bwdsub_tmpunit) and the general
   ms_simp_garbage_collect. *)
theory SGC3
  imports SGC2 Simp_Wf
begin

section ‹Frames over a footprint function›

definition fstep :: "(lifted_globals ⇒ addr set) ⇒ lifted_globals ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "fstep F s X t ≡ ∃B. sfresh s (F s) B ∧ lframe (F s ∪ B ∪ X) s t ∧ F t ⊆ F s ∪ B"

lemma fstep_refl[simp]: "fstep F s X s"
  unfolding fstep_def by (rule exI[of _ "{}"]) (simp add: sfresh_def)

lemma fstep_mono: "fstep F s X t ⟹ X ⊆ Y ⟹ fstep F s Y t"
  unfolding fstep_def by (blast intro: lframe_mono)

lemma fstepI:
  assumes "lframe A s t" "A ⊆ F s ∪ B ∪ X" "sfresh s (F s) B" "F t ⊆ F s ∪ B"
  shows "fstep F s X t"
  unfolding fstep_def using assms by (blast intro: lframe_mono)

lemma fstep_trans:
  assumes 1: "fstep F s {} t" and 2: "fstep F t Y u"
  shows "fstep F s Y u"
proof -
  obtain B1 where b1: "sfresh s (F s) B1" "lframe (F s ∪ B1) s t" "F t ⊆ F s ∪ B1"
    using 1 by (auto simp: fstep_def)
  obtain B2 where b2: "sfresh t (F t) B2" "lframe (F t ∪ B2 ∪ Y) t u" "F u ⊆ F t ∪ B2"
    using 2 by (auto simp: fstep_def)
  have fr: "lframe (F s ∪ (B1 ∪ B2) ∪ Y) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (F s) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ F s ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ F s ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ F t" using False b1(3) by blast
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
  show ?thesis unfolding fstep_def using fr sf b2(3) b1(3) by blast
qed

text ‹A step of the simplifier together with a target arena.›
definition sgstep :: "MsSimpSolver_C ptr ⇒ MsArena_C ptr ⇒ lifted_globals ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "sgstep q a s X t ≡ fstep (λu. sr.ssfp u q ∪ arena_fp u a) s X t ∧ GC.tkeep a s t"

lemma sgstep_refl[simp]: "sgstep q a s X s"
  by (simp add: sgstep_def)

lemma sgstep_trans: "sgstep q a s {} t ⟹ sgstep q a t Y u ⟹ sgstep q a s Y u"
  unfolding sgstep_def using fstep_trans GC.tkeep_trans by blast

section ‹The simplifier-level relocation state›

text ‹The simplifier is represented; its base is in the relocation state
  ‹gstX› (source ‹S0›, relocated set ‹R›, renaming ‹ρ›, target ‹T›); the
  target lies outside the whole simplifier footprint.›
definition sgstX :: "MsSimpSolver_C ptr ⇒ MsArena_C ptr ⇒ arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒
                    arena_abs ⇒ sst ⇒ lifted_globals ⇒ bool" where
  "sgstX q tgt S0 R ρ T ss t ≡ sr.simp_rep t q ss ∧ gstX (bp q) tgt S0 R ρ T (sb ss) t ∧
     arena_fp t tgt ∩ sr.ssfp t q = {} ∧ sdisj q t"

lemma ssded_w32_iff[simp]: "ssded q s (heap_w32_update f u) = ssded q s u"
  by (simp add: ssded_def)

lemma sdisj_w32[simp]: "sdisj q (heap_w32_update f u) = sdisj q u"
  by (simp add: sdisj_def)

lemma tkeep_w32[simp]: "GC.tkeep a s (heap_w32_update f u) = GC.tkeep a s u"
  by (simp add: GC.tkeep_def)

section ‹One relocation of a reference cell outside the base›

text ‹The cell ‹ref› lies outside the base footprint and the target (an
  occurrence-list entry, the queue's stack cell, ‹bwdsub_tmpunit›).  The
  result is described before the write of the cell (state ‹u0›): the base
  arena is marked and the target extended, the simplifier-only part and the
  cell are framed (region ‹A›).›
lemma sreloc_step:
  assumes G: "sgstX q tgt S0 R ρ T ss t" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "heap_w32 t ref ∈ arefs S0" and vr: "IS_VALID(32 word) t ref"
    and dr: "ptr_span ref ∩ (sfp t (bp q) ∪ arena_fp t tgt) = {}"
  shows "ms_arena_reloc' (sar (bp q)) ref tgt ∙ t ⦃λr u. ∃A u0. lframe A t u0 ∧ A ∩ (sr.sofp t q ∪ ptr_span ref) = {} ∧
     sgstep q tgt t {} u0 ∧
     ((r = Result 0 ∧ u = u0 ∧ sgstX q tgt S0 R ρ T ss u0) ∨
      (r = Result 1 ∧ (∃ρ' T'. u = heap_w32_update (λh. h(ref := ρ' (heap_w32 t ref))) u0 ∧
         sgstX q tgt S0 (insert (heap_w32 t ref) R) ρ' T'
           (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert (heap_w32 t ref) R) ρ' (ptr_val tgt)⦈⦈) u0 ∧
         (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  let ?v = "heap_w32 t ref" and ?own = "ptr_val tgt" and ?c = "sb ss" and ?p = "bp q"
  have r: "sr.simp_rep t q ss" and sd: "sdisj q t" and dts: "arena_fp t tgt ∩ sr.ssfp t q = {}"
    using G by (simp_all add: sgstX_def)
  have g: "solver_rep t ?p ?c" "ar ?c = gc_mark S0 R ρ ?own" "arena_rep t tgt T" "relinvX S0 R ρ T"
    "arena_fp t tgt ∩ sfp t ?p = {}" "a_xfield T = a_xfield S0"
    using G by (simp_all add: sgstX_def gstX_def)
  have wfc: "arena_wfx (ar ?c)" using g(2) wf0 by simp
  have wft: "arena_wf T" using g(4) by (simp add: relinvX_def)
  have dr': "ptr_span ref ∩ (arena_fp t (sar ?p) ∪ arena_fp t tgt) = {}"
    using dr solver_arena_fp_sfp[of t ?p] by blast
  have M: "s_reloced (aslot (ar ?c) ?v) ⟷ ?v ∈ R"
    "?v ∈ R ⟹ s_reloc (aslot (ar ?c) ?v) = ρ ?v ∧ s_owner (aslot (ar ?c) ?v) = ?own"
    "s_cl (aslot (ar ?c) ?v) = aclause S0 ?v"
    using gc_mark_reloced_x[OF wf0 v nr0] g(2) by simp_all
  have dsf: "sr.sofp t q ∩ sfp t ?p = {}" by (rule sr.simp_rep_sofp_sfp[OF r])
  have tyo: "∀x∈sr.sofp t q. fst (heap_typing t x)" using sr.simp_rep_typed[OF r] sr.sofp_ssfp[of t q] by blast
  have sto: "sr.sofp t q ∩ stack_free (heap_typing t) = {}" using sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of t q] by blast
  have tyr: "∀x∈ptr_span ref. fst (heap_typing t x)" using vr ptr_valid_typed by blast
  have str: "ptr_span ref ∩ stack_free (heap_typing t) = {}" by (rule ptr_valid_stack_free_disj[OF vr]) simp
  have dto: "arena_fp t tgt ∩ sr.sofp t q = {}" using dts sr.sofp_ssfp[of t q] by blast
  have hk: "coll_hook (hooks ?c) ≠ 0 ⟶ coll_ctx (hooks ?c) = ptr_val q" using sr.simp_rep_ctx[OF r] by blast
  note SX = ms_arena_reloc'_solver_x[OF g(1) wfc g(3) wft g(5) vr dr']
  note SK = ms_arena_reloc'_sk[OF sskeep_refl[OF sd], of "sar ?p" ref tgt]
  note KT = reloc_tk_solver_x[OF g(1) wfc g(3) wft g(5) vr dr']
  have same: "ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert ?v R) ρ ?own⦈⦈ = ss" if "?v ∈ R"
    using that g(2) by (simp add: insert_absorb)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF SK runs_to_partial_runs_to_fuse[OF KT SX]]])
    subgoal premises P for res u
    proof -
      have sku: "sskeep q t u" and tku: "GC.tkeep tgt t u" using P by simp_all
      note P1 = P[THEN conjunct2, THEN conjunct2]
      show ?thesis
      proof (cases "?v ∈ arefs (ar ?c)")
        case False
        then have "res = Result 0 ∧ u = t" using P1 by simp
        then show ?thesis using G by (intro exI[of _ "{}"] exI[of _ t]) simp
      next
        case vin: True
        show ?thesis
        proof (cases "?v ∈ R")
          case True
          have ow: "s_owner (aslot (ar ?c) ?v) = ?own ∧ s_reloc (aslot (ar ?c) ?v) ∈ arefs T"
            using M(2)[OF True] g(4) True by (auto simp: relinvX_def)
          have e: "res = Result 1 ∧ u = heap_w32_update (λh. h(ref := ρ ?v)) t"
            using P1 vin M(1,2) True ow by simp
          show ?thesis
            apply (intro exI[of _ "{}"] exI[of _ t])
            apply (simp only: e simp_thms Result_eq_Result sgstep_refl lframe_refl)
            apply (intro conjI disjI2 exI[of _ ρ] exI[of _ T])
            using G same[OF True] True by (simp_all add: insert_absorb)
        next
          case nR: False
          let ?n = "of_nat (length (a_slots T)) :: 32 word"
          let ?T' = "reloc_tgt T (aclause S0 ?v)"
          have nrl: "¬ s_reloced (aslot (ar ?c) ?v)" using M(1) nR by simp
          consider (ok) u0 B where "res = Result 1" "Arena.alloc_ok T (c_lits (aclause S0 ?v)) (c_learnt (aclause S0 ?v))"
              "u = heap_w32_update (λh. h(ref := ?n)) u0"
              "solver_rep u0 ?p (?c⦇ar := reloc_src (ar ?c) ?v ?n ?own⦈)" "arena_rep u0 tgt ?T'"
              "sfp u0 ?p ⊆ sfp t ?p" "arena_fp u0 tgt ∩ sfp u0 ?p = {}"
              "lframe (alloc.blk t (sar ?p) ∪ arena_fp t tgt ∪ B) t u0" "sfresh t (arena_fp t tgt) B"
              "arena_fp u0 tgt ⊆ arena_fp t tgt ∪ B"
            | (fail) B where "res = Result 0" "solver_rep u ?p ?c" "sfp u ?p = sfp t ?p" "arena_rep u tgt T"
              "arena_fp u tgt = arena_fp t tgt" "lframe B t u" "sfresh t {} B"
            using P1 vin nrl M(3) by auto
          then show ?thesis
          proof cases
            case fail
            have dB: "({} ∪ B) ∩ (sr.sofp t q ∪ ptr_span ref) = {}"
              by (rule frame_sfresh_disj[OF fail(7)]) (use tyo sto tyr str in auto)
            have k: "sr.simp_rep u q (ss⦇sb := ?c⦈) ∧ sr.sofp u q = sr.sofp t q"
              by (rule sr.simp_rep_keep[OF r fail(6) _ fail(2) _ sskeep_ssded[OF sku] hk]) (use dB dsf fail(3) in auto)
            have ssu: "sr.ssfp u q = sr.ssfp t q" using k fail(3) by (simp add: sr.ssfp_def)
            have st: "sgstep q tgt t {} u"
              unfolding sgstep_def
              by (rule conjI[OF fstepI[OF fail(6), of _ B] tku]) (use fail(5) ssu sfresh_mono[OF fail(7)] in auto)
            have "sgstX q tgt S0 R ρ T ss u"
              using k fail g dts ssu sskeep_sdisj[OF sku] by (simp add: sgstX_def gstX_def)
            then show ?thesis using fail(1,6) dB st by (intro exI[of _ B] exI[of _ u]) simp
          next
            case ok
            let ?A = "alloc.blk t (sar ?p) ∪ arena_fp t tgt ∪ B"
            have abl: "alloc.blk t (sar ?p) ⊆ sfp t ?p"
              using solver_arena_fp_sfp[of t ?p] by (auto simp: arena_fp_def alloc.fp_def)
            have dB: "(arena_fp t tgt ∪ B) ∩ (sr.sofp t q ∪ ptr_span ref) = {}"
              by (rule frame_sfresh_disj[OF ok(9)]) (use tyo sto tyr str dto dr in auto)
            have dA: "?A ∩ (sr.sofp t q ∪ ptr_span ref) = {}" using dB abl dsf dr by blast
            have src: "reloc_src (ar ?c) ?v ?n ?own = gc_mark S0 (insert ?v R) (ρ(?v := ?n)) ?own"
              unfolding g(2) by (rule gc_mark_step_x[OF wf0 v nR])
            have ri: "relinvX S0 (insert ?v R) (ρ(?v := ?n)) ?T'" by (rule relinvX_step[OF g(4) nR ok(2)])
            have sd0: "ssded q t u0" using sskeep_ssded[OF sku] ok(3) by simp
            have k: "sr.simp_rep u0 q (ss⦇sb := ?c⦇ar := reloc_src (ar ?c) ?v ?n ?own⦈⦈) ∧ sr.sofp u0 q = sr.sofp t q"
              by (rule sr.simp_rep_keep[OF r ok(8) _ ok(4) _ sd0]) (use dA dsf ok(6) hk in auto)
            have ssu: "sr.ssfp u0 q ⊆ sr.ssfp t q" using k ok(6) by (auto simp: sr.ssfp_def)
            have dts0: "arena_fp u0 tgt ∩ sr.ssfp u0 q = {}"
              using ok(7,10) k dB dto by (auto simp: sr.ssfp_def)
            have st: "sgstep q tgt t {} u0"
              unfolding sgstep_def
              by (rule conjI[OF fstepI[OF ok(8), of _ B]]) (use abl sr.sfp_ssfp[of t q] ok(10) ssu sfresh_mono[OF ok(9)] tku ok(3) in auto)
            have "sgstX q tgt S0 (insert ?v R) (ρ(?v := ?n)) ?T'
                    (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert ?v R) (ρ(?v := ?n)) ?own⦈⦈) u0"
              using k ok(4,5,7) ri dts0 g(6) src sskeep_sdisj[OF sku] ok(3) by (simp add: sgstX_def gstX_def)
            moreover have "∀x∈R. (ρ(?v := ?n)) x = ρ x" using nR by auto
            ultimately show ?thesis using ok(1,3,8) dA st
              by (intro exI[of _ ?A] exI[of _ u0] conjI disjI2 exI[of _ "ρ(?v := ?n)"] exI[of _ ?T']) simp_all
          qed
        qed
      qed
    qed
    done
qed

section ‹Occurrence lists›

lemma occ_refs_read: "refs_C (heap_MsOccurrence_C s p) = heap_MsCRefVec_C s (PTR(MsCRefVec_C) &(p→[''refs_C'']))"
  by (simp add: heap_MsOccurrence_C_def)

section ‹Simplifier-only steps and failure in the relocation state›

lemma sgstX_simp_step:
  assumes G: "sgstX q tgt S0 R ρ T ss u0" and st: "simp_step q u0 u" and r: "sr.simp_rep u q ss'"
    and b: "sb ss' = sb ss" and sd: "sdisj q u"
  shows "sgstX q tgt S0 R ρ T ss' u ∧ sgstep q tgt u0 {} u"
proof -
  have g: "solver_rep u0 (bp q) (sb ss)" "ar (sb ss) = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep u0 tgt T" "relinvX S0 R ρ T"
    "arena_fp u0 tgt ∩ sfp u0 (bp q) = {}" "a_xfield T = a_xfield S0" "arena_fp u0 tgt ∩ sr.ssfp u0 q = {}"
    using G by (simp_all add: sgstX_def gstX_def)
  obtain B where B: "sfresh u0 (sr.ssfp u0 q) B" "lframe (sr.ssfp u0 q ∪ B) u0 u" "sr.ssfp u q ⊆ sr.ssfp u0 q ∪ B"
    using st by (auto simp: simp_step_def)
  have D: "(sr.ssfp u0 q ∪ B) ∩ arena_fp u0 tgt = {}"
    by (rule frame_sfresh_disj[OF B(1)]) (use g(7) arena_rep_typed[OF g(3)] arena_rep_stack_disj[OF g(3)] in auto)
  have a: "arena_rep u tgt T ∧ arena_fp u tgt = arena_fp u0 tgt" by (rule arena_rep_frame[OF g(3) B(2) D])
  have du: "arena_fp u tgt ∩ sr.ssfp u q = {}" using a B(3) D by blast
  have "sgstX q tgt S0 R ρ T ss' u"
    using r a g du sd sr.simp_rep_base[OF r] b sr.sfp_ssfp[of u q] unfolding sgstX_def gstX_def by auto
  moreover have "sgstep q tgt u0 {} u"
    unfolding sgstep_def
  proof
    show "fstep (λu. sr.ssfp u q ∪ arena_fp u tgt) u0 {} u"
      by (rule fstepI[OF B(2), of _ B]) (use sfresh_mono[OF B(1)] B(3) a in auto)
    show "GC.tkeep tgt u0 u" by (rule GC.lframe_tkeep[OF B(2)]) (use D arena_span_sub[of tgt u0] in blast)
  qed
  ultimately show ?thesis by blast
qed

text ‹The failure outcome of the simplifier relocation.›
definition sgdead :: "MsSimpSolver_C ptr ⇒ MsArena_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sgdead q tgt s u ≡ sr.SDead u q ∧ (∃T. arena_rep u tgt T) ∧ arena_fp u tgt ∩ sr.ssfp u q = {} ∧
     sgstep q tgt s {} u ∧ sdisj q u"

lemma sg_fail:
  assumes G: "sgstX q tgt S0 R ρ T ss u" and st: "sgstep q tgt s {} u"
  shows "solver_fail' (bp q) ∙ u ⦃λr v. r = Result 0 ∧ sgdead q tgt s v ∧ lframe (ptr_span (bp q)) u v ∧
     sr.ssfp v q = sr.ssfp u q ∧ arena_fp v tgt = arena_fp u tgt⦄"
proof -
  have r: "sr.simp_rep u q ss" and sd: "sdisj q u" and a: "arena_rep u tgt T" and d: "arena_fp u tgt ∩ sr.ssfp u q = {}"
    using G by (simp_all add: sgstX_def gstX_def)
  note F = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sd]] solver_fail'_simp[OF r]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], elim conjE)
    fix res v assume k: "sskeep q u v" and o: "res = Result 0" "sr.simp_rep v q (sfail ss)" "sr.ssfp v q = sr.ssfp u q"
      "sr.SDead v q" "lframe (ptr_span (bp q)) u v"
    have dp: "ptr_span (bp q) ∩ arena_fp u tgt = {}" using d bp_span_sub[of q] sr.span_ssfp[of q u] by blast
    note A = arena_rep_frame[OF a o(5) dp]
    have st2: "sgstep q tgt u {} v"
      unfolding sgstep_def
    proof
      show "fstep (λu. sr.ssfp u q ∪ arena_fp u tgt) u {} v"
        by (rule fstepI[OF o(5), of _ "{}"]) (use bp_span_sub[of q] sr.span_ssfp[of q u] o(3) A in ‹auto simp: sfresh_def›)
      show "GC.tkeep tgt u v" by (rule GC.lframe_tkeep[OF o(5)]) (use dp arena_span_sub[of tgt u] in blast)
    qed
    show "res = Result 0 ∧ sgdead q tgt s v ∧ lframe (ptr_span (bp q)) u v ∧
     sr.ssfp v q = sr.ssfp u q ∧ arena_fp v tgt = arena_fp u tgt"
      unfolding sgdead_def using o A d sskeep_sdisj[OF k] sgstep_trans[OF st st2] by auto
  qed
qed

lemma sg_fail_vcg:
  "sgstX q tgt S0 R ρ T ss u ⟹ sgstep q tgt s {} u ⟹ (⋀v. sgdead q tgt s v ⟹ lframe (ptr_span (bp q)) u v ⟹ Q (Result 0) v) ⟹
   solver_fail' (bp q) ∙ u ⦃Q⦄"
  by (rule runs_to_weaken[OF sg_fail]) auto

section ‹Occurrence lists, pure›

definition occ_ren :: "(32 word ⇒ 32 word) ⇒ (32 word list × bool) list ⇒ (32 word list × bool) list" where
  "occ_ren ρ OC = map (λ(rs, d). (map ρ rs, d)) OC"

definition occ_part :: "(32 word ⇒ 32 word) ⇒ (32 word list × bool) list ⇒ nat ⇒ nat ⇒ (32 word list × bool) list" where
  "occ_part ρ OC i j = map (λk. if k < i then (map ρ (fst (OC ! k)), snd (OC ! k))
       else if k = i then (map ρ (take j (fst (OC ! k))) @ drop j (fst (OC ! k)), snd (OC ! k)) else OC ! k) [0..<length OC]"

definition occ_seen :: "(32 word list × bool) list ⇒ nat ⇒ nat ⇒ 32 word set" where
  "occ_seen OC i j = (⋃k∈{k. k < i ∧ k < length OC}. set (fst (OC ! k))) ∪
     (if i < length OC then set (take j (fst (OC ! i))) else {})"

definition occ_all :: "(32 word list × bool) list ⇒ 32 word set" where
  "occ_all OC = (⋃k∈{k. k < length OC}. set (fst (OC ! k)))"

lemma occ_part_len[simp]: "length (occ_part ρ OC i j) = length OC"
  by (simp add: occ_part_def)

lemma occ_part_nth: "k < length OC ⟹ occ_part ρ OC i j ! k = (if k < i then (map ρ (fst (OC ! k)), snd (OC ! k))
       else if k = i then (map ρ (take j (fst (OC ! k))) @ drop j (fst (OC ! k)), snd (OC ! k)) else OC ! k)"
  by (simp add: occ_part_def)

lemma occ_part_cell:
  assumes "i < length OC" "j < length (fst (OC ! i))"
  shows "j < length (fst (occ_part ρ OC i j ! i))" "fst (occ_part ρ OC i j ! i) ! j = fst (OC ! i) ! j"
    "snd (occ_part ρ OC i j ! i) = snd (OC ! i)"
  using assms by (simp_all add: occ_part_nth nth_append min_def)

lemma occ_part_step:
  assumes i: "i < length OC" and j: "j < length (fst (OC ! i))" and ag: "∀x∈occ_seen OC i j. ρ' x = ρ x"
  shows "(occ_part ρ OC i j)[i := ((fst (occ_part ρ OC i j ! i))[j := ρ' (fst (OC ! i) ! j)], snd (occ_part ρ OC i j ! i))] =
         occ_part ρ' OC i (Suc j)"
proof (rule nth_equalityI)
  fix k assume k: "k < length ((occ_part ρ OC i j)[i := ((fst (occ_part ρ OC i j ! i))[j := ρ' (fst (OC ! i) ! j)], snd (occ_part ρ OC i j ! i))])"
  then have k': "k < length OC" by simp
  show "(occ_part ρ OC i j)[i := ((fst (occ_part ρ OC i j ! i))[j := ρ' (fst (OC ! i) ! j)], snd (occ_part ρ OC i j ! i))] ! k =
        occ_part ρ' OC i (Suc j) ! k"
  proof (cases "k = i")
    case True
    have sj: "set (take j (fst (OC ! i))) ⊆ occ_seen OC i j" using i by (auto simp: occ_seen_def)
    have m: "map ρ (take j (fst (OC ! i))) = map ρ' (take j (fst (OC ! i)))" using ag sj by (auto intro!: map_cong)
    have tk: "take (Suc j) (fst (OC ! i)) = take j (fst (OC ! i)) @ [fst (OC ! i) ! j]" using j by (simp add: take_Suc_conv_app_nth)
    have dr: "drop j (fst (OC ! i)) = fst (OC ! i) ! j # drop (Suc j) (fst (OC ! i))" using j by (simp add: Cons_nth_drop_Suc)
    show ?thesis using True i j m tk dr by (simp add: occ_part_nth list_update_append min_def)
  next
    case False
    have sk: "k < i ⟹ set (fst (OC ! k)) ⊆ occ_seen OC i j" using k' by (auto simp: occ_seen_def)
    have "k < i ⟹ map ρ (fst (OC ! k)) = map ρ' (fst (OC ! k))" using ag sk by (auto intro!: map_cong)
    then show ?thesis using False k' by (simp add: occ_part_nth)
  qed
qed simp

lemma occ_part_next: "i < length OC ⟹ occ_part ρ OC i (length (fst (OC ! i))) = occ_part ρ OC (Suc i) 0"
  by (rule nth_equalityI) (auto simp: occ_part_nth less_Suc_eq)

lemma occ_part_0: "occ_part ρ OC 0 0 = OC"
  by (rule nth_equalityI) (auto simp: occ_part_nth)

lemma occ_part_end: "occ_part ρ OC (length OC) 0 = occ_ren ρ OC"
  by (rule nth_equalityI) (auto simp: occ_part_nth occ_ren_def case_prod_beta)

lemma occ_part_agree:
  assumes "∀x∈occ_seen OC i j. ρ' x = ρ x"
  shows "occ_part ρ' OC i j = occ_part ρ OC i j"
proof (rule nth_equalityI)
  fix k assume "k < length (occ_part ρ' OC i j)"
  then have k: "k < length OC" by simp
  have a: "k < i ⟹ map ρ' (fst (OC ! k)) = map ρ (fst (OC ! k))"
    using assms k by (auto simp: occ_seen_def intro!: map_cong)
  have b: "k = i ⟹ map ρ' (take j (fst (OC ! k))) = map ρ (take j (fst (OC ! k)))"
    using assms k by (auto simp: occ_seen_def intro!: map_cong)
  show "occ_part ρ' OC i j ! k = occ_part ρ OC i j ! k" using a b k by (simp add: occ_part_nth)
qed simp

lemma occ_seen_step:
  "i < length OC ⟹ j < length (fst (OC ! i)) ⟹ occ_seen OC i (Suc j) = insert (fst (OC ! i) ! j) (occ_seen OC i j)"
  by (auto simp: occ_seen_def take_Suc_conv_app_nth)

lemma occ_seen_next: "i < length OC ⟹ occ_seen OC (Suc i) 0 = occ_seen OC i (length (fst (OC ! i)))"
  by (auto simp: occ_seen_def less_Suc_eq)

lemma occ_seen_0[simp]: "occ_seen OC 0 j = (if 0 < length OC then set (take j (fst (OC ! 0))) else {})"
  by (simp add: occ_seen_def)

lemma occ_seen_end: "occ_seen OC (length OC) 0 = occ_all OC"
  by (simp add: occ_seen_def occ_all_def)

lemma occ_seen_all: "occ_seen OC i j ⊆ occ_all OC"
  by (auto simp: occ_seen_def occ_all_def dest: in_set_takeD)

lemma occ_all_cell: "i < length OC ⟹ j < length (fst (OC ! i)) ⟹ fst (OC ! i) ! j ∈ occ_all OC"
  by (auto simp: occ_all_def)

section ‹Relocating one occurrence-list entry›

lemma occ_fp_sofp: "sr.simp_rep s q ss ⟹ occ_fp s (socc q) ⊆ sr.sofp s q"
  using sr.scfp_sofp[of s q ss SOcc] by simp

lemma oref_occ_fp: "occ_rep s w OC ⟹ k < length OC ⟹ ptr_span (oref s w k) ⊆ occ_fp s w"
  using oref_span_blk[of k s w] occ_rep_cap[of s w OC] occ_fp_occv[of s w] by (auto simp: occv.fp_def)

text ‹Frame of the occurrence structure (vector and entry structs) under a
  change avoiding the simplifier-only footprint.›
lemma occ_struct_frame:
  assumes r: "sr.simp_rep s q ss" and fr: "lframe A s t" and d: "A ∩ sr.sofp s q = {}"
  shows "odata t (socc q) = odata s (socc q)"
    "k < length (s_occ ss) ⟹ heap_MsCRefVec_C t (oref s (socc q) k) = heap_MsCRefVec_C s (oref s (socc q) k)"
proof -
  note o = sr_simp_rep_occ[OF r]
  have "ptr_span (socc q) ∩ A = {}" using occ_fp_span[of "socc q" s] occ_fp_sofp[OF r] d by blast
  then show "odata t (socc q) = odata s (socc q)" using heap_MsOccurrenceVec_C_lframe[OF fr] by simp
  assume k: "k < length (s_occ ss)"
  have "ptr_span (oref s (socc q) k) ∩ A = {}" using oref_occ_fp[OF o k] occ_fp_sofp[OF r] d by blast
  then show "heap_MsCRefVec_C t (oref s (socc q) k) = heap_MsCRefVec_C s (oref s (socc q) k)"
    by (rule heap_MsCRefVec_C_lframe'[OF fr])
qed

lemma occ_reloc_cell:
  assumes G: "sgstX q tgt S0 R ρ T ss u" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and i: "i < length (s_occ ss)" and j: "j < length (fst (s_occ ss ! i))"
    and v: "fst (s_occ ss ! i) ! j ∈ arefs S0" and st0: "sgstep q tgt s0 {} u"
  defines "x ≡ fst (s_occ ss ! i) ! j"
  shows "ms_arena_reloc' (sar (bp q)) (MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u (socc q) i)) +⇩p int j) tgt ∙ u
    ⦃λr u'. ((r = Result 0 ∧ sgstX q tgt S0 R ρ T ss u') ∨
      (r = Result 1 ∧ (∃ρ' T'. sgstX q tgt S0 (insert x R) ρ' T'
         (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈,
             s_occ := (s_occ ss)[i := ((fst (s_occ ss ! i))[j := ρ' x], snd (s_occ ss ! i))]⦈) u' ∧
         (∀y∈R. ρ' y = ρ y)))) ∧ sgstep q tgt s0 {} u' ∧
      odata u' (socc q) = odata u (socc q) ∧
      (∀k<length (s_occ ss). heap_MsCRefVec_C u' (oref u (socc q) k) = heap_MsCRefVec_C u (oref u (socc q) k))⦄"
proof -
  let ?w = "socc q" let ?OC = "s_occ ss"
  let ?ref = "MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u ?w i)) +⇩p int j"
  have r: "sr.simp_rep u q ss" and dts: "arena_fp u tgt ∩ sr.ssfp u q = {}"
    using G by (simp_all add: sgstX_def)
  note o = sr_simp_rep_occ[OF r]
  note CW0 = occ_rep_cell_write[OF o i j, of x]
  have vr: "IS_VALID(32 word) u ?ref" using CW0 by simp
  have rsp: "ptr_span ?ref ⊆ sr.sofp u q" using CW0 occ_fp_sofp[OF r] by blast
  have hv: "heap_w32 u ?ref = x" using occ_rep_refs_val[OF o i j] by (simp add: x_def)
  have dr: "ptr_span ?ref ∩ (sfp u (bp q) ∪ arena_fp u tgt) = {}"
    using rsp sr.simp_rep_sofp_sfp[OF r] dts sr.sofp_ssfp[of u q] by blast
  note ST = sreloc_step[OF G wf0 nr0 _ vr dr, unfolded hv]
  show ?thesis
    apply (rule runs_to_weaken[OF ST])
    subgoal using v by (simp add: x_def)
    subgoal premises P for res u'
    proof -
      obtain A u0 where a: "lframe A u u0" "A ∩ (sr.sofp u q ∪ ptr_span ?ref) = {}" "sgstep q tgt u {} u0"
        and c: "(res = Result 0 ∧ u' = u0 ∧ sgstX q tgt S0 R ρ T ss u0) ∨
           (res = Result 1 ∧ (∃ρ' T'. u' = heap_w32_update (λh. h(?ref := ρ' x)) u0 ∧
             sgstX q tgt S0 (insert x R) ρ' T' (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈⦈) u0 ∧
             (∀y∈R. ρ' y = ρ y)))"
        using P by blast
      have dA: "A ∩ sr.sofp u q = {}" using a(2) by blast
      note OF = occ_struct_frame[OF r a(1) dA]
      have st1: "sgstep q tgt s0 {} u0" by (rule sgstep_trans[OF st0 a(3)])
      from c show ?thesis
      proof (elim disjE conjE exE)
        assume "res = Result 0" "u' = u0" "sgstX q tgt S0 R ρ T ss u0"
        then show ?thesis using st1 OF by simp
      next
        fix ρ' T'
        assume e: "res = Result 1" and u': "u' = heap_w32_update (λh. h(?ref := ρ' x)) u0"
          and G0: "sgstX q tgt S0 (insert x R) ρ' T' (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈⦈) u0"
          and ag: "∀y∈R. ρ' y = ρ y"
        let ?ss0 = "ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈⦈"
        have r0: "sr.simp_rep u0 q ?ss0" and sd0: "sdisj q u0" using G0 by (simp_all add: sgstX_def)
        note o0 = sr_simp_rep_occ[OF r0]
        have i0: "i < length (s_occ ?ss0)" and j0: "j < length (fst (s_occ ?ss0 ! i))" using i j by simp_all
        have pe: "MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (oref u0 ?w i)) +⇩p int j = ?ref"
          using OF i by simp
        note CW = occ_rep_cell_write[OF o0 i0 j0, of "ρ' x", unfolded pe]
        note CWu = CW[folded u']
        have c: "occ_rep u' ?w ((s_occ ?ss0)[i := ((fst (s_occ ?ss0 ! i))[j := ρ' x], snd (s_occ ?ss0 ! i))])"
          "occ_fp u' ?w ⊆ occ_fp u0 ?w" "lframe (ptr_span ?ref) u0 u'" "ptr_span ?ref ⊆ occ_fp u0 ?w"
          "heap_MsOccurrenceVec_C u' ?w = heap_MsOccurrenceVec_C u0 ?w" "heap_MsCRefVec_C u' = heap_MsCRefVec_C u0"
          using CWu by blast+
        have rw: "sr.simp_rep u' q (?ss0⦇s_occ := (s_occ ?ss0)[i := ((fst (s_occ ?ss0 ! i))[j := ρ' x], snd (s_occ ?ss0 ! i))]⦈) ∧
                  simp_step q u0 u'"
          by (rule simp_rep_occ_step[OF r0 c(3) c(4) c(1) c(2)]) (simp add: u')
        have sd': "sdisj q u'" using sd0 u' by simp
        have e2: "?ss0⦇s_occ := (s_occ ?ss0)[i := ((fst (s_occ ?ss0 ! i))[j := ρ' x], snd (s_occ ?ss0 ! i))]⦈ =
                  ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈,
                     s_occ := ?OC[i := ((fst (?OC ! i))[j := ρ' x], snd (?OC ! i))]⦈" by simp
        note K = sgstX_simp_step[OF G0 conjunct2[OF rw] conjunct1[OF rw] _ sd']
        show ?thesis using K e2 e ag sgstep_trans[OF st1 conjunct2[OF K]] c(5,6) OF by auto
      qed
    qed
    done
qed

section ‹The occurrence loops›

definition sost :: "sst ⇒ arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ 64 word ⇒ (32 word list × bool) list ⇒ sst" where
  "sost ss S0 R ρ own OC' = ss⦇sb := (sb ss)⦇ar := gc_mark S0 R ρ own⦈, s_occ := OC'⦈"

lemma occ_part_lens: "k < length OC ⟹ length (fst (occ_part ρ OC i j ! k)) = length (fst (OC ! k))"
  by (simp add: occ_part_nth)

lemma unat_inc_lt: "(j::64 word) < n ⟹ unat (j + 1) = Suc (unat j)"
  by (rule unat_suc_64[OF iffD1[OF word_less_nat_alt] order_refl])

lemma oref_uint: "PTR(MsCRefVec_C) &((odata v w +⇩p uint i)→[''refs_C'']) = oref v w (unat i)"
  unfolding uint_nat by simp

lemma occ_loop:
  assumes G: "sgstX q tgt S0 R0 ρ0 T0 ss s" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and oa: "occ_all (s_occ ss) ⊆ arefs S0" and oc: "occurs = odata s (socc q)" and st0: "sgstep q tgt s0 {} s"
  shows "whileLoop (λi s. i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s q)))
      (λi. do {
            guard (λsa. IS_VALID(MsOccurrence_C) sa (occurs +⇩p uint i));
            refs ← gets (λsa. MsCRefVec_C.data_C (refs_C (heap_MsOccurrence_C sa (occurs +⇩p uint i))));
            j ← whileLoop (λj sa. j < MsCRefVec_C.size_C (refs_C (heap_MsOccurrence_C sa (occurs +⇩p uint i))))
                  (λj. do {
                        guard (λs. IS_VALID(32 word) s (refs +⇩p uint j));
                        rb ← liftE (ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (refs +⇩p uint j) tgt);
                        when (rb = 0) (liftE (solver_fail' (bp q)) >>= throw);
                        liftE (do { guard (λsa. IS_VALID(MsOccurrence_C) sa (occurs +⇩p uint i)); return (j + 1) })
                      })
                 0;
            liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s q); return (i + 1) })
          })
     0 ∙ s ⦃λr t. (∀v. r = Result v ⟶ (∃R ρ T. sgstX q tgt S0 R ρ T (sost ss S0 R ρ (ptr_val tgt) (occ_ren ρ (s_occ ss))) t ∧
              R = R0 ∪ occ_all (s_occ ss) ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} t)) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 t)⦄"
proof -
  let ?OC = "s_occ ss" and ?own = "ptr_val tgt" and ?w = "socc q"
  define OI where "OI = (λ(i::64 word) v. ∃R ρ T. sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) 0)) v ∧
      R0 ⊆ R ∧ (∀x∈R0. ρ x = ρ0 x) ∧ occ_seen ?OC (unat i) 0 ⊆ R ∧ R ⊆ R0 ∪ occ_all ?OC ∧ sgstep q tgt s0 {} v ∧
      unat i ≤ length ?OC ∧ odata v ?w = occurs)"
  have ar0: "ar (sb ss) = gc_mark S0 R0 ρ0 ?own" using G by (simp add: sgstX_def gstX_def)
  have I0: "OI 0 s"
  proof -
    have e: "sost ss S0 R0 ρ0 ?own (occ_part ρ0 ?OC 0 0) = ss" by (simp add: sost_def occ_part_0 ar0[symmetric])
    show ?thesis unfolding OI_def using G st0 oc e by (intro exI[of _ R0] exI[of _ ρ0] exI[of _ T0]) (auto simp: occ_seen_def)
  qed
  have occ_ok: "occ_rep v ?w (occ_part ρ ?OC i' j')" if "sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC i' j')) v"
    for v R ρ T i' j'
    using sr_simp_rep_occ[of v q "sost ss S0 R ρ ?own (occ_part ρ ?OC i' j')"] that by (simp add: sgstX_def sost_def)
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where I="λr v. (∀i. r = Result i ⟶ OI i v) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)"
         and R="measure (λ(i, v). length ?OC - unat i)"])
    fix i v
    assume B: "(∀i'. Result i = Result i' ⟶ OI i' v) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)"
      and C: "i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C v q))"
    obtain R ρ T where o: "sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) 0)) v"
      "R0 ⊆ R" "∀x∈R0. ρ x = ρ0 x" "occ_seen ?OC (unat i) 0 ⊆ R" "R ⊆ R0 ∪ occ_all ?OC" "sgstep q tgt s0 {} v"
      "unat i ≤ length ?OC" "odata v ?w = occurs"
      using B unfolding OI_def by blast
    note ov = occ_ok[OF o(1)]
    have il: "unat i < length ?OC" using C occ_rep_len[OF ov] o(8) by (simp add: word_less_nat_alt)
    have cv: "IS_VALID(MsOccurrence_C) v (occurs +⇩p uint i)"
      using occ_cell_valid[OF ov, of "unat i"] occ_rep_cap[OF ov] il o(8) unfolding uint_nat by simp
    let ?li = "length (fst (?OC ! unat i))"
    define refs where "refs = MsCRefVec_C.data_C (heap_MsCRefVec_C v (oref v ?w (unat i)))"
    have rd: "MsCRefVec_C.data_C (refs_C (heap_MsOccurrence_C v (occurs +⇩p uint i))) = refs"
      unfolding refs_def occ_refs_read o(8)[symmetric] oref_uint ..
    define II where "II = (λ(j::64 word) u. ∃R ρ T. sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) (unat j))) u ∧
      R0 ⊆ R ∧ (∀x∈R0. ρ x = ρ0 x) ∧ occ_seen ?OC (unat i) (unat j) ⊆ R ∧ R ⊆ R0 ∪ occ_all ?OC ∧ sgstep q tgt s0 {} u ∧
      unat j ≤ ?li ∧ odata u ?w = occurs ∧ MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u ?w (unat i))) = refs)"
    have J0: "II 0 v" unfolding II_def using o refs_def by auto
    have szj: "unat (MsCRefVec_C.size_C (refs_C (heap_MsOccurrence_C u (occurs +⇩p uint i)))) = ?li"
      if "sgstX q tgt S0 R' ρ' T' (sost ss S0 R' ρ' ?own (occ_part ρ' ?OC (unat i) j')) u" "odata u ?w = occurs" for u R' ρ' T' j'
    proof -
      note ou = occ_ok[OF that(1)]
      show ?thesis using occ_rep_refs_size[OF ou, of "unat i"] il occ_part_lens[OF il]
        unfolding occ_refs_read that(2)[symmetric] oref_uint by simp
    qed
    show "do {
            guard (λsa. IS_VALID(MsOccurrence_C) sa (occurs +⇩p uint i));
            refs ← gets (λsa. MsCRefVec_C.data_C (refs_C (heap_MsOccurrence_C sa (occurs +⇩p uint i))));
            j ← whileLoop (λj sa. j < MsCRefVec_C.size_C (refs_C (heap_MsOccurrence_C sa (occurs +⇩p uint i))))
                  (λj. do {
                        guard (λs. IS_VALID(32 word) s (refs +⇩p uint j));
                        rb ← liftE (ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (refs +⇩p uint j) tgt);
                        when (rb = 0) (liftE (solver_fail' (bp q)) >>= throw);
                        liftE (do { guard (λsa. IS_VALID(MsOccurrence_C) sa (occurs +⇩p uint i)); return (j + 1) })
                      })
                 0;
            liftE (do { guard (λs. IS_VALID(MsSimpSolver_C) s q); return (i + 1) })
          } ∙ v ⦃λr t. ((∀i. r = Result i ⟶ OI i t) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 t)) ∧
                 (∀b. r = Result b ⟶ ((b, t), i, v) ∈ measure (λ(i, v). length ?OC - unat i))⦄"
      apply runs_to_vcg
      subgoal by (rule cv)
      apply (simp only: rd)
      apply (rule runs_to_whileLoop_exn'[where I="λr u. (∀j. r = Result j ⟶ II j u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 u)"
             and R="measure (λ(j, u). ?li - unat j)"])
      subgoal premises JB for j u
      proof -
        obtain R ρ T where p: "sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) (unat j))) u"
          "R0 ⊆ R" "∀x∈R0. ρ x = ρ0 x" "occ_seen ?OC (unat i) (unat j) ⊆ R" "R ⊆ R0 ∪ occ_all ?OC" "sgstep q tgt s0 {} u"
          "unat j ≤ ?li" "odata u ?w = occurs" "MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u ?w (unat i))) = refs"
          using JB(1) unfolding II_def by blast
        let ?ss = "sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) (unat j))"
        have jl: "unat j < ?li" using JB(2) szj[OF p(1) p(8)] by (simp add: word_less_nat_alt)
        let ?x = "fst (?OC ! unat i) ! unat j"
        have il': "unat i < length (s_occ ?ss)" using il by (simp add: sost_def)
        have jl': "unat j < length (fst (s_occ ?ss ! unat i))" using occ_part_cell(1)[OF il jl] by (simp add: sost_def)
        have xe: "fst (s_occ ?ss ! unat i) ! unat j = ?x" using occ_part_cell(2)[OF il jl] by (simp add: sost_def)
        have xa: "?x ∈ occ_all ?OC" by (rule occ_all_cell[OF il jl])
        have va: "fst (s_occ ?ss ! unat i) ! unat j ∈ arefs S0" using xe xa oa by auto
        have pe: "MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u ?w (unat i))) +⇩p int (unat j) = refs +⇩p uint j"
          using p(9) unfolding uint_nat by simp
        note RC = occ_reloc_cell[OF p(1) wf0 nr0 il' jl' va p(6), unfolded pe xe]
        have j1: "unat (j + 1) = Suc (unat j)" by (rule unat_inc_lt[OF JB(2)])
        have M: "?li - unat (j + 1) < ?li - unat j" using j1 jl by simp
        have il2: "unat i < length (occ_part ρ ?OC (unat i) (unat j))" using il by simp
        note CW = occ_rep_cell_write[OF occ_ok[OF p(1)] il2 occ_part_cell(1)[OF il jl, where ρ=ρ], of 0]
        have vr: "IS_VALID(32 word) u (refs +⇩p uint j)" using CW pe by simp
        have ag': "∀y∈occ_seen ?OC (unat i) (unat j). ρ' y = ρ y" if "∀y∈R. ρ' y = ρ y" for ρ'
          using that p(4) by blast
        have II1: "II (j + 1) t ∧ IS_VALID(MsOccurrence_C) t (occurs +⇩p uint i)"
          if G1: "sgstX q tgt S0 (insert ?x R) ρ' T' (?ss⦇sb := (sb ?ss)⦇ar := gc_mark S0 (insert ?x R) ρ' ?own⦈,
                     s_occ := (s_occ ?ss)[unat i := ((fst (s_occ ?ss ! unat i))[unat j := ρ' ?x], snd (s_occ ?ss ! unat i))]⦈) t"
            and ag: "∀y∈R. ρ' y = ρ y" and st: "sgstep q tgt s0 {} t" and od: "odata t ?w = odata u ?w"
            and hm: "∀k<length (s_occ ?ss). heap_MsCRefVec_C t (oref u ?w k) = heap_MsCRefVec_C u (oref u ?w k)" for t ρ' T'
        proof -
          have e: "?ss⦇sb := (sb ?ss)⦇ar := gc_mark S0 (insert ?x R) ρ' ?own⦈,
                     s_occ := (s_occ ?ss)[unat i := ((fst (s_occ ?ss ! unat i))[unat j := ρ' ?x], snd (s_occ ?ss ! unat i))]⦈ =
                   sost ss S0 (insert ?x R) ρ' ?own (occ_part ρ' ?OC (unat i) (unat (j + 1)))"
            unfolding j1 by (simp add: sost_def occ_part_step[OF il jl ag'[OF ag]])
          note G1' = G1[unfolded e]
          have od': "odata t ?w = occurs" using od p(8) by simp
          have ot: "oref t ?w (unat i) = oref u ?w (unat i)" using od by simp
          have L: "length (s_occ ?ss) = length ?OC" by (simp add: sost_def)
          have h1: "heap_MsCRefVec_C t (oref u ?w (unat i)) = heap_MsCRefVec_C u (oref u ?w (unat i))"
            using hm L il by auto
          have dd: "MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref t ?w (unat i))) = refs"
            using p(9) unfolding ot h1 .
          have sq: "occ_seen ?OC (unat i) (unat (j + 1)) ⊆ insert ?x R" using occ_seen_step[OF il jl] p(4) j1 by auto
          have ii: "II (j + 1) t" unfolding II_def
            using G1' p(2,3,5) ag xa sq st od' dd j1 jl by (intro exI[of _ "insert ?x R"] exI[of _ ρ'] exI[of _ T']) auto
          have "IS_VALID(MsOccurrence_C) t (occurs +⇩p uint i)"
            using occ_cell_valid[OF occ_ok[OF G1'], of "unat i"] occ_rep_cap[OF occ_ok[OF G1']] il od' unfolding uint_nat by simp
          then show ?thesis using ii by blast
        qed
        show ?thesis
          apply runs_to_vcg
          subgoal by (rule vr)
          apply (rule runs_to_weaken[OF RC[folded base_arena_ptr]])
          subgoal premises Q for res t
          proof -
            have st: "sgstep q tgt s0 {} t" and od: "odata t ?w = odata u ?w"
              and hm: "∀k<length (s_occ ?ss). heap_MsCRefVec_C t (oref u ?w k) = heap_MsCRefVec_C u (oref u ?w k)"
              using Q by blast+
            from Q[THEN conjunct1] show ?thesis
            proof (elim disjE conjE exE)
              assume e: "res = Result 0" and G1: "sgstX q tgt S0 R ρ T ?ss t"
              show ?thesis unfolding e
                apply simp
                apply runs_to_vcg
                apply (rule sg_fail_vcg[OF G1 st])
                apply simp
                done
            next
              fix ρ' T' assume e: "res = Result 1" and G1: "sgstX q tgt S0 (insert ?x R) ρ' T' (?ss⦇sb := (sb ?ss)⦇ar := gc_mark S0 (insert ?x R) ρ' ?own⦈,
                     s_occ := (s_occ ?ss)[unat i := ((fst (s_occ ?ss ! unat i))[unat j := ρ' ?x], snd (s_occ ?ss ! unat i))]⦈) t"
                and ag: "∀y∈R. ρ' y = ρ y"
              note N = II1[OF G1 ag st od hm]
              show ?thesis unfolding e
                apply simp
                apply runs_to_vcg
                using N M by simp_all
            qed
          qed
          done
      qed
      subgoal premises E for j u
      proof -
        obtain R ρ T where p: "sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) (unat j))) u"
          "R0 ⊆ R" "∀x∈R0. ρ x = ρ0 x" "occ_seen ?OC (unat i) (unat j) ⊆ R" "R ⊆ R0 ∪ occ_all ?OC" "sgstep q tgt s0 {} u"
          "unat j ≤ ?li" "odata u ?w = occurs" "MsCRefVec_C.data_C (heap_MsCRefVec_C u (oref u ?w (unat i))) = refs"
          using E(1) unfolding II_def by blast
        have je: "unat j = ?li" using E(2) szj[OF p(1) p(8)] p(7) by (simp add: word_less_nat_alt)
        have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_inc_lt[OF C])
        have oi: "OI (i + 1) u"
          unfolding OI_def i1 using p je occ_part_next[OF il, of ρ] occ_seen_next[OF il] il
          by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) auto
        have vq: "IS_VALID(MsSimpSolver_C) u q" using p(1) sr.simp_rep_valid by (auto simp: sgstX_def)
        have M: "length ?OC - unat (i + 1) < length ?OC - unat i" using i1 il by simp
        show ?thesis
          apply (rule conjI)
           apply (intro allI impI)
           apply (simp only: Result_eq_Result)
           apply hypsubst
           apply runs_to_vcg
          using vq oi M by simp_all
      qed
      subgoal by simp
      subgoal by simp
      subgoal using J0 by simp
      done
  next
    fix i v
    assume B: "(∀i'. Result i = Result i' ⟶ OI i' v) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)"
      and C: "¬ i < MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C v q))"
    obtain R ρ T where o: "sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_part ρ ?OC (unat i) 0)) v"
      "R0 ⊆ R" "∀x∈R0. ρ x = ρ0 x" "occ_seen ?OC (unat i) 0 ⊆ R" "R ⊆ R0 ∪ occ_all ?OC" "sgstep q tgt s0 {} v"
      "unat i ≤ length ?OC" "odata v ?w = occurs"
      using B unfolding OI_def by blast
    note ov = occ_ok[OF o(1)]
    have ie: "unat i = length ?OC" using C occ_rep_len[OF ov] o(7,8) by (simp add: word_less_nat_alt)
    have "∃R ρ T. sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_ren ρ ?OC)) v ∧
              R = R0 ∪ occ_all ?OC ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} v"
      using o occ_part_end[of ρ ?OC] occ_seen_end[of ?OC] unfolding ie by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) auto
    then show "(∀v'. Result i = Result v' ⟶ (∃R ρ T. sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_ren ρ ?OC)) v ∧
              R = R0 ∪ occ_all ?OC ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} v)) ∧
            (∀e. Result i = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)" by simp
  next
    fix e v
    assume "(∀i. Exn e = Result i ⟶ OI i v) ∧ (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ sgdead q tgt s0 v)"
    then show "(∀v'. Exn e = Result v' ⟶ (∃R ρ T. sgstX q tgt S0 R ρ T (sost ss S0 R ρ ?own (occ_ren ρ ?OC)) v ∧
              R = R0 ∪ occ_all ?OC ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} v)) ∧
            (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ sgdead q tgt s0 v)" by simp
  qed (use I0 in simp_all)
qed

section ‹The subsumption queue (finding K2: every entry, zombies included)›

lemma fstep_absorb:
  assumes "fstep F s X t" "sfresh s (F s) X"
  shows "fstep F s {} t"
proof -
  obtain B where b: "sfresh s (F s) B" "lframe (F s ∪ B ∪ X) s t" "F t ⊆ F s ∪ B" using assms(1) by (auto simp: fstep_def)
  have "sfresh s (F s) (B ∪ X)" using b(1) assms(2) by (auto simp: sfresh_def)
  then show ?thesis unfolding fstep_def using b(2,3) by (intro exI[of _ "B ∪ X"]) (auto elim: lframe_mono)
qed

lemma sgstX_frame:
  assumes G: "sgstX q tgt S0 R ρ T ss v" and fr: "lframe A v w" and d: "A ∩ (sr.ssfp v q ∪ arena_fp v tgt) = {}"
    and sd: "sdisj q w"
  shows "sgstX q tgt S0 R ρ T ss w ∧ sr.ssfp w q = sr.ssfp v q ∧ arena_fp w tgt = arena_fp v tgt"
proof -
  have r: "sr.simp_rep v q ss" and a: "arena_rep v tgt T" using G by (simp_all add: sgstX_def gstX_def)
  note R = sr.simp_rep_frame[OF r fr] and A = arena_rep_frame[OF a fr]
  have "sr.simp_rep w q ss ∧ sr.ssfp w q = sr.ssfp v q" by (rule R) (use d in blast)
  moreover have "arena_rep w tgt T ∧ arena_fp w tgt = arena_fp v tgt" by (rule A) (use d in blast)
  ultimately show ?thesis using G sd sr.simp_rep_base[of w q ss] sr.sfp_ssfp[of w q]
    unfolding sgstX_def gstX_def by auto
qed

text ‹Bytes stack-free after a step are fresh before it.›
lemma sgstep_fresh_stack:
  assumes st: "sgstep q a s {} v" and X: "X ⊆ stack_free (heap_typing v)"
  shows "sfresh s (sr.ssfp s q ∪ arena_fp s a) X"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q ∪ arena_fp s a) B" "lframe (sr.ssfp s q ∪ arena_fp s a ∪ B ∪ {}) s v"
    using st by (auto simp: sgstep_def fstep_def)
  show ?thesis
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ X"
    show "x ∈ sr.ssfp s q ∪ arena_fp s a ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sr.ssfp s q ∪ arena_fp s a ∪ B")
      case True then show ?thesis using b(1) by (auto simp: sfresh_def)
    next
      case False
      then have "heap_typing v x = heap_typing s x" using lframe_typing_out[OF b(2)] by auto
      then show ?thesis using x X stack_free_pt[of x "heap_typing v" "heap_typing s"] by auto
    qed
  qed
qed

lemma sgstep_lframe_fresh:
  assumes st: "sgstep q a s {} t" and fr: "lframe X t t'" and d: "X ∩ (sr.ssfp t q ∪ arena_fp t a) = {}"
    and f: "sfresh s (sr.ssfp s q ∪ arena_fp s a) X" and da: "ptr_span a ∩ X = {}"
    and e: "sr.ssfp t' q ∪ arena_fp t' a = sr.ssfp t q ∪ arena_fp t a"
  shows "sgstep q a s {} t'"
proof -
  have f2: "fstep (λu. sr.ssfp u q ∪ arena_fp u a) t X t'"
    by (rule fstepI[OF fr, of _ "{}"]) (use e in ‹auto simp: sfresh_def›)
  have "fstep (λu. sr.ssfp u q ∪ arena_fp u a) s X t'"
    by (rule fstep_trans[OF _ f2]) (use st in ‹simp add: sgstep_def›)
  then have "fstep (λu. sr.ssfp u q ∪ arena_fp u a) s {} t'" using f by (rule fstep_absorb[where F="λu. sr.ssfp u q ∪ arena_fp u a"])
  moreover have "GC.tkeep a s t'" using st GC.lframe_tkeep[OF fr] da GC.tkeep_trans by (auto simp: sgstep_def)
  ultimately show ?thesis by (simp add: sgstep_def)
qed

lemma sgstep_disj:
  assumes st: "sgstep q a s {} t" and d: "X ∩ (sr.ssfp s q ∪ arena_fp s a) = {}"
    and ty: "∀x∈X. fst (heap_typing s x)" and sf: "X ∩ stack_free (heap_typing s) = {}"
  shows "X ∩ (sr.ssfp t q ∪ arena_fp t a) = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q ∪ arena_fp s a) B"
      "sr.ssfp t q ∪ arena_fp t a ⊆ sr.ssfp s q ∪ arena_fp s a ∪ B"
    using st by (auto simp: sgstep_def fstep_def)
  have "(sr.ssfp s q ∪ arena_fp s a ∪ B) ∩ X = {}" by (rule frame_sfresh_disj[OF b(1)]) (use d ty sf in auto)
  then show ?thesis using b(2) by blast
qed

lemma simp_rep_que_step:
  assumes r: "sr.simp_rep s q ss"
    and fr: "lframe A s t" and A: "A ⊆ queue_fp s (sque q)"
    and new: "queue_rep t (sque q) Q'" and nfp: "queue_fp t (sque q) ⊆ queue_fp s (sque q)"
    and sdt: "ssded q s t"
  shows "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ simp_step q s t"
proof -
  have fr': "lframe (sr.scfp s q SQue ∪ {} ∪ {}) s t" using lframe_mono[OF fr] A by simp
  have f: "sfresh s (sr.scfp s q SQue) {}" by (simp add: sfresh_def)
  have k: "sr.simp_rep t q (ss⦇s_queue := Q'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c=SQue and X="{}", OF r fr' f _ _ _ _ _ _ _ sdt])
    show "sr.screp t q SQue (ss⦇s_queue := Q'⦈)" using new by simp
    show "sr.scfp t q SQue ⊆ sr.scfp s q SQue ∪ {}" using nfp by simp
    show "sr.screp u q c' (ss⦇s_queue := Q'⦈) = sr.screp u q c' ss" if "c' ≠ SQue" for c' u
      using that by (cases c') simp_all
    show "simp_scalars x (ss⦇s_queue := Q'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed simp_all
  moreover have "lframe (sr.scfp s q SQue ∪ {}) s t" using fr' by simp
  ultimately show ?thesis using comp_simp_step[OF r _ f, of t] by simp
qed

lemma ms_queue_get'_ty: "ms_queue_get' qq i out ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_queue_get'_def by runs_to_vcg

lemma ms_queue_set'_ty: "ms_queue_set' qq i x ∙ s ?⦃λr t. heap_typing t = heap_typing s⦄"
  unfolding ms_queue_set'_def by runs_to_vcg

lemma que_body:
  assumes G: "sgstX q tgt S0 R ρ T ss v" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and il: "unat i < length (s_queue ss)" and va: "s_queue ss ! unat i ∈ arefs S0" and st0: "sgstep q tgt s0 {} v"
  defines "x ≡ s_queue ss ! unat i"
  shows "do {
     heap_w32.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λrp. do {
         rb1 ← liftE (ms_queue_get' (sque q) i rp);
         ret ← liftE (condition (λs. rb1 = 0) (return (1::int))
                 (do { rb2 ← ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) rp tgt;
                       return (if rb2 = 0 then 1 else 0) }));
         ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                 (do { guard (λs. IS_VALID(32 word) s rp); value ← gets (λs. heap_w32 s rp);
                       rb3 ← ms_queue_set' (sque q) i value; return (if rb3 = 0 then 1 else 0) }));
         unless (ret = 0) (liftE (solver_fail' (bp q)) >>= throw)
       });
     return (i + 1) } ∙ v ⦃λr u. (∀j. r = Result j ⟶ j = i + 1 ∧ (∃ρ' T'. sgstX q tgt S0 (insert x R) ρ' T'
        (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈, s_queue := (s_queue ss)[unat i := ρ' x]⦈) u ∧
        (∀y∈R. ρ' y = ρ y) ∧ sgstep q tgt s0 {} u)) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 u)⦄"
proof -
  let ?F = "λu. sr.ssfp u q ∪ arena_fp u tgt" and ?Q = "s_queue ss"
  have r: "sr.simp_rep v q ss" and sdv: "sdisj q v" and a: "arena_rep v tgt T"
    using G by (simp_all add: sgstX_def gstX_def)
  have sts: "?F v ∩ stack_free (heap_typing v) = {}" using sr.simp_rep_stack_disj[OF r] arena_rep_stack_disj[OF a] by blast
  have qfp: "queue_fp u (sque q) ⊆ sr.ssfp u q" if "sr.simp_rep u q ss'" for u ss'
    using sr.scfp_sofp[OF that, of SQue] sr.sofp_ssfp[of u q] by simp
  show ?thesis
    apply runs_to_vcg
    subgoal premises P for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing v)" using P(1) by simp
      note sfa = stack_alloc_facts[OF al]
      let ?s1 = "heap_w32.stack_ptr_acquire (Suc 0) vs ptr d v"
      have A1: "lframe (ptr_span ptr) v ?s1" "heap_typing ?s1 = d" using w32_stack_acquire[OF al, of vs] by simp_all
      have dP: "ptr_span ptr ∩ ?F v = {}" using sfa(2) sts by blast
      have fP: "sfresh s0 (?F s0) (ptr_span ptr)" by (rule sgstep_fresh_stack[OF st0 sfa(2)])
      have tP: "ptr_span tgt ∩ ptr_span ptr = {}" using dP arena_span_sub[of tgt v] by blast
      have tyd: "∀y∈ptr_span ptr. fst (d y)" using root_ptr_valid_typed[OF sfa(3)] by blast
      have nsd: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
      have sk1: "sskeep q v ?s1" using sk_acq_w32[OF sskeep_refl[OF sdv] al, of vs] by simp
      have K1: "sgstX q tgt S0 R ρ T ss ?s1 ∧ sr.ssfp ?s1 q = sr.ssfp v q ∧ arena_fp ?s1 tgt = arena_fp v tgt"
        by (rule sgstX_frame[OF G A1(1) _ sskeep_sdisj[OF sk1]]) (use dP in blast)
      have G1: "sgstX q tgt S0 R ρ T ss ?s1" using K1 by blast
      have st1: "sgstep q tgt s0 {} ?s1" by (rule sgstep_lframe_fresh[OF st0 A1(1) dP fP tP]) (use K1 in simp)
      have vp1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have r1: "sr.simp_rep ?s1 q ss" using G1 by (simp add: sgstX_def)
      note qr1 = sr_simp_rep_queue[OF r1]
      have dq1: "ptr_span ptr ∩ queue_fp ?s1 (sque q) = {}" using qfp[OF r1] K1 dP by blast
      note QG = runs_to_partial_runs_to_fuse[OF ms_queue_get'_sk[OF sk1]
                  runs_to_partial_runs_to_fuse[OF ms_queue_get'_ty ms_queue_get'_spec[OF qr1 conjI[OF vp1 dq1]]]]
      show ?thesis
        apply (rule runs_to_weaken[OF QG])
        subgoal premises Q2 for res2 s2
        proof -
          have e2: "res2 = Result 1" "heap_w32 s2 ptr = x" "lframe (ptr_span ptr) ?s1 s2" "heap_typing s2 = d" "sskeep q v s2"
            using Q2 il A1(2) by (simp_all add: x_def)
          have K2: "sgstX q tgt S0 R ρ T ss s2 ∧ sr.ssfp s2 q = sr.ssfp ?s1 q ∧ arena_fp s2 tgt = arena_fp ?s1 tgt"
            by (rule sgstX_frame[OF G1 e2(3) _ sskeep_sdisj[OF e2(5)]]) (use dP K1 in auto)
          have G2: "sgstX q tgt S0 R ρ T ss s2" using K2 by blast
          have F2: "?F s2 = ?F v" using K1 K2 by simp
          have st2: "sgstep q tgt s0 {} s2" by (rule sgstep_lframe_fresh[OF st1 e2(3) _ fP tP]) (use dP K1 K2 in auto)
          have vp2: "IS_VALID(32 word) s2 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] e2(4) by simp
          have dr2: "ptr_span ptr ∩ (sfp s2 (bp q) ∪ arena_fp s2 tgt) = {}"
            using dP F2 sr.sfp_ssfp[of s2 q] by blast
          note RL = runs_to_partial_runs_to_fuse[OF ms_arena_reloc'_sk[OF e2(5)] sreloc_step[OF G2 wf0 nr0 _ vp2 dr2, unfolded e2(2)]]
          have tyP: "∀y∈ptr_span ptr. heap_typing s2 y = d y" using e2(4) by simp
          have nsf2: "ptr_span ptr ∩ stack_free (heap_typing s2) = {}" using nsd e2(4) by simp
          have ty2: "∀y∈ptr_span ptr. fst (heap_typing s2 y)" using tyd e2(4) by simp
          have dP2: "ptr_span ptr ∩ ?F s2 = {}" using dP F2 by simp
          show ?thesis
            unfolding e2(1)
            apply (simp only: case_exception_or_result_Result)
            apply (rule conjI)
             apply (intro allI impI)
             apply (simp only: Result_eq_Result)
             apply hypsubst
             apply runs_to_vcg
             apply (rule runs_to_weaken[OF RL[folded base_arena_ptr]])
            subgoal using va by (simp add: x_def)
            subgoal premises Q3 for res3 u
            proof -
              have sku: "sskeep q v u" using Q3 by blast
              obtain A u0 where a3: "lframe A s2 u0" "A ∩ (sr.sofp s2 q ∪ ptr_span ptr) = {}" "sgstep q tgt s2 {} u0"
                and c3: "(res3 = Result 0 ∧ u = u0 ∧ sgstX q tgt S0 R ρ T ss u0) ∨
                   (res3 = Result 1 ∧ (∃ρ' T'. u = heap_w32_update (λh. h(ptr := ρ' x)) u0 ∧
                     sgstX q tgt S0 (insert x R) ρ' T' (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈⦈) u0 ∧
                     (∀y∈R. ρ' y = ρ y)))"
                using Q3 by blast
              have tyu0: "∀y∈ptr_span ptr. heap_typing u0 y = d y"
              proof
                fix y assume y: "y ∈ ptr_span ptr"
                then have "y ∉ A" using a3(2) by blast
                then show "heap_typing u0 y = d y" using lframe_typing_out[OF a3(1)] tyP y by simp
              qed
              have st3: "sgstep q tgt s0 {} u0" by (rule sgstep_trans[OF st2 a3(3)])
              have dP3: "ptr_span ptr ∩ ?F u0 = {}" by (rule sgstep_disj[OF a3(3) dP2 ty2 nsf2])
              from c3 show ?thesis
              proof (elim disjE conjE exE)
                assume e3: "res3 = Result 0" "u = u0" and G3: "sgstX q tgt S0 R ρ T ss u0"
                note FL = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sku[unfolded e3(2)]] sg_fail[OF G3 st3]]
                show ?thesis
                  unfolding e3
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF FL])
                  subgoal premises Q4 for res4 w
                  proof -
                    have o4: "res4 = Result 0" "sgdead q tgt s0 w" "lframe (ptr_span (bp q)) u0 w"
                      "sr.ssfp w q = sr.ssfp u0 q" "arena_fp w tgt = arena_fp u0 tgt" "sskeep q v w"
                      using Q4 by simp_all
                    have dbp: "ptr_span (bp q) ∩ ptr_span ptr = {}"
                      using dP bp_span_sub[of q] sr.span_ssfp[of q v] by blast
                    have tyw: "∀y∈ptr_span ptr. heap_typing w y = d y"
                    proof
                      fix y assume y: "y ∈ ptr_span ptr"
                      then have "y ∉ ptr_span (bp q)" using dbp by blast
                      then show "heap_typing w y = d y" using lframe_typing_out[OF o4(3)] tyu0 y by simp
                    qed
                    have rvw: "root_ptr_valid (heap_typing w) ptr" using root_ptr_valid_cong[OF sfa(3)] tyw by simp
                    let ?w' = "heap_w32.stack_ptr_release 1 ptr w"
                    have lr: "lframe (ptr_span ptr) w ?w'" by (rule w32_stack_release_local[OF al tyw])
                    have skw: "sskeep q v ?w'" by (rule sk_rel_w32[OF al o4(6) sskeep_refl[OF sdv]])
                    have dPw: "ptr_span ptr ∩ ?F w = {}" using dP3 o4(4,5) by simp
                    obtain T4 where d4: "sr.SDead w q" "arena_rep w tgt T4" "arena_fp w tgt ∩ sr.ssfp w q = {}"
                      "sgstep q tgt s0 {} w" using o4(2) by (auto simp: sgdead_def)
                    have SD: "sr.SDead ?w' q" by (rule sr.SDead_frame[OF d4(1) lr]) (use dPw in blast)
                    have AR: "arena_rep ?w' tgt T4 ∧ arena_fp ?w' tgt = arena_fp w tgt"
                      by (rule arena_rep_frame[OF d4(2) lr]) (use dPw in blast)
                    obtain ssd where ssd: "sr.simp_rep w q ssd" using d4(1) by (auto simp: sr.SDead_def)
                    have SS: "sr.ssfp ?w' q = sr.ssfp w q"
                      using sr.simp_rep_frame[OF ssd lr] dPw by blast
                    have stw: "sgstep q tgt s0 {} ?w'" by (rule sgstep_lframe_fresh[OF d4(4) lr dPw fP tP]) (use SS AR in simp)
                    have "sgdead q tgt s0 ?w'"
                      unfolding sgdead_def using SD AR d4(3) SS stw sskeep_sdisj[OF skw] by auto
                    then show ?thesis using rvw o4(1) by simp
                  qed
                  done
              next
                fix ρ' T' assume e3: "res3 = Result 1" and u: "u = heap_w32_update (λh. h(ptr := ρ' x)) u0"
                  and G3: "sgstX q tgt S0 (insert x R) ρ' T' (ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈⦈) u0"
                  and ag: "∀y∈R. ρ' y = ρ y"
                let ?ss3 = "ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈⦈"
                have lu: "lframe (ptr_span ptr) u0 u" unfolding u by (rule lframe_heap_w32_upd0) simp
                have K4: "sgstX q tgt S0 (insert x R) ρ' T' ?ss3 u ∧ sr.ssfp u q = sr.ssfp u0 q ∧ arena_fp u tgt = arena_fp u0 tgt"
                  by (rule sgstX_frame[OF G3 lu _ sskeep_sdisj[OF sku]]) (use dP3 in blast)
                have G4: "sgstX q tgt S0 (insert x R) ρ' T' ?ss3 u" using K4 by blast
                have st4: "sgstep q tgt s0 {} u" by (rule sgstep_lframe_fresh[OF st3 lu dP3 fP tP]) (use K4 in simp)
                have tyu: "∀y∈ptr_span ptr. heap_typing u y = d y" using tyu0 u by simp
                have vpu: "IS_VALID(32 word) u ptr" using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF sfa(3)]] tyu by simp
                have hu: "heap_w32 u ptr = ρ' x" using u by simp
                have r4: "sr.simp_rep u q ?ss3" using G4 by (simp add: sgstX_def)
                note qr4 = sr_simp_rep_queue[OF r4]
                note QS = runs_to_partial_runs_to_fuse[OF ms_queue_set'_sk[OF sku]
                            runs_to_partial_runs_to_fuse[OF ms_queue_set'_ty ms_queue_set'_spec[OF qr4]]]
                show ?thesis
                  unfolding e3
                  apply simp
                  apply runs_to_vcg
                  subgoal by (rule vpu)
                  apply (simp only: hu)
                  apply (rule runs_to_weaken[OF QS])
                  subgoal premises Q5 for res5 u5
                  proof -
                    have o5: "res5 = Result 1" "queue_rep u5 (sque q) (?Q[unat i := ρ' x])"
                      "queue_fp u5 (sque q) = queue_fp u (sque q)" "lframe (cref.blk u (qb (sque q))) u u5"
                      "heap_typing u5 = heap_typing u" "sskeep q v u5"
                      using Q5 il by simp_all
                    have R5: "sr.simp_rep u5 q (?ss3⦇s_queue := ?Q[unat i := ρ' x]⦈) ∧ simp_step q u u5"
                      by (rule simp_rep_que_step[OF r4 o5(4) _ _ _ ssded_sym_trans[OF sskeep_ssded[OF sku] sskeep_ssded[OF o5(6)]]])
                         (use o5(2,3) in ‹simp_all add: queue_fp_def›)
                    have K5: "sgstX q tgt S0 (insert x R) ρ' T' (?ss3⦇s_queue := ?Q[unat i := ρ' x]⦈) u5 ∧ sgstep q tgt u {} u5"
                      by (rule sgstX_simp_step[OF G4 conjunct2[OF R5] conjunct1[OF R5] _ sskeep_sdisj[OF o5(6)]]) simp
                    have st5: "sgstep q tgt s0 {} u5" using sgstep_trans[OF st4] K5 by blast
                    have tyu5: "∀y∈ptr_span ptr. heap_typing u5 y = d y" using tyu o5(5) by simp
                    have rv5: "root_ptr_valid (heap_typing u5) ptr" using root_ptr_valid_cong[OF sfa(3)] tyu5 by simp
                    have rvu: "root_ptr_valid (heap_typing u) ptr" using root_ptr_valid_cong[OF sfa(3)] tyu by simp
                    have dPu: "ptr_span ptr ∩ ?F u = {}" using dP3 K4 by simp
                    have dP5: "ptr_span ptr ∩ ?F u5 = {}"
                      by (rule sgstep_disj[OF conjunct2[OF K5] dPu])
                         (use tyu tyd root_valid_not_stack_free[OF rvu] in simp_all)
                    let ?u6 = "heap_w32.stack_ptr_release 1 ptr u5"
                    have lr: "lframe (ptr_span ptr) u5 ?u6" by (rule w32_stack_release_local[OF al tyu5])
                    have sk6: "sskeep q v ?u6" by (rule sk_rel_w32[OF al o5(6) sskeep_refl[OF sdv]])
                    have K6: "sgstX q tgt S0 (insert x R) ρ' T' (?ss3⦇s_queue := ?Q[unat i := ρ' x]⦈) ?u6 ∧
                              sr.ssfp ?u6 q = sr.ssfp u5 q ∧ arena_fp ?u6 tgt = arena_fp u5 tgt"
                      by (rule sgstX_frame[OF conjunct1[OF K5] lr _ sskeep_sdisj[OF sk6]]) (use dP5 in blast)
                    have st6: "sgstep q tgt s0 {} ?u6" by (rule sgstep_lframe_fresh[OF st5 lr dP5 fP tP]) (use K6 in simp)
                    have e6: "?ss3⦇s_queue := ?Q[unat i := ρ' x]⦈ =
                      ss⦇sb := (sb ss)⦇ar := gc_mark S0 (insert x R) ρ' (ptr_val tgt)⦈, s_queue := ?Q[unat i := ρ' x]⦈" by simp
                    show ?thesis
                      unfolding o5(1)
                      apply simp
                      apply runs_to_vcg
                      using rv5 K6 e6 ag st6 by auto
                  qed
                  done
              qed
            qed
            by simp
        qed
        done
    qed
    done
qed

definition qpart :: "(32 word ⇒ 32 word) ⇒ 32 word list ⇒ nat ⇒ 32 word list" where
  "qpart ρ Q i = map ρ (take i Q) @ drop i Q"

lemma qpart_len[simp]: "length (qpart ρ Q i) = length Q"
  by (simp add: qpart_def)

lemma qpart_nth: "i < length Q ⟹ qpart ρ Q i ! i = Q ! i"
  by (simp add: qpart_def nth_append)

lemma qpart_step:
  assumes i: "i < length Q" and ag: "∀y∈set (take i Q). ρ' y = ρ y"
  shows "(qpart ρ Q i)[i := ρ' (Q ! i)] = qpart ρ' Q (Suc i)"
proof -
  have m: "map ρ (take i Q) = map ρ' (take i Q)" using ag by (auto intro!: map_cong)
  have tk: "take (Suc i) Q = take i Q @ [Q ! i]" using i by (simp add: take_Suc_conv_app_nth)
  have dr: "drop i Q = Q ! i # drop (Suc i) Q" using i by (simp add: Cons_nth_drop_Suc)
  show ?thesis using m tk dr i by (simp add: qpart_def list_update_append min_def)
qed

lemma qpart_0: "qpart ρ Q 0 = Q" and qpart_end: "qpart ρ Q (length Q) = map ρ Q"
  by (simp_all add: qpart_def)

lemma queue_rep_len_bound: "queue_rep s q xs ⟹ length xs < 2^62"
  by (auto elim!: queue_repE dest: queue_len_bound)

definition sqst :: "sst ⇒ arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ 64 word ⇒ 32 word list ⇒ sst" where
  "sqst ss S0 R ρ own Q' = ss⦇sb := (sb ss)⦇ar := gc_mark S0 R ρ own⦈, s_queue := Q'⦈"

lemma que_loop:
  fixes cnt0 :: "64 word"
  assumes G: "sgstX q tgt S0 R0 ρ0 T0 ss s" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and qa: "set (s_queue ss) ⊆ arefs S0" and cnt: "cnt0 = of_nat (length (s_queue ss))" and st0: "sgstep q tgt s0 {} s"
  shows "whileLoop (λi s. i < cnt0)
     (λi. do {
       heap_w32.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λrp. do {
           rb1 ← liftE (ms_queue_get' (sque q) i rp);
           ret ← liftE (condition (λs. rb1 = 0) (return (1::int))
                   (do { rb2 ← ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) rp tgt;
                         return (if rb2 = 0 then 1 else 0) }));
           ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                   (do { guard (λs. IS_VALID(32 word) s rp); value ← gets (λs. heap_w32 s rp);
                         rb3 ← ms_queue_set' (sque q) i value; return (if rb3 = 0 then 1 else 0) }));
           unless (ret = 0) (liftE (solver_fail' (bp q)) >>= throw)
         });
       return (i + 1) }) 0 ∙ s
     ⦃λr t. (∀v. r = Result v ⟶ (∃R ρ T. sgstX q tgt S0 R ρ T (sqst ss S0 R ρ (ptr_val tgt) (map ρ (s_queue ss))) t ∧
              R = R0 ∪ set (s_queue ss) ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} t)) ∧
            (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 t)⦄"
proof -
  let ?Q = "s_queue ss" and ?own = "ptr_val tgt"
  have r0: "sr.simp_rep s q ss" and ar0: "ar (sb ss) = gc_mark S0 R0 ρ0 ?own" using G by (simp_all add: sgstX_def gstX_def)
  have lb: "length ?Q < 2^62" by (rule queue_rep_len_bound[OF sr_simp_rep_queue[OF r0]])
  have uc: "unat cnt0 = length ?Q" using lb cnt by (simp add: unat_of_nat_eq)
  define QI where "QI = (λ(i::64 word) v. ∃R ρ T. sgstX q tgt S0 R ρ T (sqst ss S0 R ρ ?own (qpart ρ ?Q (unat i))) v ∧
      R0 ⊆ R ∧ (∀x∈R0. ρ x = ρ0 x) ∧ set (take (unat i) ?Q) ⊆ R ∧ R ⊆ R0 ∪ set ?Q ∧ sgstep q tgt s0 {} v ∧ unat i ≤ length ?Q)"
  have I0: "QI 0 s"
  proof -
    have e: "sqst ss S0 R0 ρ0 ?own (qpart ρ0 ?Q 0) = ss" by (simp add: sqst_def qpart_0 ar0[symmetric])
    show ?thesis unfolding QI_def using G st0 e by (intro exI[of _ R0] exI[of _ ρ0] exI[of _ T0]) auto
  qed
  show ?thesis
  proof (rule runs_to_whileLoop_exn'[where I="λr v. (∀i. r = Result i ⟶ QI i v) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)"
         and R="measure (λ(i, v). length ?Q - unat i)"])
    fix i v
    assume B: "(∀i'. Result i = Result i' ⟶ QI i' v) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)"
      and C: "i < cnt0"
    obtain R ρ T where o: "sgstX q tgt S0 R ρ T (sqst ss S0 R ρ ?own (qpart ρ ?Q (unat i))) v"
      "R0 ⊆ R" "∀x∈R0. ρ x = ρ0 x" "set (take (unat i) ?Q) ⊆ R" "R ⊆ R0 ∪ set ?Q" "sgstep q tgt s0 {} v" "unat i ≤ length ?Q"
      using B unfolding QI_def by blast
    let ?ss = "sqst ss S0 R ρ ?own (qpart ρ ?Q (unat i))"
    have il: "unat i < length ?Q" using C uc by (simp add: word_less_nat_alt)
    have il': "unat i < length (s_queue ?ss)" using il by (simp add: sqst_def)
    have xe: "s_queue ?ss ! unat i = ?Q ! unat i" using qpart_nth[OF il] by (simp add: sqst_def)
    have xa: "?Q ! unat i ∈ set ?Q" using il by simp
    have va: "s_queue ?ss ! unat i ∈ arefs S0" using xe xa qa by auto
    have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_inc_lt[OF C])
    note QB = que_body[OF o(1) wf0 nr0 il' va o(6), unfolded xe]
    show "do {
       heap_w32.guard_with_fresh_stack_ptr 1 (λtb. UNIV) (λrp. do {
           rb1 ← liftE (ms_queue_get' (sque q) i rp);
           ret ← liftE (condition (λs. rb1 = 0) (return (1::int))
                   (do { rb2 ← ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) rp tgt;
                         return (if rb2 = 0 then 1 else 0) }));
           ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                   (do { guard (λs. IS_VALID(32 word) s rp); value ← gets (λs. heap_w32 s rp);
                         rb3 ← ms_queue_set' (sque q) i value; return (if rb3 = 0 then 1 else 0) }));
           unless (ret = 0) (liftE (solver_fail' (bp q)) >>= throw)
         });
       return (i + 1) } ∙ v ⦃λr t. ((∀i. r = Result i ⟶ QI i t) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 t)) ∧
                 (∀b. r = Result b ⟶ ((b, t), i, v) ∈ measure (λ(i, v). length ?Q - unat i))⦄"
    proof (rule runs_to_weaken[OF QB])
      fix res t
      assume P: "(∀j. res = Result j ⟶ j = i + 1 ∧ (∃ρ' T'. sgstX q tgt S0 (insert (?Q ! unat i) R) ρ' T'
             (?ss⦇sb := (sb ?ss)⦇ar := gc_mark S0 (insert (?Q ! unat i) R) ρ' ?own⦈, s_queue := (s_queue ?ss)[unat i := ρ' (?Q ! unat i)]⦈) t ∧
             (∀y∈R. ρ' y = ρ y) ∧ sgstep q tgt s0 {} t)) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 t)"
      have nx: "QI (i + 1) t ∧ length ?Q - unat (i + 1) < length ?Q - unat i"
        if G1: "sgstX q tgt S0 (insert (?Q ! unat i) R) ρ' T'
             (?ss⦇sb := (sb ?ss)⦇ar := gc_mark S0 (insert (?Q ! unat i) R) ρ' ?own⦈, s_queue := (s_queue ?ss)[unat i := ρ' (?Q ! unat i)]⦈) t"
          and ag: "∀y∈R. ρ' y = ρ y" and st: "sgstep q tgt s0 {} t" for ρ' T'
      proof -
        have ag': "∀y∈set (take (unat i) ?Q). ρ' y = ρ y" using ag o(4) by blast
        have e: "?ss⦇sb := (sb ?ss)⦇ar := gc_mark S0 (insert (?Q ! unat i) R) ρ' ?own⦈, s_queue := (s_queue ?ss)[unat i := ρ' (?Q ! unat i)]⦈ =
                 sqst ss S0 (insert (?Q ! unat i) R) ρ' ?own (qpart ρ' ?Q (unat (i + 1)))"
          unfolding i1 by (simp add: sqst_def qpart_step[OF il ag'])
        have tk: "set (take (unat (i + 1)) ?Q) ⊆ insert (?Q ! unat i) R"
          using o(4) il unfolding i1 by (auto simp: take_Suc_conv_app_nth)
        have "QI (i + 1) t" unfolding QI_def
          using G1[unfolded e] o(2,3,5) ag xa tk st i1 il
          by (intro exI[of _ "insert (?Q ! unat i) R"] exI[of _ ρ'] exI[of _ T']) auto
        then show ?thesis using i1 il by simp
      qed
      show "((∀i. res = Result i ⟶ QI i t) ∧ (∀e. res = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 t)) ∧
                 (∀b. res = Result b ⟶ ((b, t), i, v) ∈ measure (λ(i, v). length ?Q - unat i))"
        using P nx by auto
    qed
  next
    fix i v
    assume B: "(∀i'. Result i = Result i' ⟶ QI i' v) ∧ (∀e. Result i = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)"
      and C: "¬ i < cnt0"
    obtain R ρ T where o: "sgstX q tgt S0 R ρ T (sqst ss S0 R ρ ?own (qpart ρ ?Q (unat i))) v"
      "R0 ⊆ R" "∀x∈R0. ρ x = ρ0 x" "set (take (unat i) ?Q) ⊆ R" "R ⊆ R0 ∪ set ?Q" "sgstep q tgt s0 {} v" "unat i ≤ length ?Q"
      using B unfolding QI_def by blast
    have ie: "unat i = length ?Q" using C uc o(7) by (simp add: word_less_nat_alt)
    have "∃R ρ T. sgstX q tgt S0 R ρ T (sqst ss S0 R ρ ?own (map ρ ?Q)) v ∧ R = R0 ∪ set ?Q ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} v"
      using o qpart_end[of ρ ?Q] unfolding ie by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) auto
    then show "(∀v'. Result i = Result v' ⟶ (∃R ρ T. sgstX q tgt S0 R ρ T (sqst ss S0 R ρ ?own (map ρ ?Q)) v ∧
              R = R0 ∪ set ?Q ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} v)) ∧
            (∀e. Result i = Exn e ⟶ e = 0 ∧ sgdead q tgt s0 v)" by simp
  next
    fix e v
    assume "(∀i. Exn e = Result i ⟶ QI i v) ∧ (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ sgdead q tgt s0 v)"
    then show "(∀v'. Exn e = Result v' ⟶ (∃R ρ T. sgstX q tgt S0 R ρ T (sqst ss S0 R ρ ?own (map ρ ?Q)) v ∧
              R = R0 ∪ set ?Q ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s0 {} v)) ∧
            (∀e'. Exn e = Exn e' ⟶ e' = 0 ∧ sgdead q tgt s0 v)" by simp
  qed (use I0 in simp_all)
qed

section ‹‹bwdsub_tmpunit››

lemma siget_tmpunit[simp]: "siget f (ss⦇s_tmpunit := y⦈) = siget f ss"
  by (cases f) simp_all

lemma simp_rep_tmpunit_write:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss"
  defines "t ≡ heap_w32_update (λh. h(stu q := y)) s"
  shows "sr.simp_rep t q (ss⦇s_tmpunit := y⦈) ∧ simp_step q s t"
proof -
  have fr: "lframe (ptr_span (stu q)) s t" unfolding t_def by (rule lframe_heap_w32_upd0) simp
  have ow: "sr.SOWN s q" by (rule sr.simp_rep_SOWN[OF r])
  have db: "ptr_span (stu q) ∩ sfp s (bp q) = {}" using sr.stu_sofp[of q s] sr.simp_rep_sofp_sfp[OF r] by blast
  have dc: "ptr_span (stu q) ∩ sr.scfp s q c = {}" for c
  proof -
    have "sr.scblk s q c ∩ ptr_span q = {}" using ow by (simp add: sr.SOWN_def)
    then show ?thesis using sr.screp_split[OF sr.simp_rep_screp[OF r, of c]] sfspan_stu_disj[of q c] stu_span_sub[of q] by blast
  qed
  note bf = solver_rep_frame[OF sr.simp_rep_base[OF r] fr db]
  have cf: "sr.screp t q c ss ∧ sr.scfp t q c = sr.scfp s q c" for c
    by (rule sr.screp_frame[OF sr.simp_rep_screp[OF r] fr dc])
  have scb: "sr.scblk t q c = sr.scblk s q c" for c using cf[of c] by (simp add: sr.scblk_def)
  have so: "sr.sofp t q = sr.sofp s q" by (simp add: sr.sofp_def scb)
  have ty: "heap_typing t = heap_typing s" by (simp add: t_def)
  have dsh: "ptr_span (seh q) ∩ ptr_span (stu q) = {}" using sfspan_stu_disj[of q SEh] by simp
  have rt: "sr.simp_rep t q (ss⦇s_tmpunit := y⦈)"
    unfolding sr.simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" using sr.simp_rep_valid[OF r] ty by simp
    show "solver_rep t (bp q) (sb (ss⦇s_tmpunit := y⦈))" using bf by simp
    show "sr.screp t q c (ss⦇s_tmpunit := y⦈)" for c using cf[of c] by (cases c) simp_all
    show "sr.SOWN t q"
      unfolding sr.SOWN_def
    proof (intro conjI allI impI)
      show "sr.scblk t q c ∩ ptr_span q = {}" for c using ow by (simp add: sr.SOWN_def scb)
      show "sr.scblk t q c ∩ sr.scblk t q c' = {}" if "c ≠ c'" for c c' using ow that by (simp add: sr.SOWN_def scb)
      show "sr.scblk t q c ∩ sfp t (bp q) = {}" for c using ow bf by (simp add: sr.SOWN_def scb)
      show "cblk t (bp q) c ∩ ptr_span q = {}" for c
      proof -
        have "cblk t (bp q) c ∩ ptr_span (bp q) = {}" by (rule OWN_cblk_span[OF solver_rep_OWN[OF conjunct1[OF bf]]])
        moreover have "cblk t (bp q) c ∩ (ptr_span q - ptr_span (bp q)) = {}"
          using cblk_sfp[of t "bp q" c] bf sr.simp_rep_sofp_sfp[OF r] by (auto simp: sr.sofp_def)
        ultimately show ?thesis by blast
      qed
    qed
    show "heap_w32 t (stu q) = s_tmpunit (ss⦇s_tmpunit := y⦈)" by (simp add: t_def)
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) (ss⦇s_tmpunit := y⦈)"
      using sr.simp_rep_scalars[OF r] by (simp add: t_def simp_scalars_def)
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using sr.simp_rep_hfields[OF r] sr.hfields_frame[OF fr] dsh by (simp add: Int_commute)
    show "coll_hook (hooks (sb (ss⦇s_tmpunit := y⦈))) ≠ 0 ⟶ coll_ctx (hooks (sb (ss⦇s_tmpunit := y⦈))) = ptr_val q"
      using sr.simp_rep_ctx[OF r] by simp
  qed
  have "simp_step q s t"
    by (rule simp_stepI[OF fr]) (use sr.stu_sofp[of q s] sr.sofp_ssfp[of s q] bf so in ‹auto simp: sr.ssfp_def›)
  then show ?thesis using rt by blast
qed

section ‹‹ms_simp_reloc_all› with simplification on›

definition sren :: "sst ⇒ arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ 64 word ⇒ sst" where
  "sren ss S0 R ρ own = ss⦇sb := (sb ss)⦇ar := gc_mark S0 R ρ own⦈, s_occ := occ_ren ρ (s_occ ss),
     s_queue := map ρ (s_queue ss), s_tmpunit := ρ (s_tmpunit ss)⦈"

definition srefs :: "sst ⇒ 32 word set" where
  "srefs ss = occ_all (s_occ ss) ∪ set (s_queue ss) ∪ {s_tmpunit ss}"

lemma occ_ren_agree:
  assumes "∀x∈occ_all OC. ρ' x = ρ x"
  shows "occ_ren ρ' OC = occ_ren ρ OC"
  unfolding occ_ren_def
proof (rule map_cong[OF refl])
  fix e assume "e ∈ set OC"
  then obtain k where k: "k < length OC" "OC ! k = e" by (auto simp: in_set_conv_nth)
  then have "∀x∈set (fst e). ρ' x = ρ x" using assms by (auto simp: occ_all_def)
  then show "(λ(rs, d). (map ρ' rs, d)) e = (λ(rs, d). (map ρ rs, d)) e" by (cases e) auto
qed

lemma sgdead_trans: "sgstep q tgt s {} t ⟹ sgdead q tgt t u ⟹ sgdead q tgt s u"
  unfolding sgdead_def using sgstep_trans by blast

text ‹The simplifier relocation with simplification on, from a relocation
  state ‹(R0, ρ0, T0)› of the base: every reference of the occurrence lists,
  of the subsumption queue (zombies included, finding K2) and
  ‹bwdsub_tmpunit› is relocated and renamed in the simplifier state.›
theorem ms_simp_reloc_all'_on:
  assumes G: "sgstX q tgt S0 R0 ρ0 T0 ss s" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and u: "s_use_simp ss" and nf: "¬ failed (sb ss)" and sa: "srefs ss ⊆ arefs S0"
  shows "ms_simp_reloc_all' q tgt ∙ s ⦃λres t. (res = Result 0 ∧ sgdead q tgt s t) ∨
     (res = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t ∧
         R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t))⦄"
proof -
  let ?own = "ptr_val tgt" and ?OC = "s_occ ss" and ?Q = "s_queue ss" and ?tu = "s_tmpunit ss"
  have r: "sr.simp_rep s q ss" using G by (simp add: sgstX_def)
  have oa: "occ_all ?OC ⊆ arefs S0" and qa: "set ?Q ⊆ arefs S0" and ta: "?tu ∈ arefs S0"
    using sa by (auto simp: srefs_def)
  have us: "use_simplification_C (heap_MsSimpSolver_C s q) ≠ 0"
    using sr.simp_rep_scalars_heap[OF r] u by (simp add: simp_scalars_def)
  have fl: "failed_C (heap_MsSolver_C s (bp q)) = 0" using simp_rep_failed[OF r] nf by simp
  note OL = occ_loop[OF G wf0 nr0 oa refl sgstep_refl]
  show ?thesis
    unfolding ms_simp_reloc_all'_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal using fl by simp
    subgoal using us by simp
    apply (rule runs_to_weaken[OF OL])
    subgoal premises P1 for r1 t1
    proof (rule conjI; intro allI impI)
      fix v1 assume Result: "r1 = Result v1"
      obtain R1 ρ1 T1 where o1: "sgstX q tgt S0 R1 ρ1 T1 (sost ss S0 R1 ρ1 ?own (occ_ren ρ1 ?OC)) t1"
        "R1 = R0 ∪ occ_all ?OC" "∀x∈R0. ρ1 x = ρ0 x" "sgstep q tgt s {} t1"
        using P1 Result by blast
      let ?ss1 = "sost ss S0 R1 ρ1 ?own (occ_ren ρ1 ?OC)"
      have r1: "sr.simp_rep t1 q ?ss1" using o1(1) by (simp add: sgstX_def)
      have q1: "s_queue ?ss1 = ?Q" by (simp add: sost_def)
      note qr1 = sr_simp_rep_queue[OF r1, unfolded q1]
      have qa1: "set (s_queue ?ss1) ⊆ arefs S0" using qa q1 by simp
      note QL = que_loop[OF o1(1) wf0 nr0 qa1 refl sgstep_refl, unfolded q1]
      show "do {
      count ← gets_the (ms_queue_size' (sque q));
      i ← whileLoop (λi s. i < count)
            (λi. do {
                  heap_w32.guard_with_fresh_stack_ptr 1 (λtb. UNIV)
                   (λrp. do {
                         rb1 ← liftE (ms_queue_get' (sque q) i rp);
                         ret ← liftE (condition (λs. rb1 = 0) (return (1::int))
                               (do { rb2 ← ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) rp tgt;
                                     return (if rb2 = 0 then 1 else 0) }));
                         ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                               (do { guard (λs. IS_VALID(32 word) s rp); value ← gets (λs. heap_w32 s rp);
                                     rb3 ← ms_queue_set' (sque q) i value; return (if rb3 = 0 then 1 else 0) }));
                         unless (ret = 0) (liftE (solver_fail' (bp q)) >>= throw)
                       });
                  return (i + 1)
                }) 0;
      rb1 ← liftE (ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (stu q) tgt);
      when (rb1 = 0) (liftE (solver_fail' (bp q)) >>= throw);
      throw 1
    } ∙ t1 ⦃λr t. (∀v. r = Result v ⟶ Result v = Result 0 ∧ sgdead q tgt s t ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t)) ∧
          (∀v. r = Exn v ⟶ Result v = Result 0 ∧ sgdead q tgt s t ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t))⦄"
        supply queue_size_vcg[OF qr1, runs_to_vcg]
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF QL])
        subgoal premises P2 for r2 t2
        proof (rule conjI; intro allI impI)
          fix v2 assume Result: "r2 = Result v2"
          obtain R2 ρ2 T2 where o2: "sgstX q tgt S0 R2 ρ2 T2 (sqst ?ss1 S0 R2 ρ2 ?own (map ρ2 ?Q)) t2"
            "R2 = R1 ∪ set ?Q" "∀x∈R1. ρ2 x = ρ1 x" "sgstep q tgt t1 {} t2"
            using P2 Result by blast
          let ?ss2 = "sqst ?ss1 S0 R2 ρ2 ?own (map ρ2 ?Q)"
          have r2: "sr.simp_rep t2 q ?ss2" and sd2: "sdisj q t2" and dts2: "arena_fp t2 tgt ∩ sr.ssfp t2 q = {}"
            using o2(1) by (simp_all add: sgstX_def)
          have st2: "sgstep q tgt s {} t2" by (rule sgstep_trans[OF o1(4) o2(4)])
          have tu2: "heap_w32 t2 (stu q) = ?tu" using sr.simp_rep_tmpunit[OF r2] by (simp add: sqst_def sost_def)
          have vr: "IS_VALID(32 word) t2 (stu q)" by (rule simp_stu_valid[OF sr.simp_rep_valid[OF r2]])
          have dr: "ptr_span (stu q) ∩ (sfp t2 (bp q) ∪ arena_fp t2 tgt) = {}"
            using sr.stu_sofp[of q t2] sr.simp_rep_sofp_sfp[OF r2] dts2 sr.sofp_ssfp[of t2 q] by blast
          note RL = sreloc_step[OF o2(1) wf0 nr0 _ vr dr, unfolded tu2]
          show "do {
      rb1 ← liftE (ms_arena_reloc' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (stu q) tgt);
      when (rb1 = 0) (liftE (solver_fail' (bp q)) >>= throw);
      throw 1
    } ∙ t2 ⦃λr t. (∀v. r = Result v ⟶ Result v = Result 0 ∧ sgdead q tgt s t ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t)) ∧
          (∀v. r = Exn v ⟶ Result v = Result 0 ∧ sgdead q tgt s t ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t))⦄"
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF RL[folded base_arena_ptr]])
            subgoal using ta .
            subgoal premises P3 for r3 w
            proof -
              obtain A u0 where a3: "lframe A t2 u0" "sgstep q tgt t2 {} u0"
                and c3: "(r3 = Result 0 ∧ w = u0 ∧ sgstX q tgt S0 R2 ρ2 T2 ?ss2 u0) ∨
                   (r3 = Result 1 ∧ (∃ρ' T'. w = heap_w32_update (λh. h(stu q := ρ' ?tu)) u0 ∧
                     sgstX q tgt S0 (insert ?tu R2) ρ' T' (?ss2⦇sb := (sb ?ss2)⦇ar := gc_mark S0 (insert ?tu R2) ρ' ?own⦈⦈) u0 ∧
                     (∀y∈R2. ρ' y = ρ2 y)))"
                using P3 by blast
              have st3: "sgstep q tgt s {} u0" by (rule sgstep_trans[OF st2 a3(2)])
              from c3 show ?thesis
              proof (elim disjE conjE exE)
                assume e3: "r3 = Result 0" "w = u0" and G3: "sgstX q tgt S0 R2 ρ2 T2 ?ss2 u0"
                show ?thesis
                  unfolding e3
                  apply simp
                  apply runs_to_vcg
                  apply (rule sg_fail_vcg[OF G3 st3])
                  apply simp
                  done
              next
                fix ρ3 :: "32 word ⇒ 32 word" and T3 assume e3: "r3 = Result 1" and w: "w = heap_w32_update (λh. h(stu q := ρ3 ?tu)) u0"
                  and G3: "sgstX q tgt S0 (insert ?tu R2) ρ3 T3 (?ss2⦇sb := (sb ?ss2)⦇ar := gc_mark S0 (insert ?tu R2) ρ3 ?own⦈⦈) u0"
                  and ag3: "∀y∈R2. ρ3 y = ρ2 y"
                let ?ss3 = "?ss2⦇sb := (sb ?ss2)⦇ar := gc_mark S0 (insert ?tu R2) ρ3 ?own⦈⦈"
                have r3: "sr.simp_rep u0 q ?ss3" and sd3: "sdisj q u0" using G3 by (simp_all add: sgstX_def)
                note W = simp_rep_tmpunit_write[OF r3, of "ρ3 ?tu", folded w]
                have K: "sgstX q tgt S0 (insert ?tu R2) ρ3 T3 (?ss3⦇s_tmpunit := ρ3 ?tu⦈) w ∧ sgstep q tgt u0 {} w"
                  by (rule sgstX_simp_step[OF G3 conjunct2[OF W] conjunct1[OF W]]) (simp_all add: w sd3)
                have a1: "∀x∈occ_all ?OC. ρ3 x = ρ1 x" using ag3 o2(2,3) o1(2) by auto
                have a2: "∀x∈set ?Q. ρ3 x = ρ2 x" using ag3 o2(2) by auto
                have mq: "map ρ2 ?Q = map ρ3 ?Q" using a2 by (auto intro!: map_cong)
                have e: "?ss3⦇s_tmpunit := ρ3 ?tu⦈ = sren ss S0 (insert ?tu R2) ρ3 ?own"
                  using occ_ren_agree[OF a1] mq by (simp add: sren_def sqst_def sost_def)
                have R: "insert ?tu R2 = R0 ∪ srefs ss" using o1(2) o2(2) by (auto simp: srefs_def)
                have ag0: "∀x∈R0. ρ3 x = ρ0 x" using ag3 o2(2,3) o1(2,3) by auto
                have fin: "∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ ?own) w ∧ R = R0 ∪ srefs ss ∧
                     (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} w"
                  using K e R ag0 sgstep_trans[OF st3 conjunct2[OF K]]
                  by (intro exI[of _ "insert ?tu R2"] exI[of _ ρ3] exI[of _ T3]) auto
                show ?thesis
                  unfolding e3
                  apply simp
                  apply runs_to_vcg
                  using fin by simp
              qed
            qed
            done
        next
          fix e assume "r2 = Exn e"
          then show "(∀v. Exn e = Result v ⟶ Result v = Result 0 ∧ sgdead q tgt s t2 ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t2 ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t2)) ∧
          (∀v. Exn e = Exn v ⟶ Result v = Result 0 ∧ sgdead q tgt s t2 ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t2 ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t2))"
            using P2 sgdead_trans[OF o1(4)] by auto
        qed
        done
    next
      fix e assume "r1 = Exn e"
      then show "(∀v. Exn e = Result v ⟶ Result v = Result 0 ∧ sgdead q tgt s t1 ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t1 ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t1)) ∧
          (∀v. Exn e = Exn v ⟶ Result v = Result 0 ∧ sgdead q tgt s t1 ∨
            Result v = Result 1 ∧ (∃R ρ T. sgstX q tgt S0 R ρ T (sren ss S0 R ρ (ptr_val tgt)) t1 ∧
                R = R0 ∪ srefs ss ∧ (∀x∈R0. ρ x = ρ0 x) ∧ sgstep q tgt s {} t1))" using P1 by simp
    qed
    done
qed

section ‹‹ms_simp_garbage_collect› with simplification on›

definition srn :: "sst ⇒ (32 word ⇒ 32 word) ⇒ sst" where
  "srn ss ρ = ss⦇s_occ := occ_ren ρ (s_occ ss), s_queue := map ρ (s_queue ss), s_tmpunit := ρ (s_tmpunit ss)⦈"

lemma sren_srn:
  assumes "∀y∈srefs ss. ρ y = ρ1 y"
  shows "(sren ss S R ρ1 own)⦇sb := c⦈ = (srn ss ρ)⦇sb := c⦈"
proof -
  have "∀x∈occ_all (s_occ ss). ρ x = ρ1 x" "map ρ1 (s_queue ss) = map ρ (s_queue ss)" "ρ1 (s_tmpunit ss) = ρ (s_tmpunit ss)"
    using assms by (auto simp: srefs_def intro!: map_cong)
  then show ?thesis using occ_ren_agree[of _ ρ ρ1] by (simp add: sren_def srn_def)
qed

text ‹The simplifier's collection with simplification on (template:
  ‹ms_simp_garbage_collect'_off›, SGC2): cleanup, relocation of the
  simplifier references (‹ms_simp_reloc_all'_on›), of the base, move of the
  target into the base arena.›
theorem ms_simp_garbage_collect'_on:
  assumes r: "sr.simp_rep s q ss" and on: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and sa: "srefs (cleanup_eff ss) ⊆ arefs (ar (sb ss))"
  defines "c0 ≡ (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T. sr.simp_rep t q ((srn (cleanup_eff ss) ρ)⦇sb := gc_reloc (clean_all_eff c0) ρ T⦈) ∧
         relinvX ((ar c0)⦇a_xfield := a_xfield (ar (sb ss))⦈) (srefs (cleanup_eff ss) ∪ db_refs c0) ρ T ∧
         a_xfield T = a_xfield (ar (sb ss)))))⦄"
proof -
  let ?c = "sb ss" let ?ss1 = "cleanup_eff ss" let ?c1 = "sb (cleanup_eff ss)"
  let ?S = "ar ?c" let ?xf = "a_xfield (ar ?c)"
  note sw0 = swfD[OF sw]
  have "arena_wf' ((ar ?c)⦇a_xfield := x⦈)" using sw0(6) unfolding SW5_def by simp
  then have aw: "arena_wfx (ar ?c)" unfolding arena_wfx_def by blast
  have ca: "set (cls ?c) ⊆ arefs (ar ?c)"
  proof -
    have "set (cls ?c) ⊆ db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ∪ R"
      by (auto simp: db_refs_drop)
    moreover have "db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ⊆ arefs (ar ?c)"
      using swf_reloc_hyps(11,12)[OF sw refl, of x "{}" id 0] by (auto simp: db_refs_def)
    moreover have "R ⊆ arefs (ar ?c)"
      using sw0(6) unfolding SW5_def by auto
    ultimately show ?thesis by blast
  qed
  have c1: "?c1 = ?c⦇cls := filter (cu_keep ?c) (cls ?c)⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c0_def c1)
  have sw1: "swf H {} X Z c0"
    using swf_cleanup[OF sw] unfolding e0 by simp
  have arc1: "ar ?c1 = ?S" using c1 by simp
  have Sc0: "(ar c0)⦇a_xfield := ?xf⦈ = ?S" by (simp add: c0_def arc1)
  have c0c1: "c0⦇ar := ?S⦈ = ?c1" by (simp add: c0_def c1)
  note CU = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk ms_simp_cleanup_clauses'_spec]
  have fl: "(extra_clause_field_C (arena_C (base_C (heap_MsSimpSolver_C s q))) ≠ 0) = ?xf"
    using solver_rep_arena[OF sr.simp_rep_base[OF r]]
    by (simp add: arena_rep_def heap_MsSolver_C_comp_reads)
  show ?thesis
    unfolding ms_simp_garbage_collect'_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal premises P for d ptr vs
    proof -
      let ?s1 = "heap_MsArena_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      let ?own = "ptr_val ptr"
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)" using P(2) by simp
      note sfa = stack_alloc_facts[OF al]
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using arena_stack_acquire[OF al, of vs] by simp_all
      have dps: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
      have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
        by (rule sr.simp_rep_frame[OF r A1(1)]) (use dps in blast)
      have v1: "IS_VALID(MsArena_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have sk1: "sskeep q s ?s1" by (rule sk_acq_MsArena_C[OF sskeep_refl[OF sd] P(2)])
      have fl1: "(extra_clause_field_C (heap_MsArena_C ?s1 (PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']))) ≠ 0) = ?xf"
      proof -
        have AR1: "arena_rep ?s1 (sar (bp q)) (ar ?c)" using solver_rep_arena[OF sr.simp_rep_base[OF conjunct1[OF r1]]] .
        show ?thesis unfolding base_arena_ptr using AR1 unfolding arena_rep_def by blast
      qed
      note INIT = runs_to_partial_runs_to_fuse[OF ms_arena_init'_sk[OF sk1]
                    runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF v1]]]
      show ?thesis
        apply (rule runs_to_weaken[OF INIT])
        subgoal premises Q for r2 s2
        proof -
          have rv: "r2 = Result ()" by (cases r2) (simp_all add: default_unit_def)
          have sk2: "sskeep q s s2" and i2: "arena_rep s2 ptr (empty_arena ?xf)" and af2: "arena_fp s2 ptr = ptr_span ptr"
            and f12: "lframe (ptr_span ptr) ?s1 s2" using Q fl1 by simp_all
          have ty2: "heap_typing s2 = d" using Q A1(2) by (auto simp: unchanged_typing_on_def equal_on_def fun_eq_iff)
          have L02: "lframe (ptr_span ptr) s s2" using lframe_trans[OF A1(1) f12] by simp
          have r2: "sr.simp_rep s2 q ss ∧ sr.ssfp s2 q = sr.ssfp s q"
            using sr.simp_rep_frame[OF conjunct1[OF r1] f12] dps r1 by auto
          note CU2 = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sk2]
                       ms_simp_cleanup_clauses'_spec[OF conjunct1[OF r2] _ aw ca]]
          show ?thesis
            unfolding rv
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF CU2])
            subgoal using ok .
            subgoal premises Q3 for r3 s3
            proof -
              have e3: "r3 = Result 1" and r3: "sr.simp_rep s3 q ?ss1" and st3: "simp_step q s2 s3" and sk3: "sskeep q s s3"
                using Q3 nf by simp_all
              obtain B3 where b3: "sfresh s2 (sr.ssfp s2 q) B3" "lframe (sr.ssfp s2 q ∪ B3) s2 s3"
                  "sr.ssfp s3 q ⊆ sr.ssfp s2 q ∪ B3"
                using st3 by (auto simp: simp_step_def)
              have a3: "arena_rep s3 ptr (empty_arena ?xf) ∧ arena_fp s3 ptr = arena_fp s2 ptr ∧ B3 ∩ arena_fp s3 ptr = {}"
                by (rule arena_rep_frame_sfresh[OF i2 b3(2) b3(1)]) (use dps r2 af2 in auto)
              have dps3: "ptr_span ptr ∩ sr.ssfp s3 q = {}" using b3(3) a3 af2 dps r2 by blast
              have ty3: "∀x∈ptr_span ptr. heap_typing s3 x = d x"
                using lframe_typing_out[OF b3(2)] dps r2 a3 af2 ty2 by blast
              have rb3: "solver_rep s3 (bp q) ?c1" by (rule sr.simp_rep_base[OF r3])
              have dt3: "arena_fp s3 ptr ∩ sfp s3 (bp q) = {}"
                using dps3 a3 af2 sr.sfp_ssfp[of s3 q] by blast
              have G3: "gstX (bp q) ptr ((ar c0)⦇a_xfield := ?xf⦈) {} id (empty_arena ?xf)
                          (c0⦇ar := gc_mark ((ar c0)⦇a_xfield := ?xf⦈) {} id ?own⦈) s3"
                unfolding gstX_def gc_mark_empty Sc0 c0c1
                using rb3 a3 dt3 relinvX_init[of ?S id ?xf] arc1 by (simp add: empty_arena_def)
              have G3': "gstX (bp q) ptr ?S {} id (empty_arena ?xf) ?c1 s3"
                using G3 unfolding gc_mark_empty Sc0 c0c1 .
              have dts3: "arena_fp s3 ptr ∩ sr.ssfp s3 q = {}" using dps3 a3 af2 by simp
              have G3s: "sgstX q ptr ?S {} id (empty_arena ?xf) ?ss1 s3"
                unfolding sgstX_def using r3 G3' dts3 sskeep_sdisj[OF sk3] by simp
              have nrS: "∀s∈set (a_slots ?S). ¬ s_reloced s"
                using swf_reloc_hyps(2)[OF sw1 refl] by (simp add: c0_def c1)
              have u1: "s_use_simp ?ss1" using on by (simp add: cleanup_eff_def occ_clean_all_eff_def)
              have nf1: "¬ failed (sb ?ss1)" using nf c1 by simp
              note SRon = runs_to_partial_runs_to_fuse[OF ms_simp_reloc_all'_sk[OF sk3]
                            ms_simp_reloc_all'_on[OF G3s aw nrS u1 nf1 sa]]
              show ?thesis
                unfolding e3
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF SRon])
                subgoal premises S4 for r4 s4
                proof -
                  have sk4: "sskeep q s s4" using S4 by blast
                  consider (sfail) "r4 = Result 0" "sgdead q ptr s3 s4"
                    | (sok) R1 ρ1 T1 where "r4 = Result 1" "sgstX q ptr ?S R1 ρ1 T1 (sren ?ss1 ?S R1 ρ1 ?own) s4"
                        "R1 = srefs ?ss1" "sgstep q ptr s3 {} s4"
                    using S4 by auto
                  then show ?thesis
                    proof cases
                      case sfail
                      have g4: "sr.SDead s4 q" "∃T'. arena_rep s4 ptr T'" "arena_fp s4 ptr ∩ sr.ssfp s4 q = {}"
                          "sgstep q ptr s3 {} s4"
                        using sfail(2) by (auto simp: sgdead_def)
                      obtain T' where g: "Dead s4 (bp q)" "arena_rep s4 ptr T'" "arena_fp s4 ptr ∩ sfp s4 (bp q) = {}"
                          "GC.tkeep ptr s3 s4"
                      proof
                        obtain ssd where "sr.simp_rep s4 q ssd" "failed (sb ssd)" using g4(1) by (auto simp: sr.SDead_def)
                        then show "Dead s4 (bp q)" by (auto intro: DeadI dest: sr.simp_rep_base)
                        show "arena_rep s4 ptr (SOME T'. arena_rep s4 ptr T')" using g4(2) by (rule someI_ex)
                        show "arena_fp s4 ptr ∩ sfp s4 (bp q) = {}" using g4(3) sr.sfp_ssfp[of s4 q] by blast
                        show "GC.tkeep ptr s3 s4" using g4(4) by (simp add: sgstep_def)
                      qed
                      obtain c' where cu: "solver_rep s4 (bp q) c'" "failed c'" using g(1) by (auto simp: Dead_def)
                      note REL = runs_to_partial_runs_to_fuse[OF ms_arena_release'_sk[OF sk4] ms_arena_release'_spec_tk[OF g(2)]]
                      show ?thesis
                        using sfail(1)
                        apply simp
                        apply runs_to_vcg
                        apply (rule runs_to_weaken[OF REL])
                        subgoal premises Q6 for r6 t6
                        proof -
                          have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                          have sk6: "sskeep q s t6" and fr6: "lframe (arena_fp s4 ptr) s4 t6" and k6: "GC.tkeep ptr s4 t6"
                            using Q6 by simp_all
                          have rt6: "solver_rep t6 (bp q) c' ∧ sfp t6 (bp q) = sfp s4 (bp q)"
                            by (rule solver_rep_frame[OF cu(1) fr6]) (use g(3) in blast)
                          have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                            using ty3 g(4) k6 by (auto simp: GC.tkeep_def)
                          have spu: "ptr_span ptr ⊆ arena_fp s4 ptr" by (rule arena_span_sub)
                          have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using rt6 g(3) spu by blast
                          have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule arena_stack_release_local[OF al tyt])
                          have rt7: "solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) c'"
                            using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 by blast
                          have sk7: "sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule sk_rel_MsArena_C[OF al sk6 sskeep_refl[OF sd]])
                          have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                          show ?thesis unfolding rv6
                            apply (simp only: case_exception_or_result_Result)
                            apply runs_to_vcg
                            using rvt sk7 rt7 cu(2) by (auto intro: DeadI)
                        qed
                        done
                  next
                    case sok
                    let ?ss4 = "sren ?ss1 ?S R1 ρ1 ?own"
                    have r4: "sr.simp_rep s4 q ?ss4" and da4: "arena_fp s4 ptr ∩ sr.ssfp s4 q = {}"
                      using sok(2) by (simp_all add: sgstX_def)
                    have ty4: "∀x∈ptr_span ptr. heap_typing s4 x = d x"
                      using ty3 sok(4) by (auto simp: sgstep_def GC.tkeep_def)
                    have sbe: "sb ?ss4 = c0⦇ar := gc_mark ?S R1 ρ1 ?own⦈" by (simp add: c0_def sren_def)
                    have G4: "gstX (bp q) ptr ?S R1 ρ1 T1 (c0⦇ar := gc_mark ?S R1 ρ1 ?own⦈) s4"
                      using sok(2) sbe by (simp add: sgstX_def)
                    note RA = runs_to_partial_runs_to_fuse[OF ms_solver_reloc_all'_sk[OF sk4]
                                ms_solver_reloc_all'_swf[OF sw1 Sc0[symmetric] G4]]
                    show ?thesis
                      unfolding sok(1)
                      apply (simp only: case_exception_or_result_Result)
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF RA])
                      subgoal premises Q5 for r5 t
                      proof -
                        consider (fail) "r5 = Result 0" "sskeep q s t" "gdead (bp q) ptr s4 t"
                          | (ok) R ρ T where "r5 = Result 1" "sskeep q s t"
                              "gstX (bp q) ptr ?S R ρ T
                                 ((gc_reloc (clean_all_eff c0) ρ T)⦇ar := gc_mark ?S R ρ ?own⦈) t"
                              "R = R1 ∪ db_refs c0" "gstep (bp q) ptr s4 {} t" "∀x∈R1. ρ x = ρ1 x"
                          using Q5 by auto
                        then show ?thesis
                    proof cases
                      case fail
                      obtain T' where g: "Dead t (bp q)" "arena_rep t ptr T'" "arena_fp t ptr ∩ sfp t (bp q) = {}"
                          "gstep (bp q) ptr s4 {} t"
                        using fail(3) by (auto simp: gdead_def)
                      obtain c' where cu: "solver_rep t (bp q) c'" "failed c'" using g(1) by (auto simp: Dead_def)
                      note REL = runs_to_partial_runs_to_fuse[OF ms_arena_release'_sk[OF fail(2)] ms_arena_release'_spec_tk[OF g(2)]]
                      show ?thesis
                        using fail(1)
                        apply simp
                        apply runs_to_vcg
                        apply (rule runs_to_weaken[OF REL])
                        subgoal premises Q6 for r6 t6
                        proof -
                          have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                          have sk6: "sskeep q s t6" and fr6: "lframe (arena_fp t ptr) t t6" and k6: "GC.tkeep ptr t t6"
                            using Q6 by simp_all
                          have rt6: "solver_rep t6 (bp q) c' ∧ sfp t6 (bp q) = sfp t (bp q)"
                            by (rule solver_rep_frame[OF cu(1) fr6]) (use g(3) in blast)
                          have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                            using ty4 g(4) k6 by (auto simp: gstep_def GC.tkeep_def)
                          have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                          have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using rt6 g(3) spu by blast
                          have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule arena_stack_release_local[OF al tyt])
                          have rt7: "solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) (bp q) c'"
                            using solver_rep_frame[OF conjunct1[OF rt6] lr] dt6 by blast
                          have sk7: "sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
                            by (rule sk_rel_MsArena_C[OF al sk6 sskeep_refl[OF sd]])
                          have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                          show ?thesis unfolding rv6
                            apply (simp only: case_exception_or_result_Result)
                            apply runs_to_vcg
                            using rvt sk7 rt7 cu(2) by (auto intro: DeadI)
                        qed
                        done
                        next
                      case ok
                      let ?cR = "gc_reloc (clean_all_eff c0) ρ T"
                      let ?cu = "?cR⦇ar := gc_mark (?S) R ρ ?own⦈"
                      have g: "solver_rep t (bp q) ?cu" "arena_rep t ptr T" "relinvX (?S) R ρ T"
                        "arena_fp t ptr ∩ sfp t (bp q) = {}" "a_xfield T = a_xfield (?S)"
                        using ok(3) by (simp_all add: gstX_def)
                      have au: "arena_rep t (sar (bp q)) (ar ?cu)" by (rule solver_rep_arena[OF g(1)])
                      have spu: "ptr_span ptr ⊆ arena_fp t ptr" by (rule arena_span_sub)
                      have dmv: "ptr_span ptr ∩ arena_fp t (sar (bp q)) = {}"
                        using g(4) spu solver_arena_fp_sfp[of t "bp q"] by blast
                      note MV = runs_to_partial_runs_to_fuse[OF ms_arena_move'_sk[OF ok(2)]
                                  runs_to_partial_runs_to_fuse[OF ms_arena_move'_tk[OF au dmv] ms_arena_move'_solver[OF g(1) g(2) g(4)]]]
                      have hkR: "hooks ?cR = hooks ?c"
                      proof -
                        obtain W where W: "clean_all_eff c0 = c0⦇cst.wl := W, dirties := []⦈" using clean_all_swf(3)[OF sw1] by blast
                        show ?thesis using W c1 by (simp add: c0_def)
                      qed
                      have fin: "root_ptr_valid (heap_typing t6) ptr ∧
                          sskeep q s (heap_MsArena_C.stack_ptr_release 1 ptr t6) ∧
                          sr.simp_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) q (?ss4⦇sb := ?cR⦈)"
                        if mv: "sskeep q s t6 ∧ GC.tkeep ptr t t6 ∧ solver_rep t6 (bp q) (?cu⦇ar := T⦈) ∧
                          arena_rep t6 ptr (empty_arena (a_xfield T)) ∧
                          arena_fp t6 ptr = ptr_span ptr ∧ lframe (sfp t (bp q) ∪ arena_fp t ptr) t t6 ∧
                          sfp t6 (bp q) ⊆ sfp t (bp q) ∪ (arena_fp t ptr - ptr_span ptr)" for t6
                      proof -
                        let ?t7 = "heap_MsArena_C.stack_ptr_release 1 ptr t6"
                        have e: "?cu⦇ar := T⦈ = ?cR" by (simp add: gc_reloc_def)
                        have rt6: "solver_rep t6 (bp q) ?cR" using mv e by simp
                        have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
                          using ty4 ok(5) mv by (auto simp: gstep_def GC.tkeep_def)
                        have dt6: "ptr_span ptr ∩ sfp t6 (bp q) = {}" using mv g(4) spu by blast
                        have lr: "lframe (ptr_span ptr) t6 ?t7" by (rule arena_stack_release_local[OF al tyt])
                        have rt7: "solver_rep ?t7 (bp q) ?cR ∧ sfp ?t7 (bp q) = sfp t6 (bp q)"
                          using solver_rep_frame[OF rt6 lr] dt6 by blast
                        have sk7: "sskeep q s ?t7" by (rule sk_rel_MsArena_C[OF al conjunct1[OF mv] sskeep_refl[OF sd]])
                        obtain B4 where b4: "sfresh s4 (sfp s4 (bp q) ∪ arena_fp s4 ptr) B4"
                            "lframe (sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4 ∪ {}) s4 t"
                            "sfp t (bp q) ∪ arena_fp t ptr ⊆ sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4"
                          using ok(5) by (auto simp: gstep_def)
                        have dA: "(sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4) ∩ sr.sofp s4 q = {}"
                          by (rule frame_sfresh_disj[OF b4(1)])
                             (use sr.simp_rep_sofp_sfp[OF r4] da4 sr.sofp_ssfp[of s4 q] sr.simp_rep_typed[OF r4] sr.simp_rep_stack_disj[OF r4] in auto)
                        have L: "lframe (sfp s4 (bp q) ∪ arena_fp s4 ptr ∪ B4) s4 ?t7"
                          by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF b4(2) conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF mv]]]]]]] lr]])
                             (use b4(3) arena_span_sub[of ptr s4] spu in auto)
                        have bd: "sfp ?t7 (bp q) ∩ sr.sofp s4 q = {}" using rt7 mv b4(3) dA by blast
                        have sd7: "ssded q s4 ?t7" by (rule ssded_sym_trans[OF sskeep_ssded[OF sk4] sskeep_ssded[OF sk7]])
                        have hk: "coll_hook (hooks ?cR) ≠ 0 ⟶ coll_ctx (hooks ?cR) = ptr_val q"
                          using sr.simp_rep_ctx[OF r] hkR by simp
                        note K = sr.simp_rep_keep[OF r4 L dA conjunct1[OF rt7] bd sd7 hk]
                        have rvt: "root_ptr_valid (heap_typing t6) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                        show ?thesis using K rvt sk7 by simp
                      qed
                      have ag: "∀y∈srefs ?ss1. ρ y = ρ1 y" using ok(6) sok(3) by simp
                      have rel: "relinvX ((ar c0)⦇a_xfield := ?xf⦈) (srefs ?ss1 ∪ db_refs c0) ρ T ∧ a_xfield T = ?xf"
                        using g(3,5) ok(4) sok(3) by (simp add: Sc0)
                      have fin': "(?ss4⦇sb := ?cR⦈) = (srn ?ss1 ρ)⦇sb := ?cR⦈" by (rule sren_srn[OF ag])
                      show ?thesis
                        using ok(1)
                        supply ms_report_garbage_collection'_spec[THEN iffD2, runs_to_vcg] ms_wrap_int'_Some[simp]
                        apply (simp only: base_arena_ptr)
                        apply simp
                        apply runs_to_vcg
                        subgoal using sdisj_valid[OF sskeep_sdisj[OF ok(2)]] by simp
                        subgoal by (rule arena_rep_valid[OF g(2)])
                        subgoal by (rule runs_to_weaken[OF MV[folded base_arena_ptr]]) (use fin rel fin' in ‹auto simp: default_unit_def›)
                        subgoal by (rule runs_to_weaken[OF MV[folded base_arena_ptr]]) (use fin rel fin' in ‹auto simp: default_unit_def›)
                        done
                        qed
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
    done
qed

text ‹The same collection as the C calls it through the collect hook.›
corollary ms_solver_garbage_collect'_on:
  assumes r: "sr.simp_rep s q ss" and on: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and sa: "srefs (cleanup_eff ss) ⊆ arefs (ar (sb ss))"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  defines "c0 ≡ (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T. sr.simp_rep t q ((srn (cleanup_eff ss) ρ)⦇sb := gc_reloc (clean_all_eff c0) ρ T⦈) ∧
         relinvX ((ar c0)⦇a_xfield := a_xfield (ar (sb ss))⦈) (srefs (cleanup_eff ss) ∪ db_refs c0) ρ T ∧
         a_xfield T = a_xfield (ar (sb ss)))))⦄"
  unfolding c0_def
  by (rule ms_solver_garbage_collect'_hook[OF r nf h hn ms_simp_garbage_collect'_on[OF r on nf sd ok sw sa]])

end
