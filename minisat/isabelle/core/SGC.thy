(* SIMP_PLAN WP4 class (c), SGC: garbage collection in the simplifier phase.

   The core relocation proofs (Arena.thy ms_arena_reloc'_spec, Solver_Arena_Ops
   ms_arena_reloc'_spec2 / _solver / _cvec / _wl, GC.thy, GC2.thy) assume
   - a source arena with arena_wf (no slack, xfield consistent), and
   - a target arena without the extra clause field (relinv: not a_xfield T,
     copies are gc_copy).
   Neither holds in the simplifier phase:
   - the source arena has slack (arena_wf', finding SR1), and on the
     turn-off path (minisat_simp.c:778) extra_clause_field is cleared
     *before* the final collection, so the slots keep c_xtra = True while
     a_xfield = False: not even arena_wf' holds.  The relocation code reads
     only the slot references, the literals, learnt flag, mark and activity,
     so the copies below assume only arena_wfx (arena_wf' up to the value of
     the a_xfield flag);
   - ms_simp_garbage_collect relocates into a target with the extra field
     (ms_arena_init(&target, base.arena.extra_clause_field)), so copies carry
     the abstraction: relinvX (copies are reloc_cl T, i.e. with
     alloc_x T learnt), which is relinv when not a_xfield T.

   Every lemma <name>_x below is a copy of the heap-theory lemma <name> (file
   given in the text) with these two generalisations; the proofs are the
   originals with the arena_wf-lemmas replaced by their _x versions. *)
theory SGC
  imports "MiniSat_AC2.GC2" Arena_Wf2 "../theories/Simp_State"
begin

section ‹Arena well-formedness up to the extra-field flag›

definition arena_wfx :: "arena_abs ⇒ bool" where
  "arena_wfx A ⟷ (∃x. arena_wf' (A⦇a_xfield := x⦈))"

lemma arena_xf_upd[simp]:
  "arefs (A⦇a_xfield := x⦈) = arefs A" "aidx (A⦇a_xfield := x⦈) = aidx A"
  "aclause (A⦇a_xfield := x⦈) = aclause A" "alive (A⦇a_xfield := x⦈) = alive A"
  "aslot (A⦇a_xfield := x⦈) = aslot A"
  by (simp_all add: arefs_def aidx_def aclause_def alive_def aslot_def fun_eq_iff)

lemma arena_wf'_wfx: "arena_wf' A ⟹ arena_wfx A"
  unfolding arena_wfx_def by (rule exI[of _ "a_xfield A"]) simp

lemma arena_wf_wfx: "arena_wf A ⟹ arena_wfx A"
  by (rule arena_wf'_wfx[OF arena_wf_w2])

lemma arena_wfxE:
  assumes "arena_wfx A" obtains x where "arena_wf' (A⦇a_xfield := x⦈)"
  using assms unfolding arena_wfx_def by blast

lemma arena_wfx_xf[simp]: "arena_wfx (A⦇a_xfield := x⦈) ⟷ arena_wfx A"
  unfolding arena_wfx_def by simp

lemma arena_ref_mono_x:
  assumes "arena_wfx A" "j < k" "k < length (a_slots A)"
  shows "unat (s_ref (a_slots A ! j)) < unat (s_ref (a_slots A ! k))"
  using assms(1) by (rule arena_wfxE) (use arena_ref_mono_w2 assms(2,3) in fastforce)

lemma arena_refs_distinct_x: "arena_wfx A ⟹ distinct (map s_ref (a_slots A))"
  by (erule arena_wfxE) (drule arena_refs_distinct_w2, simp)

lemma aidx_props_x:
  assumes "arena_wfx A" "r ∈ arefs A"
  shows "aidx A r < length (a_slots A)" "s_ref (a_slots A ! aidx A r) = r"
  using assms(1) by (rule arena_wfxE; use aidx_props_w2 assms(2) in fastforce)+

lemma aidx_eq_x:
  assumes "arena_wfx A" "j < length (a_slots A)" "s_ref (a_slots A ! j) = r"
  shows "aidx A r = j"
  using assms(1) by (rule arena_wfxE) (use aidx_eq_w2 assms(2,3) in fastforce)

section ‹The source arena during relocation (copies from GC.thy)›

lemma gc_mark_xf: "(gc_mark S R ρ own)⦇a_xfield := x⦈ = gc_mark (S⦇a_xfield := x⦈) R ρ own"
  by (simp add: gc_mark_def)

lemma gc_mark_wf': "arena_wf' (gc_mark S R ρ own) ⟷ arena_wf' S"
  by (simp add: arena_wf'_def gc_mark_def comp_def filter_map take_map)

lemma gc_mark_wfx[simp]: "arena_wfx (gc_mark S R ρ own) ⟷ arena_wfx S"
  unfolding arena_wfx_def gc_mark_xf gc_mark_wf' ..

lemma gc_mark_aclause_x[simp]: "arena_wfx S ⟹ r ∈ arefs S ⟹ aclause (gc_mark S R ρ own) r = aclause S r"
  using aidx_props_x[of S r] by (simp add: aclause_def gc_mark_slots)

lemma gc_mark_aslot_x:
  "arena_wfx S ⟹ r ∈ arefs S ⟹ aslot (gc_mark S R ρ own) r = gmk R ρ own (aslot S r)"
  using aidx_props_x[of S r] by (simp add: aslot_def gc_mark_slots)

lemma gc_mark_reloced_x:
  assumes "arena_wfx S" "r ∈ arefs S" "∀s∈set (a_slots S). ¬ s_reloced s"
  shows "s_reloced (aslot (gc_mark S R ρ own) r) ⟷ r ∈ R"
    "r ∈ R ⟹ s_reloc (aslot (gc_mark S R ρ own) r) = ρ r ∧ s_owner (aslot (gc_mark S R ρ own) r) = own"
    "s_cl (aslot (gc_mark S R ρ own) r) = aclause S r"
  using aidx_props_x[OF assms(1,2)] assms(3) nth_mem[of "aidx S r" "a_slots S"]
  unfolding gc_mark_aslot_x[OF assms(1,2)] by (auto simp: gmk_def aslot_def aclause_def)

lemma gc_mark_step_x:
  assumes wf: "arena_wfx S" and r: "r ∈ arefs S" and nr: "r ∉ R"
  shows "reloc_src (gc_mark S R ρ own) r n own = gc_mark S (insert r R) (ρ(r := n)) own"
proof -
  note A = aidx_props_x[OF wf r]
  have d: "distinct (map s_ref (a_slots S))" by (rule arena_refs_distinct_x[OF wf])
  have "(map (gmk R ρ own) (a_slots S))[aidx S r := (gmk R ρ own (a_slots S ! aidx S r))⦇s_reloced := True, s_reloc := n, s_owner := own⦈]
        = map (gmk (insert r R) (ρ(r := n)) own) (a_slots S)"
  proof (rule nth_equalityI)
    fix j assume j: "j < length ((map (gmk R ρ own) (a_slots S))[aidx S r := (gmk R ρ own (a_slots S ! aidx S r))⦇s_reloced := True, s_reloc := n, s_owner := own⦈])"
    then have j': "j < length (a_slots S)" by simp
    show "((map (gmk R ρ own) (a_slots S))[aidx S r := (gmk R ρ own (a_slots S ! aidx S r))⦇s_reloced := True, s_reloc := n, s_owner := own⦈]) ! j
          = map (gmk (insert r R) (ρ(r := n)) own) (a_slots S) ! j"
    proof (cases "j = aidx S r")
      case True then show ?thesis using A nr j' by (simp add: gmk_def)
    next
      case False
      have "s_ref (a_slots S ! j) ≠ r"
        using False A j' d by (metis distinct_map_nth_inj[OF d])
      then show ?thesis using False j' by (simp add: gmk_def)
    qed
  qed simp
  then show ?thesis using A by (simp add: reloc_src_def gc_mark_slots)
qed

section ‹The target arena, with or without the extra field›

text ‹‹relinv› (GC.thy) with copies ‹reloc_cl T› (‹Arena.thy›): the
  abstraction is recomputed when ‹T› has the extra field.›
definition relinvX :: "arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒ bool" where
  "relinvX S R ρ T ⟷ arena_wf T ∧ (∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s) ∧
     inj_on ρ R ∧ ρ ` R = arefs T ∧ (∀r∈R. aclause T (ρ r) = reloc_cl T (aclause S r))"

lemma relinv_relinvX: "relinv S R ρ T ⟷ relinvX S R ρ T ∧ ¬ a_xfield T"
  unfolding relinv_def relinvX_def using reloc_cl_gc_copy[of T] by auto

lemma reloc_cl_xf: "a_xfield T' = a_xfield T ⟹ reloc_cl T' = reloc_cl T"
  by (simp add: reloc_cl_def alloc_x_def fun_eq_iff)

lemma relinvX_init: "relinvX S {} ρ (empty_arena x)"
  using arena_wf_empty[of x] by (simp add: relinvX_def empty_arena_def arefs_def)

lemma relinvX_step:
  assumes I: "relinvX S R ρ T" and r: "r ∉ R"
    and ok: "alloc_ok T (c_lits (aclause S r)) (c_learnt (aclause S r))"
  shows "relinvX S (insert r R) (ρ(r := of_nat (a_words T))) (reloc_tgt T (aclause S r))"
proof -
  let ?n = "of_nat (a_words T) :: 32 word"
  let ?T' = "reloc_tgt T (aclause S r)"
  have T: "arena_wf T" "∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s"
    "inj_on ρ R" "ρ ` R = arefs T" "∀r∈R. aclause T (ρ r) = reloc_cl T (aclause S r)"
    using I by (simp_all add: relinvX_def)
  note F = reloc_tgt_facts[OF T(1) ok]
  have nf: "?n ∉ arefs T" by (rule new_ref_fresh[OF T(1)])
  have im: "(ρ(r := ?n)) ` R = ρ ` R" using r by (auto simp: image_def)
  have rc: "reloc_cl ?T' = reloc_cl T" by (rule reloc_cl_xf) (simp add: reloc_tgt_slots)
  show ?thesis unfolding relinvX_def rc
  proof (intro conjI)
    show "arena_wf ?T'" by (rule arena_wf_reloc_tgt[OF T(1) ok])
    show "∀s∈set (a_slots ?T'). ¬ s_freed s ∧ ¬ s_reloced s" by (rule F(4)[OF T(2)])
    have inR: "⋀r'. r' ∈ R ⟹ ρ r' ∈ arefs T" using T(4) by blast
    show "inj_on (ρ(r := ?n)) (insert r R)"
    proof (rule inj_onI)
      fix x y assume x: "x ∈ insert r R" and y: "y ∈ insert r R" and e: "(ρ(r := ?n)) x = (ρ(r := ?n)) y"
      show "x = y"
      proof (cases "x = r"; cases "y = r")
        assume "x ≠ r" "y ≠ r"
        then show ?thesis using x y e inj_onD[OF T(3)] by auto
      next
        assume "x = r" "y ≠ r"
        then show ?thesis using y e inR[of y] nf by auto
      next
        assume "x ≠ r" "y = r"
        then show ?thesis using x e inR[of x] nf by auto
      qed simp
    qed
    have "(ρ(r := ?n)) ` insert r R = insert ?n (ρ ` R)" by (simp only: image_insert fun_upd_same im)
    then show "(ρ(r := ?n)) ` insert r R = arefs ?T'" using T(4) F(1) by simp
    show "∀r'∈insert r R. aclause ?T' ((ρ(r := ?n)) r') = reloc_cl T (aclause S r')"
    proof
      fix r' assume r': "r' ∈ insert r R"
      show "aclause ?T' ((ρ(r := ?n)) r') = reloc_cl T (aclause S r')"
      proof (cases "r' = r")
        case True then show ?thesis using F(3) by simp
      next
        case False
        then have "r' ∈ R" using r' by simp
        then show ?thesis using False F(2)[OF inR] T(5) by simp
      qed
    qed
  qed
qed

text ‹Key output (2): the target of a relocation is compact (every slot
  occupies exactly the words of its clause), as needed by
  ‹simp_wf_turn_off›.›
lemma relinvX_compact: "relinvX S R ρ T ⟹ arena_compact T"
  unfolding relinvX_def arena_wf_compact by blast


section ‹Arena access under ‹arena_wfx› (copies of the Arena_Wf2 / Arena.thy lemmas)›

text ‹Copy of ‹arena_index'_spec_w2› (Arena_Wf2.thy).›
lemma arena_index'_spec_x:
  assumes rep: "arena_rep s a A" and wf: "arena_wfx A"
  shows "arena_index' a r s = Some (if r ∈ arefs A then of_nat (aidx A r) else 0xFFFFFFFFFFFFFFFF)"
proof -
  let ?n = "length (a_slots A)"
  let ?R = "λk. s_ref (a_slots A ! k)"
  have cnt: "unat (count_C (heap_MsArena_C s a)) = ?n" using arena_rep_count[OF rep] by simp
  have cap: "?n ≤ unat (MsArena_C.capacity_C (heap_MsArena_C s a))" by (rule arena_rep_cap[OF rep])
  have va: "IS_VALID(MsArena_C) s a" by (rule arena_rep_valid[OF rep])
  have vc: "⋀w::64 word. unat w < ?n ⟹ IS_VALID(MsAllocation_C) s (aslots s a +⇩p uint w)"
    using arena_cell_valid[OF rep] cap by (simp only: uint_nat)
  have rc: "⋀w::64 word. unat w < ?n ⟹
      MsAllocation_C.reference_C (heap_MsAllocation_C s (aslots s a +⇩p uint w)) = ?R (unat w)"
    using arena_slot_ref[OF rep] by (simp only: uint_nat)
  have mono: "⋀j k. j < k ⟹ k < ?n ⟹ unat (?R j) < unat (?R k)" by (rule arena_ref_mono_x[OF wf])
  have nlt: "?n < 2 ^ 64" using cnt unat_lt2p[of "count_C (heap_MsArena_C s a)"] by simp
  define I where "I = (λ(hi::64 word, lo::64 word) (t::lifted_globals). t = s ∧ lo ≤ hi ∧ unat hi ≤ ?n ∧
       (∀k<unat lo. unat (?R k) < unat r) ∧ (∀k. unat hi ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)))"
  define v0 where "v0 = (if r ∈ arefs A then of_nat (aidx A r) else (0xFFFFFFFFFFFFFFFF :: 64 word))"
  have fin: "⋀hi lo. I (hi, lo) s ⟹ ¬ lo < hi ⟹
      (if lo < count_C (heap_MsArena_C s a) ∧
          MsAllocation_C.reference_C (heap_MsAllocation_C s (aslots s a +⇩p uint lo)) = r
       then lo else 0xFFFFFFFFFFFFFFFF) = v0"
  proof -
    fix hi lo assume i: "I (hi, lo) s" and nl: "¬ lo < hi"
    have lh: "lo = hi" using i nl by (simp add: I_def)
    have lt: "(lo < count_C (heap_MsArena_C s a)) = (unat lo < ?n)" using cnt by (simp add: word_less_nat_alt)
    show "?thesis hi lo"
    proof (cases "unat lo < ?n ∧ ?R (unat lo) = r")
      case True
      then have "r ∈ arefs A" by (auto simp: arefs_def)
      moreover have "aidx A r = unat lo" using aidx_eq_x[OF wf] True by blast
      ultimately show ?thesis using True lt rc[of lo] by (simp add: v0_def)
    next
      case False
      have "r ∉ arefs A"
      proof
        assume "r ∈ arefs A"
        then obtain j where j: "j < ?n" "?R j = r" by (auto simp: arefs_def in_set_conv_nth)
        have "¬ j < unat lo" using i j lh by (auto simp: I_def)
        moreover have "unat r ≤ unat (?R (unat lo))" if "unat lo < ?n" using i lh that by (auto simp: I_def)
        ultimately show False using False j mono[of "unat lo" j]
          by (cases "j = unat lo") fastforce+
      qed
      then show ?thesis using False lt rc[of lo] by (auto simp: v0_def)
    qed
  qed
  have "gets_the (arena_index' a r) ∙ s ⦃λx t. x = Result v0⦄"
    unfolding arena_index'_def
    apply (simp only: TypeStrengthen.gets_the_obind TypeStrengthen.gets_the_oguard TypeStrengthen.gets_the_ogets
                      Refines_Spec.gets_the_ocondition Refines_Spec.gets_the_oreturn gets_the_whileLoop[symmetric]
                      prod.case_distrib[where h=gets_the])
    apply runs_to_vcg
     apply (rule va)
    apply (rule runs_to_whileLoop[where I="λr t. ∃v. r = Result v ∧ I v t" and
                                        R="measure (λ((hi, lo), t). unat hi - unat lo)"])
    subgoal by simp
    subgoal using cnt by (simp add: I_def)
    subgoal premises q for v t
    proof -
      obtain hi lo where v: "v = (hi, lo)" by (cases v)
      have i: "I (hi, lo) t" and nl: "¬ lo < hi" using q v by auto
      have ts: "t = s" using i by (simp add: I_def)
      have lh: "lo = hi" using i nl by (simp add: I_def)
      have hn: "unat hi ≤ ?n" using i by (simp add: I_def)
      show ?thesis
        unfolding v ts
        apply (simp only: prod.case Result_eq_Result simp_thms all_simps Result_eq_Exception)
        apply (rule conjI)
         apply runs_to_vcg
         using va vc[of lo] cnt lh hn fin[of hi lo] i nl ts apply (auto simp: word_less_nat_alt)
        done
    qed
    subgoal by simp
    subgoal premises q for v t
    proof -
      obtain hi lo where v: "v = (hi, lo)" by (cases v)
      have i: "I (hi, lo) t" and lt: "lo < hi" using q v by auto
      have ts: "t = s" using i by (simp add: I_def)
      have hn: "unat hi ≤ ?n" and lo_r: "∀k<unat lo. unat (?R k) < unat r"
        and hi_r: "∀k. unat hi ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)" using i by (auto simp: I_def)
      let ?m = "lo + (hi - lo) div 2"
      have um: "unat ?m = unat lo + (unat hi - unat lo) div 2" by (rule unat_mid[OF lt])
      have ult: "unat lo < unat hi" using lt by (simp add: word_less_nat_alt)
      have mh: "unat ?m < unat hi" using um ult by simp
      have mn: "unat ?m < ?n" using mh hn by simp
      have m1: "unat (?m + 1) = Suc (unat ?m)"
        using mh unat_lt2p[of hi] by (subst unat_add_lem[THEN iffD1]) simp_all
      have case1: "unat (?R (unat ?m)) < unat r ⟹ I (hi, ?m + 1) s"
      proof -
        assume c: "unat (?R (unat ?m)) < unat r"
        have "∀k<unat (?m + 1). unat (?R k) < unat r"
        proof (intro allI impI)
          fix k assume "k < unat (?m + 1)"
          then have k: "k ≤ unat ?m" using m1 by simp
          show "unat (?R k) < unat r"
          proof (cases "k = unat ?m")
            case True then show ?thesis using c by simp
          next
            case False then have "k < unat ?m" using k by simp
            then show ?thesis using mono[of k "unat ?m"] mn c by simp
          qed
        qed
        then show ?thesis unfolding I_def using hn hi_r m1 mh by (simp add: word_le_nat_alt)
      qed
      have case2: "¬ unat (?R (unat ?m)) < unat r ⟹ I (?m, lo) s"
      proof -
        assume c: "¬ unat (?R (unat ?m)) < unat r"
        have "∀k. unat ?m ≤ k ⟶ k < ?n ⟶ unat r ≤ unat (?R k)"
        proof (intro allI impI)
          fix k assume k: "unat ?m ≤ k" "k < ?n"
          show "unat r ≤ unat (?R k)"
          proof (cases "k = unat ?m")
            case True then show ?thesis using c by simp
          next
            case False then have "unat ?m < k" using k by simp
            then show ?thesis using mono[of "unat ?m" k] k c by simp
          qed
        qed
        then show ?thesis unfolding I_def using lo_r um mn by (simp add: word_le_nat_alt)
      qed
      have dec: "unat hi - Suc (unat lo + (unat hi - unat lo) div 2) < unat hi - unat lo"
        using ult mh um by linarith
      show ?thesis
        unfolding v ts
        apply (simp only: prod.case)
        apply runs_to_vcg
        using va vc[of ?m] mn case1 case2 rc[of ?m] m1 mh um ult dec
        by (auto simp: word_less_nat_alt)
    qed
    done
  then show ?thesis by (simp add: runs_to_gets_the_iff v0_def)
qed

text ‹Copy of ‹arena_idx_facts_w2› (Arena_Wf2.thy).›
lemma arena_idx_facts_x:
  assumes rep: "arena_rep s a A" and wf: "arena_wfx A" and r: "r ∈ arefs A"
  shows "uint (word_of_nat (aidx A r) :: 64 word) = int (aidx A r)"
        "(word_of_nat (aidx A r) :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF"
        "IS_VALID(MsAllocation_C) s (acell s a (aidx A r))"
        "aidx A r < length (a_slots A)"
proof -
  have i: "aidx A r < length (a_slots A)" by (rule aidx_props_x(1)[OF wf r])
  have b: "aidx A r < 2 ^ 63" using i arena_count_bound[OF rep] by simp
  show "uint (word_of_nat (aidx A r) :: 64 word) = int (aidx A r)" using b by (simp add: uint_of_nat64)
  show "(word_of_nat (aidx A r) :: 64 word) ≠ 0xFFFFFFFFFFFFFFFF" using b by (rule of_nat64_ne_max)
  show "IS_VALID(MsAllocation_C) s (acell s a (aidx A r))"
    using arena_cell_valid[OF rep] arena_rep_cap[OF rep] i by simp
  show "aidx A r < length (a_slots A)" by (rule i)
qed

text ‹Copy of ‹ms_arena_get'_spec_w2› (Arena_Wf2.thy).›
lemma ms_arena_get'_spec_x:
  assumes rep: "arena_rep s a A" and wf: "arena_wfx A"
  shows "ms_arena_get' a r s = Some (if r ∈ arefs A then cpt s a A r else NULL)"
  using arena_idx_facts_x[OF rep wf] arena_rep_valid[OF rep]
  by (auto simp: ms_arena_get'_def arena_index'_spec_x[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def cpt_def)

text ‹Copy of ‹ms_arena_get_const'_spec_w2› (Arena_Wf2.thy).›
lemma ms_arena_get_const'_spec_x:
  assumes rep: "arena_rep s a A" and wf: "arena_wfx A"
  shows "ms_arena_get_const' a r s = Some (if r ∈ arefs A then cpt s a A r else NULL)"
  using arena_idx_facts_x[OF rep wf] arena_rep_valid[OF rep]
  by (auto simp: ms_arena_get_const'_def arena_index'_spec_x[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def cpt_def)

text ‹Copy of ‹ms_arena_relocated'_spec_w2› (Arena_Wf2.thy).›
lemma ms_arena_relocated'_spec_x:
  assumes rep: "arena_rep s a A" and wf: "arena_wfx A"
  shows "ms_arena_relocated' a r s =
           Some (if r ∈ arefs A ∧ s_reloced (a_slots A ! aidx A r) then 1 else 0)"
  using arena_idx_facts_x[OF rep wf] arena_rep_valid[OF rep] arena_slot_fields[OF rep, of "aidx A r"]
  by (auto simp: ms_arena_relocated'_def arena_index'_spec_x[OF rep wf] obind_def ocondition_def oguard_def
                 ogets_def oreturn_def K_def slot_fields_def)

text ‹Copy of ‹ms_arena_reloc'_spec› (Arena.thy).›
lemma ms_arena_reloc'_spec_x:
  assumes rs: "arena_rep s src S" and wfs: "arena_wfx S" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
  assumes vr: "IS_VALID(32 word) s ref"
  assumes dst: "src ≠ tgt ⟹ arena_fp s src ∩ arena_fp s tgt = {}"
  assumes dr: "ptr_span ref ∩ (arena_fp s src ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' src ref tgt ∙ s ⦃reloc_post s src S tgt T ref⦄"
proof (cases "src = tgt")
  case True
  then show ?thesis unfolding ms_arena_reloc'_def by runs_to_vcg (simp add: reloc_post_def)
next
  case ne: False
  let ?r0 = "heap_w32 s ref"
  have ai: "arena_index' src ?r0 s = Some (if ?r0 ∈ arefs S then of_nat (aidx S ?r0) else 0xFFFFFFFFFFFFFFFF)"
    by (rule arena_index'_spec_x[OF rs wfs])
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
      apply (simp add: reloc_post_def ne False)
      done
  next
    case True
    note ix = arena_idx_facts_x[OF rs wfs True]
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
      subgoal using sf pv[of _ tgt] by (auto simp: reloc_post_def asl True ne slot_fields_def)
      subgoal
        apply (rule exI[of _ "if s_reloc ?sl ∈ arefs T then cpt s tgt T (s_reloc ?sl) else NULL"])
        using sf cpt_nn ms_arena_get_const'_spec[OF rt wft, of "s_reloc ?sl"]
        apply (cases "s_reloc ?sl ∈ arefs T")
         apply (simp_all add: slot_fields_def)
         apply runs_to_vcg
         apply (simp add: reloc_post_def asl True ne pv)
        apply runs_to_vcg
        apply (simp add: reloc_post_def asl True ne pv)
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
                "heap_w32 t2 ptr = of_nat (a_words T)" "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing ?s1 x"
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
                by (auto simp: reloc_post_def asl True ne nre)
            next
              case ok
              let ?T1 = "aalloc T ?L ?lr" let ?n = "length (a_slots T)" let ?rr = "of_nat (a_words T) :: 32 word"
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
                             reloc_post s src S tgt T ref (Result 1) (heap_w32.stack_ptr_release 1 ptr u6)"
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
                    show ?thesis
                      using root_ptr_valid_cong[OF rvd ty6] ok(2) Rt Rs wref fps lR sfB fpt
                      unfolding reloc_post_def asl by (simp add: True ne nre) blast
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

text ‹Copy of ‹ms_arena_reloc'_spec2› (Solver_Arena_Ops.thy).›
lemma ms_arena_reloc'_spec2_x:
  assumes rs: "arena_rep s src S" and wfs: "arena_wfx S" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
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
    by (rule arena_index'_spec_x[OF rs wfs])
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
    note ix = arena_idx_facts_x[OF rs wfs True]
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
                "heap_w32 t2 ptr = of_nat (a_words T)" "∀x∈ptr_span ptr. heap_typing t2 x = heap_typing ?s1 x"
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
              let ?T1 = "aalloc T ?L ?lr" let ?n = "length (a_slots T)" let ?rr = "of_nat (a_words T) :: 32 word"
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

text ‹Copy of ‹ms_arena_reloc'_solver› (Solver_Arena_Ops.thy).›
lemma ms_arena_reloc'_solver_x:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wfx (ar cs)"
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
          (∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
               solver_rep u p (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (a_words T)) (ptr_val tgt)⦈) ∧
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
    apply (rule runs_to_weaken[OF ms_arena_reloc'_spec2_x[OF ar wfs rt wft vr _ dr]])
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
                     (∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
                          arena_rep u tgt (reloc_tgt T (s_cl ?sl)) ∧
                          arena_rep u (sar p) (reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)) ∧
                          arena_fp u (sar p) = arena_fp s (sar p) ∧
                          (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧
                               sfresh s (arena_fp s tgt) B ∧ arena_fp u tgt ⊆ arena_fp s tgt ∪ B))) ∨
                  (r = Result 0 ∧ arena_rep t tgt T ∧ arena_fp t tgt = arena_fp s tgt ∧ (∃B. lframe B s t ∧ sfresh s {} B))"
          using D ne a by blast
        then show "(r = Result 1 ∧ alloc_ok T (c_lits (s_cl ?sl)) (c_learnt (s_cl ?sl)) ∧
             arena_rep t tgt (reloc_tgt T (s_cl ?sl)) ∧
             (∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
                  solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈) ∧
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
             and tu: "t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u"
             and ut: "arena_rep u tgt (reloc_tgt T (s_cl ?sl))"
             and us: "arena_rep u (sar p) (reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt))"
             and uf: "arena_fp u (sar p) = arena_fp s (sar p)"
             and fr: "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) s u"
             and sf: "sfresh s (arena_fp s tgt) Bn" and tf: "arena_fp u tgt ⊆ arena_fp s tgt ∪ Bn"
          have sdB: "(arena_fp s tgt ∪ Bn) ∩ sfp s p = {}" by (rule frame_sfresh_disj[OF sf]) (use dt ty st in auto)
          have pd: "ptr_span p ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) = {}"
            using ab pin sdB span_sfp[of p s] by blast
          have sd: "sd_eq p s u" by (rule lframe_sd_eq[OF fr pd])
          have res: "solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈) ∧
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

text ‹Copy of ‹ms_arena_reloc'_solver_cvec› (Solver_Arena_Ops.thy).›
lemma ms_arena_reloc'_solver_cvec_x:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wfx (ar cs)"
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
           solver_rep t p (cupd f (λxs. xs[nat k := of_nat (a_words T)])
                             (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (a_words T)) (ptr_val tgt)⦈)) ∧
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
    apply (rule runs_to_weaken[OF ms_arena_reloc'_solver_x[OF rep wfs rt wft dt vr dr]])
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
                     (∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
                          solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈) ∧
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
               and tu: "t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u"
               and ru: "solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈)"
               and su: "sfp u p ⊆ sfp s p" and du: "arena_fp u tgt ∩ sfp u p = {}"
               and fr: "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) s u"
               and sf: "sfresh s (arena_fp s tgt) Bn" and tf: "arena_fp u tgt ⊆ arena_fp s tgt ∪ Bn"
            have pd: "ptr_span p ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) = {}"
              by (rule reloc_region_struct[OF rep dt sf])
            have "ptr_span (cvp p f) ∩ (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ Bn) = {}"
              using pd fspan_sub[of p "CC f"] by auto
            then have hv: "heap_MsCRefVec_C u (cvp p f) = heap_MsCRefVec_C s (cvp p f)"
              by (rule heap_MsCRefVec_C_lframe'[OF fr])
            have k': "0 ≤ k" "nat k < length (cget f (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈))"
              using k by simp_all
            note cs1 = solver_rep_cvec_set[OF ru k', of "of_nat (a_words T)", unfolded hv, folded ref_def, folded tu]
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

text ‹Copy of ‹ms_arena_reloc'_solver_wl› (Solver_Arena_Ops.thy).›
lemma ms_arena_reloc'_solver_wl_x:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wfx (ar cs)"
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
           solver_rep t p (upd (of_nat (a_words T))
                             (cs⦇ar := reloc_src (ar cs) (heap_w32 s ref) (of_nat (a_words T)) (ptr_val tgt)⦈)) ∧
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
    apply (rule runs_to_weaken[OF ms_arena_reloc'_solver_x[OF rep wfs rt wft dt vr dr]])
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
                     (∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
                          solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈) ∧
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
               and tu: "t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u"
               and ru: "solver_rep u p (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈)"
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
            have i': "i < length (cst.wl (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈))"
                 and k': "k < length (fst (cst.wl (cs⦇ar := reloc_src (ar cs) ?R (of_nat (a_words T)) (ptr_val tgt)⦈) ! i))"
              using i k by simp_all
            note w1 = solver_rep_wl_ref_write[OF ru i' k', of "of_nat (a_words T)", unfolded eu hv, folded ref_def, folded tu]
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

text ‹Copy of ‹ms_arena_reloc'_tk› (GC.thy).›
lemma ms_arena_reloc'_tk_x:
  assumes rs: "arena_rep s src S" and wfs: "arena_wfx S" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
  assumes vr: "IS_VALID(32 word) s ref"
  assumes dst: "src ≠ tgt ⟹ arena_fp s src ∩ arena_fp s tgt = {}"
  assumes dr: "ptr_span ref ∩ (arena_fp s src ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' src ref tgt ∙ s ?⦃λr t. tkeep tgt s t⦄"
proof (cases "src = tgt")
  case True
  then show ?thesis unfolding ms_arena_reloc'_def by runs_to_vcg
next
  case ne: False
  let ?r0 = "heap_w32 s ref"
  have ai: "arena_index' src ?r0 s = Some (if ?r0 ∈ arefs S then of_nat (aidx S ?r0) else 0xFFFFFFFFFFFFFFFF)"
    by (rule arena_index'_spec_x[OF rs wfs])
  show ?thesis
    unfolding ms_arena_reloc'_def
    supply w32_gwfsp_partial[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (simp add: tkeep_def)
    subgoal premises p for v ptr d vs
    proof -
      have r0: "?r0 ∈ arefs S" using p(3,4) ai by (auto split: if_splits)
      note ix = arena_idx_facts_x[OF rs wfs r0]
      have v: "v = of_nat (aidx S ?r0)" using p(3) ai r0 by simp
      let ?i = "aidx S ?r0" let ?q = "acell s src (aidx S ?r0)" let ?sl = "a_slots S ! aidx S ?r0"
      let ?cv = "s_cl (a_slots S ! aidx S ?r0)"
      let ?s1 = "heap_w32.stack_ptr_acquire (Suc 0) vs ptr d s"
      have sr: "slot_rep s ?q ?sl" by (rule arena_rep_slot[OF rs ix(4)])
      have al1: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using p(9) by simp
      note sfa = stack_alloc_facts[OF al1]
      have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
        using w32_stack_acquire[OF al1, of vs] by simp_all
      have sfd: "ptr_span ptr ⊆ stack_free (heap_typing s)" by (rule sfa(2))
      have rvd: "root_ptr_valid d ptr" by (rule sfa(3))
      have sstk: "arena_fp s src ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rs])
      have tstk: "arena_fp s tgt ∩ stack_free (heap_typing s) = {}" by (rule arena_rep_stack_disj[OF rt])
      have rt1: "arena_rep ?s1 tgt T ∧ arena_fp ?s1 tgt = arena_fp s tgt"
        by (rule arena_rep_frame[OF rt fr1]) (use tstk sfd in blast)
      have cap: "?i < unat (MsArena_C.capacity_C (heap_MsArena_C s src))"
        using ix(4) arena_rep_cap[OF rs] by simp
      have qfp: "ptr_span ?q ∪ int.blk s (lits_of (clause_of ?q)) ⊆ arena_fp s src"
        using arena_cell_span[OF cap] alloc_fp_sub[of s src] lblk_sub_fp[of ?i s src] ix(4) arena_rep_count[OF rs]
        by (auto simp: alloc.fp_def lblk_def)
      have sr1: "slot_rep ?s1 ?q ?sl"
        using slot_rep_frame[OF sr fr1] qfp sstk sfd by blast
      have cr1: "clause_rep ?s1 (clause_of ?q) ?cv" using sr1 by (simp add: slot_rep_def)
      have rl1: "int.rep ?s1 (PTR(MsIntVec_C) &(?q→[''clause_C'', ''literals_C''])) (map word_of_int (c_lits ?cv))"
        using clause_rep_lits[OF cr1] by simp
      have vp1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF rvd] ty1 by simp
      have dp1: "ptr_span ptr ∩ arena_fp ?s1 tgt = {}" using rt1 tstk sfd by blast
      have uq: "aslots s src +⇩p uint v = ?q" using ix(1) v by simp
      have k1: "tkeep tgt s ?s1" using w32_acquire_tkeep[OF al1 rt, of vs] by simp
      show ?thesis
        unfolding uq
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_arena_alloc'_spec_tk[OF rt1[THEN conjunct1] rl1 vp1 dp1]]])
        subgoal premises q for r2 t2
        proof -
          have k2: "tkeep tgt ?s1 t2" using q by blast
          obtain w where rw: "r2 = Result w" using q by blast
          have kk: "tkeep tgt s t2" by (rule tkeep_trans[OF k1 k2])
          show ?thesis unfolding rw
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            using kk w32_release_tkeep[OF al1 rt] by (auto simp: tkeep_def)
        qed
        done
    qed
    done
qed


section ‹Solver-level relocation steps (copies from GC.thy / GC2.thy)›

text ‹Copies of ‹arena_rep_cpt_w2›, ‹clause_get_w2›, ‹clause_ptr_w2› (Arena_Wf2.thy), ‹solver_cpt_nn› (Assign2.thy).›
lemma arena_rep_cpt_x:
  assumes "arena_rep s a A" "arena_wfx A" "r ∈ arefs A"
  shows "clause_rep s (cpt s a A r) (aclause A r)" "clause_fp s (cpt s a A r) ⊆ arena_fp s a"
  using arena_rep_slot[OF assms(1) aidx_props_x(1)[OF assms(2,3)]]
        slot_clause_fp[OF assms(1) aidx_props_x(1)[OF assms(2,3)]]
  by (auto simp: cpt_def aclause_def slot_rep_def)

lemma clause_get_x:
  assumes rep: "solver_rep s p cs" and wf: "arena_wfx (ar cs)"
  shows "ms_arena_get_const' (sar p) r s = Some (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)"
    "ms_arena_get' (sar p) r s = Some (if r ∈ arefs (ar cs) then cpt s (sar p) (ar cs) r else NULL)"
  using ms_arena_get_const'_spec_x[OF solver_rep_arena[OF rep] wf] ms_arena_get'_spec_x[OF solver_rep_arena[OF rep] wf]
  by simp_all

lemma clause_ptr_x:
  assumes rep: "solver_rep s p cs" and wf: "arena_wfx (ar cs)" and r: "r ∈ arefs (ar cs)"
  shows "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)" "cpt s (sar p) (ar cs) r ≠ NULL"
    "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)"
proof -
  note cr = arena_rep_cpt_x(1)[OF solver_rep_arena[OF rep] wf r]
  show "clause_rep s (cpt s (sar p) (ar cs) r) (cl cs r)" using cr by (simp add: cl_def)
  show "IS_VALID(MsClause_C) s (cpt s (sar p) (ar cs) r)" by (rule clause_rep_valid[OF cr])
  then show "cpt s (sar p) (ar cs) r ≠ NULL"
    using core.ptr_valid.ptr_valid_c_guard c_guard_NULL by blast
qed

lemma solver_cpt_nn_x:
  "solver_rep s p cs ⟹ arena_wfx (ar cs) ⟹ r ∈ arefs (ar cs) ⟹ cpt s (sar p) (ar cs) r ≠ NULL"
  using arena_rep_cpt_x(1)[OF solver_rep_arena] clause_rep_valid core.ptr_valid.ptr_valid_c_guard c_guard_NULL
  by blast

text ‹Copy of ‹gst› (GC.thy).›
lemma reloc_tgt_xf[simp]: "a_xfield (reloc_tgt T cv) = a_xfield T"
  by (simp add: reloc_tgt_slots)

text ‹‹gst› with ‹relinvX›; the target carries the extra field iff the
  source does (true at every call: ‹ms_simp_garbage_collect› initialises the
  target with the base arena's flag, and the core collection, whose target has
  no extra field, runs in the simplifier phase only after turn-off).›
definition gstX :: "MsSolver_C ptr ⇒ MsArena_C ptr ⇒ arena_abs ⇒ 32 word set ⇒ (32 word ⇒ 32 word) ⇒ arena_abs ⇒
                   cst ⇒ lifted_globals ⇒ bool" where
  "gstX p tgt S0 R ρ T c t ≡ solver_rep t p c ∧ ar c = gc_mark S0 R ρ (ptr_val tgt) ∧ arena_rep t tgt T ∧
     relinvX S0 R ρ T ∧ arena_fp t tgt ∩ sfp t p = {} ∧ a_xfield T = a_xfield S0"

text ‹Copy of ‹reloc_01› (GC.thy).›
lemma reloc_01_x:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wfx (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes vr: "IS_VALID(32 word) s ref" and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
  by (rule runs_to_weaken[OF ms_arena_reloc'_solver_x[OF rep wfs rt wft dt vr dr]]) (auto split: if_splits)

text ‹Copy of ‹gc_reloc_step› (GC.thy).›
lemma gc_reloc_step_x:
  assumes G: "gstX p tgt S0 R ρ T c t" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "heap_w32 t ref ∈ arefs S0"
    and H: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃rshape upd p tgt c T t ref⦄"
    and r01: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
    and Kt: "ms_arena_reloc' (sar p) ref tgt ∙ t ?⦃λr u. tkeep tgt t u⦄"
    and ua: "⋀x c. ar (upd x c) = ar c" "⋀x c A. upd x (c⦇ar := A⦈) = (upd x c)⦇ar := A⦈"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr u. gstep p tgt t {} u ∧
     ((r = Result 0 ∧ gstX p tgt S0 R ρ T c u) ∨
      (r = Result 1 ∧ (∃ρ' T'. gstX p tgt S0 (insert (heap_w32 t ref) R) ρ' T'
                         ((upd (ρ' (heap_w32 t ref)) c)⦇ar := gc_mark S0 (insert (heap_w32 t ref) R) ρ' (ptr_val tgt)⦈) u ∧
                       (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  let ?v = "heap_w32 t ref" and ?own = "ptr_val tgt"
  have g: "solver_rep t p c" "ar c = gc_mark S0 R ρ ?own" "arena_rep t tgt T" "relinvX S0 R ρ T"
    "arena_fp t tgt ∩ sfp t p = {}" "a_xfield T = a_xfield S0"
    using G by (simp_all add: gstX_def)
  have M: "s_reloced (aslot (ar c) ?v) ⟷ ?v ∈ R"
    "?v ∈ R ⟹ s_reloc (aslot (ar c) ?v) = ρ ?v ∧ s_owner (aslot (ar c) ?v) = ?own"
    "s_cl (aslot (ar c) ?v) = aclause S0 ?v"
    using gc_mark_reloced_x[OF wf0 v nr0] g(2) by simp_all
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF Kt iffD2[OF runs_to_conj, OF conjI[OF H r01]]]])
    subgoal premises P0 for r u
    proof -
      have tk: "tkeep tgt t u" using P0 by blast
      have P: "rshape upd p tgt c T t ref r u" "r = Result 0 ∨ r = Result 1" using P0 by blast+
      consider "r = Result 0" | "r = Result 1" using P by blast
      then show ?thesis
      proof cases
        case 1
        obtain B where b: "lframe B t u" "sfresh t {} B" using P 1 by (auto simp: rshape_def)
        have o: "solver_rep u p c" "sfp u p = sfp t p" "arena_rep u tgt T" "arena_fp u tgt = arena_fp t tgt"
          using P 1 by (simp_all add: rshape_def)
        have "gstep p tgt t {} u"
          by (rule gstepI[OF b(1) _ sfresh_mono[OF b(2)]]) (use o tk in auto)
        moreover have "gstX p tgt S0 R ρ T c u" using o g by (simp add: gstX_def)
        ultimately show ?thesis using 1 by blast
      next
        case 2
        note P1 = P[unfolded rshape_def 2, simplified]
        show ?thesis
        proof (cases "?v ∈ R")
          case True
          have o: "solver_rep u p (upd (ρ ?v) c)" "sstep t p {} u" "arena_rep u tgt T" "arena_fp u tgt = arena_fp t tgt"
            using P1 M(1) M(2)[OF True] True by auto
          obtain B where b: "sfresh t (sfp t p) B" "lframe (sfp t p ∪ B) t u" "sfp u p ⊆ sfp t p ∪ B"
            using o(2) by (auto simp: sstep_def)
          have bd: "B ∩ arena_fp t tgt = {}" by (rule arena_fresh_disj[OF g(3,5) b(1)])
          have dj: "arena_fp u tgt ∩ sfp u p = {}" using b(3) bd g(5) o(4) by blast
          have e: "gc_mark S0 (insert ?v R) ρ ?own = ar (upd (ρ ?v) c)"
            using True g(2) ua(1)[of "ρ ?v" c] by (simp add: insert_absorb)
          have cc: "(upd (ρ ?v) c)⦇ar := gc_mark S0 (insert ?v R) ρ ?own⦈ = upd (ρ ?v) c"
            by (simp only: e) simp
          have "gstX p tgt S0 (insert ?v R) ρ T ((upd (ρ ?v) c)⦇ar := gc_mark S0 (insert ?v R) ρ ?own⦈) u"
            unfolding cc using o g dj True ua(1) by (simp add: gstX_def insert_absorb)
          moreover have "gstep p tgt t {} u" by (rule gstep_sstep[OF o(2) _ g(3) g(5)]) (use o in simp_all)
          ultimately show ?thesis using 2 by blast
        next
          case False
          let ?n = "of_nat (a_words T) :: 32 word"
          let ?T' = "reloc_tgt T (aclause S0 ?v)"
          have o: "alloc_ok T (c_lits (aclause S0 ?v)) (c_learnt (aclause S0 ?v))" "arena_rep u tgt ?T'"
            "solver_rep u p (upd ?n (c⦇ar := reloc_src (ar c) ?v ?n ?own⦈))"
            "sfp u p ⊆ sfp t p" "arena_fp u tgt ∩ sfp u p = {}"
            using P1 M(1,3) False by auto
          obtain B where b: "lframe (sfp t p ∪ arena_fp t tgt ∪ B) t u" "sfresh t (arena_fp t tgt) B"
              "arena_fp u tgt ⊆ arena_fp t tgt ∪ B"
            using P1 M(1) False by auto
          have src: "reloc_src (ar c) ?v ?n ?own = gc_mark S0 (insert ?v R) (ρ(?v := ?n)) ?own"
            unfolding g(2) by (rule gc_mark_step_x[OF wf0 v False])
          have ri: "relinvX S0 (insert ?v R) (ρ(?v := ?n)) ?T'" by (rule relinvX_step[OF g(4) False o(1)])
          have "gstX p tgt S0 (insert ?v R) (ρ(?v := ?n)) ?T'
                  ((upd ((ρ(?v := ?n)) ?v) c)⦇ar := gc_mark S0 (insert ?v R) (ρ(?v := ?n)) ?own⦈) u"
            using o(2,3,5) ri ua src g(6) by (simp add: gstX_def)
          moreover have "gstep p tgt t {} u"
            by (rule gstepI[OF b(1) _ sfresh_mono[OF b(2)]]) (use o(4) b(3) tk in auto)
          moreover have "∀x∈R. (ρ(?v := ?n)) x = ρ x" using False by auto
          ultimately show ?thesis using 2 by blast
        qed
      qed
    qed
    done
qed

text ‹Copy of ‹reloc_keep› (GC.thy).›
lemma reloc_keep_x:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wfx (ar cs)"
  assumes rt: "arena_rep s tgt T" and wft: "arena_wf T" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  assumes vr: "IS_VALID(32 word) s ref" and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ⦃λr t. rkeep p tgt ref s t⦄"
proof -
  have k0: "rkeep p tgt ref s s"
    unfolding rkeep_def by (rule exI[of _ s], rule exI[of _ "{}"], rule exI[of _ "{}"]) (simp add: sfresh_def)
  have k1: "rkeep p tgt ref s (heap_w32_update (λh. h(ref := x)) s)" for x
    unfolding rkeep_def by (rule exI[of _ s], rule exI[of _ "{}"], rule exI[of _ "{}"]) (auto simp: sfresh_def)
  have k2: "rkeep p tgt ref s (heap_w32_update (λh. h(ref := x)) u)"
    if "lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u" "sfresh s (arena_fp s tgt) B" for x u B
    unfolding rkeep_def using that by blast
  have k3: "rkeep p tgt ref s t" if "lframe B s t" "sfresh s {} B" for t B
    unfolding rkeep_def using that sfresh_mono[OF that(2), of "arena_fp s tgt" B] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_reloc'_solver_x[OF rep wfs rt wft dt vr dr]])
    subgoal premises P for r t
    proof (cases "heap_w32 s ref ∈ arefs (ar cs)")
      case False then show ?thesis using P k0 by simp
    next
      case True
      show ?thesis
      proof (cases "s_reloced (aslot (ar cs) (heap_w32 s ref))")
        case True': True
        then show ?thesis using P True k0 k1 by (auto split: if_splits)
      next
        case False
        then have "(∃u. t = heap_w32_update (λh. h(ref := of_nat (a_words T))) u ∧
                     (∃B. lframe (alloc.blk s (sar p) ∪ arena_fp s tgt ∪ B) s u ∧ sfresh s (arena_fp s tgt) B)) ∨
                   (∃B. lframe B s t ∧ sfresh s {} B)"
          using P True by blast
        then show ?thesis using k2 k3 by blast
      qed
    qed
    done
qed

text ‹Copy of ‹reloc_tk_solver› (GC.thy).›
lemma reloc_tk_solver_x:
  assumes rep: "solver_rep s p cs" and wfs: "arena_wfx (ar cs)" and rt: "arena_rep s tgt T" and wft: "arena_wf T"
    and dt: "arena_fp s tgt ∩ sfp s p = {}" and vr: "IS_VALID(32 word) s ref"
    and dr: "ptr_span ref ∩ (arena_fp s (sar p) ∪ arena_fp s tgt) = {}"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ s ?⦃λr u. tkeep tgt s u⦄"
  by (rule ms_arena_reloc'_tk_x[OF solver_rep_arena[OF rep] wfs rt wft vr _ dr]) (use dt solver_arena_fp_sfp[of s p] in blast)

text ‹Copy of ‹gc_reloc_cvec› (GC.thy).›
lemma gc_reloc_cvec_x:
  assumes G: "gstX p tgt S0 R ρ T c t" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and k: "k < length (cget f c)" and v: "cget f c ! k ∈ arefs S0"
  shows "ms_arena_reloc' (sar p) (MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) +⇩p int k) tgt ∙ t
     ⦃λr u. gstep p tgt t {} u ∧ rkeep p tgt (MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) +⇩p int k) t u ∧
       ((r = Result 0 ∧ gstX p tgt S0 R ρ T c u) ∨
        (r = Result 1 ∧ (∃ρ' T'. gstX p tgt S0 (insert (cget f c ! k) R) ρ' T'
             ((cupd f (λxs. xs[k := ρ' (cget f c ! k)]) c)⦇ar := gc_mark S0 (insert (cget f c ! k) R) ρ' (ptr_val tgt)⦈) u ∧
           (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  let ?ref = "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) +⇩p int k"
  have g: "solver_rep t p c" "ar c = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep t tgt T" "relinvX S0 R ρ T"
    "arena_fp t tgt ∩ sfp t p = {}"
    using G by (simp_all add: gstX_def)
  have wfc: "arena_wfx (ar c)" using g(2) wf0 by simp
  have wft: "arena_wf T" using g(4) by (simp add: relinvX_def)
  note RD = gc_cvec_read[OF g(1) k]
  have hv: "heap_w32 t ?ref = cget f c ! k" using RD by simp
  have k': "0 ≤ int k" "nat (int k) < length (cget f c)" using k by simp_all
  note C = ms_arena_reloc'_solver_cvec_x[OF g(1) wfc g(3) wft g(5) k']
  have H: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ⦃rshape (λx c. cupd f (λxs. xs[k := x]) c) p tgt c T t ?ref⦄"
    using C unfolding rshape_def by simp
  have cr: "cref.rep t (cvp p f) (cget f c)" by (rule solver_rep_cvec[OF g(1)])
  have cap: "k < unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t (cvp p f)))"
    using cref.rep_cap[OF cr] k by simp
  have rsp: "ptr_span ?ref ⊆ cref.blk t (cvp p f)" using cref.rep_cell_span[OF cap] by simp
  have rb: "cref.blk t (cvp p f) ⊆ cfp t p (CC f)" by (auto simp: cref.fp_def)
  have rs: "ptr_span ?ref ⊆ sfp t p" using rsp rb cfp_sfp[of t p "CC f"] by blast
  have dr: "ptr_span ?ref ∩ (arena_fp t (sar p) ∪ arena_fp t tgt) = {}"
    using rsp rb solver_rep_cfp_disj[OF g(1), of "CC f" CAr] rs g(5) by auto
  have R01: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
    by (rule reloc_01_x[OF g(1) wfc g(3) wft g(5) _ dr]) (use RD in simp)
  have K: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ⦃λr u. rkeep p tgt ?ref t u⦄"
    by (rule reloc_keep_x[OF g(1) wfc g(3) wft g(5) _ dr]) (use RD in simp)
  have KT: "ms_arena_reloc' (sar p) ?ref tgt ∙ t ?⦃λr u. tkeep tgt t u⦄"
    by (rule reloc_tk_solver_x[OF g(1) wfc g(3) wft g(5) _ dr]) (use RD in simp)
  show ?thesis
    by (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI[OF gc_reloc_step_x[OF G wf0 nr0 v[folded hv] H R01 KT] K]], unfolded hv])
       simp_all
qed

text ‹Copy of ‹gc_reloc_wl› (GC.thy).›
lemma gc_reloc_wl_x:
  assumes G: "gstX p tgt S0 R ρ T c t" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and i: "i < length (cst.wl c)" and k: "k < length (fst (cst.wl c ! i))"
    and v: "wref (fst (cst.wl c ! i) ! k) ∈ arefs S0"
  defines "ref ≡ PTR(32 word) &((MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent t (swl p) i)) +⇩p int k)→[''reference_C''])"
  defines "upd ≡ λv c. c⦇cst.wl := (cst.wl c)[i := ((fst (cst.wl c ! i))[k := (v, wblk (fst (cst.wl c ! i) ! k))],
                                                    snd (cst.wl c ! i))]⦈"
  shows "ms_arena_reloc' (sar p) ref tgt ∙ t
     ⦃λr u. gstep p tgt t {} u ∧ rkeep p tgt ref t u ∧
       ((r = Result 0 ∧ gstX p tgt S0 R ρ T c u) ∨
        (r = Result 1 ∧ (∃ρ' T'. gstX p tgt S0 (insert (wref (fst (cst.wl c ! i) ! k)) R) ρ' T'
             ((upd (ρ' (wref (fst (cst.wl c ! i) ! k))) c)⦇ar := gc_mark S0 (insert (wref (fst (cst.wl c ! i) ! k)) R) ρ' (ptr_val tgt)⦈) u ∧
           (∀x∈R. ρ' x = ρ x))))⦄"
proof -
  have g: "solver_rep t p c" "ar c = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep t tgt T" "relinvX S0 R ρ T"
    "arena_fp t tgt ∩ sfp t p = {}"
    using G by (simp_all add: gstX_def)
  have wfc: "arena_wfx (ar c)" using g(2) wf0 by simp
  have wft: "arena_wf T" using g(4) by (simp add: relinvX_def)
  let ?e = "ent t (swl p) i"
  let ?q = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C t ?e) +⇩p int k"
  note W = wl_read[OF g(1) i]
  have hv: "heap_w32 t ref = wref (fst (cst.wl c ! i) ! k)"
    using arg_cong[OF W(7)[OF k], of MsWatcher_C.reference_C] unfolding ref_def
    by (simp add: wenc_def heap_MsWatcher_C_def)
  note C = ms_arena_reloc'_solver_wl_x[OF g(1) wfc g(3) wft g(5) i k]
  have H: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃rshape upd p tgt c T t ref⦄"
    using C unfolding rshape_def ref_def upd_def by simp
  have r: "wl_rep t (swl p) (cst.wl c)" by (rule solver_rep_wl[OF g(1)])
  note wr = wl_rep_entry[OF r i, THEN conjunct1]
  have cap: "k < unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t ?e))" using watcher.rep_cap[OF wr] k by simp
  have qb: "ptr_span ?q ⊆ watcher.blk t ?e" using watcher.rep_cell_span[OF cap] by simp
  have wfp: "watcher.blk t ?e ⊆ cfp t p CWl" using wl_ent_fp[OF r i] by (auto simp: watcher.fp_def)
  have rsp: "ptr_span ref ⊆ cfp t p CWl" using watcher_ref_span[of ?q] qb wfp by (simp add: ref_def)
  have rs: "ptr_span ref ⊆ sfp t p" using rsp cfp_sfp[of t p CWl] by blast
  have dr: "ptr_span ref ∩ (arena_fp t (sar p) ∪ arena_fp t tgt) = {}"
    using rsp solver_rep_cfp_disj[OF g(1), of CWl CAr] rs g(5) by auto
  have vr: "IS_VALID(32 word) t ref" using solver_rep_wl_ref_write[OF g(1) i k] by (simp add: ref_def)
  have R01: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr _. r = Result 0 ∨ r = Result 1⦄"
    by (rule reloc_01_x[OF g(1) wfc g(3) wft g(5) vr dr])
  have ua: "⋀x c. ar (upd x c) = ar c" "⋀x c A. upd x (c⦇ar := A⦈) = (upd x c)⦇ar := A⦈"
    by (simp_all add: upd_def)
  have K: "ms_arena_reloc' (sar p) ref tgt ∙ t ⦃λr u. rkeep p tgt ref t u⦄"
    by (rule reloc_keep_x[OF g(1) wfc g(3) wft g(5) vr dr])
  show ?thesis
    by (rule runs_to_weaken[OF iffD2[OF runs_to_conj, OF conjI[OF gc_reloc_step_x[OF G wf0 nr0 v[folded hv] H R01 reloc_tk_solver_x[OF g(1) wfc g(3) wft g(5) vr dr] ua] K]], unfolded hv])
       blast
qed

text ‹Copy of ‹gc_fail› (GC.thy).›
lemma gc_fail_x:
  assumes G: "gstX p tgt S0 R ρ T c t" and st: "gstep p tgt s {} t"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ gdead p tgt s u⦄"
proof -
  have g: "solver_rep t p c" "arena_rep t tgt T" "arena_fp t tgt ∩ sfp t p = {}" using G by (simp_all add: gstX_def)
  show ?thesis
  proof (rule runs_to_weaken[OF solver_fail'_spec[OF g(1)]], elim conjE)
    fix r u assume o: "r = Result 0" "solver_rep u p (c⦇failed := True⦈)" "sfp u p = sfp t p" "Dead u p"
      "lframe (ptr_span p) t u"
    have d: "ptr_span p ∩ arena_fp t tgt = {}" using g(3) span_sfp[of p t] by blast
    note A = arena_rep_frame[OF g(2) o(5) d]
    have "gstep p tgt s {} u" by (rule gstep_fail_after[OF st o(5) o(3)]) (use A d arena_span_sub[of tgt t] in auto)
    then show "r = Result 0 ∧ gdead p tgt s u" using o A g(3) by (auto simp: gdead_def)
  qed
qed

text ‹Copy of ‹gc_fail_vcg› (GC.thy).›
lemma gc_fail_vcg_x:
  "gstX p tgt S0 R ρ T c t ⟹ gstep p tgt s {} t ⟹ (⋀u. gdead p tgt s u ⟹ Q (Result 0) u) ⟹ solver_fail' p ∙ t ⦃Q⦄"
  by (rule runs_to_weaken[OF gc_fail_x]) auto

text ‹Copy of ‹rt_loop_spec› (GC.thy).›
lemma rt_loop_spec_x:
  assumes G: "gstX p tgt S0 R ρ T c u0" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and L: "set (cget f c) ⊆ arefs S0"
    and rt: "roots = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp p f))"
  shows "rt_loop p tgt roots (cvp p f) ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀i. r = Result i ⟶ (∃R' ρ' T'. gstX p tgt S0 R' ρ' T'
          ((cupd f (λ_. map ρ' (cget f c)) c)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ set (cget f c) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u))⦄"
proof -
  let ?L = "cget f c" and ?own = "ptr_val tgt"
  let ?ci = "λρ' R' i. (cupd f (λ_. map ρ' (take i ?L) @ drop i ?L) c)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(i::64 word) u. ∃R' ρ' T'. gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u ∧ unat i ≤ length ?L ∧
     R' = R ∪ set (take (unat i) ?L) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p f)) = roots"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gstX_def)
    then show ?thesis unfolding I_def using G rt by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  show ?thesis
    unfolding rt_loop_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ I i u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(i::64 word, u). length ?L - unat i)"])
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where i: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ set (take (unat i) ?L)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p f)) = roots"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat i)"
      have rep: "solver_rep u p ?c" using i(1) by (simp add: gstX_def)
      have cg: "cget f ?c = map ρ' (take (unat i) ?L) @ drop (unat i) ?L" by simp
      have lc: "length (cget f ?c) = length ?L" by (simp add: cg)
      have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p f))) = length ?L"
        using cref.rep_len[OF solver_rep_cvec[OF rep, of f]] lc by simp
      have lt: "unat i < length ?L" using P(2) sz by (simp add: word_less_nat_alt)
      have ki: "cget f ?c ! unat i = ?L ! unat i" using lt by (simp add: cg nth_append)
      note RD = gc_cvec_read[OF rep, of "unat i" f, unfolded lc, OF lt, unfolded ki]
      have v: "?L ! unat i ∈ arefs S0" using L lt by auto
      have i1: "unat (i + 1) = Suc (unat i)"
        using unat_suc_64[OF lt, of "MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p f))"] sz by simp
      have M: "length ?L - unat (i + 1) < length ?L - unat i" using i1 lt by simp
      have dt: "arena_fp u tgt ∩ sfp u p = {}" using i(1) by (simp add: gstX_def)
      have qs: "ptr_span (cvp p f) ⊆ sfp u p" "ptr_span (cvp p f) ∩ alloc.blk u (sar p) = {}"
        using cvp_struct[of p f] span_sfp[of p u] alloc_blk_disj(1)[OF rep] by blast+
      have lt': "unat i < length (cget f ?c)" using lt lc by simp
      have v': "cget f ?c ! unat i ∈ arefs S0" using v ki by simp
      note C = gc_reloc_cvec_x[OF i(1) wf0 nr0 lt' v', unfolded ki]
      show ?thesis
        apply (simp only: i(6)[symmetric] uint_nat)
        apply runs_to_vcg
        subgoal using RD by simp
        apply (rule runs_to_weaken[OF C])
        subgoal premises Q for r t
        proof -
          have k: "rkeep p tgt (MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p f)) +⇩p int (unat i)) u t"
            and gs: "gstep p tgt u {} t" using Q by blast+
          have dk: "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p f)) = roots"
            using rkeep_heaps(1)[OF k rep dt qs] i(6) by simp
          have gs0: "gstep p tgt u0 {} t" by (rule gstep_trans[OF i(5) gs])
          consider (z) "r = Result 0" "gstX p tgt S0 R' ρ' T' ?c t"
            | (o) ρ'' T'' where "r = Result 1" "gstX p tgt S0 (insert (?L ! unat i) R') ρ'' T''
                 ((cupd f (λxs. xs[unat i := ρ'' (?L ! unat i)]) ?c)⦇ar := gc_mark S0 (insert (?L ! unat i) R') ρ'' ?own⦈) t"
                 "∀x∈R'. ρ'' x = ρ' x"
            using Q by blast
          then show ?thesis
          proof cases
            case z
            show ?thesis using z(1)
              supply gc_fail_vcg_x[OF z(2) gs0, runs_to_vcg]
              apply simp
              by runs_to_vcg
          next
            case o
            have ag: "∀x∈set (take (unat i) ?L). ρ'' x = ρ' x" using o(3) i(3) by auto
            have eq: "(cupd f (λxs. xs[unat i := ρ'' (?L ! unat i)]) ?c)⦇ar := gc_mark S0 (insert (?L ! unat i) R') ρ'' ?own⦈
                      = ?ci ρ'' (insert (?L ! unat i) R') (Suc (unat i))"
              using reloc_list_step[OF lt ag] by (simp add: comp_def)
            have tk: "insert (?L ! unat i) R' = R ∪ set (take (Suc (unat i)) ?L)"
              using i(3) lt by (auto simp: take_Suc_conv_app_nth)
            have "I (i + 1) t" unfolding I_def i1
              using o(2)[unfolded eq] tk lt o(3) i(3,4) gs0 dk
              by (intro exI[of _ "insert (?L ! unat i) R'"] exI[of _ ρ''] exI[of _ T'']) auto
            moreover have "IS_VALID(MsSolver_C) t p" using o(2) by (auto simp: gstX_def intro: solver_rep_valid)
            ultimately show ?thesis using o(1) M
              apply simp
              by runs_to_vcg
          qed
        qed
        done
    qed
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where i: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ set (take (unat i) ?L)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat i))" using i(1) by (simp add: gstX_def)
      have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C u (cvp p f))) = length ?L"
        using cref.rep_len[OF solver_rep_cvec[OF rep, of f]] by simp
      have e: "unat i = length ?L" using P(2) sz i(2) by (auto simp: word_less_nat_alt)
      have tk: "take (unat i) ?L = ?L" "drop (unat i) ?L = []" using e by simp_all
      show ?thesis using i tk by (simp, blast)
    qed
    subgoal using I0 by simp
    subgoal by simp
    subgoal using I0 by simp
    done
qed

text ‹Copy of ‹wl_inner_spec› (GC2.thy).›
lemma wl_inner_spec_x:
  assumes G: "gstX p tgt S0 R ρ T c u0" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and i: "unat i < length (cst.wl c)" and L: "wref ` set (fst (cst.wl c ! unat i)) ⊆ arefs S0"
    and ls: "lsts = wdata u0 (swl p)"
    and wa: "watchers = MsWatcherVec_C.data_C (heap_MsWatcherVec_C u0 (ent u0 (swl p) (unat i)))"
  shows "wl_inner p tgt lsts i watchers ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀j. r = Result j ⟶ (∃R' ρ' T'. gstX p tgt S0 R' ρ' T'
          ((wupd (unat i) (map (apfst ρ')) c)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ wref ` set (fst (cst.wl c ! unat i)) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
        wdata u (swl p) = lsts))⦄"
proof -
  let ?W = "fst (cst.wl c ! unat i)" and ?own = "ptr_val tgt" and ?i = "unat i"
  let ?ci = "λρ' R' j. (wupd ?i (λW. map (apfst ρ') (take j W) @ drop j W) c)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(j::64 word) u. ∃R' ρ' T'. gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat j)) u ∧ unat j ≤ length ?W ∧
     R' = R ∪ wref ` set (take (unat j) ?W) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
     wdata u (swl p) = lsts ∧ MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) ?i)) = watchers"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gstX_def wupd_id[unfolded id_def])
    then show ?thesis unfolding I_def using G ls wa by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  show ?thesis
    unfolding wl_inner_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀j. r = Result j ⟶ I j u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(j::64 word, u). length ?W - unat j)"])
    subgoal premises P for j u
    proof -
      obtain R' ρ' T' where ij: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat j)) u" "unat j ≤ length ?W"
          "R' = R ∪ wref ` set (take (unat j) ?W)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "wdata u (swl p) = lsts" "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) ?i)) = watchers"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat j)"
      have rep: "solver_rep u p ?c" using ij(1) by (simp add: gstX_def)
      have li: "?i < length (cst.wl ?c)" using i by simp
      have cw: "fst (cst.wl ?c ! ?i) = map (apfst ρ') (take (unat j) ?W) @ drop (unat j) ?W"
        using wupd_sel(4)[OF i, of "λW. map (apfst ρ') (take (unat j) W) @ drop (unat j) W"] by simp
      have lw: "length (fst (cst.wl ?c ! ?i)) = length ?W" unfolding cw by simp
      note WR = wl_read[OF rep li]
      have sz: "unat (MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p uint i)))) = length ?W"
        unfolding uint_nat ij(6)[symmetric] WR(2) WR(3) by (rule lw)
      have lt: "unat j < length ?W" using P(2) sz by (simp add: word_less_nat_alt)
      have kj: "fst (cst.wl ?c ! ?i) ! unat j = ?W ! unat j" using lt unfolding cw by (simp add: nth_append)
      have lt': "unat j < length (fst (cst.wl ?c ! ?i))" using lt lw by simp
      have v': "wref (fst (cst.wl ?c ! ?i) ! unat j) ∈ arefs S0" using L lt kj by auto
      have i1: "unat (j + 1) = Suc (unat j)"
        using unat_suc_64[OF lt, of "MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p uint i)))"] sz by simp
      have M: "length ?W - unat (j + 1) < length ?W - unat j" using i1 lt by simp
      have dt: "arena_fp u tgt ∩ sfp u p = {}" using ij(1) by (simp add: gstX_def)
      note ED = ent_disj[OF rep li] and SD = swl_disj[OF rep]
      note C = gc_reloc_wl_x[OF ij(1) wf0 nr0 li lt' v', unfolded kj uint_nat[of j, symmetric]]
      show ?thesis
        apply (simp only: ij(7)[symmetric])
        apply runs_to_vcg
        subgoal using WR(6)[OF lt', folded uint_nat] .
        apply (rule runs_to_weaken[OF C])
        subgoal premises Q0 for r t
        proof -
          note Q = Q0[unfolded uint_nat]
          have k: "rkeep p tgt (PTR(32 word) &((MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) ?i)) +⇩p int (unat j))→[''reference_C''])) u t"
            and gs: "gstep p tgt u {} t" using Q by blast+
          have dl: "wdata t (swl p) = lsts" using rkeep_heaps(2)[OF k rep dt SD] ij(6) by simp
          have dk: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C t (ent t (swl p) ?i)) = watchers"
            using rkeep_heaps(3)[OF k rep dt ED] rkeep_heaps(2)[OF k rep dt SD] ij(7) by simp
          have gs0: "gstep p tgt u0 {} t" by (rule gstep_trans[OF ij(5) gs])
          consider (z) "r = Result 0" "gstX p tgt S0 R' ρ' T' ?c t"
            | (o) ρ'' T'' where "r = Result 1" "gstX p tgt S0 (insert (wref (?W ! unat j)) R') ρ'' T''
                 ((?c⦇cst.wl := (cst.wl ?c)[?i := ((fst (cst.wl ?c ! ?i))[unat j := (ρ'' (wref (?W ! unat j)), wblk (?W ! unat j))],
                                                    snd (cst.wl ?c ! ?i))]⦈)⦇ar := gc_mark S0 (insert (wref (?W ! unat j)) R') ρ'' ?own⦈) t"
                 "∀x∈R'. ρ'' x = ρ' x"
            using Q by blast
          then show ?thesis
          proof cases
            case z
            show ?thesis using z(1)
              supply gc_fail_vcg_x[OF z(2) gs0, runs_to_vcg]
              apply simp
              by runs_to_vcg
          next
            case o
            have ag: "∀x∈wref ` set (take (unat j) ?W). ρ'' x = ρ' x" using o(3) ij(3) by auto
            have eq: "(?c⦇cst.wl := (cst.wl ?c)[?i := ((fst (cst.wl ?c ! ?i))[unat j := (ρ'' (wref (?W ! unat j)), wblk (?W ! unat j))],
                                                    snd (cst.wl ?c ! ?i))]⦈)⦇ar := gc_mark S0 (insert (wref (?W ! unat j)) R') ρ'' ?own⦈
                      = ?ci ρ'' (insert (wref (?W ! unat j)) R') (Suc (unat j))"
              using wlist_step[OF lt ag] i by (simp add: wupd_def cw)
            have tk: "insert (wref (?W ! unat j)) R' = R ∪ wref ` set (take (Suc (unat j)) ?W)"
              using ij(3) lt by (auto simp: take_Suc_conv_app_nth)
            have "I (j + 1) t" unfolding I_def i1
              using o(2)[unfolded eq] tk lt o(3) ij(3,4) gs0 dk dl
              by (intro exI[of _ "insert (wref (?W ! unat j)) R'"] exI[of _ ρ''] exI[of _ T'']) auto
            moreover have "IS_VALID(MsWatchList_C) t (lsts +⇩p uint i)"
            proof -
              have "solver_rep t p (?ci ρ'' (insert (wref (?W ! unat j)) R') (Suc (unat j)))"
                using o(2)[unfolded eq] by (simp add: gstX_def)
              then show ?thesis unfolding uint_nat dl[symmetric] by (rule wl_read(1)) (use i in simp)
            qed
            ultimately show ?thesis using o(1) M
              apply simp
              by runs_to_vcg
          qed
        qed
        done
    qed
    subgoal premises P for j u
    proof -
      obtain R' ρ' T' where ij: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat j)) u" "unat j ≤ length ?W"
          "R' = R ∪ wref ` set (take (unat j) ?W)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "wdata u (swl p) = lsts"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat j))" using ij(1) by (simp add: gstX_def)
      have li: "?i < length (cst.wl (?ci ρ' R' (unat j)))" using i by simp
      note WR = wl_read[OF rep li]
      have sz: "unat (MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C u (lsts +⇩p uint i)))) = length ?W"
        unfolding uint_nat ij(6)[symmetric] WR(2) WR(3) using i by simp
      have e: "unat j = length ?W" using P(2) sz ij(2) by (auto simp: word_less_nat_alt)
      have tk: "take (unat j) ?W = ?W" "drop (unat j) ?W = []" using e by simp_all
      have eq: "wupd ?i (λW. map (apfst ρ') (take (unat j) W) @ drop (unat j) W) c = wupd ?i (map (apfst ρ')) c"
        using tk by (simp add: wupd_def)
      show ?thesis using ij eq tk by (simp; blast)
    qed
    subgoal using I0 by simp
    subgoal by simp
    subgoal using I0 by simp
    done
qed

text ‹Copy of ‹wl_loop_spec› (GC2.thy).›
lemma wl_loop_spec_x:
  assumes G: "gstX p tgt S0 R ρ T c u0" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and L: "wrs (cst.wl c) ⊆ arefs S0" and ls: "lsts = wdata u0 (swl p)"
  shows "wl_loop p tgt lsts ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀i. r = Result i ⟶ (∃R' ρ' T'. gstX p tgt S0 R' ρ' T'
          ((c⦇cst.wl := reloc_wl ρ' (cst.wl c)⦈)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ wrs (cst.wl c) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u))⦄"
proof -
  let ?WL = "cst.wl c" and ?own = "ptr_val tgt"
  let ?ci = "λρ' R' i. (c⦇cst.wl := reloc_wl ρ' (take i ?WL) @ drop i ?WL⦈)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(i::64 word) u. ∃R' ρ' T'. gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u ∧ unat i ≤ length ?WL ∧
     R' = R ∪ wrs (take (unat i) ?WL) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧ wdata u (swl p) = lsts"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gstX_def reloc_wl_def)
    then show ?thesis unfolding I_def using G ls by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  have lwl: "length (reloc_wl ρ' (take k ?WL) @ drop k ?WL) = length ?WL" for ρ' k
    by (simp add: reloc_wl_nth)
  show ?thesis
    unfolding wl_loop_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ I i u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(i::64 word, u). length ?WL - unat i)"])
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?WL"
          "R' = R ∪ wrs (take (unat i) ?WL)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u" "wdata u (swl p) = lsts"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat i)"
      have rep: "solver_rep u p ?c" using ii(1) by (simp add: gstX_def)
      have sz: "unat (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p))) = length ?WL"
        using wl_size_read[OF rep] lwl by simp
      have lt: "unat i < length ?WL" using P(2) sz by (simp add: word_less_nat_alt)
      have li: "unat i < length (cst.wl ?c)" using lt lwl by simp
      have wi: "cst.wl ?c ! unat i = ?WL ! unat i" using lt by (simp add: nth_append reloc_wl_nth)
      have L': "wref ` set (fst (cst.wl ?c ! unat i)) ⊆ arefs S0"
        using L nth_mem[OF lt] unfolding wi wrs_def by blast
      note WR = wl_read[OF rep li]
      have vl: "IS_VALID(MsWatchList_C) u (lsts +⇩p uint i)" using WR(1)[unfolded ii(6)] unfolding uint_nat .
      have we: "MsWatcherVec_C.data_C (entries_C (heap_MsWatchList_C u (lsts +⇩p uint i))) =
                MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) (unat i)))"
        unfolding uint_nat ii(6)[symmetric] WR(2) ..
      have i1: "unat (i + 1) = Suc (unat i)"
        using unat_suc_64[OF lt, of "MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p))"] sz by simp
      have M: "length ?WL - unat (i + 1) < length ?WL - unat i" using i1 lt by simp
      note C = wl_inner_spec_x[OF ii(1) wf0 nr0 li L' ii(6)[symmetric] we]
      show ?thesis
        apply runs_to_vcg
        subgoal using vl .
        apply (rule runs_to_weaken[OF C])
        subgoal premises Q for r t
          apply (rule conjI)
          prefer 2
          subgoal using Q gstep_trans[OF ii(5)] unfolding gdead_def by auto
          apply (intro allI impI)
          subgoal premises Res for j
        proof -
          obtain R'' ρ'' T'' where o: "gstX p tgt S0 R'' ρ'' T''
               ((wupd (unat i) (map (apfst ρ'')) ?c)⦇ar := gc_mark S0 R'' ρ'' ?own⦈) t"
              "R'' = R' ∪ wref ` set (fst (cst.wl ?c ! unat i))" "∀x∈R'. ρ'' x = ρ' x" "gstep p tgt u {} t"
              "wdata t (swl p) = lsts"
            using Q Res by blast
          have gs0: "gstep p tgt u0 {} t" by (rule gstep_trans[OF ii(5) o(4)])
          have ag: "∀x∈wrs (take (unat i) ?WL). ρ'' x = ρ' x" using o(3) ii(3) by auto
          have eq: "(wupd (unat i) (map (apfst ρ'')) ?c)⦇ar := gc_mark S0 R'' ρ'' ?own⦈ = ?ci ρ'' R'' (Suc (unat i))"
            using wl_list_step[OF lt ag] wi lt by (simp add: wupd_def lwl)
          have tk: "R'' = R ∪ wrs (take (Suc (unat i)) ?WL)"
            using o(2) ii(3) lt wi by (auto simp: take_Suc_conv_app_nth)
          have "I (i + 1) t" unfolding I_def i1
            using o(1)[unfolded eq] tk lt o(3) ii(3,4) gs0 o(5)
            by (intro exI[of _ R''] exI[of _ ρ''] exI[of _ T'']) auto
          moreover have "IS_VALID(MsSolver_C) t p" using o(1) by (auto simp: gstX_def intro: solver_rep_valid)
          ultimately show ?thesis using M
            by runs_to_vcg
        qed
        done
        done
    qed
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?WL"
          "R' = R ∪ wrs (take (unat i) ?WL)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat i))" using ii(1) by (simp add: gstX_def)
      have sz: "unat (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p))) = length ?WL"
        using wl_size_read[OF rep] lwl by simp
      have e: "unat i = length ?WL" using P(2) sz ii(2) by (auto simp: word_less_nat_alt)
      have tk: "take (unat i) ?WL = ?WL" "drop (unat i) ?WL = []" using e by simp_all
      show ?thesis using ii tk by (simp; blast)
    qed
    subgoal using I0 by simp
    subgoal by simp
    subgoal using I0 by simp
    done
qed

text ‹Copy of ‹ms_solver_locked'_frame› (GC2.thy).›
lemma ms_solver_locked'_frame_x:
  assumes rep: "solver_rep s p cs" and wf: "arena_wfx (ar cs)" and lr: "length (rsn cs) = nv cs"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)" and ok: "lk_ok cs r"
  shows "ms_solver_locked' p r out ∙ s ⦃λres t. res = Result 1 ∧ heap_w8 t out = (if lk_val cs r then 1 else 0) ∧
     (∃B. B ⊆ stack_free (heap_typing s) ∧ lframe (B ∪ ptr_span out) s t) ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x)⦄"
proof -
  note G = clause_get_x(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have nf: "¬ failed cs" and rin: "r ∈ arefs (ar cs)" and ne: "clits cs r ≠ []" and l00: "0 ≤ clits cs r ! 0"
    and l0v: "lit_var (clits cs r ! 0) < nv cs"
    using ok by (simp_all add: lk_ok_def)
  note C = clause_ptr_x[OF rep wf rin] and CC = clause_cells[OF clause_ptr_x(1)[OF rep wf rin]]
  let ?c = "cpt s (sar p) (ar cs) r"
  have szL: "unat (MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c))) = length (clits cs r)"
    using CC(1) by (simp add: clits_def)
  have sz0: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c)) = 0) = (clits cs r = [])"
    using szL by (metis length_0_conv unat_eq_zero)
  have l0: "0 < length (c_lits (cl cs r))" using ne by (simp add: clits_def)
  have rg: "- 2147483648 ≤ clits cs r ! 0" "clits cs r ! 0 ≤ 2147483647" using CC(4)[OF l0] by (simp_all add: clits_def)
  have x0: "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))) = clits cs r ! 0"
    using CC(3)[OF l0] sint_woi[OF rg] by (simp add: clits_def)
  have vx: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (literals_C (heap_MsClause_C s ?c))))"
    using CC(2)[OF l0] by simp
  have lf: "lit_of (ms_lit_from_int' (clits cs r ! 0)) = clits cs r ! 0" by (rule ms_lit_from_int'_spec[OF rg])
  note T = lk_tail_frame[OF rep lr vo lo nf, of "ms_lit_from_int' (clits cs r ! 0)" r, unfolded lf, OF l00 l0v]
  define vv where "vv = (if lk_val cs r then 1 else 0 :: 8 word)"
  have T': "lk_tail p r out (ms_lit_from_int' (clits cs r ! 0)) ∙ s ⦃λres t. res = Result 1 ∧ heap_w8 t out = vv ∧
     (∃B. B ⊆ stack_free (heap_typing s) ∧ lframe (B ∪ ptr_span out) s t) ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x)⦄"
    by (rule runs_to_weaken[OF T]) (simp add: vv_def lk_val_def)
  show ?thesis
    unfolding lk_unf vv_def[symmetric]
    apply runs_to_vcg
    apply (simp_all add: vs G rin nf fr C(2,3) sz0 ne x0 vx split del: if_split)
    apply runs_to_vcg
    apply (simp_all add: vs G rin nf fr C(2,3) sz0 ne x0 vx split del: if_split)
    by (rule runs_to_weaken[OF T']) simp
qed

text ‹Copy of ‹gst_frame› (GC2.thy).›
lemma gst_frame_x:
  assumes G: "gstX p tgt S0 R ρ T c t" and fr: "lframe X t u" and d: "X ∩ (sfp t p ∪ arena_fp t tgt) = {}"
  shows "gstX p tgt S0 R ρ T c u ∧ sfp u p = sfp t p ∧ arena_fp u tgt = arena_fp t tgt"
proof -
  have g: "solver_rep t p c" "arena_rep t tgt T" using G by (simp_all add: gstX_def)
  have s: "solver_rep u p c ∧ sfp u p = sfp t p" by (rule solver_rep_frame[OF g(1) fr]) (use d in blast)
  have a: "arena_rep u tgt T ∧ arena_fp u tgt = arena_fp t tgt" by (rule arena_rep_frame[OF g(2) fr]) (use d in blast)
  show ?thesis using G s a by (simp add: gstX_def)
qed

text ‹Copy of ‹trR› (GC2.thy).›
definition trRX where
  "trRX p tgt S0 R ρ c v reason reasons r t ≡
     (r = Exn (0::8 word) ∧ Dead t p ∧ (∃T. arena_rep t tgt T) ∧ arena_fp t tgt ∩ sfp t p = {}) ∨
     (r = Result () ∧ (∃ρ' T'. gstX p tgt S0 (insert reason R) ρ' T'
          ((cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 (insert reason R) ρ' (ptr_val tgt)⦈) t ∧
        (∀x∈R. ρ' x = ρ x) ∧ MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons))"

text ‹Copy of ‹gloc_fail› (GC2.thy).›
lemma gloc_fail_x:
  assumes L: "gloc p tgt s1 X t" and G: "gstX p tgt S0 R ρ T c t"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ gloc p tgt s1 X u ∧ Dead u p ∧ (∃T. arena_rep u tgt T) ∧
                                  arena_fp u tgt ∩ sfp u p = {}⦄"
  by (rule runs_to_weaken[OF gc_fail_x[OF G gstep_refl]]) (use gloc_step[OF L] in ‹auto simp: gdead_def›)

text ‹Copy of ‹tr_reloc_branch› (GC2.thy).›
lemma tr_reloc_branch_x:
  assumes Gw: "gstX p tgt S0 R ρ T c w" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "v < length (rsn c)" and rin: "rsn c ! v ∈ arefs S0"
    and dw: "MsCRefVec_C.data_C (heap_MsCRefVec_C w (cvp p CReasons)) = reasons" and var: "uint var = int v"
    and L: "gloc p tgt s1 X w"
    and Qh: "⋀r t. gloc p tgt s1 X t ⟹ (∃cs'. solver_rep t p cs') ⟹ (∃T'. arena_rep t tgt T') ⟹
                  trRX p tgt S0 R ρ c v (rsn c ! v) reasons r t ⟹ Q r t"
  shows "ms_arena_reloc' (sar p) (reasons +⇩p uint var) tgt ∙ w
     ⦃λRes b t. when (b = 0) (liftE (solver_fail' p) >>= throw) ∙ t ⦃Q⦄⦄"
proof -
  have k: "v < length (cget CReasons c)" using v by simp
  have vin: "cget CReasons c ! v ∈ arefs S0" using rin by simp
  have rep: "solver_rep w p c" and dt: "arena_fp w tgt ∩ sfp w p = {}" using Gw by (simp_all add: gstX_def)
  have qs: "ptr_span (cvp p CReasons) ⊆ sfp w p" "ptr_span (cvp p CReasons) ∩ alloc.blk w (sar p) = {}"
    using cvp_struct[of p CReasons] span_sfp[of p w] alloc_blk_disj(1)[OF rep] by blast+
  note C = gc_reloc_cvec_x[OF Gw wf0 nr0 k vin, unfolded dw var[symmetric]]
  show ?thesis
    apply (rule runs_to_weaken[OF C])
    subgoal premises Q for r t
    proof -
      have gs: "gstep p tgt w {} t" and kp: "rkeep p tgt (reasons +⇩p uint var) w t" using Q by blast+
      have L1: "gloc p tgt s1 X t" by (rule gloc_step[OF L gs])
      have dk: "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons"
        using rkeep_heaps(1)[OF kp rep dt qs] dw by simp
      consider (z) "r = Result 0" "gstX p tgt S0 R ρ T c t"
        | (o) ρ'' T'' where "r = Result 1" "gstX p tgt S0 (insert (rsn c ! v) R) ρ'' T''
             ((cupd CReasons (λxs. xs[v := ρ'' (rsn c ! v)]) c)⦇ar := gc_mark S0 (insert (rsn c ! v) R) ρ'' (ptr_val tgt)⦈) t"
             "∀x∈R. ρ'' x = ρ x"
        using Q by auto
      then show ?thesis
      proof cases
        case z
        show ?thesis using z(1)
          supply runs_to_weaken[OF gloc_fail_x[OF L1 z(2)], runs_to_vcg]
          apply simp
          apply runs_to_vcg
          by (rule Qh) (auto simp: trRX_def Dead_def)
      next
        case o
        have "trRX p tgt S0 R ρ c v (rsn c ! v) reasons (Result ()) t"
          unfolding trRX_def using o(2,3) dk by blast
        moreover have "∃cs'. solver_rep t p cs'" "∃T'. arena_rep t tgt T'" using o(2) by (auto simp: gstX_def)
        ultimately show ?thesis using o(1) L1 Qh by simp
      qed
    qed
    done
qed

text ‹Copy of ‹trR_frame› (GC2.thy).›
lemma trR_frame_x:
  assumes R: "trRX p tgt S0 R ρ c v reason reasons r t" and d: "X ∩ (sfp t p ∪ arena_fp t tgt) = {}"
    and fr: "lframe X t u"
  shows "trRX p tgt S0 R ρ c v reason reasons r u"
proof -
  have dS: "ptr_span (cvp p CReasons) ∩ X = {}" using d cvp_struct[of p CReasons] span_sfp[of p t] by blast
  show ?thesis
  proof (cases "r = Result ()")
    case True
    then obtain ρ' T' where o: "gstX p tgt S0 (insert reason R) ρ' T'
          ((cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 (insert reason R) ρ' (ptr_val tgt)⦈) t"
        "∀x∈R. ρ' x = ρ x" "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons"
      using R by (auto simp: trRX_def)
    have "gstX p tgt S0 (insert reason R) ρ' T'
          ((cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 (insert reason R) ρ' (ptr_val tgt)⦈) u"
      using gst_frame_x[OF o(1) fr d] by blast
    moreover have "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
      using heap_MsCRefVec_C_lframe'[OF fr dS] o(3) by simp
    ultimately show ?thesis using True o(2) by (auto simp: trRX_def)
  next
    case False
    then have o: "r = Exn 0" "Dead t p" "∃T. arena_rep t tgt T" "arena_fp t tgt ∩ sfp t p = {}"
      using R by (auto simp: trRX_def)
    obtain cs where cs: "solver_rep t p cs" using o(2) by (auto simp: Dead_def)
    obtain T where T: "arena_rep t tgt T" using o(3) by blast
    have "Dead u p" by (rule Dead_frame[OF o(2) fr]) (use d in blast)
    moreover have "sfp u p = sfp t p" using solver_rep_frame[OF cs fr] d by blast
    moreover have "arena_rep u tgt T ∧ arena_fp u tgt = arena_fp t tgt" using arena_rep_frame[OF T fr] d by blast
    ultimately show ?thesis using o by (auto simp: trRX_def)
  qed
qed

text ‹Copy of ‹tr_reason_spec› (GC2.thy).›
lemma tr_reason_spec_x:
  assumes G: "gstX p tgt S0 R ρ T c u0" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "v < length (rsn c)" and lr: "length (rsn c) = nv c"
    and rs: "reasons = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp p CReasons))"
    and var: "uint var = int v" and rn: "reason = rsn c ! v"
    and ok: "reason ≠ cref_undef ⟹ reason ∈ arefs S0 ∧ (reason ∉ R ⟶ lk_ok c reason ∧ lk_val c reason)"
  shows "tr_reason p tgt reasons var reason ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀x. r = Result x ⟶ (∃R' ρ' T'. gstX p tgt S0 R' ρ' T'
          ((if reason = cref_undef then c else cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = (if reason = cref_undef then R else insert reason R) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
        MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons))⦄"
proof (cases "reason = cref_undef")
  case True
  have "c⦇ar := gc_mark S0 R ρ (ptr_val tgt)⦈ = c" using G by (simp add: gstX_def)
  then show ?thesis unfolding tr_reason_def using True G rs
    apply (simp add: cref_undef_def)
    apply runs_to_vcg
    by (intro exI[of _ ρ]) auto
next
  case False
  have g: "solver_rep u0 p c" "ar c = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep u0 tgt T" "relinvX S0 R ρ T"
    "arena_fp u0 tgt ∩ sfp u0 p = {}"
    using G by (simp_all add: gstX_def)
  have wfc: "arena_wfx (ar c)" using g(2) wf0 by simp
  have rin: "reason ∈ arefs S0" and lk: "reason ∉ R ⟹ lk_ok c reason ∧ lk_val c reason" using ok False by auto
  have rin': "reason ∈ arefs (ar c)" using rin g(2) by simp
  have gc: "ms_arena_get_const' (sar p) reason u0 = Some (cpt u0 (sar p) (ar c) reason)"
    using clause_get_x(1)[OF g(1) wfc, of reason] rin' by simp
  have nn: "cpt u0 (sar p) (ar c) reason ≠ NULL" by (rule solver_cpt_nn_x[OF g(1) wfc rin'])
  have rlc: "s_reloced (a_slots (ar c) ! aidx (ar c) reason) ⟷ reason ∈ R"
    using gc_mark_reloced_x(1)[OF wf0 rin nr0, of R ρ "ptr_val tgt"] g(2) by (simp add: aslot_def)
  define fl where "fl = (if reason ∈ R then 1 else 0 :: 8 word)"
  have rvin: "rsn c ! v ∈ arefs S0" using rin rn by simp
  show ?thesis
    unfolding tr_reason_def
    using False apply (simp add: cref_undef_def del: One_nat_def)
    apply runs_to_vcg
    apply (simp add: gc nn del: One_nat_def)
    apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises A for d ptr vs
      apply (rule runs_to_weaken[OF w8_stack_wrapG[OF g(1) g(3) A(2), where R="trRX p tgt S0 R ρ c v reason reasons"]])
        defer
        apply (erule (2) trR_frame_x)
       subgoal premises Q for r t
       proof -
         have st: "gstep p tgt u0 {} (heap_w8.stack_ptr_release 1 ptr t)"
           and R: "trRX p tgt S0 R ρ c v reason reasons r (heap_w8.stack_ptr_release 1 ptr t)" using Q by simp_all
         have rv: "root_ptr_valid (heap_typing t) ptr" using Q[THEN conjunct1, rule_format, of 0] by simp
         show ?thesis using R st False rv unfolding trRX_def gdead_def by auto
       qed
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and sf1: "sfp s1 p = sfp u0 p" and a1: "arena_rep s1 tgt T"
          and af1: "arena_fp s1 tgt = arena_fp u0 tgt" and vp: "IS_VALID(8 word) s1 ptr" and lo: "sloc s1 p (ptr_span ptr)"
          and dp: "ptr_span ptr ∩ arena_fp s1 tgt = {}" and fr1: "lframe (ptr_span ptr) u0 s1"
          using P by simp_all
        have G1: "gstX p tgt S0 R ρ T c s1" using G r1 sf1 a1 af1 by (simp add: gstX_def)
        have dps: "ptr_span ptr ∩ sfp s1 p = {}" using lo by (auto simp: sloc_def)
        have dcv: "ptr_span (cvp p CReasons) ∩ ptr_span ptr = {}"
          using dps cvp_struct[of p CReasons] span_sfp[of p s1] by blast
        have rs1: "MsCRefVec_C.data_C (heap_MsCRefVec_C s1 (cvp p CReasons)) = reasons"
          using heap_MsCRefVec_C_lframe'[OF fr1 dcv] rs by simp
        have RL: "ms_arena_relocated' (sar p) reason s1 = Some fl"
          using ms_arena_relocated'_spec_x[OF solver_rep_arena[OF r1] wfc, of reason] rin' rlc by (simp add: fl_def)
        define s2 where "s2 = heap_w8_update (λh. h(ptr := fl)) s1"
        have f12: "lframe (ptr_span ptr) s1 s2" unfolding s2_def by (rule lframe_heap_w8_upd0) simp
        have G2: "gstX p tgt S0 R ρ T c s2" and sf2: "sfp s2 p = sfp s1 p" and af2: "arena_fp s2 tgt = arena_fp s1 tgt"
          using gst_frame_x[OF G1 f12] dps dp by blast+
        have rs2: "MsCRefVec_C.data_C (heap_MsCRefVec_C s2 (cvp p CReasons)) = reasons"
          using heap_MsCRefVec_C_lframe'[OF f12 dcv] rs1 by simp
        have ty2: "heap_typing s2 = heap_typing s1" by (simp add: s2_def)
        have hw2: "heap_w8 s2 ptr = fl" by (simp add: s2_def)
        have L2: "gloc p tgt s1 (ptr_span ptr) s2"
          unfolding gloc_def
        proof (intro conjI)
          show "gstep p tgt s1 (ptr_span ptr) s2"
            by (rule gstepI[OF f12, where B="{}"]) (use sf2 af2 tkeep_typing_eq[OF ty2] in ‹auto simp: sfresh_def›)
          show "ptr_span ptr ∩ (sfp s2 p ∪ arena_fp s2 tgt) = {}" using dps dp sf2 af2 by blast
        qed (use lo ty2 in ‹auto simp: sloc_def›)
        have vp2: "IS_VALID(8 word) s2 ptr" using vp by (simp add: s2_def)
        note BR = tr_reloc_branch_x[OF _ wf0 nr0 v rvin _ var, folded rn]
        show ?thesis
        proof (cases "reason ∈ R")
          case True
          have fl1: "fl = 1" using True by (simp add: fl_def)
          show ?thesis
            apply runs_to_vcg
            apply (simp add: RL[unfolded fl1] del: One_nat_def)
            apply runs_to_vcg
            apply (simp del: One_nat_def)
            apply (rule BR[OF G2[unfolded s2_def fl1] rs2[unfolded s2_def fl1] L2[unfolded s2_def fl1]])
            by (auto simp: gloc_def)
        next
          case nR: False
          have fl0: "fl = 0" using nR by (simp add: fl_def)
          have lko: "lk_ok c reason" and lkv: "lk_val c reason" using lk nR by auto
          have lo2: "sloc s2 p (ptr_span ptr)" using lo ty2 sf2 by (simp add: sloc_def)
          note LK = ms_solver_locked'_frame_x[OF G2[unfolded gstX_def, THEN conjunct1] wfc lr vp2 lo2 lko]
          show ?thesis
            apply runs_to_vcg
            apply (simp add: RL[unfolded fl0] del: One_nat_def)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF LK[unfolded s2_def fl0]])
            subgoal premises Q for r3 t3
            proof -
              obtain B where b: "B ⊆ stack_free (heap_typing s2)" "lframe (B ∪ ptr_span ptr) s2 t3"
                using Q unfolding s2_def fl0 by blast
              have r31: "r3 = Result 1" and hw3: "heap_w8 t3 ptr = 1"
                and ty3: "∀x∈ptr_span ptr. heap_typing t3 x = heap_typing s2 x" using Q lkv by (simp_all add: s2_def fl0)
              have r2: "solver_rep s2 p c" and a2: "arena_rep s2 tgt T" using G2 by (simp_all add: gstX_def)
              have dB: "B ∩ (sfp s2 p ∪ arena_fp s2 tgt) = {}"
                using b(1) solver_rep_stack_disj[OF r2] arena_rep_stack_disj[OF a2] by blast
              have dX: "(B ∪ ptr_span ptr) ∩ (sfp s2 p ∪ arena_fp s2 tgt) = {}" using dB dps dp sf2 af2 by blast
              have G3: "gstX p tgt S0 R ρ T c t3" and sf3: "sfp t3 p = sfp s2 p" and af3: "arena_fp t3 tgt = arena_fp s2 tgt"
                using gst_frame_x[OF G2 b(2) dX] by blast+
              have dcv2: "ptr_span (cvp p CReasons) ∩ (B ∪ ptr_span ptr) = {}"
                using dX cvp_struct[of p CReasons] span_sfp[of p s2] by blast
              have rs3: "MsCRefVec_C.data_C (heap_MsCRefVec_C t3 (cvp p CReasons)) = reasons"
                using heap_MsCRefVec_C_lframe'[OF b(2) dcv2] rs2 by simp
              have tk23: "tkeep tgt s2 t3" by (rule lframe_tkeep[OF b(2)]) (use dX arena_span_sub[of tgt s2] in blast)
              have gs23: "gstep p tgt s2 (ptr_span ptr) t3"
                by (rule gstepI[OF b(2), where B=B]) (use b(1) sf3 af3 tk23 in ‹auto simp: sfresh_def›)
              have L3: "gloc p tgt s1 (ptr_span ptr) t3"
                unfolding gloc_def
              proof (intro conjI)
                have "gstep p tgt s1 (ptr_span ptr ∪ ptr_span ptr) t3"
                  by (rule gstep_trans_loc[OF _ _ gs23]) (use L2 ty2 in ‹simp_all add: gloc_def›)
                then show "gstep p tgt s1 (ptr_span ptr) t3" by simp
                show "∀x∈ptr_span ptr. heap_typing t3 x = heap_typing s1 x" using ty3 ty2 by simp
                show "ptr_span ptr ∩ (sfp t3 p ∪ arena_fp t3 tgt) = {}" using dps dp sf2 af2 sf3 af3 by blast
                show "∀x∈ptr_span ptr. fst (heap_typing t3 x)" using ty3 ty2 lo by (simp add: sloc_def)
                show "ptr_span ptr ∩ stack_free (heap_typing t3) = {}"
                proof (rule ccontr)
                  assume "ptr_span ptr ∩ stack_free (heap_typing t3) ≠ {}"
                  then obtain x where x: "x ∈ ptr_span ptr" "x ∈ stack_free (heap_typing t3)" by blast
                  have "x ∈ stack_free (heap_typing s1)" using stack_free_pt[OF x(2), of "heap_typing s1"] ty3 ty2 x(1) by simp
                  then show False using lo x(1) by (auto simp: sloc_def)
                qed
              qed
              show ?thesis
                using r31 hw3
                apply simp
                apply runs_to_vcg
                apply (simp add: hw3 del: One_nat_def)
                apply (rule BR[OF G3 rs3 L3])
                by (auto simp: gloc_def)
            qed
            done
        qed
      qed
      done
    done
qed

text ‹Copy of ‹tr_loop_spec› (GC2.thy).›
lemma tr_loop_spec_x:
  assumes G: "gstX p tgt S0 R ρ T c u0" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and lr: "length (rsn c) = nv c" and la: "length (ass c) = nv c" and nf: "¬ failed c"
    and tv: "∀l∈set (trail c). valid_lit (nv c) l" and td: "distinct (map lit_var (trail c))"
    and rok: "∀l∈set (trail c). rsn c ! lit_var l ≠ cref_undef ⟶ rsn c ! lit_var l ∈ arefs S0 ∧
               clits c (rsn c ! lit_var l) ≠ [] ∧ clits c (rsn c ! lit_var l) ! 0 = l ∧ lbool_eq (lit_value (ass c) l) 0"
    and rs: "reasons = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp p CReasons))"
  shows "tr_loop p tgt reasons ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀i. r = Result i ⟶ (∃R' ρ' T'. gstX p tgt S0 R' ρ' T'
          ((c⦇rsn := reloc_rsn c ρ'⦈)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ trr c (length (trail c)) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
        MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons))⦄"
proof -
  let ?L = "trail c" and ?own = "ptr_val tgt"
  let ?ci = "λρ' R' k. (c⦇rsn := rsn_upto c ρ' k⦈)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(i::64 word) u. ∃R' ρ' T'. gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u ∧ unat i ≤ length ?L ∧
     R' = R ∪ trr c (unat i) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gstX_def rsn_upto_0)
    then show ?thesis unfolding I_def using G rs by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  show ?thesis
    unfolding tr_loop_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ I i u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(i::64 word, u). length ?L - unat i)"])
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ trr c (unat i)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat i)"
      have rep: "solver_rep u p ?c" using ii(1) by (simp add: gstX_def)
      have tc: "iget ITrail ?c = ?L" by simp
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))) = length ?L"
        using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
      have lt: "unat i < length ?L" using P(2) sz by (simp add: word_less_nat_alt)
      let ?l = "?L ! unat i" and ?v = "lit_var (?L ! unat i)"
      note TR = bcp_ivec_read[OF rep, of "unat i" ITrail, simplified, OF lt]
      have vl: "valid_lit (nv c) ?l" using tv lt by simp
      have l0: "0 ≤ ?l" and lv: "?v < nv c" using vl by (simp_all add: valid_lit_def)
      have lb: "?l < 2^31"
      proof -
        have "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p ITrail)) +⇩p int (unat i)))) < 2^31"
          using sint_lt[of "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p ITrail)) +⇩p int (unat i)))"] by simp
        then show ?thesis using TR by simp
      qed
      note LC = lit_word_conv[OF l0 lb]
      have hw: "SCAST(32 → 32 signed) (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint i))) = word_of_int ?l"
      proof -
        have "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''trail_C'']))) +⇩p uint i))) = ?l"
          unfolding uint_nat using TR by simp
        then show ?thesis by (metis scast_def)
      qed
      have asz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IAssigns))) = nv c"
        using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] la by simp
      have nb: "¬ MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IAssigns)) ≤ (of_nat ?v :: 64 word)"
      proof -
        have "?v < 2^64" using lv asz unat_lt2p[of "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IAssigns))"] by simp
        then have uv: "unat (of_nat ?v :: 64 word) = ?v" by (simp add: unat_of_nat_eq)
        show ?thesis unfolding word_le_nat_alt uv asz using lv by simp
      qed
      have vr: "?v < length (rsn c)" using lv lr by simp
      note RS = rsn_read[OF rep, of ?v, simplified, OF vr]
      have rcur: "rsn_upto c ρ' (unat i) ! ?v = rsn c ! ?v" by (rule rsn_upto_cur[OF lt td vr])
      let ?r = "rsn c ! ?v"
      have rdv: "heap_w32 u (reasons +⇩p uint (of_nat ?v :: 64 word)) = ?r"
        using RS rcur ii(6) LC(3) by simp
      have rvv: "IS_VALID(32 word) u (reasons +⇩p uint (of_nat ?v :: 64 word))"
        using RS ii(6) LC(3) by simp
      have ok': "?r ≠ cref_undef ⟹ ?r ∈ arefs S0 ∧ (?r ∉ R' ⟶ lk_ok ?c ?r ∧ lk_val ?c ?r)"
      proof -
        assume nu: "?r ≠ cref_undef"
        have ro: "?r ∈ arefs S0" "clits c ?r ≠ []" "clits c ?r ! 0 = ?l" "lbool_eq (lit_value (ass c) ?l) 0"
          using rok nth_mem[OF lt] nu by auto
        have cl: "clits ?c ?r = clits c ?r"
        proof -
          have "aclause (gc_mark S0 R' ρ' ?own) ?r = aclause S0 ?r" by (rule gc_mark_aclause_x[OF wf0 ro(1)])
          moreover have "ar c = gc_mark S0 R ρ ?own" using G by (simp add: gstX_def)
          moreover have "aclause (gc_mark S0 R ρ ?own) ?r = aclause S0 ?r" by (rule gc_mark_aclause_x[OF wf0 ro(1)])
          ultimately show ?thesis by (simp add: clits_def cl_def)
        qed
        have "lk_ok ?c ?r" using ro cl nf l0 lv G by (simp add: lk_ok_def gstX_def)
        moreover have "lk_val ?c ?r" using ro cl rcur nu by (simp add: lk_val_def)
        ultimately show "?r ∈ arefs S0 ∧ (?r ∉ R' ⟶ lk_ok ?c ?r ∧ lk_val ?c ?r)" using ro by simp
      qed
      have v': "?v < length (rsn ?c)" using vr by simp
      have lr': "length (rsn ?c) = nv ?c" using lr by simp
      have rn: "?r = rsn ?c ! ?v" using rcur by simp
      note TRS = tr_reason_spec_x[OF ii(1) wf0 nr0 v' lr' ii(6)[symmetric] LC(3) rn, folded rn, OF ok']
      have i1: "unat (i + 1) = Suc (unat i)"
        using unat_suc_64[OF lt, of "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))"] sz by simp
      have M: "length ?L - unat (i + 1) < length ?L - unat i" using i1 lt by simp
      have rdv': "heap_w32 u (reasons +⇩p int ?v) = ?r" using rdv LC(3) by simp
      have rvv': "IS_VALID(32 word) u (reasons +⇩p int ?v)" using rvv LC(3) by simp
      have nb': "(of_nat ?v :: 64 word) < MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''assigns_C''])))"
        using nb by (simp add: not_le)
      have vb: "¬ 2147483647 < ?v" using lb l0 by (simp add: lit_var_def)
      have ln: "¬ ?l < 0" using l0 by simp
      have ag: "∀x∈trr c (unat i). ρ'' x = ρ' x" if "∀x∈R'. ρ'' x = ρ' x" for ρ''
        using that ii(3) by blast
      show ?thesis
        apply runs_to_vcg
        apply (simp_all add: solver_rep_valid[OF rep] TR hw ln LC nb' rdv' rvv' vb INT_MAX_def not_less[symmetric] del: One_nat_def)
        apply (rule runs_to_weaken[OF TRS])
         apply assumption
        subgoal premises Q for r t
          apply (rule conjI)
          prefer 2
          subgoal using Q gstep_trans[OF ii(5)] unfolding gdead_def by auto
          apply (intro impI)
          subgoal premises Res
          proof -
            obtain R'' ρ'' T'' where o: "gstX p tgt S0 R'' ρ'' T''
                 ((if ?r = cref_undef then ?c else cupd CReasons (λxs. xs[?v := ρ'' ?r]) ?c)⦇ar := gc_mark S0 R'' ρ'' ?own⦈) t"
                "R'' = (if ?r = cref_undef then R' else insert ?r R')" "∀x∈R'. ρ'' x = ρ' x" "gstep p tgt u {} t"
                "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons"
              using Q Res by blast
            have gs0: "gstep p tgt u0 {} t" by (rule gstep_trans[OF ii(5) o(4)])
            note ST = rsn_upto_step[OF lt td vr ag[OF o(3)]]
            have st: "gstX p tgt S0 R'' ρ'' T'' (?ci ρ'' R'' (Suc (unat i))) t ∧ R'' = R ∪ trr c (Suc (unat i))"
            proof (cases "?r = cref_undef")
              case True
              then show ?thesis using o(1,2) ST(1)[OF True] ii(3) by simp
            next
              case False
              then show ?thesis using o(1,2) ST(2)[OF False] ii(3) by (simp add: comp_def)
            qed
            have "I (i + 1) t" unfolding I_def i1
              using st lt o(3) ii(3,4) gs0 o(5)
              by (intro exI[of _ R''] exI[of _ ρ''] exI[of _ T'']) auto
            moreover have "IS_VALID(MsSolver_C) t p" using o(1) by (auto simp: gstX_def intro: solver_rep_valid)
            ultimately show ?thesis using M
              by runs_to_vcg
          qed
          done
        done
    qed
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gstX p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ trr c (unat i)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat i))" using ii(1) by (simp add: gstX_def)
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p ITrail))) = length ?L"
        using int.rep_len[OF solver_rep_ivec_rep[OF rep, of ITrail, THEN conjunct1]] by simp
      have e: "unat i = length ?L" using P(2) sz ii(2) by (auto simp: word_less_nat_alt)
      have ra: "rsn_upto c ρ' (unat i) = reloc_rsn c ρ'" using e by (simp add: rsn_upto_all)
      show ?thesis using ii e ra by (simp, blast)
    qed
    subgoal using I0 by simp
    subgoal by simp
    subgoal using I0 by simp
    done
qed


section ‹Cleaning the watch lists under ‹arena_wfx› (copies from BCP.thy)›

text ‹Copy of ‹ms_solver_clean_watch'_spec› (BCP.thy).›
lemma ms_solver_clean_watch'_spec_x:
  assumes rep: "solver_rep s p cs" and wf: "arena_wfx (ar cs)" and xb: "x < 2^31"
  shows "ms_solver_clean_watch' p x ∙ s ⦃λr t.
     if cw_ok cs x then r = Result 1 ∧ solver_rep t p (clean_watch_eff cs (nat x)) ∧ sstep s p {} t ∧
                        wdata t (swl p) = wdata s (swl p)
     else r = Result 0 ∧ Dead t p ∧ sstep s p {} t⦄"
proof (cases "failed cs ∨ x < 0 ∨ length (cst.wl cs) ≤ nat x")
  case True
  then show ?thesis
    unfolding ms_solver_clean_watch'_def
    supply bcp_solver_fail'_vcg[OF rep sstep_refl, runs_to_vcg]
    apply runs_to_vcg
    using True solver_rep_valid[OF rep] bcp_failed_read[OF rep] wl_range_test[OF rep _ xb]
    by (auto simp: cw_ok_def)
next
  case False
  then obtain n where xn: "x = int n" and nl: "n < length (cst.wl cs)" and nf: "¬ failed cs"
    by (metis nat_int nonneg_int_cases not_le not_less)
  have xr: "0 ≤ x" "x < 2^31" using False xb by auto
  have rng: "¬ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C s (swl p)) ≤ SCAST(32 signed → 64) (word_of_int x))"
    using wl_range_test[OF rep xr] nl xn by simp
  note R0 = wl_read[OF rep nl]
  let ?ws = "fst (cst.wl cs ! n)"
  let ?E = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C s (ent s (swl p) n))"
  show ?thesis
    unfolding ms_solver_clean_watch'_def
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] by simp
    subgoal using bcp_failed_read[OF rep] nf xr rng by simp
    subgoal using bcp_failed_read[OF rep] nf xr rng by simp
    subgoal using R0(1) xn by simp
    subgoal using R0(1) xn by simp
    apply (simp only: xn R0(2))
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀ij. r = Result ij ⟶ cw_inv s p cs n ?E ij u) ∧
                    (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s p {} u ∧ ¬ cw_ok cs (int n))" and
           R="measure (λ(ij, u). length ?ws - unat (fst ij))"])
    subgoal premises P for a u
    proof -
      obtain i j where a: "a = (i, j)" by (cases a)
      have inv: "cw_inv s p cs n ?E (i, j) u" using P(4) a by simp
      let ?b = "snd (cst.wl cs ! n)"
      obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈)" and st: "sstep s p {} u"
        and l: "length ws' = length ?ws" and dr: "drop (unat i) ws' = drop (unat i) ?ws"
        and wd: "wdata u (swl p) = wdata s (swl p)" and E: "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent s (swl p) n)) = ?E"
        using inv unfolding cw_inv_def by auto
      let ?cs = "cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈"
      have xl': "n < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! n = (ws', ?b)" using nl by simp_all
      note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd E]
      have lt: "unat i < length ?ws"
        using P(5) R(3) l by (simp add: a wl_entries_heap word_less_nat_alt)
      have ilt: "unat i < length ws'" using lt l by simp
      let ?w = "?ws ! unat i"
      have wi: "ws' ! unat i = ?w" using arg_cong[OF dr, of "λl. l ! 0"] ilt lt by simp
      have cv: "IS_VALID(MsWatcher_C) u (?E +⇩p uint i)" unfolding uint_nat by (rule R(6)[OF ilt])
      have rd: "MsWatcher_C.reference_C (heap_MsWatcher_C u (?E +⇩p uint i)) = wref ?w"
        unfolding uint_nat using R(7)[OF ilt] wi by (simp add: wenc_def)
      have arc: "ar ?cs = ar cs" by simp
      have wf': "arena_wfx (ar ?cs)" using wf by simp
      note G = clause_get_x(1)[OF r wf', of "wref ?w", unfolded arc]
      have szb: "length ?ws ≤ unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C u (ent s (swl p) n)))"
        using R(3) l by simp
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF lt szb])
      have M: "length ?ws - unat (i + 1) < length ?ws - unat i" using i1 lt by simp
      show ?thesis
      proof (cases "wref ?w ∈ arefs (ar cs)")
        case False
        have nok: "¬ cw_ok cs (int n)"
          using False lt by (auto simp: cw_ok_def)
        show ?thesis
          unfolding a prod.case
          supply bcp_solver_fail'_vcg[OF r st, runs_to_vcg]
          apply runs_to_vcg
          apply (simp_all add: cv rd G False)
          apply runs_to_vcg
          using nok by simp_all
      next
        case True
        note C = clause_ptr_x[OF r wf', of "wref ?w", unfolded arc, OF True]
        have mk: "(mark_C (heap_MsClause_C u (cpt u (sar p) (ar cs) (wref ?w))) ≠ 1) = cw_keep cs ?w"
          using clause_fields_read(2)[OF C(1)] by (simp add: cw_keep_def cl_def)
        note K = cw_step_keep[OF inv nl lt _ True] and S = cw_step_skip[OF inv nl lt _ True]
        show ?thesis
          unfolding a prod.case
          apply runs_to_vcg
          apply (simp_all add: cv rd G True C)
          apply runs_to_vcg
          subgoal by (rule C(3))
          subgoal using mk K unfolding uint_nat by simp
          subgoal using mk K unfolding uint_nat by simp
          subgoal using M by simp
          subgoal using mk S by simp
          subgoal using M by simp
          done
      qed
    qed
    subgoal premises P for a u
    proof -
      obtain i j where a: "a = (i, j)" by (cases a)
      have inv: "cw_inv s p cs n ?E (i, j) u" using P(4) a by simp
      let ?b = "snd (cst.wl cs ! n)"
      obtain ws' where r: "solver_rep u p (cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈)"
        and l: "length ws' = length ?ws" and wd: "wdata u (swl p) = wdata s (swl p)"
        using inv unfolding cw_inv_def by auto
      let ?cs = "cs⦇cst.wl := (cst.wl cs)[n := (ws', ?b)]⦈"
      have xl': "n < length (cst.wl ?cs)" and wx: "cst.wl ?cs ! n = (ws', ?b)" using nl by simp_all
      note R = wl_read[OF r xl', unfolded wx fst_conv snd_conv wd]
      have ge: "length ?ws ≤ unat i"
        using P(5) R(3) l by (simp add: a wl_entries_heap word_less_nat_alt)
      note X = cw_exit[OF inv nl ge]
      have ok: "cw_ok cs (int n)" using X nf nl by (simp add: cw_ok_def)
      show ?thesis
        unfolding a
        apply simp
        apply runs_to_vcg
        using X ok by simp_all
    qed
    subgoal by simp
    subgoal by simp
    subgoal using cw_inv_init[OF rep nl] by simp
    done
qed

text ‹Copy of ‹ms_solver_clean_watch'_vcg› (BCP.thy).›
lemma ms_solver_clean_watch'_vcg_x:
  assumes "solver_rep s p cs" "arena_wfx (ar cs)" "x < 2^31"
    and "⋀t. cw_ok cs x ⟹ solver_rep t p (clean_watch_eff cs (nat x)) ⟹ sstep s p {} t ⟹
             wdata t (swl p) = wdata s (swl p) ⟹ Q (Result 1) t"
    and "⋀t. ¬ cw_ok cs x ⟹ Dead t p ⟹ sstep s p {} t ⟹ Q (Result 0) t"
  shows "ms_solver_clean_watch' p x ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_solver_clean_watch'_spec_x[OF assms(1-3)]]) (auto split: if_splits intro: assms(4,5))

text ‹Copy of ‹ms_solver_clean_all_watches'_spec› (BCP.thy).›
lemma ms_solver_clean_all_watches'_spec_x:
  assumes rep: "solver_rep s p cs" and wf: "arena_wfx (ar cs)"
  shows "ms_solver_clean_all_watches' p ∙ s ⦃λr t.
     if failed cs then r = Result 0 ∧ t = s
     else if clean_ok cs (dirties cs) then r = Result 1 ∧ solver_rep t p (clean_all_eff cs) ∧ sstep s p {} t
     else r = Result 0 ∧ Dead t p ∧ sstep s p {} t⦄"
proof (cases "failed cs")
  case True
  then show ?thesis
    unfolding ms_solver_clean_all_watches'_def
    apply runs_to_vcg
    using solver_rep_valid[OF rep] bcp_failed_read[OF rep] by simp_all
next
  case False
  let ?ds = "dirties cs"
  have dr: "irange ?ds" using solver_rep_ivec_rep[OF rep, of IDirties] by simp
  show ?thesis
    unfolding ms_solver_clean_all_watches'_def
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] by simp
    subgoal using bcp_failed_read[OF rep] False by simp
    subgoal using bcp_failed_read[OF rep] False by simp
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ ca_inv s p cs i u) ∧
                    (∀e. r = Exn e ⟶ e = 0 ∧ Dead u p ∧ sstep s p {} u ∧ ¬ clean_ok cs ?ds)" and
           R="measure (λ(i, u). length ?ds - unat i)"])
    subgoal premises P for i u
    proof -
      have inv: "ca_inv s p cs i u" using P(2) by simp
      let ?ci = "foldl clean_step cs (take (unat i) ?ds)"
      have il: "unat i ≤ length ?ds" and okp: "clean_ok cs (take (unat i) ?ds)" and ri: "solver_rep u p ?ci"
        and st: "sstep s p {} u" and wd: "wdata u (swl p) = wdata s (swl p)"
        using inv by (simp_all add: ca_inv_def)
      note FS = clean_fold_sel[OF okp]
      have sel: "ar ?ci = ar cs" "dirties ?ci = ?ds" "length (cst.wl ?ci) = length (cst.wl cs)" using FS by simp_all
      have wfi: "arena_wfx (ar ?ci)" using wf sel by simp
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IDirties))) = length ?ds"
        using int.rep_len[OF solver_rep_ivec_rep[OF ri, of IDirties, THEN conjunct1]] sel by simp
      have lt: "unat i < length ?ds" using P(3) sz by (simp add: word_less_nat_alt)
      let ?d = "?ds ! unat i"
      have D: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p IDirties)) +⇩p int (unat i))) ∧
               sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (ivp p IDirties)) +⇩p int (unat i)))) = ?d"
        using bcp_ivec_read[OF ri, of "unat i" IDirties] sel lt by simp
      have db: "- (2^31) ≤ ?d" "?d < 2^31" using dr lt by (auto simp: irange_def)
      have i1: "unat (i + 1) = Suc (unat i)"
        using unat_suc_64[OF lt, of "MsIntVec_C.size_C (heap_MsIntVec_C u (ivp p IDirties))"] sz by simp
      have tk: "take (unat (i + 1)) ?ds = take (unat i) ?ds @ [?d]"
        using i1 lt by (simp add: take_Suc_conv_app_nth)
      have M: "length ?ds - unat (i + 1) < length ?ds - unat i" using i1 lt by simp
      have split: "clean_ok cs ?ds ⟹ clean_ok ?ci [?d]"
      proof -
        assume ok: "clean_ok cs ?ds"
        have "?ds = take (unat i) ?ds @ [?d] @ drop (Suc (unat i)) ?ds" using lt by (simp add: id_take_nth_drop)
        then have "clean_ok cs (take (unat i) ?ds @ [?d] @ drop (Suc (unat i)) ?ds)" using ok by simp
        then show ?thesis by (simp add: clean_ok_append)
      qed
      let ?c = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''dirties_C'']))) +⇩p uint i)"
      have cv: "IS_VALID(32 word) u ?c" unfolding uint_nat using D by simp
      have lv: "sint (heap_w32 u ?c) = ?d" unfolding uint_nat using D by simp
      have sc: "SCAST(32 → 64) (heap_w32 u ?c) = (word_of_int ?d :: 64 word)" using lv by (simp add: scast_eq)
      have sc': "SCAST(32 signed → 64) (word_of_int ?d) = (word_of_int ?d :: 64 word)" by (rule scast_wi[OF db])
      have rt64: "0 ≤ ?d ⟹ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p)) ≤ (word_of_int ?d :: 64 word))
                    ⟷ length (cst.wl cs) ≤ nat ?d"
        using wl_size_read[OF ri] sel db by (simp add: word_le_nat_alt wi64_unat)
      show ?thesis
      proof (cases "0 ≤ ?d ∧ nat ?d < length (cst.wl cs)")
        case False
        have nok: "¬ clean_ok cs ?ds" using split False sel by auto
        show ?thesis
          supply bcp_solver_fail'_vcg[OF ri st, runs_to_vcg]
          apply runs_to_vcg
          using cv lv sc sc' rt64 False nok by (auto simp: not_le)
      next
        case True
        then obtain m where dm: "?d = int m" and ml: "m < length (cst.wl ?ci)" using sel
          by (metis nat_eq_iff nat_less_iff)
        have mb: "int m < 2^31" using db dm by simp
        have rtm: "¬ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p)) ≤ (word_of_int (int m) :: 64 word))"
          using rt64 True dm by simp
        have rtm': "¬ (MsWatchListVec_C.size_C (heap_MsWatchListVec_C u (swl p)) ≤ (word_of_nat m :: 64 word))"
          using rtm by simp
        note W = wl_read[OF ri ml, unfolded wd]
        have dnext: "foldl clean_step cs (take (unat (i + 1)) ?ds) = clean_step ?ci (int m)" using tk dm by simp
        have okn: "clean_ok ?ci [int m] ⟹ clean_ok cs (take (unat (i + 1)) ?ds)" using okp tk dm by (simp add: clean_ok_append)
        have i1l: "unat (i + 1) ≤ length ?ds" using i1 lt by simp
        show ?thesis
        proof (cases "snd (cst.wl ?ci ! m)")
          case False
          have cs_eq: "clean_step ?ci (int m) = ?ci" using False by (simp add: clean_step_def)
          have I: "ca_inv s p cs (i + 1) u"
            unfolding ca_inv_def using okn dnext cs_eq ri st wd i1l False ml by (simp add: clean_ok.simps)
          show ?thesis
            apply runs_to_vcg
            using cv lv sc sc' rtm rtm' W dm False I M by simp_all
        next
          case dt: True
          note CW = ms_solver_clean_watch'_vcg_x[OF ri wfi mb]
          have stepeq: "clean_watch_eff ?ci (nat (int m)) = clean_step ?ci (int m)" using dt by (simp add: clean_step_def)
          have I: "⋀t. cw_ok ?ci (int m) ⟹ solver_rep t p (clean_watch_eff ?ci (nat (int m))) ⟹ sstep u p {} t ⟹
                      wdata t (swl p) = wdata u (swl p) ⟹ ca_inv s p cs (i + 1) t"
            unfolding ca_inv_def using okn stepeq dnext bcp_sstep_trans[OF st] i1l ml dt wd
            by (simp add: clean_ok.simps)
          have F: "¬ cw_ok ?ci (int m) ⟹ ¬ clean_ok cs ?ds" using split dm dt by auto
          have dz: "MsWatchList_C.dirty_C (heap_MsWatchList_C u (wdata s (swl p) +⇩p int m)) ≠ 0" using W(4) dt by simp
          show ?thesis
            apply runs_to_vcg
            apply (simp_all add: cv lv sc sc' rtm rtm' W dm dt dz)
            apply (rule CW)
            subgoal for t
              apply runs_to_vcg
              using I[of t] M by simp_all
            subgoal for t
              apply runs_to_vcg
              using F bcp_sstep_trans[OF st] by simp_all
            done
        qed
      qed
    qed
    subgoal premises P for i u
    proof -
      have inv: "ca_inv s p cs i u" using P(2) by simp
      let ?ci = "foldl clean_step cs (take (unat i) ?ds)"
      have il: "unat i ≤ length ?ds" and okp: "clean_ok cs (take (unat i) ?ds)" and ri: "solver_rep u p ?ci"
        and st: "sstep s p {} u"
        using inv by (simp_all add: ca_inv_def)
      note FS = clean_fold_sel[OF okp]
      have sel: "dirties ?ci = ?ds" using FS by simp_all
      have ie: "unat i = length ?ds"
        using P(3) bcp_ivec_read[OF ri, of 0 IDirties] il int.rep_len[OF solver_rep_ivec_rep[OF ri, of IDirties, THEN conjunct1]] sel
        by (simp add: word_less_nat_alt)
      have ok: "clean_ok cs ?ds" and ci: "?ci = foldl clean_step cs ?ds" using okp ie by simp_all
      note SW = solver_rep_ivec_size_write[OF ri, of IDirties 0, simplified]
      have e: "iupd IDirties (take 0) ?ci = clean_all_eff cs" using ci by (simp add: clean_all_eff_def)
      show ?thesis
        apply simp
        apply runs_to_vcg
        using SW e ok bcp_sstep_trans[OF st] False by auto
    qed
    subgoal using False by simp
    subgoal by simp
    subgoal using rep False by (simp add: ca_inv_def)
    done
qed


section ‹‹ms_solver_reloc_all› from a partial relocation state›

text ‹Generalisation of ‹ms_solver_reloc_all'_spec› (GC2.thy):
  - the solver arena is the source ‹S0› (‹arena_wfx›, slack and a cleared
    extra-field flag allowed) already marked by an earlier relocation into the
    same target (‹R0›, ‹ρ0›, ‹T0›; ‹ms_simp_reloc_all› runs first), and the
    target may have the extra field (‹gstX›);
  - instead of ‹solver_wf›, the hypotheses list exactly what the program
    needs: cleaning succeeds, and every reference it relocates (watchers
    after cleaning, reasons of trail variables, ‹learnts›, ‹clauses›) is a
    slot of ‹S0›; reasons are the clauses implying their trail literal.
  The relocated set is ‹R0› plus everything reachable from the solver.›
lemma ms_solver_reloc_all'_spec_x:
  assumes G: "gstX p tgt S0 R0 ρ0 T0 c s" and wf0: "arena_wfx S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and nf: "¬ failed c" and cok: "clean_ok c (dirties c)"
    and L1: "wrs (cst.wl (clean_all_eff c)) ⊆ arefs S0"
    and lr: "length (rsn c) = nv c" and la: "length (ass c) = nv c"
    and tv: "∀l∈set (trail c). valid_lit (nv c) l" and td: "distinct (map lit_var (trail c))"
    and rok: "∀l∈set (trail c). rsn c ! lit_var l ≠ cref_undef ⟶ rsn c ! lit_var l ∈ arefs S0 ∧
               c_lits (aclause S0 (rsn c ! lit_var l)) ≠ [] ∧ c_lits (aclause S0 (rsn c ! lit_var l)) ! 0 = l ∧
               lbool_eq (lit_value (ass c) l) 0"
    and Ll: "set (lrn c) ⊆ arefs S0" and Lc: "set (cls c) ⊆ arefs S0"
  shows "ms_solver_reloc_all' p tgt ∙ s ⦃λr t. (r = Result 0 ∧ gdead p tgt s t) ∨
     (r = Result 1 ∧ (∃R ρ T. gstX p tgt S0 R ρ T ((gc_reloc (clean_all_eff c) ρ T)⦇ar := gc_mark S0 R ρ (ptr_val tgt)⦈) t ∧
         R = R0 ∪ wrs (cst.wl (clean_all_eff c)) ∪ trr c (length (trail c)) ∪ set (lrn c) ∪ set (cls c) ∧
         (∀x∈R0. ρ x = ρ0 x) ∧ gstep p tgt s {} t))⦄"
proof -
  have g0: "solver_rep s p c" "ar c = gc_mark S0 R0 ρ0 (ptr_val tgt)" "arena_rep s tgt T0" "relinvX S0 R0 ρ0 T0"
    "arena_fp s tgt ∩ sfp s p = {}" "a_xfield T0 = a_xfield S0"
    using G by (simp_all add: gstX_def)
  note rep = g0(1) and rt = g0(3) and dt = g0(5)
  have aw: "arena_wfx (ar c)" using g0(2) wf0 by simp
  have fr: "failed_C (heap_MsSolver_C s p) = 0" using bcp_failed_read[OF rep] nf by simp
  have ne: "tgt ≠ sar p"
  proof
    assume e: "tgt = sar p"
    have "ptr_span (sar p) ⊆ sfp s p" using fspan_sub[of p CAr] span_sfp[of p s] by auto
    moreover have "ptr_span tgt ⊆ arena_fp s tgt" by (rule arena_span_sub)
    ultimately show False using e dt ptr_span_self[of tgt] by blast
  qed
  obtain W where W0: "foldl clean_step c (dirties c) = c⦇cst.wl := W⦈"
    using clean_fold_sel[OF cok] by blast
  have W: "clean_all_eff c = c⦇cst.wl := W, dirties := []⦈"
    unfolding clean_all_eff_def W0 by simp
  show ?thesis
    unfolding ra_unf
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] .
    subgoal using fr ne by simp
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_spec_x[OF rep aw]])
    subgoal premises P for r t
    proof -
      let ?c1 = "clean_all_eff c"
      have r1: "r = Result 1" "solver_rep t p ?c1" "sstep s p {} t"
        using P nf cok by simp_all
      obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B) s t" "sfp t p ⊆ sfp s p ∪ B"
        using r1(3) by (auto simp: sstep_def)
      have a1: "arena_rep t tgt T0 ∧ arena_fp t tgt = arena_fp s tgt ∧ B ∩ arena_fp t tgt = {}"
        by (rule arena_rep_frame_sfresh[OF rt b(2) b(1)]) (use dt in blast)
      have dt1: "arena_fp t tgt ∩ sfp t p = {}" using a1 b(3) dt by blast
      have gs1: "gstep p tgt s {} t" by (rule gstep_sstep[OF r1(3) _ rt dt]) (use a1 in simp_all)
      have G1: "gstX p tgt S0 R0 ρ0 T0 ?c1 t"
        using r1(2) a1 dt1 g0(2,4,6) W by (simp add: gstX_def)
      let ?S0 = "S0" and ?own = "ptr_val tgt"
      show ?thesis
        using r1(1)
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF wl_loop_spec_x[OF G1 wf0 nr0 L1 refl]])
        subgoal premises Q for r2 t2
          apply (rule conjI)
          prefer 2
          subgoal using Q(2) gdead_trans[OF _ gs1] by auto
          apply (intro allI impI)
          subgoal premises Res2 for v2
          proof -
            obtain R1 ρ1 T1 where o2: "gstX p tgt ?S0 R1 ρ1 T1
                ((?c1⦇cst.wl := reloc_wl ρ1 (cst.wl ?c1)⦈)⦇ar := gc_mark ?S0 R1 ρ1 ?own⦈) t2"
                "R1 = R0 ∪ wrs (cst.wl ?c1)" "∀x∈R0. ρ1 x = ρ0 x" "gstep p tgt t {} t2"
              using Q(2) Res2 by auto
            let ?c2 = "(?c1⦇cst.wl := reloc_wl ρ1 (cst.wl ?c1)⦈)⦇ar := gc_mark ?S0 R1 ρ1 ?own⦈"
            have gs2: "gstep p tgt s {} t2" by (rule gstep_trans[OF gs1 o2(4)])
            have lr2: "length (rsn ?c2) = nv ?c2" and la2: "length (ass ?c2) = nv ?c2" and nf2: "¬ failed ?c2"
              using lr la nf W by simp_all
            have tv2: "∀l∈set (trail ?c2). valid_lit (nv ?c2) l" using tv W by simp
            have td2: "distinct (map lit_var (trail ?c2))" using td W by simp
            have cl2: "clits ?c2 r = c_lits (aclause S0 r)" if "r ∈ arefs ?S0" for r
              using wf0 that by (simp add: clits_def cl_def)
            have rok2: "∀l∈set (trail ?c2). rsn ?c2 ! lit_var l ≠ cref_undef ⟶ rsn ?c2 ! lit_var l ∈ arefs ?S0 ∧
                 clits ?c2 (rsn ?c2 ! lit_var l) ≠ [] ∧ clits ?c2 (rsn ?c2 ! lit_var l) ! 0 = l ∧
                 lbool_eq (lit_value (ass ?c2) l) 0"
            proof (intro ballI impI)
              fix l assume l: "l ∈ set (trail ?c2)" and nu: "rsn ?c2 ! lit_var l ≠ cref_undef"
              then have l': "l ∈ set (trail c)" "rsn c ! lit_var l ≠ cref_undef" using W by simp_all
              note F = rok[rule_format, OF l']
              show "rsn ?c2 ! lit_var l ∈ arefs ?S0 ∧ clits ?c2 (rsn ?c2 ! lit_var l) ≠ [] ∧
                    clits ?c2 (rsn ?c2 ! lit_var l) ! 0 = l ∧ lbool_eq (lit_value (ass ?c2) l) 0"
                using F cl2[of "rsn c ! lit_var l"] W by simp
            qed
            have v2: "IS_VALID(MsSolver_C) t2 p" using o2(1) by (auto simp: gstX_def intro: solver_rep_valid)
            show ?thesis
              apply runs_to_vcg
              subgoal by (rule v2)
              apply (rule runs_to_weaken[OF tr_loop_spec_x[OF o2(1) wf0 nr0 lr2 la2 nf2 tv2 td2 rok2 refl, unfolded cvname.simps]])
              subgoal premises Q3 for r3 t3
                apply (rule conjI)
                prefer 2
                subgoal using Q3 gdead_trans[OF _ gs2] by auto
                apply (intro allI impI)
                subgoal premises Res3 for v3
                proof -
                  obtain R2 ρ2 T2 where o3: "gstX p tgt ?S0 R2 ρ2 T2 ((?c2⦇rsn := reloc_rsn ?c2 ρ2⦈)⦇ar := gc_mark ?S0 R2 ρ2 ?own⦈) t3"
                      "R2 = R1 ∪ trr ?c2 (length (trail ?c2))" "∀x∈R1. ρ2 x = ρ1 x" "gstep p tgt t2 {} t3"
                    using Q3 Res3 by auto
                  let ?c3 = "(?c2⦇rsn := reloc_rsn ?c2 ρ2⦈)⦇ar := gc_mark ?S0 R2 ρ2 ?own⦈"
                  have gs3: "gstep p tgt s {} t3" by (rule gstep_trans[OF gs2 o3(4)])
                  have v3: "IS_VALID(MsSolver_C) t3 p" using o3(1) by (auto simp: gstX_def intro: solver_rep_valid)
                  have L3: "set (cget CLearnts ?c3) ⊆ arefs ?S0" using Ll W by simp
                  show ?thesis
                    apply runs_to_vcg
                    subgoal by (rule v3)
                    apply (rule runs_to_weaken[OF rt_loop_spec_x[OF o3(1) wf0 nr0 L3 refl, unfolded cvname.simps]])
                    subgoal premises Q4 for r4 t4
                      apply (rule conjI)
                      prefer 2
                      subgoal using Q4 gdead_trans[OF _ gs3] by auto
                      apply (intro allI impI)
                      subgoal premises Res4 for v4
                      proof -
                        obtain R3 ρ3 T3 where o4: "gstX p tgt ?S0 R3 ρ3 T3
                            ((cupd CLearnts (λ_. map ρ3 (cget CLearnts ?c3)) ?c3)⦇ar := gc_mark ?S0 R3 ρ3 ?own⦈) t4"
                            "R3 = R2 ∪ set (cget CLearnts ?c3)" "∀x∈R2. ρ3 x = ρ2 x" "gstep p tgt t3 {} t4"
                          using Q4 Res4 by auto
                        let ?c4 = "(cupd CLearnts (λ_. map ρ3 (cget CLearnts ?c3)) ?c3)⦇ar := gc_mark ?S0 R3 ρ3 ?own⦈"
                        have gs4: "gstep p tgt s {} t4" by (rule gstep_trans[OF gs3 o4(4)])
                        have v4: "IS_VALID(MsSolver_C) t4 p" using o4(1) by (auto simp: gstX_def intro: solver_rep_valid)
                        have L4: "set (cget CClauses ?c4) ⊆ arefs ?S0" using Lc W by simp
                        show ?thesis
                          apply runs_to_vcg
                          subgoal by (rule v4)
                          apply (rule runs_to_weaken[OF rt_loop_spec_x[OF o4(1) wf0 nr0 L4 refl, unfolded cvname.simps]])
                          subgoal premises Q5 for r5 t5
                            apply (rule conjI)
                            prefer 2
                            subgoal using Q5 gdead_trans[OF _ gs4] by auto
                            apply (intro allI impI)
                            subgoal premises Res5 for v5
                            proof -
                              obtain R4 ρ4 T4 where o5: "gstX p tgt ?S0 R4 ρ4 T4
                                  ((cupd CClauses (λ_. map ρ4 (cget CClauses ?c4)) ?c4)⦇ar := gc_mark ?S0 R4 ρ4 ?own⦈) t5"
                                  "R4 = R3 ∪ set (cget CClauses ?c4)" "∀x∈R3. ρ4 x = ρ3 x" "gstep p tgt t4 {} t5"
                                using Q5 Res5 by auto
                              have gs5: "gstep p tgt s {} t5" by (rule gstep_trans[OF gs4 o5(4)])
                              have trr2: "trr ?c2 (length (trail ?c2)) = trr c (length (trail c))"
                                using W by (simp add: trr_def)
                              have R4e: "R4 = R0 ∪ wrs (cst.wl ?c1) ∪ trr c (length (trail c)) ∪ set (lrn c) ∪ set (cls c)"
                                using o5(2) o4(2) o3(2) o2(2) trr2 W by auto
                              have a43: "∀x∈R3. ρ4 x = ρ3 x" by (rule o5(3))
                              have a42: "∀x∈R2. ρ4 x = ρ2 x" using o5(3) o4(3) o4(2) by auto
                              have a41: "∀x∈R1. ρ4 x = ρ1 x" using a42 o3(3) o3(2) by auto
                              have a40: "∀x∈R0. ρ4 x = ρ0 x" using a41 o2(3) o2(2) by auto
                              have e1: "reloc_wl ρ1 (cst.wl ?c1) = reloc_wl ρ4 (cst.wl ?c1)"
                                by (rule reloc_wl_cong) (use a41 o2(2) in auto)
                              have e2: "reloc_rsn ?c1 ρ2 = reloc_rsn ?c1 ρ4"
                                by (rule reloc_rsn_cong) (use a42 o3(2) W in ‹auto simp: trr_def›)
                              have e3: "map ρ3 (lrn ?c1) = map ρ4 (lrn ?c1)"
                                using a43 o4(2) by simp
                              have G5: "gstX p tgt ?S0 R4 ρ4 T4 ((gc_reloc ?c1 ρ4 T4)⦇ar := gc_mark ?S0 R4 ρ4 ?own⦈) t5"
                                using o5(1) e1 e2 e3 by (simp add: gc_reloc_def)
                              show ?thesis unfolding R4e[symmetric] using G5 a40 gs5 by auto
                            qed
                            done
                          done
                      qed
                      done
                    done
                qed
                done
              done
          qed
          done
        done
    qed
    done
qed


section ‹The hypotheses of ‹ms_solver_reloc_all'_spec_x› under ‹swf››

lemma clean_step_sub:
  assumes "x < length (cst.wl cs)"
  shows "set (fst (cst.wl (clean_step cs d) ! x)) ⊆ set (fst (cst.wl cs ! x))"
  using assms by (cases "x = nat d") (auto simp: clean_step_def clean_watch_eff_def nth_list_update)

lemma clean_ok_arefs:
  assumes "¬ failed cs" "∀x<length (cst.wl cs). ∀w∈set (fst (cst.wl cs ! x)). wref w ∈ arefs (ar cs)"
    "∀d∈set ds. 0 ≤ d ∧ nat d < length (cst.wl cs)"
  shows "clean_ok cs ds ∧
    (∀x<length (cst.wl (foldl clean_step cs ds)). ∀w∈set (fst (cst.wl (foldl clean_step cs ds) ! x)). wref w ∈ arefs (ar cs))"
  using assms
proof (induction ds arbitrary: cs)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have d: "0 ≤ d" "nat d < length (cst.wl cs)" using Cons.prems(3) by auto
  note S = clean_step_sel[OF d(2)]
  have P2: "∀x<length (cst.wl (clean_step cs d)). ∀w∈set (fst (cst.wl (clean_step cs d) ! x)). wref w ∈ arefs (ar (clean_step cs d))"
    using Cons.prems(2) clean_step_sub[of _ cs d] S by fastforce
  have IH: "clean_ok (clean_step cs d) ds ∧
    (∀x<length (cst.wl (foldl clean_step (clean_step cs d) ds)). ∀w∈set (fst (cst.wl (foldl clean_step (clean_step cs d) ds) ! x)).
       wref w ∈ arefs (ar (clean_step cs d)))"
    by (rule Cons.IH) (use Cons.prems S P2 in auto)
  have cw: "snd (cst.wl cs ! nat d) ⟶ cw_ok cs d" using Cons.prems(1,2) d by (auto simp: cw_ok_def)
  show ?case using IH d cw S by simp
qed

lemma wrs_arefs:
  "∀x<length WL. ∀w∈set (fst (WL ! x)). wref w ∈ A ⟹ wrs WL ⊆ A"
proof
  fix r assume a: "∀x<length WL. ∀w∈set (fst (WL ! x)). wref w ∈ A" and "r ∈ wrs WL"
  then obtain y w where y: "y ∈ set WL" "w ∈ set (fst y)" "r = wref w" by (auto simp: wrs_def)
  then obtain x where "x < length WL" "y = WL ! x" by (auto simp: in_set_conv_nth)
  then show "r ∈ A" using a y by blast
qed

text ‹The hypotheses of ‹ms_solver_reloc_all'_spec_x› for a base solver
  ‹c0› with ‹swf› whose arena is marked by an earlier relocation (the
  arena and its clauses are those of ‹c0›).›
lemma swf_reloc_hyps:
  assumes sw: "swf H R X Z c0" and c: "c = c0⦇ar := gc_mark ((ar c0)⦇a_xfield := xf⦈) R0 ρ0 own⦈"
  shows "arena_wfx (ar c0)" "∀s∈set (a_slots (ar c0)). ¬ s_reloced s"
    "¬ failed c" "clean_ok c (dirties c)" "wrs (cst.wl (clean_all_eff c)) ⊆ arefs (ar c0)"
    "length (rsn c) = nv c" "length (ass c) = nv c"
    "∀l∈set (trail c). valid_lit (nv c) l" "distinct (map lit_var (trail c))"
    "∀l∈set (trail c). rsn c ! lit_var l ≠ cref_undef ⟶ rsn c ! lit_var l ∈ arefs (ar c0) ∧
       c_lits (aclause (ar c0) (rsn c ! lit_var l)) ≠ [] ∧ c_lits (aclause (ar c0) (rsn c ! lit_var l)) ! 0 = l ∧
       lbool_eq (lit_value (ass c) l) 0"
    "set (lrn c) ⊆ arefs (ar c0)" "set (cls c) ⊆ arefs (ar c0)"
proof -
  note w = swfD[OF sw]
  have S5: "arena_wf' (ar c0)" "∀s∈set (a_slots (ar c0)). ¬ s_reloced s" using w(6) by (simp_all add: SW5_def)
  show wx: "arena_wfx (ar c0)" by (rule arena_wf'_wfx[OF S5(1)])
  show "∀s∈set (a_slots (ar c0)). ¬ s_reloced s" by (rule S5(2))
  have W0: "¬ failed c0" "length (rsn c0) = nv c0" "length (ass c0) = nv c0" "length (cst.wl c0) = 2 * nv c0"
    "∀x∈set (dirties c0). 0 ≤ x ∧ x < 2 * int (nv c0)"
    using w(1) by (simp_all add: W0_def)
  show nf: "¬ failed c" "length (rsn c) = nv c" "length (ass c) = nv c" using W0 c by simp_all
  have ar: "arefs (ar c) = arefs (ar c0)" using c by simp
  have w6: "∀x<length (cst.wl c). ∀w∈set (fst (cst.wl c ! x)). wref w ∈ arefs (ar c)"
    using w(7) W0(4) ar c by (auto simp: W6_def)
  have dd: "∀d∈set (dirties c). 0 ≤ d ∧ nat d < length (cst.wl c)" using W0(4,5) c by fastforce
  note CO = clean_ok_arefs[OF nf(1) w6 dd]
  show "clean_ok c (dirties c)" using CO by simp
  show "wrs (cst.wl (clean_all_eff c)) ⊆ arefs (ar c0)"
    using wrs_arefs[of "cst.wl (foldl clean_step c (dirties c))" "arefs (ar c)"] CO ar
    by (simp add: clean_all_eff_def)
  show "∀l∈set (trail c). valid_lit (nv c) l" using w(2) c by (simp add: W1_def)
  show "distinct (map lit_var (trail c))" using W1_distinct[OF w(2)] c by simp
  have alive_arefs: "alive (ar c0) r ⟹ r ∈ arefs (ar c0)" for r by (simp add: alive_def)
  have A5_0: "{r. alive (ar c0) r} = db_refs (drop_refs R c0) ∪ X ∪ Z"
    using w(6) unfolding SW5_def by (elim conjE) assumption
  have A5_1: "∀r∈db_refs (drop_refs R c0). 2 ≤ length (clits c0 r) ∧ distinct (map lit_var (clits c0 r)) ∧
                     (∀l∈set (clits c0 r). valid_lit (nv c0) l) ∧ c_mark (cl c0 r) = 0"
    using w(6) unfolding SW5_def by (elim conjE) assumption
  have A5_2: "∀r∈R. r ∈ arefs (ar c0) ∧ ¬ alive (ar c0) r"
    using w(6) unfolding SW5_def by (elim conjE) assumption
  have dbA: "r ∈ db_refs (drop_refs R c0) ⟹ r ∈ arefs (ar c0)" for r
    using A5_0 alive_arefs by blast
  have dbL: "r ∈ db_refs (drop_refs R c0) ⟹ 2 ≤ length (clits c0 r)" for r
    using A5_1 by blast
  show "set (lrn c) ⊆ arefs (ar c0)" using dbA c by (auto simp: db_refs_drop)
  have Rs: "R ⊆ arefs (ar c0)" using A5_2 by blast
  show "set (cls c) ⊆ arefs (ar c0)" using dbA Rs c by (auto simp: db_refs_drop)
  show "∀l∈set (trail c). rsn c ! lit_var l ≠ cref_undef ⟶ rsn c ! lit_var l ∈ arefs (ar c0) ∧
       c_lits (aclause (ar c0) (rsn c ! lit_var l)) ≠ [] ∧ c_lits (aclause (ar c0) (rsn c ! lit_var l)) ! 0 = l ∧
       lbool_eq (lit_value (ass c) l) 0"
  proof (intro ballI impI)
    fix l assume l: "l ∈ set (trail c)" and nu: "rsn c ! lit_var l ≠ cref_undef"
    obtain i where i: "i < length (trail c0)" "l = trail c0 ! i" using l c by (auto simp: in_set_conv_nth)
    have w4: "W4_at (drop_refs R c0) i" using w(5) i(1) by (simp add: W4_alt)
    have nu0: "rsn c0 ! lit_var l ≠ cref_undef" using nu c by simp
    have r: "rsn c0 ! lit_var l ∈ db_refs (drop_refs R c0)" "clits c0 (rsn c0 ! lit_var l) ! 0 = l"
      using w4 nu0 i(2) by (simp_all add: W4_at_def)
    have v: "valid_lit (nv c0) l" using w(2) l c by (simp add: W1_def)
    have tl: "lbool_eq (lit_value (ass c0) l) 0" using L_VAL(1)[OF w(1) w(2) v] l c by (simp add: true_lit_def)
    show "rsn c ! lit_var l ∈ arefs (ar c0) ∧
       c_lits (aclause (ar c0) (rsn c ! lit_var l)) ≠ [] ∧ c_lits (aclause (ar c0) (rsn c ! lit_var l)) ! 0 = l ∧
       lbool_eq (lit_value (ass c) l) 0"
      using dbA[OF r(1)] dbL[OF r(1)] r(2) tl c by (auto simp: clits_def cl_def)
  qed
qed


section ‹Cleaning the watch lists preserves ‹swf› (pure)›

lemma SW5_mark_alive:
  assumes "SW5 R X Z cs" "r ∈ arefs (ar cs)" "c_mark (aclause (ar cs) r) ≠ 1"
  shows "alive (ar cs) r"
proof -
  have aw: "arena_wf' (ar cs)" using assms(1) unfolding SW5_def by (elim conjE) assumption
  have nr: "∀s∈set (a_slots (ar cs)). ¬ s_reloced s" using assms(1) unfolding SW5_def by (elim conjE) assumption
  have fm: "∀s∈set (a_slots (ar cs)). (s_freed s ∨ s_ref s ∈ Z) ⟷ c_mark (s_cl s) = 1"
    using assms(1) unfolding SW5_def by (elim conjE) assumption
  have m: "a_slots (ar cs) ! aidx (ar cs) r ∈ set (a_slots (ar cs))" using aidx_props_w2[OF aw assms(2)] by simp
  then show ?thesis using assms(2,3) nr fm by (auto simp: alive_def aclause_def)
qed

lemma SW5_db_mark:
  assumes "SW5 R X Z cs" "r ∈ db_refs (drop_refs R cs)"
  shows "c_mark (aclause (ar cs) r) = 0"
proof -
  have "∀r∈db_refs (drop_refs R cs). 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
    using assms(1) unfolding SW5_def by (elim conjE) assumption
  then show ?thesis using assms(2) by (simp add: cl_def)
qed

lemma drop_clean_watch: "drop_refs R (clean_watch_eff cs x) = clean_watch_eff (drop_refs R cs) x"
  by (simp add: clean_watch_eff_def drop_refs_def)

text ‹The W6 part of ‹clean_watch_wf› (BCP_Steps.thy), for any state in which
  a slot with mark ≠ 1 is alive and database clauses have mark ≠ 1.›
lemma clean_watch_W6:
  assumes w6: "W6 cs" and x: "x < 2 * nv cs" and lw: "length (cst.wl cs) = 2 * nv cs"
    and mk: "∀r∈arefs (ar cs). c_mark (aclause (ar cs) r) ≠ 1 ⟶ alive (ar cs) r"
    and db: "∀r∈db_refs cs. c_mark (aclause (ar cs) r) ≠ 1"
  shows "W6 (clean_watch_eff cs x)"
proof -
  let ?P = "λw. c_mark (aclause (ar cs) (wref w)) ≠ 1"
  let ?W = "(cst.wl cs)[x := (filter ?P (fst (cst.wl cs ! x)), False)]"
  have ce: "clean_watch_eff cs x = cs⦇cst.wl := ?W⦈" by (simp add: clean_watch_eff_def)
  have nth: "?W ! y = (if y = x then (filter ?P (fst (cst.wl cs ! x)), False) else cst.wl cs ! y)" for y
    using x lw by simp
  have W6c: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl cs ! x)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1"
    "∀x<2 * nv cs. snd (cst.wl cs ! x) ⟶ int x ∈ set (dirties cs)"
    using w6 unfolding W6_def by blast+
  have C1: "∀y<2 * nv cs. ∀w∈set (fst (?W ! y)).
        wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int y ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (?W ! y))"
  proof (intro allI impI ballI)
    fix y w assume y: "y < 2 * nv cs" and wy: "w ∈ set (fst (?W ! y))"
    show "wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int y ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (?W ! y))"
    proof (cases "y = x")
      case True
      then have w0: "w ∈ set (fst (cst.wl cs ! x))" "?P w" using wy nth by auto
      note ww = W6c(1)[rule_format, OF x w0(1)]
      have "alive (ar cs) (wref w)" using mk ww w0(2) by blast
      then show ?thesis using ww True by simp
    next
      case False
      then show ?thesis using W6c(1) y wy nth by simp
    qed
  qed
  have C2: "∀r∈db_refs cs. ∀k<2. count_list (map wref (fst (?W ! nat (lit_neg (clits cs r ! k))))) r = 1"
  proof (intro allI impI ballI)
    fix r k assume r: "r ∈ db_refs cs" and k: "k < (2::nat)"
    have "∀w∈set (fst (cst.wl cs ! x)). wref w = r ⟶ ?P w" using db r by auto
    then show "count_list (map wref (fst (?W ! nat (lit_neg (clits cs r ! k))))) r = 1"
      using W6c(2) r k nth count_list_filter_wref by (cases "nat (lit_neg (clits cs r ! k)) = x") auto
  qed
  have C3: "∀y<2 * nv cs. snd (?W ! y) ⟶ int y ∈ set (dirties cs)"
    using W6c(3) nth by simp
  show ?thesis unfolding ce W6_def using C1 C2 C3 by (simp add: clits_def cl_def db_refs_def)
qed

lemma swf_wl_upd:
  assumes w: "swf H R X Z cs" and l: "length W = length (cst.wl cs)"
    and d: "∀x∈set D. 0 ≤ x ∧ x < 2 * int (nv cs)"
    and w6: "W6 (drop_refs R (cs⦇cst.wl := W, dirties := D⦈))" and sx: "SWX (X ∪ Z) (cs⦇cst.wl := W⦈)"
  shows "swf H R X Z (cs⦇cst.wl := W, dirties := D⦈)"
proof -
  let ?c = "cs⦇cst.wl := W, dirties := D⦈"
  note sw = swfD[OF w]
  have a: "clits ?c = clits cs" "cl ?c = cl cs" "db_refs ?c = db_refs cs"
      "db_refs (drop_refs R ?c) = db_refs (drop_refs R cs)"
    by (simp_all add: clits_def cl_def db_refs_def db_refs_drop fun_eq_iff)
  have "W0 ?c" using sw(1) l d by (simp add: W0_def dl_def)
  moreover have "W1 ?c" using sw(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using sw(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using sw(4) W3_cong[of ?c cs] by simp
  moreover have "W4 (drop_refs R ?c)" using sw(5) W4_cong[of "drop_refs R ?c" "drop_refs R cs"] by simp
  moreover have "SW5 R X Z ?c" using sw(6) by (simp only: SW5_def a) simp
  moreover have "SWX (X ∪ Z) ?c" using sx by (simp add: SWX_def)
  moreover have "W7 (drop_refs R ?c)" using sw(9) W7_cong[of "drop_refs R ?c" "drop_refs R cs"] by simp
  moreover have "W8 ?c" using sw(10) W8_cong[of ?c cs] by simp
  moreover have "W9 ?c" using sw(11) bcp_W9_cong[of ?c cs] by simp
  moreover have "W10 (drop_refs R ?c)" using sw(12) bcp_W10_cong[of "drop_refs R ?c" "drop_refs R cs"] by simp
  moreover have "SW11 H ?c" using sw(13) by (simp add: SW11_def)
  ultimately show ?thesis using w6 by (simp add: swf_def)
qed

lemma clean_watch_swf:
  assumes w: "swf H R X Z cs" and x: "x < 2 * nv cs"
  shows "swf H R X Z (clean_watch_eff cs x)"
    "¬ snd (cst.wl (clean_watch_eff cs x) ! x)"
    "y ≠ x ⟹ cst.wl (clean_watch_eff cs x) ! y = cst.wl cs ! y"
proof -
  note sw = swfD[OF w]
  let ?P = "λw. c_mark (aclause (ar cs) (wref w)) ≠ 1"
  let ?W = "(cst.wl cs)[x := (filter ?P (fst (cst.wl cs ! x)), False)]"
  have ce: "clean_watch_eff cs x = cs⦇cst.wl := ?W⦈" by (simp add: clean_watch_eff_def)
  have lw: "length (cst.wl cs) = 2 * nv cs" using sw(1) by (simp add: W0_def)
  have nth: "?W ! y = (if y = x then (filter ?P (fst (cst.wl cs ! x)), False) else cst.wl cs ! y)" for y
    using x lw by simp
  show "¬ snd (cst.wl (clean_watch_eff cs x) ! x)" "y ≠ x ⟹ cst.wl (clean_watch_eff cs x) ! y = cst.wl cs ! y"
    using nth ce by simp_all
  have mk: "∀r∈arefs (ar (drop_refs R cs)). c_mark (aclause (ar (drop_refs R cs)) r) ≠ 1 ⟶ alive (ar (drop_refs R cs)) r"
    using SW5_mark_alive[OF sw(6)] by simp
  have db: "∀r∈db_refs (drop_refs R cs). c_mark (aclause (ar (drop_refs R cs)) r) ≠ 1"
    using SW5_db_mark[OF sw(6)] by simp
  have W6': "W6 (clean_watch_eff (drop_refs R cs) x)"
    by (rule clean_watch_W6[OF sw(7) _ _ mk db]) (use x lw in simp_all)
  have e: "clean_watch_eff cs x = cs⦇cst.wl := ?W, dirties := dirties cs⦈" using ce by simp
  have sx: "SWX (X ∪ Z) (cs⦇cst.wl := ?W⦈)"
    using sw(8) x lw nth unfolding SWX_def by (auto split: if_splits)
  have d: "∀x∈set (dirties cs). 0 ≤ x ∧ x < 2 * int (nv cs)" using sw(1) by (simp add: W0_def)
  show "swf H R X Z (clean_watch_eff cs x)"
    unfolding e by (rule swf_wl_upd[OF w _ d _ sx]) (use W6' drop_clean_watch[of R cs x] e in simp_all)
qed

lemma clean_fold_swf:
  assumes "swf H R X Z cs" "∀x∈set ds. 0 ≤ x ∧ x < 2 * int (nv cs)"
  shows "swf H R X Z (foldl clean_step cs ds) ∧ (∃W. foldl clean_step cs ds = cs⦇cst.wl := W⦈) ∧
         (∀y. snd (cst.wl (foldl clean_step cs ds) ! y) ⟶ snd (cst.wl cs ! y) ∧ int y ∉ set ds)"
  using assms
proof (induction ds arbitrary: cs)
  case Nil
  show ?case
  proof (intro conjI)
    show "swf H R X Z (foldl clean_step cs [])" using Nil by simp
    show "∃W. foldl clean_step cs [] = cs⦇cst.wl := W⦈" by (rule exI[of _ "cst.wl cs"]) simp
  qed simp
next
  case (Cons d ds)
  let ?c = "clean_step cs d"
  have d: "nat d < 2 * nv cs" "int (nat d) = d" using Cons.prems(2) by auto
  have c: "swf H R X Z ?c ∧ (∃W. ?c = cs⦇cst.wl := W⦈) ∧ (∀y. snd (cst.wl ?c ! y) ⟶ snd (cst.wl cs ! y) ∧ y ≠ nat d)"
  proof (cases "snd (cst.wl cs ! nat d)")
    case True
    note CW = clean_watch_swf[OF Cons.prems(1) d(1)]
    have e: "?c = clean_watch_eff cs (nat d)" using True by (simp add: clean_step_def)
    have A: "∀y. snd (cst.wl ?c ! y) ⟶ snd (cst.wl cs ! y) ∧ y ≠ nat d"
    proof (intro allI impI)
      fix y assume "snd (cst.wl ?c ! y)"
      then show "snd (cst.wl cs ! y) ∧ y ≠ nat d" using e CW(2) CW(3)[of y] by (cases "y = nat d") auto
    qed
    have B: "∃W. ?c = cs⦇cst.wl := W⦈" using e clean_watch_eq by metis
    have C: "swf H R X Z ?c" using e CW(1) by simp
    show ?thesis by (rule conjI[OF C conjI[OF B A]])
  next
    case False
    then have e: "?c = cs" by (simp add: clean_step_def)
    have A: "∀y. snd (cst.wl ?c ! y) ⟶ snd (cst.wl cs ! y) ∧ y ≠ nat d" using e False by auto
    have B: "∃W. ?c = cs⦇cst.wl := W⦈" using e by (intro exI[of _ "cst.wl cs"]) simp
    have C: "swf H R X Z ?c" using e Cons.prems(1) by simp
    show ?thesis by (rule conjI[OF C conjI[OF B A]])
  qed
  then obtain W where W: "?c = cs⦇cst.wl := W⦈" by blast
  have nvc: "nv ?c = nv cs" using W by simp
  have IH: "swf H R X Z (foldl clean_step ?c ds) ∧ (∃W. foldl clean_step ?c ds = ?c⦇cst.wl := W⦈) ∧
         (∀y. snd (cst.wl (foldl clean_step ?c ds) ! y) ⟶ snd (cst.wl ?c ! y) ∧ int y ∉ set ds)"
    using Cons.IH[of ?c] c Cons.prems(2) nvc by simp
  show ?case
  proof (intro conjI)
    show "swf H R X Z (foldl clean_step cs (d # ds))" using IH by simp
    show "∃W. foldl clean_step cs (d # ds) = cs⦇cst.wl := W⦈" using IH W by auto
    show "∀y. snd (cst.wl (foldl clean_step cs (d # ds)) ! y) ⟶ snd (cst.wl cs ! y) ∧ int y ∉ set (d # ds)"
      using IH c d(2) by auto
  qed
qed

theorem clean_all_swf:
  assumes w: "swf H R X Z cs"
  shows "swf H R X Z (clean_all_eff cs)" "∀x<2 * nv cs. ¬ snd (cst.wl (clean_all_eff cs) ! x)"
    "∃W. clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈"
proof -
  note sw = swfD[OF w]
  have rng: "∀x∈set (dirties cs). 0 ≤ x ∧ x < 2 * int (nv cs)" using sw(1) by (simp add: W0_def)
  note CF = clean_fold_swf[OF w rng]
  obtain W where W: "foldl clean_step cs (dirties cs) = cs⦇cst.wl := W⦈" using CF by blast
  have ca: "clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈" by (simp add: clean_all_eff_def W)
  then show "∃W. clean_all_eff cs = cs⦇cst.wl := W, dirties := []⦈" by blast
  have w1: "swf H R X Z (cs⦇cst.wl := W⦈)" using CF W by simp
  have nd: "¬ snd (W ! y)" if "y < 2 * nv cs" for y
  proof
    assume "snd (W ! y)"
    then have "snd (cst.wl cs ! y)" "int y ∉ set (dirties cs)" using CF W by auto
    with sw(7) that show False by (auto simp: W6_def)
  qed
  then show "∀x<2 * nv cs. ¬ snd (cst.wl (clean_all_eff cs) ! x)" using ca by simp
  note s1 = swfD[OF w1]
  have lW: "length W = length (cst.wl cs)" using s1(1) sw(1) by (simp add: W0_def)
  have w6: "W6 (drop_refs R (cs⦇cst.wl := W, dirties := []⦈))"
    using s1(7) nd unfolding W6_def by (simp add: clits_def cl_def db_refs_def)
  have sx: "SWX (X ∪ Z) (cs⦇cst.wl := W⦈)" using s1(8) .
  show "swf H R X Z (clean_all_eff cs)" unfolding ca by (rule swf_wl_upd[OF w lW _ w6 sx]) simp
qed

lemma clean_watchers_db_swf:
  assumes w: "swf H R X Z cs" and nd: "∀x<2 * nv cs. ¬ snd (cst.wl cs ! x)"
    and x: "x < 2 * nv cs" and wx: "w ∈ set (fst (cst.wl cs ! x))"
  shows "wref w ∈ db_refs (drop_refs R cs)" "valid_lit (nv cs) (wblk w)"
    "int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)}"
    "wblk w ∈ set (clits cs (wref w))"
proof -
  note sw = swfD[OF w]
  have W: "wref w ∈ arefs (ar cs) ∧ valid_lit (nv cs) (wblk w) ∧
        (alive (ar cs) (wref w) ⟶
           int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} ∧
           wblk w ∈ set (clits cs (wref w))) ∧
        (¬ alive (ar cs) (wref w) ⟶ snd (cst.wl cs ! x))"
    using sw(7) x wx unfolding W6_def by simp
  have a: "alive (ar cs) (wref w)" using W nd x by blast
  have nxz: "wref w ∉ X ∪ Z" using sw(8) x wx unfolding SWX_def by blast
  show "wref w ∈ db_refs (drop_refs R cs)" using SW5_alive_cases[OF sw(6) a] nxz by blast
  show "valid_lit (nv cs) (wblk w)" "int x ∈ {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)}"
    "wblk w ∈ set (clits cs (wref w))" using W a by simp_all
qed


section ‹The relocated solver satisfies ‹swf› (pure; generalises ‹gc_reloc_wf›)›

text ‹Relocation of a cleaned base solver with ‹swf› into a target ‹T›
  (with or without the extra field) holding copies of the database clauses,
  the dummy units ‹X› and further clauses ‹Y› with mark 1 (zombies and freed
  clauses reached from the simplifier's occurrence lists and queue).  The
  result has no lazily removed clause, the copies of ‹X› as dummy units and
  the copies of ‹Y› as zombies; its arena is compact.›
theorem gc_reloc_swf:
  assumes w: "swf H {} X Z cs" and nd: "∀x<2 * nv cs. ¬ snd (cst.wl cs ! x)"
    and I: "relinvX (ar cs) Rr ρ T" and Rr: "Rr = db_refs cs ∪ X' ∪ Y" and XX: "X' ⊆ X"
    and Y: "∀r∈Y. r ∈ arefs (ar cs) ∧ c_mark (aclause (ar cs) r) = 1"
  shows "swf H {} (ρ ` X') (ρ ` Y) (gc_reloc cs ρ T)" "arena_compact T"
proof -
  note sw = swfD[OF w]
  let ?c = "gc_reloc cs ρ T"
  show "arena_compact T" by (rule relinvX_compact[OF I])
  have gB: "arena_wf T" "∀s∈set (a_slots T). ¬ s_freed s ∧ ¬ s_reloced s"
    "inj_on ρ Rr" "ρ ` Rr = arefs T" "∀r∈Rr. aclause T (ρ r) = reloc_cl T (aclause (ar cs) r)"
    using I by (simp_all add: relinvX_def)
  have lw: "length (cst.wl cs) = 2 * nv cs" and lr: "length (rsn cs) = nv cs" using sw(1) by (simp_all add: W0_def)
  have S5: "{r. alive (ar cs) r} = db_refs cs ∪ X ∪ Z"
    using sw(6) unfolding SW5_def by (elim conjE) simp
  have S5x: "∀r∈X. length (clits cs r) = 1 ∧ ¬ c_learnt (cl cs r) ∧ c_mark (cl cs r) = 0"
    using sw(6) unfolding SW5_def by (elim conjE) assumption
  have S5d: "∀r∈db_refs cs. 2 ≤ length (clits cs r) ∧ distinct (map lit_var (clits cs r)) ∧
                     (∀l∈set (clits cs r). valid_lit (nv cs) l) ∧ c_mark (cl cs r) = 0"
    using sw(6) unfolding SW5_def by (elim conjE) simp
  have S5c_0: "distinct (cls cs @ lrn cs)" using sw(6) unfolding SW5_def by (elim conjE) assumption
  have S5c_1: "∀r∈set (cls cs). ¬ c_learnt (cl cs r)" using sw(6) unfolding SW5_def by (elim conjE) assumption
  have S5c_2: "∀r∈set (lrn cs). c_learnt (cl cs r)" using sw(6) unfolding SW5_def by (elim conjE) assumption
  have S5c_3: "X ∩ db_refs cs = {}" using sw(6) unfolding SW5_def by (elim conjE) assumption
  note S5c = S5c_0 S5c_1 S5c_2 S5c_3
  have CL: "cl ?c (ρ r) = reloc_cl T (cl cs r)" "clits ?c (ρ r) = clits cs r"
    "c_mark (cl ?c (ρ r)) = c_mark (cl cs r)" "c_learnt (cl ?c (ρ r)) = c_learnt (cl cs r)" if "r ∈ Rr" for r
    using gB(5) that by (simp_all add: cl_def clits_def reloc_cl_def new_clause_def)
  have alT: "alive T r ⟷ r ∈ arefs T" for r using gB(1,2) aidx_props[of T r] by (auto simp: alive_def)
  have RF: "ρ r ∈ arefs T" "ρ r ≠ cref_undef" "alive T (ρ r)" if "r ∈ Rr" for r
  proof -
    show r: "ρ r ∈ arefs T" using gB(4) that by blast
    show "ρ r ≠ cref_undef" by (rule arena_ref_ne_undef[OF gB(1) r])
    show "alive T (ρ r)" using alT r by simp
  qed
  have dbR: "db_refs cs ⊆ Rr" "X' ⊆ Rr" "Y ⊆ Rr" using Rr by auto
  have mY: "r ∈ Y ⟹ c_mark (cl cs r) = 1" for r using Y by (simp add: cl_def)
  have XY: "X' ∩ Y = {}" using S5x mY XX by fastforce
  have Xd: "X' ∩ db_refs cs = {}" using S5c(4) XX by blast
  have dY: "db_refs cs ∩ Y = {}" using S5d mY by fastforce
  have im: "ρ ` A ∩ ρ ` B = ρ ` (A ∩ B)" if "A ⊆ Rr" "B ⊆ Rr" for A B
    using inj_on_image_Int[OF gB(3) that] by simp
  have "W0 ?c" using sw(1) W0_cong[of ?c cs] by (simp add: reloc_wl_nth reloc_rsn_nth)
  moreover have "W1 ?c" using sw(2) W1_cong[of ?c cs] by simp
  moreover have "W2 ?c" using sw(3) W2_cong[of ?c cs] by simp
  moreover have "W3 ?c" using sw(4) W3_cong[of ?c cs] by simp
  moreover have "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have i: "i < length (trail cs)" by simp
    define v where "v = lit_var (trail cs ! i)"
    have vl: "v < length (rsn cs)" using W1_valid[OF sw(2)] i lr by (simp add: v_def valid_lit_def)
    have vt: "v ∈ lit_var ` set (trail cs)" using i by (simp add: v_def)
    have w4: "W4_at cs i" using sw(5) i by (simp add: W4_alt)
    show "W4_at ?c i"
    proof (cases "rsn cs ! v = cref_undef")
      case True
      then have e: "reloc_rsn cs ρ ! v = cref_undef" using vl by (simp add: reloc_rsn_nth)
      show ?thesis using w4 True unfolding W4_at_def gc_reloc_sel gc_reloc_derived v_def[symmetric] e by simp
    next
      case False
      let ?r = "rsn cs ! v"
      have r: "?r ∈ db_refs cs" "clits cs ?r ! 0 = trail cs ! i"
        "∀l'∈set (tl (clits cs ?r)). lit_neg l' ∈ set (take i (trail cs))"
        using w4 False unfolding W4_at_def v_def[symmetric] by simp_all
      have rR: "?r ∈ Rr" using r(1) dbR by blast
      have e: "reloc_rsn cs ρ ! v = ρ ?r" using vl vt False by (simp add: reloc_rsn_nth)
      show ?thesis unfolding W4_at_def gc_reloc_sel gc_reloc_derived v_def[symmetric] e
        using r RF[OF rR] CL(2)[OF rR] by simp
    qed
  qed
  moreover have "SW5 {} (ρ ` X') (ρ ` Y) ?c"
  proof -
    have "inj_on ρ (set (cls cs @ lrn cs))" using inj_on_subset[OF gB(3)] dbR(1) by (simp add: db_refs_def)
    then have d: "distinct (map ρ (cls cs) @ map ρ (lrn cs))"
      using S5c(1) by (simp only: map_append[symmetric] distinct_map)
    have al: "{r. alive T r} = ρ ` db_refs cs ∪ ρ ` X' ∪ ρ ` Y" using alT gB(4) Rr by auto
    have lc: "∀r∈set (map ρ (cls cs)). ¬ c_learnt (cl ?c r)"
      using S5c(2) CL(4) dbR(1) by (auto simp: db_refs_def)
    have ll: "∀r∈set (map ρ (lrn cs)). c_learnt (cl ?c r)"
      using S5c(3) CL(4) dbR(1) by (auto simp: db_refs_def)
    have cc: "∀r∈ρ ` db_refs cs. 2 ≤ length (clits ?c r) ∧ distinct (map lit_var (clits ?c r)) ∧
                     (∀l∈set (clits ?c r). valid_lit (nv cs) l) ∧ c_mark (cl ?c r) = 0"
      using S5d CL(2,3) dbR(1) by auto
    have cx: "∀r∈ρ ` X'. length (clits ?c r) = 1 ∧ ¬ c_learnt (cl ?c r) ∧ c_mark (cl ?c r) = 0"
    proof
      fix r' assume "r' ∈ ρ ` X'"
      then obtain r where r: "r ∈ X'" "r' = ρ r" by blast
      have rr: "r ∈ Rr" "r ∈ X" using r(1) dbR(2) XX by blast+
      show "length (clits ?c r') = 1 ∧ ¬ c_learnt (cl ?c r') ∧ c_mark (cl ?c r') = 0"
        using S5x rr(2) CL(2,3,4)[OF rr(1)] r(2) by simp
    qed
    have xy: "ρ ` X' ∩ ρ ` Y = {}" using im[OF dbR(2,3)] XY by simp
    have xd: "ρ ` X' ∩ ρ ` db_refs cs = {}" using im[OF dbR(2,1)] Xd by (simp add: Int_commute)
    have yd: "ρ ` Y ∩ ρ ` db_refs cs = {}" using im[OF dbR(3,1)] dY by (simp add: Int_commute)
    have fm: "∀s∈set (a_slots T). (s_freed s ∨ s_ref s ∈ ρ ` Y) ⟷ c_mark (s_cl s) = 1"
    proof
      fix s assume s: "s ∈ set (a_slots T)"
      note SC = slot_clause[OF gB(1) s]
      obtain r where r: "r ∈ Rr" "s_ref s = ρ r" using SC(1) gB(4) by force
      have "c_mark (s_cl s) = c_mark (cl ?c (ρ r))" using SC(2) r(2) by (simp add: cl_def)
      then have mk: "c_mark (s_cl s) = c_mark (cl cs r)" using CL(3)[OF r(1)] by simp
      have "ρ r ∈ ρ ` Y ⟷ r ∈ Y" using inj_on_image_mem_iff[OF gB(3) r(1) dbR(3)] .
      moreover have "r ∈ Y ⟷ c_mark (cl cs r) = 1"
        using r(1) Rr mY S5d S5x XX by auto
      ultimately show "(s_freed s ∨ s_ref s ∈ ρ ` Y) ⟷ c_mark (s_cl s) = 1" using gB(2) s r(2) mk by auto
    qed
    show ?thesis unfolding SW5_def gc_reloc_sel gc_reloc_derived drop_refs_empty
      using arena_wf_w2[OF gB(1)] gB(2) d al lc ll cc cx xy xd yd fm by (simp add: Int_commute)
  qed
  moreover have "W6 ?c"
  proof -
    have nth: "cst.wl ?c ! x = (map (apfst ρ) (fst (cst.wl cs ! x)), snd (cst.wl cs ! x))" if "x < 2 * nv cs" for x
      using that lw by (simp add: reloc_wl_nth)
    note CW = clean_watchers_db_swf[OF w nd, simplified]
    have A: "∀x<2 * nv cs. ∀w∈set (fst (cst.wl ?c ! x)).
        wref w ∈ arefs T ∧ valid_lit (nv cs) (wblk w) ∧
        (alive T (wref w) ⟶
           int x ∈ {lit_neg (clits ?c (wref w) ! 0), lit_neg (clits ?c (wref w) ! 1)} ∧
           wblk w ∈ set (clits ?c (wref w))) ∧
        (¬ alive T (wref w) ⟶ snd (cst.wl ?c ! x))"
    proof (intro allI impI ballI)
      fix x w assume x: "x < 2 * nv cs" and wx: "w ∈ set (fst (cst.wl ?c ! x))"
      then obtain w0 where w0: "w0 ∈ set (fst (cst.wl cs ! x))" "w = apfst ρ w0" using nth by auto
      note C = CW[OF x w0(1)]
      have rR: "wref w0 ∈ Rr" using C(1) dbR by blast
      show "wref w ∈ arefs T ∧ valid_lit (nv cs) (wblk w) ∧
        (alive T (wref w) ⟶
           int x ∈ {lit_neg (clits ?c (wref w) ! 0), lit_neg (clits ?c (wref w) ! 1)} ∧
           wblk w ∈ set (clits ?c (wref w))) ∧
        (¬ alive T (wref w) ⟶ snd (cst.wl ?c ! x))"
        using C RF[OF rR] CL(2)[OF rR] w0(2) by simp
    qed
    have B: "∀r'∈ρ ` db_refs cs. ∀k<2. count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
    proof (intro ballI allI impI)
      fix r' k assume r': "r' ∈ ρ ` db_refs cs" and k: "k < (2::nat)"
      then obtain r where r: "r ∈ db_refs cs" "r' = ρ r" by blast
      have rR: "r ∈ Rr" using r(1) dbR by blast
      have len: "2 ≤ length (clits cs r)" and vl: "∀l∈set (clits cs r). valid_lit (nv cs) l"
        using S5d r(1) by auto
      let ?x = "nat (lit_neg (clits cs r ! k))"
      have x: "?x < 2 * nv cs" using vl len k valid_lit_neg_idx(1)[of "nv cs" "clits cs r ! k"] by auto
      have sub: "set (map wref (fst (cst.wl cs ! ?x))) ⊆ Rr" using CW(1)[OF x] dbR by auto
      have c1: "count_list (map wref (fst (cst.wl cs ! ?x))) r = 1"
        using sw(7) r(1) k unfolding W6_def by simp
      have "map wref (map (apfst ρ) (fst (cst.wl cs ! ?x))) = map ρ (map wref (fst (cst.wl cs ! ?x)))" by simp
      then show "count_list (map wref (fst (cst.wl ?c ! nat (lit_neg (clits ?c r' ! k))))) r' = 1"
        using nth[OF x] CL(2)[OF rR] r(2) c1 count_list_map_inj[OF gB(3) sub rR] by simp
    qed
    have C: "∀x<2 * nv cs. snd (cst.wl ?c ! x) ⟶ int x ∈ set (dirties cs)" using nth nd by simp
    show ?thesis unfolding W6_def gc_reloc_sel(1,9,19) gc_reloc_derived(3) using A B C by blast
  qed
  moreover have "SWX (ρ ` X' ∪ ρ ` Y) ?c"
    unfolding SWX_def
  proof (intro allI impI ballI)
    fix x w assume x: "x < 2 * nv ?c" and wx: "w ∈ set (fst (cst.wl ?c ! x))"
    have x': "x < 2 * nv cs" using x by simp
    obtain w0 where w0: "w0 ∈ set (fst (cst.wl cs ! x))" "w = apfst ρ w0"
      using wx x' lw by (auto simp: reloc_wl_nth)
    have d0: "wref w0 ∈ db_refs cs" using clean_watchers_db_swf(1)[OF w nd x' w0(1)] by simp
    have nX: "ρ (wref w0) ∉ ρ ` X'" using inj_on_image_mem_iff[OF gB(3) _ dbR(2)] d0 dbR(1) Xd by blast
    have nY: "ρ (wref w0) ∉ ρ ` Y" using inj_on_image_mem_iff[OF gB(3) _ dbR(3)] d0 dbR(1) dY by blast
    show "wref w ∉ ρ ` X' ∪ ρ ` Y" using nX nY w0(2) by simp
  qed
  moreover have "W7 ?c"
  proof -
    have "wl_inv Q ?c ⟷ (∀r∈db_refs cs. ∀k<2.
        lit_neg (clits ?c (ρ r) ! k) ∈ set (take Q (trail cs)) ⟶
        (∃K∈set (clits ?c (ρ r)). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits ?c (ρ r) ! k))))" for Q
      unfolding wl_inv_def gc_reloc_sel gc_reloc_derived ball_simps by (rule refl)
    moreover have e: "r ∈ db_refs cs ⟹ clits ?c (ρ r) = clits cs r" for r using CL(2) dbR(1) by blast
    ultimately have "wl_inv Q ?c = wl_inv Q cs" for Q unfolding wl_inv_def
      by (simp only:) (rule ball_cong[OF refl], simp add: e)
    then show ?thesis using sw(9) by (simp add: W7_def)
  qed
  moreover have "W8 ?c" using sw(10) W8_cong[of ?c cs] by simp
  moreover have "W9 ?c" using sw(11) bcp_W9_cong[of ?c cs] by simp
  moreover have "W10 ?c"
  proof -
    have sm: "(∑r∈set (map ρ xs). length (clits ?c r)) = (∑r∈set xs. length (clits cs r))"
      if "set xs ⊆ db_refs cs" for xs
    proof -
      have inj: "inj_on ρ (set xs)" by (rule inj_on_subset[OF gB(3)]) (use that dbR in blast)
      have "(∑r∈ρ ` set xs. length (clits ?c r)) = (∑r∈set xs. length (clits ?c (ρ r)))"
        by (rule sum.reindex[OF inj, unfolded comp_def])
      also have "… = (∑r∈set xs. length (clits cs r))" using CL(2) that dbR by (intro sum.cong) auto
      finally show ?thesis by simp
    qed
    have "set (cls cs) ⊆ db_refs cs" "set (lrn cs) ⊆ db_refs cs" by (auto simp: db_refs_def)
    then show ?thesis using sw(12) sm unfolding W10_def gc_reloc_sel by simp
  qed
  moreover have "SW11 H ?c" using sw(13) by (simp add: SW11_def)
  ultimately show "swf H {} (ρ ` X') (ρ ` Y) ?c" by (simp add: swf_def)
qed


section ‹‹ms_solver_reloc_all› under ‹swf››

text ‹Cleaning reads the arena only through the clauses of the watchers.›
lemma clean_step_ar:
  assumes d: "nat d < length (cst.wl cs)"
    and a: "∀x<length (cst.wl cs). ∀w∈set (fst (cst.wl cs ! x)). aclause A (wref w) = aclause (ar cs) (wref w)"
  shows "clean_step (cs⦇ar := A⦈) d = (clean_step cs d)⦇ar := A⦈"
proof -
  have "filter (λw. c_mark (aclause A (wref w)) ≠ 1) (fst (cst.wl cs ! nat d)) =
        filter (λw. c_mark (aclause (ar cs) (wref w)) ≠ 1) (fst (cst.wl cs ! nat d))"
    using a d by (intro filter_cong) auto
  then show ?thesis by (simp add: clean_step_def clean_watch_eff_def)
qed

lemma clean_fold_ar:
  assumes "∀d∈set ds. 0 ≤ d ∧ nat d < length (cst.wl cs)"
    "∀x<length (cst.wl cs). ∀w∈set (fst (cst.wl cs ! x)). aclause A (wref w) = aclause (ar cs) (wref w)"
  shows "foldl clean_step (cs⦇ar := A⦈) ds = (foldl clean_step cs ds)⦇ar := A⦈"
  using assms
proof (induction ds arbitrary: cs)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have d: "nat d < length (cst.wl cs)" using Cons.prems(1) by simp
  note S = clean_step_sel[OF d]
  have a': "∀x<length (cst.wl (clean_step cs d)). ∀w∈set (fst (cst.wl (clean_step cs d) ! x)).
      aclause A (wref w) = aclause (ar (clean_step cs d)) (wref w)"
    using Cons.prems(2) clean_step_sub[of _ cs d] S by fastforce
  have "foldl clean_step ((clean_step cs d)⦇ar := A⦈) ds = (foldl clean_step (clean_step cs d) ds)⦇ar := A⦈"
    by (rule Cons.IH) (use Cons.prems(1) S a' in auto)
  then show ?case using clean_step_ar[OF d Cons.prems(2)] by simp
qed

lemma clean_all_ar:
  assumes "∀d∈set (dirties cs). 0 ≤ d ∧ nat d < length (cst.wl cs)"
    "∀x<length (cst.wl cs). ∀w∈set (fst (cst.wl cs ! x)). aclause A (wref w) = aclause (ar cs) (wref w)"
  shows "clean_all_eff (cs⦇ar := A⦈) = (clean_all_eff cs)⦇ar := A⦈"
  using clean_fold_ar[OF assms] by (simp add: clean_all_eff_def)

lemma gc_reloc_ar[simp]: "gc_reloc (cs⦇ar := A⦈) ρ T = gc_reloc cs ρ T"
  by (simp add: gc_reloc_def reloc_rsn_def)

text ‹For a base solver with ‹swf› and no lazily removed clause (after
  ‹ms_simp_cleanup_clauses›), whose arena may already be marked by
  ‹ms_simp_reloc_all› and whose extra-field flag may have been changed
  (turn-off path): relocation of exactly the database clauses (besides the
  references ‹R0› relocated before).›
lemma ms_solver_reloc_all'_swf:
  assumes sw: "swf H {} X Z c0" and S: "S = (ar c0)⦇a_xfield := xf⦈"
    and G: "gstX p tgt S R0 ρ0 T0 (c0⦇ar := gc_mark S R0 ρ0 (ptr_val tgt)⦈) s"
  shows "ms_solver_reloc_all' p tgt ∙ s ⦃λr t. (r = Result 0 ∧ gdead p tgt s t) ∨
     (r = Result 1 ∧ (∃R ρ T. gstX p tgt S R ρ T ((gc_reloc (clean_all_eff c0) ρ T)⦇ar := gc_mark S R ρ (ptr_val tgt)⦈) t ∧
         R = R0 ∪ db_refs c0 ∧ (∀x∈R0. ρ x = ρ0 x) ∧ gstep p tgt s {} t))⦄"
proof -
  let ?c = "c0⦇ar := gc_mark S R0 ρ0 (ptr_val tgt)⦈"
  note H = swf_reloc_hyps[OF sw, of ?c xf R0 ρ0 "ptr_val tgt", unfolded S[symmetric], OF refl]
  note sw0 = swfD[OF sw]
  have wf0: "arena_wfx S" using H(1) S by simp
  have nr0: "∀s∈set (a_slots S). ¬ s_reloced s" using H(2) S by simp
  have rok: "∀l∈set (trail ?c). rsn ?c ! lit_var l ≠ cref_undef ⟶ rsn ?c ! lit_var l ∈ arefs S ∧
               c_lits (aclause S (rsn ?c ! lit_var l)) ≠ [] ∧ c_lits (aclause S (rsn ?c ! lit_var l)) ! 0 = l ∧
               lbool_eq (lit_value (ass ?c) l) 0"
    using H(10) S by simp
  have L1: "wrs (cst.wl (clean_all_eff ?c)) ⊆ arefs S" using H(5) S by simp
  have Ll: "set (lrn ?c) ⊆ arefs S" and Lc: "set (cls ?c) ⊆ arefs S" using H(11,12) S by simp_all
  note RA = ms_solver_reloc_all'_spec_x[OF G wf0 nr0 H(3,4) L1 H(6,7,8,9) rok Ll Lc]
  have lw: "length (cst.wl c0) = 2 * nv c0" and dr: "∀x∈set (dirties c0). 0 ≤ x ∧ x < 2 * int (nv c0)"
    using sw0(1) by (simp_all add: W0_def)
  have w6: "∀x<length (cst.wl c0). ∀w∈set (fst (cst.wl c0 ! x)). wref w ∈ arefs (ar c0)"
    using sw0(7) lw by (simp add: W6_def)
  have ac: "∀x<length (cst.wl c0). ∀w∈set (fst (cst.wl c0 ! x)).
      aclause (gc_mark S R0 ρ0 (ptr_val tgt)) (wref w) = aclause (ar c0) (wref w)"
    using w6 wf0 S by simp
  have ce: "clean_all_eff ?c = (clean_all_eff c0)⦇ar := gc_mark S R0 ρ0 (ptr_val tgt)⦈"
    by (rule clean_all_ar) (use dr lw ac in auto)
  note CA = clean_all_swf[OF sw]
  obtain W where W: "clean_all_eff c0 = c0⦇cst.wl := W, dirties := []⦈" using CA(3) by blast
  have wrs0: "wrs (cst.wl (clean_all_eff ?c)) ⊆ db_refs c0"
  proof
    fix r assume "r ∈ wrs (cst.wl (clean_all_eff ?c))"
    then obtain y w where y: "y ∈ set (cst.wl (clean_all_eff c0))" "w ∈ set (fst y)" "r = wref w"
      using ce by (auto simp: wrs_def)
    then obtain x where x: "x < length (cst.wl (clean_all_eff c0))" "y = cst.wl (clean_all_eff c0) ! x"
      by (auto simp: in_set_conv_nth)
    have lW: "length W = 2 * nv c0" using swfD(1)[OF CA(1)] W by (simp add: W0_def)
    have x': "x < 2 * nv (clean_all_eff c0)" using x(1) W lW by simp
    have nd: "∀x<2 * nv (clean_all_eff c0). ¬ snd (cst.wl (clean_all_eff c0) ! x)" using CA(2) W by simp
    show "r ∈ db_refs c0"
      using clean_watchers_db_swf(1)[OF CA(1) nd x'] x(2) y W by (simp add: db_refs_def)
  qed
  have trr0: "trr ?c (length (trail ?c)) ⊆ db_refs c0"
  proof
    fix r assume "r ∈ trr ?c (length (trail ?c))"
    then obtain l where l: "l ∈ set (trail c0)" "rsn c0 ! lit_var l ≠ cref_undef" "r = rsn c0 ! lit_var l"
      by (auto simp: trr_def)
    obtain i where i: "i < length (trail c0)" "l = trail c0 ! i" using l(1) by (auto simp: in_set_conv_nth)
    have "W4_at c0 i" using sw0(5) i(1) by (simp add: W4_alt)
    then show "r ∈ db_refs c0" using l(2,3) i(2) by (simp add: W4_at_def)
  qed
  have Re: "R0 ∪ wrs (cst.wl (clean_all_eff ?c)) ∪ trr ?c (length (trail ?c)) ∪ set (lrn ?c) ∪ set (cls ?c) =
            R0 ∪ db_refs c0"
    using wrs0 trr0 by (auto simp: db_refs_def)
  show ?thesis
    by (rule runs_to_weaken[OF RA]) (use Re ce in auto)
qed


section ‹K3: the turn-off collection gives back ‹solver_wf››

lemma relinvX_src_xf[simp]: "relinvX (S⦇a_xfield := x⦈) R ρ T = relinvX S R ρ T"
  by (simp add: relinvX_def)

text ‹After turn-off the collection relocates exactly the database clauses
  (‹ms_solver_reloc_all'_swf› with ‹R0 = {}›) into a target without the
  extra field; with the hook cleared (C change A8) the result is
  ‹solver_wf›, and its arena is compact (the premise of
  ‹simp_wf_turn_off›).›
theorem gc_reloc_turn_off:
  assumes sw: "swf H {} X Z c0"
    and I: "relinvX ((ar c0)⦇a_xfield := xf⦈) (db_refs c0) ρ T" and nx: "¬ a_xfield T"
  shows "swf H {} {} {} (gc_reloc (clean_all_eff c0) ρ T)" "arena_compact T"
    "coll_hook (hooks c0) = 0 ⟹ solver_wf (gc_reloc (clean_all_eff c0) ρ T)"
proof -
  note CA = clean_all_swf[OF sw]
  obtain W where W: "clean_all_eff c0 = c0⦇cst.wl := W, dirties := []⦈" using CA(3) by blast
  have nd: "∀x<2 * nv (clean_all_eff c0). ¬ snd (cst.wl (clean_all_eff c0) ! x)" using CA(2) W by simp
  have I': "relinvX (ar (clean_all_eff c0)) (db_refs (clean_all_eff c0)) ρ T"
    using I W by (simp add: db_refs_def)
  note G = gc_reloc_swf[OF CA(1) nd I' _ empty_subsetI, of "{}", simplified]
  show sw': "swf H {} {} {} (gc_reloc (clean_all_eff c0) ρ T)" and "arena_compact T" using G by simp_all
  assume h: "coll_hook (hooks c0) = 0"
  show "solver_wf (gc_reloc (clean_all_eff c0) ρ T)"
    by (rule swf_turn_off[OF sw']) (use nx G h W in simp_all)
qed

end
